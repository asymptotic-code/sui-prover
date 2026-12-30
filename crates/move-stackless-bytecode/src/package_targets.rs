use crate::attr_query::{
    get_ext_flags, SpecAttr, SpecIncludes, SpecModeAnnotated, SpecOnlyAttr, SpecOnlyRole,
};
use crate::target_filter::TargetFilterOptions;
use codespan_reporting::diagnostic::Severity;
use move_binary_format::file_format::FunctionHandleIndex;
use move_compiler::{
    expansion::ast::{ModuleAccess, ModuleAccess_, ModuleIdent_, Value_},
    shared::known_attributes::{
        AttributeKind_, ExternalAttribute, ExternalAttributeEntry_, ExternalAttributeValue_,
        KnownAttribute,
    },
};
use move_ir_types::location::Spanned;
use move_model::{
    ast::ModuleName,
    model::{DatatypeId, FunId, FunctionEnv, GlobalEnv, Loc, ModuleEnv, ModuleId, QualifiedId},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

/// Valid values for the `run_on` attribute in `#[spec(prove, run_on="...")]`.
pub const VALID_RUN_ON_VALUES: &[&str] = &["local", "cloud"];
/// Valid values for the `backend` attribute in `#[ext(backend = b"...")]`.
pub const VALID_BACKEND_VALUES: &[&str] = &["lean", "boogie", "both"];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SpecBackend {
    Lean,
    Boogie,
    Both,
}

impl SpecBackend {
    pub fn includes(self, selected: SpecBackend) -> bool {
        self == SpecBackend::Both || self == selected
    }

    /// The spelling accepted by `#[ext(backend = b"...")]`.
    pub fn name(self) -> &'static str {
        match self {
            SpecBackend::Lean => "lean",
            SpecBackend::Boogie => "boogie",
            SpecBackend::Both => "both",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum ModuleExternalSpecAttribute {
    Function(QualifiedId<FunId>),
    Module(ModuleId),
}

#[derive(Debug, Clone)]
pub struct PackageTargets {
    target_specs: BTreeSet<QualifiedId<FunId>>,
    no_verify_specs: BTreeSet<QualifiedId<FunId>>,
    abort_check_functions: BTreeSet<QualifiedId<FunId>>,
    pure_functions: BTreeSet<QualifiedId<FunId>>,
    pure_callees: BTreeSet<QualifiedId<FunId>>,
    axiom_functions: BTreeSet<QualifiedId<FunId>>,
    target_no_abort_check_functions: BTreeSet<QualifiedId<FunId>>,
    skipped_specs: BTreeMap<QualifiedId<FunId>, String>,
    ignore_aborts: BTreeSet<QualifiedId<FunId>>,
    omit_opaque_specs: BTreeSet<QualifiedId<FunId>>,
    focus_specs: BTreeSet<QualifiedId<FunId>>,
    scenario_specs: BTreeSet<QualifiedId<FunId>>,
    globally_uninterpreted_functions: BTreeSet<QualifiedId<FunId>>,
    /// Pure functions whose definition belongs to another backend (e.g.
    /// `#[ext(pure)] #[ext(backend=b"lean")]` under a Boogie run). Their body
    /// is never modelled here: they are declared as uninterpreted Boogie
    /// functions and exempt from the pure-function body checks.
    backend_uninterpreted_functions: BTreeSet<QualifiedId<FunId>>,
    // functions that should be uninterpreted when verifying a specific spec function.
    spec_uninterpreted_functions: BTreeMap<QualifiedId<FunId>, BTreeSet<QualifiedId<FunId>>>,
    spec_interpreted_functions: BTreeMap<QualifiedId<FunId>, BTreeSet<QualifiedId<FunId>>>,
    spec_boogie_options: BTreeMap<QualifiedId<FunId>, String>,
    spec_timeouts: BTreeMap<QualifiedId<FunId>, u64>,
    spec_run_on: BTreeMap<QualifiedId<FunId>, String>,
    spec_backend: BTreeMap<QualifiedId<FunId>, SpecBackend>,
    backend_excluded_specs: BTreeSet<QualifiedId<FunId>>,
    loop_invariant_candidates: BTreeMap<QualifiedId<FunId>, Vec<(QualifiedId<FunId>, usize)>>,
    module_external_attributes: BTreeMap<ModuleId, BTreeSet<ModuleExternalSpecAttribute>>,
    function_external_attributes:
        BTreeMap<QualifiedId<FunId>, BTreeSet<ModuleExternalSpecAttribute>>,
    module_extra_bpl: BTreeMap<ModuleId, String>,
    function_extra_bpl: BTreeMap<QualifiedId<FunId>, String>,
    /// True when the default/prelude extra BPL file (e.g. prelude_extra option) exists.
    prelude_extra_exists: bool,
    all_specs: BTreeMap<QualifiedId<FunId>, BTreeSet<QualifiedId<FunId>>>,
    all_datatypes_invs: BTreeMap<QualifiedId<DatatypeId>, BTreeSet<QualifiedId<FunId>>>,
    system_specs: BTreeSet<QualifiedId<FunId>>,
    filter: TargetFilterOptions,
    allow_focus_attr: bool,
}

impl PackageTargets {
    pub fn new(
        env: &GlobalEnv,
        filter: TargetFilterOptions,
        allow_focus_attr: bool,
        prelude_extra_path: Option<&Path>,
    ) -> Self {
        let prelude_extra_exists = prelude_extra_path.map(|p| p.exists()).unwrap_or(false);
        let mut s = Self {
            target_specs: BTreeSet::new(),
            abort_check_functions: BTreeSet::new(),
            pure_functions: BTreeSet::new(),
            pure_callees: BTreeSet::new(),
            axiom_functions: BTreeSet::new(),
            target_no_abort_check_functions: BTreeSet::new(),
            skipped_specs: BTreeMap::new(),
            no_verify_specs: BTreeSet::new(),
            ignore_aborts: BTreeSet::new(),
            omit_opaque_specs: BTreeSet::new(),
            focus_specs: BTreeSet::new(),
            scenario_specs: BTreeSet::new(),
            globally_uninterpreted_functions: BTreeSet::new(),
            backend_uninterpreted_functions: BTreeSet::new(),
            spec_uninterpreted_functions: BTreeMap::new(),
            spec_interpreted_functions: BTreeMap::new(),
            spec_boogie_options: BTreeMap::new(),
            spec_timeouts: BTreeMap::new(),
            spec_run_on: BTreeMap::new(),
            spec_backend: BTreeMap::new(),
            backend_excluded_specs: BTreeSet::new(),
            loop_invariant_candidates: BTreeMap::new(),
            module_external_attributes: BTreeMap::new(),
            function_external_attributes: BTreeMap::new(),
            module_extra_bpl: BTreeMap::new(),
            function_extra_bpl: BTreeMap::new(),
            prelude_extra_exists,
            all_specs: BTreeMap::new(),
            all_datatypes_invs: BTreeMap::new(),
            system_specs: BTreeSet::new(),
            filter,
            allow_focus_attr,
        };
        s.collect_targets(env);
        s
    }

    fn process_spec(&mut self, spec_func_env: &FunctionEnv<'_>, target_func_env: &FunctionEnv<'_>) {
        if self
            .all_specs
            .get(&target_func_env.get_qualified_id())
            .is_none()
        {
            self.all_specs
                .insert(target_func_env.get_qualified_id(), BTreeSet::new());
        }

        if !self
            .all_specs
            .get_mut(&target_func_env.get_qualified_id())
            .unwrap()
            .insert(spec_func_env.get_qualified_id())
        {
            let env = spec_func_env.module_env.env;
            env.diag(
                Severity::Error,
                &target_func_env.get_loc(),
                &format!(
                    "Duplicate spec function: {}",
                    target_func_env.get_name_str()
                ),
            );
        }
    }

    fn parse_module_access(
        ms: &ModuleAccess,
        current_module: &ModuleEnv,
    ) -> Option<(ModuleName, String)> {
        match &ms.value {
            ModuleAccess_::Name(name) => {
                // TODO: Still will not work with other instances, like types or structs (for spec_only edge cases)
                let function_name = name.value.to_string();
                let function_symbol = current_module.env.symbol_pool().make(&function_name);

                // First try to find the function in the current module
                if current_module.find_function(function_symbol).is_some() {
                    return Some((current_module.get_name().clone(), function_name));
                }

                let handle_index = current_module
                    .data
                    .module
                    .function_handles()
                    .iter()
                    .enumerate()
                    .find_map(|(h_index, handle)| {
                        if function_name
                            == current_module
                                .data
                                .module
                                .identifier_at(handle.name)
                                .to_string()
                        {
                            Some(FunctionHandleIndex(h_index.try_into().unwrap()))
                        } else {
                            None
                        }
                    });

                if handle_index.is_some() {
                    let func_env = current_module.get_used_function(handle_index.unwrap());
                    Some((func_env.module_env.get_name().clone(), function_name))
                } else {
                    None
                }
            }
            ModuleAccess_::ModuleAccess(module_ident, name) => {
                let address = module_ident.value.address;
                let module = &module_ident.value.module;

                let addr_bytes = address.into_addr_bytes();
                let module_name = ModuleName::from_address_bytes_and_name(
                    addr_bytes,
                    current_module.env.symbol_pool().make(&module.to_string()),
                );

                let function_name = name.value.to_string();
                Some((module_name, function_name))
            }
            ModuleAccess_::Variant(_, _) => {
                // Variant access is not supported in this context
                None
            }
        }
    }

    fn process_loop_inv(
        &mut self,
        func_env: &FunctionEnv<'_>,
        module_env: &ModuleEnv<'_>,
        fun_name: String,
        label: usize,
    ) {
        let env = module_env.env;

        if let Some(target_func_env) =
            module_env.find_function(func_env.symbol_pool().make(fun_name.as_str()))
        {
            self.loop_invariant_candidates
                .entry(target_func_env.get_qualified_id())
                .or_default()
                .push((func_env.get_qualified_id(), label));
        } else {
            env.diag(
                Severity::Error,
                &func_env.get_loc(),
                &format!("Invalid Loop Invariant Function Provided: {}", fun_name),
            );
        }
    }

    fn process_inv(&mut self, func_env: &FunctionEnv, module_env: &ModuleEnv, struct_name: String) {
        let env = module_env.env;
        if let Some(struct_env) =
            module_env.find_struct(env.symbol_pool().make(struct_name.as_str()))
        {
            if self
                .all_datatypes_invs
                .get(&struct_env.get_qualified_id())
                .is_none()
            {
                self.all_datatypes_invs
                    .insert(struct_env.get_qualified_id(), BTreeSet::new());
            }

            if !self
                .all_datatypes_invs
                .get_mut(&struct_env.get_qualified_id())
                .unwrap()
                .insert(func_env.get_qualified_id())
            {
                env.diag(
                    Severity::Error,
                    &func_env.get_loc(),
                    &format!(
                        "Duplicate invariant declaration for struct: {}",
                        struct_name
                    ),
                );
            }
        } else {
            let module_name = func_env.module_env.get_full_name_str();

            env.diag(
                Severity::Error,
                &func_env.get_loc(),
                &format!(
                    "Target struct '{}' not found in module '{}'",
                    struct_name, module_name
                ),
            );
        }
    }

    fn collect_targets(&mut self, env: &GlobalEnv) {
        // Phase 1: Collect all attributes except uninterpreted
        // This ensures pure_functions is populated before we validate uninterpreted targets
        let mut specs = vec![];
        for module_env in env.get_modules() {
            for func_env in module_env.get_functions() {
                self.collect_spec_backend(&func_env);
                let annotations = func_env.spec_annotations();
                if let Some(spec) = annotations.spec {
                    self.check_spec_scope(&func_env, &spec);
                    specs.push((func_env.get_qualified_id(), spec));
                }
                if let Some(spec_only) = annotations.spec_only {
                    self.check_spec_only_scope(&func_env, &spec_only);
                }
                self.check_abort_check_scope(&func_env);
            }
            if let Some(spec_only) = module_env.spec_annotations().spec_only {
                self.handle_module_includes(&module_env, &spec_only.includes);
            }
        }

        // Phase 2: Process uninterpreted attributes with validation
        // Now pure_functions is complete, so we can validate uninterpreted targets
        for (qid, spec) in specs {
            self.check_uninterpreted_scope(&env.get_function(qid), &spec);
        }

        if !self.focus_specs.is_empty() {
            for spec in &self.target_specs {
                if !self.focus_specs.contains(spec) {
                    self.no_verify_specs.insert(*spec);
                }
            }
            self.target_specs = self.focus_specs.clone();
        }
    }

    /// Resolves a `ModuleAccess` from an attribute into its module and member name.
    fn resolve_attr_target<'env>(
        func_env: &FunctionEnv<'env>,
        ma: &ModuleAccess,
        kind: &str,
    ) -> Option<(ModuleEnv<'env>, String)> {
        let env = func_env.module_env.env;
        let Some((module_name, member_name)) = Self::parse_module_access(ma, &func_env.module_env)
        else {
            env.diag(
                Severity::Error,
                &func_env.get_loc(),
                &format!(
                    "Error parsing {kind} path in module '{}'",
                    func_env.module_env.get_full_name_str()
                ),
            );
            return None;
        };
        let Some(module_env) = env.find_module(&module_name) else {
            env.diag(
                Severity::Error,
                &func_env.get_loc(),
                &format!(
                    "{kind} module not found for path '{}'",
                    module_name.display(env.symbol_pool())
                ),
            );
            return None;
        };
        Some((module_env, member_name))
    }

    /// Resolves a `ModuleAccess` from an attribute into the function it names.
    fn resolve_attr_function<'env>(
        func_env: &FunctionEnv<'env>,
        ma: &ModuleAccess,
        kind: &str,
    ) -> Option<FunctionEnv<'env>> {
        let (module_env, fun_name) = Self::resolve_attr_target(func_env, ma, kind)?;
        let target = module_env.find_function(func_env.symbol_pool().make(&fun_name));
        if target.is_none() {
            let mut kind = kind.to_string();
            kind[..1].make_ascii_uppercase();
            func_env.module_env.env.diag(
                Severity::Error,
                &func_env.get_loc(),
                &format!(
                    "{kind} function '{fun_name}' not found in module '{}'",
                    module_env.get_full_name_str(),
                ),
            );
        }
        target
    }

    /// Records the `include` and `extra_bpl` parameters of a function annotation.
    fn handle_function_includes(&mut self, func_env: &FunctionEnv, includes: &SpecIncludes) {
        let (attrs, extra_bpl) =
            Self::realize_includes(&func_env.module_env, &func_env.get_loc(), includes);
        let qid = func_env.get_qualified_id();
        if let Some(attrs) = attrs {
            self.function_external_attributes.insert(qid, attrs);
        }
        if let Some(content) = extra_bpl {
            self.function_extra_bpl.insert(qid, content);
        }
    }

    /// Records the `include` and `extra_bpl` parameters of a module annotation.
    fn handle_module_includes(&mut self, module_env: &ModuleEnv, includes: &SpecIncludes) {
        let (attrs, extra_bpl) =
            Self::realize_includes(module_env, &module_env.get_loc(), includes);
        if let Some(attrs) = attrs {
            self.module_external_attributes
                .insert(module_env.get_id(), attrs);
        }
        if let Some(content) = extra_bpl {
            self.module_extra_bpl.insert(module_env.get_id(), content);
        }
    }

    fn realize_includes(
        module_env: &ModuleEnv,
        loc: &Loc,
        includes: &SpecIncludes,
    ) -> (
        Option<BTreeSet<ModuleExternalSpecAttribute>>,
        Option<String>,
    ) {
        let attrs = Self::handle_explicit_spec_attributes(
            module_env,
            &includes.explicit_spec_modules,
            &includes.explicit_specs,
        )
        .filter(|attrs| !attrs.is_empty());
        let extra_bpl = Self::validate_and_read_extra_bpl(
            module_env.env,
            loc,
            module_env.get_source_path(),
            &includes.extra_bpl,
        );
        (attrs, extra_bpl)
    }

    fn check_spec_only_scope(&mut self, func_env: &FunctionEnv, spec_only: &SpecOnlyAttr) {
        let env = func_env.module_env.env;
        // Only `extra_bpl` applies to functions; `include` is a module-level parameter.
        let extra_bpl = SpecIncludes {
            extra_bpl: spec_only.includes.extra_bpl.clone(),
            ..Default::default()
        };
        self.handle_function_includes(func_env, &extra_bpl);

        match &spec_only.role {
            Some(SpecOnlyRole::Axiom) => {
                self.axiom_functions.insert(func_env.get_qualified_id());
            }
            Some(SpecOnlyRole::LoopInvariant { target, label }) => {
                if let Some((module_env, fun_name)) =
                    Self::resolve_attr_target(func_env, target, "loop_inv target")
                {
                    self.process_loop_inv(func_env, &module_env, fun_name, *label);
                }
            }
            Some(SpecOnlyRole::Invariant { target }) => {
                if let Some((module_env, struct_name)) =
                    Self::resolve_attr_target(func_env, target, "inv_target")
                {
                    self.process_inv(func_env, &module_env, struct_name);
                }
            }
            None => {
                // The `type_inv` intrinsic ends in `_inv` but is not a datatype invariant.
                if func_env.get_qualified_id() == env.type_inv_qid() {
                    return;
                }
                if let Some(struct_name) = func_env.get_name_str().strip_suffix("_inv") {
                    self.process_inv(func_env, &func_env.module_env, struct_name.to_string());
                }
            }
        }
    }

    fn check_spec_scope(&mut self, func_env: &FunctionEnv, spec: &SpecAttr) {
        let env = func_env.module_env.env;
        let qid = func_env.get_qualified_id();
        self.handle_function_includes(func_env, &spec.includes);

        if Self::system_spec(&qid, env) {
            self.system_specs.insert(qid);
        }
        if let Some(opt) = &spec.boogie_opt {
            self.spec_boogie_options.insert(qid, opt.clone());
        }
        if let Some(timeout) = spec.timeout {
            self.spec_timeouts.insert(qid, timeout);
        }
        if let Some(run_on_value) = &spec.run_on {
            if VALID_RUN_ON_VALUES.contains(&run_on_value.as_str()) {
                self.spec_run_on.insert(qid, run_on_value.clone());
            } else if VALID_BACKEND_VALUES.contains(&run_on_value.as_str()) {
                env.diag(
                    Severity::Error,
                    &func_env.get_loc(),
                    &format!(
                        "\"{}\" is a verification backend, not a run location. \
                         Use #[ext(backend = b\"{}\")] to select the backend. \
                         Valid run_on values are: {}",
                        run_on_value,
                        run_on_value,
                        VALID_RUN_ON_VALUES.join(", ")
                    ),
                );
            } else {
                env.diag(
                    Severity::Error,
                    &func_env.get_loc(),
                    &format!(
                        "invalid run_on value \"{}\". Valid values are: {}",
                        run_on_value,
                        VALID_RUN_ON_VALUES.join(", ")
                    ),
                );
            }
        }
        if spec.no_opaque {
            self.omit_opaque_specs.insert(qid);
        }
        if spec.ignore_abort {
            self.ignore_aborts.insert(qid);
        }
        if let Some(skip_reason) = &spec.skip {
            if self.is_target(func_env) {
                self.skipped_specs.insert(qid, skip_reason.clone());
            }
        }

        if !self.is_target(func_env) || spec.skip.is_some() || (!spec.prove && !spec.focus) {
            self.no_verify_specs.insert(qid);
        } else {
            if spec.focus {
                if !self.allow_focus_attr {
                    env.diag(
                        Severity::Error,
                        &func_env.get_loc(),
                        "The 'focus' attribute is restricted in CI mode.",
                    );
                    return;
                }
                self.focus_specs.insert(qid);
            }
            self.target_specs.insert(qid);
        }

        if let Some(target) = &spec.target {
            if let Some(target_func_env) = Self::resolve_attr_function(func_env, target, "target") {
                self.process_spec(func_env, &target_func_env);
            }
            return;
        }

        let target_func_env_opt = func_env
            .get_name_str()
            .strip_suffix("_spec")
            .and_then(|name| {
                func_env
                    .module_env
                    .find_function(func_env.symbol_pool().make(name))
            });
        match target_func_env_opt {
            Some(target_func_env) => {
                self.process_spec(func_env, &target_func_env);
            }
            None => {
                // scenario specs either ignore aborts or do not have any asserts
                if !spec.ignore_abort
                    && func_env
                        .get_called_functions()
                        .iter()
                        .any(|f| *f == env.asserts_qid())
                {
                    env.diag(
                        Severity::Error,
                        &func_env.get_loc(),
                        "Scenario specs either ignore aborts or do not have any asserts.",
                    );
                    return;
                }
                self.scenario_specs.insert(qid);
            }
        }
    }

    fn collect_spec_backend(&mut self, func_env: &FunctionEnv) {
        let Some(KnownAttribute::External(ExternalAttribute { attrs })) = func_env
            .get_toplevel_attributes()
            .get_(&AttributeKind_::External)
            .map(|attr| &attr.value)
        else {
            return;
        };

        for (_, _, entry) in attrs {
            let ExternalAttributeEntry_::Assigned(name, value) = &entry.value else {
                continue;
            };
            if name.value.as_str() != "backend" {
                continue;
            }
            let ExternalAttributeValue_::Value(value) = &value.value else {
                func_env.module_env.env.diag(
                    Severity::Error,
                    &func_env.module_env.env.to_loc(&entry.loc),
                    "backend must be a byte string: b\"lean\", b\"boogie\", or b\"both\"",
                );
                continue;
            };
            let bytes = match &value.value {
                Value_::Bytearray(bytes) | Value_::InferredString(bytes) => bytes,
                _ => {
                    func_env.module_env.env.diag(
                        Severity::Error,
                        &func_env.module_env.env.to_loc(&entry.loc),
                        "backend must be a byte string: b\"lean\", b\"boogie\", or b\"both\"",
                    );
                    continue;
                }
            };
            let Ok(backend) = std::str::from_utf8(bytes) else {
                func_env.module_env.env.diag(
                    Severity::Error,
                    &func_env.module_env.env.to_loc(&entry.loc),
                    "backend must be valid UTF-8",
                );
                continue;
            };
            let backend = match backend {
                "lean" => SpecBackend::Lean,
                "boogie" => SpecBackend::Boogie,
                "both" => SpecBackend::Both,
                other if VALID_RUN_ON_VALUES.contains(&other) => {
                    func_env.module_env.env.diag(
                        Severity::Error,
                        &func_env.module_env.env.to_loc(&entry.loc),
                        &format!(
                            "\"{}\" is a run location, not a verification backend. \
                             Use #[spec(prove, run_on = b\"{}\")] to select where \
                             verification runs. Valid backend values are: {}",
                            other,
                            other,
                            VALID_BACKEND_VALUES.join(", ")
                        ),
                    );
                    continue;
                }
                other => {
                    func_env.module_env.env.diag(
                        Severity::Error,
                        &func_env.module_env.env.to_loc(&entry.loc),
                        &format!(
                            "invalid backend value \"{}\". Valid values are: {}",
                            other,
                            VALID_BACKEND_VALUES.join(", ")
                        ),
                    );
                    continue;
                }
            };
            self.spec_backend
                .insert(func_env.get_qualified_id(), backend);
        }
    }

    pub fn select_backend(mut self, backend: SpecBackend) -> Self {
        let excluded: Vec<_> = self
            .target_specs
            .iter()
            .copied()
            .filter(|qid| {
                let owner = self.backend_for(qid);
                !owner.includes(backend)
                    // Lean must translate Boogie-owned specs in order to emit
                    // their correctness faces as explicit trusted axioms.
                    && !(backend == SpecBackend::Lean && owner == SpecBackend::Boogie)
            })
            .collect();
        for qid in excluded {
            self.target_specs.remove(&qid);
            self.focus_specs.remove(&qid);
            self.target_no_abort_check_functions.remove(&qid);
            self.no_verify_specs.insert(qid);
            self.backend_excluded_specs.insert(qid);
        }
        if backend == SpecBackend::Boogie {
            // A pure function owned by another backend has no definition here.
            // Keep it in `pure_functions` so call sites still resolve to its
            // `$pure` name, but declare it uninterpreted: same arguments give
            // the same value and nothing else is assumed about it. Its no-abort
            // obligation belongs to the owning backend too.
            let foreign: Vec<_> = self
                .pure_functions
                .iter()
                .copied()
                .filter(|qid| !self.backend_for(qid).includes(backend))
                .collect();
            for qid in foreign {
                self.backend_uninterpreted_functions.insert(qid);
                self.globally_uninterpreted_functions.insert(qid);
                self.target_no_abort_check_functions.remove(&qid);
            }
        }
        self
    }

    pub fn backend_for(&self, qid: &QualifiedId<FunId>) -> SpecBackend {
        self.spec_backend
            .get(qid)
            .copied()
            .unwrap_or(SpecBackend::Both)
    }

    /// Report specs verified on `backend` that depend on definitions owned by a
    /// different one. Two shapes, two severities:
    ///
    /// * ERROR -- the spec's own conditions reach a function pinned elsewhere:
    ///   a foreign `#[ext(pure)]` helper, or a native modelled only there. Here
    ///   it is uninterpreted, so the condition mentioning it carries no content
    ///   and the spec silently proves less than it reads.
    /// * WARNING -- the target's body calls a function whose own spec is pinned
    ///   elsewhere. Only that one summary is missing, which weakens the proof
    ///   rather than voiding it, and is often deliberate.
    pub fn check_backend_mixing(&self, env: &GlobalEnv, backend: SpecBackend) {
        for spec in &self.target_specs {
            if self.is_system_spec(spec) {
                continue;
            }
            let spec_env = env.get_function(*spec);
            let target = self.find_target_spec(spec);

            for foreign in
                self.foreign_condition_deps(env, spec_env.get_qualified_id(), target, backend)
            {
                let owner = self.backend_for(&foreign);
                env.diag(
                    Severity::Error,
                    &spec_env.get_loc(),
                    &format!(
                        "spec {} uses {}-owned {}; pin it with #[ext(backend=b\"{}\")] \
                         or remove the dependency",
                        spec_env.get_full_name_str(),
                        owner.name(),
                        env.get_function(foreign).get_full_name_str(),
                        owner.name(),
                    ),
                );
            }

            let Some(target) = target else {
                continue;
            };
            for (fun, foreign_spec) in self.foreign_summary_deps(env, target) {
                env.diag(
                    Severity::Warning,
                    &spec_env.get_loc(),
                    &format!(
                        "spec {} calls {}, whose spec {} is {}-owned; its summary is \
                         not available here",
                        spec_env.get_full_name_str(),
                        env.get_function(fun).get_full_name_str(),
                        env.get_function(foreign_spec).get_full_name_str(),
                        self.backend_for(&foreign_spec).name(),
                    ),
                );
            }
        }
    }

    /// Functions reachable from a spec's conditions -- its body minus the call
    /// to the target -- whose definition belongs to another backend.
    fn foreign_condition_deps(
        &self,
        env: &GlobalEnv,
        spec: QualifiedId<FunId>,
        target: Option<QualifiedId<FunId>>,
        backend: SpecBackend,
    ) -> BTreeSet<QualifiedId<FunId>> {
        let mut foreign = BTreeSet::new();
        let mut seen = BTreeSet::new();
        let mut queue: Vec<_> = env
            .get_function(spec)
            .get_called_functions()
            .into_iter()
            .collect();
        while let Some(qid) = queue.pop() {
            if Some(qid) == target || self.is_spec(&qid) || !seen.insert(qid) {
                continue;
            }
            if !self.backend_for(&qid).includes(backend) {
                foreign.insert(qid);
                continue;
            }
            queue.extend(env.get_function(qid).get_called_functions());
        }
        foreign
    }

    /// Functions the target reaches whose own spec is owned by another backend,
    /// paired with that spec. A function carrying a spec is not descended into:
    /// its summary stands in for the body.
    fn foreign_summary_deps(
        &self,
        env: &GlobalEnv,
        target: QualifiedId<FunId>,
    ) -> BTreeSet<(QualifiedId<FunId>, QualifiedId<FunId>)> {
        let mut foreign = BTreeSet::new();
        let mut seen = BTreeSet::new();
        let mut queue: Vec<_> = env
            .get_function(target)
            .get_called_functions()
            .into_iter()
            .collect();
        while let Some(qid) = queue.pop() {
            if !seen.insert(qid) {
                continue;
            }
            if let Some(specs) = self.all_specs.get(&qid) {
                for spec in specs {
                    if self.backend_excluded_specs.contains(spec) {
                        foreign.insert((qid, *spec));
                    }
                }
                continue;
            }
            queue.extend(env.get_function(qid).get_called_functions());
        }
        foreign
    }

    fn check_abort_check_scope(&mut self, func_env: &FunctionEnv) {
        let flags = get_ext_flags(func_env.get_toplevel_attributes());
        if flags.no_abort {
            self.abort_check_functions
                .insert(func_env.get_qualified_id());
            if self.is_target(func_env) {
                self.target_no_abort_check_functions
                    .insert(func_env.get_qualified_id());
            }
        }
        if flags.pure {
            self.pure_functions.insert(func_env.get_qualified_id());
            if self.is_target(func_env) {
                self.target_no_abort_check_functions
                    .insert(func_env.get_qualified_id());
            }
        }
        if flags.uninterpreted {
            if !flags.pure {
                let env = func_env.module_env.env;
                env.diag(
                    Severity::Error,
                    &func_env.get_loc(),
                    &format!(
                        "#[ext(uninterpreted)] on '{}' requires #[ext(pure)]",
                        func_env.get_full_name_str(),
                    ),
                );
            } else {
                self.globally_uninterpreted_functions
                    .insert(func_env.get_qualified_id());
            }
        }
    }

    fn check_uninterpreted_scope(&mut self, func_env: &FunctionEnv, spec: &SpecAttr) {
        let env = func_env.module_env.env;
        let qid = func_env.get_qualified_id();
        for module_access in &spec.uninterpreted {
            let Some(target) =
                Self::resolve_attr_function(func_env, module_access, "uninterpreted target")
            else {
                continue;
            };
            // Validate that the target is a pure function or a known native function
            let target_qid = target.get_qualified_id();
            if !self.pure_functions.contains(&target_qid)
                && !env.should_be_used_as_func(&target_qid)
            {
                env.diag(
                    Severity::Error,
                    &func_env.get_loc(),
                    &format!(
                        "uninterpreted target '{}' must be marked with #[ext(pure)]",
                        target.get_full_name_str(),
                    ),
                );
                continue;
            }
            self.spec_uninterpreted_functions
                .entry(qid)
                .or_default()
                .insert(target_qid);
        }

        for module_access in &spec.interpreted {
            let Some(target) =
                Self::resolve_attr_function(func_env, module_access, "interpreted target")
            else {
                continue;
            };
            // Validate that the target is globally uninterpreted
            let target_qid = target.get_qualified_id();
            if !self.globally_uninterpreted_functions.contains(&target_qid) {
                env.diag(
                    Severity::Error,
                    &func_env.get_loc(),
                    &format!(
                        "interpreted target '{}' must be marked with #[ext(uninterpreted)]",
                        target.get_full_name_str(),
                    ),
                );
                continue;
            }
            self.spec_interpreted_functions
                .entry(qid)
                .or_default()
                .insert(target_qid);
        }
    }

    pub fn is_spec(&self, func_id: &QualifiedId<FunId>) -> bool {
        self.target_specs.contains(func_id) || self.no_verify_specs.contains(func_id)
    }

    pub fn get_specs(&self, func_id: &QualifiedId<FunId>) -> Option<BTreeSet<QualifiedId<FunId>>> {
        self.all_specs.get(func_id).cloned()
    }

    pub fn find_target_spec(&self, spec_id: &QualifiedId<FunId>) -> Option<QualifiedId<FunId>> {
        for (target_id, specs) in &self.all_specs {
            if specs.contains(spec_id) {
                return Some(*target_id);
            }
        }
        None
    }

    pub fn find_datatype_inv(
        &self,
        fun_id: &QualifiedId<FunId>,
    ) -> Option<QualifiedId<DatatypeId>> {
        for (struct_id, funs) in &self.all_datatypes_invs {
            if funs.contains(fun_id) {
                return Some(*struct_id);
            }
        }
        None
    }

    fn system_spec(qid: &QualifiedId<FunId>, env: &GlobalEnv) -> bool {
        let func_env = env.get_function(*qid);
        let module_env = &func_env.module_env;
        if func_env.is_target() && !module_env.is_target() {
            // A package wrote it in an `extend module` of the prover's module: it is that package's.
            return false;
        }
        if module_env.get_name().addr() == &0u16.into() {
            let module_name = module_env
                .get_name()
                .name()
                .display(env.symbol_pool())
                .to_string();
            if GlobalEnv::SPECS_MODULES_NAMES.contains(&module_name.as_str()) {
                return true;
            }
        }
        false
    }

    pub fn is_system_spec(&self, qid: &QualifiedId<FunId>) -> bool {
        self.system_specs.contains(qid)
    }

    pub fn is_target(&self, func_env: &FunctionEnv) -> bool {
        func_env.is_target() && self.filter.is_targeted(func_env)
    }

    fn handle_explicit_spec_attributes(
        module_env: &ModuleEnv,
        explicit_spec_modules: &Vec<Spanned<ModuleIdent_>>,
        explicit_specs: &Vec<Spanned<ModuleAccess_>>,
    ) -> Option<BTreeSet<ModuleExternalSpecAttribute>> {
        let mut result: BTreeSet<ModuleExternalSpecAttribute> = BTreeSet::new();

        for mi in explicit_spec_modules {
            let name = ModuleName::from_address_bytes_and_name(
                mi.value.address.into_addr_bytes(),
                module_env
                    .env
                    .symbol_pool()
                    .make(&mi.value.module.to_string()),
            );
            if let Some(module) = module_env.env.find_module(&name) {
                result.insert(ModuleExternalSpecAttribute::Module(module.get_id()));
            } else {
                module_env.env.diag(
                    Severity::Error,
                    &module_env.get_loc(),
                    &format!(
                        "Error parsing module path in explicit_spec_module '{}'",
                        module_env.get_full_name_str()
                    ),
                );
                return None;
            }
        }

        for ms in explicit_specs {
            match Self::parse_module_access(ms, module_env) {
                Some((module_name, fun_name)) => {
                    let Some(target_module_env) = module_env.env.find_module(&module_name) else {
                        module_env.env.diag(
                            Severity::Error,
                            &module_env.get_loc(),
                            &format!(
                                "included spec module not found for path '{}'",
                                module_name.display(module_env.env.symbol_pool())
                            ),
                        );
                        return None;
                    };
                    if let Some(func_env) = target_module_env
                        .find_function(module_env.env.symbol_pool().make(&fun_name))
                    {
                        result.insert(ModuleExternalSpecAttribute::Function(
                            func_env.get_qualified_id(),
                        ));
                    } else {
                        module_env.env.diag(
                            Severity::Error,
                            &module_env.get_loc(),
                            &format!(
                                "Function '{}' not found in module '{}'",
                                fun_name,
                                target_module_env.get_full_name_str(),
                            ),
                        );
                        return None;
                    }
                }
                None => {
                    module_env.env.diag(
                        Severity::Error,
                        &module_env.get_loc(),
                        &format!(
                            "Error parsing module path in explicit_spec '{}'",
                            module_env.get_full_name_str()
                        ),
                    );
                    return None;
                }
            }
        }

        Some(result)
    }

    fn validate_and_read_extra_bpl(
        env: &GlobalEnv,
        loc: &move_model::model::Loc,
        source_path: &std::ffi::OsStr,
        extra_bpl: &Vec<String>,
    ) -> Option<String> {
        let mut contents = Vec::new();
        for path_str in extra_bpl {
            let extra_path = Path::new(path_str);

            if extra_path.extension().map_or(true, |ext| ext != "bpl") {
                env.diag(
                    Severity::Error,
                    loc,
                    &format!("extra_bpl path must have .bpl extension: '{}'", path_str),
                );
                continue;
            }

            let resolved_path = if extra_path.is_absolute() {
                extra_path.to_path_buf()
            } else {
                Path::new(source_path)
                    .parent()
                    .map(|p| p.join(extra_path))
                    .unwrap_or_else(|| extra_path.to_path_buf())
            };

            if !resolved_path.exists() {
                env.diag(
                    Severity::Error,
                    loc,
                    &format!(
                        "extra_bpl path does not exist: '{}' (resolved to '{}')",
                        path_str,
                        resolved_path.display()
                    ),
                );
                continue;
            }

            match fs::read_to_string(&resolved_path) {
                Ok(content) => contents.push(content),
                Err(err) => {
                    env.diag(
                        Severity::Error,
                        loc,
                        &format!(
                            "failed to read extra_bpl file '{}': {}",
                            resolved_path.display(),
                            err
                        ),
                    );
                }
            }
        }
        if contents.is_empty() {
            None
        } else {
            Some(contents.join("\n"))
        }
    }

    pub fn is_belongs_to_module_explicit_specs(
        &mut self,
        module_env: &ModuleEnv,
        qid: QualifiedId<FunId>,
    ) -> bool {
        if let Some(external_attrs) = self.module_external_attributes.get(&module_env.get_id()) {
            external_attrs.contains(&ModuleExternalSpecAttribute::Module(qid.module_id))
                || external_attrs.contains(&ModuleExternalSpecAttribute::Function(qid))
        } else {
            false
        }
    }

    pub fn is_belongs_to_function_explicit_specs(
        &mut self,
        func_env: &FunctionEnv,
        qid: QualifiedId<FunId>,
    ) -> bool {
        if let Some(external_attrs) = self
            .function_external_attributes
            .get(&func_env.get_qualified_id())
        {
            external_attrs.contains(&ModuleExternalSpecAttribute::Module(qid.module_id))
                || external_attrs.contains(&ModuleExternalSpecAttribute::Function(qid))
        } else {
            false
        }
    }

    pub fn has_specs(&self) -> bool {
        (self.target_specs.len() + self.no_verify_specs.len() - self.system_specs.len()) > 0
    }

    pub fn target_no_abort_check_functions(&self) -> &BTreeSet<QualifiedId<FunId>> {
        &self.target_no_abort_check_functions
    }

    pub fn has_focus_specs(&self) -> bool {
        !self.focus_specs.is_empty()
    }

    pub fn ignores_aborts(&self, func_id: &QualifiedId<FunId>) -> bool {
        self.ignore_aborts.contains(func_id)
    }

    pub fn is_verified_spec(&self, func_id: &QualifiedId<FunId>) -> bool {
        self.target_specs.contains(func_id)
    }

    pub fn has_spec_boogie_options(&self) -> bool {
        !self.spec_boogie_options.is_empty()
    }

    pub fn target_modules(&self) -> BTreeSet<ModuleId> {
        self.target_specs.iter().map(|qid| qid.module_id).collect()
    }

    pub fn spec_abort_check_verify_modules(&self) -> BTreeSet<ModuleId> {
        self.no_verify_specs
            .iter()
            .filter(|qid| !self.is_system_spec(*qid) && !self.backend_excluded_specs.contains(*qid))
            .map(|qid| qid.module_id)
            .collect()
    }

    pub fn target_specs(&self) -> &BTreeSet<QualifiedId<FunId>> {
        &self.target_specs
    }

    pub fn no_verify_specs(&self) -> &BTreeSet<QualifiedId<FunId>> {
        &self.no_verify_specs
    }

    pub fn abort_check_functions(&self) -> &BTreeSet<QualifiedId<FunId>> {
        &self.abort_check_functions
    }

    pub fn pure_functions(&self) -> &BTreeSet<QualifiedId<FunId>> {
        &self.pure_functions
    }

    pub fn pure_callees(&self) -> &BTreeSet<QualifiedId<FunId>> {
        &self.pure_callees
    }

    pub fn add_pure_callee(&mut self, id: QualifiedId<FunId>) {
        self.pure_callees.insert(id);
    }

    pub fn axiom_functions(&self) -> &BTreeSet<QualifiedId<FunId>> {
        &self.axiom_functions
    }

    pub fn skipped_specs(&self) -> &BTreeMap<QualifiedId<FunId>, String> {
        &self.skipped_specs
    }

    pub fn ignore_aborts(&self) -> &BTreeSet<QualifiedId<FunId>> {
        &self.ignore_aborts
    }

    pub fn omit_opaque_specs(&self) -> &BTreeSet<QualifiedId<FunId>> {
        &self.omit_opaque_specs
    }

    pub fn scenario_specs(&self) -> &BTreeSet<QualifiedId<FunId>> {
        &self.scenario_specs
    }

    pub fn spec_boogie_options(&self) -> &BTreeMap<QualifiedId<FunId>, String> {
        &self.spec_boogie_options
    }

    pub fn spec_timeouts(&self) -> &BTreeMap<QualifiedId<FunId>, u64> {
        &self.spec_timeouts
    }

    pub fn spec_run_on(&self) -> &BTreeMap<QualifiedId<FunId>, String> {
        &self.spec_run_on
    }

    /// Specs explicitly assigned to the Boogie backend. A Lean run renders
    /// their correctness obligations as trusted axioms so other Lean proofs
    /// can compose with contracts established by Boogie.
    pub fn boogie_backend_specs(&self) -> BTreeSet<QualifiedId<FunId>> {
        self.spec_backend
            .iter()
            .filter(|(_, backend)| **backend == SpecBackend::Boogie)
            .map(|(qid, _)| *qid)
            .collect()
    }

    pub fn loop_invariant_candidates(
        &self,
    ) -> &BTreeMap<QualifiedId<FunId>, Vec<(QualifiedId<FunId>, usize)>> {
        &self.loop_invariant_candidates
    }

    pub fn get_module_extra_bpl(&self, module_id: &ModuleId) -> Option<&String> {
        self.module_extra_bpl.get(module_id)
    }

    pub fn get_function_extra_bpl(&self, func_id: &QualifiedId<FunId>) -> Option<&String> {
        self.function_extra_bpl.get(func_id)
    }

    pub fn prelude_extra_exists(&self) -> bool {
        self.prelude_extra_exists
    }

    pub fn get_uninterpreted_functions(
        &self,
        spec_id: &QualifiedId<FunId>,
    ) -> Option<&BTreeSet<QualifiedId<FunId>>> {
        self.spec_uninterpreted_functions.get(spec_id)
    }

    pub fn is_uninterpreted_for_spec(
        &self,
        spec_id: &QualifiedId<FunId>,
        callee_id: &QualifiedId<FunId>,
    ) -> bool {
        if self
            .spec_interpreted_functions
            .get(spec_id)
            .map_or(false, |set| set.contains(callee_id))
        {
            return false;
        }
        if self.globally_uninterpreted_functions.contains(callee_id) {
            return true;
        }
        self.spec_uninterpreted_functions
            .get(spec_id)
            .map_or(false, |set| set.contains(callee_id))
    }

    pub fn is_globally_uninterpreted(&self, func_id: &QualifiedId<FunId>) -> bool {
        self.globally_uninterpreted_functions.contains(func_id)
    }

    pub fn globally_uninterpreted_functions(&self) -> &BTreeSet<QualifiedId<FunId>> {
        &self.globally_uninterpreted_functions
    }

    pub fn is_backend_uninterpreted(&self, func_id: &QualifiedId<FunId>) -> bool {
        self.backend_uninterpreted_functions.contains(func_id)
    }

    pub fn backend_uninterpreted_functions(&self) -> &BTreeSet<QualifiedId<FunId>> {
        &self.backend_uninterpreted_functions
    }

    pub fn spec_uninterpreted_functions(
        &self,
    ) -> &BTreeMap<QualifiedId<FunId>, BTreeSet<QualifiedId<FunId>>> {
        &self.spec_uninterpreted_functions
    }
}
