import LeanProofs.Problems.CompactnessLikeResolvability
import Lean.Util.CollectAxioms

open Lean
open LeanProofs.CompactnessLikeResolvability
open LeanProofs.CompactnessLikeResolvability.ExtensionFormula
open LeanProofs.CompactnessLikeResolvability.ExtensionFormula.BoundedFormula

/- Audit all constants in the compiled module, including helpers
which have no explicit #print axioms command in the source. -/
run_cmd do
  let env ← getEnv
  for mod in #[`LeanProofs.ArticleSupport, `LeanProofs.Problems.CompactnessLikeResolvability] do
    let some idx := env.getModuleIdx? mod | throwError "Module missing: {mod}"
    let cs := env.header.moduleData[idx.toNat]!.constants
    let allowed := #[`propext, `Classical.choice, `Quot.sound]
    let mut thms : Nat := 0
    let mut used : Array Name := #[]
    for c in cs do
      if c.isAxiom then throwError "Axiom in target module: {c.name}"
      if c.isTheorem then thms := thms + 1
      let deps ← collectAxioms c.name
      for ax in deps do
        unless allowed.contains ax do
          throwError "Unexpected dependency {ax} in {c.name}"
        unless used.contains ax do used := used.push ax
    logInfo m!"PASS {mod} | constants {cs.size} | theorem constants {thms} | axioms {used}"



/- Trace local declarations reachable from the main and supporting types. Repeat with
theorem bodies included. The separate kernel audit also checks imported axioms. -/
set_option maxHeartbeats 50000000 in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `LeanProofs.Problems.CompactnessLikeResolvability
    | throwError "Missing article module"
  let registered : Array Name := #[
    `LeanProofs.CompactnessLikeResolvability.ClassicalInputs.ClassicalShelahRegular,
    `LeanProofs.CompactnessLikeResolvability.ClassicalInputs.ClassicalShelahSingular,
    `LeanProofs.CompactnessLikeResolvability.ClassicalInputs.ClassicalShelahJumps,
    `LeanProofs.CompactnessLikeResolvability.ClassicalInputs.ClassicalCovVsPp,
    `LeanProofs.CompactnessLikeResolvability.ExtensionFormula.BoundedFormula.ClassicalCountableFnCC,
    `LeanProofs.CompactnessLikeResolvability.ExtensionFormula.BoundedFormula.ClassicalInfiniteSquare,
    `LeanProofs.CompactnessLikeResolvability.ExtensionFormula.BoundedFormula.ClassicalRealField,
    `LeanProofs.CompactnessLikeResolvability.ExtensionFormula.BoundedFormula.ClassicalRealFieldProof,
    `LeanProofs.CompactnessLikeResolvability.ExtensionFormula.BoundedFormula.ClassicalBagariaMagidor,
    `LeanProofs.CompactnessLikeResolvability.ExtensionFormula.BoundedFormula.ClassicalBagariaMagidorProof,
    `LeanProofs.CompactnessLikeResolvability.ExtensionFormula.BoundedFormula.ClassicalLipinSubmaximal,
    `LeanProofs.CompactnessLikeResolvability.ExtensionFormula.BoundedFormula.ClassicalLipinProof]
  let targets : Array Name := #[
    `LeanProofs.CompactnessLikeResolvability.ClassicalInputs.article_theorem_1_1,
    `LeanProofs.CompactnessLikeResolvability.ClassicalInputs.tychonoff_pseudocompact_continuum,
    `LeanProofs.CompactnessLikeResolvability.ExtensionFormula.BoundedFormula.article_theorem_1_2,
    `LeanProofs.CompactnessLikeResolvability.cofinal_resolvability_of_equal_dispersion,
    `LeanProofs.CompactnessLikeResolvability.maximal_resolvability_GCH,
    `LeanProofs.CompactnessLikeResolvability.ExtensionFormula.BoundedFormula.article_model_transfer,
    `LeanProofs.CompactnessLikeResolvability.ExtensionFormula.BoundedFormula.section_six_corollary,
    `LeanProofs.CompactnessLikeResolvability.article_theorem_1_3,
    `LeanProofs.CompactnessLikeResolvability.article_localcf,
    `LeanProofs.CompactnessLikeResolvability.article_zfccases,
    `LeanProofs.CompactnessLikeResolvability.article_localsingular,
    `LeanProofs.CompactnessLikeResolvability.article_local_obstruction,
    `LeanProofs.CompactnessLikeResolvability.article_of_local_singular,
    `LeanProofs.CompactnessLikeResolvability.article_theorem_1_4,
    `LeanProofs.CompactnessLikeResolvability.article_max_lower_bound,
    `LeanProofs.CompactnessLikeResolvability.article_counterexample_constraints,
    `LeanProofs.CompactnessLikeResolvability.article_glue,
    `LeanProofs.CompactnessLikeResolvability.article_elementarydispersion,
    `LeanProofs.CompactnessLikeResolvability.article_global_zfccases,
    `LeanProofs.CompactnessLikeResolvability.article_countably_compact_continuum,
    `LeanProofs.CompactnessLikeResolvability.article_closurerank,
    `LeanProofs.CompactnessLikeResolvability.article_monotone,
    `LeanProofs.CompactnessLikeResolvability.article_order,
    `LeanProofs.CompactnessLikeResolvability.article_witness,
    `LeanProofs.CompactnessLikeResolvability.article_sync]
  let expected : Array (Array Name) := #[
    registered.extract 0 4, registered.extract 0 4,
    #[registered[7]!,registered[9]!,registered[11]!], #[], #[],
    #[registered[7]!,registered[9]!,registered[11]!],
    #[registered[7]!,registered[9]!,registered[11]!],
    #[], #[], #[], #[], #[], #[], #[], registered.extract 0 4, registered.extract 0 4, #[], #[], #[], registered.extract 0 4, #[], #[], #[], #[], #[]]
  unless targets.size == expected.size do throwError "Incomplete input table"
  for i in [:targets.size] do
    let n := targets[i]!
    let some (.thmInfo th) := env.checked.get.find? n | throwError "Missing theorem {n}"
    let direct := th.type.getUsedConstants
    let refs := registered.filter fun a => direct.contains a
    unless refs == expected[i]! do throwError "Unexpected parameters in {n}: {refs}"
    logInfo m!"{n} | explicit parameters {refs}"
    for bodies in [false, true] do
      let mut todo : Array Name := #[n]
      let mut seen : NameSet := {}
      let mut visited : Nat := 0
      for _ in [:1000000] do
        let some a := todo.back? | break
        todo := todo.pop
        if seen.contains a then continue
        seen := seen.insert a
        if env.getModuleIdxFor? a != some idx then continue
        visited := visited + 1
        let some c := env.checked.get.find? a | throwError "Missing {a}"
        todo := todo ++ c.type.getUsedConstants
        match c with
        | .defnInfo v => todo := todo ++ v.value.getUsedConstants
        | .opaqueInfo v => todo := todo ++ v.value.getUsedConstants
        | .inductInfo v => todo := todo ++ v.ctors.toArray
        | .thmInfo v => if bodies then todo := todo ++ v.value.getUsedConstants
        | _ => pure ()
      unless todo.isEmpty do throwError "Traversal incomplete for {n}"
      let reached := registered.filter fun a => seen.contains a
      unless reached == refs do
        throwError "Unexpected references in {n}. Proofs enabled {bodies}: {reached}"
      logInfo m!"include proof bodies {bodies} | {visited} local constants | same registry entries"
  logInfo m!"PASS registered inputs for {targets.size} theorems including all four main results, subspaces and final reductions"

#check ClassicalInputs.article_theorem_1_1
#print axioms ClassicalInputs.article_theorem_1_1
#check article_theorem_1_2
#print axioms article_theorem_1_2
#check section_six_corollary
#print axioms section_six_corollary
#check article_theorem_1_3
#print axioms article_theorem_1_3
#check article_theorem_1_4
#print axioms article_theorem_1_4
#print ClassicalInputs.ClassicalShelahRegular
#print ClassicalInputs.ClassicalShelahSingular
#print ClassicalInputs.ClassicalShelahJumps
#print ClassicalInputs.ClassicalCovVsPp
#print ClassicalBagariaMagidorProof
#print ClassicalRealFieldProof
#print ClassicalLipinProof
#print MainSharpRelativeConsistency
