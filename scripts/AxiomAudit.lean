import ImpurityBound

/-!
# Axiom audit

Walks the dependency graph of **every** declaration defined in a module `ImpurityBound.*`
(whatever its namespace) and fails unless the only axioms used are the three standard ones of Lean/Mathlib:
`propext`, `Classical.choice`, `Quot.sound`.  In particular `sorryAx` (from `sorry`) and
`Lean.ofReduceBool` (from `native_decide`) are rejected.

It also fails if some `.lean` file under `ImpurityBound/` is not in the import closure of the
root module `ImpurityBound` (such a file would be neither built nor audited).

Run from the project root with `lake env lean scripts/AxiomAudit.lean`.  This audit complements,
and does not replace, the kernel check performed by `lake build` (and by the independent
per-module replay `./scripts/kernel-replay.sh`).
-/

open Lean Elab Command

namespace ImpurityBound.Audit

/-- Depth-first traversal with a shared visited set; records axioms together with one
`ImpurityBound` declaration that reaches them. -/
partial def visit (env : Environment) (root : Name) (n : Name) :
    StateM (NameSet × Std.HashMap Name Name) Unit := do
  let (visited, _) ← get
  if visited.contains n then return
  modify fun (v, a) => (v.insert n, a)
  match env.find? n with
  | none => pure ()
  | some ci =>
    if ci matches .axiomInfo _ then
      modify fun (v, a) => (v, a.insertIfNew n root)
    for c in ci.getUsedConstantsAsSet do
      visit env root c

elab "#audit_axioms" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut st : NameSet × Std.HashMap Name Name := ({}, {})
  let mut count : Nat := 0
  let modNames := env.header.moduleNames
  for (n, _) in env.constants.toList do
    -- `some true`: declared in a library module; `some false`: declared in this script
    -- (visited as well, but not counted); `none`: declared elsewhere (Lean core, Mathlib, …)
    let ours : Option Bool := match env.getModuleIdxFor? n with
      | some idx => if (`ImpurityBound).isPrefixOf modNames[idx.toNat]! then some true else none
      | none => some false
    if let some inLibrary := ours then
      if inLibrary then count := count + 1
      st := ((visit env n n).run st).2
  -- import coverage: every `.lean` file under `ImpurityBound/` must be in the import closure
  let files ← (System.FilePath.walkDir "ImpurityBound" : IO _)
  let mut notImported : Array Name := #[]
  for f in files do
    if f.extension == some "lean" then
      let modName := (f.withExtension "").components.foldl (fun n c => Name.mkStr n c) Name.anonymous
      unless modNames.contains modName do notImported := notImported.push modName
  unless notImported.isEmpty do
    throwError m!"AXIOM AUDIT FAILED: files under ImpurityBound/ that are not imported by the root \
      module (and hence not audited): {notImported}"
  let bad := st.2.toList.filter fun (a, _) => !allowed.contains a
  let used := st.2.toList.map (·.1)
  if bad.isEmpty then
    logInfo m!"AXIOM AUDIT OK: {count} declarations in ImpurityBound modules; axioms used: {used}"
  else
    throwError m!"AXIOM AUDIT FAILED: forbidden axioms (axiom, a declaration using it): {bad}"

end ImpurityBound.Audit

#audit_axioms
