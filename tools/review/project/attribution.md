# Attribution

Does the PR credit what it drew on? Uses `request_changes`, and may `block` when required
credit is clearly absent.

- Credit sources proactively. Formal: vendored Mathlib PR material, copied or closely adapted
  formalizations, and the central declarations a construction follows (not every Mathlib
  dependency, which every proof has). Informal: the paper, textbook, blueprint, notes, or
  Zulip discussion the work follows.
- Check the diff against its stated sources, and watch for laundering: similarity in theorem
  order, notation, or proof plan to an identifiable source is enough to require credit, even
  with no text copied.
- Do not invent attribution requirements for routine work that draws on nothing in
  particular.

## SphereCeti's provenance rules

`approved/CONTRIBUTING.md` (Provenance) and `approved/PROVENANCE.md` set what credit must say.

- **Adapted code** must identify the source repository, the exact commit, and the source path, in
  the code it adapts (usually the module docstring). The likely sources are listed in
  `approved/PROVENANCE.md`: Sphere-Packing-Lean (the semantic baseline and its material to
  preserve, the `gauss2` branch, PR #420), TauCeti and Mathlib. A repository or branch name
  without a commit and path is not enough. Compare suspicious passages with those sources when
  they are available.
- **Results formalized from the literature** cite their mathematical source (paper or book) in the
  module docstring. `PROVENANCE.md` section 6 lists the source papers for the main theorems.
- **SphereCeti's own roadmap** (`README.md`, `MIGRATION.md`, and the `SphereCetiRoadmap/`
  modules, including `Suggested.lean` targets and the `Pinned.lean` model): credit the roadmap
  target in the PR description. A module-docstring citation to the roadmap is optional; neither
  require one nor ask for one to be removed. This covers only the roadmap documents: when a
  proof follows Sphere-Packing-Lean's actual formalization, or a paper behind a target, credit
  that source as above.

## Verdict

- `block` when the PR vendors or closely follows identifiable existing work (a Mathlib PR, a
  paper, a prior formalization) with no credit.
- `request_changes` when a central, non-obvious source is named in the description but not the
  code, is clearly followed but unnamed, or is adapted code credited without its exact commit
  and path. For SphereCeti's own roadmap, a link to the target in the PR description is enough.
- `approve` when the work credits its central formal and informal sources.
