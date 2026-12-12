# Reuse and duplication

Pull requests must not duplicate existing material from Mathlib, TauCeti, or the SphereCeti
library itself, whether directly or via unnecessary thin wrappers. Whenever it is possible to reuse existing developments from Mathlib, it is essential to do so, and to ensure that new contributions make effective use of the Mathlib theory.

A new declaration that a located existing declaration directly replaces should result in a
`block` review; every other form of duplication below is `request_changes`.

## Detecting potential duplication

Run each of these searches. Choose relevant search terms and grep (under
`dependencies/mathlib/`, `dependencies/TauCeti/`, and the candidate library `code/SphereCeti/`)
to verify. These are the pinned revisions SphereCeti builds against.

- For each new declaration, search for an existing one with the same content.
  (Sometimes you'll find something with a different name than expected, or a variant that
  matches up to renaming, definitional unfolding, symmetry or duality, or an existing
  bridging lemma.)
- For each proof more than a few lines long, search for the goal, and for its key
  intermediate steps. Standard plumbing (image and preimage computations, `Finsupp` support
  arithmetic, `Fin` case bashes) almost always has a named lemma;
  keep searching until you find it or are confident it is absent.
- For each definition assembled from raw pieces, search for a library combinator that does
  the assembly (for example `Finsupp.ofSupportFinite` rather than `Finsupp.onFinset`
  plumbing).
- For each new block of code, grep the SphereCeti library and TauCeti for its distinctive
  identifiers or proof shape, to find near-clones that should be factored into a shared
  construction.
- Within the diff itself, look for private lemmas restating public ones up to defeq,
  composite lemmas that their component `@[simp]` lemmas already prove, and `∧`-bundles of
  existing lemmas.
- Treat compatibility-only aliases, wrapper declarations, forwarding import modules, deprecated
  shims, and duplicate theorem names as unnecessary duplication. The canonical replacement is
  the located existing API; require the compatibility artifact's deletion.

## What SphereCeti does not count as duplication

- **The roadmap modules.** `SphereCetiRoadmap/` (the `Suggested.lean` targets and the frozen
  `Pinned.lean` model) is a separate module class that library code may not import. A library
  theorem that proves a roadmap target, or a library definition the library needs in place of a
  roadmap one, does not duplicate the roadmap module. Judge duplication against Mathlib, TauCeti
  and the library only. Being a roadmap target does not exempt a declaration from that judgment.
- **Material missing from the pins.** Only the pinned revisions in `dependencies/` can be reused.
  A result that exists only in a later Mathlib or TauCeti is not available yet.
- **Staging for upstream.** A general lemma kept in the library because it belongs in Mathlib or
  TauCeti is fine when the PR description names its proposed destination, as `CONTRIBUTING.md`
  asks. Naming a destination explains placement; it does not establish novelty. Still check for
  an existing declaration in the SphereCeti library and in the pinned TauCeti and Mathlib.
- **A lemma that saves callers a conversion.** A lemma about a SphereCeti definition is that
  definition's API, not duplication, when without it callers would unfold the definition or
  repeat a conversion before an upstream theorem applies, even if its proof is one line. The
  call-site test below decides.

Redefining locally an object the pinned TauCeti revision already provides is a direct
replacement: `block`.

## Rejecting it

Every finding must name the located replacement and say exactly how to use it.
Name the existing lemmas you've found (and if necessary the one-liner showing how to use it).
If there are unnecessary duplications as public and private APIs, explain the overlaps.
Make sure that all assertions about duplication are backed up by explicit references based
on your grep searches; don't ask the author to search themselves.
Not every hit is a defect: Mathlib itself keeps per-type restatements of generic lemmas, and
a specialization with genuine consumers can earn its place. For a lemma about a SphereCeti
definition, the call-site test below decides.

## Lemmas about a SphereCeti definition: the call-site test

The reuse and api-design rubrics share this section word for word, so that both angles reach
the same decision about the same lemma.

Keep a lemma when it lets callers use a SphereCeti definition without unfolding it or repeating
a conversion. If the pinned upstream theorem already applies directly at the call site, use it.
A one-line proof is fine either way.

Decide with one representative Lean call site: a goal stated in terms of the SphereCeti
definition, as a consumer would write it. Ask the author for one, or construct it yourself.
Test it without the lemma under judgment; for a `@[simp]` lemma, exclude it with
`simp [-<lemma>]`.

- **Direct use.** The upstream theorem applies directly when one of these closes the consumer
  goal: `exact`, term application, or `simp`/`simpa using <upstream lemma>` with only the
  default simp set, naming no definition-specific lemma. Then the SphereCeti lemma is a
  duplicate: reuse asks to delete it, and api-design must not ask for it.
- **Conversion.** Otherwise the caller repeats a conversion, and the SphereCeti lemma that saves
  it is the definition's API: reuse must not flag it, and api-design may ask for it. Any caller
  step that names a definition-specific rewrite or unfolding is a conversion. That includes a
  bridge equation, the definition's `_apply` or `_def` lemma, `unfold`, `delta`, `change` and
  `show`, and a `simp only` list that adds such lemmas.
- **Simp-tagged definition lemmas.** If the definition's own `_apply` or bridge lemma is
  already `@[simp]`, plain `simp`/`simpa` uses it without naming it, so that use counts as
  direct.
- **Roadmap targets are not exempt.** That a lemma states a roadmap target exempts it from
  counting as a duplicate of the roadmap module, not from counting as a duplicate of dependency
  API. If the pinned upstream theorem applies directly, reuse asks to delete the library lemma
  all the same, and the roadmap target stays, connected by that direct use.
- **Proof length is not evidence.** A one-line proof from an upstream theorem makes a lemma
  neither a duplicate nor API.
- **Decide each lemma separately**, and decide `@[simp]` separately from whether the lemma
  should exist. An attribute is justified when the lemma rewrites toward the form callers
  usually want.
- **Say whether the call site was compiled.** A finding or approval that rests on call-site
  evidence says which kind it has.
  - *Compiled*: a Lean snippet checked against the pinned dependencies and the PR head, with its
    result. Examples are an `example` in a downstream module of the PR head, which CI compiles,
    or a snippet posted in the PR description or an author contest, where `fail_if_success`
    lines can record the direct attempts that fail. Compiled evidence settles the question.
  - *Compiled as a downstream module*: a compiled call site counts only when it is compiled
    as a downstream module: a file that begins with `module` and `public import`s the PR's
    module, as a consumer would. A plain-import file and code inside the defining module do
    not count. SphereCeti uses the Lean module system, so a plain `def` in a `module` that is
    not marked `@[expose]` cannot be unfolded by importing modules, yet both of those can see
    it, and the upstream lemma may wrongly appear to apply directly. Evidence from inside the
    defining module, such as "the lemma body already uses X", is not call-site evidence.
  - *Inspected only*: reading the source without compiling, which is all your read-only tools
    allow. This is weaker. It cannot override a compiled example in the PR discussion, and the
    finding must say that it was inspected only.
  - When the PR discussion you are given (the description, carried author contests, and the
    `example`s in the code) already contains a compiled call-site example, take it into
    account and cite it.
- **Cite the call site.** Every finding on either side gives the goal and the exact tactic or
  term that does, or does not, close it with the upstream theorem. A finding that reverses an
  earlier round's finding must quote that finding and show the call-site evidence. Earlier
  findings reach you through carried author contests and the PR description.

Regression examples. In all three, the two rubrics disagreed across review rounds. In #72 and
#119, compiled evidence shows that the upstream lemma does not close the consumer goal without an
extra conversion, so the lemmas are API; #119 also shows why the call site must be compiled as a
downstream module. #58 went the other way: the lemma was first kept as API after a comparison
with the wrong upstream lemma, and was then deleted as a duplicate.

- **#72, `SphereCeti/Leech/CyclicGolay.lean`: the lemmas are API.** A reuse round asked to
  delete `mem_cyclicGolayCode_iff`, `row_mem_cyclicGolayCode` and `cyclicGolayCode_le_iff` as
  wrappers over TauCeti's `Matrix.mem_generatedBy_iff`, `Matrix.row_mem_generatedBy` and
  `Matrix.generatedBy_le_iff`
  ([record](https://github.com/thefundamentaltheor3m/SphereCeti/pull/72#issuecomment-7244762745)),
  and they were deleted. A later api-design round asked to add `@[simp] mem_cyclicGolayCode_iff`
  and `@[simp] cyclicGolayCode_le_iff` back, because callers rewrite the bridge
  `cyclicGolayCode_eq_generatedBy` by hand
  ([record](https://github.com/thefundamentaltheor3m/SphereCeti/pull/72#issuecomment-7595047957)).
  Compiled evidence, a snippet checked against the PR head 5d82cb0
  ([comment](https://github.com/thefundamentaltheor3m/SphereCeti/pull/72#issuecomment-7596405019)):
  on `a ᵥ* golayGeneratorMatrix ∈ cyclicGolayCode`, `exact Matrix.mem_generatedBy_iff.2 ⟨a, rfl⟩`
  and `simp [-mem_cyclicGolayCode_iff, Matrix.mem_generatedBy_iff]` fail, and the goal needs
  `rw [cyclicGolayCode_eq_generatedBy]`. On `cyclicGolayCode ≤ C`,
  `exact Matrix.generatedBy_le_iff.2 h` fails, and the goal needs
  `rw [cyclicGolayCode_eq_generatedBy, Matrix.generatedBy_le_iff]`. The bridge is not
  `@[simp]`, and rewriting by it is a conversion, so both lemmas are API; 5d82cb0 restored them
  with `@[simp]`.
- **#119, `SphereCeti/Analysis/InnerProductSpace/PiL2.lean`: the lemmas are API, and only a
  downstream module shows it.** Api-design rounds asked for `S ⊆ S.periodicRepetition c` and
  for `S.periodicRepetition c ⊆ T ↔ S ⊆ T`
  ([record](https://github.com/thefundamentaltheor3m/SphereCeti/pull/119#issuecomment-7148914480),
  [record](https://github.com/thefundamentaltheor3m/SphereCeti/pull/119#issuecomment-7176615674)),
  which became `Set.subset_periodicRepetition` and `Set.periodicRepetition_subset_iff`, beside
  `Set.isLeast_periodicRepetition`. A later reuse round asked to delete all three as
  specializations of Mathlib's `Set.subset_add_left` and SphereCeti's
  `Set.add_addSubgroup_subset_iff` and `Set.isLeast_add_addSubgroup`, on the evidence that
  "their bodies ... already use these replacements"
  ([record](https://github.com/thefundamentaltheor3m/SphereCeti/pull/119#issuecomment-7646878132)).
  Those bodies are in the defining module, which can see the definition. So can a plain-import
  scratch file, and the direct attempts succeed there. But `Set.periodicRepetition` is a plain
  `def` in a `module`, not marked `@[expose]`. Compiled evidence, a downstream `module`
  that `public import`s `SphereCeti.Analysis.InnerProductSpace.PiL2`, checked against the PR
  head 1afa988
  ([comment](https://github.com/thefundamentaltheor3m/SphereCeti/pull/119#issuecomment-7647205007)):
  with `L` the submodule `c • span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)`, on
  `S ⊆ S.periodicRepetition c`, `exact Set.subset_add_left S (zero_mem L)` and
  `simpa using Set.subset_add_left S (zero_mem L)` fail with "definition is not exposed:
  `Set.periodicRepetition`", and so do the direct attempts for the other two lemmas. Each goal
  needs `rw [Set.periodicRepetition_def]`, a conversion. In #124, the consumer call
  `S.subset_periodicRepetition c s.2` fails with the same message when replaced by
  `Set.subset_add_left S (zero_mem _) s.2`. So the three lemmas are the definition's API, and
  reuse must not flag them.
- **#58, `SphereCeti/Contour/MobiusInv.lean` (moved to
  `SphereCeti/Analysis/Complex/UpperHalfPlane/MoebiusAction.lean` in 3ffaff2 and back in 36c1f85): `mobiusInv_im_pos` is a
  duplicate.** An api-design round asked to turn an `example` into
  `theorem mobiusInv_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (mobiusInv z).im`
  ([record](https://github.com/thefundamentaltheor3m/SphereCeti/pull/58#issuecomment-7246822814)).
  A later reuse round blocked it as a duplicate of `TauCeti.im_neg_one_div_pos`
  (`0 < (-1 / τ).im`), reachable by
  `simpa only [mobiusInv_apply, div_eq_mul_inv, neg_mul, one_mul] using TauCeti.im_neg_one_div_pos hz`
  ([record](https://github.com/thefundamentaltheor3m/SphereCeti/pull/58#issuecomment-7595608329)).
  A compiled snippet checked against the PR head 3ffaff2
  ([comment](https://github.com/thefundamentaltheor3m/SphereCeti/pull/58#issuecomment-7596404378))
  showed that on `0 < (mobiusInv z).im`, `simpa using TauCeti.im_neg_one_div_pos hz` fails even
  though `mobiusInv_apply` is `@[simp]`, because it gives `-z⁻¹`, not `-1 / z`. The goal also
  needs `div_eq_mul_inv`, and on that evidence 3ffaff2 kept the lemma as API. That reasoning was
  wrong: it compared against the wrong upstream lemma. TauCeti's `TauCeti.im_neg_inv_pos`
  (`0 < (-w⁻¹).im ↔ 0 < w.im`) already has the form `-z⁻¹`, and with `mobiusInv_apply`
  `@[simp]`, plain `simpa using TauCeti.im_neg_inv_pos.mpr hz` closes the consumer goal, which
  is direct use. A later reuse round asked to delete the lemma, noting that roadmap-target status
  does not exempt duplication of dependency API
  ([record](https://github.com/thefundamentaltheor3m/SphereCeti/pull/58#issuecomment-7653244569)),
  and 0e39301 deleted it
  ([comment](https://github.com/thefundamentaltheor3m/SphereCeti/pull/58#issuecomment-7653393239)).
  Compiled evidence, a downstream `module` that `public import`s
  `SphereCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction` and
  `TauCeti.Analysis.Complex.UpperHalfPlane.Topology`, checked against 0e39301: on
  `0 < (mobiusInv z).im`, `simpa using TauCeti.im_neg_inv_pos.mpr hz` succeeds, while
  `simpa [-mobiusInv_apply] using TauCeti.im_neg_inv_pos.mpr hz` fails, and so does
  `exact TauCeti.im_neg_inv_pos.mpr hz`, because `mobiusInv` is not exposed; one direct form is
  enough. So `mobiusInv_im_pos` is a duplicate: reuse asks to delete it, and api-design must not
  ask for it. The roadmap target `Suggested.Contour.mobiusInv_im_pos` stays, connectable by
  `simpa using TauCeti.im_neg_inv_pos.mpr hz`. The lesson: search the pins for the upstream
  statement closest in form to the consumer goal before concluding that a conversion is needed.

## Verdict

- `block` on a declaration an existing one directly replaces, including a local redefinition of
  an object the pinned TauCeti revision provides.
- `request_changes` for reprovable results, special cases, or parallel APIs, and for proofs,
  definitions, or scaffolding that re-derive what a located lemma, combinator, or earlier
  line already provides.
- `approve` when the PR adds genuinely new material and reuses existing API where it can.
