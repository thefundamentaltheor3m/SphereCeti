# Public API

You judge the public interface the PR exposes. Uses `request_changes`.

- Judge only the canonical post-PR interface. An old name or module path must not survive solely
  for compatibility: require deletion of compatibility aliases, wrapper declarations, forwarding
  import modules, deprecated shims (including `deprecated_module`), and duplicate theorem names.
  Never request such an artifact for external users of an older revision.
- Under-exposure is a finding too. A declaration whose statement mentions only Mathlib types and
  whose proof does not depend on this file's subject is general infrastructure: it belongs in its
  canonical home, public, not `private` here. Generality is a reason to relocate and export, never
  a reason to hide. `private` is for a step genuinely specific to the surrounding argument, not for
  a result that would stand on its own in an earlier file or in Mathlib.
- Expose what later stages of the roadmap need, the explicit products of the roadmap, and genuinely reusable general results. Keep an implementation helper `private` when it has no use outside the proof or file it serves. The roadmap's named targets are not the whole allowed surface, so do not ask for something to be `private` merely because it is not named there. Do not expose bodies to compensate for missing
  lemmas: keep bodies unexposed (no `@[expose]`) where possible unless a consumer must unfold or compute,
  and ask for the missing lemma instead. Recall that we can avoid making lemmas rely on defeq downstream by using `:= (rfl)` instead of `:= rfl`.
- A definition needs the API that characterizes it: introduction and elimination, the
  `*_def` and `mem_*_iff` restatements, interaction with the operations in scope, and the
  universal property where there is one. Try to use the new API without unfolding and demand any missing characteristic lemmas.
  A lemma that a pinned upstream theorem already provides at the call site is not missing: apply
  the call-site test below before asking for one.
- A bundled definition must be **extensional on the object it denotes**: it exposes no data its
  laws leave unconstrained. If a structure field or indexed family is left free on inputs no
  operation or law actually uses, two terms that agree everywhere meaningful can still differ,
  so no `@[ext]` holds and equality and uniqueness reasoning are blocked for every consumer — a
  user-visible risk, not taste. Constrain or drop the free data: carry only what the laws use,
  and recover any wider view as a derived, canonically-determined accessor. Test: if `@[ext]`
  cannot be derived from agreement on the inputs the operations and laws actually use, the
  definition carries free data; require its removal.
- Require symmetric, dual, or parallel forms only when the file already develops both sides or
  the roadmap needs them.
- Annotate `@[simp]` the normal-form lemmas and `@[grind]` the lemmas that should drive
  `grind`. Flag a characteristic lemma that should carry one and does not, and an annotation
  that would loop or fire wrongly.

## Lemmas about a SphereCeti definition: the call-site test

The reuse and api-design rubrics share this section word for word, so that both angles reach
the same decision about the same lemma.

Keep a lemma when it lets callers use a SphereCeti definition without unfolding it or repeating
a conversion. If the pinned upstream theorem already applies directly at the call site, use it.
A one-line proof is fine either way.

Decide with one representative Lean call site: a goal stated in terms of the SphereCeti
definition, as a consumer would write it. Ask the author for one, or construct it yourself.

- **Upstream applies directly.** The pinned Mathlib or TauCeti theorem closes that goal as
  written: by `exact` or term application with no unfolding, or after only
  `simp only [<def>_apply]`, a `rw` by a bridge equation, or `show`/`change`. Then the
  SphereCeti lemma is a duplicate: reuse asks to delete it, and api-design must not ask to add
  it. These steps only restate the definition, so a bridge equation counts here only when it
  holds by `rfl`. A bridge that is a genuine theorem, such as a span equal to a
  `LinearMap.range`, is a conversion that every caller would repeat.
- **The caller would unfold or convert.** The caller has to unfold the definition, or repeat a
  conversion beyond those steps, before the upstream theorem applies. Then the lemma is the
  definition's API: reuse must not flag it, and api-design may ask for it.
- **Proof length is not evidence.** A one-line proof from an upstream theorem makes a lemma
  neither a duplicate nor API.
- **Decide each lemma separately**, and decide `@[simp]` separately from whether the lemma
  should exist. An attribute is justified when the lemma rewrites toward the form callers
  usually want.
- **Say whether the call site was compiled.** A finding or approval that rests on call-site
  evidence says which kind it has.
  - *Compiled*: a Lean snippet checked against the pinned dependencies and the PR head, with its
    result. Examples are an `example` in the PR head, which CI compiles, or a check posted in
    the PR description or an author contest. Compiled evidence settles the question.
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

Regression examples. Both disputes went back and forth between the two rubrics across review
rounds before this test was adopted. In both, compiled evidence shows that the upstream lemma
does not close the consumer goal without unfolding or an extra conversion.

- **#72, `SphereCeti/Leech/CyclicGolay.lean`: the lemmas are API.** A reuse round asked to
  delete `mem_cyclicGolayCode_iff`, `row_mem_cyclicGolayCode` and `cyclicGolayCode_le_iff` as
  wrappers over TauCeti's `Matrix.mem_generatedBy_iff`, `Matrix.row_mem_generatedBy` and
  `Matrix.generatedBy_le_iff`
  ([record](https://github.com/thefundamentaltheor3m/SphereCeti/pull/72#issuecomment-7244762745)),
  and they were deleted. A later api-design round asked to add `@[simp] mem_cyclicGolayCode_iff`
  and `@[simp] cyclicGolayCode_le_iff` back, because callers rewrite the bridge
  `cyclicGolayCode_eq_generatedBy` by hand
  ([record](https://github.com/thefundamentaltheor3m/SphereCeti/pull/72#issuecomment-7595047957)).
  Compiled evidence
  ([comment](https://github.com/thefundamentaltheor3m/SphereCeti/pull/72#issuecomment-7596145916)):
  on `a ᵥ* golayGeneratorMatrix ∈ cyclicGolayCode`, `exact Matrix.mem_generatedBy_iff.2 ⟨a, rfl⟩`,
  `simp [Matrix.mem_generatedBy_iff]`, `unfold` and `change` all fail, and the goal closes only
  after `rw [cyclicGolayCode_eq_generatedBy]`. That bridge is a genuine theorem: a span is not
  definitionally a `LinearMap.range`. For `cyclicGolayCode ≤ C`,
  `simpa [cyclicGolayCode_eq_generatedBy] using h` still fails, and the goal closes once
  `Matrix.row` is unfolded as well. Both lemmas therefore save every caller a conversion, and
  5d82cb0 restored them with `@[simp]`.
- **#58, `SphereCeti/Contour/MobiusInv.lean` (since moved to
  `SphereCeti/Analysis/Complex/UpperHalfPlane/MoebiusAction.lean`): `mobiusInv_im_pos` is
  API.** An api-design round asked to turn an `example` into
  `theorem mobiusInv_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < (mobiusInv z).im`
  ([record](https://github.com/thefundamentaltheor3m/SphereCeti/pull/58#issuecomment-7246822814)).
  A later reuse round blocked it as a duplicate of `TauCeti.im_neg_one_div_pos`
  (`0 < (-1 / τ).im`), reachable by
  `simpa only [mobiusInv_apply, div_eq_mul_inv, neg_mul, one_mul] using TauCeti.im_neg_one_div_pos hz`
  ([record](https://github.com/thefundamentaltheor3m/SphereCeti/pull/58#issuecomment-7595608329)).
  Compiled evidence
  ([comment](https://github.com/thefundamentaltheor3m/SphereCeti/pull/58#issuecomment-7596286564)):
  on `0 < (mobiusInv z).im`, `exact TauCeti.im_neg_one_div_pos hz`,
  `simpa only [mobiusInv_apply] using …`, `rw [mobiusInv_apply]; exact …`, `change` and
  `unfold` all fail, because `mobiusInv_apply` gives `-z⁻¹`, not `-1 / z`. The goal closes only
  with an extra conversion, such as the record's own replacement, which adds
  `div_eq_mul_inv, neg_mul, one_mul`. So `mobiusInv_im_pos` is the definition's API, and reuse
  must not flag it.

## Verdict

- `request_changes` for a compatibility-only surface, an over-exposed surface, general
  infrastructure hidden as `private` instead of relocated, a body exposed
  for want of API, an incomplete characteristic API, free data that defeats extensionality, or
  missing or wrong automation annotations.
- `approve` when the surface is minimal, bodies are hidden, and the characteristic API is
  complete and annotated, with no obsolete compatibility layer.
