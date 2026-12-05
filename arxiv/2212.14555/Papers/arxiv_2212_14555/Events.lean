module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Max Sklar, "Relative Probability on Finite Outcome Spaces: A Systematic Examination of its
Axiomatization, Properties, and Applications", arXiv:2212.14555 (v1),
https://arxiv.org/abs/2212.14555. Original paper copyright (c) 2022 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2212_14555.Structure

/-!
# From Outcomes to Events (`arXiv:2212.14555v1`)

Formalization of Section 6 ("From Outcomes to Events") of Max Sklar, *Relative Probability on
Finite Outcome Spaces: A Systematic Examination of its Axiomatization, Properties, and
Applications* (`main.tex`, `arXiv:2212.14555v1`, lines 926–1021).

## Main declarations

- `RelProbFun.restrict`, `RelProbFun.totallyComparable_restrict`,
  `RelProbFun.exists_internalAnchor`, `RelProbFun.internalAnchor`: restriction of an RPF to a
  subset of outcomes and existence of internal anchors on every nonempty finite event.
- `RelProbFun.eventRatio`, `RelProbFun.exists_eventRatio_ne_wildcard`,
  `RelProbFun.eventRatio_eq_of_ne_wildcard`: event probability ratios relative to a reference
  outcome and uniqueness across all constraining reference outcomes.
- `RelProbFun.eventRPF`, `RelProbFun.eventRPF_totallyComparable`,
  `RelProbFun.eventRPF_eq_eventRatio_of_ne_wildcard`, `RelProbFun.eventRPF_matchedBy_eventRatio`,
  `RelProbFun.eventRPF_singleton`, `RelProbFun.eventRPF_ofPMF`: lifting a totally comparable RPF
  from outcomes to finite events (`Finset Ω`) while obeying the fundamental axioms.
- `RelProbFun.eventRPF_eq_sum_inv_sum`, `RelProbFun.eventRPF_empty_left`,
  `RelProbFun.eventRPF_empty_right`, `RelProbFun.eventRPF_univ_eq_anchorToPMF`: closed-form
  event formula, impossibility of the empty event relative to any nonempty event, and connection
  to absolute event probabilities.

## Source correspondence

- `main.tex` (`arXiv:2212.14555v1`, Section 6, lines 926–1021):
  - Internal anchors (`main.tex:953–956`): `RelProbFun.restrict`,
    `RelProbFun.exists_internalAnchor`, `RelProbFun.internalAnchor`.
  - `\label{def:event_comparison}` and `\label{eq:event_def_ratio_match}` (`main.tex:939–951`):
    `RelProbFun.eventRatio`, `RelProbFun.eventRPF`, `RelProbFun.eventRPF_matchedBy_eventRatio`.
  - `\label{event_def_proof_1}` and `\label{eq:relative_event_unique}` (`main.tex:963–988`):
    `RelProbFun.eventRatio_eq_of_ne_wildcard`.
  - `\label{event_def_proof_2}` (`main.tex:964, 989–992`): RPF axioms for `RelProbFun.eventRPF`
    and `RelProbFun.eventRPF_totallyComparable`.
  - Closed-form event formula (`main.tex:994–1008`): `RelProbFun.eventRPF_eq_sum_inv_sum`,
    `RelProbFun.eventRPF_univ_eq_anchorToPMF`.
  - `\label{thm:empty_event_impossible}` (`main.tex:1009–1020`): `RelProbFun.eventRPF_empty_left`
    and `RelProbFun.eventRPF_empty_right`.
  - Note on `RelProbFun.eventRPF_ofPMF`: when a totally comparable `PMF` vanishes at a unique
    outcome `z`, `pmfEventRatio Q {z} {z} = .wildcard` and `pmfEventRatio Q {z} ∅ = .wildcard`,
    whereas `(RelProbFun.ofPMF Q).eventRPF hQ` takes values `1` and `⊤` respectively; thus
    `(RelProbFun.ofPMF Q).eventRPF hQ e₁ e₂ :≅ pmfEventRatio Q e₁ e₂` holds unconditionally, and
    strict equality holds whenever `pmfEventProb Q e₁ ≠ 0 ∨ pmfEventProb Q e₂ ≠ 0`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_14555

open scoped ENNReal NNReal BigOperators

namespace RelProbFun

section InternalAnchors

variable {Ω : Type*}

/-! ### Restriction and Internal Anchors -/

/-- Restricts a relative probability function `P` on `Ω` to a subset `s : Set Ω`. -/
def restrict (P : RelProbFun Ω) (s : Set Ω) : RelProbFun s where
  toFun h₁ h₂ := P h₁.1 h₂.1
  id_axiom h := P.id_axiom h.1
  inv_axiom h₁ h₂ := P.inv_axiom h₁.1 h₂.1
  comp_axiom h₁ h₂ h₃ := P.comp_axiom h₁.1 h₂.1 h₃.1

/-- Pointwise evaluation formula for `RelProbFun.restrict`. -/
@[simp] theorem restrict_apply (P : RelProbFun Ω) (s : Set Ω) (h₁ h₂ : s) :
    P.restrict s h₁ h₂ = P h₁.1 h₂.1 := rfl

/-- Restriction preserves total comparability. -/
theorem totallyComparable_restrict {P : RelProbFun Ω} (hP : P.TotallyComparable) (s : Set Ω) :
    (P.restrict s).TotallyComparable :=
  fun h₁ h₂ ↦ hP h₁.1 h₂.1

/-- Possibility on `P.restrict s` agrees with possibility on `P`. -/
theorem possible_restrict_iff (P : RelProbFun Ω) (s : Set Ω) (h₁ h₂ : s) :
    (P.restrict s).Possible h₁ h₂ ↔ P.Possible h₁.1 h₂.1 := Iff.rfl

/-- An element `a : s` is an anchor of `P.restrict s` iff `a` is possible with respect to every
outcome in `s`. -/
theorem isAnchor_restrict_iff (P : RelProbFun Ω) (s : Set Ω) (a : s) :
    (P.restrict s).IsAnchor a ↔ ∀ h ∈ s, P.Possible a.1 h :=
  ⟨fun ha h hh ↦ ha ⟨h, hh⟩, fun ha ⟨h, hh⟩ ↦ ha h hh⟩

/-- Every nonempty finite set of outcomes in a totally comparable RPF contains an internal anchor:
an outcome `r ∈ s` that is possible with respect to every outcome in `s`. -/
theorem exists_internalAnchor (P : RelProbFun Ω) (hP : P.TotallyComparable) {s : Finset Ω}
    (hs : s.Nonempty) : ∃ r ∈ s, ∀ h ∈ s, P.Possible r h := by
  have : Finite (s : Set Ω) := s.finite_toSet
  obtain ⟨x, hx⟩ := hs
  have : Nonempty (s : Set Ω) := ⟨⟨x, hx⟩⟩
  obtain ⟨⟨r, hr⟩, hanc⟩ := totallyComparable_anchored (totallyComparable_restrict hP (s : Set Ω))
  exact ⟨r, hr, fun h hh ↦ hanc ⟨h, hh⟩⟩

/-- A chosen internal anchor for a nonempty finite event `s` under a totally comparable RPF. -/
noncomputable def internalAnchor (P : RelProbFun Ω) (hP : P.TotallyComparable) {s : Finset Ω}
    (hs : s.Nonempty) : Ω :=
  (P.exists_internalAnchor hP hs).choose

/-- `P.internalAnchor hP hs` belongs to `s`. -/
theorem internalAnchor_mem (P : RelProbFun Ω) (hP : P.TotallyComparable) {s : Finset Ω}
    (hs : s.Nonempty) : P.internalAnchor hP hs ∈ s :=
  (P.exists_internalAnchor hP hs).choose_spec.1

/-- `P.internalAnchor hP hs` is possible with respect to every outcome `h ∈ s`. -/
theorem internalAnchor_possible (P : RelProbFun Ω) (hP : P.TotallyComparable) {s : Finset Ω}
    (hs : s.Nonempty) {h : Ω} (hh : h ∈ s) : P.Possible (P.internalAnchor hP hs) h :=
  (P.exists_internalAnchor hP hs).choose_spec.2 h hh

/-- Every outcome `h ∈ s` has finite relative probability with respect to
`P.internalAnchor hP hs`. -/
theorem internalAnchor_lt_top (P : RelProbFun Ω) (hP : P.TotallyComparable) {s : Finset Ω}
    (hs : s.Nonempty) {h : Ω} (hh : h ∈ s) : P h (P.internalAnchor hP hs) < ⊤ :=
  (P.possible_iff_inv_lt_top _ h).mp (P.internalAnchor_possible hP hs hh)

end InternalAnchors

section EventRatios

variable {Ω : Type*}

/-! ### WildcardMagnitude Arithmetic Helpers -/

private theorem pos_of_ne_wildcard_of_ne_zero {x : WildcardMagnitude} (hw : x ≠ .wildcard)
    (hx : x ≠ 0) : 0 < x := by
  obtain ⟨y, rfl⟩ := (WildcardMagnitude.ne_wildcard_iff_exists_val x).mp hw
  rw [WildcardMagnitude.zero_lt_val]; exact Ne.bot_lt fun h ↦ hx (by simp [h])

private theorem eq_top_of_ne_wildcard_of_not_lt_top {x : WildcardMagnitude} (hw : x ≠ .wildcard)
    (h : ¬ x < ⊤) : x = ⊤ := by
  obtain ⟨y, rfl⟩ := (WildcardMagnitude.ne_wildcard_iff_exists_val x).mp hw
  rw [WildcardMagnitude.val_lt_top, not_lt_top_iff] at h; rw [h, WildcardMagnitude.val_top]

private theorem div_ne_wildcard_of_lt_top {a b : WildcardMagnitude} (ha : a < ⊤) (hb : b < ⊤)
    (hne : a ≠ 0 ∨ b ≠ 0) : a / b ≠ .wildcard := by
  rw [ne_eq, WildcardMagnitude.div_eq_wildcard_iff]
  rintro (h | h | ⟨h1, h2⟩ | ⟨h1, _⟩)
  · exact WildcardMagnitude.ne_wildcard_of_lt_top ha h
  · exact WildcardMagnitude.ne_wildcard_of_lt_top hb h
  · rcases hne with h | h <;> exact h (by assumption)
  · exact ha.ne h1

private theorem div_top_of_lt_top {x : WildcardMagnitude} (hx : x < ⊤) : x / ⊤ = 0 := by
  obtain ⟨a, rfl, ha⟩ := (WildcardMagnitude.lt_top_iff_exists_val x).mp hx
  rw [WildcardMagnitude.div_eq_mul_inv, WildcardMagnitude.inv_top,
    ← WildcardMagnitude.val_zero, WildcardMagnitude.val_mul_val_of_ne (by simp [ha.ne]),
    mul_zero, WildcardMagnitude.val_zero]

private theorem zero_div_of_ne_wildcard_of_ne_zero {y : WildcardMagnitude} (hyw : y ≠ .wildcard)
    (hy0 : y ≠ 0) : 0 / y = 0 := by
  obtain ⟨b, rfl⟩ := (WildcardMagnitude.ne_wildcard_iff_exists_val y).mp hyw
  have hb0 : b ≠ 0 := fun hb ↦ hy0 (by simp [hb])
  rw [WildcardMagnitude.div_eq_mul_inv, WildcardMagnitude.inv_val,
    ← WildcardMagnitude.val_zero,
    WildcardMagnitude.val_mul_val_of_ne (by simp [ENNReal.inv_eq_top, hb0]),
    zero_mul, WildcardMagnitude.val_zero]

private theorem top_div_of_lt_top {y : WildcardMagnitude} (hy : y < ⊤) : ⊤ / y = ⊤ := by
  obtain ⟨b, rfl, hb⟩ := (WildcardMagnitude.lt_top_iff_exists_val y).mp hy
  rw [WildcardMagnitude.div_eq_mul_inv, WildcardMagnitude.inv_val,
    ← WildcardMagnitude.val_top,
    WildcardMagnitude.val_mul_val_of_ne (by simp [ENNReal.inv_eq_zero, hb.ne]),
    ENNReal.top_mul (ENNReal.inv_ne_zero.mpr hb.ne), WildcardMagnitude.val_top]

private theorem div_zero_of_ne_wildcard_of_ne_zero {x : WildcardMagnitude} (hxw : x ≠ .wildcard)
    (hx0 : x ≠ 0) : x / 0 = ⊤ := by
  obtain ⟨a, rfl⟩ := (WildcardMagnitude.ne_wildcard_iff_exists_val x).mp hxw
  have ha0 : a ≠ 0 := fun ha ↦ hx0 (by simp [ha])
  rw [WildcardMagnitude.div_eq_mul_inv, WildcardMagnitude.inv_zero,
    ← WildcardMagnitude.val_top, WildcardMagnitude.val_mul_val_of_ne (by simp [ha0]),
    ENNReal.mul_top ha0, WildcardMagnitude.val_top]

private theorem finset_sum_eq_top_of_mem_top {ι : Type*} {s : Finset ι}
    {f : ι → WildcardMagnitude} (hw : ∀ i ∈ s, f i ≠ .wildcard) {a : ι} (ha : a ∈ s)
    (ht : f a = ⊤) : ∑ i ∈ s, f i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s f ha, ht]
  have hnw : ∑ i ∈ s.erase a, f i ≠ .wildcard :=
    (WildcardMagnitude.finset_sum_ne_wildcard_iff _ _).mpr fun i hi ↦
      hw i (Finset.mem_of_mem_erase hi)
  obtain ⟨y, hy⟩ := (WildcardMagnitude.ne_wildcard_iff_exists_val _).mp hnw
  rw [hy, ← WildcardMagnitude.val_top, WildcardMagnitude.val_add_val, top_add,
    WildcardMagnitude.val_top]

private theorem zero_matchedBy_mul_zero (m : WildcardMagnitude) :
    (0 : WildcardMagnitude) :≅ m * 0 := by
  cases m with
  | wildcard => simp
  | val x =>
    rcases eq_or_ne x ⊤ with rfl | hxt
    · simp
    · rw [← WildcardMagnitude.val_zero,
        WildcardMagnitude.val_mul_val_of_ne (by simp [hxt]), mul_zero,
        WildcardMagnitude.val_zero]

private theorem top_matchedBy_top_mul (m : WildcardMagnitude) :
    (⊤ : WildcardMagnitude) :≅ ⊤ * m := by
  cases m with
  | wildcard => simp
  | val x =>
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · rw [← WildcardMagnitude.val_top,
        WildcardMagnitude.val_mul_val_of_ne (by simp [hx0]), ENNReal.top_mul hx0,
        WildcardMagnitude.val_top]

private theorem inv_eq_mul_inv_mul_of_pos_of_lt_top (m : WildcardMagnitude)
    {c : WildcardMagnitude} (hc0 : 0 < c) (hct : c < ⊤) : m⁻¹ = (m * c)⁻¹ * c := by
  rw [WildcardMagnitude.mul_inv, mul_assoc,
    WildcardMagnitude.inv_mul_cancel_of_pos_of_lt_top hc0 hct, mul_one]

/-! ### Event Ratios and Consistency Across Reference Outcomes -/

/-- Event ratio of `e₁` relative to `e₂` with respect to reference outcome `r`, given by
`(∑ h₁ ∈ e₁, P h₁ r) / (∑ h₂ ∈ e₂, P h₂ r)`. -/
noncomputable def eventRatio (P : RelProbFun Ω) (e₁ e₂ : Finset Ω) (r : Ω) :
    WildcardMagnitude :=
  (∑ h₁ ∈ e₁, P h₁ r) / (∑ h₂ ∈ e₂, P h₂ r)

/-- Unfolding formula for `RelProbFun.eventRatio`. -/
theorem eventRatio_def (P : RelProbFun Ω) (e₁ e₂ : Finset Ω) (r : Ω) :
    P.eventRatio e₁ e₂ r = (∑ h₁ ∈ e₁, P h₁ r) / (∑ h₂ ∈ e₂, P h₂ r) := rfl

/-- Swapping the two events in `RelProbFun.eventRatio` inverts the ratio. -/
theorem eventRatio_inv (P : RelProbFun Ω) (e₁ e₂ : Finset Ω) (r : Ω) :
    P.eventRatio e₁ e₂ r = (P.eventRatio e₂ e₁ r)⁻¹ := (inv_div _ _).symm

/-- On two empty events, `eventRatio` evaluates to `.wildcard`. -/
@[simp] theorem eventRatio_empty_empty (P : RelProbFun Ω) (r : Ω) :
    P.eventRatio ∅ ∅ r = .wildcard := by
  simp [eventRatio]

/-- On singleton events `{h₁}` and `{h₂}`, `eventRatio` reduces to `P h₁ r / P h₂ r`. -/
theorem eventRatio_singleton (P : RelProbFun Ω) (h₁ h₂ r : Ω) :
    P.eventRatio {h₁} {h₂} r = P h₁ r / P h₂ r := by
  simp [eventRatio]

private theorem eventRatio_ne_wildcard_of_possible (P : RelProbFun Ω) {e₁ e₂ : Finset Ω} {r : Ω}
    (hr : r ∈ e₁ ∨ r ∈ e₂) (hp1 : ∀ h₁ ∈ e₁, P.Possible r h₁)
    (hp2 : ∀ h₂ ∈ e₂, P.Possible r h₂) : P.eventRatio e₁ e₂ r ≠ .wildcard := by
  have hlt1 : (∑ h₁ ∈ e₁, P h₁ r) < ⊤ :=
    (WildcardMagnitude.finset_sum_lt_top_iff _ _).mpr fun h₁ hh₁ ↦
      (P.possible_iff_inv_lt_top r h₁).mp (hp1 h₁ hh₁)
  have hlt2 : (∑ h₂ ∈ e₂, P h₂ r) < ⊤ :=
    (WildcardMagnitude.finset_sum_lt_top_iff _ _).mpr fun h₂ hh₂ ↦
      (P.possible_iff_inv_lt_top r h₂).mp (hp2 h₂ hh₂)
  apply div_ne_wildcard_of_lt_top hlt1 hlt2
  rcases hr with hr1 | hr2
  · exact Or.inl (WildcardMagnitude.finset_sum_ne_zero_of_mem_one
      (f := fun h₁ ↦ P h₁ r) hr1 (P.id_axiom r))
  · exact Or.inr (WildcardMagnitude.finset_sum_ne_zero_of_mem_one
      (f := fun h₂ ↦ P h₂ r) hr2 (P.id_axiom r))

/-- Whenever `e₁` and `e₂` are not both empty under a totally comparable RPF `P`, some outcome
`r ∈ e₁ ∪ e₂` yields a non-wildcard `eventRatio P e₁ e₂ r`. -/
theorem exists_eventRatio_ne_wildcard (P : RelProbFun Ω) (hP : P.TotallyComparable)
    {e₁ e₂ : Finset Ω} (hne : e₁.Nonempty ∨ e₂.Nonempty) :
    ∃ r : Ω, (r ∈ e₁ ∨ r ∈ e₂) ∧ P.eventRatio e₁ e₂ r ≠ .wildcard := by
  classical
  have hs : (e₁ ∪ e₂).Nonempty := by
    rcases hne with h1 | h2
    · exact h1.mono Finset.subset_union_left
    · exact h2.mono Finset.subset_union_right
  refine ⟨P.internalAnchor hP hs, Finset.mem_union.mp (P.internalAnchor_mem hP hs), ?_⟩
  exact eventRatio_ne_wildcard_of_possible P (Finset.mem_union.mp (P.internalAnchor_mem hP hs))
    (fun h₁ hh₁ ↦ P.internalAnchor_possible hP hs (Finset.mem_union_left e₂ hh₁))
    (fun h₂ hh₂ ↦ P.internalAnchor_possible hP hs (Finset.mem_union_right e₁ hh₂))

private theorem sum_eq_zero_of_lt_top_of_eq_zero (P : RelProbFun Ω) {e : Finset Ω} {r₁ r₂ : Ω}
    (hr : P r₁ r₂ = 0) (hlt : (∑ h ∈ e, P h r₁) < ⊤) : ∑ h ∈ e, P h r₂ = 0 := by
  have hpt : ∀ h ∈ e, P h r₁ < ⊤ := (WildcardMagnitude.finset_sum_lt_top_iff _ _).mp hlt
  have hz : ∀ h ∈ e, P h r₂ = 0 := fun h hh ↦ by
    obtain ⟨x, hx, hxt⟩ := (WildcardMagnitude.lt_top_iff_exists_val _).mp (hpt h hh)
    have hmul : P h r₁ * P r₁ r₂ = 0 := by
      rw [hx, hr, ← WildcardMagnitude.val_zero,
        WildcardMagnitude.val_mul_val_of_ne (by simp [hxt.ne]), mul_zero,
        WildcardMagnitude.val_zero]
    exact (P.eq_mul_of_ne_wildcard (hmul ▸ WildcardMagnitude.zero_ne_wildcard)).trans hmul
  exact (WildcardMagnitude.finset_sum_eq_zero_iff _ _).mpr hz

private theorem eventRatio_eq_of_eq_zero (P : RelProbFun Ω) (hP : P.TotallyComparable)
    {e₁ e₂ : Finset Ω} {r₁ r₂ : Ω} (hr0 : P r₁ r₂ = 0)
    (h1 : P.eventRatio e₁ e₂ r₁ ≠ .wildcard) (h2 : P.eventRatio e₁ e₂ r₂ ≠ .wildcard) :
    P.eventRatio e₁ e₂ r₁ = P.eventRatio e₁ e₂ r₂ := by
  have hnw : ∀ e : Finset Ω, ∀ r : Ω, (∑ h ∈ e, P h r) ≠ .wildcard := fun e r ↦
    (WildcardMagnitude.finset_sum_ne_wildcard_iff _ _).mpr fun h _ ↦ hP h r
  have hd1 := h1; have hd2 := h2
  rw [eventRatio_def, ne_eq, WildcardMagnitude.div_eq_wildcard_iff] at hd1 hd2
  by_cases hlt1 : (∑ h₁ ∈ e₁, P h₁ r₁) < ⊤
  · by_cases hlt2 : (∑ h₂ ∈ e₂, P h₂ r₁) < ⊤
    · exfalso; apply hd2; right; right; left
      exact ⟨sum_eq_zero_of_lt_top_of_eq_zero P hr0 hlt1,
        sum_eq_zero_of_lt_top_of_eq_zero P hr0 hlt2⟩
    · have htop2 : ∑ h₂ ∈ e₂, P h₂ r₁ = ⊤ := eq_top_of_ne_wildcard_of_not_lt_top (hnw e₂ r₁) hlt2
      have hz1' : ∑ h₁ ∈ e₁, P h₁ r₂ = 0 := sum_eq_zero_of_lt_top_of_eq_zero P hr0 hlt1
      have hne2' : ∑ h₂ ∈ e₂, P h₂ r₂ ≠ 0 := fun hz ↦ hd2 (Or.inr (Or.inr (Or.inl ⟨hz1', hz⟩)))
      rw [eventRatio_def, eventRatio_def, htop2, div_top_of_lt_top hlt1, hz1',
        zero_div_of_ne_wildcard_of_ne_zero (hnw e₂ r₂) hne2']
  · have htop1 : ∑ h₁ ∈ e₁, P h₁ r₁ = ⊤ := eq_top_of_ne_wildcard_of_not_lt_top (hnw e₁ r₁) hlt1
    have hlt2 : (∑ h₂ ∈ e₂, P h₂ r₁) < ⊤ := by
      by_contra hnot
      exact hd1 (Or.inr (Or.inr (Or.inr
        ⟨htop1, eq_top_of_ne_wildcard_of_not_lt_top (hnw e₂ r₁) hnot⟩)))
    have hz2' : ∑ h₂ ∈ e₂, P h₂ r₂ = 0 := sum_eq_zero_of_lt_top_of_eq_zero P hr0 hlt2
    have hne1' : ∑ h₁ ∈ e₁, P h₁ r₂ ≠ 0 := fun hz ↦ hd2 (Or.inr (Or.inr (Or.inl ⟨hz, hz2'⟩)))
    rw [eventRatio_def, eventRatio_def, htop1, top_div_of_lt_top hlt2, hz2',
      div_zero_of_ne_wildcard_of_ne_zero (hnw e₁ r₂) hne1']

/-- Any two reference outcomes yielding non-wildcard event ratios for `(e₁, e₂)` under a
totally comparable RPF give the exact same ratio. -/
theorem eventRatio_eq_of_ne_wildcard (P : RelProbFun Ω) (hP : P.TotallyComparable)
    {e₁ e₂ : Finset Ω} {r₁ r₂ : Ω} (h1 : P.eventRatio e₁ e₂ r₁ ≠ .wildcard)
    (h2 : P.eventRatio e₁ e₂ r₂ ≠ .wildcard) :
    P.eventRatio e₁ e₂ r₁ = P.eventRatio e₁ e₂ r₂ := by
  obtain ⟨c, hc⟩ := (WildcardMagnitude.ne_wildcard_iff_exists_val _).mp (hP r₁ r₂)
  rcases eq_or_ne c 0 with rfl | hc0
  · exact eventRatio_eq_of_eq_zero P hP (by simpa using hc) h1 h2
  · rcases eq_or_ne c ⊤ with rfl | hct
    · have hr21 : P r₂ r₁ = 0 := (P.eq_top_iff_symm_eq_zero r₁ r₂).mp (by simpa using hc)
      exact (eventRatio_eq_of_eq_zero P hP hr21 h2 h1).symm
    · have hcpos : (0 : WildcardMagnitude) < P r₁ r₂ := by
        rw [hc, WildcardMagnitude.zero_lt_val]; exact hc0.bot_lt
      have hclt : P r₁ r₂ < ⊤ := by
        rw [hc, WildcardMagnitude.val_lt_top]; exact hct.lt_top
      have hpt : ∀ h : Ω, P h r₂ = P h r₁ * P r₁ r₂ := fun h ↦ by
        apply P.eq_mul_of_ne_wildcard
        rw [ne_eq, WildcardMagnitude.mul_eq_wildcard_iff]
        rintro (hw | hw | ⟨_, htop⟩ | ⟨_, hz⟩)
        · exact hP h r₁ hw
        · exact hP r₁ r₂ hw
        · exact hclt.ne htop
        · exact hcpos.ne' hz
      have hsum : ∀ e : Finset Ω, ∑ h ∈ e, P h r₂ = (∑ h ∈ e, P h r₁) * P r₁ r₂ := fun e ↦ by
        rw [WildcardMagnitude.finset_sum_mul_of_pos_of_lt_top e _ hcpos hclt]
        exact Finset.sum_congr rfl fun h _ ↦ hpt h
      rw [eventRatio_def, eventRatio_def, hsum e₁, hsum e₂,
        WildcardMagnitude.mul_div_mul_cancel_of_pos_of_lt_top _ _ hcpos hclt]

end EventRatios

section EventRPF

variable {Ω : Type*}

/-! ### The Event Relative Probability Function -/

private theorem eventRPF_id_of_spec (P : RelProbFun Ω) (hP : P.TotallyComparable)
    (f : Finset Ω → Finset Ω → WildcardMagnitude) (hf0 : f ∅ ∅ = 1)
    (hf1 : ∀ {e₁ e₂ : Finset Ω} {r : Ω},
      P.eventRatio e₁ e₂ r ≠ .wildcard → f e₁ e₂ = P.eventRatio e₁ e₂ r)
    (e : Finset Ω) : f e e = 1 := by
  by_cases he : e.Nonempty
  · let r := P.internalAnchor hP he
    have hlt : (∑ h ∈ e, P h r) < ⊤ :=
      (WildcardMagnitude.finset_sum_lt_top_iff _ _).mpr fun h hh ↦
        P.internalAnchor_lt_top hP he hh
    have hne0 : (∑ h ∈ e, P h r) ≠ 0 :=
      WildcardMagnitude.finset_sum_ne_zero_of_mem_one
        (f := fun h ↦ P h r) (P.internalAnchor_mem hP he) (P.id_axiom r)
    have hpos : (0 : WildcardMagnitude) < ∑ h ∈ e, P h r :=
      pos_of_ne_wildcard_of_ne_zero (WildcardMagnitude.ne_wildcard_of_lt_top hlt) hne0
    have hrat : P.eventRatio e e r = 1 := by
      rw [eventRatio_def, WildcardMagnitude.div_eq_mul_inv]
      exact WildcardMagnitude.mul_inv_cancel_of_pos_of_lt_top hpos hlt
    rw [hf1 (hrat ▸ WildcardMagnitude.one_ne_wildcard), hrat]
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, hf0]

private theorem eventRPF_inv_of_spec (P : RelProbFun Ω) (hP : P.TotallyComparable)
    (f : Finset Ω → Finset Ω → WildcardMagnitude) (hf0 : f ∅ ∅ = 1)
    (hf1 : ∀ {e₁ e₂ : Finset Ω} {r : Ω},
      P.eventRatio e₁ e₂ r ≠ .wildcard → f e₁ e₂ = P.eventRatio e₁ e₂ r)
    (e₁ e₂ : Finset Ω) : f e₁ e₂ = (f e₂ e₁)⁻¹ := by
  by_cases hne : e₁.Nonempty ∨ e₂.Nonempty
  · obtain ⟨r, _, hr⟩ := P.exists_eventRatio_ne_wildcard hP hne
    have hr' : P.eventRatio e₂ e₁ r ≠ .wildcard := by
      rw [P.eventRatio_inv e₂ e₁ r, ne_eq, WildcardMagnitude.inv_eq_wildcard_iff]
      exact hr
    rw [hf1 hr, hf1 hr', ← P.eventRatio_inv e₁ e₂ r]
  · push Not at hne
    rw [hne.1, hne.2, hf0, WildcardMagnitude.inv_one]

private theorem eventRPF_comp_of_spec (P : RelProbFun Ω) (hP : P.TotallyComparable)
    (f : Finset Ω → Finset Ω → WildcardMagnitude) (hf0 : f ∅ ∅ = 1)
    (hf1 : ∀ {e₁ e₂ : Finset Ω} {r : Ω},
      P.eventRatio e₁ e₂ r ≠ .wildcard → f e₁ e₂ = P.eventRatio e₁ e₂ r)
    (e₁ e₂ e₃ : Finset Ω) : f e₁ e₃ :≅ f e₁ e₂ * f e₂ e₃ := by
  classical
  by_cases h13 : e₁.Nonempty ∨ e₃.Nonempty
  · let s : Finset Ω := e₁ ∪ (e₂ ∪ e₃)
    have hs : s.Nonempty := by
      rcases h13 with h1 | h3
      · exact h1.mono Finset.subset_union_left
      · exact h3.mono (Finset.subset_union_right.trans Finset.subset_union_right)
    let r : Ω := P.internalAnchor hP hs
    let S₁ : WildcardMagnitude := ∑ h ∈ e₁, P h r
    let S₂ : WildcardMagnitude := ∑ h ∈ e₂, P h r
    let S₃ : WildcardMagnitude := ∑ h ∈ e₃, P h r
    have hlt1 : S₁ < ⊤ := (WildcardMagnitude.finset_sum_lt_top_iff _ _).mpr fun h hh ↦
      P.internalAnchor_lt_top hP hs (Finset.mem_union_left _ hh)
    have hlt2 : S₂ < ⊤ := (WildcardMagnitude.finset_sum_lt_top_iff _ _).mpr fun h hh ↦
      P.internalAnchor_lt_top hP hs (Finset.mem_union_right _ (Finset.mem_union_left _ hh))
    have hlt3 : S₃ < ⊤ := (WildcardMagnitude.finset_sum_lt_top_iff _ _).mpr fun h hh ↦
      P.internalAnchor_lt_top hP hs (Finset.mem_union_right _ (Finset.mem_union_right _ hh))
    have hnw1 : S₁ ≠ .wildcard := WildcardMagnitude.ne_wildcard_of_lt_top hlt1
    have hnw2 : S₂ ≠ .wildcard := WildcardMagnitude.ne_wildcard_of_lt_top hlt2
    have hnw3 : S₃ ≠ .wildcard := WildcardMagnitude.ne_wildcard_of_lt_top hlt3
    by_cases h13z : S₁ = 0 ∧ S₃ = 0
    · rcases Finset.mem_union.mp (P.internalAnchor_mem hP hs) with hr1 | hr23
      · exact absurd h13z.1
          (WildcardMagnitude.finset_sum_ne_zero_of_mem_one
            (f := fun h ↦ P h r) hr1 (P.id_axiom r))
      · rcases Finset.mem_union.mp hr23 with hr2 | hr3
        · have hne2 : S₂ ≠ 0 :=
            WildcardMagnitude.finset_sum_ne_zero_of_mem_one
              (f := fun h ↦ P h r) hr2 (P.id_axiom r)
          have h12 : P.eventRatio e₁ e₂ r = 0 := by
            change S₁ / S₂ = 0
            rw [h13z.1, zero_div_of_ne_wildcard_of_ne_zero hnw2 hne2]
          have h23 : P.eventRatio e₂ e₃ r = ⊤ := by
            change S₂ / S₃ = ⊤
            rw [h13z.2, div_zero_of_ne_wildcard_of_ne_zero hnw2 hne2]
          rw [hf1 (e₁ := e₁) (e₂ := e₂) (h12 ▸ WildcardMagnitude.zero_ne_wildcard),
            hf1 (e₁ := e₂) (e₂ := e₃) (h23 ▸ WildcardMagnitude.top_ne_wildcard),
            h12, h23, WildcardMagnitude.zero_mul_top]
          exact WildcardMagnitude.matchedBy_wildcard _
        · exact absurd h13z.2
            (WildcardMagnitude.finset_sum_ne_zero_of_mem_one
              (f := fun h ↦ P h r) hr3 (P.id_axiom r))
    · have h13nz : S₁ ≠ 0 ∨ S₃ ≠ 0 := not_and_or.mp h13z
      rw [hf1 (div_ne_wildcard_of_lt_top hlt1 hlt3 h13nz)]
      rcases eq_or_ne S₂ 0 with h2z | h2nz
      · rcases eq_or_ne S₁ 0 with h1z | h1nz
        · have h3nz : S₃ ≠ 0 := h13nz.resolve_left (not_not.mpr h1z)
          have h13v : P.eventRatio e₁ e₃ r = 0 := by
            change S₁ / S₃ = 0
            rw [h1z, zero_div_of_ne_wildcard_of_ne_zero hnw3 h3nz]
          have h23v : P.eventRatio e₂ e₃ r = 0 := by
            change S₂ / S₃ = 0
            rw [h2z, zero_div_of_ne_wildcard_of_ne_zero hnw3 h3nz]
          rw [h13v, hf1 (e₁ := e₂) (e₂ := e₃) (h23v ▸ WildcardMagnitude.zero_ne_wildcard), h23v]
          exact zero_matchedBy_mul_zero _
        · rcases eq_or_ne S₃ 0 with h3z | h3nz
          · have h13v : P.eventRatio e₁ e₃ r = ⊤ := by
              change S₁ / S₃ = ⊤
              rw [h3z, div_zero_of_ne_wildcard_of_ne_zero hnw1 h1nz]
            have h12v : P.eventRatio e₁ e₂ r = ⊤ := by
              change S₁ / S₂ = ⊤
              rw [h2z, div_zero_of_ne_wildcard_of_ne_zero hnw1 h1nz]
            rw [h13v, hf1 (e₁ := e₁) (e₂ := e₂) (h12v ▸ WildcardMagnitude.top_ne_wildcard), h12v]
            exact top_matchedBy_top_mul _
          · have h12v : P.eventRatio e₁ e₂ r = ⊤ := by
              change S₁ / S₂ = ⊤
              rw [h2z, div_zero_of_ne_wildcard_of_ne_zero hnw1 h1nz]
            have h23v : P.eventRatio e₂ e₃ r = 0 := by
              change S₂ / S₃ = 0
              rw [h2z, zero_div_of_ne_wildcard_of_ne_zero hnw3 h3nz]
            rw [hf1 (e₁ := e₁) (e₂ := e₂) (h12v ▸ WildcardMagnitude.top_ne_wildcard),
              hf1 (e₁ := e₂) (e₂ := e₃) (h23v ▸ WildcardMagnitude.zero_ne_wildcard),
              h12v, h23v, WildcardMagnitude.top_mul_zero]
            exact WildcardMagnitude.matchedBy_wildcard _
      · have hpos2 : (0 : WildcardMagnitude) < S₂ := pos_of_ne_wildcard_of_ne_zero hnw2 h2nz
        rw [hf1 (div_ne_wildcard_of_lt_top hlt1 hlt2 (Or.inr h2nz)),
          hf1 (div_ne_wildcard_of_lt_top hlt2 hlt3 (Or.inl h2nz)),
          eventRatio_def, eventRatio_def, eventRatio_def,
          WildcardMagnitude.div_mul_div_of_pos_of_lt_top S₁ S₃ hpos2 hlt2]
  · push Not at h13
    rw [h13.1, h13.2, hf0]
    by_cases h2 : e₂.Nonempty
    · obtain ⟨r, hr⟩ := h2
      have hnw2 : (∑ h ∈ e₂, P h r) ≠ .wildcard :=
        (WildcardMagnitude.finset_sum_ne_wildcard_iff _ _).mpr fun h _ ↦ hP h r
      have hne2 : (∑ h ∈ e₂, P h r) ≠ 0 :=
        WildcardMagnitude.finset_sum_ne_zero_of_mem_one (f := fun h ↦ P h r) hr (P.id_axiom r)
      have h12 : P.eventRatio ∅ e₂ r = 0 := by
        rw [eventRatio_def, Finset.sum_empty, zero_div_of_ne_wildcard_of_ne_zero hnw2 hne2]
      have h23 : P.eventRatio e₂ ∅ r = ⊤ := by
        rw [eventRatio_def, Finset.sum_empty, div_zero_of_ne_wildcard_of_ne_zero hnw2 hne2]
      rw [hf1 (e₁ := ∅) (e₂ := e₂) (h12 ▸ WildcardMagnitude.zero_ne_wildcard),
        hf1 (e₁ := e₂) (e₂ := ∅) (h23 ▸ WildcardMagnitude.top_ne_wildcard),
        h12, h23, WildcardMagnitude.zero_mul_top]
      exact WildcardMagnitude.matchedBy_wildcard _
    · rw [Finset.not_nonempty_iff_eq_empty.mp h2, hf0, mul_one]

/-- Lifting a totally comparable RPF `P` on `Ω` to an RPF `P.eventRPF hP` on finite events
`Finset Ω`. On `(∅, ∅)` it returns `1`; whenever `e₁` and `e₂` are not both empty it equals
`eventRatio P e₁ e₂ r₀` for an internal anchor `r₀` of `e₁ ∪ e₂`. -/
noncomputable def eventRPF (P : RelProbFun Ω) (hP : P.TotallyComparable) :
    RelProbFun (Finset Ω) :=
  let f : Finset Ω → Finset Ω → WildcardMagnitude := fun e₁ e₂ ↦
    @dite _ (e₁.Nonempty ∨ e₂.Nonempty) (Classical.propDecidable _)
      (fun hne ↦
        let _ := Classical.decEq Ω
        let hs : (e₁ ∪ e₂).Nonempty := by
          rcases hne with h1 | h2
          · exact h1.mono Finset.subset_union_left
          · exact h2.mono Finset.subset_union_right
        P.eventRatio e₁ e₂ (P.internalAnchor hP hs))
      (fun _ ↦ 1)
  have hf0 : f ∅ ∅ = 1 := by simp [f]
  have hf1 : ∀ {e₁ e₂ : Finset Ω} {r : Ω},
      P.eventRatio e₁ e₂ r ≠ .wildcard → f e₁ e₂ = P.eventRatio e₁ e₂ r := by
    intro e₁ e₂ r hr
    have hne : e₁.Nonempty ∨ e₂.Nonempty := by
      by_contra hnot
      push Not at hnot
      rw [hnot.1, hnot.2, eventRatio_empty_empty] at hr
      exact hr rfl
    dsimp only [f]
    simp only [hne, ↓reduceDIte]
    let _ := Classical.decEq Ω
    apply P.eventRatio_eq_of_ne_wildcard hP _ hr
    have hmem := P.internalAnchor_mem hP (s := e₁ ∪ e₂) (by
      rcases hne with h1 | h2
      · exact h1.mono Finset.subset_union_left
      · exact h2.mono Finset.subset_union_right)
    exact eventRatio_ne_wildcard_of_possible P (Finset.mem_union.mp hmem)
      (fun h₁ hh₁ ↦ P.internalAnchor_possible hP _ (Finset.mem_union_left e₂ hh₁))
      (fun h₂ hh₂ ↦ P.internalAnchor_possible hP _ (Finset.mem_union_right e₁ hh₂))
  { toFun := f
    id_axiom := by exact eventRPF_id_of_spec P hP f hf0 hf1
    inv_axiom := by exact eventRPF_inv_of_spec P hP f hf0 hf1
    comp_axiom := by exact eventRPF_comp_of_spec P hP f hf0 hf1 }

/-- On two empty events, `P.eventRPF hP` evaluates to `1`. -/
theorem eventRPF_empty_empty (P : RelProbFun Ω) (hP : P.TotallyComparable) :
    P.eventRPF hP ∅ ∅ = 1 :=
  (P.eventRPF hP).id_axiom ∅

/-- Whenever a reference outcome `r` produces a non-wildcard `eventRatio P e₁ e₂ r`,
`P.eventRPF hP e₁ e₂` equals `P.eventRatio e₁ e₂ r`. -/
theorem eventRPF_eq_eventRatio_of_ne_wildcard (P : RelProbFun Ω) (hP : P.TotallyComparable)
    {e₁ e₂ : Finset Ω} {r : Ω} (hr : P.eventRatio e₁ e₂ r ≠ .wildcard) :
    P.eventRPF hP e₁ e₂ = P.eventRatio e₁ e₂ r := by
  have hne : e₁.Nonempty ∨ e₂.Nonempty := by
    by_contra hnot
    push Not at hnot
    rw [hnot.1, hnot.2, eventRatio_empty_empty] at hr
    exact hr rfl
  change (@dite _ (e₁.Nonempty ∨ e₂.Nonempty) (Classical.propDecidable _) _ _) = _
  simp only [hne, ↓reduceDIte]
  let _ := Classical.decEq Ω
  apply P.eventRatio_eq_of_ne_wildcard hP _ hr
  have hmem := P.internalAnchor_mem hP (s := e₁ ∪ e₂) (by
    rcases hne with h1 | h2
    · exact h1.mono Finset.subset_union_left
    · exact h2.mono Finset.subset_union_right)
  exact eventRatio_ne_wildcard_of_possible P (Finset.mem_union.mp hmem)
    (fun h₁ hh₁ ↦ P.internalAnchor_possible hP _ (Finset.mem_union_left e₂ hh₁))
    (fun h₂ hh₂ ↦ P.internalAnchor_possible hP _ (Finset.mem_union_right e₁ hh₂))

/-- `P.eventRPF hP` never takes the value `.wildcard`. -/
theorem eventRPF_ne_wildcard (P : RelProbFun Ω) (hP : P.TotallyComparable)
    (e₁ e₂ : Finset Ω) : P.eventRPF hP e₁ e₂ ≠ .wildcard := by
  by_cases hne : e₁.Nonempty ∨ e₂.Nonempty
  · obtain ⟨r, _, hr⟩ := P.exists_eventRatio_ne_wildcard hP hne
    rw [P.eventRPF_eq_eventRatio_of_ne_wildcard hP hr]
    exact hr
  · push Not at hne
    rw [hne.1, hne.2, eventRPF_empty_empty]
    exact WildcardMagnitude.one_ne_wildcard

/-- `P.eventRPF hP` is totally comparable on `Finset Ω`. -/
theorem eventRPF_totallyComparable (P : RelProbFun Ω) (hP : P.TotallyComparable) :
    (P.eventRPF hP).TotallyComparable :=
  fun e₁ e₂ ↦ P.eventRPF_ne_wildcard hP e₁ e₂

/-- For every reference outcome `r : Ω`, `P.eventRPF hP e₁ e₂` is matched by
`P.eventRatio e₁ e₂ r`. -/
theorem eventRPF_matchedBy_eventRatio (P : RelProbFun Ω) (hP : P.TotallyComparable)
    (e₁ e₂ : Finset Ω) (r : Ω) :
    P.eventRPF hP e₁ e₂ :≅ P.eventRatio e₁ e₂ r := by
  by_cases hr : P.eventRatio e₁ e₂ r = .wildcard
  · rw [hr]; exact WildcardMagnitude.matchedBy_wildcard _
  · rw [P.eventRPF_eq_eventRatio_of_ne_wildcard hP hr]

/-- On singleton events `{h₁}` and `{h₂}`, `P.eventRPF hP` agrees with `P h₁ h₂`. -/
@[simp] theorem eventRPF_singleton (P : RelProbFun Ω) (hP : P.TotallyComparable) (h₁ h₂ : Ω) :
    P.eventRPF hP {h₁} {h₂} = P h₁ h₂ := by
  have hrat : P.eventRatio {h₁} {h₂} h₂ = P h₁ h₂ := by
    rw [eventRatio_singleton, P.id_axiom h₂, div_one]
  exact (P.eventRPF_eq_eventRatio_of_ne_wildcard hP (hrat ▸ hP h₁ h₂)).trans hrat

private theorem eventRatio_ofPMF_eq (Q : PMF Ω) (e₁ e₂ : Finset Ω) {r : Ω} (hr : Q r ≠ 0) :
    (RelProbFun.ofPMF Q).eventRatio e₁ e₂ r = pmfEventRatio Q e₁ e₂ := by
  have hqpos : (0 : WildcardMagnitude) < .val (Q r) :=
    WildcardMagnitude.zero_lt_val.mpr hr.bot_lt
  have hqlt : WildcardMagnitude.val (Q r) < ⊤ :=
    WildcardMagnitude.val_lt_top.mpr (Q.apply_lt_top r)
  have hinv_pos : (0 : WildcardMagnitude) < (WildcardMagnitude.val (Q r))⁻¹ :=
    WildcardMagnitude.inv_pos_iff.mpr hqlt
  have hinv_lt : (WildcardMagnitude.val (Q r))⁻¹ < ⊤ :=
    WildcardMagnitude.inv_lt_top_iff.mpr hqpos
  have hpt : ∀ h : Ω, RelProbFun.ofPMF Q h r = .val (Q h) * (WildcardMagnitude.val (Q r))⁻¹ :=
    fun h ↦ by
      by_cases heq : h = r
      · subst heq
        rw [RelProbFun.ofPMF_apply_self,
          WildcardMagnitude.mul_inv_cancel_of_pos_of_lt_top hqpos hqlt]
      · rw [RelProbFun.ofPMF_apply_of_ne Q heq, WildcardMagnitude.div_eq_mul_inv]
  have hsum : ∀ e : Finset Ω,
      ∑ h ∈ e, RelProbFun.ofPMF Q h r =
        .val (pmfEventProb Q e) * (WildcardMagnitude.val (Q r))⁻¹ := fun e ↦ by
    calc ∑ h ∈ e, RelProbFun.ofPMF Q h r
        = ∑ h ∈ e, WildcardMagnitude.val (Q h) * (WildcardMagnitude.val (Q r))⁻¹ :=
          Finset.sum_congr rfl fun h _ ↦ hpt h
      _ = (∑ h ∈ e, WildcardMagnitude.val (Q h)) * (WildcardMagnitude.val (Q r))⁻¹ :=
          (WildcardMagnitude.finset_sum_mul_of_pos_of_lt_top e _ hinv_pos hinv_lt).symm
      _ = .val (pmfEventProb Q e) * (WildcardMagnitude.val (Q r))⁻¹ := by
          simp_rw [← WildcardMagnitude.coe_eq_val]
          rw [WildcardMagnitude.finset_sum_val, pmfEventProb_def]
  rw [eventRatio_def, hsum e₁, hsum e₂,
    WildcardMagnitude.mul_div_mul_cancel_of_pos_of_lt_top _ _ hinv_pos hinv_lt, pmfEventRatio_def]

/-- For a totally comparable RPF derived from `Q : PMF Ω`, `(RelProbFun.ofPMF Q).eventRPF hQ`
is matched everywhere by `pmfEventRatio Q`. -/
theorem eventRPF_ofPMF_matchedBy {Q : PMF Ω} (hQ : (RelProbFun.ofPMF Q).TotallyComparable)
    (e₁ e₂ : Finset Ω) :
    (RelProbFun.ofPMF Q).eventRPF hQ e₁ e₂ :≅ pmfEventRatio Q e₁ e₂ := by
  obtain ⟨r, hr⟩ := Q.support_nonempty
  rw [← eventRatio_ofPMF_eq Q e₁ e₂ hr]
  exact (RelProbFun.ofPMF Q).eventRPF_matchedBy_eventRatio hQ e₁ e₂ r

/-- When at least one of `e₁` or `e₂` has positive probability under `Q : PMF Ω`,
`(RelProbFun.ofPMF Q).eventRPF hQ e₁ e₂` agrees strictly with `pmfEventRatio Q e₁ e₂`. -/
theorem eventRPF_ofPMF {Q : PMF Ω} (hQ : (RelProbFun.ofPMF Q).TotallyComparable)
    {e₁ e₂ : Finset Ω} (hne : pmfEventProb Q e₁ ≠ 0 ∨ pmfEventProb Q e₂ ≠ 0) :
    (RelProbFun.ofPMF Q).eventRPF hQ e₁ e₂ = pmfEventRatio Q e₁ e₂ := by
  obtain ⟨r, hr⟩ := Q.support_nonempty
  have hnw : pmfEventRatio Q e₁ e₂ ≠ .wildcard := by
    rw [ne_eq, pmfEventRatio_eq_wildcard_iff]
    rintro ⟨h1, h2⟩
    rcases hne with h | h
    · exact h h1
    · exact h h2
  have hrw : (RelProbFun.ofPMF Q).eventRatio e₁ e₂ r ≠ .wildcard := by
    rwa [eventRatio_ofPMF_eq Q e₁ e₂ hr]
  exact ((RelProbFun.ofPMF Q).eventRPF_eq_eventRatio_of_ne_wildcard hQ hrw).trans
    (eventRatio_ofPMF_eq Q e₁ e₂ hr)

/-- When `RelProbFun.ofPMF Q` is totally mutually possible and `e₁, e₂` are not both empty,
`(RelProbFun.ofPMF Q).eventRPF` equals `pmfEventRatio Q e₁ e₂`. -/
theorem eventRPF_ofPMF_of_totallyMutuallyPossible {Q : PMF Ω}
    (hQ : (RelProbFun.ofPMF Q).TotallyMutuallyPossible) {e₁ e₂ : Finset Ω}
    (hne : e₁.Nonempty ∨ e₂.Nonempty) :
    (RelProbFun.ofPMF Q).eventRPF (totallyMutuallyPossible_totallyComparable hQ) e₁ e₂ =
      pmfEventRatio Q e₁ e₂ := by
  have hpos : ∀ h : Ω, Q h ≠ 0 := fun h ↦
    (isAnchor_ofPMF_iff Q h).mp ((totallyMutuallyPossible_iff_forall_isAnchor _).mp hQ h)
  apply eventRPF_ofPMF
  rcases hne with ⟨x, hx⟩ | ⟨x, hx⟩
  · left; intro hz
    have : Q x = 0 :=
      (Finset.sum_eq_zero_iff.mp (by simpa [pmfEventProb_def] using hz)) x hx
    exact hpos x this
  · right; intro hz
    have : Q x = 0 :=
      (Finset.sum_eq_zero_iff.mp (by simpa [pmfEventProb_def] using hz)) x hx
    exact hpos x this

/-- For distinct nonempty events `e₁ ≠ e₂` under a totally comparable `PMF`,
`(RelProbFun.ofPMF Q).eventRPF hQ e₁ e₂` equals `pmfEventRatio Q e₁ e₂`. -/
theorem eventRPF_ofPMF_of_ne_of_nonempty {Q : PMF Ω}
    (hQ : (RelProbFun.ofPMF Q).TotallyComparable) {e₁ e₂ : Finset Ω}
    (h1 : e₁.Nonempty) (h2 : e₂.Nonempty) (hne : e₁ ≠ e₂) :
    (RelProbFun.ofPMF Q).eventRPF hQ e₁ e₂ = pmfEventRatio Q e₁ e₂ := by
  have hsub := (totallyComparable_ofPMF_iff Q).mp hQ
  apply eventRPF_ofPMF hQ
  by_contra hnot
  push Not at hnot
  obtain ⟨h1z, h2z⟩ := hnot
  have hmem1 : ∀ x ∈ e₁, Q x = 0 :=
    Finset.sum_eq_zero_iff.mp (by simpa [pmfEventProb_def] using h1z)
  have hmem2 : ∀ y ∈ e₂, Q y = 0 :=
    Finset.sum_eq_zero_iff.mp (by simpa [pmfEventProb_def] using h2z)
  apply hne
  ext a
  constructor
  · intro ha
    obtain ⟨b, hb⟩ := h2
    rwa [hsub (hmem1 a ha) (hmem2 b hb)]
  · intro ha
    obtain ⟨b, hb⟩ := h1
    rwa [hsub (hmem2 a ha) (hmem1 b hb)]

end EventRPF

section EventFormulas

variable {Ω : Type*}

/-! ### Closed-Form Event Formula and Empty Event Theorems -/

/-- Whenever `e₁` and `e₂` are not both empty under a totally comparable RPF `P`,
`P.eventRPF hP e₁ e₂ = ∑ h₁ ∈ e₁, (∑ h₂ ∈ e₂, P h₂ h₁)⁻¹`. -/
theorem eventRPF_eq_sum_inv_sum (P : RelProbFun Ω) (hP : P.TotallyComparable)
    {e₁ e₂ : Finset Ω} (hne : e₁.Nonempty ∨ e₂.Nonempty) :
    P.eventRPF hP e₁ e₂ = ∑ h₁ ∈ e₁, (∑ h₂ ∈ e₂, P h₂ h₁)⁻¹ := by
  classical
  have hs : (e₁ ∪ e₂).Nonempty := by
    rcases hne with h1 | h2
    · exact h1.mono Finset.subset_union_left
    · exact h2.mono Finset.subset_union_right
  let r : Ω := P.internalAnchor hP hs
  let S₁ : WildcardMagnitude := ∑ h₁ ∈ e₁, P h₁ r
  let S₂ : WildcardMagnitude := ∑ h₂ ∈ e₂, P h₂ r
  have hlt1 : S₁ < ⊤ := (WildcardMagnitude.finset_sum_lt_top_iff _ _).mpr fun h₁ hh₁ ↦
    P.internalAnchor_lt_top hP hs (Finset.mem_union_left e₂ hh₁)
  have hlt2 : S₂ < ⊤ := (WildcardMagnitude.finset_sum_lt_top_iff _ _).mpr fun h₂ hh₂ ↦
    P.internalAnchor_lt_top hP hs (Finset.mem_union_right e₁ hh₂)
  have hnw1 : S₁ ≠ .wildcard := WildcardMagnitude.ne_wildcard_of_lt_top hlt1
  have hnw2 : S₂ ≠ .wildcard := WildcardMagnitude.ne_wildcard_of_lt_top hlt2
  have hrat_nw : P.eventRatio e₁ e₂ r ≠ .wildcard :=
    eventRatio_ne_wildcard_of_possible P (Finset.mem_union.mp (P.internalAnchor_mem hP hs))
      (fun h₁ hh₁ ↦ P.internalAnchor_possible hP hs (Finset.mem_union_left e₂ hh₁))
      (fun h₂ hh₂ ↦ P.internalAnchor_possible hP hs (Finset.mem_union_right e₁ hh₂))
  rw [P.eventRPF_eq_eventRatio_of_ne_wildcard hP hrat_nw, eventRatio_def]
  change S₁ / S₂ = _
  rcases eq_or_ne S₂ 0 with h2z | h2nz
  · have hr1 : r ∈ e₁ := (Finset.mem_union.mp (P.internalAnchor_mem hP hs)).resolve_right
      fun h ↦ WildcardMagnitude.finset_sum_ne_zero_of_mem_one
        (f := fun h₂ ↦ P h₂ r) h (P.id_axiom r) h2z
    have h1nz : S₁ ≠ 0 :=
      WildcardMagnitude.finset_sum_ne_zero_of_mem_one (f := fun h₁ ↦ P h₁ r) hr1 (P.id_axiom r)
    rw [h2z, div_zero_of_ne_wildcard_of_ne_zero hnw1 h1nz]
    have hinv_nw : ∀ h₁ ∈ e₁, (∑ h₂ ∈ e₂, P h₂ h₁)⁻¹ ≠ .wildcard := fun h₁ _ ↦ by
      rw [ne_eq, WildcardMagnitude.inv_eq_wildcard_iff,
        WildcardMagnitude.finset_sum_eq_wildcard_iff]
      rintro ⟨h₂, _, hwc⟩; exact hP h₂ h₁ hwc
    exact (finset_sum_eq_top_of_mem_top hinv_nw hr1 (by
      change S₂⁻¹ = ⊤; rw [h2z, WildcardMagnitude.inv_zero])).symm
  · have hpos2 : (0 : WildcardMagnitude) < S₂ := pos_of_ne_wildcard_of_ne_zero hnw2 h2nz
    have hinv_pos : (0 : WildcardMagnitude) < S₂⁻¹ := WildcardMagnitude.inv_pos_iff.mpr hlt2
    have hinv_lt : S₂⁻¹ < ⊤ := WildcardMagnitude.inv_lt_top_iff.mpr hpos2
    have hterm : ∀ h₁ ∈ e₁, (∑ h₂ ∈ e₂, P h₂ h₁)⁻¹ = P h₁ r * S₂⁻¹ := fun h₁ hh₁ ↦ by
      have hlt1r : P h₁ r < ⊤ := P.internalAnchor_lt_top hP hs (Finset.mem_union_left e₂ hh₁)
      rcases eq_or_ne (P h₁ r) 0 with h1rz | h1rnz
      · rw [h1rz, ← WildcardMagnitude.div_eq_mul_inv,
          zero_div_of_ne_wildcard_of_ne_zero hnw2 h2nz]
        have hex : ∃ h₂ ∈ e₂, P h₂ r ≠ 0 := by
          by_contra hnot; push Not at hnot
          exact h2nz ((WildcardMagnitude.finset_sum_eq_zero_iff _ _).mpr hnot)
        obtain ⟨h₂₀, hh₂₀, h20nz⟩ := hex
        have hlt2r : P h₂₀ r < ⊤ :=
          P.internalAnchor_lt_top hP hs (Finset.mem_union_right e₁ hh₂₀)
        obtain ⟨b, hb, hbt⟩ := (WildcardMagnitude.lt_top_iff_exists_val _).mp hlt2r
        have hb0 : b ≠ 0 := fun h ↦ h20nz (by simp [hb, h])
        have hmul_top : P h₂₀ r * P r h₁ = ⊤ := by
          rw [hb, (P.eq_zero_iff_symm_eq_top h₁ r).mp h1rz, ← WildcardMagnitude.val_top,
            WildcardMagnitude.val_mul_val_of_ne (by simp [hb0]), ENNReal.mul_top hb0,
            WildcardMagnitude.val_top]
        have h201_top : P h₂₀ h₁ = ⊤ :=
          (P.eq_mul_of_ne_wildcard (hmul_top ▸ WildcardMagnitude.top_ne_wildcard)).trans hmul_top
        rw [finset_sum_eq_top_of_mem_top (fun h₂ _ ↦ hP h₂ h₁) hh₂₀ h201_top,
          WildcardMagnitude.inv_top]
      · have hpos1r : (0 : WildcardMagnitude) < P h₁ r :=
          pos_of_ne_wildcard_of_ne_zero (hP h₁ r) h1rnz
        have hprod : (∑ h₂ ∈ e₂, P h₂ h₁) * P h₁ r = S₂ := by
          rw [WildcardMagnitude.finset_sum_mul_of_pos_of_lt_top e₂ _ hpos1r hlt1r]
          refine Finset.sum_congr rfl fun h₂ _ ↦ (P.eq_mul_of_ne_wildcard ?_).symm
          rw [ne_eq, WildcardMagnitude.mul_eq_wildcard_iff]
          rintro (hw | hw | ⟨_, htop⟩ | ⟨_, hz⟩)
          · exact hP h₂ h₁ hw
          · exact hP h₁ r hw
          · exact hlt1r.ne htop
          · exact hpos1r.ne' hz
        rw [inv_eq_mul_inv_mul_of_pos_of_lt_top (∑ h₂ ∈ e₂, P h₂ h₁) hpos1r hlt1r, hprod,
          mul_comm]
    rw [Finset.sum_congr rfl hterm,
      ← WildcardMagnitude.finset_sum_mul_of_pos_of_lt_top e₁ _ hinv_pos hinv_lt,
      WildcardMagnitude.div_eq_mul_inv]

/-- The empty event has relative probability `0` with respect to any nonempty event. -/
theorem eventRPF_empty_left (P : RelProbFun Ω) (hP : P.TotallyComparable) {e : Finset Ω}
    (he : e.Nonempty) : P.eventRPF hP ∅ e = 0 := by
  obtain ⟨h, hh⟩ := he
  have hnw : (∑ h₂ ∈ e, P h₂ h) ≠ .wildcard :=
    (WildcardMagnitude.finset_sum_ne_wildcard_iff _ _).mpr fun h₂ _ ↦ hP h₂ h
  have hne : (∑ h₂ ∈ e, P h₂ h) ≠ 0 :=
    WildcardMagnitude.finset_sum_ne_zero_of_mem_one (f := fun h₂ ↦ P h₂ h) hh (P.id_axiom h)
  have hrat : P.eventRatio ∅ e h = 0 := by
    rw [eventRatio_def, Finset.sum_empty, zero_div_of_ne_wildcard_of_ne_zero hnw hne]
  rw [P.eventRPF_eq_eventRatio_of_ne_wildcard hP (hrat ▸ WildcardMagnitude.zero_ne_wildcard),
    hrat]

/-- Any nonempty event has relative probability `⊤` with respect to the empty event. -/
theorem eventRPF_empty_right (P : RelProbFun Ω) (hP : P.TotallyComparable) {e : Finset Ω}
    (he : e.Nonempty) : P.eventRPF hP e ∅ = ⊤ := by
  rw [(P.eventRPF hP).apply_inv e ∅, P.eventRPF_empty_left hP he, WildcardMagnitude.inv_zero]

/-- Relative probability of a singleton event `{h}` with respect to any event `e`. -/
theorem eventRPF_singleton_left (P : RelProbFun Ω) (hP : P.TotallyComparable) (h : Ω)
    (e : Finset Ω) : P.eventRPF hP {h} e = (∑ h' ∈ e, P h' h)⁻¹ := by
  rw [P.eventRPF_eq_sum_inv_sum hP (Or.inl (Finset.singleton_nonempty h)), Finset.sum_singleton]

/-- Relative probability of an event `e` with respect to a singleton event `{h}`. -/
theorem eventRPF_singleton_right (P : RelProbFun Ω) (hP : P.TotallyComparable) (e : Finset Ω)
    (h : Ω) : P.eventRPF hP e {h} = ∑ h' ∈ e, P h' h := by
  have hrat : P.eventRatio e {h} h = ∑ h' ∈ e, P h' h := by
    rw [eventRatio_def, Finset.sum_singleton, P.id_axiom h, div_one]
  have hnw : P.eventRatio e {h} h ≠ .wildcard := by
    rw [hrat, WildcardMagnitude.finset_sum_ne_wildcard_iff]
    exact fun h' _ ↦ hP h' h
  exact (P.eventRPF_eq_eventRatio_of_ne_wildcard hP hnw).trans hrat

/-- Whenever `h ∈ e`, `P.eventRPF hP {h} e` is strictly less than `⊤`. -/
theorem eventRPF_singleton_lt_top (P : RelProbFun Ω) (hP : P.TotallyComparable) {h : Ω}
    {e : Finset Ω} (hh : h ∈ e) : P.eventRPF hP {h} e < ⊤ := by
  rw [P.eventRPF_singleton_left hP h e, WildcardMagnitude.inv_lt_top_iff,
    WildcardMagnitude.finset_sum_pos_iff]
  refine ⟨fun h' _ ↦ hP h' h, h, hh, ?_⟩
  rw [P.id_axiom h, ← WildcardMagnitude.val_one, WildcardMagnitude.zero_lt_val]
  exact zero_lt_one

/-- On a finite nonempty outcome space, `P.eventRPF hP e Finset.univ` is given by
`∑ h ∈ e, (∑ h' : Ω, P h' h)⁻¹`. -/
theorem eventRPF_univ_eq_sum_inv_sum [Fintype Ω] [Nonempty Ω] (P : RelProbFun Ω)
    (hP : P.TotallyComparable) (e : Finset Ω) :
    P.eventRPF hP e Finset.univ = ∑ h ∈ e, (∑ h' : Ω, P h' h)⁻¹ :=
  P.eventRPF_eq_sum_inv_sum hP (Or.inr Finset.univ_nonempty)

/-- On a finite outcome space, `0 < P.eventRPF hP {h} Finset.univ` holds if and only if `h` is
an anchor of `P`. -/
theorem eventRPF_singleton_univ_pos_iff_isAnchor [Fintype Ω] (P : RelProbFun Ω)
    (hP : P.TotallyComparable) (h : Ω) :
    0 < P.eventRPF hP {h} Finset.univ ↔ P.IsAnchor h := by
  rw [P.eventRPF_singleton_left hP h Finset.univ, WildcardMagnitude.inv_pos_iff,
    WildcardMagnitude.finset_sum_lt_top_iff, P.isAnchor_iff_forall_lt_top]
  exact ⟨fun hx h' ↦ hx h' (Finset.mem_univ h'), fun hx h' _ ↦ hx h'⟩

/-- On a finite outcome space, `P.eventRPF hP e Finset.univ` equals the embedded absolute
event probability `.val (pmfEventProb (P.anchorToPMF ha) e)` for any anchor `a` of `P`. -/
theorem eventRPF_univ_eq_anchorToPMF [Fintype Ω] (P : RelProbFun Ω) (hP : P.TotallyComparable)
    {a : Ω} (ha : P.IsAnchor a) (e : Finset Ω) :
    P.eventRPF hP e Finset.univ = .val (pmfEventProb (P.anchorToPMF ha) e) := by
  let S : ℝ≥0∞ := ∑ h' : Ω, (P h' a).toENNReal
  have h1S : (1 : ℝ≥0∞) ≤ S := by
    calc (1 : ℝ≥0∞) = (P a a).toENNReal := by simp [WildcardMagnitude.toENNReal_one]
      _ ≤ S := Finset.single_le_sum (f := fun h' ↦ (P h' a).toENNReal) (fun _ _ ↦ zero_le)
        (Finset.mem_univ a)
  have hS0 : 0 < S := lt_of_lt_of_le zero_lt_one h1S
  have hSt : S < ⊤ := ENNReal.sum_lt_top.mpr fun h' _ ↦ by
    obtain ⟨x, hx, hxt⟩ :=
      (WildcardMagnitude.lt_top_iff_exists_val _).mp ((P.isAnchor_iff_forall_lt_top a).mp ha h')
    rw [hx, WildcardMagnitude.toENNReal_val]
    exact hxt
  have hS_pos : (0 : WildcardMagnitude) < .val S := WildcardMagnitude.zero_lt_val.mpr hS0
  have hS_lt : WildcardMagnitude.val S < ⊤ := WildcardMagnitude.val_lt_top.mpr hSt
  have hpt : ∀ h : Ω, P h a = .val (P.anchorToPMF ha h) * .val S := fun h ↦ by
    have hlt : P h a < ⊤ := (P.isAnchor_iff_forall_lt_top a).mp ha h
    have hne : P h a ≠ .wildcard := WildcardMagnitude.ne_wildcard_of_lt_top hlt
    rw [WildcardMagnitude.val_mul_val_of_ne_top ((P.anchorToPMF ha).apply_ne_top h) hSt.ne]
    change P h a = .val ((P.anchorToPMF ha h) * S)
    rw [P.anchorToPMF_apply ha h]
    change P h a = .val (((P h a).toENNReal / S) * S)
    rw [ENNReal.div_mul_cancel hS0.ne' hSt.ne, WildcardMagnitude.val_toENNReal_of_ne_wildcard hne]
  have hsum :
      ∀ s : Finset Ω, ∑ h ∈ s, P h a = .val (pmfEventProb (P.anchorToPMF ha) s) * .val S :=
    fun s ↦ by
      calc ∑ h ∈ s, P h a
          = ∑ h ∈ s, .val (P.anchorToPMF ha h) * .val S := Finset.sum_congr rfl fun h _ ↦ hpt h
        _ = (∑ h ∈ s, WildcardMagnitude.val (P.anchorToPMF ha h)) * .val S :=
            (WildcardMagnitude.finset_sum_mul_of_pos_of_lt_top s _ hS_pos hS_lt).symm
        _ = .val (pmfEventProb (P.anchorToPMF ha) s) * .val S := by
            congr 1
            simp_rw [← WildcardMagnitude.coe_eq_val]
            rw [WildcardMagnitude.finset_sum_val, pmfEventProb_def]
  have hrat : P.eventRatio e Finset.univ a = .val (pmfEventProb (P.anchorToPMF ha) e) := by
    rw [eventRatio_def, hsum e, hsum Finset.univ, pmfEventProb_univ, WildcardMagnitude.val_one,
      one_mul, WildcardMagnitude.div_eq_mul_inv, mul_assoc,
      WildcardMagnitude.mul_inv_cancel_of_pos_of_lt_top hS_pos hS_lt, mul_one]
  exact (P.eventRPF_eq_eventRatio_of_ne_wildcard hP
    (hrat ▸ WildcardMagnitude.val_ne_wildcard _)).trans hrat

end EventFormulas

end RelProbFun

end Papers.arxiv_2212_14555
