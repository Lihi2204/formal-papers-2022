module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Max Sklar, "Relative Probability on Finite Outcome Spaces: A Systematic Examination of its
Axiomatization, Properties, and Applications", arXiv:2212.14555 (v1),
https://arxiv.org/abs/2212.14555. Original paper copyright (c) 2022 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2212_14555.Events

/-!
# Composing Relative Probability Functions (`arXiv:2212.14555v1`)

Formalization of Section 7 (`\section{Composing Relative Probability Functions}`) of Max Sklar,
*Relative Probability on Finite Outcome Spaces: A Systematic Examination of its Axiomatization,
Properties, and Applications* (`main.tex`, `arXiv:2212.14555v1`,
lines 1022–1144).

## Main declarations

- `branchMass`, `outcomeToSpace`: total branch mass $P(\Omega, h) = \sum_{h' \in \Omega} P(h', h)$
  and its inverse $P(h, \Omega) = P(\Omega, h)^{-1}$, shown equal to `P.eventRPF` evaluations
  `P.eventRPF hP Finset.univ {h}` and `P.eventRPF hP {h} Finset.univ` whenever `P` is totally
  comparable (`branchMass_eq_eventRPF`, `outcomeToSpace_eq_eventRPF`), together with anchor
  characterizations (`branchMass_lt_top_iff_isAnchor`, `outcomeToSpace_pos_iff_isAnchor`).
- `composeFun`, `composeFun_same`, `composeFun_of_ne`: two-level hierarchical composition kernel
  on `Σ k, Ω k` induced by a top-level RPF `P_top` on `ι` and component RPFs `P k` on `Ω k`.
- `composeRPF`: repaired composition theorem (`main.tex:1074-1076`), constructing a `RelProbFun` on
  `Σ k, Ω k` whenever each component `P k` is totally comparable, verified across all five
  branch-equality cases of the composition axiom via `eventRPF`.
- `totallyComparable_composeFun_iff`, `totallyComparable_composeRPF_iff`: necessary and sufficient
  conditions for total comparability of the composed function (`main.tex:1104-1143`,
  `\label{comp_recs_1}`–`\label{comp_recs_3}`).
- `totallyMutuallyPossible_composeRPF_iff`: characterization of total mutual possibility of the
  composed RPF.

## Source correspondence

- `main.tex` (`arXiv:2212.14555v1`, Section 7, lines 1022–1144):
  - Branch mass & composition rule (`main.tex:1024-1071`):
    `branchMass`, `outcomeToSpace`, `composeFun`, `composeFun_same`, `composeFun_of_ne`.
  - First theorem (`main.tex:1074-1076`): `composeRPF`, assuming each component `P k` is totally
    comparable so its event ratios $P_k(\cdot, \Omega_k)$ and $P_k(\Omega_k, \cdot)$ are governed
    by `eventRPF`, and verifying all five index-equality patterns in `comp_axiom`.
  - Second theorem (`main.tex:1104-1143`, `\label{comp_recs_1}`–`\label{comp_recs_3}`):
    `totallyComparable_composeFun_iff`, `totallyComparable_composeRPF_iff`.

## Formalization Notes

- In Section 7 (`main.tex:1066–1076`), cross-branch
  composition invokes event-level comparisons $P_k(h, \Omega_k)$ and $P_k(\Omega_k, h)$ defined in
  Section 6 for totally comparable RPFs, and without component
  total comparability a mixed-branch triple can fail `comp_axiom`; `composeRPF` includes the
  hypothesis `∀ k, (P k).TotallyComparable` (counterexample in
  `Papers/arxiv_2212_14555/Errata.lean`; see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2212_14555

open scoped ENNReal NNReal BigOperators

/-! ### Branch Mass and Outcome-to-Space Ratios (`main.tex:1024–1071`) -/

section BranchMass

variable {Ω : Type*} [Fintype Ω]

private theorem eq_zero_iff_not_pos_of_ne_wildcard {m : WildcardMagnitude}
    (hm : m ≠ .wildcard) : m = 0 ↔ ¬ 0 < m := by
  obtain ⟨x, rfl⟩ := (WildcardMagnitude.ne_wildcard_iff_exists_val m).mp hm
  rw [WildcardMagnitude.val_eq_zero, WildcardMagnitude.zero_lt_val, pos_iff_ne_zero, not_not]

private theorem eq_top_iff_not_lt_top_of_ne_wildcard {m : WildcardMagnitude}
    (hm : m ≠ .wildcard) : m = ⊤ ↔ ¬ m < ⊤ := by
  obtain ⟨x, rfl⟩ := (WildcardMagnitude.ne_wildcard_iff_exists_val m).mp hm
  rw [WildcardMagnitude.val_eq_top, WildcardMagnitude.val_lt_top, lt_top_iff_ne_top, not_not]

/-- Total relative mass `P(Ω, h) = ∑ h' : Ω, P h' h` of a finite outcome space `Ω` relative to
outcome `h`. -/
noncomputable def branchMass (P : RelProbFun Ω) (h : Ω) : WildcardMagnitude :=
  ∑ h' : Ω, P h' h

/-- Unfolding formula for `branchMass`. -/
theorem branchMass_def (P : RelProbFun Ω) (h : Ω) :
    branchMass P h = ∑ h' : Ω, P h' h := rfl

/-- Relative probability `P(h, Ω) = (branchMass P h)⁻¹` of an outcome `h` relative to the whole
space `Ω`. -/
noncomputable def outcomeToSpace (P : RelProbFun Ω) (h : Ω) : WildcardMagnitude :=
  (branchMass P h)⁻¹

/-- Unfolding formula for `outcomeToSpace`. -/
theorem outcomeToSpace_def (P : RelProbFun Ω) (h : Ω) :
    outcomeToSpace P h = (branchMass P h)⁻¹ := rfl

/-- Inverting `outcomeToSpace P h` recovers `branchMass P h`. -/
@[simp] theorem outcomeToSpace_inv (P : RelProbFun Ω) (h : Ω) :
    (outcomeToSpace P h)⁻¹ = branchMass P h :=
  WildcardMagnitude.inv_inv (branchMass P h)

/-- Inverting `branchMass P h` yields `outcomeToSpace P h`. -/
@[simp] theorem branchMass_inv (P : RelProbFun Ω) (h : Ω) :
    (branchMass P h)⁻¹ = outcomeToSpace P h := rfl

/-- `branchMass P h` is never `0`, because the summand `P h h = 1` is nonzero. -/
@[simp] theorem branchMass_ne_zero (P : RelProbFun Ω) (h : Ω) :
    branchMass P h ≠ 0 :=
  WildcardMagnitude.finset_sum_ne_zero_of_mem_one (Finset.mem_univ h) (P.id_axiom h)

/-- `outcomeToSpace P h` is never `⊤`, because `branchMass P h ≠ 0`. -/
@[simp] theorem outcomeToSpace_ne_top (P : RelProbFun Ω) (h : Ω) :
    outcomeToSpace P h ≠ ⊤ := by
  rw [ne_eq, outcomeToSpace_def, WildcardMagnitude.inv_eq_top_iff]
  exact branchMass_ne_zero P h

/-- `branchMass P h` avoids `.wildcard` if and only if every `P h' h` avoids `.wildcard`. -/
theorem branchMass_ne_wildcard_iff (P : RelProbFun Ω) (h : Ω) :
    branchMass P h ≠ .wildcard ↔ ∀ h' : Ω, P h' h ≠ .wildcard := by
  rw [branchMass_def, WildcardMagnitude.finset_sum_ne_wildcard_iff]
  exact ⟨fun hx h' ↦ hx h' (Finset.mem_univ h'), fun hx h' _ ↦ hx h'⟩

/-- `outcomeToSpace P h` avoids `.wildcard` if and only if every `P h' h` avoids `.wildcard`. -/
theorem outcomeToSpace_ne_wildcard_iff (P : RelProbFun Ω) (h : Ω) :
    outcomeToSpace P h ≠ .wildcard ↔ ∀ h' : Ω, P h' h ≠ .wildcard := by
  rw [outcomeToSpace_def, ne_eq, WildcardMagnitude.inv_eq_wildcard_iff]
  exact branchMass_ne_wildcard_iff P h

/-- `branchMass P h < ⊤` if and only if `h` is an anchor of `P`. -/
theorem branchMass_lt_top_iff_isAnchor (P : RelProbFun Ω) (h : Ω) :
    branchMass P h < ⊤ ↔ P.IsAnchor h := by
  rw [branchMass_def, WildcardMagnitude.finset_sum_lt_top_iff, P.isAnchor_iff_forall_lt_top]
  exact ⟨fun hx h' ↦ hx h' (Finset.mem_univ h'), fun hx h' _ ↦ hx h'⟩

/-- `0 < outcomeToSpace P h` if and only if `h` is an anchor of `P`. -/
theorem outcomeToSpace_pos_iff_isAnchor (P : RelProbFun Ω) (h : Ω) :
    0 < outcomeToSpace P h ↔ P.IsAnchor h := by
  rw [outcomeToSpace_def, WildcardMagnitude.inv_pos_iff]
  exact branchMass_lt_top_iff_isAnchor P h

/-- When `P` is totally comparable, `branchMass P h` agrees with `P.eventRPF hP Finset.univ {h}`. -/
theorem branchMass_eq_eventRPF (P : RelProbFun Ω) (hP : P.TotallyComparable) (h : Ω) :
    branchMass P h = P.eventRPF hP Finset.univ {h} :=
  (P.eventRPF_singleton_right hP Finset.univ h).symm

/-- When `P` is totally comparable, `outcomeToSpace P h` agrees with
`P.eventRPF hP {h} Finset.univ`. -/
theorem outcomeToSpace_eq_eventRPF (P : RelProbFun Ω) (hP : P.TotallyComparable) (h : Ω) :
    outcomeToSpace P h = P.eventRPF hP {h} Finset.univ :=
  (P.eventRPF_singleton_left hP h Finset.univ).symm

/-- When `P` is totally comparable, `branchMass P h ≠ .wildcard`. -/
theorem branchMass_ne_wildcard (P : RelProbFun Ω) (hP : P.TotallyComparable) (h : Ω) :
    branchMass P h ≠ .wildcard := by
  rw [branchMass_eq_eventRPF P hP h]
  exact P.eventRPF_ne_wildcard hP Finset.univ {h}

/-- When `P` is totally comparable, `outcomeToSpace P h ≠ .wildcard`. -/
theorem outcomeToSpace_ne_wildcard (P : RelProbFun Ω) (hP : P.TotallyComparable) (h : Ω) :
    outcomeToSpace P h ≠ .wildcard := by
  rw [outcomeToSpace_eq_eventRPF P hP h]
  exact P.eventRPF_ne_wildcard hP {h} Finset.univ

/-- When `P` is totally comparable, `1 ≤ branchMass P h`. -/
theorem branchMass_ge_one (P : RelProbFun Ω) (hP : P.TotallyComparable) (h : Ω) :
    1 ≤ branchMass P h := by
  classical
  have hnw : (∑ h' ∈ Finset.univ.erase h, P h' h) ≠ .wildcard :=
    (WildcardMagnitude.finset_sum_ne_wildcard_iff _ _).mpr fun h' _ ↦ hP h' h
  obtain ⟨y, hy⟩ := (WildcardMagnitude.ne_wildcard_iff_exists_val _).mp hnw
  rw [branchMass_def, ← Finset.add_sum_erase Finset.univ (fun h' ↦ P h' h) (Finset.mem_univ h),
    P.id_axiom h, hy, ← WildcardMagnitude.val_one, WildcardMagnitude.val_add_val,
    WildcardMagnitude.val_le_val]
  exact le_self_add

/-- When `P` is totally comparable, `0 < branchMass P h`. -/
theorem branchMass_pos (P : RelProbFun Ω) (hP : P.TotallyComparable) (h : Ω) :
    0 < branchMass P h := by
  have h1 : (0 : WildcardMagnitude) < 1 := by
    rw [← WildcardMagnitude.val_zero, ← WildcardMagnitude.val_one, WildcardMagnitude.val_lt_val]
    exact zero_lt_one
  exact lt_of_lt_of_le h1 (branchMass_ge_one P hP h)

/-- When `P` is totally comparable, `outcomeToSpace P h < ⊤`. -/
theorem outcomeToSpace_lt_top (P : RelProbFun Ω) (hP : P.TotallyComparable) (h : Ω) :
    outcomeToSpace P h < ⊤ := by
  rw [outcomeToSpace_eq_eventRPF P hP h]
  exact P.eventRPF_singleton_lt_top hP (Finset.mem_univ h)

/-- When `P` is totally comparable, `outcomeToSpace P h ≤ 1`. -/
theorem outcomeToSpace_le_one (P : RelProbFun Ω) (hP : P.TotallyComparable) (h : Ω) :
    outcomeToSpace P h ≤ 1 := by
  rw [outcomeToSpace_def, ← WildcardMagnitude.inv_one, WildcardMagnitude.inv_le_inv]
  exact branchMass_ge_one P hP h

/-- When `P` is totally comparable, `branchMass P h = ⊤` if and only if `h` is not an anchor of
`P`. -/
theorem branchMass_eq_top_iff_not_isAnchor (P : RelProbFun Ω) (hP : P.TotallyComparable) (h : Ω) :
    branchMass P h = ⊤ ↔ ¬ P.IsAnchor h := by
  rw [eq_top_iff_not_lt_top_of_ne_wildcard (branchMass_ne_wildcard P hP h),
    branchMass_lt_top_iff_isAnchor]

/-- When `P` is totally comparable, `outcomeToSpace P h = 0` if and only if `h` is not an anchor of
`P`. -/
theorem outcomeToSpace_eq_zero_iff_not_isAnchor (P : RelProbFun Ω) (hP : P.TotallyComparable)
    (h : Ω) : outcomeToSpace P h = 0 ↔ ¬ P.IsAnchor h := by
  rw [eq_zero_iff_not_pos_of_ne_wildcard (outcomeToSpace_ne_wildcard P hP h),
    outcomeToSpace_pos_iff_isAnchor]

/-- For an anchor `h` of a totally comparable RPF `P`,
`branchMass P h * outcomeToSpace P h = 1`. -/
theorem branchMass_mul_outcomeToSpace_of_isAnchor (P : RelProbFun Ω) (hP : P.TotallyComparable)
    {h : Ω} (ha : P.IsAnchor h) : branchMass P h * outcomeToSpace P h = 1 :=
  WildcardMagnitude.mul_inv_cancel_of_pos_of_lt_top (branchMass_pos P hP h)
    ((branchMass_lt_top_iff_isAnchor P h).mpr ha)

/-- For an anchor `h` of a totally comparable RPF `P`,
`outcomeToSpace P h * branchMass P h = 1`. -/
theorem outcomeToSpace_mul_branchMass_of_isAnchor (P : RelProbFun Ω) (hP : P.TotallyComparable)
    {h : Ω} (ha : P.IsAnchor h) : outcomeToSpace P h * branchMass P h = 1 := by
  rw [mul_comm]
  exact branchMass_mul_outcomeToSpace_of_isAnchor P hP ha

/-- Every outcome has finite `branchMass` if and only if `P` is totally mutually possible. -/
theorem forall_branchMass_lt_top_iff_totallyMutuallyPossible (P : RelProbFun Ω) :
    (∀ h : Ω, branchMass P h < ⊤) ↔ P.TotallyMutuallyPossible := by
  rw [P.totallyMutuallyPossible_iff_forall_isAnchor]
  exact forall_congr' fun h ↦ branchMass_lt_top_iff_isAnchor P h

/-- Every outcome has positive `outcomeToSpace` if and only if `P` is totally mutually
possible. -/
theorem forall_outcomeToSpace_pos_iff_totallyMutuallyPossible (P : RelProbFun Ω) :
    (∀ h : Ω, 0 < outcomeToSpace P h) ↔ P.TotallyMutuallyPossible := by
  rw [P.totallyMutuallyPossible_iff_forall_isAnchor]
  exact forall_congr' fun h ↦ outcomeToSpace_pos_iff_isAnchor P h

/-- In a totally comparable RPF `P`, `P h₁ h₂` is matched by
`outcomeToSpace P h₁ * branchMass P h₂`. -/
theorem matchedBy_outcomeToSpace_mul_branchMass (P : RelProbFun Ω) (hP : P.TotallyComparable)
    (h₁ h₂ : Ω) : P h₁ h₂ :≅ outcomeToSpace P h₁ * branchMass P h₂ := by
  have hcomp := (P.eventRPF hP).apply_comp {h₁} Finset.univ {h₂}
  rwa [P.eventRPF_singleton hP h₁ h₂, ← outcomeToSpace_eq_eventRPF P hP h₁,
    ← branchMass_eq_eventRPF P hP h₂] at hcomp

/-- In a totally comparable RPF `P`, `outcomeToSpace P h₁` is matched by
`P h₁ h₂ * outcomeToSpace P h₂`. -/
theorem outcomeToSpace_matchedBy_mul_outcomeToSpace (P : RelProbFun Ω) (hP : P.TotallyComparable)
    (h₁ h₂ : Ω) : outcomeToSpace P h₁ :≅ P h₁ h₂ * outcomeToSpace P h₂ := by
  have hcomp := (P.eventRPF hP).apply_comp {h₁} {h₂} Finset.univ
  rwa [← outcomeToSpace_eq_eventRPF P hP h₁, P.eventRPF_singleton hP h₁ h₂,
    ← outcomeToSpace_eq_eventRPF P hP h₂] at hcomp

/-- In a totally comparable RPF `P`, `branchMass P h₂` is matched by
`branchMass P h₁ * P h₁ h₂`. -/
theorem branchMass_matchedBy_mul (P : RelProbFun Ω) (hP : P.TotallyComparable) (h₁ h₂ : Ω) :
    branchMass P h₂ :≅ branchMass P h₁ * P h₁ h₂ := by
  have hcomp := (P.eventRPF hP).apply_comp Finset.univ {h₁} {h₂}
  rwa [← branchMass_eq_eventRPF P hP h₂, ← branchMass_eq_eventRPF P hP h₁,
    P.eventRPF_singleton hP h₁ h₂] at hcomp

end BranchMass

/-! ### Hierarchical Composition Function and Repaired Composition Theorem (`main.tex:1054–1102`) -/

section Composition

variable {ι : Type*} {Ω : ι → Type*} [∀ k, Fintype (Ω k)]

/-- Hierarchical composition function on `Σ k, Ω k` combining component RPFs `P k` via a top-level
RPF `P_top` on `ι`. Within the same component `k` it keeps `P k`; across distinct components
`k₁ ≠ k₂` it returns `outcomeToSpace (P k₁) i₁ * P_top k₁ k₂ * branchMass (P k₂) i₂`. -/
noncomputable def composeFun (P_top : RelProbFun ι) (P : ∀ k, RelProbFun (Ω k))
    (x y : Σ k, Ω k) : WildcardMagnitude :=
  @dite _ (x.1 = y.1) (Classical.propDecidable _)
    (fun h ↦ P x.1 x.2 (h ▸ y.2))
    (fun _ ↦ outcomeToSpace (P x.1) x.2 * P_top x.1 y.1 * branchMass (P y.1) y.2)

/-- Unfolding formula for `composeFun`. -/
theorem composeFun_def (P_top : RelProbFun ι) (P : ∀ k, RelProbFun (Ω k))
    (x y : Σ k, Ω k) :
    composeFun P_top P x y =
      @dite _ (x.1 = y.1) (Classical.propDecidable _)
        (fun h ↦ P x.1 x.2 (h ▸ y.2))
        (fun _ ↦ outcomeToSpace (P x.1) x.2 * P_top x.1 y.1 * branchMass (P y.1) y.2) :=
  rfl

/-- Within the same component (`x.1 = y.1`), `composeFun` evaluates directly to `P x.1`. -/
theorem composeFun_same (P_top : RelProbFun ι) (P : ∀ k, RelProbFun (Ω k))
    {x y : Σ k, Ω k} (h : x.1 = y.1) :
    composeFun P_top P x y = P x.1 x.2 (h ▸ y.2) := by
  rw [composeFun_def]
  simp only [h, ↓reduceDIte]

/-- Within the same component `k`, `composeFun P_top P ⟨k, i⟩ ⟨k, j⟩ = P k i j`. -/
@[simp] theorem composeFun_mk_same (P_top : RelProbFun ι) (P : ∀ k, RelProbFun (Ω k))
    (k : ι) (i j : Ω k) : composeFun P_top P ⟨k, i⟩ ⟨k, j⟩ = P k i j :=
  composeFun_same P_top P (x := ⟨k, i⟩) (y := ⟨k, j⟩) rfl

/-- Across distinct components (`x.1 ≠ y.1`), `composeFun` factors through `outcomeToSpace`,
`P_top`, and `branchMass`. -/
theorem composeFun_of_ne (P_top : RelProbFun ι) (P : ∀ k, RelProbFun (Ω k))
    {x y : Σ k, Ω k} (hne : x.1 ≠ y.1) :
    composeFun P_top P x y =
      outcomeToSpace (P x.1) x.2 * P_top x.1 y.1 * branchMass (P y.1) y.2 := by
  rw [composeFun_def]
  simp only [hne, ↓reduceDIte]

/-- Across distinct components `k₁ ≠ k₂`, `composeFun P_top P ⟨k₁, i⟩ ⟨k₂, j⟩` equals
`outcomeToSpace (P k₁) i * P_top k₁ k₂ * branchMass (P k₂) j`. -/
theorem composeFun_mk_of_ne (P_top : RelProbFun ι) (P : ∀ k, RelProbFun (Ω k))
    {k₁ k₂ : ι} (hne : k₁ ≠ k₂) (i : Ω k₁) (j : Ω k₂) :
    composeFun P_top P ⟨k₁, i⟩ ⟨k₂, j⟩ =
      outcomeToSpace (P k₁) i * P_top k₁ k₂ * branchMass (P k₂) j :=
  composeFun_of_ne P_top P (x := ⟨k₁, i⟩) (y := ⟨k₂, j⟩) hne

/-- `composeFun` satisfies the identity axiom on every outcome `x : Σ k, Ω k`. -/
@[simp] theorem composeFun_self (P_top : RelProbFun ι) (P : ∀ k, RelProbFun (Ω k))
    (x : Σ k, Ω k) : composeFun P_top P x x = 1 := by
  rw [composeFun_same P_top P rfl, (P x.1).id_axiom x.2]

/-- `composeFun` satisfies the inverse axiom for all pairs `x y : Σ k, Ω k`. -/
theorem composeFun_inv (P_top : RelProbFun ι) (P : ∀ k, RelProbFun (Ω k))
    (x y : Σ k, Ω k) : composeFun P_top P x y = (composeFun P_top P y x)⁻¹ := by
  rcases x with ⟨k₁, i⟩
  rcases y with ⟨k₂, j⟩
  by_cases h : k₁ = k₂
  · subst h
    rw [composeFun_mk_same, composeFun_mk_same, (P k₁).inv_axiom i j]
  · have h' : k₂ ≠ k₁ := Ne.symm h
    rw [composeFun_mk_of_ne P_top P h, composeFun_mk_of_ne P_top P h',
      WildcardMagnitude.mul_inv, WildcardMagnitude.mul_inv, outcomeToSpace_inv,
      P_top.inv_apply k₂ k₁, branchMass_inv]
    ac_rfl

/-- When all component RPFs `P k` are totally comparable, `composeFun P_top P` satisfies the
composition axiom across all five index-equality cases. -/
theorem composeFun_comp_of_totallyComparable (P_top : RelProbFun ι)
    (P : ∀ k, RelProbFun (Ω k)) (hP : ∀ k, (P k).TotallyComparable)
    (x₁ x₂ x₃ : Σ k, Ω k) :
    composeFun P_top P x₁ x₃ :≅ composeFun P_top P x₁ x₂ * composeFun P_top P x₂ x₃ := by
  rcases x₁ with ⟨k₁, i₁⟩
  rcases x₂ with ⟨k₂, i₂⟩
  rcases x₃ with ⟨k₃, i₃⟩
  by_cases h12 : k₁ = k₂
  · subst h12
    by_cases h23 : k₁ = k₃
    · subst h23
      rw [composeFun_mk_same, composeFun_mk_same, composeFun_mk_same]
      exact (P k₁).comp_axiom i₁ i₂ i₃
    · rw [composeFun_mk_of_ne P_top P h23, composeFun_mk_same, composeFun_mk_of_ne P_top P h23,
        ← mul_assoc (P k₁ i₁ i₂), ← mul_assoc (P k₁ i₁ i₂)]
      exact ((outcomeToSpace_matchedBy_mul_outcomeToSpace (P k₁) (hP k₁) i₁ i₂).mul
        (WildcardMagnitude.matchedBy_refl _)).mul (WildcardMagnitude.matchedBy_refl _)
  · by_cases h23 : k₂ = k₃
    · subst h23
      rw [composeFun_mk_of_ne P_top P h12, composeFun_mk_of_ne P_top P h12, composeFun_mk_same,
        mul_assoc (outcomeToSpace (P k₁) i₁ * P_top k₁ k₂)]
      exact (WildcardMagnitude.matchedBy_refl _).mul
        (branchMass_matchedBy_mul (P k₂) (hP k₂) i₂ i₃)
    · by_cases h13 : k₁ = k₃
      · subst h13
        rw [composeFun_mk_same, composeFun_mk_of_ne P_top P h12,
          composeFun_mk_of_ne P_top P h23]
        have hreg :
            (outcomeToSpace (P k₁) i₁ * P_top k₁ k₂ * branchMass (P k₂) i₂) *
                (outcomeToSpace (P k₂) i₂ * P_top k₂ k₁ * branchMass (P k₁) i₃) =
              (outcomeToSpace (P k₁) i₁ * branchMass (P k₁) i₃) *
                ((P_top k₁ k₂ * P_top k₂ k₁) *
                  (branchMass (P k₂) i₂ * outcomeToSpace (P k₂) i₂)) := by
          ac_rfl
        rw [hreg]
        have hA := matchedBy_outcomeToSpace_mul_branchMass (P k₁) (hP k₁) i₁ i₃
        have hB : (1 : WildcardMagnitude) :≅ P_top k₁ k₂ * P_top k₂ k₁ := by
          rw [P_top.apply_inv k₂ k₁]
          exact WildcardMagnitude.one_matchedBy_mul_inv (P_top k₁ k₂)
        have hC : (1 : WildcardMagnitude) :≅
            branchMass (P k₂) i₂ * outcomeToSpace (P k₂) i₂ :=
          WildcardMagnitude.one_matchedBy_mul_inv (branchMass (P k₂) i₂)
        have hcomb := hA.mul (hB.mul hC)
        simpa only [mul_one] using hcomb
      · rw [composeFun_mk_of_ne P_top P h13, composeFun_mk_of_ne P_top P h12,
          composeFun_mk_of_ne P_top P h23]
        have hreg :
            (outcomeToSpace (P k₁) i₁ * P_top k₁ k₂ * branchMass (P k₂) i₂) *
                (outcomeToSpace (P k₂) i₂ * P_top k₂ k₃ * branchMass (P k₃) i₃) =
              outcomeToSpace (P k₁) i₁ *
                ((P_top k₁ k₂ * P_top k₂ k₃) *
                  (branchMass (P k₂) i₂ * outcomeToSpace (P k₂) i₂)) *
                branchMass (P k₃) i₃ := by
          ac_rfl
        rw [hreg]
        have htop : P_top k₁ k₃ :≅ (P_top k₁ k₂ * P_top k₂ k₃) *
            (branchMass (P k₂) i₂ * outcomeToSpace (P k₂) i₂) := by
          have hC : (1 : WildcardMagnitude) :≅
              branchMass (P k₂) i₂ * outcomeToSpace (P k₂) i₂ :=
            WildcardMagnitude.one_matchedBy_mul_inv (branchMass (P k₂) i₂)
          simpa only [mul_one] using (P_top.comp_axiom k₁ k₂ k₃).mul hC
        exact ((WildcardMagnitude.matchedBy_refl _).mul htop).mul
          (WildcardMagnitude.matchedBy_refl _)

/-- Repaired hierarchical composition theorem (`main.tex:1074-1076`): when every component `P k` is
totally comparable, `composeFun P_top P` defines a valid `RelProbFun` on `Σ k, Ω k`. -/
noncomputable def composeRPF (P_top : RelProbFun ι) (P : ∀ k, RelProbFun (Ω k))
    (hP : ∀ k, (P k).TotallyComparable) : RelProbFun (Σ k, Ω k) where
  toFun := composeFun P_top P
  id_axiom := composeFun_self P_top P
  inv_axiom := composeFun_inv P_top P
  comp_axiom := composeFun_comp_of_totallyComparable P_top P hP

/-- Evaluating `composeRPF P_top P hP` reduces to `composeFun P_top P`. -/
@[simp] theorem composeRPF_apply (P_top : RelProbFun ι) (P : ∀ k, RelProbFun (Ω k))
    (hP : ∀ k, (P k).TotallyComparable) (x y : Σ k, Ω k) :
    composeRPF P_top P hP x y = composeFun P_top P x y := rfl

/-- Within the same component `k`, `composeRPF` agrees with `P k`. -/
theorem composeRPF_same (P_top : RelProbFun ι) (P : ∀ k, RelProbFun (Ω k))
    (hP : ∀ k, (P k).TotallyComparable) (k : ι) (i j : Ω k) :
    composeRPF P_top P hP ⟨k, i⟩ ⟨k, j⟩ = P k i j :=
  composeFun_mk_same P_top P k i j

/-- Across distinct components `k₁ ≠ k₂`, `composeRPF` factors via `outcomeToSpace`, `P_top`,
and `branchMass`. -/
theorem composeRPF_of_ne (P_top : RelProbFun ι) (P : ∀ k, RelProbFun (Ω k))
    (hP : ∀ k, (P k).TotallyComparable) {k₁ k₂ : ι} (hne : k₁ ≠ k₂) (i : Ω k₁) (j : Ω k₂) :
    composeRPF P_top P hP ⟨k₁, i⟩ ⟨k₂, j⟩ =
      outcomeToSpace (P k₁) i * P_top k₁ k₂ * branchMass (P k₂) j :=
  composeFun_mk_of_ne P_top P hne i j

/-- Across distinct components `k₁ ≠ k₂`, `composeRPF` matches equation
`P(h_{k₁, i}, h_{k₂, j}) = P_{k₁}(h_{k₁, i}, Ω_{k₁}) * P_⊤(k₁, k₂) * P_{k₂}(Ω_{k₂}, h_{k₂, j})`
expressed using `RelProbFun.eventRPF`. -/
theorem composeRPF_of_ne_eventRPF (P_top : RelProbFun ι) (P : ∀ k, RelProbFun (Ω k))
    (hP : ∀ k, (P k).TotallyComparable) {k₁ k₂ : ι} (hne : k₁ ≠ k₂) (i : Ω k₁) (j : Ω k₂) :
    composeRPF P_top P hP ⟨k₁, i⟩ ⟨k₂, j⟩ =
      (P k₁).eventRPF (hP k₁) {i} Finset.univ * P_top k₁ k₂ *
        (P k₂).eventRPF (hP k₂) Finset.univ {j} := by
  rw [composeRPF_of_ne P_top P hP hne i j, outcomeToSpace_eq_eventRPF (P k₁) (hP k₁) i,
    branchMass_eq_eventRPF (P k₂) (hP k₂) j]

end Composition

/-! ### Total Comparability and Total Mutual Possibility Characterization (`main.tex:1104–1143`) -/

section ComparabilityCharacterization

variable {ι : Type*} {Ω : ι → Type*} [∀ k, Fintype (Ω k)] [∀ k, Nonempty (Ω k)]

/-- Necessary and sufficient conditions for `composeFun P_top P` to avoid `.wildcard` everywhere
(`main.tex:1104-1143`):
(i) `P_top` and every component `P k` are totally comparable;
(ii) at most one component fails to be totally mutually possible;
(iii) if component `k` is not totally mutually possible, then every `j : ι` is possible with
respect to `k` under `P_top`. -/
theorem totallyComparable_composeFun_iff (P_top : RelProbFun ι)
    (P : ∀ k, RelProbFun (Ω k)) :
    (∀ x y : Σ k, Ω k, composeFun P_top P x y ≠ .wildcard) ↔
      P_top.TotallyComparable ∧
      (∀ k, (P k).TotallyComparable) ∧
      Set.Subsingleton {k : ι | ¬ (P k).TotallyMutuallyPossible} ∧
      (∀ k, ¬ (P k).TotallyMutuallyPossible → ∀ j : ι, P_top.Possible j k) := by
  constructor
  · intro hcomp
    have hP : ∀ k, (P k).TotallyComparable := fun k i₁ i₂ ↦ by
      simpa [composeFun_mk_same] using hcomp ⟨k, i₁⟩ ⟨k, i₂⟩
    have hTop : P_top.TotallyComparable := fun k₁ k₂ ↦ by
      by_cases h : k₁ = k₂
      · subst h; exact P_top.comparable_self k₁
      · obtain ⟨i₁⟩ := ‹∀ k, Nonempty (Ω k)› k₁
        obtain ⟨i₂⟩ := ‹∀ k, Nonempty (Ω k)› k₂
        have hxy := hcomp ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
        rw [composeFun_mk_of_ne P_top P h] at hxy
        intro hwc
        apply hxy
        rw [hwc, WildcardMagnitude.mul_wildcard, WildcardMagnitude.wildcard_mul]
    have hSub : Set.Subsingleton {k : ι | ¬ (P k).TotallyMutuallyPossible} := by
      intro k₁ hk₁ k₂ hk₂
      by_contra hne
      rw [Set.mem_ofPred_eq, (P k₁).totallyMutuallyPossible_iff_forall_isAnchor] at hk₁
      rw [Set.mem_ofPred_eq, (P k₂).totallyMutuallyPossible_iff_forall_isAnchor] at hk₂
      push Not at hk₁ hk₂
      obtain ⟨i₁, hi₁⟩ := hk₁
      obtain ⟨i₂, hi₂⟩ := hk₂
      have hout : outcomeToSpace (P k₁) i₁ = 0 :=
        (outcomeToSpace_eq_zero_iff_not_isAnchor (P k₁) (hP k₁) i₁).mpr hi₁
      have hbr : branchMass (P k₂) i₂ = ⊤ :=
        (branchMass_eq_top_iff_not_isAnchor (P k₂) (hP k₂) i₂).mpr hi₂
      have hxy := hcomp ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
      rw [composeFun_mk_of_ne P_top P hne, hout, hbr, mul_right_comm,
        WildcardMagnitude.zero_mul_top, WildcardMagnitude.wildcard_mul] at hxy
      exact hxy rfl
    have hPoss : ∀ k, ¬ (P k).TotallyMutuallyPossible → ∀ j : ι, P_top.Possible j k := by
      intro k hk j
      by_cases hjk : j = k
      · subst hjk; exact P_top.possible_self j
      · rw [(P k).totallyMutuallyPossible_iff_forall_isAnchor] at hk
        push Not at hk
        obtain ⟨i₂, hi₂⟩ := hk
        obtain ⟨i₁⟩ := ‹∀ k, Nonempty (Ω k)› j
        have hbr : branchMass (P k) i₂ = ⊤ :=
          (branchMass_eq_top_iff_not_isAnchor (P k) (hP k) i₂).mpr hi₂
        have hxy := hcomp ⟨j, i₁⟩ ⟨k, i₂⟩
        rw [composeFun_mk_of_ne P_top P hjk, hbr] at hxy
        by_contra hnp
        rcases P_top.possible_or_impossible_of_comparable (hTop j k) with hp | himp
        · exact hnp hp
        · rw [(P_top.impossible_iff j k).mp himp, mul_assoc, WildcardMagnitude.zero_mul_top,
            WildcardMagnitude.mul_wildcard] at hxy
          exact hxy rfl
    exact ⟨hTop, hP, hSub, hPoss⟩
  · rintro ⟨hTop, hP, hSub, hPoss⟩ x y
    rcases x with ⟨k₁, i₁⟩
    rcases y with ⟨k₂, i₂⟩
    by_cases h : k₁ = k₂
    · subst h
      rw [composeFun_mk_same]
      exact hP k₁ i₁ i₂
    · rw [composeFun_mk_of_ne P_top P h]
      set a := outcomeToSpace (P k₁) i₁
      set b := P_top k₁ k₂
      set c := branchMass (P k₂) i₂
      have ha_nw : a ≠ .wildcard := outcomeToSpace_ne_wildcard (P k₁) (hP k₁) i₁
      have hb_nw : b ≠ .wildcard := hTop k₁ k₂
      have hc_nw : c ≠ .wildcard := branchMass_ne_wildcard (P k₂) (hP k₂) i₂
      have ha_lt : a < ⊤ := outcomeToSpace_lt_top (P k₁) (hP k₁) i₁
      have hc_pos : 0 < c := branchMass_pos (P k₂) (hP k₂) i₂
      have hab_nw : a * b ≠ .wildcard := by
        rw [ne_eq, WildcardMagnitude.mul_eq_wildcard_iff]
        rintro (haw | hbw | ⟨ha0, hbtop⟩ | ⟨hatop, _⟩)
        · exact ha_nw haw
        · exact hb_nw hbw
        · have hnot1 : ¬ (P k₁).IsAnchor i₁ :=
            (outcomeToSpace_eq_zero_iff_not_isAnchor (P k₁) (hP k₁) i₁).mp ha0
          have hntmp1 : ¬ (P k₁).TotallyMutuallyPossible := by
            rw [(P k₁).totallyMutuallyPossible_iff_forall_isAnchor]
            exact fun hall ↦ hnot1 (hall i₁)
          have hlt_top : P_top k₁ k₂ < ⊤ :=
            (P_top.possible_iff_inv_lt_top k₂ k₁).mp (hPoss k₁ hntmp1 k₂)
          exact hlt_top.ne hbtop
        · exact ha_lt.ne hatop
      rw [ne_eq, WildcardMagnitude.mul_eq_wildcard_iff]
      rintro (habw | hcw | ⟨hab0, hctop⟩ | ⟨_, hc0⟩)
      · exact hab_nw habw
      · exact hc_nw hcw
      · have hnot2 : ¬ (P k₂).IsAnchor i₂ :=
          (branchMass_eq_top_iff_not_isAnchor (P k₂) (hP k₂) i₂).mp hctop
        have hntmp2 : ¬ (P k₂).TotallyMutuallyPossible := by
          rw [(P k₂).totallyMutuallyPossible_iff_forall_isAnchor]
          exact fun hall ↦ hnot2 (hall i₂)
        have htmp1 : (P k₁).TotallyMutuallyPossible := by
          by_contra hntmp1
          exact h (hSub hntmp1 hntmp2)
        have ha_pos : 0 < a :=
          (forall_outcomeToSpace_pos_iff_totallyMutuallyPossible (P k₁)).mpr htmp1 i₁
        have hb_pos : 0 < b := hPoss k₂ hntmp2 k₁
        exact (WildcardMagnitude.mul_pos_of_pos ha_pos hb_pos).ne' hab0
      · exact hc_pos.ne' hc0

/-- Total comparability characterization for `composeRPF P_top P hP`: `composeRPF P_top P hP` is
totally comparable if and only if `P_top` is totally comparable, at most one component fails to be
totally mutually possible, and any such component satisfies `∀ j, P_top.Possible j k`. -/
theorem totallyComparable_composeRPF_iff (P_top : RelProbFun ι)
    (P : ∀ k, RelProbFun (Ω k)) (hP : ∀ k, (P k).TotallyComparable) :
    (composeRPF P_top P hP).TotallyComparable ↔
      P_top.TotallyComparable ∧
      Set.Subsingleton {k : ι | ¬ (P k).TotallyMutuallyPossible} ∧
      (∀ k, ¬ (P k).TotallyMutuallyPossible → ∀ j : ι, P_top.Possible j k) := by
  rw [RelProbFun.totallyComparable_iff]
  simp only [composeRPF_apply]
  rw [totallyComparable_composeFun_iff]
  exact ⟨fun ⟨hTop, _, hSub, hPoss⟩ ↦ ⟨hTop, hSub, hPoss⟩,
    fun ⟨hTop, hSub, hPoss⟩ ↦ ⟨hTop, hP, hSub, hPoss⟩⟩

/-- Total mutual possibility characterization for `composeRPF P_top P hP`: the composed RPF is
totally mutually possible if and only if `P_top` and every component `P k` are totally mutually
possible. -/
theorem totallyMutuallyPossible_composeRPF_iff (P_top : RelProbFun ι)
    (P : ∀ k, RelProbFun (Ω k)) (hP : ∀ k, (P k).TotallyComparable) :
    (composeRPF P_top P hP).TotallyMutuallyPossible ↔
      P_top.TotallyMutuallyPossible ∧ ∀ k, (P k).TotallyMutuallyPossible := by
  constructor
  · intro htmp
    have hcomp : ∀ k, (P k).TotallyMutuallyPossible := fun k i₁ i₂ ↦ by
      have hm := htmp ⟨k, i₁⟩ ⟨k, i₂⟩
      rwa [RelProbFun.mutuallyPossible_iff, composeRPF_apply, composeFun_mk_same] at hm
    refine ⟨fun k₁ k₂ ↦ ?_, hcomp⟩
    by_cases h : k₁ = k₂
    · subst h; exact P_top.mutuallyPossible_self k₁
    · obtain ⟨i₁⟩ := ‹∀ k, Nonempty (Ω k)› k₁
      obtain ⟨i₂⟩ := ‹∀ k, Nonempty (Ω k)› k₂
      have hm := htmp ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
      rw [RelProbFun.mutuallyPossible_iff, composeRPF_apply, composeFun_mk_of_ne P_top P h,
        WildcardMagnitude.mul_pos_iff, WildcardMagnitude.mul_pos_iff,
        WildcardMagnitude.mul_lt_top_iff, WildcardMagnitude.mul_lt_top_iff] at hm
      exact ⟨hm.1.1.2, hm.2.1.2⟩
  · rintro ⟨htop, hcomp⟩ ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
    rw [RelProbFun.mutuallyPossible_iff, composeRPF_apply]
    by_cases h : k₁ = k₂
    · subst h
      rw [composeFun_mk_same]
      exact (RelProbFun.mutuallyPossible_iff _ _ _).mp (hcomp k₁ i₁ i₂)
    · rw [composeFun_mk_of_ne P_top P h]
      have ha0 : 0 < outcomeToSpace (P k₁) i₁ :=
        (forall_outcomeToSpace_pos_iff_totallyMutuallyPossible (P k₁)).mpr (hcomp k₁) i₁
      have hat : outcomeToSpace (P k₁) i₁ < ⊤ := outcomeToSpace_lt_top (P k₁) (hP k₁) i₁
      have hb := (P_top.mutuallyPossible_iff k₁ k₂).mp (htop k₁ k₂)
      have hc0 : 0 < branchMass (P k₂) i₂ := branchMass_pos (P k₂) (hP k₂) i₂
      have hct : branchMass (P k₂) i₂ < ⊤ :=
        (forall_branchMass_lt_top_iff_totallyMutuallyPossible (P k₂)).mpr (hcomp k₂) i₂
      exact ⟨WildcardMagnitude.mul_pos_of_pos (WildcardMagnitude.mul_pos_of_pos ha0 hb.1) hc0,
        WildcardMagnitude.mul_lt_top_of_lt_top (WildcardMagnitude.mul_lt_top_of_lt_top hat hb.2)
          hct⟩

end ComparabilityCharacterization

end Papers.arxiv_2212_14555
