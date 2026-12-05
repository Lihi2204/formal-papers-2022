module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, "A matrix for counting paths in
   acyclic colored digraphs", arXiv:2204.03367 (v1), https://arxiv.org/abs/2204.03367, DOI:
   https://doi.org/10.1007/s00373-024-02785-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03367.ColoredDigraph
public import Papers.arxiv_2204_03367.LinearSubdigraph
public import Papers.arxiv_2204_03367.Singularity
public import Papers.arxiv_2204_03367.InvolutionBasics
public import Papers.arxiv_2204_03367.DiagramWitnesses

import Mathlib.Tactic

/-!
# Sign-Reversing Involution on Complex Linear Subdigraphs

This module formalizes the sign-reversing, weight-preserving involution `involution` on complex
linear subdigraphs from Section 3 of Sudip Bera, *A matrix for counting paths in acyclic colored
digraphs* (`arXiv:2204.03367`, `GEN_OF_STANLEY_THM_5__R1_7_4_22_.tex`), building on the singularity
selection and swap vertices in `Papers.arxiv_2204_03367.InvolutionBasics` and the 11-vertex
diagram witnesses in `Papers.arxiv_2204_03367.DiagramWitnesses` to prove that complex linear
subdigraphs cancel in the graphical determinant expansion.

## Main declarations

* **Involution and properties**: `LinearSubdigraph.involution`, `LinearSubdigraph.involution_def`,
  `LinearSubdigraph.involution_of_not_isComplex`, `LinearSubdigraph.involution_of_isEnclosedBy`,
  `LinearSubdigraph.involution_of_not_isEnclosedBy`, `LinearSubdigraph.isComplex_involution`,
  `LinearSubdigraph.isComplex_involution_iff`, `LinearSubdigraph.minSingularInitial_involution`,
  `LinearSubdigraph.minSingularityPoint_involution`, `LinearSubdigraph.involution_case1_to_case2`,
  `LinearSubdigraph.involution_case2_to_case1`, `LinearSubdigraph.involution_involutive`,
  `LinearSubdigraph.orbitCount_involution_case1`, `LinearSubdigraph.orbitCount_involution_case2`,
  `LinearSubdigraph.involution_ne_self`, `LinearSubdigraph.permWeight_involution`,
  `LinearSubdigraph.permWeight_involution_coloredPathMatrix`.
* **Determinant cancellation**: `LinearSubdigraph.sum_isComplex_eq_zero`,
  `LinearSubdigraph.det_eq_sum_not_isComplex`,
  `LinearSubdigraph.det_coloredPathMatrix_eq_sum_not_isComplex`.
* **Worked 11-vertex involution witnesses**: `LinearSubdigraph.involution_diagram1Perm`,
  `LinearSubdigraph.involution_diagram2Perm`,
  `LinearSubdigraph.diagram2_not_isIncreasingPath_to_idiPeak`,
  `LinearSubdigraph.permCycleStd_diagram2Perm_zero`,
  `LinearSubdigraph.diagram2_no_idiPath_from_cycleMin`.

## Source correspondence

* Section 3 (lines 284–323 of `GEN_OF_STANLEY_THM_5__R1_7_4_22_.tex`):
  `LinearSubdigraph.involution`, `LinearSubdigraph.involution_involutive`,
  `LinearSubdigraph.orbitCount_involution_case1`, `LinearSubdigraph.orbitCount_involution_case2`,
  `LinearSubdigraph.permWeight_involution`, `LinearSubdigraph.sum_isComplex_eq_zero`,
  `LinearSubdigraph.det_eq_sum_not_isComplex`,
  `LinearSubdigraph.det_coloredPathMatrix_eq_sum_not_isComplex` (using
  `LinearSubdigraph.minSingularInitial`, `LinearSubdigraph.minSingularityPoint`,
  `LinearSubdigraph.case1SwapVertex`, and `LinearSubdigraph.case2SwapVertex` from
  `InvolutionBasics`).
* Section 3, Example (lines 324–330 and ):
  `LinearSubdigraph.involution_diagram1Perm`, `LinearSubdigraph.involution_diagram2Perm`,
  `LinearSubdigraph.diagram2_not_isIncreasingPath_to_idiPeak`,
  `LinearSubdigraph.permCycleStd_diagram2Perm_zero`,
  `LinearSubdigraph.diagram2_no_idiPath_from_cycleMin`.

## Formalization notes

In Case 2 (line 306 of `GEN_OF_STANLEY_THM_5__R1_7_4_22_.tex`), the prose writes that the
smallest point of singularity $u'_t$ is the corner of an IDI path from the cycle minimum $u_1$.
In general, the initial increasing segment may start later (e.g., in `diagram2Perm` of
, $u_1 = 0$, $u'_t = 3$, and no IDI path to $3$ along
`permCycleStd diagram2Perm 0` starts at $0$: `diagram2_no_idiPath_from_cycleMin`). The proof only
uses `IsIDICorner` at $u'_t$ and the unique down-step vertex $u_q$ after $u'_t$ crossing $u'_t$.
-/

namespace Papers.arxiv_2204_03367

namespace LinearSubdigraph

@[expose] public section

/-! ### The sign-reversing, weight-preserving involution -/

section InvolutionHelpers

variable {V : Type*} [Fintype V] [LinearOrder V]

private lemma isPointOfSingularity_of_cycle_fixed {σ τ : Equiv.Perm V} {u z : V}
    (hfixed : ∀ x : V, τ x ≠ x ↔ σ x ≠ x)
    (hsame_iff : ∀ y : V, τ.SameCycle u y ↔ σ.SameCycle u y)
    (hact : ∀ y : V, σ.SameCycle u y → τ y = σ y ∧ τ⁻¹ y = σ⁻¹ y)
    (hz : IsPointOfSingularity τ u z) : IsPointOfSingularity σ u z := by
  have hmin : cycleMin τ u = cycleMin σ u := le_antisymm
    (le_cycleMin_iff.mpr fun y hy ↦ cycleMin_le ((hsame_iff y).mpr hy))
    (le_cycleMin_iff.mpr fun y hy ↦ cycleMin_le ((hsame_iff y).mp hy))
  have hmax : cycleMax τ u = cycleMax σ u := le_antisymm
    (Finset.max'_le _ _ _ fun y hy ↦ le_cycleMax ((hsame_iff y).mp (mem_sameCycleFinset.mp hy)))
    (Finset.max'_le _ _ _ fun y hy ↦ le_cycleMax ((hsame_iff y).mpr (mem_sameCycleFinset.mp hy)))
  rw [isPointOfSingularity_def] at hz ⊢; rcases hz with henc | ⟨hsame, hidi⟩
  · rw [isEnclosedBy_def] at henc ⊢; exact Or.inl ⟨fun h ↦ henc.1 ((hsame_iff z).mpr h),
      (hfixed z).mp henc.2.1, hmin ▸ henc.2.2.1, hmax ▸ henc.2.2.2⟩
  · have hsuz : σ.SameCycle u z := (hsame_iff z).mp hsame; obtain ⟨hτz, hτinv⟩ := hact z hsuz
    have hmin_z : cycleMin τ z = cycleMin σ z := by
      rw [cycleMin_congr hsame.symm, cycleMin_congr hsuz.symm, hmin]
    rw [isIDICorner_iff] at hidi ⊢; exact Or.inr ⟨hsuz, hmin_z ▸ hidi.1, hτinv ▸ hidi.2.1,
      hτz ▸ hidi.2.2⟩

private lemma not_isSingularCycle_of_lt_minSingularInitial [DecidableEq V] {σ : Equiv.Perm V}
    (hσ : IsComplex σ) {a b u : V} (τ : Equiv.Perm V) (hτ_eq : τ = σ * Equiv.swap a b)
    (hu_lt : u < minSingularInitial σ hσ) (hfixed : ∀ x : V, τ x ≠ x ↔ σ x ≠ x)
    (hsame_u : ∀ y : V, τ.SameCycle u y ↔ σ.SameCycle u y)
    (hna : ¬ σ.SameCycle u a) (hnb : ¬ σ.SameCycle u b) : ¬ IsSingularCycle τ u := by
  intro hsing; obtain ⟨z, hz⟩ := (isSingularCycle_def τ u).mp hsing
  have hact_u : ∀ y : V, σ.SameCycle u y → τ y = σ y ∧ τ⁻¹ y = σ⁻¹ y := fun y huy ↦ by
    have hya : y ≠ a := fun h ↦ hna (h ▸ huy); have hyb : y ≠ b := fun h ↦ hnb (h ▸ huy)
    have hinv_same := huy.trans (Equiv.Perm.sameCycle_symm_apply_right.mpr .rfl)
    have hinv_a : σ⁻¹ y ≠ a := fun h ↦ hna (h ▸ hinv_same)
    have hinv_b : σ⁻¹ y ≠ b := fun h ↦ hnb (h ▸ hinv_same)
    have hτ_invy : τ (σ⁻¹ y) = y := by
      rw [hτ_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hinv_a hinv_b]; simp
    exact ⟨by rw [hτ_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hya hyb],
      Equiv.Perm.inv_eq_iff_eq.mpr hτ_invy.symm⟩
  exact (not_lt_of_ge (minSingularInitial_le_of_isSingularCycle hσ ((isSingularCycle_def σ u).mpr
    ⟨z, isPointOfSingularity_of_cycle_fixed hfixed hsame_u hact_u hz⟩))) hu_lt

private lemma isIDICorner_of_mul_swap_of_lt [DecidableEq V] {σ : Equiv.Perm V} {hσ : IsComplex σ}
    {a b z : V} (τ : Equiv.Perm V) (hτ_eq : τ = σ * Equiv.swap a b)
    (hz_lt : z < minSingularityPoint σ hσ) (hw_lt_a : minSingularityPoint σ hσ < a)
    (hw_lt_b : minSingularityPoint σ hσ < b)
    (hmin_eq : cycleMin σ z = cycleMin τ z) (hidi : IsIDICorner τ z) : IsIDICorner σ z := by
  rw [isIDICorner_iff] at hidi ⊢
  have hz_lt_σz : z < σ z := by
    have hτz : τ z = σ z := by rw [hτ_eq, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (hz_lt.trans hw_lt_a).ne (hz_lt.trans hw_lt_b).ne]
    exact hτz ▸ hidi.2.2
  have hz_lt_σinvz : z < σ⁻¹ z := by
    by_cases hinv_a : σ⁻¹ z = a; · exact hinv_a ▸ hz_lt.trans hw_lt_a
    · by_cases hinv_b : σ⁻¹ z = b; · exact hinv_b ▸ hz_lt.trans hw_lt_b
      · have hτ_invz : τ (σ⁻¹ z) = z := by
          rw [hτ_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hinv_a hinv_b]; simp
        exact (Equiv.Perm.inv_eq_iff_eq.mpr hτ_invz.symm) ▸ hidi.2.1
  exact ⟨hmin_eq ▸ hidi.1, hz_lt_σinvz, hz_lt_σz⟩
end InvolutionHelpers

section Involution

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The sign-reversing, weight-preserving involution on `Equiv.Perm V` (identity on non-complex
permutations): Case 1 multiplies `σ` on the right by `Equiv.swap v_j (σ⁻¹ w)` to merge cycles of
`v₁` and `w`; Case 2 multiplies by `Equiv.swap (σ⁻¹ w) u_q` to split off a cycle containing `w`. -/
noncomputable def involution [DecidableEq V] (σ : Equiv.Perm V) : Equiv.Perm V :=
  if hσ : IsComplex σ then
    if henc : IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ) then
      σ * Equiv.swap (case1SwapVertex σ hσ henc) (σ⁻¹ (minSingularityPoint σ hσ))
    else σ * Equiv.swap (σ⁻¹ (minSingularityPoint σ hσ)) (case2SwapVertex σ hσ henc)
  else σ

/-- Defining formula for `involution`. -/
theorem involution_def [DecidableEq V] (σ : Equiv.Perm V) :
    involution σ = if hσ : IsComplex σ then
      if henc : IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ) then
        σ * Equiv.swap (case1SwapVertex σ hσ henc) (σ⁻¹ (minSingularityPoint σ hσ))
      else σ * Equiv.swap (σ⁻¹ (minSingularityPoint σ hσ)) (case2SwapVertex σ hσ henc)
    else σ := rfl

/-- On non-complex linear subdigraphs, `involution` is the identity. -/
@[simp] theorem involution_of_not_isComplex [DecidableEq V] {σ : Equiv.Perm V}
    (h : ¬ IsComplex σ) : involution σ = σ := by simp [involution, h]

/-- Evaluation of `involution` in Case 1. -/
theorem involution_of_isEnclosedBy [DecidableEq V] {σ : Equiv.Perm V} (hσ : IsComplex σ)
    (henc : IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)) :
    involution σ = σ * Equiv.swap (case1SwapVertex σ hσ henc) (σ⁻¹ (minSingularityPoint σ hσ)) :=
  by simp [involution, hσ, henc]

/-- Evaluation of `involution` in Case 2. -/
theorem involution_of_not_isEnclosedBy [DecidableEq V] {σ : Equiv.Perm V} (hσ : IsComplex σ)
    (hnot : ¬ IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)) :
    involution σ = σ * Equiv.swap (σ⁻¹ (minSingularityPoint σ hσ)) (case2SwapVertex σ hσ hnot) :=
  by simp [involution, hσ, hnot]

private lemma case1_involution_facts [DecidableEq V] {σ : Equiv.Perm V} (hσ : IsComplex σ)
    (henc : IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)) :
    let v₁ := minSingularInitial σ hσ; let w := minSingularityPoint σ hσ
    let vj := case1SwapVertex σ hσ henc; let τ := involution σ
    (¬ σ.SameCycle vj (σ⁻¹ w)) ∧ τ.SameCycle v₁ w ∧ cycleMin τ v₁ = v₁ ∧
    IsIDICorner τ w ∧ IsSingularCycle τ v₁ ∧
    (∀ u : V, u < v₁ → ¬ IsSingularCycle τ u) ∧
    (∀ z : V, z < w → ¬ IsPointOfSingularity τ v₁ z) := by
  intro v₁ w vj τ
  have hτ_eq : τ = σ * Equiv.swap vj (σ⁻¹ w) := involution_of_isEnclosedBy hσ henc
  have hmin_v₁ : cycleMin σ v₁ = v₁ := cycleMin_minSingularInitial σ hσ
  have hmin_w : cycleMin σ w = w := cycleMin_eq_of_isEnclosedBy_minSingularityPoint henc
  have hw_lt_inv : w < σ⁻¹ w := lt_inv_apply_of_isEnclosedBy_minSingularityPoint henc
  obtain ⟨hvj_same, hσvj_lt, hw_lt_vj⟩ := case1SwapVertex_spec henc
  have hinvw_same : σ.SameCycle (σ⁻¹ w) w := Equiv.Perm.sameCycle_symm_apply_left.mpr .rfl
  have hnab : ¬ σ.SameCycle vj (σ⁻¹ w) :=
    fun h ↦ henc.not_sameCycle (hvj_same.trans (h.trans hinvw_same))
  have hτvj : τ vj = w := by rw [hτ_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_left]; simp
  have hτinvw : τ (σ⁻¹ w) = σ vj := by rw [hτ_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  have hfixed : ∀ x : V, τ x ≠ x ↔ σ x ≠ x := by
    rw [hτ_eq]; refine fixed_iff_of_mul_swap (by rw [← hτ_eq, hτvj]; exact hw_lt_vj.ne)
      (by rw [← hτ_eq, hτinvw]; exact (hσvj_lt.trans hw_lt_inv).ne)
      (hσvj_lt.trans hw_lt_vj).ne fun hfix ↦ hw_lt_inv.ne (by simpa using hfix)
  have hτ_same_iff : ∀ x y : V, τ.SameCycle x y ↔ σ.SameCycle x y ∨
      ((σ.SameCycle x v₁ ∨ σ.SameCycle x w) ∧ (σ.SameCycle y v₁ ∨ σ.SameCycle y w)) := by
    intro x y; rw [hτ_eq, sameCycle_mul_swap_iff_of_not_sameCycle hnab x y]
    have h1 : ∀ u, σ.SameCycle u vj ↔ σ.SameCycle u v₁ :=
      fun u ↦ ⟨fun h ↦ h.trans hvj_same.symm, fun h ↦ h.trans hvj_same⟩
    have h2 : ∀ u, σ.SameCycle u (σ⁻¹ w) ↔ σ.SameCycle u w :=
      fun u ↦ ⟨fun h ↦ h.trans hinvw_same, fun h ↦ h.trans hinvw_same.symm⟩
    simp only [h1, h2]
  have hτ_same_v₁_w : τ.SameCycle v₁ w :=
    (hτ_same_iff v₁ w).mpr (Or.inr ⟨Or.inl .rfl, Or.inr .rfl⟩)
  have hτ_min_v₁ : cycleMin τ v₁ = v₁ := by
    rw [cycleMin_eq_iff]; refine ⟨.rfl, fun u hu ↦ ?_⟩
    rcases (hτ_same_iff v₁ u).mp hu with hvu | ⟨_, huv₁ | huw⟩
    · rw [← hmin_v₁]; exact cycleMin_le hvu
    · rw [← hmin_v₁]; exact cycleMin_le huv₁.symm
    · exact (minSingularInitial_lt_minSingularityPoint σ hσ).le.trans
        (hmin_w.symm.trans_le (cycleMin_le huw.symm))
  have hτ_idi_w : IsIDICorner τ w := by
    rw [isIDICorner_iff]
    have hmin_w_τ : cycleMin τ w = v₁ := by rw [cycleMin_congr hτ_same_v₁_w.symm, hτ_min_v₁]
    have hτw : τ w = σ w := by
      rw [hτ_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hw_lt_vj.ne hw_lt_inv.ne]
    exact ⟨hmin_w_τ ▸ (minSingularInitial_lt_minSingularityPoint σ hσ).ne',
      (Equiv.Perm.inv_eq_iff_eq.mpr hτvj.symm) ▸ hw_lt_vj,
      hτw ▸ lt_apply_of_cycleMin_eq henc.nontrivial_right hmin_w⟩
  have hτ_sing_v₁ : IsSingularCycle τ v₁ := (isSingularCycle_def τ v₁).mpr
    ⟨w, (isPointOfSingularity_def τ v₁ w).mpr (Or.inr ⟨hτ_same_v₁_w, hτ_idi_w⟩)⟩
  have hno_smaller_sing : ∀ u : V, u < v₁ → ¬ IsSingularCycle τ u := fun u hu_lt ↦ by
    have hnu_v₁ : ¬ σ.SameCycle u v₁ :=
      fun h ↦ (not_lt_of_ge (by rw [← hmin_v₁]; exact cycleMin_le h.symm)) hu_lt
    have hnu_w : ¬ σ.SameCycle u w := fun h ↦ (not_lt_of_ge
      ((minSingularInitial_lt_minSingularityPoint σ hσ).le.trans
        (hmin_w.symm.trans_le (cycleMin_le h.symm)))) hu_lt
    exact not_isSingularCycle_of_lt_minSingularInitial hσ τ hτ_eq hu_lt hfixed
      (fun y ↦ by rw [hτ_same_iff u y]; simp [hnu_v₁, hnu_w])
      (fun h ↦ hnu_v₁ (h.trans hvj_same.symm)) (fun h ↦ hnu_w (h.trans hinvw_same))
  have hno_smaller_pt : ∀ z : V, z < w → ¬ IsPointOfSingularity τ v₁ z := fun z hz_lt hz ↦ by
    have hz_σ : IsPointOfSingularity σ v₁ z := by
      rw [isPointOfSingularity_def] at hz ⊢
      rcases hz with henc_z | ⟨hsame_z, hidi_z⟩
      · rw [isEnclosedBy_def] at henc_z ⊢
        exact Or.inl ⟨fun h ↦ henc_z.1 ((hτ_same_iff v₁ z).mpr (Or.inl h)),
          (hfixed z).mp henc_z.2.1, by rw [hmin_v₁, ← hτ_min_v₁]; exact henc_z.2.2.1,
          hz_lt.trans ((isEnclosedBy_def σ v₁ w).mp henc).2.2.2⟩
      · have hnz_w : ¬ σ.SameCycle w z :=
          fun h ↦ (not_lt_of_ge (by rw [← hmin_w]; exact cycleMin_le h)) hz_lt
        have hsz_v₁ : σ.SameCycle v₁ z := by
          rcases (hτ_same_iff v₁ z).mp hsame_z with h | ⟨_, hv₁ | hw⟩
          · exact h
          · exact hv₁.symm
          · exact (hnz_w hw.symm).elim
        have hmin_z : cycleMin σ z = cycleMin τ z := by
          rw [cycleMin_congr hsz_v₁.symm, hmin_v₁, cycleMin_congr hsame_z.symm, hτ_min_v₁]
        exact Or.inr ⟨hsz_v₁,
          isIDICorner_of_mul_swap_of_lt τ hτ_eq hz_lt hw_lt_vj hw_lt_inv hmin_z hidi_z⟩
    exact (not_lt_of_ge (minSingularityPoint_le hσ hz_σ)) hz_lt
  exact ⟨hnab, hτ_same_v₁_w, hτ_min_v₁, hτ_idi_w, hτ_sing_v₁, hno_smaller_sing, hno_smaller_pt⟩

private lemma case2_S_facts [DecidableEq V] {σ : Equiv.Perm V} (hσ : IsComplex σ)
    (hnot : ¬ IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)) :
    ∃ S : Set V, minSingularityPoint σ hσ ∈ S ∧ case2SwapVertex σ hσ hnot ∈ S ∧
      minSingularInitial σ hσ ∉ S ∧ σ⁻¹ (minSingularityPoint σ hσ) ∉ S ∧
      (∀ x ∈ S, minSingularityPoint σ hσ ≤ x) ∧
      (∀ x ∈ S, ∀ n : ℕ, ((involution σ) ^ n) x ∈ S) ∧
      (involution σ).SameCycle (minSingularInitial σ hσ) (σ⁻¹ (minSingularityPoint σ hσ)) ∧
      (involution σ).SameCycle (minSingularityPoint σ hσ) (case2SwapVertex σ hσ hnot) := by
  have hτ_eq := involution_of_not_isEnclosedBy hσ hnot
  obtain ⟨_, hidi_w⟩ := sameCycle_and_isIDICorner_of_not_isEnclosedBy hnot
  have hmin_v₁ := cycleMin_minSingularInitial σ hσ; have hw_lt_inv := hidi_w.lt_inv_apply
  let L := permCycleVertices σ (minSingularInitial σ hσ)
  obtain ⟨⟨i₀, hi₀_lt⟩, ⟨j, hj_lt⟩, hij, hi₀_eq, hj_eq⟩ := (case2SwapVertex_spec hnot).1
  have hi₀_lt' : i₀ < L.length := hi₀_lt; have hj_lt' : j < L.length := hj_lt
  have hi₀_eq' : L[i₀] = minSingularityPoint σ hσ := hi₀_eq
  have hj_eq' : L[j] = case2SwapVertex σ hσ hnot := hj_eq; have hij' : i₀ < j := hij
  have hnodup := permCycleVertices_nodup σ (minSingularInitial σ hσ)
  have hv₁_lt_w := minSingularInitial_lt_minSingularityPoint σ hσ
  have hi₀_pos : 0 < i₀ := by
    by_contra h0; have h0' : i₀ = 0 := Nat.eq_zero_of_not_pos h0
    have heq0 : L[i₀] = L[0]'(length_permCycleVertices_pos σ _) := by congr 1
    rw [hi₀_eq', getElem_permCycleVertices_zero, hmin_v₁] at heq0; exact hv₁_lt_w.ne' heq0
  have hi₀_ge2 : 2 ≤ i₀ := by
    by_contra hlt2; have hi₀1 : i₀ = 1 := by omega
    have heq0 : L[i₀ - 1]'(by omega) = L[0]'(length_permCycleVertices_pos σ _) := by congr 1; omega
    have hinv_eq : σ⁻¹ (minSingularityPoint σ hσ) = minSingularInitial σ hσ := by
      rw [← hi₀_eq', inv_apply_getElem_permCycleVertices σ _ hi₀_pos hi₀_lt', heq0,
        getElem_permCycleVertices_zero, hmin_v₁]
    exact (hv₁_lt_w.trans hw_lt_inv).ne' hinv_eq
  have hi₀1_lt : i₀ - 1 < L.length := by omega
  have hL_invw : L[i₀ - 1] = σ⁻¹ (minSingularityPoint σ hσ) := by
    rw [← hi₀_eq', inv_apply_getElem_permCycleVertices σ _ hi₀_pos hi₀_lt']
  let S : Set V := {x : V | ∃ k : ℕ, ∃ hk : k < L.length, i₀ ≤ k ∧ k ≤ j ∧ L[k]'hk = x}
  have hpow_seg : ∀ {a t : ℕ} (ht : a + t < L.length),
      (∀ r < t, a + r ≠ i₀ - 1) → (∀ r < t, a + r ≠ j) →
      ((involution σ) ^ t) (L[a]'(by omega)) = L[a + t]'ht := fun {a t} ht hne1 hne2 ↦ by
    have hpow : ((involution σ) ^ t) (L[a]'(by omega)) = (σ ^ t) (L[a]'(by omega)) := by
      refine pow_eq_of_eq_on_orbit t fun r hr ↦ ?_; have har_lt : a + r < L.length := by omega
      have hsr : (σ ^ r) (L[a]'(by omega)) = L[a + r] := by
        rw [getElem_permCycleVertices, getElem_permCycleVertices, add_comm a r, pow_add,
          Equiv.Perm.mul_apply]
      rw [hsr, hτ_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
        (fun heq ↦ hne1 r hr (hnodup.getElem_inj_iff.mp (heq.trans hL_invw.symm)))
        (fun heq ↦ hne2 r hr (hnodup.getElem_inj_iff.mp (heq.trans hj_eq'.symm)))]
    rw [hpow, getElem_permCycleVertices, getElem_permCycleVertices, add_comm a t, pow_add,
      Equiv.Perm.mul_apply]
  refine ⟨S, ⟨i₀, hi₀_lt', le_rfl, hij'.le, hi₀_eq'⟩, ⟨j, hj_lt', hij'.le, le_rfl, hj_eq'⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨k, hk_lt, hki₀, _, hk_eq⟩
    have h0_eq : L[0]'(length_permCycleVertices_pos σ _) = minSingularInitial σ hσ := by
      simpa [hmin_v₁] using getElem_permCycleVertices_zero σ (minSingularInitial σ hσ)
    have := hnodup.getElem_inj_iff.mp (hk_eq.trans h0_eq.symm); omega
  · rintro ⟨k, hk_lt, hki₀, _, hk_eq⟩
    have := hnodup.getElem_inj_iff.mp (hk_eq.trans hL_invw.symm); omega
  · rintro x ⟨k, hk_lt, hki₀, hkj, rfl⟩
    rcases eq_or_lt_of_le hki₀ with rfl | hi₀_lt_k; · exact hi₀_eq'.symm.le
    · by_contra hnot_le; have hlt_w := not_le.mp hnot_le
      have hstd_lt : (permCycleStd σ (minSingularInitial σ hσ))[k]'(by
          rw [length_permCycleStd, ← length_permCycleVertices]; omega) <
          minSingularityPoint σ hσ := by rw [getElem_permCycleStd_of_lt σ _ hk_lt]; exact hlt_w
      have hfa : minSingularityPoint σ hσ ≤ L[i₀ + 1]'(by omega) := by
        rw [getElem_permCycleVertices_succ σ _ (by omega), hi₀_eq']; exact hidi_w.lt_apply.le
      have hk_gt_1 : i₀ + 1 < k := by
        by_contra hle1; have h1 : L[k] = L[i₀ + 1]'(by omega) := by congr 1; omega
        exact (not_lt_of_ge hfa) (h1 ▸ hlt_w)
      obtain ⟨s, hs_lt, _, _, hσs_lt_w, hw_lt_s⟩ := exists_downStep_in_permCycleStd hσ hi₀_lt'
        hi₀_eq' (Nat.lt_succ_self i₀) hk_gt_1 hk_lt.le hfa hstd_lt
      have hu_eq : L[s] = case2SwapVertex σ hσ hnot := case2SwapVertex_eq hnot
        ⟨⟨⟨i₀, hi₀_lt'⟩, ⟨s, hs_lt⟩, Fin.mk_lt_mk.mpr (by omega), hi₀_eq', rfl⟩, hσs_lt_w, hw_lt_s⟩
      have := hnodup.getElem_inj_iff.mp (hu_eq.trans hj_eq'.symm); omega
  · intro x hx n; induction n generalizing x with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]; rcases ih x hx with ⟨k, hk_lt, hki₀, hkj, hLk_eq⟩
      rcases eq_or_lt_of_le hkj with rfl | hkj_lt
      · rw [← hLk_eq, hj_eq', hτ_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        have hss : σ (σ⁻¹ (minSingularityPoint σ hσ)) = minSingularityPoint σ hσ := by simp
        rw [hss]; exact ⟨i₀, hi₀_lt', le_rfl, hij'.le, hi₀_eq'⟩
      · have hk1_lt : k + 1 < L.length := by omega
        rw [← hLk_eq, hτ_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
          (fun heq ↦ by have := hnodup.getElem_inj_iff.mp (heq.trans hL_invw.symm); omega)
          (fun heq ↦ by have := hnodup.getElem_inj_iff.mp (heq.trans hj_eq'.symm); omega),
          ← getElem_permCycleVertices_succ σ _ hk1_lt]
        exact ⟨k + 1, hk1_lt, by omega, hkj_lt, rfl⟩
  · refine ⟨((i₀ - 1 : ℕ) : ℤ), ?_⟩
    have h0 := hpow_seg (a := 0) (t := i₀ - 1) (by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
    have h0_eq : L[0]'(length_permCycleVertices_pos σ _) = minSingularInitial σ hσ := by
      simpa [hmin_v₁] using getElem_permCycleVertices_zero σ (minSingularInitial σ hσ)
    rw [zpow_natCast, ← h0_eq, h0]; simp_rw [Nat.zero_add]; exact hL_invw
  · refine ⟨((j - i₀ : ℕ) : ℤ), ?_⟩
    have h1 := hpow_seg (a := i₀) (t := j - i₀) (by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ by omega)
    rw [zpow_natCast, ← hi₀_eq', h1]; simp_rw [show i₀ + (j - i₀) = j by omega]; exact hj_eq'

private lemma case2_involution_facts [DecidableEq V] {σ : Equiv.Perm V} (hσ : IsComplex σ)
    (hnot : ¬ IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)) :
    let v₁ := minSingularInitial σ hσ; let w := minSingularityPoint σ hσ
    let uq := case2SwapVertex σ hσ hnot; let τ := involution σ
    (¬ τ.SameCycle (σ⁻¹ w) uq) ∧ τ.SameCycle v₁ (σ⁻¹ w) ∧ IsEnclosedBy τ v₁ w ∧
    IsSingularCycle τ v₁ ∧ (∀ u : V, u < v₁ → ¬ IsSingularCycle τ u) ∧
    (∀ z : V, z < w → ¬ IsPointOfSingularity τ v₁ z) := by
  intro v₁ w uq τ
  have hτ_eq : τ = σ * Equiv.swap (σ⁻¹ w) uq := involution_of_not_isEnclosedBy hσ hnot
  obtain ⟨hsame_v₁_w, hidi_w⟩ := sameCycle_and_isIDICorner_of_not_isEnclosedBy hnot
  have hmin_v₁ : cycleMin σ v₁ = v₁ := cycleMin_minSingularInitial σ hσ
  have hw_lt_inv : w < σ⁻¹ w := hidi_w.lt_inv_apply
  obtain ⟨_, hσuq_lt, hw_lt_uq⟩ := case2SwapVertex_spec hnot
  obtain ⟨S, hw_mem_S, huq_mem_S, hv₁_not_S, hinvw_not_S, hw_le_S, hτ_pow_S,
    hτ_same_v₁_invw, hτ_same_w_uq⟩ := case2_S_facts hσ hnot
  have hnot_τ_v₁_w : ¬ τ.SameCycle v₁ w := fun h ↦ by
    obtain ⟨n, hn⟩ := h.symm.exists_nat_pow_eq
    have hn' : (involution σ ^ n) (minSingularityPoint σ hσ) = minSingularInitial σ hσ := hn
    exact hv₁_not_S (hn' ▸ hτ_pow_S _ hw_mem_S n)
  have hnot_τ_invw_uq : ¬ τ.SameCycle (σ⁻¹ w) uq := fun h ↦ by
    obtain ⟨n, hn⟩ := h.symm.exists_nat_pow_eq
    have hn' : (involution σ ^ n) (case2SwapVertex σ hσ hnot) =
        σ⁻¹ (minSingularityPoint σ hσ) := hn
    exact hinvw_not_S (hn' ▸ hτ_pow_S _ huq_mem_S n)
  have hτ_invw : τ (σ⁻¹ w) = σ uq := by rw [hτ_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hτ_uq : τ uq = w := by rw [hτ_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_right]; simp
  have hfixed : ∀ x : V, τ x ≠ x ↔ σ x ≠ x := by
    rw [hτ_eq]; refine fixed_iff_of_mul_swap
      (by rw [← hτ_eq, hτ_invw]; exact (hσuq_lt.trans hw_lt_inv).ne)
      (by rw [← hτ_eq, hτ_uq]; exact hw_lt_uq.ne)
      (fun hfix ↦ hw_lt_inv.ne (by simpa using hfix)) (hσuq_lt.trans hw_lt_uq).ne
  have hσ_eq_τ_swap : σ = τ * Equiv.swap (σ⁻¹ w) uq := by
    rw [hτ_eq, mul_assoc, Equiv.swap_mul_self, mul_one]
  have hσ_same_iff : ∀ x y : V, σ.SameCycle x y ↔ τ.SameCycle x y ∨
      ((τ.SameCycle x (σ⁻¹ w) ∨ τ.SameCycle x uq) ∧
        (τ.SameCycle y (σ⁻¹ w) ∨ τ.SameCycle y uq)) := fun x y ↦ by
    conv_lhs => rw [hσ_eq_τ_swap]
    exact sameCycle_mul_swap_iff_of_not_sameCycle hnot_τ_invw_uq x y
  have hτ_le_σ : ∀ {x y : V}, τ.SameCycle x y → σ.SameCycle x y :=
    fun h ↦ (hσ_same_iff _ _).mpr (Or.inl h)
  have hτ_min_v₁ : cycleMin τ v₁ = v₁ := by
    rw [cycleMin_eq_iff]; exact ⟨.rfl, fun u hu ↦ by rw [← hmin_v₁]; exact cycleMin_le (hτ_le_σ hu)⟩
  have henc_τ : IsEnclosedBy τ v₁ w := by
    rw [isEnclosedBy_def]; exact ⟨hnot_τ_v₁_w, (hfixed w).mpr hidi_w.apply_ne_self,
      by rw [hτ_min_v₁]; exact minSingularInitial_lt_minSingularityPoint σ hσ,
      hw_lt_inv.trans_le (le_cycleMax hτ_same_v₁_invw)⟩
  have hτ_sing_v₁ : IsSingularCycle τ v₁ :=
    (isSingularCycle_def τ v₁).mpr ⟨w, (isPointOfSingularity_def τ v₁ w).mpr (Or.inl henc_τ)⟩
  have hno_smaller_sing : ∀ u : V, u < v₁ → ¬ IsSingularCycle τ u := fun u hu_lt ↦ by
    have hnu_v₁ : ¬ σ.SameCycle v₁ u :=
      fun h ↦ (not_lt_of_ge (by rw [← hmin_v₁]; exact cycleMin_le h)) hu_lt
    have hsame_u : ∀ y : V, τ.SameCycle u y ↔ σ.SameCycle u y := fun y ↦ ⟨hτ_le_σ, fun huy ↦ by
      rcases (hσ_same_iff u y).mp huy with h | ⟨hu | hu, _⟩
      · exact h
      · exact (hnu_v₁ ((Equiv.Perm.sameCycle_symm_apply_right.mpr hsame_v₁_w).trans
          (hτ_le_σ hu).symm)).elim
      · exact (hnu_v₁ ((case2SwapVertex_sameCycle hnot).trans (hτ_le_σ hu).symm)).elim⟩
    exact not_isSingularCycle_of_lt_minSingularInitial hσ τ hτ_eq hu_lt hfixed hsame_u
      (fun h ↦ hnu_v₁ ((Equiv.Perm.sameCycle_symm_apply_right.mpr hsame_v₁_w).trans h.symm))
      (fun h ↦ hnu_v₁ ((case2SwapVertex_sameCycle hnot).trans h.symm))
  have hno_smaller_pt : ∀ z : V, z < w → ¬ IsPointOfSingularity τ v₁ z := fun z hz_lt hz ↦ by
    have hz_σ : IsPointOfSingularity σ v₁ z := by
      rw [isPointOfSingularity_def] at hz ⊢
      rcases hz with henc_z | ⟨hsame_z, hidi_z⟩
      · rw [isEnclosedBy_def] at henc_z ⊢
        have hnz_w : ¬ τ.SameCycle w z := fun h ↦ by
          obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
          exact (not_lt_of_ge (hw_le_S z (hn ▸ hτ_pow_S _ hw_mem_S n))) hz_lt
        have hnz_σ : ¬ σ.SameCycle v₁ z := fun h ↦ by
          rcases (hσ_same_iff v₁ z).mp h with hτ | ⟨_, hzw | hzu⟩
          · exact henc_z.1 hτ
          · exact henc_z.1 (hτ_same_v₁_invw.trans hzw.symm)
          · exact hnz_w (hτ_same_w_uq.trans hzu.symm)
        have hmax_le : cycleMax τ v₁ ≤ cycleMax σ v₁ :=
          Finset.max'_le _ _ _ fun y hy ↦ le_cycleMax (hτ_le_σ (mem_sameCycleFinset.mp hy))
        exact Or.inl ⟨hnz_σ, (hfixed z).mp henc_z.2.1,
          by rw [hmin_v₁, ← hτ_min_v₁]; exact henc_z.2.2.1, henc_z.2.2.2.trans_le hmax_le⟩
      · have hsz_v₁ : σ.SameCycle v₁ z := hτ_le_σ hsame_z
        have hmin_z : cycleMin σ z = cycleMin τ z := by
          rw [cycleMin_congr hsz_v₁.symm, hmin_v₁, cycleMin_congr hsame_z.symm, hτ_min_v₁]
        exact Or.inr ⟨hsz_v₁,
          isIDICorner_of_mul_swap_of_lt τ hτ_eq hz_lt hw_lt_inv hw_lt_uq hmin_z hidi_z⟩
    exact (not_lt_of_ge (minSingularityPoint_le hσ hz_σ)) hz_lt
  exact ⟨hnot_τ_invw_uq, hτ_same_v₁_invw, henc_τ, hτ_sing_v₁, hno_smaller_sing, hno_smaller_pt⟩

/-- `involution` preserves the property of being a complex linear subdigraph. -/
theorem isComplex_involution [DecidableEq V] {σ : Equiv.Perm V} (hσ : IsComplex σ) :
    IsComplex (involution σ) := by
  by_cases henc : IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)
  · exact (isComplex_iff_exists_isSingularCycle _).mpr
      ⟨_, (case1_involution_facts hσ henc).2.2.2.2.1⟩
  · exact (isComplex_iff_exists_isSingularCycle _).mpr ⟨_, (case2_involution_facts hσ henc).2.2.2.1⟩

/-- `involution` preserves `IsComplex` in both directions. -/
@[simp] theorem isComplex_involution_iff [DecidableEq V] (σ : Equiv.Perm V) :
    IsComplex (involution σ) ↔ IsComplex σ := by
  by_cases hσ : IsComplex σ
  · exact ⟨fun _ ↦ hσ, fun _ ↦ isComplex_involution hσ⟩
  · rw [involution_of_not_isComplex hσ]

/-- `involution` preserves `minSingularInitial`. -/
theorem minSingularInitial_involution [DecidableEq V] {σ : Equiv.Perm V} (hσ : IsComplex σ) :
    minSingularInitial (involution σ) (isComplex_involution hσ) = minSingularInitial σ hσ := by
  rw [minSingularInitial_eq_iff]
  by_cases henc : IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)
  · obtain ⟨_, _, _, _, hsing, hno_lt, _⟩ := case1_involution_facts hσ henc
    exact ⟨hsing, fun u hu ↦ by by_contra h; exact hno_lt u (not_le.mp h) hu⟩
  · obtain ⟨_, _, _, hsing, hno_lt, _⟩ := case2_involution_facts hσ henc
    exact ⟨hsing, fun u hu ↦ by by_contra h; exact hno_lt u (not_le.mp h) hu⟩

/-- `involution` preserves `minSingularityPoint`. -/
theorem minSingularityPoint_involution [DecidableEq V] {σ : Equiv.Perm V} (hσ : IsComplex σ) :
    minSingularityPoint (involution σ) (isComplex_involution hσ) = minSingularityPoint σ hσ := by
  rw [minSingularityPoint_eq_iff, minSingularInitial_involution hσ]
  by_cases henc : IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)
  · obtain ⟨_, hsame, _, hidi, _, _, hno_lt⟩ := case1_involution_facts hσ henc
    exact ⟨(isPointOfSingularity_def _ _ _).mpr (Or.inr ⟨hsame, hidi⟩),
      fun u hu ↦ by by_contra h; exact hno_lt u (not_le.mp h) hu⟩
  · obtain ⟨_, _, henc_τ, _, _, hno_lt⟩ := case2_involution_facts hσ henc
    exact ⟨(isPointOfSingularity_def _ _ _).mpr (Or.inl henc_τ),
      fun u hu ↦ by by_contra h; exact hno_lt u (not_le.mp h) hu⟩

/-- `involution` maps Case 1 (enclosed singularity point) to Case 2 (non-enclosed IDI corner). -/
theorem involution_case1_to_case2 [DecidableEq V] {σ : Equiv.Perm V} (hσ : IsComplex σ)
    (henc : IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)) :
    ¬ IsEnclosedBy (involution σ) (minSingularInitial (involution σ) (isComplex_involution hσ))
        (minSingularityPoint (involution σ) (isComplex_involution hσ)) := by
  rw [minSingularInitial_involution hσ, minSingularityPoint_involution hσ]
  exact fun henc' ↦ henc'.not_sameCycle (case1_involution_facts hσ henc).2.1

/-- `involution` maps Case 2 (non-enclosed IDI corner) to Case 1 (enclosed singularity point). -/
theorem involution_case2_to_case1 [DecidableEq V] {σ : Equiv.Perm V} (hσ : IsComplex σ)
    (hnot : ¬ IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)) :
    IsEnclosedBy (involution σ) (minSingularInitial (involution σ) (isComplex_involution hσ))
      (minSingularityPoint (involution σ) (isComplex_involution hσ)) := by
  rw [minSingularInitial_involution hσ, minSingularityPoint_involution hσ]
  exact (case2_involution_facts hσ hnot).2.2.1

/-- `involution` is an involution on `Equiv.Perm V`. -/
@[simp] theorem involution_involutive [DecidableEq V] (σ : Equiv.Perm V) :
    involution (involution σ) = σ := by
  by_cases hσ : IsComplex σ
  · set hτ := isComplex_involution hσ; set v₁ := minSingularInitial σ hσ
    set w := minSingularityPoint σ hσ
    have hv₁_eq := minSingularInitial_involution hσ; have hw_eq := minSingularityPoint_involution hσ
    by_cases henc : IsEnclosedBy σ v₁ w
    · have hnot' := involution_case1_to_case2 hσ henc
      rw [involution_of_not_isEnclosedBy hτ hnot', hw_eq]; set vj := case1SwapVertex σ hσ henc
      have hτ_eq := involution_of_isEnclosedBy hσ henc
      have hτvj : (involution σ) vj = w := by
        rw [hτ_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_left]; simp; rfl
      have hmin_w := cycleMin_eq_of_isEnclosedBy_minSingularityPoint henc
      have hw_lt_inv := lt_inv_apply_of_isEnclosedBy_minSingularityPoint henc
      obtain ⟨hvj_same, hσvj_lt, _⟩ := case1SwapVertex_spec henc
      have hτ_same_v₁_w := (case1_involution_facts hσ henc).2.1
      have hτ_invw_lt : (involution σ) (σ⁻¹ w) < w := by
        rw [hτ_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_right]; exact hσvj_lt
      have hm₂_gt : 1 < (permCycleVertices σ w).length := length_permCycleVertices σ w ▸
        (one_lt_card_sameCycleFinset_iff σ w).mpr henc.nontrivial_right
      have hnodup₂ := permCycleVertices_nodup σ w
      have hL₂_invw : (permCycleVertices σ w)[(permCycleVertices σ w).length - 1] = σ⁻¹ w := by
        have hstep := apply_getElem_permCycleVertices σ w (Nat.sub_lt (by omega) Nat.one_pos)
        have hlast : (permCycleStd σ w)[(permCycleVertices σ w).length - 1 + 1]'(by
            rw [length_permCycleStd, ← length_permCycleVertices]; omega) = w := by
          simp_rw [Nat.sub_add_cancel (by omega : 0 < (permCycleVertices σ w).length)]
          rw [getElem_permCycleStd_last, hmin_w]
        rw [hlast] at hstep; exact (Equiv.Perm.inv_eq_iff_eq.mpr hstep.symm).symm
      have hpow_step : ∀ r : ℕ, 0 < r → r ≤ (permCycleVertices σ w).length - 1 →
          ((involution σ) ^ r) w = (σ ^ r) w := fun r _ hr ↦
        pow_eq_of_eq_on_orbit r fun s hs ↦ by
          have hs_eq : (σ ^ s) w = (permCycleVertices σ w)[s] := by
            rw [getElem_permCycleVertices (hi := by omega), hmin_w]
          have hs_ne_vj : (σ ^ s) w ≠ vj := fun h ↦ by
            have hs_same : σ.SameCycle w ((σ ^ s) w) := ⟨(s : ℤ), rfl⟩
            rw [h] at hs_same; exact henc.not_sameCycle (hvj_same.trans hs_same.symm)
          have hs_ne_invw : (σ ^ s) w ≠ σ⁻¹ w := fun heq ↦ by
            have := hnodup₂.getElem_inj_iff.mp (hs_eq.symm.trans (heq.trans hL₂_invw.symm)); omega
          rw [hτ_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hs_ne_vj hs_ne_invw]
      have hafter : ∃ i j : Fin (permCycleVertices (involution σ)
            (minSingularInitial (involution σ) hτ)).length, i < j ∧
          (permCycleVertices (involution σ) (minSingularInitial (involution σ) hτ))[i] =
            minSingularityPoint (involution σ) hτ ∧
          (permCycleVertices (involution σ) (minSingularInitial (involution σ) hτ))[j] =
            σ⁻¹ w := by
        rw [exists_idx_lt_idx_permCycleVertices_iff_exists_pow
          (cycleMin_minSingularInitial (involution σ) hτ)
          (by rw [hv₁_eq, hw_eq]; exact hτ_same_v₁_w), hv₁_eq, hw_eq]
        refine ⟨(permCycleVertices σ w).length - 1, by omega, ?_, fun r hr0 hr heq ↦ ?_⟩
        · rw [hpow_step _ (by omega) le_rfl, ← hL₂_invw, getElem_permCycleVertices, hmin_w]
        · rw [hpow_step r hr0 hr] at heq
          have hr_same : σ.SameCycle w v₁ := ⟨(r : ℤ), heq⟩; exact henc.not_sameCycle hr_same.symm
      have huq_eq :=
        case2SwapVertex_eq hnot' ⟨hafter, hw_eq.symm ▸ hτ_invw_lt, hw_eq.symm ▸ hw_lt_inv⟩
      rw [← huq_eq, Equiv.Perm.inv_eq_iff_eq.mpr hτvj.symm, hτ_eq, mul_assoc, Equiv.swap_mul_self,
        mul_one]
    · have henc' := involution_case2_to_case1 hσ henc
      rw [involution_of_isEnclosedBy hτ henc', hw_eq]; set uq := case2SwapVertex σ hσ henc
      have hτ_eq := involution_of_not_isEnclosedBy hσ henc
      have hτuq : (involution σ) uq = w := by
        rw [hτ_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_right]; simp; rfl
      have hτ_same_v₁_invw := (case2_involution_facts hσ henc).2.1
      have hτ_invw_lt : (involution σ) (σ⁻¹ w) < w := by
        rw [hτ_eq, Equiv.Perm.mul_apply,
          Equiv.swap_apply_left]; exact (case2SwapVertex_spec henc).2.1
      have hvj_eq := case1SwapVertex_eq henc'
        ⟨hv₁_eq.symm ▸ hτ_same_v₁_invw, hw_eq.symm ▸ hτ_invw_lt,
         hw_eq.symm ▸ (sameCycle_and_isIDICorner_of_not_isEnclosedBy henc).2.lt_inv_apply⟩
      rw [← hvj_eq, Equiv.Perm.inv_eq_iff_eq.mpr hτuq.symm, hτ_eq, mul_assoc, Equiv.swap_mul_self,
        mul_one]
  · rw [involution_of_not_isComplex hσ, involution_of_not_isComplex hσ]

/-- In Case 1, `involution` merges two cycles and decreases `TauCeti.orbitCount` by `1`. -/
theorem orbitCount_involution_case1 [DecidableEq V] {σ : Equiv.Perm V} (hσ : IsComplex σ)
    (henc : IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)) :
    TauCeti.orbitCount (involution σ) + 1 = TauCeti.orbitCount σ :=
  (involution_of_isEnclosedBy hσ henc) ▸
    orbitCount_mul_swap_add_one_of_not_sameCycle (case1_involution_facts hσ henc).1

/-- In Case 2, `involution` splits one cycle into two and increases `TauCeti.orbitCount` by `1`.
-/
theorem orbitCount_involution_case2 [DecidableEq V] {σ : Equiv.Perm V} (hσ : IsComplex σ)
    (hnot : ¬ IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)) :
    TauCeti.orbitCount σ + 1 = TauCeti.orbitCount (involution σ) := by
  have h1 :=
    orbitCount_involution_case1 (isComplex_involution hσ) (involution_case2_to_case1 hσ hnot)
  rwa [involution_involutive σ] at h1

/-- `involution` has no fixed points on complex linear subdigraphs. -/
theorem involution_ne_self [DecidableEq V] {σ : Equiv.Perm V} (hσ : IsComplex σ) :
    involution σ ≠ σ := fun heq ↦ by
  by_cases henc : IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)
  · have h := orbitCount_involution_case1 hσ henc; rw [heq] at h; omega
  · have h := orbitCount_involution_case2 hσ henc; rw [heq] at h; omega

/-- For any matrix `A` whose strictly lower-triangular entries in each row are constant (`A i j₁ =
A i j₂` whenever `j₁ < i` and `j₂ < i`), `involution` preserves `permWeight A`. -/
theorem permWeight_involution [DecidableEq V] {R : Type*} [CommMonoid R]
    (A : Matrix V V R) (hlower : ∀ i j₁ j₂ : V, j₁ < i → j₂ < i → A i j₁ = A i j₂)
    (σ : Equiv.Perm V) : permWeight A (involution σ) = permWeight A σ := by
  by_cases hσ : IsComplex σ
  · have hss : σ (σ⁻¹ (minSingularityPoint σ hσ)) = minSingularityPoint σ hσ := by simp
    by_cases henc : IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)
    · rw [involution_of_isEnclosedBy hσ henc]
      obtain ⟨_, hσvj_lt, hw_lt_vj⟩ := case1SwapVertex_spec henc
      have hw_lt_inv := lt_inv_apply_of_isEnclosedBy_minSingularityPoint henc
      exact permWeight_mul_swap_eq
        (by rw [hss]; exact hlower _ _ _ hw_lt_vj (hσvj_lt.trans hw_lt_vj))
        (by rw [hss]; exact hlower _ _ _ (hσvj_lt.trans hw_lt_inv) hw_lt_inv)
    · rw [involution_of_not_isEnclosedBy hσ henc]
      obtain ⟨_, hσuq_lt, hw_lt_uq⟩ := case2SwapVertex_spec henc
      have hw_lt_inv := (sameCycle_and_isIDICorner_of_not_isEnclosedBy henc).2.lt_inv_apply
      exact permWeight_mul_swap_eq
        (by rw [hss]; exact hlower _ _ _ (hσuq_lt.trans hw_lt_inv) hw_lt_inv)
        (by rw [hss]; exact hlower _ _ _ hw_lt_uq (hσuq_lt.trans hw_lt_uq))
  · rw [involution_of_not_isComplex hσ]

/-- Specialization of `permWeight_involution` to `G.coloredPathMatrix x`. -/
theorem permWeight_involution_coloredPathMatrix [DecidableEq V] {C R : Type*} [Fintype C]
    [CommSemiring R] (G : ColoredDigraph V C) (x : V → C → R) (σ : Equiv.Perm V) :
    permWeight (G.coloredPathMatrix x) (involution σ) = permWeight (G.coloredPathMatrix x) σ :=
  permWeight_involution (G.coloredPathMatrix x) (fun i j₁ j₂ hj₁ hj₂ ↦ by
    rw [ColoredDigraph.coloredPathMatrix_apply_of_gt G x hj₁,
      ColoredDigraph.coloredPathMatrix_apply_of_gt G x hj₂]) σ
end Involution

/-! ### Cancellation of complex linear subdigraphs in the determinant -/
section DeterminantCancellation
variable {V R : Type*} [Fintype V] [LinearOrder V] [CommRing R]

/-- The signed weight sum over all complex linear subdigraphs vanishes for any matrix `A` whose
strictly lower-triangular entries in each row are equal. -/
theorem sum_isComplex_eq_zero (A : Matrix V V R)
    (hlower : ∀ i j₁ j₂ : V, j₁ < i → j₂ < i → A i j₁ = A i j₂) :
    ∑ σ ∈ Finset.univ.filter IsComplex,
      (-1 : R) ^ (Fintype.card V - TauCeti.orbitCount σ) * permWeight A σ = 0 := by
  let _ : DecidableEq V := LinearOrder.toDecidableEq
  refine Finset.sum_involution (fun σ _ ↦ involution σ) ?_ ?_ ?_ ?_
  · intro σ hσ_mem; have hσ : IsComplex σ := (Finset.mem_filter.mp hσ_mem).2
    have hcard_σ := σ.orbitCount_le_card.trans_eq Nat.card_eq_fintype_card
    have hcard_τ := (involution σ).orbitCount_le_card.trans_eq Nat.card_eq_fintype_card
    have hsign : (-1 : R) ^ (Fintype.card V - TauCeti.orbitCount (involution σ)) =
        - ((-1 : R) ^ (Fintype.card V - TauCeti.orbitCount σ)) := by
      by_cases henc : IsEnclosedBy σ (minSingularInitial σ hσ) (minSingularityPoint σ hσ)
      · have := orbitCount_involution_case1 hσ henc; rw [show Fintype.card V -
          TauCeti.orbitCount (involution σ) = (Fintype.card V - TauCeti.orbitCount σ) + 1
          by omega, pow_succ]; ring
      · have := orbitCount_involution_case2 hσ henc; rw [show Fintype.card V -
          TauCeti.orbitCount σ = (Fintype.card V - TauCeti.orbitCount (involution σ)) + 1
          by omega, pow_succ]; ring
    rw [permWeight_involution A hlower σ, hsign]; ring
  · exact fun σ hσ_mem _ ↦ involution_ne_self (Finset.mem_filter.mp hσ_mem).2
  · exact fun σ hσ_mem ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, isComplex_involution (Finset.mem_filter.mp hσ_mem).2⟩
  · exact fun σ _ ↦ involution_involutive σ

/-- For any matrix `A` with constant strictly lower-triangular entries in each row, `A.det`
reduces to the signed weight sum over non-complex linear subdigraphs. -/
theorem det_eq_sum_not_isComplex [DecidableEq V] (A : Matrix V V R)
    (hlower : ∀ i j₁ j₂ : V, j₁ < i → j₂ < i → A i j₁ = A i j₂) :
    A.det = ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm V ↦ ¬ IsComplex σ),
      (-1 : R) ^ (Fintype.card V - TauCeti.orbitCount σ) * permWeight A σ := by
  rw [det_eq_sum_permWeight_orbitCount A, ← Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Equiv.Perm V))) (p := IsComplex)
    (f := fun σ ↦ (-1 : R) ^ (Fintype.card V - TauCeti.orbitCount σ) * permWeight A σ)]
  convert congrArg (· + ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm V ↦ ¬ IsComplex σ),
      (-1 : R) ^ (Fintype.card V - TauCeti.orbitCount σ) * permWeight A σ)
    (sum_isComplex_eq_zero A hlower); simp only [zero_add]

/-- The determinant of `G.coloredPathMatrix x` equals the signed weight sum over non-complex
linear subdigraphs. -/
theorem det_coloredPathMatrix_eq_sum_not_isComplex [DecidableEq V] {C : Type*} [Fintype C]
    (G : ColoredDigraph V C) (x : V → C → R) :
    (G.coloredPathMatrix x).det =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm V ↦ ¬ IsComplex σ),
        (-1 : R) ^ (Fintype.card V - TauCeti.orbitCount σ) *
          permWeight (G.coloredPathMatrix x) σ :=
  det_eq_sum_not_isComplex (G.coloredPathMatrix x) (fun i j₁ j₂ hj₁ hj₂ ↦ by
    rw [ColoredDigraph.coloredPathMatrix_apply_of_gt G x hj₁,
      ColoredDigraph.coloredPathMatrix_apply_of_gt G x hj₂])
end DeterminantCancellation

/-! ### Worked 11-vertex involution witnesses and Case 2 counterexample -/
section Witness
private lemma minSingularInitial_diagram (σ : Equiv.Perm (Fin 11)) (hσ : IsComplex σ)
    (h : IsPointOfSingularity σ 0 3) : minSingularInitial σ hσ = 0 :=
  (minSingularInitial_eq_iff _).mpr ⟨⟨3, h⟩, fun u _ ↦ Fin.zero_le u⟩
private lemma minSingularityPoint_diagram (σ : Equiv.Perm (Fin 11)) (hσ : IsComplex σ)
    (hinit : minSingularInitial σ hσ = 0) (S : Finset (Fin 11)) (hS : ∀ u ∈ S, 3 ≤ u)
    (hpts : Finset.univ.filter (IsPointOfSingularity σ 0) = S) (h3 : (3 : Fin 11) ∈ S) :
    minSingularityPoint σ hσ = 3 := by
  rw [minSingularityPoint_eq_iff, hinit]
  have hmem : ∀ u, IsPointOfSingularity σ 0 u ↔ u ∈ S :=
    fun u ↦ by rw [← hpts, Finset.mem_filter]; simp
  exact ⟨(hmem 3).mpr h3, fun u hu ↦ hS u ((hmem u).mp hu)⟩
private lemma minSingularInitial_diagram1Perm :
    minSingularInitial diagram1Perm diagram1Perm_isComplex = 0 := minSingularInitial_diagram _ _
  (Finset.mem_filter.mp (by rw [diagram1_points_0]; decide : (3 : Fin 11) ∈ _)).2
private lemma minSingularityPoint_diagram1Perm :
    minSingularityPoint diagram1Perm diagram1Perm_isComplex = 3 :=
  minSingularityPoint_diagram _ _ minSingularInitial_diagram1Perm {3, 4, 5, 7}
    (by decide) diagram1_points_0 (by decide)
private lemma minSingularInitial_diagram2Perm :
    minSingularInitial diagram2Perm diagram2Perm_isComplex = 0 := minSingularInitial_diagram _ _
  (Finset.mem_filter.mp (by rw [diagram2_points_0]; decide : (3 : Fin 11) ∈ _)).2
private lemma minSingularityPoint_diagram2Perm :
    minSingularityPoint diagram2Perm diagram2Perm_isComplex = 3 :=
  minSingularityPoint_diagram _ _ minSingularInitial_diagram2Perm {3, 5, 7}
    (by decide) diagram2_points_0 (by decide)

/-- Applying `involution` to `diagram1Perm` produces `diagram2Perm`. -/
theorem involution_diagram1Perm : involution diagram1Perm = diagram2Perm := by
  have henc : IsEnclosedBy diagram1Perm (minSingularInitial diagram1Perm diagram1Perm_isComplex)
      (minSingularityPoint diagram1Perm diagram1Perm_isComplex) := by
    rw [minSingularInitial_diagram1Perm, minSingularityPoint_diagram1Perm,
      isEnclosedBy_iff_exists_down_step]
    exact ⟨fun hsame ↦ diagram1_not_singular_3 ((minSingularInitial_diagram1Perm ▸
      isSingularCycle_minSingularInitial _ diagram1Perm_isComplex).congr hsame),
      by decide, 9, ⟨4, rfl⟩, by decide, by decide⟩
  rw [involution_of_isEnclosedBy diagram1Perm_isComplex henc]
  have hvj := case1SwapVertex_eq henc (u := (9 : Fin 11))
    ⟨by rw [minSingularInitial_diagram1Perm]; exact ⟨4, rfl⟩,
    by rw [minSingularityPoint_diagram1Perm]; decide,
    by rw [minSingularityPoint_diagram1Perm]; decide⟩
  have hinv3 : diagram1Perm⁻¹ (minSingularityPoint diagram1Perm diagram1Perm_isComplex) = 4 := by
    rw [minSingularityPoint_diagram1Perm]; decide
  rw [← hvj, hinv3, diagram1Perm_mul_swap_eq]

/-- Applying `involution` to `diagram2Perm` recovers `diagram1Perm`. -/
theorem involution_diagram2Perm : involution diagram2Perm = diagram1Perm := by
  rw [← involution_diagram1Perm, involution_involutive]

/-- On `diagram2Perm`, `u₁ = 0`, `u'_t = 3`, and the prefix `[0, 6, 5, 8, 9]` from `u₁` to the
IDI peak `u_j = 9` preceding `3` is not `IsIncreasingPath`. -/
theorem diagram2_not_isIncreasingPath_to_idiPeak :
    (0 : Fin 11) = cycleMin diagram2Perm 0 ∧
      (3 : Fin 11) = minSingularityPoint diagram2Perm diagram2Perm_isComplex ∧
      ¬ IsIncreasingPath ([0, 6, 5, 8, 9] : List (Fin 11)) :=
  ⟨le_antisymm (Fin.zero_le _) (cycleMin_le .rfl), minSingularityPoint_diagram2Perm.symm,
    by rw [isIncreasingPath_iff]; decide⟩

/-- Explicit standard cycle representation of `diagram2Perm` starting at `0`. -/
theorem permCycleStd_diagram2Perm_zero :
    permCycleStd diagram2Perm 0 = [0, 6, 5, 8, 9, 3, 4, 2, 1, 0] := by
  have hmin : cycleMin diagram2Perm 0 = 0 := le_antisymm (cycleMin_le .rfl) (Fin.zero_le _)
  have horb : ∀ z : Fin 11, (diagram2Perm z ∈ ({0, 6, 5, 8, 9, 3, 4, 2, 1} : Finset _)) =
      (z ∈ ({0, 6, 5, 8, 9, 3, 4, 2, 1} : Finset _)) := fun z ↦ by fin_cases z <;> decide
  have hset : sameCycleFinset diagram2Perm 0 = {0, 6, 5, 8, 9, 3, 4, 2, 1} := by
    ext x; rw [mem_sameCycleFinset]
    refine ⟨fun h ↦ (h.apply_eq_of_apply_eq horb).mp (by decide), fun hx ↦ ?_⟩
    fin_cases x <;> (try exact absurd hx (by decide)) <;>
      first | exact ⟨0, rfl⟩ | exact ⟨8, rfl⟩ | exact ⟨7, rfl⟩ | exact ⟨5, rfl⟩ |
        exact ⟨6, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩
  have hlen : (permCycleStd diagram2Perm 0).length = 10 := by rw [length_permCycleStd, hset]; decide
  refine List.ext_getElem (hlen.trans rfl) fun i hi _ ↦ ?_
  rw [getElem_permCycleStd_eq_pow _ _ _ hi, hmin]; rw [hlen] at hi; interval_cases i <;> rfl

/-- On `diagram2Perm`, there is no IDI path to `minSingularityPoint diagram2Perm ...` (`3`) whose
increasing initial segment starts at `minSingularInitial diagram2Perm ...` (`0`), proving that the
Case 2 IDI path need not begin at the cycle minimum. -/
theorem diagram2_no_idiPath_from_cycleMin :
    ¬ ∃ (p1 : List (Fin 11)) (j : Fin 11) (p2 p3 : List (Fin 11)),
      IsIncreasingPath (p1 ++ [j]) ∧
      IsDecreasingPath (j :: p2 ++ [minSingularityPoint diagram2Perm diagram2Perm_isComplex]) ∧
      IsIncreasingPath (minSingularityPoint diagram2Perm diagram2Perm_isComplex :: p3) ∧
      (p1 ++ j :: p2 ++ minSingularityPoint diagram2Perm diagram2Perm_isComplex :: p3) <:+:
        permCycleStd diagram2Perm (minSingularInitial diagram2Perm diagram2Perm_isComplex) ∧
      (p1 ++ [j]).head? = some (minSingularInitial diagram2Perm diagram2Perm_isComplex) := by
  rintro ⟨p1, j, p2, p3, hinc1, hdec, hinc2, hsub, hhead⟩
  simp only [minSingularInitial_diagram2Perm, minSingularityPoint_diagram2Perm,
    permCycleStd_diagram2Perm_zero] at hdec hinc2 hsub hhead
  rcases hsub with ⟨pre, post, hcyc⟩
  rcases p1 with _ | ⟨a, p1'⟩; · have := hinc1.1; simp at this
  obtain rfl : a = 0 := by simpa using hhead
  have hp3 : 0 < p3.length := by have := hinc2.1; simp at this; omega
  have hlen := congrArg List.length hcyc
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hpre : pre = [] := by
    by_contra hne; have hpre_pos := List.length_pos_of_ne_nil hne
    have hget : (pre ++ (0 :: p1' ++ j :: p2 ++ 3 :: p3) ++ post)[pre.length]? = some 0 := by
      rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    simp only [hcyc] at hget
    rcases h : pre.length with _ | _ | _ | _ | _ | _ | _ | _ <;> first | omega | (simp [h] at hget)
  subst hpre; simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and] at hcyc
  rcases p1' with _ | ⟨b, p1''⟩
  · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hcyc
    rcases hcyc with ⟨hj, htail⟩; subst hj
    rcases p2 with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, p2'⟩⟩⟩⟩ <;>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at htail <;>
      (try exact absurd htail.1 (by decide)) <;> (try exact absurd htail.2.1 (by decide)) <;>
      (try exact absurd htail.2.2.1 (by decide))
    · rcases htail with ⟨rfl, rfl, rfl, -⟩; exact absurd hdec (by rw [isDecreasingPath_iff]; decide)
    · rcases htail with ⟨rfl, rfl, -⟩
      exact absurd (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hdec.2).2).1 (by decide)
  · simp only [List.cons_append, List.cons.injEq] at hcyc; rcases hcyc with ⟨hb, htail⟩; subst hb
    rcases p1'' with _ | ⟨c, p1'''⟩ <;>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at htail
    · rcases htail with ⟨hj, -⟩; subst hj; exact absurd hinc1 (by rw [isIncreasingPath_iff]; decide)
    · rcases htail with ⟨hc, -⟩; subst hc
      exact absurd (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hinc1.2).2).1 (by decide)
end Witness
end
end LinearSubdigraph
end Papers.arxiv_2204_03367
