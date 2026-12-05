module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Chen, Weijun Fang, Yueqi Chen, Shu-Tao
   Xia, Fang-Wei Fu, Xiangyu Chen, "Some Results on the Improved Bound and Construction of
   Optimal $(r,\delta)$ LRCs", arXiv:2202.03301 (v1), https://arxiv.org/abs/2202.03301. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_03301.GeneralUpperBounds
public import Papers.arxiv_2202_03301.SubspaceCharacterization
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Johnson-Bound Upper Bounds on Optimal `(r = 2, δ)` LRCs with `d = 2δ + 2`

This module formalizes Section III.C (`\eqref{johnson1}` and `\eqref{johnson2}`, Theorem 5 of
`arXiv:2202.03301v1`), deriving two sharper finite-field upper bounds and asymptotic `O(q^2)` /
`O(q^{3/2})` estimates for optimal `(n, k, 2δ + 2; 2, δ)` LRCs with disjoint MDS repair groups
when `2 ≤ δ` and `δ + 2 ≤ q`:

## Main declarations

* `Papers.arxiv_2202_03301.johnsonGamma`, `Papers.arxiv_2202_03301.johnsonGamma_def`,
  `Papers.arxiv_2202_03301.johnsonGamma_pos`: the quartic discriminant $\Gamma(\delta, q)$ in
  `\eqref{johnson1}` and its positivity for `2 ≤ δ`, `δ + 2 ≤ q`.
* `Papers.arxiv_2202_03301.theorem5_johnson1`,
  `Papers.arxiv_2202_03301.theorem5_johnson1_max_le`,
  `Papers.arxiv_2202_03301.theorem5_johnson1_isBigO`,
  `Papers.arxiv_2202_03301.theorem5_johnson1_max_isBigO`: unrestricted binary constant-weight
  Johnson bound `\eqref{johnson1}` and its `O(q^2)` asymptotic estimate.
* `Papers.arxiv_2202_03301.theorem5_johnson2`,
  `Papers.arxiv_2202_03301.theorem5_johnson2_max_le`,
  `Papers.arxiv_2202_03301.theorem5_johnson2_isBigO`,
  `Papers.arxiv_2202_03301.theorem5_johnson2_max_isBigO`: restricted binary constant-weight
  Johnson bound `\eqref{johnson2}` and its `O(q^{3/2})` asymptotic estimate.

## Source correspondence

* `main.tex` lines 477–491: Theorem 5 (`\eqref{johnson1}` and
  `\eqref{johnson2}`) and its proof via private-point constant-weight codes extracted from
  Theorem 2 (`theorem2_necessity`) and the two binary Johnson bounds (`johnson_unrestricted_mul_le`,
  `johnson_restricted_mul_le`).

## Formalization Notes

None in this module; the paper's standing Section II–III assumptions (`2 ≤ δ` and disjoint MDS
repair groups) are explicit hypotheses on the finite-`q` code bounds.
-/

public section

namespace Papers.arxiv_2202_03301

/-! ### 1. Discriminant `\Gamma` in `\eqref{johnson1}` -/

section Discriminant

/-- Quartic discriminant $\Gamma$ appearing in Theorem 5 (`\eqref{johnson1}`). -/
def johnsonGamma (δ q : ℝ) : ℝ :=
  (4 * δ + 5) * q ^ 4 - (8 * δ ^ 2 + 12 * δ + 2) * q ^ 3 +
    (4 * δ ^ 3 + 6 * δ ^ 2 - 1) * q ^ 2 - 2 * (δ + 1) ^ 2 * q + (δ + 1) ^ 4

/-- Defining equation for `johnsonGamma`. -/
theorem johnsonGamma_def (δ q : ℝ) :
    johnsonGamma δ q =
      (4 * δ + 5) * q ^ 4 - (8 * δ ^ 2 + 12 * δ + 2) * q ^ 3 +
        (4 * δ ^ 3 + 6 * δ ^ 2 - 1) * q ^ 2 - 2 * (δ + 1) ^ 2 * q + (δ + 1) ^ 4 := by
  unfold johnsonGamma
  rfl

/-- Sum-of-squares factorization of `johnsonGamma` in terms of `s = δ + 1`, `B = q^2 + q + 1`, and
`D = (q - δ) * (q - δ - 1)`. -/
theorem johnsonGamma_eq_sum_sq (δ q : ℝ) :
    johnsonGamma δ q =
      (δ + 1) ^ 2 + 2 * (δ + 1) * (2 * (q ^ 2 + q + 1) - 1) * (q - δ) * (q - δ - 1) +
        ((q - δ) * (q - δ - 1)) ^ 2 := by
  rw [johnsonGamma_def]
  ring

/-- Positivity of `johnsonGamma δ q` when `2 ≤ δ` and `δ + 2 ≤ q`. -/
theorem johnsonGamma_pos {δ q : ℝ} (hδ : 2 ≤ δ) (hq : δ + 2 ≤ q) :
    0 < johnsonGamma δ q := by
  rw [johnsonGamma_eq_sum_sq]
  have hs : 0 < δ + 1 := by linarith
  have hq0 : 0 < q := by linarith
  have hB : 0 < 2 * (q ^ 2 + q + 1) - 1 := by nlinarith
  have hqd1 : 0 < q - δ := by linarith
  have hqd2 : 0 < q - δ - 1 := by linarith
  positivity

end Discriminant

/-! ### 2. Private-Point Constant-Weight Code Extraction -/

section PrivatePointCode

open scoped LinearAlgebra.Projectivization

private lemma finite_proj2 (F : Type*) [Field F] [Finite F] : Finite (ℙ F (Fin 3 → F)) :=
  Nat.finite_of_card_ne_zero
    (by rw [FiniteFieldIncidence.natCard_projectivization_fin_three]; positivity)

private lemma privatePoint_johnson_inequalities {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {C : TauCeti.LinearCode F ι} {δ : ℕ} (hδ : 2 ≤ δ)
    (hq : δ + 2 ≤ Fintype.card F) (hC : C ≠ ⊥) (hdisj : HasDisjointMdsRepairGroups C 2 δ)
    (hd : (C : Set (ι → F)).hammingMinDist = 2 * δ + 2)
    (hopt : 2 * δ + 2 = TauCeti.localityBound (Fintype.card ι) (Module.finrank F C) 2 δ) :
    let ℓ := Fintype.card ι / (δ + 1)
    let q := Fintype.card F
    let N := q ^ 2 + q + 1 - ℓ * (δ + 1)
    ℓ * (δ + 1) = Fintype.card ι ∧
      ℓ * (δ + 1) ≤ q ^ 2 + q + 1 ∧
      ℓ * Nat.choose (q - δ) 2 ≤ Nat.choose N 2 ∧
      (ℓ : ℝ) * (((q - δ : ℕ) : ℝ) ^ 2 - (q - δ : ℕ) * (N : ℝ) + (q - δ - 1 : ℕ) * (N : ℝ)) ≤
        (q - δ - 1 : ℕ) * (N : ℝ) := by
  classical
  let ℓ := Fintype.card ι / (δ + 1)
  let q := Fintype.card F
  have hdvd : δ + 1 ∣ Fintype.card ι := by
    simpa [show 2 + δ - 1 = δ + 1 by omega] using hdisj.dvd_card
  have hn_eq : ℓ * (δ + 1) = Fintype.card ι := Nat.div_mul_cancel hdvd
  obtain ⟨V, hV_inj, hV_inter⟩ := theorem2_necessity hδ hC hdisj hd hopt
  let L : Fin ℓ → ℙ F (Fin 3 → F) := fun i ↦ (lineEquivTwoSubspace F).symm (V i)
  have hL_inj : Function.Injective L := (lineEquivTwoSubspace F).symm.injective.comp hV_inj
  have hL_inter : ∀ i, lineInterCount L i ≤ q - δ := fun i ↦ by
    rw [lineInterCount_eq_subspaceInterCount]
    simpa [L] using hV_inter i
  have _ : Finite (ℙ F (Fin 3 → F)) := finite_proj2 F
  let _ : Fintype (ℙ F (Fin 3 → F)) := Fintype.ofFinite _
  have hPG_card : Fintype.card (ℙ F (Fin 3 → F)) = q ^ 2 + q + 1 := by
    rw [← Nat.card_eq_fintype_card, FiniteFieldIncidence.natCard_projectivization_fin_three,
      Nat.card_eq_fintype_card]
  let OnLine (i : Fin ℓ) : Finset (ℙ F (Fin 3 → F)) := Finset.univ.filter fun p ↦ p ∈ L i
  let InterPts (i : Fin ℓ) : Finset (ℙ F (Fin 3 → F)) :=
    Finset.univ.filter fun p ↦ p ∈ L i ∧ ∃ j : Fin ℓ, j ≠ i ∧ p ∈ L j
  have hOnLine_card : ∀ i, (OnLine i).card = q + 1 := fun i ↦ by
    rw [← Set.ncard_coe_finset]
    simpa [OnLine, Set.ext_iff] using ncard_points_on_line_pg2 (L i)
  have hInter_sub : ∀ i, InterPts i ⊆ OnLine i := fun i p hp ↦ by
    simp only [InterPts, OnLine, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.1
  have hInter_card : ∀ i, (InterPts i).card ≤ q - δ := fun i ↦ by
    have hnc : (InterPts i).card = lineInterCount L i := by
      rw [← Set.ncard_coe_finset, lineInterCount_def]
      congr 1
      ext p
      simp [InterPts]
    exact hnc ▸ hL_inter i
  have hPriv_card : ∀ i, δ + 1 ≤ (OnLine i \ InterPts i).card := fun i ↦ by
    have hsum := Finset.card_sdiff_add_card_eq_card (hInter_sub i)
    have h1 := hOnLine_card i
    have h2 := hInter_card i
    omega
  choose S hS_sub hS_card using fun i ↦ Finset.exists_subset_card_eq (hPriv_card i)
  have hS_mem : ∀ {i : Fin ℓ} {p : ℙ F (Fin 3 → F)}, p ∈ S i → p ∈ L i ∧ ∀ j ≠ i, p ∉ L j := by
    intro i p hp
    have hdiff := hS_sub i hp
    rw [Finset.mem_sdiff] at hdiff
    have hp_on : p ∈ L i := by simpa [OnLine] using hdiff.1
    refine ⟨hp_on, fun j hji hpj ↦ hdiff.2 ?_⟩
    simp only [InterPts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hp_on, j, hji, hpj⟩
  have hS_disj : ∀ i j, i ≠ j → Disjoint (S i) (S j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun p hpi hpj ↦ (hS_mem hpi).2 j hij.symm (hS_mem hpj).1
  let U_S : Finset (ℙ F (Fin 3 → F)) := Finset.univ.biUnion S
  have hUS_card : U_S.card = ℓ * (δ + 1) := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hS_disj i j hij)]
    simp [hS_card]
  have hℓ_mul_le : ℓ * (δ + 1) ≤ q ^ 2 + q + 1 := by
    rw [← hUS_card, ← hPG_card]
    exact Finset.card_le_univ U_S
  let P' : Finset (ℙ F (Fin 3 → F)) := Finset.univ \ U_S
  have hP'_card : Fintype.card ↥P' = q ^ 2 + q + 1 - ℓ * (δ + 1) := by
    rw [Fintype.card_coe]
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U_S)
    rw [Finset.card_univ, hPG_card, hUS_card] at hsum
    change P'.card + ℓ * (δ + 1) = q ^ 2 + q + 1 at hsum
    omega
  let c : Fin ℓ → (↥P' → ZMod 2) := fun i p ↦ if p.1 ∈ L i then 1 else 0
  have hA_card : ∀ i : Fin ℓ, (Finset.univ.filter fun p : ↥P' ↦ p.1 ∈ L i).card = q - δ := by
    intro i
    let fEmb : ↥P' ↪ ℙ F (Fin 3 → F) := ⟨Subtype.val, Subtype.val_injective⟩
    have hmap : (Finset.univ.filter fun p : ↥P' ↦ p.1 ∈ L i).map fEmb = OnLine i \ S i := by
      ext x
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, fEmb,
        Function.Embedding.coeFn_mk, Finset.mem_sdiff, OnLine]
      constructor
      · rintro ⟨⟨p, hpP'⟩, hpL, rfl⟩
        have hnotU : p ∉ U_S := (Finset.mem_sdiff.mp hpP').2
        exact ⟨hpL, fun hpS ↦ hnotU (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hpS⟩)⟩
      · rintro ⟨hxL, hxS⟩
        have hx_notU : x ∉ U_S := by
          intro hxU
          rcases Finset.mem_biUnion.mp hxU with ⟨j, -, hxSj⟩
          by_cases hji : j = i
          · subst hji; exact hxS hxSj
          · exact (hS_mem hxSj).2 i (Ne.symm hji) hxL
        exact ⟨⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_notU⟩⟩, hxL, rfl⟩
    have hSi_sub : S i ⊆ OnLine i := fun x hx ↦ by
      simp only [OnLine, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hS_mem hx).1
    have hsum := Finset.card_sdiff_add_card_eq_card hSi_sub
    rw [← hmap, Finset.card_map] at hsum
    rw [hOnLine_card i, hS_card i] at hsum
    omega
  have hc_norm : ∀ i : Fin ℓ, hammingNorm (c i) = q - δ := fun i ↦ by
    have hfilt : (Finset.univ.filter fun p : ↥P' ↦ c i p ≠ 0) =
        Finset.univ.filter fun p : ↥P' ↦ p.1 ∈ L i := by
      ext p
      by_cases hp : p.1 ∈ L i <;> simp [c, hp]
    simpa [hammingNorm, hfilt] using hA_card i
  have hc_dist : ∀ i j : Fin ℓ, i ≠ j → hammingDist (c i) (c j) = 2 * (q - δ - 1) := by
    intro i j hij
    let _ := Configuration.ofField.projectivePlane F
    obtain ⟨p_ij, ⟨hp_i, hp_j⟩, hp_uniq⟩ :=
      Configuration.HasPoints.existsUnique_point (ℙ F (Fin 3 → F)) (ℙ F (Fin 3 → F))
        (L i) (L j) (hL_inj.ne hij)
    have hp_ij_notU : p_ij ∉ U_S := by
      intro hpU
      rcases Finset.mem_biUnion.mp hpU with ⟨k, -, hpSk⟩
      by_cases hki : k = i
      · subst hki; exact (hS_mem hpSk).2 j hij.symm hp_j
      · exact (hS_mem hpSk).2 i (Ne.symm hki) hp_i
    have hp_ij_P' : p_ij ∈ P' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ p_ij, hp_ij_notU⟩
    let Ai := Finset.univ.filter fun p : ↥P' ↦ p.1 ∈ L i
    let Aj := Finset.univ.filter fun p : ↥P' ↦ p.1 ∈ L j
    have hinter_eq : Ai ∩ Aj = {⟨p_ij, hp_ij_P'⟩} := by
      ext p
      simp only [Ai, Aj, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun ⟨hpi, hpj⟩ ↦ Subtype.ext (hp_uniq p.1 ⟨hpi, hpj⟩),
        fun h ↦ by rw [h]; exact ⟨hp_i, hp_j⟩⟩
    have hdist_filt : (Finset.univ.filter fun p : ↥P' ↦ c i p ≠ c j p) =
        (Ai \ Aj) ∪ (Aj \ Ai) := by
      ext p
      simp only [Ai, Aj, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_sdiff]
      by_cases hpi : p.1 ∈ L i <;> by_cases hpj : p.1 ∈ L j <;> simp [c, hpi, hpj]
    have hdisj_diff : Disjoint (Ai \ Aj) (Aj \ Ai) := Finset.disjoint_left.mpr fun p h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
    have hi_sub : (Ai \ Aj).card + (Ai ∩ Aj).card = Ai.card :=
      Finset.card_sdiff_add_card_inter Ai Aj
    have hj_sub : (Aj \ Ai).card + (Aj ∩ Ai).card = Aj.card :=
      Finset.card_sdiff_add_card_inter Aj Ai
    have hinter_card : (Ai ∩ Aj).card = 1 := by rw [hinter_eq, Finset.card_singleton]
    have hjinter_card : (Aj ∩ Ai).card = 1 := by
      rw [Finset.inter_comm, hinter_eq, Finset.card_singleton]
    have hAi_c : Ai.card = q - δ := hA_card i
    have hAj_c : Aj.card = q - δ := hA_card j
    change (Finset.univ.filter fun p : ↥P' ↦ c i p ≠ c j p).card = 2 * (q - δ - 1)
    rw [hdist_filt, Finset.card_union_of_disjoint hdisj_diff]
    omega
  have hc_inj : Function.Injective c := fun i j hcij ↦ by
    by_contra hij
    have h0 : hammingDist (c i) (c j) = 0 := by rw [hcij, hammingDist_self]
    have hd_eq := hc_dist i j hij
    omega
  let C' : Finset (↥P' → ZMod 2) := Finset.univ.image c
  have hC'_card : C'.card = ℓ := by
    rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
  have hC'_wt : ∀ x ∈ C', hammingNorm x = q - δ := by
    rintro x hx
    rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
    exact hc_norm i
  have hC'_dist : ∀ x ∈ C', ∀ y ∈ C', x ≠ y → 2 * (q - δ - 1) ≤ hammingDist x y := by
    rintro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, -, rfl⟩
    have hij : i ≠ j := fun h ↦ hxy (by subst h; rfl)
    rw [hc_dist i j hij]
  have hδ'_pos : 1 ≤ q - δ - 1 := by omega
  have hw_sub : (q - δ) - (q - δ - 1) + 1 = 2 := by omega
  have hju := johnson_unrestricted_mul_le hδ'_pos hC'_wt hC'_dist
  rw [hw_sub, hC'_card, hP'_card] at hju
  have hjr := johnson_restricted_mul_le hC'_wt hC'_dist
  rw [hC'_card, hP'_card] at hjr
  exact ⟨hn_eq, hℓ_mul_le, hju, hjr⟩

end PrivatePointCode

/-! ### 3. Theorem 5 Part 1 (`\eqref{johnson1}`): Unrestricted Johnson Bound -/

section Johnson1

private lemma two_mul_choose_two (n : ℕ) : 2 * Nat.choose n 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  have hev : Even (n * (n - 1)) := Nat.even_mul_pred_self n
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp hev)

private lemma johnson1_quad_solve {L B s D K Γ : ℝ} (hs : 0 < s) (hB : 0 < B) (hD : 0 < D)
    (hΓ : 0 < Γ) (hLB : s * L ≤ B) (hK : K = s * (2 * B - 1) + D)
    (hΓ_eq : Γ = s ^ 2 + 2 * s * (2 * B - 1) * D + D ^ 2)
    (hineq : L * D ≤ (B - s * L) * (B - s * L - 1)) :
    L ≤ (K - Real.sqrt Γ) / (2 * s ^ 2) := by
  have hquad : 0 ≤ s ^ 2 * L ^ 2 - K * L + B * (B - 1) := by
    have hid : s ^ 2 * L ^ 2 - K * L + B * (B - 1) =
        (B - s * L) * (B - s * L - 1) - L * D := by
      rw [hK]; ring
    linarith
  have hΓ_id : K ^ 2 - 4 * s ^ 2 * (B * (B - 1)) = Γ := by
    rw [hK, hΓ_eq]; ring
  have hsq_ge : Real.sqrt Γ ^ 2 ≤ (2 * s ^ 2 * L - K) ^ 2 := by
    have hcomp : (2 * s ^ 2 * L - K) ^ 2 - (K ^ 2 - 4 * s ^ 2 * (B * (B - 1))) =
        4 * s ^ 2 * (s ^ 2 * L ^ 2 - K * L + B * (B - 1)) := by ring
    have h4s2 : 0 ≤ 4 * s ^ 2 * (s ^ 2 * L ^ 2 - K * L + B * (B - 1)) := by positivity
    rw [Real.sq_sqrt hΓ.le, ← hΓ_id]
    linarith
  have hupper_lt : 2 * s * B - K < Real.sqrt Γ := by
    have hdiff : (2 * s * B - K) ^ 2 < Γ := by
      have hsub : Γ - (2 * s * B - K) ^ 2 = 4 * s * B * D := by rw [hK, hΓ_eq]; ring
      have hpos : 0 < 4 * s * B * D := by positivity
      linarith
    rcases le_or_gt (2 * s * B - K) 0 with hle0 | hpos0
    · exact lt_of_le_of_lt hle0 (Real.sqrt_pos.mpr hΓ)
    · rw [Real.lt_sqrt hpos0.le]
      exact hdiff
  have hnot_upper : 2 * s ^ 2 * L - K < Real.sqrt Γ := by
    have h1 : 2 * s * B - 2 * s ^ 2 * L = 2 * s * (B - s * L) := by ring
    have h2 : 0 ≤ 2 * s * (B - s * L) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hneg_branch : 2 * s ^ 2 * L - K ≤ -Real.sqrt Γ := by
    by_contra hlt
    push Not at hlt
    have habs : |2 * s ^ 2 * L - K| < Real.sqrt Γ := abs_lt.mpr ⟨hlt, hnot_upper⟩
    have hsq_lt : (2 * s ^ 2 * L - K) ^ 2 < Real.sqrt Γ ^ 2 := by
      rw [← sq_abs (2 * s ^ 2 * L - K)]
      exact sq_lt_sq' (by linarith [abs_nonneg (2 * s ^ 2 * L - K)]) habs
    linarith
  rw [le_div_iff₀ (by positivity : 0 < 2 * s ^ 2)]
  linarith

private lemma johnson1_real_ineq {ℓ δ q : ℕ} (hδ : 2 ≤ δ) (hq : δ + 2 ≤ q)
    (hℓ_le : ℓ * (δ + 1) ≤ q ^ 2 + q + 1)
    (hchoose : ℓ * Nat.choose (q - δ) 2 ≤ Nat.choose (q ^ 2 + q + 1 - ℓ * (δ + 1)) 2) :
    (ℓ : ℝ) ≤ ((2 * (δ : ℝ) + 3) * (q : ℝ) ^ 2 + (q : ℝ) + ((δ : ℝ) + 1) ^ 2 -
      Real.sqrt (johnsonGamma (δ : ℝ) (q : ℝ))) / (2 * ((δ : ℝ) + 1) ^ 2) := by
  have hmul2 : ℓ * ((q - δ) * (q - δ - 1)) ≤
      (q ^ 2 + q + 1 - ℓ * (δ + 1)) * (q ^ 2 + q + 1 - ℓ * (δ + 1) - 1) := by
    calc ℓ * ((q - δ) * (q - δ - 1))
        = ℓ * (2 * Nat.choose (q - δ) 2) := by rw [two_mul_choose_two]
      _ = 2 * (ℓ * Nat.choose (q - δ) 2) := by ring
      _ ≤ 2 * Nat.choose (q ^ 2 + q + 1 - ℓ * (δ + 1)) 2 := Nat.mul_le_mul_left 2 hchoose
      _ = (q ^ 2 + q + 1 - ℓ * (δ + 1)) * (q ^ 2 + q + 1 - ℓ * (δ + 1) - 1) :=
          two_mul_choose_two _
  have hmul2R : ((ℓ * ((q - δ) * (q - δ - 1)) : ℕ) : ℝ) ≤
      (((q ^ 2 + q + 1 - ℓ * (δ + 1)) * (q ^ 2 + q + 1 - ℓ * (δ + 1) - 1) : ℕ) : ℝ) := by
    exact_mod_cast hmul2
  have hdR : (2 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hqR : (δ : ℝ) + 2 ≤ (q : ℝ) := by exact_mod_cast hq
  let B : ℝ := (q : ℝ) ^ 2 + (q : ℝ) + 1
  let s : ℝ := (δ : ℝ) + 1
  let D : ℝ := ((q : ℝ) - (δ : ℝ)) * ((q : ℝ) - (δ : ℝ) - 1)
  let K : ℝ := (2 * (δ : ℝ) + 3) * (q : ℝ) ^ 2 + (q : ℝ) + ((δ : ℝ) + 1) ^ 2
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hD_pos : 0 < D := by
    have h1 : 0 < (q : ℝ) - (δ : ℝ) := by linarith
    have h2 : 0 < (q : ℝ) - (δ : ℝ) - 1 := by linarith
    dsimp [D]; positivity
  have hL_le_B : s * (ℓ : ℝ) ≤ B := by
    have hcast : ((ℓ * (δ + 1) : ℕ) : ℝ) ≤ ((q ^ 2 + q + 1 : ℕ) : ℝ) := by exact_mod_cast hℓ_le
    push_cast at hcast
    dsimp [s, B]; linarith
  have hN_cast : ((q ^ 2 + q + 1 - ℓ * (δ + 1) : ℕ) : ℝ) = B - s * (ℓ : ℝ) := by
    rw [Nat.cast_sub hℓ_le]
    push_cast
    dsimp [B, s]; ring
  have hN1_cast : (((q ^ 2 + q + 1 - ℓ * (δ + 1)) *
      (q ^ 2 + q + 1 - ℓ * (δ + 1) - 1) : ℕ) : ℝ) =
      (B - s * (ℓ : ℝ)) * (B - s * (ℓ : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos (q ^ 2 + q + 1 - ℓ * (δ + 1)) with hN0 | hNpos
    · have hBN : B - s * (ℓ : ℝ) = 0 := by rw [← hN_cast, hN0, Nat.cast_zero]
      simp [hN0, hBN]
    · rw [Nat.cast_mul, Nat.cast_sub hNpos, hN_cast]; push_cast; ring
  have hD_cast : ((ℓ * ((q - δ) * (q - δ - 1)) : ℕ) : ℝ) = (ℓ : ℝ) * D := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : δ ≤ q),
      Nat.cast_sub (by omega : 1 ≤ q - δ), Nat.cast_sub (by omega : δ ≤ q)]
    push_cast
    rfl
  rw [hD_cast, hN1_cast] at hmul2R
  exact johnson1_quad_solve hs_pos hB_pos hD_pos (johnsonGamma_pos hdR hqR) hL_le_B
    (by dsimp [K, s, B, D]; ring)
    (by rw [johnsonGamma_eq_sum_sq]; dsimp [s, B, D]; ring)
    hmul2R

/-- **Theorem 5 part 1 (`\eqref{johnson1}`)**: for any `q`-ary optimal `(n, k, 2δ + 2; 2, δ)` LRC
with disjoint MDS repair groups (`2 ≤ δ`, `δ + 2 ≤ q`),
`n ≤ (δ + 1) * ⌊((2δ + 3)q^2 + q + (δ + 1)^2 - √Γ) / (2(δ + 1)^2)⌋`. -/
theorem theorem5_johnson1 {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} {δ : ℕ} (hδ : 2 ≤ δ) (hq : δ + 2 ≤ Fintype.card F)
    (hC : C ≠ ⊥) (hdisj : HasDisjointMdsRepairGroups C 2 δ)
    (hd : (C : Set (ι → F)).hammingMinDist = 2 * δ + 2)
    (hopt : 2 * δ + 2 = TauCeti.localityBound (Fintype.card ι) (Module.finrank F C) 2 δ) :
    Fintype.card ι ≤ (δ + 1) * Nat.floor
      (((2 * (δ : ℝ) + 3) * (Fintype.card F : ℝ) ^ 2 + (Fintype.card F : ℝ) +
          ((δ : ℝ) + 1) ^ 2 - Real.sqrt (johnsonGamma (δ : ℝ) (Fintype.card F : ℝ))) /
        (2 * ((δ : ℝ) + 1) ^ 2)) := by
  obtain ⟨hn_eq, hℓ_le, hchoose, -⟩ :=
    privatePoint_johnson_inequalities hδ hq hC hdisj hd hopt
  have hreal := johnson1_real_ineq hδ hq hℓ_le hchoose
  rw [← hn_eq, mul_comm (Fintype.card ι / (δ + 1)) (δ + 1)]
  exact Nat.mul_le_mul_left (δ + 1) (Nat.le_floor hreal)

/-- Maximum-length form of Theorem 5 part 1 (`\eqref{johnson1}`):
`maxOptimalDisjointLRCLength q (2 * δ + 2) 2 δ ≤ (δ + 1) * ⌊...⌋` for `2 ≤ δ`, `δ + 2 ≤ q`. -/
theorem theorem5_johnson1_max_le {q δ : ℕ} (hδ : 2 ≤ δ) (hq : δ + 2 ≤ q) :
    maxOptimalDisjointLRCLength q (2 * δ + 2) 2 δ ≤ (δ + 1) * Nat.floor
      (((2 * (δ : ℝ) + 3) * (q : ℝ) ^ 2 + (q : ℝ) + ((δ : ℝ) + 1) ^ 2 -
          Real.sqrt (johnsonGamma (δ : ℝ) (q : ℝ))) /
        (2 * ((δ : ℝ) + 1) ^ 2)) := by
  apply maxOptimalDisjointLRCLength_le_of_forall_le
  rintro n hn
  rcases isAchievableOptimalDisjointLRCLength_iff.mp hn with
    ⟨F, _, _, _, C, hFq, hC, hdisj, hd, hopt⟩
  have h1 := theorem5_johnson1 hδ (hFq ▸ hq) hC hdisj hd (by simpa [Fintype.card_fin] using hopt)
  simpa [Fintype.card_fin, hFq] using h1

/-- Asymptotic `O(q^2)` estimate for the Theorem 5 part 1 (`\eqref{johnson1}`) upper bound. -/
theorem theorem5_johnson1_isBigO (δ : ℕ) :
    (fun q : ℕ ↦ ((δ + 1 : ℝ) * Nat.floor
      (((2 * (δ : ℝ) + 3) * (q : ℝ) ^ 2 + (q : ℝ) + ((δ : ℝ) + 1) ^ 2 -
          Real.sqrt (johnsonGamma (δ : ℝ) (q : ℝ))) /
        (2 * ((δ : ℝ) + 1) ^ 2)))) =O[Filter.atTop] (fun q : ℕ ↦ (q : ℝ) ^ 2) := by
  let c : ℝ := (2 * (δ : ℝ) + 4 + ((δ : ℝ) + 1) ^ 2) / (2 * ((δ : ℝ) + 1))
  refine (Asymptotics.isBigOWith_iff (c := c).mpr ?_).isBigO
  refine Filter.eventually_atTop.mpr ⟨1, fun q hq ↦ ?_⟩
  let x : ℝ := ((2 * (δ : ℝ) + 3) * (q : ℝ) ^ 2 + (q : ℝ) + ((δ : ℝ) + 1) ^ 2 -
      Real.sqrt (johnsonGamma (δ : ℝ) (q : ℝ))) / (2 * ((δ : ℝ) + 1) ^ 2)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hs : (0 : ℝ) < (δ : ℝ) + 1 := by positivity
  have hnorm_lhs : ‖((δ + 1 : ℝ) * (Nat.floor x : ℝ))‖ = ((δ : ℝ) + 1) * (Nat.floor x : ℝ) :=
    Real.norm_of_nonneg (by positivity)
  have hnorm_rhs : ‖(q : ℝ) ^ 2‖ = (q : ℝ) ^ 2 := Real.norm_of_nonneg (by positivity)
  rw [hnorm_lhs, hnorm_rhs]
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [Nat.floor_of_nonpos hx0.le, Nat.cast_zero, mul_zero]
    have hc0 : 0 ≤ c := by dsimp [c]; positivity
    positivity
  · have hfl : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx0
    have hx_le : x ≤ ((2 * (δ : ℝ) + 4 + ((δ : ℝ) + 1) ^ 2) * (q : ℝ) ^ 2) /
        (2 * ((δ : ℝ) + 1) ^ 2) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hsqrt : 0 ≤ Real.sqrt (johnsonGamma (δ : ℝ) (q : ℝ)) := Real.sqrt_nonneg _
      have hq_sq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      have h1_sq : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      nlinarith
    calc ((δ : ℝ) + 1) * (Nat.floor x : ℝ)
        ≤ ((δ : ℝ) + 1) * x := mul_le_mul_of_nonneg_left hfl hs.le
      _ ≤ ((δ : ℝ) + 1) * (((2 * (δ : ℝ) + 4 + ((δ : ℝ) + 1) ^ 2) * (q : ℝ) ^ 2) /
            (2 * ((δ : ℝ) + 1) ^ 2)) := mul_le_mul_of_nonneg_left hx_le hs.le
      _ = c * (q : ℝ) ^ 2 := by dsimp [c]; field_simp [hs.ne']

/-- Asymptotic `O(q^2)` estimate for `maxOptimalDisjointLRCLength q (2 * δ + 2) 2 δ` via
Theorem 5 part 1 (`\eqref{johnson1}`). -/
theorem theorem5_johnson1_max_isBigO {δ : ℕ} (hδ : 2 ≤ δ) :
    (fun q : ℕ ↦ (maxOptimalDisjointLRCLength q (2 * δ + 2) 2 δ : ℝ)) =O[Filter.atTop]
      (fun q : ℕ ↦ (q : ℝ) ^ 2) := by
  have hle : ∀ᶠ q in Filter.atTop,
      ‖(maxOptimalDisjointLRCLength q (2 * δ + 2) 2 δ : ℝ)‖ ≤
        1 * ‖((δ + 1 : ℝ) * Nat.floor
          (((2 * (δ : ℝ) + 3) * (q : ℝ) ^ 2 + (q : ℝ) + ((δ : ℝ) + 1) ^ 2 -
              Real.sqrt (johnsonGamma (δ : ℝ) (q : ℝ))) /
            (2 * ((δ : ℝ) + 1) ^ 2)))‖ := by
    refine Filter.eventually_atTop.mpr ⟨δ + 2, fun q hq ↦ ?_⟩
    rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    have hnat := theorem5_johnson1_max_le hδ hq
    exact_mod_cast hnat
  exact (Asymptotics.IsBigO.of_bound 1 hle).trans (theorem5_johnson1_isBigO δ)

end Johnson1

/-! ### 4. Theorem 5 Part 2 (`\eqref{johnson2}`): Restricted Johnson Bound -/

section Johnson2

private lemma johnson2_quad_solve {L a b c r : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (hdisc : b ^ 2 + 4 * a * c = r ^ 2) (hquad : a * L ^ 2 - b * L - c ≤ 0) :
    L ≤ (b + r) / (2 * a) := by
  have hsq_le : (2 * a * L - b) ^ 2 ≤ r ^ 2 := by
    have hcomp : (2 * a * L - b) ^ 2 - (b ^ 2 + 4 * a * c) =
        4 * a * (a * L ^ 2 - b * L - c) := by ring
    have hneg : 4 * a * (a * L ^ 2 - b * L - c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hquad
    linarith
  have hbound : 2 * a * L - b ≤ r := (abs_le_of_sq_le_sq' hsq_le hr).2
  rw [le_div_iff₀ (by positivity : 0 < 2 * a)]
  linarith

private lemma johnson2_real_ineq {ℓ δ q : ℕ} (hδ : 2 ≤ δ) (hq : δ + 2 ≤ q)
    (hℓ_le : ℓ * (δ + 1) ≤ q ^ 2 + q + 1)
    (hres : (ℓ : ℝ) * (((q - δ : ℕ) : ℝ) ^ 2 -
      (q - δ : ℕ) * ((q ^ 2 + q + 1 - ℓ * (δ + 1) : ℕ) : ℝ) +
      (q - δ - 1 : ℕ) * ((q ^ 2 + q + 1 - ℓ * (δ + 1) : ℕ) : ℝ)) ≤
      (q - δ - 1 : ℕ) * ((q ^ 2 + q + 1 - ℓ * (δ + 1) : ℕ) : ℝ)) :
    (ℓ : ℝ) ≤ ((δ : ℝ) * ((q : ℝ) + 2) + 2 + (q : ℝ) * Real.sqrt
      (4 * ((δ : ℝ) + 1) * (q : ℝ) - (3 * (δ : ℝ) ^ 2 + 4 * (δ : ℝ)))) /
      (2 * ((δ : ℝ) + 1)) := by
  have hdR : (2 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hqR : (δ : ℝ) + 2 ≤ (q : ℝ) := by exact_mod_cast hq
  let B : ℝ := (q : ℝ) ^ 2 + (q : ℝ) + 1
  let s : ℝ := (δ : ℝ) + 1
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hq_nonneg : 0 ≤ (q : ℝ) := by linarith
  have hN_cast : ((q ^ 2 + q + 1 - ℓ * (δ + 1) : ℕ) : ℝ) = B - s * (ℓ : ℝ) := by
    rw [Nat.cast_sub hℓ_le]
    push_cast
    dsimp [B, s]; ring
  have hw_cast : ((q - δ : ℕ) : ℝ) = (q : ℝ) - (δ : ℝ) := by
    rw [Nat.cast_sub (by omega : δ ≤ q)]
  have hw1_cast : ((q - δ - 1 : ℕ) : ℝ) = (q : ℝ) - (δ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q - δ), Nat.cast_sub (by omega : δ ≤ q)]
    push_cast; ring
  rw [hN_cast, hw_cast, hw1_cast] at hres
  let b : ℝ := (δ : ℝ) * ((q : ℝ) + 2) + 2
  let c : ℝ := ((q : ℝ) - (δ : ℝ) - 1) * B
  let rad : ℝ := 4 * ((δ : ℝ) + 1) * (q : ℝ) - (3 * (δ : ℝ) ^ 2 + 4 * (δ : ℝ))
  have hquad : s * (ℓ : ℝ) ^ 2 - b * (ℓ : ℝ) - c ≤ 0 := by
    have hid : s * (ℓ : ℝ) ^ 2 - b * (ℓ : ℝ) - c =
        (ℓ : ℝ) * (((q : ℝ) - (δ : ℝ)) ^ 2 - ((q : ℝ) - (δ : ℝ)) * (B - s * (ℓ : ℝ)) +
          ((q : ℝ) - (δ : ℝ) - 1) * (B - s * (ℓ : ℝ))) -
          ((q : ℝ) - (δ : ℝ) - 1) * (B - s * (ℓ : ℝ)) := by
      dsimp [s, b, c, B]; ring
    linarith
  have hrad_pos : 0 < rad := by
    have hid : rad = (δ : ℝ) ^ 2 + 8 * (δ : ℝ) + 8 +
        4 * ((δ : ℝ) + 1) * ((q : ℝ) - ((δ : ℝ) + 2)) := by
      dsimp [rad]; ring
    have hqd : 0 ≤ (q : ℝ) - ((δ : ℝ) + 2) := by linarith
    have hδ0 : 0 ≤ (δ : ℝ) := by linarith
    have hpos : 0 < (δ : ℝ) ^ 2 + 8 * (δ : ℝ) + 8 +
        4 * ((δ : ℝ) + 1) * ((q : ℝ) - ((δ : ℝ) + 2)) := by positivity
    linarith
  have hdisc : b ^ 2 + 4 * s * c = ((q : ℝ) * Real.sqrt rad) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad_pos.le]
    dsimp [b, s, c, B, rad]; ring
  exact johnson2_quad_solve hs_pos (by positivity) hdisc hquad

/-- **Theorem 5 part 2 (`\eqref{johnson2}`)**: for any `q`-ary optimal `(n, k, 2δ + 2; 2, δ)` LRC
with disjoint MDS repair groups (`2 ≤ δ`, `δ + 2 ≤ q`),
`n ≤ (δ + 1) * ⌊((δ(q + 2) + 2) + q√(4(δ + 1)q - (3δ^2 + 4δ))) / (2(δ + 1))⌋`. -/
theorem theorem5_johnson2 {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} {δ : ℕ} (hδ : 2 ≤ δ) (hq : δ + 2 ≤ Fintype.card F)
    (hC : C ≠ ⊥) (hdisj : HasDisjointMdsRepairGroups C 2 δ)
    (hd : (C : Set (ι → F)).hammingMinDist = 2 * δ + 2)
    (hopt : 2 * δ + 2 = TauCeti.localityBound (Fintype.card ι) (Module.finrank F C) 2 δ) :
    Fintype.card ι ≤ (δ + 1) * Nat.floor
      (((δ : ℝ) * ((Fintype.card F : ℝ) + 2) + 2 +
          (Fintype.card F : ℝ) * Real.sqrt (4 * ((δ : ℝ) + 1) * (Fintype.card F : ℝ) -
            (3 * (δ : ℝ) ^ 2 + 4 * (δ : ℝ)))) / (2 * ((δ : ℝ) + 1))) := by
  obtain ⟨hn_eq, hℓ_le, -, hres⟩ :=
    privatePoint_johnson_inequalities hδ hq hC hdisj hd hopt
  have hreal := johnson2_real_ineq hδ hq hℓ_le hres
  rw [← hn_eq, mul_comm (Fintype.card ι / (δ + 1)) (δ + 1)]
  exact Nat.mul_le_mul_left (δ + 1) (Nat.le_floor hreal)

/-- Maximum-length form of Theorem 5 part 2 (`\eqref{johnson2}`):
`maxOptimalDisjointLRCLength q (2 * δ + 2) 2 δ ≤ (δ + 1) * ⌊...⌋` for `2 ≤ δ`, `δ + 2 ≤ q`. -/
theorem theorem5_johnson2_max_le {q δ : ℕ} (hδ : 2 ≤ δ) (hq : δ + 2 ≤ q) :
    maxOptimalDisjointLRCLength q (2 * δ + 2) 2 δ ≤ (δ + 1) * Nat.floor
      (((δ : ℝ) * ((q : ℝ) + 2) + 2 +
          (q : ℝ) * Real.sqrt (4 * ((δ : ℝ) + 1) * (q : ℝ) -
            (3 * (δ : ℝ) ^ 2 + 4 * (δ : ℝ)))) / (2 * ((δ : ℝ) + 1))) := by
  apply maxOptimalDisjointLRCLength_le_of_forall_le
  rintro n hn
  rcases isAchievableOptimalDisjointLRCLength_iff.mp hn with
    ⟨F, _, _, _, C, hFq, hC, hdisj, hd, hopt⟩
  have h2 := theorem5_johnson2 hδ (hFq ▸ hq) hC hdisj hd (by simpa [Fintype.card_fin] using hopt)
  simpa [Fintype.card_fin, hFq] using h2

/-- Asymptotic `O(q^{3/2})` estimate for the Theorem 5 part 2 (`\eqref{johnson2}`) upper bound. -/
theorem theorem5_johnson2_isBigO (δ : ℕ) :
    (fun q : ℕ ↦ ((δ + 1 : ℝ) * Nat.floor
      (((δ : ℝ) * ((q : ℝ) + 2) + 2 +
          (q : ℝ) * Real.sqrt (4 * ((δ : ℝ) + 1) * (q : ℝ) -
            (3 * (δ : ℝ) ^ 2 + 4 * (δ : ℝ)))) / (2 * ((δ : ℝ) + 1))))) =O[Filter.atTop]
      (fun q : ℕ ↦ (q : ℝ) ^ (3 / 2 : ℝ)) := by
  let c : ℝ := (3 * (δ : ℝ) + 2 + Real.sqrt (4 * ((δ : ℝ) + 1))) / 2
  refine (Asymptotics.isBigOWith_iff (c := c).mpr ?_).isBigO
  refine Filter.eventually_atTop.mpr ⟨1, fun q hq ↦ ?_⟩
  let x : ℝ := ((δ : ℝ) * ((q : ℝ) + 2) + 2 +
      (q : ℝ) * Real.sqrt (4 * ((δ : ℝ) + 1) * (q : ℝ) -
        (3 * (δ : ℝ) ^ 2 + 4 * (δ : ℝ)))) / (2 * ((δ : ℝ) + 1))
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hs : (0 : ℝ) < (δ : ℝ) + 1 := by positivity
  have hnorm_lhs : ‖((δ + 1 : ℝ) * (Nat.floor x : ℝ))‖ = ((δ : ℝ) + 1) * (Nat.floor x : ℝ) :=
    Real.norm_of_nonneg (by positivity)
  have hnorm_rhs : ‖(q : ℝ) ^ (3 / 2 : ℝ)‖ = (q : ℝ) ^ (3 / 2 : ℝ) :=
    Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le _)
  rw [hnorm_lhs, hnorm_rhs]
  have hq_le_rpow : (q : ℝ) ≤ (q : ℝ) ^ (3 / 2 : ℝ) := by
    calc (q : ℝ) = (q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (q : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
  have hq_sqrt_eq : (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) ^ (3 / 2 : ℝ) := by
    calc (q : ℝ) * Real.sqrt (q : ℝ)
        = (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = (q : ℝ) ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hq_pos _ _).symm
      _ = (q : ℝ) ^ (3 / 2 : ℝ) := by norm_num
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [Nat.floor_of_nonpos hx0.le, Nat.cast_zero, mul_zero]
    have hc0 : 0 ≤ c := by dsimp [c]; positivity
    exact mul_nonneg hc0 (Real.rpow_nonneg hq_pos.le _)
  · have hfl : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx0
    have hsqrt_le : Real.sqrt (4 * ((δ : ℝ) + 1) * (q : ℝ) -
        (3 * (δ : ℝ) ^ 2 + 4 * (δ : ℝ))) ≤
        Real.sqrt (4 * ((δ : ℝ) + 1)) * Real.sqrt (q : ℝ) := by
      calc Real.sqrt (4 * ((δ : ℝ) + 1) * (q : ℝ) - (3 * (δ : ℝ) ^ 2 + 4 * (δ : ℝ)))
          ≤ Real.sqrt (4 * ((δ : ℝ) + 1) * (q : ℝ)) := by
            apply Real.sqrt_le_sqrt
            have hsub : 0 ≤ 3 * (δ : ℝ) ^ 2 + 4 * (δ : ℝ) := by positivity
            linarith
        _ = Real.sqrt (4 * ((δ : ℝ) + 1)) * Real.sqrt (q : ℝ) := Real.sqrt_mul (by positivity) _
    have hnum_le : (δ : ℝ) * ((q : ℝ) + 2) + 2 +
        (q : ℝ) * Real.sqrt (4 * ((δ : ℝ) + 1) * (q : ℝ) -
          (3 * (δ : ℝ) ^ 2 + 4 * (δ : ℝ))) ≤
        (3 * (δ : ℝ) + 2 + Real.sqrt (4 * ((δ : ℝ) + 1))) * (q : ℝ) ^ (3 / 2 : ℝ) := by
      have hlin : (δ : ℝ) * ((q : ℝ) + 2) + 2 ≤ (3 * (δ : ℝ) + 2) * (q : ℝ) ^ (3 / 2 : ℝ) := by
        have h1 : (δ : ℝ) * ((q : ℝ) + 2) + 2 ≤ (3 * (δ : ℝ) + 2) * (q : ℝ) := by nlinarith
        have h2 : 0 ≤ 3 * (δ : ℝ) + 2 := by positivity
        exact h1.trans (mul_le_mul_of_nonneg_left hq_le_rpow h2)
      have hrad : (q : ℝ) * Real.sqrt (4 * ((δ : ℝ) + 1) * (q : ℝ) -
          (3 * (δ : ℝ) ^ 2 + 4 * (δ : ℝ))) ≤
          Real.sqrt (4 * ((δ : ℝ) + 1)) * (q : ℝ) ^ (3 / 2 : ℝ) := by
        calc (q : ℝ) * Real.sqrt (4 * ((δ : ℝ) + 1) * (q : ℝ) -
              (3 * (δ : ℝ) ^ 2 + 4 * (δ : ℝ)))
            ≤ (q : ℝ) * (Real.sqrt (4 * ((δ : ℝ) + 1)) * Real.sqrt (q : ℝ)) :=
              mul_le_mul_of_nonneg_left hsqrt_le hq_pos.le
          _ = Real.sqrt (4 * ((δ : ℝ) + 1)) * ((q : ℝ) * Real.sqrt (q : ℝ)) := by ring
          _ = Real.sqrt (4 * ((δ : ℝ) + 1)) * (q : ℝ) ^ (3 / 2 : ℝ) := by rw [hq_sqrt_eq]
      linarith
    have hx_le : x ≤ ((3 * (δ : ℝ) + 2 + Real.sqrt (4 * ((δ : ℝ) + 1))) *
        (q : ℝ) ^ (3 / 2 : ℝ)) / (2 * ((δ : ℝ) + 1)) :=
      div_le_div_of_nonneg_right hnum_le (by positivity)
    calc ((δ : ℝ) + 1) * (Nat.floor x : ℝ)
        ≤ ((δ : ℝ) + 1) * x := mul_le_mul_of_nonneg_left hfl hs.le
      _ ≤ ((δ : ℝ) + 1) * (((3 * (δ : ℝ) + 2 + Real.sqrt (4 * ((δ : ℝ) + 1))) *
            (q : ℝ) ^ (3 / 2 : ℝ)) / (2 * ((δ : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hx_le hs.le
      _ = c * (q : ℝ) ^ (3 / 2 : ℝ) := by dsimp [c]; field_simp [hs.ne']

/-- Asymptotic `O(q^{3/2})` estimate for `maxOptimalDisjointLRCLength q (2 * δ + 2) 2 δ` via
Theorem 5 part 2 (`\eqref{johnson2}`). -/
theorem theorem5_johnson2_max_isBigO {δ : ℕ} (hδ : 2 ≤ δ) :
    (fun q : ℕ ↦ (maxOptimalDisjointLRCLength q (2 * δ + 2) 2 δ : ℝ)) =O[Filter.atTop]
      (fun q : ℕ ↦ (q : ℝ) ^ (3 / 2 : ℝ)) := by
  have hle : ∀ᶠ q in Filter.atTop,
      ‖(maxOptimalDisjointLRCLength q (2 * δ + 2) 2 δ : ℝ)‖ ≤
        1 * ‖((δ + 1 : ℝ) * Nat.floor
          (((δ : ℝ) * ((q : ℝ) + 2) + 2 +
              (q : ℝ) * Real.sqrt (4 * ((δ : ℝ) + 1) * (q : ℝ) -
                (3 * (δ : ℝ) ^ 2 + 4 * (δ : ℝ)))) / (2 * ((δ : ℝ) + 1))))‖ := by
    refine Filter.eventually_atTop.mpr ⟨δ + 2, fun q hq ↦ ?_⟩
    rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    have hnat := theorem5_johnson2_max_le hδ hq
    exact_mod_cast hnat
  exact (Asymptotics.IsBigO.of_bound 1 hle).trans (theorem5_johnson2_isBigO δ)

end Johnson2

end Papers.arxiv_2202_03301
