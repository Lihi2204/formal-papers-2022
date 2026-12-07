module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Rauh, Pradeep Kr. Banerjee,
   Eckehard Olbrich, Guido Montúfar, and Jürgen Jost, "Continuity and Additivity Properties
   of Information Decompositions", arXiv:2204.10982 (v2), https://arxiv.org/abs/2204.10982.
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10982.BrojaAndDep
public import Papers.arxiv_2204_10982.Continuity
public import Papers.arxiv_2204_10982.RedundantInfo

/-!
# Polyhedral Stability of $I_{\dep}$ and Full-Support Continuity of $I_{\red}$

Formalizes Hoffman polyhedral stability on $\Delta_2(P)$, continuity of $P_\Delta$ and $I_{\dep}$,
and continuity of $I_{\red}$ on the open locus of full-support distributions from Section 3 of
`arXiv:2204.10982v2`.

## Main declarations

- `exists_mem_delta2Set_pmfL1Dist_le`, `continuous_pDelta`,
  `continuous_uIYDep`, `continuous_uIZDep`, `continuous_sIDep`, `continuous_cIDep`.
- `continuousOn_sIRed_isFullSupport`, `continuousOn_uIYRed_isFullSupport`,
  `continuousOn_uIZRed_isFullSupport`, `continuousOn_cIRed_isFullSupport`.

## Source correspondence

- `CAD-PID.tex` (Section 3 ).

## Formalization Notes

- None in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set InformationTheory

namespace Papers.arxiv_2204_10982

section PolyhedralAndDepContinuity

private lemma closedCone_linear_bound {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (ι → ℝ) →ₗ[ℝ] E) (B : Finset ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ι → ℝ,
      (∀ i ∈ B, d i ≤ 0) →
      (∀ h : ι → ℝ, L h = 0 → (∀ i ∈ B, 0 ≤ h i) → 0 ≤ ∑ i : ι, d i * h i) →
      ‖d‖ ≤ C * ‖L d‖ := by
  let K : Set (ι → ℝ) := { d : ι → ℝ | (∀ i ∈ B, d i ≤ 0) ∧
    (∀ h : ι → ℝ, L h = 0 → (∀ i ∈ B, 0 ≤ h i) → 0 ≤ ∑ i : ι, d i * h i) }
  have hK_closed : IsClosed K := by
    have h1 : IsClosed { d : ι → ℝ | ∀ i ∈ B, d i ≤ 0 } := by
      have heq : { d : ι → ℝ | ∀ i ∈ B, d i ≤ 0 } = ⋂ i ∈ B, { d : ι → ℝ | d i ≤ 0 } := by
        ext d; simp
      rw [heq]
      exact isClosed_biInter fun i _ ↦ isClosed_le (continuous_apply i) continuous_const
    have h2 : IsClosed { d : ι → ℝ |
        ∀ h : ι → ℝ, L h = 0 → (∀ i ∈ B, 0 ≤ h i) → 0 ≤ ∑ i : ι, d i * h i } := by
      let T := { h : ι → ℝ | L h = 0 ∧ ∀ i ∈ B, 0 ≤ h i }
      have heq : { d : ι → ℝ |
          ∀ h : ι → ℝ, L h = 0 → (∀ i ∈ B, 0 ≤ h i) → 0 ≤ ∑ i : ι, d i * h i } =
          ⋂ h ∈ T, { d : ι → ℝ | 0 ≤ ∑ i : ι, d i * h i } := by
        ext d
        simp [T]
      rw [heq]
      refine isClosed_biInter fun h _ ↦ isClosed_le continuous_const ?_
      exact continuous_iff_continuousAt.2 fun _ ↦ tendsto_sum_univ fun i ↦
        ((continuous_apply i).mul continuous_const).continuousAt
    exact h1.inter h2
  let S : Set (ι → ℝ) := K ∩ Metric.sphere (0 : ι → ℝ) 1
  have hS_comp : IsCompact S := (isCompact_sphere (0 : ι → ℝ) 1).inter_left hK_closed
  by_cases hSne : S.Nonempty
  · have hL_cont : Continuous (fun d : ι → ℝ ↦ ‖L d‖) :=
      continuous_norm.comp (LinearMap.continuous_of_finiteDimensional L)
    obtain ⟨d₀, hd₀_mem, hd₀_min⟩ := hS_comp.exists_isMinOn hSne hL_cont.continuousOn
    have hd₀_norm1 : ‖d₀‖ = 1 := mem_sphere_zero_iff_norm.1 hd₀_mem.2
    have hLd₀_ne : L d₀ ≠ 0 := by
      intro hLd₀
      have hd₀_neg : ∀ i ∈ B, 0 ≤ (-d₀) i := fun i hi ↦ neg_nonneg.2 (hd₀_mem.1.1 i hi)
      have hdot := hd₀_mem.1.2 (-d₀) (by rw [map_neg, hLd₀, neg_zero]) hd₀_neg
      have hsum_nn : ∑ i : ι, d₀ i ^ 2 ≤ 0 := by
        have heq : ∑ i : ι, d₀ i * (-d₀) i = -∑ i : ι, d₀ i ^ 2 := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change d₀ i * (-d₀ i) = -(d₀ i ^ 2)
          ring
        linarith
      have hd₀_zero : d₀ = 0 := by
        ext i
        have hsq : d₀ i ^ 2 ≤ 0 :=
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (d₀ j)) (Finset.mem_univ i)).trans hsum_nn
        exact sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))
      rw [hd₀_zero, norm_zero] at hd₀_norm1
      norm_num at hd₀_norm1
    have hc_pos : 0 < ‖L d₀‖ := norm_pos_iff.2 hLd₀_ne
    refine ⟨‖L d₀‖⁻¹, inv_nonneg.2 hc_pos.le, fun d hd1 hd2 ↦ ?_⟩
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hnd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd0
      have hu_S : ((‖d‖⁻¹) • d) ∈ S := by
        refine ⟨⟨fun i hi ↦ ?_, fun h hLh hB ↦ ?_⟩, ?_⟩
        · exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hnd_pos.le) (hd1 i hi)
        · have heq : ∑ i : ι, ((‖d‖⁻¹) • d) i * h i = ‖d‖⁻¹ * ∑ i : ι, d i * h i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change ‖d‖⁻¹ * d i * h i = ‖d‖⁻¹ * (d i * h i)
            ring
          rw [heq]
          exact mul_nonneg (inv_nonneg.2 hnd_pos.le) (hd2 h hLh hB)
        · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnd_pos.le),
            inv_mul_cancel₀ hnd_pos.ne']
      have hmin := hd₀_min hu_S
      change ‖L d₀‖ ≤ ‖L ((‖d‖⁻¹) • d)‖ at hmin
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnd_pos.le),
        le_inv_mul_iff₀ hnd_pos] at hmin
      rw [inv_mul_eq_div, le_div_iff₀ hc_pos]
      exact hmin
  · refine ⟨0, le_rfl, fun d hd1 hd2 ↦ ?_⟩
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hnd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd0
      have hu_S : ((‖d‖⁻¹) • d) ∈ S := by
        refine ⟨⟨fun i hi ↦ ?_, fun h hLh hB ↦ ?_⟩, ?_⟩
        · exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hnd_pos.le) (hd1 i hi)
        · have heq : ∑ i : ι, ((‖d‖⁻¹) • d) i * h i = ‖d‖⁻¹ * ∑ i : ι, d i * h i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change ‖d‖⁻¹ * d i * h i = ‖d‖⁻¹ * (d i * h i)
            ring
          rw [heq]
          exact mul_nonneg (inv_nonneg.2 hnd_pos.le) (hd2 h hLh hB)
        · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnd_pos.le),
            inv_mul_cancel₀ hnd_pos.ne']
      exact absurd ⟨_, hu_S⟩ hSne

private lemma hoffman_nonneg_linear {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (ι → ℝ) →ₗ[ℝ] E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x x' : ι → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ x' i) →
      ∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧ L y = L x' ∧ ‖y - x‖ ≤ C * ‖L x' - L x‖ := by
  classical
  have hB_bound : ∀ B : Finset ι, ∃ C_B : ℝ, 0 ≤ C_B ∧ ∀ d : ι → ℝ,
      (∀ i ∈ B, d i ≤ 0) →
      (∀ h : ι → ℝ, L h = 0 → (∀ i ∈ B, 0 ≤ h i) → 0 ≤ ∑ i : ι, d i * h i) →
      ‖d‖ ≤ C_B * ‖L d‖ := closedCone_linear_bound L
  choose C_B hC_B0 hC_B using hB_bound
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty C_B
  have hC0 : 0 ≤ C := (hC_B0 ∅).trans (Finset.le_sup' C_B (Finset.mem_univ ∅))
  refine ⟨C, hC0, fun x x' _ hx' ↦ ?_⟩
  let R : ℝ := ∑ i : ι, (x' i - x i) ^ 2
  let Pset : Set (ι → ℝ) := { y : ι → ℝ | (∀ i, 0 ≤ y i) ∧ L y = L x' ∧
    ∑ i : ι, (y i - x i) ^ 2 ≤ R }
  have hP_closed : IsClosed Pset := by
    have h1 : IsClosed { y : ι → ℝ | ∀ i, 0 ≤ y i } := by
      have heq : { y : ι → ℝ | ∀ i, 0 ≤ y i } = ⋂ i : ι, { y : ι → ℝ | 0 ≤ y i } := by
        ext y; simp
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed { y : ι → ℝ | L y = L x' } :=
      isClosed_eq (LinearMap.continuous_of_finiteDimensional L) continuous_const
    have h3 : IsClosed { y : ι → ℝ | ∑ i : ι, (y i - x i) ^ 2 ≤ R } :=
      isClosed_le (continuous_iff_continuousAt.2 fun _ ↦ tendsto_sum_univ fun i ↦
        (((continuous_apply i).sub continuous_const).pow 2).continuousAt) continuous_const
    exact h1.inter (h2.inter h3)
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hP_comp : IsCompact Pset :=
    IsCompact.of_isClosed_subset
      (s := Set.pi Set.univ fun i : ι ↦ Set.Icc (0 : ℝ) (|x i| + Real.sqrt R))
      (isCompact_univ_pi fun _ ↦ isCompact_Icc) hP_closed fun y ⟨hy0, _, hyR⟩ i _ ↦ by
        refine ⟨hy0 i, ?_⟩
        have hsq : (y i - x i) ^ 2 ≤ R :=
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j - x j)) (Finset.mem_univ i)).trans hyR
        have habs : |y i - x i| ≤ Real.sqrt R :=
          (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hsq)
        linarith [abs_le.1 habs, le_abs_self (x i)]
  have hx'_mem : x' ∈ Pset := ⟨hx', rfl, le_rfl⟩
  have hobj_cont : Continuous (fun y : ι → ℝ ↦ ∑ i : ι, (y i - x i) ^ 2) :=
    continuous_iff_continuousAt.2 fun _ ↦ tendsto_sum_univ fun i ↦
      (((continuous_apply i).sub continuous_const).pow 2).continuousAt
  obtain ⟨y, hy_mem, hy_min⟩ := hP_comp.exists_isMinOn ⟨x', hx'_mem⟩ hobj_cont.continuousOn
  let B : Finset ι := Finset.univ.filter fun i : ι ↦ y i = 0
  have hd_B : ∀ i ∈ B, (y - x) i ≤ 0 := fun i hi ↦ by
    have hy0 : y i = 0 := (Finset.mem_filter.1 hi).2
    change y i - x i ≤ 0
    linarith [‹∀ i, 0 ≤ x i› i]
  have hd_dual : ∀ h : ι → ℝ, L h = 0 → (∀ i ∈ B, 0 ≤ h i) → 0 ≤ ∑ i : ι, (y - x) i * h i := by
    intro h hLh hB
    by_contra hlt
    push Not at hlt
    let Ssum : ℝ := ∑ i : ι, (y - x) i * h i
    let Hsum : ℝ := ∑ i : ι, h i ^ 2
    let A : Finset ι := Finset.univ.filter fun i : ι ↦ 0 < y i ∧ h i < 0
    have ht₀_ex : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ i, h i < 0 → t₀ * (-h i) ≤ y i := by
      by_cases hA : A.Nonempty
      · let t₀ := A.inf' hA fun i ↦ y i / (-h i)
        obtain ⟨i₀, hi₀A, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hA fun i ↦ y i / (-h i)
        have ht₀_pos : 0 < t₀ := by
          dsimp only [t₀]
          rw [hi₀_eq]
          have hi₀' := (Finset.mem_filter.1 hi₀A).2
          exact div_pos hi₀'.1 (neg_pos.2 hi₀'.2)
        refine ⟨t₀, ht₀_pos, fun i hi_neg ↦ ?_⟩
        by_cases hyi0 : y i = 0
        · exfalso
          have hiB : i ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ i, hyi0⟩
          linarith [hB i hiB]
        · have hyi_pos : 0 < y i := lt_of_le_of_ne (hy_mem.1 i) (Ne.symm hyi0)
          have hiA : i ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ i, hyi_pos, hi_neg⟩
          have hle : t₀ ≤ y i / (-h i) := Finset.inf'_le _ hiA
          rwa [le_div_iff₀ (neg_pos.2 hi_neg)] at hle
      · refine ⟨1, zero_lt_one, fun i hi_neg ↦ ?_⟩
        by_cases hyi0 : y i = 0
        · exfalso
          have hiB : i ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ i, hyi0⟩
          linarith [hB i hiB]
        · exfalso
          have hyi_pos : 0 < y i := lt_of_le_of_ne (hy_mem.1 i) (Ne.symm hyi0)
          exact hA ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hyi_pos, hi_neg⟩⟩
    obtain ⟨t₀, ht₀_pos, ht₀_le⟩ := ht₀_ex
    have hH_nn : 0 ≤ Hsum := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    let t : ℝ := min t₀ (-Ssum / (Hsum + 1))
    have ht_pos : 0 < t := lt_min ht₀_pos (div_pos (neg_pos.2 hlt) (by linarith))
    have hyth_nn : ∀ i, 0 ≤ (y + t • h) i := fun i ↦ by
      change 0 ≤ y i + t * h i
      by_cases hi_neg : h i < 0
      · have h1 := ht₀_le i hi_neg
        have h2 : t * (-h i) ≤ t₀ * (-h i) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (neg_pos.2 hi_neg).le
        linarith
      · exact add_nonneg (hy_mem.1 i) (mul_nonneg ht_pos.le (not_lt.1 hi_neg))
    have hyth_L : L (y + t • h) = L x' := by
      rw [map_add, map_smul, hLh, smul_zero, add_zero, hy_mem.2.1]
    have hquad : ∑ i : ι, ((y + t • h) i - x i) ^ 2 =
        (∑ i : ι, (y i - x i) ^ 2) + t * (2 * Ssum + t * Hsum) := by
      have hterm : ∀ i : ι, ((y + t • h) i - x i) ^ 2 =
          (y i - x i) ^ 2 + 2 * t * ((y - x) i * h i) + t ^ 2 * h i ^ 2 := fun i ↦ by
        change (y i + t * h i - x i) ^ 2 =
          (y i - x i) ^ 2 + 2 * t * ((y i - x i) * h i) + t ^ 2 * h i ^ 2
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      change (∑ i : ι, (y i - x i) ^ 2) + 2 * t * Ssum + t ^ 2 * Hsum =
        (∑ i : ι, (y i - x i) ^ 2) + t * (2 * Ssum + t * Hsum)
      ring
    have htH : t * Hsum ≤ -Ssum := by
      have h1 : t * Hsum ≤ (-Ssum / (Hsum + 1)) * Hsum :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hH_nn
      have h2 : (-Ssum / (Hsum + 1)) * Hsum ≤ -Ssum := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith [hlt]
      exact h1.trans h2
    have hstrict : ∑ i : ι, ((y + t • h) i - x i) ^ 2 < ∑ i : ι, (y i - x i) ^ 2 := by
      rw [hquad]
      have hneg : t * (2 * Ssum + t * Hsum) < 0 :=
        mul_neg_of_pos_of_neg ht_pos (by linarith)
      linarith
    have hyth_mem : y + t • h ∈ Pset :=
      ⟨hyth_nn, hyth_L, hstrict.le.trans hy_mem.2.2⟩
    have hmin_le : ∑ i : ι, (y i - x i) ^ 2 ≤ ∑ i : ι, ((y + t • h) i - x i) ^ 2 :=
      hy_min hyth_mem
    linarith
  refine ⟨y, hy_mem.1, hy_mem.2.1, ?_⟩
  have h1 := hC_B B (y - x) hd_B hd_dual
  rw [map_sub, hy_mem.2.1] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (Finset.le_sup' C_B (Finset.mem_univ B)) (norm_nonneg _))

/-- Quantitative polytope transport on `delta2Set`: any `R ∈ delta2Set P` can be transported to
`R' ∈ delta2Set P'` with `‖R' - R‖₁ ≤ K * ‖P' - P‖₁` for a constant `K` depending only on
`S, Y, Z`. -/
theorem exists_mem_delta2Set_pmfL1Dist_le (S Y Z : Type*) [Fintype S] [Fintype Y] [Fintype Z] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P P' : PMF (S × Y × Z)) {R : PMF (S × Y × Z)},
      R ∈ delta2Set P → ∃ R' ∈ delta2Set P', pmfL1Dist R' R ≤ K * pmfL1Dist P' P := by
  classical
  let E := (S × Y → ℝ) × (S × Z → ℝ) × (Y × Z → ℝ)
  let L : (S × Y × Z → ℝ) →ₗ[ℝ] E :=
    { toFun := fun f ↦
        (fun p ↦ ∑ z : Z, f (p.1, p.2, z),
         fun p ↦ ∑ y : Y, f (p.1, y, p.2),
         fun p ↦ ∑ s : S, f (s, p.1, p.2))
      map_add' := fun _ _ ↦ Prod.ext
        (funext fun _ ↦ Finset.sum_add_distrib)
        (Prod.ext (funext fun _ ↦ Finset.sum_add_distrib)
          (funext fun _ ↦ Finset.sum_add_distrib))
      map_smul' := fun _ _ ↦ Prod.ext
        (funext fun _ ↦ (Finset.mul_sum _ _ _).symm)
        (Prod.ext (funext fun _ ↦ (Finset.mul_sum _ _ _).symm)
          (funext fun _ ↦ (Finset.mul_sum _ _ _).symm)) }
  obtain ⟨C, hC0, hC⟩ := hoffman_nonneg_linear L
  let n : ℝ := Fintype.card (S × Y × Z)
  refine ⟨n * C, by positivity, fun P P' R hR ↦ ?_⟩
  obtain ⟨y, hy0, hyL, hynorm⟩ := hC (prob R) (prob P') (prob_nonneg R) (prob_nonneg P')
  have hLP_eq : ∀ Q : PMF (S × Y × Z),
      L (prob Q) = (prob (margSY Q), prob (margSZ Q), prob (margYZ Q)) := fun Q ↦ by
    ext ⟨a, b⟩
    · exact (prob_margSY Q a b).symm
    · exact (prob_margSZ Q a b).symm
    · exact (prob_margYZ Q a b).symm
  have hLRP : L (prob R) = L (prob P) := by
    rw [hLP_eq R, hLP_eq P, hR.1, hR.2.1, hR.2.2]
  have hy1 : ∑ x : S × Y × Z, y x = 1 := by
    have h1 : ∑ p : S × Y, (L y).1 p = ∑ x : S × Y × Z, y x := by
      rw [Fintype.sum_prod_type (f := fun p : S × Y ↦ _), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Fintype.sum_prod_type]
      rfl
    rw [← h1, hyL, hLP_eq P', sum_prob_eq_one (margSY P')]
  let R' : PMF (S × Y × Z) := pmfOfReal y hy0 hy1
  have hR'mem : R' ∈ delta2Set P' := by
    have hLR' : L (prob R') = L (prob P') := by
      have hprob : prob R' = y := funext (prob_pmfOfReal y hy0 hy1)
      rw [hprob, hyL]
    rw [hLP_eq R', hLP_eq P'] at hLR'
    refine ⟨pmf_ext_prob fun p ↦ congrFun (Prod.ext_iff.1 hLR').1 p,
      pmf_ext_prob fun p ↦ congrFun (Prod.ext_iff.1 (Prod.ext_iff.1 hLR').2).1 p,
      pmf_ext_prob fun p ↦ congrFun (Prod.ext_iff.1 (Prod.ext_iff.1 hLR').2).2 p⟩
  have hLdiff : ‖L (prob P') - L (prob R)‖ ≤ pmfL1Dist P' P := by
    rw [hLRP, hLP_eq P', hLP_eq P]
    have h1 : ‖prob (margSY P') - prob (margSY P)‖ ≤ pmfL1Dist P' P := by
      rw [pi_norm_le_iff_of_nonneg (pmfL1Dist_nonneg P' P)]
      intro p
      exact (abs_prob_sub_le_dist (margSY P') (margSY P) p).trans
        (pmfL1Dist_map_le P' P (fun x ↦ (x.1, x.2.1)))
    have h2 : ‖prob (margSZ P') - prob (margSZ P)‖ ≤ pmfL1Dist P' P := by
      rw [pi_norm_le_iff_of_nonneg (pmfL1Dist_nonneg P' P)]
      intro p
      exact (abs_prob_sub_le_dist (margSZ P') (margSZ P) p).trans
        (pmfL1Dist_map_le P' P (fun x ↦ (x.1, x.2.2)))
    have h3 : ‖prob (margYZ P') - prob (margYZ P)‖ ≤ pmfL1Dist P' P := by
      rw [pi_norm_le_iff_of_nonneg (pmfL1Dist_nonneg P' P)]
      intro p
      exact (abs_prob_sub_le_dist (margYZ P') (margYZ P) p).trans
        (pmfL1Dist_map_le P' P (fun x ↦ (x.2.1, x.2.2)))
    exact max_le h1 (max_le h2 h3)
  have hdist : pmfL1Dist R' R ≤ n * C * pmfL1Dist P' P := by
    rw [pmfL1Dist_def]
    calc ∑ x : S × Y × Z, |prob R' x - prob R x|
        = ∑ x : S × Y × Z, |y x - prob R x| :=
            Finset.sum_congr rfl fun x _ ↦ by rw [prob_pmfOfReal]
      _ ≤ ∑ _x : S × Y × Z, ‖y - prob R‖ :=
            Finset.sum_le_sum fun x _ ↦ norm_le_pi_norm (y - prob R) x
      _ = n * ‖y - prob R‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ n * (C * ‖L (prob P') - L (prob R)‖) :=
            mul_le_mul_of_nonneg_left hynorm (Nat.cast_nonneg _)
      _ ≤ n * (C * pmfL1Dist P' P) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLdiff hC0) (Nat.cast_nonneg _)
      _ = n * C * pmfL1Dist P' P := by ring
  exact ⟨R', hR'mem, hdist⟩

/-- Maximum-entropy distribution `P_Δ` on `delta2Set P` is continuous on `PMF (S × Y × Z)`. -/
@[fun_prop]
theorem continuous_pDelta {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z] :
    Continuous (pDelta (S := S) (Y := Y) (Z := Z)) := by
  obtain ⟨K, _, hK⟩ := exists_mem_delta2Set_pmfL1Dist_le S Y Z
  refine continuous_iff_seqContinuous.2 fun u P hu ↦ ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hnot
  have hex : ∀ n : ℕ, ∃ m ≥ n, ε ≤ dist (pDelta (u m)) (pDelta P) := fun n ↦ by
    obtain ⟨m, hm, hdist⟩ := Filter.frequently_atTop.1 (Filter.not_eventually.1 hnot) n
    exact ⟨m, hm, not_lt.1 hdist⟩
  choose φ hφ_ge hφ_dist using hex
  let ψ : ℕ → ℕ := Nat.rec (φ 0) (fun _ prev ↦ φ (prev + 1))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (ψ n)) (hφ_ge (ψ n + 1))
  have hψ_dist : ∀ n, ε ≤ dist (pDelta (u (ψ n))) (pDelta P) := fun n ↦ by
    cases n with
    | zero => exact hφ_dist 0
    | succ k => exact hφ_dist (ψ k + 1)
  obtain ⟨Qstar, χ, hχ_mono, hQstar_lim⟩ :=
    CompactSpace.tendsto_subseq (fun n ↦ pDelta (u (ψ n)))
  have hu_sub : Tendsto (fun n ↦ u (ψ (χ n))) atTop (𝓝 P) :=
    hu.comp (hψ_mono.comp hχ_mono).tendsto_atTop
  have hQstar_mem : Qstar ∈ delta2Set P := by
    refine ⟨?_, ?_, ?_⟩
    · exact tendsto_nhds_unique (continuous_margSY.continuousAt.tendsto.comp hQstar_lim)
        (by simpa only [Function.comp_def, (pDelta_mem_delta2Set _).1] using
          continuous_margSY.continuousAt.tendsto.comp hu_sub)
    · exact tendsto_nhds_unique (continuous_margSZ.continuousAt.tendsto.comp hQstar_lim)
        (by simpa only [Function.comp_def, (pDelta_mem_delta2Set _).2.1] using
          continuous_margSZ.continuousAt.tendsto.comp hu_sub)
    · exact tendsto_nhds_unique (continuous_margYZ.continuousAt.tendsto.comp hQstar_lim)
        (by simpa only [Function.comp_def, (pDelta_mem_delta2Set _).2.2] using
          continuous_margYZ.continuousAt.tendsto.comp hu_sub)
  have hQstar_max : ∀ R ∈ delta2Set P, entropy R ≤ entropy Qstar := by
    intro R hR
    choose Rseq hRseq_mem hRseq_dist using
      fun n ↦ hK P (u (ψ (χ n))) hR
    have hRseq_lim : Tendsto Rseq atTop (𝓝 R) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (f := fun n ↦ dist (Rseq n) R)
        (g := fun n ↦ K * pmfL1Dist (u (ψ (χ n))) P) (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ?_
      · rw [dist_pmf_eq]
        exact hRseq_dist n
      · simpa [dist_pmf_eq] using tendsto_const_nhds.mul (tendsto_iff_dist_tendsto_zero.1 hu_sub)
    have hle_n : ∀ n, entropy (Rseq n) ≤ entropy (pDelta (u (ψ (χ n)))) :=
      fun n ↦ entropy_le_entropy_pDelta (hRseq_mem n)
    exact le_of_tendsto_of_tendsto' (continuous_entropy.continuousAt.tendsto.comp hRseq_lim)
      (continuous_entropy.continuousAt.tendsto.comp hQstar_lim) hle_n
  have heq : pDelta P = Qstar := pDelta_eq_of_isMax hQstar_mem hQstar_max
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((Metric.tendsto_nhds.1 (heq ▸ hQstar_lim)) ε hε)
  have hlt : dist (pDelta (u (ψ (χ N)))) (pDelta P) < ε := hN N le_rfl
  linarith [hlt, hψ_dist (χ N)]

section DepContinuity

variable {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]

/-- Unique information `UI_dep(S; Y \ Z)` is continuous on `PMF (S × Y × Z)`. -/
@[fun_prop]
theorem continuous_uIYDep : Continuous (uIYDep (S := S) (Y := Y) (Z := Z)) := by
  have hfun : uIYDep (S := S) (Y := Y) (Z := Z) =
      fun P ↦ min (cmiSYZ (condIndepTriple P)) (cmiSYZ (pDelta P)) := funext uIYDep_def
  rw [hfun]
  exact (continuous_cmiSYZ.comp continuous_condIndepTriple).min
    (continuous_cmiSYZ.comp continuous_pDelta)

/-- Unique information `UI_dep(S; Z \ Y)` is continuous on `PMF (S × Y × Z)`. -/
@[fun_prop]
theorem continuous_uIZDep : Continuous (uIZDep (S := S) (Y := Y) (Z := Z)) := by
  have hfun : uIZDep (S := S) (Y := Y) (Z := Z) =
      fun P ↦ min (cmiSZY (condIndepTriple P)) (cmiSZY (pDelta P)) := funext uIZDep_def
  rw [hfun]
  exact (continuous_cmiSZY.comp continuous_condIndepTriple).min
    (continuous_cmiSZY.comp continuous_pDelta)

/-- Shared information `SI_dep` is continuous on `PMF (S × Y × Z)`. -/
@[fun_prop]
theorem continuous_sIDep : Continuous (sIDep (S := S) (Y := Y) (Z := Z)) := by
  have hfun : sIDep (S := S) (Y := Y) (Z := Z) = fun P ↦ miSY P - uIYDep P := funext sIDep_def
  rw [hfun]
  exact continuous_miSY.sub continuous_uIYDep

/-- Complementary information `CI_dep` is continuous on `PMF (S × Y × Z)`. -/
@[fun_prop]
theorem continuous_cIDep : Continuous (cIDep (S := S) (Y := Y) (Z := Z)) := by
  have hfun : cIDep (S := S) (Y := Y) (Z := Z) = fun P ↦ cmiSYZ P - uIYDep P := funext cIDep_def
  rw [hfun]
  exact continuous_cmiSYZ.sub continuous_uIYDep

end DepContinuity

end PolyhedralAndDepContinuity

section RedFullSupportContinuity

private def simplexSet (W : Type*) [Fintype W] : Set (W → ℝ) :=
  { w : W → ℝ | (∀ z, 0 ≤ w z) ∧ ∑ z : W, w z = 1 }

private lemma isCompact_simplexSet (W : Type*) [Fintype W] : IsCompact (simplexSet W) := by
  have hclosed : IsClosed (simplexSet W) := by
    have h1 : IsClosed { w : W → ℝ | ∀ z, 0 ≤ w z } := by
      have heq : { w : W → ℝ | ∀ z, 0 ≤ w z } = ⋂ z : W, { w : W → ℝ | (0 : ℝ) ≤ w z } := by
        ext w; simp
      rw [heq]
      exact isClosed_iInter fun z : W ↦ isClosed_le continuous_const (continuous_apply z)
    have h2 : IsClosed { w : W → ℝ | ∑ z : W, w z = 1 } :=
      isClosed_eq (continuous_iff_continuousAt.2 fun _ ↦
        tendsto_sum_univ fun z ↦ (continuous_apply z).continuousAt) continuous_const
    exact h1.inter h2
  exact IsCompact.of_isClosed_subset (s := Set.pi Set.univ fun _ : W ↦ Set.Icc (0 : ℝ) 1)
    (isCompact_univ_pi fun _ ↦ isCompact_Icc) hclosed fun w ⟨hw0, hw1⟩ z _ ↦
    ⟨hw0 z, hw1 ▸ Finset.single_le_sum (fun z' _ ↦ hw0 z') (Finset.mem_univ z)⟩

private def convMixtureProb {S Y Z : Type*} [Fintype Z] (P : PMF (S × Y × Z)) (w : Z → ℝ)
    (s : S) : ℝ :=
  ∑ z : Z, w z * (prob (margSZ P) (s, z) / prob (margZ P) z)

private lemma convMixtureProb_pos {S Y Z : Type*} [Finite S] [Finite Y] [Fintype Z]
    {P : PMF (S × Y × Z)} (hP : IsFullSupport P)
    {w : Z → ℝ} (hw : w ∈ simplexSet Z) (s : S) :
    0 < convMixtureProb P w s := by
  have hex : ∃ z₀ : Z, 0 < w z₀ := by
    by_contra hnp
    push Not at hnp
    have hw0 : ∀ z : Z, w z = 0 := fun z ↦ le_antisymm (hnp z) (hw.1 z)
    have hsum0 : ∑ z : Z, w z = 0 := Finset.sum_eq_zero fun z _ ↦ hw0 z
    linarith [hw.2]
  obtain ⟨z₀, hz₀⟩ := hex
  have hterm0 : 0 < w z₀ * (prob (margSZ P) (s, z₀) / prob (margZ P) z₀) :=
    mul_pos hz₀ (div_pos (hP.margSZ (s, z₀)) (hP.margZ z₀))
  refine lt_of_lt_of_le hterm0 (Finset.single_le_sum
    (f := fun z : Z ↦ w z * (prob (margSZ P) (s, z) / prob (margZ P) z))
    (fun z _ ↦ ?_) (Finset.mem_univ z₀))
  exact mul_nonneg (hw.1 z) (div_nonneg (prob_nonneg _ _) (prob_nonneg _ _))

private lemma projDivSYZ_eq_sInf_simplex {S Y Z : Type*} [Fintype S] [Finite Y] [Fintype Z]
    {P : PMF (S × Y × Z)} (hP : IsFullSupport P) (y : Y) :
    projDivSYZ P y (hP.margY y) =
      sInf ((fun w : Z → ℝ ↦ ∑ s : S,
        (prob (margSY P) (s, y) / prob (margY P) y) *
          Real.log ((prob (margSY P) (s, y) / prob (margY P) y) /
            convMixtureProb P w s)) '' simplexSet Z) := by
  rw [projDivSYZ_def]
  congr 1
  ext d
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, ⟨w, hw0, hw1, _, hQ⟩, _, rfl⟩
    refine ⟨w, ⟨hw0, hw1⟩, ?_⟩
    rw [klDivReal_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [prob_condSgivenY, hQ s]
    rfl
  · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
    have hq1 : ∑ s : S, convMixtureProb P w s = 1 := by
      dsimp only [convMixtureProb]
      rw [Finset.sum_comm]
      calc ∑ z : Z, ∑ s : S, w z * (prob (margSZ P) (s, z) / prob (margZ P) z)
          = ∑ z : Z, w z * ((∑ s : S, prob (margSZ P) (s, z)) / prob (margZ P) z) := by
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              rw [← Finset.mul_sum, ← Finset.sum_div]
        _ = ∑ z : Z, w z := by
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              have hsum_s : ∑ s : S, prob (margSZ P) (s, z) = prob (margZ P) z := by
                rw [← prob_map_snd (margSZ P) z, margSZ_snd P]
              rw [hsum_s, div_self (hP.margZ z).ne', mul_one]
        _ = 1 := hw1
    have hcm_nn : ∀ s : S, 0 ≤ convMixtureProb P w s := fun s ↦
      Finset.sum_nonneg fun z _ ↦
        mul_nonneg (hw0 z) (div_nonneg (prob_nonneg _ _) (prob_nonneg _ _))
    let Q : PMF S := pmfOfReal (convMixtureProb P w) hcm_nn hq1
    have hQconv : Q ∈ convCondZ P :=
      ⟨w, hw0, hw1, fun z hz ↦ absurd hz (hP.margZ z).ne', prob_pmfOfReal _ _ _⟩
    have hQac : ∀ s : S, prob Q s = 0 → prob (condSgivenY P y (hP.margY y)) s = 0 := by
      intro s hQs
      dsimp only [Q] at hQs
      rw [prob_pmfOfReal] at hQs
      exact absurd hQs (convMixtureProb_pos hP ⟨hw0, hw1⟩ s).ne'
    refine ⟨Q, hQconv, hQac, ?_⟩
    rw [klDivReal_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp only [Q]
    rw [prob_condSgivenY, prob_pmfOfReal]

private lemma continuousOn_sInf_compact {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]
    {U : Set X} (_hU : IsOpen U) {S : Set K} (hS : IsCompact S) (hSne : S.Nonempty)
    {F : X × K → ℝ} (hF : ContinuousOn F (U ×ˢ S)) :
    ContinuousOn (fun x : X ↦ sInf ((fun k : K ↦ F (x, k)) '' S)) U := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.1 hS
  let _ : Nonempty S := hSne.coe_sort
  have hF' : Continuous (fun p : U × S ↦ F (p.1.1, p.2.1)) :=
    hF.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
      fun ⟨x, k⟩ ↦ ⟨x.2, k.2⟩
  have hg_cont : Continuous (fun x : U ↦ sInf (Set.range fun k : S ↦ F (x.1, k.1))) := by
    refine continuous_iff_continuousAt.2 fun x₀ ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have hcont_x₀ : Continuous (fun k : S ↦ F (x₀.1, k.1)) :=
      hF'.comp (continuous_const.prodMk continuous_id)
    obtain ⟨k₀, _, hk₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont_x₀.continuousOn
    have hbdd_x₀ : BddBelow (Set.range fun k : S ↦ F (x₀.1, k.1)) :=
      ⟨F (x₀.1, k₀.1), fun _ ⟨k, hk⟩ ↦ hk ▸ hk₀ (Set.mem_univ k)⟩
    have hg_x₀ : sInf (Set.range fun k : S ↦ F (x₀.1, k.1)) = F (x₀.1, k₀.1) :=
      le_antisymm (csInf_le hbdd_x₀ ⟨k₀, rfl⟩)
        (le_csInf (Set.range_nonempty _) fun _ ⟨k, hk⟩ ↦ hk ▸ hk₀ (Set.mem_univ k))
    have hV₁ : ∀ᶠ x : U in 𝓝 x₀,
        sInf (Set.range fun k : S ↦ F (x.1, k.1)) <
          sInf (Set.range fun k : S ↦ F (x₀.1, k.1)) + ε := by
      have hcont_k₀ : ContinuousAt (fun x : U ↦ F (x.1, k₀.1)) x₀ :=
        (hF'.comp (continuous_id.prodMk continuous_const)).continuousAt
      have hlt : F (x₀.1, k₀.1) < sInf (Set.range fun k : S ↦ F (x₀.1, k.1)) + ε := by
        linarith [hg_x₀]
      filter_upwards [hcont_k₀.eventually (eventually_lt_nhds hlt)] with x hx
      have hcont_x : Continuous (fun k : S ↦ F (x.1, k.1)) :=
        hF'.comp (continuous_const.prodMk continuous_id)
      obtain ⟨kx, _, hkx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont_x.continuousOn
      have hbdd_x : BddBelow (Set.range fun k : S ↦ F (x.1, k.1)) :=
        ⟨F (x.1, kx.1), fun _ ⟨k, hk⟩ ↦ hk ▸ hkx (Set.mem_univ k)⟩
      exact (csInf_le hbdd_x ⟨k₀, rfl⟩).trans_lt hx
    have hV₂ : ∀ᶠ x : U in 𝓝 x₀,
        sInf (Set.range fun k : S ↦ F (x₀.1, k.1)) - ε <
          sInf (Set.range fun k : S ↦ F (x.1, k.1)) := by
      let O : Set (U × S) := { p : U × S |
        sInf (Set.range fun k : S ↦ F (x₀.1, k.1)) - ε < F (p.1.1, p.2.1) }
      have hO_open : IsOpen O := isOpen_lt continuous_const hF'
      have hcov : ∀ k : S, ∃ V : Set U, ∃ W : Set S,
          IsOpen V ∧ x₀ ∈ V ∧ IsOpen W ∧ k ∈ W ∧ V ×ˢ W ⊆ O := fun k ↦ by
        have hk_mem : (x₀, k) ∈ O := by
          change sInf (Set.range fun k' : S ↦ F (x₀.1, k'.1)) - ε < F (x₀.1, k.1)
          have hle : sInf (Set.range fun k' : S ↦ F (x₀.1, k'.1)) ≤ F (x₀.1, k.1) :=
            csInf_le hbdd_x₀ ⟨k, rfl⟩
          linarith
        obtain ⟨V, W, hVo, hWo, hx₀V, hkW, hsub⟩ :=
          isOpen_prod_iff.1 hO_open x₀ k hk_mem
        exact ⟨V, W, hVo, hx₀V, hWo, hkW, hsub⟩
      choose V W hVo hx₀V hWo hkW hsub using hcov
      obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hWo
        fun k _ ↦ Set.mem_iUnion.2 ⟨k, hkW k⟩
      let V₂ : Set U := ⋂ k ∈ t, V k
      have hV₂_open : IsOpen V₂ := isOpen_biInter_finset fun k _ ↦ hVo k
      have hx₀V₂ : x₀ ∈ V₂ := Set.mem_iInter₂.2 fun k _ ↦ hx₀V k
      filter_upwards [hV₂_open.mem_nhds hx₀V₂] with x hx
      have hcont_x : Continuous (fun k : S ↦ F (x.1, k.1)) :=
        hF'.comp (continuous_const.prodMk continuous_id)
      obtain ⟨kx, _, hkx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont_x.continuousOn
      have hg_x : sInf (Set.range fun k : S ↦ F (x.1, k.1)) = F (x.1, kx.1) := by
        have hbdd_x : BddBelow (Set.range fun k : S ↦ F (x.1, k.1)) :=
          ⟨F (x.1, kx.1), fun _ ⟨k, hk⟩ ↦ hk ▸ hkx (Set.mem_univ k)⟩
        exact le_antisymm (csInf_le hbdd_x ⟨kx, rfl⟩)
          (le_csInf (Set.range_nonempty _) fun _ ⟨k, hk⟩ ↦ hk ▸ hkx (Set.mem_univ k))
      obtain ⟨k, hkt, hkxW⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ kx))
      have hmemO : (x, kx) ∈ O := hsub k ⟨Set.mem_iInter₂.1 hx k hkt, hkxW⟩
      rw [hg_x]
      exact hmemO
    filter_upwards [hV₁, hV₂] with x h1 h2
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith, by linarith⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine hg_cont.congr fun x ↦ ?_
  dsimp only [Set.domRestrict]
  congr 1
  ext r
  simp

private lemma continuousOn_iSYZ_isFullSupport {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] :
    ContinuousOn (iSYZ (S := A) (Y := B) (Z := C))
      { P : PMF (A × B × C) | IsFullSupport P } := by
  classical
  let U : Set (PMF (A × B × C)) := { P | IsFullSupport P }
  have hU_open : IsOpen U := isOpen_isFullSupport
  by_cases hCne : Nonempty C
  · obtain ⟨z₀⟩ := hCne
    have hSne : (simplexSet C).Nonempty := by
      refine ⟨fun z ↦ if z = z₀ then 1 else 0, fun z ↦ ?_, by simp⟩
      dsimp only
      split_ifs <;> norm_num
    have hproj : ∀ y : B, ContinuousOn
        (fun P : PMF (A × B × C) ↦ if hy : 0 < prob (margY P) y then projDivSYZ P y hy else 0) U :=
      fun y ↦ by
        let F : PMF (A × B × C) × (C → ℝ) → ℝ := fun ⟨P, w⟩ ↦
          ∑ s : A, (prob (margSY P) (s, y) / prob (margY P) y) *
            Real.log ((prob (margSY P) (s, y) / prob (margY P) y) / convMixtureProb P w s)
        have hF_cont : ContinuousOn F (U ×ˢ simplexSet C) := by
          refine fun ⟨P, w⟩ ⟨hP, hw⟩ ↦ ContinuousAt.continuousWithinAt ?_
          have hP' : IsFullSupport P := hP
          have hw' : w ∈ simplexSet C := hw
          refine tendsto_sum_univ fun s ↦ ?_
          have hy_pos : 0 < prob (margY P) y := hP'.margY y
          have hsy_pos : 0 < prob (margSY P) (s, y) := hP'.margSY (s, y)
          have hcm_pos : 0 < convMixtureProb P w s := convMixtureProb_pos hP' hw' s
          have hprobSY : ContinuousAt (fun q : PMF (A × B × C) × (C → ℝ) ↦
              prob (margSY q.1) (s, y)) (P, w) :=
            ((continuous_prob (s, y)).comp (continuous_margSY.comp continuous_fst)).continuousAt
          have hprobY : ContinuousAt (fun q : PMF (A × B × C) × (C → ℝ) ↦
              prob (margY q.1) y) (P, w) :=
            ((continuous_prob y).comp (continuous_margY.comp continuous_fst)).continuousAt
          have hdivY : ContinuousAt (fun q : PMF (A × B × C) × (C → ℝ) ↦
              prob (margSY q.1) (s, y) / prob (margY q.1) y) (P, w) :=
            hprobSY.div hprobY hy_pos.ne'
          have hcm_cont : ContinuousAt (fun q : PMF (A × B × C) × (C → ℝ) ↦
              convMixtureProb q.1 q.2 s) (P, w) := by
            dsimp only [convMixtureProb]
            refine tendsto_sum_univ fun z ↦ ?_
            have hz_pos : 0 < prob (margZ P) z := hP'.margZ z
            have hwz : ContinuousAt (fun q : PMF (A × B × C) × (C → ℝ) ↦ q.2 z) (P, w) :=
              ((continuous_apply z).comp continuous_snd).continuousAt
            have hpsz : ContinuousAt (fun q : PMF (A × B × C) × (C → ℝ) ↦
                prob (margSZ q.1) (s, z)) (P, w) :=
              ((continuous_prob (s, z)).comp (continuous_margSZ.comp continuous_fst)).continuousAt
            have hpz : ContinuousAt (fun q : PMF (A × B × C) × (C → ℝ) ↦
                prob (margZ q.1) z) (P, w) :=
              ((continuous_prob z).comp (continuous_margZ.comp continuous_fst)).continuousAt
            exact hwz.mul (hpsz.div hpz hz_pos.ne')
          exact hdivY.mul ((hdivY.div hcm_cont hcm_pos.ne').log
            (div_pos (div_pos hsy_pos hy_pos) hcm_pos).ne')
        have hsInf_cont : ContinuousOn
            (fun P : PMF (A × B × C) ↦ sInf ((fun w : C → ℝ ↦ F (P, w)) '' simplexSet C)) U :=
          continuousOn_sInf_compact hU_open (isCompact_simplexSet C) hSne hF_cont
        refine hsInf_cont.congr fun P hP ↦ ?_
        have hP' : IsFullSupport P := hP
        simp only [hP'.margY y, ↓reduceDIte]
        dsimp only [F]
        exact projDivSYZ_eq_sInf_simplex hP' y
    have hdeltaY : ContinuousOn (deltaRedY (S := A) (Y := B) (Z := C)) U := by
      have hfun : deltaRedY (S := A) (Y := B) (Z := C) = fun P : PMF (A × B × C) ↦
          ∑ y : B, prob (margY P) y *
            (if hy : 0 < prob (margY P) y then projDivSYZ P y hy else 0) := by
        ext P
        rw [deltaRedY_eq_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs <;> simp
      rw [hfun]
      refine hU_open.continuousOn_iff.2 fun P hP ↦ tendsto_sum_univ fun y ↦ ?_
      have h1 : ContinuousAt (fun Q : PMF (A × B × C) ↦ prob (margY Q) y) P :=
        ((continuous_prob y).comp continuous_margY).continuousAt
      have h2 : ContinuousAt (fun Q : PMF (A × B × C) ↦
          if hy : 0 < prob (margY Q) y then projDivSYZ Q y hy else 0) P :=
        (hproj y).continuousAt (hU_open.mem_nhds hP)
      exact h1.mul h2
    have hfun : iSYZ (S := A) (Y := B) (Z := C) = fun P ↦ miSY P - deltaRedY P := by
      ext P; rw [deltaRedY_def]; ring
    rw [hfun]
    exact continuous_miSY.continuousOn.sub hdeltaY
  · have hUempty : U = ∅ := by
      ext P
      simp only [U, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro _
      obtain ⟨⟨_, _, z₀⟩, _⟩ := P.support_nonempty
      exact hCne ⟨z₀⟩
    change ContinuousOn _ U
    rw [hUempty]
    exact continuousOn_empty _

section
variable {S Y Z : Type*} [Fintype S] [Fintype Y] [Fintype Z]

/-- Shared information `SI_red` is continuous on the open locus of full-support distributions. -/
theorem continuousOn_sIRed_isFullSupport :
    ContinuousOn (sIRed (S := S) (Y := Y) (Z := Z))
      { P : PMF (S × Y × Z) | IsFullSupport P } := by
  let U : Set (PMF (S × Y × Z)) := { P | IsFullSupport P }
  have hU_open : IsOpen U := isOpen_isFullSupport
  have hiSYZ : ContinuousOn (iSYZ (S := S) (Y := Y) (Z := Z)) U :=
    continuousOn_iSYZ_isFullSupport
  have hiSZY : ContinuousOn (iSZY (S := S) (Y := Y) (Z := Z)) U := by
    have hfun : iSZY (S := S) (Y := Y) (Z := Z) = fun P ↦ iSYZ (swapYZ P) := rfl
    rw [hfun]
    exact continuousOn_iSYZ_isFullSupport.comp continuous_swapYZ.continuousOn
      fun P (hP : IsFullSupport P) ↦ hP.swapYZ
  have hsIRed_fun : sIRed (S := S) (Y := Y) (Z := Z) = fun P ↦ min (iSYZ P) (iSZY P) :=
    funext sIRed_def
  rw [hsIRed_fun]
  exact hU_open.continuousOn_iff.2 fun P hP ↦
    (hiSYZ.continuousAt (hU_open.mem_nhds hP)).min (hiSZY.continuousAt (hU_open.mem_nhds hP))

/-- Unique information `UI_red(S; Y \ Z)` is continuous on full-support distributions. -/
theorem continuousOn_uIYRed_isFullSupport :
    ContinuousOn (uIYRed (S := S) (Y := Y) (Z := Z))
      { P : PMF (S × Y × Z) | IsFullSupport P } := by
  have hfun : uIYRed (S := S) (Y := Y) (Z := Z) = fun P ↦ miSY P - sIRed P := funext uIYRed_def
  rw [hfun]
  exact continuous_miSY.continuousOn.sub continuousOn_sIRed_isFullSupport

/-- Unique information `UI_red(S; Z \ Y)` is continuous on full-support distributions. -/
theorem continuousOn_uIZRed_isFullSupport :
    ContinuousOn (uIZRed (S := S) (Y := Y) (Z := Z))
      { P : PMF (S × Y × Z) | IsFullSupport P } := by
  have hfun : uIZRed (S := S) (Y := Y) (Z := Z) = fun P ↦ miSZ P - sIRed P := funext uIZRed_def
  rw [hfun]
  exact continuous_miSZ.continuousOn.sub continuousOn_sIRed_isFullSupport

/-- Complementary information `CI_red` is continuous on full-support distributions. -/
theorem continuousOn_cIRed_isFullSupport :
    ContinuousOn (cIRed (S := S) (Y := Y) (Z := Z))
      { P : PMF (S × Y × Z) | IsFullSupport P } := by
  have hfun : cIRed (S := S) (Y := Y) (Z := Z) =
      fun P ↦ miSYZ P - miSY P - miSZ P + sIRed P := funext cIRed_def
  rw [hfun]
  exact ((continuous_miSYZ.continuousOn.sub continuous_miSY.continuousOn).sub
    continuous_miSZ.continuousOn).add continuousOn_sIRed_isFullSupport

end

end RedFullSupportContinuity

end Papers.arxiv_2204_10982
