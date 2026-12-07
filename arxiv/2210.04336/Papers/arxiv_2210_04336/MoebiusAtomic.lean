module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Hassanlou, Ebrahim Abbasi, Mehdi
   Kanani Arpatapeh, Sepideh Nasresfahani, "Product-type operators between minimal M\"{o}bius
   invariant spaces and Zygmund type spaces", arXiv:2210.04336,
   https://arxiv.org/abs/2210.04336v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04336.MoebiusAtomicApprox

import Mathlib.Data.Nat.Pairing

/-!
# Atomic Möbius Norm Equivalence and Banach Space $B_1$ (`main.tex:109-117`)

Completes the atomic Möbius decomposition of `MinimalMoebiusSpace`, proves the two-sided norm
equivalence Eq. (2) between `‖f‖` and `MinimalMoebiusSpace.moebiusAtomicNorm f`, characterizes
`HasMoebiusAtomicRep f ↔ f'' ∈ L^1(𝔻, dA)`, constructs `AtomicMoebiusSpace` equipped directly with
the atomic Möbius infimum norm, establishes `AtomicMoebiusSpace.toMinimalMoebiusSpace`, and proves
equivalence of boundedness, essential norm (up to equivalence constants), and compactness of
$T^m_{u,v,\varphi}$ under both norms.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_04336

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace MinimalMoebiusSpace

/-! ### Step 3d (continued): Single-Step Finite Atomic Approximation in $B_1$ -/

theorem exists_approx_minimalMoebiusSpace (f : MinimalMoebiusSpace) :
    ∃ (g : MinimalMoebiusSpace) (l : List (ℂ × ℂ)),
      FinAtomicList g l ∧ finAtomicCost l ≤ 25 * ‖f‖ ∧ ‖f - g‖ ≤ (1 / 2 : ℝ) * ‖f‖ := by
  by_cases hf0 : ‖f‖ = 0
  · refine ⟨0, [], finAtomicList_nil, by rw [finAtomicCost_nil, hf0, mul_zero], ?_⟩
    have hf_zero : f = 0 := norm_eq_zero.mp hf0
    simp [hf_zero]
  · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
    have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    let F : ℂ → MinimalMoebiusSpace := fun z ↦ f.deriv2Bergman z • bergmanKernelB1Ext z
    have hF_int : Integrable F diskAreaMeasure :=
      integrable_deriv2Bergman_smul_bergmanKernelB1Ext f
    let rSeq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hr_mem : ∀ n : ℕ, rSeq n ∈ Ico (0 : ℝ) 1 := fun n ↦ by
      refine ⟨?_, ?_⟩
      · dsimp only [rSeq]
        have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      · dsimp only [rSeq]
        have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
    let Fn : ℕ → ℂ → MinimalMoebiusSpace := fun n ↦ (closedBall (0 : ℂ) (rSeq n)).indicator F
    have hFn_meas : ∀ n : ℕ, AEStronglyMeasurable (Fn n) diskAreaMeasure := fun n ↦
      hF_int.aestronglyMeasurable.indicator measurableSet_closedBall
    have hFn_bound : ∀ n : ℕ, ∀ᵐ z ∂diskAreaMeasure, ‖Fn n z‖ ≤ ‖F z‖ := fun n ↦
      Eventually.of_forall fun z ↦ by
        by_cases hz : z ∈ closedBall (0 : ℂ) (rSeq n)
        · simp [Fn, hz]
        · simp [Fn, hz]
    have hFn_lim : ∀ᵐ z ∂diskAreaMeasure, Tendsto (fun n ↦ Fn n z) atTop (𝓝 (F z)) := by
      filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
      have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hz_lt)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hz_mem : z ∈ closedBall (0 : ℂ) (rSeq n) := by
        rw [mem_closedBall_zero_iff]
        have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : N + 1 ≤ n + 2))
        dsimp only [rSeq]
        linarith
      simp [Fn, hz_mem]
    have htend := MeasureTheory.tendsto_integral_of_dominated_convergence (fun z ↦ ‖F z‖)
      hFn_meas hF_int.norm hFn_bound hFn_lim
    obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp htend (‖f‖ / 8) (by positivity)
    let R : ℝ := rSeq n₀
    have hR1 : R < 1 := (hr_mem n₀).2
    have htail_le :
        ‖(∫ z : ℂ, F z ∂diskAreaMeasure) - ∫ z in closedBall (0 : ℂ) R, F z ∂diskAreaMeasure‖ ≤
          ‖f‖ / 8 := by
      have heq_ind : (∫ z in closedBall (0 : ℂ) R, F z ∂diskAreaMeasure) =
          ∫ z : ℂ, Fn n₀ z ∂diskAreaMeasure :=
        (MeasureTheory.integral_indicator measurableSet_closedBall).symm
      rw [heq_ind, norm_sub_rev, ← dist_eq_norm]
      exact (hn₀ n₀ le_rfl).le
    let K : Set ℂ := closedBall (0 : ℂ) R
    have hK_cpt : IsCompact K := isCompact_closedBall 0 R
    have hK_sub : K ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hR1
    have hF_contK : ContinuousOn F K :=
      (f.deriv2Bergman.continuousOn.smul continuousOn_bergmanKernelB1_ext).mono hK_sub
    have hd2_contK : ContinuousOn (f.deriv2Bergman : ℂ → ℂ) K :=
      f.deriv2Bergman.continuousOn.mono hK_sub
    have hucF := hK_cpt.uniformContinuousOn_of_continuous hF_contK
    have hucd2 := hK_cpt.uniformContinuousOn_of_continuous hd2_contK
    obtain ⟨δ₁, hδ₁_pos, hδ₁_unif⟩ := Metric.uniformContinuousOn_iff.mp hucF (‖f‖ / 8)
      (by positivity)
    obtain ⟨δ₂, hδ₂_pos, hδ₂_unif⟩ := Metric.uniformContinuousOn_iff.mp hucd2 (‖f‖ / 8)
      (by positivity)
    let δ : ℝ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
    obtain ⟨S_set, hS_sub, hS_fin, hS_cov⟩ := hK_cpt.elim_finite_subcover_image
      (fun _ _ ↦ isOpen_ball)
      (fun z hz ↦ mem_iUnion₂.mpr ⟨z, hz, mem_ball_self hδ_pos⟩)
    let S_fin : Finset ℂ := hS_fin.toFinset
    let N : ℕ := S_fin.card
    let pt : Fin N → ℂ := fun i ↦ (S_fin.equivFin.symm i : ℂ)
    have hpt_K : ∀ i : Fin N, pt i ∈ K := fun i ↦
      hS_sub (hS_fin.mem_toFinset.mp (S_fin.equivFin.symm i).2)
    have hpt_ball : ∀ i : Fin N, pt i ∈ ball (0 : ℂ) 1 := fun i ↦ hK_sub (hpt_K i)
    have hK_cov_N : K ⊆ ⋃ i : Fin N, ball (pt i) δ := fun z hz ↦ by
      have hz' := hS_cov hz
      rw [mem_iUnion₂] at hz'
      rcases hz' with ⟨w, hwS, hzw⟩
      let i : Fin N := S_fin.equivFin ⟨w, hS_fin.mem_toFinset.mpr hwS⟩
      have hwi : pt i = w := by simp [pt, i]
      exact mem_iUnion.mpr ⟨i, by simpa [hwi] using hzw⟩
    let B : ℕ → Set ℂ := fun i ↦ if h : i < N then K ∩ ball (pt ⟨i, h⟩) δ else ∅
    have hB_meas : ∀ i : ℕ, MeasurableSet (B i) := fun i ↦ by
      dsimp only [B]
      split_ifs
      · exact measurableSet_closedBall.inter measurableSet_ball
      · exact MeasurableSet.empty
    let E : ℕ → Set ℂ := disjointed B
    have hE_meas : ∀ i : ℕ, MeasurableSet (E i) := MeasurableSet.disjointed hB_meas
    have hE_disj : Pairwise (Function.onFun Disjoint E) := disjoint_disjointed B
    have hE_sub : ∀ i : ℕ, E i ⊆ B i := fun _ ↦ disjointed_subset _ _
    have hE_union : (⋃ i ∈ Finset.range N, E i) = K := by
      have h1 : (⋃ i : ℕ, E i) = ⋃ i : ℕ, B i := iUnion_disjointed
      have h2 : (⋃ i : ℕ, B i) = K := by
        ext z
        constructor
        · intro hz
          rw [mem_iUnion] at hz
          rcases hz with ⟨i, hi⟩
          dsimp only [B] at hi
          split_ifs at hi with hin
          · exact hi.1
          · simp at hi
        · intro hz
          have hz' := mem_iUnion.mp (hK_cov_N hz)
          rcases hz' with ⟨i, hi⟩
          refine mem_iUnion.mpr ⟨(i : ℕ), ?_⟩
          dsimp only [B]
          simp only [i.2, ↓reduceDIte]
          exact ⟨hz, hi⟩
      have h3 : (⋃ i ∈ Finset.range N, E i) = ⋃ i : ℕ, E i := by
        ext z
        constructor
        · intro hz
          rcases mem_iUnion₂.mp hz with ⟨i, _, hi⟩
          exact mem_iUnion.mpr ⟨i, hi⟩
        · intro hz
          rcases mem_iUnion.mp hz with ⟨i, hi⟩
          have hBi := hE_sub i hi
          dsimp only [B] at hBi
          by_cases hin : i < N
          · exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hin, hi⟩
          · simp only [hin, ↓reduceDIte] at hBi
            simp at hBi
      rw [h3, h1, h2]
    have hB_int : ∀ i : ℕ, IntegrableOn F (E i) diskAreaMeasure := fun _ ↦
      hF_int.integrableOn
    have hK_int_split :
        (∫ z in K, F z ∂diskAreaMeasure) =
          ∑ i ∈ Finset.range N, ∫ z in E i, F z ∂diskAreaMeasure := by
      rw [← hE_union, integral_biUnion_finset (Finset.range N) (fun i _ ↦ hE_meas i)
        (fun i _ j _ hij ↦ hE_disj hij) (fun i _ ↦ hB_int i)]
    let μ : Fin N → ℝ := fun i ↦ (diskAreaMeasure (E i)).toReal
    have hμ_nn : ∀ i : Fin N, 0 ≤ μ i := fun _ ↦ ENNReal.toReal_nonneg
    have hμ_sum : (∑ i : Fin N, μ i) ≤ 1 := by
      have hfin : ∀ s : Set ℂ, diskAreaMeasure s ≠ ⊤ := fun s ↦ by
        refine ne_top_of_le_ne_top ?_ (measure_mono (subset_univ s))
        rw [← diskArea_eq_diskAreaMeasure]
        simp
      have hunion_m : diskAreaMeasure K = ∑ i ∈ Finset.range N, diskAreaMeasure (E i) := by
        rw [← hE_union, measure_biUnion_finset (fun i _ j _ hij ↦ hE_disj hij)
          (fun i _ ↦ hE_meas i)]
      have hto : (diskAreaMeasure K).toReal =
          ∑ i ∈ Finset.range N, (diskAreaMeasure (E i)).toReal := by
        rw [hunion_m, ENNReal.toReal_sum fun i _ ↦ hfin (E i)]
      have hfin_sum : (∑ i : Fin N, μ i) = (diskAreaMeasure K).toReal := by
        rw [hto, Fin.sum_univ_eq_sum_range (f := fun i ↦ (diskAreaMeasure (E i)).toReal)]
      rw [hfin_sum]
      calc
        (diskAreaMeasure K).toReal ≤ (diskAreaMeasure univ).toReal :=
          ENNReal.toReal_mono (hfin univ) (measure_mono (subset_univ K))
        _ = 1 := by
          rw [← diskArea_eq_diskAreaMeasure]
          simp
    have hpiece_F : ∀ i : Fin N,
        ‖(∫ z in E (i : ℕ), F z ∂diskAreaMeasure) - (μ i : ℝ) • F (pt i)‖ ≤
          μ i * (‖f‖ / 8) := fun i ↦ by
      have hE_fin : diskAreaMeasure (E (i : ℕ)) ≠ ⊤ := by
        refine ne_top_of_le_ne_top ?_ (measure_mono (subset_univ _))
        rw [← diskArea_eq_diskAreaMeasure]
        simp
      have hconst : (μ i : ℝ) • F (pt i) = ∫ _ in E (i : ℕ), F (pt i) ∂diskAreaMeasure := by
        rw [setIntegral_const, MeasureTheory.measureReal_def]
      rw [hconst, ← integral_sub (hB_int i) (integrableOn_const (hs := hE_fin))]
      have hbound_on : ∀ z ∈ E (i : ℕ), ‖F z - F (pt i)‖ ≤ ‖f‖ / 8 := fun z hz ↦ by
        have hBi := hE_sub i hz
        dsimp only [B] at hBi
        simp only [i.2, ↓reduceDIte] at hBi
        have hdist : dist z (pt i) < δ₁ := (mem_ball.mp hBi.2).trans_le (min_le_left _ _)
        simpa only [dist_eq_norm] using (hδ₁_unif z hBi.1 (pt i) (hpt_K i) hdist).le
      calc
        ‖∫ z in E (i : ℕ), (F z - F (pt i)) ∂diskAreaMeasure‖
            ≤ ∫ z in E (i : ℕ), ‖F z - F (pt i)‖ ∂diskAreaMeasure :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ _ in E (i : ℕ), (‖f‖ / 8) ∂diskAreaMeasure := by
              refine setIntegral_mono_on ?_ (integrableOn_const (hs := hE_fin)) (hE_meas i)
                hbound_on
              exact ((hB_int i).sub (integrableOn_const (hs := hE_fin))).norm
        _ = (‖f‖ / 8) * μ i := by
              simp [μ, smul_eq_mul, mul_comm, MeasureTheory.measureReal_def]
        _ = μ i * (‖f‖ / 8) := by ring
    have hK_approx_F :
        ‖(∫ z in K, F z ∂diskAreaMeasure) - ∑ i : Fin N, (μ i : ℝ) • F (pt i)‖ ≤
          ‖f‖ / 8 := by
      rw [hK_int_split,
        ← Fin.sum_univ_eq_sum_range (f := fun i : ℕ ↦ ∫ z in E i, F z ∂diskAreaMeasure),
        ← Finset.sum_sub_distrib]
      calc
        ‖∑ i : Fin N, ((∫ z in E (i : ℕ), F z ∂diskAreaMeasure) - (μ i : ℝ) • F (pt i))‖
            ≤ ∑ i : Fin N,
                ‖(∫ z in E (i : ℕ), F z ∂diskAreaMeasure) - (μ i : ℝ) • F (pt i)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ i : Fin N, μ i * (‖f‖ / 8) := Finset.sum_le_sum fun i _ ↦ hpiece_F i
        _ = (∑ i : Fin N, μ i) * (‖f‖ / 8) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (‖f‖ / 8) := mul_le_mul_of_nonneg_right hμ_sum (by positivity)
        _ = ‖f‖ / 8 := one_mul _
    have hint_d2 : Integrable (fun z : ℂ ↦ ‖f.deriv2Bergman z‖) diskAreaMeasure := by
      rw [← diskArea_eq_diskAreaMeasure]
      exact f.deriv2Bergman.integrable_diskArea.norm
    have hd2_weighted_sum :
        (∑ i : Fin N, μ i * ‖f.deriv2Bergman (pt i)‖) ≤ (9 / 8 : ℝ) * ‖f‖ := by
      have hpiece_d2 : ∀ i : Fin N,
          μ i * ‖f.deriv2Bergman (pt i)‖ ≤
            (∫ z in E (i : ℕ), ‖f.deriv2Bergman z‖ ∂diskAreaMeasure) + μ i * (‖f‖ / 8) := by
        intro i
        have hE_fin : diskAreaMeasure (E (i : ℕ)) ≠ ⊤ := by
          refine ne_top_of_le_ne_top ?_ (measure_mono (subset_univ _))
          rw [← diskArea_eq_diskAreaMeasure]
          simp
        have hbound_on : ∀ z ∈ E (i : ℕ),
            ‖f.deriv2Bergman (pt i)‖ ≤ ‖f.deriv2Bergman z‖ + ‖f‖ / 8 := fun z hz ↦ by
          have hBi := hE_sub i hz
          dsimp only [B] at hBi
          simp only [i.2, ↓reduceDIte] at hBi
          have hdist : dist z (pt i) < δ₂ := (mem_ball.mp hBi.2).trans_le (min_le_right _ _)
          have hd : ‖f.deriv2Bergman z - f.deriv2Bergman (pt i)‖ ≤ ‖f‖ / 8 := by
            simpa only [dist_eq_norm] using (hδ₂_unif z hBi.1 (pt i) (hpt_K i) hdist).le
          have htri := norm_sub_norm_le (f.deriv2Bergman (pt i)) (f.deriv2Bergman z)
          rw [norm_sub_rev] at htri
          linarith
        have hi_lhs : μ i * ‖f.deriv2Bergman (pt i)‖ =
            ∫ _ in E (i : ℕ), ‖f.deriv2Bergman (pt i)‖ ∂diskAreaMeasure := by
          simp [μ, smul_eq_mul, mul_comm, MeasureTheory.measureReal_def]
        have hi_rhs :
            (∫ z in E (i : ℕ), (‖f.deriv2Bergman z‖ + ‖f‖ / 8) ∂diskAreaMeasure) =
              (∫ z in E (i : ℕ), ‖f.deriv2Bergman z‖ ∂diskAreaMeasure) + μ i * (‖f‖ / 8) := by
          rw [integral_add hint_d2.integrableOn (integrableOn_const (hs := hE_fin))]
          simp [μ, smul_eq_mul, mul_comm, MeasureTheory.measureReal_def]
        rw [hi_lhs, ← hi_rhs]
        refine setIntegral_mono_on (integrableOn_const (hs := hE_fin))
          (hint_d2.integrableOn.add (integrableOn_const (hs := hE_fin))) (hE_meas i) hbound_on
      have hK_d2_le :
          (∑ i : Fin N, ∫ z in E (i : ℕ), ‖f.deriv2Bergman z‖ ∂diskAreaMeasure) ≤
            ∫ z, ‖f.deriv2Bergman z‖ ∂diskAreaMeasure := by
        rw [Fin.sum_univ_eq_sum_range (f := fun i : ℕ ↦
          ∫ z in E i, ‖f.deriv2Bergman z‖ ∂diskAreaMeasure),
          ← integral_biUnion_finset (Finset.range N) (fun i _ ↦ hE_meas i)
            (fun i _ j _ hij ↦ hE_disj hij) (fun i _ ↦ hint_d2.integrableOn),
          hE_union]
        exact setIntegral_le_integral hint_d2 (Eventually.of_forall fun _ ↦ norm_nonneg _)
      have hint_norm_le : ∫ z, ‖f.deriv2Bergman z‖ ∂diskAreaMeasure ≤ ‖f‖ := by
        rw [norm_eq]
        linarith [norm_nonneg (f 0), norm_nonneg (deriv f 0)]
      calc
        ∑ i : Fin N, μ i * ‖f.deriv2Bergman (pt i)‖
            ≤ ∑ i : Fin N, ((∫ z in E (i : ℕ), ‖f.deriv2Bergman z‖ ∂diskAreaMeasure) +
                μ i * (‖f‖ / 8)) :=
              Finset.sum_le_sum fun i _ ↦ hpiece_d2 i
        _ = (∑ i : Fin N, ∫ z in E (i : ℕ), ‖f.deriv2Bergman z‖ ∂diskAreaMeasure) +
              (∑ i : Fin N, μ i) * (‖f‖ / 8) := by
              rw [Finset.sum_add_distrib, Finset.sum_mul]
        _ ≤ ‖f‖ + 1 * (‖f‖ / 8) :=
              add_le_add (hK_d2_le.trans hint_norm_le)
                (mul_le_mul_of_nonneg_right hμ_sum (by positivity))
        _ = (9 / 8 : ℝ) * ‖f‖ := by ring
    choose k_app l_app hk_list hk_cost hk_err using
      fun i : Fin N ↦ exists_approx_bergmanKernelB1 (hpt_ball i)
    obtain ⟨u₁, l₁, hl₁, hcost₁, hu₁_err⟩ := exists_approx_monomial_zero
    let w_coeff : Fin N → ℂ := fun i ↦ (μ i : ℂ) * f.deriv2Bergman (pt i)
    let g_ker : MinimalMoebiusSpace := ∑ i : Fin N, w_coeff i • k_app i
    let g : MinimalMoebiusSpace :=
      f 0 • u₁ - deriv f 0 • diskMoebiusAtom 0 hz0 + g_ker
    have hker_list : ∃ l_ker : List (ℂ × ℂ),
        FinAtomicList g_ker l_ker ∧ finAtomicCost l_ker ≤ (99 / 8 : ℝ) * ‖f‖ := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
          ∃ l_i, FinAtomicList (w_coeff i • k_app i) l_i ∧
            finAtomicCost l_i ≤ 11 * (μ i * ‖f.deriv2Bergman (pt i)‖) := fun i _ ↦ by
        refine ⟨_, finAtomicList_smul (w_coeff i) (hk_list i), ?_⟩
        rw [finAtomicCost_smul]
        have hw_norm : ‖w_coeff i‖ = μ i * ‖f.deriv2Bergman (pt i)‖ := by
          dsimp only [w_coeff]
          rw [norm_mul, Complex.norm_of_nonneg (hμ_nn i)]
        rw [hw_norm]
        calc
          (μ i * ‖f.deriv2Bergman (pt i)‖) * finAtomicCost (l_app i)
              ≤ (μ i * ‖f.deriv2Bergman (pt i)‖) * 11 :=
                mul_le_mul_of_nonneg_left (hk_cost i) (by positivity)
          _ = 11 * (μ i * ‖f.deriv2Bergman (pt i)‖) := by ring
      obtain ⟨l_ker, hl_ker, hc_ker⟩ := exists_finAtomicList_sum Finset.univ
        (fun i ↦ w_coeff i • k_app i)
        (fun i ↦ 11 * (μ i * ‖f.deriv2Bergman (pt i)‖)) hterm
      refine ⟨l_ker, hl_ker, hc_ker.trans ?_⟩
      rw [← Finset.mul_sum]
      calc
        11 * ∑ i : Fin N, μ i * ‖f.deriv2Bergman (pt i)‖
            ≤ 11 * ((9 / 8 : ℝ) * ‖f‖) := mul_le_mul_of_nonneg_left hd2_weighted_sum (by norm_num)
        _ = (99 / 8 : ℝ) * ‖f‖ := by ring
    obtain ⟨l_ker, hl_ker, hc_ker⟩ := hker_list
    have hl_tay1 : FinAtomicList (f 0 • u₁) (l₁.map fun p ↦ (f 0 * p.1, p.2)) :=
      finAtomicList_smul (f 0) hl₁
    have hl_tay2 : FinAtomicList (deriv f 0 • diskMoebiusAtom 0 hz0) [(deriv f 0, 0)] :=
      finAtomicList_singleton (deriv f 0) 0 hz0
    let l : List (ℂ × ℂ) :=
      (l₁.map fun p ↦ (f 0 * p.1, p.2)) ++
        ([(deriv f 0, (0 : ℂ))].map fun p ↦ (-p.1, p.2)) ++ l_ker
    have hl : FinAtomicList g l :=
      finAtomicList_append (finAtomicList_sub hl_tay1 hl_tay2) hl_ker
    have hcost_l : finAtomicCost l ≤ 25 * ‖f‖ := by
      dsimp only [l]
      rw [finAtomicCost_append, finAtomicCost_append, finAtomicCost_smul, finAtomicCost_neg_map]
      have hc0 : finAtomicCost [(deriv f 0, (0 : ℂ))] = ‖deriv f 0‖ :=
        finAtomicCost_singleton _ _
      rw [hc0]
      have h1 : ‖f 0‖ * finAtomicCost l₁ ≤ 2 * ‖f 0‖ := by
        calc
          ‖f 0‖ * finAtomicCost l₁ ≤ ‖f 0‖ * 2 :=
            mul_le_mul_of_nonneg_left hcost₁ (norm_nonneg _)
          _ = 2 * ‖f 0‖ := by ring
      have h2 : 2 * ‖f 0‖ + ‖deriv f 0‖ ≤ 2 * ‖f‖ := by
        have h1' := norm_apply_zero_le f
        have h2' := norm_deriv_zero_le f
        rw [norm_eq]
        have hint_nn : 0 ≤ ∫ z, ‖f.deriv2Bergman z‖ ∂diskAreaMeasure :=
          integral_nonneg fun _ ↦ norm_nonneg _
        linarith [norm_nonneg (f 0), norm_nonneg (deriv f 0)]
      linarith
    have hker_err :
        ‖(∑ i : Fin N, (μ i : ℝ) • F (pt i)) - g_ker‖ ≤ (9 / 128 : ℝ) * ‖f‖ := by
      have heq_sum :
          (∑ i : Fin N, (μ i : ℝ) • F (pt i)) - g_ker =
            ∑ i : Fin N, w_coeff i • (bergmanKernelB1 (pt i) (hpt_ball i) - k_app i) := by
        dsimp only [g_ker]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hFi : (μ i : ℝ) • F (pt i) = w_coeff i • bergmanKernelB1 (pt i) (hpt_ball i) := by
          dsimp only [F, w_coeff]
          rw [bergmanKernelB1Ext_apply_of_mem (hpt_ball i), ← smul_assoc, Complex.real_smul]
        rw [hFi, smul_sub]
      rw [heq_sum]
      calc
        ‖∑ i : Fin N, w_coeff i • (bergmanKernelB1 (pt i) (hpt_ball i) - k_app i)‖
            ≤ ∑ i : Fin N,
                ‖w_coeff i • (bergmanKernelB1 (pt i) (hpt_ball i) - k_app i)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ i : Fin N, (μ i * ‖f.deriv2Bergman (pt i)‖) * (1 / 16) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [norm_smul, show ‖w_coeff i‖ = μ i * ‖f.deriv2Bergman (pt i)‖ by
                dsimp only [w_coeff]; rw [norm_mul, Complex.norm_of_nonneg (hμ_nn i)]]
              exact mul_le_mul_of_nonneg_left (hk_err i) (by positivity)
        _ = (∑ i : Fin N, μ i * ‖f.deriv2Bergman (pt i)‖) * (1 / 16) :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ ((9 / 8 : ℝ) * ‖f‖) * (1 / 16) :=
              mul_le_mul_of_nonneg_right hd2_weighted_sum (by norm_num)
        _ = (9 / 128 : ℝ) * ‖f‖ := by ring
    have herr_total : ‖f - g‖ ≤ (1 / 2 : ℝ) * ‖f‖ := by
      have hdecomp :
          f - g = f 0 • (monomial 0 - u₁) +
            ((∫ z : ℂ, F z ∂diskAreaMeasure) - ∫ z in K, F z ∂diskAreaMeasure) +
            ((∫ z in K, F z ∂diskAreaMeasure) - ∑ i : Fin N, (μ i : ℝ) • F (pt i)) +
            ((∑ i : Fin N, (μ i : ℝ) • F (pt i)) - g_ker) := by
        have hboch := sub_taylor_one_eq_bochner_integral f
        change f - f 0 • monomial 0 + deriv f 0 • diskMoebiusAtom 0 hz0 =
          ∫ z : ℂ, F z ∂diskAreaMeasure at hboch
        dsimp only [g]
        calc
          f - (f 0 • u₁ - deriv f 0 • diskMoebiusAtom 0 hz0 + g_ker)
              = f 0 • (monomial 0 - u₁) +
                  ((f - f 0 • monomial 0 + deriv f 0 • diskMoebiusAtom 0 hz0) - g_ker) := by
                  rw [smul_sub]; module
          _ = f 0 • (monomial 0 - u₁) + ((∫ z : ℂ, F z ∂diskAreaMeasure) - g_ker) := by
                  rw [hboch]
          _ = _ := by module
      have htay_err : ‖f 0 • (monomial 0 - u₁)‖ ≤ ‖f‖ / 50 := by
        rw [norm_smul]
        calc
          ‖f 0‖ * ‖monomial 0 - u₁‖ ≤ ‖f‖ * (1 / 50) :=
            mul_le_mul (norm_apply_zero_le f) hu₁_err (norm_nonneg _) (norm_nonneg f)
          _ = ‖f‖ / 50 := by ring
      rw [hdecomp]
      calc
        ‖f 0 • (monomial 0 - u₁) +
            ((∫ z : ℂ, F z ∂diskAreaMeasure) - ∫ z in K, F z ∂diskAreaMeasure) +
            ((∫ z in K, F z ∂diskAreaMeasure) - ∑ i : Fin N, (μ i : ℝ) • F (pt i)) +
            ((∑ i : Fin N, (μ i : ℝ) • F (pt i)) - g_ker)‖
            ≤ ‖f 0 • (monomial 0 - u₁) +
                ((∫ z : ℂ, F z ∂diskAreaMeasure) - ∫ z in K, F z ∂diskAreaMeasure) +
                ((∫ z in K, F z ∂diskAreaMeasure) - ∑ i : Fin N, (μ i : ℝ) • F (pt i))‖ +
              ‖(∑ i : Fin N, (μ i : ℝ) • F (pt i)) - g_ker‖ := norm_add_le _ _
        _ ≤ ‖f 0 • (monomial 0 - u₁) +
                ((∫ z : ℂ, F z ∂diskAreaMeasure) - ∫ z in K, F z ∂diskAreaMeasure)‖ +
              ‖(∫ z in K, F z ∂diskAreaMeasure) - ∑ i : Fin N, (μ i : ℝ) • F (pt i)‖ +
              ‖(∑ i : Fin N, (μ i : ℝ) • F (pt i)) - g_ker‖ := by
              linarith [norm_add_le (f 0 • (monomial 0 - u₁) +
                ((∫ z : ℂ, F z ∂diskAreaMeasure) - ∫ z in K, F z ∂diskAreaMeasure))
                ((∫ z in K, F z ∂diskAreaMeasure) - ∑ i : Fin N, (μ i : ℝ) • F (pt i))]
        _ ≤ ‖f 0 • (monomial 0 - u₁)‖ +
              ‖(∫ z : ℂ, F z ∂diskAreaMeasure) - ∫ z in K, F z ∂diskAreaMeasure‖ +
              ‖(∫ z in K, F z ∂diskAreaMeasure) - ∑ i : Fin N, (μ i : ℝ) • F (pt i)‖ +
              ‖(∑ i : Fin N, (μ i : ℝ) • F (pt i)) - g_ker‖ := by
              linarith [norm_add_le (f 0 • (monomial 0 - u₁))
                ((∫ z : ℂ, F z ∂diskAreaMeasure) - ∫ z in K, F z ∂diskAreaMeasure)]
        _ ≤ ‖f‖ / 50 + ‖f‖ / 8 + ‖f‖ / 8 + (9 / 128 : ℝ) * ‖f‖ := by
              linarith [htay_err, htail_le, hK_approx_F, hker_err]
        _ ≤ (1 / 2 : ℝ) * ‖f‖ := by linarith
    exact ⟨g, l, hl, hcost_l, herr_total⟩

/-! ### Step 3e: Iteration to Full Atomic Decomposition of $B_1$ -/

private lemma exists_seq_approx (f : MinimalMoebiusSpace) :
    ∃ (g : ℕ → MinimalMoebiusSpace) (l : ℕ → List (ℂ × ℂ)),
      (∀ n : ℕ, FinAtomicList (g n) (l n)) ∧
      (∀ n : ℕ, finAtomicCost (l n) ≤ 25 * ((1 / 2 : ℝ) ^ n * ‖f‖)) ∧
      (∀ n : ℕ, ‖f - ∑ i ∈ Finset.range (n + 1), g i‖ ≤ (1 / 2 : ℝ) ^ (n + 1) * ‖f‖) := by
  let stepFn : MinimalMoebiusSpace →
      MinimalMoebiusSpace × List (ℂ × ℂ) × MinimalMoebiusSpace :=
    fun r ↦
      ⟨(exists_approx_minimalMoebiusSpace r).choose,
        (exists_approx_minimalMoebiusSpace r).choose_spec.choose,
        r - (exists_approx_minimalMoebiusSpace r).choose⟩
  let seq : ℕ → MinimalMoebiusSpace × List (ℂ × ℂ) × MinimalMoebiusSpace :=
    Nat.rec (stepFn f) (fun _ prev ↦ stepFn prev.2.2)
  let g : ℕ → MinimalMoebiusSpace := fun n ↦ (seq n).1
  let l : ℕ → List (ℂ × ℂ) := fun n ↦ (seq n).2.1
  have hseq0 : seq 0 = stepFn f := rfl
  have hseq_succ : ∀ n : ℕ, seq (n + 1) = stepFn (seq n).2.2 := fun _ ↦ rfl
  have hrem_eq : ∀ n : ℕ, (seq n).2.2 = f - ∑ i ∈ Finset.range (n + 1), g i := by
    intro n
    induction n with
    | zero =>
      rw [hseq0, Finset.sum_range_one]
      dsimp only [g]
      rw [hseq0]
    | succ n ih =>
      rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ← ih]
  have hinv : ∀ n : ℕ,
      FinAtomicList (g n) (l n) ∧
      finAtomicCost (l n) ≤ 25 * ((1 / 2 : ℝ) ^ n * ‖f‖) ∧
      ‖(seq n).2.2‖ ≤ (1 / 2 : ℝ) ^ (n + 1) * ‖f‖ := by
    intro n
    induction n with
    | zero =>
      have h0 := (exists_approx_minimalMoebiusSpace f).choose_spec.choose_spec
      simpa [seq, stepFn, g, l] using h0
    | succ n ih =>
      let r := (seq n).2.2
      have hstep := (exists_approx_minimalMoebiusSpace r).choose_spec.choose_spec
      refine ⟨?_, ?_, ?_⟩
      · simpa [g, l, hseq_succ, stepFn, r] using hstep.1
      · calc
          finAtomicCost (l (n + 1)) = finAtomicCost ((stepFn r).2.1) := by
            simp [l, hseq_succ, r]
          _ ≤ 25 * ‖r‖ := hstep.2.1
          _ ≤ 25 * ((1 / 2 : ℝ) ^ (n + 1) * ‖f‖) :=
            mul_le_mul_of_nonneg_left ih.2.2 (by norm_num)
      · calc
          ‖(seq (n + 1)).2.2‖ = ‖(stepFn r).2.2‖ := by simp [hseq_succ, r]
          _ ≤ (1 / 2 : ℝ) * ‖r‖ := hstep.2.2
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (n + 1) * ‖f‖) :=
            mul_le_mul_of_nonneg_left ih.2.2 (by norm_num)
          _ = (1 / 2 : ℝ) ^ (n + 1 + 1) * ‖f‖ := by ring
  refine ⟨g, l, fun n ↦ (hinv n).1, fun n ↦ (hinv n).2.1, fun n ↦ ?_⟩
  rw [← hrem_eq n]
  exact (hinv n).2.2

/-- Every element `f : MinimalMoebiusSpace` admits an atomic Möbius representation
(`main.tex:110-112`) with `moebiusAtomicNorm f ≤ 50 * ‖f‖`. -/
theorem hasMoebiusAtomicRep_and_bound (f : MinimalMoebiusSpace) :
    ∃ (c a : ℕ → ℂ),
      (∀ k : ℕ, a k ∈ ball (0 : ℂ) 1) ∧
      Summable (fun k : ℕ ↦ ‖c k‖) ∧
      (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ c k * diskMoebius (a k) z) (f z)) ∧
      ∑' k : ℕ, ‖c k‖ ≤ 50 * ‖f‖ := by
  obtain ⟨g, l, hlist, hcost, hrem⟩ := exists_seq_approx f
  let c_pair : ℕ × ℕ → ℂ := fun p ↦
    if h : p.2 < (l p.1).length then ((l p.1)[p.2]).1 else 0
  let a_pair : ℕ × ℕ → ℂ := fun p ↦
    if h : p.2 < (l p.1).length then ((l p.1)[p.2]).2 else 0
  let c : ℕ → ℂ := fun k ↦ c_pair (Nat.unpair k)
  let a : ℕ → ℂ := fun k ↦ a_pair (Nat.unpair k)
  have ha_ball : ∀ k : ℕ, a k ∈ ball (0 : ℂ) 1 := fun k ↦ by
    dsimp only [a, a_pair]
    split_ifs with h
    · exact (finAtomicList_iff.mp (hlist (Nat.unpair k).1)).1 _ (List.getElem_mem h)
    · exact mem_ball_self zero_lt_one
  have hrow_sum : ∀ n : ℕ, HasSum (fun j : ℕ ↦ ‖c_pair (n, j)‖) (finAtomicCost (l n)) := by
    intro n
    have hfin : (∑ j ∈ Finset.range (l n).length, ‖c_pair (n, j)‖) = finAtomicCost (l n) := by
      simpa only [c_pair] using sum_range_getElem_finAtomicCost (l n)
    rw [← hfin]
    refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
    rw [Finset.mem_range, not_lt] at hj
    dsimp only [c_pair]
    simp [not_lt.mpr hj]
  have hcost_sum : Summable (fun n : ℕ ↦ finAtomicCost (l n)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ finAtomicCost_nonneg _) hcost ?_
    exact ((summable_geometric_two).mul_right ‖f‖).mul_left 25
  have hcpair_sum : Summable (fun p : ℕ × ℕ ↦ ‖c_pair p‖) :=
    (summable_prod_of_nonneg (fun p : ℕ × ℕ ↦ norm_nonneg (c_pair p))).mpr
      ⟨fun n ↦ (hrow_sum n).summable, hcost_sum.congr fun n ↦ (hrow_sum n).tsum_eq.symm⟩
  have hc_sum : Summable (fun k : ℕ ↦ ‖c k‖) :=
    (Nat.pairEquiv.symm.summable_iff (f := fun p ↦ ‖c_pair p‖)).mpr hcpair_sum
  have hnorm_tsum : ∑' k : ℕ, ‖c k‖ ≤ 50 * ‖f‖ := by
    rw [show (∑' k : ℕ, ‖c k‖) = ∑' p : ℕ × ℕ, ‖c_pair p‖ from
      Equiv.tsum_eq Nat.pairEquiv.symm (fun p ↦ ‖c_pair p‖)]
    rw [hcpair_sum.tsum_prod' (fun n ↦ (hrow_sum n).summable)]
    simp_rw [(hrow_sum _).tsum_eq]
    have hgeom : HasSum (fun n : ℕ ↦ 25 * ((1 / 2 : ℝ) ^ n * ‖f‖)) (50 * ‖f‖) := by
      have hg := hasSum_geometric_two
      have h1 := (hg.mul_right ‖f‖).mul_left 25
      convert h1 using 1
      ring
    exact hcost_sum.tsum_le_tsum hcost hgeom.summable |>.trans_eq hgeom.tsum_eq
  have hsum_z : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ c k * diskMoebius (a k) z) (f z) := by
    intro z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
    have hdm_bd : ∀ b ∈ ball (0 : ℂ) 1, ‖diskMoebius b z‖ ≤ 2 / (1 - ‖z‖) := fun b hb ↦ by
      rw [diskMoebius_def, norm_div]
      have hnum : ‖b - z‖ ≤ 2 := by
        have h1 : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
        exact (norm_sub_le b z).trans (by linarith)
      have hden : 1 - ‖z‖ ≤ ‖1 - star b * z‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (star b * z)
        rw [norm_one, norm_mul, norm_star] at htri
        nlinarith [mem_ball_zero_iff.mp hb, norm_nonneg b, norm_nonneg z]
      exact div_le_div₀ (by positivity) hnum h1z_pos hden
    have hpair_norm : Summable (fun p : ℕ × ℕ ↦ ‖c_pair p * diskMoebius (a_pair p) z‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
        (hcpair_sum.mul_right (2 / (1 - ‖z‖)))
      rw [norm_mul]
      by_cases hp : p.2 < (l p.1).length
      · have hap : a_pair p ∈ ball (0 : ℂ) 1 := by
          dsimp only [a_pair]
          simp only [hp, ↓reduceDIte]
          exact (finAtomicList_iff.mp (hlist p.1)).1 _ (List.getElem_mem hp)
        exact mul_le_mul_of_nonneg_left (hdm_bd _ hap) (norm_nonneg _)
      · have hcp : c_pair p = 0 := by dsimp only [c_pair]; simp [hp]
        simp [hcp]
    have hpair_sum : Summable (fun p : ℕ × ℕ ↦ c_pair p * diskMoebius (a_pair p) z) :=
      hpair_norm.of_norm
    have hrow_val : ∀ n : ℕ,
        HasSum (fun j : ℕ ↦ c_pair (n, j) * diskMoebius (a_pair (n, j)) z) (g n z) := fun n ↦ by
      have hfin :
          (∑ j ∈ Finset.range (l n).length, c_pair (n, j) * diskMoebius (a_pair (n, j)) z) =
            g n z := by
        rw [(finAtomicList_iff.mp (hlist n)).2 z hz]
        simpa only [c_pair, a_pair] using (sum_range_getElem_finAtomicEval (l n) z)
      rw [← hfin]
      refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
      rw [Finset.mem_range, not_lt] at hj
      dsimp only [c_pair]
      simp [not_lt.mpr hj]
    have houter_tend :
        Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), g n z) atTop (𝓝 (f z)) := by
      have hlim_norm : Tendsto (fun N : ℕ ↦ ‖f - ∑ i ∈ Finset.range (N + 1), g i‖)
          atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
          (fun _ ↦ norm_nonneg _) hrem
        have ht0 : Tendsto (fun N : ℕ ↦ ((1 / 2 : ℝ) ^ (N + 1)) * ‖f‖) atTop (𝓝 (0 * ‖f‖)) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (tendsto_add_atTop_nat 1) |>.mul_const ‖f‖
        simpa using ht0
      have hlim_space : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range (N + 1), g i) atTop (𝓝 f) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        simpa [norm_sub_rev] using hlim_norm
      have hev := (evalCLM z).continuous.tendsto f |>.comp hlim_space
      rw [evalCLM_apply] at hev
      refine hev.congr fun N ↦ ?_
      simp [evalCLM_apply, map_sum]
    have houter_has : HasSum (fun n : ℕ ↦ g n z)
        (∑' p : ℕ × ℕ, c_pair p * diskMoebius (a_pair p) z) :=
      hpair_sum.hasSum.prod_fiberwise hrow_val
    have hlim_outer :
        Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), g n z) atTop
          (𝓝 (∑' p : ℕ × ℕ, c_pair p * diskMoebius (a_pair p) z)) :=
      houter_has.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have htot_eq : (∑' p : ℕ × ℕ, c_pair p * diskMoebius (a_pair p) z) = f z :=
      tendsto_nhds_unique hlim_outer houter_tend
    rw [← htot_eq]
    exact (Nat.pairEquiv.symm.hasSum_iff (f := fun p ↦ c_pair p * diskMoebius (a_pair p) z)).mpr
      hpair_sum.hasSum
  exact ⟨c, a, ha_ball, hc_sum, hsum_z, hnorm_tsum⟩

/-! ## Section 4: Equivalence Theorem, Eq. (2), and Banach Space $B_1$ -/

/-- Every element `f : MinimalMoebiusSpace` admits an atomic Möbius representation
(`main.tex:110-112`). -/
theorem hasMoebiusAtomicRep (f : MinimalMoebiusSpace) :
    HasMoebiusAtomicRep f := by
  obtain ⟨c, a, ha, hc, hsum, _⟩ := hasMoebiusAtomicRep_and_bound f
  exact hasMoebiusAtomicRep_iff.mpr ⟨c, a, ha, hc, hsum⟩

/-- Upper bound `‖f‖_{B₁,at} ≤ 50 * ‖f‖_{B₁}` (`main.tex:116`). -/
theorem moebiusAtomicNorm_le_mul_norm (f : MinimalMoebiusSpace) :
    moebiusAtomicNorm f ≤ 50 * ‖f‖ := by
  obtain ⟨c, a, ha, hc, hsum, hle⟩ := hasMoebiusAtomicRep_and_bound f
  exact (moebiusAtomicNorm_le_tsum ha hc hsum).trans hle

/-- Full space characterization (`main.tex:109-114`): a function `f : ℂ → ℂ` admits an atomic
Möbius representation `HasMoebiusAtomicRep f` if and only if it agrees on $\mathbb{D}$ with an
element of `MinimalMoebiusSpace`. -/
theorem hasMoebiusAtomicRep_iff_mem_minimalMoebiusSpace (f : ℂ → ℂ) :
    HasMoebiusAtomicRep f ↔
      ∃ g : MinimalMoebiusSpace, ∀ z ∈ ball (0 : ℂ) 1, f z = g z := by
  constructor
  · intro hrep
    rcases hasMoebiusAtomicRep_iff.mp hrep with ⟨c, a, ha, hc, hsum⟩
    obtain ⟨g, hg_eq, _⟩ := exists_minimalMoebiusSpace_of_atomicRep ha hc hsum
    exact ⟨g, fun z hz ↦ (hg_eq z hz).symm⟩
  · rintro ⟨g, hfg⟩
    obtain ⟨c, a, ha, hc, hsum⟩ := hasMoebiusAtomicRep_iff.mp (hasMoebiusAtomicRep g)
    exact hasMoebiusAtomicRep_iff.mpr ⟨c, a, ha, hc, fun z hz ↦ by simpa [hfg z hz] using hsum z hz⟩

/-- Characterization of Eq. (2) (`main.tex:110-115`): a holomorphic function $f \in H(\mathbb{D})$
admits an atomic Möbius representation `HasMoebiusAtomicRep f` if and only if
$f'' \in L^1(\mathbb{D}, dA)$. -/
theorem hasMoebiusAtomicRep_iff_memLp {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    HasMoebiusAtomicRep f ↔
      MemLp (iteratedDeriv 2 f) (ENNReal.ofReal 1) diskAreaMeasure := by
  constructor
  · intro hrep
    obtain ⟨g, hfg⟩ := (hasMoebiusAtomicRep_iff_mem_minimalMoebiusSpace f).mp hrep
    have hae : iteratedDeriv 2 f =ᵐ[diskAreaMeasure] g.deriv2Bergman := by
      filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
      have hev : f =ᶠ[𝓝 z] (g : ℂ → ℂ) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        exact hfg w hw
      rw [hev.iteratedDeriv_eq 2, g.iteratedDeriv_two_eq_deriv2Bergman hz]
    have hg_mem : MemLp (g.deriv2Bergman : ℂ → ℂ) (ENNReal.ofReal 1) diskAreaMeasure := by
      simpa [ENNReal.ofReal_one, ← diskArea_eq_diskAreaMeasure] using g.deriv2Bergman.memLp
    exact hg_mem.ae_eq hae.symm
  · intro hm
    let g : MinimalMoebiusSpace := mkOfDifferentiableOn f hf hm
    exact (hasMoebiusAtomicRep_iff_mem_minimalMoebiusSpace f).mpr
      ⟨g, fun z hz ↦ (mkOfDifferentiableOn_apply_of_mem f hf hm hz).symm⟩

/-- Two-sided norm equivalence Eq. (2) (`main.tex:116`):
`(1 / 50) * ‖f‖_{B₁,at} ≤ ‖f‖_{B₁} ≤ 6 * ‖f‖_{B₁,at}` for all `f : MinimalMoebiusSpace`. -/
theorem norm_equiv_moebiusAtomicNorm (f : MinimalMoebiusSpace) :
    (1 / 50 : ℝ) * moebiusAtomicNorm f ≤ ‖f‖ ∧ ‖f‖ ≤ 6 * moebiusAtomicNorm f :=
  ⟨by linarith [moebiusAtomicNorm_le_mul_norm f],
    norm_le_six_mul_moebiusAtomicNorm f (hasMoebiusAtomicRep f)⟩

/-- Equivalent two-sided bounds in terms of `‖f‖_{B₁}`:
`(1 / 6) * ‖f‖_{B₁} ≤ ‖f‖_{B₁,at} ≤ 50 * ‖f‖_{B₁}` (`main.tex:116`). -/
theorem moebiusAtomicNorm_equiv_norm (f : MinimalMoebiusSpace) :
    (1 / 6 : ℝ) * ‖f‖ ≤ moebiusAtomicNorm f ∧ moebiusAtomicNorm f ≤ 50 * ‖f‖ :=
  ⟨by linarith [(norm_equiv_moebiusAtomicNorm f).2],
    moebiusAtomicNorm_le_mul_norm f⟩

theorem moebiusAtomicNorm_eq_zero_iff (f : MinimalMoebiusSpace) :
    moebiusAtomicNorm f = 0 ↔ f = 0 := by
  have h := norm_equiv_moebiusAtomicNorm f
  constructor
  · intro h0
    rw [h0, mul_zero, mul_zero] at h
    exact norm_eq_zero.mp (le_antisymm h.2 (norm_nonneg f))
  · rintro rfl
    rw [norm_zero] at h
    exact le_antisymm (by linarith [h.1]) (moebiusAtomicNorm_nonneg _)

theorem moebiusAtomicNorm_add_le (f g : MinimalMoebiusSpace) :
    moebiusAtomicNorm (f + g) ≤ moebiusAtomicNorm f + moebiusAtomicNorm g := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hf_lt : moebiusAtomicNorm f < moebiusAtomicNorm f + ε / 2 := by linarith
  have hg_lt : moebiusAtomicNorm g < moebiusAtomicNorm g + ε / 2 := by linarith
  have hne_f : ({ S : ℝ | ∃ (c a : ℕ → ℂ), (∀ k : ℕ, a k ∈ ball (0 : ℂ) 1) ∧
      Summable (fun k : ℕ ↦ ‖c k‖) ∧
      (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ c k * diskMoebius (a k) z) (f z)) ∧
      S = ∑' k : ℕ, ‖c k‖ }).Nonempty := by
    obtain ⟨c, a, ha, hc, hsum⟩ := hasMoebiusAtomicRep_iff.mp (hasMoebiusAtomicRep f)
    exact ⟨_, c, a, ha, hc, hsum, rfl⟩
  have hne_g : ({ S : ℝ | ∃ (c a : ℕ → ℂ), (∀ k : ℕ, a k ∈ ball (0 : ℂ) 1) ∧
      Summable (fun k : ℕ ↦ ‖c k‖) ∧
      (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ c k * diskMoebius (a k) z) (g z)) ∧
      S = ∑' k : ℕ, ‖c k‖ }).Nonempty := by
    obtain ⟨c, a, ha, hc, hsum⟩ := hasMoebiusAtomicRep_iff.mp (hasMoebiusAtomicRep g)
    exact ⟨_, c, a, ha, hc, hsum, rfl⟩
  rw [moebiusAtomicNorm_def f] at hf_lt
  rw [moebiusAtomicNorm_def g] at hg_lt
  obtain ⟨Sf, ⟨cf, af, haf, hcf, hsum_f, rfl⟩, hSf⟩ := exists_lt_of_csInf_lt hne_f hf_lt
  obtain ⟨Sg, ⟨cg, ag, hag, hcg, hsum_g, rfl⟩, hSg⟩ := exists_lt_of_csInf_lt hne_g hg_lt
  rw [← moebiusAtomicNorm_def f] at hSf
  rw [← moebiusAtomicNorm_def g] at hSg
  let c : ℕ → ℂ := fun k ↦ if k % 2 = 0 then cf (k / 2) else cg (k / 2)
  let a : ℕ → ℂ := fun k ↦ if k % 2 = 0 then af (k / 2) else ag (k / 2)
  have ha : ∀ k : ℕ, a k ∈ ball (0 : ℂ) 1 := fun k ↦ by
    dsimp only [a]; split_ifs
    · exact haf _
    · exact hag _
  have hsplit_has : ∀ {E : Type} [NormedAddCommGroup E] {u v : ℕ → E} {su sv : E},
      HasSum u su → HasSum v sv →
      HasSum (fun k : ℕ ↦ if k % 2 = 0 then u (k / 2) else v (k / 2)) (su + sv) := by
    intro E _ u v su sv hu hv
    have hinj0 : Function.Injective (fun n : ℕ ↦ 2 * n) := by
      intro a b h; dsimp only at h; omega
    have hinj1 : Function.Injective (fun n : ℕ ↦ 2 * n + 1) := by
      intro a b h; dsimp only at h; omega
    have hu0 : HasSum (fun k : ℕ ↦ if k % 2 = 0 then u (k / 2) else 0) su := by
      rw [← hinj0.hasSum_iff (f := fun k : ℕ ↦ if k % 2 = 0 then u (k / 2) else 0)]
      · refine hu.congr_fun fun n ↦ ?_
        simp [Nat.mul_mod_right, Nat.mul_div_right _ two_pos]
      · intro k hk
        by_cases hk2 : k % 2 = 0
        · exfalso; apply hk; refine ⟨k / 2, ?_⟩; dsimp only; omega
        · simp [hk2]
    have hv1 : HasSum (fun k : ℕ ↦ if k % 2 = 1 then v (k / 2) else 0) sv := by
      rw [← hinj1.hasSum_iff (f := fun k : ℕ ↦ if k % 2 = 1 then v (k / 2) else 0)]
      · refine hv.congr_fun fun n ↦ ?_
        have hm1 : (2 * n + 1) % 2 = 1 := by omega
        have hd1 : (2 * n + 1) / 2 = n := by omega
        simp [hm1, hd1]
      · intro k hk
        by_cases hk2 : k % 2 = 1
        · exfalso; apply hk; refine ⟨k / 2, ?_⟩; dsimp only; omega
        · simp [hk2]
    refine (hu0.add hv1).congr_fun fun k ↦ ?_
    by_cases hk2 : k % 2 = 0
    · simp [hk2]
    · have hk1 : k % 2 = 1 := by omega
      simp [hk1]
  have hc_has : HasSum (fun k : ℕ ↦ ‖c k‖) ((∑' k, ‖cf k‖) + (∑' k, ‖cg k‖)) := by
    have h := hsplit_has hcf.hasSum hcg.hasSum
    refine h.congr_fun fun k ↦ ?_
    dsimp only [c]
    split_ifs <;> rfl
  have hsum_fg : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ c k * diskMoebius (a k) z) ((f + g : MinimalMoebiusSpace) z) := by
    intro z hz
    rw [add_apply]
    have h := hsplit_has (hsum_f z hz) (hsum_g z hz)
    refine h.congr_fun fun k ↦ ?_
    dsimp only [c, a]
    split_ifs <;> rfl
  have hle := moebiusAtomicNorm_le_tsum ha hc_has.summable hsum_fg
  rw [hc_has.tsum_eq] at hle
  change moebiusAtomicNorm ((f : ℂ → ℂ) + (g : ℂ → ℂ)) ≤ _ at hle
  linarith

theorem moebiusAtomicNorm_smul (c : ℂ) (f : MinimalMoebiusSpace) :
    moebiusAtomicNorm (c • f) = ‖c‖ * moebiusAtomicNorm f := by
  have hzero : moebiusAtomicNorm (0 : ℂ → ℂ) = 0 :=
    (moebiusAtomicNorm_eq_zero_iff 0).mpr rfl
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, norm_zero, zero_mul, hzero]
  · have h_le : ∀ (α : ℂ) (g : MinimalMoebiusSpace),
        moebiusAtomicNorm (α • g) ≤ ‖α‖ * moebiusAtomicNorm g := by
      intro α g
      by_cases hα : α = 0
      · subst hα
        rw [zero_smul, norm_zero, zero_mul, hzero]
      have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hne : ({ S : ℝ | ∃ (ck ak : ℕ → ℂ), (∀ k : ℕ, ak k ∈ ball (0 : ℂ) 1) ∧
          Summable (fun k : ℕ ↦ ‖ck k‖) ∧
          (∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ ck k * diskMoebius (ak k) z) (g z)) ∧
          S = ∑' k : ℕ, ‖ck k‖ }).Nonempty := by
        obtain ⟨ck, ak, ha, hck, hsum⟩ := hasMoebiusAtomicRep_iff.mp (hasMoebiusAtomicRep g)
        exact ⟨_, ck, ak, ha, hck, hsum, rfl⟩
      have hlt : moebiusAtomicNorm g < moebiusAtomicNorm g + ε / ‖α‖ :=
        lt_add_of_pos_right _ (div_pos hε hα_pos)
      rw [moebiusAtomicNorm_def g] at hlt
      obtain ⟨Sg, ⟨ck, ak, ha, hck, hsum, rfl⟩, hSg⟩ := exists_lt_of_csInf_lt hne hlt
      rw [← moebiusAtomicNorm_def g] at hSg
      have hck' : Summable (fun k : ℕ ↦ ‖α * ck k‖) := by
        simpa [norm_mul] using hck.mul_left ‖α‖
      have hsum' : ∀ z ∈ ball (0 : ℂ) 1,
          HasSum (fun k : ℕ ↦ (α * ck k) * diskMoebius (ak k) z)
            ((α • g : MinimalMoebiusSpace) z) :=
        fun z hz ↦ by
          rw [smul_apply]
          exact ((hsum z hz).mul_left α).congr_fun fun k ↦ by ring
      have hle' := moebiusAtomicNorm_le_tsum ha hck' hsum'
      have htsum : (∑' k : ℕ, ‖α * ck k‖) = ‖α‖ * ∑' k : ℕ, ‖ck k‖ := by
        simp_rw [norm_mul, tsum_mul_left]
      rw [htsum] at hle'
      change moebiusAtomicNorm (α • (g : ℂ → ℂ)) ≤ _ at hle'
      have hmul : ‖α‖ * ∑' k : ℕ, ‖ck k‖ < ‖α‖ * (moebiusAtomicNorm g + ε / ‖α‖) :=
        mul_lt_mul_of_pos_left hSg hα_pos
      have heq : ‖α‖ * (moebiusAtomicNorm g + ε / ‖α‖) = ‖α‖ * moebiusAtomicNorm g + ε := by
        field_simp [hα_pos.ne']
      linarith
    have h1 := h_le c f
    have h2 := h_le c⁻¹ (c • f)
    have hcancel : c⁻¹ • ((c • f : MinimalMoebiusSpace) : ℂ → ℂ) = f := by
      funext z
      change c⁻¹ * (c * f z) = f z
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [hcancel, norm_inv] at h2
    have hmul := mul_le_mul_of_nonneg_left h2 (norm_nonneg c)
    rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul] at hmul
    exact le_antisymm h1 hmul

end MinimalMoebiusSpace

/-! ### The Atomic Möbius Banach Space $B_1^{\mathrm{at}}$ and Operator Transfer -/

/-- The minimal Möbius invariant space $B_1$ (`main.tex:109-117`) equipped directly with the
atomic Möbius infimum norm $\|f\|_{B_1,\mathrm{at}} = \inf \{ \sum_{k=0}^\infty |c_k| :
f(z) = \sum_{k=0}^\infty c_k \sigma_{a_k}(z),\ a_k \in \mathbb{D} \}$. -/
structure AtomicMoebiusSpace where
  /-- The underlying analytic function in `MinimalMoebiusSpace`. -/
  ofMinimal : MinimalMoebiusSpace

namespace AtomicMoebiusSpace

instance instFunLike : FunLike AtomicMoebiusSpace ℂ ℂ where
  coe f := f.ofMinimal
  coe_injective f g h := by
    cases f
    cases g
    congr 1
    exact DFunLike.coe_injective h

@[ext]
theorem ext {f g : AtomicMoebiusSpace} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  cases f
  cases g
  congr 1
  exact MinimalMoebiusSpace.ext h

instance instZero : Zero AtomicMoebiusSpace where zero := ⟨0⟩
instance instAdd : Add AtomicMoebiusSpace where add f g := ⟨f.ofMinimal + g.ofMinimal⟩
instance instNeg : Neg AtomicMoebiusSpace where neg f := ⟨-f.ofMinimal⟩
instance instSub : Sub AtomicMoebiusSpace where sub f g := ⟨f.ofMinimal - g.ofMinimal⟩
instance instSMulComplex : SMul ℂ AtomicMoebiusSpace where smul c f := ⟨c • f.ofMinimal⟩
instance instSMulReal : SMul ℝ AtomicMoebiusSpace where smul r f := (r : ℂ) • f

@[simp] theorem zero_apply (z : ℂ) : (0 : AtomicMoebiusSpace) z = 0 := rfl
@[simp] theorem add_apply (f g : AtomicMoebiusSpace) (z : ℂ) : (f + g) z = f z + g z := rfl
@[simp] theorem neg_apply (f : AtomicMoebiusSpace) (z : ℂ) : (-f) z = -f z := rfl
@[simp] theorem sub_apply (f g : AtomicMoebiusSpace) (z : ℂ) : (f - g) z = f z - g z := rfl
@[simp] theorem smul_apply (c : ℂ) (f : AtomicMoebiusSpace) (z : ℂ) :
    (c • f) z = c * f z := rfl
@[simp] theorem real_smul_apply (c : ℝ) (f : AtomicMoebiusSpace) (z : ℂ) :
    (c • f) z = (c : ℂ) * f z := rfl

@[simp] theorem ofMinimal_zero : (0 : AtomicMoebiusSpace).ofMinimal = 0 := by rfl
@[simp] theorem ofMinimal_add (f g : AtomicMoebiusSpace) :
    (f + g).ofMinimal = f.ofMinimal + g.ofMinimal := by rfl
@[simp] theorem ofMinimal_neg (f : AtomicMoebiusSpace) : (-f).ofMinimal = -f.ofMinimal := by rfl
@[simp] theorem ofMinimal_sub (f g : AtomicMoebiusSpace) :
    (f - g).ofMinimal = f.ofMinimal - g.ofMinimal := by rfl
@[simp] theorem ofMinimal_smul (c : ℂ) (f : AtomicMoebiusSpace) :
    (c • f).ofMinimal = c • f.ofMinimal := by rfl

theorem coe_ofMinimal (f : AtomicMoebiusSpace) (z : ℂ) : f z = f.ofMinimal z := by rfl

instance instAddCommGroup : AddCommGroup AtomicMoebiusSpace where
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub_eq_add_neg _ _ := by ext z _; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModuleComplex : Module ℂ AtomicMoebiusSpace where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp [mul_add]
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

instance instModuleReal : Module ℝ AtomicMoebiusSpace where
  one_smul _ := by ext z _; simp
  mul_smul _ _ _ := by ext z _; simp [mul_assoc]
  smul_zero _ := by ext z _; simp
  smul_add _ _ _ := by ext z _; simp
  add_smul _ _ _ := by ext z _; simp [add_mul]
  zero_smul _ := by ext z _; simp

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ AtomicMoebiusSpace where
  smul_assoc r c f := by ext z _; simp [mul_assoc]

instance instNorm : Norm AtomicMoebiusSpace where
  norm x := MinimalMoebiusSpace.moebiusAtomicNorm x.ofMinimal

theorem norm_eq (x : AtomicMoebiusSpace) :
    ‖x‖ = MinimalMoebiusSpace.moebiusAtomicNorm x.ofMinimal := by
  rfl

/-- `NormedSpace.Core` equipping `AtomicMoebiusSpace` with
`MinimalMoebiusSpace.moebiusAtomicNorm`. -/
lemma normedSpaceCore : NormedSpace.Core ℂ AtomicMoebiusSpace where
  norm_nonneg x := MinimalMoebiusSpace.moebiusAtomicNorm_nonneg _
  norm_eq_zero_iff x := by
    rw [norm_eq, MinimalMoebiusSpace.moebiusAtomicNorm_eq_zero_iff]
    exact ⟨fun h ↦ by cases x; cases h; rfl, fun h ↦ by subst h; rfl⟩
  norm_smul c x := MinimalMoebiusSpace.moebiusAtomicNorm_smul c x.ofMinimal
  norm_triangle x y := MinimalMoebiusSpace.moebiusAtomicNorm_add_le x.ofMinimal y.ofMinimal

instance instNormedAddCommGroup : NormedAddCommGroup AtomicMoebiusSpace :=
  NormedAddCommGroup.ofCore normedSpaceCore

instance instNormedSpaceComplex : NormedSpace ℂ AtomicMoebiusSpace :=
  NormedSpace.ofCore normedSpaceCore

instance instNormedSpaceReal : NormedSpace ℝ AtomicMoebiusSpace :=
  NormedSpace.restrictScalars ℝ ℂ AtomicMoebiusSpace

/-- Canonical topological isomorphism `AtomicMoebiusSpace ≃L[ℂ] MinimalMoebiusSpace`
(`main.tex:116`). -/
def toMinimalMoebiusSpace : AtomicMoebiusSpace ≃L[ℂ] MinimalMoebiusSpace where
  toFun x := x.ofMinimal
  invFun f := ⟨f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine AddMonoidHomClass.continuous_of_bound
      ({ toFun := fun x : AtomicMoebiusSpace ↦ x.ofMinimal
         map_zero' := rfl
         map_add' := fun _ _ ↦ rfl } : AtomicMoebiusSpace →+ MinimalMoebiusSpace) 6 fun x ↦ ?_
    exact (MinimalMoebiusSpace.norm_equiv_moebiusAtomicNorm x.ofMinimal).2
  continuous_invFun := by
    refine AddMonoidHomClass.continuous_of_bound
      ({ toFun := fun f : MinimalMoebiusSpace ↦ (⟨f⟩ : AtomicMoebiusSpace)
         map_zero' := rfl
         map_add' := fun _ _ ↦ rfl } : MinimalMoebiusSpace →+ AtomicMoebiusSpace) 50 fun f ↦ ?_
    exact MinimalMoebiusSpace.moebiusAtomicNorm_le_mul_norm f

@[simp]
theorem toMinimalMoebiusSpace_apply (x : AtomicMoebiusSpace) :
    toMinimalMoebiusSpace x = x.ofMinimal := by
  rfl

@[simp]
theorem toMinimalMoebiusSpace_symm_apply (f : MinimalMoebiusSpace) :
    toMinimalMoebiusSpace.symm f = ⟨f⟩ := by rfl

theorem norm_toMinimalMoebiusSpace_le :
    ‖(toMinimalMoebiusSpace : AtomicMoebiusSpace →L[ℂ] MinimalMoebiusSpace)‖ ≤ 6 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦
    (MinimalMoebiusSpace.norm_equiv_moebiusAtomicNorm x.ofMinimal).2

theorem norm_toMinimalMoebiusSpace_symm_le :
    ‖(toMinimalMoebiusSpace.symm : MinimalMoebiusSpace →L[ℂ] AtomicMoebiusSpace)‖ ≤ 50 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f ↦
    MinimalMoebiusSpace.moebiusAtomicNorm_le_mul_norm f

instance instCompleteSpace : CompleteSpace AtomicMoebiusSpace :=
  Metric.complete_of_cauchySeq_tendsto fun x hx ↦ by
    let fEquiv : AtomicMoebiusSpace →L[ℂ] MinimalMoebiusSpace := toMinimalMoebiusSpace
    obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete (fEquiv.uniformContinuous.comp_cauchySeq hx)
    refine ⟨toMinimalMoebiusSpace.symm f, ?_⟩
    have hcomp := (toMinimalMoebiusSpace.symm.continuous.tendsto f).comp hf
    exact hcomp.congr fun n ↦ rfl

end AtomicMoebiusSpace

/-! ### Equivalence of Boundedness, Essential Norm, and Compactness Under Both Norms -/

private lemma iteratedDeriv_eq_zero_of_notMem_ball_aux (f : ℂ → ℂ)
    (hf0 : ∀ w ∉ ball (0 : ℂ) 1, f w = 0) :
    ∀ (k : ℕ) (w : ℂ), w ∉ ball (0 : ℂ) 1 → iteratedDeriv k f w = 0 := by
  intro k
  induction k with
  | zero =>
    intro w hw
    simpa using hf0 w hw
  | succ k ih =>
    intro w hw
    rw [iteratedDeriv_succ]
    by_cases hd : DifferentiableAt ℂ (iteratedDeriv k f) w
    · have hw_ge : 1 ≤ ‖w‖ := by simpa [mem_ball_zero_iff] using hw
      have hw_ne : w ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hw_ge
        linarith
      have htend := hasDerivAt_iff_tendsto.mp hd.hasDerivAt
      have hmap : Tendsto (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) * w) (𝓝[>] (0 : ℝ)) (𝓝 w) := by
        have hc : Continuous (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) * w) :=
          (Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul continuous_const
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hlim := htend.comp hmap
      have hconst : Tendsto (fun _ : ℝ ↦ ‖deriv (iteratedDeriv k f) w‖)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        refine hlim.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
        have hmem : ((1 + t : ℝ) : ℂ) * w ∉ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, not_lt, norm_mul, Complex.norm_of_nonneg (by linarith [ht.out])]
          nlinarith [ht.out]
        have hdiff_ne : ((1 + t : ℝ) : ℂ) * w - w ≠ 0 := by
          have h1 : ((1 + t : ℝ) : ℂ) * w - w = (t : ℂ) * w := by push_cast; ring
          rw [h1]
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') hw_ne
        dsimp only [Function.comp_def]
        rw [ih _ hmem, ih w hw, sub_zero, zero_sub, norm_neg, smul_eq_mul, norm_mul,
          ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hdiff_ne), one_mul]
      exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconst)
    · exact deriv_zero_of_not_differentiableAt hd

/-- Boundedness of $T^m_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$ under the integral norm
`MinimalMoebiusSpace` is equivalent to boundedness under the atomic Möbius norm
`AtomicMoebiusSpace` (`main.tex:109-134`). -/
theorem isBoundedGenStevicSharma_atomic_iff (α : ℝ) (m : ℕ) (u v φ : ℂ → ℂ) :
    IsBoundedGenStevicSharma α m u v φ ↔
      (∀ f : AtomicMoebiusSpace,
        DifferentiableOn ℂ (genStevicSharmaFun m u v φ f) (ball (0 : ℂ) 1) ∧
          SatisfiesZygmundBound α (genStevicSharmaFun m u v φ f)) ∧
        ∃ C : ℝ, ∀ f : AtomicMoebiusSpace,
          zygmundNorm α (genStevicSharmaFun m u v φ f) ≤ C * ‖f‖ := by
  constructor
  · intro hT
    let T := genStevicSharmaCLM hT
    have hcoe : ∀ f : AtomicMoebiusSpace,
        (T f.ofMinimal : ℂ → ℂ) = genStevicSharmaFun m u v φ f := fun f ↦ by
      funext z
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · exact genStevicSharmaCLM_eq_genStevicSharmaFun hT f.ofMinimal hz
      · rw [(T f.ofMinimal).apply_of_notMem hz, genStevicSharmaFun_apply_of_notMem _ _ _ _ _ hz]
    refine ⟨fun f ↦ ⟨(hcoe f) ▸ (T f.ofMinimal).differentiableOn, ?_⟩, ‖T‖ * 6, fun f ↦ ?_⟩
    · rw [← hcoe f]
      exact (T f.ofMinimal).satisfiesZygmundBound
    · rw [← hcoe f, ← (T f.ofMinimal).norm_eq_zygmundNorm]
      calc
        ‖T f.ofMinimal‖ ≤ ‖T‖ * ‖f.ofMinimal‖ := T.le_opNorm _
        _ ≤ ‖T‖ * (6 * ‖f‖) :=
          mul_le_mul_of_nonneg_left
            (MinimalMoebiusSpace.norm_equiv_moebiusAtomicNorm f.ofMinimal).2 (norm_nonneg T)
        _ = ‖T‖ * 6 * ‖f‖ := by ring
  · rintro ⟨hmem, C, hC⟩
    have hid_zero : ∀ (f : MinimalMoebiusSpace) (w : ℂ),
        w ∉ ball (0 : ℂ) 1 → iteratedDeriv m f w = 0 := fun f ↦
      iteratedDeriv_eq_zero_of_notMem_ball_aux f (fun _ hw ↦ f.apply_of_notMem hw) m
    have hadd : ∀ (f g : MinimalMoebiusSpace) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
        genStevicSharmaFun m u v φ (f + g) z =
          genStevicSharmaFun m u v φ f z + genStevicSharmaFun m u v φ g z := by
      intro f g z hz
      simp only [genStevicSharmaFun_apply_of_mem _ _ _ _ _ hz]
      have hd : iteratedDeriv m (⇑f + ⇑g) (φ z) =
          iteratedDeriv m (⇑f) (φ z) + iteratedDeriv m (⇑g) (φ z) := by
        by_cases hφ : φ z ∈ ball (0 : ℂ) 1
        · have hf_cd : ContDiffAt ℂ m (f : ℂ → ℂ) (φ z) :=
            (f.analyticOnNhd (φ z) hφ).contDiffAt
          have hg_cd : ContDiffAt ℂ m (g : ℂ → ℂ) (φ z) :=
            (g.analyticOnNhd (φ z) hφ).contDiffAt
          exact iteratedDeriv_add hf_cd hg_cd
        · exact (hid_zero (f + g) (φ z) hφ).trans
            (by rw [hid_zero f (φ z) hφ, hid_zero g (φ z) hφ, add_zero])
      change u z * ((f + g : MinimalMoebiusSpace) (φ z)) +
          v z * iteratedDeriv m (⇑f + ⇑g) (φ z) = _
      rw [MinimalMoebiusSpace.add_apply, hd]
      ring
    have hsmul : ∀ (c : ℂ) (f : MinimalMoebiusSpace) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
        genStevicSharmaFun m u v φ (c • f) z = c * genStevicSharmaFun m u v φ f z := by
      intro c f z hz
      simp only [genStevicSharmaFun_apply_of_mem _ _ _ _ _ hz]
      have hd : iteratedDeriv m (c • (f : ℂ → ℂ)) (φ z) = c * iteratedDeriv m (⇑f) (φ z) := by
        by_cases hφ : φ z ∈ ball (0 : ℂ) 1
        · have hf_cd : ContDiffAt ℂ m (f : ℂ → ℂ) (φ z) :=
            (f.analyticOnNhd (φ z) hφ).contDiffAt
          rw [iteratedDeriv_const_smul hf_cd, smul_eq_mul]
        · exact (hid_zero (c • f) (φ z) hφ).trans (by rw [hid_zero f (φ z) hφ, mul_zero])
      change u z * ((c • f : MinimalMoebiusSpace) (φ z)) +
          v z * iteratedDeriv m (c • (f : ℂ → ℂ)) (φ z) = _
      rw [MinimalMoebiusSpace.smul_apply, hd]
      ring
    let toZyg : MinimalMoebiusSpace → ZygmundSpace α := fun f ↦
      ZygmundSpace.mkOfDifferentiableOn α (genStevicSharmaFun m u v φ f) (hmem ⟨f⟩).1
        ((satisfiesZygmundBound_iff.mp (hmem ⟨f⟩).2).choose_spec)
    have htoZyg_coe : ∀ f : MinimalMoebiusSpace,
        (toZyg f : ℂ → ℂ) = genStevicSharmaFun m u v φ f := fun f ↦ by
      funext z
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · exact ZygmundSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz
      · rw [(toZyg f).apply_of_notMem hz, genStevicSharmaFun_apply_of_notMem _ _ _ _ _ hz]
    let L : MinimalMoebiusSpace →ₗ[ℂ] ZygmundSpace α :=
      { toFun := toZyg
        map_add' := fun f g ↦ ZygmundSpace.ext fun z hz ↦ by
          rw [ZygmundSpace.add_apply, htoZyg_coe (f + g), htoZyg_coe f, htoZyg_coe g]
          exact hadd f g hz
        map_smul' := fun c f ↦ ZygmundSpace.ext fun z hz ↦ by
          rw [RingHom.id_apply, ZygmundSpace.smul_apply, htoZyg_coe (c • f), htoZyg_coe f]
          exact hsmul c f hz }
    refine isBoundedGenStevicSharma_iff.mpr ⟨L.mkContinuous (max C 0 * 50) fun f ↦ ?_,
      fun f z hz ↦ ?_⟩
    · change ‖toZyg f‖ ≤ max C 0 * 50 * ‖f‖
      rw [(toZyg f).norm_eq_zygmundNorm, htoZyg_coe f]
      have h1 : zygmundNorm α (genStevicSharmaFun m u v φ f) ≤
          max C 0 * ‖(⟨f⟩ : AtomicMoebiusSpace)‖ := by
        refine (hC ⟨f⟩).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)
      have h2 : max C 0 * ‖(⟨f⟩ : AtomicMoebiusSpace)‖ ≤ max C 0 * (50 * ‖f‖) :=
        mul_le_mul_of_nonneg_left (MinimalMoebiusSpace.moebiusAtomicNorm_le_mul_norm f)
          (le_max_right C 0)
      linarith
    · exact ZygmundSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz

/-- Continuous linear operator representation of $T^m_{u,v,\varphi}$ on `AtomicMoebiusSpace`. -/
def genStevicSharmaAtomicCLM {α : ℝ} {m : ℕ} {u v φ : ℂ → ℂ}
    (hT : IsBoundedGenStevicSharma α m u v φ) :
    AtomicMoebiusSpace →L[ℂ] ZygmundSpace α :=
  (genStevicSharmaCLM hT).comp AtomicMoebiusSpace.toMinimalMoebiusSpace.toContinuousLinearMap

@[simp]
theorem genStevicSharmaAtomicCLM_apply {α : ℝ} {m : ℕ} {u v φ : ℂ → ℂ}
    (hT : IsBoundedGenStevicSharma α m u v φ) (f : AtomicMoebiusSpace) :
    genStevicSharmaAtomicCLM hT f = genStevicSharmaCLM hT f.ofMinimal := by
  rfl

/-- Two-sided equivalence of the essential norm of $T^m_{u,v,\varphi}$ under the atomic Möbius
norm `AtomicMoebiusSpace` and the integral norm `MinimalMoebiusSpace`. -/
theorem essentialNorm_genStevicSharmaAtomicCLM_equiv {α : ℝ} {m : ℕ} {u v φ : ℂ → ℂ}
    (hT : IsBoundedGenStevicSharma α m u v φ) :
    (1 / 50 : ℝ) * (genStevicSharmaCLM hT).essentialNorm ≤
        (genStevicSharmaAtomicCLM hT).essentialNorm ∧
      (genStevicSharmaAtomicCLM hT).essentialNorm ≤
        6 * (genStevicSharmaCLM hT).essentialNorm := by
  have h_upper :
      (genStevicSharmaAtomicCLM hT).essentialNorm ≤
        6 * (genStevicSharmaCLM hT).essentialNorm := by
    have h1 := ContinuousLinearMap.essentialNorm_comp_le_right (genStevicSharmaCLM hT)
      (AtomicMoebiusSpace.toMinimalMoebiusSpace : AtomicMoebiusSpace →L[ℂ] MinimalMoebiusSpace)
    have h2 : (genStevicSharmaCLM hT).essentialNorm *
        ‖(AtomicMoebiusSpace.toMinimalMoebiusSpace :
          AtomicMoebiusSpace →L[ℂ] MinimalMoebiusSpace)‖ ≤
        (genStevicSharmaCLM hT).essentialNorm * 6 :=
      mul_le_mul_of_nonneg_left AtomicMoebiusSpace.norm_toMinimalMoebiusSpace_le
        (ContinuousLinearMap.essentialNorm_nonneg _)
    calc
      (genStevicSharmaAtomicCLM hT).essentialNorm
          ≤ _ := h1
      _ ≤ (genStevicSharmaCLM hT).essentialNorm * 6 := h2
      _ = 6 * (genStevicSharmaCLM hT).essentialNorm := by ring
  have h_lower :
      (1 / 50 : ℝ) * (genStevicSharmaCLM hT).essentialNorm ≤
        (genStevicSharmaAtomicCLM hT).essentialNorm := by
    have hcomp : genStevicSharmaCLM hT =
        (genStevicSharmaAtomicCLM hT).comp
          (AtomicMoebiusSpace.toMinimalMoebiusSpace.symm :
            MinimalMoebiusSpace →L[ℂ] AtomicMoebiusSpace) := by
      ext f z
      rfl
    have h1 := ContinuousLinearMap.essentialNorm_comp_le_right (genStevicSharmaAtomicCLM hT)
      (AtomicMoebiusSpace.toMinimalMoebiusSpace.symm :
        MinimalMoebiusSpace →L[ℂ] AtomicMoebiusSpace)
    rw [← hcomp] at h1
    have h2 : (genStevicSharmaAtomicCLM hT).essentialNorm *
        ‖(AtomicMoebiusSpace.toMinimalMoebiusSpace.symm :
          MinimalMoebiusSpace →L[ℂ] AtomicMoebiusSpace)‖ ≤
        (genStevicSharmaAtomicCLM hT).essentialNorm * 50 :=
      mul_le_mul_of_nonneg_left AtomicMoebiusSpace.norm_toMinimalMoebiusSpace_symm_le
        (ContinuousLinearMap.essentialNorm_nonneg _)
    linarith
  exact ⟨h_lower, h_upper⟩

/-- Compactness of $T^m_{u,v,\varphi}$ under the atomic Möbius norm is equivalent to compactness
under the integral norm `MinimalMoebiusSpace`. -/
theorem isCompactOperator_genStevicSharmaAtomicCLM_iff {α : ℝ} {m : ℕ} {u v φ : ℂ → ℂ}
    (hT : IsBoundedGenStevicSharma α m u v φ) :
    IsCompactOperator (genStevicSharmaAtomicCLM hT) ↔
      IsCompactOperator (genStevicSharmaCLM hT) := by
  have heq := essentialNorm_genStevicSharmaAtomicCLM_equiv hT
  rw [← ContinuousLinearMap.essentialNorm_eq_zero_iff,
    ← ContinuousLinearMap.essentialNorm_eq_zero_iff]
  constructor
  · intro h0
    rw [h0] at heq
    exact le_antisymm (by linarith [heq.1]) (ContinuousLinearMap.essentialNorm_nonneg _)
  · intro h0
    rw [h0, mul_zero, mul_zero] at heq
    exact le_antisymm heq.2 (ContinuousLinearMap.essentialNorm_nonneg _)

end Papers.arxiv_2210_04336
