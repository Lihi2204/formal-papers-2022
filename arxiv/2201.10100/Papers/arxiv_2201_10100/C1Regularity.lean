module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Du, Xin Yang Lu, Chong Wang, "The
   Average Distance Problem with Perimeter-to-Area Ratio Penalization", arXiv:2201.10100,
   https://arxiv.org/abs/2201.10100, DOI: https://doi.org/10.1137/21m1422987. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10100.BoundaryRegularity
public import Papers.arxiv_2201_10100.ChordCut
public import Papers.arxiv_2201_10100.CornerCutting

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# $C^1$-Regularity of Penalized Planar Average-Distance Minimizers

Equivalence between boundary smoothness (`ConvexBody.IsSmooth`, unique outer unit normal at every
boundary point) and $C^1$ boundary regularity (`IsCkRegularPlanarSet 1`), continuous unit-speed
tangent formula `deriv γ t = σ • perpUnit (outerNormal (γ t))` for every periodic arc-length
parameterization `γ`, and $C^1$-regularity of every minimizer of `penalizedAvgDistEnergy`
(`ratio.tex`, `arXiv:2201.10100`).

## Main declarations

- `contDiff_one_of_isPeriodicArcLengthParam_of_isSmooth`,
  `contDiff_one_of_isPeriodicArcLengthParam_of_isEnergyMinimizer`
- `isCkRegularPlanarSet_one_iff_isSmooth`, `isCkRegularPlanarSet_one_of_isEnergyMinimizer`

## Source correspondence

- Section 1 ($C^k$-regularity convention, lines 315–317)
- Section 4 (Lemma , lines 971–1069)

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2201_10100

open Convex

private lemma norm_sq_of_orthonormal {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1)
    (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫ = 0) (x y : ℝ) :
    ‖x • e₁ + y • e₂‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, he₁, he₂, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right, horth]; ring

/-! ### Smooth Convex Bodies and Unit-Speed $C^1$ Boundary Parameterizations -/

section SmoothToC1

private lemma abs_inner_outerNormal_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) (hK : K.IsSmooth) {p₁ p₂ : E}
    (hp₁ : p₁ ∈ frontier (K : Set E)) (hp₂ : p₂ ∈ frontier (K : Set E)) :
    |⟪p₂ - p₁, K.outerNormal hK p₁⟫| ≤ ‖p₂ - p₁‖ * ‖K.outerNormal hK p₂ - K.outerNormal hK p₁‖ := by
  have hp₁_mem : p₁ ∈ K := (K.isOuterNormal_outerNormal hK hp₁).mem
  have hp₂_mem : p₂ ∈ K := (K.isOuterNormal_outerNormal hK hp₂).mem
  have h1 : ⟪p₂ - p₁, K.outerNormal hK p₁⟫ ≤ 0 := by
    have hle := K.inner_le_outerNormal hK hp₁ hp₂_mem
    rw [inner_sub_left, real_inner_comm _ p₂, real_inner_comm _ p₁]; linarith
  have h2 : 0 ≤ ⟪p₂ - p₁, K.outerNormal hK p₂⟫ := by
    have hle := K.inner_le_outerNormal hK hp₂ hp₁_mem
    rw [inner_sub_left, real_inner_comm _ p₂, real_inner_comm _ p₁]; linarith
  rw [abs_of_nonpos h1]
  calc -⟪p₂ - p₁, K.outerNormal hK p₁⟫
      ≤ ⟪p₂ - p₁, K.outerNormal hK p₂⟫ - ⟪p₂ - p₁, K.outerNormal hK p₁⟫ := by linarith
    _ = ⟪p₂ - p₁, K.outerNormal hK p₂ - K.outerNormal hK p₁⟫ := (inner_sub_right _ _ _).symm
    _ ≤ ‖p₂ - p₁‖ * ‖K.outerNormal hK p₂ - K.outerNormal hK p₁‖ := real_inner_le_norm _ _

private lemma abs_inner_sub_le_three_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) (hK : K.IsSmooth) {p₁ p₂ n₀ : E} {ε : ℝ}
    (hp₁ : p₁ ∈ frontier (K : Set E)) (hp₂ : p₂ ∈ frontier (K : Set E))
    (hn₁ : ‖K.outerNormal hK p₁ - n₀‖ ≤ ε) (hn₂ : ‖K.outerNormal hK p₂ - n₀‖ ≤ ε) :
    |⟪p₂ - p₁, n₀⟫| ≤ 3 * ε * ‖p₂ - p₁‖ := by
  have hdiff : ‖K.outerNormal hK p₂ - K.outerNormal hK p₁‖ ≤ 2 * ε := by
    calc ‖K.outerNormal hK p₂ - K.outerNormal hK p₁‖
        = ‖(K.outerNormal hK p₂ - n₀) - (K.outerNormal hK p₁ - n₀)‖ := by congr 1; abel
      _ ≤ ‖K.outerNormal hK p₂ - n₀‖ + ‖K.outerNormal hK p₁ - n₀‖ := norm_sub_le _ _
      _ ≤ 2 * ε := by linarith
  have hcs : |⟪p₂ - p₁, n₀ - K.outerNormal hK p₁⟫| ≤ ‖p₂ - p₁‖ * ε := by
    calc |⟪p₂ - p₁, n₀ - K.outerNormal hK p₁⟫|
        ≤ ‖p₂ - p₁‖ * ‖n₀ - K.outerNormal hK p₁‖ := abs_real_inner_le_norm _ _
      _ = ‖p₂ - p₁‖ * ‖K.outerNormal hK p₁ - n₀‖ := by rw [norm_sub_rev n₀]
      _ ≤ ‖p₂ - p₁‖ * ε := mul_le_mul_of_nonneg_left hn₁ (norm_nonneg _)
  have hbase : |⟪p₂ - p₁, K.outerNormal hK p₁⟫| ≤ ‖p₂ - p₁‖ * (2 * ε) :=
    (abs_inner_outerNormal_sub_le K hK hp₁ hp₂).trans
      (mul_le_mul_of_nonneg_left hdiff (norm_nonneg _))
  rw [show ⟪p₂ - p₁, n₀⟫ = ⟪p₂ - p₁, K.outerNormal hK p₁⟫ + ⟪p₂ - p₁, n₀ - K.outerNormal hK p₁⟫ by
    rw [← inner_add_right, add_sub_cancel]]
  calc |⟪p₂ - p₁, K.outerNormal hK p₁⟫ + ⟪p₂ - p₁, n₀ - K.outerNormal hK p₁⟫|
      ≤ |⟪p₂ - p₁, K.outerNormal hK p₁⟫| + |⟪p₂ - p₁, n₀ - K.outerNormal hK p₁⟫| := abs_add_le _ _
    _ ≤ ‖p₂ - p₁‖ * (2 * ε) + ‖p₂ - p₁‖ * ε := add_le_add hbase hcs
    _ = 3 * ε * ‖p₂ - p₁‖ := by ring

private lemma continuous_perpUnit_of_norm_eq_one {α : Type*} [TopologicalSpace α]
    {f : α → EuclideanSpace ℝ (Fin 2)} (hf : Continuous f) (hnorm : ∀ x, ‖f x‖ = 1) :
    Continuous (fun x ↦ perpUnit (f x)) := by
  have heq : (fun x ↦ perpUnit (f x)) = fun x ↦ WithLp.toLp 2 ![-(f x 1), f x 0] := by
    funext x; ext i; fin_cases i <;> simp [hnorm x]
  rw [heq]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact ((PiLp.continuous_apply 2 _ 1).comp hf).neg
  · exact (PiLp.continuous_apply 2 _ 0).comp hf

private lemma inner_perpUnit_perpUnit_of_norm_eq_one {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ⟪perpUnit u, perpUnit v⟫ = ⟪u, v⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, perpUnit_apply_zero, perpUnit_apply_one, hu, hv,
    inv_one, neg_mul, one_mul, mul_neg, neg_neg]; ring

private lemma monotone_variation_squeeze {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω ∈ planarAdmissibleSet) (hK : (toPlanarConvexBody hΩ).IsSmooth)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsPeriodicArcLengthParam Ω γ)
    {t₀ δ₀ δ ε σ₀ : ℝ} (hσ₀_sign : σ₀ = 1 ∨ σ₀ = -1)
    (hw_mono : MonotoneOn (fun t ↦ σ₀ * ⟪γ t - γ t₀,
      perpUnit ((toPlanarConvexBody hΩ).outerNormal hK (γ t₀))⟫) (Ioo (t₀ - δ₀) (t₀ + δ₀)))
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 6) (hδ_le : δ ≤ δ₀)
    (hn_ε : ∀ s ∈ Ioo (t₀ - δ) (t₀ + δ),
      ‖(toPlanarConvexBody hΩ).outerNormal hK (γ s) -
        (toPlanarConvexBody hΩ).outerNormal hK (γ t₀)‖ ≤ ε)
    {a b : ℝ} (ha : a ∈ Ioo (t₀ - δ) (t₀ + δ)) (hb : b ∈ Ioo (t₀ - δ) (t₀ + δ)) (hab : a ≤ b) :
    let w := fun t ↦ σ₀ * ⟪γ t - γ t₀,
      perpUnit ((toPlanarConvexBody hΩ).outerNormal hK (γ t₀))⟫
    Real.sqrt (1 - 9 * ε ^ 2) * (b - a) ≤ w b - w a ∧ w b - w a ≤ b - a := by
  set K := toPlanarConvexBody hΩ
  set n₀ : EuclideanSpace ℝ (Fin 2) := K.outerNormal hK (γ t₀)
  set τ₀ : EuclideanSpace ℝ (Fin 2) := perpUnit n₀
  let w : ℝ → ℝ := fun t ↦ σ₀ * ⟪γ t - γ t₀, τ₀⟫
  have hγ_frK : ∀ t : ℝ, γ t ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 2))) := fun t ↦ by
    simpa only [K, coe_toPlanarConvexBody, ← hγ.range_eq_frontier] using mem_range_self t
  have hn₀_norm : ‖n₀‖ = 1 := K.norm_outerNormal hK (hγ_frK t₀)
  have hn₀_ne : n₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hn₀_norm]; exact one_ne_zero)
  have hτ₀_norm : ‖τ₀‖ = 1 := norm_perpUnit hn₀_ne
  have hexp₀ : ∀ v : EuclideanSpace ℝ (Fin 2), v = ⟪v, n₀⟫ • n₀ + ⟪v, τ₀⟫ • τ₀ := fun v ↦ by
    simpa only [hn₀_norm, inv_one, one_smul] using eq_inner_smul_add_inner_perpUnit_smul hn₀_ne v
  have hσ₀_sq : σ₀ ^ 2 = 1 := by rcases hσ₀_sign with rfl | rfl <;> norm_num
  have hσ₀_abs : |σ₀| = 1 := by rcases hσ₀_sign with rfl | rfl <;> norm_num
  have hsub_δ₀ : Ioo (t₀ - δ) (t₀ + δ) ⊆ Ioo (t₀ - δ₀) (t₀ + δ₀) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hw_nn : 0 ≤ w b - w a := sub_nonneg.mpr (hw_mono (hsub_δ₀ ha) (hsub_δ₀ hb) hab)
  have hupper : w b - w a ≤ b - a := by
    have hdiff_u : ⟪γ b - γ t₀, τ₀⟫ - ⟪γ a - γ t₀, τ₀⟫ = ⟪γ b - γ a, τ₀⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    have hlip_ab : ‖γ b - γ a‖ ≤ b - a := by
      simpa [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)] using
        hγ.lipschitzWith_one.dist_le_mul b a
    calc w b - w a = |σ₀| * |⟪γ b - γ t₀, τ₀⟫ - ⟪γ a - γ t₀, τ₀⟫| := by
          rw [← abs_of_nonneg hw_nn]; dsimp only [w]; rw [← mul_sub, abs_mul]
      _ = |⟪γ b - γ a, τ₀⟫| := by rw [hσ₀_abs, one_mul, hdiff_u]
      _ ≤ ‖γ b - γ a‖ * ‖τ₀‖ := abs_real_inner_le_norm _ _
      _ ≤ b - a := by rw [hτ₀_norm, mul_one]; exact hlip_ab
  set c_ε : ℝ := Real.sqrt (1 - 9 * ε ^ 2)
  have hc_nn : 0 ≤ c_ε := Real.sqrt_nonneg _
  have h1_pos : 0 < 1 - 9 * ε ^ 2 := by nlinarith
  have hstep : ∀ {s₁ s₂ : ℝ}, s₁ ∈ Icc a b → s₂ ∈ Icc a b → s₁ ≤ s₂ →
      c_ε * dist (γ s₂) (γ s₁) ≤ w s₂ - w s₁ := fun {s₁ s₂} hs₁ hs₂ hs₁₂ ↦ by
    have hs₁_Ioo : s₁ ∈ Ioo (t₀ - δ) (t₀ + δ) := ⟨ha.1.trans_le hs₁.1, hs₁.2.trans_lt hb.2⟩
    have hs₂_Ioo : s₂ ∈ Ioo (t₀ - δ) (t₀ + δ) := ⟨ha.1.trans_le hs₂.1, hs₂.2.trans_lt hb.2⟩
    have hn_le := abs_inner_sub_le_three_mul K hK (hγ_frK s₁) (hγ_frK s₂)
      (hn_ε s₁ hs₁_Ioo) (hn_ε s₂ hs₂_Ioo)
    have hdiff_u : ⟪γ s₂ - γ s₁, τ₀⟫ = ⟪γ s₂ - γ t₀, τ₀⟫ - ⟪γ s₁ - γ t₀, τ₀⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    have hpyth : ‖γ s₂ - γ s₁‖ ^ 2 = ⟪γ s₂ - γ s₁, n₀⟫ ^ 2 + (w s₂ - w s₁) ^ 2 := by
      conv_lhs => rw [hexp₀ (γ s₂ - γ s₁)]
      rw [norm_sq_of_orthonormal hn₀_norm hτ₀_norm (inner_self_perpUnit n₀), hdiff_u]
      dsimp only [w]
      calc ⟪γ s₂ - γ s₁, n₀⟫ ^ 2 + (⟪γ s₂ - γ t₀, τ₀⟫ - ⟪γ s₁ - γ t₀, τ₀⟫) ^ 2
          = ⟪γ s₂ - γ s₁, n₀⟫ ^ 2 + σ₀ ^ 2 * (⟪γ s₂ - γ t₀, τ₀⟫ - ⟪γ s₁ - γ t₀, τ₀⟫) ^ 2 := by
            rw [hσ₀_sq, one_mul]
        _ = ⟪γ s₂ - γ s₁, n₀⟫ ^ 2 + (σ₀ * ⟪γ s₂ - γ t₀, τ₀⟫ - σ₀ * ⟪γ s₁ - γ t₀, τ₀⟫) ^ 2 := by
            ring
    have hnsq : ⟪γ s₂ - γ s₁, n₀⟫ ^ 2 ≤ 9 * ε ^ 2 * ‖γ s₂ - γ s₁‖ ^ 2 := by
      calc ⟪γ s₂ - γ s₁, n₀⟫ ^ 2 = |⟪γ s₂ - γ s₁, n₀⟫| ^ 2 := (sq_abs _).symm
        _ ≤ (3 * ε * ‖γ s₂ - γ s₁‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hn_le 2
        _ = 9 * ε ^ 2 * ‖γ s₂ - γ s₁‖ ^ 2 := by ring
    have hcsq : (c_ε * ‖γ s₂ - γ s₁‖) ^ 2 ≤ (w s₂ - w s₁) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1_pos.le]; linarith
    rw [dist_eq_norm]
    exact le_of_sq_le_sq hcsq (sub_nonneg.mpr (hw_mono (hsub_δ₀ hs₁_Ioo) (hsub_δ₀ hs₂_Ioo) hs₁₂))
  have hvar_le : ENNReal.ofReal c_ε * eVariationOn γ (Icc a b) ≤ ENNReal.ofReal (w b - w a) := by
    rw [eVariationOn, ENNReal.mul_iSup]
    refine iSup_le fun ⟨m, p, hp_mono, hp_mem⟩ ↦ ?_
    have hsum_real : c_ε * ∑ i ∈ Finset.range m, dist (γ (p (i + 1))) (γ (p i)) ≤ w b - w a := by
      rw [Finset.mul_sum]
      calc ∑ i ∈ Finset.range m, c_ε * dist (γ (p (i + 1))) (γ (p i))
          ≤ ∑ i ∈ Finset.range m, (w (p (i + 1)) - w (p i)) :=
            Finset.sum_le_sum fun i _ ↦ hstep (hp_mem i) (hp_mem (i + 1)) (hp_mono (Nat.le_succ i))
        _ = w (p m) - w (p 0) := Finset.sum_range_sub (fun i ↦ w (p i)) m
        _ ≤ w b - w a := by
            have hwb := hw_mono (hsub_δ₀ ⟨ha.1.trans_le (hp_mem m).1, (hp_mem m).2.trans_lt hb.2⟩)
              (hsub_δ₀ hb) (hp_mem m).2
            have hwa := hw_mono (hsub_δ₀ ha)
              (hsub_δ₀ ⟨ha.1.trans_le (hp_mem 0).1, (hp_mem 0).2.trans_lt hb.2⟩) (hp_mem 0).1
            linarith
    have hedist_sum : ∑ i ∈ Finset.range m, edist (γ (p (i + 1))) (γ (p i)) =
        ENNReal.ofReal (∑ i ∈ Finset.range m, dist (γ (p (i + 1))) (γ (p i))) := by
      simp_rw [edist_dist]; exact (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg).symm
    rw [hedist_sum, ← ENNReal.ofReal_mul hc_nn]
    exact ENNReal.ofReal_le_ofReal hsum_real
  rw [hγ.eVariationOn_Icc hab, ← ENNReal.ofReal_mul hc_nn] at hvar_le
  exact ⟨(ENNReal.ofReal_le_ofReal_iff hw_nn).mp hvar_le, hupper⟩

private lemma hasDerivAt_tangential_of_monotoneOn {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω ∈ planarAdmissibleSet) (hK : (toPlanarConvexBody hΩ).IsSmooth)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsPeriodicArcLengthParam Ω γ)
    {t₀ δ₀ σ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hσ₀_sign : σ₀ = 1 ∨ σ₀ = -1)
    (hw_mono : MonotoneOn (fun t ↦ σ₀ * ⟪γ t - γ t₀,
      perpUnit ((toPlanarConvexBody hΩ).outerNormal hK (γ t₀))⟫) (Ioo (t₀ - δ₀) (t₀ + δ₀))) :
    HasDerivAt (fun t ↦ ⟪γ t - γ t₀,
      perpUnit ((toPlanarConvexBody hΩ).outerNormal hK (γ t₀))⟫) σ₀ t₀ := by
  set K := toPlanarConvexBody hΩ
  set n := K.outerNormal hK
  set n₀ : EuclideanSpace ℝ (Fin 2) := n (γ t₀)
  set τ₀ : EuclideanSpace ℝ (Fin 2) := perpUnit n₀
  let w : ℝ → ℝ := fun t ↦ σ₀ * ⟪γ t - γ t₀, τ₀⟫
  have hγ_frK : ∀ t : ℝ, γ t ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 2))) := fun t ↦ by
    simpa only [K, coe_toPlanarConvexBody, ← hγ.range_eq_frontier] using mem_range_self t
  have hn_cont : Continuous (fun t : ℝ ↦ n (γ t)) :=
    (K.continuousOn_outerNormal hK).comp_continuous hγ.continuous hγ_frK
  have hσ₀_sq : σ₀ ^ 2 = 1 := by rcases hσ₀_sign with rfl | rfl <;> norm_num
  have hσ₀_abs : |σ₀| = 1 := by rcases hσ₀_sign with rfl | rfl <;> norm_num
  rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds]
  intro η hη
  set ε : ℝ := min (1 / 7) (Real.sqrt (η / 10))
  have hε_pos : 0 < ε := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hε_lt : ε < 1 / 6 := (min_le_left _ _).trans_lt (by norm_num)
  have h9ε_lt : 9 * ε ^ 2 < η := by
    have hsq : ε ^ 2 ≤ η / 10 :=
      (pow_le_pow_left₀ hε_pos.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
    linarith
  obtain ⟨r_ε, hr_ε_pos, hr_ε_ball⟩ := Metric.continuousAt_iff.mp hn_cont.continuousAt ε hε_pos
  set δ : ℝ := min δ₀ r_ε
  have hδ_pos : 0 < δ := lt_min hδ₀_pos hr_ε_pos
  have hn_ε : ∀ s ∈ Ioo (t₀ - δ) (t₀ + δ), ‖n (γ s) - n₀‖ ≤ ε := fun s hs ↦ by
    have hdist : dist s t₀ < r_ε := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1, min_le_right δ₀ r_ε], by linarith [hs.2, min_le_right δ₀ r_ε]⟩
    exact dist_eq_norm (n (γ s)) n₀ ▸ (hr_ε_ball hdist).le
  filter_upwards [Ioo_mem_nhds (a := t₀ - δ) (b := t₀ + δ) (by linarith) (by linarith)] with t ht
  rw [Real.dist_eq, sub_zero]
  simp only [sub_self, inner_zero_left, sub_zero, smul_eq_mul, Real.norm_eq_abs]
  have ht₀_mem : t₀ ∈ Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have h1_sub_sqrt : 1 - Real.sqrt (1 - 9 * ε ^ 2) ≤ 9 * ε ^ 2 := by
    have hnn : 0 ≤ 1 - 9 * ε ^ 2 := by nlinarith
    linarith [(Real.le_sqrt hnn hnn).mpr (by nlinarith : (1 - 9 * ε ^ 2) ^ 2 ≤ 1 - 9 * ε ^ 2)]
  have hw0 : w t₀ = 0 := by simp [w]
  have herr : |⟪γ t - γ t₀, τ₀⟫ - (t - t₀) * σ₀| ≤ 9 * ε ^ 2 * |t - t₀| := by
    have habs_w : |⟪γ t - γ t₀, τ₀⟫ - (t - t₀) * σ₀| = |w t - (t - t₀)| := by
      calc |⟪γ t - γ t₀, τ₀⟫ - (t - t₀) * σ₀|
          = |σ₀ * (⟪γ t - γ t₀, τ₀⟫ - (t - t₀) * σ₀)| := by rw [abs_mul, hσ₀_abs, one_mul]
        _ = |w t - (t - t₀)| := by
            congr 1; dsimp only [w]
            calc σ₀ * (⟪γ t - γ t₀, τ₀⟫ - (t - t₀) * σ₀)
                = σ₀ * ⟪γ t - γ t₀, τ₀⟫ - (t - t₀) * σ₀ ^ 2 := by ring
              _ = σ₀ * ⟪γ t - γ t₀, τ₀⟫ - (t - t₀) := by rw [hσ₀_sq, mul_one]
    rw [habs_w]
    rcases le_total t₀ t with hge | hle
    · obtain ⟨hl, hu'⟩ := monotone_variation_squeeze hΩ hK hγ hσ₀_sign hw_mono hε_pos hε_lt
        (min_le_left δ₀ r_ε) hn_ε ht₀_mem ht hge
      change Real.sqrt (1 - 9 * ε ^ 2) * (t - t₀) ≤ w t - w t₀ at hl
      change w t - w t₀ ≤ t - t₀ at hu'
      rw [hw0, sub_zero] at hl hu'; rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans
        (mul_le_mul_of_nonneg_right h1_sub_sqrt (sub_nonneg.mpr hge))
    · obtain ⟨hl, hu'⟩ := monotone_variation_squeeze hΩ hK hγ hσ₀_sign hw_mono hε_pos hε_lt
        (min_le_left δ₀ r_ε) hn_ε ht ht₀_mem hle
      change Real.sqrt (1 - 9 * ε ^ 2) * (t₀ - t) ≤ w t₀ - w t at hl
      change w t₀ - w t ≤ t₀ - t at hu'
      rw [hw0, zero_sub] at hl hu'; rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans
        (mul_le_mul_of_nonneg_right h1_sub_sqrt (sub_nonneg.mpr hle))
  rw [abs_of_nonneg (by positivity)]
  rcases eq_or_ne t t₀ with rfl | hne
  · simpa using hη
  · have ht_pos : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
    calc |t - t₀|⁻¹ * |⟪γ t - γ t₀, τ₀⟫ - (t - t₀) * σ₀|
        ≤ |t - t₀|⁻¹ * (9 * ε ^ 2 * |t - t₀|) :=
          mul_le_mul_of_nonneg_left herr (inv_nonneg.mpr ht_pos.le)
      _ = 9 * ε ^ 2 := by rw [mul_comm (9 * ε ^ 2), inv_mul_cancel_left₀ ht_pos.ne']
      _ < η := h9ε_lt

private lemma exists_local_sign_and_hasDerivAt {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω ∈ planarAdmissibleSet) (hK : (toPlanarConvexBody hΩ).IsSmooth)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsPeriodicArcLengthParam Ω γ) (t₀ : ℝ) :
    let n := (toPlanarConvexBody hΩ).outerNormal hK
    ∃ (σ₀ δ₀ : ℝ), (σ₀ = 1 ∨ σ₀ = -1) ∧ 0 < δ₀ ∧
      HasDerivAt γ (σ₀ • perpUnit (n (γ t₀))) t₀ ∧
      MonotoneOn (fun t ↦ σ₀ * ⟪γ t - γ t₀, perpUnit (n (γ t₀))⟫) (Ioo (t₀ - δ₀) (t₀ + δ₀)) ∧
      ∀ s ∈ Ioo (t₀ - δ₀) (t₀ + δ₀), ‖n (γ s) - n (γ t₀)‖ ≤ 1 / 6 := by
  set K := toPlanarConvexBody hΩ
  set n := K.outerNormal hK
  set P : ℝ := (μHE[1] (frontier Ω)).toReal
  have hP : 0 < P := perimeter_pos_of_mem_planarAdmissibleSet hΩ
  have hγ_frK : ∀ t : ℝ, γ t ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 2))) := fun t ↦ by
    simpa only [K, coe_toPlanarConvexBody, ← hγ.range_eq_frontier] using mem_range_self t
  have hn_cont : Continuous (fun t : ℝ ↦ n (γ t)) :=
    (K.continuousOn_outerNormal hK).comp_continuous hγ.continuous hγ_frK
  set n₀ : EuclideanSpace ℝ (Fin 2) := n (γ t₀)
  set τ₀ : EuclideanSpace ℝ (Fin 2) := perpUnit n₀
  have hn₀_norm : ‖n₀‖ = 1 := K.norm_outerNormal hK (hγ_frK t₀)
  have hn₀_ne : n₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hn₀_norm]; exact one_ne_zero)
  have hτ₀_norm : ‖τ₀‖ = 1 := norm_perpUnit hn₀_ne
  have hexp₀ : ∀ v : EuclideanSpace ℝ (Fin 2), v = ⟪v, n₀⟫ • n₀ + ⟪v, τ₀⟫ • τ₀ := fun v ↦ by
    simpa only [hn₀_norm, inv_one, one_smul] using eq_inner_smul_add_inner_perpUnit_smul hn₀_ne v
  let v_n : ℝ → ℝ := fun t ↦ ⟪γ t - γ t₀, n₀⟫
  let u : ℝ → ℝ := fun t ↦ ⟪γ t - γ t₀, τ₀⟫
  have hv_deriv : HasDerivAt v_n 0 t₀ := by
    rw [hasDerivAt_iff_tendsto]
    have htend : Tendsto (fun t ↦ ‖n (γ t) - n₀‖) (𝓝 t₀) (𝓝 0) := by
      have hc : Continuous (fun t ↦ ‖n (γ t) - n₀‖) := (hn_cont.sub continuous_const).norm
      simpa only [n₀, sub_self, norm_zero] using (hc.continuousAt (x := t₀)).tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun _ ↦ by positivity) fun t ↦ ?_
    simp only [v_n, sub_self, inner_zero_left, sub_zero, smul_zero, Real.norm_eq_abs]
    rcases eq_or_ne t t₀ with rfl | hne
    · simp [n₀]
    · have ht_pos : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hlip_t : ‖γ t - γ t₀‖ ≤ |t - t₀| := by
        simpa [dist_eq_norm, Real.dist_eq] using hγ.lipschitzWith_one.dist_le_mul t t₀
      exact (inv_mul_le_iff₀ ht_pos).mpr
        ((abs_inner_outerNormal_sub_le K hK (hγ_frK t₀) (hγ_frK t)).trans
          (mul_le_mul_of_nonneg_right hlip_t (norm_nonneg _)))
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ :=
    Metric.continuousAt_iff.mp hn_cont.continuousAt (1 / 6 : ℝ) (by norm_num)
  set δ₀ : ℝ := min r₀ (P / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min hr₀_pos (half_pos hP)
  have h2δ₀_le : 2 * δ₀ ≤ P := by linarith [min_le_right r₀ (P / 2)]
  have hn_bound₀ : ∀ s ∈ Ioo (t₀ - δ₀) (t₀ + δ₀), ‖n (γ s) - n₀‖ ≤ 1 / 6 := fun s hs ↦ by
    have hdist : dist s t₀ < r₀ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1, min_le_left r₀ (P / 2)],
        by linarith [hs.2, min_le_left r₀ (P / 2)]⟩
    exact dist_eq_norm (n (γ s)) n₀ ▸ (hr₀_ball hdist).le
  have hu_inj : InjOn u (Ioo (t₀ - δ₀) (t₀ + δ₀)) := fun s₁ hs₁ s₂ hs₂ hus ↦ by
    have hn_le := abs_inner_sub_le_three_mul K hK (hγ_frK s₁) (hγ_frK s₂)
      (hn_bound₀ s₁ hs₁) (hn_bound₀ s₂ hs₂)
    have hdiff_u : ⟪γ s₂ - γ s₁, τ₀⟫ = u s₂ - u s₁ := by
      dsimp only [u]; rw [← inner_sub_left]; congr 1; abel
    have hpyth : ‖γ s₂ - γ s₁‖ ^ 2 = ⟪γ s₂ - γ s₁, n₀⟫ ^ 2 + (u s₂ - u s₁) ^ 2 := by
      conv_lhs => rw [hexp₀ (γ s₂ - γ s₁)]
      rw [norm_sq_of_orthonormal hn₀_norm hτ₀_norm (inner_self_perpUnit n₀), hdiff_u]
    rw [hus, sub_self, zero_pow two_ne_zero, add_zero] at hpyth
    have hnsq_le : ⟪γ s₂ - γ s₁, n₀⟫ ^ 2 ≤ (1 / 4 : ℝ) * ‖γ s₂ - γ s₁‖ ^ 2 := by
      calc ⟪γ s₂ - γ s₁, n₀⟫ ^ 2 = |⟪γ s₂ - γ s₁, n₀⟫| ^ 2 := (sq_abs _).symm
        _ ≤ ((1 / 2 : ℝ) * ‖γ s₂ - γ s₁‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
        _ = (1 / 4 : ℝ) * ‖γ s₂ - γ s₁‖ ^ 2 := by ring
    have hsq0 : ‖γ s₂ - γ s₁‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact hγ.eq_of_mem_Ioo_of_two_mul_le h2δ₀_le hs₁ hs₂
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))).symm
  have hu_cont : Continuous u := (hγ.continuous.sub continuous_const).inner continuous_const
  obtain ⟨σ₀, hσ₀_sign, hw_mono⟩ :
      ∃ σ₀ : ℝ, (σ₀ = 1 ∨ σ₀ = -1) ∧
        MonotoneOn (fun t ↦ σ₀ * u t) (Ioo (t₀ - δ₀) (t₀ + δ₀)) := by
    rcases hu_cont.continuousOn.strictMonoOn_of_injOn_Ioo (by linarith : t₀ - δ₀ < t₀ + δ₀)
        hu_inj with hmono | hanti
    · exact ⟨1, Or.inl rfl, by simpa only [one_mul] using hmono.monotoneOn⟩
    · refine ⟨-1, Or.inr rfl, fun a ha b hb hab ↦ ?_⟩
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · linarith [hanti ha hb hlt]
  have hu_deriv : HasDerivAt u σ₀ t₀ :=
    hasDerivAt_tangential_of_monotoneOn hΩ hK hγ hδ₀_pos hσ₀_sign hw_mono
  have hγ_eq : γ = fun t ↦ γ t₀ + v_n t • n₀ + u t • τ₀ :=
    funext fun t ↦ by rw [add_assoc, ← hexp₀ (γ t - γ t₀), add_sub_cancel]
  have hcomb := ((hasDerivAt_const t₀ (γ t₀)).fun_add (hv_deriv.smul_const n₀)).fun_add
    (hu_deriv.smul_const τ₀)
  rw [← hγ_eq] at hcomb
  exact ⟨σ₀, δ₀, hσ₀_sign, hδ₀_pos, by simpa only [zero_smul, add_zero, zero_add] using hcomb,
    hw_mono, hn_bound₀⟩

/-- **Smooth convex bodies have unit-speed $C^1$ periodic arc-length parameterizations.** If
`Ω ∈ planarAdmissibleSet` has smooth convex body `K = toPlanarConvexBody hΩ` and `γ` is a periodic
arc-length parameterization of `frontier Ω`, then there exists a global orientation sign
`σ ∈ {1, -1}` such that `γ` is differentiable everywhere with derivative
`σ • perpUnit (K.outerNormal hK (γ t))` of unit norm, and `ContDiff ℝ 1 γ`. -/
theorem contDiff_one_of_isPeriodicArcLengthParam_of_isSmooth
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : Ω ∈ planarAdmissibleSet)
    (hK : (toPlanarConvexBody hΩ).IsSmooth)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsPeriodicArcLengthParam Ω γ) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ t, HasDerivAt γ (σ • perpUnit ((toPlanarConvexBody hΩ).outerNormal hK (γ t))) t) ∧
      (∀ t, deriv γ t = σ • perpUnit ((toPlanarConvexBody hΩ).outerNormal hK (γ t))) ∧
      (∀ t, ‖deriv γ t‖ = 1) ∧
      ContDiff ℝ 1 γ := by
  set K := toPlanarConvexBody hΩ
  set n := K.outerNormal hK
  have hγ_frK : ∀ t : ℝ, γ t ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 2))) := fun t ↦ by
    simpa only [K, coe_toPlanarConvexBody, ← hγ.range_eq_frontier] using mem_range_self t
  have hn_norm : ∀ t : ℝ, ‖n (γ t)‖ = 1 := fun t ↦ K.norm_outerNormal hK (hγ_frK t)
  have hτ_norm : ∀ t : ℝ, ‖perpUnit (n (γ t))‖ = 1 := fun t ↦
    norm_perpUnit fun h0 ↦ by have h := hn_norm t; simp [h0] at h
  choose σf δf hσf_sign hδf_pos hderiv_f hmono_f hn_bound_f using
    exists_local_sign_and_hasDerivAt hΩ hK hγ
  have hloc_const : ∀ (t₀ t₁ : ℝ), t₁ ∈ Ioo (t₀ - δf t₀) (t₀ + δf t₀) → σf t₁ = σf t₀ := by
    intro t₀ t₁ ht₁
    let w : ℝ → ℝ := fun t ↦ σf t₀ * ⟪γ t - γ t₀, perpUnit (n (γ t₀))⟫
    have hw_deriv : HasDerivAt w
        (σf t₀ * (σf t₁ * ⟪perpUnit (n (γ t₁)), perpUnit (n (γ t₀))⟫)) t₁ := by
      have hsub : HasDerivAt (fun t ↦ γ t - γ t₀) (σf t₁ • perpUnit (n (γ t₁))) t₁ := by
        simpa using (hderiv_f t₁).sub_const (γ t₀)
      have hinn : HasDerivAt (fun t ↦ ⟪γ t - γ t₀, perpUnit (n (γ t₀))⟫)
          (σf t₁ * ⟪perpUnit (n (γ t₁)), perpUnit (n (γ t₀))⟫) t₁ := by
        have h := HasDerivAt.inner ℝ hsub (hasDerivAt_const t₁ (perpUnit (n (γ t₀))))
        exact h.congr_deriv (by simp [real_inner_smul_left])
      exact hinn.const_mul (σf t₀)
    have hge_zero : 0 ≤ σf t₀ * (σf t₁ * ⟪perpUnit (n (γ t₁)), perpUnit (n (γ t₀))⟫) := by
      have hsl_tend := hasDerivAt_iff_tendsto_slope.mp hw_deriv
      set r : ℝ := (t₀ + δf t₀ - t₁) / 2
      have hr_pos : 0 < r := by dsimp only [r]; linarith [ht₁.2]
      let seq : ℕ → ℝ := fun k ↦ t₁ + r / ((k : ℝ) + 1)
      have hseq_gt : ∀ k : ℕ, t₁ < seq k := fun k ↦
        lt_add_of_pos_right t₁ (div_pos hr_pos (by positivity))
      have hseq_tend : Tendsto seq atTop (𝓝[≠] t₁) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ (hseq_gt k).ne'⟩
        simpa [seq] using tendsto_const_nhds.add
          ((tendsto_const_div_atTop_nhds_zero_nat r).comp (tendsto_add_atTop_nat 1))
      have hsl_nn : ∀ k : ℕ, 0 ≤ slope w t₁ (seq k) := fun k ↦ by
        have hseq_mem : seq k ∈ Ioo (t₀ - δf t₀) (t₀ + δf t₀) := ⟨ht₁.1.trans (hseq_gt k), by
          have := div_le_self hr_pos.le (by exact_mod_cast Nat.le_add_left 1 k : (1 : ℝ) ≤ k + 1)
          dsimp only [seq, r] at *; linarith [ht₁.2]⟩
        rw [slope_def_field]
        exact div_nonneg (sub_nonneg.mpr (hmono_f t₀ ht₁ hseq_mem (hseq_gt k).le))
          (sub_nonneg.mpr (hseq_gt k).le)
      exact ge_of_tendsto (hsl_tend.comp hseq_tend) (Eventually.of_forall hsl_nn)
    have hinner_pos : 0 < ⟪perpUnit (n (γ t₁)), perpUnit (n (γ t₀))⟫ := by
      rw [inner_perpUnit_perpUnit_of_norm_eq_one (hn_norm t₁) (hn_norm t₀)]
      have hnsq : ‖n (γ t₁) - n (γ t₀)‖ ^ 2 ≤ (1 / 6 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hn_bound_f t₀ t₁ ht₁) 2
      rw [norm_sub_sq_real, hn_norm t₁, hn_norm t₀] at hnsq; linarith
    rcases hσf_sign t₀ with h0 | h0 <;> rcases hσf_sign t₁ with h1 | h1
    · exact h1.trans h0.symm
    · exfalso; rw [h0, h1] at hge_zero; linarith
    · exfalso; rw [h0, h1] at hge_zero; linarith
    · exact h1.trans h0.symm
  set σ : ℝ := σf 0
  have hS_eq : {t : ℝ | σf t = σ} = univ := by
    have hopen_eq : ∀ c : ℝ, IsOpen {t : ℝ | σf t = c} := fun c ↦ by
      rw [isOpen_iff_mem_nhds]; intro t₀ (ht₀ : σf t₀ = c)
      have hδ₀_p : 0 < δf t₀ := hδf_pos t₀
      filter_upwards [Ioo_mem_nhds (a := t₀ - δf t₀) (b := t₀ + δf t₀) (by linarith) (by linarith)]
        with t₁ ht₁
      exact (hloc_const t₀ t₁ ht₁).trans ht₀
    have hcompl_eq : ({t : ℝ | σf t = σ})ᶜ = {t : ℝ | σf t = -σ} := by
      ext t; simp only [mem_compl_iff, mem_ofPred_eq]
      rcases hσf_sign 0 with h0 | h0 <;> rcases hσf_sign t with ht | ht <;> norm_num [σ, h0, ht]
    exact IsClopen.eq_univ
      ⟨isOpen_compl_iff.mp (hcompl_eq.symm ▸ hopen_eq (-σ)), hopen_eq σ⟩ ⟨0, rfl⟩
  have hσ_eq : ∀ t : ℝ, σf t = σ := fun t ↦ mem_of_eq_of_mem rfl (hS_eq ▸ mem_univ t)
  have hderiv : ∀ t : ℝ, HasDerivAt γ (σ • perpUnit (n (γ t))) t := fun t ↦ hσ_eq t ▸ hderiv_f t
  have hderiv_val : ∀ t : ℝ, deriv γ t = σ • perpUnit (n (γ t)) := fun t ↦ (hderiv t).deriv
  have hσ_abs : |σ| = 1 := by rcases hσf_sign 0 with h0 | h0 <;> simp [σ, h0]
  have hnorm_deriv : ∀ t : ℝ, ‖deriv γ t‖ = 1 := fun t ↦ by
    rw [hderiv_val t, norm_smul, Real.norm_eq_abs, hσ_abs, hτ_norm t, mul_one]
  have hn_cont : Continuous (fun t : ℝ ↦ n (γ t)) :=
    (K.continuousOn_outerNormal hK).comp_continuous hγ.continuous hγ_frK
  have hderiv_cont : Continuous (deriv γ) := by
    rw [funext hderiv_val]; exact (continuous_perpUnit_of_norm_eq_one hn_cont hn_norm).const_smul σ
  exact ⟨σ, hσf_sign 0, hderiv, hderiv_val, hnorm_deriv,
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hderiv t).differentiableAt, hderiv_cont⟩⟩

/-- **Unit-speed $C^1$ regularity of periodic arc-length parameterizations of energy minimizers.**
For `0 ≤ p`, `0 < lam`, any minimizer `Ω` of `penalizedAvgDistEnergy p lam`, and any periodic
arc-length parameterization `γ` of `frontier Ω`, `γ` is globally $C^1$ with unit-speed tangent
`deriv γ t = σ • perpUnit ((toPlanarConvexBody hmin.mem_planarAdmissibleSet).outerNormal _ (γ t))`
for a global sign `σ ∈ {1, -1}`. -/
theorem contDiff_one_of_isPeriodicArcLengthParam_of_isEnergyMinimizer
    {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hmin : IsEnergyMinimizer p lam Ω)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsPeriodicArcLengthParam Ω γ) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ t, HasDerivAt γ (σ • perpUnit
        ((toPlanarConvexBody hmin.mem_planarAdmissibleSet).outerNormal
          (isSmooth_toPlanarConvexBody_of_isEnergyMinimizer hp hlam hmin) (γ t))) t) ∧
      (∀ t, deriv γ t = σ • perpUnit
        ((toPlanarConvexBody hmin.mem_planarAdmissibleSet).outerNormal
          (isSmooth_toPlanarConvexBody_of_isEnergyMinimizer hp hlam hmin) (γ t))) ∧
      (∀ t, ‖deriv γ t‖ = 1) ∧
      ContDiff ℝ 1 γ :=
  contDiff_one_of_isPeriodicArcLengthParam_of_isSmooth hmin.mem_planarAdmissibleSet
    (isSmooth_toPlanarConvexBody_of_isEnergyMinimizer hp hlam hmin) hγ

/-- **Equivalence of $C^1$-regularity and convex-body smoothness on `planarAdmissibleSet`.** An
admissible planar convex set `Ω ∈ planarAdmissibleSet` is $C^1$-regular
(`IsCkRegularPlanarSet 1 Ω`) if and only if its bundled convex body `toPlanarConvexBody hΩ` is
smooth (`ConvexBody.IsSmooth`). -/
theorem isCkRegularPlanarSet_one_iff_isSmooth
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : Ω ∈ planarAdmissibleSet) :
    IsCkRegularPlanarSet 1 Ω ↔ (toPlanarConvexBody hΩ).IsSmooth := by
  refine ⟨isSmooth_toPlanarConvexBody_of_isCkRegularPlanarSet_one hΩ, fun hK ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := exists_isPeriodicArcLengthParam_of_mem_planarAdmissibleSet hΩ
  obtain ⟨-, -, -, -, hnorm, hcd⟩ :=
    contDiff_one_of_isPeriodicArcLengthParam_of_isSmooth hΩ hK hγ
  obtain ⟨hper, harc⟩ := isPeriodicArcLengthParam_iff.mp hγ
  obtain ⟨hP, -, -, hinj, -, -⟩ := isArcLengthParam_iff.mp harc
  rw [isCkRegularPlanarSet_iff]
  refine ⟨(μHE[1] (frontier Ω)).toReal, γ, hP, hper, hcd, ?_, hinj, hγ.range_eq_frontier⟩
  intro t h0; have h := hnorm t; simp [h0] at h

/-- **$C^1$-regularity of energy minimizers.** For every `0 ≤ p` and `0 < lam`, every minimizer `Ω`
of `penalizedAvgDistEnergy p lam` over `planarAdmissibleSet` is $C^1$-regular
(`IsCkRegularPlanarSet 1 Ω`). -/
theorem isCkRegularPlanarSet_one_of_isEnergyMinimizer {p lam : ℝ} (hp : 0 ≤ p)
    (hlam : 0 < lam) {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hmin : IsEnergyMinimizer p lam Ω) :
    IsCkRegularPlanarSet 1 Ω :=
  (isCkRegularPlanarSet_one_iff_isSmooth hmin.mem_planarAdmissibleSet).mpr
    (isSmooth_toPlanarConvexBody_of_isEnergyMinimizer hp hlam hmin)

end SmoothToC1

end Papers.arxiv_2201_10100
