module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael V. Klibanov, Jingzhi Li, Loc H.
   Nguyen, Zhipeng Yang, "Convexification Numerical Method for a Coefficient Inverse Problem for
   the Radiative Transport Equation", arXiv:2206.11675v1, https://arxiv.org/abs/2206.11675.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11675.GlobalConvergence

import PaperLib.Analysis.Sobolev.IntervalEmbedding
import PaperLib.Analysis.Sobolev.IntervalZeroTrace
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

/-!
# Counterexamples and Joint Non-Vacuity for Global Convergence (Section 4)

This module formalizes counterexamples to two edge/omission cases in `arXiv:2206.11675v1`
(`TRv4.tex`, Section 4) and provides an explicit joint non-vacuous intended-domain realization
satisfying Theorems 4.2--4.5 under standard Lean axioms:

1. **Boundaryless counterexample (`not_theorem4_3_without_boundary`)**: when `μs = 0` and `(3.43)`
   is dropped, `W₁ = 0` and constant `W₂ = 1` both solve `(3.42)` and yield `a₁ = a₂ = 0` while
   `0 < ‖W₂‖`.
2. **Counterexample to unscaled `(4.22)` (`not_theorem4_5_unscaled_4_22`)**: at `n = 1, N = 1,
   m = 2, A = 2, h = 2, μs = 0, R = 6, α = 1`, `‖a₁ - a*‖` exceeds
   `C_acc * δ + θ * ‖W₀ - W_min‖` for every `C_acc ≥ 1, lam ≥ 1, γ > 0, θ ∈ (0, 1)`.
3. **Joint non-vacuity (`exists_joint_nonvacuous_convergence_system`)**: non-trivial `N = 2, m = 3`
   system with smooth compactly supported nonzero `μs` inside `rtePrism` satisfying Theorems
   4.2--4.5 jointly.

## Source correspondence & notes

* `arXiv:2206.11675v1`, Section 4 (`Theorem 4.3`, `Theorem 4.5`, `(4.22)`).
* `(4.22)` omits the Lipschitz factor `C_a` multiplying `θ^n ‖W₀^h - W_{min, λ₂}^h‖`;
  `not_theorem4_5_unscaled_4_22` constructs a quantitative counterexample using the `O(d^{-1/2})`
  blowup of `rteZeroMuLowerConst` as `d → 0⁺`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Set
open scoped Topology Interval InnerProductSpace ENNReal

namespace Papers.arxiv_2206_11675

open TauCeti

local instance instIsFiniteMeasureIooGlobCe (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by simp⟩

local instance instIsFiniteMeasureRteIntervalOpenGlobCe (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (rteIntervalOpen a b : Set ℝ)) := by
  rw [coe_rteIntervalOpen]; infer_instance

private lemma rteSemiDiscreteNonlinOp_zero_mu {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (hμ : ContinuousOn (0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (W : SemiDiscreteH1 N n m a b) :
    rteSemiDiscreteNonlinOp n m A a b d N hm hn hA ha hab hd 0 hμ K hK W = 0 := by
  apply PiLp.ext; intro j; apply PiLp.ext; intro k; apply Lp.ext
  filter_upwards [rteSemiDiscreteNonlinOp_apply_ae hm hn hA ha hab hd hμ hK W j k,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with y hy h0
  rw [hy, rteNonlinearReaction_zero_mu, PiLp.zero_apply, PiLp.zero_apply]; exact h0.symm

/-! ### Section 1: Counterexample to Theorem 4.3 without Boundary Data `(3.43)` -/

section Counterexample43

/-- **Counterexample to Theorem 4.3 without boundary condition `(3.43)`**:
for any valid grid/prism parameters with `μs = 0`, `W₁ = 0` and constant `W₂ = 1` both solve
`(3.42)` and produce `a₁ = a₂ = 0` via `(3.48)`, while `W₁ ≠ W₂` and `0 < ‖W₂‖`. -/
theorem not_theorem4_3_without_boundary {n m N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hN : 1 ≤ N)
    {A a b d : ℝ} (hA : 0 < A) (hab : a < b) (hd : 0 < d)
    (ha : rteInvertibilityThreshold A d N ≤ a) (h : ℝ)
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d))) :
    let hμ : ContinuousOn (0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (rteClosedPrism n A a b) :=
      continuousOn_const
    let ha_pos : 0 < a := (rteInvertibilityThreshold_pos A d N).trans_le ha
    let W₁ : SemiDiscreteH1 N n m a b := 0
    let W₂ : SemiDiscreteH1 N n m a b := fun _ _ ↦ W1p.const 1
    W₁ ≠ W₂ ∧ 0 < semiDiscreteH1Norm hm h W₂ ∧
      rteSemiDiscreteResidual n m A a b d N hm hn hA ha_pos hab hd 0 hμ K hK h W₁ = 0 ∧
      rteSemiDiscreteResidual n m A a b d N hm hn hA ha_pos hab hd 0 hμ K hK h W₂ = 0 ∧
      rteReconstructCoeff n m A a b d N hm hn hA.le ha_pos hab hd 0 hμ K hK.continuousOn h W₁ =
        0 ∧
      rteReconstructCoeff n m A a b d N hm hn hA.le ha_pos hab hd 0 hμ K hK.continuousOn h W₂ =
        0 := by
  intro hμ ha_pos W₁ W₂
  have hdy₂ : semiDiscreteDerivY hm W₂ = 0 := by
    apply PiLp.ext; intro j; apply PiLp.ext; intro s
    rw [semiDiscreteDerivY_apply, PiLp.zero_apply, PiLp.zero_apply]
    exact W1p.gradient_const (1 : ℝ)
  have hdx₂ : ∀ i : Fin n, semiDiscreteDiffX hm h i W₂ = 0 := by
    intro i; apply PiLp.ext; intro j; apply PiLp.ext; intro s
    rw [semiDiscreteDiffX_apply, PiLp.zero_apply, PiLp.zero_apply]
    dsimp only [W₂]
    rw [sub_self, smul_zero]
  have hnorm_pos : 0 < semiDiscreteH1Norm hm h W₂ := by
    let j₀ : InteriorGridIndex n m := fun _ ↦ ⟨0, by omega⟩
    let s₀ : Fin N := ⟨0, by omega⟩
    have hconst_sq : ‖W1p.value (W1p.const (1 : ℝ) : W1p volume (rteIntervalOpen a b) 2)‖ ^ 2 =
        b - a := by
      have hsq := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
        (W1p.const (1 : ℝ) : W1p volume (rteIntervalOpen a b) 2)
      rw [W1p.gradient_const, norm_zero, zero_pow two_ne_zero, add_zero,
        W1p.norm_const_Ioo hab.le 1, abs_one, one_mul, Real.sq_sqrt (sub_nonneg.mpr hab.le)] at hsq
      exact hsq.symm
    have hval_ge : b - a ≤ ‖semiDiscreteValue hm W₂‖ ^ 2 := by
      rw [norm_sq_eq_sum]
      refine le_trans ?_ (Finset.single_le_sum (f := fun j ↦ ∑ s, ‖semiDiscreteValue hm W₂ j s‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀))
      refine le_trans ?_ (Finset.single_le_sum (f := fun s ↦ ‖semiDiscreteValue hm W₂ j₀ s‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s₀))
      rw [semiDiscreteValue_apply]; exact hconst_sq.ge
    have hsq_pos : 0 < semiDiscreteH1Norm hm h W₂ ^ 2 := by
      rw [semiDiscreteH1Norm_sq, semiDiscreteH1NormSq_def]
      have hdx_nn : 0 ≤ ∑ k : Fin n, ‖semiDiscreteDiffX hm h k W₂‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith [sub_pos.mpr hab, sq_nonneg ‖semiDiscreteDerivY hm W₂‖]
    exact lt_of_pow_lt_pow_left₀ 2 (semiDiscreteH1Norm_nonneg hm h W₂)
      (by simpa [zero_pow two_ne_zero] using hsq_pos)
  have hne : W₁ ≠ W₂ := fun heq ↦ by
    have h0 : semiDiscreteH1Norm hm h W₂ = 0 := by rw [← heq, semiDiscreteH1Norm_zero]
    linarith
  have hres₁ : rteSemiDiscreteResidual n m A a b d N hm hn hA ha_pos hab hd 0 hμ K hK h W₁ = 0 := by
    rw [rteSemiDiscreteResidual_def, map_zero, rteSemiDiscreteNonlinOp_zero_mu, add_zero]
  have hres₂ : rteSemiDiscreteResidual n m A a b d N hm hn hA ha_pos hab hd 0 hμ K hK h W₂ = 0 := by
    rw [rteSemiDiscreteResidual_def, rteSemiDiscreteLinOp_apply, hdy₂, map_zero, zero_add,
      Finset.sum_eq_zero fun i _ ↦ by rw [hdx₂ i, map_zero],
      rteSemiDiscreteNonlinOp_zero_mu, add_zero]
  have ha_eq_zero : ∀ W : SemiDiscreteH1 N n m a b,
      semiDiscreteDerivY hm W = 0 → (∀ i : Fin n, semiDiscreteDiffX hm h i W = 0) →
      rteReconstructCoeff n m A a b d N hm hn hA.le ha_pos hab hd 0 hμ K hK.continuousOn h W =
        0 := by
    intro W hdy hdx
    apply PiLp.ext; intro j; apply PiLp.ext; intro s; apply Lp.ext
    have hdy_ae : ∀ r : Fin N,
        (semiDiscreteDerivY hm W j r : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] 0 := fun r ↦ by
      have h0 : semiDiscreteDerivY hm W j r = 0 := by rw [hdy, PiLp.zero_apply, PiLp.zero_apply]
      rw [h0]; exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))
    have hdx_ae : ∀ i : Fin n, ∀ r : Fin N,
        (semiDiscreteDiffX hm h i W j r : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] 0 := fun i r ↦ by
      have h0 : semiDiscreteDiffX hm h i W j r = 0 := by
        rw [hdx i, PiLp.zero_apply, PiLp.zero_apply]
      rw [h0]; exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))
    filter_upwards [rteReconstructCoeff_apply_ae_of_zero_mu hm hn hA.le ha_pos hab hd hμ K
        hK.continuousOn h W j s,
      eventually_all.mpr hdy_ae,
      eventually_all.mpr fun i ↦ eventually_all.mpr (hdx_ae i),
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with y hy hdy_y hdx_y hzero
    have hcongr : ∀ α, rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α (Fin.last n) *
          rteModalExpansion d (fun r ↦ (semiDiscreteDerivY hm W j r : ℝ → ℝ) y) α +
        ∑ i : Fin n, rteRayDir n (rteGridPoint A (interiorToFullGrid hm j) y) α i.castSucc *
          rteModalExpansion d (fun r ↦ (semiDiscreteDiffX hm h i W j r : ℝ → ℝ) y) α = 0 :=
      fun α ↦ by
        have hm1 : rteModalExpansion d (fun r ↦ (semiDiscreteDerivY hm W j r : ℝ → ℝ) y) α =
            0 := by
          rw [rteModalExpansion_apply]
          exact Finset.sum_eq_zero fun r _ ↦ by rw [hdy_y r, Pi.zero_apply, zero_mul]
        have hm2 : ∀ i : Fin n, rteModalExpansion d
            (fun r ↦ (semiDiscreteDiffX hm h i W j r : ℝ → ℝ) y) α = 0 := fun i ↦ by
          rw [rteModalExpansion_apply]
          exact Finset.sum_eq_zero fun r _ ↦ by rw [hdx_y i r, Pi.zero_apply, zero_mul]
        simp only [hm1, hm2, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hy, PiLp.zero_apply, PiLp.zero_apply, hzero, Pi.zero_apply]
    simp_rw [hcongr]
    rw [intervalIntegral.integral_zero, mul_zero]
  refine ⟨hne, hnorm_pos, hres₁, hres₂, ha_eq_zero W₁ (map_zero _) (fun _ ↦ map_zero _),
    ha_eq_zero W₂ hdy₂ hdx₂⟩

end Counterexample43

/-! ### Section 2: Counterexample to Unscaled `(4.22)` without `C_a` -/

section Counterexample422

private def j0_1_2 : InteriorGridIndex 1 2 := fun _ ↦ 0

private lemma eq_j0_1_2 (j : InteriorGridIndex 1 2) : j = j0_1_2 := by
  funext i; rw [Fin.eq_zero i]; exact Fin.eq_zero (j 0)

private lemma sum_interior_1_2 (f : InteriorGridIndex 1 2 → ℝ) :
    ∑ j : InteriorGridIndex 1 2, f j = f j0_1_2 :=
  Finset.sum_eq_single j0_1_2 (fun j _ hj ↦ absurd (eq_j0_1_2 j) hj) (by simp)

private lemma rteSemiDiscreteNonlinDerivOp_zero_mu {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (hμ : ContinuousOn (0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h : ℝ) (W : SemiDiscreteH1 N n m a b) :
    rteSemiDiscreteNonlinDerivOp n m A a b d N hm hn hA ha hab hd 0 hμ K hK h W = 0 := by
  apply ContinuousLinearMap.ext; intro u; apply PiLp.ext; intro j; apply PiLp.ext; intro k
  apply Lp.ext
  filter_upwards [rteSemiDiscreteNonlinDerivOp_apply_ae hm hn hA ha hab hd hμ hK h W u j k,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with y hy h0
  rw [hy, zero_apply, PiLp.zero_apply, PiLp.zero_apply, h0, Pi.zero_apply,
    rteNonlinearReactionDeriv_apply]
  simp only [Pi.zero_apply, neg_zero, zero_mul, Finset.sum_const_zero]

private lemma exists_hat_unit_H10_1_2 {a c : ℝ} (hac : a ≤ c) (hca : c + 1 / 16 ≤ a + 1) :
    ∃ u : SemiDiscreteH10 1 1 2 a (a + 1) 2,
      ‖u‖ = 1 ∧ ‖u.derivY‖ ^ 2 = 3072 / 3073 ∧
      ∀ᵐ y ∂volume.restrict (Ioo a (a + 1)), y ∉ Ioo c (c + 1 / 16) →
        (u.derivY j0_1_2 0 : ℝ → ℝ) y = 0 := by
  have hab : a < a + 1 := lt_add_one a
  have h1 : c < c + 1 / 32 := by linarith
  have h2 : c + 1 / 32 < c + 1 / 16 := by linarith
  have hsub : rteIntervalOpen c (c + 1 / 16) ≤ rteIntervalOpen a (a + 1) := by
    intro y hy; exact ⟨hac.trans_lt hy.1, hy.2.trans_le hca⟩
  let φ := W1p.intervalHatW1p0 h1 h2
  let φ₀ : W1p0 volume (rteIntervalOpen c (c + 1 / 16)) 2 :=
    ⟨φ, W1p.intervalHatW1p0_mem h1 h2⟩
  let ψ : W1p0 volume (rteIntervalOpen a (a + 1)) 2 := W1p0.extendByZeroL hsub φ₀
  let u_raw : SemiDiscreteH10 1 1 2 a (a + 1) 2 := ⟨fun _ _ ↦ ψ⟩
  have hval_sq : ‖W1p.value (ψ : W1p volume (rteIntervalOpen a (a + 1)) 2)‖ ^ 2 = 1 / 48 := by
    rw [W1p0.norm_value_extendByZeroL, ← W1p.integral_value_sq_eq_norm_value_sq φ]
    have hcongr : (fun y ↦ (W1p.value φ y) ^ 2) =ᵐ[volume.restrict (Ioo c (c + 1 / 16))]
        fun y ↦ (W1p.intervalHat c (c + 1 / 16) (c + 1 / 32) y) ^ 2 := by
      filter_upwards [W1p.value_intervalHatW1p0_ae h1 h2] with y hy; rw [hy]
    change ∫ y in Ioo c (c + 1 / 16), (W1p.value φ y) ^ 2 = 1 / 48
    rw [integral_congr_ae hcongr, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith), W1p.integral_intervalHat_sq h1 h2]
    norm_num
  have hgrad_sq : ‖W1p.gradient (ψ : W1p volume (rteIntervalOpen a (a + 1)) 2)‖ ^ 2 = 64 := by
    rw [W1p0.norm_gradient_extendByZeroL, ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq φ]
    have hnorm_sq : (fun y ↦ ‖W1p.gradient φ y‖ ^ 2) = fun y ↦ (W1p.gradient φ y) ^ 2 :=
      funext fun y ↦ by rw [Real.norm_eq_abs, sq_abs]
    change ∫ y in Ioo c (c + 1 / 16), ‖W1p.gradient φ y‖ ^ 2 = 64
    rw [hnorm_sq, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith),
      W1p.integral_gradient_intervalHatW1p0_sq h1 h2]
    norm_num
  have hur_val_sq : ‖u_raw.value‖ ^ 2 = 1 / 48 := by
    rw [norm_sq_eq_sum, sum_interior_1_2, Fin.sum_univ_one]; exact hval_sq
  have hur_der_sq : ‖u_raw.derivY‖ ^ 2 = 64 := by
    rw [norm_sq_eq_sum, sum_interior_1_2, Fin.sum_univ_one]; exact hgrad_sq
  have hur_sq : ‖u_raw‖ ^ 2 = 3073 / 48 := by
    rw [u_raw.norm_sq_eq, hur_val_sq, hur_der_sq]
    have hdx0 : ∑ k : Fin 1, ‖u_raw.diffX k‖ ^ 2 = 0 := by simp [diffX_eq_zero_of_m_eq_two u_raw]
    linarith
  have hur_pos : 0 < ‖u_raw‖ := by
    have hsq_pos : (0 : ℝ) < ‖u_raw‖ ^ 2 := by rw [hur_sq]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by simpa [zero_pow two_ne_zero] using hsq_pos)
  let u : SemiDiscreteH10 1 1 2 a (a + 1) 2 := ‖u_raw‖⁻¹ • u_raw
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hur_pos.ne']
  have hu_der : ‖u.derivY‖ ^ 2 = 3072 / 3073 := by
    dsimp [u]
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_pow,
      inv_pow, hur_sq, hur_der_sq]
    norm_num
  have hu_supp : ∀ᵐ y ∂volume.restrict (Ioo a (a + 1)), y ∉ Ioo c (c + 1 / 16) →
      (u.derivY j0_1_2 0 : ℝ → ℝ) y = 0 := by
    let g : Lp ℝ 2 (volume.restrict (Ioo a (a + 1))) :=
      extendByZeroLpₗᵢ ℝ volume (measurableSet_Ioo (α := ℝ)).nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hsub) (W1p.gradient φ)
    have heq : u.derivY j0_1_2 0 = ‖u_raw‖⁻¹ • g := by
      have h1 : u.derivY = ‖u_raw‖⁻¹ • u_raw.derivY := SemiDiscreteH10.derivY.map_smul _ _
      rw [h1, PiLp.smul_apply, PiLp.smul_apply, SemiDiscreteH10.derivY_apply]
      change ‖u_raw‖⁻¹ • W1p.gradient (ψ : W1p volume (rteIntervalOpen a (a + 1)) 2) = _
      dsimp only [ψ, g]; rw [W1p0.gradient_extendByZeroL]
    rw [heq]
    filter_upwards [Lp.coeFn_smul (‖u_raw‖⁻¹) g,
      ae_extendByZeroLpₗᵢ_eq_zero_of_notMem ℝ (measurableSet_Ioo (α := ℝ)).nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hsub) (W1p.gradient φ)] with y hy hzero hnot
    have hnot' : y ∉ (rteIntervalOpen c (c + 1 / 16) : Set ℝ) := hnot
    rw [hy, Pi.smul_apply, smul_eq_mul, hzero hnot', mul_zero]
  exact ⟨u, hu_norm, hu_der, hu_supp⟩

private lemma principal_matrix_entry_bounds_1_2 {d a : ℝ} (hd : 0 < d) (ha0 : 0 < a)
    (ha100 : 100 * rteGalerkinMatrixBound 2 d 1 ≤ a) (x : EuclideanSpace ℝ (Fin 2))
    (hx : x ∈ rteClosedPrism 1 2 a (a + 1)) :
    99 / 100 ≤ rtePrincipalMatrix 1 d 1 x 0 0 ∧ rtePrincipalMatrix 1 d 1 x 0 0 ≤ 101 / 100 := by
  have hbnd : |rteGalerkinMatrixY 1 d 1 x 0 0| ≤ 1 / 100 := by
    refine (abs_rteGalerkinMatrixY_le (by norm_num) ha0 hd hx 0 0).trans ?_
    rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
  have hmem := abs_le.mp hbnd
  rw [rtePrincipalMatrix_apply, klibanovDerivMatrix_apply_diag hd 0]
  exact ⟨by linarith, by linarith⟩

private lemma inner_costGrad_bounds_1_2 {d a : ℝ} (hd : 0 < d)
    (ha : rteInvertibilityThreshold 2 d 1 ≤ a)
    {K : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism 1 2 a (a + 1) ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (lam : ℝ)
    (u : SemiDiscreteH10 1 1 2 a (a + 1) 2) :
    let hμ : ContinuousOn (0 : EuclideanSpace ℝ (Fin 2) → ℝ) (rteClosedPrism 1 2 a (a + 1)) :=
      continuousOn_const
    let ha_pos : 0 < a := (rteInvertibilityThreshold_pos 2 d 1).trans_le ha
    let hab : a < a + 1 := lt_add_one a
    let gradJ := rteCostGrad 1 2 2 a (a + 1) d 1 (by norm_num) (by norm_num) (by norm_num)
      ha_pos hab hd 0 hμ K hK 2 lam
    ⟪gradJ (u.toH1 (by norm_num)), u⟫_ℝ =
      2 * ‖carlemanWeightL2 a (a + 1) lam (rteMatrixMulL2 (A := 2) (by norm_num) (by norm_num)
        (rtePrincipalMatrix 1 d 1) (continuousOn_rtePrincipalMatrix d 1 (by norm_num) ha_pos)
        u.derivY)‖ ^ 2 := by
  intro hμ ha_pos hab gradJ
  dsimp only [gradJ]
  rw [inner_rteCostGrad, rteSemiDiscreteResidual_def, rteSemiDiscreteLinOp_apply,
    rteSemiDiscreteNonlinOp_zero_mu, add_zero, rteSemiDiscreteFullLinDerivOp_apply,
    rteSemiDiscreteLinOpH10_apply, rteSemiDiscreteLinOp_apply,
    rteSemiDiscreteNonlinDerivOp_zero_mu, zero_apply, add_zero,
    ← u.derivY_eq_semiDiscreteDerivY (by norm_num)]
  simp_rw [← u.diffX_eq_semiDiscreteDiffX (by norm_num), diffX_eq_zero_of_m_eq_two u, map_zero]
  rw [Finset.sum_const_zero, add_zero, real_inner_self_eq_norm_sq]

private lemma exp_seven_fourths_ge_five : 5 ≤ Real.exp (7 / 4 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 4) 5
  have hsum : (5 : ℝ) ≤ ∑ i ∈ Finset.range 5, (7 / 4 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact hsum.trans h

private lemma cw_norm_sq_upper_of_supp {d a : ℝ} (hd : 0 < d)
    (ha : rteInvertibilityThreshold 2 d 1 ≤ a) (ha100 : 100 * rteGalerkinMatrixBound 2 d 1 ≤ a)
    (lam : ℝ) (hlam : 0 ≤ lam) (u : SemiDiscreteH10 1 1 2 a (a + 1) 2)
    (hsupp : ∀ᵐ y ∂volume.restrict (Ioo a (a + 1)), y ∉ Ioo a (a + 1 / 16) →
      (u.derivY j0_1_2 0 : ℝ → ℝ) y = 0) :
    let ha_pos : 0 < a := (rteInvertibilityThreshold_pos 2 d 1).trans_le ha
    let Q := carlemanWeightL2 a (a + 1) lam (rteMatrixMulL2 (A := 2) (by norm_num) (by norm_num)
      (rtePrincipalMatrix 1 d 1) (continuousOn_rtePrincipalMatrix d 1 (by norm_num) ha_pos)
      u.derivY)
    ‖Q‖ ^ 2 ≤ (101 / 100) ^ 2 * Real.exp (2 * lam * (a + 1 / 16)) * ‖u.derivY‖ ^ 2 := by
  intro ha_pos Q
  rw [norm_sq_eq_sum_integral, sum_interior_1_2, Fin.sum_univ_one,
    norm_sq_eq_sum_integral, sum_interior_1_2, Fin.sum_univ_one, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
    (((Lp.memLp (u.derivY j0_1_2 0)).integrable_sq).const_mul _) ?_
  filter_upwards [carlemanWeightL2_apply_ae a (a + 1) lam _ j0_1_2 (0 : Fin 1),
    rteMatrixMulL2_apply_ae (A := 2) (by norm_num) (by norm_num) (rtePrincipalMatrix 1 d 1)
      (continuousOn_rtePrincipalMatrix d 1 (by norm_num) ha_pos) u.derivY j0_1_2 0,
    hsupp, ae_restrict_mem measurableSet_Ioo] with y hcw hmul hy0 hyI
  rw [hcw, hmul, Fin.sum_univ_one]
  by_cases hy_in : y ∈ Ioo a (a + 1 / 16)
  · have hD := principal_matrix_entry_bounds_1_2 hd ha_pos ha100 _
      (rteGridPoint_mem_rteClosedPrism (by norm_num)
        (interiorToFullGrid (by norm_num : 2 ≤ 2) j0_1_2) (Ioo_subset_Icc_self hyI))
    have hD_sq : (rtePrincipalMatrix 1 d 1 (rteGridPoint 2 (interiorToFullGrid (by norm_num)
        j0_1_2) y) 0 0) ^ 2 ≤ (101 / 100) ^ 2 :=
      pow_le_pow_left₀ (by linarith [hD.1]) hD.2 2
    have hexp : Real.exp (lam * y) ^ 2 ≤ Real.exp (2 * lam * (a + 1 / 16)) := by
      rw [← Real.exp_nat_mul]; push_cast
      exact Real.exp_le_exp.mpr (by nlinarith [hy_in.2])
    rw [mul_pow, mul_pow]
    calc Real.exp (lam * y) ^ 2 *
          ((rtePrincipalMatrix 1 d 1 _ 0 0) ^ 2 * (u.derivY j0_1_2 0 y) ^ 2)
        ≤ Real.exp (2 * lam * (a + 1 / 16)) * ((101 / 100) ^ 2 * (u.derivY j0_1_2 0 y) ^ 2) :=
          mul_le_mul hexp (mul_le_mul_of_nonneg_right hD_sq (sq_nonneg _)) (by positivity)
            (Real.exp_pos _).le
      _ = (101 / 100) ^ 2 * Real.exp (2 * lam * (a + 1 / 16)) * (u.derivY j0_1_2 0 y) ^ 2 := by
          ring
  · rw [hy0 hy_in, mul_zero, mul_zero, zero_pow two_ne_zero, mul_zero]

private lemma cw_norm_sq_lower_of_supp {d a : ℝ} (hd : 0 < d)
    (ha : rteInvertibilityThreshold 2 d 1 ≤ a) (ha100 : 100 * rteGalerkinMatrixBound 2 d 1 ≤ a)
    (lam : ℝ) (hlam : 0 ≤ lam) (u : SemiDiscreteH10 1 1 2 a (a + 1) 2)
    (hsupp : ∀ᵐ y ∂volume.restrict (Ioo a (a + 1)), y ∉ Ioo (a + 15 / 16) (a + 1) →
      (u.derivY j0_1_2 0 : ℝ → ℝ) y = 0) :
    let ha_pos : 0 < a := (rteInvertibilityThreshold_pos 2 d 1).trans_le ha
    let Q := carlemanWeightL2 a (a + 1) lam (rteMatrixMulL2 (A := 2) (by norm_num) (by norm_num)
      (rtePrincipalMatrix 1 d 1) (continuousOn_rtePrincipalMatrix d 1 (by norm_num) ha_pos)
      u.derivY)
    (99 / 100) ^ 2 * Real.exp (2 * lam * (a + 15 / 16)) * ‖u.derivY‖ ^ 2 ≤ ‖Q‖ ^ 2 := by
  intro ha_pos Q
  rw [norm_sq_eq_sum_integral, sum_interior_1_2, Fin.sum_univ_one,
    norm_sq_eq_sum_integral, sum_interior_1_2, Fin.sum_univ_one, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
    (Lp.memLp (Q j0_1_2 0)).integrable_sq ?_
  filter_upwards [carlemanWeightL2_apply_ae a (a + 1) lam _ j0_1_2 (0 : Fin 1),
    rteMatrixMulL2_apply_ae (A := 2) (by norm_num) (by norm_num) (rtePrincipalMatrix 1 d 1)
      (continuousOn_rtePrincipalMatrix d 1 (by norm_num) ha_pos) u.derivY j0_1_2 0,
    hsupp, ae_restrict_mem measurableSet_Ioo] with y hcw hmul hy0 hyI
  rw [hcw, hmul, Fin.sum_univ_one]
  by_cases hy_in : y ∈ Ioo (a + 15 / 16) (a + 1)
  · have hD := principal_matrix_entry_bounds_1_2 hd ha_pos ha100 _
      (rteGridPoint_mem_rteClosedPrism (by norm_num)
        (interiorToFullGrid (by norm_num : 2 ≤ 2) j0_1_2) (Ioo_subset_Icc_self hyI))
    have hD_sq : (99 / 100 : ℝ) ^ 2 ≤ (rtePrincipalMatrix 1 d 1
        (rteGridPoint 2 (interiorToFullGrid (by norm_num) j0_1_2) y) 0 0) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hD.1 2
    have hexp : Real.exp (2 * lam * (a + 15 / 16)) ≤ Real.exp (lam * y) ^ 2 := by
      rw [← Real.exp_nat_mul]; push_cast
      exact Real.exp_le_exp.mpr (by nlinarith [hy_in.1])
    rw [mul_pow, mul_pow]
    calc (99 / 100) ^ 2 * Real.exp (2 * lam * (a + 15 / 16)) * (u.derivY j0_1_2 0 y) ^ 2
        = Real.exp (2 * lam * (a + 15 / 16)) * ((99 / 100) ^ 2 * (u.derivY j0_1_2 0 y) ^ 2) := by
          ring
      _ ≤ Real.exp (lam * y) ^ 2 *
          ((rtePrincipalMatrix 1 d 1 _ 0 0) ^ 2 * (u.derivY j0_1_2 0 y) ^ 2) :=
          mul_le_mul hexp (mul_le_mul_of_nonneg_right hD_sq (sq_nonneg _)) (by positivity)
            (sq_nonneg _)
  · rw [hy0 hy_in, mul_zero, mul_zero, zero_pow two_ne_zero, mul_zero]

private lemma cw_norm_sq_pos_of_deriv_pos {d a : ℝ} (hd : 0 < d)
    (ha : rteInvertibilityThreshold 2 d 1 ≤ a) (ha100 : 100 * rteGalerkinMatrixBound 2 d 1 ≤ a)
    (lam : ℝ) (hlam : 0 ≤ lam) (u : SemiDiscreteH10 1 1 2 a (a + 1) 2)
    (hu : 0 < ‖u.derivY‖ ^ 2) :
    let ha_pos : 0 < a := (rteInvertibilityThreshold_pos 2 d 1).trans_le ha
    let Q := carlemanWeightL2 a (a + 1) lam (rteMatrixMulL2 (A := 2) (by norm_num) (by norm_num)
      (rtePrincipalMatrix 1 d 1) (continuousOn_rtePrincipalMatrix d 1 (by norm_num) ha_pos)
      u.derivY)
    0 < ‖Q‖ ^ 2 := by
  intro ha_pos Q
  have hge : (99 / 100 : ℝ) ^ 2 * Real.exp (2 * lam * a) * ‖u.derivY‖ ^ 2 ≤ ‖Q‖ ^ 2 := by
    rw [norm_sq_eq_sum_integral, sum_interior_1_2, Fin.sum_univ_one,
      norm_sq_eq_sum_integral, sum_interior_1_2, Fin.sum_univ_one, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
      (Lp.memLp (Q j0_1_2 0)).integrable_sq ?_
    filter_upwards [carlemanWeightL2_apply_ae a (a + 1) lam _ j0_1_2 (0 : Fin 1),
      rteMatrixMulL2_apply_ae (A := 2) (by norm_num) (by norm_num) (rtePrincipalMatrix 1 d 1)
        (continuousOn_rtePrincipalMatrix d 1 (by norm_num) ha_pos) u.derivY j0_1_2 0,
      ae_restrict_mem measurableSet_Ioo] with y hcw hmul hyI
    rw [hcw, hmul, Fin.sum_univ_one, mul_pow, mul_pow]
    have hD := principal_matrix_entry_bounds_1_2 hd ha_pos ha100 _
      (rteGridPoint_mem_rteClosedPrism (by norm_num)
        (interiorToFullGrid (by norm_num : 2 ≤ 2) j0_1_2) (Ioo_subset_Icc_self hyI))
    have hD_sq : (99 / 100 : ℝ) ^ 2 ≤ (rtePrincipalMatrix 1 d 1
        (rteGridPoint 2 (interiorToFullGrid (by norm_num) j0_1_2) y) 0 0) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hD.1 2
    have hexp : Real.exp (2 * lam * a) ≤ Real.exp (lam * y) ^ 2 := by
      rw [← Real.exp_nat_mul]; push_cast; exact Real.exp_le_exp.mpr (by nlinarith [hyI.1])
    calc (99 / 100) ^ 2 * Real.exp (2 * lam * a) * (u.derivY j0_1_2 0 y) ^ 2
        = Real.exp (2 * lam * a) * ((99 / 100) ^ 2 * (u.derivY j0_1_2 0 y) ^ 2) := by ring
      _ ≤ Real.exp (lam * y) ^ 2 *
          ((rtePrincipalMatrix 1 d 1 _ 0 0) ^ 2 * (u.derivY j0_1_2 0 y) ^ 2) :=
          mul_le_mul hexp (mul_le_mul_of_nonneg_right hD_sq (sq_nonneg _)) (by positivity)
            (sq_nonneg _)
  exact lt_of_lt_of_le (by positivity) hge

private lemma exists_large_grad_step_unit_1_2 {d a : ℝ} (hd : 0 < d)
    (ha : rteInvertibilityThreshold 2 d 1 ≤ a) (ha100 : 100 * rteGalerkinMatrixBound 2 d 1 ≤ a)
    {K : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism 1 2 a (a + 1) ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    {lam γ : ℝ} (hlam : 1 ≤ lam) (hγ : 0 < γ) :
    let hμ : ContinuousOn (0 : EuclideanSpace ℝ (Fin 2) → ℝ) (rteClosedPrism 1 2 a (a + 1)) :=
      continuousOn_const
    let ha_pos : 0 < a := (rteInvertibilityThreshold_pos 2 d 1).trans_le ha
    let gradJ := rteCostGrad 1 2 2 a (a + 1) d 1 (by norm_num) (by norm_num) (by norm_num)
      ha_pos (lt_add_one a) hd 0 hμ K hK 2 lam
    ∃ u : SemiDiscreteH10 1 1 2 a (a + 1) 2, ‖u‖ = 1 ∧
      1 / 2 ≤ |1 - γ * ⟪gradJ (u.toH1 (by norm_num)), u⟫_ℝ| := by
  intro hμ ha_pos gradJ
  obtain ⟨u₁, hu₁_norm, hu₁_der, hu₁_supp⟩ :=
    exists_hat_unit_H10_1_2 (a := a) (c := a) le_rfl (by linarith)
  obtain ⟨u₂, hu₂_norm, hu₂_der, hu₂_supp⟩ :=
    exists_hat_unit_H10_1_2 (a := a) (c := a + 15 / 16) (by linarith) (by linarith)
  let r₁ : ℝ := ⟪gradJ (u₁.toH1 (by norm_num)), u₁⟫_ℝ
  let r₂ : ℝ := ⟪gradJ (u₂.toH1 (by norm_num)), u₂⟫_ℝ
  have hr₁_eq := inner_costGrad_bounds_1_2 hd ha hK lam u₁
  have hr₂_eq := inner_costGrad_bounds_1_2 hd ha hK lam u₂
  have hr₁_le : r₁ ≤ 2 * (101 / 100) ^ 2 * Real.exp (2 * lam * (a + 1 / 16)) := by
    dsimp [r₁]; rw [hr₁_eq]
    have hup := cw_norm_sq_upper_of_supp hd ha ha100 lam (by linarith) u₁ hu₁_supp
    have hup' : ‖carlemanWeightL2 a (a + 1) lam (rteMatrixMulL2 (A := 2) (by norm_num)
        (by norm_num) (rtePrincipalMatrix 1 d 1)
        (continuousOn_rtePrincipalMatrix d 1 (by norm_num) ha_pos) u₁.derivY)‖ ^ 2 ≤
        (101 / 100) ^ 2 * Real.exp (2 * lam * (a + 1 / 16)) := by
      refine hup.trans ?_; rw [hu₁_der]
      exact mul_le_of_le_one_right (by positivity) (by norm_num)
    linarith
  have hr₂_ge : 2 * (99 / 100) ^ 2 * (3072 / 3073) * Real.exp (2 * lam * (a + 15 / 16)) ≤ r₂ := by
    dsimp [r₂]; rw [hr₂_eq]
    have hu₂_supp' : ∀ᵐ y ∂volume.restrict (Ioo a (a + 1)), y ∉ Ioo (a + 15 / 16) (a + 1) →
        (u₂.derivY j0_1_2 0 : ℝ → ℝ) y = 0 := by
      filter_upwards [hu₂_supp] with y hy hnot
      exact hy fun hmem ↦ hnot ⟨hmem.1, by linarith [hmem.2]⟩
    have hlo := cw_norm_sq_lower_of_supp hd ha ha100 lam (by linarith) u₂ hu₂_supp'
    rw [hu₂_der] at hlo
    linarith
  have hexp_ratio : 5 * Real.exp (2 * lam * (a + 1 / 16)) ≤ Real.exp (2 * lam * (a + 15 / 16)) := by
    have hsplit : Real.exp (2 * lam * (a + 15 / 16)) =
        Real.exp (7 / 4 * lam) * Real.exp (2 * lam * (a + 1 / 16)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right
      (exp_seven_fourths_ge_five.trans (Real.exp_le_exp.mpr (by linarith))) (Real.exp_pos _).le
  have hr₂_ge_4r₁ : 4 * r₁ ≤ r₂ := by
    have h1 : 4 * r₁ ≤ 8 * (101 / 100) ^ 2 * Real.exp (2 * lam * (a + 1 / 16)) := by linarith
    have h2 : 8 * (101 / 100) ^ 2 * Real.exp (2 * lam * (a + 1 / 16)) ≤
        2 * (99 / 100) ^ 2 * (3072 / 3073) * (5 * Real.exp (2 * lam * (a + 1 / 16))) := by
      have hc : (8 * (101 / 100 : ℝ) ^ 2) ≤ 2 * (99 / 100) ^ 2 * (3072 / 3073) * 5 := by norm_num
      have hmul := mul_le_mul_of_nonneg_right hc (Real.exp_pos (2 * lam * (a + 1 / 16))).le
      linarith
    have h3 : 2 * (99 / 100) ^ 2 * (3072 / 3073) * (5 * Real.exp (2 * lam * (a + 1 / 16))) ≤
        2 * (99 / 100) ^ 2 * (3072 / 3073) * Real.exp (2 * lam * (a + 15 / 16)) :=
      mul_le_mul_of_nonneg_left hexp_ratio (by positivity)
    linarith
  by_cases hcase : γ * r₁ ≤ 1 / 2
  · refine ⟨u₁, hu₁_norm, ?_⟩
    change 1 / 2 ≤ |1 - γ * r₁|
    rw [abs_of_nonneg (by linarith)]; linarith
  · refine ⟨u₂, hu₂_norm, ?_⟩
    change 1 / 2 ≤ |1 - γ * r₂|
    have hgr : 1 / 2 < γ * r₁ := lt_of_not_ge hcase
    have hgr2 : 2 < γ * r₂ := by nlinarith
    rw [abs_of_neg (by linarith)]; linarith

private lemma not_theorem4_5_unscaled_4_22_of_params {d a : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hd_ge' : 4 * Real.sqrt 2 ≤
      (Real.sqrt ((1 : ℝ) + 4))⁻¹ * (Real.exp (-2 * d) / Real.sqrt (2 * d)))
    (ha : rteInvertibilityThreshold 2 d 1 ≤ a) (ha3 : 3 ≤ a)
    (ha100 : 100 * rteGalerkinMatrixBound 2 d 1 ≤ a) :
    let hab : a < a + 1 := lt_add_one a
    let μs : EuclideanSpace ℝ (Fin 2) → ℝ := 0
    let hμ : ContinuousOn μs (rteClosedPrism 1 2 a (a + 1)) := continuousOn_const
    let K : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ :=
      fun _ α β ↦ henyeyGreensteinKernel d 0 α β
    let hK : ContDiffOn ℝ 2
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
        (rteClosedPrism 1 2 a (a + 1) ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)) :=
      ((contDiff_henyeyGreensteinKernel (n := 1) (d := d) (g := 0) (by norm_num)).contDiffOn).of_le
        (by simp)
    let P : SemiDiscreteBoundaryTrace 1 1 2 a (a + 1) := 0
    let Wstar : SemiDiscreteH1 1 1 2 a (a + 1) := 0
    let W_min : SemiDiscreteH1 1 1 2 a (a + 1) := 0
    let S : SemiDiscreteH1 1 1 2 a (a + 1) := 0
    let R : ℝ := 6
    let α : ℝ := 1
    IsSemiDiscreteRTESolution (by norm_num : 2 ≤ 2) (by norm_num : 1 ≤ 1)
      (by norm_num : (0 : ℝ) < 2) ((rteInvertibilityThreshold_pos 2 d 1).trans_le ha) hab hd
      μs hμ K hK 2 P Wstar ∧
    semiDiscreteH1Norm (by norm_num : 2 ≤ 2) 2 Wstar ≤ R / 3 - α ∧
    semiDiscreteTrace (by norm_num : 2 ≤ 2) hab S = P ∧
    (∀ lam : ℝ, ∀ W : SemiDiscreteH1 1 1 2 a (a + 1),
      rteCostFunctional 1 2 2 a (a + 1) d 1 (by norm_num) (by norm_num) (by norm_num)
        ((rteInvertibilityThreshold_pos 2 d 1).trans_le ha) hab hd μs hμ K hK 2 lam W_min ≤
      rteCostFunctional 1 2 2 a (a + 1) d 1 (by norm_num) (by norm_num) (by norm_num)
        ((rteInvertibilityThreshold_pos 2 d 1).trans_le ha) hab hd μs hμ K hK 2 lam W) ∧
    ∀ (C_acc : ℝ), 1 ≤ C_acc → ∀ (lam : ℝ), 1 ≤ lam → ∀ (γ : ℝ), 0 < γ →
      ∀ (θ : ℝ), θ ∈ Ioo (0 : ℝ) 1 →
      ∃ (δ : ℝ), 0 < δ ∧ C_acc * δ < α ∧
        semiDiscreteH1Norm (by norm_num : 2 ≤ 2) 2 (S - S) ≤ δ ∧
        ∃ W₀ ∈ semiDiscreteBall (by norm_num : 2 ≤ 2) hab 2 (R / 3) P,
          let W₁ := semiDiscreteGradIter (by norm_num : 2 ≤ 2)
            (rteCostGrad 1 2 2 a (a + 1) d 1 (by norm_num) (by norm_num) (by norm_num)
              ((rteInvertibilityThreshold_pos 2 d 1).trans_le ha) hab hd μs hμ K hK 2 lam)
            γ W₀ 1
          let a₁ := rteReconstructCoeff 1 2 2 a (a + 1) d 1 (by norm_num) (by norm_num)
            (by norm_num) ((rteInvertibilityThreshold_pos 2 d 1).trans_le ha) hab hd
            μs hμ K hK.continuousOn 2 W₁
          let astar := rteReconstructCoeff 1 2 2 a (a + 1) d 1 (by norm_num) (by norm_num)
            (by norm_num) ((rteInvertibilityThreshold_pos 2 d 1).trans_le ha) hab hd
            μs hμ K hK.continuousOn 2 Wstar
          C_acc * δ + θ ^ 1 * semiDiscreteH1Norm (by norm_num : 2 ≤ 2) 2 (W₀ - W_min) <
            ‖a₁ - astar‖ := by
  intro hab μs hμ K hK P Wstar W_min S R α
  have ha_pos : 0 < a := (rteInvertibilityThreshold_pos 2 d 1).trans_le ha
  have h43 := not_theorem4_3_without_boundary (n := 1) (m := 2) (N := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 2) hab hd ha 2 hK
  have hres0 : rteSemiDiscreteResidual 1 2 2 a (a + 1) d 1 (by norm_num) (by norm_num)
      (by norm_num) ha_pos hab hd 0 hμ K hK 2 0 = 0 := h43.2.2.1
  have ha0 : rteReconstructCoeff 1 2 2 a (a + 1) d 1 (by norm_num) (by norm_num) (by norm_num)
      ha_pos hab hd μs hμ K hK.continuousOn 2 Wstar = 0 := h43.2.2.2.2.1
  have hsol : IsSemiDiscreteRTESolution (by norm_num : 2 ≤ 2) (by norm_num : 1 ≤ 1)
      (by norm_num : (0 : ℝ) < 2) ha_pos hab hd μs hμ K hK 2 P Wstar :=
    (isSemiDiscreteRTESolution_iff (by norm_num) (by norm_num) (by norm_num) ha_pos hab hd μs hμ K
      hK 2 P Wstar).mpr ⟨hres0, map_zero _⟩
  have hWstar_norm : semiDiscreteH1Norm (by norm_num : 2 ≤ 2) 2 Wstar ≤ R / 3 - α := by
    dsimp [Wstar, R, α]; rw [semiDiscreteH1Norm_zero]; norm_num
  have hmin0 : ∀ lam : ℝ, ∀ W : SemiDiscreteH1 1 1 2 a (a + 1),
      rteCostFunctional 1 2 2 a (a + 1) d 1 (by norm_num) (by norm_num) (by norm_num) ha_pos hab
        hd μs hμ K hK 2 lam W_min ≤
      rteCostFunctional 1 2 2 a (a + 1) d 1 (by norm_num) (by norm_num) (by norm_num) ha_pos hab
        hd μs hμ K hK 2 lam W := fun lam W ↦ by
    have h0 : rteCostFunctional 1 2 2 a (a + 1) d 1 (by norm_num) (by norm_num) (by norm_num)
        ha_pos hab hd μs hμ K hK 2 lam W_min = 0 :=
      (rteCostFunctional_eq_zero_iff (by norm_num) (by norm_num) (by norm_num) ha_pos hab hd μs hμ
        K hK 2 lam 0).mpr hres0
    rw [h0]
    exact rteCostFunctional_nonneg (by norm_num) (by norm_num) (by norm_num) ha_pos hab hd μs hμ K
      hK 2 lam W
  have hlow_const :
      4 ≤ rteZeroMuLowerConst 1 2 d a (a + 1) / Real.sqrt ((a + 1 - a) ^ 2 + 1) := by
    have hge := rteZeroMuLowerConst_ge_of_le_one 1 (A := 2) (a := a) (by norm_num) hd hd1
      (by linarith [ha3])
    have hba : (a + 1 - a) ^ 2 + 1 = 2 := by ring
    rw [hba]
    have hge' : 4 * Real.sqrt 2 ≤ rteZeroMuLowerConst 1 2 d a (a + 1) :=
      hd_ge'.trans (by simpa using hge)
    exact (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr hge'
  refine ⟨hsol, hWstar_norm, map_zero _, hmin0, fun C_acc hC_acc lam hlam γ hγ θ hθ ↦ ?_⟩
  let δ : ℝ := 1 / (2 * C_acc)
  have hδ_pos : 0 < δ := by positivity
  have hCδ : C_acc * δ = 1 / 2 := by dsimp [δ]; field_simp [show C_acc ≠ 0 by linarith]
  obtain ⟨u, hu_norm, hu_step⟩ := exists_large_grad_step_unit_1_2 hd ha ha100 hK hlam hγ
  refine ⟨δ, hδ_pos, by linarith, by rw [sub_self, semiDiscreteH1Norm_zero]; exact hδ_pos.le,
    u.toH1 (by norm_num), ?_, ?_⟩
  · refine ⟨u.semiDiscreteTrace_toH1 (by norm_num) hab, ?_⟩
    rw [u.semiDiscreteH1Norm_toH1 (by norm_num), hu_norm]; dsimp [R]; norm_num
  · intro W₁ a₁ astar
    let gradJ := rteCostGrad 1 2 2 a (a + 1) d 1 (by norm_num) (by norm_num) (by norm_num)
      ha_pos hab hd 0 hμ K hK 2 lam
    let v₁ : SemiDiscreteH10 1 1 2 a (a + 1) 2 := u - γ • gradJ (u.toH1 (by norm_num))
    have hv₁_eq : v₁.toH1 (by norm_num) = W₁ := by
      dsimp only [W₁, v₁, gradJ]
      rw [semiDiscreteGradIter_succ, semiDiscreteGradIter_zero, map_sub, map_smul]
    have hv₁_norm : 1 / 2 ≤ ‖v₁‖ := by
      have hcs := abs_real_inner_le_norm v₁ u
      rw [hu_norm, mul_one] at hcs
      have hinner : ⟪v₁, u⟫_ℝ = 1 - γ * ⟪gradJ (u.toH1 (by norm_num)), u⟫_ℝ := by
        dsimp only [v₁]
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow]
      rw [← hinner] at hu_step
      exact hu_step.trans hcs
    have ha₁_ge : 2 ≤ ‖a₁ - astar‖ := by
      have ha_star0 : astar = 0 := ha0
      rw [ha_star0, sub_zero]
      have hlow := norm_rteReconstructCoeff_ge_H10_m_two (n := 1) (A := 2) (a := a) (b := a + 1)
        (d := d) (by norm_num) (by norm_num) ha_pos hab hd hμ K hK.continuousOn 2 v₁
      rw [hv₁_eq] at hlow
      change (rteZeroMuLowerConst 1 2 d a (a + 1) / Real.sqrt ((a + 1 - a) ^ 2 + 1)) * ‖v₁‖ ≤
        ‖a₁‖ at hlow
      have h4 : (2 : ℝ) ≤
          (rteZeroMuLowerConst 1 2 d a (a + 1) / Real.sqrt ((a + 1 - a) ^ 2 + 1)) * ‖v₁‖ :=
        calc (2 : ℝ) = 4 * (1 / 2) := by norm_num
          _ ≤ (rteZeroMuLowerConst 1 2 d a (a + 1) / Real.sqrt ((a + 1 - a) ^ 2 + 1)) * ‖v₁‖ :=
              mul_le_mul hlow_const hv₁_norm (by norm_num) (by linarith)
      exact h4.trans hlow
    have hW0_norm : semiDiscreteH1Norm (by norm_num : 2 ≤ 2) 2 (u.toH1 (by norm_num) - W_min) = 1 :=
      by dsimp only [W_min]; rw [sub_zero, u.semiDiscreteH1Norm_toH1 (by norm_num), hu_norm]
    have hrhs_lt : C_acc * δ + θ ^ 1 *
        semiDiscreteH1Norm (by norm_num : 2 ≤ 2) 2 (u.toH1 (by norm_num) - W_min) < 2 := by
      rw [hCδ, pow_one, hW0_norm, mul_one]
      linarith [hθ.2]
    exact hrhs_lt.trans_le ha₁_ge

/-- **Counterexample to the unscaled `(4.22)` without Lipschitz factor `C_a`**:
for `n = 1, N = 1, m = 2, A = 2, h = 2, μs = 0, K = henyeyGreensteinKernel d 0, R = 6, α = 1`,
for a small `d ∈ (0, 1)` and large `a`, `W* = 0, W_min = 0, S = 0, P = 0` satisfy all hypotheses
of Theorem 4.5 with `0` minimizing `J_λ` globally, yet for EVERY `C_acc ≥ 1`, `λ ≥ 1`, `γ > 0`,
and `θ ∈ (0, 1)`, there exist `δ > 0` (`C_acc * δ < α`) and `W₀ ∈ B(R / 3, 0)` such that the
first iterate `W₁` strictly violates the unscaled `(4.22)` bound `‖a₁ - a*‖ ≤ C_acc * δ + θ ‖W₀‖`.
-/
theorem not_theorem4_5_unscaled_4_22 :
    ∃ (d a b : ℝ) (hd : 0 < d) (ha : rteInvertibilityThreshold 2 d 1 ≤ a) (hab : a < b),
      let μs : EuclideanSpace ℝ (Fin 2) → ℝ := 0
      let hμ : ContinuousOn μs (rteClosedPrism 1 2 a b) := continuousOn_const
      let K : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ :=
        fun _ α β ↦ henyeyGreensteinKernel d 0 α β
      let hK : ContDiffOn ℝ 2
          (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
          (rteClosedPrism 1 2 a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)) :=
        (contDiff_henyeyGreensteinKernel (n := 1) (d := d) (g := 0) (by norm_num)).contDiffOn.of_le
          (by simp)
      let P : SemiDiscreteBoundaryTrace 1 1 2 a b := 0
      let Wstar : SemiDiscreteH1 1 1 2 a b := 0
      let W_min : SemiDiscreteH1 1 1 2 a b := 0
      let S : SemiDiscreteH1 1 1 2 a b := 0
      let R : ℝ := 6
      let α : ℝ := 1
      IsSemiDiscreteRTESolution (by norm_num : 2 ≤ 2) (by norm_num : 1 ≤ 1)
        (by norm_num : (0 : ℝ) < 2) ((rteInvertibilityThreshold_pos 2 d 1).trans_le ha) hab hd
        μs hμ K hK 2 P Wstar ∧
      semiDiscreteH1Norm (by norm_num : 2 ≤ 2) 2 Wstar ≤ R / 3 - α ∧
      semiDiscreteTrace (by norm_num : 2 ≤ 2) hab S = P ∧
      (∀ lam : ℝ, ∀ W : SemiDiscreteH1 1 1 2 a b,
        rteCostFunctional 1 2 2 a b d 1 (by norm_num) (by norm_num) (by norm_num)
          ((rteInvertibilityThreshold_pos 2 d 1).trans_le ha) hab hd μs hμ K hK 2 lam W_min ≤
        rteCostFunctional 1 2 2 a b d 1 (by norm_num) (by norm_num) (by norm_num)
          ((rteInvertibilityThreshold_pos 2 d 1).trans_le ha) hab hd μs hμ K hK 2 lam W) ∧
      ∀ (C_acc : ℝ), 1 ≤ C_acc → ∀ (lam : ℝ), 1 ≤ lam → ∀ (γ : ℝ), 0 < γ →
        ∀ (θ : ℝ), θ ∈ Ioo (0 : ℝ) 1 →
        ∃ (δ : ℝ), 0 < δ ∧ C_acc * δ < α ∧
          semiDiscreteH1Norm (by norm_num : 2 ≤ 2) 2 (S - S) ≤ δ ∧
          ∃ W₀ ∈ semiDiscreteBall (by norm_num : 2 ≤ 2) hab 2 (R / 3) P,
            let W₁ := semiDiscreteGradIter (by norm_num : 2 ≤ 2)
              (rteCostGrad 1 2 2 a b d 1 (by norm_num) (by norm_num) (by norm_num)
                ((rteInvertibilityThreshold_pos 2 d 1).trans_le ha) hab hd μs hμ K hK 2 lam)
              γ W₀ 1
            let a₁ := rteReconstructCoeff 1 2 2 a b d 1 (by norm_num) (by norm_num)
              (by norm_num) ((rteInvertibilityThreshold_pos 2 d 1).trans_le ha) hab hd
              μs hμ K hK.continuousOn 2 W₁
            let astar := rteReconstructCoeff 1 2 2 a b d 1 (by norm_num) (by norm_num)
              (by norm_num) ((rteInvertibilityThreshold_pos 2 d 1).trans_le ha) hab hd
              μs hμ K hK.continuousOn 2 Wstar
            C_acc * δ + θ ^ 1 * semiDiscreteH1Norm (by norm_num : 2 ≤ 2) 2 (W₀ - W_min) <
              ‖a₁ - astar‖ := by
  obtain ⟨d, hd_ge, hd_Ioo⟩ :=
    ((tendsto_rteZeroMuLowerConst_unif_atTop 1).eventually (eventually_ge_atTop (4 * Real.sqrt 2))
      |>.and (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists
  have hd_ge' : 4 * Real.sqrt 2 ≤
      (Real.sqrt ((1 : ℝ) + 4))⁻¹ * (Real.exp (-2 * d) / Real.sqrt (2 * d)) := by
    simpa using hd_ge
  let a : ℝ := max (rteInvertibilityThreshold 2 d 1) (max 3 (100 * rteGalerkinMatrixBound 2 d 1))
  exact ⟨d, a, a + 1, hd_Ioo.1, le_max_left _ _, lt_add_one a,
    not_theorem4_5_unscaled_4_22_of_params hd_Ioo.1 hd_Ioo.2.le hd_ge' (le_max_left _ _)
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))⟩

end Counterexample422

/-! ### Section 3: Joint Intended-Domain Non-Vacuity Realization -/

section NonVacuity

/-- **Joint intended-domain non-vacuity realization of Theorems 4.2, 4.3, 4.4, and 4.5**:
there exists a non-trivial concrete system (`n = 1, N = 2, m = 3, A = 1/2, d = 1/2, h0 = h = 1/3 =
rteGridStep A m, R = 6, α = 1`, smooth compactly supported nonzero scattering `μs` supported
strictly inside `rtePrism`, `K = henyeyGreensteinKernel (1/2) 0`, `W* = 0, P* = 0, S* = 0, P = 0,
S = 0, W₀ = 0, δ = 1/(6 * C_acc)`) jointly satisfying all hypotheses and conclusions of
Theorems 4.2, 4.3, 4.4, and 4.5. -/
theorem exists_joint_nonvacuous_convergence_system :
    ∃ (n m N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n) (_ : 2 ≤ N)
      (A a b d : ℝ) (hA : 0 < A) (hab : a < b) (hd : 0 < d)
      (ha : rteInvertibilityThreshold A d N ≤ a)
      (h0 h R α δ : ℝ) (hh0 : 0 < h0) (hh : h0 ≤ h) (_ : h = rteGridStep A m)
      (hR : 0 < R) (_ : 0 < α) (_ : 0 < δ)
      (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      (_ : ContDiff ℝ (⊤ : ℕ∞) μs)
      (_ : HasCompactSupport μs)
      (_ : tsupport μs ⊆ rtePrism n A a b)
      (hμ : ContinuousOn μs (rteClosedPrism n A a b))
      (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
      (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
        (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
      (P Pstar : SemiDiscreteBoundaryTrace N n m a b)
      (S Sstar Wstar W₀ : SemiDiscreteH1 N n m a b)
      (lam₂ : ℝ)
      (hlam₂ : rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh
        hR.le ≤ lam₂)
      (C_acc : ℝ) (_ : 1 ≤ C_acc) (Ca : ℝ) (_ : 0 < Ca)
      (γ : ℝ) (_ : 0 < γ) (θ : ℝ) (_ : θ ∈ Ioo (0 : ℝ) 1)
      (hne : (semiDiscreteClosedBall hm hab h R P).Nonempty),
      μs ≠ 0 ∧ 3 ≤ m ∧
      IsSemiDiscreteRTESolution hm hn hA ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab
        hd μs hμ K hK h Pstar Wstar ∧
      semiDiscreteH1Norm hm h Wstar ≤ (R - α) / 3 ∧
      semiDiscreteTrace hm hab S = P ∧
      semiDiscreteTrace hm hab Sstar = Pstar ∧
      semiDiscreteH1Norm hm h (S - Sstar) ≤ δ ∧
      C_acc * δ < α / 3 ∧
      W₀ ∈ semiDiscreteBall hm hab h (R / 3) P ∧
      (let ha_pos := (rteInvertibilityThreshold_pos A d N).trans_le ha
       let W_min := rteCostMinimizer n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh
         hR.le P hne lam₂ hlam₂
       let a_min := rteReconstructCoeff n m A a b d N hm hn hA.le ha_pos hab hd μs hμ K
         hK.continuousOn h W_min
       let astar := rteReconstructCoeff n m A a b d N hm hn hA.le ha_pos hab hd μs hμ K
         hK.continuousOn h Wstar
       (∀ W₁ ∈ semiDiscreteClosedBall hm hab h R P, ∀ W₂ ∈ semiDiscreteClosedBall hm hab h R P,
         ∀ hP : semiDiscreteTrace hm hab W₁ = semiDiscreteTrace hm hab W₂,
           rteStrongConvexityConst A d N * Real.exp (2 * lam₂ * a) *
               semiDiscreteH1Norm hm h (W₂ - W₁) ^ 2 ≤
             rteCostFunctional n m A a b d N hm hn hA ha_pos hab hd μs hμ K hK h lam₂ W₂ -
               rteCostFunctional n m A a b d N hm hn hA ha_pos hab hd μs hμ K hK h lam₂ W₁ -
               ⟪rteCostGrad n m A a b d N hm hn hA ha_pos hab hd μs hμ K hK h lam₂ W₁,
                 semiDiscreteDiffToH10 hm hab h hP⟫_ℝ) ∧
       (∀ W : SemiDiscreteH1 N n m a b,
         IsSemiDiscreteRTESolution hm hn hA ha_pos hab hd μs hμ K hK h Pstar W →
         W = Wstar ∧
         rteReconstructCoeff n m A a b d N hm hn hA.le ha_pos hab hd μs hμ K hK.continuousOn h W =
           astar) ∧
       W_min ∈ semiDiscreteBall hm hab h (R / 3) P ∧
       semiDiscreteH1Norm hm h (W_min - Wstar) ≤ C_acc * δ ∧
       ‖a_min - astar‖ ≤ C_acc * δ ∧
       ∀ k : ℕ,
         let gradJ := rteCostGrad n m A a b d N hm hn hA ha_pos hab hd μs hμ K hK h lam₂
         let W_k := semiDiscreteGradIter hm gradJ γ W₀ k
         let a_k := rteReconstructCoeff n m A a b d N hm hn hA.le ha_pos hab hd μs hμ K
           hK.continuousOn h W_k
         W_k ∈ semiDiscreteBall hm hab h R P ∧
         semiDiscreteH1Norm hm h (W_k - W_min) ≤ θ ^ k * semiDiscreteH1Norm hm h (W₀ - W_min) ∧
         semiDiscreteH1Norm hm h (W_k - Wstar) ≤
           C_acc * δ + θ ^ k * semiDiscreteH1Norm hm h (W₀ - W_min) ∧
         ‖a_k - astar‖ ≤ C_acc * δ + Ca * (θ ^ k * semiDiscreteH1Norm hm h (W₀ - W_min))) := by
  let a : ℝ := rteInvertibilityThreshold (1 / 2) (1 / 2) 2
  let b : ℝ := a + 1
  have hab : a < b := lt_add_one a
  have ha_pos : 0 < a := rteInvertibilityThreshold_pos (1 / 2) (1 / 2) 2
  let x_mid : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (Fin.lastCases (a + 1 / 2) fun _ : Fin 1 ↦ 0)
  let μs : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ expNegInvGlue (1 - 16 * ‖x - x_mid‖ ^ 2)
  have hμ_smooth : ContDiff ℝ (⊤ : ℕ∞) μs := by
    have hnorm : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - x_mid‖ ^ 2) :=
      ContDiff.norm_sq ℝ (contDiff_id.sub contDiff_const)
    exact expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_const.mul hnorm))
  have hμ_supp_sub : Function.support μs ⊆ closedBall x_mid (1 / 4) := fun x hx ↦ by
    rw [Function.mem_support] at hx
    have hpos : 0 < 1 - 16 * ‖x - x_mid‖ ^ 2 := by
      by_contra hle; push Not at hle; exact hx (expNegInvGlue.zero_of_nonpos hle)
    rw [mem_closedBall, dist_eq_norm]
    have hsq : ‖x - x_mid‖ ^ 2 ≤ (1 / 4) ^ 2 := by linarith
    exact le_of_sq_le_sq (by simpa using hsq) (by norm_num)
  have hμ_supp : HasCompactSupport μs :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x_mid (1 / 4)) hμ_supp_sub
  have hμ_prism : tsupport μs ⊆ rtePrism 1 (1 / 2) a b := by
    refine (closure_minimal hμ_supp_sub isClosed_closedBall).trans fun x hx ↦ ?_
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_rtePrism]; refine ⟨fun i ↦ ?_, ?_⟩
    · have hi0 : |x i.castSucc| ≤ 1 / 4 := by
        have h1 : |x i.castSucc - x_mid i.castSucc| ≤ ‖x - x_mid‖ := by
          simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - x_mid) i.castSucc
        have hxmid0 : x_mid i.castSucc = 0 := by simp [x_mid]
        rw [hxmid0, sub_zero] at h1; linarith
      rw [Set.mem_Ioo]; constructor <;> linarith [(abs_le.mp hi0).1, (abs_le.mp hi0).2]
    · have hlast : |x (Fin.last 1) - (a + 1 / 2)| ≤ 1 / 4 := by
        have h1 : |x (Fin.last 1) - x_mid (Fin.last 1)| ≤ ‖x - x_mid‖ := by
          simpa [Real.norm_eq_abs, PiLp.sub_apply] using
            PiLp.norm_apply_le (x - x_mid) (Fin.last 1)
        have hxmid1 : x_mid (Fin.last 1) = a + 1 / 2 := by
          change Fin.lastCases (a + 1 / 2) (fun _ : Fin 1 ↦ (0 : ℝ)) (Fin.last 1) = a + 1 / 2
          exact Fin.lastCases_last
        rw [hxmid1] at h1; linarith
      rw [Set.mem_Ioo]; constructor <;> linarith [(abs_le.mp hlast).1, (abs_le.mp hlast).2]
  have hμ_ne : μs ≠ 0 := fun h0 ↦ by
    have hv : μs x_mid = 0 := by rw [h0]; rfl
    dsimp [μs] at hv; rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at hv
    exact (expNegInvGlue.pos_of_pos zero_lt_one).ne' hv
  let hμ : ContinuousOn μs (rteClosedPrism 1 (1 / 2) a b) := hμ_smooth.continuous.continuousOn
  let K : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ :=
    fun _ α β ↦ henyeyGreensteinKernel (1 / 2) 0 α β
  let hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism 1 (1 / 2) a b ×ˢ (Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ
        Icc (-(1 / 2 : ℝ)) (1 / 2))) :=
    ((contDiff_henyeyGreensteinKernel (n := 1) (d := 1 / 2) (g := 0)
      (by norm_num)).contDiffOn).of_le (by simp)
  obtain ⟨lam₂, hlam₂, C_acc, hC_acc, Ca, hCa_pos, γ, hγ_pos, θ, hθ_mem, hmain45⟩ :=
    theorem4_5_third_margin (n := 1) (m := 3) (A := 1 / 2) (a := a) (b := b) (d := 1 / 2)
      (N := 2) (by norm_num) (by norm_num) (by norm_num) hab (by norm_num) le_rfl hμ hK
      (1 / 3) (1 / 3) 6 (by norm_num) le_rfl (by norm_num)
  let δ : ℝ := 1 / (6 * C_acc)
  have hδ_pos : 0 < δ := by positivity
  have hCδ : C_acc * δ < 1 / 3 := by
    have heq : C_acc * δ = 1 / 6 := by dsimp [δ]; field_simp [show C_acc ≠ 0 by linarith]
    linarith
  have hnonlin0 : rteSemiDiscreteNonlinOp 1 3 (1 / 2) a b (1 / 2) 2 (by norm_num) (by norm_num)
      (by norm_num) ha_pos hab (by norm_num) μs hμ K hK 0 = 0 := by
    apply PiLp.ext; intro j; apply PiLp.ext; intro k; apply Lp.ext
    filter_upwards [rteSemiDiscreteNonlinOp_apply_ae (by norm_num) (by norm_num) (by norm_num)
        ha_pos hab (by norm_num) hμ hK 0 j k,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))] with y hy hzero
    have hrep0 : semiDiscreteRepVec (by norm_num : 2 ≤ 3) hab (0 : SemiDiscreteH1 2 1 3 a b) j y =
        0 := by
      apply PiLp.ext; intro s
      rw [semiDiscreteRepVec_apply, semiDiscreteRep_def]
      change (W1p.intervalRepresentativeL hab) 0 _ = (0 : EuclideanSpace ℝ (Fin 2)) s
      rw [map_zero, ContinuousMap.coe_zero, Pi.zero_apply, PiLp.zero_apply]
    rw [hy, hrep0, rteNonlinearReaction_zero_henyeyGreenstein_zero, PiLp.zero_apply,
      PiLp.zero_apply]
    exact hzero.symm
  have hsol0 : IsSemiDiscreteRTESolution (N := 2) (by norm_num : 2 ≤ 3) (by norm_num : 1 ≤ 1)
      (by norm_num : (0 : ℝ) < 1 / 2) ha_pos hab (by norm_num) μs hμ K hK (1 / 3) 0 0 := by
    refine (isSemiDiscreteRTESolution_iff (N := 2) (by norm_num) (by norm_num) (by norm_num) ha_pos
      hab (by norm_num) μs hμ K hK (1 / 3) 0 0).mpr ⟨?_, map_zero _⟩
    rw [rteSemiDiscreteResidual_def, map_zero, hnonlin0, add_zero]
  obtain ⟨hne, hW_min_third, hiter⟩ := hmain45 (α := 1) (δ := δ) zero_lt_one hδ_pos.le 0 0 0 0 0
    hsol0 (by rw [semiDiscreteH1Norm_zero]; norm_num) (map_zero _) (map_zero _)
    (by rw [sub_self, semiDiscreteH1Norm_zero]; exact hδ_pos.le) hCδ
  have hW0_third : (0 : SemiDiscreteH1 2 1 3 a b) ∈
      semiDiscreteBall (by norm_num : 2 ≤ 3) hab (1 / 3) (6 / 3) 0 :=
    ⟨map_zero _, by rw [semiDiscreteH1Norm_zero]; norm_num⟩
  have hW_min_eq_zero :
      rteCostMinimizer 1 3 (1 / 2) a b (1 / 2) 2 (by norm_num) (by norm_num) (by norm_num) hab
        (by norm_num) le_rfl μs hμ K hK (1 / 3) (1 / 3) 6 (by norm_num) le_rfl (by norm_num) 0 hne
        lam₂ hlam₂ = 0 := by
    symm
    refine rteCostMinimizer_unique (by norm_num) (by norm_num) (by norm_num) hab (by norm_num)
      le_rfl hμ hK (by norm_num) le_rfl (by norm_num) 0 hne hlam₂
      ⟨map_zero _, by rw [semiDiscreteH1Norm_zero]; norm_num⟩ fun W' _ ↦ ?_
    rw [(rteCostFunctional_eq_zero_iff (by norm_num) (by norm_num) (by norm_num) ha_pos hab
      (by norm_num) μs hμ K hK (1 / 3) lam₂ 0).mpr
      ((isSemiDiscreteRTESolution_iff (N := 2) (by norm_num) (by norm_num) (by norm_num) ha_pos hab
        (by norm_num) μs hμ K hK (1 / 3) 0 0).mp hsol0).1]
    exact rteCostFunctional_nonneg (by norm_num) (by norm_num) (by norm_num) ha_pos hab
      (by norm_num) μs hμ K hK (1 / 3) lam₂ W'
  refine ⟨1, 3, 2, by norm_num, by norm_num, by norm_num, 1 / 2, a, b, 1 / 2, by norm_num, hab,
    by norm_num, le_rfl, 1 / 3, 1 / 3, 6, 1, δ, by norm_num, le_rfl,
    by rw [rteGridStep_def]; norm_num, by norm_num, zero_lt_one, hδ_pos, μs, hμ_smooth, hμ_supp,
    hμ_prism, hμ, K, hK, 0, 0, 0, 0, 0, 0, lam₂, hlam₂, C_acc, hC_acc, Ca, hCa_pos, γ, hγ_pos, θ,
    hθ_mem, hne, hμ_ne, by norm_num, hsol0, by rw [semiDiscreteH1Norm_zero]; norm_num, map_zero _,
    map_zero _, by rw [sub_self, semiDiscreteH1Norm_zero]; exact hδ_pos.le, hCδ, hW0_third, ?_⟩
  refine ⟨fun W₁ hW₁ W₂ hW₂ hP ↦
      rteCostFunctional_stronglyConvexOn (by norm_num) (by norm_num) (by norm_num) hab (by norm_num)
        le_rfl hμ hK (by norm_num) le_rfl (by norm_num) 0 hlam₂ hW₁ hW₂,
    fun W hW ↦ theorem4_3 (by norm_num) (by norm_num) (by norm_num) hab (by norm_num) le_rfl hμ hK
      (by norm_num) 0 hW hsol0 rfl rfl,
    hW_min_third,
    (by rw [hW_min_eq_zero, sub_self, semiDiscreteH1Norm_zero]
        exact mul_nonneg (by linarith) hδ_pos.le),
    (by rw [hW_min_eq_zero, sub_self, norm_zero]; exact mul_nonneg (by linarith) hδ_pos.le),
    hiter 0 hW0_third⟩

end NonVacuity

end Papers.arxiv_2206_11675

end
