module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Raymond Cheng and Christopher Felder,
"On Interpolation by Functions in \ell_A^p", arXiv:2210.05823 (v1),
https://arxiv.org/abs/2210.05823. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2210_05823.AnalyticLp

/-!
# Integral Equivalence, Upper-Kernel Duality, and Level-Set Estimates

First part of Section 7 (Carleson Measures, lines 1374--1533) of Raymond Cheng and Christopher
Felder, *On Interpolation by Functions in $\ell_A^p$* (`arXiv:2210.05823v1`), formalized under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_05823.measurable_lpAnalytic`: measurability of functions in $\ell^p_A$.
* `Papers.arxiv_2210_05823.lintegral_enorm_rpow_eq_lintegral_ofReal_rpow`,
  `Papers.arxiv_2210_05823.lintegral_norm_rpow_le_iff_integrableOn_and_integral_le`,
  `Papers.arxiv_2210_05823.forall_lintegral_norm_rpow_le_iff_integrableOn_and_integral_le`,
  `Papers.arxiv_2210_05823.measure_ball_le_of_forall_lintegral_le`: equivalence between
  extended-real and integrability-guarded Bochner $\ell^p_A \to L^p(\mu)$ bounds and the total
  disk mass bound $\mu(B(0, 1)) \le C$.
* `Papers.arxiv_2210_05823.LpAnalytic.exists_tsum_le_iff_isUpperKernelBounded`,
  `Papers.arxiv_2210_05823.LpAnalytic.IsUpperKernelBounded.summable_one_sub_norm_rpow`:
  duality characterization of condition `(UB)` via weighted $\ell^p$ point-evaluation sums and its
  summability corollary.
* `Papers.arxiv_2210_05823.LpAnalytic.mobiusSelfMap`,
  `Papers.arxiv_2210_05823.LpAnalytic.norm_mobiusSelfMap_rpow`,
  `Papers.arxiv_2210_05823.mobius_levelSet_measure_le_sharp`,
  `Papers.arxiv_2210_05823.mobius_levelSet_measure_le`,
  `Papers.arxiv_2210_05823.evalKernel_levelSet_measure_le`,
  `Papers.arxiv_2210_05823.exists_levelSet_bounds_of_lintegral_le`,
  `Papers.arxiv_2210_05823.exists_levelSet_bounds_of_integral_le`: Möbius self-maps and
  level-set bounds for $\ell^p_A \to L^p(\mu)$ embeddings.

## Source correspondence

* `Cheng_Felder_Interpolation.tex`, Section 7 (`\label{carleson2}`, Theorem 7.1, lines 1391--1447):
  `LpAnalytic.exists_tsum_le_iff_isUpperKernelBounded`.
* `Cheng_Felder_Interpolation.tex`, Section 7 (Corollary 7.2, lines 1461--1472):
  `LpAnalytic.IsUpperKernelBounded.summable_one_sub_norm_rpow`.
* `Cheng_Felder_Interpolation.tex`, Section 7 (Proposition 7.3, `\eqref{condsonmu}`,
  `\eqref{samestuntlamb}`, lines 1478--1533): `LpAnalytic.mobiusSelfMap`,
  `LpAnalytic.norm_mobiusSelfMap_rpow`, `mobius_levelSet_measure_le_sharp`,
  `mobius_levelSet_measure_le`, `evalKernel_levelSet_measure_le`,
  `exists_levelSet_bounds_of_lintegral_le`, `exists_levelSet_bounds_of_integral_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_05823

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal NNReal Real Topology

/-! ### Guarded $\ell^p_A \to L^p(\mu)$ Integral Equivalence and Disk Mass Bound -/

section IntegralEquivalence

/-- Every element $f \in \ell^p_A$ (extended by zero outside $B(0, 1)$) is Borel measurable on
$\mathbb{C}$. -/
theorem measurable_lpAnalytic {p : ℝ} (f : LpAnalytic p) : Measurable (f : ℂ → ℂ) := by
  classical
  have hpw : (ball (0 : ℂ) 1).piecewise f 0 = (f : ℂ → ℂ) := by
    ext z; by_cases hz : z ∈ ball (0 : ℂ) 1
    · exact Set.piecewise_eq_of_mem _ _ _ hz
    · exact (Set.piecewise_eq_of_notMem _ _ _ hz).trans (f.eq_zero_of_notMem hz).symm
  rw [← hpw]
  exact f.differentiableOn.continuousOn.measurable_piecewise continuousOn_const measurableSet_ball

/-- Pointwise equivalence between `‖f z‖ₑ ^ p` and `ENNReal.ofReal (‖f z‖ ^ p)` inside the disk
Lebesgue integral for $p \ge 0$. -/
theorem lintegral_enorm_rpow_eq_lintegral_ofReal_rpow {p : ℝ} (hp : 0 ≤ p) (μ : Measure ℂ)
    (f : LpAnalytic p) :
    ∫⁻ z in ball (0 : ℂ) 1, ‖f z‖ₑ ^ p ∂μ =
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖f z‖ ^ p) ∂μ := by
  refine lintegral_congr fun z ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]

/-- For $p \ge 1$ and $C \ge 0$, the extended-real Lebesgue integral bound
$\int_{B(0, 1)} \|f(z)\|^p \, d\mu \le C \|f\|_p^p$ holds for $f \in \ell^p_A$ if and only if
$z \mapsto \|f(z)\|^p$ is $\mu$-integrable on $B(0, 1)$ and its Bochner integral is at most
$C \|f\|_p^p$. -/
theorem lintegral_norm_rpow_le_iff_integrableOn_and_integral_le {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure ℂ} {C : ℝ} (hC : 0 ≤ C) (f : LpAnalytic p) :
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖f z‖ ^ p) ∂μ ≤ ENNReal.ofReal (C * ‖f‖ ^ p) ↔
      IntegrableOn (fun z : ℂ ↦ ‖f z‖ ^ p) (ball (0 : ℂ) 1) μ ∧
        ∫ z in ball (0 : ℂ) 1, ‖f z‖ ^ p ∂μ ≤ C * ‖f‖ ^ p := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ ‖f z‖ ^ p) (μ.restrict (ball (0 : ℂ) 1)) :=
    ((measurable_lpAnalytic f).norm.pow_const p).aestronglyMeasurable
  have hnn : ∀ z : ℂ, 0 ≤ ‖f z‖ ^ p := fun z ↦ Real.rpow_nonneg (norm_nonneg _) p
  have henorm : ∀ z : ℂ, ‖‖f z‖ ^ p‖ₑ = ENNReal.ofReal (‖f z‖ ^ p) := fun z ↦
    Real.eNorm_eq_ofReal (hnn z)
  have hCnn : 0 ≤ C * ‖f‖ ^ p := mul_nonneg hC (Real.rpow_nonneg (norm_nonneg f) p)
  refine ⟨fun hle ↦ ?_, fun ⟨hint, hle⟩ ↦ ?_⟩
  · have hfin : HasFiniteIntegral (fun z : ℂ ↦ ‖f z‖ ^ p) (μ.restrict (ball (0 : ℂ) 1)) := by
      rw [hasFiniteIntegral_iff_eNorm]; simp_rw [henorm]
      exact hle.trans_lt ENNReal.ofReal_lt_top
    have hint : IntegrableOn (fun z : ℂ ↦ ‖f z‖ ^ p) (ball (0 : ℂ) 1) μ := ⟨hmeas, hfin⟩
    refine ⟨hint, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hCnn)
  · rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
    exact ENNReal.ofReal_le_ofReal hle

/-- Uniform equivalence across all $f \in \ell^p_A$ between the extended-real Carleson embedding
bound and the integrability-guarded Bochner integral bound ($p \ge 1$, $C \ge 0$). -/
theorem forall_lintegral_norm_rpow_le_iff_integrableOn_and_integral_le {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure ℂ} {C : ℝ} (hC : 0 ≤ C) :
    (∀ f : LpAnalytic p,
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖f z‖ ^ p) ∂μ ≤ ENNReal.ofReal (C * ‖f‖ ^ p)) ↔
      ∀ f : LpAnalytic p,
        IntegrableOn (fun z : ℂ ↦ ‖f z‖ ^ p) (ball (0 : ℂ) 1) μ ∧
          ∫ z in ball (0 : ℂ) 1, ‖f z‖ ^ p ∂μ ≤ C * ‖f‖ ^ p :=
  forall_congr' fun f ↦ lintegral_norm_rpow_le_iff_integrableOn_and_integral_le hp hC f

/-- Testing an $\ell^p_A \to L^p(\mu)$ embedding inequality ($p \ge 1$) against the constant
function $1 \in \ell^p_A$ bounds the total mass $\mu(B(0, 1)) \le C$. -/
theorem measure_ball_le_of_forall_lintegral_le {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ} {C : ℝ}
    (hμ : ∀ f : LpAnalytic p,
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖f z‖ ^ p) ∂μ ≤ ENNReal.ofReal (C * ‖f‖ ^ p)) :
    μ (ball (0 : ℂ) 1) ≤ ENNReal.ofReal C := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have h1 := hμ (LpAnalytic.const p 1)
  have hnorm : ‖LpAnalytic.const p 1‖ ^ p = 1 := by
    rw [LpAnalytic.norm_const, norm_one, Real.one_rpow]
  have hint : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖LpAnalytic.const p 1 z‖ ^ p) ∂μ =
      μ (ball (0 : ℂ) 1) := by
    calc ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖LpAnalytic.const p 1 z‖ ^ p) ∂μ
        = ∫⁻ _ in ball (0 : ℂ) 1, (1 : ℝ≥0∞) ∂μ := setLIntegral_congr_fun measurableSet_ball
            fun z hz ↦ by rw [LpAnalytic.const_apply_of_mem p 1 hz, norm_one, Real.one_rpow,
              ENNReal.ofReal_one]
      _ = μ (ball (0 : ℂ) 1) := by simp
  rwa [hint, hnorm, mul_one] at h1

end IntegralEquivalence

/-! ### Theorem 7.1 and Corollary 7.2: Duality Characterization of `(UB)` -/

namespace LpAnalytic

section UpperKernelDuality

private lemma pairing_finsupp_sum_evalKernel {p q : ℝ} [Fact (1 ≤ q)] (hpq : p.HolderConjugate q)
    (f : LpAnalytic p) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (c : ℕ →₀ ℂ) :
    pairing f (c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)) =
      c.sum fun k ck ↦ ck * f (z k) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ ih₁ ih₂ =>
    rw [Finsupp.sum_add_index' (fun k ↦ zero_smul ℂ (evalKernel q (z k) (hz k)))
        (fun k a b ↦ add_smul a b (evalKernel q (z k) (hz k))),
      pairing_add_right hpq,
      Finsupp.sum_add_index' (fun k ↦ zero_mul (f (z k))) (fun k a b ↦ add_mul a b (f (z k))),
      ih₁, ih₂]
  | single k ck =>
    by_cases hck : ck = 0
    · subst hck; simp
    · rw [Finsupp.sum_single_index (zero_smul ℂ (evalKernel q (z k) (hz k))),
        Finsupp.sum_single_index (zero_mul (f (z k))), pairing_smul_right, pairing_evalKernel]

/-- **Duality characterization of `(UB)`**: for Hölder conjugate exponents
$1 < p, q < \infty$ and an injective sequence $z : \mathbb{N} \to B(0, 1)$, there exists $K > 0$
such that $\sum_{k=0}^\infty (1 - \|z_k\|^q)^{p - 1} \|f(z_k)\|^p \le K \|f\|_p^p$ for all
$f \in \ell^p_A$ if and only if $z$ satisfies the upper kernel bound `(UB)` in $\ell^q_A$. -/
theorem exists_tsum_le_iff_isUpperKernelBounded {p q : ℝ} [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hinj : Function.Injective z) :
    (∃ K : ℝ, 0 < K ∧ ∀ f : LpAnalytic p,
      Summable (fun k : ℕ ↦ (1 - ‖z k‖ ^ q) ^ (p - 1) * ‖f (z k)‖ ^ p) ∧
        (∑' k : ℕ, (1 - ‖z k‖ ^ q) ^ (p - 1) * ‖f (z k)‖ ^ p) ≤ K * ‖f‖ ^ p) ↔
      IsUpperKernelBounded q z hz := by
  let _ : Fact (1 ≤ p) := ⟨hpq.lt.le⟩
  have hbase_pos : ∀ k : ℕ, 0 < 1 - ‖z k‖ ^ q := fun k ↦
    sub_pos.mpr (Real.rpow_lt_one (norm_nonneg _) (mem_ball_zero_iff.mp (hz k)) hpq.symm.pos)
  let wt : ℕ → ℝ := fun k ↦ (1 - ‖z k‖ ^ q) ^ (1 / q)
  have hwt_pos : ∀ k : ℕ, 0 < wt k := fun k ↦ Real.rpow_pos_of_pos (hbase_pos k) _
  have hwt_ker : ∀ k : ℕ, ‖evalKernel q (z k) (hz k)‖ * wt k = 1 := fun k ↦ by
    dsimp [wt]; rw [norm_evalKernel, one_div_mul_cancel (hwt_pos k).ne']
  have hwt_p : ∀ k : ℕ, wt k ^ p = (1 - ‖z k‖ ^ q) ^ (p - 1) := fun k ↦ by
    dsimp [wt]; rw [← Real.rpow_mul (hbase_pos k).le]; congr 1
    have h := hpq.inv_add_inv_eq_one
    field_simp [hpq.ne_zero, hpq.symm.ne_zero] at h ⊢; linarith
  refine ⟨fun ⟨K, hK, hsum⟩ ↦ ?_, fun hUB ↦ ?_⟩
  · refine isUpperKernelBounded_iff.mpr
      ⟨hinj, K ^ (1 / p), Real.rpow_pos_of_pos hK _, fun c hc ↦ ?_⟩
    let g : LpAnalytic q := c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)
    let Sq : ℝ := c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q
    obtain ⟨k₀, hk₀⟩ := Finsupp.support_nonempty_iff.mpr hc
    have hck₀ : c k₀ ≠ 0 := Finsupp.mem_support_iff.mp hk₀
    have hSq_pos : 0 < Sq := by
      dsimp [Sq]; rw [Finsupp.sum]
      exact lt_of_lt_of_le
        (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hck₀) q)
          (Real.rpow_pos_of_pos (norm_pos_iff.mpr (evalKernel_ne_zero q (z k₀) (hz k₀))) q))
        (Finset.single_le_sum (fun k _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg (c k)) q)
          (Real.rpow_nonneg (norm_nonneg (evalKernel q (z k) (hz k))) q)) hk₀)
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hSq_pos _), mul_comm (K ^ (1 / p))]
    rw [← LinearIsometryEquiv.norm_map (dualEquiv hpq) g]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    rw [dualEquiv_apply, pairing_finsupp_sum_evalKernel hpq f hz c]
    let A : ℕ → ℝ := fun k ↦ ‖c k‖ * ‖evalKernel q (z k) (hz k)‖
    let B : ℕ → ℝ := fun k ↦ wt k * ‖f (z k)‖
    have hSq_eq : (∑ k ∈ c.support, |A k| ^ q) = Sq := Finset.sum_congr rfl fun k _ ↦ by
      dsimp [A]; rw [abs_of_nonneg (by positivity),
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    have hBp_le : ∑ k ∈ c.support, |B k| ^ p ≤ K * ‖f‖ ^ p := by
      have heq : (∑ k ∈ c.support, |B k| ^ p) =
          ∑ k ∈ c.support, (1 - ‖z k‖ ^ q) ^ (p - 1) * ‖f (z k)‖ ^ p :=
        Finset.sum_congr rfl fun k _ ↦ by
          dsimp [B]
          rw [abs_of_nonneg (mul_nonneg (hwt_pos k).le (norm_nonneg _)),
            Real.mul_rpow (hwt_pos k).le (norm_nonneg _), hwt_p k]
      rw [heq]
      exact ((hsum f).1.sum_le_tsum c.support fun k _ ↦
        mul_nonneg (Real.rpow_nonneg (hbase_pos k).le _) (Real.rpow_nonneg (norm_nonneg _) _)).trans
        (hsum f).2
    calc ‖c.sum fun k ck ↦ ck * f (z k)‖
        ≤ ∑ k ∈ c.support, ‖c k * f (z k)‖ := norm_sum_le _ _
      _ = ∑ k ∈ c.support, A k * B k := Finset.sum_congr rfl fun k _ ↦ by
          dsimp [A, B]; rw [norm_mul,
            show ‖c k‖ * ‖evalKernel q (z k) (hz k)‖ * (wt k * ‖f (z k)‖) =
              ‖c k‖ * (‖evalKernel q (z k) (hz k)‖ * wt k) * ‖f (z k)‖ by ring,
            hwt_ker k, mul_one]
      _ ≤ (∑ k ∈ c.support, |A k| ^ q) ^ (1 / q) * (∑ k ∈ c.support, |B k| ^ p) ^ (1 / p) :=
          Real.inner_le_Lp_mul_Lq c.support A B hpq.symm
      _ ≤ Sq ^ (1 / q) * (K * ‖f‖ ^ p) ^ (1 / p) := by
          rw [hSq_eq]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hBp_le
              (one_div_nonneg.mpr hpq.pos.le))
            (Real.rpow_nonneg hSq_pos.le _)
      _ = Sq ^ (1 / q) * K ^ (1 / p) * ‖f‖ := by
          rw [Real.mul_rpow hK.le (Real.rpow_nonneg (norm_nonneg f) p),
            ← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hpq.ne_zero, Real.rpow_one,
            mul_assoc]
  · rcases isUpperKernelBounded_iff.mp hUB with ⟨_, C₂, hC₂, hC₂_le⟩
    refine ⟨C₂ ^ p, Real.rpow_pos_of_pos hC₂ p, fun f ↦ ?_⟩
    let u : ℕ → ℂ := fun k ↦ f (z k) * (wt k : ℂ)
    have hu_eq : ∀ k : ℕ, ‖u k‖ ^ p = (1 - ‖z k‖ ^ q) ^ (p - 1) * ‖f (z k)‖ ^ p := fun k ↦ by
      dsimp [u]; rw [norm_mul, Complex.norm_of_nonneg (hwt_pos k).le,
        Real.mul_rpow (norm_nonneg _) (hwt_pos k).le, hwt_p k, mul_comm]
    have hF_le : ∀ F : Finset ℕ, ∑ k ∈ F, ‖u k‖ ^ p ≤ C₂ ^ p * ‖f‖ ^ p := fun F ↦ by
      classical
      let S : ℝ := ∑ k ∈ F, ‖u k‖ ^ p
      by_cases h0 : ∀ k ∈ F, u k = 0
      · have hS0 : S = 0 := Finset.sum_eq_zero fun k hk ↦ by
          simp [h0 k hk, Real.zero_rpow hpq.ne_zero]
        dsimp [S] at hS0; rw [hS0]; positivity
      · push Not at h0; obtain ⟨k₀, hk₀F, huk₀⟩ := h0
        let v : ℕ → ℂ := fun k ↦ if k ∈ F then signedPow (u k) (p - 1) * (wt k : ℂ) else 0
        let c : ℕ →₀ ℂ := Finsupp.onFinset F v fun k hk ↦ by
          by_contra hnot; exact hk (by simp [v, hnot])
        have hc_k₀ : c k₀ ≠ 0 := by
          change v k₀ ≠ 0; simp only [v, hk₀F, ↓reduceIte]
          exact mul_ne_zero ((signedPow_eq_zero_iff (sub_pos.mpr hpq.lt)).not.mpr huk₀)
            (ofReal_ne_zero.mpr (hwt_pos k₀).ne')
        have hc_ne : c ≠ 0 := fun hc0 ↦ hc_k₀ (by simp [hc0])
        have hS_pos : 0 < S := lt_of_lt_of_le (Real.rpow_pos_of_pos (norm_pos_iff.mpr huk₀) p)
          (Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hk₀F)
        have hc_norm : (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) = S := by
          rw [Finsupp.sum_of_support_subset c Finsupp.support_onFinset_subset _
            (fun k _ ↦ by simp [Real.zero_rpow hpq.symm.ne_zero])]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          change ‖v k‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q = ‖u k‖ ^ p
          simp only [v, hk, ↓reduceIte]
          rw [norm_mul, norm_signedPow (sub_pos.mpr hpq.lt), Complex.norm_of_nonneg (hwt_pos k).le,
            Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (hwt_pos k).le, mul_assoc,
            ← Real.mul_rpow (hwt_pos k).le (norm_nonneg _), mul_comm (wt k), hwt_ker k,
            Real.one_rpow, mul_one, ← Real.rpow_mul (norm_nonneg _), hpq.sub_one_mul_conj]
        let g : LpAnalytic q := c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)
        have hpair : pairing f g = (S : ℂ) := by
          dsimp only [g, S]
          rw [pairing_finsupp_sum_evalKernel hpq f hz c,
            Finsupp.sum_of_support_subset c Finsupp.support_onFinset_subset _
              (fun k _ ↦ zero_mul (f (z k))), ofReal_sum]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          change v k * f (z k) = ((‖u k‖ ^ p : ℝ) : ℂ)
          simp only [v, hk, ↓reduceIte]
          rw [mul_assoc, mul_comm ((wt k : ℂ)) (f (z k)), show f (z k) * (wt k : ℂ) = u k from rfl,
            signedPow_mul_self (sub_pos.mpr hpq.lt), sub_add_cancel]
        have hg_le : ‖g‖ ≤ C₂ * S ^ (1 / q) := by
          have h1 := hC₂_le c hc_ne
          rwa [hc_norm, div_le_iff₀ (Real.rpow_pos_of_pos hS_pos _)] at h1
        have hS_le : S ≤ C₂ * ‖f‖ * S ^ (1 / q) := by
          calc S = ‖(S : ℂ)‖ := (Complex.norm_of_nonneg hS_pos.le).symm
            _ = ‖pairing f g‖ := by rw [hpair]
            _ ≤ ‖f‖ * ‖g‖ := norm_pairing_le hpq f g
            _ ≤ ‖f‖ * (C₂ * S ^ (1 / q)) := mul_le_mul_of_nonneg_left hg_le (norm_nonneg f)
            _ = C₂ * ‖f‖ * S ^ (1 / q) := by ring
        have hexp : S ^ (1 / q) * S ^ (1 / p) = S := by
          rw [← Real.rpow_add hS_pos, one_div, one_div, hpq.symm.inv_add_inv_eq_one, Real.rpow_one]
        have h1p : S ^ (1 / p) ≤ C₂ * ‖f‖ :=
          le_of_mul_le_mul_left (by nlinarith) (Real.rpow_pos_of_pos hS_pos _)
        have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hS_pos.le _) h1p hpq.pos.le
        rwa [← Real.rpow_mul hS_pos.le, one_div_mul_cancel hpq.ne_zero, Real.rpow_one,
          Real.mul_rpow hC₂.le (norm_nonneg f)] at hrpow
    have hsum : Summable (fun k : ℕ ↦ ‖u k‖ ^ p) :=
      summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hF_le
    exact ⟨hsum.congr hu_eq, (hsum.congr hu_eq).tsum_le_of_sum_le fun F ↦ by
      simpa only [← hu_eq] using hF_le F⟩

/-- **Necessary summability condition for `(UB)`**: if $z : \mathbb{N} \to B(0, 1)$ satisfies the
upper kernel bound `(UB)` at exponent $q$ with Hölder conjugate $p$, then
$\sum_{k=0}^\infty (1 - \|z_k\|^q)^{p - 1} < \infty$. -/
theorem IsUpperKernelBounded.summable_one_sub_norm_rpow {p q : ℝ} [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} {hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1}
    (hUB : IsUpperKernelBounded q z hz) :
    Summable (fun k : ℕ ↦ (1 - ‖z k‖ ^ q) ^ (p - 1)) := by
  let _ : Fact (1 ≤ p) := ⟨hpq.lt.le⟩
  obtain ⟨K, _, hK⟩ :=
    (exists_tsum_le_iff_isUpperKernelBounded hpq hz (isUpperKernelBounded_iff.mp hUB).1).mpr hUB
  refine (hK (const p 1)).1.congr fun k ↦ ?_
  rw [const_apply_of_mem p 1 (hz k), norm_one, Real.one_rpow, mul_one]

end UpperKernelDuality

/-! ### Möbius Self-Maps in $\ell^p_A$ -/

section MobiusSelfMap

/-- Disk automorphism $\phi_a(z) = \frac{a - z}{1 - \overline{a} z} = a - (1 - \|a\|^2) z
\Lambda_{\overline{a}}(z)$ as an element of $\ell^p_A$ ($p \ge 1$, $a \in B(0, 1)$). -/
noncomputable def mobiusSelfMap (p : ℝ) [Fact (1 ≤ p)] (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) :
    LpAnalytic p :=
  const p a - ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) •
    shiftPow 1 (evalKernel p (starRingEnd ℂ a)
      (by rwa [mem_ball_zero_iff, norm_conj, ← mem_ball_zero_iff]))

theorem mobiusSelfMap_def (p : ℝ) [Fact (1 ≤ p)] (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) :
    mobiusSelfMap p a ha = const p a - ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) •
      shiftPow 1 (evalKernel p (starRingEnd ℂ a)
        (by rwa [mem_ball_zero_iff, norm_conj, ← mem_ball_zero_iff])) := by rfl

/-- On $B(0, 1)$, `mobiusSelfMap p a ha` evaluates to $(a - z) / (1 - \overline{a} z)$. -/
@[simp, grind =] theorem mobiusSelfMap_apply_of_mem (p : ℝ) [Fact (1 ≤ p)] (a : ℂ)
    (ha : a ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mobiusSelfMap p a ha z = (a - z) / (1 - starRingEnd ℂ a * z) := by
  have hne : 1 - starRingEnd ℂ a * z ≠ 0 := by
    intro h0
    have hlt : ‖starRingEnd ℂ a * z‖ < 1 := by
      rw [norm_mul, norm_conj]
      calc ‖a‖ * ‖z‖ ≤ ‖a‖ * 1 :=
            mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le (norm_nonneg a)
        _ < 1 := by linarith [mem_ball_zero_iff.mp ha]
    have h1 : (1 : ℂ) = starRingEnd ℂ a * z := sub_eq_zero.mp h0
    have hn : (1 : ℝ) = ‖starRingEnd ℂ a * z‖ := by simpa using congrArg norm h1
    linarith
  rw [mobiusSelfMap_def, sub_apply, smul_apply, shiftPow_apply, const_apply_of_mem p a hz,
    evalKernel_apply p _ _ hz, pow_one, eq_div_iff hne]
  have ha2 : ((‖a‖ ^ 2 : ℝ) : ℂ) = a * starRingEnd ℂ a := by rw [ofReal_pow, mul_conj']
  push_cast; rw [← ofReal_pow, ha2, sub_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ hne]; ring

/-- Exact $\ell^p_A$ norm power $\|\phi_a\|_p^p = \|a\|^p + \frac{(1 - \|a\|^2)^p}{1 - \|a\|^p}$
for $a \in B(0, 1)$ and $p \ge 1$. -/
theorem norm_mobiusSelfMap_rpow (p : ℝ) [Fact (1 ≤ p)] (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) :
    ‖mobiusSelfMap p a ha‖ ^ p = ‖a‖ ^ p + (1 - ‖a‖ ^ 2) ^ p / (1 - ‖a‖ ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hap_lt : ‖a‖ ^ p < 1 := Real.rpow_lt_one (norm_nonneg a) ha_lt hp0
  have ha2_nn : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  rw [norm_rpow_eq_tsum, ← (mobiusSelfMap p a ha).summable_norm_coeff_rpow.sum_add_tsum_nat_add 1,
    Finset.sum_range_one]
  have hc0 : (mobiusSelfMap p a ha).coeff 0 = a := by simp [mobiusSelfMap_def]
  have hc_succ : ∀ m : ℕ, ‖(mobiusSelfMap p a ha).coeff (m + 1)‖ ^ p =
      (1 - ‖a‖ ^ 2) ^ p * (‖a‖ ^ p) ^ m := fun m ↦ by
    simp only [mobiusSelfMap_def, coeff_sub, const_coeff, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, coeff_smul, shiftPow_coeff, le_add_iff_nonneg_left, zero_le,
      Nat.add_sub_cancel, evalKernel_coeff, zero_sub, norm_neg, norm_mul, norm_pow, norm_conj,
      Complex.norm_of_nonneg ha2_nn]
    rw [Real.mul_rpow ha2_nn (pow_nonneg (norm_nonneg a) m), ← Real.rpow_natCast ‖a‖ m,
      ← Real.rpow_mul (norm_nonneg a), mul_comm (m : ℝ) p, Real.rpow_mul (norm_nonneg a),
      Real.rpow_natCast]
  rw [hc0, tsum_congr hc_succ, tsum_mul_left,
    tsum_geometric_of_lt_one (Real.rpow_nonneg (norm_nonneg a) p) hap_lt, div_eq_mul_inv]

end MobiusSelfMap

end LpAnalytic

/-! ### Proposition 7.3 (`\eqref{condsonmu}`, `\eqref{samestuntlamb}`): Level-Set Estimates -/

section LevelSetEstimates

private lemma mul_measure_levelSet_le_of_lintegral_le {p : ℝ} (hp : 0 < p) {μ : Measure ℂ}
    {B : ℝ} {f : LpAnalytic p}
    (hf : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖f z‖ ^ p) ∂μ ≤ ENNReal.ofReal B)
    {c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal (c ^ p) * μ {z ∈ ball (0 : ℂ) 1 | c ≤ ‖f z‖} ≤ ENNReal.ofReal B := by
  let U : Set ℂ := ball (0 : ℂ) 1 ∩ (fun z : ℂ ↦ ‖f z‖) ⁻¹' Iio c
  have hU_open : IsOpen U := f.differentiableOn.continuousOn.norm.isOpen_inter_preimage
    isOpen_ball isOpen_Iio
  have hE_eq : {z ∈ ball (0 : ℂ) 1 | c ≤ ‖f z‖} = ball (0 : ℂ) 1 \ U := by
    ext z; simp [U, not_lt]
  have hE_meas : MeasurableSet {z ∈ ball (0 : ℂ) 1 | c ≤ ‖f z‖} := by
    rw [hE_eq]; exact measurableSet_ball.diff hU_open.measurableSet
  calc ENNReal.ofReal (c ^ p) * μ {z ∈ ball (0 : ℂ) 1 | c ≤ ‖f z‖}
      = ∫⁻ _ in {z ∈ ball (0 : ℂ) 1 | c ≤ ‖f z‖}, ENNReal.ofReal (c ^ p) ∂μ := by
          rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ z in {z ∈ ball (0 : ℂ) 1 | c ≤ ‖f z‖}, ENNReal.ofReal (‖f z‖ ^ p) ∂μ :=
        setLIntegral_mono' hE_meas fun z hz ↦ ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow hc.le hz.2 hp.le)
    _ ≤ ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖f z‖ ^ p) ∂μ :=
        lintegral_mono_set fun _ hz ↦ hz.1
    _ ≤ ENNReal.ofReal B := hf

/-- Sharp Möbius level-set bound: if $\int_{B(0, 1)} \|f(z)\|^p \, d\mu \le C \|f\|_p^p$ for all
$f \in \ell^p_A$ ($p \ge 1$, $C \ge 0$), then for every $a \in B(0, 1)$ and $c > 0$,
$c^p \mu(\{z \in B(0, 1) : c \le \|(a - z) / (1 - \overline{a} z)\|\}) \le C (\|a\|^p +
(1 - \|a\|^2)^p / (1 - \|a\|^p))$. -/
theorem mobius_levelSet_measure_le_sharp {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ} {C : ℝ}
    (hμ : ∀ f : LpAnalytic p,
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖f z‖ ^ p) ∂μ ≤ ENNReal.ofReal (C * ‖f‖ ^ p))
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal (c ^ p) *
        μ {z ∈ ball (0 : ℂ) 1 | c ≤ ‖(a - z) / (1 - starRingEnd ℂ a * z)‖} ≤
      ENNReal.ofReal (C * (‖a‖ ^ p + (1 - ‖a‖ ^ 2) ^ p / (1 - ‖a‖ ^ p))) := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have hset : {z ∈ ball (0 : ℂ) 1 | c ≤ ‖(a - z) / (1 - starRingEnd ℂ a * z)‖} =
      {z ∈ ball (0 : ℂ) 1 | c ≤ ‖LpAnalytic.mobiusSelfMap p a ha z‖} := by
    ext z; simp only [mem_sep_iff]; refine and_congr_right fun hz ↦ ?_
    rw [LpAnalytic.mobiusSelfMap_apply_of_mem p a ha hz]
  rw [hset, ← LpAnalytic.norm_mobiusSelfMap_rpow p a ha]
  exact mul_measure_levelSet_le_of_lintegral_le (zero_lt_one.trans_le hp)
    (hμ (LpAnalytic.mobiusSelfMap p a ha)) hc

/-- Möbius level-set bound (`\eqref{condsonmu}`): if $\int_{B(0, 1)} \|f(z)\|^p \, d\mu \le
C \|f\|_p^p$ for all $f \in \ell^p_A$ ($p \ge 1$, $C \ge 0$), then for every $a \in B(0, 1)$ and
$0 < c < 1$,
$c^p \mu(\{z \in B(0, 1) : c \le \|(a - z) / (1 - \overline{a} z)\|\}) \le C (\|a\|^p +
\|1 - a^2\|^p / (1 - \|a\|^p))$. -/
theorem mobius_levelSet_measure_le {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ f : LpAnalytic p,
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖f z‖ ^ p) ∂μ ≤ ENNReal.ofReal (C * ‖f‖ ^ p))
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {c : ℝ} (hc0 : 0 < c) (_hc1 : c < 1) :
    ENNReal.ofReal (c ^ p) *
        μ {z ∈ ball (0 : ℂ) 1 | c ≤ ‖(a - z) / (1 - starRingEnd ℂ a * z)‖} ≤
      ENNReal.ofReal (C * (‖a‖ ^ p + ‖1 - a ^ 2‖ ^ p / (1 - ‖a‖ ^ p))) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hap_lt : ‖a‖ ^ p < 1 := Real.rpow_lt_one (norm_nonneg a) ha_lt hp0
  have h1a2 : 1 - ‖a‖ ^ 2 ≤ ‖1 - a ^ 2‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (a ^ 2)
    rwa [norm_one, norm_pow] at htri
  refine (mobius_levelSet_measure_le_sharp hp hμ ha hc0).trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hC
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (by nlinarith [norm_nonneg a]) h1a2 hp0.le) (sub_pos.mpr hap_lt).le

/-- Evaluation-kernel level-set bound (`\eqref{samestuntlamb}`): if $\int_{B(0, 1)} \|f(z)\|^p \,
d\mu \le C \|f\|_p^p$ for all $f \in \ell^p_A$ ($p \ge 1$), then for every $a \in B(0, 1)$ and
$c > 0$, $c^p \mu(\{z \in B(0, 1) : c \le 1 / \|1 - a z\|\}) \le C / (1 - \|a\|^p)$. -/
theorem evalKernel_levelSet_measure_le {p : ℝ} (hp : 1 ≤ p) {μ : Measure ℂ} {C : ℝ}
    (hμ : ∀ f : LpAnalytic p,
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖f z‖ ^ p) ∂μ ≤ ENNReal.ofReal (C * ‖f‖ ^ p))
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal (c ^ p) * μ {z ∈ ball (0 : ℂ) 1 | c ≤ 1 / ‖1 - a * z‖} ≤
      ENNReal.ofReal (C * (1 / (1 - ‖a‖ ^ p))) := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hap_pos : 0 < 1 - ‖a‖ ^ p :=
    sub_pos.mpr (Real.rpow_lt_one (norm_nonneg a) (mem_ball_zero_iff.mp ha) hp0)
  have hset : {z ∈ ball (0 : ℂ) 1 | c ≤ 1 / ‖1 - a * z‖} =
      {z ∈ ball (0 : ℂ) 1 | c ≤ ‖LpAnalytic.evalKernel p a ha z‖} := by
    ext z; simp only [mem_sep_iff]; refine and_congr_right fun hz ↦ ?_
    rw [LpAnalytic.evalKernel_apply p a ha hz, norm_inv, one_div]
  have hnorm : ‖LpAnalytic.evalKernel p a ha‖ ^ p = 1 / (1 - ‖a‖ ^ p) := by
    rw [LpAnalytic.norm_evalKernel p a ha, Real.div_rpow zero_le_one (by positivity),
      Real.one_rpow, ← Real.rpow_mul hap_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
  rw [hset, ← hnorm]
  exact mul_measure_levelSet_le_of_lintegral_le hp0 (hμ (LpAnalytic.evalKernel p a ha)) hc

/-- Existential Möbius and evaluation-kernel level-set bounds (`\eqref{condsonmu}`,
`\eqref{samestuntlamb}`) for measures satisfying $\int_{B(0, 1)} \|f(z)\|^p \, d\mu \le
C \|f\|_p^p$ across $\ell^p_A$ ($1 < p < \infty$). -/
theorem exists_levelSet_bounds_of_lintegral_le {p : ℝ} (hp : 1 < p) {μ : Measure ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hμ : ∀ f : LpAnalytic p,
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖f z‖ ^ p) ∂μ ≤ ENNReal.ofReal (C * ‖f‖ ^ p)) :
    ∃ A₁ A₂ : ℝ, 0 ≤ A₁ ∧ 0 ≤ A₂ ∧
      (∀ a ∈ ball (0 : ℂ) 1, ∀ c : ℝ, 0 < c → c < 1 →
        ENNReal.ofReal (c ^ p) *
            μ {z ∈ ball (0 : ℂ) 1 | c ≤ ‖(a - z) / (1 - starRingEnd ℂ a * z)‖} ≤
          ENNReal.ofReal (A₁ * (‖a‖ ^ p + ‖1 - a ^ 2‖ ^ p / (1 - ‖a‖ ^ p)))) ∧
      (∀ a ∈ ball (0 : ℂ) 1, ∀ c : ℝ, 1 < c →
        ENNReal.ofReal (c ^ p) * μ {z ∈ ball (0 : ℂ) 1 | c ≤ 1 / ‖1 - a * z‖} ≤
          ENNReal.ofReal (A₂ * (1 / (1 - ‖a‖ ^ p)))) :=
  ⟨C, C, hC, hC,
    fun _ ha _ hc0 hc1 ↦ mobius_levelSet_measure_le hp.le hC hμ ha hc0 hc1,
    fun _ ha _ hc1 ↦ evalKernel_levelSet_measure_le hp.le hμ ha (zero_lt_one.trans hc1)⟩

/-- Bochner-integral counterpart of `exists_levelSet_bounds_of_lintegral_le`. -/
theorem exists_levelSet_bounds_of_integral_le {p : ℝ} (hp : 1 < p) {μ : Measure ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hμ : ∀ f : LpAnalytic p,
      IntegrableOn (fun z : ℂ ↦ ‖f z‖ ^ p) (ball (0 : ℂ) 1) μ ∧
        ∫ z in ball (0 : ℂ) 1, ‖f z‖ ^ p ∂μ ≤ C * ‖f‖ ^ p) :
    ∃ A₁ A₂ : ℝ, 0 ≤ A₁ ∧ 0 ≤ A₂ ∧
      (∀ a ∈ ball (0 : ℂ) 1, ∀ c : ℝ, 0 < c → c < 1 →
        ENNReal.ofReal (c ^ p) *
            μ {z ∈ ball (0 : ℂ) 1 | c ≤ ‖(a - z) / (1 - starRingEnd ℂ a * z)‖} ≤
          ENNReal.ofReal (A₁ * (‖a‖ ^ p + ‖1 - a ^ 2‖ ^ p / (1 - ‖a‖ ^ p)))) ∧
      (∀ a ∈ ball (0 : ℂ) 1, ∀ c : ℝ, 1 < c →
        ENNReal.ofReal (c ^ p) * μ {z ∈ ball (0 : ℂ) 1 | c ≤ 1 / ‖1 - a * z‖} ≤
          ENNReal.ofReal (A₂ * (1 / (1 - ‖a‖ ^ p)))) :=
  exists_levelSet_bounds_of_lintegral_le hp hC
    ((forall_lintegral_norm_rpow_le_iff_integrableOn_and_integral_le hp.le hC).mpr hμ)

end LevelSetEstimates

end Papers.arxiv_2210_05823

end
