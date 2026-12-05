module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marie Badreau and Frédéric Proïa,
"Consistency and asymptotic normality in a class of nearly unstable processes",
arXiv:2211.03385 (v2), https://arxiv.org/abs/2211.03385. Original paper copyright (c) 2022
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03385.Process

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Law of Large Numbers and Geometric-Decay Convergence in Probability for VAR Empirical Terms

This module formalizes the convergence-in-probability lemmas from Section 3.2 of Marie Badreau and
Frédéric Proïa, *Consistency and asymptotic normality in a class of nearly unstable processes*
(`arXiv:2211.03385v2`), together with the strong and weak laws of large numbers for the empirical
noise covariance `L_n / n`.

## Main declarations

* `IsNearlyUnstableNoise.tendsto_ae_inv_smul_varNoiseCov`,
  `IsNearlyUnstableNoise.tendsto_measureReal_inv_smul_varNoiseCov`: strong and
  weak laws of large numbers `(n : ℝ)⁻¹ • L_n → σ² K_p`.
* `IsNearlyUnstableNoise.tendsto_measureReal_inv_smul_vecMulVec_varStateArray`:
  convergence in probability `(n : ℝ)⁻¹ • (Φ_{n, n} Φ_{n, n}ᵀ) → 0` under a geometric Frobenius
  power bound `‖A_n^k‖ ≤ C r_n^k` with `(1 - r_n)⁻¹ / n → 0`.
* `IsNearlyUnstableNoise.tendsto_measureReal_inv_smul_varIsolTerm`: convergence in
  probability `(n : ℝ)⁻¹ • T_n → 0` (`\label{Lem_IsolTerm}`).
* `IsNearlyUnstableNoise.tendsto_measureReal_inv_smul_varMartTerm`: convergence in
  probability `(n : ℝ)⁻¹ • Z_n → 0` (`\label{Lem_MartTerm}`).

## Source correspondence

* Section 3.2 (`\label{Lem_IsolTerm}`, `\label{Lem_MartTerm}`, `\label{CvgL}` eq. `(3.21)`):
  `IsNearlyUnstableNoise.tendsto_ae_inv_smul_varNoiseCov`,
  `IsNearlyUnstableNoise.tendsto_measureReal_inv_smul_varNoiseCov`,
  `IsNearlyUnstableNoise.tendsto_measureReal_inv_smul_vecMulVec_varStateArray`,
  `IsNearlyUnstableNoise.tendsto_measureReal_inv_smul_varIsolTerm`,
  `IsNearlyUnstableNoise.tendsto_measureReal_inv_smul_varMartTerm`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal Function Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2211_03385

/-! ### 1. Strong and Weak Laws of Large Numbers for `L_n / n` (`\label{CvgL}`) -/

/-- **Strong law of large numbers for `varNoiseCov`**: under `IsNearlyUnstableNoise`,
`(n : ℝ)⁻¹ • L_n(ω) → σSq • Matrix.single 0 0 1` almost surely. -/
theorem IsNearlyUnstableNoise.tendsto_ae_inv_smul_varNoiseCov {p : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Φ₀ : ℕ → Ω → Fin p → ℝ}
    {ε : ℕ → Ω → ℝ} {σSq : ℝ} (h : IsNearlyUnstableNoise p P Φ₀ ε σSq) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • varNoiseCov p ε n ω) atTop
      (𝓝 (σSq • Matrix.single 0 0 1)) := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ (ε (k + 1) ω) ^ 2
  have hint : Integrable (Y 0) P := h.memLp_noise.integrable_sq
  have hindep : Pairwise ((· ⟂ᵢ[P] ·) on Y) := fun i j hij ↦ by
    have hcomp := (h.indep_noise.indepFun hij).comp
      (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    simpa [Function.comp_def, Y] using hcomp
  have hident : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦
    (h.ident_noise i).comp (measurable_id.pow_const 2)
  have hslln := strong_law_ae_real Y hint hindep hident
  rw [show ∫ ω, Y 0 ω ∂P = σSq from h.var_eq] at hslln
  filter_upwards [hslln] with ω hω
  have hcont : Continuous (fun c : ℝ ↦ c • Matrix.single (0 : Fin p) (0 : Fin p) (1 : ℝ)) :=
    continuous_id'.smul continuous_const
  have hlim_scalar :
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (ε (k + 1) ω) ^ 2)
        atTop (𝓝 σSq) := by
    refine hω.congr fun n ↦ ?_
    rw [div_eq_inv_mul]
  refine (hcont.tendsto σSq |>.comp hlim_scalar).congr fun n ↦ ?_
  simp only [Function.comp_apply, varNoiseCov_eq_sum_sq_smul_single, smul_smul]

/-- **Weak law of large numbers for `varNoiseCov`**: under `[IsProbabilityMeasure P]` and
`IsNearlyUnstableNoise`, `(n : ℝ)⁻¹ • L_n → σSq • Matrix.single 0 0 1` in probability. -/
theorem IsNearlyUnstableNoise.tendsto_measureReal_inv_smul_varNoiseCov {p : ℕ} [NeZero p]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (h : IsNearlyUnstableNoise p P Φ₀ ε σSq) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦
      P.real {ω | δ ≤ ‖(n : ℝ)⁻¹ • varNoiseCov p ε n ω - σSq • Matrix.single 0 0 1‖})
      atTop (𝓝 0) := by
  have hmeas_vec : ∀ n : ℕ, Measurable (fun ω ↦
      (WithLp.toLp 2 ((n : ℝ)⁻¹ • varNoiseCov p ε n ω).vec :
        EuclideanSpace ℝ (Fin p × Fin p))) := fun n ↦ by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin p × Fin p ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun ij ↦ ?_)
    have hsum : Measurable (fun ω ↦ ∑ k ∈ Finset.range n, (ε (k + 1) ω) ^ 2) :=
      Finset.measurable_sum _ fun k _ ↦ (h.measurable_noise k).pow_const 2
    have heq : (fun ω ↦ ((n : ℝ)⁻¹ • varNoiseCov p ε n ω).vec ij) =
        fun ω ↦ ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (ε (k + 1) ω) ^ 2) *
          Matrix.single (0 : Fin p) (0 : Fin p) (1 : ℝ) ij.2 ij.1 := by
      ext ω
      simp [varNoiseCov_eq_sum_sq_smul_single, Matrix.vec, Matrix.single_apply]
    rw [heq]
    exact (measurable_const.mul hsum).mul measurable_const
  have hae_vec : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (WithLp.toLp 2 ((n : ℝ)⁻¹ • varNoiseCov p ε n ω).vec :
        EuclideanSpace ℝ (Fin p × Fin p))) atTop
      (𝓝 (WithLp.toLp 2 (σSq • Matrix.single (0 : Fin p) (0 : Fin p) (1 : ℝ)).vec)) := by
    filter_upwards [h.tendsto_ae_inv_smul_varNoiseCov] with ω hω
    have hcont : Continuous (fun M : Matrix (Fin p) (Fin p) ℝ ↦
        (WithLp.toLp 2 M.vec : EuclideanSpace ℝ (Fin p × Fin p))) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun ij ↦ continuous_id'.matrix_elem ij.2 ij.1)
    exact (hcont.tendsto _).comp hω
  have hdist := MeasureTheory.tendsto_measureReal_dist_ge_of_tendsto_ae
    (fun n ↦ (hmeas_vec n).aemeasurable) hae_vec hδ
  have hnorm_eq : ∀ (M N : Matrix (Fin p) (Fin p) ℝ),
      dist (WithLp.toLp 2 M.vec : EuclideanSpace ℝ (Fin p × Fin p)) (WithLp.toLp 2 N.vec) =
        ‖M - N‖ := fun M N ↦ by
    rw [dist_eq_norm, ← WithLp.toLp_sub, ← Matrix.vec_sub, norm_toLp_vec_eq_frobenius]
  simpa only [hnorm_eq] using hdist

/-! ### 2. Terminal Outer Product and Isolated Boundary Term (`\label{Lem_IsolTerm}`) -/

private lemma integrable_sq_norm_of_memLp_two {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := by
  simpa using hf.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)

private lemma memLp_toLp_mulVec_init {p : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (h : IsNearlyUnstableNoise p P Φ₀ ε σSq) (M : Matrix (Fin p) (Fin p) ℝ) (n : ℕ) :
    MemLp (fun ω ↦ WithLp.toLp 2 (M.mulVec (Φ₀ n ω))) 2 P :=
  memLp_toLp_mulVec_of_memLp M (h.memLp_init n)

private lemma integrable_varStateArray {p : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ}
    {σSq : ℝ} (h : IsNearlyUnstableNoise p P Φ₀ ε σSq)
    (A : ℕ → Matrix (Fin p) (Fin p) ℝ) (n k : ℕ) :
    MemLp (fun ω ↦ WithLp.toLp 2 (varStateArray A Φ₀ ε n k ω)) 2 P := by
  have heq :
      (fun ω ↦ WithLp.toLp 2 (varStateArray A Φ₀ ε n k ω)) =
        (fun ω ↦ WithLp.toLp 2 ((A n ^ k).mulVec (Φ₀ n ω))) +
          ∑ j ∈ Finset.range k, fun ω ↦
            WithLp.toLp 2 ((A n ^ j).mulVec (arNoiseVec p ε (k - j) ω)) := by
    ext ω i; simp [varStateArray_eq_pow_add_sum]
  rw [heq]
  refine (memLp_toLp_mulVec_init h (A n ^ k) n).add
    (memLp_finsetSum' (Finset.range k) fun j hj ↦ ?_)
  have hpos : 1 ≤ k - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
  have hmem_eps : MemLp (ε (k - j)) 2 P := by
    simpa only [Nat.sub_add_cancel hpos] using h.memLp_noise_succ (k - j - 1)
  simpa only [arNoiseVec_def] using memLp_toLp_mulVec_single_of_memLp (A n ^ j) hmem_eps

private lemma integral_varStateArray_tail_norm_sq {p : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Φ₀ : ℕ → Ω → Fin p → ℝ}
    {ε : ℕ → Ω → ℝ} {σSq : ℝ} (h : IsNearlyUnstableNoise p P Φ₀ ε σSq)
    (M : Matrix (Fin p) (Fin p) ℝ) (m : ℕ) :
    ∫ ω, ‖WithLp.toLp 2 (∑ j ∈ Finset.range m, (M ^ j).mulVec (arNoiseVec p ε (m - j) ω))‖ ^ 2
      ∂P =
      σSq * ∑ j ∈ Finset.range m, ‖WithLp.toLp 2 ((M ^ j).mulVec (Pi.single 0 1))‖ ^ 2 := by
  have hint_prod (j l : ℕ) (hj : j ∈ Finset.range m) (hl : l ∈ Finset.range m) :
      Integrable (fun ω ↦ ε (m - j) ω * ε (m - l) ω) P := by
    have hj_pos : 1 ≤ m - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
    have hl_pos : 1 ≤ m - l := Nat.sub_pos_of_lt (Finset.mem_range.mp hl)
    have hmj := h.memLp_noise_succ (m - j - 1)
    have hml := h.memLp_noise_succ (m - l - 1)
    rw [Nat.sub_add_cancel hj_pos] at hmj
    rw [Nat.sub_add_cancel hl_pos] at hml
    exact hmj.integrable_mul hml
  have hnorm_expand (ω : Ω) :
      ‖WithLp.toLp 2 (∑ j ∈ Finset.range m, (M ^ j).mulVec (arNoiseVec p ε (m - j) ω))‖ ^ 2 =
        ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range m,
          (ε (m - j) ω * ε (m - l) ω) *
            ⟪WithLp.toLp 2 ((M ^ j).mulVec (Pi.single 0 1)),
              WithLp.toLp 2 ((M ^ l).mulVec (Pi.single 0 1))⟫ := by
    let v : ℕ → EuclideanSpace ℝ (Fin p) := fun j ↦
      ε (m - j) ω • WithLp.toLp 2 ((M ^ j).mulVec (Pi.single 0 1))
    have hsum :
        WithLp.toLp 2 (∑ j ∈ Finset.range m, (M ^ j).mulVec (arNoiseVec p ε (m - j) ω)) =
          ∑ j ∈ Finset.range m, v j := by
      ext i
      rw [PiLp.toLp_apply, Finset.sum_apply]
      have hrhs : (∑ j ∈ Finset.range m, v j).ofLp i =
          ∑ j ∈ Finset.range m, (v j).ofLp i := by
        induction Finset.range m using Finset.induction_on with
        | empty => simp
        | @insert a s has ih => simp [Finset.sum_insert has, ih]
      rw [hrhs]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [v, arNoiseVec_def, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        mul_one]
      ring
    rw [hsum, ← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, v, inner_smul_left, inner_smul_right, conj_trivial,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_comm]
    ring
  simp_rw [hnorm_expand]
  rw [integral_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun l hl ↦
    (hint_prod j l hj hl).mul_const _]
  have hcross (j l : ℕ) (hj : j ∈ Finset.range m) (hl : l ∈ Finset.range m) :
      ∫ ω, ε (m - j) ω * ε (m - l) ω ∂P = if j = l then σSq else 0 := by
    have hj_pos : 1 ≤ m - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
    have hl_pos : 1 ≤ m - l := Nat.sub_pos_of_lt (Finset.mem_range.mp hl)
    by_cases hjl : j = l
    · subst hjl
      simp only [ite_true, ← sq]
      simpa [Nat.sub_add_cancel hj_pos] using h.integral_sq_noise_succ (m - j - 1)
    · simp only [hjl, ite_false]
      have hne : m - j - 1 ≠ m - l - 1 := by omega
      have hind := h.indep_noise.indepFun hne
      have hmj_int : Integrable (ε (m - j)) P := by
        simpa [Nat.sub_add_cancel hj_pos] using h.integrable_noise_succ (m - j - 1)
      have hml_int : Integrable (ε (m - l)) P := by
        simpa [Nat.sub_add_cancel hl_pos] using h.integrable_noise_succ (m - l - 1)
      have hmj_mean : ∫ ω, ε (m - j) ω ∂P = 0 := by
        simpa [Nat.sub_add_cancel hj_pos] using h.integral_noise_succ (m - j - 1)
      rw [Nat.sub_add_cancel hj_pos, Nat.sub_add_cancel hl_pos] at hind
      rw [hind.integral_fun_mul_eq_mul_integral hmj_int.aestronglyMeasurable
        hml_int.aestronglyMeasurable, hmj_mean, zero_mul]
  calc
    ∑ j ∈ Finset.range m, ∫ ω, ∑ l ∈ Finset.range m,
        (ε (m - j) ω * ε (m - l) ω) *
          ⟪WithLp.toLp 2 ((M ^ j).mulVec (Pi.single 0 1)),
            WithLp.toLp 2 ((M ^ l).mulVec (Pi.single 0 1))⟫ ∂P
      = ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range m,
          (∫ ω, ε (m - j) ω * ε (m - l) ω ∂P) *
            ⟪WithLp.toLp 2 ((M ^ j).mulVec (Pi.single 0 1)),
              WithLp.toLp 2 ((M ^ l).mulVec (Pi.single 0 1))⟫ := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [integral_finsetSum _ fun l hl ↦ (hint_prod j l hj hl).mul_const _]
        refine Finset.sum_congr rfl fun l _ ↦ integral_mul_const _ _
    _ = ∑ j ∈ Finset.range m,
          σSq * ‖WithLp.toLp 2 ((M ^ j).mulVec (Pi.single 0 1))‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.sum_eq_single j]
        · rw [hcross j j hj hj, ite_eq_left rfl, real_inner_self_eq_norm_sq]
        · intro l hl hlj; rw [hcross j l hj hl, ite_eq_right hlj.symm, zero_mul]
        · intro hmem; exact (hmem hj).elim
    _ = σSq * ∑ j ∈ Finset.range m,
          ‖WithLp.toLp 2 ((M ^ j).mulVec (Pi.single 0 1))‖ ^ 2 := by
        rw [Finset.mul_sum]

/-- **Vanishing of the terminal outer-product `Φ_{n, n} Φ_{n, n}ᵀ / n` in probability**: under
`[IsProbabilityMeasure P]`, `IsNearlyUnstableNoise`, and a geometric Frobenius power bound
`‖A n ^ k‖ ≤ C * r n ^ k` (`n > n₀`, `0 ≤ r n < 1`) with `(1 - r n)⁻¹ / n → 0`,
`(n : ℝ)⁻¹ • Matrix.vecMulVec (varStateArray A Φ₀ ε n n ω) (varStateArray A Φ₀ ε n n ω)`
converges to `0` in `P.real`-probability. -/
theorem IsNearlyUnstableNoise.tendsto_measureReal_inv_smul_vecMulVec_varStateArray {p : ℕ}
    [NeZero p] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (h : IsNearlyUnstableNoise p P Φ₀ ε σSq) (A : ℕ → Matrix (Fin p) (Fin p) ℝ)
    {r : ℕ → ℝ}
    (hbound : ∃ n₀ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ n > n₀, 0 ≤ r n ∧ r n < 1 ∧ ∀ k : ℕ, ‖A n ^ k‖ ≤ C * r n ^ k)
    (hr_lim : Tendsto (fun n : ℕ ↦ (1 - r n)⁻¹ / (n : ℝ)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤
      ‖(n : ℝ)⁻¹ • Matrix.vecMulVec (varStateArray A Φ₀ ε n n ω)
        (varStateArray A Φ₀ ε n n ω)‖})
      atTop (𝓝 0) := by
  obtain ⟨n₀, C, hC_pos, hC⟩ := hbound
  let X : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ := fun n ω ↦
    (n : ℝ)⁻¹ • Matrix.vecMulVec (varStateArray A Φ₀ ε n n ω) (varStateArray A Φ₀ ε n n ω)
  have hnorm_X (n : ℕ) (ω : Ω) :
      ‖X n ω‖ = |(n : ℝ)⁻¹| * ‖WithLp.toLp 2 (varStateArray A Φ₀ ε n n ω)‖ ^ 2 := by
    simp only [X, norm_smul, Real.norm_eq_abs, frobenius_norm_vecMulVec, sq]
  have hmeas : ∀ n, Measurable (fun ω ↦ ‖X n ω‖) := fun n ↦ by
    simp_rw [hnorm_X]
    have hvn : Measurable (fun ω ↦ ‖WithLp.toLp 2 (varStateArray A Φ₀ ε n n ω)‖) :=
      ((h.stronglyMeasurable_toLp_varStateArray A n n).mono
        ((arFiltration Φ₀ ε n).le n)).measurable.norm
    exact measurable_const.mul (hvn.pow_const 2)
  have hint : ∀ᶠ n in atTop, Integrable (fun ω ↦ ‖X n ω‖) P :=
    Eventually.of_forall fun n ↦ by
      simp_rw [hnorm_X]
      exact (integrable_sq_norm_of_memLp_two (integrable_varStateArray h A n n)).const_mul _
  have hbound_int : ∀ᶠ n in atTop,
      ‖∫ ω, ‖X n ω‖ ∂P‖ ≤
        2 * C ^ 2 * ((∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P) / (n : ℝ)) +
          2 * σSq * C ^ 2 * ((1 - r n)⁻¹ / (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop (max n₀ 0)] with n hn
    have hn0 : n₀ < n := (le_max_left n₀ 0).trans_lt hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right n₀ 0).trans_lt hn)
    obtain ⟨hr0, hr1, hpow⟩ := hC n hn0
    let V : Ω → Fin p → ℝ := fun ω ↦
      ∑ j ∈ Finset.range n, (A n ^ j).mulVec (arNoiseVec p ε (n - j) ω)
    have hV_eq : (fun ω ↦ WithLp.toLp 2 (V ω)) =
        (fun ω ↦ WithLp.toLp 2 (varStateArray A Φ₀ ε n n ω)) -
          fun ω ↦ WithLp.toLp 2 ((A n ^ n).mulVec (Φ₀ n ω)) := by
      ext ω i; simp [V, varStateArray_eq_pow_add_sum]
    have hV_mem : MemLp (fun ω ↦ WithLp.toLp 2 (V ω)) 2 P := by
      rw [hV_eq]
      exact (integrable_varStateArray h A n n).sub (memLp_toLp_mulVec_init h (A n ^ n) n)
    have hpw : ∀ ω,
        ‖WithLp.toLp 2 (varStateArray A Φ₀ ε n n ω)‖ ^ 2 ≤
          2 * C ^ 2 * ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 + 2 * ‖WithLp.toLp 2 (V ω)‖ ^ 2 := by
      intro ω
      have hsplit : WithLp.toLp 2 (varStateArray A Φ₀ ε n n ω) =
          WithLp.toLp 2 ((A n ^ n).mulVec (Φ₀ n ω)) + WithLp.toLp 2 (V ω) := by
        ext i; simp [V, varStateArray_eq_pow_add_sum]
      have htri : ‖WithLp.toLp 2 (varStateArray A Φ₀ ε n n ω)‖ ≤
          ‖WithLp.toLp 2 ((A n ^ n).mulVec (Φ₀ n ω))‖ + ‖WithLp.toLp 2 (V ω)‖ := by
        rw [hsplit]; exact norm_add_le _ _
      have h1 : ‖WithLp.toLp 2 (varStateArray A Φ₀ ε n n ω)‖ ^ 2 ≤
          2 * ‖WithLp.toLp 2 ((A n ^ n).mulVec (Φ₀ n ω))‖ ^ 2 + 2 * ‖WithLp.toLp 2 (V ω)‖ ^ 2 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg
          (‖WithLp.toLp 2 ((A n ^ n).mulVec (Φ₀ n ω))‖ - ‖WithLp.toLp 2 (V ω)‖)]
      have hAn : ‖A n ^ n‖ ≤ C :=
        (hpow n).trans (mul_le_of_le_one_right hC_pos.le (pow_le_one₀ hr0 hr1.le))
      have hm := (norm_toLp_mulVec_le (A n ^ n) (Φ₀ n ω)).trans
        (mul_le_mul_of_nonneg_right hAn (norm_nonneg _))
      have h0_le : ‖WithLp.toLp 2 ((A n ^ n).mulVec (Φ₀ n ω))‖ ^ 2 ≤
          C ^ 2 * ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hm 2
      nlinarith
    have hint_le :
        ∫ ω, ‖WithLp.toLp 2 (varStateArray A Φ₀ ε n n ω)‖ ^ 2 ∂P ≤
          2 * C ^ 2 * (∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P) +
            2 * ∫ ω, ‖WithLp.toLp 2 (V ω)‖ ^ 2 ∂P := by
      have hinit_int := integrable_sq_norm_of_memLp_two (h.memLp_init n)
      have hV_int := integrable_sq_norm_of_memLp_two hV_mem
      calc
        ∫ ω, ‖WithLp.toLp 2 (varStateArray A Φ₀ ε n n ω)‖ ^ 2 ∂P
          ≤ ∫ ω, (2 * C ^ 2 * ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 +
              2 * ‖WithLp.toLp 2 (V ω)‖ ^ 2) ∂P :=
            integral_mono (integrable_sq_norm_of_memLp_two (integrable_varStateArray h A n n))
              ((hinit_int.const_mul _).add (hV_int.const_mul _)) hpw
        _ = 2 * C ^ 2 * (∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P) +
              2 * ∫ ω, ‖WithLp.toLp 2 (V ω)‖ ^ 2 ∂P := by
            rw [integral_add (hinit_int.const_mul _) (hV_int.const_mul _),
              integral_const_mul, integral_const_mul]
    have htail_bound : ∫ ω, ‖WithLp.toLp 2 (V ω)‖ ^ 2 ∂P ≤ σSq * C ^ 2 * (1 - r n)⁻¹ := by
      rw [show (fun ω ↦ ‖WithLp.toLp 2 (V ω)‖ ^ 2) = fun ω ↦
          ‖WithLp.toLp 2 (∑ j ∈ Finset.range n, (A n ^ j).mulVec (arNoiseVec p ε (n - j) ω))‖ ^ 2
        from rfl, integral_varStateArray_tail_norm_sq h (A n) n]
      have hsum_le :
          (∑ j ∈ Finset.range n, ‖WithLp.toLp 2 ((A n ^ j).mulVec (Pi.single 0 1))‖ ^ 2) ≤
            C ^ 2 * (1 - r n)⁻¹ := by
        calc
          ∑ j ∈ Finset.range n, ‖WithLp.toLp 2 ((A n ^ j).mulVec (Pi.single 0 1))‖ ^ 2
            ≤ ∑ j ∈ Finset.range n, (C * r n ^ j) ^ 2 := by
                refine Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
                refine (norm_toLp_mulVec_le (A n ^ j) (Pi.single 0 1)).trans ?_
                rw [norm_toLp_single_zero, abs_one, mul_one]; exact hpow j
          _ = C ^ 2 * ∑ j ∈ Finset.range n, ((r n) ^ 2) ^ j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ ≤ C ^ 2 * (1 - r n)⁻¹ :=
                mul_le_mul_of_nonneg_left (sum_range_pow_sq_le_inv_one_sub hr0 hr1 n) (sq_nonneg C)
      calc
        σSq * ∑ j ∈ Finset.range n, ‖WithLp.toLp 2 ((A n ^ j).mulVec (Pi.single 0 1))‖ ^ 2
          ≤ σSq * (C ^ 2 * (1 - r n)⁻¹) := mul_le_mul_of_nonneg_left hsum_le h.σSq_pos.le
        _ = σSq * C ^ 2 * (1 - r n)⁻¹ := by ring
    have hint_eq : ∫ ω, ‖X n ω‖ ∂P =
        (n : ℝ)⁻¹ * ∫ ω, ‖WithLp.toLp 2 (varStateArray A Φ₀ ε n n ω)‖ ^ 2 ∂P := by
      simp_rw [hnorm_X, abs_of_nonneg (inv_nonneg.mpr hn_pos.le), integral_const_mul]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hint_eq]
    calc
      (n : ℝ)⁻¹ * ∫ ω, ‖WithLp.toLp 2 (varStateArray A Φ₀ ε n n ω)‖ ^ 2 ∂P
        ≤ (n : ℝ)⁻¹ * (2 * C ^ 2 * (∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P) +
            2 * (σSq * C ^ 2 * (1 - r n)⁻¹)) :=
          mul_le_mul_of_nonneg_left (hint_le.trans (by linarith)) (inv_nonneg.mpr hn_pos.le)
      _ = 2 * C ^ 2 * ((∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P) / (n : ℝ)) +
            2 * σSq * C ^ 2 * ((1 - r n)⁻¹ / (n : ℝ)) := by ring
  have hrhs_lim :
      Tendsto (fun n : ℕ ↦
        2 * C ^ 2 * ((∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P) / (n : ℝ)) +
          2 * σSq * C ^ 2 * ((1 - r n)⁻¹ / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (h.init_second_moment_o_n.const_mul (2 * C ^ 2)).add (hr_lim.const_mul (2 * σSq * C ^ 2))
  exact tendsto_measureReal_norm_ge_of_tendsto_integral_norm hmeas hint
    (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound_int hrhs_lim)) hδ

/-- **Vanishing of the isolated boundary term `T_n / n` in probability** (generalizing
`\label{Lem_IsolTerm}`): under `[IsProbabilityMeasure P]`, `IsNearlyUnstableNoise`, and a geometric
Frobenius power bound `‖A n ^ k‖ ≤ C * r n ^ k` (`n > n₀`, `0 ≤ r n < 1`) with
`(1 - r n)⁻¹ / n → 0`, `(n : ℝ)⁻¹ • varIsolTerm A Φ₀ ε n` converges to `0` in `P.real`-probability.
-/
theorem IsNearlyUnstableNoise.tendsto_measureReal_inv_smul_varIsolTerm {p : ℕ} [NeZero p]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (h : IsNearlyUnstableNoise p P Φ₀ ε σSq) (A : ℕ → Matrix (Fin p) (Fin p) ℝ)
    {r : ℕ → ℝ}
    (hbound : ∃ n₀ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ n > n₀, 0 ≤ r n ∧ r n < 1 ∧ ∀ k : ℕ, ‖A n ^ k‖ ≤ C * r n ^ k)
    (hr_lim : Tendsto (fun n : ℕ ↦ (1 - r n)⁻¹ / (n : ℝ)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤ ‖(n : ℝ)⁻¹ • varIsolTerm A Φ₀ ε n ω‖})
      atTop (𝓝 0) := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hnorm0 (n : ℕ) (ω : Ω) :
      ‖(n : ℝ)⁻¹ • Matrix.vecMulVec (Φ₀ n ω) (Φ₀ n ω)‖ =
        |(n : ℝ)⁻¹| * ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 := by
    simp only [norm_smul, Real.norm_eq_abs, frobenius_norm_vecMulVec, sq]
  have hinit_meas : ∀ n : ℕ,
      Measurable (fun ω ↦ ‖(n : ℝ)⁻¹ • Matrix.vecMulVec (Φ₀ n ω) (Φ₀ n ω)‖) :=
    fun n ↦ by
      simp_rw [hnorm0]
      exact measurable_const.mul ((((PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).measurable.comp
        (h.measurable_init n)).norm).pow_const 2)
  have hinit_int : ∀ᶠ n : ℕ in atTop,
      Integrable (fun ω ↦ ‖(n : ℝ)⁻¹ • Matrix.vecMulVec (Φ₀ n ω) (Φ₀ n ω)‖) P :=
    Eventually.of_forall fun n ↦ by
      simp_rw [hnorm0]
      exact (integrable_sq_norm_of_memLp_two (h.memLp_init n)).const_mul _
  have hinit_lim_int : Tendsto (fun n : ℕ ↦
      ∫ ω, ‖(n : ℝ)⁻¹ • Matrix.vecMulVec (Φ₀ n ω) (Φ₀ n ω)‖ ∂P) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ ∫ ω, ‖(n : ℝ)⁻¹ • Matrix.vecMulVec (Φ₀ n ω) (Φ₀ n ω)‖ ∂P) =
        fun n : ℕ ↦ (∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P) / (n : ℝ) := by
      ext n
      have hfn : (fun ω ↦ ‖(n : ℝ)⁻¹ • Matrix.vecMulVec (Φ₀ n ω) (Φ₀ n ω)‖) =
          fun ω ↦ (n : ℝ)⁻¹ * ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 := by
        ext ω
        simp only [hnorm0]
        rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      rw [hfn, integral_const_mul, div_eq_inv_mul]
    rw [heq]; exact h.init_second_moment_o_n
  have hsum_prob : Tendsto (fun n : ℕ ↦
      P.real {ω | δ / 2 ≤ ‖(n : ℝ)⁻¹ • Matrix.vecMulVec (Φ₀ n ω) (Φ₀ n ω)‖} +
        P.real {ω | δ / 2 ≤ ‖(n : ℝ)⁻¹ • Matrix.vecMulVec (varStateArray A Φ₀ ε n n ω)
          (varStateArray A Φ₀ ε n n ω)‖}) atTop (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_measureReal_norm_ge_of_tendsto_integral_norm
        hinit_meas hinit_int hinit_lim_int hδ2).add
        (h.tendsto_measureReal_inv_smul_vecMulVec_varStateArray A hbound hr_lim hδ2)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum_prob
  let S₁ : Set Ω := {ω | δ / 2 ≤ ‖(n : ℝ)⁻¹ • Matrix.vecMulVec (Φ₀ n ω) (Φ₀ n ω)‖}
  let S₂ : Set Ω := {ω | δ / 2 ≤ ‖(n : ℝ)⁻¹ • Matrix.vecMulVec (varStateArray A Φ₀ ε n n ω)
    (varStateArray A Φ₀ ε n n ω)‖}
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le S₁ S₂)
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  have h1 : ‖(n : ℝ)⁻¹ • Matrix.vecMulVec (Φ₀ n ω) (Φ₀ n ω)‖ < δ / 2 :=
    lt_of_not_ge (fun hle ↦ hnot.1 hle)
  have h2 : ‖(n : ℝ)⁻¹ • Matrix.vecMulVec (varStateArray A Φ₀ ε n n ω)
      (varStateArray A Φ₀ ε n n ω)‖ < δ / 2 :=
    lt_of_not_ge (fun hle ↦ hnot.2 hle)
  have hnorm : ‖(n : ℝ)⁻¹ • varIsolTerm A Φ₀ ε n ω‖ ≤
      ‖(n : ℝ)⁻¹ • Matrix.vecMulVec (Φ₀ n ω) (Φ₀ n ω)‖ +
        ‖(n : ℝ)⁻¹ • Matrix.vecMulVec (varStateArray A Φ₀ ε n n ω)
          (varStateArray A Φ₀ ε n n ω)‖ := by
    rw [varIsolTerm_def, smul_sub]; exact norm_sub_le _ _
  exact not_le_of_gt (by linarith : ‖(n : ℝ)⁻¹ • varIsolTerm A Φ₀ ε n ω‖ < δ) hω

/-! ### 3. Cross-Product Martingale Term (`\label{Lem_MartTerm}`) -/

private lemma varMartTerm_splitting {p : ℕ} [NeZero p] {Ω : Type*}
    (A : ℕ → Matrix (Fin p) (Fin p) ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    varMartTerm A Φ₀ ε n ω =
      (∑ k ∈ Finset.range n,
        Matrix.vecMulVec ((A n ^ k).mulVec (Φ₀ n ω)) (arNoiseVec p ε (k + 1) ω)) +
      ∑ k ∈ Finset.range n,
        Matrix.vecMulVec
          (∑ j ∈ Finset.range k, (A n ^ j).mulVec (arNoiseVec p ε (k - j) ω))
          (arNoiseVec p ε (k + 1) ω) := by
  rw [varMartTerm_eq_sum_range, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [varStateArray_eq_pow_add_sum]
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.add_apply, Matrix.add_apply, arNoiseVec_apply]
  split_ifs <;> simp [add_mul]

private lemma measurable_norm_varMartTerm_init {p : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (h : IsNearlyUnstableNoise p P Φ₀ ε σSq) (A : ℕ → Matrix (Fin p) (Fin p) ℝ) (n : ℕ) :
    Measurable (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
      Matrix.vecMulVec ((A n ^ k).mulVec (Φ₀ n ω)) (arNoiseVec p ε (k + 1) ω)‖) := by
  have hmeas_elem (i j : Fin p) :
      Measurable (fun ω ↦ ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        Matrix.vecMulVec ((A n ^ k).mulVec (Φ₀ n ω)) (arNoiseVec p ε (k + 1) ω)) i j) := by
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    refine measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ ?_)
    have hm1 : Measurable (fun ω ↦ ((A n ^ k).mulVec (Φ₀ n ω)) i) := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun l _ ↦
        measurable_const.mul ((measurable_pi_apply l).comp (h.measurable_init n))
    have hm2 : Measurable (fun ω ↦ arNoiseVec p ε (k + 1) ω j) := by
      by_cases hj : j = 0
      · subst hj; simpa using h.measurable_noise k
      · simp [hj]
    exact hm1.mul hm2
  have hnorm_eq :
      (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        Matrix.vecMulVec ((A n ^ k).mulVec (Φ₀ n ω)) (arNoiseVec p ε (k + 1) ω)‖) =
      fun ω ↦ (∑ i : Fin p, ∑ j : Fin p, ‖((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        Matrix.vecMulVec ((A n ^ k).mulVec (Φ₀ n ω))
          (arNoiseVec p ε (k + 1) ω)) i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    ext ω; exact Matrix.frobenius_norm_def _
  rw [hnorm_eq]
  exact (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    ((hmeas_elem i j).norm).pow_const (2 : ℝ)).pow_const (1 / 2 : ℝ)

private lemma measurable_norm_varMartTerm_noise {p : ℕ} [NeZero p] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (h : IsNearlyUnstableNoise p P Φ₀ ε σSq) (A : ℕ → Matrix (Fin p) (Fin p) ℝ) (n : ℕ) :
    Measurable (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
      Matrix.vecMulVec
        (∑ j ∈ Finset.range k, (A n ^ j).mulVec (arNoiseVec p ε (k - j) ω))
        (arNoiseVec p ε (k + 1) ω)‖) := by
  have hmeas_elem (i l : Fin p) :
      Measurable (fun ω ↦ ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        Matrix.vecMulVec
          (∑ j ∈ Finset.range k, (A n ^ j).mulVec (arNoiseVec p ε (k - j) ω))
          (arNoiseVec p ε (k + 1) ω)) i l) := by
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    refine measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ ?_)
    have hm1 : Measurable (fun ω ↦
        (∑ j ∈ Finset.range k, (A n ^ j).mulVec (arNoiseVec p ε (k - j) ω)) i) := by
      simp only [Finset.sum_apply, Matrix.mulVec, dotProduct]
      refine Finset.measurable_sum _ fun j hj ↦ Finset.measurable_sum _ fun m _ ↦ ?_
      refine measurable_const.mul ?_
      by_cases hm : m = 0
      · subst hm
        have hkpos : 1 ≤ k - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
        simpa [Nat.sub_add_cancel hkpos] using h.measurable_noise (k - j - 1)
      · simp [hm]
    have hm2 : Measurable (fun ω ↦ arNoiseVec p ε (k + 1) ω l) := by
      by_cases hl : l = 0
      · subst hl; simpa using h.measurable_noise k
      · simp [hl]
    exact hm1.mul hm2
  have hnorm_eq :
      (fun ω ↦ ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        Matrix.vecMulVec
          (∑ j ∈ Finset.range k, (A n ^ j).mulVec (arNoiseVec p ε (k - j) ω))
          (arNoiseVec p ε (k + 1) ω)‖) =
      fun ω ↦ (∑ i : Fin p, ∑ l : Fin p, ‖((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
        Matrix.vecMulVec
          (∑ j ∈ Finset.range k, (A n ^ j).mulVec (arNoiseVec p ε (k - j) ω))
          (arNoiseVec p ε (k + 1) ω)) i l‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    ext ω; exact Matrix.frobenius_norm_def _
  rw [hnorm_eq]
  exact (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun l _ ↦
    ((hmeas_elem i l).norm).pow_const (2 : ℝ)).pow_const (1 / 2 : ℝ)

private lemma norm_sum_vecMulVec_arNoiseVec_sq {p : ℕ} [NeZero p] {Ω : Type*}
    (U : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ‖∑ k ∈ Finset.range n, Matrix.vecMulVec (U k ω) (arNoiseVec p ε (k + 1) ω)‖ ^ 2 =
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
        ⟪WithLp.toLp 2 (U k ω), WithLp.toLp 2 (U l ω)⟫ * (ε (k + 1) ω * ε (l + 1) ω) := by
  let M : ℕ → Matrix (Fin p) (Fin p) ℝ := fun k ↦
    Matrix.vecMulVec (U k ω) (arNoiseVec p ε (k + 1) ω)
  have hsum_inner : ⟪∑ k ∈ Finset.range n, M k, ∑ l ∈ Finset.range n, M l⟫ =
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, ⟪M k, M l⟫ := by
    simp only [sum_inner, inner_sum]
    rw [Finset.sum_comm]
  rw [← real_inner_self_eq_norm_sq, hsum_inner]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [M, Matrix.frobenius_real_inner_eq_sum_mul, Matrix.vecMulVec_apply, arNoiseVec_apply]
  have hj0 (a : Fin p) :
      (∑ j : Fin p, (U k ω a * (if j = 0 then ε (k + 1) ω else 0)) *
        (U l ω a * (if j = 0 then ε (l + 1) ω else 0))) =
        (U k ω a * U l ω a) * (ε (k + 1) ω * ε (l + 1) ω) := by
    rw [Finset.sum_eq_single (0 : Fin p)]
    · simp; ring
    · intro j _ hj; simp [hj]
    · intro h0; exact (h0 (Finset.mem_univ 0)).elim
  simp_rw [hj0, ← Finset.sum_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

private lemma integral_varMartTerm_init_norm_sq {p : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Φ₀ : ℕ → Ω → Fin p → ℝ}
    {ε : ℕ → Ω → ℝ} {σSq : ℝ} (h : IsNearlyUnstableNoise p P Φ₀ ε σSq)
    (A : ℕ → Matrix (Fin p) (Fin p) ℝ) (n : ℕ) :
    ∫ ω, ‖∑ k ∈ Finset.range n,
      Matrix.vecMulVec ((A n ^ k).mulVec (Φ₀ n ω)) (arNoiseVec p ε (k + 1) ω)‖ ^ 2 ∂P =
      σSq * ∑ k ∈ Finset.range n, ∫ ω, ‖WithLp.toLp 2 ((A n ^ k).mulVec (Φ₀ n ω))‖ ^ 2 ∂P := by
  let U : ℕ → Ω → Fin p → ℝ := fun k ω ↦ (A n ^ k).mulVec (Φ₀ n ω)
  have hU_mem (k : ℕ) : MemLp (fun ω ↦ WithLp.toLp 2 (U k ω)) 2 P :=
    memLp_toLp_mulVec_init h (A n ^ k) n
  have hU_indep_eps (k l : ℕ) :
      IndepFun (fun ω ↦ ⟪WithLp.toLp 2 (U k ω), WithLp.toLp 2 (U l ω)⟫)
        (fun ω ↦ ε (k + 1) ω * ε (l + 1) ω) P := by
    have hc1 : Continuous (fun v : Fin p → ℝ ↦
        (WithLp.toLp 2 ((A n ^ k).mulVec v) : EuclideanSpace ℝ (Fin p))) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum Finset.univ fun m _ ↦ continuous_const.mul (continuous_apply m))
    have hc2 : Continuous (fun v : Fin p → ℝ ↦
        (WithLp.toLp 2 ((A n ^ l).mulVec v) : EuclideanSpace ℝ (Fin p))) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum Finset.univ fun m _ ↦ continuous_const.mul (continuous_apply m))
    exact (h.indep_init n).comp (hc1.inner hc2).measurable
      ((measurable_pi_apply k).mul (measurable_pi_apply l))
  have hprod_int (k l : ℕ) :
      Integrable (fun ω ↦
        ⟪WithLp.toLp 2 (U k ω), WithLp.toLp 2 (U l ω)⟫ * (ε (k + 1) ω * ε (l + 1) ω)) P :=
    (hU_indep_eps k l).integrable_mul (integrable_inner_of_memLp_two (hU_mem k) (hU_mem l))
      ((h.memLp_noise_succ k).integrable_mul (h.memLp_noise_succ l))
  have hint_eq :
      (∫ ω, ‖∑ k ∈ Finset.range n, Matrix.vecMulVec (U k ω) (arNoiseVec p ε (k + 1) ω)‖ ^ 2 ∂P) =
        ∫ ω, ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
          ⟪WithLp.toLp 2 (U k ω), WithLp.toLp 2 (U l ω)⟫ * (ε (k + 1) ω * ε (l + 1) ω) ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ norm_sum_vecMulVec_arNoiseVec_sq U ε n ω)
  rw [hint_eq]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hprod_int k l]
  have hterm (k l : ℕ) :
      ∫ ω, ⟪WithLp.toLp 2 (U k ω), WithLp.toLp 2 (U l ω)⟫ * (ε (k + 1) ω * ε (l + 1) ω) ∂P =
        if k = l then σSq * ∫ ω, ‖WithLp.toLp 2 (U k ω)‖ ^ 2 ∂P else 0 := by
    rw [(hU_indep_eps k l).integral_fun_mul_eq_mul_integral
      (integrable_inner_of_memLp_two (hU_mem k) (hU_mem l)).aestronglyMeasurable
      ((h.memLp_noise_succ k).integrable_mul (h.memLp_noise_succ l)).aestronglyMeasurable]
    by_cases hkl : k = l
    · subst hkl
      simp only [ite_true, ← sq, h.integral_sq_noise_succ k, real_inner_self_eq_norm_sq, mul_comm]
    · simp only [hkl, ite_false]
      rw [(h.indep_noise.indepFun hkl).integral_fun_mul_eq_mul_integral
        (h.integrable_noise_succ k).aestronglyMeasurable
        (h.integrable_noise_succ l).aestronglyMeasurable,
        h.integral_noise_succ k, zero_mul, mul_zero]
  calc
    ∑ k ∈ Finset.range n, ∫ ω, ∑ l ∈ Finset.range n,
        ⟪WithLp.toLp 2 (U k ω), WithLp.toLp 2 (U l ω)⟫ * (ε (k + 1) ω * ε (l + 1) ω) ∂P
      = ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
          ∫ ω, ⟪WithLp.toLp 2 (U k ω), WithLp.toLp 2 (U l ω)⟫ *
            (ε (k + 1) ω * ε (l + 1) ω) ∂P :=
        Finset.sum_congr rfl fun k _ ↦ integral_finsetSum _ fun l _ ↦ hprod_int k l
    _ = ∑ k ∈ Finset.range n, σSq * ∫ ω, ‖WithLp.toLp 2 (U k ω)‖ ^ 2 ∂P := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.sum_eq_single k]
        · rw [hterm k k, ite_eq_left rfl]
        · intro l _ hlk; rw [hterm k l, ite_eq_right hlk.symm]
        · intro hmem; exact (hmem hk).elim
    _ = σSq * ∑ k ∈ Finset.range n, ∫ ω, ‖WithLp.toLp 2 (U k ω)‖ ^ 2 ∂P := by rw [Finset.mul_sum]

private lemma integral_varMartTerm_noise_norm_sq {p : ℕ} [NeZero p] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Φ₀ : ℕ → Ω → Fin p → ℝ}
    {ε : ℕ → Ω → ℝ} {σSq : ℝ} (h : IsNearlyUnstableNoise p P Φ₀ ε σSq)
    (A : ℕ → Matrix (Fin p) (Fin p) ℝ) (n : ℕ) :
    ∫ ω, ‖∑ k ∈ Finset.range n,
      Matrix.vecMulVec
        (∑ j ∈ Finset.range k, (A n ^ j).mulVec (arNoiseVec p ε (k - j) ω))
        (arNoiseVec p ε (k + 1) ω)‖ ^ 2 ∂P =
      σSq ^ 2 * ∑ k ∈ Finset.range n,
        ∑ j ∈ Finset.range k, ‖WithLp.toLp 2 ((A n ^ j).mulVec (Pi.single 0 1))‖ ^ 2 := by
  let V : ℕ → Ω → Fin p → ℝ := fun k ω ↦
    ∑ j ∈ Finset.range k, (A n ^ j).mulVec (arNoiseVec p ε (k - j) ω)
  have hV_eq (k : ℕ) : (fun ω ↦ WithLp.toLp 2 (V k ω)) =
      (fun ω ↦ WithLp.toLp 2 (varStateArray A Φ₀ ε n k ω)) -
        fun ω ↦ WithLp.toLp 2 ((A n ^ k).mulVec (Φ₀ n ω)) := by
    ext ω i; simp [V, varStateArray_eq_pow_add_sum]
  have hV_sm (k : ℕ) :
      StronglyMeasurable[arFiltration Φ₀ ε n k] (fun ω ↦ WithLp.toLp 2 (V k ω)) := by
    rw [hV_eq k]
    have h0 : StronglyMeasurable[arFiltration Φ₀ ε n k]
        (fun ω ↦ WithLp.toLp 2 ((A n ^ k).mulVec (Φ₀ n ω))) := by
      have hc : Continuous (fun v : Fin p → ℝ ↦
          (WithLp.toLp 2 ((A n ^ k).mulVec v) : EuclideanSpace ℝ (Fin p))) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
          simp only [Matrix.mulVec, dotProduct]
          exact continuous_finsetSum Finset.univ fun m _ ↦
            continuous_const.mul (continuous_apply m))
      have hΦ₀ : Measurable[arFiltration Φ₀ ε n k] (Φ₀ n) := by
        rw [arFiltration_apply_of_measurable (h.measurable_init n) fun j _ ↦ h.measurable_noise j]
        exact measurable_fst.comp (comap_measurable _)
      exact hc.stronglyMeasurable.comp_measurable hΦ₀
    exact (h.stronglyMeasurable_toLp_varStateArray A n k).sub h0
  have hV_mem (k : ℕ) : MemLp (fun ω ↦ WithLp.toLp 2 (V k ω)) 2 P := by
    rw [hV_eq k]
    exact (integrable_varStateArray h A n k).sub (memLp_toLp_mulVec_init h (A n ^ k) n)
  have hV_indep_diag (k : ℕ) :
      IndepFun (fun ω ↦ ‖WithLp.toLp 2 (V k ω)‖ ^ 2) (fun ω ↦ (ε (k + 1) ω) ^ 2) P := by
    have hm_ar : arFiltration Φ₀ ε n k =
        MeasurableSpace.comap
          (fun ω ↦ (Φ₀ n ω, fun i : Fin k ↦ ε (i.val + 1) ω)) inferInstance :=
      arFiltration_apply_of_measurable (h.measurable_init n) fun j _ ↦ h.measurable_noise j
    have hm1 : Measurable[MeasurableSpace.comap
        (fun ω ↦ (Φ₀ n ω, fun i : Fin k ↦ ε (i.val + 1) ω)) inferInstance]
        (fun ω ↦ ‖WithLp.toLp 2 (V k ω)‖ ^ 2) := by
      have hsm_norm : StronglyMeasurable[arFiltration Φ₀ ε n k]
          (fun ω ↦ ‖WithLp.toLp 2 (V k ω)‖ ^ 2) :=
        ((hV_sm k).norm).pow 2
      rw [← hm_ar]
      exact hsm_norm.measurable
    have hsq_le : MeasurableSpace.comap (fun ω ↦ (ε (k + 1) ω) ^ 2) Real.measurableSpace ≤
        MeasurableSpace.comap (ε (k + 1)) Real.measurableSpace := by
      rw [show (fun ω ↦ (ε (k + 1) ω) ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ ε (k + 1) from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_id.pow_const 2).comap_le
    exact indep_of_indep_of_le (h.indepFun_init_prefix_noise_succ n k) hm1.comap_le hsq_le
  have hcross_indep (k l : ℕ) (hkl : k < l) :
      IndepFun (fun ω ↦ ⟪WithLp.toLp 2 (V k ω), WithLp.toLp 2 (V l ω)⟫ * ε (k + 1) ω)
        (ε (l + 1)) P := by
    have hm_ar : arFiltration Φ₀ ε n l =
        MeasurableSpace.comap
          (fun ω ↦ (Φ₀ n ω, fun i : Fin l ↦ ε (i.val + 1) ω)) inferInstance :=
      arFiltration_apply_of_measurable (h.measurable_init n) fun j _ ↦ h.measurable_noise j
    have hk_sm : StronglyMeasurable[arFiltration Φ₀ ε n l]
        (fun ω ↦ WithLp.toLp 2 (V k ω)) :=
      (hV_sm k).mono ((arFiltration Φ₀ ε n).mono hkl.le)
    have heps_sm : Measurable[arFiltration Φ₀ ε n l] (ε (k + 1)) := by
      rw [hm_ar]
      let g : ((Fin p → ℝ) × (Fin l → ℝ)) → ℝ := fun q ↦ q.2 ⟨k, hkl⟩
      have hg : Measurable g := (measurable_pi_apply (⟨k, hkl⟩ : Fin l)).comp measurable_snd
      exact hg.comp (comap_measurable _)
    have hm1 : Measurable[MeasurableSpace.comap
        (fun ω ↦ (Φ₀ n ω, fun i : Fin l ↦ ε (i.val + 1) ω)) inferInstance]
        (fun ω ↦ ⟪WithLp.toLp 2 (V k ω), WithLp.toLp 2 (V l ω)⟫ * ε (k + 1) ω) := by
      rw [← hm_ar]
      have hinner_m : Measurable[arFiltration Φ₀ ε n l]
          (fun ω ↦ ⟪WithLp.toLp 2 (V k ω), WithLp.toLp 2 (V l ω)⟫) :=
        ((hk_sm.inner (hV_sm l)).mono le_rfl).measurable
      exact hinner_m.mul heps_sm
    exact indep_of_indep_of_le_left (h.indepFun_init_prefix_noise_succ n l) hm1.comap_le
  have hint_eq :
      (∫ ω, ‖∑ k ∈ Finset.range n, Matrix.vecMulVec (V k ω) (arNoiseVec p ε (k + 1) ω)‖ ^ 2 ∂P) =
        ∫ ω, ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
          ⟪WithLp.toLp 2 (V k ω), WithLp.toLp 2 (V l ω)⟫ * (ε (k + 1) ω * ε (l + 1) ω) ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ norm_sum_vecMulVec_arNoiseVec_sq V ε n ω)
  change (∫ ω, ‖∑ k ∈ Finset.range n, Matrix.vecMulVec (V k ω)
      (arNoiseVec p ε (k + 1) ω)‖ ^ 2 ∂P) = _
  rw [hint_eq]
  have hdiag_int (m : ℕ) :
      Integrable (fun ω ↦ ‖WithLp.toLp 2 (V m ω)‖ ^ 2 * (ε (m + 1) ω) ^ 2) P :=
    (hV_indep_diag m).integrable_mul
      (by simpa using (hV_mem m).integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp))
      (h.integrable_sq_noise_succ m)
  have hm_smul (m : ℕ) : MemLp (fun ω ↦ ε (m + 1) ω • WithLp.toLp 2 (V m ω)) 2 P := by
    refine (memLp_two_iff_integrable_sq_norm
      ((h.measurable_noise m).aestronglyMeasurable.smul (hV_mem m).aestronglyMeasurable)).mpr ?_
    have heq : (fun ω ↦ ‖(ε (m + 1) • fun ω ↦ WithLp.toLp 2 (V m ω)) ω‖ ^ 2) =
        fun ω ↦ ‖WithLp.toLp 2 (V m ω)‖ ^ 2 * (ε (m + 1) ω) ^ 2 := by
      ext ω
      change ‖ε (m + 1) ω • WithLp.toLp 2 (V m ω)‖ ^ 2 = _
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
    rw [heq]; exact hdiag_int m
  have hprod_int (k l : ℕ) :
      Integrable (fun ω ↦
        ⟪WithLp.toLp 2 (V k ω), WithLp.toLp 2 (V l ω)⟫ * (ε (k + 1) ω * ε (l + 1) ω)) P := by
    have hint := integrable_inner_of_memLp_two (hm_smul k) (hm_smul l)
    refine hint.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [inner_smul_left, inner_smul_right, conj_trivial]; ring
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hprod_int k l]
  have hcross_lt (k l : ℕ) (hkl : k < l) :
      ∫ ω, ⟪WithLp.toLp 2 (V k ω), WithLp.toLp 2 (V l ω)⟫ * (ε (k + 1) ω * ε (l + 1) ω) ∂P = 0 := by
    have heq :
        (fun ω ↦ ⟪WithLp.toLp 2 (V k ω), WithLp.toLp 2 (V l ω)⟫ * (ε (k + 1) ω * ε (l + 1) ω)) =
          fun ω ↦ (⟪WithLp.toLp 2 (V k ω), WithLp.toLp 2 (V l ω)⟫ * ε (k + 1) ω) * ε (l + 1) ω := by
      ext ω; ring
    have hint_left :
        Integrable (fun ω ↦ ⟪WithLp.toLp 2 (V k ω), WithLp.toLp 2 (V l ω)⟫ * ε (k + 1) ω) P := by
      refine (integrable_inner_of_memLp_two (hm_smul k) (hV_mem l)).congr
        (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [inner_smul_left, conj_trivial]; ring
    rw [heq, (hcross_indep k l hkl).integral_fun_mul_eq_mul_integral hint_left.aestronglyMeasurable
      (h.integrable_noise_succ l).aestronglyMeasurable, h.integral_noise_succ l, mul_zero]
  have hterm (k l : ℕ) :
      ∫ ω, ⟪WithLp.toLp 2 (V k ω), WithLp.toLp 2 (V l ω)⟫ * (ε (k + 1) ω * ε (l + 1) ω) ∂P =
        if k = l then σSq * ∫ ω, ‖WithLp.toLp 2 (V k ω)‖ ^ 2 ∂P else 0 := by
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · rw [ite_eq_right hkl.ne]; exact hcross_lt k l hkl
    · rw [ite_eq_left rfl]
      have heq :
          (fun ω ↦ ⟪WithLp.toLp 2 (V k ω), WithLp.toLp 2 (V k ω)⟫ *
            (ε (k + 1) ω * ε (k + 1) ω)) =
            fun ω ↦ ‖WithLp.toLp 2 (V k ω)‖ ^ 2 * (ε (k + 1) ω) ^ 2 := by
        ext ω; rw [real_inner_self_eq_norm_sq, ← sq]
      have hV_sq_meas : AEStronglyMeasurable (fun ω ↦ ‖WithLp.toLp 2 (V k ω)‖ ^ 2) P :=
        (((hV_sm k).mono ((arFiltration Φ₀ ε n).le k)).norm.pow 2).aestronglyMeasurable
      rw [heq, (hV_indep_diag k).integral_fun_mul_eq_mul_integral hV_sq_meas
        (h.integrable_sq_noise_succ k).aestronglyMeasurable, h.integral_sq_noise_succ k, mul_comm]
    · rw [ite_eq_right hlk.ne']
      have heq_sym :
          (fun ω ↦ ⟪WithLp.toLp 2 (V k ω), WithLp.toLp 2 (V l ω)⟫ *
            (ε (k + 1) ω * ε (l + 1) ω)) =
            fun ω ↦ ⟪WithLp.toLp 2 (V l ω), WithLp.toLp 2 (V k ω)⟫ *
              (ε (l + 1) ω * ε (k + 1) ω) := by
        ext ω; rw [real_inner_comm, mul_comm (ε (k + 1) ω) (ε (l + 1) ω)]
      rw [heq_sym]; exact hcross_lt l k hlk
  have hV_int_sq (k : ℕ) :
      ∫ ω, ‖WithLp.toLp 2 (V k ω)‖ ^ 2 ∂P =
        σSq * ∑ j ∈ Finset.range k, ‖WithLp.toLp 2 ((A n ^ j).mulVec (Pi.single 0 1))‖ ^ 2 :=
    integral_varStateArray_tail_norm_sq h (A n) k
  calc
    ∑ k ∈ Finset.range n, ∫ ω, ∑ l ∈ Finset.range n,
        ⟪WithLp.toLp 2 (V k ω), WithLp.toLp 2 (V l ω)⟫ * (ε (k + 1) ω * ε (l + 1) ω) ∂P
      = ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
          ∫ ω, ⟪WithLp.toLp 2 (V k ω), WithLp.toLp 2 (V l ω)⟫ *
            (ε (k + 1) ω * ε (l + 1) ω) ∂P :=
        Finset.sum_congr rfl fun k _ ↦ integral_finsetSum _ fun l _ ↦ hprod_int k l
    _ = ∑ k ∈ Finset.range n, σSq * ∫ ω, ‖WithLp.toLp 2 (V k ω)‖ ^ 2 ∂P := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.sum_eq_single k]
        · rw [hterm k k, ite_eq_left rfl]
        · intro l _ hlk; rw [hterm k l, ite_eq_right hlk.symm]
        · intro hmem; exact (hmem hk).elim
    _ = σSq ^ 2 * ∑ k ∈ Finset.range n,
          ∑ j ∈ Finset.range k, ‖WithLp.toLp 2 ((A n ^ j).mulVec (Pi.single 0 1))‖ ^ 2 := by
        simp_rw [hV_int_sq, ← mul_assoc, ← sq, ← Finset.mul_sum]

/-- **Vanishing of the cross-product martingale term `Z_n / n` in probability** (generalizing
`\label{Lem_MartTerm}`): under `[IsProbabilityMeasure P]`, `IsNearlyUnstableNoise`, and a
geometric Frobenius power bound `‖A n ^ k‖ ≤ C * r n ^ k` (`n > n₀`, `0 ≤ r n < 1`) with
`(1 - r n)⁻¹ / n → 0`, `(n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n` converges to `0` in
`P.real`-probability. -/
theorem IsNearlyUnstableNoise.tendsto_measureReal_inv_smul_varMartTerm {p : ℕ} [NeZero p]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (h : IsNearlyUnstableNoise p P Φ₀ ε σSq) (A : ℕ → Matrix (Fin p) (Fin p) ℝ)
    {r : ℕ → ℝ}
    (hbound : ∃ n₀ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ n > n₀, 0 ≤ r n ∧ r n < 1 ∧ ∀ k : ℕ, ‖A n ^ k‖ ≤ C * r n ^ k)
    (hr_lim : Tendsto (fun n : ℕ ↦ (1 - r n)⁻¹ / (n : ℝ)) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤ ‖(n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω‖})
      atTop (𝓝 0) := by
  obtain ⟨n₀, C, hC_pos, hC⟩ := hbound
  have hδ2 : 0 < δ / 2 := half_pos hδ
  let Z1 : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ := fun n ω ↦
    (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
      Matrix.vecMulVec ((A n ^ k).mulVec (Φ₀ n ω)) (arNoiseVec p ε (k + 1) ω)
  let Z2 : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ := fun n ω ↦
    (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
      Matrix.vecMulVec
        (∑ j ∈ Finset.range k, (A n ^ j).mulVec (arNoiseVec p ε (k - j) ω))
        (arNoiseVec p ε (k + 1) ω)
  have hZ1_meas : ∀ n, Measurable (fun ω ↦ ‖Z1 n ω‖) := measurable_norm_varMartTerm_init h A
  have hZ2_meas : ∀ n, Measurable (fun ω ↦ ‖Z2 n ω‖) := measurable_norm_varMartTerm_noise h A
  have hZ1_int_sq : ∀ᶠ n in atTop, Integrable (fun ω ↦ ‖Z1 n ω‖ ^ 2) P :=
    Eventually.of_forall fun n ↦ by
      have hterm_mem (k : ℕ) :
          MemLp (fun ω ↦ WithLp.toLp 2 (Matrix.vecMulVec ((A n ^ k).mulVec (Φ₀ n ω))
            (arNoiseVec p ε (k + 1) ω)).vec) 2 P := by
        refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
        · exact ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun ij ↦ by
            simp only [Matrix.vec]
            have hm1 : Measurable (fun ω ↦ ((A n ^ k).mulVec (Φ₀ n ω)) ij.2) := by
              simp only [Matrix.mulVec, dotProduct]
              exact Finset.measurable_sum _ fun l _ ↦
                measurable_const.mul ((measurable_pi_apply l).comp (h.measurable_init n))
            have hm2 : Measurable (fun ω ↦ arNoiseVec p ε (k + 1) ω ij.1) := by
              by_cases hj : ij.1 = 0
              · simp [hj, h.measurable_noise k]
              · simp [hj]
            exact hm1.mul hm2)).aestronglyMeasurable
        · have hnorm_eq :
              (fun ω ↦ ‖WithLp.toLp 2 (Matrix.vecMulVec ((A n ^ k).mulVec (Φ₀ n ω))
                (arNoiseVec p ε (k + 1) ω)).vec‖ ^ 2) =
                fun ω ↦ ‖WithLp.toLp 2 ((A n ^ k).mulVec (Φ₀ n ω))‖ ^ 2 *
                  (ε (k + 1) ω) ^ 2 := by
            ext ω
            rw [norm_toLp_vec_eq_frobenius, frobenius_norm_vecMulVec, norm_toLp_arNoiseVec,
              mul_pow, sq_abs]
          rw [hnorm_eq]
          have hind : IndepFun (fun ω ↦ ‖WithLp.toLp 2 ((A n ^ k).mulVec (Φ₀ n ω))‖ ^ 2)
              (fun ω ↦ (ε (k + 1) ω) ^ 2) P := by
            have hc : Continuous (fun v : Fin p → ℝ ↦
                ‖WithLp.toLp 2 ((A n ^ k).mulVec v)‖ ^ 2) :=
              (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
                simp only [Matrix.mulVec, dotProduct]
                exact continuous_finsetSum Finset.univ fun m _ ↦
                  continuous_const.mul (continuous_apply m))).norm).pow 2
            exact (h.indep_init n).comp hc.measurable ((measurable_pi_apply k).pow_const 2)
          have hinit_sq :
              Integrable (fun ω ↦ ‖WithLp.toLp 2 ((A n ^ k).mulVec (Φ₀ n ω))‖ ^ 2) P := by
            simpa using (memLp_toLp_mulVec_init h (A n ^ k) n).integrable_norm_rpow
              (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)
          exact hind.integrable_mul hinit_sq (h.integrable_sq_noise_succ k)
      have hsum_mem : MemLp (fun ω ↦ WithLp.toLp 2 (Z1 n ω).vec) 2 P := by
        have heq : (fun ω ↦ WithLp.toLp 2 (Z1 n ω).vec) =
            (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, fun ω ↦
              WithLp.toLp 2 (Matrix.vecMulVec ((A n ^ k).mulVec (Φ₀ n ω))
                (arNoiseVec p ε (k + 1) ω)).vec := by
          ext ω ij
          have hsum_ofLp : (∑ k ∈ Finset.range n,
              WithLp.toLp 2 (Matrix.vecMulVec ((A n ^ k).mulVec (Φ₀ n ω))
                (arNoiseVec p ε (k + 1) ω)).vec).ofLp ij =
              ∑ k ∈ Finset.range n,
                (Matrix.vecMulVec ((A n ^ k).mulVec (Φ₀ n ω))
                  (arNoiseVec p ε (k + 1) ω)).vec ij := by
            induction Finset.range n using Finset.induction_on with
            | empty => simp
            | @insert a s has ih => simp [Finset.sum_insert has, ih]
          simp only [Z1, Pi.smul_apply, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
            hsum_ofLp, Matrix.vec_smul, Matrix.vec_sum]
        rw [heq]
        exact (memLp_finsetSum' (Finset.range n) fun k _ ↦ hterm_mem k).const_smul (n : ℝ)⁻¹
      have hsq : Integrable (fun ω ↦ ‖WithLp.toLp 2 (Z1 n ω).vec‖ ^ 2) P := by
        simpa using hsum_mem.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)
      refine hsq.congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [norm_toLp_vec_eq_frobenius]
  have hZ2_int_sq : ∀ᶠ n in atTop, Integrable (fun ω ↦ ‖Z2 n ω‖ ^ 2) P :=
    Eventually.of_forall fun n ↦ by
      have hterm_mem (k : ℕ) :
          MemLp (fun ω ↦ WithLp.toLp 2 (Matrix.vecMulVec
            (∑ j ∈ Finset.range k, (A n ^ j).mulVec (arNoiseVec p ε (k - j) ω))
            (arNoiseVec p ε (k + 1) ω)).vec) 2 P := by
        refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
        · exact ((PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun ij ↦ by
            simp only [Matrix.vec]
            have hm1 : Measurable (fun ω ↦
                (∑ j ∈ Finset.range k, (A n ^ j).mulVec (arNoiseVec p ε (k - j) ω)) ij.2) := by
              simp only [Finset.sum_apply, Matrix.mulVec, dotProduct]
              refine Finset.measurable_sum _ fun j hj ↦ Finset.measurable_sum _ fun m _ ↦
                measurable_const.mul ?_
              by_cases hm : m = 0
              · subst hm
                have hkpos : 1 ≤ k - j := Nat.sub_pos_of_lt (Finset.mem_range.mp hj)
                simpa [Nat.sub_add_cancel hkpos] using h.measurable_noise (k - j - 1)
              · simp [hm]
            have hm2 : Measurable (fun ω ↦ arNoiseVec p ε (k + 1) ω ij.1) := by
              by_cases hl : ij.1 = 0
              · simp [hl, h.measurable_noise k]
              · simp [hl]
            exact hm1.mul hm2)).aestronglyMeasurable
        · let V : Ω → Fin p → ℝ := fun ω ↦
            ∑ j ∈ Finset.range k, (A n ^ j).mulVec (arNoiseVec p ε (k - j) ω)
          have hnorm_eq :
              (fun ω ↦ ‖WithLp.toLp 2 (Matrix.vecMulVec (V ω)
                (arNoiseVec p ε (k + 1) ω)).vec‖ ^ 2) =
                fun ω ↦ ‖WithLp.toLp 2 (V ω)‖ ^ 2 * (ε (k + 1) ω) ^ 2 := by
            ext ω
            rw [norm_toLp_vec_eq_frobenius, frobenius_norm_vecMulVec, norm_toLp_arNoiseVec,
              mul_pow, sq_abs]
          rw [hnorm_eq]
          have hV_eq : (fun ω ↦ WithLp.toLp 2 (V ω)) =
              (fun ω ↦ WithLp.toLp 2 (varStateArray A Φ₀ ε n k ω)) -
                fun ω ↦ WithLp.toLp 2 ((A n ^ k).mulVec (Φ₀ n ω)) := by
            ext ω i; simp [V, varStateArray_eq_pow_add_sum]
          have hV_mem : MemLp (fun ω ↦ WithLp.toLp 2 (V ω)) 2 P := by
            rw [hV_eq]
            exact (integrable_varStateArray h A n k).sub (memLp_toLp_mulVec_init h (A n ^ k) n)
          have hind : IndepFun (fun ω ↦ ‖WithLp.toLp 2 (V ω)‖ ^ 2)
              (fun ω ↦ (ε (k + 1) ω) ^ 2) P := by
            have hm_ar : arFiltration Φ₀ ε n k =
                MeasurableSpace.comap
                  (fun ω ↦ (Φ₀ n ω, fun i : Fin k ↦ ε (i.val + 1) ω)) inferInstance :=
              arFiltration_apply_of_measurable (h.measurable_init n) fun j _ ↦ h.measurable_noise j
            have hc : Continuous (fun v : Fin p → ℝ ↦
                (WithLp.toLp 2 ((A n ^ k).mulVec v) : EuclideanSpace ℝ (Fin p))) :=
              (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
                simp only [Matrix.mulVec, dotProduct]
                exact continuous_finsetSum Finset.univ fun m _ ↦
                  continuous_const.mul (continuous_apply m))
            have hΦ₀ : Measurable[arFiltration Φ₀ ε n k] (Φ₀ n) := by
              rw [hm_ar]; exact measurable_fst.comp (comap_measurable _)
            have hV_sm : StronglyMeasurable[arFiltration Φ₀ ε n k]
                (fun ω ↦ WithLp.toLp 2 (V ω)) := by
              rw [hV_eq]
              exact (h.stronglyMeasurable_toLp_varStateArray A n k).sub
                (hc.stronglyMeasurable.comp_measurable hΦ₀)
            have hm_sq : Measurable[MeasurableSpace.comap
                (fun ω ↦ (Φ₀ n ω, fun i : Fin k ↦ ε (i.val + 1) ω)) inferInstance]
                (fun ω ↦ ‖WithLp.toLp 2 (V ω)‖ ^ 2) := by
              have hsm_norm : StronglyMeasurable[arFiltration Φ₀ ε n k]
                  (fun ω ↦ ‖WithLp.toLp 2 (V ω)‖ ^ 2) :=
                ((hV_sm.norm).pow 2)
              rw [← hm_ar]
              exact hsm_norm.measurable
            have hsq_le : MeasurableSpace.comap (fun ω ↦ (ε (k + 1) ω) ^ 2) Real.measurableSpace ≤
                MeasurableSpace.comap (ε (k + 1)) Real.measurableSpace := by
              rw [show (fun ω ↦ (ε (k + 1) ω) ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ ε (k + 1) from rfl,
                ← MeasurableSpace.comap_comp]
              exact MeasurableSpace.comap_mono (measurable_id.pow_const 2).comap_le
            exact indep_of_indep_of_le (h.indepFun_init_prefix_noise_succ n k) hm_sq.comap_le hsq_le
          have hV_sq : Integrable (fun ω ↦ ‖WithLp.toLp 2 (V ω)‖ ^ 2) P := by
            simpa using hV_mem.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)
          exact hind.integrable_mul hV_sq (h.integrable_sq_noise_succ k)
      have hsum_mem : MemLp (fun ω ↦ WithLp.toLp 2 (Z2 n ω).vec) 2 P := by
        have heq : (fun ω ↦ WithLp.toLp 2 (Z2 n ω).vec) =
            (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, fun ω ↦
              WithLp.toLp 2 (Matrix.vecMulVec
                (∑ j ∈ Finset.range k, (A n ^ j).mulVec (arNoiseVec p ε (k - j) ω))
                (arNoiseVec p ε (k + 1) ω)).vec := by
          ext ω ij
          have hsum_ofLp : (∑ k ∈ Finset.range n, WithLp.toLp 2 (Matrix.vecMulVec
              (∑ j ∈ Finset.range k, (A n ^ j).mulVec (arNoiseVec p ε (k - j) ω))
              (arNoiseVec p ε (k + 1) ω)).vec).ofLp ij =
              ∑ k ∈ Finset.range n, (Matrix.vecMulVec
                (∑ j ∈ Finset.range k, (A n ^ j).mulVec (arNoiseVec p ε (k - j) ω))
                (arNoiseVec p ε (k + 1) ω)).vec ij := by
            induction Finset.range n using Finset.induction_on with
            | empty => simp
            | @insert a s has ih => simp [Finset.sum_insert has, ih]
          simp only [Z2, Pi.smul_apply, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
            hsum_ofLp, Matrix.vec_smul, Matrix.vec_sum]
        rw [heq]
        exact (memLp_finsetSum' (Finset.range n) fun k _ ↦ hterm_mem k).const_smul (n : ℝ)⁻¹
      have hsq : Integrable (fun ω ↦ ‖WithLp.toLp 2 (Z2 n ω).vec‖ ^ 2) P := by
        simpa using hsum_mem.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)
      refine hsq.congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [norm_toLp_vec_eq_frobenius]
  have hZ1_bound : ∀ᶠ n in atTop,
      ‖∫ ω, ‖Z1 n ω‖ ^ 2 ∂P‖ ≤
        σSq * C ^ 2 * ((1 - r n)⁻¹ / (n : ℝ)) *
          ((∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P) / (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop (max n₀ 0)] with n hn
    have hn0 : n₀ < n := (le_max_left n₀ 0).trans_lt hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right n₀ 0).trans_lt hn)
    obtain ⟨hr0, hr1, hpow⟩ := hC n hn0
    have hint_eq :
        ∫ ω, ‖Z1 n ω‖ ^ 2 ∂P =
          ((n : ℝ) ^ 2)⁻¹ * ∫ ω, ‖∑ k ∈ Finset.range n,
            Matrix.vecMulVec ((A n ^ k).mulVec (Φ₀ n ω)) (arNoiseVec p ε (k + 1) ω)‖ ^ 2 ∂P := by
      have heq : (fun ω ↦ ‖Z1 n ω‖ ^ 2) =
          fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * ‖∑ k ∈ Finset.range n,
            Matrix.vecMulVec ((A n ^ k).mulVec (Φ₀ n ω)) (arNoiseVec p ε (k + 1) ω)‖ ^ 2 := by
        ext ω
        simp only [Z1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le),
          mul_pow, inv_pow]
      rw [heq, integral_const_mul]
    have hsum_k :
        (∑ k ∈ Finset.range n, ∫ ω, ‖WithLp.toLp 2 ((A n ^ k).mulVec (Φ₀ n ω))‖ ^ 2 ∂P) ≤
          C ^ 2 * (1 - r n)⁻¹ * ∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P := by
      have hinit_int := integrable_sq_norm_of_memLp_two (h.memLp_init n)
      have hterm_le (k : ℕ) :
          ∫ ω, ‖WithLp.toLp 2 ((A n ^ k).mulVec (Φ₀ n ω))‖ ^ 2 ∂P ≤
            C ^ 2 * ((r n) ^ 2) ^ k * ∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P := by
        have hp_int := integrable_sq_norm_of_memLp_two (memLp_toLp_mulVec_init h (A n ^ k) n)
        calc
          ∫ ω, ‖WithLp.toLp 2 ((A n ^ k).mulVec (Φ₀ n ω))‖ ^ 2 ∂P
            ≤ ∫ ω, (C ^ 2 * ((r n) ^ 2) ^ k) * ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P := by
                refine integral_mono hp_int (hinit_int.const_mul _) fun ω ↦ ?_
                have hm := (norm_toLp_mulVec_le (A n ^ k) (Φ₀ n ω)).trans
                  (mul_le_mul_of_nonneg_right (hpow k) (norm_nonneg _))
                have hsq := pow_le_pow_left₀ (norm_nonneg _) hm 2
                calc
                  ‖WithLp.toLp 2 ((A n ^ k).mulVec (Φ₀ n ω))‖ ^ 2 ≤
                      (C * r n ^ k * ‖WithLp.toLp 2 (Φ₀ n ω)‖) ^ 2 := hsq
                  _ = C ^ 2 * ((r n) ^ 2) ^ k * ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 := by ring
          _ = C ^ 2 * ((r n) ^ 2) ^ k * ∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P :=
                integral_const_mul _ _
      calc
        ∑ k ∈ Finset.range n, ∫ ω, ‖WithLp.toLp 2 ((A n ^ k).mulVec (Φ₀ n ω))‖ ^ 2 ∂P
          ≤ ∑ k ∈ Finset.range n,
              C ^ 2 * ((r n) ^ 2) ^ k * ∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P :=
            Finset.sum_le_sum fun k _ ↦ hterm_le k
        _ = C ^ 2 * (∑ k ∈ Finset.range n, ((r n) ^ 2) ^ k) *
              ∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P := by rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ C ^ 2 * (1 - r n)⁻¹ * ∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P := by
            refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
            exact mul_le_mul_of_nonneg_left (sum_range_pow_sq_le_inv_one_sub hr0 hr1 n)
              (sq_nonneg C)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), hint_eq,
      integral_varMartTerm_init_norm_sq h A n]
    calc
      ((n : ℝ) ^ 2)⁻¹ * (σSq * ∑ k ∈ Finset.range n,
          ∫ ω, ‖WithLp.toLp 2 ((A n ^ k).mulVec (Φ₀ n ω))‖ ^ 2 ∂P)
        ≤ ((n : ℝ) ^ 2)⁻¹ *
            (σSq * (C ^ 2 * (1 - r n)⁻¹ * ∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_k h.σSq_pos.le) (by positivity)
      _ = σSq * C ^ 2 * ((1 - r n)⁻¹ / (n : ℝ)) *
            ((∫ ω, ‖WithLp.toLp 2 (Φ₀ n ω)‖ ^ 2 ∂P) / (n : ℝ)) := by ring
  have hZ1_lim_int : Tendsto (fun n ↦ ∫ ω, ‖Z1 n ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hZ1_bound ?_)
    simpa only [mul_zero] using (hr_lim.const_mul (σSq * C ^ 2)).mul h.init_second_moment_o_n
  have hZ2_bound : ∀ᶠ n in atTop,
      ‖∫ ω, ‖Z2 n ω‖ ^ 2 ∂P‖ ≤ σSq ^ 2 * C ^ 2 * ((1 - r n)⁻¹ / (n : ℝ)) := by
    filter_upwards [eventually_gt_atTop (max n₀ 0)] with n hn
    have hn0 : n₀ < n := (le_max_left n₀ 0).trans_lt hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right n₀ 0).trans_lt hn)
    obtain ⟨hr0, hr1, hpow⟩ := hC n hn0
    have hint_eq :
        ∫ ω, ‖Z2 n ω‖ ^ 2 ∂P =
          ((n : ℝ) ^ 2)⁻¹ * ∫ ω, ‖∑ k ∈ Finset.range n,
            Matrix.vecMulVec
              (∑ j ∈ Finset.range k, (A n ^ j).mulVec (arNoiseVec p ε (k - j) ω))
              (arNoiseVec p ε (k + 1) ω)‖ ^ 2 ∂P := by
      have heq : (fun ω ↦ ‖Z2 n ω‖ ^ 2) =
          fun ω ↦ ((n : ℝ) ^ 2)⁻¹ * ‖∑ k ∈ Finset.range n,
            Matrix.vecMulVec
              (∑ j ∈ Finset.range k, (A n ^ j).mulVec (arNoiseVec p ε (k - j) ω))
              (arNoiseVec p ε (k + 1) ω)‖ ^ 2 := by
        ext ω
        simp only [Z2, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le),
          mul_pow, inv_pow]
      rw [heq, integral_const_mul]
    have hsum_kj :
        (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k,
          ‖WithLp.toLp 2 ((A n ^ j).mulVec (Pi.single 0 1))‖ ^ 2) ≤
          (n : ℝ) * (C ^ 2 * (1 - r n)⁻¹) := by
      have hinner (k : ℕ) :
          (∑ j ∈ Finset.range k,
            ‖WithLp.toLp 2 ((A n ^ j).mulVec (Pi.single 0 1))‖ ^ 2) ≤
            C ^ 2 * (1 - r n)⁻¹ := by
        calc
          ∑ j ∈ Finset.range k, ‖WithLp.toLp 2 ((A n ^ j).mulVec (Pi.single 0 1))‖ ^ 2
            ≤ ∑ j ∈ Finset.range k, (C * r n ^ j) ^ 2 := by
                refine Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
                refine (norm_toLp_mulVec_le (A n ^ j) (Pi.single 0 1)).trans ?_
                rw [norm_toLp_single_zero, abs_one, mul_one]; exact hpow j
          _ = C ^ 2 * ∑ j ∈ Finset.range k, ((r n) ^ 2) ^ j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ ≤ C ^ 2 * (1 - r n)⁻¹ :=
                mul_le_mul_of_nonneg_left (sum_range_pow_sq_le_inv_one_sub hr0 hr1 k) (sq_nonneg C)
      calc
        ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k,
            ‖WithLp.toLp 2 ((A n ^ j).mulVec (Pi.single 0 1))‖ ^ 2
          ≤ ∑ _ ∈ Finset.range n, C ^ 2 * (1 - r n)⁻¹ :=
            Finset.sum_le_sum fun k _ ↦ hinner k
        _ = (n : ℝ) * (C ^ 2 * (1 - r n)⁻¹) := by simp
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), hint_eq,
      integral_varMartTerm_noise_norm_sq h A n]
    calc
      ((n : ℝ) ^ 2)⁻¹ * (σSq ^ 2 * ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k,
          ‖WithLp.toLp 2 ((A n ^ j).mulVec (Pi.single 0 1))‖ ^ 2)
        ≤ ((n : ℝ) ^ 2)⁻¹ * (σSq ^ 2 * ((n : ℝ) * (C ^ 2 * (1 - r n)⁻¹))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_kj (sq_nonneg σSq))
            (by positivity)
      _ = σSq ^ 2 * C ^ 2 * ((1 - r n)⁻¹ / (n : ℝ)) := by field_simp [hn_pos.ne']
  have hZ2_lim_int : Tendsto (fun n ↦ ∫ ω, ‖Z2 n ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hZ2_bound ?_)
    simpa only [mul_zero] using hr_lim.const_mul (σSq ^ 2 * C ^ 2)
  have hsum_prob : Tendsto (fun n : ℕ ↦
      P.real {ω | δ / 2 ≤ ‖Z1 n ω‖} + P.real {ω | δ / 2 ≤ ‖Z2 n ω‖}) atTop (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_measureReal_norm_ge_of_tendsto_integral_norm_sq
        hZ1_meas hZ1_int_sq hZ1_lim_int hδ2).add
        (tendsto_measureReal_norm_ge_of_tendsto_integral_norm_sq
          hZ2_meas hZ2_int_sq hZ2_lim_int hδ2)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum_prob
  let S₁ : Set Ω := {ω | δ / 2 ≤ ‖Z1 n ω‖}
  let S₂ : Set Ω := {ω | δ / 2 ≤ ‖Z2 n ω‖}
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le S₁ S₂)
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  have h1 : ‖Z1 n ω‖ < δ / 2 := lt_of_not_ge (fun hle ↦ hnot.1 hle)
  have h2 : ‖Z2 n ω‖ < δ / 2 := lt_of_not_ge (fun hle ↦ hnot.2 hle)
  have hsplit : (n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω = Z1 n ω + Z2 n ω := by
    simp only [Z1, Z2, ← smul_add, varMartTerm_splitting]
  have hnorm : ‖(n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω‖ ≤ ‖Z1 n ω‖ + ‖Z2 n ω‖ := by
    rw [hsplit]; exact norm_add_le _ _
  exact not_le_of_gt (by linarith : ‖(n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω‖ < δ) hω

end Papers.arxiv_2211_03385
