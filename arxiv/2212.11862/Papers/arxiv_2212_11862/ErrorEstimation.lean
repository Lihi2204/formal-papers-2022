module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Pérez-Salinas, Radoica Draškić,
   Jordi Tura, Vedran Dunjko, "Reduce&chop: Shallow circuits for deeper problems",
   arXiv:2212.11862, https://arxiv.org/abs/2212.11862, DOI:
   https://doi.org/10.1103/PhysRevA.108.062423. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11862.CBRankEstimation
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Error Estimation for State Reconstruction After Chop (`arXiv:2212.11862`)

This module formalizes Section 3.3, Lemma 3.3 (`le.error`, `main.tex:270-276`), and
Appendix D (`app:estimation_error`, `main.tex:714-766`) of *"Reduce&chop: Shallow circuits
for deeper problems"* (`arXiv:2212.11862`), including:

1. The Appendix D Euclidean-distance vs. fidelity identities (`sq_dist_orthogonal_decomp`,
   `fidelity_eq_sq_one_sub_half_sq_dist`), fixing the typo `2 - δ` → `1 - δ` in
   `main.tex:728, 732` and the reversed inequality in `main.tex:763`, together with the
   universal normalization-fidelity bound `1 - ‖ψ - v‖² ≤ fidelity ψ (normalizeVec v)`.
2. The exact finite-PMF Hadamard-test model (`hadamardBitPMF`, `hadamardRepeatPMF`,
   `hadamardStatePMF`) estimating the real and imaginary parts of each kept amplitude
   using `M_φ` independent shots each.
3. Counterexamples (`hadamard_single_amp_mse_exceeds_appendixD`,
   `error_estimation_literal_prob_false`) demonstrating that:
   (a) the true Hadamard-test mean squared error per amplitude is `(2 - |α|²) / M_φ` rather
   than `(2 - |α|²) / (4 M_φ)` (missing factor of `4` in `main.tex:753`, so on `|+⟩` the MSE
   is `3 / (2 M_φ) > 1 / (2 M_φ)`); and
   (b) treating variance as a deterministic upper bound in `main.tex:753` renders the literal
   probabilistic bound of Lemma 3.3 (`main.tex:273-275`, with failure probability
   `exp(-2 M_p (ε - m / M_p)²)` independent of `M_φ`) false even on the 1-qubit state `|+⟩`
   with `K = 2`, `m = 0`, `ε = 1/4`, `M_φ = 2`, `M_p = 88`.
4. Repaired Lemma 3.3 bounds:
   - Exact expected squared error and expected fidelity lower bound
     `E[|⟨ψ|ψ̂_S⟩|²] ≥ 1 - ε - 2 K / M_φ` (`expect_fidelity_hadamard_ge`);
   - High-probability fidelity bound via Hoeffding's inequality (`prob_fidelity_hadamard_lt_le`,
     `prob_fidelity_hadamard_log_lt_le`);
   - End-to-end joint high-probability guarantee combining Algorithm 1 (`M_p` shots, failure
     budget `p_m`) and Hadamard-test amplitude estimation (`M_φ` shots, failure budget `p_φ`),
     achieving fidelity `≥ 1 - ε - 4 K log(4 K / p_φ) / M_φ` with failure probability at most
     `p_m + p_φ` (`prob_alg1_and_hadamard_fidelity_lt_le`).
-/

public section

namespace Papers.arxiv_2212_11862

open Cslib.Quantum Cslib.Probability.PMF Finset
open scoped BigOperators ComplexInnerProductSpace

section DistanceAndFidelity

variable {ι : Type*} [Fintype ι]

/-- **Appendix D orthogonal decomposition (`main.tex:726-737`, repairing `2 - δ` → `1 - δ`)**:
for orthonormal vectors `k`, `kc`, `kp` and `δ, x ∈ [0, 1]`, the states
`ψ = √(1 - δ) k + √δ kc` and `ψK = √(1 - x) k + √x kp` are unit vectors satisfying
`‖ψ - ψK‖² = 2 (1 - √((1 - x)(1 - δ)))`, `|⟨ψ|ψK⟩| = √((1 - x)(1 - δ))`, and
`|⟨ψ|ψK⟩|² = (1 - ‖ψ - ψK‖² / 2)²`. -/
theorem orthogonal_decomp_dist_and_fidelity {k kc kp : EuclideanSpace ℂ ι}
    (hk : ‖k‖ = 1) (hkc : ‖kc‖ = 1) (hkp : ‖kp‖ = 1)
    (hk_kc : inner ℂ k kc = 0) (hk_kp : inner ℂ k kp = 0) (hkc_kp : inner ℂ kc kp = 0)
    {δ x : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let ψ : EuclideanSpace ℂ ι :=
      ((Real.sqrt (1 - δ) : ℝ) : ℂ) • k + ((Real.sqrt δ : ℝ) : ℂ) • kc
    let ψK : EuclideanSpace ℂ ι :=
      ((Real.sqrt (1 - x) : ℝ) : ℂ) • k + ((Real.sqrt x : ℝ) : ℂ) • kp
    ‖ψ‖ = 1 ∧ ‖ψK‖ = 1 ∧
      ‖ψ - ψK‖ ^ 2 = 2 * (1 - Real.sqrt ((1 - x) * (1 - δ))) ∧
      ‖inner ℂ ψ ψK‖ = Real.sqrt ((1 - x) * (1 - δ)) ∧
      fidelity ψ ψK = (1 - ‖ψ - ψK‖ ^ 2 / 2) ^ 2 := by
  intro ψ ψK
  have h1δ : 0 ≤ 1 - δ := by linarith
  have h1x : 0 ≤ 1 - x := by linarith
  have hkc_k : inner ℂ kc k = 0 := by rw [← inner_conj_symm, hk_kc, map_zero]
  have hkp_k : inner ℂ kp k = 0 := by rw [← inner_conj_symm, hk_kp, map_zero]
  have hkp_kc : inner ℂ kp kc = 0 := by rw [← inner_conj_symm, hkc_kp, map_zero]
  have hψ_sq : ‖ψ‖ ^ 2 = 1 := by
    have hin : inner ℂ (((Real.sqrt (1 - δ) : ℝ) : ℂ) • k) (((Real.sqrt δ : ℝ) : ℂ) • kc) = 0 := by
      rw [inner_smul_left, inner_smul_right, hk_kc, mul_zero, mul_zero]
    rw [norm_add_sq (𝕜 := ℂ), hin, map_zero, mul_zero, add_zero,
      norm_smul, norm_smul, hk, hkc, mul_one, mul_one,
      Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt h1δ, Real.sq_sqrt hδ0]
    ring
  have hψ : ‖ψ‖ = 1 := by nlinarith [norm_nonneg ψ]
  have hψK_sq : ‖ψK‖ ^ 2 = 1 := by
    have hin : inner ℂ (((Real.sqrt (1 - x) : ℝ) : ℂ) • k) (((Real.sqrt x : ℝ) : ℂ) • kp) = 0 := by
      rw [inner_smul_left, inner_smul_right, hk_kp, mul_zero, mul_zero]
    rw [norm_add_sq (𝕜 := ℂ), hin, map_zero, mul_zero, add_zero,
      norm_smul, norm_smul, hk, hkp, mul_one, mul_one,
      Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt h1x, Real.sq_sqrt hx0]
    ring
  have hψK : ‖ψK‖ = 1 := by nlinarith [norm_nonneg ψK]
  have hinner : inner ℂ ψ ψK = ((Real.sqrt ((1 - x) * (1 - δ)) : ℝ) : ℂ) := by
    simp only [ψ, ψK, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hk_kp, hkc_kp, hkc_k, inner_self_eq_norm_sq_to_K, hk, Complex.conj_ofReal,
      mul_zero, add_zero]
    rw [RCLike.ofReal_one, one_pow, mul_one, ← Complex.ofReal_mul, ← Real.sqrt_mul h1x]
  have hdist : ‖ψ - ψK‖ ^ 2 = 2 * (1 - Real.sqrt ((1 - x) * (1 - δ))) := by
    rw [norm_sub_sq (𝕜 := ℂ), hψ, hψK, hinner]
    change 1 ^ 2 - 2 * ((Real.sqrt ((1 - x) * (1 - δ)) : ℝ) : ℂ).re + 1 ^ 2 = _
    rw [Complex.ofReal_re]
    ring
  have hnorm_in : ‖inner ℂ ψ ψK‖ = Real.sqrt ((1 - x) * (1 - δ)) := by
    rw [hinner, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hfid : fidelity ψ ψK = (1 - ‖ψ - ψK‖ ^ 2 / 2) ^ 2 := by
    rw [fidelity_eq_norm_inner_sq, hnorm_in, hdist]
    ring
  exact ⟨hψ, hψK, hdist, hnorm_in, hfid⟩

/-- Universal unit-vector distance-to-fidelity bound (correcting the reversed inequality in
`main.tex:763`): for any two unit vectors `ψ, φ`, `1 - ‖ψ - φ‖² ≤ fidelity ψ φ`. -/
theorem one_sub_sq_dist_le_fidelity {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    1 - ‖ψ - φ‖ ^ 2 ≤ fidelity ψ φ := by
  have hre : 1 - ‖ψ - φ‖ ^ 2 / 2 = RCLike.re (inner ℂ ψ φ) := by
    have hexp := norm_sub_sq (𝕜 := ℂ) ψ φ
    rw [hψ, hφ] at hexp
    linarith
  by_cases hle2 : ‖ψ - φ‖ ^ 2 ≤ 2
  · have hnonneg : 0 ≤ 1 - ‖ψ - φ‖ ^ 2 / 2 := by linarith
    have hnorm_ge : 1 - ‖ψ - φ‖ ^ 2 / 2 ≤ ‖inner ℂ ψ φ‖ := by
      rw [hre]
      exact RCLike.re_le_norm (inner ℂ ψ φ)
    have hfid_ge : (1 - ‖ψ - φ‖ ^ 2 / 2) ^ 2 ≤ fidelity ψ φ := by
      rw [fidelity_eq_norm_inner_sq]
      exact pow_le_pow_left₀ hnonneg hnorm_ge 2
    nlinarith [sq_nonneg (‖ψ - φ‖ ^ 2)]
  · linarith [fidelity_nonneg ψ φ]

/-- **Universal unnormalized-to-normalized fidelity bound**: for every unit state `ψ` and every
vector `v` (zero or nonzero), normalizing `v` satisfies
`1 - ‖ψ - v‖² ≤ fidelity ψ (normalizeVec v)`. -/
theorem one_sub_sq_dist_le_fidelity_normalizeVec {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (v : EuclideanSpace ℂ ι) :
    1 - ‖ψ - v‖ ^ 2 ≤ fidelity ψ (normalizeVec v) := by
  by_cases hv : v = 0
  · subst hv
    simp [hψ]
  · set c : ℂ := inner ℂ ψ v
    set vperp : EuclideanSpace ℂ ι := v - c • ψ
    have horth : inner ℂ ψ vperp = 0 := by
      simp only [vperp, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ,
        one_pow, RCLike.ofReal_one, mul_one, sub_self, c]
    have hv_eq : v = c • ψ + vperp := by simp [vperp]
    have hv_sq : ‖v‖ ^ 2 = ‖c‖ ^ 2 + ‖vperp‖ ^ 2 := by
      have hin : inner ℂ (c • ψ) vperp = 0 := by rw [inner_smul_left, horth, mul_zero]
      conv_lhs => rw [hv_eq]
      rw [norm_add_sq (𝕜 := ℂ), hin, map_zero, mul_zero, add_zero, norm_smul, hψ, mul_one]
    have hdiff_eq : ψ - v = (1 - c) • ψ - vperp := by
      simp only [vperp, sub_smul, one_smul]
      abel
    have hdiff_sq : ‖ψ - v‖ ^ 2 = ‖1 - c‖ ^ 2 + ‖vperp‖ ^ 2 := by
      have hin : inner ℂ ((1 - c) • ψ) vperp = 0 := by rw [inner_smul_left, horth, mul_zero]
      rw [hdiff_eq, norm_sub_sq (𝕜 := ℂ), hin, map_zero, mul_zero, sub_zero, norm_smul, hψ,
        mul_one]
    have h1c : (1 - ‖c‖) ^ 2 ≤ ‖1 - c‖ ^ 2 := by
      have habs : |1 - ‖c‖| ≤ ‖(1 : ℂ) - c‖ := by
        simpa only [norm_one] using abs_norm_sub_norm_le (1 : ℂ) c
      rw [← sq_abs (1 - ‖c‖)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hdist_ge : (1 - ‖c‖) ^ 2 + ‖vperp‖ ^ 2 ≤ ‖ψ - v‖ ^ 2 := by linarith
    have hvpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hfid_eq : fidelity ψ (normalizeVec v) = ‖c‖ ^ 2 / ‖v‖ ^ 2 := by
      rw [fidelity_eq_norm_inner_sq, normalizeVec_eq_smul, inner_smul_right, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), mul_pow,
        inv_pow, div_eq_inv_mul]
    rw [hfid_eq, le_div_iff₀ hvpos]
    nlinarith [sq_nonneg (‖c‖ * (1 - ‖c‖) - ‖vperp‖ ^ 2)]

end DistanceAndFidelity

section HadamardTestModel

/-- Score `±1` associated with a single Hadamard-test measurement outcome `b : Bool`
(`false` = `|0⟩` gives `+1`; `true` = `|1⟩` gives `-1`, `main.tex:252-263`). -/
def hadamardScore (b : Bool) : ℝ :=
  if b then -1 else 1

/-- Every Hadamard-test score satisfies `|hadamardScore b| ≤ 1`. -/
theorem abs_hadamardScore_le_one (b : Bool) : |hadamardScore b| ≤ 1 := by
  cases b <;> simp [hadamardScore]

/-- Distribution of a single Hadamard-test measurement for an amplitude component `a ∈ [-1, 1]`:
outcome `false` (`+1`) has probability `(1 + a) / 2` and `true` (`-1`) has probability
`(1 - a) / 2`. -/
noncomputable def hadamardBitPMF (a : ℝ) (ha : |a| ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (if b then (1 - a) / 2 else (1 + a) / 2)) <| by
    have h0 : 0 ≤ (1 - a) / 2 := by linarith [(abs_le.mp ha).2]
    have h1 : 0 ≤ (1 + a) / 2 := by linarith [(abs_le.mp ha).1]
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add h0 h1]
    have hsum : (1 - a) / 2 + (1 + a) / 2 = 1 := by ring
    rw [hsum, ENNReal.ofReal_one]

/-- Real probability of `true` under `hadamardBitPMF a ha` is `(1 - a) / 2`. -/
theorem hadamardBitPMF_true_toReal (a : ℝ) (ha : |a| ≤ 1) :
    (hadamardBitPMF a ha true).toReal = (1 - a) / 2 := by
  have h0 : 0 ≤ (1 - a) / 2 := by linarith [(abs_le.mp ha).2]
  simp only [hadamardBitPMF, PMF.ofFintype_apply, ↓reduceIte, ENNReal.toReal_ofReal h0]

/-- Real probability of `false` under `hadamardBitPMF a ha` is `(1 + a) / 2`. -/
theorem hadamardBitPMF_false_toReal (a : ℝ) (ha : |a| ≤ 1) :
    (hadamardBitPMF a ha false).toReal = (1 + a) / 2 := by
  have h1 : 0 ≤ (1 + a) / 2 := by linarith [(abs_le.mp ha).1]
  simp only [hadamardBitPMF, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte,
    ENNReal.toReal_ofReal h1]

/-- A single Hadamard test is unbiased: `E[hadamardScore] = a`. -/
theorem expect_hadamardScore (a : ℝ) (ha : |a| ≤ 1) :
    ∑ b : Bool, (hadamardBitPMF a ha b).toReal * hadamardScore b = a := by
  rw [Fintype.sum_bool, hadamardBitPMF_true_toReal, hadamardBitPMF_false_toReal]
  simp only [hadamardScore, ↓reduceIte, Bool.false_eq_true]
  ring

/-- The variance of a single Hadamard test is `E[(hadamardScore - a)²] = 1 - a²`. -/
theorem variance_hadamardScore (a : ℝ) (ha : |a| ≤ 1) :
    ∑ b : Bool, (hadamardBitPMF a ha b).toReal * (hadamardScore b - a) ^ 2 = 1 - a ^ 2 := by
  rw [Fintype.sum_bool, hadamardBitPMF_true_toReal, hadamardBitPMF_false_toReal]
  simp only [hadamardScore, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Distribution of `M_φ` independent Hadamard-test measurements for `a ∈ [-1, 1]`. -/
noncomputable def hadamardRepeatPMF (a : ℝ) (ha : |a| ≤ 1) (M_φ : ℕ) : PMF (Fin M_φ → Bool) :=
  Cslib.Probability.PMF.pi (fun _ : Fin M_φ ↦ hadamardBitPMF a ha)

/-- Empirical mean estimator `(1 / M_φ) ∑_j hadamardScore (ω j)` from `M_φ` Hadamard tests. -/
noncomputable def hadamardEst {M_φ : ℕ} (ω : Fin M_φ → Bool) : ℝ :=
  (∑ j : Fin M_φ, hadamardScore (ω j)) / (M_φ : ℝ)

private theorem sum_pi_mul_pair_ne {κ : Type*} [Fintype κ] [DecidableEq κ]
    {α : κ → Type*} [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i))
    {i j : κ} (hij : i ≠ j) (f : α i → ℝ) (g : α j → ℝ) :
    ∑ x : ∀ k, α k, (Cslib.Probability.PMF.pi p x).toReal * (f (x i) * g (x j)) =
      (∑ a : α i, (p i a).toReal * f a) * (∑ b : α j, (p j b).toReal * g b) := by
  have hupd := pi_bind_update p i
  conv_lhs => rw [← hupd]
  rw [sum_bind_mul]
  calc ∑ a : α i, (p i a).toReal *
        ∑ x : ∀ k, α k,
          (Cslib.Probability.PMF.pi (Function.update p i (PMF.pure a)) x).toReal *
            (f (x i) * g (x j))
      = ∑ a : α i, (p i a).toReal * (f a * ∑ b : α j, (p j b).toReal * g b) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        congr 1
        have hconst : ∑ x : ∀ k, α k,
            (Cslib.Probability.PMF.pi (Function.update p i (PMF.pure a)) x).toReal *
              (f (x i) * g (x j)) =
            f a * ∑ x : ∀ k, α k,
              (Cslib.Probability.PMF.pi (Function.update p i (PMF.pure a)) x).toReal *
                g (x j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : x i = a
          · rw [hx]; ring
          · have hzero : Cslib.Probability.PMF.pi (Function.update p i (PMF.pure a)) x = 0 := by
              rw [pi_apply]
              refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
              simp [Function.update_self, PMF.pure_apply, hx]
            simp [hzero]
        rw [hconst, sum_pi_mul_eval, Function.update_of_ne hij.symm]
    _ = (∑ a : α i, (p i a).toReal * f a) * (∑ b : α j, (p j b).toReal * g b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- **Exact mean squared error of `M_φ` Hadamard tests**:
`E[(hadamardEst - a)²] = (1 - a²) / M_φ` (note the denominator is `M_φ`, not `4 M_φ` as in
Appendix D, `main.tex:753`). -/
theorem expect_sq_err_hadamardEst (a : ℝ) (ha : |a| ≤ 1) {M_φ : ℕ} (hM : 0 < M_φ) :
    ∑ ω : Fin M_φ → Bool, (hadamardRepeatPMF a ha M_φ ω).toReal * (hadamardEst ω - a) ^ 2 =
      (1 - a ^ 2) / (M_φ : ℝ) := by
  have hMpos : (0 : ℝ) < (M_φ : ℝ) := Nat.cast_pos.mpr hM
  let d : Bool → ℝ := fun b ↦ hadamardScore b - a
  have hd_mean : ∑ b : Bool, (hadamardBitPMF a ha b).toReal * d b = 0 := by
    simp only [d, mul_sub, Finset.sum_sub_distrib, expect_hadamardScore, ← Finset.sum_mul,
      sum_toReal, one_mul, sub_self]
  have hd_var : ∑ b : Bool, (hadamardBitPMF a ha b).toReal * (d b * d b) = 1 - a ^ 2 := by
    simpa only [← sq] using variance_hadamardScore a ha
  have hrew : ∀ ω : Fin M_φ → Bool,
      (hadamardRepeatPMF a ha M_φ ω).toReal * (hadamardEst ω - a) ^ 2 =
        ((M_φ : ℝ) ^ 2)⁻¹ * ((hadamardRepeatPMF a ha M_φ ω).toReal *
          ∑ j : Fin M_φ, ∑ k : Fin M_φ, d (ω j) * d (ω k)) := by
    intro ω
    have hdiff : hadamardEst ω - a = (∑ j : Fin M_φ, d (ω j)) / (M_φ : ℝ) := by
      simp only [hadamardEst, d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hsq : (∑ j : Fin M_φ, d (ω j)) ^ 2 = ∑ j : Fin M_φ, ∑ k : Fin M_φ, d (ω j) * d (ω k) := by
      rw [sq, Finset.sum_mul_sum]
    rw [hdiff, div_pow, hsq]
    ring
  rw [Finset.sum_congr rfl fun ω _ ↦ hrew ω, ← Finset.mul_sum]
  have hdouble : ∑ ω : Fin M_φ → Bool, (hadamardRepeatPMF a ha M_φ ω).toReal *
      ∑ j : Fin M_φ, ∑ k : Fin M_φ, d (ω j) * d (ω k) = (M_φ : ℝ) * (1 - a ^ 2) := by
    calc ∑ ω : Fin M_φ → Bool, (hadamardRepeatPMF a ha M_φ ω).toReal *
          ∑ j : Fin M_φ, ∑ k : Fin M_φ, d (ω j) * d (ω k)
        = ∑ j : Fin M_φ, ∑ k : Fin M_φ,
            ∑ ω : Fin M_φ → Bool, (hadamardRepeatPMF a ha M_φ ω).toReal * (d (ω j) * d (ω k)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ j : Fin M_φ, ∑ k : Fin M_φ, if j = k then 1 - a ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hjk : j = k
          · subst hjk
            simp only [↓reduceIte, hadamardRepeatPMF]
            rw [sum_pi_mul_eval (fun _ : Fin M_φ ↦ hadamardBitPMF a ha) j (fun b ↦ d b * d b),
              hd_var]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk), hadamardRepeatPMF,
              sum_pi_mul_pair_ne (fun _ : Fin M_φ ↦ hadamardBitPMF a ha) hjk d d, hd_mean,
              zero_mul]
      _ = (M_φ : ℝ) * (1 - a ^ 2) := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hdouble]
  field_simp

/-- **Hoeffding concentration for `M_φ` Hadamard tests**: for any `η ≥ 0`,
`Pr(|hadamardEst - a| ≥ η) ≤ 2 exp(-M_φ η² / 2)`. -/
theorem prob_abs_hadamardEst_sub_ge_le (a : ℝ) (ha : |a| ≤ 1) (M_φ : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    ((hadamardRepeatPMF a ha M_φ).toOuterMeasure
      {ω : Fin M_φ → Bool | η ≤ |hadamardEst ω - a|}).toReal ≤
      2 * Real.exp (-((M_φ : ℝ) * η ^ 2) / 2) := by
  have h := pi_abs_sum_div_sub_sum_mul_ge_le (m := M_φ) (hadamardBitPMF a ha)
    hadamardScore abs_hadamardScore_le_one hη
  rw [expect_hadamardScore a ha] at h
  exact (ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) (by positivity)).mp h

/-- Outcome space of estimating the real and imaginary parts of every amplitude in `S` via
`M_φ` Hadamard tests each. -/
abbrev HadamardOutcome {ι : Type*} (S : Finset ι) (M_φ : ℕ) :=
  (b : S) → (Fin M_φ → Bool) × (Fin M_φ → Bool)

private theorem abs_re_le_one_of_norm_eq_one {ι : Type*} [Fintype ι] {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (b : ι) : |(ψ.ofLp b).re| ≤ 1 := by
  calc |(ψ.ofLp b).re| ≤ ‖ψ.ofLp b‖ := Complex.abs_re_le_norm _
    _ ≤ ‖ψ‖ := PiLp.norm_apply_le ψ b
    _ = 1 := hψ

private theorem abs_im_le_one_of_norm_eq_one {ι : Type*} [Fintype ι] {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (b : ι) : |(ψ.ofLp b).im| ≤ 1 := by
  calc |(ψ.ofLp b).im| ≤ ‖ψ.ofLp b‖ := Complex.abs_im_le_norm _
    _ ≤ ‖ψ‖ := PiLp.norm_apply_le ψ b
    _ = 1 := hψ

/-- Joint distribution of independent Hadamard tests for the real and imaginary parts of a
single complex amplitude `α` with `|α.re| ≤ 1` and `|α.im| ≤ 1`. -/
noncomputable def hadamardComplexPMF (α : ℂ) (hre : |α.re| ≤ 1) (him : |α.im| ≤ 1) (M_φ : ℕ) :
    PMF ((Fin M_φ → Bool) × (Fin M_φ → Bool)) :=
  (hadamardRepeatPMF α.re hre M_φ).bind fun r ↦
    (hadamardRepeatPMF α.im him M_φ).map fun c ↦ (r, c)

/-- Complex amplitude estimator from real and imaginary Hadamard-test batches. -/
noncomputable def estComplexAmp {M_φ : ℕ} (rc : (Fin M_φ → Bool) × (Fin M_φ → Bool)) : ℂ :=
  ⟨hadamardEst rc.1, hadamardEst rc.2⟩

/-- **Exact mean squared error of estimating a complex amplitude `α` via `M_φ` Hadamard tests
each for real and imaginary parts**: `E[|α̂ - α|²] = (2 - |α|²) / M_φ`. -/
theorem expect_sq_err_hadamardComplex (α : ℂ) (hre : |α.re| ≤ 1) (him : |α.im| ≤ 1)
    {M_φ : ℕ} (hM : 0 < M_φ) :
    ∑ rc : (Fin M_φ → Bool) × (Fin M_φ → Bool),
      (hadamardComplexPMF α hre him M_φ rc).toReal * ‖estComplexAmp rc - α‖ ^ 2 =
      (2 - ‖α‖ ^ 2) / (M_φ : ℝ) := by
  have hnorm_sq : ∀ rc : (Fin M_φ → Bool) × (Fin M_φ → Bool),
      ‖estComplexAmp rc - α‖ ^ 2 =
        (hadamardEst rc.1 - α.re) ^ 2 + (hadamardEst rc.2 - α.im) ^ 2 := by
    intro rc
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [estComplexAmp, sq]
  simp_rw [hnorm_sq, hadamardComplexPMF, sum_bind_mul]
  have hinner : ∀ r : Fin M_φ → Bool,
      ∑ rc : (Fin M_φ → Bool) × (Fin M_φ → Bool),
        ((hadamardRepeatPMF α.im him M_φ).map (fun c ↦ (r, c)) rc).toReal *
          ((hadamardEst rc.1 - α.re) ^ 2 + (hadamardEst rc.2 - α.im) ^ 2) =
        (hadamardEst r - α.re) ^ 2 + (1 - α.im ^ 2) / (M_φ : ℝ) := by
    intro r
    rw [sum_map_mul]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
    rw [expect_sq_err_hadamardEst α.im him hM]
  simp_rw [hinner, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
  rw [expect_sq_err_hadamardEst α.re hre hM]
  have hαsq : ‖α‖ ^ 2 = α.re ^ 2 + α.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hαsq]
  ring

/-- Joint Hadamard-test distribution across all kept basis elements `b ∈ S`. -/
noncomputable def hadamardStatePMF {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι)
    (hψ : ‖ψ‖ = 1) (S : Finset ι) (M_φ : ℕ) : PMF (HadamardOutcome S M_φ) :=
  Cslib.Probability.PMF.pi fun b : S ↦
    hadamardComplexPMF (ψ.ofLp b.1) (abs_re_le_one_of_norm_eq_one hψ b.1)
      (abs_im_le_one_of_norm_eq_one hψ b.1) M_φ

/-- Unnormalized reconstructed state supported on `S` from Hadamard-test outcomes `ω`. -/
noncomputable def estStateRaw {ι : Type*} [DecidableEq ι] (S : Finset ι) {M_φ : ℕ}
    (ω : HadamardOutcome S M_φ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun x ↦ if hx : x ∈ S then estComplexAmp (ω ⟨x, hx⟩) else 0

/-- Normalized reconstructed state `|ψ̂_S⟩` from Hadamard-test outcomes `ω`. -/
noncomputable def estStateNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) {M_φ : ℕ}
    (ω : HadamardOutcome S M_φ) : EuclideanSpace ℂ ι :=
  normalizeVec (estStateRaw S ω)

/-- Support of `estStateRaw S ω` is contained in `S`. -/
theorem cbSupport_estStateRaw_subset {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    {M_φ : ℕ} (ω : HadamardOutcome S M_φ) :
    cbSupport (estStateRaw S ω) ⊆ S := by
  intro x hx
  rw [mem_cbSupport_iff] at hx
  by_contra hnot
  apply hx
  simp [estStateRaw, hnot]

/-- **Exact expected squared Euclidean error of Hadamard-test reconstruction**:
`E[‖ψ - estStateRaw S ω‖²] = measureProb ψ Sᶜ + (2 |S| - measureProb ψ S) / M_φ`. -/
theorem expect_sq_dist_hadamard {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) (S : Finset ι) {M_φ : ℕ} (hM : 0 < M_φ) :
    ∑ ω : HadamardOutcome S M_φ,
      (hadamardStatePMF ψ hψ S M_φ ω).toReal * ‖ψ - estStateRaw S ω‖ ^ 2 =
      measureProb ψ Sᶜ + (2 * (S.card : ℝ) - measureProb ψ S) / (M_φ : ℝ) := by
  have hdist : ∀ ω : HadamardOutcome S M_φ,
      ‖ψ - estStateRaw S ω‖ ^ 2 =
        measureProb ψ Sᶜ + ∑ b : S, ‖estComplexAmp (ω b) - ψ.ofLp b.1‖ ^ 2 := by
    intro ω
    rw [norm_sq_sub_eq_sum_add_measureProb_compl S ψ (estStateRaw S ω)
      (cbSupport_estStateRaw_subset S ω), add_comm]
    congr 1
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [estStateRaw, b.2]
  simp_rw [hdist, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
  congr 1
  rw [hadamardStatePMF,
    sum_pi_mul_sum (fun b : S ↦ hadamardComplexPMF (ψ.ofLp b.1)
      (abs_re_le_one_of_norm_eq_one hψ b.1) (abs_im_le_one_of_norm_eq_one hψ b.1) M_φ)
      (fun b rc ↦ ‖estComplexAmp rc - ψ.ofLp b.1‖ ^ 2)]
  have hterm : ∀ b : S,
      ∑ rc : (Fin M_φ → Bool) × (Fin M_φ → Bool),
        (hadamardComplexPMF (ψ.ofLp b.1) (abs_re_le_one_of_norm_eq_one hψ b.1)
          (abs_im_le_one_of_norm_eq_one hψ b.1) M_φ rc).toReal *
          ‖estComplexAmp rc - ψ.ofLp b.1‖ ^ 2 =
        (2 - ‖ψ.ofLp b.1‖ ^ 2) / (M_φ : ℝ) :=
    fun b ↦ expect_sq_err_hadamardComplex _ _ _ hM
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul]
  have hmp : ∑ b : S, ‖ψ.ofLp b.1‖ ^ 2 = measureProb ψ S := by
    rw [measureProb, ← Finset.sum_attach S]
    rfl
  rw [hmp]
  ring

/-- **Repaired Lemma 3.3A (Expected-fidelity bound)**: for any kept set `S` with `|S| ≤ K` and
discarded probability mass `measureProb ψ Sᶜ ≤ ε`, and `M_φ ≥ 1` Hadamard-test shots per real
and imaginary coordinate, the expected fidelity of the normalized reconstructed state satisfies
`E[|⟨ψ|ψ̂_S⟩|²] ≥ 1 - ε - 2 K / M_φ`. -/
theorem expect_fidelity_hadamard_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) {S : Finset ι} {K M_φ : ℕ} {ε : ℝ}
    (hM : 0 < M_φ) (hS : S.card ≤ K) (htail : measureProb ψ Sᶜ ≤ ε) :
    1 - ε - 2 * (K : ℝ) / (M_φ : ℝ) ≤
      ∑ ω : HadamardOutcome S M_φ,
        (hadamardStatePMF ψ hψ S M_φ ω).toReal * fidelity ψ (estStateNorm S ω) := by
  have hpt : ∀ ω : HadamardOutcome S M_φ,
      1 - ‖ψ - estStateRaw S ω‖ ^ 2 ≤ fidelity ψ (estStateNorm S ω) :=
    fun ω ↦ one_sub_sq_dist_le_fidelity_normalizeVec hψ (estStateRaw S ω)
  have hle : ∑ ω : HadamardOutcome S M_φ,
      (hadamardStatePMF ψ hψ S M_φ ω).toReal * (1 - ‖ψ - estStateRaw S ω‖ ^ 2) ≤
      ∑ ω : HadamardOutcome S M_φ,
        (hadamardStatePMF ψ hψ S M_φ ω).toReal * fidelity ψ (estStateNorm S ω) :=
    Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hpt ω) ENNReal.toReal_nonneg
  have hexp : ∑ ω : HadamardOutcome S M_φ,
      (hadamardStatePMF ψ hψ S M_φ ω).toReal * (1 - ‖ψ - estStateRaw S ω‖ ^ 2) =
      1 - measureProb ψ Sᶜ - (2 * (S.card : ℝ) - measureProb ψ S) / (M_φ : ℝ) := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_toReal,
      expect_sq_dist_hadamard ψ hψ S hM]
    ring
  rw [hexp] at hle
  have hK : (S.card : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hS
  have hmp0 : 0 ≤ measureProb ψ S := measureProb_nonneg ψ S
  have hMpos : (0 : ℝ) < (M_φ : ℝ) := Nat.cast_pos.mpr hM
  have hfrac : (2 * (S.card : ℝ) - measureProb ψ S) / (M_φ : ℝ) ≤ 2 * (K : ℝ) / (M_φ : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hMpos.le
  linarith

private theorem prob_complex_coord_bad_le (α : ℂ) (hre : |α.re| ≤ 1) (him : |α.im| ≤ 1)
    (M_φ : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    ((hadamardComplexPMF α hre him M_φ).toOuterMeasure
      {rc | η ≤ |hadamardEst rc.1 - α.re| ∨ η ≤ |hadamardEst rc.2 - α.im|}).toReal ≤
      4 * Real.exp (-((M_φ : ℝ) * η ^ 2) / 2) := by
  let pR := hadamardRepeatPMF α.re hre M_φ
  let pI := hadamardRepeatPMF α.im him M_φ
  let s₁ : Set ((Fin M_φ → Bool) × (Fin M_φ → Bool)) := {rc | η ≤ |hadamardEst rc.1 - α.re|}
  let s₂ : Set ((Fin M_φ → Bool) × (Fin M_φ → Bool)) := {rc | η ≤ |hadamardEst rc.2 - α.im|}
  have hs_eq : {rc : (Fin M_φ → Bool) × (Fin M_φ → Bool) |
      η ≤ |hadamardEst rc.1 - α.re| ∨ η ≤ |hadamardEst rc.2 - α.im|} = s₁ ∪ s₂ := rfl
  have hunion : (hadamardComplexPMF α hre him M_φ).toOuterMeasure (s₁ ∪ s₂) ≤
      (hadamardComplexPMF α hre him M_φ).toOuterMeasure s₁ +
      (hadamardComplexPMF α hre him M_φ).toOuterMeasure s₂ :=
    MeasureTheory.measure_union_le s₁ s₂
  have h1 : ((hadamardComplexPMF α hre him M_φ).toOuterMeasure s₁).toReal =
      (pR.toOuterMeasure {r | η ≤ |hadamardEst r - α.re|}).toReal := by
    classical
    rw [toOuterMeasure_toReal_eq_sum_ite, toOuterMeasure_toReal_eq_sum_ite, hadamardComplexPMF,
      sum_bind_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    rw [sum_map_mul]
    by_cases hr : η ≤ |hadamardEst r - α.re| <;> simp [s₁, hr, sum_toReal]
  have h2 : ((hadamardComplexPMF α hre him M_φ).toOuterMeasure s₂).toReal =
      (pI.toOuterMeasure {c | η ≤ |hadamardEst c - α.im|}).toReal := by
    classical
    rw [toOuterMeasure_toReal_eq_sum_ite, toOuterMeasure_toReal_eq_sum_ite, hadamardComplexPMF,
      sum_bind_mul]
    have hconst : ∀ r : Fin M_φ → Bool,
        ∑ rc : (Fin M_φ → Bool) × (Fin M_φ → Bool),
          ((hadamardRepeatPMF α.im him M_φ).map (fun c ↦ (r, c)) rc).toReal *
            (if rc ∈ s₂ then (1 : ℝ) else 0) =
          ∑ c : Fin M_φ → Bool, (pI c).toReal *
            (if c ∈ {c : Fin M_φ → Bool | η ≤ |hadamardEst c - α.im|} then (1 : ℝ) else 0) := by
      intro r
      rw [sum_map_mul]
      rfl
    calc ∑ r, (hadamardRepeatPMF α.re hre M_φ r).toReal *
          ∑ rc, ((hadamardRepeatPMF α.im him M_φ).map (fun c ↦ (r, c)) rc).toReal *
            (if rc ∈ s₂ then (1 : ℝ) else 0)
        = ∑ r, (hadamardRepeatPMF α.re hre M_φ r).toReal *
            ∑ c, (pI c).toReal *
              (if c ∈ {c : Fin M_φ → Bool | η ≤ |hadamardEst c - α.im|} then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun r _ ↦ by rw [hconst r]
      _ = (∑ r, (hadamardRepeatPMF α.re hre M_φ r).toReal) *
            ∑ c, (pI c).toReal *
              (if c ∈ {c : Fin M_φ → Bool | η ≤ |hadamardEst c - α.im|} then (1 : ℝ) else 0) :=
          (Finset.sum_mul ..).symm
      _ = ∑ c, (pI c).toReal *
            (if c ∈ {c : Fin M_φ → Bool | η ≤ |hadamardEst c - α.im|} then (1 : ℝ) else 0) := by
          rw [sum_toReal, one_mul]
  have htr : ((hadamardComplexPMF α hre him M_φ).toOuterMeasure (s₁ ∪ s₂)).toReal ≤
      ((hadamardComplexPMF α hre him M_φ).toOuterMeasure s₁).toReal +
      ((hadamardComplexPMF α hre him M_φ).toOuterMeasure s₂).toReal := by
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩) hunion
    rwa [ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)] at hle
  rw [hs_eq]
  rw [h1, h2] at htr
  linarith [prob_abs_hadamardEst_sub_ge_le α.re hre M_φ hη,
    prob_abs_hadamardEst_sub_ge_le α.im him M_φ hη]

/-- **Repaired Lemma 3.3B (High-probability fidelity bound via Hoeffding's inequality)**:
for any kept subset `S` with `|S| ≤ K` and `measureProb ψ Sᶜ ≤ ε`, any `M_φ ≥ 1`, and any
per-coordinate accuracy `η ≥ 0`, the probability that the normalized Hadamard-reconstructed
state has fidelity below `1 - ε - 2 K η²` is at most `4 K exp(-M_φ η² / 2)`. -/
theorem prob_fidelity_hadamard_lt_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) {S : Finset ι} {K M_φ : ℕ} {ε η : ℝ}
    (hS : S.card ≤ K) (htail : measureProb ψ Sᶜ ≤ ε) (hη : 0 ≤ η) :
    ((hadamardStatePMF ψ hψ S M_φ).toOuterMeasure
      {ω : HadamardOutcome S M_φ |
        fidelity ψ (estStateNorm S ω) < 1 - ε - 2 * (K : ℝ) * η ^ 2}).toReal ≤
      4 * (K : ℝ) * Real.exp (-((M_φ : ℝ) * η ^ 2) / 2) := by
  classical
  let BadAt : S → Set (HadamardOutcome S M_φ) := fun b ↦
    {ω | η ≤ |hadamardEst (ω b).1 - (ψ.ofLp b.1).re| ∨
      η ≤ |hadamardEst (ω b).2 - (ψ.ofLp b.1).im|}
  have hsub : {ω : HadamardOutcome S M_φ |
      fidelity ψ (estStateNorm S ω) < 1 - ε - 2 * (K : ℝ) * η ^ 2} ⊆
      ⋃ b : S, BadAt b := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_contra hnot
    simp only [Set.mem_iUnion, BadAt, Set.mem_ofPred_eq, not_exists, not_or, not_le] at hnot
    have hdist : ‖ψ - estStateRaw S ω‖ ^ 2 ≤ ε + 2 * (K : ℝ) * η ^ 2 := by
      rw [norm_sq_sub_eq_sum_add_measureProb_compl S ψ (estStateRaw S ω)
        (cbSupport_estStateRaw_subset S ω)]
      have hsum_le : ∑ x ∈ S, ‖(estStateRaw S ω).ofLp x - ψ.ofLp x‖ ^ 2 ≤ 2 * (K : ℝ) * η ^ 2 := by
        rw [← Finset.sum_attach S]
        calc ∑ b ∈ S.attach, ‖(estStateRaw S ω).ofLp b.1 - ψ.ofLp b.1‖ ^ 2
            ≤ ∑ _b ∈ S.attach, 2 * η ^ 2 := by
              refine Finset.sum_le_sum fun b _ ↦ ?_
              have hre_lt := (hnot b).1
              have him_lt := (hnot b).2
              have hsq_re : (hadamardEst (ω b).1 - (ψ.ofLp b.1).re) ^ 2 ≤ η ^ 2 := by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) hre_lt.le 2
              have hsq_im : (hadamardEst (ω b).2 - (ψ.ofLp b.1).im) ^ 2 ≤ η ^ 2 := by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) him_lt.le 2
              have hcoord : (estStateRaw S ω).ofLp b.1 = estComplexAmp (ω b) := by
                simp [estStateRaw, b.2]
              rw [hcoord, Complex.sq_norm, Complex.normSq_apply]
              simp only [estComplexAmp, Complex.sub_re, Complex.sub_im]
              nlinarith
          _ = (S.card : ℝ) * (2 * η ^ 2) := by
              rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
          _ ≤ (K : ℝ) * (2 * η ^ 2) := by
              have hK : (S.card : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hS
              nlinarith [sq_nonneg η]
          _ = 2 * (K : ℝ) * η ^ 2 := by ring
      linarith
    have hfid : 1 - ‖ψ - estStateRaw S ω‖ ^ 2 ≤ fidelity ψ (estStateNorm S ω) :=
      one_sub_sq_dist_le_fidelity_normalizeVec hψ (estStateRaw S ω)
    linarith
  have hmono : ((hadamardStatePMF ψ hψ S M_φ).toOuterMeasure
      {ω : HadamardOutcome S M_φ |
        fidelity ψ (estStateNorm S ω) < 1 - ε - 2 * (K : ℝ) * η ^ 2}).toReal ≤
      ∑ b : S, ((hadamardStatePMF ψ hψ S M_φ).toOuterMeasure (BadAt b)).toReal := by
    have hunion : (hadamardStatePMF ψ hψ S M_φ).toOuterMeasure (⋃ b : S, BadAt b) ≤
        ∑ b : S, (hadamardStatePMF ψ hψ S M_φ).toOuterMeasure (BadAt b) := by
      have hfin := MeasureTheory.measure_biUnion_finset_le
        (μ := (hadamardStatePMF ψ hψ S M_φ).toOuterMeasure) Finset.univ BadAt
      simpa only [Finset.mem_univ, Set.iUnion_true] using hfin
    have hle := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ toOuterMeasure_ne_top _ _)
      (((hadamardStatePMF ψ hψ S M_φ).toOuterMeasure.mono hsub).trans hunion)
    rwa [ENNReal.toReal_sum fun _ _ ↦ toOuterMeasure_ne_top _ _] at hle
  have hmarg : ∀ b : S,
      ((hadamardStatePMF ψ hψ S M_φ).toOuterMeasure (BadAt b)).toReal ≤
        4 * Real.exp (-((M_φ : ℝ) * η ^ 2) / 2) := by
    intro b
    rw [toOuterMeasure_toReal_eq_sum_ite, hadamardStatePMF]
    have hrew := sum_pi_mul_eval (fun b : S ↦
      hadamardComplexPMF (ψ.ofLp b.1) (abs_re_le_one_of_norm_eq_one hψ b.1)
        (abs_im_le_one_of_norm_eq_one hψ b.1) M_φ) b
      (fun rc ↦ if rc ∈ {rc | η ≤ |hadamardEst rc.1 - (ψ.ofLp b.1).re| ∨
        η ≤ |hadamardEst rc.2 - (ψ.ofLp b.1).im|} then (1 : ℝ) else 0)
    have heq : ∑ ω : HadamardOutcome S M_φ,
        (Cslib.Probability.PMF.pi (fun b : S ↦
          hadamardComplexPMF (ψ.ofLp b.1) (abs_re_le_one_of_norm_eq_one hψ b.1)
            (abs_im_le_one_of_norm_eq_one hψ b.1) M_φ) ω).toReal *
          (if ω ∈ BadAt b then (1 : ℝ) else 0) =
        ∑ rc : (Fin M_φ → Bool) × (Fin M_φ → Bool),
          (hadamardComplexPMF (ψ.ofLp b.1) (abs_re_le_one_of_norm_eq_one hψ b.1)
            (abs_im_le_one_of_norm_eq_one hψ b.1) M_φ rc).toReal *
            (if rc ∈ {rc | η ≤ |hadamardEst rc.1 - (ψ.ofLp b.1).re| ∨
              η ≤ |hadamardEst rc.2 - (ψ.ofLp b.1).im|} then (1 : ℝ) else 0) := by
      simpa only [BadAt, Set.mem_ofPred_eq] using hrew
    rw [heq, ← toOuterMeasure_toReal_eq_sum_ite]
    exact prob_complex_coord_bad_le _ _ _ M_φ hη
  calc ((hadamardStatePMF ψ hψ S M_φ).toOuterMeasure _).toReal
      ≤ ∑ b : S, ((hadamardStatePMF ψ hψ S M_φ).toOuterMeasure (BadAt b)).toReal := hmono
    _ ≤ ∑ _b : S, 4 * Real.exp (-((M_φ : ℝ) * η ^ 2) / 2) :=
        Finset.sum_le_sum fun b _ ↦ hmarg b
    _ = (S.card : ℝ) * (4 * Real.exp (-((M_φ : ℝ) * η ^ 2) / 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ (K : ℝ) * (4 * Real.exp (-((M_φ : ℝ) * η ^ 2) / 2)) := by
        have hK : (S.card : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hS
        have hexp0 : 0 ≤ 4 * Real.exp (-((M_φ : ℝ) * η ^ 2) / 2) := by positivity
        exact mul_le_mul_of_nonneg_right hK hexp0
    _ = 4 * (K : ℝ) * Real.exp (-((M_φ : ℝ) * η ^ 2) / 2) := by ring

/-- Logarithmic specialization of `prob_fidelity_hadamard_lt_le`: for `1 ≤ K`, `0 < M_φ`, and
`0 < p_φ ≤ 1`, with failure probability at most `p_φ`, the reconstructed fidelity is at least
`1 - ε - 4 K log(4 K / p_φ) / M_φ`. -/
theorem prob_fidelity_hadamard_log_lt_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) {S : Finset ι} {K M_φ : ℕ} {ε p_φ : ℝ}
    (hK1 : 1 ≤ K) (hM : 0 < M_φ) (hS : S.card ≤ K) (htail : measureProb ψ Sᶜ ≤ ε)
    (hp0 : 0 < p_φ) (hp1 : p_φ ≤ 1) :
    ((hadamardStatePMF ψ hψ S M_φ).toOuterMeasure
      {ω : HadamardOutcome S M_φ |
        fidelity ψ (estStateNorm S ω) <
          1 - ε - 4 * (K : ℝ) * Real.log (4 * (K : ℝ) / p_φ) / (M_φ : ℝ)}).toReal ≤ p_φ := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMpos : (0 : ℝ) < (M_φ : ℝ) := Nat.cast_pos.mpr hM
  have hratio : 1 ≤ 4 * (K : ℝ) / p_φ := by
    rw [one_le_div hp0]
    have hKge : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK1
    linarith
  have hlog0 : 0 ≤ Real.log (4 * (K : ℝ) / p_φ) := Real.log_nonneg hratio
  set η : ℝ := Real.sqrt (2 * Real.log (4 * (K : ℝ) / p_φ) / (M_φ : ℝ))
  have hη0 : 0 ≤ η := Real.sqrt_nonneg _
  have hηsq : η ^ 2 = 2 * Real.log (4 * (K : ℝ) / p_φ) / (M_φ : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hbound : 2 * (K : ℝ) * η ^ 2 =
      4 * (K : ℝ) * Real.log (4 * (K : ℝ) / p_φ) / (M_φ : ℝ) := by
    rw [hηsq]; ring
  have hprob : 4 * (K : ℝ) * Real.exp (-((M_φ : ℝ) * η ^ 2) / 2) = p_φ := by
    have harg : -((M_φ : ℝ) * η ^ 2) / 2 = -Real.log (4 * (K : ℝ) / p_φ) := by
      rw [hηsq]; field_simp
    rw [harg, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  rw [← hbound, ← hprob]
  exact prob_fidelity_hadamard_lt_le ψ hψ hS htail hη0

/-- **End-to-end two-stage reduce&chop estimation guarantee**: running Algorithm 1 with `M_p`
shots and threshold `pₘ ∈ (0, 1]`, followed by `M_φ` Hadamard tests per real/imaginary
amplitude on the selected top-`K` set, returns `(K, F, fidelity)` such that the probability
of `F = true` together with fidelity strictly below
`1 - ε - 4 K log(4 K / p_φ) / M_φ` is at most `pₘ + p_φ`. -/
theorem prob_alg1_and_hadamard_fidelity_lt_le {ι : Type*} [Fintype ι] [LinearOrder ι]
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) {M_p M_φ : ℕ} (hMp : 0 < M_p) (hMφ : 0 < M_φ)
    {ε pₘ p_φ : ℝ} (hpm0 : 0 < pₘ) (hpm1 : pₘ ≤ 1) (hpφ0 : 0 < p_φ) (hpφ1 : p_φ ≤ 1) :
    let jointPMF : PMF (ℕ × Bool × ℝ) :=
      (twoSamplePMF ψ hψ M_p).bind fun p ↦
        let res := estimateCBRank M_p ε pₘ p.1 p.2
        (hadamardStatePMF ψ hψ (topObservedSet p.1 res.1) M_φ).map fun ω ↦
          (res.1, res.2.2, fidelity ψ (estStateNorm (topObservedSet p.1 res.1) ω))
    (jointPMF.toOuterMeasure
      {t : ℕ × Bool × ℝ |
        t.2.1 = true ∧
        t.2.2 < 1 - ε - 4 * (t.1 : ℝ) * Real.log (4 * (t.1 : ℝ) / p_φ) / (M_φ : ℝ)}).toReal ≤
      pₘ + p_φ := by
  classical
  intro jointPMF
  set E : Set (ℕ × Bool × ℝ) :=
    {t | t.2.1 = true ∧
      t.2.2 < 1 - ε - 4 * (t.1 : ℝ) * Real.log (4 * (t.1 : ℝ) / p_φ) / (M_φ : ℝ)}
  set BadTail : Set ((Fin M_p → ι) × (Fin M_p → ι)) :=
    {p | (estimateCBRank M_p ε pₘ p.1 p.2).2.2 = true ∧
      ε < measureProb ψ (topObservedSet p.1 (estimateCBRank M_p ε pₘ p.1 p.2).1)ᶜ}
  have henn : jointPMF.toOuterMeasure E =
      ∑ p : (Fin M_p → ι) × (Fin M_p → ι), twoSamplePMF ψ hψ M_p p *
        (hadamardStatePMF ψ hψ
          (topObservedSet p.1 (estimateCBRank M_p ε pₘ p.1 p.2).1) M_φ).toOuterMeasure
            {ω | ((estimateCBRank M_p ε pₘ p.1 p.2).1,
              (estimateCBRank M_p ε pₘ p.1 p.2).2.2,
              fidelity ψ (estStateNorm (topObservedSet p.1
                (estimateCBRank M_p ε pₘ p.1 p.2).1) ω)) ∈ E} := by
    rw [PMF.toOuterMeasure_apply]
    have hind : ∀ t : ℕ × Bool × ℝ, E.indicator (⇑jointPMF) t =
        jointPMF t * (if t ∈ E then (1 : ENNReal) else 0) := fun t ↦ by
      by_cases ht : t ∈ E <;> simp [Set.indicator, ht]
    simp_rw [hind, jointPMF, tsum_bind_mul, tsum_fintype]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    rw [tsum_map_mul, PMF.toOuterMeasure_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases hω : ((estimateCBRank M_p ε pₘ p.1 p.2).1,
        (estimateCBRank M_p ε pₘ p.1 p.2).2.2,
        fidelity ψ (estStateNorm (topObservedSet p.1
          (estimateCBRank M_p ε pₘ p.1 p.2).1) ω)) ∈ E <;>
      simp [Set.indicator, hω]
  have hrew : (jointPMF.toOuterMeasure E).toReal =
      ∑ p : (Fin M_p → ι) × (Fin M_p → ι), (twoSamplePMF ψ hψ M_p p).toReal *
        ((hadamardStatePMF ψ hψ
          (topObservedSet p.1 (estimateCBRank M_p ε pₘ p.1 p.2).1) M_φ).toOuterMeasure
            {ω | ((estimateCBRank M_p ε pₘ p.1 p.2).1,
              (estimateCBRank M_p ε pₘ p.1 p.2).2.2,
              fidelity ψ (estStateNorm (topObservedSet p.1
                (estimateCBRank M_p ε pₘ p.1 p.2).1) ω)) ∈ E}).toReal := by
    rw [henn, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun p _ ↦ ENNReal.toReal_mul
    · intro p _
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (toOuterMeasure_ne_top _ _)
  rw [hrew]
  have hpt : ∀ p : (Fin M_p → ι) × (Fin M_p → ι),
      ((hadamardStatePMF ψ hψ
        (topObservedSet p.1 (estimateCBRank M_p ε pₘ p.1 p.2).1) M_φ).toOuterMeasure
          {ω | ((estimateCBRank M_p ε pₘ p.1 p.2).1,
            (estimateCBRank M_p ε pₘ p.1 p.2).2.2,
            fidelity ψ (estStateNorm (topObservedSet p.1
              (estimateCBRank M_p ε pₘ p.1 p.2).1) ω)) ∈ E}).toReal ≤
        (if p ∈ BadTail then (1 : ℝ) else 0) + p_φ := by
    intro p
    by_cases hp : p ∈ BadTail
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hp hn)]
      let q := hadamardStatePMF ψ hψ
        (topObservedSet p.1 (estimateCBRank M_p ε pₘ p.1 p.2).1) M_φ
      set Ep : Set (HadamardOutcome
          (topObservedSet p.1 (estimateCBRank M_p ε pₘ p.1 p.2).1) M_φ) :=
        {ω | ((estimateCBRank M_p ε pₘ p.1 p.2).1,
          (estimateCBRank M_p ε pₘ p.1 p.2).2.2,
          fidelity ψ (estStateNorm (topObservedSet p.1
            (estimateCBRank M_p ε pₘ p.1 p.2).1) ω)) ∈ E}
      have hle1 : (q.toOuterMeasure Ep).toReal ≤ 1 := by
        have hadd := toOuterMeasure_toReal_add_compl q Ep
        have hnn : 0 ≤ (q.toOuterMeasure Epᶜ).toReal := ENNReal.toReal_nonneg
        linarith
      change (q.toOuterMeasure Ep).toReal ≤ 1 + p_φ
      linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp), zero_add]
      by_cases hF : (estimateCBRank M_p ε pₘ p.1 p.2).2.2 = true
      · have htail :
            measureProb ψ (topObservedSet p.1 (estimateCBRank M_p ε pₘ p.1 p.2).1)ᶜ ≤ ε := by
          by_contra hgt
          push Not at hgt
          exact hp ⟨hF, hgt⟩
        have hspec := estimateCBRank_spec M_p ε pₘ p.1 p.2 hF
        have hset : {ω : HadamardOutcome
              (topObservedSet p.1 (estimateCBRank M_p ε pₘ p.1 p.2).1) M_φ |
              ((estimateCBRank M_p ε pₘ p.1 p.2).1,
              (estimateCBRank M_p ε pₘ p.1 p.2).2.2,
              fidelity ψ (estStateNorm (topObservedSet p.1
                (estimateCBRank M_p ε pₘ p.1 p.2).1) ω)) ∈ E} =
            {ω | fidelity ψ (estStateNorm (topObservedSet p.1
              (estimateCBRank M_p ε pₘ p.1 p.2).1) ω) <
              1 - ε - 4 * ((estimateCBRank M_p ε pₘ p.1 p.2).1 : ℝ) *
                Real.log (4 * ((estimateCBRank M_p ε pₘ p.1 p.2).1 : ℝ) / p_φ) / (M_φ : ℝ)} := by
          ext ω
          simp [E, hF]
        rw [hset]
        exact prob_fidelity_hadamard_log_lt_le ψ hψ hspec.1 hMφ (card_topObservedSet_le p.1 _)
          htail hpφ0 hpφ1
      · have hempty : {ω : HadamardOutcome (topObservedSet p.1
            (estimateCBRank M_p ε pₘ p.1 p.2).1) M_φ |
              ((estimateCBRank M_p ε pₘ p.1 p.2).1,
                (estimateCBRank M_p ε pₘ p.1 p.2).2.2,
                fidelity ψ (estStateNorm (topObservedSet p.1
                  (estimateCBRank M_p ε pₘ p.1 p.2).1) ω)) ∈ E} = ∅ := by
          ext ω
          simp [E, hF]
        rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
        exact hpφ0.le
  calc ∑ p : (Fin M_p → ι) × (Fin M_p → ι), (twoSamplePMF ψ hψ M_p p).toReal *
        ((hadamardStatePMF ψ hψ
          (topObservedSet p.1 (estimateCBRank M_p ε pₘ p.1 p.2).1) M_φ).toOuterMeasure _).toReal
      ≤ ∑ p : (Fin M_p → ι) × (Fin M_p → ι),
          (twoSamplePMF ψ hψ M_p p).toReal * ((if p ∈ BadTail then (1 : ℝ) else 0) + p_φ) :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hpt p) ENNReal.toReal_nonneg
    _ = ((twoSamplePMF ψ hψ M_p).toOuterMeasure BadTail).toReal + p_φ := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul,
          ← toOuterMeasure_toReal_eq_sum_ite]
    _ ≤ pₘ + p_φ := by
        have htail_bound : ((twoSamplePMF ψ hψ M_p).toOuterMeasure BadTail).toReal ≤ pₘ :=
          alg1_soundness_tail ψ hψ hMp hpm0 hpm1
        linarith

end HadamardTestModel

section Lemma33Counterexamples

/-- **Counterexample to Appendix D variance constant (`main.tex:753`)**: for the uniform
1-qubit state `|+⟩ = (|0⟩ + |1⟩) / √2`, each amplitude has `|α|² = 1/2`, and for every
`M_φ ≥ 1` the exact Hadamard-test mean squared error per amplitude is `3 / (2 M_φ)`, strictly
exceeding Appendix D's claimed bound `1 / (2 M_φ)` by a factor of `3`. -/
theorem hadamard_single_amp_mse_exceeds_appendixD {M_φ : ℕ} (hM : 0 < M_φ) :
    let α : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    have hre : |α.re| ≤ 1 := by
      simp only [α, Complex.ofReal_re, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
    have him : |α.im| ≤ 1 := by simp [α]
    1 / (2 * (M_φ : ℝ)) <
      ∑ rc : (Fin M_φ → Bool) × (Fin M_φ → Bool),
        (hadamardComplexPMF α hre him M_φ rc).toReal * ‖estComplexAmp rc - α‖ ^ 2 := by
  intro α hre him
  rw [expect_sq_err_hadamardComplex α hre him hM]
  have hα : ‖α‖ ^ 2 = 1 / 2 := by
    simp only [α, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hα]
  have hMpos : (0 : ℝ) < (M_φ : ℝ) := Nat.cast_pos.mpr hM
  rw [div_lt_div_iff₀ (by positivity) hMpos]
  linarith

/-- **Counterexample to literal Lemma 3.3 (`le.error`, `main.tex:270-276`)**:
for the 1-qubit state `|ψ⟩ = (|0⟩ + |1⟩) / √2`, full support `S = univ` (`K = 2`, so `m = 0`
always), `ε = 1/4`, `M_φ = 2`, and `M_p = 88`, the literal fidelity threshold is
`1 - ε - K / (2 M_φ (1 - m / M_p)) = 1/4` and the claimed failure-probability bound is
`exp(-2 M_p (ε - m / M_p)²) = exp(-11) ≤ 1 / 2048`. Yet under the exact Hadamard-test
distribution `hadamardStatePMF`, the single outcome producing `(-|0⟩ + |1⟩) / √2 ⊥ |ψ⟩`
(giving fidelity `0 < 1/4` for both normalized and unnormalized estimators) occurs with exact
probability `1 / 1024 > exp(-11)`. -/
theorem error_estimation_literal_prob_false :
    ∃ (ψ : Qubits 1) (hψ : ‖ψ‖ = 1),
      let S : Finset (Fin 1 → Bool) := Finset.univ
      let K : ℕ := 2
      let M_p : ℕ := 88
      let M_φ : ℕ := 2
      let m : ℕ := 0
      let ε : ℝ := 1 / 4
      S.card = K ∧
      Real.exp (-2 * (M_p : ℝ) * (ε - (m : ℝ) / (M_p : ℝ)) ^ 2) <
        ((hadamardStatePMF ψ hψ S M_φ).toOuterMeasure
          {ω | fidelity ψ (estStateNorm S ω) <
            1 - ε - (K : ℝ) / (2 * (M_φ : ℝ) * (1 - (m : ℝ) / (M_p : ℝ)))}).toReal := by
  let b0 : Fin 1 → Bool := fun _ ↦ false
  let b1 : Fin 1 → Bool := fun _ ↦ true
  have hne : b0 ≠ b1 := fun h ↦ Bool.false_ne_true (congrFun h 0)
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {b0, b1} := by
    ext b
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hb : b 0
    · left; funext i; fin_cases i; exact hb
    · right; funext i; fin_cases i; exact hb
  let ψ : Qubits 1 := WithLp.toLp 2 fun _ : Fin 1 → Bool ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hψ : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, huniv, Finset.sum_pair hne]
      simp only [ψ, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [norm_nonneg ψ]
  refine ⟨ψ, hψ, ?_, ?_⟩
  · rw [huniv, Finset.card_pair hne]
  · -- Construct the explicit orthogonal bad outcome `ω_bad`:
    -- `b0 ↦ (-1, 0)` via `(![true, true], ![false, true])`,
    -- `b1 ↦ (+1, 0)` via `(![false, false], ![false, true])`.
    let alt : Fin 2 → Bool := fun j ↦ decide (j.val = 1)
    let ω_bad : HadamardOutcome (Finset.univ : Finset (Fin 1 → Bool)) 2 := fun b ↦
      if b.1 0 then (fun _ ↦ false, alt) else (fun _ ↦ true, alt)
    have halt_est : hadamardEst alt = 0 := by
      simp only [hadamardEst, Fin.sum_univ_two, alt, hadamardScore]
      norm_num
    have htrue_est : hadamardEst (fun _ : Fin 2 ↦ true) = -1 := by
      simp only [hadamardEst, Fin.sum_univ_two, hadamardScore]
      norm_num
    have hfalse_est : hadamardEst (fun _ : Fin 2 ↦ false) = 1 := by
      simp only [hadamardEst, Fin.sum_univ_two, hadamardScore]
      norm_num
    have horth : inner ℂ ψ (estStateRaw Finset.univ ω_bad) = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have hsum_pair :
          ∑ i : Fin 1 → Bool, (estStateRaw Finset.univ ω_bad).ofLp i * star (ψ.ofLp i) =
          (estStateRaw Finset.univ ω_bad).ofLp b0 * star (ψ.ofLp b0) +
          (estStateRaw Finset.univ ω_bad).ofLp b1 * star (ψ.ofLp b1) := by
        let f : (Fin 1 → Bool) → ℂ := fun i ↦
          (estStateRaw Finset.univ ω_bad).ofLp i * star (ψ.ofLp i)
        change ∑ i ∈ (Finset.univ : Finset (Fin 1 → Bool)), f i = f b0 + f b1
        rw [huniv, Finset.sum_pair hne]
      change ∑ i : Fin 1 → Bool, (estStateRaw Finset.univ ω_bad).ofLp i * star (ψ.ofLp i) = 0
      rw [hsum_pair]
      have h0 : (estStateRaw Finset.univ ω_bad).ofLp b0 = -1 := by
        simp only [estStateRaw, Finset.mem_univ, ↓reduceDIte, estComplexAmp, ω_bad, b0,
          Bool.false_eq_true, ↓reduceIte, htrue_est, halt_est]
        apply Complex.ext <;> simp
      have h1 : (estStateRaw Finset.univ ω_bad).ofLp b1 = 1 := by
        simp only [estStateRaw, Finset.mem_univ, ↓reduceDIte, estComplexAmp, ω_bad, b1,
          ↓reduceIte, hfalse_est, halt_est]
        apply Complex.ext <;> simp
      rw [h0, h1]
      simp [ψ]
    have hfid0 : fidelity ψ (estStateNorm Finset.univ ω_bad) = 0 := by
      rw [fidelity_eq_norm_inner_sq, estStateNorm, normalizeVec_eq_smul, inner_smul_right, horth,
        mul_zero, norm_zero, zero_pow two_ne_zero]
    have hmem : ω_bad ∈ {ω | fidelity ψ (estStateNorm Finset.univ ω) <
        1 - (1 / 4 : ℝ) - ((2 : ℕ) : ℝ) /
          (2 * ((2 : ℕ) : ℝ) * (1 - ((0 : ℕ) : ℝ) / ((88 : ℕ) : ℝ)))} := by
      simp only [Set.mem_ofPred_eq, hfid0]
      norm_num
    have hsingle : (hadamardStatePMF ψ hψ Finset.univ 2 ω_bad).toReal ≤
        ((hadamardStatePMF ψ hψ Finset.univ 2).toOuterMeasure
          {ω | fidelity ψ (estStateNorm Finset.univ ω) <
            1 - (1 / 4 : ℝ) - ((2 : ℕ) : ℝ) /
              (2 * ((2 : ℕ) : ℝ) * (1 - ((0 : ℕ) : ℝ) / ((88 : ℕ) : ℝ)))}).toReal := by
      have hle : hadamardStatePMF ψ hψ Finset.univ 2 ω_bad ≤
          (hadamardStatePMF ψ hψ Finset.univ 2).toOuterMeasure
            {ω | fidelity ψ (estStateNorm Finset.univ ω) <
              1 - (1 / 4 : ℝ) - ((2 : ℕ) : ℝ) /
                (2 * ((2 : ℕ) : ℝ) * (1 - ((0 : ℕ) : ℝ) / ((88 : ℕ) : ℝ)))} := by
        rw [← PMF.toOuterMeasure_apply_singleton]
        exact (hadamardStatePMF ψ hψ Finset.univ 2).toOuterMeasure.mono
          (Set.singleton_subset_iff.mpr hmem)
      exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) hle
    have hmass : (hadamardStatePMF ψ hψ Finset.univ 2 ω_bad).toReal = 1 / 1024 := by
      have hpair_univ : (Finset.univ : Finset (Finset.univ : Finset (Fin 1 → Bool))) =
          {⟨b0, Finset.mem_univ _⟩, ⟨b1, Finset.mem_univ _⟩} := by
        ext ⟨b, _⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff]
        have hb := Finset.mem_univ b
        rw [huniv, Finset.mem_insert, Finset.mem_singleton] at hb
        exact hb
      have hsub_ne : (⟨b0, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin 1 → Bool))) ≠
          ⟨b1, Finset.mem_univ _⟩ := fun h ↦ hne (congrArg Subtype.val h)
      have hcomp_eval : ∀ (α : ℂ) (hre : |α.re| ≤ 1) (him : |α.im| ≤ 1)
          (r c : Fin 2 → Bool),
          (hadamardComplexPMF α hre him 2 (r, c)).toReal =
            (hadamardRepeatPMF α.re hre 2 r).toReal * (hadamardRepeatPMF α.im him 2 c).toReal := by
        intro α hre him r c
        rw [hadamardComplexPMF, PMF.bind_apply, tsum_fintype,
          Finset.sum_eq_single r (fun r' _ hr' ↦ ?_) (fun h ↦ absurd (Finset.mem_univ r) h)]
        · have hmap : (hadamardRepeatPMF α.im him 2).map (fun c' ↦ (r, c')) (r, c) =
              hadamardRepeatPMF α.im him 2 c := by
            rw [PMF.map_apply, tsum_fintype,
              Finset.sum_eq_single c (fun c' _ hc' ↦ ?_) (fun h ↦ absurd (Finset.mem_univ c) h)]
            · simp
            · simp [Ne.symm hc']
          rw [hmap, ENNReal.toReal_mul]
        · have hmap0 : (hadamardRepeatPMF α.im him 2).map (fun c' ↦ (r', c')) (r, c) = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            refine Finset.sum_eq_zero fun c' _ ↦ ?_
            simp [Ne.symm hr']
          rw [hmap0, mul_zero]
      rw [hadamardStatePMF, pi_apply, ENNReal.toReal_prod, hpair_univ, Finset.prod_pair hsub_ne]
      have hb0_eq : ω_bad ⟨b0, Finset.mem_univ _⟩ = (fun _ ↦ true, alt) := by
        simp [ω_bad, b0]
      have hb1_eq : ω_bad ⟨b1, Finset.mem_univ _⟩ = (fun _ ↦ false, alt) := by
        simp [ω_bad, b1]
      rw [hb0_eq, hb1_eq, hcomp_eval, hcomp_eval]
      simp only [hadamardRepeatPMF, pi_apply, Fin.prod_univ_two, ENNReal.toReal_mul]
      have hre_val : (ψ.ofLp b0).re = (Real.sqrt 2)⁻¹ ∧ (ψ.ofLp b1).re = (Real.sqrt 2)⁻¹ := by
        exact ⟨rfl, rfl⟩
      have him_val : (ψ.ofLp b0).im = 0 ∧ (ψ.ofLp b1).im = 0 := by
        exact ⟨rfl, rfl⟩
      have h0_t :
          (hadamardBitPMF (ψ.ofLp b0).re (abs_re_le_one_of_norm_eq_one hψ b0) true).toReal =
          (1 - (Real.sqrt 2)⁻¹) / 2 := by
        rw [hadamardBitPMF_true_toReal, hre_val.1]
      have h1_f :
          (hadamardBitPMF (ψ.ofLp b1).re (abs_re_le_one_of_norm_eq_one hψ b1) false).toReal =
          (1 + (Real.sqrt 2)⁻¹) / 2 := by
        rw [hadamardBitPMF_false_toReal, hre_val.2]
      have h0_if :
          (hadamardBitPMF (ψ.ofLp b0).im (abs_im_le_one_of_norm_eq_one hψ b0) (alt 0)).toReal =
          1 / 2 := by
        change (hadamardBitPMF (ψ.ofLp b0).im _ false).toReal = 1 / 2
        rw [hadamardBitPMF_false_toReal, him_val.1]; norm_num
      have h0_it :
          (hadamardBitPMF (ψ.ofLp b0).im (abs_im_le_one_of_norm_eq_one hψ b0) (alt 1)).toReal =
          1 / 2 := by
        change (hadamardBitPMF (ψ.ofLp b0).im _ true).toReal = 1 / 2
        rw [hadamardBitPMF_true_toReal, him_val.1]; norm_num
      rw [h0_t, h1_f, h0_if, h0_it]
      have hsq2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
        rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      have hprod : ((1 - (Real.sqrt 2)⁻¹) / 2) * ((1 + (Real.sqrt 2)⁻¹) / 2) = 1 / 8 := by
        have h1 : (1 - (Real.sqrt 2)⁻¹) * (1 + (Real.sqrt 2)⁻¹) = 1 - ((Real.sqrt 2)⁻¹) ^ 2 := by
          ring
        linarith
      calc ((1 - (Real.sqrt 2)⁻¹) / 2 * ((1 - (Real.sqrt 2)⁻¹) / 2)) * (1 / 2 * (1 / 2)) *
            (((1 + (Real.sqrt 2)⁻¹) / 2 * ((1 + (Real.sqrt 2)⁻¹) / 2)) * (1 / 2 * (1 / 2)))
          = (((1 - (Real.sqrt 2)⁻¹) / 2) * ((1 + (Real.sqrt 2)⁻¹) / 2)) ^ 2 * (1 / 16) := by ring
        _ = (1 / 8) ^ 2 * (1 / 16) := by rw [hprod]
        _ = 1 / 1024 := by norm_num
    have hexp_lt : Real.exp (-2 * ((88 : ℕ) : ℝ) * (1 / 4 - ((0 : ℕ) : ℝ) / ((88 : ℕ) : ℝ)) ^ 2) <
        1 / 1024 := by
      have harg : -2 * ((88 : ℕ) : ℝ) * (1 / 4 - ((0 : ℕ) : ℝ) / ((88 : ℕ) : ℝ)) ^ 2 = -11 := by
        norm_num
      rw [harg, Real.exp_neg]
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he11 : (2048 : ℝ) ≤ Real.exp 11 := by
        have hpow : (2 : ℝ) ^ 11 ≤ (Real.exp 1) ^ 11 :=
          pow_le_pow_left₀ (by norm_num) he2 11
        rw [← Real.exp_nat_mul] at hpow
        norm_num at hpow
        exact hpow
      have hinv : (Real.exp 11)⁻¹ ≤ (2048 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) he11
      linarith
    exact hexp_lt.trans_le (hmass.symm.le.trans hsingle)

/-- **Unconditional non-degenerate joint-hypothesis witness**: on the 4-dimensional 2-qubit basis
`Fin 4`, the orthonormal basis vectors `|0⟩, |1⟩, |2⟩` with `δ = x = 1/4` jointly witness all
hypotheses of `orthogonal_decomp_dist_and_fidelity`, and the Bell state `(|0⟩ + |3⟩) / √2` with
`S = {0, 3}`, `K = 2`, `M_p = 16`, `M_φ = 32`, `ε = 1/4`, `pₘ = 1/4`, `p_φ = 1/4` jointly
witnesses all hypotheses of `expect_fidelity_hadamard_ge`, `prob_fidelity_hadamard_log_lt_le`,
and `prob_alg1_and_hadamard_fidelity_lt_le`. -/
theorem nonvacuity_witness_error_estimation :
    let k : EuclideanSpace ℂ (Fin 4) := ket 0
    let kc : EuclideanSpace ℂ (Fin 4) := ket 1
    let kp : EuclideanSpace ℂ (Fin 4) := ket 2
    let ψ : EuclideanSpace ℂ (Fin 4) := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket 0 + ket 3)
    let S : Finset (Fin 4) := {0, 3}
    ‖k‖ = 1 ∧ ‖kc‖ = 1 ∧ ‖kp‖ = 1 ∧
      inner ℂ k kc = 0 ∧ inner ℂ k kp = 0 ∧ inner ℂ kc kp = 0 ∧
      ‖ψ‖ = 1 ∧ S.card ≤ 2 ∧ measureProb ψ Sᶜ ≤ (1 / 4 : ℝ) := by
  intro k kc kp ψ S
  have h01 : inner ℂ k kc = 0 := by
    simp [k, kc, ket, EuclideanSpace.inner_single_left]
  have h02 : inner ℂ k kp = 0 := by
    simp [k, kp, ket, EuclideanSpace.inner_single_left]
  have h12 : inner ℂ kc kp = 0 := by
    simp [kc, kp, ket, EuclideanSpace.inner_single_left]
  have hψ : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      have hin : inner ℂ (ket (0 : Fin 4)) (ket (3 : Fin 4)) = 0 := by
        simp [ket, EuclideanSpace.inner_single_left]
      rw [norm_smul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        norm_add_sq (𝕜 := ℂ), norm_ket, norm_ket, hin, map_zero]
      norm_num
    nlinarith [norm_nonneg ψ]
  have hcompl : measureProb ψ Sᶜ = 0 := by
    rw [measureProb]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp only [Finset.mem_compl, S, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have h0x : (ψ.ofLp x) = 0 := by
      simp [ψ, ket_apply, hx.1, hx.2]
    rw [h0x, norm_zero, zero_pow two_ne_zero]
  refine ⟨norm_ket 0, norm_ket 1, norm_ket 2, h01, h02, h12, hψ, by decide, ?_⟩
  rw [hcompl]
  norm_num

end Lemma33Counterexamples

end Papers.arxiv_2212_11862
