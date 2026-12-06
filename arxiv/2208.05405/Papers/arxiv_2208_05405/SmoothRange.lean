module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "Computing the theta
   function", arXiv:2208.05405, https://arxiv.org/abs/2208.05405. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.LatticeTheta
public import Papers.arxiv_2208_05405.Defs
public import Papers.arxiv_2208_05405.SubspacePoints

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The Smooth Range and Deterministic FPTAS (Remark 2.1.5 and Section 8)

This module formalizes Remark 2.1.5 and Section 8 of Alexander Barvinok,
*Computing the theta function* (`arXiv:2208.05405`):

1. **Theorem 8.1(1)** (`theorem_8_1_part1`): tail bound
   `∑_{x ∈ ℤⁿ, ‖x‖² ≥ k} exp(-⟨B x, x⟩) ≤ 60 n^{(1 - γ) k}` for `γ > 1`, `n ≥ 2`, `k ≥ 1`, and
   `s I ≼ B` with `s ≥ γ ln n`.
2. **Theorem 8.1(2)** (`smoothThreshold`, `theorem_8_1_part2`): concentration bound
   `|-1 + ∑_{x ∈ ℤⁿ} exp(-⟨B x, x⟩ + i ⟨b, x⟩)| ≤ 1 / 2` for `n ≥ exp(5 / (γ - 1))`.
3. **Theorem 8.1(3)** (`intBallFinset`, `theorem_8_1_part3`): lattice-ball cardinality bound
   `|{x ∈ ℤⁿ : ‖x‖² ≤ k}| ≤ (2 n + 2)^k`.
4. **Section 8.2 & Remark 2.1.5** (`smoothCutoff`, `smoothThetaApprox`, `smooth_fptas_direct`,
   `smoothReciprocalThetaApprox`, `smooth_fptas_reciprocal`, `smooth_asymptotic_direct`,
   `smooth_asymptotic_reciprocal`, `integral_exp_neg_quadForm_sub`): deterministic FPTAS and
   `1 + O(n^{1 - γ})` asymptotics in both the direct and reciprocal smooth regimes.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Papers.arxiv_2208_05405

open Filter Matrix MeasureTheory
open scoped Real InnerProductSpace Topology

public section

/-! ## Section 8.1: Tail Estimates, Concentration Around `1`, and Lattice-Ball Counting -/

private lemma exp_four_le_sixty : Real.exp 4 ≤ 60 := by
  have h1 : Real.exp 1 ≤ 272 / 100 := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
  calc Real.exp 4
      = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (272 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 4
    _ ≤ 60 := by norm_num

private lemma one_hundred_twenty_le_exp_five : (120 : ℝ) ≤ Real.exp 5 := by
  have h1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (120 : ℝ)
      ≤ (2.718 : ℝ) ^ 5 := by norm_num
    _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) h1 5
    _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num

/-- **Theorem 8.1(1) (`arXiv:2208.05405`)**: For `γ > 1`, `n ≥ 2`, `s ≥ γ ln n`, positive-definite
`B` with `s I ≼ B`, and any integer `k ≥ 1`,
`∑_{x ∈ ℤⁿ, ‖x‖² ≥ k} exp(-⟨B x, x⟩) ≤ 60 n^{(1 - γ) k}`. -/
theorem theorem_8_1_part1 {n : ℕ} (hn : 2 ≤ n) {γ s : ℝ} (hγ : 1 < γ)
    (hs : γ * Real.log (n : ℝ) ≤ s) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    (hlo : loewnerLE (s • 1) B) {k : ℕ} (hk : 1 ≤ k) :
    (∑' x : {x : Fin n → ℤ // (k : ℝ) ≤ ‖zVec x‖ ^ 2},
        Real.exp (-quadForm B (zVec x.1))) ≤
      60 * (n : ℝ) ^ ((1 - γ) * (k : ℝ)) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  let τ : ℝ := (γ - 1) * Real.log (n : ℝ)
  have hτ_pos : 0 < τ := mul_pos (by linarith) hlogn_pos
  have hs_sub_ge : Real.log (n : ℝ) ≤ s - τ := by dsimp [τ]; linarith
  have hs_sub_pos : 0 < s - τ := lt_of_lt_of_le hlogn_pos hs_sub_ge
  have _hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hB_sum : Summable fun x : Fin n → ℤ ↦ Real.exp (-quadForm B (zVec x)) :=
    hB.summable_posDefTheta.congr fun x ↦ congrArg Real.exp (by rw [quadForm_zVec])
  have hsub_sum : Summable fun x : Fin n → ℤ ↦ Real.exp (-(s - τ) * ‖zVec x‖ ^ 2) := by
    refine ((Matrix.PosDef.one.smul hs_sub_pos).summable_posDefTheta).congr fun x ↦
      congrArg Real.exp ?_
    rw [← quadForm_zVec, quadForm_smul, quadForm_one, neg_mul]
  have hterm : ∀ x : {x : Fin n → ℤ // (k : ℝ) ≤ ‖zVec x‖ ^ 2},
      Real.exp (-quadForm B (zVec x.1)) ≤
        Real.exp (-τ * (k : ℝ)) * Real.exp (-(s - τ) * ‖zVec x.1‖ ^ 2) := fun x ↦ by
    have hq := quadForm_le_of_loewnerLE hlo (zVec x.1)
    rw [quadForm_smul, quadForm_one] at hq
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [x.2])
  have hsum_le :
      (∑' x : {x : Fin n → ℤ // (k : ℝ) ≤ ‖zVec x‖ ^ 2},
          Real.exp (-quadForm B (zVec x.1))) ≤
        Real.exp (-τ * (k : ℝ)) *
          Matrix.posDefTheta ((s - τ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    calc (∑' x : {x : Fin n → ℤ // (k : ℝ) ≤ ‖zVec x‖ ^ 2},
            Real.exp (-quadForm B (zVec x.1)))
        ≤ ∑' x : {x : Fin n → ℤ // (k : ℝ) ≤ ‖zVec x‖ ^ 2},
            Real.exp (-τ * (k : ℝ)) * Real.exp (-(s - τ) * ‖zVec x.1‖ ^ 2) :=
          (hB_sum.subtype _).tsum_le_tsum hterm ((hsub_sum.subtype _).mul_left _)
      _ = Real.exp (-τ * (k : ℝ)) *
            ∑' x : {x : Fin n → ℤ // (k : ℝ) ≤ ‖zVec x‖ ^ 2},
              Real.exp (-(s - τ) * ‖zVec x.1‖ ^ 2) := tsum_mul_left
      _ ≤ Real.exp (-τ * (k : ℝ)) * ∑' x : Fin n → ℤ, Real.exp (-(s - τ) * ‖zVec x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Summable.tsum_subtype_le _ {x : Fin n → ℤ | (k : ℝ) ≤ ‖zVec x‖ ^ 2}
              (fun _ ↦ (Real.exp_pos _).le) hsub_sum)
            (Real.exp_pos _).le
      _ = Real.exp (-τ * (k : ℝ)) *
            Matrix.posDefTheta ((s - τ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
          congr 1
          rw [Matrix.posDefTheta_def]
          refine tsum_congr fun x ↦ congrArg Real.exp ?_
          rw [← quadForm_zVec, quadForm_smul, quadForm_one, neg_mul]
  have hexp_le_inv : Real.exp (-(s - τ)) ≤ (n : ℝ)⁻¹ := by
    calc Real.exp (-(s - τ))
        ≤ Real.exp (-Real.log (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (n : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hn_pos]
  have hn_inv_le_half : (n : ℝ)⁻¹ ≤ 1 / 2 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    calc (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ two_pos hn2
      _ = 1 / 2 := by norm_num
  have htheta_le : Matrix.posDefTheta ((s - τ) • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤ 60 := by
    refine (posDefTheta_smul_one_le n hs_sub_pos).trans ?_
    refine (Real.exp_le_exp.mpr ?_).trans exp_four_le_sixty
    have hnum : 2 * (n : ℝ) * Real.exp (-(s - τ)) ≤ 2 := by
      calc 2 * (n : ℝ) * Real.exp (-(s - τ))
          ≤ 2 * (n : ℝ) * (n : ℝ)⁻¹ := by gcongr
        _ = 2 := by field_simp [hn_pos.ne']
    have hden : (1 / 2 : ℝ) ≤ 1 - Real.exp (-(s - τ)) := by linarith
    calc 2 * (n : ℝ) * Real.exp (-(s - τ)) / (1 - Real.exp (-(s - τ)))
        ≤ 2 / (1 / 2 : ℝ) :=
          div_le_div₀ two_pos.le hnum (by norm_num) hden
      _ = 4 := by norm_num
  have hrpow : Real.exp (-τ * (k : ℝ)) = (n : ℝ) ^ ((1 - γ) * (k : ℝ)) := by
    rw [Real.rpow_def_of_pos hn_pos]
    congr 1
    dsimp [τ]
    ring
  calc (∑' x : {x : Fin n → ℤ // (k : ℝ) ≤ ‖zVec x‖ ^ 2},
          Real.exp (-quadForm B (zVec x.1)))
      ≤ Real.exp (-τ * (k : ℝ)) * 60 :=
        hsum_le.trans (mul_le_mul_of_nonneg_left htheta_le (Real.exp_pos _).le)
    _ = 60 * (n : ℝ) ^ ((1 - γ) * (k : ℝ)) := by rw [hrpow, mul_comm]

/-- Dimension threshold `n_0(γ) = exp(5 / (γ - 1))` from Theorem 8.1(2) and Section 8.2. -/
@[nolint defsWithUnderscore]
noncomputable def smoothThreshold (γ : ℝ) : ℝ :=
  Real.exp (5 / (γ - 1))

theorem smoothThreshold_def (γ : ℝ) :
    smoothThreshold γ = Real.exp (5 / (γ - 1)) := by
  rfl

private lemma two_le_of_smoothThreshold_le {n : ℕ} {γ : ℝ} (hγ : 1 < γ)
    (hn : smoothThreshold γ ≤ (n : ℝ)) : 2 ≤ n := by
  have hgt1 : 1 < smoothThreshold γ := by
    rw [smoothThreshold_def, Real.one_lt_exp_iff]
    exact div_pos (by norm_num) (by linarith)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := lt_of_lt_of_le hgt1 hn
  have hn_nat : 1 < n := by exact_mod_cast hn_gt1
  omega

private lemma norm_sub_one_add_posDefThetaChar_le {n : ℕ} (hn : 2 ≤ n) {γ s : ℝ}
    (hγ : 1 < γ) (hs : γ * Real.log (n : ℝ) ≤ s) {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (hlo : loewnerLE (s • 1) B) (b : EuclideanSpace ℝ (Fin n)) :
    ‖(-1 : ℂ) + B.posDefThetaChar b‖ ≤ 60 * (n : ℝ) ^ (1 - γ) := by
  let f : (Fin n → ℤ) → ℂ := fun x ↦
    Complex.exp (-(((fun i ↦ (x i : ℝ)) ⬝ᵥ (B *ᵥ fun i ↦ (x i : ℝ)) : ℝ) : ℂ) +
      Complex.I * ((∑ i, b i * (x i : ℝ) : ℝ) : ℂ))
  have hf_sum : Summable f := hB.summable_posDefThetaChar b
  have hf_norm : ∀ x : Fin n → ℤ, ‖f x‖ = Real.exp (-quadForm B (zVec x)) := fun x ↦ by
    dsimp [f]
    rw [Complex.norm_exp, quadForm_zVec]
    simp
  have hf_sum_norm : Summable fun x : Fin n → ℤ ↦ ‖f x‖ := by
    simp_rw [hf_norm]
    exact hB.summable_posDefTheta.congr fun x ↦ congrArg Real.exp (by rw [quadForm_zVec])
  let S0 : Set (Fin n → ℤ) := {0}
  have hsplit := hf_sum.tsum_subtype_add_tsum_subtype_compl S0
  have h0 : (∑' x : S0, f x.1) = 1 := by
    rw [tsum_eq_single (⟨0, rfl⟩ : S0) fun x hx ↦ False.elim (hx (Subtype.ext x.2))]
    simp [f]
  have hchar_eq : (-1 : ℂ) + B.posDefThetaChar b = ∑' x : (S0ᶜ : Set (Fin n → ℤ)), f x.1 := by
    rw [Matrix.posDefThetaChar_def, ← hsplit, h0]
    ring
  have hnz_iff : ∀ x : Fin n → ℤ, x ∈ S0ᶜ ↔ ((1 : ℕ) : ℝ) ≤ ‖zVec x‖ ^ 2 := fun x ↦ by
    simp only [S0, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hex : ∃ i : Fin n, x i ≠ 0 := by
        by_contra hall; push Not at hall; exact hx (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      rw [norm_zVec_sq, Nat.cast_one]
      have h1 : (1 : ℝ) ≤ (x i₀ : ℝ) ^ 2 := by
        have habs : (1 : ℝ) ≤ |(x i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
        nlinarith [sq_abs (x i₀ : ℝ), abs_nonneg (x i₀ : ℝ)]
      exact h1.trans (Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i : ℝ)) (Finset.mem_univ i₀))
    · intro h1 h0x
      subst h0x
      rw [zVec_zero, norm_zero, zero_pow two_ne_zero, Nat.cast_one] at h1
      linarith
  let e : (S0ᶜ : Set (Fin n → ℤ)) ≃ {x : Fin n → ℤ // ((1 : ℕ) : ℝ) ≤ ‖zVec x‖ ^ 2} :=
    Equiv.subtypeEquivRight hnz_iff
  rw [hchar_eq]
  calc ‖∑' x : (S0ᶜ : Set (Fin n → ℤ)), f x.1‖
      ≤ ∑' x : (S0ᶜ : Set (Fin n → ℤ)), ‖f x.1‖ :=
        norm_tsum_le_tsum_norm (hf_sum_norm.subtype _)
    _ = ∑' x : {x : Fin n → ℤ // ((1 : ℕ) : ℝ) ≤ ‖zVec x‖ ^ 2},
          Real.exp (-quadForm B (zVec x.1)) := by
        rw [← e.tsum_eq]
        exact tsum_congr fun x ↦ hf_norm x.1
    _ ≤ 60 * (n : ℝ) ^ ((1 - γ) * ((1 : ℕ) : ℝ)) :=
        theorem_8_1_part1 hn hγ hs hB hlo (le_rfl : 1 ≤ 1)
    _ = 60 * (n : ℝ) ^ (1 - γ) := by simp

/-- **Theorem 8.1(2) (`arXiv:2208.05405`)**: For `γ > 1`, `n ≥ n_0(γ) = exp(5 / (γ - 1))`,
`s ≥ γ ln n`, `s I ≼ B` (`B` positive definite), and any `b ∈ ℝⁿ`,
`‖-1 + Θ_char(B, b)‖ ≤ 1 / 2` (and `|-1 + Re Θ_char(B, b)| ≤ 1 / 2`). -/
theorem theorem_8_1_part2 {n : ℕ} {γ s : ℝ} (hγ : 1 < γ) (hn : smoothThreshold γ ≤ (n : ℝ))
    (hs : γ * Real.log (n : ℝ) ≤ s) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    (hlo : loewnerLE (s • 1) B) (b : EuclideanSpace ℝ (Fin n)) :
    ‖(-1 : ℂ) + B.posDefThetaChar b‖ ≤ 1 / 2 ∧
      |-1 + (B.posDefThetaChar b).re| ≤ 1 / 2 := by
  have hn2 : 2 ≤ n := two_le_of_smoothThreshold_le hγ hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge : 5 / (γ - 1) ≤ Real.log (n : ℝ) := by
    have hn' := hn
    rw [smoothThreshold_def] at hn'
    have h := Real.log_le_log (Real.exp_pos _) hn'
    rwa [Real.log_exp] at h
  have hmul_ge : 5 ≤ (γ - 1) * Real.log (n : ℝ) := by
    have hγ1 : 0 < γ - 1 := by linarith
    linarith [(div_le_iff₀ hγ1).mp hlog_ge]
  have hrpow_le : (n : ℝ) ^ (1 - γ) ≤ Real.exp (-5) := by
    rw [Real.rpow_def_of_pos hn_pos]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have h60 : 60 * (n : ℝ) ^ (1 - γ) ≤ 1 / 2 := by
    have hexp5 : Real.exp (-5) ≤ (120 : ℝ)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by norm_num) one_hundred_twenty_le_exp_five
    calc 60 * (n : ℝ) ^ (1 - γ)
        ≤ 60 * Real.exp (-5) := mul_le_mul_of_nonneg_left hrpow_le (by norm_num)
      _ ≤ 60 * (120 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hexp5 (by norm_num)
      _ = 1 / 2 := by norm_num
  have hmain := (norm_sub_one_add_posDefThetaChar_le hn2 hγ hs hB hlo b).trans h60
  refine ⟨hmain, ?_⟩
  have hre : |-1 + (B.posDefThetaChar b).re| = ‖(-1 : ℂ) + B.posDefThetaChar b‖ := by
    conv_rhs => rw [Matrix.posDefThetaChar_eq_ofReal_re B b]
    have hcast : (-1 : ℂ) + ((B.posDefThetaChar b).re : ℂ) =
        ((-1 + (B.posDefThetaChar b).re : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  rw [hre]
  exact hmain

/-- Explicit finite set `{x ∈ ℤⁿ : ‖x‖² ≤ k}` of integer vectors in the Euclidean ball of squared
radius `k`. -/
@[nolint defsWithUnderscore]
def intBallFinset (n k : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(k : ℤ)) (k : ℤ)).filter
    fun x ↦ ∑ i : Fin n, (x i) ^ 2 ≤ (k : ℤ)

theorem intBallFinset_def (n k : ℕ) :
    intBallFinset n k =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(k : ℤ)) (k : ℤ)).filter
        fun x ↦ ∑ i : Fin n, (x i) ^ 2 ≤ (k : ℤ) := by
  rfl

@[simp, grind =]
theorem mem_intBallFinset_iff {n k : ℕ} {x : Fin n → ℤ} :
    x ∈ intBallFinset n k ↔ ‖zVec x‖ ^ 2 ≤ (k : ℝ) := by
  rw [intBallFinset_def, Finset.mem_filter, Fintype.mem_piFinset, norm_zVec_sq]
  have hcast : (∑ i : Fin n, (x i : ℝ) ^ 2 ≤ (k : ℝ)) ↔
      (∑ i : Fin n, (x i) ^ 2 ≤ (k : ℤ)) := by
    exact_mod_cast Iff.rfl
  rw [hcast]
  refine ⟨fun h ↦ h.2, fun hsum ↦ ⟨fun i ↦ ?_, hsum⟩⟩
  have hi_sq : (x i) ^ 2 ≤ (k : ℤ) :=
    le_trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)) hsum
  have hi_abs : |x i| ≤ (x i) ^ 2 := by
    rcases eq_or_ne (x i) 0 with h0 | hne
    · simp [h0]
    · have h1 : (1 : ℤ) ≤ |x i| := Int.one_le_abs hne
      have hsq : |x i| ^ 2 = (x i) ^ 2 := sq_abs (x i)
      nlinarith
  have habs_k : |x i| ≤ (k : ℤ) := le_trans hi_abs hi_sq
  exact Finset.mem_Icc.mpr (abs_le.mp habs_k)

private def stepVec {n : ℕ} : Option (Fin n × Bool) → (Fin n → ℤ)
  | none => 0
  | some (i, true) => Pi.single i 1
  | some (i, false) => Pi.single i (-1)

private def decodeStepList {n : ℕ} (L : List (Option (Fin n × Bool))) : Fin n → ℤ :=
  (L.map stepVec).sum

private lemma decodeStepList_append {n : ℕ} (L₁ L₂ : List (Option (Fin n × Bool))) :
    decodeStepList (L₁ ++ L₂) = decodeStepList L₁ + decodeStepList L₂ := by
  simp [decodeStepList, List.map_append, List.sum_append]

private lemma decodeStepList_replicate_none {n : ℕ} (m : ℕ) :
    decodeStepList (List.replicate m (none : Option (Fin n × Bool))) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [decodeStepList, stepVec, List.replicate_succ] at ih ⊢

private lemma decodeStepList_replicate_some {n : ℕ} (i : Fin n) (z : ℤ) :
    decodeStepList (List.replicate z.natAbs (some (i, decide (0 ≤ z)))) = Pi.single i z := by
  have hrep : ∀ (m : ℕ) (b : Bool),
      decodeStepList (List.replicate m (some (i, b))) =
        Pi.single i (if b then (m : ℤ) else -(m : ℤ)) := by
    intro m b
    induction m with
    | zero => simp [decodeStepList]
    | succ m ih =>
      rw [List.replicate_succ]
      change stepVec (some (i, b)) + decodeStepList (List.replicate m (some (i, b))) = _
      rw [ih]
      cases b
      · simp only [stepVec, Bool.false_eq_true, ↓reduceIte, ← Pi.single_add]
        congr 1; push_cast; ring
      · simp only [stepVec, ↓reduceIte, ← Pi.single_add]
        congr 1; push_cast; ring
  rw [hrep]
  congr 1
  by_cases hz : 0 ≤ z
  · simp [hz, Int.natAbs_of_nonneg hz]
  · push Not at hz
    have hneg : -|z| = z := by rw [abs_of_neg hz, neg_neg]
    simp [not_le.mpr hz, hneg]

private def rawSteps {n : ℕ} (x : Fin n → ℤ) : List (Option (Fin n × Bool)) :=
  (List.finRange n).flatMap fun i ↦ List.replicate (x i).natAbs (some (i, decide (0 ≤ x i)))

private lemma length_rawSteps {n : ℕ} (x : Fin n → ℤ) :
    (rawSteps x).length = ∑ i : Fin n, (x i).natAbs := by
  have hgen : ∀ L : List (Fin n),
      (L.flatMap fun i ↦ List.replicate (x i).natAbs (some (i, decide (0 ≤ x i)))).length =
        (L.map fun i ↦ (x i).natAbs).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons i L ih => simp [List.flatMap_cons, List.length_append, ih]
  rw [rawSteps, hgen]
  rw [← Fin.sum_univ_def]

private lemma decodeStepList_rawSteps {n : ℕ} (x : Fin n → ℤ) :
    decodeStepList (rawSteps x) = x := by
  have hgen : ∀ L : List (Fin n),
      decodeStepList (L.flatMap fun i ↦
        List.replicate (x i).natAbs (some (i, decide (0 ≤ x i)))) =
        (L.map fun i ↦ Pi.single i (x i)).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons i L ih =>
      rw [List.flatMap_cons, decodeStepList_append, decodeStepList_replicate_some, ih,
        List.map_cons, List.sum_cons]
  rw [rawSteps, hgen]
  ext j
  have hsum_eq : ((List.finRange n).map fun i ↦ Pi.single i (x i)).sum =
      ∑ i : Fin n, Pi.single i (x i) := by
    rw [← Fin.sum_univ_def]
  rw [hsum_eq, Finset.sum_apply]
  simp [Pi.single_apply]

/-- **Theorem 8.1(3) (`arXiv:2208.05405`)**: For any dimension `n : ℕ` and radius parameter
`k : ℕ` (in particular all `k ≥ 1`), the number of integer vectors `x ∈ ℤⁿ` with `‖x‖² ≤ k` is
at most `(2 n + 2)^k`. -/
theorem theorem_8_1_part3 (n k : ℕ) :
    (intBallFinset n k).card ≤ (2 * n + 2) ^ k := by
  have hlen_le : ∀ x ∈ intBallFinset n k, (rawSteps x).length ≤ k := by
    intro x hx
    rw [length_rawSteps]
    rw [intBallFinset_def, Finset.mem_filter] at hx
    have hsum_z : (∑ i : Fin n, ((x i).natAbs : ℤ)) ≤ ∑ i : Fin n, (x i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have habs : ((x i).natAbs : ℤ) = |x i| := Int.natCast_natAbs (x i)
      rw [habs]
      rcases eq_or_ne (x i) 0 with h0 | hne
      · simp [h0]
      · have h1 : (1 : ℤ) ≤ |x i| := Int.one_le_abs hne
        have hsq : |x i| ^ 2 = (x i) ^ 2 := sq_abs (x i)
        nlinarith
    have hk_z : (∑ i : Fin n, ((x i).natAbs : ℤ)) ≤ (k : ℤ) := le_trans hsum_z hx.2
    exact_mod_cast hk_z
  let pad : ∀ x : intBallFinset n k, List (Option (Fin n × Bool)) := fun x ↦
    rawSteps x.1 ++ List.replicate (k - (rawSteps x.1).length) none
  have hpad_len : ∀ x : intBallFinset n k, (pad x).length = k := fun x ↦ by
    dsimp [pad]
    rw [List.length_append, List.length_replicate]
    have hle := hlen_le x.1 x.2
    omega
  have hpad_dec : ∀ x : intBallFinset n k, decodeStepList (pad x) = x.1 := fun x ↦ by
    dsimp [pad]
    rw [decodeStepList_append, decodeStepList_rawSteps, decodeStepList_replicate_none, add_zero]
  let enc : intBallFinset n k → (Fin k → Option (Fin n × Bool)) := fun x t ↦
    (pad x)[t.1]'(by rw [hpad_len x]; exact t.2)
  have henc_inj : Function.Injective enc := by
    intro x y hxy
    apply Subtype.ext
    have hlist_eq : ∀ z : intBallFinset n k, List.ofFn (enc z) = pad z := fun z ↦ by
      apply List.ext_getElem
      · rw [List.length_ofFn, hpad_len z]
      · intro i hi₁ hi₂
        simp [enc]
    have hp : pad x = pad y := by rw [← hlist_eq x, ← hlist_eq y, hxy]
    rw [← hpad_dec x, ← hpad_dec y, hp]
  have hcard_inj : Fintype.card (intBallFinset n k) ≤
      Fintype.card (Fin k → Option (Fin n × Bool)) :=
    Fintype.card_le_of_injective enc henc_inj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard_inj
  exact hcard_inj.trans (Nat.pow_le_pow_left (by omega) k)

/-! ## Section 8.2 & Remark 2.1.5: Deterministic FPTAS and Smooth-Range Asymptotics -/

/-- Explicit integer radius cutoff `k = ⌊ln(120 / ε) / ((γ - 1) ln n)⌋₊` for Algorithm 8.2. -/
@[nolint defsWithUnderscore]
noncomputable def smoothCutoff (n : ℕ) (γ ε : ℝ) : ℕ :=
  Nat.floor (Real.log (120 / ε) / ((γ - 1) * Real.log (n : ℝ)))

theorem smoothCutoff_def (n : ℕ) (γ ε : ℝ) :
    smoothCutoff n γ ε = Nat.floor (Real.log (120 / ε) / ((γ - 1) * Real.log (n : ℝ))) := by
  rfl

/-- Explicit finite partial sum `(8.2.2)` computed by Algorithm 8.2 in the smooth regime. -/
@[nolint defsWithUnderscore]
noncomputable def smoothThetaApprox {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (γ ε : ℝ) : ℂ :=
  ∑ x ∈ intBallFinset n (smoothCutoff n γ ε),
    Complex.exp (-(((fun i ↦ (x i : ℝ)) ⬝ᵥ (B *ᵥ fun i ↦ (x i : ℝ)) : ℝ) : ℂ) +
      Complex.I * ((∑ i, b i * (x i : ℝ) : ℝ) : ℂ))

theorem smoothThetaApprox_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (γ ε : ℝ) :
    smoothThetaApprox B b γ ε =
      ∑ x ∈ intBallFinset n (smoothCutoff n γ ε),
        Complex.exp (-(((fun i ↦ (x i : ℝ)) ⬝ᵥ (B *ᵥ fun i ↦ (x i : ℝ)) : ℝ) : ℂ) +
          Complex.I * ((∑ i, b i * (x i : ℝ) : ℝ) : ℂ)) := by
  rfl

/-- **Section 8.2 Deterministic FPTAS (Direct Smooth Regime)**: For `γ > 1`,
`n ≥ n_0(γ) = exp(5 / (γ - 1))`, `s I ≼ B` with `s ≥ γ ln n`, any `b ∈ ℝⁿ`, and `0 < ε ≤ 1`,
`smoothThetaApprox B b γ ε` sums at most `(120 / ε)^{3 / (γ - 1)}` terms and approximates
`B.posDefThetaChar b` within relative error `ε`. -/
theorem smooth_fptas_direct {n : ℕ} {γ s ε : ℝ} (hγ : 1 < γ)
    (hn : smoothThreshold γ ≤ (n : ℝ)) (hs : γ * Real.log (n : ℝ) ≤ s)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) (hlo : loewnerLE (s • 1) B)
    (b : EuclideanSpace ℝ (Fin n)) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    ((intBallFinset n (smoothCutoff n γ ε)).card : ℝ) ≤ (120 / ε) ^ (3 / (γ - 1)) ∧
      ‖smoothThetaApprox B b γ ε - B.posDefThetaChar b‖ ≤ ε * (B.posDefThetaChar b).re ∧
      |(smoothThetaApprox B b γ ε).re - (B.posDefThetaChar b).re| ≤
        ε * (B.posDefThetaChar b).re := by
  have hn2 : 2 ≤ n := two_le_of_smoothThreshold_le hγ hn
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hγ1_pos : 0 < γ - 1 := by linarith
  have h120_ge1 : 1 ≤ 120 / ε := by
    rw [one_le_div hε₀]; linarith
  let k : ℕ := smoothCutoff n γ ε
  -- Part 1: Term count bound `(120 / ε)^{3 / (γ - 1)}`
  have hcard_bound : ((intBallFinset n k).card : ℝ) ≤ (120 / ε) ^ (3 / (γ - 1)) := by
    have hc3 := theorem_8_1_part3 n k
    have hn_sq : 2 * n ≤ n * n := Nat.mul_le_mul_right n hn2
    have h2n_cube : 2 * n + 2 ≤ n ^ 3 := by
      have h1 : 4 * n ≤ n * n * n := by
        calc 4 * n = 2 * (2 * n) := by ring
          _ ≤ n * (n * n) := Nat.mul_le_mul hn2 hn_sq
          _ = n * n * n := by ring
      have hpow3 : n ^ 3 = n * n * n := by ring
      omega
    have hcard_nat : (intBallFinset n k).card ≤ (n ^ 3) ^ k :=
      hc3.trans (Nat.pow_le_pow_left h2n_cube k)
    have hcard_r : ((intBallFinset n k).card : ℝ) ≤ ((n : ℝ) ^ 3) ^ k := by
      exact_mod_cast hcard_nat
    have hk_le : (k : ℝ) ≤ Real.log (120 / ε) / ((γ - 1) * Real.log (n : ℝ)) := by
      dsimp [k, smoothCutoff]
      exact Nat.floor_le (div_nonneg (Real.log_nonneg h120_ge1) (by positivity))
    have hexp_eq : ((n : ℝ) ^ 3) ^ k =
        Real.exp ((3 * (k : ℝ)) * Real.log (n : ℝ)) := by
      rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos]
      congr 1; push_cast; ring
    have hexp_le : (3 * (k : ℝ)) * Real.log (n : ℝ) ≤
        (3 / (γ - 1)) * Real.log (120 / ε) := by
      have hmul := mul_le_mul_of_nonneg_right hk_le
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hlogn_pos.le)
      calc (3 * (k : ℝ)) * Real.log (n : ℝ)
          = (k : ℝ) * (3 * Real.log (n : ℝ)) := by ring
        _ ≤ (Real.log (120 / ε) / ((γ - 1) * Real.log (n : ℝ))) *
              (3 * Real.log (n : ℝ)) := hmul
        _ = (3 / (γ - 1)) * Real.log (120 / ε) := by
            field_simp [hγ1_pos.ne', hlogn_pos.ne']
    calc ((intBallFinset n k).card : ℝ)
        ≤ Real.exp ((3 * (k : ℝ)) * Real.log (n : ℝ)) := hcard_r.trans_eq hexp_eq
      _ ≤ Real.exp ((3 / (γ - 1)) * Real.log (120 / ε)) := Real.exp_le_exp.mpr hexp_le
      _ = (120 / ε) ^ (3 / (γ - 1)) := by
          rw [Real.rpow_def_of_pos (by positivity), mul_comm]
  -- Part 2: Truncation error bound
  let f : (Fin n → ℤ) → ℂ := fun x ↦
    Complex.exp (-(((fun i ↦ (x i : ℝ)) ⬝ᵥ (B *ᵥ fun i ↦ (x i : ℝ)) : ℝ) : ℂ) +
      Complex.I * ((∑ i, b i * (x i : ℝ) : ℝ) : ℂ))
  have hf_sum : Summable f := hB.summable_posDefThetaChar b
  have hf_norm : ∀ x : Fin n → ℤ, ‖f x‖ = Real.exp (-quadForm B (zVec x)) := fun x ↦ by
    dsimp [f]
    rw [Complex.norm_exp, quadForm_zVec]
    simp
  have hf_sum_norm : Summable fun x : Fin n → ℤ ↦ ‖f x‖ := by
    simp_rw [hf_norm]
    exact hB.summable_posDefTheta.congr fun x ↦ congrArg Real.exp (by rw [quadForm_zVec])
  let S : Set (Fin n → ℤ) := (intBallFinset n k : Set (Fin n → ℤ))
  have hsplit := hf_sum.tsum_subtype_add_tsum_subtype_compl S
  have hfin_eq : (∑' x : S, f x.1) = smoothThetaApprox B b γ ε := by
    rw [smoothThetaApprox_def]
    exact Finset.tsum_subtype' (intBallFinset n k) f
  have hdiff_eq : smoothThetaApprox B b γ ε - B.posDefThetaChar b =
      -(∑' x : (Sᶜ : Set (Fin n → ℤ)), f x.1) := by
    rw [Matrix.posDefThetaChar_def]
    change smoothThetaApprox B b γ ε - ∑' x, f x = _
    rw [← hsplit, hfin_eq]
    ring
  have hcompl_iff : ∀ x : Fin n → ℤ, x ∈ Sᶜ ↔ ((k + 1 : ℕ) : ℝ) ≤ ‖zVec x‖ ^ 2 := fun x ↦ by
    simp only [S, Set.mem_compl_iff, Finset.mem_coe, mem_intBallFinset_iff, not_le, norm_zVec_sq]
    have hlt : ((k : ℝ) < ∑ i : Fin n, (x i : ℝ) ^ 2) ↔
        ((k : ℤ) < ∑ i : Fin n, (x i) ^ 2) := by exact_mod_cast Iff.rfl
    have hle1 : (((k + 1 : ℕ) : ℝ) ≤ ∑ i : Fin n, (x i : ℝ) ^ 2) ↔
        ((k : ℤ) + 1 ≤ ∑ i : Fin n, (x i) ^ 2) := by
      push_cast
      exact_mod_cast Iff.rfl
    rw [hlt, hle1]
    omega
  let e : (Sᶜ : Set (Fin n → ℤ)) ≃ {x : Fin n → ℤ // ((k + 1 : ℕ) : ℝ) ≤ ‖zVec x‖ ^ 2} :=
    Equiv.subtypeEquivRight hcompl_iff
  have hk1_gt : Real.log (120 / ε) / ((γ - 1) * Real.log (n : ℝ)) < ((k + 1 : ℕ) : ℝ) := by
    dsimp [k, smoothCutoff]
    exact_mod_cast Nat.lt_floor_add_one (Real.log (120 / ε) / ((γ - 1) * Real.log (n : ℝ)))
  have htail_le : 60 * (n : ℝ) ^ ((1 - γ) * ((k + 1 : ℕ) : ℝ)) ≤ ε / 2 := by
    have hexp_le : (1 - γ) * ((k + 1 : ℕ) : ℝ) * Real.log (n : ℝ) ≤ -Real.log (120 / ε) := by
      have h1 : Real.log (120 / ε) < ((k + 1 : ℕ) : ℝ) * ((γ - 1) * Real.log (n : ℝ)) :=
        (div_lt_iff₀ (by positivity)).mp hk1_gt
      nlinarith
    calc 60 * (n : ℝ) ^ ((1 - γ) * ((k + 1 : ℕ) : ℝ))
        = 60 * Real.exp (Real.log (n : ℝ) * ((1 - γ) * ((k + 1 : ℕ) : ℝ))) := by
          rw [Real.rpow_def_of_pos hn_pos]
      _ ≤ 60 * Real.exp (-Real.log (120 / ε)) := by
          gcongr
          linarith
      _ = 60 * (ε / 120) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      _ = ε / 2 := by ring
  have hnorm_err : ‖smoothThetaApprox B b γ ε - B.posDefThetaChar b‖ ≤ ε / 2 := by
    rw [hdiff_eq, norm_neg]
    calc ‖∑' x : (Sᶜ : Set (Fin n → ℤ)), f x.1‖
        ≤ ∑' x : (Sᶜ : Set (Fin n → ℤ)), ‖f x.1‖ :=
          norm_tsum_le_tsum_norm (hf_sum_norm.subtype _)
      _ = ∑' x : {x : Fin n → ℤ // ((k + 1 : ℕ) : ℝ) ≤ ‖zVec x‖ ^ 2},
            Real.exp (-quadForm B (zVec x.1)) := by
          rw [← e.tsum_eq]
          exact tsum_congr fun x ↦ hf_norm x.1
      _ ≤ 60 * (n : ℝ) ^ ((1 - γ) * ((k + 1 : ℕ) : ℝ)) :=
          theorem_8_1_part1 hn2 hγ hs hB hlo (Nat.succ_pos k)
      _ ≤ ε / 2 := htail_le
  have hchar_ge_half : 1 / 2 ≤ (B.posDefThetaChar b).re := by
    have h82 := (theorem_8_1_part2 hγ hn hs hB hlo b).2
    linarith [(abs_le.mp h82).1]
  have herr_rel : ‖smoothThetaApprox B b γ ε - B.posDefThetaChar b‖ ≤
      ε * (B.posDefThetaChar b).re := by
    nlinarith
  refine ⟨hcard_bound, herr_rel, ?_⟩
  calc |(smoothThetaApprox B b γ ε).re - (B.posDefThetaChar b).re|
      = |(smoothThetaApprox B b γ ε - B.posDefThetaChar b).re| := by rw [Complex.sub_re]
    _ ≤ ‖smoothThetaApprox B b γ ε - B.posDefThetaChar b‖ := Complex.abs_re_le_norm _
    _ ≤ ε * (B.posDefThetaChar b).re := herr_rel

/-- Remark 2.1.5 direct smooth-range asymptotic `Θ_char(B, b) = 1 + O(n^{1 - γ})`: for `γ > 1`,
`n ≥ 2`, and `s I ≼ B` with `s ≥ γ ln n`, `|(B.posDefThetaChar b).re - 1| ≤ 60 n^{1 - γ}` (and at
`b = 0`, `|B.posDefTheta - 1| ≤ 60 n^{1 - γ}`). -/
theorem smooth_asymptotic_direct {n : ℕ} (hn : 2 ≤ n) {γ s : ℝ} (hγ : 1 < γ)
    (hs : γ * Real.log (n : ℝ) ≤ s) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    (hlo : loewnerLE (s • 1) B) (b : EuclideanSpace ℝ (Fin n)) :
    |(B.posDefThetaChar b).re - 1| ≤ 60 * (n : ℝ) ^ (1 - γ) := by
  have h := norm_sub_one_add_posDefThetaChar_le hn hγ hs hB hlo b
  calc |(B.posDefThetaChar b).re - 1|
      = |((-1 : ℂ) + B.posDefThetaChar b).re| := by
        rw [Complex.add_re]
        exact congrArg abs (by simp; ring)
    _ ≤ ‖(-1 : ℂ) + B.posDefThetaChar b‖ := Complex.abs_re_le_norm _
    _ ≤ 60 * (n : ℝ) ^ (1 - γ) := h

private lemma loewnerLE_pi_sq_inv_of_smooth_upper {n : ℕ} (hn : 2 ≤ n) {γ : ℝ} (hγ : 1 < γ)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    (hhi : loewnerLE B ((Real.pi ^ 2 / (γ * Real.log (n : ℝ))) • 1)) :
    loewnerLE ((γ * Real.log (n : ℝ)) • 1) (Real.pi ^ 2 • B⁻¹) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  obtain ⟨c, hc, hcoerc⟩ := hB.exists_pos_forall_le_dotProduct_mulVec
  have hB_lo : loewnerLE (c • 1) B := by
    rw [loewnerLE_iff_forall_quadForm_le (by simp [Matrix.IsHermitian]) hB.isHermitian]
    intro x
    rw [quadForm_smul, quadForm_one, quadForm_eq_dotProduct]
    have hx := hcoerc x.ofLp
    have hnorm : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    rwa [hnorm] at hx
  obtain ⟨hinv_lo, _⟩ := loewnerLE_inv_of_posDef hB hc hB_lo hhi
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have h1 := loewnerLE_smul_pos hpi.le hinv_lo
  rw [smul_smul] at h1
  have h2 : Real.pi ^ 2 * (Real.pi ^ 2 / (γ * Real.log (n : ℝ)))⁻¹ = γ * Real.log (n : ℝ) := by
    field_simp [hpi.ne', (show γ * Real.log (n : ℝ) ≠ 0 by positivity)]
  rwa [h2] at h1

/-- Remark 2.1.5 reciprocal smooth-range asymptotic (`main.tex:112-114`): if `γ > 1`, `n ≥ 2`,
and `B ≼ (π² / (γ ln n)) I`, then
`|Θ(B, y) - π^{n/2} / √det B| ≤ (π^{n/2} / √det B) * 60 n^{1 - γ}`. -/
theorem smooth_asymptotic_reciprocal {n : ℕ} (hn : 2 ≤ n) {γ : ℝ} (hγ : 1 < γ)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    (hhi : loewnerLE B ((Real.pi ^ 2 / (γ * Real.log (n : ℝ))) • 1))
    (y : EuclideanSpace ℝ (Fin n)) :
    |B.posDefThetaShift y - Real.pi ^ ((n : ℝ) / 2) / Real.sqrt B.det| ≤
      Real.pi ^ ((n : ℝ) / 2) / Real.sqrt B.det * (60 * (n : ℝ) ^ (1 - γ)) := by
  have hdual_pd : (Real.pi ^ 2 • B⁻¹).PosDef := hB.inv.smul (sq_pos_of_pos Real.pi_pos)
  have hdual_lo := loewnerLE_pi_sq_inv_of_smooth_upper hn hγ hB hhi
  have hdir := smooth_asymptotic_direct hn hγ le_rfl hdual_pd hdual_lo ((2 * Real.pi) • y)
  have hrec := Matrix.posDefThetaShift_eq_pi_pow_div_sqrt_det_mul_re_posDefThetaChar hB y
  rw [Fintype.card_fin] at hrec
  let fac : ℝ := Real.pi ^ ((n : ℝ) / 2) / Real.sqrt B.det
  have hfac_pos : 0 < fac :=
    div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.sqrt_pos.mpr hB.det_pos)
  have hsub : B.posDefThetaShift y - fac =
      fac * (((Real.pi ^ 2 • B⁻¹).posDefThetaChar ((2 * Real.pi) • y)).re - 1) := by
    rw [hrec]; dsimp [fac]; ring
  rw [hsub, abs_mul, abs_of_pos hfac_pos]
  exact mul_le_mul_of_nonneg_left hdir hfac_pos.le

/-- Explicit finite-sum estimator for `Θ(B, y)` in the reciprocal smooth regime
(`main.tex:701-703`), obtained by Bellman–Sherman reciprocity and `smoothThetaApprox` on
`π² B⁻¹`. -/
@[nolint defsWithUnderscore]
noncomputable def smoothReciprocalThetaApprox {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ ε : ℝ) : ℝ :=
  Real.pi ^ ((n : ℝ) / 2) / Real.sqrt B.det *
    (smoothThetaApprox (Real.pi ^ 2 • B⁻¹) ((2 * Real.pi) • y) γ ε).re

theorem smoothReciprocalThetaApprox_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ ε : ℝ) :
    smoothReciprocalThetaApprox B y γ ε =
      Real.pi ^ ((n : ℝ) / 2) / Real.sqrt B.det *
        (smoothThetaApprox (Real.pi ^ 2 • B⁻¹) ((2 * Real.pi) • y) γ ε).re := by
  rfl

/-- **Section 8 Reciprocal Deterministic FPTAS (`main.tex:701-703`)**: For `γ > 1`,
`n ≥ n_0(γ) = exp(5 / (γ - 1))`, positive-definite `B` with `B ≼ (π² / (γ ln n)) I`, any
`y ∈ ℝⁿ`, and `0 < ε ≤ 1`, `smoothReciprocalThetaApprox B y γ ε` sums at most
`(120 / ε)^{3 / (γ - 1)}` terms and approximates `Θ(B, y)` within relative error `ε`. -/
theorem smooth_fptas_reciprocal {n : ℕ} {γ ε : ℝ} (hγ : 1 < γ)
    (hn : smoothThreshold γ ≤ (n : ℝ)) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    (hhi : loewnerLE B ((Real.pi ^ 2 / (γ * Real.log (n : ℝ))) • 1))
    (y : EuclideanSpace ℝ (Fin n)) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    ((intBallFinset n (smoothCutoff n γ ε)).card : ℝ) ≤ (120 / ε) ^ (3 / (γ - 1)) ∧
      |smoothReciprocalThetaApprox B y γ ε - B.posDefThetaShift y| ≤
        ε * B.posDefThetaShift y := by
  have hn2 : 2 ≤ n := two_le_of_smoothThreshold_le hγ hn
  have hdual_pd : (Real.pi ^ 2 • B⁻¹).PosDef := hB.inv.smul (sq_pos_of_pos Real.pi_pos)
  have hdual_lo := loewnerLE_pi_sq_inv_of_smooth_upper hn2 hγ hB hhi
  obtain ⟨hcard, _, hre_err⟩ := smooth_fptas_direct hγ hn le_rfl hdual_pd hdual_lo
    ((2 * Real.pi) • y) hε₀ hε₁
  refine ⟨hcard, ?_⟩
  have hrec := Matrix.posDefThetaShift_eq_pi_pow_div_sqrt_det_mul_re_posDefThetaChar hB y
  rw [Fintype.card_fin] at hrec
  let fac : ℝ := Real.pi ^ ((n : ℝ) / 2) / Real.sqrt B.det
  have hfac_pos : 0 < fac :=
    div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.sqrt_pos.mpr hB.det_pos)
  have hsub : smoothReciprocalThetaApprox B y γ ε - B.posDefThetaShift y =
      fac * ((smoothThetaApprox (Real.pi ^ 2 • B⁻¹) ((2 * Real.pi) • y) γ ε).re -
        ((Real.pi ^ 2 • B⁻¹).posDefThetaChar ((2 * Real.pi) • y)).re) := by
    rw [smoothReciprocalThetaApprox_def, hrec]; dsimp [fac]; ring
  rw [hsub, abs_mul, abs_of_pos hfac_pos, hrec]
  calc fac * |(smoothThetaApprox (Real.pi ^ 2 • B⁻¹) ((2 * Real.pi) • y) γ ε).re -
          ((Real.pi ^ 2 • B⁻¹).posDefThetaChar ((2 * Real.pi) • y)).re|
      ≤ fac * (ε * ((Real.pi ^ 2 • B⁻¹).posDefThetaChar ((2 * Real.pi) • y)).re) :=
        mul_le_mul_of_nonneg_left hre_err hfac_pos.le
    _ = ε * (fac * ((Real.pi ^ 2 • B⁻¹).posDefThetaChar ((2 * Real.pi) • y)).re) := by ring

/-- Remark 2.1.5 continuous Gaussian integral identity (`main.tex:117-118`):
`∫_{x ∈ ℝⁿ} exp(-⟨B(x - y), x - y⟩) dx = π^{n/2} / √det B` for positive-definite `B`. -/
theorem integral_exp_neg_quadForm_sub {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    (y : EuclideanSpace ℝ (Fin n)) :
    (∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-quadForm B (x - y))) =
      Real.pi ^ ((n : ℝ) / 2) / Real.sqrt B.det := by
  rw [integral_sub_right_eq_self (fun u : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-quadForm B u)) y]
  let hH := hB.isHermitian
  let e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    hH.eigenvectorBasis.repr.symm
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have hemb : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← hmp.integral_comp hemb (fun u ↦ Real.exp (-quadForm B u))]
  have hquad_e : ∀ z : EuclideanSpace ℝ (Fin n),
      quadForm B (e z) = ∑ i : Fin n, hH.eigenvalues i * (z i) ^ 2 := fun z ↦ by
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ hH.eigenvalues i * z i
    have hz : e z = ∑ i : Fin n, z i • hH.eigenvectorBasis i :=
      (hH.eigenvectorBasis.sum_repr_symm z).symm
    have hw : e w = ∑ i : Fin n, (hH.eigenvalues i * z i) • hH.eigenvectorBasis i :=
      (hH.eigenvectorBasis.sum_repr_symm w).symm
    have hBe : Matrix.toEuclideanLin B (e z) = e w := by
      rw [hz, hw, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
      have heig : Matrix.toEuclideanLin B (hH.eigenvectorBasis i) =
          hH.eigenvalues i • hH.eigenvectorBasis i := by
        apply WithLp.ofLp_injective 2
        simpa [Matrix.toLpLin_apply] using hH.mulVec_eigenvectorBasis i
      rw [heig, smul_smul, mul_comm]
    rw [quadForm_def, hBe, e.inner_map_map, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change hH.eigenvalues i * z i * z i = hH.eigenvalues i * z i ^ 2
    ring
  simp_rw [hquad_e]
  have htoLp_mp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin n)
  rw [← htoLp_mp.integral_comp (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-∑ i : Fin n, hH.eigenvalues i * (z i) ^ 2))]
  have hprod_fn : (fun x : Fin n → ℝ ↦
      Real.exp (-∑ i : Fin n, hH.eigenvalues i * ((MeasurableEquiv.toLp 2 (Fin n → ℝ) x) i) ^ 2)) =
      fun x : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-hH.eigenvalues i * (x i) ^ 2) := by
    ext x
    have hsum : -∑ i : Fin n, hH.eigenvalues i * (x i) ^ 2 =
        ∑ i : Fin n, (-hH.eigenvalues i * (x i) ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (neg_mul _ _).symm
    change Real.exp (-∑ i : Fin n, hH.eigenvalues i * (x i) ^ 2) = _
    rw [hsum, Real.exp_sum]
  rw [hprod_fn, MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun (i : Fin n) (t : ℝ) ↦ Real.exp (-hH.eigenvalues i * t ^ 2))]
  have h1d : ∀ i : Fin n, (∫ t : ℝ, Real.exp (-hH.eigenvalues i * t ^ 2)) =
      Real.sqrt Real.pi / Real.sqrt (hH.eigenvalues i) := fun i ↦ by
    rw [integral_gaussian (hH.eigenvalues i), Real.sqrt_div Real.pi_pos.le]
  simp_rw [h1d, Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
  have hpi_pow : Real.sqrt Real.pi ^ n = Real.pi ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    ring
  have hdet_eq : B.det = (∏ i : Fin n, Real.sqrt (hH.eigenvalues i)) ^ 2 := by
    rw [hH.det_eq_prod_eigenvalues, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simpa using (Real.sq_sqrt (hB.eigenvalues_pos i).le).symm
  have hsqrt_det : Real.sqrt B.det = ∏ i : Fin n, Real.sqrt (hH.eigenvalues i) := by
    rw [hdet_eq, Real.sqrt_sq (Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _)]
  rw [hpi_pow, hsqrt_det]

end

end Papers.arxiv_2208_05405
