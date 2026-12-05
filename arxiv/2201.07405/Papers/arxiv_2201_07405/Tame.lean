module

public import Papers.arxiv_2201_07405.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Tame Estimates, Matrix Multiplication Calculus, and Multi-Factor Product Bounds

Tame product estimates (`Lemma \label{tame}`), associative matrix multiplication calculus
(commutator Leibniz rule, transpose, reality preservation, distribution over matrix series), and
multi-factor product bounds (`Lemma \label{tameprod}`) on Sobolev Toeplitz spaces `ℳ^s`.

## Main declarations

- **Tame constants**:
  `Papers.«arxiv-2201.07405».tameWeightSum`, `Papers.«arxiv-2201.07405».tameK0`,
  `Papers.«arxiv-2201.07405».tameK1`,
  `Papers.«arxiv-2201.07405».tameC0`, `Papers.«arxiv-2201.07405».continuousOn_tameK1`,
  `Papers.«arxiv-2201.07405».exists_tameK1_le_on_Icc`.
- **Tame estimate and matrix multiplication calculus**:
  `Papers.«arxiv-2201.07405».summable_norm_diagElem_of_memSobolev`,
  `Papers.«arxiv-2201.07405».summable_mulMatrix_entry`,
  `Papers.«arxiv-2201.07405».summable_diagElem_mul_shift`,
  `Papers.«arxiv-2201.07405».memToeplitz_mulMatrix`, `Papers.«arxiv-2201.07405».diagElem_mulMatrix`,
  `Papers.«arxiv-2201.07405».memSobolev_mulMatrix`,
  `Papers.«arxiv-2201.07405».sobolevNorm_mulMatrix_le`,
  `Papers.«arxiv-2201.07405».sobolevNorm_mulMatrix_base_le`, `mulMatrix_assoc`,
  `Papers.«arxiv-2201.07405».commMatrix_diagMatrix_mulMatrix`,
  `Papers.«arxiv-2201.07405».transposeMatrix_mulMatrix`,
  `Papers.«arxiv-2201.07405».IsRealMatrix.mulMatrix`,
  `mulMatrix_matrixSeries_left`, `mulMatrix_matrixSeries_right`.
- **Multi-factor tame product estimates**:
  `Papers.«arxiv-2201.07405».listProdMatrix`, `powMatrix`,
  `Papers.«arxiv-2201.07405».memSobolev_listProdMatrix`,
  `Papers.«arxiv-2201.07405».sobolevNorm_listProdMatrix_base`,
  `Papers.«arxiv-2201.07405».sobolevNorm_listProdMatrix_le`,
  `Papers.«arxiv-2201.07405».memSobolev_powMatrix`,
  `Papers.«arxiv-2201.07405».sobolevNorm_powMatrix_base`,
  `Papers.«arxiv-2201.07405».sobolevNorm_powMatrix_le`,
  `Papers.«arxiv-2201.07405».sobolevNorm_mulMatrix_three_le`.

## Source correspondence

- `main.tex`:
  - Section 3.2, Lemma `\label{tame}`, Eqs. `\eqref{tame1}`, `\eqref{k0}`, `\eqref{k1}`, and
    Appendix A (`\eqref{Zkfor}`): `tameWeightSum`, `tameK0`, `tameK1`, `diagElem_mulMatrix`,
    `memSobolev_mulMatrix`, `sobolevNorm_mulMatrix_le`.
  - Section 4.1, Lemma `\label{tameprod}`, Eqs. `\eqref{C0}`, `\eqref{Xin0}`, `\eqref{Xins}`,
    `\eqref{Xn0}`, `\eqref{Xns}`: `tameC0`, `listProdMatrix`, `powMatrix`,
    `sobolevNorm_listProdMatrix_base`, `sobolevNorm_listProdMatrix_le`,
    `sobolevNorm_powMatrix_base`, `sobolevNorm_powMatrix_le`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_07405

/-! ### 1. Tame constants `tameWeightSum`, `tameK0`, `tameK1`, and `tameC0` -/

section TameConstants

/-- The lattice weight sum `∑' k : Fin d → ℤ, ⟨k⟩ ^ (-(2 * α₀))` appearing in `K₀` and `K₁(s)`. -/
noncomputable def tameWeightSum (d : ℕ) (α₀ : ℝ) : ℝ :=
  ∑' k : Fin d → ℤ, japaneseBracket k ^ (-(2 * α₀))

theorem tameWeightSum_def (d : ℕ) (α₀ : ℝ) :
    tameWeightSum d α₀ = ∑' k : Fin d → ℤ, japaneseBracket k ^ (-(2 * α₀)) := rfl

/-- For `d / 2 < α₀`, the lattice weight sum is at least `1` (from the `k = 0` term). -/
theorem one_le_tameWeightSum {d : ℕ} {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀) :
    (1 : ℝ) ≤ tameWeightSum d α₀ := by
  rw [tameWeightSum_def, show (1 : ℝ) = japaneseBracket (0 : Fin d → ℤ) ^ (-(2 * α₀)) by simp]
  exact Summable.le_tsum (summable_japaneseBracket_rpow_neg_two_mul hα₀) 0 fun k _ ↦
    Real.rpow_nonneg (japaneseBracket_nonneg k) _

/-- For `d / 2 < α₀`, the lattice weight sum is strictly positive. -/
theorem tameWeightSum_pos {d : ℕ} {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀) :
    0 < tameWeightSum d α₀ := lt_of_lt_of_le zero_lt_one (one_le_tameWeightSum hα₀)

/-- The leading tame constant `K₀(d, α₀) = √(20 * ∑' k, ⟨k⟩ ^ (-(2 * α₀)))`. -/
noncomputable def tameK0 (d : ℕ) (α₀ : ℝ) : ℝ := Real.sqrt (20 * tameWeightSum d α₀)

theorem tameK0_def (d : ℕ) (α₀ : ℝ) : tameK0 d α₀ = Real.sqrt (20 * tameWeightSum d α₀) := rfl

/-- For `d / 2 < α₀`, `1 < tameK0 d α₀`. -/
theorem one_lt_tameK0 {d : ℕ} {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀) : 1 < tameK0 d α₀ := by
  rw [tameK0_def, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one (by linarith [one_le_tameWeightSum hα₀])

/-- For `d / 2 < α₀`, `0 < tameK0 d α₀`. -/
theorem tameK0_pos {d : ℕ} {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀) : 0 < tameK0 d α₀ :=
  lt_trans zero_lt_one (one_lt_tameK0 hα₀)

/-- The high-regularity tame constant
`K₁(d, α₀, s) = (1 - 10 ^ (-(1 / (2 * s)))) ^ (-s) * √(2 * ∑' k, ⟨k⟩ ^ (-(2 * α₀)))`. -/
noncomputable def tameK1 (d : ℕ) (α₀ s : ℝ) : ℝ :=
  (1 - (10 : ℝ) ^ (-(1 / (2 * s)))) ^ (-s) * Real.sqrt (2 * tameWeightSum d α₀)

theorem tameK1_def (d : ℕ) (α₀ s : ℝ) :
    tameK1 d α₀ s =
      (1 - (10 : ℝ) ^ (-(1 / (2 * s)))) ^ (-s) * Real.sqrt (2 * tameWeightSum d α₀) := rfl

private lemma one_sub_ten_rpow_pos {s : ℝ} (hs : 0 < s) :
    0 < 1 - (10 : ℝ) ^ (-(1 / (2 * s))) := by
  have hpos : 0 < 1 / (2 * s) := by positivity
  have hlt : (10 : ℝ) ^ (-(1 / (2 * s))) < (10 : ℝ) ^ (0 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  rw [Real.rpow_zero] at hlt; linarith

private lemma one_lt_one_sub_ten_rpow_neg {s : ℝ} (hs : 0 < s) :
    1 < (1 - (10 : ℝ) ^ (-(1 / (2 * s)))) ^ (-s) := by
  have hpos := one_sub_ten_rpow_pos hs
  have hlt1 : 1 - (10 : ℝ) ^ (-(1 / (2 * s))) < 1 := by
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 10) (-(1 / (2 * s)))]
  have hpow : (1 - (10 : ℝ) ^ (-(1 / (2 * s)))) ^ s < 1 := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow hpos.le hlt1 hs
  rw [Real.rpow_neg hpos.le]
  exact one_lt_inv_iff₀.mpr ⟨Real.rpow_pos_of_pos hpos s, hpow⟩

/-- For `d / 2 < α₀` and `0 < s`, `1 < tameK1 d α₀ s`. -/
theorem one_lt_tameK1 {d : ℕ} {α₀ s : ℝ} (hα₀ : (d : ℝ) / 2 < α₀) (hs : 0 < s) :
    1 < tameK1 d α₀ s := by
  rw [tameK1_def]
  have h1 := one_lt_one_sub_ten_rpow_neg hs
  have h2 : 1 < Real.sqrt (2 * tameWeightSum d α₀) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith [one_le_tameWeightSum hα₀])
  nlinarith

/-- For `d / 2 < α₀` and `0 < s`, `0 < tameK1 d α₀ s`. -/
theorem tameK1_pos {d : ℕ} {α₀ s : ℝ} (hα₀ : (d : ℝ) / 2 < α₀) (hs : 0 < s) :
    0 < tameK1 d α₀ s := lt_trans zero_lt_one (one_lt_tameK1 hα₀ hs)

/-- `s ↦ tameK1 d α₀ s` is continuous on `(0, ∞)`. -/
theorem continuousOn_tameK1 (d : ℕ) (α₀ : ℝ) :
    ContinuousOn (fun s : ℝ ↦ tameK1 d α₀ s) (Set.Ioi 0) := by
  unfold tameK1
  refine ContinuousOn.mul ?_ continuousOn_const
  have hexp : ContinuousOn (fun s : ℝ ↦ -(1 / (2 * s))) (Set.Ioi 0) :=
    (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      fun s hs ↦ mul_ne_zero two_ne_zero (Set.mem_Ioi.mp hs).ne').neg
  have hbase : ContinuousOn (fun s : ℝ ↦ 1 - (10 : ℝ) ^ (-(1 / (2 * s)))) (Set.Ioi 0) :=
    continuousOn_const.sub (continuousOn_const.rpow hexp fun _ _ ↦ Or.inl (by norm_num))
  exact hbase.rpow continuousOn_id.neg fun s hs ↦
    Or.inl (one_sub_ten_rpow_pos (Set.mem_Ioi.mp hs)).ne'

/-- On any compact positive interval `[a, b]`, `tameK1 d α₀` admits a uniform positive upper
bound. -/
theorem exists_tameK1_le_on_Icc {d : ℕ} {α₀ a b : ℝ} (hα₀ : (d : ℝ) / 2 < α₀) (ha : 0 < a)
    (hab : a ≤ b) : ∃ M > 0, ∀ s ∈ Set.Icc a b, tameK1 d α₀ s ≤ M := by
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun _ hs ↦ lt_of_lt_of_le ha hs.1
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, Set.left_mem_Icc.mpr hab⟩
    ((continuousOn_tameK1 d α₀).mono hsub)
  exact ⟨tameK1 d α₀ s₀, tameK1_pos hα₀ (hsub hs₀), fun _ hs ↦ hmax hs⟩

/-- The combined base tame constant `C₀(d, α₀) = K₀(d, α₀) + K₁(d, α₀, α₀)`. -/
noncomputable def tameC0 (d : ℕ) (α₀ : ℝ) : ℝ := tameK0 d α₀ + tameK1 d α₀ α₀

theorem tameC0_def (d : ℕ) (α₀ : ℝ) : tameC0 d α₀ = tameK0 d α₀ + tameK1 d α₀ α₀ := rfl

private lemma alpha0_pos {d : ℕ} {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀) : 0 < α₀ :=
  lt_of_le_of_lt (by positivity) hα₀

/-- For `d / 2 < α₀`, `tameK0 d α₀ < tameC0 d α₀`. -/
theorem tameK0_lt_tameC0 {d : ℕ} {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀) :
    tameK0 d α₀ < tameC0 d α₀ := by rw [tameC0_def]; linarith [tameK1_pos hα₀ (alpha0_pos hα₀)]

/-- For `d / 2 < α₀`, `tameK1 d α₀ α₀ < tameC0 d α₀`. -/
theorem tameK1_lt_tameC0 {d : ℕ} {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀) :
    tameK1 d α₀ α₀ < tameC0 d α₀ := by rw [tameC0_def]; linarith [tameK0_pos hα₀]

/-- For `d / 2 < α₀`, `1 < tameC0 d α₀`. -/
theorem one_lt_tameC0 {d : ℕ} {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀) : 1 < tameC0 d α₀ :=
  lt_trans (one_lt_tameK0 hα₀) (tameK0_lt_tameC0 hα₀)

/-- For `d / 2 < α₀`, `0 < tameC0 d α₀`. -/
theorem tameC0_pos {d : ℕ} {α₀ : ℝ} (hα₀ : (d : ℝ) / 2 < α₀) : 0 < tameC0 d α₀ :=
  lt_trans zero_lt_one (one_lt_tameC0 hα₀)

end TameConstants

/-! ### 2. Tame estimate and matrix multiplication calculus -/

section TameEstimate

variable {d : ℕ} {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormOneClass B] [TransInvSeqBanachAlgebra d B]

private lemma rpow_sq_eq (x r : ℝ) (hx : 0 ≤ x) : (x ^ r) ^ 2 = x ^ (2 * r) := by
  rw [← Real.rpow_natCast (x ^ r) 2, ← Real.rpow_mul hx]; ring_nf

private lemma rpow_neg_sq_eq (x r : ℝ) (hx : 0 ≤ x) : (x ^ (-r)) ^ 2 = x ^ (-(2 * r)) := by
  rw [← Real.rpow_natCast (x ^ (-r)) 2, ← Real.rpow_mul hx]; ring_nf

private lemma bracket_rpow_neg_le_one (k : Fin d → ℤ) {r : ℝ} (hr : 0 ≤ r) :
    japaneseBracket k ^ (-r) ≤ 1 := by
  simpa only [Real.one_rpow] using
    Real.rpow_le_rpow_of_nonpos zero_lt_one (one_le_japaneseBracket k) (by linarith)

private lemma norm_diagElem_le_sobolevNorm_simple {r : ℝ} {X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hX : MemSobolev B r X) (k : Fin d → ℤ) : ‖diagElem B X k‖ ≤ sobolevNorm B r X :=
  (norm_diagElem_le_sobolevNorm hX k).trans (by
    nlinarith [bracket_rpow_neg_le_one k hX.nonneg, sobolevNorm_nonneg (B := B) r X])

private lemma norm_entry_le_sobolevNorm_simple {r : ℝ} {X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hX : MemSobolev B r X) (i j : Fin d → ℤ) : ‖X i j‖ ≤ sobolevNorm B r X :=
  (norm_entry_le_sobolevNorm hX i j).trans (by
    nlinarith [bracket_rpow_neg_le_one (i - j) hX.nonneg, sobolevNorm_nonneg (B := B) r X])

private lemma cauchy_schwarz_tsum {ι : Type*} {u v : ι → ℝ} (hu0 : ∀ k, 0 ≤ u k)
    (hv0 : ∀ k, 0 ≤ v k) (hu : Summable fun k ↦ u k ^ 2) (hv : Summable fun k ↦ v k ^ 2) :
    Summable (fun k ↦ u k * v k) ∧
      (∑' k, u k * v k) ^ 2 ≤ (∑' k, u k ^ 2) * (∑' k, v k ^ 2) := by
  have huv : Summable fun k ↦ u k * v k :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hu0 k) (hv0 k))
      (fun k ↦ by nlinarith [sq_nonneg (u k - v k)]) ((hu.add hv).mul_right (1 / 2))
  refine ⟨huv, ?_⟩
  let U := Real.sqrt (∑' k, u k ^ 2); let V := Real.sqrt (∑' k, v k ^ 2)
  have hU_sq : U ^ 2 = ∑' k, u k ^ 2 := Real.sq_sqrt (tsum_nonneg fun k ↦ sq_nonneg (u k))
  have hV_sq : V ^ 2 = ∑' k, v k ^ 2 := Real.sq_sqrt (tsum_nonneg fun k ↦ sq_nonneg (v k))
  have hzero_of : ∀ (w : ι → ℝ), Summable (fun k ↦ w k ^ 2) → Real.sqrt (∑' k, w k ^ 2) = 0 →
      ∀ k, w k = 0 := fun w hw h0 k ↦ by
    have hs0 : (∑' m, w m ^ 2) = 0 := by
      rw [← Real.sq_sqrt (tsum_nonneg fun m ↦ sq_nonneg (w m)), h0, sq, zero_mul]
    exact sq_eq_zero_iff.mp (le_antisymm
      ((Summable.le_tsum hw k fun m _ ↦ sq_nonneg (w m)).trans hs0.le) (sq_nonneg _))
  have hle_UV : (∑' k, u k * v k) ≤ U * V := by
    by_cases hU : U = 0
    · simp [hzero_of u hu hU, hU]
    · by_cases hV : V = 0
      · simp [hzero_of v hv hV, hV]
      · have hU_pos : 0 < U := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hU)
        have hV_pos : 0 < V := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hV)
        have hle := Summable.tsum_le_tsum
          (fun k ↦ show 2 * (U⁻¹ * V⁻¹) * (u k * v k) ≤ U⁻¹ ^ 2 * u k ^ 2 + V⁻¹ ^ 2 * v k ^ 2 by
            nlinarith [sq_nonneg (U⁻¹ * u k - V⁻¹ * v k)])
          (huv.mul_left _) ((hu.mul_left _).add (hv.mul_left _))
        rw [tsum_mul_left, (hu.mul_left _).tsum_add (hv.mul_left _), tsum_mul_left, tsum_mul_left,
          ← hU_sq, ← hV_sq, inv_pow, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hU),
          inv_mul_cancel₀ (pow_ne_zero 2 hV)] at hle
        have hmul := mul_le_mul_of_nonneg_left hle (mul_pos hU_pos hV_pos).le
        have hlhs : U * V * (2 * (U⁻¹ * V⁻¹) * ∑' k, u k * v k) = 2 * ∑' k, u k * v k := by
          field_simp
        linarith
  have hsq := pow_le_pow_left₀ (tsum_nonneg fun k ↦ mul_nonneg (hu0 k) (hv0 k)) hle_UV 2
  rwa [mul_pow, hU_sq, hV_sq] at hsq

/-- For `d / 2 < α₀`, every `X ∈ ℳ^{α₀}` has absolutely summable diagonal norms `∑_k ‖X_k‖_B < ∞`.
-/
theorem summable_norm_diagElem_of_memSobolev {α₀ : ℝ} {X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hX : MemSobolev B α₀ X) :
    Summable fun k : Fin d → ℤ ↦ ‖diagElem B X k‖ := by
  have hu : Summable fun k : Fin d → ℤ ↦ (‖diagElem B X k‖ * japaneseBracket k ^ α₀) ^ 2 :=
    hX.summable.congr fun k ↦ by rw [mul_pow, rpow_sq_eq _ _ (japaneseBracket_nonneg k)]
  have hv : Summable fun k : Fin d → ℤ ↦ (japaneseBracket k ^ (-α₀)) ^ 2 :=
    (summable_japaneseBracket_rpow_neg_two_mul hα₀).congr fun k ↦
      (rpow_neg_sq_eq _ _ (japaneseBracket_nonneg k)).symm
  refine (cauchy_schwarz_tsum
    (fun k ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (japaneseBracket_nonneg k) _))
    (fun k ↦ Real.rpow_nonneg (japaneseBracket_nonneg k) _) hu hv).1.congr fun k ↦ ?_
  rw [mul_assoc, ← Real.rpow_add (japaneseBracket_pos k), add_neg_cancel, Real.rpow_zero, mul_one]

/-- Every matrix product entry `m ↦ X i m * Y m j` is summable for `X, Y ∈ ℳ^{α₀}` (`α₀ > d / 2`).
-/
theorem summable_mulMatrix_entry {α₀ : ℝ} {X Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hX : MemSobolev B α₀ X) (hY : MemSobolev B α₀ Y)
    (i j : Fin d → ℤ) : Summable fun m : Fin d → ℤ ↦ X i m * Y m j := by
  have hsumX : Summable fun m : Fin d → ℤ ↦ ‖diagElem B X (i - m)‖ :=
    (Equiv.subLeft i).summable_iff.mpr (summable_norm_diagElem_of_memSobolev hα₀ hX)
  refine Summable.of_norm_bounded (hsumX.mul_right (sobolevNorm B α₀ Y)) fun m ↦ ?_
  rw [norm_mul, entry_eq_diagSeq X i m, ← toSeq_diagElem_apply hX.memToeplitz]
  exact mul_le_mul (norm_toSeq_le _ _) (norm_entry_le_sobolevNorm_simple hY m j)
    (norm_nonneg _) (norm_nonneg _)

/-- The Banach-algebra convolution series `j ↦ X_j * σ_j(Y_{k - j})` is summable in `B` for
`X, Y ∈ ℳ^{α₀}` (`α₀ > d / 2`). -/
theorem summable_diagElem_mul_shift {α₀ : ℝ} {X Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hX : MemSobolev B α₀ X) (hY : MemSobolev B α₀ Y)
    (k : Fin d → ℤ) :
    Summable fun j : Fin d → ℤ ↦
      diagElem B X j * TransInvSeqBanachAlgebra.shift j (diagElem B Y (k - j)) := by
  refine Summable.of_norm_bounded
    ((summable_norm_diagElem_of_memSobolev hα₀ hX).mul_right (sobolevNorm B α₀ Y)) fun j ↦ ?_
  refine (norm_mul_le _ _).trans ?_
  rw [norm_shift_eq]
  exact mul_le_mul_of_nonneg_left (norm_diagElem_le_sobolevNorm_simple hY (k - j)) (norm_nonneg _)

private noncomputable def evalToSeqCLM' (i : Fin d → ℤ) : B →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun b ↦ TransInvSeqBanachAlgebra.toSeq b i
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
    1 fun b ↦ by
      change ‖TransInvSeqBanachAlgebra.toSeq b i‖ ≤ 1 * ‖b‖
      simpa only [one_mul] using norm_toSeq_le b i

private lemma toSeq_tsum_diagElem_mul_shift {α₀ : ℝ} {X Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hX : MemSobolev B α₀ X) (hY : MemSobolev B α₀ Y)
    (k i : Fin d → ℤ) :
    TransInvSeqBanachAlgebra.toSeq
      (∑' j : Fin d → ℤ,
        diagElem B X j * TransInvSeqBanachAlgebra.shift j (diagElem B Y (k - j))) i =
      diagSeq (mulMatrix X Y) k i := by
  have hhas := (summable_diagElem_mul_shift hα₀ hX hY k).hasSum.map
    (evalToSeqCLM' (B := B) i) (evalToSeqCLM' i).continuous
  have htsum : TransInvSeqBanachAlgebra.toSeq
      (∑' j : Fin d → ℤ,
        diagElem B X j * TransInvSeqBanachAlgebra.shift j (diagElem B Y (k - j))) i =
      ∑' j : Fin d → ℤ, X i (i - j) * Y (i - j) (i - k) := by
    change evalToSeqCLM' (B := B) i
      (∑' j : Fin d → ℤ,
        diagElem B X j * TransInvSeqBanachAlgebra.shift j (diagElem B Y (k - j))) = _
    rw [← hhas.tsum_eq]
    refine tsum_congr fun j ↦ ?_
    change TransInvSeqBanachAlgebra.toSeq
      (diagElem B X j * TransInvSeqBanachAlgebra.shift j (diagElem B Y (k - j))) i = _
    rw [map_mul, Pi.mul_apply, toSeq_diagElem_apply hX.memToeplitz, toSeq_shift_apply,
      toSeq_diagElem_apply hY.memToeplitz, diagSeq_apply, diagSeq_apply,
      show i - j - (k - j) = i - k by abel]
  rw [htsum, diagSeq_apply, mulMatrix_apply]
  exact (Equiv.subLeft i).tsum_eq fun m ↦ X i m * Y m (i - k)

/-- The matrix product of two elements of `ℳ^{α₀}` (`α₀ > d / 2`) belongs to `ℳ`. -/
theorem memToeplitz_mulMatrix {α₀ : ℝ} {X Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hX : MemSobolev B α₀ X) (hY : MemSobolev B α₀ Y) :
    MemToeplitz B (mulMatrix X Y) :=
  fun k ↦ ⟨∑' j : Fin d → ℤ,
    diagElem B X j * TransInvSeqBanachAlgebra.shift j (diagElem B Y (k - j)),
    toSeq_tsum_diagElem_mul_shift hα₀ hX hY k⟩

/-- Diagonal convolution formula `(XY)_k = ∑' j, X_j * σ_j(Y_{k - j})` in `B`. -/
theorem diagElem_mulMatrix {α₀ : ℝ} {X Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hX : MemSobolev B α₀ X) (hY : MemSobolev B α₀ Y)
    (k : Fin d → ℤ) :
    diagElem B (mulMatrix X Y) k =
      ∑' j : Fin d → ℤ,
        diagElem B X j * TransInvSeqBanachAlgebra.shift j (diagElem B Y (k - j)) :=
  diagElem_eq_of_toSeq (toSeq_tsum_diagElem_mul_shift hα₀ hX hY k)

private lemma summable_norm_mul_norm_sub {α₀ : ℝ} {X Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hX : MemSobolev B α₀ X) (hY : MemSobolev B α₀ Y)
    (k : Fin d → ℤ) :
    Summable fun j : Fin d → ℤ ↦ ‖diagElem B X j‖ * ‖diagElem B Y (k - j)‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun j ↦ mul_le_mul_of_nonneg_left (norm_diagElem_le_sobolevNorm_simple hY (k - j))
      (norm_nonneg _))
    ((summable_norm_diagElem_of_memSobolev hα₀ hX).mul_right _)

private lemma norm_diagElem_mulMatrix_le {α₀ : ℝ} {X Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hX : MemSobolev B α₀ X) (hY : MemSobolev B α₀ Y)
    (k : Fin d → ℤ) :
    ‖diagElem B (mulMatrix X Y) k‖ ≤
      ∑' j : Fin d → ℤ, ‖diagElem B X j‖ * ‖diagElem B Y (k - j)‖ := by
  rw [diagElem_mulMatrix hα₀ hX hY k]
  have hpt : ∀ j : Fin d → ℤ,
      ‖diagElem B X j * TransInvSeqBanachAlgebra.shift j (diagElem B Y (k - j))‖ ≤
        ‖diagElem B X j‖ * ‖diagElem B Y (k - j)‖ := fun j ↦ by
    simpa only [norm_shift_eq] using
      norm_mul_le (diagElem B X j) (TransInvSeqBanachAlgebra.shift j (diagElem B Y (k - j)))
  have hsn : Summable fun j : Fin d → ℤ ↦
      ‖diagElem B X j * TransInvSeqBanachAlgebra.shift j (diagElem B Y (k - j))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (summable_norm_mul_norm_sub hα₀ hX hY k)
  exact (norm_tsum_le_tsum_norm hsn).trans
    (Summable.tsum_le_tsum hpt hsn (summable_norm_mul_norm_sub hα₀ hX hY k))

private lemma tame_case2_bracket_le {s : ℝ} (hs : 0 < s) {k j : Fin d → ℤ}
    (hnot : ¬ japaneseBracket k ^ (2 * s) * japaneseBracket (k - j) ^ (-(2 * s)) ≤ 10) :
    japaneseBracket k ^ (2 * s) * japaneseBracket j ^ (-(2 * s)) ≤
      (1 - (10 : ℝ) ^ (-(1 / (2 * s)))) ^ (-(2 * s)) := by
  push Not at hnot
  have h10 : 10 * japaneseBracket (k - j) ^ (2 * s) < japaneseBracket k ^ (2 * s) := by
    have hmul := mul_lt_mul_of_pos_right hnot
      (Real.rpow_pos_of_pos (japaneseBracket_pos (k - j)) (2 * s))
    rw [mul_assoc, ← Real.rpow_add (japaneseBracket_pos (k - j)), neg_add_cancel,
      Real.rpow_zero, mul_one] at hmul
    linarith
  have hk_ne : k ≠ 0 := by
    intro hk0; subst hk0
    have hge1 : (1 : ℝ) ≤ japaneseBracket (-j) ^ (2 * s) :=
      Real.one_le_rpow (one_le_japaneseBracket (-j)) (by linarith)
    simp only [japaneseBracket_zero, Real.one_rpow, zero_sub] at h10; linarith
  have hlin : (10 : ℝ) ^ (1 / (2 * s)) * japaneseBracket (k - j) < japaneseBracket k := by
    by_contra! hge
    have hpow := Real.rpow_le_rpow (japaneseBracket_nonneg k) hge (by linarith : 0 ≤ 2 * s)
    rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (japaneseBracket_nonneg _),
      ← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith), Real.rpow_one] at hpow
    linarith
  have hdiff : japaneseBracket k - japaneseBracket j ≤ japaneseBracket (k - j) := by
    rw [japaneseBracket_eq_norm_of_ne_zero hk_ne]
    have htri : ‖k‖ - ‖j‖ ≤ ‖k - j‖ := by
      have h1 := norm_add_le (k - j) j; rw [sub_add_cancel] at h1; linarith
    linarith [norm_le_japaneseBracket j, norm_le_japaneseBracket (k - j)]
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ (1 / (2 * s)) := Real.rpow_pos_of_pos (by norm_num) _
  have hlin' : japaneseBracket (k - j) ≤ (10 : ℝ) ^ (-(1 / (2 * s))) * japaneseBracket k := by
    have hmul := mul_le_mul_of_nonneg_left hlin.le (inv_nonneg.mpr h10pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ h10pos.ne', one_mul,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10)] at hmul
  have hkey : (1 - (10 : ℝ) ^ (-(1 / (2 * s)))) * japaneseBracket k ≤ japaneseBracket j := by
    linarith [hdiff.trans hlin']
  have hcpos := one_sub_ten_rpow_pos hs
  have hpow := Real.rpow_le_rpow (mul_nonneg hcpos.le (japaneseBracket_nonneg k)) hkey
    (by linarith : 0 ≤ 2 * s)
  rw [Real.mul_rpow hcpos.le (japaneseBracket_nonneg k)] at hpow
  have hstep := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (japaneseBracket_nonneg j) (-(2 * s))))
    (Real.rpow_nonneg hcpos.le (-(2 * s)))
  have hlhs : (1 - (10 : ℝ) ^ (-(1 / (2 * s)))) ^ (-(2 * s)) *
      ((1 - (10 : ℝ) ^ (-(1 / (2 * s)))) ^ (2 * s) * japaneseBracket k ^ (2 * s) *
        japaneseBracket j ^ (-(2 * s))) =
      japaneseBracket k ^ (2 * s) * japaneseBracket j ^ (-(2 * s)) := by
    rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hcpos, neg_add_cancel, Real.rpow_zero, one_mul]
  have hrhs : (1 - (10 : ℝ) ^ (-(1 / (2 * s)))) ^ (-(2 * s)) *
      (japaneseBracket j ^ (2 * s) * japaneseBracket j ^ (-(2 * s))) =
      (1 - (10 : ℝ) ^ (-(1 / (2 * s)))) ^ (-(2 * s)) := by
    rw [← Real.rpow_add (japaneseBracket_pos j), add_neg_cancel, Real.rpow_zero, mul_one]
  linarith

private lemma tame_case1_finset_sum {α₀ s : ℝ} {X Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hα₀s : α₀ ≤ s) (hX : MemSobolev B s X) (hY : MemSobolev B s Y)
    (K : Finset (Fin d → ℤ)) :
    ∑ k ∈ K,
      (∑' j : Fin d → ℤ,
        if japaneseBracket k ^ (2 * s) * japaneseBracket (k - j) ^ (-(2 * s)) ≤ 10
        then ‖diagElem B X j‖ * ‖diagElem B Y (k - j)‖ else 0) ^ 2 *
        japaneseBracket k ^ (2 * s) ≤
      10 * tameWeightSum d α₀ * sobolevNorm B α₀ X ^ 2 * sobolevNorm B s Y ^ 2 := by
  classical
  have hXα := hX.mono (alpha0_pos hα₀).le hα₀s
  let a : (Fin d → ℤ) → ℝ := fun j ↦ ‖diagElem B X j‖
  let b : (Fin d → ℤ) → ℝ := fun j ↦ ‖diagElem B Y j‖
  let P : (Fin d → ℤ) → (Fin d → ℤ) → Prop :=
    fun k j ↦ japaneseBracket k ^ (2 * s) * japaneseBracket (k - j) ^ (-(2 * s)) ≤ 10
  have hsum_rhs : ∀ k, Summable fun j ↦
      b (k - j) ^ 2 * japaneseBracket (k - j) ^ (2 * s) * japaneseBracket j ^ (-(2 * α₀)) :=
    fun k ↦ Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (japaneseBracket_nonneg _) _))
        (Real.rpow_nonneg (japaneseBracket_nonneg _) _))
      (fun j ↦ by
        have hle1 := bracket_rpow_neg_le_one j (by linarith [alpha0_pos hα₀] : 0 ≤ 2 * α₀)
        have hnn := mul_nonneg (sq_nonneg (b (k - j)))
          (Real.rpow_nonneg (japaneseBracket_nonneg (k - j)) (2 * s))
        exact (mul_le_mul_of_nonneg_left hle1 hnn).trans_eq (mul_one _))
      (((Equiv.subLeft k).summable_iff.mpr hY.summable).congr fun _ ↦ rfl)
  have hper_k : ∀ k : Fin d → ℤ,
      (∑' j : Fin d → ℤ, if P k j then a j * b (k - j) else 0) ^ 2 * japaneseBracket k ^ (2 * s) ≤
      10 * sobolevNorm B α₀ X ^ 2 *
        ∑' j : Fin d → ℤ,
          b (k - j) ^ 2 * japaneseBracket (k - j) ^ (2 * s) * japaneseBracket j ^ (-(2 * α₀)) := by
    intro k
    let u : (Fin d → ℤ) → ℝ := fun j ↦ a j * japaneseBracket j ^ α₀
    let v : (Fin d → ℤ) → ℝ := fun j ↦ (if P k j then b (k - j) else 0) * japaneseBracket j ^ (-α₀)
    have hu_sum : Summable fun j ↦ u j ^ 2 := hXα.summable.congr fun j ↦ by
      simp only [u, a, mul_pow, rpow_sq_eq _ _ (japaneseBracket_nonneg j)]
    have hv_sum : Summable fun j ↦ v j ^ 2 :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ by
        have hsq : (if P k j then b (k - j) else 0) ^ 2 ≤ sobolevNorm B s Y ^ 2 := by
          split_ifs
          · exact pow_le_pow_left₀ (norm_nonneg _)
              (norm_diagElem_le_sobolevNorm_simple hY (k - j)) 2
          · simp [sq_nonneg]
        rw [show v j ^ 2 = (if P k j then b (k - j) else 0) ^ 2 * japaneseBracket j ^ (-(2 * α₀))
          by simp only [v, mul_pow, rpow_neg_sq_eq _ _ (japaneseBracket_nonneg j)]]
        exact mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg (japaneseBracket_nonneg j) _))
        ((summable_japaneseBracket_rpow_neg_two_mul hα₀).mul_left (sobolevNorm B s Y ^ 2))
    have hcs := (cauchy_schwarz_tsum
      (fun j ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (japaneseBracket_nonneg j) _))
      (fun j ↦ mul_nonneg (by split_ifs <;> positivity)
        (Real.rpow_nonneg (japaneseBracket_nonneg j) _)) hu_sum hv_sum).2
    have hprod_eq : (∑' j, u j * v j) = ∑' j, if P k j then a j * b (k - j) else 0 :=
      tsum_congr fun j ↦ by
        simp only [u, v]; split_ifs
        · calc
            a j * japaneseBracket j ^ α₀ * (b (k - j) * japaneseBracket j ^ (-α₀))
                = a j * b (k - j) * (japaneseBracket j ^ α₀ * japaneseBracket j ^ (-α₀)) := by ring
            _ = a j * b (k - j) := by
              rw [← Real.rpow_add (japaneseBracket_pos j), add_neg_cancel, Real.rpow_zero, mul_one]
        · simp
    have hu_eq : (∑' j, u j ^ 2) = sobolevNorm B α₀ X ^ 2 := by
      rw [sobolevNorm_sq]
      exact tsum_congr fun j ↦ by
        simp only [u, a, mul_pow, rpow_sq_eq _ _ (japaneseBracket_nonneg j)]
    rw [hprod_eq, hu_eq] at hcs
    have hv_le : (∑' j, v j ^ 2) * japaneseBracket k ^ (2 * s) ≤
        10 * ∑' j,
          b (k - j) ^ 2 * japaneseBracket (k - j) ^ (2 * s) * japaneseBracket j ^ (-(2 * α₀)) := by
      rw [← tsum_mul_right, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun j ↦ ?_) (hv_sum.mul_right _) ((hsum_rhs k).mul_left _)
      simp only [v]; split_ifs with hcond
      · have hcancel : japaneseBracket (k - j) ^ (2 * s) *
            japaneseBracket (k - j) ^ (-(2 * s)) = 1 := by
          rw [← Real.rpow_add (japaneseBracket_pos _), add_neg_cancel, Real.rpow_zero]
        have hrew : (b (k - j) * japaneseBracket j ^ (-α₀)) ^ 2 * japaneseBracket k ^ (2 * s) =
            (b (k - j) ^ 2 * japaneseBracket (k - j) ^ (2 * s) * japaneseBracket j ^ (-(2 * α₀))) *
            (japaneseBracket k ^ (2 * s) * japaneseBracket (k - j) ^ (-(2 * s))) := by
          rw [mul_pow, rpow_neg_sq_eq _ _ (japaneseBracket_nonneg j)]
          calc
            b (k - j) ^ 2 * japaneseBracket j ^ (-(2 * α₀)) * japaneseBracket k ^ (2 * s)
                = b (k - j) ^ 2 * (japaneseBracket (k - j) ^ (2 * s) *
                    japaneseBracket (k - j) ^ (-(2 * s))) *
                  japaneseBracket j ^ (-(2 * α₀)) * japaneseBracket k ^ (2 * s) := by
              rw [hcancel, mul_one]
            _ = _ := by ring
        rw [hrew]
        have hnn : 0 ≤ b (k - j) ^ 2 * japaneseBracket (k - j) ^ (2 * s) *
            japaneseBracket j ^ (-(2 * α₀)) :=
          mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (japaneseBracket_nonneg _) _))
            (Real.rpow_nonneg (japaneseBracket_nonneg _) _)
        nlinarith [mul_le_mul_of_nonneg_left hcond hnn]
      · simp only [zero_mul, zero_pow two_ne_zero]
        exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (sq_nonneg _)
          (Real.rpow_nonneg (japaneseBracket_nonneg _) _))
          (Real.rpow_nonneg (japaneseBracket_nonneg _) _))
    have hmul := mul_le_mul_of_nonneg_right hcs
      (Real.rpow_nonneg (japaneseBracket_nonneg k) (2 * s))
    calc
      (∑' j, if P k j then a j * b (k - j) else 0) ^ 2 * japaneseBracket k ^ (2 * s)
          ≤ sobolevNorm B α₀ X ^ 2 * ((∑' j, v j ^ 2) * japaneseBracket k ^ (2 * s)) := by linarith
      _ ≤ sobolevNorm B α₀ X ^ 2 * (10 * ∑' j,
            b (k - j) ^ 2 * japaneseBracket (k - j) ^ (2 * s) * japaneseBracket j ^ (-(2 * α₀))) :=
        mul_le_mul_of_nonneg_left hv_le (sq_nonneg _)
      _ = 10 * sobolevNorm B α₀ X ^ 2 * ∑' j,
            b (k - j) ^ 2 * japaneseBracket (k - j) ^ (2 * s) *
              japaneseBracket j ^ (-(2 * α₀)) := by ring
  have hswap : ∑ k ∈ K, ∑' j : Fin d → ℤ,
      b (k - j) ^ 2 * japaneseBracket (k - j) ^ (2 * s) * japaneseBracket j ^ (-(2 * α₀)) ≤
      tameWeightSum d α₀ * sobolevNorm B s Y ^ 2 := by
    rw [← Summable.tsum_finsetSum (fun k _ ↦ hsum_rhs k)]
    have hdom := (summable_japaneseBracket_rpow_neg_two_mul hα₀).mul_right (sobolevNorm B s Y ^ 2)
    have hle_j : ∀ j : Fin d → ℤ,
        (∑ k ∈ K, b (k - j) ^ 2 * japaneseBracket (k - j) ^ (2 * s) *
            japaneseBracket j ^ (-(2 * α₀))) ≤
          japaneseBracket j ^ (-(2 * α₀)) * sobolevNorm B s Y ^ 2 := fun j ↦ by
      rw [← Finset.sum_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (japaneseBracket_nonneg j) _)
      have htsum_eq : (∑' k : Fin d → ℤ, b (k - j) ^ 2 * japaneseBracket (k - j) ^ (2 * s)) =
          sobolevNorm B s Y ^ 2 := by
        rw [sobolevNorm_sq]
        exact (Equiv.subRight j).tsum_eq fun m ↦ b m ^ 2 * japaneseBracket m ^ (2 * s)
      rw [← htsum_eq]
      exact Summable.sum_le_tsum K
        (fun k _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (japaneseBracket_nonneg _) _))
        (((Equiv.subRight j).summable_iff.mpr hY.summable).congr fun _ ↦ rfl)
    refine (Summable.tsum_le_tsum hle_j
      (Summable.of_nonneg_of_le (fun j ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (japaneseBracket_nonneg _) _))
          (Real.rpow_nonneg (japaneseBracket_nonneg _) _)) hle_j hdom) hdom).trans ?_
    rw [tsum_mul_right, ← tameWeightSum_def]
  calc
    ∑ k ∈ K, (∑' j, if P k j then a j * b (k - j) else 0) ^ 2 * japaneseBracket k ^ (2 * s)
        ≤ ∑ k ∈ K, 10 * sobolevNorm B α₀ X ^ 2 * ∑' j,
            b (k - j) ^ 2 * japaneseBracket (k - j) ^ (2 * s) * japaneseBracket j ^ (-(2 * α₀)) :=
      Finset.sum_le_sum fun k _ ↦ hper_k k
    _ = 10 * sobolevNorm B α₀ X ^ 2 * ∑ k ∈ K, ∑' j,
          b (k - j) ^ 2 * japaneseBracket (k - j) ^ (2 * s) * japaneseBracket j ^ (-(2 * α₀)) := by
      rw [← Finset.mul_sum]
    _ ≤ 10 * sobolevNorm B α₀ X ^ 2 * (tameWeightSum d α₀ * sobolevNorm B s Y ^ 2) :=
      mul_le_mul_of_nonneg_left hswap (mul_nonneg (by norm_num) (sq_nonneg _))
    _ = 10 * tameWeightSum d α₀ * sobolevNorm B α₀ X ^ 2 * sobolevNorm B s Y ^ 2 := by ring

private lemma tame_case2_finset_sum {α₀ s : ℝ} {X Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hα₀s : α₀ ≤ s) (hX : MemSobolev B s X) (hY : MemSobolev B s Y)
    (K : Finset (Fin d → ℤ)) :
    ∑ k ∈ K,
      (∑' j : Fin d → ℤ,
        if ¬ japaneseBracket k ^ (2 * s) * japaneseBracket (k - j) ^ (-(2 * s)) ≤ 10
        then ‖diagElem B X j‖ * ‖diagElem B Y (k - j)‖ else 0) ^ 2 *
        japaneseBracket k ^ (2 * s) ≤
      (1 - (10 : ℝ) ^ (-(1 / (2 * s)))) ^ (-(2 * s)) * tameWeightSum d α₀ *
        sobolevNorm B s X ^ 2 * sobolevNorm B α₀ Y ^ 2 := by
  classical
  have hs : 0 < s := lt_of_lt_of_le (alpha0_pos hα₀) hα₀s
  have hYα := hY.mono (alpha0_pos hα₀).le hα₀s
  let a : (Fin d → ℤ) → ℝ := fun j ↦ ‖diagElem B X j‖
  let b : (Fin d → ℤ) → ℝ := fun j ↦ ‖diagElem B Y j‖
  let Q : (Fin d → ℤ) → (Fin d → ℤ) → Prop :=
    fun k j ↦ ¬ japaneseBracket k ^ (2 * s) * japaneseBracket (k - j) ^ (-(2 * s)) ≤ 10
  let C : ℝ := (1 - (10 : ℝ) ^ (-(1 / (2 * s)))) ^ (-(2 * s))
  have hC_nn : 0 ≤ C := Real.rpow_nonneg (one_sub_ten_rpow_pos hs).le _
  have hsum_rhs : ∀ k, Summable fun j ↦
      a j ^ 2 * japaneseBracket j ^ (2 * s) * japaneseBracket (k - j) ^ (-(2 * α₀)) :=
    fun k ↦ Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (japaneseBracket_nonneg _) _))
        (Real.rpow_nonneg (japaneseBracket_nonneg _) _))
      (fun j ↦ by
        have hle1 := bracket_rpow_neg_le_one (k - j) (by linarith [alpha0_pos hα₀] : 0 ≤ 2 * α₀)
        have hnn := mul_nonneg (sq_nonneg (a j))
          (Real.rpow_nonneg (japaneseBracket_nonneg j) (2 * s))
        exact (mul_le_mul_of_nonneg_left hle1 hnn).trans_eq (mul_one _))
      hX.summable
  have hper_k : ∀ k : Fin d → ℤ,
      (∑' j : Fin d → ℤ, if Q k j then a j * b (k - j) else 0) ^ 2 * japaneseBracket k ^ (2 * s) ≤
      C * sobolevNorm B α₀ Y ^ 2 *
        ∑' j : Fin d → ℤ,
          a j ^ 2 * japaneseBracket j ^ (2 * s) * japaneseBracket (k - j) ^ (-(2 * α₀)) := by
    intro k
    let u : (Fin d → ℤ) → ℝ := fun j ↦ b (k - j) * japaneseBracket (k - j) ^ α₀
    let v : (Fin d → ℤ) → ℝ := fun j ↦ (if Q k j then a j else 0) * japaneseBracket (k - j) ^ (-α₀)
    have hu_sum : Summable fun j ↦ u j ^ 2 :=
      ((Equiv.subLeft k).summable_iff.mpr hYα.summable).congr fun j ↦ by
        simp only [u, b, mul_pow, rpow_sq_eq _ _ (japaneseBracket_nonneg _), Function.comp_apply,
          Equiv.subLeft_apply]
    have hv_sum : Summable fun j ↦ v j ^ 2 :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ by
        have hsq : (if Q k j then a j else 0) ^ 2 ≤ sobolevNorm B s X ^ 2 := by
          split_ifs
          · exact pow_le_pow_left₀ (norm_nonneg _) (norm_diagElem_le_sobolevNorm_simple hX j) 2
          · simp [sq_nonneg]
        rw [show v j ^ 2 = (if Q k j then a j else 0) ^ 2 * japaneseBracket (k - j) ^ (-(2 * α₀))
          by simp only [v, mul_pow, rpow_neg_sq_eq _ _ (japaneseBracket_nonneg _)]]
        exact mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg (japaneseBracket_nonneg _) _))
        ((((Equiv.subLeft k).summable_iff.mpr
          (summable_japaneseBracket_rpow_neg_two_mul hα₀)).congr fun _ ↦ rfl).mul_left _)
    have hcs := (cauchy_schwarz_tsum
      (fun j ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (japaneseBracket_nonneg _) _))
      (fun j ↦ mul_nonneg (by split_ifs <;> positivity)
        (Real.rpow_nonneg (japaneseBracket_nonneg _) _)) hu_sum hv_sum).2
    have hprod_eq : (∑' j, u j * v j) = ∑' j, if Q k j then a j * b (k - j) else 0 :=
      tsum_congr fun j ↦ by
        simp only [u, v]; split_ifs
        · calc
            b (k - j) * japaneseBracket (k - j) ^ α₀ * (a j * japaneseBracket (k - j) ^ (-α₀))
                = a j * b (k - j) *
                  (japaneseBracket (k - j) ^ α₀ * japaneseBracket (k - j) ^ (-α₀)) := by ring
            _ = a j * b (k - j) := by
              rw [← Real.rpow_add (japaneseBracket_pos _), add_neg_cancel, Real.rpow_zero, mul_one]
        · simp
    have hu_eq : (∑' j, u j ^ 2) = sobolevNorm B α₀ Y ^ 2 := by
      rw [sobolevNorm_sq, ← (Equiv.subLeft k).tsum_eq
        fun m ↦ b m ^ 2 * japaneseBracket m ^ (2 * α₀)]
      exact tsum_congr fun j ↦ by
        simp only [u, b, Equiv.subLeft_apply, mul_pow, rpow_sq_eq _ _ (japaneseBracket_nonneg _)]
    rw [hprod_eq, hu_eq] at hcs
    have hv_le : (∑' j, v j ^ 2) * japaneseBracket k ^ (2 * s) ≤
        C * ∑' j,
          a j ^ 2 * japaneseBracket j ^ (2 * s) * japaneseBracket (k - j) ^ (-(2 * α₀)) := by
      rw [← tsum_mul_right, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun j ↦ ?_) (hv_sum.mul_right _) ((hsum_rhs k).mul_left _)
      simp only [v]; split_ifs with hnot
      · have hcancel : japaneseBracket j ^ (2 * s) * japaneseBracket j ^ (-(2 * s)) = 1 := by
          rw [← Real.rpow_add (japaneseBracket_pos j), add_neg_cancel, Real.rpow_zero]
        have hrew : (a j * japaneseBracket (k - j) ^ (-α₀)) ^ 2 * japaneseBracket k ^ (2 * s) =
            (a j ^ 2 * japaneseBracket j ^ (2 * s) * japaneseBracket (k - j) ^ (-(2 * α₀))) *
            (japaneseBracket k ^ (2 * s) * japaneseBracket j ^ (-(2 * s))) := by
          rw [mul_pow, rpow_neg_sq_eq _ _ (japaneseBracket_nonneg _)]
          calc
            a j ^ 2 * japaneseBracket (k - j) ^ (-(2 * α₀)) * japaneseBracket k ^ (2 * s)
                = a j ^ 2 * (japaneseBracket j ^ (2 * s) * japaneseBracket j ^ (-(2 * s))) *
                  japaneseBracket (k - j) ^ (-(2 * α₀)) * japaneseBracket k ^ (2 * s) := by
              rw [hcancel, mul_one]
            _ = _ := by ring
        rw [hrew]
        have hnn : 0 ≤ a j ^ 2 * japaneseBracket j ^ (2 * s) *
            japaneseBracket (k - j) ^ (-(2 * α₀)) :=
          mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (japaneseBracket_nonneg _) _))
            (Real.rpow_nonneg (japaneseBracket_nonneg _) _)
        linarith [mul_le_mul_of_nonneg_left (tame_case2_bracket_le hs hnot) hnn]
      · simp only [zero_mul, zero_pow two_ne_zero]
        exact mul_nonneg hC_nn (mul_nonneg (mul_nonneg (sq_nonneg _)
          (Real.rpow_nonneg (japaneseBracket_nonneg _) _))
          (Real.rpow_nonneg (japaneseBracket_nonneg _) _))
    have hmul := mul_le_mul_of_nonneg_right hcs
      (Real.rpow_nonneg (japaneseBracket_nonneg k) (2 * s))
    calc
      (∑' j, if Q k j then a j * b (k - j) else 0) ^ 2 * japaneseBracket k ^ (2 * s)
          ≤ sobolevNorm B α₀ Y ^ 2 * ((∑' j, v j ^ 2) * japaneseBracket k ^ (2 * s)) := by linarith
      _ ≤ sobolevNorm B α₀ Y ^ 2 * (C * ∑' j,
            a j ^ 2 * japaneseBracket j ^ (2 * s) * japaneseBracket (k - j) ^ (-(2 * α₀))) :=
        mul_le_mul_of_nonneg_left hv_le (sq_nonneg _)
      _ = C * sobolevNorm B α₀ Y ^ 2 * ∑' j,
            a j ^ 2 * japaneseBracket j ^ (2 * s) * japaneseBracket (k - j) ^ (-(2 * α₀)) := by
        ring
  have hswap : ∑ k ∈ K, ∑' j : Fin d → ℤ,
      a j ^ 2 * japaneseBracket j ^ (2 * s) * japaneseBracket (k - j) ^ (-(2 * α₀)) ≤
      tameWeightSum d α₀ * sobolevNorm B s X ^ 2 := by
    rw [← Summable.tsum_finsetSum (fun k _ ↦ hsum_rhs k)]
    have hdom := hX.summable.mul_right (tameWeightSum d α₀)
    have hle_j : ∀ j : Fin d → ℤ,
        (∑ k ∈ K, a j ^ 2 * japaneseBracket j ^ (2 * s) *
            japaneseBracket (k - j) ^ (-(2 * α₀))) ≤
          a j ^ 2 * japaneseBracket j ^ (2 * s) * tameWeightSum d α₀ := fun j ↦ by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (japaneseBracket_nonneg j) _))
      have htsum_eq : (∑' k : Fin d → ℤ, japaneseBracket (k - j) ^ (-(2 * α₀))) =
          tameWeightSum d α₀ := by
        rw [tameWeightSum_def]
        exact (Equiv.subRight j).tsum_eq fun m ↦ japaneseBracket m ^ (-(2 * α₀))
      rw [← htsum_eq]
      exact Summable.sum_le_tsum K (fun _ _ ↦ Real.rpow_nonneg (japaneseBracket_nonneg _) _)
        (((Equiv.subRight j).summable_iff.mpr
          (summable_japaneseBracket_rpow_neg_two_mul hα₀)).congr fun _ ↦ rfl)
    refine (Summable.tsum_le_tsum hle_j
      (Summable.of_nonneg_of_le (fun j ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (japaneseBracket_nonneg _) _))
          (Real.rpow_nonneg (japaneseBracket_nonneg _) _)) hle_j hdom) hdom).trans ?_
    rw [tsum_mul_right, ← sobolevNorm_sq (B := B), mul_comm]
  calc
    ∑ k ∈ K, (∑' j, if Q k j then a j * b (k - j) else 0) ^ 2 * japaneseBracket k ^ (2 * s)
        ≤ ∑ k ∈ K, C * sobolevNorm B α₀ Y ^ 2 * ∑' j,
            a j ^ 2 * japaneseBracket j ^ (2 * s) * japaneseBracket (k - j) ^ (-(2 * α₀)) :=
      Finset.sum_le_sum fun k _ ↦ hper_k k
    _ = C * sobolevNorm B α₀ Y ^ 2 * ∑ k ∈ K, ∑' j,
          a j ^ 2 * japaneseBracket j ^ (2 * s) * japaneseBracket (k - j) ^ (-(2 * α₀)) := by
      rw [← Finset.mul_sum]
    _ ≤ C * sobolevNorm B α₀ Y ^ 2 * (tameWeightSum d α₀ * sobolevNorm B s X ^ 2) :=
      mul_le_mul_of_nonneg_left hswap (mul_nonneg hC_nn (sq_nonneg _))
    _ = C * tameWeightSum d α₀ * sobolevNorm B s X ^ 2 * sobolevNorm B α₀ Y ^ 2 := by ring

private lemma tame_finset_sum_le {α₀ s : ℝ} {X Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hα₀s : α₀ ≤ s) (hX : MemSobolev B s X) (hY : MemSobolev B s Y)
    (K : Finset (Fin d → ℤ)) :
    ∑ k ∈ K, ‖diagElem B (mulMatrix X Y) k‖ ^ 2 * japaneseBracket k ^ (2 * s) ≤
      (tameK0 d α₀ * sobolevNorm B α₀ X * sobolevNorm B s Y +
        tameK1 d α₀ s * sobolevNorm B s X * sobolevNorm B α₀ Y) ^ 2 := by
  classical
  have hs : 0 < s := lt_of_lt_of_le (alpha0_pos hα₀) hα₀s
  have hXα := hX.mono (alpha0_pos hα₀).le hα₀s
  have hYα := hY.mono (alpha0_pos hα₀).le hα₀s
  let S1 : (Fin d → ℤ) → ℝ := fun k ↦ ∑' j : Fin d → ℤ,
    if japaneseBracket k ^ (2 * s) * japaneseBracket (k - j) ^ (-(2 * s)) ≤ 10
    then ‖diagElem B X j‖ * ‖diagElem B Y (k - j)‖ else 0
  let S2 : (Fin d → ℤ) → ℝ := fun k ↦ ∑' j : Fin d → ℤ,
    if ¬ japaneseBracket k ^ (2 * s) * japaneseBracket (k - j) ^ (-(2 * s)) ≤ 10
    then ‖diagElem B X j‖ * ‖diagElem B Y (k - j)‖ else 0
  have hsplit : ∀ k : Fin d → ℤ,
      ‖diagElem B (mulMatrix X Y) k‖ ^ 2 * japaneseBracket k ^ (2 * s) ≤
        2 * (S1 k ^ 2 * japaneseBracket k ^ (2 * s)) +
          2 * (S2 k ^ 2 * japaneseBracket k ^ (2 * s)) := fun k ↦ by
    have hsum_all := summable_norm_mul_norm_sub hα₀ hXα hYα k
    have hsum1 : Summable fun j ↦
        if japaneseBracket k ^ (2 * s) * japaneseBracket (k - j) ^ (-(2 * s)) ≤ 10
        then ‖diagElem B X j‖ * ‖diagElem B Y (k - j)‖ else 0 :=
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun j ↦ by
          by_cases hc : japaneseBracket k ^ (2 * s) * japaneseBracket (k - j) ^ (-(2 * s)) ≤ 10
          · simp [hc]
          · simp only [hc, ↓reduceIte]; positivity)
        hsum_all
    have hsum2 : Summable fun j ↦
        if ¬ japaneseBracket k ^ (2 * s) * japaneseBracket (k - j) ^ (-(2 * s)) ≤ 10
        then ‖diagElem B X j‖ * ‖diagElem B Y (k - j)‖ else 0 :=
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun j ↦ by
          by_cases hc : japaneseBracket k ^ (2 * s) * japaneseBracket (k - j) ^ (-(2 * s)) ≤ 10
          · simp only [hc, not_true_eq_false, ↓reduceIte]; positivity
          · simp [hc])
        hsum_all
    have hadd : (∑' j, ‖diagElem B X j‖ * ‖diagElem B Y (k - j)‖) = S1 k + S2 k := by
      rw [← hsum1.tsum_add hsum2]
      exact tsum_congr fun j ↦ by
        by_cases hc : japaneseBracket k ^ (2 * s) * japaneseBracket (k - j) ^ (-(2 * s)) ≤ 10 <;>
          simp [hc]
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      ((norm_diagElem_mulMatrix_le hα₀ hXα hYα k).trans_eq hadd) 2
    have h2 : ‖diagElem B (mulMatrix X Y) k‖ ^ 2 ≤ 2 * S1 k ^ 2 + 2 * S2 k ^ 2 := by
      nlinarith [sq_nonneg (S1 k - S2 k)]
    linarith [mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (japaneseBracket_nonneg k) (2 * s))]
  have hc1 := tame_case1_finset_sum hα₀ hα₀s hX hY K
  have hc2 := tame_case2_finset_sum hα₀ hα₀s hX hY K
  have hK0_sq : tameK0 d α₀ ^ 2 = 20 * tameWeightSum d α₀ := by
    rw [tameK0_def, Real.sq_sqrt (by linarith [tameWeightSum_pos hα₀])]
  have hK1_sq : tameK1 d α₀ s ^ 2 =
      2 * ((1 - (10 : ℝ) ^ (-(1 / (2 * s)))) ^ (-(2 * s)) * tameWeightSum d α₀) := by
    rw [tameK1_def, mul_pow, rpow_neg_sq_eq _ _ (one_sub_ten_rpow_pos hs).le,
      Real.sq_sqrt (by linarith [tameWeightSum_pos hα₀])]; ring
  have hsum_le : ∑ k ∈ K, ‖diagElem B (mulMatrix X Y) k‖ ^ 2 * japaneseBracket k ^ (2 * s) ≤
      (tameK0 d α₀ * sobolevNorm B α₀ X * sobolevNorm B s Y) ^ 2 +
        (tameK1 d α₀ s * sobolevNorm B s X * sobolevNorm B α₀ Y) ^ 2 := by
    calc
      ∑ k ∈ K, ‖diagElem B (mulMatrix X Y) k‖ ^ 2 * japaneseBracket k ^ (2 * s)
          ≤ ∑ k ∈ K, (2 * (S1 k ^ 2 * japaneseBracket k ^ (2 * s)) +
              2 * (S2 k ^ 2 * japaneseBracket k ^ (2 * s))) :=
        Finset.sum_le_sum fun k _ ↦ hsplit k
      _ = 2 * (∑ k ∈ K, S1 k ^ 2 * japaneseBracket k ^ (2 * s)) +
            2 * (∑ k ∈ K, S2 k ^ 2 * japaneseBracket k ^ (2 * s)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (10 * tameWeightSum d α₀ * sobolevNorm B α₀ X ^ 2 * sobolevNorm B s Y ^ 2) +
            2 * ((1 - (10 : ℝ) ^ (-(1 / (2 * s)))) ^ (-(2 * s)) * tameWeightSum d α₀ *
              sobolevNorm B s X ^ 2 * sobolevNorm B α₀ Y ^ 2) := by linarith
      _ = (tameK0 d α₀ * sobolevNorm B α₀ X * sobolevNorm B s Y) ^ 2 +
            (tameK1 d α₀ s * sobolevNorm B s X * sobolevNorm B α₀ Y) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, hK0_sq, hK1_sq]; ring
  have hcross : 0 ≤ 2 * (tameK0 d α₀ * sobolevNorm B α₀ X * sobolevNorm B s Y) *
      (tameK1 d α₀ s * sobolevNorm B s X * sobolevNorm B α₀ Y) :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (tameK0_pos hα₀).le
      (sobolevNorm_nonneg _ _)) (sobolevNorm_nonneg _ _)))
      (mul_nonneg (mul_nonneg (tameK1_pos hα₀ hs).le (sobolevNorm_nonneg _ _))
        (sobolevNorm_nonneg _ _))
  linarith

/-- Algebra closure of `ℳ^s` under matrix multiplication for `d / 2 < α₀ ≤ s`. -/
theorem memSobolev_mulMatrix {α₀ s : ℝ} {X Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hα₀s : α₀ ≤ s) (hX : MemSobolev B s X) (hY : MemSobolev B s Y) :
    MemSobolev B s (mulMatrix X Y) :=
  ⟨hX.nonneg, memToeplitz_mulMatrix hα₀ (hX.mono (alpha0_pos hα₀).le hα₀s)
    (hY.mono (alpha0_pos hα₀).le hα₀s),
    summable_of_sum_le (fun k ↦ mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg (japaneseBracket_nonneg k) _))
      (tame_finset_sum_le hα₀ hα₀s hX hY)⟩

/-- Tame estimate on `ℳ^s`: for `d / 2 < α₀ ≤ s` and `X, Y ∈ ℳ^s`,
`‖XY‖_s ≤ K₀(d, α₀) * ‖X‖_{α₀} * ‖Y‖_s + K₁(d, α₀, s) * ‖X‖_s * ‖Y‖_{α₀}`. -/
theorem sobolevNorm_mulMatrix_le {α₀ s : ℝ} {X Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hα₀s : α₀ ≤ s) (hX : MemSobolev B s X) (hY : MemSobolev B s Y) :
    sobolevNorm B s (mulMatrix X Y) ≤
      tameK0 d α₀ * sobolevNorm B α₀ X * sobolevNorm B s Y +
        tameK1 d α₀ s * sobolevNorm B s X * sobolevNorm B α₀ Y := by
  have hs : 0 < s := lt_of_lt_of_le (alpha0_pos hα₀) hα₀s
  refine le_of_sq_le_sq ?_ (add_nonneg
    (mul_nonneg (mul_nonneg (tameK0_pos hα₀).le (sobolevNorm_nonneg _ _)) (sobolevNorm_nonneg _ _))
    (mul_nonneg (mul_nonneg (tameK1_pos hα₀ hs).le (sobolevNorm_nonneg _ _))
      (sobolevNorm_nonneg _ _)))
  rw [sobolevNorm_sq]
  exact Real.tsum_le_of_sum_le
    (fun k ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (japaneseBracket_nonneg k) _))
    (tame_finset_sum_le hα₀ hα₀s hX hY)

/-- Base Sobolev Banach-algebra bound: for `d / 2 < α₀` and `X, Y ∈ ℳ^{α₀}`,
`‖XY‖_{α₀} ≤ C₀(d, α₀) * ‖X‖_{α₀} * ‖Y‖_{α₀}`. -/
theorem sobolevNorm_mulMatrix_base_le {α₀ : ℝ} {X Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hX : MemSobolev B α₀ X) (hY : MemSobolev B α₀ Y) :
    sobolevNorm B α₀ (mulMatrix X Y) ≤
      tameC0 d α₀ * sobolevNorm B α₀ X * sobolevNorm B α₀ Y := by
  have h := sobolevNorm_mulMatrix_le hα₀ le_rfl hX hY; rw [tameC0_def]; linarith

/-! #### Algebraic laws of `mulMatrix` on `MemSobolev B α₀` -/

@[simp, grind =] theorem mulMatrix_zero_left (Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    mulMatrix (0 : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) Y = 0 := by ext i j; simp [mulMatrix_apply]

@[simp, grind =] theorem mulMatrix_zero_right (X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    mulMatrix X (0 : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) = 0 := by ext i j; simp [mulMatrix_apply]

@[simp, grind =] theorem mulMatrix_neg_left (X Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    mulMatrix (-X) Y = -mulMatrix X Y := by ext i j; simp [mulMatrix_apply, tsum_neg]

@[simp, grind =] theorem mulMatrix_neg_right (X Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    mulMatrix X (-Y) = -mulMatrix X Y := by ext i j; simp [mulMatrix_apply, tsum_neg]

@[simp, grind =] theorem mulMatrix_smul_left (c : ℂ) (X Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    mulMatrix (c • X) Y = c • mulMatrix X Y := by
  ext i j; simp [mulMatrix_apply, mul_assoc, tsum_mul_left]

@[simp, grind =] theorem mulMatrix_smul_right (c : ℂ) (X Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    mulMatrix X (c • Y) = c • mulMatrix X Y := by
  ext i j; simp only [mulMatrix_apply, Pi.smul_apply, smul_eq_mul]
  rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring

theorem mulMatrix_add_left {α₀ : ℝ} {X₁ X₂ Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hX₁ : MemSobolev B α₀ X₁) (hX₂ : MemSobolev B α₀ X₂)
    (hY : MemSobolev B α₀ Y) : mulMatrix (X₁ + X₂) Y = mulMatrix X₁ Y + mulMatrix X₂ Y := by
  ext i j; simp only [mulMatrix_apply, Pi.add_apply, add_mul]
  exact (summable_mulMatrix_entry hα₀ hX₁ hY i j).tsum_add
    (summable_mulMatrix_entry hα₀ hX₂ hY i j)

theorem mulMatrix_add_right {α₀ : ℝ} {X Y₁ Y₂ : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hX : MemSobolev B α₀ X) (hY₁ : MemSobolev B α₀ Y₁)
    (hY₂ : MemSobolev B α₀ Y₂) : mulMatrix X (Y₁ + Y₂) = mulMatrix X Y₁ + mulMatrix X Y₂ := by
  ext i j; simp only [mulMatrix_apply, Pi.add_apply, mul_add]
  exact (summable_mulMatrix_entry hα₀ hX hY₁ i j).tsum_add
    (summable_mulMatrix_entry hα₀ hX hY₂ i j)

theorem mulMatrix_sub_left {α₀ : ℝ} {X₁ X₂ Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hX₁ : MemSobolev B α₀ X₁) (hX₂ : MemSobolev B α₀ X₂)
    (hY : MemSobolev B α₀ Y) : mulMatrix (X₁ - X₂) Y = mulMatrix X₁ Y - mulMatrix X₂ Y := by
  rw [sub_eq_add_neg, mulMatrix_add_left hα₀ hX₁ hX₂.neg hY, mulMatrix_neg_left, sub_eq_add_neg]

theorem mulMatrix_sub_right {α₀ : ℝ} {X Y₁ Y₂ : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hX : MemSobolev B α₀ X) (hY₁ : MemSobolev B α₀ Y₁)
    (hY₂ : MemSobolev B α₀ Y₂) : mulMatrix X (Y₁ - Y₂) = mulMatrix X Y₁ - mulMatrix X Y₂ := by
  rw [sub_eq_add_neg, mulMatrix_add_right hα₀ hX hY₁ hY₂.neg, mulMatrix_neg_right, sub_eq_add_neg]

/-- Associativity `(XY)Z = X(YZ)` of infinite matrix multiplication on `ℳ^{α₀}` (`α₀ > d / 2`). -/
theorem mulMatrix_assoc {α₀ : ℝ} {X Y Z : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hX : MemSobolev B α₀ X) (hY : MemSobolev B α₀ Y)
    (hZ : MemSobolev B α₀ Z) :
    mulMatrix (mulMatrix X Y) Z = mulMatrix X (mulMatrix Y Z) := by
  ext i j
  let f : (Fin d → ℤ) → (Fin d → ℤ) → ℂ := fun m l ↦ X i m * Y m l * Z l j
  have hsumX : Summable fun m : Fin d → ℤ ↦ ‖diagElem B X (i - m)‖ :=
    (Equiv.subLeft i).summable_iff.mpr (summable_norm_diagElem_of_memSobolev hα₀ hX)
  have hsumY : ∀ m : Fin d → ℤ, Summable fun l : Fin d → ℤ ↦ ‖diagElem B Y (m - l)‖ := fun m ↦
    (Equiv.subLeft m).summable_iff.mpr (summable_norm_diagElem_of_memSobolev hα₀ hY)
  have hsum_row : ∀ m, Summable fun l ↦ ‖f m l‖ := fun m ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ by
      have hYle : ‖Y m l‖ ≤ ‖diagElem B Y (m - l)‖ := by
        rw [entry_eq_diagSeq Y m l, ← toSeq_diagElem_apply hY.memToeplitz]; exact norm_toSeq_le _ _
      simp only [f, norm_mul]
      calc
        ‖X i m‖ * ‖Y m l‖ * ‖Z l j‖
            ≤ ‖X i m‖ * ‖diagElem B Y (m - l)‖ * sobolevNorm B α₀ Z :=
          mul_le_mul (mul_le_mul_of_nonneg_left hYle (norm_nonneg _))
            (norm_entry_le_sobolevNorm_simple hZ l j) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖X i m‖ * sobolevNorm B α₀ Z * ‖diagElem B Y (m - l)‖ := by ring)
      ((hsumY m).mul_left (‖X i m‖ * sobolevNorm B α₀ Z))
  have hrow_le : ∀ m, (∑' l, ‖f m l‖) ≤
      ‖diagElem B X (i - m)‖ * (sobolevNorm B α₀ Z * ∑' k, ‖diagElem B Y k‖) := fun m ↦ by
    have hXle : ‖X i m‖ ≤ ‖diagElem B X (i - m)‖ := by
      rw [entry_eq_diagSeq X i m, ← toSeq_diagElem_apply hX.memToeplitz]; exact norm_toSeq_le _ _
    have h1 := Summable.tsum_le_tsum (fun l ↦ show ‖f m l‖ ≤
        ‖diagElem B X (i - m)‖ * sobolevNorm B α₀ Z * ‖diagElem B Y (m - l)‖ by
      have hYle : ‖Y m l‖ ≤ ‖diagElem B Y (m - l)‖ := by
        rw [entry_eq_diagSeq Y m l, ← toSeq_diagElem_apply hY.memToeplitz]; exact norm_toSeq_le _ _
      simp only [f, norm_mul]
      calc
        ‖X i m‖ * ‖Y m l‖ * ‖Z l j‖
            ≤ ‖diagElem B X (i - m)‖ * ‖diagElem B Y (m - l)‖ * sobolevNorm B α₀ Z :=
          mul_le_mul (mul_le_mul hXle hYle (norm_nonneg _) (norm_nonneg _))
            (norm_entry_le_sobolevNorm_simple hZ l j) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖diagElem B X (i - m)‖ * sobolevNorm B α₀ Z * ‖diagElem B Y (m - l)‖ := by ring)
      (hsum_row m) ((hsumY m).mul_left _)
    have hYsum_eq : (∑' l : Fin d → ℤ, ‖diagElem B Y (m - l)‖) =
        ∑' k : Fin d → ℤ, ‖diagElem B Y k‖ := (Equiv.subLeft m).tsum_eq fun k ↦ ‖diagElem B Y k‖
    rwa [tsum_mul_left, hYsum_eq, mul_assoc] at h1
  have hf_sum : Summable (Function.uncurry f) :=
    ((summable_prod_of_nonneg (f := fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ ‖f p.1 p.2‖)
      (fun _ ↦ norm_nonneg _)).mpr
      ⟨hsum_row, Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hrow_le
        (hsumX.mul_right _)⟩).of_norm
  have hlhs : mulMatrix (mulMatrix X Y) Z i j = ∑' l, ∑' m, f m l := by
    rw [mulMatrix_apply]; exact tsum_congr fun l ↦ by rw [mulMatrix_apply, ← tsum_mul_right]
  have hrhs : mulMatrix X (mulMatrix Y Z) i j = ∑' m, ∑' l, f m l := by
    rw [mulMatrix_apply]
    exact tsum_congr fun m ↦ by
      rw [mulMatrix_apply, ← tsum_mul_left]; exact tsum_congr fun l ↦ by simp only [f, mul_assoc]
  rw [hlhs, hrhs]
  exact hf_sum.tsum_comm

/-- Leibniz rule for commutators with an arbitrary diagonal matrix `diagMatrix p` (no boundedness
assumption on `p`): `[diag(p), XY] = [diag(p), X] Y + X [diag(p), Y]` whenever `X, Y, [diag(p), X],
[diag(p), Y] ∈ ℳ^{α₀}` (`α₀ > d / 2`). -/
theorem commMatrix_diagMatrix_mulMatrix {α₀ : ℝ} {p : (Fin d → ℤ) → ℂ}
    {X Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hα₀ : (d : ℝ) / 2 < α₀)
    (hX : MemSobolev B α₀ X) (hY : MemSobolev B α₀ Y)
    (hDX : MemSobolev B α₀ (commMatrix (diagMatrix p) X))
    (hDY : MemSobolev B α₀ (commMatrix (diagMatrix p) Y)) :
    commMatrix (diagMatrix p) (mulMatrix X Y) =
      mulMatrix (commMatrix (diagMatrix p) X) Y + mulMatrix X (commMatrix (diagMatrix p) Y) := by
  ext i j
  rw [commMatrix_diagMatrix_left, mulMatrix_apply, ← tsum_mul_left]
  change _ = mulMatrix (commMatrix (diagMatrix p) X) Y i j +
    mulMatrix X (commMatrix (diagMatrix p) Y) i j
  rw [mulMatrix_apply, mulMatrix_apply,
    ← (summable_mulMatrix_entry hα₀ hDX hY i j).tsum_add
      (summable_mulMatrix_entry hα₀ hX hDY i j)]
  exact tsum_congr fun m ↦ by
    rw [commMatrix_diagMatrix_left, commMatrix_diagMatrix_left]; ring

/-- Antihomomorphism of transpose: `(XY)^t = Y^t X^t`. -/
theorem transposeMatrix_mulMatrix {X Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} :
    transposeMatrix (mulMatrix X Y) = mulMatrix (transposeMatrix Y) (transposeMatrix X) := by
  ext i j; simp only [transposeMatrix_apply, mulMatrix_apply]
  exact tsum_congr fun m ↦ mul_comm (X j m) (Y m i)

/-- Real matrices are closed under matrix multiplication on `ℳ^{α₀}` (`α₀ > d / 2`). -/
theorem IsRealMatrix.mulMatrix {α₀ : ℝ} {X Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hX : MemSobolev B α₀ X) (hY : MemSobolev B α₀ Y)
    (hXr : IsRealMatrix X) (hYr : IsRealMatrix Y) :
    IsRealMatrix (mulMatrix X Y) := by
  intro i j; rw [mulMatrix_apply]
  have hhas := (summable_mulMatrix_entry hα₀ hX hY i j).hasSum.map
    Complex.imCLM Complex.imCLM.continuous
  have hzero : (Complex.imCLM ∘ fun m : Fin d → ℤ ↦ X i m * Y m j) = 0 := by
    ext m; change (X i m * Y m j).im = 0; rw [Complex.mul_im, hXr i m, hYr m j]; ring
  rw [hzero] at hhas; simpa using hhas.tsum_eq.symm

/-- Left distribution of `mulMatrix` over an absolutely `α₀`-Sobolev summable matrix series. -/
theorem mulMatrix_matrixSeries_left {α₀ : ℝ} {X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    {F : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hα₀ : (d : ℝ) / 2 < α₀)
    (hX : MemSobolev B α₀ X) (hF : ∀ n, MemSobolev B α₀ (F n))
    (hsum : Summable fun n : ℕ ↦ sobolevNorm B α₀ (F n)) :
    mulMatrix X (matrixSeries F) = matrixSeries fun n ↦ mulMatrix X (F n) := by
  ext i j
  let g : (Fin d → ℤ) → ℕ → ℂ := fun m n ↦ X i m * F n m j
  have hsumX : Summable fun m : Fin d → ℤ ↦ ‖diagElem B X (i - m)‖ :=
    (Equiv.subLeft i).summable_iff.mpr (summable_norm_diagElem_of_memSobolev hα₀ hX)
  have hrow : ∀ m, Summable fun n ↦ ‖g m n‖ := fun m ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by
        simp only [g, norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_entry_le_sobolevNorm_simple (hF n) m j)
          (norm_nonneg _))
      (hsum.mul_left ‖X i m‖)
  have hrow_le : ∀ m, (∑' n, ‖g m n‖) ≤
      ‖diagElem B X (i - m)‖ * ∑' n, sobolevNorm B α₀ (F n) := fun m ↦ by
    have hXle : ‖X i m‖ ≤ ‖diagElem B X (i - m)‖ := by
      rw [entry_eq_diagSeq X i m, ← toSeq_diagElem_apply hX.memToeplitz]; exact norm_toSeq_le _ _
    have h1 := Summable.tsum_le_tsum (fun n ↦ show ‖g m n‖ ≤
        ‖diagElem B X (i - m)‖ * sobolevNorm B α₀ (F n) by
      simp only [g, norm_mul]
      exact mul_le_mul hXle (norm_entry_le_sobolevNorm_simple (hF n) m j)
        (norm_nonneg _) (norm_nonneg _)) (hrow m) (hsum.mul_left _)
    rwa [tsum_mul_left] at h1
  have hg : Summable (Function.uncurry g) :=
    ((summable_prod_of_nonneg (f := fun p : (Fin d → ℤ) × ℕ ↦ ‖g p.1 p.2‖)
      (fun _ ↦ norm_nonneg _)).mpr
      ⟨hrow, Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hrow_le
        (hsumX.mul_right _)⟩).of_norm
  calc
    mulMatrix X (matrixSeries F) i j = ∑' m, ∑' n, g m n := by
      rw [mulMatrix_apply]; exact tsum_congr fun m ↦ by rw [matrixSeries_apply, ← tsum_mul_left]
    _ = ∑' n, ∑' m, g m n := hg.tsum_comm.symm
    _ = (matrixSeries fun n ↦ mulMatrix X (F n)) i j := by
      rw [matrixSeries_apply]; exact tsum_congr fun n ↦ (mulMatrix_apply X (F n) i j).symm

/-- Right distribution of `mulMatrix` over an absolutely `α₀`-Sobolev summable matrix series. -/
theorem mulMatrix_matrixSeries_right {α₀ : ℝ} {F : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    {Y : (Fin d → ℤ) → (Fin d → ℤ) → ℂ} (hα₀ : (d : ℝ) / 2 < α₀)
    (hF : ∀ n, MemSobolev B α₀ (F n)) (hsum : Summable fun n : ℕ ↦ sobolevNorm B α₀ (F n))
    (hY : MemSobolev B α₀ Y) :
    mulMatrix (matrixSeries F) Y = matrixSeries fun n ↦ mulMatrix (F n) Y := by
  have hleft := mulMatrix_matrixSeries_left hα₀ (memSobolev_transposeMatrix_iff.mpr hY)
    (fun n ↦ memSobolev_transposeMatrix_iff.mpr (hF n))
    (hsum.congr fun n ↦ (sobolevNorm_transposeMatrix α₀ (F n)).symm)
  have heq : transposeMatrix (mulMatrix (matrixSeries F) Y) =
      transposeMatrix (matrixSeries fun n ↦ mulMatrix (F n) Y) := by
    rw [transposeMatrix_mulMatrix]
    change mulMatrix (transposeMatrix Y) (matrixSeries fun n ↦ transposeMatrix (F n)) = _
    rw [hleft]; ext i j; simp only [transposeMatrix_apply, matrixSeries_apply]
    exact tsum_congr fun n ↦ by
      simpa only [transposeMatrix_apply] using
        (congrFun (congrFun (transposeMatrix_mulMatrix (X := F n) (Y := Y)) i) j).symm
  exact congrArg transposeMatrix heq

end TameEstimate

/-! ### 3. Multi-factor products `listProdMatrix`, `powMatrix`, and Lemma `\label{tameprod}` -/

section TameProd

variable {d : ℕ}

/-- Ordered product of a list of infinite matrices on `ℤ^d` (empty list yields `idMatrix d`). -/
noncomputable def listProdMatrix (d : ℕ) :
    List ((Fin d → ℤ) → (Fin d → ℤ) → ℂ) → (Fin d → ℤ) → (Fin d → ℤ) → ℂ :=
  List.foldr mulMatrix (idMatrix d)

theorem listProdMatrix_def (d : ℕ) (L : List ((Fin d → ℤ) → (Fin d → ℤ) → ℂ)) :
    listProdMatrix d L = List.foldr mulMatrix (idMatrix d) L := rfl

@[simp, grind =] theorem listProdMatrix_nil : listProdMatrix d [] = idMatrix d := rfl

@[simp, grind =] theorem listProdMatrix_cons (X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ)
    (L : List ((Fin d → ℤ) → (Fin d → ℤ) → ℂ)) :
    listProdMatrix d (X :: L) = mulMatrix X (listProdMatrix d L) := rfl

@[grind =] theorem listProdMatrix_singleton (X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    listProdMatrix d [X] = X := by
  rw [listProdMatrix_cons, listProdMatrix_nil, mulMatrix_idMatrix_right]

/-- Matrix power `X ^ n` defined recursively via `mulMatrix`, with `powMatrix d X 0 = idMatrix d`.
-/
noncomputable def powMatrix (d : ℕ) (X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℂ
  | 0 => idMatrix d
  | n + 1 => mulMatrix X (powMatrix d X n)

theorem powMatrix_def (d : ℕ) (X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (n : ℕ) :
    powMatrix d X n = listProdMatrix d (List.replicate n X) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powMatrix, List.replicate_succ, listProdMatrix_cons, ih]

@[simp, grind =] theorem powMatrix_zero (X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    powMatrix d X 0 = idMatrix d := rfl

@[simp, grind =] theorem powMatrix_succ (X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) (n : ℕ) :
    powMatrix d X (n + 1) = mulMatrix X (powMatrix d X n) := rfl

@[grind =] theorem powMatrix_one (X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ) :
    powMatrix d X 1 = X := by rw [powMatrix_succ, powMatrix_zero, mulMatrix_idMatrix_right]

section TameProdAPI

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
  [NormOneClass B] [TransInvSeqBanachAlgebra d B]

/-- Algebra closure of `ℳ^s` under `listProdMatrix` for `d / 2 < α₀ ≤ s`. -/
theorem memSobolev_listProdMatrix {α₀ s : ℝ} {L : List ((Fin d → ℤ) → (Fin d → ℤ) → ℂ)}
    (hα₀ : (d : ℝ) / 2 < α₀) (hα₀s : α₀ ≤ s) (hL : ∀ X ∈ L, MemSobolev B s X) :
    MemSobolev B s (listProdMatrix d L) := by
  induction L with
  | nil => exact memSobolev_idMatrix (le_trans (alpha0_pos hα₀).le hα₀s)
  | cons X L ih =>
    exact memSobolev_mulMatrix hα₀ hα₀s (hL X List.mem_cons_self)
      (ih fun Y hY ↦ hL Y (List.mem_cons_of_mem X hY))

/-- Algebra closure of `ℳ^s` under `powMatrix` for `d / 2 < α₀ ≤ s`. -/
theorem memSobolev_powMatrix {α₀ s : ℝ} {X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hα₀s : α₀ ≤ s) (hX : MemSobolev B s X) (n : ℕ) :
    MemSobolev B s (powMatrix d X n) := by
  rw [powMatrix_def]
  exact memSobolev_listProdMatrix hα₀ hα₀s fun Y hY ↦ (List.eq_of_mem_replicate hY) ▸ hX

/-- Right-shift formula `X ^ (n + 1) = X ^ n * X` on `ℳ^{α₀}` (`α₀ > d / 2`). -/
theorem powMatrix_succ' {α₀ : ℝ} {X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hX : MemSobolev B α₀ X) (n : ℕ) :
    powMatrix d X (n + 1) = mulMatrix (powMatrix d X n) X := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      powMatrix d X (n + 2) = mulMatrix X (powMatrix d X (n + 1)) := rfl
      _ = mulMatrix X (mulMatrix (powMatrix d X n) X) := by rw [ih]
      _ = mulMatrix (mulMatrix X (powMatrix d X n)) X :=
        (mulMatrix_assoc hα₀ hX (memSobolev_powMatrix hα₀ le_rfl hX n) hX).symm
      _ = mulMatrix (powMatrix d X (n + 1)) X := rfl

/-- Real matrices are closed under `powMatrix` on `ℳ^{α₀}` (`α₀ > d / 2`). -/
theorem IsRealMatrix.powMatrix {α₀ : ℝ} {X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hX : MemSobolev B α₀ X) (hXr : IsRealMatrix X) (n : ℕ) :
    IsRealMatrix (powMatrix d X n) := by
  induction n with
  | zero => exact isRealMatrix_idMatrix
  | succ n ih =>
    exact hXr.mulMatrix hα₀ hX (memSobolev_powMatrix hα₀ le_rfl hX n) ih

/-- Base Sobolev norm bound for a nonempty list product of matrices in `ℳ^{α₀}`:
`‖∏_{i=1}^n X_i‖_{α₀} ≤ C₀^{n - 1} * ∏_{i=1}^n ‖X_i‖_{α₀}`. -/
theorem sobolevNorm_listProdMatrix_base {α₀ : ℝ} {L : List ((Fin d → ℤ) → (Fin d → ℤ) → ℂ)}
    (hα₀ : (d : ℝ) / 2 < α₀) (hne : L ≠ []) (hL : ∀ X ∈ L, MemSobolev B α₀ X) :
    sobolevNorm B α₀ (listProdMatrix d L) ≤
      tameC0 d α₀ ^ (L.length - 1) * (L.map (sobolevNorm B α₀)).prod := by
  induction L with
  | nil => exact absurd rfl hne
  | cons X L ih =>
    cases L with
    | nil => simp
    | cons Y L' =>
      have hX := hL X List.mem_cons_self
      have htail : ∀ Z ∈ Y :: L', MemSobolev B α₀ Z :=
        fun Z hZ ↦ hL Z (List.mem_cons_of_mem X hZ)
      have hih := ih (List.cons_ne_nil Y L') htail
      have hstep :=
        sobolevNorm_mulMatrix_base_le hα₀ hX (memSobolev_listProdMatrix hα₀ le_rfl htail)
      calc
        sobolevNorm B α₀ (listProdMatrix d (X :: Y :: L'))
            ≤ tameC0 d α₀ * sobolevNorm B α₀ X *
                (tameC0 d α₀ ^ ((Y :: L').length - 1) * ((Y :: L').map (sobolevNorm B α₀)).prod) :=
          hstep.trans (mul_le_mul_of_nonneg_left hih
            (mul_nonneg (tameC0_pos hα₀).le (sobolevNorm_nonneg _ _)))
        _ = tameC0 d α₀ ^ ((X :: Y :: L').length - 1) *
              ((X :: Y :: L').map (sobolevNorm B α₀)).prod := by
          simp only [List.length_cons, Nat.add_sub_cancel, List.map_cons, List.prod_cons, pow_succ]
          ring

private lemma fin_erase_sum_cons {α : Type*} [CommSemiring α] {n : ℕ} (a b : α)
    (u v : Fin n → α) :
    (∑ i : Fin (n + 1),
        (∏ j ∈ Finset.univ.erase i, Fin.cases a u j) * Fin.cases b v i) =
      (∏ j : Fin n, u j) * b + a * ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, u j) * v i := by
  rw [Fin.sum_univ_succ]
  congr 1
  · congr 1
    have himg : (Finset.univ.erase (0 : Fin (n + 1))) = Finset.univ.image Fin.succ := by
      ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
      exact ⟨fun hk ↦ ⟨k.pred hk, Fin.succ_pred k hk⟩,
        by rintro ⟨j, rfl⟩; exact Fin.succ_ne_zero j⟩
    rw [himg, Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)]
    rfl
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have herase : (Finset.univ.erase i.succ : Finset (Fin (n + 1))) =
        insert 0 ((Finset.univ.erase i).image Fin.succ) := by
      ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_image]
      constructor
      · intro hk; by_cases hk0 : k = 0
        · exact Or.inl hk0
        · exact Or.inr ⟨k.pred hk0, fun hEq ↦ hk (by rw [← Fin.succ_pred k hk0, hEq]),
            Fin.succ_pred k hk0⟩
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact (Fin.succ_ne_zero i).symm
        · exact fun h ↦ hj (Fin.succ_injective _ h)
    rw [herase, Finset.prod_insert (by simp),
      Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)]
    simp only [Fin.cases_zero, Fin.cases_succ]; ring

private lemma list_prod_map_eq_fin_prod {α : Type*} (f : α → ℝ) (L : List α) :
    (L.map f).prod = ∏ j : Fin L.length, f (L.get j) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons, List.prod_cons, ih]
    symm
    exact Fin.prod_univ_succ fun j : Fin (x :: L).length ↦ f ((x :: L).get j)

/-- High-regularity tame product bound for a nonempty list of matrices in `ℳ^s`:
`‖∏_{i=1}^n X_i‖_s ≤ n * C₀^n * K₁(s) * ∑_{i=1}^n (∏_{j ≠ i} ‖X_j‖_{α₀}) * ‖X_i‖_s`. -/
theorem sobolevNorm_listProdMatrix_le {α₀ s : ℝ} {L : List ((Fin d → ℤ) → (Fin d → ℤ) → ℂ)}
    (hα₀ : (d : ℝ) / 2 < α₀) (hα₀s : α₀ ≤ s) (hne : L ≠ []) (hL : ∀ X ∈ L, MemSobolev B s X) :
    sobolevNorm B s (listProdMatrix d L) ≤
      (L.length : ℝ) * tameC0 d α₀ ^ L.length * tameK1 d α₀ s *
        ∑ i : Fin L.length,
          (∏ j ∈ Finset.univ.erase i, sobolevNorm B α₀ (L.get j)) *
            sobolevNorm B s (L.get i) := by
  have hs : 0 < s := lt_of_lt_of_le (alpha0_pos hα₀) hα₀s
  have hC0_gt1 := one_lt_tameC0 hα₀
  have hK0_lt_C0 := tameK0_lt_tameC0 hα₀
  have hK1_gt1 := one_lt_tameK1 hα₀ hs
  induction L with
  | nil => exact absurd rfl hne
  | cons X L ih =>
    cases L with
    | nil =>
      have hsum1 :
          (∑ i : Fin ([X] : List _).length,
            (∏ j ∈ Finset.univ.erase i, sobolevNorm B α₀ (([X] : List _).get j)) *
              sobolevNorm B s (([X] : List _).get i)) = sobolevNorm B s X := by
        simp
      rw [listProdMatrix_singleton, hsum1, List.length_singleton, Nat.cast_one, one_mul, pow_one]
      have h1le : 1 ≤ tameC0 d α₀ * tameK1 d α₀ s := by nlinarith
      nlinarith [sobolevNorm_nonneg (B := B) s X]
    | cons Y L' =>
      set T := Y :: L'
      have hX := hL X List.mem_cons_self
      have hT : ∀ Z ∈ T, MemSobolev B s Z := fun Z hZ ↦ hL Z (List.mem_cons_of_mem X hZ)
      have hTα : ∀ Z ∈ T, MemSobolev B α₀ Z := fun Z hZ ↦ (hT Z hZ).mono (alpha0_pos hα₀).le hα₀s
      have hih := ih (List.cons_ne_nil Y L') hT
      have hbase := sobolevNorm_listProdMatrix_base hα₀ (List.cons_ne_nil Y L') hTα
      have htame := sobolevNorm_mulMatrix_le hα₀ hα₀s hX (memSobolev_listProdMatrix hα₀ hα₀s hT)
      set S_tail : ℝ := ∑ i : Fin T.length,
        (∏ j ∈ Finset.univ.erase i, sobolevNorm B α₀ (T.get j)) * sobolevNorm B s (T.get i)
      set P_tail : ℝ := (T.map (sobolevNorm B α₀)).prod
      have hP_tail_eq : P_tail = ∏ j : Fin T.length, sobolevNorm B α₀ (T.get j) :=
        list_prod_map_eq_fin_prod (sobolevNorm B α₀) T
      have hsum_split :
          (∑ i : Fin (X :: T).length,
            (∏ j ∈ Finset.univ.erase i, sobolevNorm B α₀ ((X :: T).get j)) *
              sobolevNorm B s ((X :: T).get i)) =
          P_tail * sobolevNorm B s X + sobolevNorm B α₀ X * S_tail := by
        rw [hP_tail_eq, ← fin_erase_sum_cons (sobolevNorm B α₀ X) (sobolevNorm B s X)
          (fun j : Fin T.length ↦ sobolevNorm B α₀ (T.get j))
          (fun j : Fin T.length ↦ sobolevNorm B s (T.get j))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcase : ∀ (r : ℝ) (k : Fin (T.length + 1)),
            sobolevNorm B r ((X :: T).get k) =
              Fin.cases (sobolevNorm B r X) (fun j ↦ sobolevNorm B r (T.get j)) k := fun r k ↦
          Fin.cases rfl (fun _ ↦ rfl) k
        rw [hcase s i]
        exact congrArg (· * _) (Finset.prod_congr rfl fun j _ ↦ hcase α₀ j)
      have hS_nn : 0 ≤ S_tail := Finset.sum_nonneg fun i _ ↦
        mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sobolevNorm_nonneg _ _) (sobolevNorm_nonneg _ _)
      have hP_nn : 0 ≤ P_tail := List.prod_nonneg fun r hr ↦ by
        rcases List.mem_map.mp hr with ⟨_, _, rfl⟩; exact sobolevNorm_nonneg _ _
      have hCpowK1_nn : 0 ≤ tameC0 d α₀ ^ (T.length + 1) * tameK1 d α₀ s :=
        mul_nonneg (pow_nonneg (tameC0_pos hα₀).le _) (tameK1_pos hα₀ hs).le
      have hterm1 : tameK0 d α₀ * sobolevNorm B α₀ X * sobolevNorm B s (listProdMatrix d T) ≤
          (T.length : ℝ) * (tameC0 d α₀ ^ (T.length + 1) * tameK1 d α₀ s) *
            (sobolevNorm B α₀ X * S_tail) := by
        have h1 := mul_le_mul_of_nonneg_left hih
          (mul_nonneg (tameK0_pos hα₀).le (sobolevNorm_nonneg (B := B) α₀ X))
        have h2 : tameK0 d α₀ * ((T.length : ℝ) * tameC0 d α₀ ^ T.length * tameK1 d α₀ s) ≤
            (T.length : ℝ) * (tameC0 d α₀ ^ (T.length + 1) * tameK1 d α₀ s) := by
          rw [pow_succ]
          have hnn : 0 ≤ (T.length : ℝ) * tameC0 d α₀ ^ T.length * tameK1 d α₀ s :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (tameC0_pos hα₀).le _))
              (tameK1_pos hα₀ hs).le
          nlinarith
        calc
          tameK0 d α₀ * sobolevNorm B α₀ X * sobolevNorm B s (listProdMatrix d T)
              ≤ (tameK0 d α₀ * ((T.length : ℝ) * tameC0 d α₀ ^ T.length * tameK1 d α₀ s)) *
                (sobolevNorm B α₀ X * S_tail) := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_right h2 (mul_nonneg (sobolevNorm_nonneg _ _) hS_nn)
      have hterm2 : tameK1 d α₀ s * sobolevNorm B s X * sobolevNorm B α₀ (listProdMatrix d T) ≤
          (tameC0 d α₀ ^ (T.length + 1) * tameK1 d α₀ s) * (P_tail * sobolevNorm B s X) := by
        have h1 := mul_le_mul_of_nonneg_left hbase
          (mul_nonneg (tameK1_pos hα₀ hs).le (sobolevNorm_nonneg (B := B) s X))
        have hpow_le : tameC0 d α₀ ^ (T.length - 1) ≤ tameC0 d α₀ ^ (T.length + 1) :=
          pow_le_pow_right₀ hC0_gt1.le (by omega)
        calc
          tameK1 d α₀ s * sobolevNorm B s X * sobolevNorm B α₀ (listProdMatrix d T)
              ≤ tameC0 d α₀ ^ (T.length - 1) * (tameK1 d α₀ s * (P_tail * sobolevNorm B s X)) := by
            linarith
          _ ≤ tameC0 d α₀ ^ (T.length + 1) * (tameK1 d α₀ s * (P_tail * sobolevNorm B s X)) :=
            mul_le_mul_of_nonneg_right hpow_le
              (mul_nonneg (tameK1_pos hα₀ hs).le (mul_nonneg hP_nn (sobolevNorm_nonneg _ _)))
          _ = _ := by ring
      rw [hsum_split]; simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      have hA_nn : 0 ≤ P_tail * sobolevNorm B s X := mul_nonneg hP_nn (sobolevNorm_nonneg _ _)
      have hB_nn : 0 ≤ sobolevNorm B α₀ X * S_tail := mul_nonneg (sobolevNorm_nonneg _ _) hS_nn
      have hT_nn : (0 : ℝ) ≤ (T.length : ℝ) := Nat.cast_nonneg _
      have hcombine :
          (T.length : ℝ) * (tameC0 d α₀ ^ (T.length + 1) * tameK1 d α₀ s) *
              (sobolevNorm B α₀ X * S_tail) +
            (tameC0 d α₀ ^ (T.length + 1) * tameK1 d α₀ s) * (P_tail * sobolevNorm B s X) ≤
          ((T.length : ℝ) + 1) * (tameC0 d α₀ ^ (T.length + 1) * tameK1 d α₀ s) *
              (P_tail * sobolevNorm B s X + sobolevNorm B α₀ X * S_tail) := by
        have hx1 : 0 ≤ (tameC0 d α₀ ^ (T.length + 1) * tameK1 d α₀ s) *
            ((T.length : ℝ) * (P_tail * sobolevNorm B s X) + sobolevNorm B α₀ X * S_tail) :=
          mul_nonneg hCpowK1_nn (add_nonneg (mul_nonneg hT_nn hA_nn) hB_nn)
        linarith
      calc
        sobolevNorm B s (listProdMatrix d (X :: T))
            ≤ tameK0 d α₀ * sobolevNorm B α₀ X * sobolevNorm B s (listProdMatrix d T) +
                tameK1 d α₀ s * sobolevNorm B s X * sobolevNorm B α₀ (listProdMatrix d T) := htame
        _ ≤ _ := (add_le_add hterm1 hterm2).trans (by linarith)

/-- Base Sobolev norm bound for matrix powers `n ≥ 1`:
`‖X^n‖_{α₀} ≤ C₀^{n - 1} * ‖X‖_{α₀}^n`. -/
theorem sobolevNorm_powMatrix_base {α₀ : ℝ} {X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hX : MemSobolev B α₀ X) {n : ℕ} (hn : 1 ≤ n) :
    sobolevNorm B α₀ (powMatrix d X n) ≤
      tameC0 d α₀ ^ (n - 1) * sobolevNorm B α₀ X ^ n := by
  rw [powMatrix_def]
  have hne : List.replicate n X ≠ [] := by rw [ne_eq, List.replicate_eq_nil_iff]; omega
  have h := sobolevNorm_listProdMatrix_base hα₀ hne
    (fun Y hY ↦ (List.eq_of_mem_replicate hY) ▸ hX)
  simpa only [List.length_replicate, List.map_replicate, List.prod_replicate] using h

/-- High-regularity tame bound for matrix powers `n ≥ 1`:
`‖X^n‖_s ≤ n^2 * C₀^n * K₁(s) * ‖X‖_{α₀}^{n - 1} * ‖X‖_s`. -/
theorem sobolevNorm_powMatrix_le {α₀ s : ℝ} {X : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hα₀s : α₀ ≤ s) (hX : MemSobolev B s X) {n : ℕ} (hn : 1 ≤ n) :
    sobolevNorm B s (powMatrix d X n) ≤
      (n : ℝ) ^ 2 * tameC0 d α₀ ^ n * tameK1 d α₀ s *
        sobolevNorm B α₀ X ^ (n - 1) * sobolevNorm B s X := by
  rw [powMatrix_def]
  have hne : List.replicate n X ≠ [] := by rw [ne_eq, List.replicate_eq_nil_iff]; omega
  have h := sobolevNorm_listProdMatrix_le hα₀ hα₀s hne
    (fun Y hY ↦ (List.eq_of_mem_replicate hY) ▸ hX)
  have hsum :
      (∑ i : Fin (List.replicate n X).length,
        (∏ j ∈ Finset.univ.erase i, sobolevNorm B α₀ ((List.replicate n X).get j)) *
          sobolevNorm B s ((List.replicate n X).get i)) =
      (n : ℝ) * (sobolevNorm B α₀ X ^ (n - 1) * sobolevNorm B s X) := by
    have hterm : ∀ i : Fin (List.replicate n X).length,
        (∏ j ∈ Finset.univ.erase i, sobolevNorm B α₀ ((List.replicate n X).get j)) *
          sobolevNorm B s ((List.replicate n X).get i) =
        sobolevNorm B α₀ X ^ (n - 1) * sobolevNorm B s X := fun i ↦ by
      simp only [List.get_eq_getElem, List.getElem_replicate, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        List.length_replicate]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, List.length_replicate, nsmul_eq_mul]
  rw [hsum, List.length_replicate] at h; linarith

/-- Convenient 3-factor tame estimate for `‖(XY)Z‖_s` on `ℳ^s` (`d / 2 < α₀ ≤ s`). -/
theorem sobolevNorm_mulMatrix_three_le {α₀ s : ℝ} {X Y Z : (Fin d → ℤ) → (Fin d → ℤ) → ℂ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hα₀s : α₀ ≤ s) (hX : MemSobolev B s X) (hY : MemSobolev B s Y)
    (hZ : MemSobolev B s Z) :
    sobolevNorm B s (mulMatrix (mulMatrix X Y) Z) ≤
      3 * tameC0 d α₀ ^ 3 * tameK1 d α₀ s *
        (sobolevNorm B α₀ Y * sobolevNorm B α₀ Z * sobolevNorm B s X +
          sobolevNorm B α₀ X * sobolevNorm B α₀ Z * sobolevNorm B s Y +
          sobolevNorm B α₀ X * sobolevNorm B α₀ Y * sobolevNorm B s Z) := by
  have heq : mulMatrix (mulMatrix X Y) Z = listProdMatrix d [X, Y, Z] := by
    simp [mulMatrix_assoc hα₀ (hX.mono (alpha0_pos hα₀).le hα₀s)
      (hY.mono (alpha0_pos hα₀).le hα₀s) (hZ.mono (alpha0_pos hα₀).le hα₀s)]
  rw [heq]
  have h := sobolevNorm_listProdMatrix_le hα₀ hα₀s (List.cons_ne_nil X [Y, Z]) (by
    intro A hA; simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl | rfl <;> assumption)
  have hsum :
      (∑ i : Fin ([X, Y, Z] : List _).length,
        (∏ j ∈ Finset.univ.erase i, sobolevNorm B α₀ (([X, Y, Z] : List _).get j)) *
          sobolevNorm B s (([X, Y, Z] : List _).get i)) =
      sobolevNorm B α₀ Y * sobolevNorm B α₀ Z * sobolevNorm B s X +
        sobolevNorm B α₀ X * sobolevNorm B α₀ Z * sobolevNorm B s Y +
        sobolevNorm B α₀ X * sobolevNorm B α₀ Y * sobolevNorm B s Z := by
    have he0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    have he1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
    have he2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
    change (∑ i : Fin 3,
      (∏ j ∈ Finset.univ.erase i, sobolevNorm B α₀ ([X, Y, Z][j.1])) *
        sobolevNorm B s ([X, Y, Z][i.1])) = _
    rw [Fin.sum_univ_three, he0, he1, he2]; simp
  rw [hsum] at h
  have hlen : ([X, Y, Z] : List _).length = 3 := rfl
  rw [hlen] at h
  norm_num at h ⊢
  exact h

end TameProdAPI

end TameProd

end Papers.arxiv_2201_07405
end
