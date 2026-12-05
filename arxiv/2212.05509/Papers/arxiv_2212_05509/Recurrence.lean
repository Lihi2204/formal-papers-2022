module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryna Ilienko, Anastasiia Polishchuk, "On
   the convergence of Baum-Katz series for sums of linear 2-nd order autoregressive sequences of
   random variables", arXiv:2212.05509, https://arxiv.org/abs/2212.05509, DOI:
   https://doi.org/10.24144/2616-7700. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Deterministic Second-Order Linear Recurrence and Companion Matrix Bounds

Formalizes the deterministic second-order linear recurrence sequence `(u_n)`, its partial sums
`u(m) = ∑_{j=0}^m u_j`, the companion matrix `C` and projection matrix `M`, the matrix power
identity `C^s M`, the characteristic polynomial `C.charpoly` and spectral radius condition `ρ < 1`
under `-1 < b < 1 - |a|`, Koval's Frobenius norm bounds on `C^s M`, and the uniform bound
`|u(m)| ≤ L`.

## Main declarations

- `Papers.arxiv_2212_05509.ar2Rec`: deterministic 2nd-order linear recurrence `(u_n)_{n ∈ ℤ}`.
- `Papers.arxiv_2212_05509.ar2RecPartialSum`: partial sums `u(m) = ∑_{j=0}^m u_j`.
- `Papers.arxiv_2212_05509.projMatrix`, `Papers.arxiv_2212_05509.companionMatrix`,
  `Papers.arxiv_2212_05509.frobeniusNorm`: companion and projection matrices and Mathlib
  Frobenius norm.
- `Papers.arxiv_2212_05509.companionMatrix_pow_mul_projMatrix`,
  `Papers.arxiv_2212_05509.sum_companionMatrix_pow_mul_projMatrix`: matrix power identities.
- `Papers.arxiv_2212_05509.companionMatrix_charpoly`,
  `Papers.arxiv_2212_05509.charRoot₁`, `Papers.arxiv_2212_05509.charRoot₂`,
  `Papers.arxiv_2212_05509.charRoot₁_isRoot`, `Papers.arxiv_2212_05509.charRoot₂_isRoot`,
  `Papers.arxiv_2212_05509.aeval_charRoot₁_companionMatrix_charpoly`,
  `Papers.arxiv_2212_05509.aeval_charRoot₂_companionMatrix_charpoly`,
  `Papers.arxiv_2212_05509.spectralRadius`, `Papers.arxiv_2212_05509.maxRootMult`,
  `Papers.arxiv_2212_05509.spectralRadius_lt_one`: characteristic polynomial, roots, and
  stability bound.
- `Papers.arxiv_2212_05509.koval_frobeniusNorm_bounds`,
  `Papers.arxiv_2212_05509.koval_bound_zero_coeffs_counterexample`,
  `Papers.arxiv_2212_05509.double_root_partial_sum_bound_zero_lag_counterexample`,
  `Papers.arxiv_2212_05509.exists_ar2RecPartialSum_bound`: Frobenius norm asymptotics,
  intermediate-step counterexamples, and uniform partial-sum bound.

## Source correspondence

- `IlienkoPolishchuk2022.tex` (`arXiv:2212.05509`):
  - Recurrence `\eqref{uuu}` (lines 90–92): `ar2Rec`, `ar2Rec_neg_one`, `ar2Rec_zero`, `ar2Rec_rec`.
  - Partial sums (line 114): `ar2RecPartialSum`.
  - Companion and projection matrices `M`, `C` and characteristic equation (lines 151–166):
    `projMatrix`, `companionMatrix`, `companionMatrix_charpoly`, `charRoot₁`, `charRoot₂`,
    `charRoot₁_isRoot`, `charRoot₂_isRoot`, `aeval_charRoot₁_companionMatrix_charpoly`,
    `aeval_charRoot₂_companionMatrix_charpoly`, `spectralRadius`, `maxRootMult`,
    `spectralRadius_lt_one`.
  - Matrix power identities (lines 205–226): `companionMatrix_pow_mul_projMatrix`,
    `sum_companionMatrix_pow_mul_projMatrix`.
  - Koval' norm bounds & uniform bound `\eqref{inequal}` (lines 215–254):
    `koval_frobeniusNorm_bounds`, `exists_ar2RecPartialSum_bound`.

## Formalization notes

- At `(a, b) = (0, 0)` and `s = 1`, `-1 < b < 1 - |a|` holds and `ρ = 0`, yet
  `‖C^1 M‖_F = 1 > 0 = c₂ ρ^1 1^{μ - 1}`; see `koval_bound_zero_coeffs_counterexample`.
- In Case 2 (`λ₁ = λ₂`, `μ = 2`, lines 230–233 and 245–248), the intermediate bounds
  `|u(n - k)| ≤ c₂ ∑_{l=1}^{n-k} l ρ^l` and `|u(n - k)| ≤ c₂ ∑_{l=0}^{n-k} ρ^l l^{μ - 1}`
  fail at zero lag `n = k` (`m = 0`), where `|u(0)| = 1` while both right-hand sums vanish
  even for `(a, b) ≠ (0, 0)` (e.g., `a = 1/2, b = -1/16`); see
  `double_root_partial_sum_bound_zero_lag_counterexample`.
-/

public section

namespace Papers.arxiv_2212_05509

open Complex Matrix BigOperators

/-! ### Second-order linear recurrence `(u_n)` and its partial sums -/

private def ar2RecNat (a b : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a
  | n + 2 => a * ar2RecNat a b (n + 1) + b * ar2RecNat a b n

/-- Deterministic second-order linear recurrence sequence `(u_n)_{n ∈ ℤ}` defined by `u_{-1} = 0`,
`u_0 = 1`, `u_n = a u_{n-1} + b u_{n-2}` for `n ≥ 1`, and `u_n = 0` for `n < 0`. -/
def ar2Rec (a b : ℝ) (n : ℤ) : ℝ :=
  if n < 0 then 0 else ar2RecNat a b n.toNat

private lemma ar2Rec_ofNat (a b : ℝ) (n : ℕ) : ar2Rec a b n = ar2RecNat a b n := by
  simp [ar2Rec]

/-- Initial value `u_{-1} = 0`. -/
@[simp]
theorem ar2Rec_neg_one (a b : ℝ) : ar2Rec a b (-1) = 0 := by
  simp [ar2Rec]

/-- Initial value `u_0 = 1`. -/
@[simp]
theorem ar2Rec_zero (a b : ℝ) : ar2Rec a b 0 = 1 := by
  simp [ar2Rec, ar2RecNat]

/-- First term `u_1 = a`. -/
@[simp]
theorem ar2Rec_one (a b : ℝ) : ar2Rec a b 1 = a := by
  simp [ar2Rec, ar2RecNat]

/-- Recurrence relation `u_n = a u_{n-1} + b u_{n-2}` for every integer `n ≥ 1`. -/
theorem ar2Rec_rec (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ar2Rec a b n = a * ar2Rec a b ((n : ℤ) - 1) + b * ar2Rec a b ((n : ℤ) - 2) := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      rw [show ((0 + 1 : ℕ) : ℤ) - 1 = 0 from rfl,
        show ((0 + 1 : ℕ) : ℤ) - 2 = -1 from rfl]
      simp [ar2Rec, ar2RecNat]
    | succ k =>
      have hk1 : ((k + 2 : ℕ) : ℤ) - 1 = (k + 1 : ℕ) := by push_cast; ring
      have hk2 : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℕ) := by push_cast; ring
      rw [hk1, hk2, ar2Rec_ofNat, ar2Rec_ofNat, ar2Rec_ofNat]
      simp [ar2RecNat]

/-- Any sequence `u : ℤ → ℝ` satisfying `u (-1) = 0`, `u 0 = 1`, and `u n = a u_{n-1} + b u_{n-2}`
for `n ≥ 1` agrees with `ar2Rec a b` at all integers `z ≥ -1`. -/
theorem ar2Rec_unique {a b : ℝ} {u : ℤ → ℝ} (hm1 : u (-1) = 0) (h0 : u 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n → u n = a * u ((n : ℤ) - 1) + b * u ((n : ℤ) - 2)) :
    ∀ z : ℤ, -1 ≤ z → u z = ar2Rec a b z := by
  intro z hz
  cases z with
  | negSucc k =>
    have hk : k = 0 := by omega
    subst hk
    exact hm1
  | ofNat n =>
    clear hz
    change u n = ar2Rec a b n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => exact h0
      | succ m =>
        have h1 : 1 ≤ m + 1 := Nat.succ_pos m
        rw [hrec (m + 1) h1, ar2Rec_rec a b h1]
        have hz1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) := by push_cast; ring
        have hz2 : ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 := by push_cast; ring
        rw [hz1, ih m (Nat.lt_succ_self m)]
        cases m with
        | zero =>
          have hneg : ((0 : ℕ) : ℤ) - 1 = -1 := rfl
          rw [hz2, hneg, hm1, ar2Rec_neg_one]
        | succ k =>
          have hk : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℕ) := by push_cast; ring
          rw [hz2, hk, ih k (by omega)]

/-- Partial sum `u(m) = ∑_{j=0}^m u_j` of the recurrence sequence `(u_j)`. -/
def ar2RecPartialSum (a b : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), ar2Rec a b j

/-- Unfolding lemma for `ar2RecPartialSum`. -/
theorem ar2RecPartialSum_def (a b : ℝ) (m : ℕ) :
    ar2RecPartialSum a b m = ∑ j ∈ Finset.range (m + 1), ar2Rec a b j := by
  simp [ar2RecPartialSum]

@[simp]
theorem ar2RecPartialSum_zero (a b : ℝ) : ar2RecPartialSum a b 0 = 1 := by
  simp [ar2RecPartialSum_def]

@[simp]
theorem ar2RecPartialSum_succ (a b : ℝ) (m : ℕ) :
    ar2RecPartialSum a b (m + 1) = ar2RecPartialSum a b m + ar2Rec a b (m + 1) := by
  simp [ar2RecPartialSum_def, Finset.sum_range_succ]

/-! ### Companion and projection matrices and Frobenius norm -/

/-- Projection matrix `M = diag(1, 0)` in `M_2(ℝ)`. -/
def projMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Companion (Frobenius) matrix `C = [[a, b], [1, 0]]` in `M_2(ℝ)`. -/
def companionMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a else b)
    else (if j = 0 then 1 else 0)

/-- Frobenius (Hilbert–Schmidt) norm `‖A‖_F = (∑_{i,j} A_{ij}^2)^{1/2}` on `2 × 2` real matrices,
defined via Mathlib's canonical `Matrix.frobeniusNormedAddCommGroup`. -/
noncomputable def frobeniusNorm (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  @norm _ Matrix.frobeniusNormedAddCommGroup.toNorm A

/-- Unfolding lemma for `frobeniusNorm`. -/
theorem frobeniusNorm_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    frobeniusNorm A = Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, (A i j) ^ 2) := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℝ)
  change ‖A‖ = _
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]

/-- `frobeniusNorm` is always nonnegative. -/
theorem frobeniusNorm_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ frobeniusNorm A := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℝ)
  exact norm_nonneg A

/-- Frobenius norm of a first-column matrix `[[x, 0], [y, 0]]` equals `√(x^2 + y^2)`. -/
theorem frobeniusNorm_firstCol (x y : ℝ) :
    frobeniusNorm (Matrix.of fun i j : Fin 2 ↦
      if j = 0 then (if i = 0 then x else y) else 0) = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [frobeniusNorm_def]
  congr 1
  simp [Fin.sum_univ_two]

/-- Triangle inequality for the Frobenius norm on `2 × 2` real matrices. -/
theorem frobeniusNorm_add_le (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℝ)
  exact norm_add_le A B

/-- Triangle inequality for finite sums of `2 × 2` real matrices under `frobeniusNorm`. -/
theorem frobeniusNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin 2) (Fin 2) ℝ) :
    frobeniusNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, frobeniusNorm (f i) := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℝ)
  exact norm_sum_le s f

/-- Explicit matrix power identity `C^s M = [[u_s, 0], [u_{s-1}, 0]]` for every `s ≥ 1`. -/
theorem companionMatrix_pow_mul_projMatrix (a b : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    companionMatrix a b ^ s * projMatrix =
      Matrix.of fun i j : Fin 2 ↦
        if j = 0 then (if i = 0 then ar2Rec a b s else ar2Rec a b ((s : ℤ) - 1)) else 0 := by
  induction s, hs using Nat.le_induction with
  | base =>
    ext i j; revert i j
    rw [Fin.forall_fin_two]
    simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp [companionMatrix, projMatrix, Matrix.mul_apply]
  | succ k hk ih =>
    rw [pow_succ', Matrix.mul_assoc, ih]
    have hrec := ar2Rec_rec a b (by omega : 1 ≤ k + 1)
    have hz1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℕ) := by push_cast; ring
    have hz2 : ((k + 1 : ℕ) : ℤ) - 2 = (k : ℤ) - 1 := by push_cast; ring
    rw [hz1, hz2] at hrec
    push_cast at hrec
    ext i j; revert i j
    rw [Fin.forall_fin_two]
    simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp [companionMatrix, Matrix.mul_apply, Fin.sum_univ_two, hrec]
    · simp [companionMatrix, Matrix.mul_apply]
    · simp [companionMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [companionMatrix, Matrix.mul_apply]

/-- Partial sum matrix identity `(∑_{l=0}^m C^l) M = [[u(m), 0], [u(m-1), 0]]` for `m ≥ 1`. -/
theorem sum_companionMatrix_pow_mul_projMatrix (a b : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (∑ l ∈ Finset.range (m + 1), companionMatrix a b ^ l) * projMatrix =
      Matrix.of fun i j : Fin 2 ↦
        if j = 0 then
          (if i = 0 then ar2RecPartialSum a b m else ar2RecPartialSum a b (m - 1))
        else 0 := by
  rw [Finset.sum_mul, Finset.sum_range_succ']
  simp only [pow_zero, one_mul]
  ext i j; revert i j
  rw [Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.add_apply, Matrix.sum_apply, Matrix.of_apply]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hterm : ∀ x ∈ Finset.range m,
        (companionMatrix a b ^ (x + 1) * projMatrix) 0 0 = ar2Rec a b (x + 1 : ℕ) := fun x _ ↦ by
      rw [companionMatrix_pow_mul_projMatrix a b (Nat.succ_pos x)]
      simp
    have hp0 : projMatrix 0 0 = 1 := by simp [projMatrix]
    rw [Finset.sum_congr rfl hterm, hp0]
    simp only [ar2RecPartialSum_def, Finset.sum_range_succ', ar2Rec_zero, Nat.cast_zero,
      ↓reduceIte]
  · have hterm : ∀ x ∈ Finset.range m,
        (companionMatrix a b ^ (x + 1) * projMatrix) 0 1 = 0 := fun x _ ↦ by
      rw [companionMatrix_pow_mul_projMatrix a b (Nat.succ_pos x)]
      simp
    have hp0 : projMatrix 0 1 = 0 := by simp [projMatrix]
    rw [Finset.sum_congr rfl hterm, hp0]
    simp
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hterm : ∀ x ∈ Finset.range (k + 1),
        (companionMatrix a b ^ (x + 1) * projMatrix) 1 0 = ar2Rec a b (x : ℕ) := fun x _ ↦ by
      rw [companionMatrix_pow_mul_projMatrix a b (Nat.succ_pos x)]
      simp
    have hp0 : projMatrix 1 0 = 0 := by simp [projMatrix]
    rw [Finset.sum_congr rfl hterm, hp0]
    simp [ar2RecPartialSum_def]
  · have hterm : ∀ x ∈ Finset.range m,
        (companionMatrix a b ^ (x + 1) * projMatrix) 1 1 = 0 := fun x _ ↦ by
      rw [companionMatrix_pow_mul_projMatrix a b (Nat.succ_pos x)]
      simp
    have hp0 : projMatrix 1 1 = 0 := by simp [projMatrix]
    rw [Finset.sum_congr rfl hterm, hp0]
    simp

/-! ### Characteristic equation, spectral radius, and closed-form solutions -/

/-- Discriminant `a^2 + 4b` of the characteristic polynomial `λ^2 - aλ - b`. -/
def charDiscr (a b : ℝ) : ℝ := a ^ 2 + 4 * b

private noncomputable def complexDiscrSqrt (d : ℝ) : ℂ :=
  if 0 ≤ d then (Real.sqrt d : ℂ) else Complex.I * (Real.sqrt (-d) : ℂ)

private lemma complexDiscrSqrt_sq (d : ℝ) : complexDiscrSqrt d ^ 2 = (d : ℂ) := by
  unfold complexDiscrSqrt
  split_ifs with hd
  · rw [← Complex.ofReal_pow, Real.sq_sqrt hd]
  · push Not at hd
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    simp

/-- First complex root `(a + √(a^2 + 4b)) / 2` of `λ^2 - aλ - b = 0`. -/
noncomputable def charRoot₁ (a b : ℝ) : ℂ :=
  ((a : ℂ) + complexDiscrSqrt (charDiscr a b)) / 2

/-- Second complex root `(a - √(a^2 + 4b)) / 2` of `λ^2 - aλ - b = 0`. -/
noncomputable def charRoot₂ (a b : ℝ) : ℂ :=
  ((a : ℂ) - complexDiscrSqrt (charDiscr a b)) / 2

/-- Spectral radius `ρ = max(|λ₁|, |λ₂|)` of the companion matrix `C`. -/
noncomputable def spectralRadius (a b : ℝ) : ℝ :=
  max ‖charRoot₁ a b‖ ‖charRoot₂ a b‖

/-- Maximal multiplicity `μ ∈ {1, 2}` among roots achieving the spectral radius. -/
noncomputable def maxRootMult (a b : ℝ) : ℕ :=
  if charRoot₁ a b = charRoot₂ a b then 2 else 1

private lemma charRoot₁_add_charRoot₂ (a b : ℝ) : charRoot₁ a b + charRoot₂ a b = (a : ℂ) := by
  simp only [charRoot₁, charRoot₂]; ring

private lemma charRoot₁_mul_charRoot₂ (a b : ℝ) : charRoot₁ a b * charRoot₂ a b = -(b : ℂ) := by
  have hsq : complexDiscrSqrt (charDiscr a b) ^ 2 = (charDiscr a b : ℂ) :=
    complexDiscrSqrt_sq _
  simp only [charRoot₁, charRoot₂]
  calc (((a : ℂ) + complexDiscrSqrt (charDiscr a b)) / 2) *
          (((a : ℂ) - complexDiscrSqrt (charDiscr a b)) / 2)
      = ((a : ℂ) ^ 2 - complexDiscrSqrt (charDiscr a b) ^ 2) / 4 := by ring
    _ = ((a : ℂ) ^ 2 - (charDiscr a b : ℂ)) / 4 := by rw [hsq]
    _ = -(b : ℂ) := by simp only [charDiscr, Complex.ofReal_add, Complex.ofReal_pow,
        Complex.ofReal_mul, Complex.ofReal_ofNat]; ring

/-- Characteristic polynomial of `companionMatrix a b` is `X^2 - a X - b`. -/
theorem companionMatrix_charpoly (a b : ℝ) :
    (companionMatrix a b).charpoly =
      Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X - Polynomial.C b := by
  rw [Matrix.charpoly_fin_two]
  have htr : (companionMatrix a b).trace = a := by
    simp [Matrix.trace, Fin.sum_univ_two, companionMatrix]
  have hdet : (companionMatrix a b).det = -b := by
    simp [Matrix.det_fin_two, companionMatrix]
  rw [htr, hdet, map_neg]
  ring

/-- `charRoot₁ a b` is a root of the characteristic polynomial `λ^2 - a λ - b`. -/
theorem charRoot₁_isRoot (a b : ℝ) :
    (charRoot₁ a b) ^ 2 - (a : ℂ) * charRoot₁ a b - (b : ℂ) = 0 := by
  have hsum := charRoot₁_add_charRoot₂ a b
  have hprod := charRoot₁_mul_charRoot₂ a b
  calc (charRoot₁ a b) ^ 2 - (a : ℂ) * charRoot₁ a b - (b : ℂ)
      = (charRoot₁ a b) ^ 2 - (charRoot₁ a b + charRoot₂ a b) * charRoot₁ a b +
          charRoot₁ a b * charRoot₂ a b := by rw [hsum, hprod]; ring
    _ = 0 := by ring

/-- `charRoot₂ a b` is a root of the characteristic polynomial `λ^2 - a λ - b`. -/
theorem charRoot₂_isRoot (a b : ℝ) :
    (charRoot₂ a b) ^ 2 - (a : ℂ) * charRoot₂ a b - (b : ℂ) = 0 := by
  have hsum := charRoot₁_add_charRoot₂ a b
  have hprod := charRoot₁_mul_charRoot₂ a b
  calc (charRoot₂ a b) ^ 2 - (a : ℂ) * charRoot₂ a b - (b : ℂ)
      = (charRoot₂ a b) ^ 2 - (charRoot₁ a b + charRoot₂ a b) * charRoot₂ a b +
          charRoot₁ a b * charRoot₂ a b := by rw [hsum, hprod]; ring
    _ = 0 := by ring

/-- `charRoot₁ a b` is a complex root of `(companionMatrix a b).charpoly`. -/
theorem aeval_charRoot₁_companionMatrix_charpoly (a b : ℝ) :
    Polynomial.aeval (charRoot₁ a b) (companionMatrix a b).charpoly = 0 := by
  rw [companionMatrix_charpoly]
  simpa [map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] using
    charRoot₁_isRoot a b

/-- `charRoot₂ a b` is a complex root of `(companionMatrix a b).charpoly`. -/
theorem aeval_charRoot₂_companionMatrix_charpoly (a b : ℝ) :
    Polynomial.aeval (charRoot₂ a b) (companionMatrix a b).charpoly = 0 := by
  rw [companionMatrix_charpoly]
  simpa [map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] using
    charRoot₂_isRoot a b

private lemma charRoot₁_eq_charRoot₂_iff (a b : ℝ) :
    charRoot₁ a b = charRoot₂ a b ↔ charDiscr a b = 0 := by
  constructor
  · intro h
    have hdiff : charRoot₁ a b - charRoot₂ a b = 0 := sub_eq_zero.mpr h
    have hsqrt : complexDiscrSqrt (charDiscr a b) = 0 := by
      simp only [charRoot₁, charRoot₂] at hdiff
      linear_combination hdiff
    have hsq := congr_arg (fun z : ℂ ↦ z ^ 2) hsqrt
    rw [complexDiscrSqrt_sq] at hsq
    simpa using hsq
  · intro hd
    simp [charRoot₁, charRoot₂, hd, complexDiscrSqrt]

/-- Under `-1 < b < 1 - |a|`, both characteristic roots lie strictly inside the open unit disk,
so `spectralRadius a b < 1`. -/
theorem spectralRadius_lt_one {a b : ℝ} (hb1 : -1 < b) (hb2 : b < 1 - |a|) :
    spectralRadius a b < 1 := by
  by_cases hd : charDiscr a b ≤ 0
  · set d : ℝ := -charDiscr a b
    have hd0 : 0 ≤ d := by linarith
    have hsqrt : complexDiscrSqrt (charDiscr a b) = Complex.I * (Real.sqrt d : ℂ) := by
      by_cases hd_eq : charDiscr a b = 0
      · have hd_z : d = 0 := by simp [d, hd_eq]
        simp [complexDiscrSqrt, hd_eq, hd_z]
      · have hd_lt : ¬ 0 ≤ charDiscr a b := not_le.mpr (lt_of_le_of_ne hd hd_eq)
        simp [complexDiscrSqrt, hd_lt, d]
    have hnorm₁ : ‖charRoot₁ a b‖ ^ 2 = -b := by
      have hre : (charRoot₁ a b).re = a / 2 := by
        simp [charRoot₁, hsqrt]
      have him : (charRoot₁ a b).im = Real.sqrt d / 2 := by
        simp [charRoot₁, hsqrt]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him, ← sq, ← sq, div_pow, div_pow,
        Real.sq_sqrt hd0]
      simp only [d, charDiscr]; ring
    have hnorm₂ : ‖charRoot₂ a b‖ ^ 2 = -b := by
      have hre : (charRoot₂ a b).re = a / 2 := by
        simp [charRoot₂, hsqrt]
      have him : (charRoot₂ a b).im = -Real.sqrt d / 2 := by
        simp [charRoot₂, hsqrt]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him, ← sq, ← sq, div_pow, div_pow, neg_sq,
        Real.sq_sqrt hd0]
      simp only [d, charDiscr]; ring
    have hlt₁ : ‖charRoot₁ a b‖ < 1 := by
      nlinarith [norm_nonneg (charRoot₁ a b)]
    have hlt₂ : ‖charRoot₂ a b‖ < 1 := by
      nlinarith [norm_nonneg (charRoot₂ a b)]
    exact max_lt hlt₁ hlt₂
  · push Not at hd
    have hsqrt : complexDiscrSqrt (charDiscr a b) = (Real.sqrt (charDiscr a b) : ℂ) := by
      simp [complexDiscrSqrt, hd.le]
    have habs : |a| < 2 := by
      have := abs_nonneg a
      linarith
    have ha_pos : 0 < 2 + a := by linarith [neg_abs_le a]
    have ha_neg : 0 < 2 - a := by linarith [le_abs_self a]
    have hba1 : b < 1 - a := by linarith [le_abs_self a]
    have hba2 : b < 1 + a := by linarith [neg_abs_le a]
    have hsq1 : charDiscr a b < (2 - a) ^ 2 := by
      simp only [charDiscr]; nlinarith
    have hsq2 : charDiscr a b < (2 + a) ^ 2 := by
      simp only [charDiscr]; nlinarith
    have hs1 : Real.sqrt (charDiscr a b) < 2 - a := by
      rw [← Real.sqrt_sq ha_neg.le]
      exact Real.sqrt_lt_sqrt hd.le hsq1
    have hs2 : Real.sqrt (charDiscr a b) < 2 + a := by
      rw [← Real.sqrt_sq ha_pos.le]
      exact Real.sqrt_lt_sqrt hd.le hsq2
    have h1eq : charRoot₁ a b = (((a + Real.sqrt (charDiscr a b)) / 2 : ℝ) : ℂ) := by
      simp [charRoot₁, hsqrt]
    have h2eq : charRoot₂ a b = (((a - Real.sqrt (charDiscr a b)) / 2 : ℝ) : ℂ) := by
      simp [charRoot₂, hsqrt]
    have hs_nn : 0 ≤ Real.sqrt (charDiscr a b) := Real.sqrt_nonneg _
    have hlt₁ : ‖charRoot₁ a b‖ < 1 := by
      rw [h1eq, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    have hlt₂ : ‖charRoot₂ a b‖ < 1 := by
      rw [h2eq, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    exact max_lt hlt₁ hlt₂

/-- Closed-form Binet formula `u_n = (λ₁^{n+1} - λ₂^{n+1}) / (λ₁ - λ₂)` when `λ₁ ≠ λ₂`. -/
theorem ar2Rec_eq_distinct_roots {a b : ℝ} (hne : charRoot₁ a b ≠ charRoot₂ a b) (n : ℕ) :
    (ar2Rec a b n : ℂ) =
      (charRoot₁ a b ^ (n + 1) - charRoot₂ a b ^ (n + 1)) / (charRoot₁ a b - charRoot₂ a b) := by
  have hsub : charRoot₁ a b - charRoot₂ a b ≠ 0 := sub_ne_zero.mpr hne
  have hsum := charRoot₁_add_charRoot₂ a b
  have hprod := charRoot₁_mul_charRoot₂ a b
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simp only [Nat.cast_zero, ar2Rec_zero, Complex.ofReal_one, zero_add, pow_one]
      exact (div_self hsub).symm
    | succ m =>
      cases m with
      | zero =>
        simp only [zero_add, Nat.cast_one, ar2Rec_one, one_add_one_eq_two]
        have hdiff : charRoot₁ a b ^ 2 - charRoot₂ a b ^ 2 =
            (charRoot₁ a b + charRoot₂ a b) * (charRoot₁ a b - charRoot₂ a b) := by ring
        rw [hdiff, hsum, mul_div_cancel_right₀ _ hsub]
      | succ k =>
        have hrec := ar2Rec_rec a b (show 1 ≤ k + 2 by omega)
        have hz1 : ((k + 2 : ℕ) : ℤ) - 1 = (k + 1 : ℕ) := by push_cast; ring
        have hz2 : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℕ) := by push_cast; ring
        rw [hz1, hz2] at hrec
        rw [hrec, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
          ih (k + 1) (Nat.lt_succ_self _), ih k (by omega), ← hsum,
          show (b : ℂ) = -(charRoot₁ a b * charRoot₂ a b) by rw [hprod]; ring]
        field_simp [hsub]
        ring

/-- Closed-form double-root formula `u_n = (n + 1) λ₁^n` when `λ₁ = λ₂`. -/
theorem ar2Rec_eq_double_root {a b : ℝ} (heq : charRoot₁ a b = charRoot₂ a b) (n : ℕ) :
    (ar2Rec a b n : ℂ) = ((n + 1 : ℕ) : ℂ) * charRoot₁ a b ^ n := by
  have hsum : 2 * charRoot₁ a b = (a : ℂ) := by
    calc 2 * charRoot₁ a b = charRoot₁ a b + charRoot₂ a b := by rw [← heq]; ring
      _ = (a : ℂ) := charRoot₁_add_charRoot₂ a b
  have hprod : charRoot₁ a b ^ 2 = -(b : ℂ) := by
    calc charRoot₁ a b ^ 2 = charRoot₁ a b * charRoot₂ a b := by rw [← heq, sq]
      _ = -(b : ℂ) := charRoot₁_mul_charRoot₂ a b
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      cases m with
      | zero =>
        simp only [zero_add, Nat.cast_one, ar2Rec_one, one_add_one_eq_two, pow_one]
        exact hsum.symm
      | succ k =>
        have hrec := ar2Rec_rec a b (show 1 ≤ k + 2 by omega)
        have hz1 : ((k + 2 : ℕ) : ℤ) - 1 = (k + 1 : ℕ) := by push_cast; ring
        have hz2 : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℕ) := by push_cast; ring
        rw [hz1, hz2] at hrec
        rw [hrec, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
          ih (k + 1) (Nat.lt_succ_self _), ih k (by omega), ← hsum,
          show (b : ℂ) = -(charRoot₁ a b ^ 2) by rw [hprod]; ring]
        push_cast
        ring

/-! ### Koval' matrix norm bounds and uniform bound on `u(m)` -/

/-- Counterexample showing Koval's upper bound `‖C^s M‖_F ≤ c₂ ρ^s s^{μ - 1}` at `s = 1` fails
when `(a, b) = (0, 0)`, even though `-1 < b < 1 - |a|` holds. -/
theorem koval_bound_zero_coeffs_counterexample :
    -1 < (0 : ℝ) ∧ (0 : ℝ) < 1 - |(0 : ℝ)| ∧
      ∀ c₂ : ℝ, c₂ * (spectralRadius 0 0) ^ 1 * ((1 : ℝ) ^ (maxRootMult 0 0 - 1)) <
        frobeniusNorm (companionMatrix 0 0 ^ 1 * projMatrix) := by
  refine ⟨by norm_num, by norm_num, fun c₂ ↦ ?_⟩
  have hr : spectralRadius 0 0 = 0 := by
    simp [spectralRadius, charRoot₁, charRoot₂, charDiscr, complexDiscrSqrt]
  rw [hr, pow_one, mul_zero, zero_mul]
  rw [companionMatrix_pow_mul_projMatrix 0 0 le_rfl, frobeniusNorm_firstCol]
  have hz : ((1 : ℕ) : ℤ) - 1 = 0 := rfl
  have h1 : ((1 : ℕ) : ℤ) = 1 := rfl
  rw [hz, h1, ar2Rec_one, ar2Rec_zero]
  norm_num

/-- Koval's asymptotic lower and upper Frobenius norm bounds
`c₁ ρ^s s^{μ - 1} ≤ ‖C^s M‖_F ≤ c₂ ρ^s s^{μ - 1}` for all `s ≥ 1` whenever `(a, b) ≠ (0, 0)`. -/
theorem koval_frobeniusNorm_bounds {a b : ℝ} (hab : (a, b) ≠ (0, 0)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ ∀ s : ℕ, 1 ≤ s →
      c₁ * (spectralRadius a b) ^ s * (s : ℝ) ^ (maxRootMult a b - 1) ≤
        frobeniusNorm (companionMatrix a b ^ s * projMatrix) ∧
      frobeniusNorm (companionMatrix a b ^ s * projMatrix) ≤
        c₂ * (spectralRadius a b) ^ s * (s : ℝ) ^ (maxRootMult a b - 1) := by
  by_cases heq : charRoot₁ a b = charRoot₂ a b
  · have ha_ne : a ≠ 0 := by
      intro ha0
      have hd0 : charDiscr a b = 0 := (charRoot₁_eq_charRoot₂_iff a b).mp heq
      have hb0 : b = 0 := by simp [charDiscr, ha0] at hd0; linarith
      exact hab (Prod.ext ha0 hb0)
    have hρ_eq : spectralRadius a b = |a| / 2 := by
      have hd0 : charDiscr a b = 0 := (charRoot₁_eq_charRoot₂_iff a b).mp heq
      have hr1 : charRoot₁ a b = ((a / 2 : ℝ) : ℂ) := by
        simp [charRoot₁, hd0, complexDiscrSqrt]
      simp [spectralRadius, ← heq, hr1, Complex.norm_real, Real.norm_eq_abs]
    have hρ_pos : 0 < spectralRadius a b := by
      rw [hρ_eq]; positivity
    have hμ : maxRootMult a b = 2 := by simp [maxRootMult, heq]
    set ρ := spectralRadius a b
    refine ⟨min (1 / 2) (1 / (2 * ρ)), max 2 (2 + 2 / ρ), by positivity, ?_, fun s hs ↦ ?_⟩
    · have hmin : min (1 / 2) (1 / (2 * ρ)) ≤ 1 / 2 := min_le_left _ _
      have hmax : (2 : ℝ) ≤ max 2 (2 + 2 / ρ) := le_max_left _ _
      linarith
    · rw [companionMatrix_pow_mul_projMatrix a b hs, frobeniusNorm_firstCol, hμ]
      simp only [Nat.reduceSub, pow_one]
      have hz : ((s : ℕ) : ℤ) - 1 = (s - 1 : ℕ) := by omega
      have hus : |ar2Rec a b s| = (s + 1 : ℝ) * ρ ^ s := by
        have h1 := congr_arg norm (ar2Rec_eq_double_root heq s)
        simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow,
          Complex.norm_natCast] at h1
        have hn1 : ‖charRoot₁ a b‖ = ρ := by simp [ρ, spectralRadius, ← heq]
        rw [hn1, Nat.cast_add, Nat.cast_one] at h1
        exact h1
      have hus1 : |ar2Rec a b (s - 1 : ℕ)| = (s : ℝ) * ρ ^ (s - 1) := by
        have h1 := congr_arg norm (ar2Rec_eq_double_root heq (s - 1))
        simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow,
          Complex.norm_natCast] at h1
        have hsub_add : s - 1 + 1 = s := Nat.sub_add_cancel hs
        have hn1 : ‖charRoot₁ a b‖ = ρ := by simp [ρ, spectralRadius, ← heq]
        rw [hn1, hsub_add] at h1
        exact h1
      rw [hz]
      have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
      have hρ_pow : ρ ^ (s - 1) = ρ ^ s / ρ := by
        have : s = (s - 1) + 1 := (Nat.sub_add_cancel hs).symm
        conv_rhs => rw [this, pow_succ]
        field_simp [hρ_pos.ne']
      constructor
      · have hlow1 : |ar2Rec a b s| ≤
            Real.sqrt (ar2Rec a b s ^ 2 + ar2Rec a b (s - 1 : ℕ) ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
        calc min (1 / 2) (1 / (2 * ρ)) * ρ ^ s * (s : ℝ)
            ≤ (1 / 2) * ρ ^ s * (s : ℝ) := by gcongr; exact min_le_left _ _
          _ ≤ (s + 1 : ℝ) * ρ ^ s := by nlinarith [pow_pos hρ_pos s]
          _ = |ar2Rec a b s| := hus.symm
          _ ≤ Real.sqrt (ar2Rec a b s ^ 2 + ar2Rec a b (s - 1 : ℕ) ^ 2) := hlow1
      · have hup : Real.sqrt (ar2Rec a b s ^ 2 + ar2Rec a b (s - 1 : ℕ) ^ 2) ≤
            |ar2Rec a b s| + |ar2Rec a b (s - 1 : ℕ)| := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ |ar2Rec a b s| + |ar2Rec a b (s - 1 : ℕ)|)]
          refine Real.sqrt_le_sqrt ?_
          rw [add_sq, sq_abs, sq_abs]
          linarith [mul_nonneg (abs_nonneg (ar2Rec a b s)) (abs_nonneg (ar2Rec a b (s - 1 : ℕ)))]
        have hsum_le : |ar2Rec a b s| + |ar2Rec a b (s - 1 : ℕ)| ≤
            max 2 (2 + 2 / ρ) * ρ ^ s * (s : ℝ) := by
          rw [hus, hus1, hρ_pow]
          have hs_ge1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
          have h1 : (s + 1 : ℝ) ≤ 2 * (s : ℝ) := by linarith
          have h2 : (s : ℝ) * (ρ ^ s / ρ) = (1 / ρ) * ρ ^ s * (s : ℝ) := by ring
          have h12_div : 1 / ρ ≤ 2 / ρ := div_le_div_of_nonneg_right (by norm_num) hρ_pos.le
          have h3 : (2 + 1 / ρ) ≤ max 2 (2 + 2 / ρ) :=
            le_trans (by linarith) (le_max_right _ _)
          calc (s + 1 : ℝ) * ρ ^ s + (s : ℝ) * (ρ ^ s / ρ)
              ≤ (2 * (s : ℝ)) * ρ ^ s + (1 / ρ) * ρ ^ s * (s : ℝ) := by
                nlinarith [pow_pos hρ_pos s]
            _ = (2 + 1 / ρ) * ρ ^ s * (s : ℝ) := by ring
            _ ≤ max 2 (2 + 2 / ρ) * ρ ^ s * (s : ℝ) := by gcongr
        exact hup.trans hsum_le
  · have hμ : maxRootMult a b = 1 := by simp [maxRootMult, heq]
    set ρ := spectralRadius a b
    have hρ_pos : 0 < ρ := by
      by_contra hle
      push Not at hle
      have h0 : ρ = 0 := le_antisymm hle (le_max_of_le_left (norm_nonneg _))
      have h1 : charRoot₁ a b = 0 := norm_le_zero_iff.mp (h0 ▸ le_max_left _ _)
      have h2 : charRoot₂ a b = 0 := norm_le_zero_iff.mp (h0 ▸ le_max_right _ _)
      exact heq (h1.trans h2.symm)
    have hsub_pos : 0 < ‖charRoot₁ a b - charRoot₂ a b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    set δ := ‖charRoot₁ a b - charRoot₂ a b‖
    have h_ident₁ : ∀ k : ℕ,
        (ar2Rec a b ((k + 1 : ℕ) : ℤ) : ℂ) - charRoot₂ a b * (ar2Rec a b (k : ℕ) : ℂ) =
          charRoot₁ a b ^ (k + 1) := by
      intro k
      rw [ar2Rec_eq_distinct_roots heq (k + 1), ar2Rec_eq_distinct_roots heq k]
      have hsub : charRoot₁ a b - charRoot₂ a b ≠ 0 := sub_ne_zero.mpr heq
      field_simp [hsub]; ring
    have h_ident₂ : ∀ k : ℕ,
        (ar2Rec a b ((k + 1 : ℕ) : ℤ) : ℂ) - charRoot₁ a b * (ar2Rec a b (k : ℕ) : ℂ) =
          charRoot₂ a b ^ (k + 1) := by
      intro k
      rw [ar2Rec_eq_distinct_roots heq (k + 1), ar2Rec_eq_distinct_roots heq k]
      have hsub : charRoot₁ a b - charRoot₂ a b ≠ 0 := sub_ne_zero.mpr heq
      field_simp [hsub]; ring
    set c₁ : ℝ := 1 / (2 * (1 + ρ))
    set c₂ : ℝ := max (c₁ + 1) (2 * (ρ + 1) / δ)
    refine ⟨c₁, c₂, by positivity, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun s hs ↦ ?_⟩
    rw [companionMatrix_pow_mul_projMatrix a b hs, frobeniusNorm_firstCol, hμ]
    simp only [Nat.sub_self, pow_zero, mul_one]
    have hz : ((s : ℕ) : ℤ) - 1 = (s - 1 : ℕ) := by omega
    rw [hz]
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hu_bound : ∀ m : ℕ, |ar2Rec a b m| ≤ 2 * ρ ^ (m + 1) / δ := by
      intro m
      have h1 := congr_arg norm (ar2Rec_eq_distinct_roots heq m)
      simp only [Complex.norm_real, Real.norm_eq_abs, norm_div] at h1
      rw [h1, div_le_div_iff_of_pos_right hsub_pos]
      calc ‖charRoot₁ a b ^ (m + 1) - charRoot₂ a b ^ (m + 1)‖
          ≤ ‖charRoot₁ a b ^ (m + 1)‖ + ‖charRoot₂ a b ^ (m + 1)‖ := norm_sub_le _ _
        _ = ‖charRoot₁ a b‖ ^ (m + 1) + ‖charRoot₂ a b‖ ^ (m + 1) := by simp
        _ ≤ ρ ^ (m + 1) + ρ ^ (m + 1) :=
            add_le_add (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)
              (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
        _ = 2 * ρ ^ (m + 1) := (two_mul _).symm
    constructor
    · have h1 : ρ ^ (k + 1) ≤ |ar2Rec a b (k + 1)| + ρ * |ar2Rec a b k| := by
        rcases le_total ‖charRoot₁ a b‖ ‖charRoot₂ a b‖ with hle | hge
        · have hρ2 : ρ = ‖charRoot₂ a b‖ := max_eq_right hle
          have hnorm := congr_arg norm (h_ident₂ k)
          simp only [norm_pow] at hnorm
          calc ρ ^ (k + 1) =
                ‖(ar2Rec a b ((k + 1 : ℕ) : ℤ) : ℂ) - charRoot₁ a b * (ar2Rec a b k : ℂ)‖ := by
                  rw [hρ2, ← hnorm]
            _ ≤ ‖(ar2Rec a b ((k + 1 : ℕ) : ℤ) : ℂ)‖ +
                  ‖charRoot₁ a b * (ar2Rec a b k : ℂ)‖ := norm_sub_le _ _
            _ = |ar2Rec a b (k + 1)| + ‖charRoot₁ a b‖ * |ar2Rec a b k| := by
                simp [Complex.norm_real, Real.norm_eq_abs]
            _ ≤ |ar2Rec a b (k + 1)| + ρ * |ar2Rec a b k| := by
                gcongr; exact le_max_left _ _
        · have hρ1 : ρ = ‖charRoot₁ a b‖ := max_eq_left hge
          have hnorm := congr_arg norm (h_ident₁ k)
          simp only [norm_pow] at hnorm
          calc ρ ^ (k + 1) =
                ‖(ar2Rec a b ((k + 1 : ℕ) : ℤ) : ℂ) - charRoot₂ a b * (ar2Rec a b k : ℂ)‖ := by
                  rw [hρ1, ← hnorm]
            _ ≤ ‖(ar2Rec a b ((k + 1 : ℕ) : ℤ) : ℂ)‖ +
                  ‖charRoot₂ a b * (ar2Rec a b k : ℂ)‖ := norm_sub_le _ _
            _ = |ar2Rec a b (k + 1)| + ‖charRoot₂ a b‖ * |ar2Rec a b k| := by
                simp [Complex.norm_real, Real.norm_eq_abs]
            _ ≤ |ar2Rec a b (k + 1)| + ρ * |ar2Rec a b k| := by
                gcongr; exact le_max_right _ _
      have h2 : |ar2Rec a b (k + 1)| + ρ * |ar2Rec a b k| ≤
          (1 + ρ) * (|ar2Rec a b (k + 1)| + |ar2Rec a b k|) := by
        nlinarith [abs_nonneg (ar2Rec a b (k + 1)), abs_nonneg (ar2Rec a b k)]
      have h3 : |ar2Rec a b (k + 1)| + |ar2Rec a b k| ≤
          2 * Real.sqrt (ar2Rec a b (k + 1) ^ 2 + ar2Rec a b k ^ 2) := by
        have hsq : (|ar2Rec a b (k + 1)| + |ar2Rec a b k|) ^ 2 ≤
            4 * (ar2Rec a b (k + 1) ^ 2 + ar2Rec a b k ^ 2) := by
          have hd : 0 ≤ (|ar2Rec a b (k + 1)| - |ar2Rec a b k|) ^ 2 := sq_nonneg _
          have hab1 : |ar2Rec a b (k + 1)| ^ 2 = ar2Rec a b (k + 1) ^ 2 := sq_abs _
          have hab2 : |ar2Rec a b k| ^ 2 = ar2Rec a b k ^ 2 := sq_abs _
          nlinarith
        have hsqrt := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_sq (by positivity),
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt 4 = 2 from by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hsqrt
        exact hsqrt
      have h123 : ρ ^ (k + 1) ≤
          (1 + ρ) * (2 * Real.sqrt (ar2Rec a b (k + 1) ^ 2 + ar2Rec a b k ^ 2)) :=
        h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
      calc c₁ * ρ ^ (k + 1) = (1 / (2 * (1 + ρ))) * ρ ^ (k + 1) := rfl
        _ ≤ (1 / (2 * (1 + ρ))) * ((1 + ρ) * (2 * Real.sqrt (ar2Rec a b (k + 1) ^ 2 +
              ar2Rec a b k ^ 2))) :=
            mul_le_mul_of_nonneg_left h123 (by positivity)
        _ = Real.sqrt (ar2Rec a b (k + 1) ^ 2 + ar2Rec a b k ^ 2) := by
            field_simp [show (1 + ρ) ≠ 0 by linarith]
    · have hup : Real.sqrt (ar2Rec a b (k + 1) ^ 2 + ar2Rec a b k ^ 2) ≤
          |ar2Rec a b (k + 1)| + |ar2Rec a b k| := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ |ar2Rec a b (k + 1)| + |ar2Rec a b k|)]
        refine Real.sqrt_le_sqrt ?_
        rw [add_sq, sq_abs, sq_abs]
        linarith [mul_nonneg (abs_nonneg (ar2Rec a b (k + 1))) (abs_nonneg (ar2Rec a b k))]
      calc Real.sqrt (ar2Rec a b (k + 1) ^ 2 + ar2Rec a b k ^ 2)
          ≤ |ar2Rec a b (k + 1)| + |ar2Rec a b k| := hup
        _ ≤ 2 * ρ ^ (k + 2) / δ + 2 * ρ ^ (k + 1) / δ :=
            add_le_add (hu_bound (k + 1)) (hu_bound k)
        _ = (2 * (ρ + 1) / δ) * ρ ^ (k + 1) := by rw [pow_succ]; ring
        _ ≤ c₂ * ρ ^ (k + 1) := by gcongr; exact le_max_right _ _

private lemma geom_sum_shift_le {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1) (m : ℕ) :
    ∑ x ∈ Finset.range m, ρ ^ (x + 1) ≤ ρ / (1 - ρ) := by
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  calc ∑ x ∈ Finset.range m, ρ ^ (x + 1)
      = ∑ x ∈ Finset.range m, ρ * ρ ^ x :=
        Finset.sum_congr rfl fun x _ ↦ pow_succ' ρ x
    _ = ρ * ∑ x ∈ Finset.range m, ρ ^ x := (Finset.mul_sum _ _ _).symm
    _ = ρ * ((ρ ^ m - 1) / (ρ - 1)) := by rw [geom_sum_eq hρ_lt.ne m]
    _ = ρ * ((1 - ρ ^ m) / (1 - ρ)) := by
        congr 1; rw [← neg_div_neg_eq]; ring_nf
    _ ≤ ρ * (1 / (1 - ρ)) := by
        gcongr
        linarith [pow_nonneg hρ_nn m]
    _ = ρ / (1 - ρ) := by ring

private lemma abel_sum_shift_le {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1) (k : ℕ) :
    ∑ x ∈ Finset.range (k + 1), ((x + 1 : ℕ) : ℝ) * ρ ^ (x + 1) ≤ ρ / (1 - ρ) ^ 2 := by
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hid : (1 - ρ) * ∑ x ∈ Finset.range (k + 1), ((x + 1 : ℕ) : ℝ) * ρ ^ (x + 1) =
      (∑ x ∈ Finset.range (k + 1), ρ ^ (x + 1)) - ((k + 1 : ℕ) : ℝ) * ρ ^ (k + 2) := by
    induction k with
    | zero => simp; ring
    | succ j ihj =>
      have hs1 : ∑ x ∈ Finset.range (j + 1 + 1), ((x + 1 : ℕ) : ℝ) * ρ ^ (x + 1) =
          (∑ x ∈ Finset.range (j + 1), ((x + 1 : ℕ) : ℝ) * ρ ^ (x + 1)) +
            ((j + 1 + 1 : ℕ) : ℝ) * ρ ^ (j + 1 + 1) :=
        Finset.sum_range_succ (fun x ↦ ((x + 1 : ℕ) : ℝ) * ρ ^ (x + 1)) (j + 1)
      have hs2 : ∑ x ∈ Finset.range (j + 1 + 1), ρ ^ (x + 1) =
          (∑ x ∈ Finset.range (j + 1), ρ ^ (x + 1)) + ρ ^ (j + 1 + 1) :=
        Finset.sum_range_succ (fun x ↦ ρ ^ (x + 1)) (j + 1)
      rw [hs1, mul_add, ihj, hs2]
      push_cast; ring
  have habel : (1 - ρ) * ∑ x ∈ Finset.range (k + 1), ((x + 1 : ℕ) : ℝ) * ρ ^ (x + 1) ≤
      ρ / (1 - ρ) := by
    rw [hid]
    have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * ρ ^ (k + 2) := by positivity
    linarith [geom_sum_shift_le hρ_nn hρ_lt (k + 1)]
  rw [le_div_iff₀ (sq_pos_of_pos h1mρ)]
  calc (∑ x ∈ Finset.range (k + 1), ((x + 1 : ℕ) : ℝ) * ρ ^ (x + 1)) * (1 - ρ) ^ 2
      = ((1 - ρ) * ∑ x ∈ Finset.range (k + 1),
          ((x + 1 : ℕ) : ℝ) * ρ ^ (x + 1)) * (1 - ρ) := by ring
    _ ≤ (ρ / (1 - ρ)) * (1 - ρ) := mul_le_mul_of_nonneg_right habel h1mρ.le
    _ = ρ := div_mul_cancel₀ ρ h1mρ.ne'

private lemma frobeniusNorm_projMatrix : frobeniusNorm projMatrix = 1 := by
  rw [frobeniusNorm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num [projMatrix]

private lemma ar2RecPartialSum_succ_le_sum_koval (a b : ℝ) (k : ℕ) :
    |ar2RecPartialSum a b (k + 1)| ≤
      (∑ x ∈ Finset.range (k + 1),
        frobeniusNorm (companionMatrix a b ^ (x + 1) * projMatrix)) + 1 := by
  have hmat := sum_companionMatrix_pow_mul_projMatrix a b (Nat.succ_pos k)
  have hfn : |ar2RecPartialSum a b (k + 1)| ≤
      frobeniusNorm ((∑ l ∈ Finset.range (k + 2), companionMatrix a b ^ l) * projMatrix) := by
    rw [hmat, frobeniusNorm_firstCol, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  rw [Finset.sum_mul, Finset.sum_range_succ'] at hfn
  simp only [pow_zero, one_mul] at hfn
  have htri : frobeniusNorm ((∑ x ∈ Finset.range (k + 1),
      companionMatrix a b ^ (x + 1) * projMatrix) + projMatrix) ≤
      (∑ x ∈ Finset.range (k + 1),
        frobeniusNorm (companionMatrix a b ^ (x + 1) * projMatrix)) +
        frobeniusNorm projMatrix :=
    (frobeniusNorm_add_le _ _).trans (add_le_add (frobeniusNorm_sum_le _ _) le_rfl)
  rw [frobeniusNorm_projMatrix] at htri
  exact hfn.trans htri

/-- Counterexample showing that the Case 2 (`λ₁ = λ₂`, `μ = 2`) intermediate bounds
`|u(n - k)| ≤ c₂ ∑_{l=1}^{n-k} l ρ^l` and `|u(n - k)| ≤ c₂ ∑_{l=0}^{n-k} ρ^l l^{μ - 1}` fail
at zero lag `n = k` (`m = 0`) for every `c₂ : ℝ`, even when `-1 < b < 1 - |a|` and
`(a, b) ≠ (0, 0)`. -/
theorem double_root_partial_sum_bound_zero_lag_counterexample :
    -1 < (-1 / 16 : ℝ) ∧ (-1 / 16 : ℝ) < 1 - |(1 / 2 : ℝ)| ∧
      ((1 / 2 : ℝ), (-1 / 16 : ℝ)) ≠ (0, 0) ∧
      charRoot₁ (1 / 2) (-1 / 16) = charRoot₂ (1 / 2) (-1 / 16) ∧
      maxRootMult (1 / 2) (-1 / 16) = 2 ∧
      (∀ c₂ : ℝ,
        c₂ * (∑ l ∈ Finset.Icc (1 : ℕ) 0,
          (l : ℝ) * (spectralRadius (1 / 2) (-1 / 16)) ^ l) <
          |ar2RecPartialSum (1 / 2) (-1 / 16) 0|) ∧
      (∀ c₂ : ℝ,
        c₂ * (∑ l ∈ Finset.range 1,
          (spectralRadius (1 / 2) (-1 / 16)) ^ l *
            (l : ℝ) ^ (maxRootMult (1 / 2) (-1 / 16) - 1)) <
          |ar2RecPartialSum (1 / 2) (-1 / 16) 0|) := by
  have heq : charRoot₁ (1 / 2) (-1 / 16) = charRoot₂ (1 / 2) (-1 / 16) :=
    (charRoot₁_eq_charRoot₂_iff _ _).mpr (by norm_num [charDiscr])
  have hμ : maxRootMult (1 / 2) (-1 / 16) = 2 := by
    simp only [maxRootMult, heq, ↓reduceIte]
  refine ⟨by norm_num, by norm_num, by norm_num, heq, hμ, fun c₂ ↦ ?_, fun c₂ ↦ ?_⟩
  · simp [ar2RecPartialSum_zero]
  · rw [hμ]
    simp [ar2RecPartialSum_zero]

/-- Under `-1 < b < 1 - |a|`, the partial sums `u(m) = ∑_{j=0}^m u_j` are uniformly bounded in
absolute value by a positive constant `L` independent of `m`. -/
theorem exists_ar2RecPartialSum_bound {a b : ℝ} (hb1 : -1 < b) (hb2 : b < 1 - |a|) :
    ∃ L : ℝ, 0 < L ∧ ∀ m : ℕ, |ar2RecPartialSum a b m| ≤ L := by
  have hρ_lt : spectralRadius a b < 1 := spectralRadius_lt_one hb1 hb2
  set ρ := spectralRadius a b
  have hρ_nn : 0 ≤ ρ := le_max_of_le_left (norm_nonneg _)
  by_cases hab : (a, b) = (0, 0)
  · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
    refine ⟨1, zero_lt_one, fun m ↦ ?_⟩
    have hm_eq : ar2RecPartialSum 0 0 m = 1 := by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [ar2RecPartialSum_succ, ih]
        have hk : ar2Rec 0 0 ((k + 1 : ℕ) : ℤ) = 0 := by
          rw [ar2Rec_ofNat]
          cases k <;> simp [ar2RecNat]
        push_cast at hk
        rw [hk, add_zero]
    rw [hm_eq, abs_one]
  · obtain ⟨c₁, c₂, hc1, hc2, hkov⟩ := koval_frobeniusNorm_bounds hab
    have hc2_pos : 0 < c₂ := hc1.trans hc2
    have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
    by_cases hμ : maxRootMult a b = 1
    · refine ⟨1 + c₂ * ρ / (1 - ρ), by positivity, fun m ↦ ?_⟩
      cases m with
      | zero =>
        rw [ar2RecPartialSum_zero, abs_one]
        have : 0 ≤ c₂ * ρ / (1 - ρ) := by positivity
        linarith
      | succ k =>
        have hsum_kov : ∑ x ∈ Finset.range (k + 1),
            frobeniusNorm (companionMatrix a b ^ (x + 1) * projMatrix) ≤
            c₂ * ∑ x ∈ Finset.range (k + 1), ρ ^ (x + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          have h := (hkov (x + 1) (Nat.succ_pos x)).2
          rwa [hμ, Nat.sub_self, pow_zero, mul_one] at h
        have h1 := ar2RecPartialSum_succ_le_sum_koval a b k
        have h2 := mul_le_mul_of_nonneg_left (geom_sum_shift_le hρ_nn hρ_lt (k + 1)) hc2_pos.le
        rw [← mul_div_assoc] at h2
        linarith
    · have hμ2 : maxRootMult a b = 2 := by
        simp only [maxRootMult] at hμ ⊢
        split_ifs at hμ ⊢ with h
        · rfl
        · exact absurd rfl hμ
      refine ⟨1 + c₂ * ρ / (1 - ρ) ^ 2, by positivity, fun m ↦ ?_⟩
      cases m with
      | zero =>
        rw [ar2RecPartialSum_zero, abs_one]
        have : 0 ≤ c₂ * ρ / (1 - ρ) ^ 2 := by positivity
        linarith
      | succ k =>
        have hsum_kov : ∑ x ∈ Finset.range (k + 1),
            frobeniusNorm (companionMatrix a b ^ (x + 1) * projMatrix) ≤
            c₂ * ∑ x ∈ Finset.range (k + 1), ((x + 1 : ℕ) : ℝ) * ρ ^ (x + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          have h := (hkov (x + 1) (Nat.succ_pos x)).2
          rw [hμ2, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h
          linarith
        have h1 := ar2RecPartialSum_succ_le_sum_koval a b k
        have h2 := mul_le_mul_of_nonneg_left (abel_sum_shift_le hρ_nn hρ_lt k) hc2_pos.le
        rw [← mul_div_assoc] at h2
        linarith

end Papers.arxiv_2212_05509
