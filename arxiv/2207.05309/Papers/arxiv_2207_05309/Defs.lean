module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filipe Chagas Ferraz, "Quantum Algorithm
   based on Quantum Fourier Transform for Register-by-Constant Addition", arXiv:2207.05309,
   https://arxiv.org/abs/2207.05309. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.ZMod.Basic
public import CslibFrontier.Foundations.Quantum.Fourier
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the QFT Register-by-Constant Adder

This module defines the fundamental building blocks of Filipe Chagas Ferraz's QFT-based
register-by-constant addition algorithm (`arXiv:2207.05309`, Sections 2–4.1), directly reusing
the canonical quantum Fourier transform (`Cslib.Quantum.qft`), computational basis states
(`Cslib.Quantum.ket`), and `N`-qubit register model (`Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`,
`Cslib.BitString.equivFin`) from `CslibFrontier` and `Mathlib`.

## Main definitions

* `Papers.arxiv_2207_05309.qftOmega`: the primitive `2 ^ N`-th root of unity
  `ω = exp(2πi / 2 ^ N)` (Section 4, Eq. (9)).
* `Papers.arxiv_2207_05309.rzMatrix`, `Papers.arxiv_2207_05309.rzGate`: the single-qubit
  phase-rotation gate `R_z(θ) = diag(1, exp(iθ))` (Section 3, Eq. (6)).
* `Papers.arxiv_2207_05309.rGate`: the single-qubit dyadic phase gate
  `R_l = diag(1, exp(2πi / 2 ^ l))` used in Draper's adder (Section 2, Eq. (3)).
* `Papers.arxiv_2207_05309.boolProdFinEquiv`, `Papers.arxiv_2207_05309.bigEndianEquiv`,
  `Papers.arxiv_2207_05309.bigEndianZModEquiv`: big-endian binary encoding of an `N`-qubit
  register `|a_N, …, a_1⟩` with value `∑ k, 2^{k-1} a_k` (Section 3, line 131).
* `Papers.arxiv_2207_05309.qftRegister`, `Papers.arxiv_2207_05309.qftQubits`: the quantum
  Fourier transform `U_QFT` on `ZMod (2 ^ N)` (recalled 1:1 from `Cslib.Quantum.qft`) and on
  big-endian `Qubits N`.
* `Papers.arxiv_2207_05309.fourierState`: the Fourier-basis vector
  `|φ(x)⟩ = (2 ^ N)^{-1/2} [ω^{jx}]` for any integer `x : ℤ` (Section 4, Eqs. (10) & (15)).

## Main results

* `Papers.arxiv_2207_05309.qftOmega_zpow_emod`: periodicity `ω ^ θ = ω ^ (θ % 2 ^ N)`
  (Section 4.1).
* `Papers.arxiv_2207_05309.rzMatrix_phase_eq_qftOmega`: rewriting `R_z(cπ / 2 ^ (N - t))` in
  terms of `ω` (Section 4.2, line 362).
* `Papers.arxiv_2207_05309.unitaryEquiv_qftRegister_ket`: `U_QFT |a⟩ = |φ(a)⟩`
  (Section 4, Eq. (10)).
* `Papers.arxiv_2207_05309.unitaryEquiv_qftRegister_inv_fourierState`:
  `U_QFT† |φ(x)⟩ = |x mod 2 ^ N⟩` for all `x : ℤ` (Section 4, Eqs. (11) & (15)).
-/

public section

namespace Papers.arxiv_2207_05309

open Matrix Finset Cslib.Quantum
open scoped Real

/-! ### Primitive root of unity and periodicity (Section 4 & Section 4.1) -/

/-- The primitive `2 ^ N`-th root of unity `ω = exp(2πi / 2 ^ N)` appearing in the matrix
expansion of `U_QFT` (`main.tex`, Section 4, Eq. (9)). -/
noncomputable def qftOmega (N : ℕ) : ℂ :=
  Complex.exp (2 * π * Complex.I / (2 ^ N : ℕ))

/-- `qftOmega N` is nonzero. -/
theorem qftOmega_ne_zero (N : ℕ) : qftOmega N ≠ 0 :=
  Complex.exp_ne_zero _

/-- `qftOmega N` lies on the unit circle. -/
@[simp]
theorem norm_qftOmega (N : ℕ) : ‖qftOmega N‖ = 1 := by
  rw [qftOmega]
  have h : (2 * (π : ℂ) * Complex.I / ((2 ^ N : ℕ) : ℂ)) =
      (((2 * π / (2 ^ N : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Integer powers of `qftOmega N` expressed as a single complex exponential. -/
theorem qftOmega_zpow (N : ℕ) (m : ℤ) :
    qftOmega N ^ m = Complex.exp (2 * π * Complex.I * m / (2 ^ N : ℕ)) := by
  rw [qftOmega, ← Complex.exp_int_mul]
  congr 1
  ring

/-- Natural powers of `qftOmega N` expressed as a single complex exponential. -/
theorem qftOmega_pow (N : ℕ) (m : ℕ) :
    qftOmega N ^ m = Complex.exp (2 * π * Complex.I * m / (2 ^ N : ℕ)) := by
  rw [qftOmega, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- `ω ^ (2 ^ N) = 1`, establishing `2 ^ N`-periodicity of powers of `ω` (Section 4.1). -/
@[simp]
theorem qftOmega_pow_two_pow (N : ℕ) : qftOmega N ^ (2 ^ N) = 1 := by
  rw [qftOmega_pow]
  have h2 : ((2 ^ N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos N).ne'
  have harg : 2 * (π : ℂ) * Complex.I * ((2 ^ N : ℕ) : ℂ) / ((2 ^ N : ℕ) : ℂ) =
      2 * π * Complex.I := by
    field_simp [h2]
  rw [harg, Complex.exp_two_pi_mul_I]

/-- `ω ^ (n * 2 ^ N) = 1` for every integer `n : ℤ` (Section 4.1, line 320). -/
@[simp]
theorem qftOmega_zpow_mul_two_pow (N : ℕ) (n : ℤ) :
    qftOmega N ^ (n * (2 : ℤ) ^ N) = 1 := by
  rw [show (2 : ℤ) ^ N = ((2 ^ N : ℕ) : ℤ) by push_cast; rfl, mul_comm, _root_.zpow_mul,
    zpow_natCast, qftOmega_pow_two_pow, _root_.one_zpow]

/-- `ω ^ (θ + n * 2 ^ N) = ω ^ θ` for all integers `θ, n : ℤ` (Section 4.1, line 320). -/
theorem qftOmega_zpow_add_mul_two_pow (N : ℕ) (θ n : ℤ) :
    qftOmega N ^ (θ + n * (2 : ℤ) ^ N) = qftOmega N ^ θ := by
  rw [zpow_add₀ (qftOmega_ne_zero N), qftOmega_zpow_mul_two_pow, mul_one]

/-- Periodicity modulo `2 ^ N`: `ω ^ θ = ω ^ (θ % 2 ^ N)` for every `θ : ℤ`
(Section 4.1, line 320). -/
theorem qftOmega_zpow_emod (N : ℕ) (θ : ℤ) :
    qftOmega N ^ θ = qftOmega N ^ (θ % (2 ^ N : ℕ)) := by
  conv_lhs => rw [← Int.emod_add_mul_ediv θ (2 ^ N : ℕ)]
  rw [mul_comm ((2 ^ N : ℕ) : ℤ), Nat.cast_pow, Nat.cast_ofNat, qftOmega_zpow_add_mul_two_pow]

/-- Bridge between `qftOmega N` and Mathlib's additive character `ZMod.stdAddChar` on
`ZMod (2 ^ N)` used by `Cslib.Quantum.qft`. -/
theorem qftOmega_zpow_eq_stdAddChar (N : ℕ) (m : ℤ) :
    qftOmega N ^ m = ZMod.stdAddChar (m : ZMod (2 ^ N)) := by
  have : NeZero (2 ^ N) := ⟨(Nat.two_pow_pos N).ne'⟩
  have hnn : 0 ≤ m % (2 ^ N : ℕ) :=
    Int.emod_nonneg m (Int.natCast_ne_zero.mpr (Nat.two_pow_pos N).ne')
  have hto : (((m % (2 ^ N : ℕ)).toNat : ℕ) : ℤ) = m % (2 ^ N : ℕ) := Int.toNat_of_nonneg hnn
  have hmod : (m : ZMod (2 ^ N)) = (((m % (2 ^ N : ℕ)).toNat : ℕ) : ZMod (2 ^ N)) := by
    rw [← Int.cast_natCast, hto]
    exact (ZMod.intCast_mod m (2 ^ N)).symm
  rw [hmod, ZMod.stdAddChar_apply, ZMod.toCircle_natCast, qftOmega_zpow_emod, ← hto, zpow_natCast,
    qftOmega_pow, Int.toNat_natCast]

/-! ### Single-qubit phase-rotation gates (Section 2 Eq. (3) & Section 3 Eq. (6)) -/

/-- The `2 × 2` phase-rotation matrix `R_z(θ) = diag(1, exp(iθ))` indexed by `Bool`
(`main.tex`, Section 3, Eq. (6)). -/
noncomputable def rzMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b ↦ if b then Complex.exp (Complex.I * θ) else 1

/-- Entry characterization of `rzMatrix θ`. -/
theorem rzMatrix_apply (θ : ℝ) (y x : Bool) :
    rzMatrix θ y x = if y = x then (if x then Complex.exp (Complex.I * θ) else 1) else 0 := by
  simp only [rzMatrix, Matrix.diagonal_apply]
  split_ifs with h <;> simp_all

/-- `rzMatrix θ` is unitary for every real angle `θ`. -/
theorem rzMatrix_mem_unitaryGroup (θ : ℝ) : rzMatrix θ ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, rzMatrix, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext b
  cases b with
  | false => simp
  | true =>
    simp only [↓reduceIte, Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have h0 : Complex.I * (θ : ℂ) + (starRingEnd ℂ) (Complex.I * (θ : ℂ)) = 0 := by
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [h0, Complex.exp_zero]

/-- `R_z(0) = I`. -/
@[simp]
theorem rzMatrix_zero : rzMatrix 0 = 1 := by
  ext y x
  cases y <;> cases x <;> simp [rzMatrix_apply]

/-- Composition law `R_z(θ₁) * R_z(θ₂) = R_z(θ₁ + θ₂)`. -/
theorem rzMatrix_mul (θ₁ θ₂ : ℝ) : rzMatrix θ₁ * rzMatrix θ₂ = rzMatrix (θ₁ + θ₂) := by
  simp only [rzMatrix, Matrix.diagonal_mul_diagonal]
  congr 1
  funext b
  cases b with
  | false => simp
  | true =>
    simp only [↓reduceIte, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- The single-qubit gate `R_z(θ) = diag(1, exp(iθ))` in `Cslib.Quantum.Gate 1`
(`main.tex`, Section 3, Eq. (6)). -/
noncomputable def rzGate (θ : ℝ) : Gate 1 :=
  ⟨(rzMatrix θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr (rzMatrix_mem_unitaryGroup θ)⟩

/-- Entry characterization of `rzGate θ`. -/
theorem rzGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rzGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (if x 0 then Complex.exp (Complex.I * θ) else 1) else 0 := by
  exact rzMatrix_apply θ (y 0) (x 0)

/-- The single-qubit dyadic phase gate `R_l = diag(1, exp(2πi / 2 ^ l))` used in Draper's
register-by-register addition algorithm (`main.tex`, Section 2, Eq. (3)). -/
noncomputable def rGate (l : ℕ) : Gate 1 :=
  rzGate (2 * π / (2 ^ l : ℝ))

/-- Entry characterization of `rGate l` matching `main.tex`, Eq. (3). -/
theorem rGate_apply (l : ℕ) (y x : Fin 1 → Bool) :
    (rGate l : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then
        (if x 0 then Complex.exp (2 * π * Complex.I / (2 ^ l : ℕ)) else 1)
      else 0 := by
  rw [rGate, rzGate_apply]
  split_ifs
  · congr 1
    push_cast
    ring
  · rfl
  · rfl

/-- Section 4.2 angle identity (lines 362–380): for `1 ≤ t ≤ N` (encoded as `i = N - t < N`),
`R_z(cπ / 2 ^ (N - t)) = diag(1, ω ^ (c * 2 ^ (t - 1)))`. -/
theorem rzMatrix_phase_eq_qftOmega (N : ℕ) (c : ℤ) (i : Fin N) :
    rzMatrix ((c : ℝ) * π / (2 ^ (i : ℕ) : ℝ)) =
      Matrix.diagonal fun b : Bool ↦
        if b then qftOmega N ^ (c * (2 ^ (N - 1 - (i : ℕ)) : ℕ)) else 1 := by
  ext y x
  cases y <;> cases x
  · simp [rzMatrix_apply]
  · simp [rzMatrix_apply]
  · simp [rzMatrix_apply]
  · simp only [rzMatrix_apply, Matrix.diagonal_apply, ↓reduceIte]
    rw [qftOmega_zpow]
    congr 1
    have hpow : (2 : ℂ) ^ (i : ℕ) * 2 * (2 : ℂ) ^ (N - 1 - (i : ℕ)) = (2 : ℂ) ^ N := by
      calc (2 : ℂ) ^ (i : ℕ) * 2 * (2 : ℂ) ^ (N - 1 - (i : ℕ))
          = (2 : ℂ) ^ ((i : ℕ) + 1 + (N - 1 - (i : ℕ))) := by rw [pow_add, pow_add, pow_one]
        _ = (2 : ℂ) ^ N := by congr 1; omega
    have h2i : (2 : ℂ) ^ (i : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2N : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast
    field_simp [h2i, h2N]
    rw [← hpow]
    ring

/-! ### Big-endian register encoding (Section 3, line 131) -/

/-- Block equivalence `Bool × Fin (2 ^ N) ≃ Fin (2 ^ (N + 1))` placing `false` in the upper half
`0, …, 2 ^ N - 1` and `true` in the lower half `2 ^ N, …, 2 ^ (N + 1) - 1`. -/
def boolProdFinEquiv (N : ℕ) : Bool × Fin (2 ^ N) ≃ Fin (2 ^ (N + 1)) where
  toFun p :=
    ⟨(if p.1 then 2 ^ N else 0) + p.2.val, by
      have hp := p.2.isLt
      rw [pow_succ]
      split_ifs <;> omega⟩
  invFun k :=
    (decide (2 ^ N ≤ k.val), ⟨k.val % 2 ^ N, Nat.mod_lt k.val (Nat.two_pow_pos N)⟩)
  left_inv p := by
    rcases p with ⟨b, j⟩
    have hj := j.isLt
    cases b with
    | false =>
      have hnot : ¬ (2 ^ N ≤ j.val) := by omega
      ext
      · simp [hnot]
      · simp [Nat.mod_eq_of_lt hj]
    | true =>
      have hle : 2 ^ N ≤ 2 ^ N + j.val := by omega
      ext
      · simp [hle]
      · simp [Nat.add_mod_left, Nat.mod_eq_of_lt hj]
  right_inv k := by
    have hk : k.val < 2 ^ N * 2 := by simpa [pow_succ] using k.isLt
    ext
    by_cases hle : 2 ^ N ≤ k.val
    · simp only [hle, decide_true, ↓reduceIte]
      have hmod : k.val % 2 ^ N = k.val - 2 ^ N := by
        rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact Nat.mod_eq_of_lt (by omega)

/-- Value formula for `boolProdFinEquiv N`. -/
@[simp]
theorem val_boolProdFinEquiv (N : ℕ) (b : Bool) (j : Fin (2 ^ N)) :
    (boolProdFinEquiv N (b, j) : ℕ) = (if b then 2 ^ N else 0) + j.val := by
  rfl

/-- Big-endian equivalence `(Fin N → Bool) ≃ Fin (2 ^ N)` mapping `|a_N, …, a_1⟩` to
`∑_{k=1}^N 2^{k-1} a_k`, constructed directly from `Cslib.BitString.equivFin`. -/
def bigEndianEquiv (N : ℕ) : (Fin N → Bool) ≃ Fin (2 ^ N) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl Bool)).trans (Cslib.BitString.equivFin N)

/-- Big-endian binary expansion matching `main.tex`, Section 3, line 131:
`a = ∑_{k=0}^{N-1} 2^k · a_{k+1}` where wire `Fin.rev k` holds qubit `q_{k+1}`. -/
theorem val_bigEndianEquiv_eq_sum (N : ℕ) (x : Fin N → Bool) :
    (bigEndianEquiv N x : ℕ) = ∑ k : Fin N, (x (Fin.rev k)).toNat * 2 ^ (k : ℕ) := by
  change (Cslib.BitString.equivFin N (fun k : Fin N ↦ x (Fin.rev k)) : ℕ) = _
  exact Cslib.BitString.val_equivFin_eq_sum (fun k : Fin N ↦ x (Fin.rev k))

/-- Big-endian binary expansion indexed directly by wire `i : Fin N` (from MSB `0` to LSB `N - 1`),
giving weight `2 ^ (N - 1 - i)` to wire `i`. -/
theorem val_bigEndianEquiv_eq_sum_msb (N : ℕ) (x : Fin N → Bool) :
    (bigEndianEquiv N x : ℕ) = ∑ i : Fin N, (x i).toNat * 2 ^ (N - 1 - (i : ℕ)) := by
  rw [val_bigEndianEquiv_eq_sum]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
  have hrev : N - 1 - (Fin.rev k : ℕ) = (k : ℕ) := by
    rw [Fin.val_rev]
    omega
  rw [Fin.revPerm_apply, hrev]

/-- Adding a most significant bit `b` at the front of an `N`-qubit big-endian register matches
`boolProdFinEquiv N`. -/
theorem bigEndianEquiv_cons (N : ℕ) (b : Bool) (x : Fin N → Bool) :
    bigEndianEquiv (N + 1) (Fin.cons b x) = boolProdFinEquiv N (b, bigEndianEquiv N x) := by
  ext
  rw [val_boolProdFinEquiv]
  change (Cslib.BitString.equivFin (N + 1) (Fin.cons b x ∘ Fin.rev) : ℕ) =
    (if b then 2 ^ N else 0) + (Cslib.BitString.equivFin N (x ∘ Fin.rev) : ℕ)
  rw [Cslib.BitString.val_equivFin_succ]
  have hinit : Fin.init (Fin.cons b x ∘ Fin.rev) = x ∘ Fin.rev := by
    ext i
    simp [Fin.init, Fin.rev_castSucc]
  have hlast : (Fin.cons b x ∘ Fin.rev) (Fin.last N) = b := by
    simp
  rw [hinit, hlast]
  cases b <;> simp [Nat.add_comm]

/-- Big-endian equivalence `(Fin N → Bool) ≃ ZMod (2 ^ N)` composing `bigEndianEquiv N` with
`ZMod.finEquiv (2 ^ N)`. -/
def bigEndianZModEquiv (N : ℕ) : (Fin N → Bool) ≃ ZMod (2 ^ N) :=
  have : NeZero (2 ^ N) := ⟨(Nat.two_pow_pos N).ne'⟩
  (bigEndianEquiv N).trans (ZMod.finEquiv (2 ^ N)).toEquiv

/-- Value of `bigEndianZModEquiv N x` in `ℕ`. -/
@[simp]
theorem val_bigEndianZModEquiv (N : ℕ) (x : Fin N → Bool) :
    (bigEndianZModEquiv N x).val = (bigEndianEquiv N x : ℕ) := by
  have : NeZero (2 ^ N) := ⟨(Nat.two_pow_pos N).ne'⟩
  exact ZMod.val_finEquiv (bigEndianEquiv N x)

/-- Characterization of `bigEndianZModEquiv N` via `ZMod.finEquiv (2 ^ N)` and
`bigEndianEquiv N`. -/
theorem bigEndianZModEquiv_apply (N : ℕ) (x : Fin N → Bool) :
    have : NeZero (2 ^ N) := ⟨(Nat.two_pow_pos N).ne'⟩
    bigEndianZModEquiv N x = ZMod.finEquiv (2 ^ N) (bigEndianEquiv N x) := by
  rfl

/-- Modular addition of an integer constant `c : ℤ` to an `N`-qubit big-endian basis state:
`bigEndianAdd N x c` encodes `(bigEndianEquiv N x + c) mod 2 ^ N`. -/
def bigEndianAdd (N : ℕ) (x : Fin N → Bool) (c : ℤ) : Fin N → Bool :=
  (bigEndianZModEquiv N).symm (bigEndianZModEquiv N x + (c : ZMod (2 ^ N)))

/-- `bigEndianAdd N x c` adds `c` modulo `2 ^ N` in `ZMod (2 ^ N)`. -/
@[simp]
theorem bigEndianZModEquiv_bigEndianAdd (N : ℕ) (x : Fin N → Bool) (c : ℤ) :
    bigEndianZModEquiv N (bigEndianAdd N x c) = bigEndianZModEquiv N x + (c : ZMod (2 ^ N)) :=
  (bigEndianZModEquiv N).apply_symm_apply _

/-- Adding `0` leaves a register unchanged. -/
@[simp]
theorem bigEndianAdd_zero (N : ℕ) (x : Fin N → Bool) : bigEndianAdd N x 0 = x := by
  simp [bigEndianAdd]

/-- Repeated constant additions compose additively. -/
theorem bigEndianAdd_add (N : ℕ) (x : Fin N → Bool) (c₁ c₂ : ℤ) :
    bigEndianAdd N (bigEndianAdd N x c₁) c₂ = bigEndianAdd N x (c₁ + c₂) := by
  apply (bigEndianZModEquiv N).injective
  simp [add_assoc]

/-! ### Quantum Fourier transform and Fourier states (Section 4, Eqs. (8)–(11) & (15)) -/

/-- The quantum Fourier transform `U_QFT` on `ZMod (2 ^ N)`, recalled directly from
`Cslib.Quantum.qft (2 ^ N)` (`main.tex`, Section 4, Eq. (9)). -/
noncomputable abbrev qftRegister (N : ℕ) : unitaryGroup (ZMod (2 ^ N)) ℂ :=
  have : NeZero (2 ^ N) := ⟨(Nat.two_pow_pos N).ne'⟩
  Cslib.Quantum.qft (2 ^ N)

/-- Entry characterization of `qftRegister N` in terms of `qftOmega N` (`main.tex`, Eq. (9)):
`(U_QFT)_{j, k} = (2 ^ N)^{-1/2} · ω ^ (j * k)`. -/
theorem qftRegister_apply_eq_qftOmega (N : ℕ) (j k : ZMod (2 ^ N)) :
    (qftRegister N : Matrix (ZMod (2 ^ N)) (ZMod (2 ^ N)) ℂ) j k =
      (((Real.sqrt (2 ^ N : ℕ))⁻¹ : ℝ) : ℂ) * qftOmega N ^ (j.val * k.val) := by
  have : NeZero (2 ^ N) := ⟨(Nat.two_pow_pos N).ne'⟩
  rw [qftRegister, Cslib.Quantum.qft_apply_eq_exp, qftOmega_pow, div_eq_mul_inv, mul_comm]
  congr 1
  · push_cast; rfl
  · congr 1
    push_cast
    ring

/-- The quantum Fourier transform `U_QFT` on the `N`-qubit register `Qubits N`, obtained by
reindexing `Cslib.Quantum.qft (2 ^ N)` along `bigEndianZModEquiv N`. -/
noncomputable def qftQubits (N : ℕ) : unitaryGroup (Fin N → Bool) ℂ :=
  ⟨(qftRegister N : Matrix (ZMod (2 ^ N)) (ZMod (2 ^ N)) ℂ).submatrix
      (bigEndianZModEquiv N) (bigEndianZModEquiv N),
    Matrix.submatrix_equiv_mem_unitary.mpr (qftRegister N).2⟩

/-- Entry characterization of `qftQubits N`. -/
theorem qftQubits_apply (N : ℕ) (y x : Fin N → Bool) :
    (qftQubits N : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
      (qftRegister N : Matrix (ZMod (2 ^ N)) (ZMod (2 ^ N)) ℂ)
        (bigEndianZModEquiv N y) (bigEndianZModEquiv N x) := by
  rfl

/-- The Fourier-basis state `|φ(x)⟩ = (2 ^ N)^{-1/2} [ω ^ (j * x)]_j` defined for any integer
`x : ℤ` (`main.tex`, Section 4, Eq. (10), line 280, and Section 4.1, Eq. (15)). -/
noncomputable def fourierState (N : ℕ) (x : ℤ) : EuclideanSpace ℂ (ZMod (2 ^ N)) :=
  WithLp.toLp 2 fun j : ZMod (2 ^ N) ↦
    (((Real.sqrt (2 ^ N : ℕ))⁻¹ : ℝ) : ℂ) * qftOmega N ^ ((j.val : ℤ) * x)

/-- Coordinate formula for `fourierState N x`. -/
theorem fourierState_apply (N : ℕ) (x : ℤ) (j : ZMod (2 ^ N)) :
    (fourierState N x).ofLp j =
      (((Real.sqrt (2 ^ N : ℕ))⁻¹ : ℝ) : ℂ) * qftOmega N ^ ((j.val : ℤ) * x) := by
  rfl

/-- Periodicity of `|φ(x)⟩` modulo `2 ^ N` (`main.tex`, Section 4.1, Eq. (15)):
`|φ(x)⟩ = |φ(x % 2 ^ N)⟩` for every integer `x : ℤ`. -/
theorem fourierState_emod (N : ℕ) (x : ℤ) :
    fourierState N x = fourierState N (x % (2 ^ N : ℕ)) := by
  ext j
  simp only [fourierState_apply]
  congr 1
  rw [qftOmega_zpow_emod, qftOmega_zpow_emod N ((j.val : ℤ) * (x % (2 ^ N : ℕ)))]
  congr 1
  rw [Int.mul_emod (j.val : ℤ) x, Int.mul_emod (j.val : ℤ) (x % (2 ^ N : ℕ)), Int.emod_emod]

/-- Applying `U_QFT` to a computational basis state `|a⟩` yields `|φ(a)⟩`
(`main.tex`, Section 4, Eq. (10)). -/
theorem unitaryEquiv_qftRegister_ket (N : ℕ) (a : ZMod (2 ^ N)) :
    unitaryEquiv (qftRegister N) (ket a) = fourierState N (a.val : ℤ) := by
  ext j
  rw [unitaryEquiv_apply, mulVec, dotProduct, fourierState_apply]
  simp only [ket_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [qftRegister_apply_eq_qftOmega, ← Nat.cast_mul, zpow_natCast]

/-- `|φ(x)⟩ = U_QFT |x mod 2 ^ N⟩` for every integer `x : ℤ`. -/
theorem fourierState_eq_qftRegister_ket (N : ℕ) (x : ℤ) :
    fourierState N x = unitaryEquiv (qftRegister N) (ket (x : ZMod (2 ^ N))) := by
  have : NeZero (2 ^ N) := ⟨(Nat.two_pow_pos N).ne'⟩
  rw [unitaryEquiv_qftRegister_ket]
  ext j
  simp only [fourierState_apply]
  congr 1
  rw [qftOmega_zpow_eq_stdAddChar, qftOmega_zpow_eq_stdAddChar]
  congr 1
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- Applying `U_QFT†` to `|φ(x)⟩` recovers `|x mod 2 ^ N⟩` for every integer `x : ℤ`
(`main.tex`, Section 4, Eqs. (11) & (15)). -/
theorem unitaryEquiv_qftRegister_inv_fourierState (N : ℕ) (x : ℤ) :
    unitaryEquiv (qftRegister N)⁻¹ (fourierState N x) = ket (x : ZMod (2 ^ N)) := by
  rw [fourierState_eq_qftRegister_ket, ← unitaryEquiv_mul, inv_mul_cancel, unitaryEquiv_one]

/-- Specialized Eq. (11) / Eq. (12) for a basis index `a : ZMod (2 ^ N)`:
`U_QFT† |φ(a)⟩ = |a⟩`. -/
theorem unitaryEquiv_qftRegister_inv_fourierState_val (N : ℕ) (a : ZMod (2 ^ N)) :
    unitaryEquiv (qftRegister N)⁻¹ (fourierState N (a.val : ℤ)) = ket a := by
  have : NeZero (2 ^ N) := ⟨(Nat.two_pow_pos N).ne'⟩
  rw [unitaryEquiv_qftRegister_inv_fourierState, Int.cast_natCast, ZMod.natCast_zmod_val]

end Papers.arxiv_2207_05309
