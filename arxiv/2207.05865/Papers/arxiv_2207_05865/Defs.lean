module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Jäger, Roman V. Krems, "Universal
   expressiveness of variational quantum classifiers and quantum kernels for support vector
   machines", arXiv:2207.05865v2, https://arxiv.org/abs/2207.05865v2, DOI:
   https://doi.org/10.1038/s41467-023-36144-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Pairing
import CslibFrontier.Computability.Complexity.Classes.BQP.ConstantGap
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Universal Expressiveness of VQC and QSVM

This module formalizes the foundational mathematical definitions from Jonas Jäger and Roman V.
Krems, *"Universal expressiveness of variational quantum classifiers and quantum kernels for
support vector machines"* (`arXiv:2207.05865`, `main.tex`),
reusing the canonical quantum-register, circuit, and complexity-class carriers of `CslibFrontier`
and `Mathlib`.

## Main definitions

* `bitDot`: binary inner product `x · y = ∑ i, xᵢ yᵢ` (`main.tex:263, 537, 551`).
* `forrelation`, `forrelation₂`: the `k`-Forrelation quantity `Φ_{f₁, …, fₖ}` (`main.tex:259, 547`)
  and its `k = 2` specialization `Φ_{f, g}` (`main.tex:535`).
* `hadamardMatrixN`, `hadamardLayer`, `diagPhaseUnitary`, `forrelationUnitary`: the `n`-qubit
  Hadamard layer `H^{⊗ n}`, diagonal phase oracle `U_f`, and the `k`-Forrelation circuit
  `U_F = H^{⊗ n} U_{fₖ} H^{⊗ n} ⋯ H^{⊗ n} U_{f₁} H^{⊗ n}` (`main.tex:283`).
* `MultiHotInstance`, `monomialBoolFun`, `IsValidRestricted`, `encMultiHot`: the compact `k n`-bit
  multi-hot encoding of degree-`≤ 3` Boolean monomials (`main.tex:276-278`) and its injective
  length-self-delimiting binary encoding.
* `kForrelationPromise`, `explicitKForrelation`, `explicitOddKForrelation`: the `k`-Forrelation
  (`main.tex:553-560`), restricted explicit `k`-Forrelation (`main.tex:564-569`), and explicit
  `odd-k`-Forrelation (`main.tex:303-306, 578-581`) promise problems as
  `Cslib.Complexity.PromiseProblem`s.
* `PromiseBQP`, `PromiseBQPHard`, `PromiseBQPComplete`: the promise-problem complexity class
  `PromiseBQP` extending `Cslib.Complexity.BQP`, together with completeness under
  `Cslib.Complexity.PromiseProblem.PolyTimeReducible`.

## Main results

* `forrelationUnitary_apply_zero`: the `|0^n⟩` amplitude of `U_F |0^n⟩` equals `Φ_{f₁, …, fₖ}`
  (`main.tex:287`).
* `forrelation_sq_eq_measureProb`: the measurement probability `|⟨0^n | U_F | 0^n⟩|²` equals
  `|Φ_{f₁, …, fₖ}|²` (`main.tex:355-357`).
* `ofSet_mem_PromiseBQP_iff`: `PromiseBQP` extends `Cslib.Complexity.BQP` on decision problems
  (`main.tex:203, 541`).
* `mem_PromiseBQP_of_gap`: constant-gap amplification for `PromiseBQP`.
-/

public section

namespace Papers.arxiv_2207_05865

open Cslib.Quantum Cslib.Complexity Finset Matrix
open scoped ComplexConjugate

/-! ### Binary inner product and `k`-Forrelation -/

/-- The all-zero `n`-bit string `0^n : Fin n → Bool`. -/
def zeroBits (n : ℕ) : Fin n → Bool := Function.const (Fin n) false

@[simp] theorem zeroBits_apply (n : ℕ) (i : Fin n) : zeroBits n i = false := by
  rfl

/-- The binary inner product `x · y = ∑ i, xᵢ yᵢ` as a natural number (`main.tex:263, 537, 551`). -/
def bitDot {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i && y i then 1 else 0

theorem bitDot_eq_sum {n : ℕ} (x y : Fin n → Bool) :
    bitDot x y = ∑ i : Fin n, if x i && y i then 1 else 0 := by
  rfl

theorem bitDot_comm {n : ℕ} (x y : Fin n → Bool) : bitDot x y = bitDot y x := by
  unfold bitDot
  refine sum_congr rfl fun i _ => ?_
  rw [Bool.and_comm]

@[simp] theorem bitDot_zero_left {n : ℕ} (x : Fin n → Bool) : bitDot (zeroBits n) x = 0 := by
  simp [bitDot, zeroBits]

@[simp] theorem bitDot_zero_right {n : ℕ} (x : Fin n → Bool) : bitDot x (zeroBits n) = 0 := by
  simp [bitDot, zeroBits]

theorem neg_one_pow_bitDot_eq_prod {n : ℕ} (x y : Fin n → Bool) :
    ((-1 : ℝ) ^ bitDot x y) = ∏ i : Fin n, if x i && y i then (-1 : ℝ) else 1 := by
  unfold bitDot
  rw [← Finset.prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> simp

/-- Normalization identity `1 / 2^(m / 2) = (√2)⁻¹ ^ m` linking Eq. (1) to Hadamard layers. -/
theorem one_div_two_rpow_half_eq_inv_sqrt_two_pow (m : ℕ) :
    (1 : ℝ) / (2 : ℝ) ^ ((m : ℝ) / 2) = ((Real.sqrt 2)⁻¹) ^ m := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hsqrt : Real.sqrt 2 = (2 : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow 2
  rw [inv_pow, one_div, hsqrt, ← Real.rpow_natCast, ← Real.rpow_mul h2]
  ring_nf

/-- The `k`-Forrelation quantity `Φ_{f₁, …, fₖ}` (`main.tex:259-262, 547-550`) for `k`
real-valued (in particular `{-1, 1}`-valued) functions `f₁, …, fₖ : {0, 1}^n → ℝ`. -/
noncomputable def forrelation {n k : ℕ} (fs : Fin k → (Fin n → Bool) → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ ((((k + 1) * n : ℕ) : ℝ) / 2)) *
    ∑ x : Fin k → (Fin n → Bool),
      (∏ j : Fin k, fs j (x j)) *
        ∏ j : Fin (k - 1),
          (-1 : ℝ) ^ bitDot (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)

/-- Rewritten form of `forrelation` using `(√2)⁻¹ ^ ((k + 1) * n)` for algebraic manipulation. -/
theorem forrelation_eq_inv_sqrt_two_pow {n k : ℕ} (fs : Fin k → (Fin n → Bool) → ℝ) :
    forrelation fs =
      ((Real.sqrt 2)⁻¹) ^ ((k + 1) * n) *
        ∑ x : Fin k → (Fin n → Bool),
          (∏ j : Fin k, fs j (x j)) *
            ∏ j : Fin (k - 1),
              (-1 : ℝ) ^ bitDot (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩) := by
  unfold forrelation
  rw [one_div_two_rpow_half_eq_inv_sqrt_two_pow]

/-- The `2`-Forrelation quantity `Φ_{f, g}` (`main.tex:535`). -/
noncomputable def forrelation₂ {n : ℕ} (f g : (Fin n → Bool) → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ (((3 * n : ℕ) : ℝ) / 2)) *
    ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, f x * (-1 : ℝ) ^ bitDot x y * g y

/-- `forrelation ![f, g]` agrees with the explicit `k = 2` formula `forrelation₂ f g`
(`main.tex:535`). -/
theorem forrelation_two_eq_forrelation₂ {n : ℕ} (f g : (Fin n → Bool) → ℝ) :
    forrelation ![f, g] = forrelation₂ f g := by
  unfold forrelation forrelation₂
  congr 1
  let e : (Fin 2 → (Fin n → Bool)) ≃ (Fin n → Bool) × (Fin n → Bool) :=
    { toFun := fun x => (x 0, x 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun x => by ext i; fin_cases i <;> rfl
      right_inv := fun p => by ext <;> rfl }
  rw [Fintype.sum_equiv e _ (fun p => f p.1 * (-1 : ℝ) ^ bitDot p.1 p.2 * g p.2) (fun x => by
    simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 :
        (∏ j : Fin (2 - 1), (-1 : ℝ) ^ bitDot (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) =
          (-1 : ℝ) ^ bitDot (x 0) (x 1) := by
      exact Fin.prod_univ_one fun j : Fin 1 =>
        (-1 : ℝ) ^ bitDot (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)
    rw [h1]
    ring)]
  exact Fintype.sum_prod_type _

/-! ### Hadamard layer, diagonal phase unitaries, and Forrelation circuit `U_F` -/

/-- The `n`-qubit Hadamard matrix `H^{⊗ n}` with entries `(-1)^{y · x} / (√2)^n`. -/
noncomputable def hadamardMatrixN (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x => (((-1 : ℝ) ^ bitDot y x * ((Real.sqrt 2)⁻¹) ^ n : ℝ) : ℂ)

theorem hadamardMatrixN_apply {n : ℕ} (y x : Fin n → Bool) :
    hadamardMatrixN n y x = (((-1 : ℝ) ^ bitDot y x * ((Real.sqrt 2)⁻¹) ^ n : ℝ) : ℂ) := by
  rfl

theorem star_hadamardMatrixN (n : ℕ) : star (hadamardMatrixN n) = hadamardMatrixN n := by
  ext y x
  simp only [Matrix.star_apply, hadamardMatrixN_apply, Complex.star_def, Complex.conj_ofReal,
    bitDot_comm]

theorem hadamardMatrixN_mul_self (n : ℕ) : hadamardMatrixN n * hadamardMatrixN n = 1 := by
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hreal :
      (∑ z : Fin n → Bool,
          ((-1 : ℝ) ^ bitDot y z * ((Real.sqrt 2)⁻¹) ^ n) *
            ((-1 : ℝ) ^ bitDot z x * ((Real.sqrt 2)⁻¹) ^ n)) =
        if y = x then 1 else 0 := by
    have hfactor :
        (∑ z : Fin n → Bool,
            ((-1 : ℝ) ^ bitDot y z * ((Real.sqrt 2)⁻¹) ^ n) *
              ((-1 : ℝ) ^ bitDot z x * ((Real.sqrt 2)⁻¹) ^ n)) =
          (((Real.sqrt 2)⁻¹) ^ n * ((Real.sqrt 2)⁻¹) ^ n) *
            ∑ z : Fin n → Bool, (-1 : ℝ) ^ bitDot y z * (-1 : ℝ) ^ bitDot z x := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun z _ => by ring
    rw [hfactor]
    have hinv : ((Real.sqrt 2)⁻¹) ^ n * ((Real.sqrt 2)⁻¹) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
      rw [← mul_pow, ← mul_inv, Real.mul_self_sqrt (by norm_num), inv_pow]
    rw [hinv]
    have hprod_sum :
        (∑ z : Fin n → Bool, (-1 : ℝ) ^ bitDot y z * (-1 : ℝ) ^ bitDot z x) =
          ∏ i : Fin n, ∑ b : Bool,
            (if y i && b then (-1 : ℝ) else 1) * (if b && x i then (-1 : ℝ) else 1) := by
      rw [Fintype.prod_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [neg_one_pow_bitDot_eq_prod, neg_one_pow_bitDot_eq_prod, ← Finset.prod_mul_distrib]
    rw [hprod_sum]
    by_cases hyx : y = x
    · subst hyx
      have hterm :
          ∀ i : Fin n,
            (∑ b : Bool, (if y i && b then (-1 : ℝ) else 1) *
              (if b && y i then (-1 : ℝ) else 1)) = 2 := fun i => by
        rw [Fintype.sum_bool]
        cases y i <;> norm_num
      simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ↓reduceIte]
      exact inv_mul_cancel₀ (by positivity)
    · simp only [hyx, ↓reduceIte]
      have hex : ∃ i : Fin n, y i ≠ x i := by
        by_contra hall
        push Not at hall
        exact hyx (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have hzero :
          (∑ b : Bool, (if y i₀ && b then (-1 : ℝ) else 1) *
            (if b && x i₀ then (-1 : ℝ) else 1)) = 0 := by
        rw [Fintype.sum_bool]
        cases hyi : y i₀ <;> cases hxi : x i₀ <;> simp [hyi, hxi] at hi₀ ⊢
      rw [Finset.prod_eq_zero (mem_univ i₀) hzero, mul_zero]
  calc
    ∑ z : Fin n → Bool, hadamardMatrixN n y z * hadamardMatrixN n z x
        = ((∑ z : Fin n → Bool,
            ((-1 : ℝ) ^ bitDot y z * ((Real.sqrt 2)⁻¹) ^ n) *
              ((-1 : ℝ) ^ bitDot z x * ((Real.sqrt 2)⁻¹) ^ n) : ℝ) : ℂ) := by
          simp only [hadamardMatrixN_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    _ = ((if y = x then (1 : ℝ) else 0 : ℝ) : ℂ) := by rw [hreal]
    _ = if y = x then 1 else 0 := by split_ifs <;> simp

/-- The `n`-qubit Hadamard layer `H^{⊗ n}` as an element of `Matrix.unitaryGroup`. -/
noncomputable def hadamardLayer (n : ℕ) : unitaryGroup (Fin n → Bool) ℂ :=
  ⟨hadamardMatrixN n, by
    rw [Matrix.mem_unitaryGroup_iff, star_hadamardMatrixN, hadamardMatrixN_mul_self]⟩

@[simp] theorem coe_hadamardLayer (n : ℕ) :
    (hadamardLayer n : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = hadamardMatrixN n := by
  rfl

@[simp] theorem hadamardLayer_mul_self (n : ℕ) : hadamardLayer n * hadamardLayer n = 1 :=
  Subtype.ext (hadamardMatrixN_mul_self n)

@[simp] theorem star_hadamardLayer (n : ℕ) : star (hadamardLayer n) = hadamardLayer n :=
  Subtype.ext (star_hadamardMatrixN n)

/-- Predicate stating that `f : (Fin n → Bool) → ℝ` takes values in `{-1, 1}`. -/
def IsSignValued {n : ℕ} (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x, f x = 1 ∨ f x = -1

theorem isSignValued_iff {n : ℕ} {f : (Fin n → Bool) → ℝ} :
    IsSignValued f ↔ ∀ x, f x = 1 ∨ f x = -1 := by
  rfl

theorem IsSignValued.eq_one_or_neg_one {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsSignValued f) (x : Fin n → Bool) : f x = 1 ∨ f x = -1 :=
  hf x

theorem IsSignValued.comp {n m : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsSignValued f)
    (g : (Fin m → Bool) → (Fin n → Bool)) : IsSignValued (fun x => f (g x)) :=
  fun x => hf (g x)

theorem isSignValued_const_one {n : ℕ} : IsSignValued (fun _ : Fin n → Bool => (1 : ℝ)) :=
  fun _ => Or.inl rfl

theorem IsSignValued.mul {n : ℕ} {f g : (Fin n → Bool) → ℝ}
    (hf : IsSignValued f) (hg : IsSignValued g) : IsSignValued (fun x => f x * g x) := fun x => by
  rcases hf x with h1 | h1 <;> rcases hg x with h2 | h2 <;> simp [h1, h2]

theorem IsSignValued.sq_eq_one {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsSignValued f)
    (x : Fin n → Bool) : f x * f x = 1 := by
  rcases hf x with h | h <;> rw [h] <;> norm_num

/-- Diagonal phase unitary `U_f |x⟩ = f(x) |x⟩` (`main.tex:281`) for a `{-1, 1}`-valued Boolean
function `f`. -/
noncomputable def diagPhaseUnitary {n : ℕ} (f : (Fin n → Bool) → ℝ) (hf : IsSignValued f) :
    unitaryGroup (Fin n → Bool) ℂ :=
  ⟨Matrix.diagonal (fun x => (f x : ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply, Complex.star_def]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, Complex.conj_ofReal, ← Complex.ofReal_mul]
        exact_mod_cast hf.sq_eq_one y
      · intro z _ hzy
        have hyz : y ≠ z := Ne.symm hzy
        simp [hyz]
      · intro hy; exact absurd (mem_univ y) hy
    · simp only [hyx, ↓reduceIte]
      refine sum_eq_zero fun z _ => ?_
      by_cases hyz : y = z
      · subst hyz
        have hxy : x ≠ y := Ne.symm hyx
        simp [hxy]
      · simp [hyz]⟩

theorem diagPhaseUnitary_apply {n : ℕ} (f : (Fin n → Bool) → ℝ) (hf : IsSignValued f)
    (y x : Fin n → Bool) :
    (diagPhaseUnitary f hf : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then (f y : ℂ) else 0 := by
  simp [diagPhaseUnitary, Matrix.diagonal_apply]

theorem diagPhaseUnitary_const_one {n : ℕ} :
    diagPhaseUnitary (fun _ : Fin n → Bool => (1 : ℝ)) isSignValued_const_one = 1 := by
  apply Subtype.ext
  ext y x
  simp [diagPhaseUnitary_apply, Matrix.one_apply]

theorem diagPhaseUnitary_mul {n : ℕ} {f g : (Fin n → Bool) → ℝ}
    (hf : IsSignValued f) (hg : IsSignValued g) :
    diagPhaseUnitary f hf * diagPhaseUnitary g hg =
      diagPhaseUnitary (fun x => f x * g x) (hf.mul hg) := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, diagPhaseUnitary_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [Finset.sum_eq_single y]
    · simp [Complex.ofReal_mul]
    · intro z _ hzy
      have hyz : y ≠ z := Ne.symm hzy
      simp [hyz]
    · intro hy; exact absurd (mem_univ y) hy
  · simp only [hyx, ↓reduceIte]
    refine sum_eq_zero fun z _ => ?_
    by_cases hyz : y = z
    · subst hyz; simp [hyx]
    · simp [hyz]

theorem diagPhaseUnitary_mul_self {n : ℕ} (f : (Fin n → Bool) → ℝ) (hf : IsSignValued f) :
    diagPhaseUnitary f hf * diagPhaseUnitary f hf = 1 := by
  rw [diagPhaseUnitary_mul]
  apply Subtype.ext
  ext y x
  simp only [diagPhaseUnitary_apply, hf.sq_eq_one, Complex.ofReal_one, Submonoid.coe_one,
    Matrix.one_apply]

theorem diagPhaseUnitary_eval_ket {n : ℕ} (f : (Fin n → Bool) → ℝ) (hf : IsSignValued f)
    (x : Fin n → Bool) :
    unitaryEquiv (diagPhaseUnitary f hf) (ket x) = (f x : ℂ) • ket x := by
  ext y
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, diagPhaseUnitary_apply, ket_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single x]
  · by_cases h : y = x <;> simp [h]
  · intro z _ hzx; simp [hzx]
  · intro hx; exact absurd (mem_univ x) hx

/-- The `k`-Forrelation quantum circuit unitary
`U_F = H^{⊗ n} U_{fₖ} H^{⊗ n} ⋯ H^{⊗ n} U_{f₁} H^{⊗ n}` (`main.tex:283`), defined recursively in
`k`. -/
noncomputable def forrelationUnitary {n : ℕ} :
    {k : ℕ} → (fs : Fin k → (Fin n → Bool) → ℝ) → (∀ i, IsSignValued (fs i)) →
      unitaryGroup (Fin n → Bool) ℂ
  | 0, _, _ => hadamardLayer n
  | k + 1, fs, hfs =>
      hadamardLayer n * diagPhaseUnitary (fs (Fin.last k)) (hfs (Fin.last k)) *
        forrelationUnitary (fun i => fs i.castSucc) (fun i => hfs i.castSucc)

theorem forrelationUnitary_zero {n : ℕ} (fs : Fin 0 → (Fin n → Bool) → ℝ)
    (hfs : ∀ i, IsSignValued (fs i)) :
    forrelationUnitary fs hfs = hadamardLayer n := by
  rfl

theorem forrelationUnitary_succ {n k : ℕ} (fs : Fin (k + 1) → (Fin n → Bool) → ℝ)
    (hfs : ∀ i, IsSignValued (fs i)) :
    forrelationUnitary fs hfs =
      hadamardLayer n * diagPhaseUnitary (fs (Fin.last k)) (hfs (Fin.last k)) *
        forrelationUnitary (fun i => fs i.castSucc) (fun i => hfs i.castSucc) := by
  rfl

/-- Helper giving every computational-basis amplitude of `U_F |0^n⟩` as a real path sum. -/
private theorem forrelationUnitary_matrix_apply_zero {n : ℕ} :
    ∀ {k : ℕ} (fs : Fin k → (Fin n → Bool) → ℝ) (hfs : ∀ i, IsSignValued (fs i))
      (y : Fin n → Bool),
      (forrelationUnitary fs hfs : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y (zeroBits n) =
        ((((Real.sqrt 2)⁻¹) ^ ((k + 1) * n) *
          ∑ x : Fin k → (Fin n → Bool),
            (∏ j : Fin k, fs j (x j)) *
              (∏ j : Fin (k - 1),
                (-1 : ℝ) ^ bitDot (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) *
              (if hk : 0 < k then (-1 : ℝ) ^ bitDot y (x ⟨k - 1, by omega⟩) else 1) : ℝ) : ℂ)
  | 0, fs, hfs, y => by
    simp only [forrelationUnitary_zero, coe_hadamardLayer, hadamardMatrixN_apply,
      bitDot_zero_right, pow_zero, one_mul, zero_add, Fintype.sum_unique,
      Finset.univ_eq_empty, Finset.prod_empty, lt_self_iff_false, ↓reduceDIte, mul_one]
    simp
  | k + 1, fs, hfs, y => by
    rw [forrelationUnitary_succ]
    simp only [Submonoid.coe_mul, Matrix.mul_apply, coe_hadamardLayer, diagPhaseUnitary_apply]
    have hcollapse :
        ∀ z : Fin n → Bool,
          (∑ w : Fin n → Bool, hadamardMatrixN n y w * (if w = z then (fs (Fin.last k) w : ℂ)
            else 0)) =
            hadamardMatrixN n y z * (fs (Fin.last k) z : ℂ) := fun z => by
      rw [Finset.sum_eq_single z]
      · simp
      · intro w _ hwz; simp [hwz]
      · intro hz; exact absurd (mem_univ z) hz
    simp_rw [hcollapse, forrelationUnitary_matrix_apply_zero (fun i => fs i.castSucc)]
    have hsum_real :
        (∑ z : Fin n → Bool,
            ((-1 : ℝ) ^ bitDot y z * ((Real.sqrt 2)⁻¹) ^ n) * fs (Fin.last k) z *
              (((Real.sqrt 2)⁻¹) ^ ((k + 1) * n) *
                ∑ x : Fin k → (Fin n → Bool),
                  (∏ j : Fin k, fs j.castSucc (x j)) *
                    (∏ j : Fin (k - 1),
                      (-1 : ℝ) ^ bitDot (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) *
                    (if hk : 0 < k then (-1 : ℝ) ^ bitDot z (x ⟨k - 1, by omega⟩)
                      else 1))) =
          ((Real.sqrt 2)⁻¹) ^ ((k + 1 + 1) * n) *
            ∑ x : Fin (k + 1) → (Fin n → Bool),
              (∏ j : Fin (k + 1), fs j (x j)) *
                (∏ j : Fin (k + 1 - 1),
                  (-1 : ℝ) ^ bitDot (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) *
                (-1 : ℝ) ^ bitDot y (x ⟨k, by omega⟩) := by
      have hpow :
          ((Real.sqrt 2)⁻¹) ^ n * ((Real.sqrt 2)⁻¹) ^ ((k + 1) * n) =
            ((Real.sqrt 2)⁻¹) ^ ((k + 1 + 1) * n) := by
        rw [← pow_add]
        congr 1
        ring
      let e : (Fin (k + 1) → (Fin n → Bool)) ≃ (Fin n → Bool) × (Fin k → (Fin n → Bool)) :=
        { toFun := fun x => (x (Fin.last k), fun i => x i.castSucc)
          invFun := fun p => Fin.snoc p.2 p.1
          left_inv := fun x => by
            ext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp
            · simp
          right_inv := fun p => by
            ext
            · simp
            · simp }
      let g : (Fin n → Bool) × (Fin k → (Fin n → Bool)) → ℝ := fun p =>
        let sn : Fin (k + 1) → (Fin n → Bool) := Fin.snoc (α := fun _ => Fin n → Bool) p.2 p.1
        (∏ j : Fin (k + 1), fs j (sn j)) *
          (∏ j : Fin (k + 1 - 1),
            (-1 : ℝ) ^ bitDot (sn ⟨j.1, by omega⟩) (sn ⟨j.1 + 1, by omega⟩)) *
          (-1 : ℝ) ^ bitDot y (sn ⟨k, by omega⟩)
      rw [Fintype.sum_equiv e _ g (fun x => by
        have hsnoc : Fin.snoc (α := fun _ => Fin n → Bool)
            (fun i : Fin k => x i.castSucc) (x (Fin.last k)) = x := e.left_inv x
        change _ = (∏ j : Fin (k + 1), fs j (Fin.snoc (α := fun _ => Fin n → Bool)
              (fun i : Fin k => x i.castSucc) (x (Fin.last k)) j)) *
            (∏ j : Fin (k + 1 - 1),
              (-1 : ℝ) ^ bitDot (Fin.snoc (α := fun _ => Fin n → Bool)
                  (fun i : Fin k => x i.castSucc) (x (Fin.last k)) ⟨j.1, by omega⟩)
                (Fin.snoc (α := fun _ => Fin n → Bool)
                  (fun i : Fin k => x i.castSucc) (x (Fin.last k)) ⟨j.1 + 1, by omega⟩)) *
            (-1 : ℝ) ^ bitDot y (Fin.snoc (α := fun _ => Fin n → Bool)
              (fun i : Fin k => x i.castSucc) (x (Fin.last k)) ⟨k, by omega⟩)
        simp only [hsnoc])]
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine sum_congr rfl fun z _ => ?_
      dsimp only [g]
      have hpull :
          ((-1 : ℝ) ^ bitDot y z * ((Real.sqrt 2)⁻¹) ^ n) * fs (Fin.last k) z *
              (((Real.sqrt 2)⁻¹) ^ ((k + 1) * n) *
                ∑ x : Fin k → (Fin n → Bool),
                  (∏ j : Fin k, fs j.castSucc (x j)) *
                    (∏ j : Fin (k - 1),
                      (-1 : ℝ) ^ bitDot (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) *
                    (if hk : 0 < k then (-1 : ℝ) ^ bitDot z (x ⟨k - 1, by omega⟩) else 1)) =
            ∑ x : Fin k → (Fin n → Bool),
              ((Real.sqrt 2)⁻¹) ^ ((k + 1 + 1) * n) *
                ((∏ j : Fin k, fs j.castSucc (x j)) * fs (Fin.last k) z *
                  (∏ j : Fin (k - 1),
                    (-1 : ℝ) ^ bitDot (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) *
                  (if hk : 0 < k then (-1 : ℝ) ^ bitDot z (x ⟨k - 1, by omega⟩) else 1) *
                  (-1 : ℝ) ^ bitDot y z) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [← hpow]
        ring
      rw [hpull, Finset.mul_sum]
      refine sum_congr rfl fun x _ => ?_
      congr 1
      have hprod_f :
          (∏ j : Fin (k + 1), fs j (Fin.snoc (α := fun _ => Fin n → Bool) x z j)) =
            (∏ j : Fin k, fs j.castSucc (x j)) * fs (Fin.last k) z := by
        rw [Fin.prod_univ_castSucc]
        simp
      have hlast : Fin.snoc (α := fun _ => Fin n → Bool) x z ⟨k, by omega⟩ = z := by
        change Fin.snoc (α := fun _ => Fin n → Bool) x z (Fin.last k) = z
        simp
      rw [hprod_f, hlast]
      cases k with
      | zero =>
        simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.succ_pos, ↓reduceDIte]
        have hprod_dot :
            (∏ j : Fin (m + 1),
                (-1 : ℝ) ^ bitDot (Fin.snoc (α := fun _ => Fin n → Bool) x z ⟨j.1, by omega⟩)
                  (Fin.snoc (α := fun _ => Fin n → Bool) x z ⟨j.1 + 1, by omega⟩)) =
              (∏ j : Fin m,
                (-1 : ℝ) ^ bitDot (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) *
                (-1 : ℝ) ^ bitDot z (x ⟨m, by omega⟩) := by
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine prod_congr rfl fun j _ => ?_
            have h1 : Fin.snoc (α := fun _ => Fin n → Bool) x z ⟨j.1, by omega⟩ =
                x ⟨j.1, by omega⟩ :=
              Fin.snoc_castSucc (α := fun _ => Fin n → Bool) z x (⟨j.1, by omega⟩ : Fin (m + 1))
            have h2 : Fin.snoc (α := fun _ => Fin n → Bool) x z ⟨j.1 + 1, by omega⟩ =
                x ⟨j.1 + 1, by omega⟩ :=
              Fin.snoc_castSucc (α := fun _ => Fin n → Bool) z x
                (⟨j.1 + 1, by omega⟩ : Fin (m + 1))
            simp only [Fin.val_castSucc]
            rw [h1, h2]
          · have h1 : Fin.snoc (α := fun _ => Fin n → Bool) x z ⟨m, by omega⟩ =
                x ⟨m, by omega⟩ :=
              Fin.snoc_castSucc (α := fun _ => Fin n → Bool) z x (⟨m, by omega⟩ : Fin (m + 1))
            have h2 : Fin.snoc (α := fun _ => Fin n → Bool) x z ⟨m + 1, by omega⟩ = z := by
              change Fin.snoc (α := fun _ => Fin n → Bool) x z (Fin.last (m + 1)) = z
              simp
            simp only [Fin.val_last]
            rw [h1, h2, bitDot_comm]
        change ((∏ j : Fin (m + 1), fs j.castSucc (x j)) * fs (Fin.last (m + 1)) z *
            ∏ j : Fin m, (-1 : ℝ) ^ bitDot (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) *
              (-1 : ℝ) ^ bitDot z (x ⟨m, by omega⟩) * (-1 : ℝ) ^ bitDot y z =
          ((∏ j : Fin (m + 1), fs j.castSucc (x j)) * fs (Fin.last (m + 1)) z *
            ∏ j : Fin (m + 1),
              (-1 : ℝ) ^ bitDot (Fin.snoc (α := fun _ => Fin n → Bool) x z ⟨j.1, by omega⟩)
                (Fin.snoc (α := fun _ => Fin n → Bool) x z ⟨j.1 + 1, by omega⟩)) *
            (-1 : ℝ) ^ bitDot y z
        rw [hprod_dot]
        ring
    have hsum_cast :
        (∑ z : Fin n → Bool,
            hadamardMatrixN n y z * (fs (Fin.last k) z : ℂ) *
              ((((Real.sqrt 2)⁻¹) ^ ((k + 1) * n) *
                ∑ x : Fin k → (Fin n → Bool),
                  (∏ j : Fin k, fs j.castSucc (x j)) *
                    (∏ j : Fin (k - 1),
                      (-1 : ℝ) ^ bitDot (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) *
                    (if hk : 0 < k then (-1 : ℝ) ^ bitDot z (x ⟨k - 1, by omega⟩)
                      else 1) : ℝ) : ℂ)) =
          (((Real.sqrt 2)⁻¹ ^ ((k + 1 + 1) * n) *
            ∑ x : Fin (k + 1) → (Fin n → Bool),
              (∏ j : Fin (k + 1), fs j (x j)) *
                (∏ j : Fin (k + 1 - 1),
                  (-1 : ℝ) ^ bitDot (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩)) *
                (-1 : ℝ) ^ bitDot y (x ⟨k, by omega⟩) : ℝ) : ℂ) := by
      simp only [hadamardMatrixN_apply]
      rw [← hsum_real, Complex.ofReal_sum]
      refine sum_congr rfl fun z _ => ?_
      simp only [Complex.ofReal_mul]
    simpa [Nat.succ_pos] using hsum_cast

/-- **Amplitude identity for the `k`-Forrelation circuit** (`main.tex:287`): the amplitude of
`|0^n⟩` in `U_F |0^n⟩` is `Φ_{f₁, …, fₖ}`. -/
theorem forrelationUnitary_apply_zero {n k : ℕ} (fs : Fin k → (Fin n → Bool) → ℝ)
    (hfs : ∀ i, IsSignValued (fs i)) :
    (unitaryEquiv (forrelationUnitary fs hfs) (ket (zeroBits n))).ofLp (zeroBits n) =
      (forrelation fs : ℂ) := by
  have h1 :
      (unitaryEquiv (forrelationUnitary fs hfs) (ket (zeroBits n))).ofLp (zeroBits n) =
        (forrelationUnitary fs hfs : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
          (zeroBits n) (zeroBits n) := by
    simp [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  rw [h1, forrelationUnitary_matrix_apply_zero]
  congr 1
  unfold forrelation
  rw [one_div_two_rpow_half_eq_inv_sqrt_two_pow]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  split_ifs with hk
  · simp [bitDot_zero_left]
  · simp

/-- Inner product form `⟨0^n | U_F | 0^n⟩ = Φ_{f₁, …, fₖ}` (`main.tex:287, 356`). -/
theorem inner_zero_forrelationUnitary_zero {n k : ℕ} (fs : Fin k → (Fin n → Bool) → ℝ)
    (hfs : ∀ i, IsSignValued (fs i)) :
    inner ℂ (ket (zeroBits n)) (unitaryEquiv (forrelationUnitary fs hfs) (ket (zeroBits n))) =
      (forrelation fs : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single (zeroBits n)]
  · simp [forrelationUnitary_apply_zero]
  · intro z _ hz; simp [hz]
  · intro hz; exact absurd (mem_univ _) hz

/-- Measurement probability of `|0^n⟩` in `U_F |0^n⟩` equals `Φ_{f₁, …, fₖ}^2`
(`main.tex:355-357`). -/
theorem forrelation_sq_eq_measureProb {n k : ℕ} (fs : Fin k → (Fin n → Bool) → ℝ)
    (hfs : ∀ i, IsSignValued (fs i)) :
    measureProb (unitaryEquiv (forrelationUnitary fs hfs) (ket (zeroBits n))) {zeroBits n} =
      (forrelation fs) ^ 2 := by
  rw [measureProb, Finset.sum_singleton, forrelationUnitary_apply_zero, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

/-! ### Multi-hot encoding and restricted degree-`≤ 3` monomials -/

/-- The support of a binary multi-hot vector `v : Fin n → Bool`: the set of indices where `v` is
`true` (`main.tex:277`). -/
def monomialSupport {n : ℕ} (v : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun j => v j = true

theorem mem_monomialSupport_iff {n : ℕ} {v : Fin n → Bool} {j : Fin n} :
    j ∈ monomialSupport v ↔ v j = true := by
  simp [monomialSupport]

@[simp] theorem monomialSupport_zeroBits (n : ℕ) : monomialSupport (zeroBits n) = ∅ := by
  ext j; simp [mem_monomialSupport_iff, zeroBits]

/-- The Boolean function `{0, 1}^n → {-1, 1}` encoded by a multi-hot vector `v : Fin n → Bool`
(`main.tex:276-277`): constant `+1` when `v = 0^n`, and `(-1)^{∏_{j : v_j = 1} x_j}` otherwise. -/
def monomialBoolFun {n : ℕ} (v : Fin n → Bool) (x : Fin n → Bool) : ℝ :=
  if (monomialSupport v).Nonempty then
    if ∀ j ∈ monomialSupport v, x j = true then -1 else 1
  else 1

theorem monomialBoolFun_of_empty {n : ℕ} {v : Fin n → Bool} (hv : monomialSupport v = ∅)
    (x : Fin n → Bool) : monomialBoolFun v x = 1 := by
  simp [monomialBoolFun, hv]

theorem monomialBoolFun_isSignValued {n : ℕ} (v : Fin n → Bool) :
    IsSignValued (monomialBoolFun v) := by
  intro x
  unfold monomialBoolFun
  split_ifs <;> simp

@[simp] theorem monomialBoolFun_zero {n : ℕ} (x : Fin n → Bool) :
    monomialBoolFun (zeroBits n) x = 1 := by
  have hempty : monomialSupport (zeroBits n) = ∅ := by
    ext j; simp [monomialSupport, zeroBits]
  simp [monomialBoolFun, hempty]

theorem monomialBoolFun_of_nonempty {n : ℕ} {v : Fin n → Bool}
    (hv : (monomialSupport v).Nonempty) (x : Fin n → Bool) :
    monomialBoolFun v x = if ∀ j ∈ monomialSupport v, x j = true then -1 else 1 := by
  simp [monomialBoolFun, hv]

/-- An explicit multi-hot encoded `k`-Forrelation instance on `n` qubits (`main.tex:276-278`):
`k` binary vectors of length `n` encoding `k` Boolean functions `f₁, …, fₖ`. -/
structure MultiHotInstance where
  /-- Number of input bits / qubits `n`. -/
  n : ℕ
  /-- Number of Boolean functions `k`. -/
  k : ℕ
  /-- The `k × n` multi-hot binary matrix; row `i` encodes `fᵢ`. -/
  bits : Fin k → Fin n → Bool

namespace MultiHotInstance

/-- The `k` Boolean functions encoded by a `MultiHotInstance`. -/
def funcs (inst : MultiHotInstance) : Fin inst.k → (Fin inst.n → Bool) → ℝ :=
  fun i => monomialBoolFun (inst.bits i)

theorem funcs_apply (inst : MultiHotInstance) (i : Fin inst.k) :
    inst.funcs i = monomialBoolFun (inst.bits i) := by
  rfl

theorem funcs_isSignValued (inst : MultiHotInstance) (i : Fin inst.k) :
    IsSignValued (inst.funcs i) :=
  monomialBoolFun_isSignValued (inst.bits i)

/-- The Forrelation value `Φ(inst)` of an explicit multi-hot instance. -/
noncomputable def phi (inst : MultiHotInstance) : ℝ :=
  forrelation inst.funcs

theorem phi_eq (inst : MultiHotInstance) : inst.phi = forrelation inst.funcs := by
  rfl

/-- The circuit unitary `U_{F(inst)}` associated with an explicit multi-hot instance
(`main.tex:283, 289`). -/
noncomputable def unitary (inst : MultiHotInstance) : unitaryGroup (Fin inst.n → Bool) ℂ :=
  forrelationUnitary inst.funcs inst.funcs_isSignValued

theorem unitary_eq (inst : MultiHotInstance) :
    inst.unitary = forrelationUnitary inst.funcs inst.funcs_isSignValued := by
  rfl

/-- The quantum feature map `|Φ(x)⟩ = U_{F(x)} |0^n⟩` (`main.tex:289`). -/
noncomputable def featureState (inst : MultiHotInstance) : Qubits inst.n :=
  unitaryEquiv inst.unitary (ket (zeroBits inst.n))

theorem featureState_eq (inst : MultiHotInstance) :
    inst.featureState = unitaryEquiv inst.unitary (ket (zeroBits inst.n)) := by
  rfl

theorem featureState_norm (inst : MultiHotInstance) : ‖inst.featureState‖ = 1 := by
  simp [featureState]

theorem featureState_apply_zero (inst : MultiHotInstance) :
    inst.featureState.ofLp (zeroBits inst.n) = (inst.phi : ℂ) :=
  forrelationUnitary_apply_zero inst.funcs inst.funcs_isSignValued

/-- The degree-`≤ 3` restriction with at least one degree-`3` function (`main.tex:276, 568`):
every encoded function depends on at most `3` input bits and at least one depends on `3` bits. -/
def IsValidRestricted (inst : MultiHotInstance) : Prop :=
  (∀ i : Fin inst.k, (monomialSupport (inst.bits i)).card ≤ 3) ∧
    (∃ i : Fin inst.k, (monomialSupport (inst.bits i)).card = 3)

theorem isValidRestricted_iff (inst : MultiHotInstance) :
    inst.IsValidRestricted ↔
      (∀ i : Fin inst.k, (monomialSupport (inst.bits i)).card ≤ 3) ∧
        (∃ i : Fin inst.k, (monomialSupport (inst.bits i)).card = 3) := by
  rfl

/-- Any valid restricted instance has `3 ≤ n` and `1 ≤ k`. -/
theorem IsValidRestricted.three_le_n {inst : MultiHotInstance} (h : inst.IsValidRestricted) :
    3 ≤ inst.n := by
  obtain ⟨i, hi⟩ := h.2
  have hle : (monomialSupport (inst.bits i)).card ≤ inst.n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (monomialSupport (inst.bits i))
  omega

theorem IsValidRestricted.one_le_k {inst : MultiHotInstance} (h : inst.IsValidRestricted) :
    1 ≤ inst.k := by
  obtain ⟨i, _⟩ := h.2
  exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.isLt)

/-- The flattened `k * n`-bit multi-hot vector (`main.tex:277-278`). -/
def flatBits (inst : MultiHotInstance) : List Bool :=
  (List.finRange inst.k).flatMap fun i => (List.finRange inst.n).map (inst.bits i)

theorem flatBits_eq (inst : MultiHotInstance) :
    inst.flatBits =
      (List.finRange inst.k).flatMap fun i => (List.finRange inst.n).map (inst.bits i) := by
  rfl

theorem length_flatBits (inst : MultiHotInstance) :
    inst.flatBits.length = inst.k * inst.n := by
  simp [flatBits, List.length_flatMap]

theorem mul_le_pair (n k : ℕ) : k * n ≤ Nat.pair n k := by
  unfold Nat.pair
  split_ifs with h
  · have h1 : k * n ≤ k * k := Nat.mul_le_mul_left k h.le
    omega
  · push Not at h
    have h1 : k * n ≤ n * n := Nat.mul_le_mul_right n h
    omega

/-- Self-delimiting binary encoding of a `MultiHotInstance`: the `k * n` flattened multi-hot bits
padded with trailing `false` bits to total length `Nat.pair n k` (`≤ (n + k + 1)^2`). -/
def encode (inst : MultiHotInstance) : List Bool :=
  inst.flatBits ++ List.replicate (Nat.pair inst.n inst.k - inst.k * inst.n) false

theorem encode_eq (inst : MultiHotInstance) :
    inst.encode =
      inst.flatBits ++ List.replicate (Nat.pair inst.n inst.k - inst.k * inst.n) false := by
  rfl

theorem length_encode (inst : MultiHotInstance) :
    inst.encode.length = Nat.pair inst.n inst.k := by
  rw [encode, List.length_append, length_flatBits, List.length_replicate]
  exact Nat.add_sub_of_le (mul_le_pair inst.n inst.k)

theorem encode_getElem_of_lt (inst : MultiHotInstance) (i : Fin inst.k) (j : Fin inst.n) :
    inst.encode[i.1 * inst.n + j.1]'(by
      rw [length_encode]
      have hmul : i.1 * inst.n + j.1 < inst.k * inst.n := by
        have hi : i.1 + 1 ≤ inst.k := i.isLt
        have h1 : (i.1 + 1) * inst.n ≤ inst.k * inst.n := Nat.mul_le_mul_right inst.n hi
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      exact lt_of_lt_of_le hmul (mul_le_pair inst.n inst.k)) = inst.bits i j := by
  have hmul : i.1 * inst.n + j.1 < inst.flatBits.length := by
    rw [length_flatBits]
    have hi : i.1 + 1 ≤ inst.k := i.isLt
    have h1 : (i.1 + 1) * inst.n ≤ inst.k * inst.n := Nat.mul_le_mul_right inst.n hi
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  simp only [MultiHotInstance.encode]
  rw [List.getElem_append_left hmul]
  have hflat :
      ∀ (L : List (Fin inst.k)) (idx : ℕ) (hidx : idx < L.length * inst.n),
        (L.flatMap fun r => (List.finRange inst.n).map (inst.bits r))[idx]'(by
          simpa [List.length_flatMap] using hidx) =
          inst.bits (L[idx / inst.n]'(Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])))
            ⟨idx % inst.n, Nat.mod_lt idx (by
              rcases Nat.eq_zero_or_pos inst.n with hn0 | hnpos
              · simp [hn0] at hidx
              · exact hnpos)⟩ := by
    intro L
    induction L with
    | nil => intro idx hidx; simp at hidx
    | cons r rs ih =>
      intro idx hidx
      simp only [List.flatMap_cons]
      have hn : 0 < inst.n := by
        rcases Nat.eq_zero_or_pos inst.n with hn0 | hnpos
        · simp [hn0] at hidx
        · exact hnpos
      by_cases hlt : idx < inst.n
      · have hlen : ((List.finRange inst.n).map (inst.bits r)).length = inst.n := by simp
        rw [List.getElem_append_left (by omega), List.getElem_map, List.getElem_finRange]
        have hdiv : idx / inst.n = 0 := Nat.div_eq_of_lt hlt
        have hmod : idx % inst.n = idx := Nat.mod_eq_of_lt hlt
        simp [hdiv, hmod]
      · have hlen : ((List.finRange inst.n).map (inst.bits r)).length = inst.n := by simp
        rw [List.getElem_append_right (by omega)]
        have hidx' : idx - inst.n < rs.length * inst.n := by
          simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hidx
          omega
        have hih := ih (idx - inst.n) hidx'
        simp only [hlen]
        rw [hih]
        have hdiv : idx / inst.n = (idx - inst.n) / inst.n + 1 := by
          rw [Nat.div_eq_sub_div hn (not_lt.mp hlt)]
        have hmod : (idx - inst.n) % inst.n = idx % inst.n :=
          (Nat.mod_eq_sub_mod (not_lt.mp hlt)).symm
        congr 1
        · simp only [hdiv, List.getElem_cons_succ]
        · exact Fin.ext hmod
  have hn : 0 < inst.n := Nat.lt_of_le_of_lt (Nat.zero_le j.1) j.isLt
  have hidx : i.1 * inst.n + j.1 < (List.finRange inst.k).length * inst.n := by
    simpa [length_flatBits] using hmul
  have hres := hflat (List.finRange inst.k) (i.1 * inst.n + j.1) hidx
  have hdiv : (i.1 * inst.n + j.1) / inst.n = i.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.1 * inst.n + j.1) % inst.n = j.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  simp only [flatBits]
  rw [hres]
  congr 1
  · simp [hdiv]
  · exact Fin.ext hmod

theorem encode_injective : Function.Injective encode := by
  intro a b hab
  have hlen : Nat.pair a.n a.k = Nat.pair b.n b.k := by
    rw [← length_encode a, ← length_encode b, hab]
  have hpair : (a.n, a.k) = (b.n, b.k) := Nat.pairEquiv.injective hlen
  obtain ⟨hn, hk⟩ := Prod.mk.inj hpair
  cases a with | mk an ak abits =>
  cases b with | mk bn bk bbits =>
  simp only at hn hk
  subst hn; subst hk
  congr 1
  funext i j
  have h1 := encode_getElem_of_lt ⟨an, ak, abits⟩ i j
  have h2 := encode_getElem_of_lt ⟨an, ak, bbits⟩ i j
  change ({ n := an, k := ak, bits := abits } : MultiHotInstance).bits i j =
    ({ n := an, k := ak, bits := bbits } : MultiHotInstance).bits i j
  rw [← h1, ← h2]
  simp only [hab]

end MultiHotInstance

/-- Injective binary encoding `MultiHotInstance ↪ List Bool` for complexity reductions. -/
def encMultiHot : MultiHotInstance ↪ List Bool :=
  ⟨MultiHotInstance.encode, MultiHotInstance.encode_injective⟩

@[simp] theorem encMultiHot_apply (inst : MultiHotInstance) :
    encMultiHot inst = inst.encode := by
  rfl

/-! ### Promise problems: `k`-Forrelation and `odd-k`-Forrelation -/

/-- **Definition (`k`-Forrelation)** (`main.tex:553-560`): the promise problem over `k`-tuples of
`{-1, 1}`-valued Boolean functions on `{0, 1}^n` with `Π_+ = {Φ ≥ 3/5}` and
`Π_- = {|Φ| ≤ 1/100}`. -/
noncomputable def kForrelationPromise (n k : ℕ) :
    PromiseProblem (Fin k → (Fin n → Bool) → Bool) where
  yes := {fs | (3 : ℝ) / 5 ≤ forrelation (fun i x => if fs i x then -1 else 1)}
  no := {fs | |forrelation (fun i x => if fs i x then -1 else 1)| ≤ (1 : ℝ) / 100}
  disjoint := Set.disjoint_left.2 fun fs hyes hno => by
    have h0 : (3 : ℝ) / 5 ≤ forrelation (fun i x => if fs i x then -1 else 1) := hyes
    have h1 : |forrelation (fun i x => if fs i x then -1 else 1)| ≤ (1 : ℝ) / 100 := hno
    linarith [(abs_le.mp h1).2]

/-- **Explicit restricted `k`-Forrelation** (`main.tex:276, 564-569`): the promise problem over
multi-hot instances where every function depends on at most `3` input bits and at least one
depends on `3` bits, with `Π_+ = {Φ ≥ 3/5}` and `Π_- = {|Φ| ≤ 1/100}`. -/
noncomputable def explicitKForrelation : PromiseProblem MultiHotInstance where
  yes := {inst | inst.IsValidRestricted ∧ (3 : ℝ) / 5 ≤ inst.phi}
  no := {inst | inst.IsValidRestricted ∧ |inst.phi| ≤ (1 : ℝ) / 100}
  disjoint := Set.disjoint_left.2 fun inst hyes hno => by
    have h0 : (3 : ℝ) / 5 ≤ inst.phi := hyes.2
    have h1 : |inst.phi| ≤ (1 : ℝ) / 100 := hno.2
    linarith [(abs_le.mp h1).2]

/-- **Explicit `odd-k`-Forrelation** (`main.tex:303-306, 578-581`): explicit restricted
`k`-Forrelation with `k` restricted to odd `k ≥ 3`. -/
noncomputable def explicitOddKForrelation : PromiseProblem MultiHotInstance where
  yes := {inst | inst.IsValidRestricted ∧ Odd inst.k ∧ 3 ≤ inst.k ∧ (3 : ℝ) / 5 ≤ inst.phi}
  no := {inst | inst.IsValidRestricted ∧ Odd inst.k ∧ 3 ≤ inst.k ∧ |inst.phi| ≤ (1 : ℝ) / 100}
  disjoint := Set.disjoint_left.2 fun inst hyes hno => by
    have h0 : (3 : ℝ) / 5 ≤ inst.phi := hyes.2.2.2
    have h1 : |inst.phi| ≤ (1 : ℝ) / 100 := hno.2.2.2
    linarith [(abs_le.mp h1).2]

theorem mem_kForrelationPromise_yes {n k : ℕ} {fs : Fin k → (Fin n → Bool) → Bool} :
    fs ∈ (kForrelationPromise n k).yes ↔
      (3 : ℝ) / 5 ≤ forrelation (fun i x => if fs i x then -1 else 1) := by
  rfl

theorem mem_kForrelationPromise_no {n k : ℕ} {fs : Fin k → (Fin n → Bool) → Bool} :
    fs ∈ (kForrelationPromise n k).no ↔
      |forrelation (fun i x => if fs i x then -1 else 1)| ≤ (1 : ℝ) / 100 := by
  rfl

theorem mem_explicitKForrelation_yes {inst : MultiHotInstance} :
    inst ∈ explicitKForrelation.yes ↔ inst.IsValidRestricted ∧ (3 : ℝ) / 5 ≤ inst.phi := by
  rfl

theorem mem_explicitKForrelation_no {inst : MultiHotInstance} :
    inst ∈ explicitKForrelation.no ↔ inst.IsValidRestricted ∧ |inst.phi| ≤ (1 : ℝ) / 100 := by
  rfl

theorem mem_explicitOddKForrelation_yes {inst : MultiHotInstance} :
    inst ∈ explicitOddKForrelation.yes ↔
      inst.IsValidRestricted ∧ Odd inst.k ∧ 3 ≤ inst.k ∧ (3 : ℝ) / 5 ≤ inst.phi := by
  rfl

theorem mem_explicitOddKForrelation_no {inst : MultiHotInstance} :
    inst ∈ explicitOddKForrelation.no ↔
      inst.IsValidRestricted ∧ Odd inst.k ∧ 3 ≤ inst.k ∧ |inst.phi| ≤ (1 : ℝ) / 100 := by
  rfl

theorem explicitOddKForrelation_yes_subset :
    explicitOddKForrelation.yes ⊆ explicitKForrelation.yes :=
  fun _ h => ⟨h.1, h.2.2.2⟩

theorem explicitOddKForrelation_no_subset :
    explicitOddKForrelation.no ⊆ explicitKForrelation.no :=
  fun _ h => ⟨h.1, h.2.2.2⟩

/-! ### The complexity class `PromiseBQP` -/

/-- **The complexity class `PromiseBQP`** (`main.tex:203, 249, 541`): promise problems solved with
bounded error `(2/3, 1/3)` by a polynomial-time uniform family of quantum circuits over
`{Hadamard, NOT, CNOT, Toffoli}` (`Cslib.Quantum.UniformCircuitFamily`). -/
def PromiseBQP {α : Type} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {Q | ∃ F : UniformCircuitFamily,
    (∀ a ∈ Q.yes, (2 : ℝ) / 3 ≤ F.acceptProb (enc a)) ∧
    (∀ a ∈ Q.no, F.acceptProb (enc a) ≤ (1 : ℝ) / 3)}

theorem mem_PromiseBQP_iff {α : Type} {enc : α ↪ List Bool} {Q : PromiseProblem α} :
    Q ∈ PromiseBQP enc ↔ ∃ F : UniformCircuitFamily,
      (∀ a ∈ Q.yes, (2 : ℝ) / 3 ≤ F.acceptProb (enc a)) ∧
      (∀ a ∈ Q.no, F.acceptProb (enc a) ≤ (1 : ℝ) / 3) := by
  rfl

/-- **`PromiseBQP` includes all `BQP` decision problems** (`main.tex:203, 471, 541`): a decision
problem lies in `Cslib.Complexity.BQP` if and only if its promise-problem lift lies in
`PromiseBQP`. -/
theorem ofSet_mem_PromiseBQP_iff {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    PromiseProblem.ofSet A ∈ PromiseBQP enc ↔ A ∈ BQP enc := by
  constructor
  · rintro ⟨F, hyes, hno⟩
    exact ⟨F, fun a => ⟨hyes a, hno a⟩⟩
  · rintro ⟨F, hF⟩
    exact ⟨F, fun a ha => (hF a).1 ha, fun a ha => (hF a).2 ha⟩

/-- **`PromiseBQP` from any constant gap**: if a uniform circuit family accepts yes-instances with
probability at least `c` and no-instances with probability at most `s` (`s < c`), then the promise
problem belongs to `PromiseBQP`. -/
theorem mem_PromiseBQP_of_gap {α : Type} {enc : α ↪ List Bool} {Q : PromiseProblem α}
    {s c : ℝ} (hsc : s < c) (F : UniformCircuitFamily)
    (hyes : ∀ a ∈ Q.yes, c ≤ F.acceptProb (enc a))
    (hno : ∀ a ∈ Q.no, F.acceptProb (enc a) ≤ s) :
    Q ∈ PromiseBQP enc := by
  rcases lt_or_ge s 0 with hs | hs
  · refine ⟨(F.threshold (fun _ => 0) (fun _ => 0) (.const _) (.const _)).appendNot,
      fun a _ => ?_, fun a ha => ?_⟩
    · rw [UniformCircuitFamily.acceptProb_appendNot,
        UniformCircuitFamily.acceptProb_threshold_eq_sum_choose]
      norm_num [Finset.filter_singleton]
    · linarith [hno a ha, F.acceptProb_nonneg (enc a)]
  set δ := (c - s) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set K : ℕ := ⌈1 / δ ^ 2⌉₊
  set T : ℕ := ⌊(K : ℝ) * ((s + c) / 2)⌋₊
  have hKδ : 1 ≤ (K : ℝ) * δ ^ 2 := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil (1 / δ ^ 2))
  have hexp : Real.exp (-2 * (K : ℝ) * δ ^ 2) ≤ 1 / 3 :=
    (Real.exp_le_exp.mpr (by nlinarith)).trans Real.exp_neg_two_le_one_third
  have hK : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : ℕ => K)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := .const _
  have hT : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : ℕ => T)
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := .const _
  refine ⟨F.threshold (fun _ => K) (fun _ => T) hK hT, fun a ha => ?_, fun a ha => ?_⟩
  · have hbound := F.one_sub_exp_le_acceptProb_threshold hK hT (enc a) hδ0.le <| by
      have hfl := Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (by linarith : 0 ≤ (s + c) / 2))
      nlinarith [hyes a ha, (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    linarith
  · exact (F.acceptProb_threshold_le_exp hK hT (enc a) hδ0.le <| by
      have hfl := Nat.lt_floor_add_one ((K : ℝ) * ((s + c) / 2))
      nlinarith [hno a ha, (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]).trans hexp

/-- A promise problem `Y` is **`PromiseBQP`-hard** when every problem in `PromiseBQP` reduces to
`Y` by a deterministic polynomial-time many-one reduction
(`Cslib.Complexity.PromiseProblem.PolyTimeReducible`). -/
def PromiseBQPHard {β : Type} (encB : β ↪ List Bool) (Y : PromiseProblem β) : Prop :=
  ∀ {α : Type} (encA : α ↪ List Bool) (X : PromiseProblem α),
    X ∈ PromiseBQP encA → PromiseProblem.PolyTimeReducible encA encB X Y

/-- A promise problem `Y` is **`PromiseBQP`-complete** when it belongs to `PromiseBQP` and is
`PromiseBQP`-hard (`main.tex:224, 305, 565`). -/
def PromiseBQPComplete {β : Type} (encB : β ↪ List Bool) (Y : PromiseProblem β) : Prop :=
  Y ∈ PromiseBQP encB ∧ PromiseBQPHard encB Y

theorem promiseBQPHard_iff {β : Type} {encB : β ↪ List Bool} {Y : PromiseProblem β} :
    PromiseBQPHard encB Y ↔
      ∀ {α : Type} (encA : α ↪ List Bool) (X : PromiseProblem α),
        X ∈ PromiseBQP encA → PromiseProblem.PolyTimeReducible encA encB X Y := by
  rfl

theorem promiseBQPComplete_iff {β : Type} {encB : β ↪ List Bool} {Y : PromiseProblem β} :
    PromiseBQPComplete encB Y ↔ Y ∈ PromiseBQP encB ∧ PromiseBQPHard encB Y := by
  rfl

theorem PromiseBQPHard.mono {β : Type} {encB : β ↪ List Bool} {Y Y' : PromiseProblem β}
    (hY : PromiseBQPHard encB Y) (hyes : Y.yes ⊆ Y'.yes) (hno : Y.no ⊆ Y'.no) :
    PromiseBQPHard encB Y' :=
  fun encA X hX => (hY encA X hX).trans (.of_subset hyes hno)

/-- Every decision problem in `BQP` reduces in polynomial time to any `PromiseBQP`-hard problem
(`main.tex:203-204, 249-250, 471`). -/
theorem PromiseBQPHard.reduces_BQP {β : Type} {encB : β ↪ List Bool} {Y : PromiseProblem β}
    (hY : PromiseBQPHard encB Y) {α : Type} {encA : α ↪ List Bool} {A : Set α}
    (hA : A ∈ BQP encA) :
    PromiseProblem.PolyTimeReducible encA encB (PromiseProblem.ofSet A) Y :=
  hY encA (PromiseProblem.ofSet A) (ofSet_mem_PromiseBQP_iff.mpr hA)

end Papers.arxiv_2207_05865
