module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erfan Abedi, Salman Beigi, Leila Taghavi,
   "Quantum Lazy Training", arXiv:2202.08232, https://arxiv.org/abs/2202.08232, DOI:
   https://doi.org/10.22331/q-2023-04-27-989. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Quantum.Clifford
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2202_08232.LightCone
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Layer Cycle Parameterized Quantum Circuit

This module formalizes the concrete `L = 2` cycle parameterized quantum circuit from Section 3
(`fig:LLayer`, Equations `eq:def-Rx`, `eq:f-example`) of Abedi, Beigi, and Taghavi, *Quantum Lazy
Training* (`arXiv:2202.08232`):

* Single-qubit Pauli rotation gates `rotXGate θ = exp(-i (θ / 2) X)` and
  `rotYGate x = exp(-i (x / 2) Y)` (proved equal to `NormedSpace.exp` of the Pauli generators)
  and controlled-`Z` gate `czGate = Cslib.Quantum.Gate.controlled Cslib.Quantum.Gate.pauliZ`.
* Cycle graph `cycleGraph m hm` (`m ≥ 3`, degree `2`) and the full `m`-qubit `L = 2` circuit
  `twoLayerCyclePQC m hm enc : GeometricallyLocalPQC m (2 * m) X (cycleGraph m hm)` with
  `derivBound = 1 / 2`.
-/

public section

namespace Papers.arxiv_2202_08232

open Matrix Finset Cslib.Quantum
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Single-qubit Pauli rotation gates and controlled-`Z` (`eq:def-Rx`) -/

section SingleQubitGates

/-- Single-qubit Pauli-`X` matrix on `Fin 1 → Bool`, reindexing `Cslib.Quantum.pauliX`. -/
noncomputable def pauliX1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Cslib.Quantum.pauliX.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool)

/-- Single-qubit Pauli-`Y` matrix on `Fin 1 → Bool`, reindexing `Cslib.Quantum.pauliY`. -/
noncomputable def pauliY1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Cslib.Quantum.pauliY.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool)

theorem pauliX1_apply (y x : Fin 1 → Bool) :
    pauliX1 y x = if y 0 = !x 0 then 1 else 0 := by
  change Cslib.Quantum.pauliX (y 0) (x 0) = _
  exact Cslib.Quantum.pauliX_apply (y 0) (x 0)

theorem pauliY1_apply (y x : Fin 1 → Bool) :
    pauliY1 y x = if y 0 = x 0 then 0 else if y 0 then Complex.I else -Complex.I := by
  change Cslib.Quantum.pauliY (y 0) (x 0) = _
  exact Cslib.Quantum.pauliY_apply (y 0) (x 0)

theorem pauliX1_isHermitian : pauliX1.IsHermitian := by
  rw [Matrix.IsHermitian, pauliX1, Matrix.conjTranspose_submatrix,
    Cslib.Quantum.pauliX_isHermitian.eq]

theorem pauliY1_isHermitian : pauliY1.IsHermitian := by
  rw [Matrix.IsHermitian, pauliY1, Matrix.conjTranspose_submatrix,
    Cslib.Quantum.pauliY_isHermitian.eq]

theorem pauliX1_mul_self : pauliX1 * pauliX1 = 1 := by
  unfold pauliX1
  rw [Matrix.submatrix_mul_equiv, Cslib.Quantum.pauliX_mul_self, Matrix.submatrix_one_equiv]

theorem pauliY1_mul_self : pauliY1 * pauliY1 = 1 := by
  unfold pauliY1
  rw [Matrix.submatrix_mul_equiv, Cslib.Quantum.pauliY_mul_self, Matrix.submatrix_one_equiv]

/-- Single-qubit Pauli-`X` gate in `Cslib.Quantum.Gate 1`. -/
noncomputable def pauliXGate : Cslib.Quantum.Gate 1 :=
  ⟨pauliX1, Matrix.submatrix_equiv_mem_unitary.mpr Cslib.Quantum.pauliX_mem_unitaryGroup⟩

/-- Euler formula for the matrix exponential of `-i t P` when `P² = 1`:
`exp((-i t) • P) = cos t • 1 + (-i sin t) • P`. -/
theorem exp_neg_I_smul_of_mul_self_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P * P = 1) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • P) =
      ((Real.cos t : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + (-Complex.I * (Real.sin t : ℂ)) • P := by
  open scoped Matrix.Norms.Operator in
  let A : Matrix ι ι ℂ := (-Complex.I) • P
  let f : ℝ → Matrix ι ι ℂ := fun s =>
    ((Real.cos s : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + (-Complex.I * (Real.sin s : ℂ)) • P
  have hf_deriv (s : ℝ) : HasDerivAt f (A * f s) s := by
    have h1 : HasDerivAt (fun u : ℝ => ((Real.cos u : ℝ) : ℂ)) ((-Real.sin s : ℝ) : ℂ) s := by
      have := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (Real.hasDerivAt_cos s)
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using this
    have h2 : HasDerivAt (fun u : ℝ => -Complex.I * ((Real.sin u : ℝ) : ℂ))
        (-Complex.I * ((Real.cos s : ℝ) : ℂ)) s := by
      have hsin := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (Real.hasDerivAt_sin s)
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using hsin.const_mul (-Complex.I)
    have h1s := h1.smul_const (1 : Matrix ι ι ℂ)
    have h2s := h2.smul_const P
    have hsum := h1s.fun_add h2s
    have hdeq : ((-Real.sin s : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
        (-Complex.I * ((Real.cos s : ℝ) : ℂ)) • P = A * f s := by
      simp only [A, f, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, hP, smul_smul,
        Complex.ofReal_neg]
      have hI2 : (-Complex.I * (Real.sin s : ℂ)) * (-Complex.I) = -(Real.sin s : ℂ) := by
        calc
          (-Complex.I * (Real.sin s : ℂ)) * (-Complex.I)
            = (Complex.I * Complex.I) * (Real.sin s : ℂ) := by ring
          _ = -(Real.sin s : ℂ) := by rw [Complex.I_mul_I]; ring
      have hIc : (Real.cos s : ℂ) * (-Complex.I) = -Complex.I * (Real.cos s : ℂ) := by ring
      rw [hI2, hIc, add_comm]
    exact hdeq ▸ hsum
  let E : ℝ → Matrix ι ι ℂ := fun s => NormedSpace.exp ((-s) • A)
  have hE_deriv (s : ℝ) : HasDerivAt E (-(E s * A)) s := by
    have hcomp := (hasDerivAt_exp_smul_const A (-s)).scomp s (hasDerivAt_neg s)
    have hdeq : (-1 : ℝ) • (NormedSpace.exp ((-s) • A) * A) = -(E s * A) := by
      simp only [E, neg_one_smul]
    exact hdeq ▸ hcomp
  let w : ℝ → Matrix ι ι ℂ := fun s => E s * f s
  have hw_deriv (s : ℝ) : HasDerivAt w 0 s := by
    have hmul := (hE_deriv s).fun_mul (hf_deriv s)
    have hdeq : -(E s * A) * f s + E s * (A * f s) = 0 := by
      rw [neg_mul, mul_assoc, neg_add_cancel]
    exact hdeq ▸ hmul
  have hw_const : w t = w 0 :=
    is_const_of_deriv_eq_zero (fun s => (hw_deriv s).differentiableAt)
      (fun s => (hw_deriv s).deriv) t 0
  have hw0 : w 0 = 1 := by
    simp [w, E, f, NormedSpace.exp_zero]
  rw [hw0] at hw_const
  have hsmul : t • A = (-Complex.I * (t : ℂ)) • P := by
    simp only [A]
    rw [← algebraMap_smul ℂ t (-Complex.I • P), smul_smul]
    change ((t : ℂ) * (-Complex.I)) • P = (-Complex.I * (t : ℂ)) • P
    rw [mul_comm]
  have hcomm : Commute (t • A) ((-t) • A) := (Commute.refl A).smul_left t |>.smul_right (-t)
  have hinv : NormedSpace.exp (t • A) * E t = 1 := by
    simp only [E]
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]
  symm
  calc
    f t = 1 * f t := (one_mul _).symm
    _ = (NormedSpace.exp (t • A) * E t) * f t := by rw [hinv]
    _ = NormedSpace.exp (t • A) * w t := by simp only [w, mul_assoc]
    _ = NormedSpace.exp (t • A) := by rw [hw_const, mul_one]
    _ = NormedSpace.exp ((-Complex.I * (t : ℂ)) • P) := by rw [hsmul]

/-- Helper proving `cos(t) • 1 - i sin(t) • P` is unitary whenever `P` is Hermitian with `P² = 1`.
-/
private theorem cos_sub_I_sin_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hsq : P * P = 1) (t : ℝ) :
    ((Real.cos t : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + (-Complex.I * (Real.sin t : ℂ)) • P ∈
      Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH.eq]
  have hstar1 : star ((Real.cos t : ℝ) : ℂ) = ((Real.cos t : ℝ) : ℂ) := Complex.conj_ofReal _
  have hstar2 : star (-Complex.I * (Real.sin t : ℂ)) = Complex.I * (Real.sin t : ℂ) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, map_neg, Complex.conj_I]
    ring
  rw [hstar1, hstar2, mul_add, add_mul, add_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, hsq, smul_smul]
  have hcs : ((Real.cos t : ℝ) : ℂ) * ((Real.cos t : ℝ) : ℂ) +
      (Complex.I * (Real.sin t : ℂ)) * (-Complex.I * (Real.sin t : ℂ)) = 1 := by
    have hI : (Complex.I * (Real.sin t : ℂ)) * (-Complex.I * (Real.sin t : ℂ)) =
        ((Real.sin t : ℝ) : ℂ) * ((Real.sin t : ℝ) : ℂ) := by
      calc
        (Complex.I * (Real.sin t : ℂ)) * (-Complex.I * (Real.sin t : ℂ))
          = -(Complex.I * Complex.I) * ((Real.sin t : ℂ) * (Real.sin t : ℂ)) := by ring
        _ = (Real.sin t : ℂ) * (Real.sin t : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hI, ← sq, ← sq, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have hcancel :
      (Complex.I * (Real.sin t : ℂ)) * ((Real.cos t : ℝ) : ℂ) +
        ((Real.cos t : ℝ) : ℂ) * (-Complex.I * (Real.sin t : ℂ)) = 0 := by ring
  calc
    (((Real.cos t : ℝ) : ℂ) * ((Real.cos t : ℝ) : ℂ)) • (1 : Matrix ι ι ℂ) +
        (((Real.cos t : ℝ) : ℂ) * (-Complex.I * (Real.sin t : ℂ))) • P +
      (((Complex.I * (Real.sin t : ℂ)) * ((Real.cos t : ℝ) : ℂ)) • P +
        ((Complex.I * (Real.sin t : ℂ)) * (-Complex.I * (Real.sin t : ℂ))) • (1 : Matrix ι ι ℂ))
      = (((Real.cos t : ℝ) : ℂ) * ((Real.cos t : ℝ) : ℂ) +
            (Complex.I * (Real.sin t : ℂ)) * (-Complex.I * (Real.sin t : ℂ))) •
            (1 : Matrix ι ι ℂ) +
          ((Complex.I * (Real.sin t : ℂ)) * ((Real.cos t : ℝ) : ℂ) +
            ((Real.cos t : ℝ) : ℂ) * (-Complex.I * (Real.sin t : ℂ))) • P := by
        rw [add_smul, add_smul]
        abel
    _ = 1 := by rw [hcs, hcancel, one_smul, zero_smul, add_zero]

/-- Single-qubit `X`-rotation gate `R_X(θ) = exp(-i (θ / 2) X)` (`eq:def-Rx`). -/
noncomputable def rotXGate (θ : ℝ) : Cslib.Quantum.Gate 1 :=
  ⟨((Real.cos (θ / 2) : ℝ) : ℂ) • 1 + (-Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliX1,
    cos_sub_I_sin_mem_unitaryGroup pauliX1_isHermitian pauliX1_mul_self (θ / 2)⟩

/-- Single-qubit `Y`-rotation gate `R_Y(x) = exp(-i (x / 2) Y)` (Section 3 Example). -/
noncomputable def rotYGate (x : ℝ) : Cslib.Quantum.Gate 1 :=
  ⟨((Real.cos (x / 2) : ℝ) : ℂ) • 1 + (-Complex.I * (Real.sin (x / 2) : ℂ)) • pauliY1,
    cos_sub_I_sin_mem_unitaryGroup pauliY1_isHermitian pauliY1_mul_self (x / 2)⟩

/-- Controlled-`Z` two-qubit gate `CZ = Gate.controlled Gate.pauliZ`. -/
noncomputable def czGate : Cslib.Quantum.Gate 2 :=
  Cslib.Quantum.Gate.controlled Cslib.Quantum.Gate.pauliZ

/-- `rotXGate θ` equals the matrix exponential `exp(-i (θ / 2) X)` (`eq:def-Rx`). -/
theorem rotXGate_eq_exp (θ : ℝ) :
    (rotXGate θ).1 = NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliX1) :=
  (exp_neg_I_smul_of_mul_self_one pauliX1_mul_self (θ / 2)).symm

/-- `rotYGate x` equals the matrix exponential `exp(-i (x / 2) Y)`. -/
theorem rotYGate_eq_exp (x : ℝ) :
    (rotYGate x).1 = NormedSpace.exp ((-Complex.I * ((x / 2 : ℝ) : ℂ)) • pauliY1) :=
  (exp_neg_I_smul_of_mul_self_one pauliY1_mul_self (x / 2)).symm

theorem rotXGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotXGate θ).1 y x =
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ) := by
  change (((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) +
    (-Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliX1) y x = _
  have heq : (y = x) ↔ y 0 = x 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, pauliX1_apply, smul_eq_mul,
    heq]
  cases y 0 <;> cases x 0 <;> simp

theorem rotYGate_apply (x : ℝ) (b c : Fin 1 → Bool) :
    (rotYGate x).1 b c =
      if b 0 = c 0 then (Real.cos (x / 2) : ℂ)
      else if b 0 then (Real.sin (x / 2) : ℂ) else -(Real.sin (x / 2) : ℂ) := by
  change (((Real.cos (x / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) +
    (-Complex.I * (Real.sin (x / 2) : ℂ)) • pauliY1) b c = _
  have heq : (b = c) ↔ b 0 = c 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, pauliY1_apply, smul_eq_mul,
    heq]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  cases b 0 <;> cases c 0 <;>
    simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_one, mul_zero, add_zero,
      zero_add]
  · calc
      -Complex.I * (Real.sin (x / 2) : ℂ) * -Complex.I
        = (Complex.I * Complex.I) * (Real.sin (x / 2) : ℂ) := by ring
      _ = -(Real.sin (x / 2) : ℂ) := by rw [hI2]; ring
  · calc
      -Complex.I * (Real.sin (x / 2) : ℂ) * Complex.I
        = -(Complex.I * Complex.I) * (Real.sin (x / 2) : ℂ) := by ring
      _ = (Real.sin (x / 2) : ℂ) := by rw [hI2]; ring

theorem czGate_apply (y x : Fin 2 → Bool) :
    (czGate).1 y x = if y = x then (if x 0 && x 1 then (-1 : ℂ) else 1) else 0 := by
  have heq : (y = x) ↔ (y 0 = x 0 ∧ y 1 = x 1) := by
    simp only [funext_iff, Fin.forall_fin_two, Fin.isValue]
  change (Cslib.Quantum.Gate.controlled Cslib.Quantum.Gate.pauliZ : Matrix _ _ ℂ) y x = _
  rw [Cslib.Quantum.Gate.controlled_apply, Cslib.Quantum.Gate.pauliZ_apply]
  by_cases h : y = x
  · subst h
    cases y 0 <;> cases y 1 <;> simp
  · have hne : ¬(y 0 = x 0 ∧ y 1 = x 1) := mt heq.mpr h
    simp only [h, ↓reduceIte]
    cases hy0 : y 0 <;> cases hx0 : x 0 <;> cases hy1 : y 1 <;> cases hx1 : x 1 <;> simp_all

end SingleQubitGates

/-! ### Cycle graph, wire embeddings, and the `L = 2` cycle PQC (`fig:LLayer`) -/

section CycleCircuit

/-- Cyclic successor on `Fin m` (`m ≥ 3`): `k ↦ (k + 1) mod m`. -/
def cycNext {m : ℕ} (hm : 3 ≤ m) (k : Fin m) : Fin m :=
  ⟨(k.1 + 1) % m, Nat.mod_lt _ (by omega)⟩

theorem cycNext_val {m : ℕ} (hm : 3 ≤ m) (k : Fin m) :
    (cycNext hm k).1 = (k.1 + 1) % m := by
  rfl

/-- Cyclic predecessor on `Fin m` (`m ≥ 3`): `k ↦ (k + m - 1) mod m`. -/
def cycPrev {m : ℕ} (hm : 3 ≤ m) (k : Fin m) : Fin m :=
  ⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩

theorem cycPrev_val {m : ℕ} (hm : 3 ≤ m) (k : Fin m) :
    (cycPrev hm k).1 = (k.1 + m - 1) % m := by
  rfl

theorem cycPrev_cycNext {m : ℕ} (hm : 3 ≤ m) (k : Fin m) :
    cycPrev hm (cycNext hm k) = k := by
  ext
  simp only [cycPrev, cycNext]
  by_cases hk : k.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hk]
    have h1 : k.1 + 1 + m - 1 = k.1 + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
  · have hk' : k.1 + 1 = m := by omega
    rw [hk', Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

theorem cycNext_cycPrev {m : ℕ} (hm : 3 ≤ m) (k : Fin m) :
    cycNext hm (cycPrev hm k) = k := by
  ext
  simp only [cycPrev, cycNext]
  by_cases hk : k.1 = 0
  · have hm1 : m - 1 < m := by omega
    have hm2 : m - 1 + 1 = m := by omega
    rw [hk, zero_add, Nat.mod_eq_of_lt hm1, hm2, Nat.mod_self]
  · have h1 : k.1 + m - 1 = (k.1 - 1) + m := by omega
    have h2 : k.1 - 1 < m := by omega
    have h3 : k.1 - 1 + 1 = k.1 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2, h3, Nat.mod_eq_of_lt k.2]

theorem cycNext_ne_self {m : ℕ} (hm : 3 ≤ m) (k : Fin m) : cycNext hm k ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  simp only [cycNext] at hv
  by_cases hk : k.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hk] at hv
    omega
  · have hk' : k.1 + 1 = m := by omega
    rw [hk', Nat.mod_self] at hv
    omega

theorem cycPrev_ne_self {m : ℕ} (hm : 3 ≤ m) (k : Fin m) : cycPrev hm k ≠ k := by
  intro h
  have := congrArg (cycNext hm) h
  rw [cycNext_cycPrev] at this
  exact cycNext_ne_self hm k this.symm

theorem cycPrev_ne_cycNext {m : ℕ} (hm : 3 ≤ m) (k : Fin m) : cycPrev hm k ≠ cycNext hm k := by
  intro h
  have hv := congrArg Fin.val h
  simp only [cycPrev, cycNext] at hv
  by_cases hk0 : k.1 = 0
  · have hm1 : m - 1 < m := by omega
    have h1m : 1 < m := by omega
    rw [hk0, zero_add, zero_add, Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt h1m] at hv
    omega
  · by_cases hk1 : k.1 + 1 < m
    · have h1 : k.1 + m - 1 = (k.1 - 1) + m := by omega
      have h2 : k.1 - 1 < m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt hk1] at hv
      omega
    · have hk' : k.1 + 1 = m := by omega
      have h1 : k.1 + m - 1 = (k.1 - 1) + m := by omega
      have h2 : k.1 - 1 < m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2, hk', Nat.mod_self] at hv
      omega

/-- The cycle graph `C_m` on `Fin m` (`m ≥ 3`), where each qubit `k` is adjacent to `k - 1` and
`k + 1` modulo `m`. -/
def cycleGraph (m : ℕ) (hm : 3 ≤ m) : SimpleGraph (Fin m) where
  Adj u v := v = cycNext hm u ∨ u = cycNext hm v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with h | h <;> exact cycNext_ne_self hm u h.symm⟩

theorem cycleGraph_adj (m : ℕ) (hm : 3 ≤ m) (u v : Fin m) :
    (cycleGraph m hm).Adj u v ↔ v = cycNext hm u ∨ u = cycNext hm v := by
  rfl

instance instDecidableRelCycleGraph (m : ℕ) (hm : 3 ≤ m) :
    DecidableRel (cycleGraph m hm).Adj := fun u v =>
  decidable_of_iff (v = cycNext hm u ∨ u = cycNext hm v) (cycleGraph_adj m hm u v).symm

theorem cycleGraph_degree_le (m : ℕ) (hm : 3 ≤ m) (v : Fin m) :
    (cycleGraph m hm).degree v ≤ 2 := by
  have hsub : (cycleGraph m hm).neighborFinset v ⊆ {cycPrev hm v, cycNext hm v} := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset, cycleGraph_adj] at hw
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hw with rfl | h
    · exact Or.inr rfl
    · left
      rw [h, cycPrev_cycNext]
  calc
    (cycleGraph m hm).degree v = ((cycleGraph m hm).neighborFinset v).card := rfl
    _ ≤ ({cycPrev hm v, cycNext hm v} : Finset (Fin m)).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-- Embedding of a single qubit `k` into an `m`-qubit register. -/
def singleWire {m : ℕ} (k : Fin m) : Fin 1 ↪ Fin m :=
  ⟨fun _ => k, fun i j _ => Subsingleton.elim i j⟩

@[simp]
theorem singleWire_apply {m : ℕ} (k : Fin m) (i : Fin 1) : singleWire k i = k := by
  rfl

theorem image_singleWire {m : ℕ} (k : Fin m) :
    Finset.univ.image (singleWire k) = {k} := by
  ext q
  simp [singleWire_apply, eq_comm]

/-- Embedding of two distinct qubits `(u, v)` into an `m`-qubit register. -/
def pairWire {m : ℕ} {u v : Fin m} (huv : u ≠ v) : Fin 2 ↪ Fin m :=
  ⟨fun i => if i = 0 then u else v, fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp]
theorem pairWire_zero {m : ℕ} {u v : Fin m} (huv : u ≠ v) : pairWire huv 0 = u := by
  rfl

@[simp]
theorem pairWire_one {m : ℕ} {u v : Fin m} (huv : u ≠ v) : pairWire huv 1 = v := by
  rfl

theorem image_pairWire {m : ℕ} {u v : Fin m} (huv : u ≠ v) :
    Finset.univ.image (pairWire huv) = {u, v} := by
  ext q
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl (pairWire_zero huv)
    · exact Or.inr (pairWire_one huv)
  · rintro (rfl | rfl)
    · exact ⟨0, pairWire_zero huv⟩
    · exact ⟨1, pairWire_one huv⟩

/-- Any placed gate `Cslib.Quantum.place A U` is supported on the image of `A`. -/
theorem supportedOn_place {m k : ℕ} (A : Fin k ↪ Fin m) (U : Cslib.Quantum.Gate k) :
    SupportedOn (Finset.univ.image A) (Cslib.Quantum.place A U).1 where
  eq_zero_of_ne_off y x q hq hne := by
    rw [Cslib.Quantum.place_apply]
    refine ite_eq_right fun hall => ?_
    exfalso
    apply hne
    apply hall q
    rintro ⟨i, rfl⟩
    exact hq (Finset.mem_image_of_mem A (Finset.mem_univ i))
  congr_on y₁ x₁ y₂ x₂ h₁ h₂ hy hx := by
    rw [Cslib.Quantum.place_apply, Cslib.Quantum.place_apply]
    have hcond (y x : Fin m → Bool) (h : ∀ q, q ∉ Finset.univ.image A → y q = x q) :
        ∀ q, (¬∃ i, A i = q) → y q = x q := fun q hq =>
      h q fun hmem => by
        rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
        exact hq ⟨i, hi⟩
    have _ := hcond y₁ x₁ h₁
    have _ := hcond y₂ x₂ h₂
    split_ifs
    have hyA : y₁ ∘ A = y₂ ∘ A :=
      funext fun i => hy (A i) (Finset.mem_image_of_mem A (Finset.mem_univ i))
    have hxA : x₁ ∘ A = x₂ ∘ A :=
      funext fun i => hx (A i) (Finset.mem_image_of_mem A (Finset.mem_univ i))
    rw [hyA, hxA]

/-- Placing a controlled-`Z` gate produces a diagonal matrix with phase `-1` iff both qubits
are `1`. -/
theorem place_czGate_apply {m : ℕ} {u v : Fin m} (huv : u ≠ v) (y x : Fin m → Bool) :
    (Cslib.Quantum.place (pairWire huv) czGate).1 y x =
      if y = x then (if x u && x v then (-1 : ℂ) else 1) else 0 := by
  rw [Cslib.Quantum.place_apply, czGate_apply]
  have hiff :
      ((∀ j, (¬∃ i, pairWire huv i = j) → y j = x j) ∧ y ∘ pairWire huv = x ∘ pairWire huv) ↔
        y = x := by
    constructor
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hj : ∃ i, pairWire huv i = j
      · rcases hj with ⟨i, rfl⟩
        exact congrFun hon i
      · exact hoff j hj
    · rintro rfl
      exact ⟨fun _ _ => rfl, rfl⟩
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, implies_true, Function.comp_apply, pairWire_zero, pairWire_one]
  · simp only [hyx, ↓reduceIte]
    by_cases h1 : ∀ j, (¬∃ i, pairWire huv i = j) → y j = x j
    · by_cases h2 : y ∘ pairWire huv = x ∘ pairWire huv
      · exact absurd (hiff.mp ⟨h1, h2⟩) hyx
      · simp only [h2, ↓reduceIte, ite_self]
    · simp only [h1, ↓reduceIte]

/-- Placing Pauli-`Z` on qubit `k` produces a diagonal matrix with `±1` entries. -/
theorem place_pauliZ_apply {m : ℕ} (k : Fin m) (y x : Fin m → Bool) :
    (Cslib.Quantum.place (singleWire k) Cslib.Quantum.Gate.pauliZ).1 y x =
      if y = x then (if x k then (-1 : ℂ) else 1) else 0 := by
  rw [Cslib.Quantum.place_apply, Cslib.Quantum.Gate.pauliZ_apply]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, implies_true, Function.comp_apply, singleWire_apply]
  · simp only [hyx, ↓reduceIte]
    by_cases h1 : ∀ j, (¬∃ i, singleWire k i = j) → y j = x j
    · by_cases h2 : (y ∘ singleWire k) 0 = (x ∘ singleWire k) 0
      · exfalso
        apply hyx
        funext j
        by_cases hjk : j = k
        · subst hjk
          simpa only [Function.comp_apply, singleWire_apply] using h2
        · exact h1 j fun ⟨i, hi⟩ => hjk hi.symm
      · simp only [h2, ↓reduceIte, ite_self]
    · simp only [h1, ↓reduceIte]

/-- Any two diagonal matrices commute. -/
theorem commute_of_isDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} {dA dB : ι → ℂ}
    (hA : ∀ y x, A y x = if y = x then dA x else 0)
    (hB : ∀ y x, B y x = if y = x then dB x else 0) :
    A * B = B * A := by
  ext y x
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : ∑ z, A y z * B z x = if y = x then dA y * dB y else 0 := by
    simp_rw [hA, hB]
    rw [Finset.sum_eq_single y]
    · by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx]
    · intro z _ hzy
      simp [Ne.symm hzy]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : ∑ z, B y z * A z x = if y = x then dB y * dA y else 0 := by
    simp_rw [hA, hB]
    rw [Finset.sum_eq_single y]
    · by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx]
    · intro z _ hzy
      simp [Ne.symm hzy]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR, mul_comm (dA y)]

/-- First-layer parameter index `θ_k` (`0 ≤ k < m`) in `Fin (2 * m)`. -/
def param1 (m : ℕ) (k : Fin m) : Fin (2 * m) :=
  ⟨k.1, by omega⟩

/-- Second-layer parameter index `θ_{m + k}` (`m ≤ m + k < 2 * m`) in `Fin (2 * m)`. -/
def param2 (m : ℕ) (k : Fin m) : Fin (2 * m) :=
  ⟨m + k.1, by omega⟩

theorem param1_ne_param2 (m : ℕ) (k k' : Fin m) : param1 m k ≠ param2 m k' := by
  intro h
  have hv := congrArg Fin.val h
  simp only [param1, param2] at hv
  omega

theorem param1_injective (m : ℕ) : Function.Injective (param1 m) := by
  intro a b h
  ext
  simpa only [param1, Fin.mk.injEq] using h

theorem param2_injective (m : ℕ) : Function.Injective (param2 m) := by
  intro a b h
  ext
  have hv := congrArg Fin.val h
  simp only [param2] at hv
  omega

/-- Qubit site `j mod m` hosting parameter `j : Fin (2 * m)`. -/
def cycleParamSite (m : ℕ) (hm : 3 ≤ m) (j : Fin (2 * m)) : Fin m :=
  ⟨j.1 % m, Nat.mod_lt _ (by omega)⟩

theorem cycleParamSite_param1 (m : ℕ) (hm : 3 ≤ m) (k : Fin m) :
    cycleParamSite m hm (param1 m k) = k := by
  ext
  simp [cycleParamSite, param1, Nat.mod_eq_of_lt k.2]

theorem cycleParamSite_param2 (m : ℕ) (hm : 3 ≤ m) (k : Fin m) :
    cycleParamSite m hm (param2 m k) = k := by
  ext
  simp [cycleParamSite, param2, Nat.add_mod_left, Nat.mod_eq_of_lt k.2]

theorem card_cycleParamSite_le (m : ℕ) (hm : 3 ≤ m) (v : Fin m) :
    (Finset.univ.filter fun j : Fin (2 * m) => cycleParamSite m hm j = v).card ≤ 2 := by
  have hsub : (Finset.univ.filter fun j : Fin (2 * m) => cycleParamSite m hm j = v) ⊆
      {param1 m v, param2 m v} := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hval := congrArg Fin.val hj
    simp only [cycleParamSite] at hval
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_cases hlt : j.1 < m
    · left
      ext
      simp only [param1]
      rw [← hval, Nat.mod_eq_of_lt hlt]
    · right
      ext
      simp only [param2]
      have hsubm : j.1 = m + (j.1 - m) := by omega
      have hjm : j.1 - m < m := by omega
      have hmod : j.1 % m = j.1 - m := by
        conv_lhs => rw [hsubm]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hjm]
      omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Placed single-qubit gate `R_{Y_k}(enc x k)` (no circuit parameters). -/
noncomputable def encGate {m : ℕ} {X : Type*} (enc : X → Fin m → ℝ) (k : Fin m) :
    ParamGate m (2 * m) X where
  support := {k}
  paramSupport := ∅
  unitary := fun _ x => Cslib.Quantum.place (singleWire k) (rotYGate (enc x k))
  supported := fun _ x => by
    rw [← image_singleWire k]
    exact supportedOn_place (singleWire k) _
  param_indep := fun _ _ _ _ => rfl

/-- Placed single-qubit parameterized gate `R_{X_k}(θ_{idx k})`. -/
noncomputable def rxParamGate {m : ℕ} {X : Type*} (idx : Fin m → Fin (2 * m)) (k : Fin m) :
    ParamGate m (2 * m) X where
  support := {k}
  paramSupport := {idx k}
  unitary := fun Θ _ => Cslib.Quantum.place (singleWire k) (rotXGate (Θ.ofLp (idx k)))
  supported := fun Θ _ => by
    rw [← image_singleWire k]
    exact supportedOn_place (singleWire k) _
  param_indep := fun Θ Θ' _ h => by
    rw [h (idx k) (Finset.mem_singleton_self _)]

/-- Placed controlled-`Z` gate `CZ_{k, k+1}` on an edge of the cycle graph. -/
noncomputable def czCycleGate {m : ℕ} (hm : 3 ≤ m) {X : Type*} (k : Fin m) :
    ParamGate m (2 * m) X where
  support := {k, cycNext hm k}
  paramSupport := ∅
  unitary := fun _ _ => Cslib.Quantum.place (pairWire (cycNext_ne_self hm k).symm) czGate
  supported := fun _ _ => by
    rw [← image_pairWire (cycNext_ne_self hm k).symm]
    exact supportedOn_place _ _
  param_indep := fun _ _ _ _ => rfl

/-- Commutation of any two single-qubit gates on `Fin m`. -/
theorem singleGate_commute {m : ℕ} {k₁ k₂ : Fin m} (U₁ U₂ : Cslib.Quantum.Gate 1)
    (hself : k₁ = k₂ → U₁ * U₂ = U₂ * U₁) :
    Cslib.Quantum.place (singleWire k₁) U₁ * Cslib.Quantum.place (singleWire k₂) U₂ =
      Cslib.Quantum.place (singleWire k₂) U₂ * Cslib.Quantum.place (singleWire k₁) U₁ := by
  by_cases h : k₁ = k₂
  · subst h
    rw [← map_mul, ← map_mul, hself rfl]
  · apply Subtype.ext
    simp only [Submonoid.coe_mul]
    have hdisj : Disjoint (Finset.univ.image (singleWire k₁))
        (Finset.univ.image (singleWire k₂)) := by
      rw [image_singleWire, image_singleWire, Finset.disjoint_singleton]
      exact h
    exact (supportedOn_place (singleWire k₁) U₁).commute_of_disjoint hdisj
      (supportedOn_place (singleWire k₂) U₂)

/-- Encoding layer `U_enc(x) = ∏_{j=1}^m R_{Y_j}(x̂_j)`. -/
noncomputable def encLayer {m : ℕ} (hm : 3 ≤ m) {X : Type*} (enc : X → Fin m → ℝ) :
    LocalLayer m (2 * m) X (cycleGraph m hm) where
  gates := (List.finRange m).map (encGate enc)
  graph_local := by
    intro g hg u hu v hv
    rcases List.mem_map.mp hg with ⟨k, _, rfl⟩
    simp only [encGate, Finset.mem_singleton] at hu hv
    exact Or.inl (hu.trans hv.symm)
  commute := by
    intro g₁ hg₁ g₂ hg₂ Θ x
    rcases List.mem_map.mp hg₁ with ⟨k₁, _, rfl⟩
    rcases List.mem_map.mp hg₂ with ⟨k₂, _, rfl⟩
    exact singleGate_commute _ _ (fun h => by subst h; rfl)

/-- Parameterized single-qubit `X`-rotation layer `∏_{j=1}^m R_{X_j}(θ_{idx j})`. -/
noncomputable def rxLayer {m : ℕ} (hm : 3 ≤ m) {X : Type*} (idx : Fin m → Fin (2 * m)) :
    LocalLayer m (2 * m) X (cycleGraph m hm) where
  gates := (List.finRange m).map (rxParamGate idx)
  graph_local := by
    intro g hg u hu v hv
    rcases List.mem_map.mp hg with ⟨k, _, rfl⟩
    simp only [rxParamGate, Finset.mem_singleton] at hu hv
    exact Or.inl (hu.trans hv.symm)
  commute := by
    intro g₁ hg₁ g₂ hg₂ Θ x
    rcases List.mem_map.mp hg₁ with ⟨k₁, _, rfl⟩
    rcases List.mem_map.mp hg₂ with ⟨k₂, _, rfl⟩
    exact singleGate_commute _ _ (fun h => by subst h; rfl)

/-- Entangling cycle layer `∏_{k=1}^m CZ_{k, k+1}`. -/
noncomputable def czCycleLayer {m : ℕ} (hm : 3 ≤ m) {X : Type*} :
    LocalLayer m (2 * m) X (cycleGraph m hm) where
  gates := (List.finRange m).map (czCycleGate hm)
  graph_local := by
    intro g hg u hu v hv
    rcases List.mem_map.mp hg with ⟨k, _, rfl⟩
    simp only [czCycleGate, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
  commute := by
    intro g₁ hg₁ g₂ hg₂ Θ x
    rcases List.mem_map.mp hg₁ with ⟨k₁, _, rfl⟩
    rcases List.mem_map.mp hg₂ with ⟨k₂, _, rfl⟩
    apply Subtype.ext
    simp only [Submonoid.coe_mul, czCycleGate]
    exact commute_of_isDiag
      (place_czGate_apply (cycNext_ne_self hm k₁).symm)
      (place_czGate_apply (cycNext_ne_self hm k₂).symm)

/-- The 5 commuting layers of the `L = 2` cycle circuit (`fig:LLayer`):
`[encLayer, rxLayer param1, czCycleLayer, rxLayer param2, czCycleLayer]`. -/
noncomputable def twoLayerCycleLayers {m : ℕ} (hm : 3 ≤ m) {X : Type*} (enc : X → Fin m → ℝ) :
    List (LocalLayer m (2 * m) X (cycleGraph m hm)) :=
  [encLayer hm enc, rxLayer hm (param1 m), czCycleLayer hm, rxLayer hm (param2 m), czCycleLayer hm]

theorem encGate_support {m : ℕ} {X : Type*} (enc : X → Fin m → ℝ) (k : Fin m) :
    (encGate enc k).support = {k} := by rfl

theorem encGate_unitary {m : ℕ} {X : Type*} (enc : X → Fin m → ℝ) (k : Fin m)
    (Θ : EuclideanSpace ℝ (Fin (2 * m))) (x : X) :
    (encGate enc k).unitary Θ x = Cslib.Quantum.place (singleWire k) (rotYGate (enc x k)) := by rfl

theorem rxParamGate_support {m : ℕ} {X : Type*} (idx : Fin m → Fin (2 * m)) (k : Fin m) :
    (rxParamGate idx k (X := X)).support = {k} := by rfl

theorem rxParamGate_unitary {m : ℕ} {X : Type*} (idx : Fin m → Fin (2 * m)) (k : Fin m)
    (Θ : EuclideanSpace ℝ (Fin (2 * m))) (x : X) :
    (rxParamGate idx k).unitary Θ x =
      Cslib.Quantum.place (singleWire k) (rotXGate (Θ.ofLp (idx k))) := by rfl

theorem czCycleGate_support {m : ℕ} (hm : 3 ≤ m) {X : Type*} (k : Fin m) :
    (czCycleGate hm k (X := X)).support = {k, cycNext hm k} := by rfl

theorem czCycleGate_unitary {m : ℕ} (hm : 3 ≤ m) {X : Type*} (k : Fin m)
    (Θ : EuclideanSpace ℝ (Fin (2 * m))) (x : X) :
    (czCycleGate hm k).unitary Θ x =
      Cslib.Quantum.place (pairWire (cycNext_ne_self hm k).symm) czGate := by rfl

theorem encLayer_gates {m : ℕ} (hm : 3 ≤ m) {X : Type*} (enc : X → Fin m → ℝ) :
    (encLayer hm enc).gates = (List.finRange m).map (encGate enc) := by rfl

theorem rxLayer_gates {m : ℕ} (hm : 3 ≤ m) {X : Type*} (idx : Fin m → Fin (2 * m)) :
    (rxLayer hm idx (X := X)).gates = (List.finRange m).map (rxParamGate idx) := by rfl

theorem czCycleLayer_gates {m : ℕ} (hm : 3 ≤ m) {X : Type*} :
    (czCycleLayer hm (X := X)).gates = (List.finRange m).map (czCycleGate hm) := by rfl

theorem twoLayerCycleLayers_eq {m : ℕ} (hm : 3 ≤ m) {X : Type*} (enc : X → Fin m → ℝ) :
    twoLayerCycleLayers hm enc =
      [encLayer hm enc, rxLayer hm (param1 m), czCycleLayer hm,
        rxLayer hm (param2 m), czCycleLayer hm] := by rfl

/-! ### Smoothness and exact derivative bounds (`c = 1 / 2`) for `twoLayerCycleLayers` -/

/-- Operator-norm bound `‖toEuclideanCLM U.1‖ ≤ 1` for any unitary matrix `U`. -/
private theorem opNorm_toEuclideanCLM_unitary_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U.1‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  have h : Matrix.toEuclideanCLM (𝕜 := ℂ) U.1 v =
      Unitary.linearIsometryEquiv
        ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) U.1, Unitary.map_mem _ U.2⟩ v := rfl
  rw [h, LinearIsometryEquiv.norm_map, one_mul]

/-- Linear map placing an arbitrary single-qubit matrix `A` on qubit `k` as a CLM on `Qubits m`. -/
private noncomputable def placeSingleOp {m : ℕ} (k : Fin m) :
    Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ →ₗ[ℂ]
      (Cslib.Quantum.Qubits m →L[ℂ] Cslib.Quantum.Qubits m) where
  toFun A := Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun y x : Fin m → Bool =>
    if ∀ j, j ≠ k → y j = x j then A (fun _ => y k) (fun _ => x k) else 0)
  map_add' A B := by
    rw [← map_add]
    congr 1
    ext y x
    simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c A := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext y x
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp

private theorem placeSingleOp_unitary {m : ℕ} (k : Fin m) (U : Cslib.Quantum.Gate 1) :
    placeSingleOp k U.1 =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Cslib.Quantum.place (singleWire k) U).1 := by
  change Matrix.toEuclideanCLM (𝕜 := ℂ) _ = _
  congr 1
  ext y x
  rw [Matrix.of_apply, Cslib.Quantum.place_apply]
  have hiff : (∀ j, j ≠ k → y j = x j) ↔ (∀ j, (¬∃ i, singleWire k i = j) → y j = x j) := by
    simp [singleWire_apply, eq_comm]
  rw [if_congr hiff rfl rfl]
  split_ifs with h
  · rfl
  · rfl

private theorem placeSingleOp_rotX {m : ℕ} (k : Fin m) (θ : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (Cslib.Quantum.place (singleWire k) (rotXGate θ)).1 =
      ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Cslib.Quantum.Qubits m →L[ℂ] Cslib.Quantum.Qubits m) +
        (-Complex.I * (Real.sin (θ / 2) : ℂ)) •
          Matrix.toEuclideanCLM (𝕜 := ℂ) (Cslib.Quantum.place (singleWire k) pauliXGate).1 := by
  rw [← placeSingleOp_unitary]
  change placeSingleOp k
      (((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) +
        (-Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliX1) = _
  rw [map_add, map_smul, map_smul, ← placeSingleOp_unitary k pauliXGate]
  congr 1
  have h1 : placeSingleOp k (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) = 1 := by
    simpa only [placeSingleOp_unitary, map_one, OneMemClass.coe_one] using
      (placeSingleOp_unitary k (1 : Cslib.Quantum.Gate 1))
  rw [h1]

/-- Smoothness (`C^2`) of `Θ ↦ toEuclideanCLM (rxLayer hm idx).unitary Θ x`. -/
private theorem contDiff_rxLayer_op {m : ℕ} (hm : 3 ≤ m) {X : Type*}
    (idx : Fin m → Fin (2 * m)) (x : X) :
    ContDiff ℝ 2 (fun Θ : EuclideanSpace ℝ (Fin (2 * m)) =>
      Matrix.toEuclideanCLM (𝕜 := ℂ) ((rxLayer hm idx).unitary Θ x).1) := by
  have hprod : ∀ (l : List (Fin m)),
      ContDiff ℝ 2 (fun Θ : EuclideanSpace ℝ (Fin (2 * m)) =>
        Matrix.toEuclideanCLM (𝕜 := ℂ)
          ((l.map fun k => Cslib.Quantum.place (singleWire k)
            (rotXGate (Θ.ofLp (idx k)))).prod).1) := by
    intro l
    induction l with
    | nil =>
      simpa only [List.map_nil, List.prod_nil, OneMemClass.coe_one, map_one] using contDiff_const
    | cons k rest ih =>
      simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul, map_mul]
      refine ContDiff.mul ?_ ih
      have hcoord : ContDiff ℝ 2 (fun Θ : EuclideanSpace ℝ (Fin (2 * m)) => Θ.ofLp (idx k) / 2) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (idx k)).contDiff).div_const 2
      have hcos : ContDiff ℝ 2 (fun Θ : EuclideanSpace ℝ (Fin (2 * m)) =>
          ((Real.cos (Θ.ofLp (idx k) / 2) : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp hcoord)
      have hsin : ContDiff ℝ 2 (fun Θ : EuclideanSpace ℝ (Fin (2 * m)) =>
          -Complex.I * ((Real.sin (Θ.ofLp (idx k) / 2) : ℝ) : ℂ)) :=
        contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp hcoord))
      have heq : (fun Θ : EuclideanSpace ℝ (Fin (2 * m)) =>
          Matrix.toEuclideanCLM (𝕜 := ℂ)
            (Cslib.Quantum.place (singleWire k) (rotXGate (Θ.ofLp (idx k)))).1) =
          fun Θ => ((Real.cos (Θ.ofLp (idx k) / 2) : ℝ) : ℂ) •
              (1 : Cslib.Quantum.Qubits m →L[ℂ] Cslib.Quantum.Qubits m) +
            (-Complex.I * (Real.sin (Θ.ofLp (idx k) / 2) : ℂ)) •
              Matrix.toEuclideanCLM (𝕜 := ℂ) (Cslib.Quantum.place (singleWire k) pauliXGate).1 :=
        funext fun Θ => placeSingleOp_rotX k (Θ.ofLp (idx k))
      rw [heq]
      exact (hcos.smul contDiff_const).add (hsin.smul contDiff_const)
  have hfun : (fun Θ : EuclideanSpace ℝ (Fin (2 * m)) =>
      Matrix.toEuclideanCLM (𝕜 := ℂ) ((rxLayer hm idx).unitary Θ x).1) =
      fun Θ => Matrix.toEuclideanCLM (𝕜 := ℂ)
        (((List.finRange m).map fun k =>
          Cslib.Quantum.place (singleWire k) (rotXGate (Θ.ofLp (idx k)))).prod).1 := by
    ext Θ
    rw [LocalLayer.unitary_eq_prod]
    simp only [rxLayer, List.map_map, Function.comp_def, rxParamGate]
  rw [hfun]
  exact hprod (List.finRange m)

/-- Derivative of `s ↦ toEuclideanCLM (place (singleWire k) (rotXGate s))` is
`(-I / 2) • X_k * R_{X_k}(s)`. -/
private theorem hasDerivAt_place_rotX {m : ℕ} (k : Fin m) (s : ℝ) :
    HasDerivAt
      (fun u : ℝ =>
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Cslib.Quantum.place (singleWire k) (rotXGate u)).1)
      ((-Complex.I / 2) •
        Matrix.toEuclideanCLM (𝕜 := ℂ)
          ((Cslib.Quantum.place (singleWire k) pauliXGate *
            Cslib.Quantum.place (singleWire k) (rotXGate s)).1)) s := by
  have heq : (fun u : ℝ =>
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Cslib.Quantum.place (singleWire k) (rotXGate u)).1) =
      fun u => ((Real.cos (u / 2) : ℝ) : ℂ) •
          (1 : Cslib.Quantum.Qubits m →L[ℂ] Cslib.Quantum.Qubits m) +
        (-Complex.I * (Real.sin (u / 2) : ℂ)) •
          Matrix.toEuclideanCLM (𝕜 := ℂ) (Cslib.Quantum.place (singleWire k) pauliXGate).1 :=
    funext (placeSingleOp_rotX k)
  rw [heq]
  have hhalf : HasDerivAt (fun u : ℝ => u / 2) (1 / 2 : ℝ) s :=
    (hasDerivAt_id s).div_const 2
  have hcos : HasDerivAt (fun u : ℝ => ((Real.cos (u / 2) : ℝ) : ℂ))
      (((-Real.sin (s / 2) * (1 / 2) : ℝ)) : ℂ) s := by
    have h1 := (Real.hasDerivAt_cos (s / 2)).comp s hhalf
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1
  have hsin : HasDerivAt (fun u : ℝ => -Complex.I * ((Real.sin (u / 2) : ℝ) : ℂ))
      (-Complex.I * (((Real.cos (s / 2) * (1 / 2) : ℝ)) : ℂ)) s := by
    have h1 := (Real.hasDerivAt_sin (s / 2)).comp s hhalf
    have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using h2.const_mul (-Complex.I)
  convert (hcos.smul_const (1 : Cslib.Quantum.Qubits m →L[ℂ] Cslib.Quantum.Qubits m)).fun_add
    (hsin.smul_const
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (Cslib.Quantum.place (singleWire k) pauliXGate).1)) using 1
  rw [Submonoid.coe_mul, map_mul, placeSingleOp_rotX k s, mul_add, Algebra.mul_smul_comm,
    Algebra.mul_smul_comm, mul_one]
  have hXsq :
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Cslib.Quantum.place (singleWire k) pauliXGate).1 *
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Cslib.Quantum.place (singleWire k) pauliXGate).1 = 1 := by
    rw [← map_mul, ← Submonoid.coe_mul, ← map_mul]
    have h1 : pauliXGate * pauliXGate = 1 := Subtype.ext pauliX1_mul_self
    rw [h1, map_one, OneMemClass.coe_one, map_one]
  rw [hXsq, smul_add, smul_smul, smul_smul]
  have hc1 : (-Complex.I / 2) * (-Complex.I * (Real.sin (s / 2) : ℂ)) =
      (((-Real.sin (s / 2) * (1 / 2) : ℝ)) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    calc
      (-Complex.I / 2) * (-Complex.I * (Real.sin (s / 2) : ℂ))
        = (Complex.I * Complex.I) * ((Real.sin (s / 2) : ℂ) / 2) := by ring
      _ = -(Real.sin (s / 2) : ℂ) * (1 / 2) := by rw [Complex.I_mul_I]; ring
  have hc2 : (-Complex.I / 2) * (Real.cos (s / 2) : ℂ) =
      -Complex.I * (((Real.cos (s / 2) * (1 / 2) : ℝ)) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  rw [hc1, hc2, add_comm]

/-- Partial derivative of `rxLayer hm idx` along parameter `j`:
equals `(-I / 2) • X_q * rxLayer` if `j = idx q` (for the unique `q`) and `0` if `j ∉ range idx`.
-/
private theorem partialDeriv_rxLayer_op {m : ℕ} (hm : 3 ≤ m) {X : Type*}
    {idx : Fin m → Fin (2 * m)} (hinj : Function.Injective idx)
    (j : Fin (2 * m)) (Θ : EuclideanSpace ℝ (Fin (2 * m))) (x : X) :
    (∀ q : Fin m, idx q = j →
      partialDeriv j (fun θ => Matrix.toEuclideanCLM (𝕜 := ℂ) ((rxLayer hm idx).unitary θ x).1) Θ =
        (-Complex.I / 2) • Matrix.toEuclideanCLM (𝕜 := ℂ)
          ((Cslib.Quantum.place (singleWire q) pauliXGate * (rxLayer hm idx).unitary Θ x).1)) ∧
    ((∀ q : Fin m, idx q ≠ j) →
      partialDeriv j (fun θ => Matrix.toEuclideanCLM (𝕜 := ℂ) ((rxLayer hm idx).unitary θ x).1) Θ =
        0) := by
  have hprod : ∀ (l : List (Fin m)), l.Nodup →
      let F (θ : EuclideanSpace ℝ (Fin (2 * m))) :=
        (l.map fun k => Cslib.Quantum.place (singleWire k) (rotXGate (θ.ofLp (idx k)))).prod
      (∀ q ∈ l, idx q = j →
        HasDerivAt (fun s => Matrix.toEuclideanCLM (𝕜 := ℂ) (F (updateCoord Θ j s)).1)
          ((-Complex.I / 2) • Matrix.toEuclideanCLM (𝕜 := ℂ)
            ((Cslib.Quantum.place (singleWire q) pauliXGate * F Θ).1)) (Θ.ofLp j)) ∧
      ((∀ q ∈ l, idx q ≠ j) →
        HasDerivAt (fun s => Matrix.toEuclideanCLM (𝕜 := ℂ) (F (updateCoord Θ j s)).1) 0
          (Θ.ofLp j)) := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨fun _ h => absurd h (List.not_mem_nil), fun _ => ?_⟩
      simpa only [List.map_nil, List.prod_nil, OneMemClass.coe_one, map_one] using
        hasDerivAt_const (Θ.ofLp j) (1 : Cslib.Quantum.Qubits m →L[ℂ] Cslib.Quantum.Qubits m)
    | cons k rest ih =>
      intro hnd
      obtain ⟨hk_not, hnd_rest⟩ := List.nodup_cons.mp hnd
      obtain ⟨ih_in, ih_out⟩ := ih hnd_rest
      have hcomm_X (q : Fin m) (hqk : q ≠ k) (θ : EuclideanSpace ℝ (Fin (2 * m))) :
          Cslib.Quantum.place (singleWire k) (rotXGate (θ.ofLp (idx k))) *
            Cslib.Quantum.place (singleWire q) pauliXGate =
          Cslib.Quantum.place (singleWire q) pauliXGate *
            Cslib.Quantum.place (singleWire k) (rotXGate (θ.ofLp (idx k))) :=
        singleGate_commute _ _ (fun h => absurd h.symm hqk)
      refine ⟨fun q hq hqj => ?_, fun hall => ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq_rest
        · have hrest_out : ∀ q' ∈ rest, idx q' ≠ j := by
            intro q' hq' heq
            have : q' = q := hinj (heq.trans hqj.symm)
            exact hk_not (this ▸ hq')
          have h1 : HasDerivAt
              (fun s => Matrix.toEuclideanCLM (𝕜 := ℂ)
                (Cslib.Quantum.place (singleWire q)
                  (rotXGate ((updateCoord Θ j s).ofLp (idx q)))).1)
              ((-Complex.I / 2) • Matrix.toEuclideanCLM (𝕜 := ℂ)
                ((Cslib.Quantum.place (singleWire q) pauliXGate *
                  Cslib.Quantum.place (singleWire q) (rotXGate (Θ.ofLp (idx q)))).1))
              (Θ.ofLp j) := by
            subst hqj
            simpa only [updateCoord_ofLp_same] using hasDerivAt_place_rotX q (Θ.ofLp (idx q))
          have h2 := ih_out hrest_out
          have hmul := h1.fun_mul h2
          have hfun : (fun s => Matrix.toEuclideanCLM (𝕜 := ℂ)
              (((q :: rest).map fun k =>
                Cslib.Quantum.place (singleWire k)
                  (rotXGate ((updateCoord Θ j s).ofLp (idx k)))).prod).1) =
              fun s => Matrix.toEuclideanCLM (𝕜 := ℂ)
                (Cslib.Quantum.place (singleWire q)
                  (rotXGate ((updateCoord Θ j s).ofLp (idx q)))).1 *
                Matrix.toEuclideanCLM (𝕜 := ℂ)
                  ((rest.map fun k => Cslib.Quantum.place (singleWire k)
                    (rotXGate ((updateCoord Θ j s).ofLp (idx k)))).prod).1 := by
            ext s
            simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul, map_mul]
          rw [hfun]
          convert hmul using 1
          simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul, map_mul,
            updateCoord_self, mul_zero, add_zero, Algebra.smul_mul_assoc, mul_assoc]
        · have hkq : idx k ≠ j := by
            intro h
            have : k = q := hinj (h.trans hqj.symm)
            exact hk_not (this ▸ hq_rest)
          have h1 : HasDerivAt
              (fun s => Matrix.toEuclideanCLM (𝕜 := ℂ)
                (Cslib.Quantum.place (singleWire k)
                  (rotXGate ((updateCoord Θ j s).ofLp (idx k)))).1)
              0 (Θ.ofLp j) := by
            have hconst : (fun s => Matrix.toEuclideanCLM (𝕜 := ℂ)
                (Cslib.Quantum.place (singleWire k)
                  (rotXGate ((updateCoord Θ j s).ofLp (idx k)))).1) =
                fun _ => Matrix.toEuclideanCLM (𝕜 := ℂ)
                  (Cslib.Quantum.place (singleWire k) (rotXGate (Θ.ofLp (idx k)))).1 :=
              funext fun s => by rw [updateCoord_ofLp_ne Θ hkq s]
            rw [hconst]
            exact hasDerivAt_const _ _
          have h2 := ih_in q hq_rest hqj
          have hmul := h1.fun_mul h2
          have hfun : (fun s => Matrix.toEuclideanCLM (𝕜 := ℂ)
              (((k :: rest).map fun k' =>
                Cslib.Quantum.place (singleWire k')
                  (rotXGate ((updateCoord Θ j s).ofLp (idx k')))).prod).1) =
              fun s => Matrix.toEuclideanCLM (𝕜 := ℂ)
                (Cslib.Quantum.place (singleWire k)
                  (rotXGate ((updateCoord Θ j s).ofLp (idx k)))).1 *
                Matrix.toEuclideanCLM (𝕜 := ℂ)
                  ((rest.map fun k' => Cslib.Quantum.place (singleWire k')
                    (rotXGate ((updateCoord Θ j s).ofLp (idx k')))).prod).1 := by
            ext s
            simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul, map_mul]
          rw [hfun]
          convert hmul using 1
          have hqk : q ≠ k := fun h => hk_not (h ▸ hq_rest)
          simp only [List.map_cons, List.prod_cons, updateCoord_self, zero_mul, zero_add]
          rw [Algebra.mul_smul_comm]
          congr 1
          simp only [Submonoid.coe_mul, map_mul, ← mul_assoc]
          have hclm :
              Matrix.toEuclideanCLM (𝕜 := ℂ)
                  (Cslib.Quantum.place (singleWire k) (rotXGate (Θ.ofLp (idx k)))).1 *
                Matrix.toEuclideanCLM (𝕜 := ℂ) (Cslib.Quantum.place (singleWire q) pauliXGate).1 =
              Matrix.toEuclideanCLM (𝕜 := ℂ) (Cslib.Quantum.place (singleWire q) pauliXGate).1 *
                Matrix.toEuclideanCLM (𝕜 := ℂ)
                  (Cslib.Quantum.place (singleWire k) (rotXGate (Θ.ofLp (idx k)))).1 := by
            rw [← map_mul, ← Submonoid.coe_mul, hcomm_X q hqk Θ, Submonoid.coe_mul, map_mul]
          rw [hclm]
      · have hk_ne : idx k ≠ j := hall k List.mem_cons_self
        have h1 : HasDerivAt
            (fun s => Matrix.toEuclideanCLM (𝕜 := ℂ)
              (Cslib.Quantum.place (singleWire k)
                (rotXGate ((updateCoord Θ j s).ofLp (idx k)))).1)
            0 (Θ.ofLp j) := by
          have hconst : (fun s => Matrix.toEuclideanCLM (𝕜 := ℂ)
              (Cslib.Quantum.place (singleWire k)
                (rotXGate ((updateCoord Θ j s).ofLp (idx k)))).1) =
              fun _ => Matrix.toEuclideanCLM (𝕜 := ℂ)
                (Cslib.Quantum.place (singleWire k) (rotXGate (Θ.ofLp (idx k)))).1 :=
            funext fun s => by rw [updateCoord_ofLp_ne Θ hk_ne s]
          rw [hconst]
          exact hasDerivAt_const _ _
        have h2 := ih_out fun q hq => hall q (List.mem_cons_of_mem k hq)
        have hmul := h1.fun_mul h2
        have hfun : (fun s => Matrix.toEuclideanCLM (𝕜 := ℂ)
            (((k :: rest).map fun k' =>
              Cslib.Quantum.place (singleWire k')
                (rotXGate ((updateCoord Θ j s).ofLp (idx k')))).prod).1) =
            fun s => Matrix.toEuclideanCLM (𝕜 := ℂ)
              (Cslib.Quantum.place (singleWire k)
                (rotXGate ((updateCoord Θ j s).ofLp (idx k)))).1 *
              Matrix.toEuclideanCLM (𝕜 := ℂ)
                ((rest.map fun k' => Cslib.Quantum.place (singleWire k')
                  (rotXGate ((updateCoord Θ j s).ofLp (idx k')))).prod).1 := by
          ext s
          simp only [List.map_cons, List.prod_cons, Submonoid.coe_mul, map_mul]
        rw [hfun]
        convert hmul using 1
        simp
  obtain ⟨hin, hout⟩ := hprod (List.finRange m) (List.nodup_finRange m)
  have hlayer (θ : EuclideanSpace ℝ (Fin (2 * m))) :
      (rxLayer hm idx).unitary θ x =
        ((List.finRange m).map fun k =>
          Cslib.Quantum.place (singleWire k) (rotXGate (θ.ofLp (idx k)))).prod := by
    rw [LocalLayer.unitary_eq_prod]
    simp only [rxLayer, List.map_map, Function.comp_def, rxParamGate]
  refine ⟨fun q hqj => ?_, fun hall => ?_⟩
  · apply partialDeriv_eq_of_hasDerivAt
    simpa only [hlayer] using hin q (List.mem_finRange q) hqj
  · apply partialDeriv_eq_of_hasDerivAt
    simpa only [hlayer] using hout fun q _ => hall q

/-- Explicit formula for the first and second partial derivatives of the 5-layer circuit unitary
`U(Θ, x) = CZ · L₂(Θ) · CZ · L₁(Θ) · U_enc(x)`. -/
private theorem partialDeriv_twoLayerCycle_unitary {m : ℕ} (hm : 3 ≤ m) {X : Type*}
    (enc : X → Fin m → ℝ) (j : Fin (2 * m)) (Θ : EuclideanSpace ℝ (Fin (2 * m))) (x : X) :
    let Uop := fun θ => Matrix.toEuclideanCLM (𝕜 := ℂ)
      (circuitUnitary (twoLayerCycleLayers hm enc) θ x).1
    ∃ V : Matrix.unitaryGroup (Fin m → Bool) ℂ,
      partialDeriv j Uop Θ = (-Complex.I / 2) • Matrix.toEuclideanCLM (𝕜 := ℂ) V.1 ∧
      (∀ i : Fin (2 * m), ∃ W : Matrix.unitaryGroup (Fin m → Bool) ℂ,
        partialDeriv₂ i j Uop Θ = (-(1 / 4 : ℂ)) • Matrix.toEuclideanCLM (𝕜 := ℂ) W.1) := by
  intro Uop
  let CZ := (czCycleLayer hm (X := X)).unitary Θ x
  let Enc := (encLayer hm enc).unitary Θ x
  let L1 (θ : EuclideanSpace ℝ (Fin (2 * m))) := (rxLayer hm (param1 m) (X := X)).unitary θ x
  let L2 (θ : EuclideanSpace ℝ (Fin (2 * m))) := (rxLayer hm (param2 m) (X := X)).unitary θ x
  have hCZ_indep (θ : EuclideanSpace ℝ (Fin (2 * m))) :
      (czCycleLayer hm (X := X)).unitary θ x = CZ := by
    simp only [CZ, LocalLayer.unitary_eq_prod, czCycleLayer, List.map_map, Function.comp_def,
      czCycleGate]
  have hEnc_indep (θ : EuclideanSpace ℝ (Fin (2 * m))) :
      (encLayer hm enc).unitary θ x = Enc := by
    simp only [Enc, LocalLayer.unitary_eq_prod, encLayer, List.map_map, Function.comp_def, encGate]
  have hU_eq (θ : EuclideanSpace ℝ (Fin (2 * m))) :
      Uop θ = Matrix.toEuclideanCLM (𝕜 := ℂ) CZ.1 *
        Matrix.toEuclideanCLM (𝕜 := ℂ) (L2 θ).1 *
        Matrix.toEuclideanCLM (𝕜 := ℂ) CZ.1 *
        Matrix.toEuclideanCLM (𝕜 := ℂ) (L1 θ).1 *
        Matrix.toEuclideanCLM (𝕜 := ℂ) Enc.1 := by
    simp only [Uop, twoLayerCycleLayers, circuitUnitary_cons, circuitUnitary_nil, one_mul,
      hCZ_indep, hEnc_indep, L1, L2, Submonoid.coe_mul, map_mul, mul_assoc]
  have hL1_diff (θ : EuclideanSpace ℝ (Fin (2 * m))) :
      DifferentiableAt ℝ (fun φ => Matrix.toEuclideanCLM (𝕜 := ℂ) (L1 φ).1) θ :=
    ((contDiff_rxLayer_op hm (param1 m) x).differentiable (by decide)) θ
  have hL2_diff (θ : EuclideanSpace ℝ (Fin (2 * m))) :
      DifferentiableAt ℝ (fun φ => Matrix.toEuclideanCLM (𝕜 := ℂ) (L2 φ).1) θ :=
    ((contDiff_rxLayer_op hm (param2 m) x).differentiable (by decide)) θ
  -- Compute `partialDeriv a Uop θ` for any `θ` in terms of `L1` and `L2`.
  have hd1 (a : Fin (2 * m)) (θ : EuclideanSpace ℝ (Fin (2 * m))) :
      (∀ q : Fin m, param1 m q = a →
        partialDeriv a Uop θ = (-Complex.I / 2) • Matrix.toEuclideanCLM (𝕜 := ℂ)
          ((CZ * L2 θ * CZ * (Cslib.Quantum.place (singleWire q) pauliXGate * L1 θ) * Enc).1)) ∧
      (∀ q : Fin m, param2 m q = a →
        partialDeriv a Uop θ = (-Complex.I / 2) • Matrix.toEuclideanCLM (𝕜 := ℂ)
          ((CZ * (Cslib.Quantum.place (singleWire q) pauliXGate * L2 θ) * CZ * L1 θ * Enc).1)) := by
    refine ⟨fun q hqa => ?_, fun q hqa => ?_⟩
    · have hL2_zero : partialDeriv a (fun φ => Matrix.toEuclideanCLM (𝕜 := ℂ) (L2 φ).1) θ = 0 :=
        (partialDeriv_rxLayer_op hm (param2_injective m) a θ x).2
          (fun q' h => param1_ne_param2 m q q' (hqa.trans h.symm))
      have hL1_val := (partialDeriv_rxLayer_op hm (param1_injective m) a θ x).1 q hqa
      have hdL2 := hasDerivAt_updateCoord_partialDeriv (hL2_diff θ) a
      have hdL1 := hasDerivAt_updateCoord_partialDeriv (hL1_diff θ) a
      rw [hL2_zero] at hdL2
      rw [hL1_val] at hdL1
      have hstep := (((((hasDerivAt_const (θ.ofLp a) (Matrix.toEuclideanCLM (𝕜 := ℂ) CZ.1)).fun_mul
        hdL2).fun_mul (hasDerivAt_const _ (Matrix.toEuclideanCLM (𝕜 := ℂ) CZ.1))).fun_mul
        hdL1).fun_mul (hasDerivAt_const _ (Matrix.toEuclideanCLM (𝕜 := ℂ) Enc.1)))
      apply partialDeriv_eq_of_hasDerivAt
      have hfun : (fun s => Uop (updateCoord θ a s)) = fun s =>
          Matrix.toEuclideanCLM (𝕜 := ℂ) CZ.1 *
            Matrix.toEuclideanCLM (𝕜 := ℂ) (L2 (updateCoord θ a s)).1 *
            Matrix.toEuclideanCLM (𝕜 := ℂ) CZ.1 *
            Matrix.toEuclideanCLM (𝕜 := ℂ) (L1 (updateCoord θ a s)).1 *
            Matrix.toEuclideanCLM (𝕜 := ℂ) Enc.1 :=
        funext fun s => hU_eq (updateCoord θ a s)
      rw [hfun]
      convert hstep using 1
      simp only [L1, L2, updateCoord_self, zero_mul, mul_zero, add_zero, zero_add,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Submonoid.coe_mul, map_mul, mul_assoc]
    · have hL1_zero : partialDeriv a (fun φ => Matrix.toEuclideanCLM (𝕜 := ℂ) (L1 φ).1) θ = 0 :=
        (partialDeriv_rxLayer_op hm (param1_injective m) a θ x).2
          (fun q' h => (param1_ne_param2 m q' q) (h.trans hqa.symm))
      have hL2_val := (partialDeriv_rxLayer_op hm (param2_injective m) a θ x).1 q hqa
      have hdL2 := hasDerivAt_updateCoord_partialDeriv (hL2_diff θ) a
      have hdL1 := hasDerivAt_updateCoord_partialDeriv (hL1_diff θ) a
      rw [hL1_zero] at hdL1
      rw [hL2_val] at hdL2
      have hstep := (((((hasDerivAt_const (θ.ofLp a) (Matrix.toEuclideanCLM (𝕜 := ℂ) CZ.1)).fun_mul
        hdL2).fun_mul (hasDerivAt_const _ (Matrix.toEuclideanCLM (𝕜 := ℂ) CZ.1))).fun_mul
        hdL1).fun_mul (hasDerivAt_const _ (Matrix.toEuclideanCLM (𝕜 := ℂ) Enc.1)))
      apply partialDeriv_eq_of_hasDerivAt
      have hfun : (fun s => Uop (updateCoord θ a s)) = fun s =>
          Matrix.toEuclideanCLM (𝕜 := ℂ) CZ.1 *
            Matrix.toEuclideanCLM (𝕜 := ℂ) (L2 (updateCoord θ a s)).1 *
            Matrix.toEuclideanCLM (𝕜 := ℂ) CZ.1 *
            Matrix.toEuclideanCLM (𝕜 := ℂ) (L1 (updateCoord θ a s)).1 *
            Matrix.toEuclideanCLM (𝕜 := ℂ) Enc.1 :=
        funext fun s => hU_eq (updateCoord θ a s)
      rw [hfun]
      convert hstep using 1
      simp only [L1, L2, updateCoord_self, zero_mul, mul_zero, add_zero, zero_add,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Submonoid.coe_mul, map_mul, mul_assoc]
  have hI2 : (-Complex.I / 2 : ℂ) * (-Complex.I / 2) = -(1 / 4 : ℂ) := by
    calc
      (-Complex.I / 2 : ℂ) * (-Complex.I / 2) = (Complex.I * Complex.I) / 4 := by ring
      _ = -(1 / 4 : ℂ) := by rw [Complex.I_mul_I]; ring
  -- Helper: differentiate `θ ↦ (-I / 2) • (A * L2 θ * B * L1 θ * E₀)` along `i`.
  have hd_prod (A B E₀ : Matrix.unitaryGroup (Fin m → Bool) ℂ) (i : Fin (2 * m)) :
      ∃ W : Matrix.unitaryGroup (Fin m → Bool) ℂ,
        partialDeriv i (fun θ => (-Complex.I / 2) •
          Matrix.toEuclideanCLM (𝕜 := ℂ) ((A * L2 θ * B * L1 θ * E₀).1)) Θ =
        (-(1 / 4 : ℂ)) • Matrix.toEuclideanCLM (𝕜 := ℂ) W.1 := by
    have hfun : (fun s => (-Complex.I / 2 : ℂ) •
        Matrix.toEuclideanCLM (𝕜 := ℂ)
          ((A * L2 (updateCoord Θ i s) * B * L1 (updateCoord Θ i s) * E₀).1)) =
        fun s => (-Complex.I / 2 : ℂ) •
          (Matrix.toEuclideanCLM (𝕜 := ℂ) A.1 *
            Matrix.toEuclideanCLM (𝕜 := ℂ) (L2 (updateCoord Θ i s)).1 *
            Matrix.toEuclideanCLM (𝕜 := ℂ) B.1 *
            Matrix.toEuclideanCLM (𝕜 := ℂ) (L1 (updateCoord Θ i s)).1 *
            Matrix.toEuclideanCLM (𝕜 := ℂ) E₀.1) :=
      funext fun s => by simp only [Submonoid.coe_mul, map_mul, mul_assoc]
    by_cases hi : i.1 < m
    · let qi : Fin m := ⟨i.1, hi⟩
      have hqi : param1 m qi = i := Fin.ext rfl
      have hL2_zero : partialDeriv i (fun φ => Matrix.toEuclideanCLM (𝕜 := ℂ) (L2 φ).1) Θ = 0 :=
        (partialDeriv_rxLayer_op hm (param2_injective m) i Θ x).2
          (fun q' h => param1_ne_param2 m qi q' (hqi.trans h.symm))
      have hL1_val := (partialDeriv_rxLayer_op hm (param1_injective m) i Θ x).1 qi hqi
      have hdL2 := hasDerivAt_updateCoord_partialDeriv (hL2_diff Θ) i
      have hdL1 := hasDerivAt_updateCoord_partialDeriv (hL1_diff Θ) i
      rw [hL2_zero] at hdL2
      rw [hL1_val] at hdL1
      refine ⟨A * L2 Θ * B * (Cslib.Quantum.place (singleWire qi) pauliXGate * L1 Θ) * E₀, ?_⟩
      apply partialDeriv_eq_of_hasDerivAt
      rw [hfun]
      have hstep := ((((((hasDerivAt_const (Θ.ofLp i) (Matrix.toEuclideanCLM (𝕜 := ℂ) A.1)).fun_mul
        hdL2).fun_mul (hasDerivAt_const _ (Matrix.toEuclideanCLM (𝕜 := ℂ) B.1))).fun_mul
        hdL1).fun_mul (hasDerivAt_const _ (Matrix.toEuclideanCLM (𝕜 := ℂ) E₀.1))).const_smul
        (-Complex.I / 2))
      convert hstep using 1
      simp only [L1, L2, updateCoord_self, zero_mul, mul_zero, add_zero, zero_add,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, hI2,
        Submonoid.coe_mul, map_mul, mul_assoc]
    · let qi : Fin m := ⟨i.1 - m, by omega⟩
      have hqi : param2 m qi = i := Fin.ext (by simp [param2, qi]; omega)
      have hL1_zero : partialDeriv i (fun φ => Matrix.toEuclideanCLM (𝕜 := ℂ) (L1 φ).1) Θ = 0 :=
        (partialDeriv_rxLayer_op hm (param1_injective m) i Θ x).2
          (fun q' h => param1_ne_param2 m q' qi (h.trans hqi.symm))
      have hL2_val := (partialDeriv_rxLayer_op hm (param2_injective m) i Θ x).1 qi hqi
      have hdL2 := hasDerivAt_updateCoord_partialDeriv (hL2_diff Θ) i
      have hdL1 := hasDerivAt_updateCoord_partialDeriv (hL1_diff Θ) i
      rw [hL1_zero] at hdL1
      rw [hL2_val] at hdL2
      refine ⟨A * (Cslib.Quantum.place (singleWire qi) pauliXGate * L2 Θ) * B * L1 Θ * E₀, ?_⟩
      apply partialDeriv_eq_of_hasDerivAt
      rw [hfun]
      have hstep := ((((((hasDerivAt_const (Θ.ofLp i) (Matrix.toEuclideanCLM (𝕜 := ℂ) A.1)).fun_mul
        hdL2).fun_mul (hasDerivAt_const _ (Matrix.toEuclideanCLM (𝕜 := ℂ) B.1))).fun_mul
        hdL1).fun_mul (hasDerivAt_const _ (Matrix.toEuclideanCLM (𝕜 := ℂ) E₀.1))).const_smul
        (-Complex.I / 2))
      convert hstep using 1
      simp only [L1, L2, updateCoord_self, zero_mul, mul_zero, add_zero, zero_add,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, hI2,
        Submonoid.coe_mul, map_mul, mul_assoc]
  by_cases hj : j.1 < m
  · let qj : Fin m := ⟨j.1, hj⟩
    have hqj : param1 m qj = j := Fin.ext rfl
    refine ⟨CZ * L2 Θ * CZ * (Cslib.Quantum.place (singleWire qj) pauliXGate * L1 Θ) * Enc,
      (hd1 j Θ).1 qj hqj, fun i => ?_⟩
    rw [partialDeriv₂_eq]
    have hfeq : partialDeriv j Uop = fun θ => (-Complex.I / 2) •
        Matrix.toEuclideanCLM (𝕜 := ℂ)
          ((CZ * L2 θ * (CZ * Cslib.Quantum.place (singleWire qj) pauliXGate) * L1 θ * Enc).1) :=
      funext fun θ => by
        rw [(hd1 j θ).1 qj hqj]
        simp only [mul_assoc]
    rw [hfeq]
    exact hd_prod CZ (CZ * Cslib.Quantum.place (singleWire qj) pauliXGate) Enc i
  · let qj : Fin m := ⟨j.1 - m, by omega⟩
    have hqj : param2 m qj = j := Fin.ext (by simp [param2, qj]; omega)
    refine ⟨CZ * (Cslib.Quantum.place (singleWire qj) pauliXGate * L2 Θ) * CZ * L1 Θ * Enc,
      (hd1 j Θ).2 qj hqj, fun i => ?_⟩
    rw [partialDeriv₂_eq]
    have hfeq : partialDeriv j Uop = fun θ => (-Complex.I / 2) •
        Matrix.toEuclideanCLM (𝕜 := ℂ)
          (((CZ * Cslib.Quantum.place (singleWire qj) pauliXGate) * L2 θ * CZ * L1 θ * Enc).1) :=
      funext fun θ => by
        rw [(hd1 j θ).2 qj hqj]
        simp only [mul_assoc]
    rw [hfeq]
    exact hd_prod (CZ * Cslib.Quantum.place (singleWire qj) pauliXGate) CZ Enc i

/-- The concrete `L = 2` cycle parameterized quantum circuit from Section 3 (`fig:LLayer`,
`eq:f-example`) instantiated as a `GeometricallyLocalPQC` on `cycleGraph m hm` (`m ≥ 3`) with
`2 * m` parameters, `maxDeg = 2`, `maxParamsPerSite = 2`, `obsRadius = 0`, observables `O_k = Z_k`,
and derivative bound `c = 1 / 2`. -/
noncomputable def twoLayerCyclePQC (m : ℕ) (hm : 3 ≤ m) {X : Type*} (enc : X → Fin m → ℝ) :
    GeometricallyLocalPQC m (2 * m) X (cycleGraph m hm) where
  maxDeg := 2
  degree_le := cycleGraph_degree_le m hm
  layers := twoLayerCycleLayers hm enc
  paramSite := cycleParamSite m hm
  paramSite_mem := by
    intro lay hlay g hg j hj
    simp only [twoLayerCycleLayers, List.mem_cons, List.not_mem_nil, or_false] at hlay
    rcases hlay with rfl | rfl | rfl | rfl | rfl
    · rcases List.mem_map.mp hg with ⟨k, _, rfl⟩
      simp [encGate] at hj
    · rcases List.mem_map.mp hg with ⟨k, _, rfl⟩
      simp only [rxParamGate, Finset.mem_singleton] at hj ⊢
      rw [hj, cycleParamSite_param1]
    · rcases List.mem_map.mp hg with ⟨k, _, rfl⟩
      simp [czCycleGate] at hj
    · rcases List.mem_map.mp hg with ⟨k, _, rfl⟩
      simp only [rxParamGate, Finset.mem_singleton] at hj ⊢
      rw [hj, cycleParamSite_param2]
    · rcases List.mem_map.mp hg with ⟨k, _, rfl⟩
      simp [czCycleGate] at hj
  maxParamsPerSite := 2
  params_per_site_le := card_cycleParamSite_le m hm
  obsRadius := 0
  obs := fun k => (Cslib.Quantum.place (singleWire k) Cslib.Quantum.Gate.pauliZ).1
  obs_hermitian := fun k => by
    ext y x
    rw [Matrix.conjTranspose_apply, place_pauliZ_apply, place_pauliZ_apply]
    by_cases h : y = x
    · subst h; cases y k <;> simp
    · simp [h, Ne.symm h]
  obs_supported := fun k => by
    rw [iterNhd_zero, ← image_singleWire k]
    exact supportedOn_place (singleWire k) Cslib.Quantum.Gate.pauliZ
  obs_norm_le := fun k =>
    opNorm_toEuclideanCLM_unitary_le_one
      (Cslib.Quantum.place (singleWire k) Cslib.Quantum.Gate.pauliZ)
  derivBound := 1 / 2
  derivBound_pos := by norm_num
  contDiff_unitary := fun x => by
    have heq : (fun Θ : EuclideanSpace ℝ (Fin (2 * m)) =>
        Matrix.toEuclideanCLM (𝕜 := ℂ) (circuitUnitary (twoLayerCycleLayers hm enc) Θ x).1) =
        fun Θ => Matrix.toEuclideanCLM (𝕜 := ℂ) ((czCycleLayer hm (X := X)).unitary 0 x).1 *
          Matrix.toEuclideanCLM (𝕜 := ℂ) ((rxLayer hm (param2 m) (X := X)).unitary Θ x).1 *
          Matrix.toEuclideanCLM (𝕜 := ℂ) ((czCycleLayer hm (X := X)).unitary 0 x).1 *
          Matrix.toEuclideanCLM (𝕜 := ℂ) ((rxLayer hm (param1 m) (X := X)).unitary Θ x).1 *
          Matrix.toEuclideanCLM (𝕜 := ℂ) ((encLayer hm enc).unitary 0 x).1 := by
      ext Θ
      have hcz :
          (czCycleLayer hm (X := X)).unitary Θ x = (czCycleLayer hm (X := X)).unitary 0 x := by
        simp only [LocalLayer.unitary_eq_prod, czCycleLayer, List.map_map, Function.comp_def,
          czCycleGate]
      have henc : (encLayer hm enc).unitary Θ x = (encLayer hm enc).unitary 0 x := by
        simp only [LocalLayer.unitary_eq_prod, encLayer, List.map_map, Function.comp_def, encGate]
      simp only [twoLayerCycleLayers, circuitUnitary_cons, circuitUnitary_nil, one_mul, hcz, henc,
        Submonoid.coe_mul, map_mul, mul_assoc]
    rw [heq]
    exact (((contDiff_const.mul (contDiff_rxLayer_op hm (param2 m) x)).mul contDiff_const).mul
      (contDiff_rxLayer_op hm (param1 m) x)).mul contDiff_const
  norm_partialDeriv_unitary_le := fun j Θ x => by
    obtain ⟨V, hV, _⟩ := partialDeriv_twoLayerCycle_unitary hm enc j Θ x
    rw [hV, norm_smul]
    have hI : ‖(-Complex.I / 2 : ℂ)‖ = 1 / 2 := by
      rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat]
    rw [hI]
    calc
      (1 / 2 : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) V.1‖
        ≤ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left (opNorm_toEuclideanCLM_unitary_le_one V)
          (by norm_num)
      _ = 1 / 2 := mul_one _
  norm_partialDeriv₂_unitary_le := fun i j Θ x => by
    obtain ⟨_, _, hW⟩ := partialDeriv_twoLayerCycle_unitary hm enc j Θ x
    obtain ⟨W, hW⟩ := hW i
    rw [hW, norm_smul]
    have h4 : ‖(-(1 / 4 : ℂ))‖ = 1 / 4 := by
      rw [norm_neg, norm_div, norm_one, Complex.norm_ofNat]
    rw [h4]
    calc
      (1 / 4 : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) W.1‖
        ≤ (1 / 4 : ℝ) * 1 := mul_le_mul_of_nonneg_left (opNorm_toEuclideanCLM_unitary_le_one W)
          (by norm_num)
      _ ≤ 1 / 2 := by norm_num

theorem twoLayerCyclePQC_layers (m : ℕ) (hm : 3 ≤ m) {X : Type*} (enc : X → Fin m → ℝ) :
    (twoLayerCyclePQC m hm enc).layers = twoLayerCycleLayers hm enc := by
  rfl

theorem twoLayerCyclePQC_obs (m : ℕ) (hm : 3 ≤ m) {X : Type*} (enc : X → Fin m → ℝ) (k : Fin m) :
    (twoLayerCyclePQC m hm enc).obs k =
      (Cslib.Quantum.place (singleWire k) Cslib.Quantum.Gate.pauliZ).1 := by
  rfl

theorem twoLayerCyclePQC_derivBound (m : ℕ) (hm : 3 ≤ m) {X : Type*} (enc : X → Fin m → ℝ) :
    (twoLayerCyclePQC m hm enc).derivBound = 1 / 2 := by
  rfl

end CycleCircuit

end Papers.arxiv_2202_08232
