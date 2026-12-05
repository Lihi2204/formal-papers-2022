module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric R. Anschuetz, Andreas Bauer, Bobak T.
   Kiani, Seth Lloyd, "Efficient classical algorithms for simulating symmetric quantum systems",
   arXiv:2211.16998, https://arxiv.org/abs/2211.16998, DOI:
   https://doi.org/10.22331/q-2023-11-28-1189. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Pauli
public import Papers.arxiv_2211_16998.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Permutation-Invariant Pauli Algebra and Structure Constants (Section 4 & Appendix B)

This module formalizes the qubit permutation symmetry setting of Section 4 and Appendix B of
`arXiv:2211.16998`:

* Single-qubit Pauli operators `pauliMat : PauliLabel → Matrix Bool Bool ℂ` (reusing
  `Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ`) and `n`-qubit Pauli words `pauliWord`.
* The permutation representation `permRep n : Equiv.Perm (Fin n) →* Matrix.unitaryGroup _ ℂ`
  (Eq. (221), `eq:permutation_representation`).
* The symmetrized Pauli basis `symPauliOp` (`A_i`, Eqs. (228) and (394)), proving both its
  Reynolds-normalized expression, that `{symPauliOp t}` forms a `ℂ`-basis `symPauliBasis n` of
  `invariantSubalgebra (permRep n)`, and `Module.finrank ℂ (invariantSubalgebra (permRep n)) =
  Nat.choose (n + 3) 3`.
* **Appendix B Lemma (`lemma:x_struct_consts`, `main.tex:361-441`)**: Exact combinatorial formula
  `pauliStructConst` (Eqs. (365)–(386)) for the structure constants `X^{i,j}_k` of the symmetrized
  Pauli basis, together with the 6-free-variable summation cardinality bound `(n + 1) ^ 6` per
  coefficient (`main.tex:443`).
-/

public section

namespace Papers.arxiv_2211_16998

open scoped Matrix BigOperators Nat
open Matrix Cslib.Quantum

section SingleQubitPauli

/-- Labels for the four single-qubit Pauli operators `σ_1, σ_x, σ_y, σ_z`. -/
inductive PauliLabel : Type
  | id
  | x
  | y
  | z
  deriving DecidableEq, Repr

instance instNonemptyPauliLabel : Nonempty PauliLabel := ⟨.id⟩

/-- Equivalence between `PauliLabel` and `Fin 4`. -/
def pauliLabelEquivFin4 : PauliLabel ≃ Fin 4 where
  toFun
    | .id => 0
    | .x => 1
    | .y => 2
    | .z => 3
  invFun
    | ⟨0, _⟩ => .id
    | ⟨1, _⟩ => .x
    | ⟨2, _⟩ => .y
    | ⟨3, _⟩ => .z
  left_inv a := by cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypePauliLabel : Fintype PauliLabel :=
  Fintype.ofEquiv (Fin 4) pauliLabelEquivFin4.symm

/-- Explicit sum over `PauliLabel`. -/
theorem sum_pauliLabel {M : Type*} [AddCommMonoid M] (f : PauliLabel → M) :
    ∑ a : PauliLabel, f a = f .id + f .x + f .y + f .z := by
  have huniv : (Finset.univ : Finset PauliLabel) = {.id, .x, .y, .z} := by
    ext a
    cases a <;> simp
  rw [huniv]
  simp [add_assoc]

/-- Explicit product over `PauliLabel` (left-associated). -/
theorem prod_pauliLabel {M : Type*} [CommMonoid M] (f : PauliLabel → M) :
    ∏ a : PauliLabel, f a = f .id * f .x * f .y * f .z := by
  have huniv : (Finset.univ : Finset PauliLabel) = {.id, .x, .y, .z} := by
    ext a
    cases a <;> simp
  rw [huniv]
  simp [mul_assoc]

/-- The single-qubit Pauli-Y matrix `σ_y = -i σ_z σ_x = !![0, -i; i, 0]`. -/
noncomputable def pauliY : Matrix Bool Bool ℂ :=
  (-Complex.I) • (pauliZ * pauliX)

/-- Entrywise formula for `pauliY`. -/
theorem pauliY_apply (b c : Bool) :
    pauliY b c = if b = !c then (if b then Complex.I else -Complex.I) else 0 := by
  rw [pauliY, Matrix.smul_apply, Matrix.mul_apply]
  cases b <;> cases c <;>
    simp [pauliX_apply, pauliZ_apply, smul_eq_mul]

/-- The single-qubit Pauli matrix `σ_a : Matrix Bool Bool ℂ` for `a ∈ {1, x, y, z}`. -/
noncomputable def pauliMat : PauliLabel → Matrix Bool Bool ℂ
  | .id => 1
  | .x => pauliX
  | .y => pauliY
  | .z => pauliZ

/-- `pauliMat .id = 1`. -/
theorem pauliMat_id : pauliMat .id = 1 := by rfl

/-- `pauliMat .x = pauliX`. -/
theorem pauliMat_x : pauliMat .x = pauliX := by rfl

/-- `pauliMat .y = pauliY`. -/
theorem pauliMat_y : pauliMat .y = pauliY := by rfl

/-- `pauliMat .z = pauliZ`. -/
theorem pauliMat_z : pauliMat .z = pauliZ := by rfl

/-- Underlying Pauli label of the product `σ_a σ_b` (up to scalar phase). -/
def pauliMulLabel : PauliLabel → PauliLabel → PauliLabel
  | .id, b => b
  | a, .id => a
  | .x, .x => .id
  | .y, .y => .id
  | .z, .z => .id
  | .x, .y => .z
  | .y, .x => .z
  | .y, .z => .x
  | .z, .y => .x
  | .z, .x => .y
  | .x, .z => .y

/-- Scalar phase `α(a, b) ∈ {1, i, -i}` in `σ_a σ_b = α(a, b) σ_{a·b}` (Eq. (431)). -/
def pauliMulPhase : PauliLabel → PauliLabel → ℂ
  | .x, .y => Complex.I
  | .y, .z => Complex.I
  | .z, .x => Complex.I
  | .y, .x => -Complex.I
  | .z, .y => -Complex.I
  | .x, .z => -Complex.I
  | _, _ => 1

/-- Single-qubit Pauli multiplication table: `σ_a σ_b = α(a, b) σ_{a·b}`. -/
theorem pauliMat_mul (a b : PauliLabel) :
    pauliMat a * pauliMat b = pauliMulPhase a b • pauliMat (pauliMulLabel a b) := by
  cases a <;> cases b <;> ext r c <;> cases r <;> cases c <;>
    simp [pauliMat, pauliMulLabel, pauliMulPhase, Matrix.mul_apply,
      pauliX_apply, pauliY_apply, pauliZ_apply, Matrix.one_apply]

/-- Every single-qubit Pauli matrix is Hermitian. -/
theorem pauliMat_isHermitian (a : PauliLabel) : (pauliMat a).IsHermitian := by
  cases a <;> ext r c <;> cases r <;> cases c <;>
    simp [pauliMat, Matrix.conjTranspose_apply, pauliX_apply, pauliY_apply, pauliZ_apply]

/-- Every single-qubit Pauli matrix squares to `1`. -/
theorem pauliMat_mul_self (a : PauliLabel) : pauliMat a * pauliMat a = 1 := by
  rw [pauliMat_mul]
  cases a <;> simp [pauliMulLabel, pauliMulPhase, pauliMat]

/-- Trace orthogonality of single-qubit Pauli matrices: `Tr(σ_a σ_b) = 2 δ_{a,b}`. -/
theorem trace_pauliMat_mul (a b : PauliLabel) :
    (pauliMat a * pauliMat b).trace = if a = b then 2 else 0 := by
  rw [pauliMat_mul, Matrix.trace_smul]
  cases a <;> cases b <;>
    simp [pauliMulLabel, pauliMulPhase, pauliMat, Matrix.trace, Matrix.diag,
      pauliX_apply, pauliY_apply, pauliZ_apply]

/-- `pauliMulLabel` is involutive on the left. -/
theorem pauliMulLabel_invol (a b : PauliLabel) :
    pauliMulLabel a (pauliMulLabel a b) = b := by
  cases a <;> cases b <;> rfl

/-- `pauliMulLabel` is commutative. -/
theorem pauliMulLabel_comm (a b : PauliLabel) :
    pauliMulLabel a b = pauliMulLabel b a := by
  cases a <;> cases b <;> rfl

/-- `pauliMulLabel a b = c ↔ b = pauliMulLabel a c`. -/
theorem pauliMulLabel_eq_iff (a b c : PauliLabel) :
    pauliMulLabel a b = c ↔ b = pauliMulLabel a c := by
  cases a <;> cases b <;> cases c <;> decide

end SingleQubitPauli

section PauliWordsAndPermutations

/-- An `n`-qubit Pauli word `⨂_{j : Fin n} σ_{w j}` on `(Fin n → Bool)`. -/
noncomputable def pauliWord {n : ℕ} (w : Fin n → PauliLabel) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun r c => ∏ j : Fin n, pauliMat (w j) (r j) (c j)

@[simp]
theorem pauliWord_apply {n : ℕ} (w : Fin n → PauliLabel) (r c : Fin n → Bool) :
    pauliWord w r c = ∏ j : Fin n, pauliMat (w j) (r j) (c j) := by
  rfl

/-- Multiplication of `n`-qubit Pauli words. -/
theorem pauliWord_mul {n : ℕ} (u v : Fin n → PauliLabel) :
    pauliWord u * pauliWord v =
      (∏ j : Fin n, pauliMulPhase (u j) (v j)) •
        pauliWord (fun j => pauliMulLabel (u j) (v j)) := by
  ext r c
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, pauliWord_apply]
  have hprod :
      (∑ m : Fin n → Bool, (∏ j : Fin n, pauliMat (u j) (r j) (m j)) *
          (∏ j : Fin n, pauliMat (v j) (m j) (c j))) =
        ∏ j : Fin n, ∑ b : Bool, pauliMat (u j) (r j) b * pauliMat (v j) b (c j) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun j b => pauliMat (u j) (r j) b * pauliMat (v j) b (c j))).symm
  simp only [pauliWord_apply]
  rw [hprod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hmul := congrFun (congrFun (pauliMat_mul (u j) (v j)) (r j)) (c j)
  simpa [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using hmul

/-- Every `n`-qubit Pauli word is Hermitian. -/
theorem pauliWord_isHermitian {n : ℕ} (w : Fin n → PauliLabel) :
    (pauliWord w).IsHermitian := by
  ext r c
  rw [Matrix.conjTranspose_apply, pauliWord_apply, pauliWord_apply, star_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hH := congrFun (congrFun (pauliMat_isHermitian (w j)).eq (r j)) (c j)
  simpa [Matrix.conjTranspose_apply] using hH

/-- Every `n`-qubit Pauli word squares to `1`. -/
theorem pauliWord_mul_self {n : ℕ} (w : Fin n → PauliLabel) :
    pauliWord w * pauliWord w = 1 := by
  rw [pauliWord_mul]
  have hph : ∀ j : Fin n, pauliMulPhase (w j) (w j) = 1 := fun j => by cases w j <;> rfl
  have hlb : ∀ j : Fin n, pauliMulLabel (w j) (w j) = .id := fun j => by cases w j <;> rfl
  simp_rw [hph, hlb, Finset.prod_const_one, one_smul]
  ext r c
  rw [pauliWord_apply, Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc
    simp [pauliMat]
  · simp only [hrc, ↓reduceIte]
    have hex : ∃ j : Fin n, r j ≠ c j := Function.ne_iff.mp hrc
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [pauliMat, hj])

/-- Trace orthogonality of `n`-qubit Pauli words: `Tr(P_u P_v) = 2^n δ_{u,v}`. -/
theorem trace_pauliWord_mul {n : ℕ} (u v : Fin n → PauliLabel) :
    (pauliWord u * pauliWord v).trace = if u = v then (2 : ℂ) ^ n else 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, pauliWord_apply]
  have h1 : ∀ r : Fin n → Bool,
      (∑ c : Fin n → Bool,
        (∏ j : Fin n, pauliMat (u j) (r j) (c j)) *
          (∏ j : Fin n, pauliMat (v j) (c j) (r j))) =
        ∏ j : Fin n, (pauliMat (u j) * pauliMat (v j)) (r j) (r j) := by
    intro r
    simp_rw [← Finset.prod_mul_distrib]
    rw [(Fintype.prod_sum (fun j b => pauliMat (u j) (r j) b * pauliMat (v j) b (r j))).symm]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Matrix.mul_apply]
  have hsum :
      (∑ r : Fin n → Bool, ∑ c : Fin n → Bool,
          (∏ j : Fin n, pauliMat (u j) (r j) (c j)) *
            (∏ j : Fin n, pauliMat (v j) (c j) (r j))) =
        ∏ j : Fin n, (pauliMat (u j) * pauliMat (v j)).trace := by
    simp_rw [h1]
    rw [(Fintype.prod_sum (fun j b => (pauliMat (u j) * pauliMat (v j)) b b)).symm]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Matrix.trace, Matrix.diag]
  rw [hsum]
  simp_rw [trace_pauliMat_mul]
  by_cases huv : u = v
  · subst huv
    simp
  · simp only [huv, ↓reduceIte]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp huv
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- The `4^n` Pauli words form a `ℂ`-basis of `Matrix (Fin n → Bool) (Fin n → Bool) ℂ`. -/
noncomputable def pauliWordBasis (n : ℕ) :
    Module.Basis (Fin n → PauliLabel) ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  have hli : LinearIndependent ℂ (fun w : Fin n → PauliLabel => pauliWord w) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc w
    have htr := congrArg (fun M => (pauliWord w * M).trace) hc
    rw [Matrix.mul_zero, Matrix.trace_zero, Finset.mul_sum, Matrix.trace_sum] at htr
    simp_rw [Matrix.mul_smul, Matrix.trace_smul, trace_pauliWord_mul, smul_eq_mul] at htr
    rw [Finset.sum_eq_single w] at htr
    · simp only [↓reduceIte] at htr
      have h2 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
      exact (mul_eq_zero.mp htr).resolve_right h2
    · intro u _ hu
      simp [Ne.symm hu]
    · intro hw; exact (hw (Finset.mem_univ _)).elim
  have hcard : Fintype.card (Fin n → PauliLabel) =
      Module.finrank ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    rw [Module.finrank_matrix]
    have hp : Fintype.card PauliLabel = 4 :=
      (Fintype.card_congr pauliLabelEquivFin4).trans (Fintype.card_fin 4)
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, hp]
    rw [← pow_add, show n + n = 2 * n by ring, pow_mul]
    norm_num
  exact basisOfLinearIndependentOfCardEqFinrank hli hcard

@[simp]
theorem pauliWordBasis_apply {n : ℕ} (w : Fin n → PauliLabel) :
    pauliWordBasis n w = pauliWord w := by
  simp [pauliWordBasis]

/-- Equation (221) (`eq:permutation_representation`): Permutation matrix `R(π)` acting on `n`
qubits by `R(π) |x_1, …, x_n⟩ = |x_{π⁻¹(1)}, …, x_{π⁻¹(n)}⟩`. -/
def permMatrix (n : ℕ) (π : Equiv.Perm (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun y x => if y = x ∘ π.symm then 1 else 0

@[simp]
theorem permMatrix_apply (n : ℕ) (π : Equiv.Perm (Fin n)) (y x : Fin n → Bool) :
    permMatrix n π y x = if y = x ∘ π.symm then 1 else 0 := by
  rfl

/-- `permMatrix` is multiplicative: `R(σ π) = R(σ) R(π)`. -/
theorem permMatrix_mul (n : ℕ) (σ π : Equiv.Perm (Fin n)) :
    permMatrix n (σ * π) = permMatrix n σ * permMatrix n π := by
  ext y x
  rw [permMatrix_apply, Matrix.mul_apply]
  simp only [permMatrix_apply]
  rw [Finset.sum_eq_single (x ∘ π.symm)]
  · simp only [↓reduceIte, mul_one]
    have hcomp : (x ∘ π.symm) ∘ σ.symm = x ∘ (σ * π).symm := by
      ext j; rfl
    rw [hcomp]
  · intro m _ hm
    simp [hm]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- `permMatrix n 1 = 1`. -/
theorem permMatrix_one (n : ℕ) : permMatrix n 1 = 1 := by
  ext y x
  have h1 : x ∘ (1 : Equiv.Perm (Fin n)).symm = x := by ext j; rfl
  rw [permMatrix_apply, Matrix.one_apply, h1]

/-- Conjugate transpose of `permMatrix n π` is `permMatrix n π⁻¹`. -/
theorem permMatrix_conjTranspose (n : ℕ) (π : Equiv.Perm (Fin n)) :
    (permMatrix n π)ᴴ = permMatrix n π⁻¹ := by
  ext y x
  rw [Matrix.conjTranspose_apply, permMatrix_apply, permMatrix_apply]
  have hinv : (π⁻¹).symm = π := rfl
  rw [hinv]
  have heq : x = y ∘ π.symm ↔ y = x ∘ π := by
    constructor
    · intro h; ext j; rw [h]; simp
    · intro h; ext j; rw [h]; simp
  by_cases h : x = y ∘ π.symm
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
      ite_eq_left_of_eq_true _ _ (eq_true (heq.mp h)), star_one]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false (mt heq.mpr h)), star_zero]

/-- The unitary permutation representation `R : S_n →* U(2^n)` on `n` qubits (Eq. (221)). -/
def permRep (n : ℕ) : Equiv.Perm (Fin n) →* Matrix.unitaryGroup (Fin n → Bool) ℂ where
  toFun π := ⟨permMatrix n π, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, permMatrix_conjTranspose,
      ← permMatrix_mul, mul_inv_cancel, permMatrix_one]⟩
  map_one' := Subtype.ext (permMatrix_one n)
  map_mul' σ π := Subtype.ext (permMatrix_mul n σ π)

/-- Underlying matrix of `permRep n π` is `permMatrix n π`. -/
theorem permRep_coe (n : ℕ) (π : Equiv.Perm (Fin n)) :
    (permRep n π : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = permMatrix n π := by
  rfl

/-- Conjugation by `permRep n π` permutes matrix indices by `π`. -/
theorem permRep_conj_apply (n : ℕ) (π : Equiv.Perm (Fin n))
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (y z : Fin n → Bool) :
    ((permRep n π : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * M *
        (permRep n π : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ) y z =
      M (y ∘ π) (z ∘ π) := by
  change (permMatrix n π * M * (permMatrix n π)ᴴ) y z = M (y ∘ π) (z ∘ π)
  rw [permMatrix_conjTranspose, Matrix.mul_apply]
  rw [Finset.sum_eq_single (z ∘ π)]
  · rw [permMatrix_apply, Matrix.mul_apply, Finset.sum_eq_single (y ∘ π)]
    · rw [permMatrix_apply]
      have hy : y = (y ∘ π) ∘ π.symm := by ext j; simp
      have hz : z ∘ π = z ∘ (π⁻¹).symm := rfl
      rw [ite_eq_left_of_eq_true _ _ (eq_true hy),
        ite_eq_left_of_eq_true _ _ (eq_true hz), one_mul, mul_one]
    · intro m _ hm
      have hne : y ≠ m ∘ π.symm := by
        intro h
        apply hm
        ext j
        exact (by simpa using congrFun h (π j) : y (π j) = m j).symm
      simp only [permMatrix_apply, hne, ↓reduceIte, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro m _ hm
    have hne : m ≠ z ∘ (π⁻¹).symm := fun h => hm h
    simp only [permMatrix_apply, hne, ↓reduceIte, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Conjugation by `permRep n π` permutes the tensor factors of an `n`-qubit Pauli word. -/
theorem permRep_conj_pauliWord {n : ℕ} (π : Equiv.Perm (Fin n)) (w : Fin n → PauliLabel) :
    (permRep n π : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * pauliWord w *
        (permRep n π : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ =
      pauliWord (w ∘ π.symm) := by
  ext y z
  rw [permRep_conj_apply, pauliWord_apply, pauliWord_apply]
  refine Fintype.prod_equiv π _ _ fun j => ?_
  simp

end PauliWordsAndPermutations

section SymmetrizedPauliBasis

/-- 4-tuples `(i_1, i_x, i_y, i_z)` of nonnegative integers summing to `n` (Eq. (234)). -/
abbrev PauliCount (n : ℕ) : Type :=
  { t : PauliLabel → ℕ // ∑ a : PauliLabel, t a = n }

/-- Every component of `t : PauliCount n` is bounded by `n`. -/
theorem pauliCount_le {n : ℕ} (t : PauliCount n) (a : PauliLabel) : t.1 a ≤ n := by
  have h := Finset.single_le_sum (f := t.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  exact h.trans_eq t.2

noncomputable instance instFintypePauliCount (n : ℕ) : Fintype (PauliCount n) := by
  refine Fintype.ofInjective
    (fun t : PauliCount n => fun a : PauliLabel =>
      (⟨t.1 a, Nat.lt_succ_of_le (pauliCount_le t a)⟩ : Fin (n + 1))) ?_
  intro t₁ t₂ h
  apply Subtype.ext
  ext a
  exact congrArg Fin.val (congrFun h a)

/-- The multiplicity profile `(i_1, i_x, i_y, i_z)` of a Pauli word `w : Fin n → PauliLabel`. -/
def wordCount {n : ℕ} (w : Fin n → PauliLabel) : PauliCount n :=
  ⟨fun a => (Finset.univ.filter fun j : Fin n => w j = a).card, by
    rw [← Finset.card_biUnion]
    · have hunion : (Finset.univ.biUnion fun a : PauliLabel =>
          Finset.univ.filter fun j : Fin n => w j = a) = Finset.univ := by
        ext j; simp
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    · intro a _ b _ hab
      simp only [Function.onFun, Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      exact hab (hj1.symm.trans hj2)⟩

/-- Permuting a Pauli word preserves its `wordCount`. -/
theorem wordCount_comp_perm {n : ℕ} (w : Fin n → PauliLabel) (π : Equiv.Perm (Fin n)) :
    wordCount (w ∘ π) = wordCount w := by
  apply Subtype.ext
  ext a
  change (Finset.univ.filter fun j : Fin n => w (π j) = a).card =
    (Finset.univ.filter fun j : Fin n => w j = a).card
  refine Finset.card_bij (fun j _ => π j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · intro j₁ _ j₂ _ h; exact π.injective h
  · intro j hj
    refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa using hj

/-- Evaluation of `wordCount w` at a Pauli label `a`. -/
theorem wordCount_apply {n : ℕ} (w : Fin n → PauliLabel) (a : PauliLabel) :
    (wordCount w).1 a = (Finset.univ.filter fun j : Fin n => w j = a).card := by
  rfl

/-- The set `P_i` of all `n`-qubit Pauli words with multiplicity profile `t`. -/
def pauliWordsOfCount {n : ℕ} (t : PauliCount n) : Finset (Fin n → PauliLabel) :=
  Finset.univ.filter fun w => wordCount w = t

/-- Membership characterization for `pauliWordsOfCount t`. -/
theorem mem_pauliWordsOfCount {n : ℕ} {t : PauliCount n} {w : Fin n → PauliLabel} :
    w ∈ pauliWordsOfCount t ↔ wordCount w = t := by
  simp [pauliWordsOfCount]

/-- Every count profile `t : PauliCount n` is realized by an explicit canonical Pauli word
`σ_1^{⊗ i_1} ⊗ σ_x^{⊗ i_x} ⊗ σ_y^{⊗ i_y} ⊗ σ_z^{⊗ i_z}`. -/
def canonicalWord {n : ℕ} (t : PauliCount n) : Fin n → PauliLabel :=
  fun j =>
    if j.1 < t.1 .id then .id
    else if j.1 < t.1 .id + t.1 .x then .x
    else if j.1 < t.1 .id + t.1 .x + t.1 .y then .y
    else .z

private theorem card_filter_Ico_fin {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    (Finset.univ.filter fun j : Fin n => a ≤ j.1 ∧ j.1 < b).card = b - a := by
  refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (b - a))))
    (fun j hj => ⟨j.1 - a, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ h => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      have hv : j₁.1 - a = j₂.1 - a := congrArg Fin.val h
      exact Fin.ext (by omega))
    (fun k _ => ⟨⟨a + k.1, by omega⟩, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Nat.le_add_right _ _, by omega⟩,
      Fin.ext (by simp)⟩)).trans (by simp)

/-- `canonicalWord t` has multiplicity profile `t`. -/
theorem wordCount_canonicalWord {n : ℕ} (t : PauliCount n) :
    wordCount (canonicalWord t) = t := by
  have hsum : t.1 .id + t.1 .x + t.1 .y + t.1 .z = n := by
    simpa [sum_pauliLabel] using t.2
  apply Subtype.ext
  ext a
  change (Finset.univ.filter fun j : Fin n => canonicalWord t j = a).card = t.1 a
  cases a
  · have hfilt : (Finset.univ.filter fun j : Fin n => canonicalWord t j = .id) =
        Finset.univ.filter fun j : Fin n => 0 ≤ j.1 ∧ j.1 < t.1 .id := by
      ext j
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Nat.zero_le, canonicalWord]
      split_ifs <;> simp <;> omega
    rw [hfilt, card_filter_Ico_fin (Nat.zero_le _) (by omega), Nat.sub_zero]
  · have hfilt : (Finset.univ.filter fun j : Fin n => canonicalWord t j = .x) =
        Finset.univ.filter fun j : Fin n => t.1 .id ≤ j.1 ∧ j.1 < t.1 .id + t.1 .x := by
      ext j
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, canonicalWord]
      split_ifs <;> simp <;> omega
    rw [hfilt, card_filter_Ico_fin (Nat.le_add_right _ _) (by omega), Nat.add_sub_cancel_left]
  · have hfilt : (Finset.univ.filter fun j : Fin n => canonicalWord t j = .y) =
        Finset.univ.filter fun j : Fin n =>
          t.1 .id + t.1 .x ≤ j.1 ∧ j.1 < t.1 .id + t.1 .x + t.1 .y := by
      ext j
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, canonicalWord]
      split_ifs <;> simp <;> omega
    rw [hfilt, card_filter_Ico_fin (Nat.le_add_right _ _) (by omega), Nat.add_sub_cancel_left]
  · have hfilt : (Finset.univ.filter fun j : Fin n => canonicalWord t j = .z) =
        Finset.univ.filter fun j : Fin n =>
          t.1 .id + t.1 .x + t.1 .y ≤ j.1 ∧ j.1 < n := by
      ext j
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, canonicalWord, j.2, and_true]
      split_ifs <;> simp <;> omega
    rw [hfilt, card_filter_Ico_fin (by omega) le_rfl]
    omega

/-- Two Pauli words have the same `wordCount` if and only if they lie in the same `S_n`-orbit. -/
theorem exists_perm_comp_eq_of_wordCount_eq {n : ℕ} {u v : Fin n → PauliLabel}
    (h : wordCount u = wordCount v) :
    ∃ π : Equiv.Perm (Fin n), u ∘ π.symm = v := by
  have hfiber : ∀ a : PauliLabel,
      Nonempty ({j : Fin n // u j = a} ≃ {j : Fin n // v j = a}) := by
    intro a
    apply Fintype.card_eq.mp
    have ha := congrFun (congrArg Subtype.val h) a
    simpa [wordCount, Fintype.card_subtype] using ha
  let e : ∀ a : PauliLabel, {j : Fin n // u j = a} ≃ {j : Fin n // v j = a} :=
    fun a => Classical.choice (hfiber a)
  let eSigma : (Σ a : PauliLabel, {j : Fin n // u j = a}) ≃
      (Σ a : PauliLabel, {j : Fin n // v j = a}) :=
    Equiv.sigmaCongrRight e
  let eu : Fin n ≃ Σ a : PauliLabel, {j : Fin n // u j = a} :=
    { toFun := fun j => ⟨u j, j, rfl⟩
      invFun := fun x => x.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨a, j, hj⟩ => by subst hj; rfl }
  let ev : Fin n ≃ Σ a : PauliLabel, {j : Fin n // v j = a} :=
    { toFun := fun j => ⟨v j, j, rfl⟩
      invFun := fun x => x.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨a, j, hj⟩ => by subst hj; rfl }
  let π : Equiv.Perm (Fin n) := (eu.trans eSigma).trans ev.symm
  refine ⟨π, ?_⟩
  ext j
  have hsymm : π.symm j = ((e (v j)).symm ⟨j, rfl⟩).1 := rfl
  rw [Function.comp_apply, hsymm]
  exact ((e (v j)).symm ⟨j, rfl⟩).2

private theorem fiber_equiv_congr {α β γ : Type*} {u : α → β}
    (f : ∀ b : β, {a : α // u a = b} → γ)
    {b₁ b₂ : β} (hb : b₁ = b₂) (x : {a : α // u a = b₁}) (y : {a : α // u a = b₂})
    (hxy : x.1 = y.1) : f b₁ x = f b₂ y := by
  subst hb
  congr 1
  exact Subtype.ext hxy

/-- Number of permutations `π ∈ S_n` mapping a Pauli word `u` to `v` (with
`wordCount u = wordCount v`) is `i_1! i_x! i_y! i_z!`. -/
theorem card_perm_comp_eq {n : ℕ} {u v : Fin n → PauliLabel} (h : wordCount u = wordCount v) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => u ∘ π.symm = v).card =
      ∏ a : PauliLabel, ((wordCount u).1 a)! := by
  obtain ⟨π₀, hπ₀⟩ := exists_perm_comp_eq_of_wordCount_eq h
  have hbij_stab :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => u ∘ π.symm = v).card =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => u ∘ σ = u).card := by
    refine Finset.card_bij (fun π _ => π.symm * π₀) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      ext j
      change u (π.symm (π₀ j)) = u j
      have h1 := congrFun hπ (π₀ j)
      have h2 := congrFun hπ₀ (π₀ j)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1 h2
      rw [h1, ← h2]
    · intro π₁ _ π₂ _ h12
      have hinv : π₁.symm = π₂.symm := mul_right_cancel h12
      exact Equiv.symm_bijective.injective hinv
    · intro σ hσ
      refine ⟨π₀ * σ.symm, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        ext j
        change u (σ (π₀.symm j)) = v j
        have h1 := congrFun hσ (π₀.symm j)
        have h2 := congrFun hπ₀ j
        simp only [Function.comp_apply] at h1 h2
        rw [h1, h2]
      · change (π₀ * σ⁻¹)⁻¹ * π₀ = σ
        simp
  rw [hbij_stab]
  let equivStab : {σ : Equiv.Perm (Fin n) // u ∘ σ = u} ≃
      (∀ a : PauliLabel, Equiv.Perm {j : Fin n // u j = a}) :=
    { toFun := fun ⟨σ, hσ⟩ a =>
        { toFun := fun ⟨j, hj⟩ => ⟨σ j, by simpa [hj] using congrFun hσ j⟩
          invFun := fun ⟨j, hj⟩ => ⟨σ.symm j, by
            have h1 := congrFun hσ (σ.symm j)
            simpa [hj] using h1.symm⟩
          left_inv := fun ⟨j, _⟩ => Subtype.ext (σ.symm_apply_apply j)
          right_inv := fun ⟨j, _⟩ => Subtype.ext (σ.apply_symm_apply j) }
      invFun := fun τ =>
        ⟨{ toFun := fun j => (τ (u j) ⟨j, rfl⟩).1
           invFun := fun j => ((τ (u j)).symm ⟨j, rfl⟩).1
           left_inv := fun j => by
             dsimp only
             have h1 := fiber_equiv_congr (u := u) (fun a x => ((τ a).symm x).1)
               (τ (u j) ⟨j, rfl⟩).2 ⟨(τ (u j) ⟨j, rfl⟩).1, rfl⟩ (τ (u j) ⟨j, rfl⟩) rfl
             rw [h1, Equiv.symm_apply_apply]
           right_inv := fun j => by
             dsimp only
             have h1 := fiber_equiv_congr (u := u) (fun a x => (τ a x).1)
               ((τ (u j)).symm ⟨j, rfl⟩).2 ⟨((τ (u j)).symm ⟨j, rfl⟩).1, rfl⟩
               ((τ (u j)).symm ⟨j, rfl⟩) rfl
             rw [h1, Equiv.apply_symm_apply] },
          by
            ext j
            exact (τ (u j) ⟨j, rfl⟩).2⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext; ext j; rfl
      right_inv := fun τ => by
        ext a ⟨j, hj⟩
        subst hj; rfl }
  have hcard1 : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => u ∘ σ = u).card =
      Fintype.card {σ : Equiv.Perm (Fin n) // u ∘ σ = u} := by
    rw [Fintype.card_subtype]
  rw [hcard1, Fintype.card_congr equivStab, Fintype.card_pi]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Fintype.card_perm]
  congr 1
  simp [wordCount, Fintype.card_subtype]

/-- Equations (228) and (394): The completely symmetrized Pauli basis operator
`A_i = ∑_{p ∈ P_i} p`. -/
noncomputable def symPauliOp {n : ℕ} (t : PauliCount n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ w ∈ pauliWordsOfCount t, pauliWord w

/-- Sum expansion of `symPauliOp`. -/
theorem symPauliOp_eq_sum {n : ℕ} (t : PauliCount n) :
    symPauliOp t = ∑ w ∈ pauliWordsOfCount t, pauliWord w := by
  rfl

/-- Equation (228) = Equation (394): `symPauliOp t` equals the normalized Reynolds sum over `S_n`
applied to the canonical Pauli word `σ_1^{⊗ i_1} ⊗ σ_x^{⊗ i_x} ⊗ σ_y^{⊗ i_y} ⊗ σ_z^{⊗ i_z}`. -/
theorem symPauliOp_eq_reynolds_sum {n : ℕ} (t : PauliCount n) :
    symPauliOp t =
      (((t.1 .id)! * (t.1 .x)! * (t.1 .y)! * (t.1 .z)! : ℂ)⁻¹) •
        ∑ π : Equiv.Perm (Fin n),
          (permRep n π : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
            pauliWord (canonicalWord t) *
            (permRep n π : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ := by
  simp_rw [permRep_conj_pauliWord]
  have hgroup :
      (∑ π : Equiv.Perm (Fin n), pauliWord (canonicalWord t ∘ π.symm)) =
        ∑ w ∈ pauliWordsOfCount t,
          ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => canonicalWord t ∘ π.symm = w),
            pauliWord (canonicalWord t ∘ π.symm) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun π : Equiv.Perm (Fin n) =>
      canonicalWord t ∘ π.symm) (t := pauliWordsOfCount t)]
    intro π _
    simp only [pauliWordsOfCount, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [wordCount_comp_perm, wordCount_canonicalWord]
  rw [hgroup]
  have hinner : ∀ w ∈ pauliWordsOfCount t,
      (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => canonicalWord t ∘ π.symm = w),
          pauliWord (canonicalWord t ∘ π.symm)) =
        ((t.1 .id)! * (t.1 .x)! * (t.1 .y)! * (t.1 .z)! : ℂ) • pauliWord w := by
    intro w hw
    simp only [pauliWordsOfCount, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hcongr :
        (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => canonicalWord t ∘ π.symm = w),
            pauliWord (canonicalWord t ∘ π.symm)) =
          ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => canonicalWord t ∘ π.symm = w),
            pauliWord w := by
      refine Finset.sum_congr rfl fun π hπ => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      rw [hπ]
    rw [hcongr, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    have hcard := card_perm_comp_eq (wordCount_canonicalWord t |>.trans hw.symm)
    rw [hcard, wordCount_canonicalWord, prod_pauliLabel]
    push_cast
    rfl
  rw [Finset.sum_congr rfl hinner, ← Finset.smul_sum, smul_smul]
  have hne : ((t.1 .id)! * (t.1 .x)! * (t.1 .y)! * (t.1 .z)! : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;>
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [inv_mul_cancel₀ hne, one_smul, symPauliOp_eq_sum]

/-- Every symmetrized Pauli operator `symPauliOp t` is `S_n`-invariant. -/
theorem symPauliOp_mem_invariantSubalgebra {n : ℕ} (t : PauliCount n) :
    symPauliOp t ∈ invariantSubalgebra (permRep n) := by
  rw [mem_invariantSubalgebra_iff, isInvariantOperator_iff]
  intro π
  rw [symPauliOp_eq_sum, Finset.mul_sum, Finset.sum_mul]
  simp_rw [permRep_conj_pauliWord]
  refine Finset.sum_bij (fun w _ => w ∘ π.symm) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro w hw
    simp only [pauliWordsOfCount, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rw [wordCount_comp_perm, hw]
  · intro w₁ _ w₂ _ h
    ext j
    have hj := congrFun h (π j)
    simpa using hj
  · intro w hw
    refine ⟨w ∘ π, ?_, by ext j; simp⟩
    simp only [pauliWordsOfCount, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rw [wordCount_comp_perm, hw]

/-- Every symmetrized Pauli operator is Hermitian. -/
theorem symPauliOp_isHermitian {n : ℕ} (t : PauliCount n) :
    (symPauliOp t).IsHermitian := by
  rw [Matrix.IsHermitian, symPauliOp_eq_sum, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun w _ => (pauliWord_isHermitian w).eq

/-- The symmetrized Pauli operators `{A_t : t ∈ PauliCount n}` form a `ℂ`-basis of
`invariantSubalgebra (permRep n)`. -/
noncomputable def symPauliBasis (n : ℕ) :
    Module.Basis (PauliCount n) ℂ (invariantSubalgebra (permRep n)) := by
  let vec : PauliCount n → invariantSubalgebra (permRep n) :=
    fun t => ⟨symPauliOp t, symPauliOp_mem_invariantSubalgebra t⟩
  have hli : LinearIndependent ℂ vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc t
    have hval := congrArg (invariantSubalgebra (permRep n)).subtype hc
    rw [map_sum, map_zero] at hval
    simp only [map_smul, StarSubalgebra.coe_subtype, vec, symPauliOp_eq_sum,
      Finset.smul_sum] at hval
    have htr := congrArg (fun M => (pauliWord (canonicalWord t) * M).trace) hval
    rw [Matrix.mul_zero, Matrix.trace_zero, Finset.mul_sum, Matrix.trace_sum] at htr
    simp_rw [Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
      trace_pauliWord_mul, smul_eq_mul] at htr
    rw [Finset.sum_eq_single t] at htr
    · rw [Finset.sum_eq_single (canonicalWord t)] at htr
      · simp only [↓reduceIte] at htr
        have h2 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
        exact (mul_eq_zero.mp htr).resolve_right h2
      · intro w _ hw
        simp [Ne.symm hw]
      · intro hnot
        exfalso
        apply hnot
        simp [pauliWordsOfCount, wordCount_canonicalWord]
    · intro t' _ ht'
      refine Finset.sum_eq_zero fun w hw => ?_
      simp only [pauliWordsOfCount, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hne : canonicalWord t ≠ w := by
        intro heq
        apply ht'
        rw [← hw, ← heq, wordCount_canonicalWord]
      simp [hne]
    · intro ht; exact (ht (Finset.mem_univ _)).elim
  have hspan : Submodule.span ℂ (Set.range vec) = ⊤ := by
    rw [eq_top_iff]
    intro H _
    let b := pauliWordBasis n
    let HM : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (H : Matrix _ _ ℂ)
    have hHrepr : HM = ∑ w : Fin n → PauliLabel, b.repr HM w • pauliWord w := by
      simpa [b] using (b.sum_repr HM).symm
    have hconst : ∀ u v : Fin n → PauliLabel, wordCount u = wordCount v →
        b.repr HM u = b.repr HM v := by
      intro u v huv
      obtain ⟨π, hπ⟩ := exists_perm_comp_eq_of_wordCount_eq huv
      have hinv : (permRep n π : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * HM *
          (permRep n π : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ = HM :=
        (isInvariantOperator_iff (permRep n) HM).mp
          ((mem_invariantSubalgebra_iff (permRep n) HM).mp H.property) π
      have htr : ((pauliWord v) * HM).trace = ((pauliWord u) * HM).trace := by
        conv_lhs => rw [← hinv, ← hπ, ← permRep_conj_pauliWord]
        have hunit : (permRep n π : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)ᴴ *
            (permRep n π : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using
            Matrix.mem_unitaryGroup_iff'.mp (permRep n π).property
        have hcancel :
            (permRep n π : Matrix _ _ ℂ) * pauliWord u * (permRep n π : Matrix _ _ ℂ)ᴴ *
              ((permRep n π : Matrix _ _ ℂ) * HM * (permRep n π : Matrix _ _ ℂ)ᴴ) =
            (permRep n π : Matrix _ _ ℂ) * (pauliWord u * HM) *
              (permRep n π : Matrix _ _ ℂ)ᴴ := by
          calc
            (permRep n π : Matrix _ _ ℂ) * pauliWord u * (permRep n π : Matrix _ _ ℂ)ᴴ *
                ((permRep n π : Matrix _ _ ℂ) * HM * (permRep n π : Matrix _ _ ℂ)ᴴ)
                = (permRep n π : Matrix _ _ ℂ) * pauliWord u *
                    (((permRep n π : Matrix _ _ ℂ)ᴴ * (permRep n π : Matrix _ _ ℂ)) *
                      (HM * (permRep n π : Matrix _ _ ℂ)ᴴ)) := by
                  simp only [Matrix.mul_assoc]
            _ = (permRep n π : Matrix _ _ ℂ) * (pauliWord u * HM) *
                  (permRep n π : Matrix _ _ ℂ)ᴴ := by
                  rw [hunit, Matrix.one_mul]
                  simp only [Matrix.mul_assoc]
        rw [hcancel, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hunit, Matrix.one_mul]
      have hcoeff : ∀ w : Fin n → PauliLabel,
          (pauliWord w * HM).trace = b.repr HM w * (2 : ℂ) ^ n := by
        intro w
        conv_lhs => rw [hHrepr]
        rw [Finset.mul_sum, Matrix.trace_sum]
        simp_rw [Matrix.mul_smul, Matrix.trace_smul, trace_pauliWord_mul, smul_eq_mul]
        rw [Finset.sum_eq_single w]
        · simp
        · intro w' _ hw'; simp [Ne.symm hw']
        · intro hw; exact (hw (Finset.mem_univ _)).elim
      rw [hcoeff v, hcoeff u] at htr
      have h2 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
      exact (mul_right_cancel₀ h2 htr).symm
    have hHsum : H = ∑ t : PauliCount n, b.repr HM (canonicalWord t) • vec t := by
      apply Subtype.ext
      change HM = (invariantSubalgebra (permRep n)).subtype
        (∑ t : PauliCount n, b.repr HM (canonicalWord t) • vec t)
      rw [map_sum]
      simp only [map_smul, StarSubalgebra.coe_subtype, vec, symPauliOp_eq_sum, Finset.smul_sum]
      conv_lhs => rw [hHrepr]
      have hpart := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := (Finset.univ : Finset (PauliCount n))) (g := wordCount)
        (f := fun w => b.repr HM w • pauliWord w)
        (fun _ _ => Finset.mem_univ _)).symm
      conv_lhs => rw [hpart]
      refine Finset.sum_congr rfl fun t _ => ?_
      refine Finset.sum_congr rfl fun w hw => ?_
      simp only [pauliWordsOfCount, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [hconst w (canonicalWord t) (hw.trans (wordCount_canonicalWord t).symm)]
    rw [hHsum]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  exact Module.Basis.mk hli (by rw [hspan])

@[simp]
theorem symPauliBasis_apply {n : ℕ} (t : PauliCount n) :
    (symPauliBasis n t : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = symPauliOp t := by
  rw [symPauliBasis, Module.Basis.coe_mk]

private theorem sum_range_choose_two (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.choose (k + 2) 2 = Nat.choose (n + 3) 3 := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show m + 1 + 3 = (m + 3) + 1 by omega,
      show m + 1 + 2 = m + 3 by omega, Nat.choose_succ_succ (m + 3) 2]
    ring

private theorem sum_range_add_one (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k + 1) = Nat.choose (n + 2) 2 := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show m + 1 + 2 = (m + 2) + 1 by omega,
      Nat.choose_succ_succ (m + 2) 1, Nat.choose_one_right]
    ring

/-- Stars-and-bars cardinality: `|PauliCount n| = Nat.choose (n + 3) 3`. -/
theorem card_pauliCount (n : ℕ) : Fintype.card (PauliCount n) = Nat.choose (n + 3) 3 := by
  let equivNest : PauliCount n ≃
      Σ k : Fin (n + 1), Σ j : Fin (k.1 + 1), Fin (j.1 + 1) :=
    { toFun := fun t =>
        have hsum : t.1 .id + t.1 .x + t.1 .y + t.1 .z = n := by
          simpa [sum_pauliLabel] using t.2
        ⟨⟨t.1 .id + t.1 .x + t.1 .y, by omega⟩,
          ⟨t.1 .id + t.1 .x, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩,
          ⟨t.1 .id, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
      invFun := fun ⟨k, j, i⟩ =>
        ⟨fun a =>
          match a with
          | .id => i.1
          | .x => j.1 - i.1
          | .y => k.1 - j.1
          | .z => n - k.1,
          by
            rw [sum_pauliLabel]
            dsimp only
            have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
            have hj : j.1 ≤ k.1 := Nat.lt_succ_iff.mp j.2
            have hk : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
            omega⟩
      left_inv := fun t => by
        have hsum : t.1 .id + t.1 .x + t.1 .y + t.1 .z = n := by
          simpa [sum_pauliLabel] using t.2
        apply Subtype.ext
        ext a
        cases a <;> dsimp only <;> omega
      right_inv := fun ⟨k, j, i⟩ => by
        have hi : i.1 ≤ j.1 := Nat.lt_succ_iff.mp i.2
        have hj : j.1 ≤ k.1 := Nat.lt_succ_iff.mp j.2
        have hk : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
        have hmk : ∀ (k₁ k₂ : Fin (n + 1)) (j₁ : Fin (k₁.1 + 1)) (j₂ : Fin (k₂.1 + 1))
            (i₁ : Fin (j₁.1 + 1)) (i₂ : Fin (j₂.1 + 1)),
            k₁.1 = k₂.1 → j₁.1 = j₂.1 → i₁.1 = i₂.1 →
            (⟨k₁, j₁, i₁⟩ : Σ k : Fin (n + 1), Σ j : Fin (k.1 + 1), Fin (j.1 + 1)) =
              ⟨k₂, j₂, i₂⟩ := by
          rintro ⟨k₁, _⟩ ⟨k₂, _⟩ ⟨j₁, _⟩ ⟨j₂, _⟩ ⟨i₁, _⟩ ⟨i₂, _⟩ rfl rfl rfl
          rfl
        exact hmk _ k _ j _ i (by dsimp only; omega) (by dsimp only; omega) rfl }
  rw [Fintype.card_congr equivNest, Fintype.card_sigma]
  simp only [Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k => ∑ j : Fin (k + 1), (j.1 + 1))]
  have hinner : ∀ k : ℕ, (∑ j : Fin (k + 1), (j.1 + 1)) = Nat.choose (k + 2) 2 := fun k => by
    rw [Fin.sum_univ_eq_sum_range (fun j => j + 1), sum_range_add_one]
  simp_rw [hinner]
  exact sum_range_choose_two n

/-- Dimension of the `S_n`-invariant *-subalgebra on `n` qubits equals `Nat.choose (n + 3) 3`
(Section 4, L238 and Appendix A, L326). -/
theorem finrank_permInvariantSubalgebra (n : ℕ) :
    Module.finrank ℂ (invariantSubalgebra (permRep n)) = Nat.choose (n + 3) 3 := by
  rw [Module.finrank_eq_card_basis (symPauliBasis n), card_pauliCount]

end SymmetrizedPauliBasis

section AppendixBStructureConstants

/-- Multinomial counting lemma: for a finite set `S` and a count vector `m : β → ℕ` summing to
`S.card`, the number of functions `g : S → β` with fiber sizes `m` satisfies
`(#{g} * ∏ b, (m b)!) = (S.card)!`. -/
theorem card_fun_with_counts_mul_prod_factorial {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (m : β → ℕ) (hm : ∑ b : β, m b = Fintype.card α) :
    (Finset.univ.filter fun g : α → β =>
        ∀ b : β, (Finset.univ.filter fun a : α => g a = b).card = m b).card *
      (∏ b : β, (m b)!) = (Fintype.card α)! := by
  let D := Σ b : β, Fin (m b)
  have hcardD : Fintype.card D = Fintype.card α := by
    simp [D, Fintype.card_sigma, Fintype.card_fin, hm]
  let fiberEquiv (e : D ≃ α) (b : β) : Fin (m b) ≃ {a : α // (e.symm a).1 = b} :=
    { toFun := fun k => ⟨e ⟨b, k⟩, by simp⟩
      invFun := fun ⟨a, ha⟩ =>
        ⟨(e.symm a).2.1, by rw [← ha]; exact (e.symm a).2.2⟩
      left_inv := fun k => by
        apply Fin.ext
        change (e.symm (e ⟨b, k⟩)).2.1 = k.1
        rw [Equiv.symm_apply_apply]
      right_inv := fun ⟨a, ha⟩ => by
        apply Subtype.ext
        change e ⟨b, ⟨(e.symm a).2.1, _⟩⟩ = a
        have heq_fn : ∀ (x : D) (hx : x.1 = b),
            (⟨b, ⟨x.2.1, by rw [← hx]; exact x.2.2⟩⟩ : D) = x := by
          rintro ⟨b', k'⟩ rfl
          rfl
        rw [heq_fn (e.symm a) ha, e.apply_symm_apply] }
  let equiv1 : (D ≃ α) ≃
      Σ g : {g : α → β // ∀ b : β, (Finset.univ.filter fun a : α => g a = b).card = m b},
        (∀ b : β, Fin (m b) ≃ {a : α // g.1 a = b}) :=
    { toFun := fun e =>
        ⟨⟨fun a => (e.symm a).1, fun b => by
            rw [← Fintype.card_subtype]
            exact (Fintype.card_congr (fiberEquiv e b).symm).trans (Fintype.card_fin (m b))⟩,
          fun b => fiberEquiv e b⟩
      invFun := fun ⟨⟨g, _⟩, τ⟩ =>
        { toFun := fun ⟨b, k⟩ => (τ b k).1
          invFun := fun a => ⟨g a, (τ (g a)).symm ⟨a, rfl⟩⟩
          left_inv := fun ⟨b, k⟩ => by
            dsimp only
            have hb : g (τ b k).1 = b := (τ b k).2
            refine Sigma.ext hb ?_
            have hval : ((τ (g (τ b k).1)).symm ⟨(τ b k).1, rfl⟩).1 = k.1 := by
              have h1 := fiber_equiv_congr (u := g) (fun b' x => ((τ b').symm x).1)
                hb ⟨(τ b k).1, rfl⟩ (τ b k) rfl
              rw [h1, Equiv.symm_apply_apply]
            have hcast : ∀ {b₁ b₂ : β} (h : b₁ = b₂) (x : Fin (m b₁)) (y : Fin (m b₂)),
                x.1 = y.1 → HEq x y := by
              rintro b₁ _ rfl x y hxy
              exact heq_of_eq (Fin.ext hxy)
            exact hcast hb _ _ hval
          right_inv := fun a => by
            have h1 := ((τ (g a)).apply_symm_apply ⟨a, rfl⟩)
            exact congrArg Subtype.val h1 }
      left_inv := fun e => by
        ext ⟨b, k⟩; rfl
      right_inv := fun ⟨⟨g, hg⟩, τ⟩ => by
        refine Sigma.ext ?_ (heq_of_eq ?_)
        · apply Subtype.ext; ext a; rfl
        · funext b; ext k; rfl }
  have hleft : Fintype.card (D ≃ α) = (Fintype.card α)! := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hcardD), hcardD]
  rw [← hleft, Fintype.card_congr equiv1, Fintype.card_sigma]
  have hfib : ∀ g : {g : α → β // ∀ b : β, (Finset.univ.filter fun a : α => g a = b).card = m b},
      Fintype.card (∀ b : β, Fin (m b) ≃ {a : α // g.1 a = b}) = ∏ b : β, (m b)! := by
    intro g
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun b _ => ?_
    have hcb : Fintype.card {a : α // g.1 a = b} = m b := by
      rw [Fintype.card_subtype, g.2 b]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcb])),
      Fintype.card_fin]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_subtype]

/-- The 4-part multinomial coefficient `k! / (a! b! c! d!)` as a natural number. -/
def multinom4 (k a b c d : ℕ) : ℕ :=
  k ! / (a ! * b ! * c ! * d !)

/-- The constrained 16-variable table `{f_{ab}}_{a,b ∈ {1,x,y,z}}` subject to Eqs. (375) and
(380)–(383) of Appendix B (`lemma:x_struct_consts`). -/
abbrev StructCountTable {n : ℕ} (t₁ t₂ t₃ : PauliCount n) : Type :=
  { f : PauliLabel → PauliLabel → ℕ //
      (∀ b : PauliLabel, ∑ a : PauliLabel, f a b = t₂.1 b) ∧
      (∀ a : PauliLabel, ∑ b : PauliLabel, f a b = t₁.1 a) ∧
      (∀ c : PauliLabel,
        (∑ a : PauliLabel, ∑ b : PauliLabel, if pauliMulLabel a b = c then f a b else 0) =
          t₃.1 c) }

/-- Every entry of a `StructCountTable` is bounded by `n`. -/
theorem structCountTable_le {n : ℕ} {t₁ t₂ t₃ : PauliCount n}
    (f : StructCountTable t₁ t₂ t₃) (a b : PauliLabel) : f.1 a b ≤ n := by
  have h1 : f.1 a b ≤ ∑ b' : PauliLabel, f.1 a b' :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  rw [f.2.2.1 a] at h1
  exact h1.trans (pauliCount_le t₁ a)

noncomputable instance instFintypeStructCountTable {n : ℕ} (t₁ t₂ t₃ : PauliCount n) :
    Fintype (StructCountTable t₁ t₂ t₃) := by
  refine Fintype.ofInjective
    (fun f : StructCountTable t₁ t₂ t₃ =>
      fun a b : PauliLabel => (⟨f.1 a b, Nat.lt_succ_of_le (structCountTable_le f a b)⟩ :
        Fin (n + 1))) ?_
  intro f₁ f₂ h
  apply Subtype.ext
  ext a b
  exact congrArg Fin.val (congrFun (congrFun h a) b)

/-- Explicit Equation (365)–(370) formula for the structure constants `X^{i,j}_k` of the
completely symmetrized Pauli basis. -/
noncomputable def pauliStructConst {n : ℕ} (t₁ t₂ t₃ : PauliCount n) : ℂ :=
  ∑ f : StructCountTable t₁ t₂ t₃,
    ((multinom4 (t₃.1 .id) (f.1 .id .id) (f.1 .x .x) (f.1 .y .y) (f.1 .z .z) *
      multinom4 (t₃.1 .x) (f.1 .id .x) (f.1 .x .id) (f.1 .y .z) (f.1 .z .y) *
      multinom4 (t₃.1 .y) (f.1 .id .y) (f.1 .y .id) (f.1 .x .z) (f.1 .z .x) *
      multinom4 (t₃.1 .z) (f.1 .id .z) (f.1 .z .id) (f.1 .x .y) (f.1 .y .x) : ℕ) : ℂ) *
      Complex.I ^ (f.1 .x .y + f.1 .y .z + f.1 .z .x) *
      (-Complex.I) ^ (f.1 .y .x + f.1 .x .z + f.1 .z .y)

private theorem prod_pauliMulPhase_eq {n : ℕ} (u v : Fin n → PauliLabel) :
    (∏ j : Fin n, pauliMulPhase (u j) (v j)) =
      Complex.I ^ ((Finset.univ.filter fun j => u j = .x ∧ v j = .y).card +
          (Finset.univ.filter fun j => u j = .y ∧ v j = .z).card +
          (Finset.univ.filter fun j => u j = .z ∧ v j = .x).card) *
        (-Complex.I) ^ ((Finset.univ.filter fun j => u j = .y ∧ v j = .x).card +
          (Finset.univ.filter fun j => u j = .x ∧ v j = .z).card +
          (Finset.univ.filter fun j => u j = .z ∧ v j = .y).card) := by
  have hgroup :
      (∏ j : Fin n, pauliMulPhase (u j) (v j)) =
        ∏ p : PauliLabel × PauliLabel,
          pauliMulPhase p.1 p.2 ^
            (Finset.univ.filter fun j : Fin n => u j = p.1 ∧ v j = p.2).card := by
    rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ)
      (t := (Finset.univ : Finset (PauliLabel × PauliLabel)))
      (g := fun j : Fin n => (u j, v j)) (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hfilt : (Finset.univ.filter fun j : Fin n => (u j, v j) = p) =
        Finset.univ.filter fun j : Fin n => u j = p.1 ∧ v j = p.2 := by
      ext j; simp [Prod.ext_iff]
    rw [hfilt]
    have hcongr : (∏ j ∈ Finset.univ.filter (fun j : Fin n => u j = p.1 ∧ v j = p.2),
        pauliMulPhase (u j) (v j)) =
        ∏ _j ∈ Finset.univ.filter (fun j : Fin n => u j = p.1 ∧ v j = p.2),
          pauliMulPhase p.1 p.2 := by
      refine Finset.prod_congr rfl fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [hj.1, hj.2]
    rw [hcongr, Finset.prod_const]
  rw [hgroup, Fintype.prod_prod_type]
  simp_rw [prod_pauliLabel, pauliMulPhase, one_pow, mul_one, one_mul, pow_add]
  ring

private theorem card_pair_words_with_table {n : ℕ} (t₁ t₂ t₃ : PauliCount n)
    (w₃ : Fin n → PauliLabel) (hw₃ : wordCount w₃ = t₃) (f : StructCountTable t₁ t₂ t₃) :
    (Finset.univ.filter fun p : (Fin n → PauliLabel) × (Fin n → PauliLabel) =>
        (∀ j, pauliMulLabel (p.1 j) (p.2 j) = w₃ j) ∧
        (∀ a b, (Finset.univ.filter fun j => p.1 j = a ∧ p.2 j = b).card = f.1 a b)).card =
      multinom4 (t₃.1 .id) (f.1 .id .id) (f.1 .x .x) (f.1 .y .y) (f.1 .z .z) *
        multinom4 (t₃.1 .x) (f.1 .id .x) (f.1 .x .id) (f.1 .y .z) (f.1 .z .y) *
        multinom4 (t₃.1 .y) (f.1 .id .y) (f.1 .y .id) (f.1 .x .z) (f.1 .z .x) *
        multinom4 (t₃.1 .z) (f.1 .id .z) (f.1 .z .id) (f.1 .x .y) (f.1 .y .x) := by
  have hmul_eq : ∀ c : PauliLabel,
      (Finset.univ.filter fun g : {j : Fin n // w₃ j = c} → PauliLabel =>
          ∀ a : PauliLabel, (Finset.univ.filter fun j : {j : Fin n // w₃ j = c} => g j = a).card =
            f.1 a (pauliMulLabel a c)).card =
        (t₃.1 c)! / (∏ a : PauliLabel, (f.1 a (pauliMulLabel a c))!) := by
    intro c
    have hsum_c : ∑ a : PauliLabel, f.1 a (pauliMulLabel a c) =
        Fintype.card {j : Fin n // w₃ j = c} := by
      have hcard_c : Fintype.card {j : Fin n // w₃ j = c} = t₃.1 c := by
        rw [Fintype.card_subtype]
        simpa [wordCount] using congrFun (congrArg Subtype.val hw₃) c
      rw [hcard_c, ← f.2.2.2 c]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (pauliMulLabel a c)]
      · simp [pauliMulLabel_invol]
      · intro b _ hb
        have hne : pauliMulLabel a b ≠ c := fun h => hb ((pauliMulLabel_eq_iff a b c).mp h)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hmult := card_fun_with_counts_mul_prod_factorial
      (α := {j : Fin n // w₃ j = c}) (fun a => f.1 a (pauliMulLabel a c)) hsum_c
    have hcard_c : Fintype.card {j : Fin n // w₃ j = c} = t₃.1 c := by
      rw [Fintype.card_subtype]
      simpa [wordCount] using congrFun (congrArg Subtype.val hw₃) c
    rw [hcard_c] at hmult
    have hpos : 0 < ∏ a : PauliLabel, (f.1 a (pauliMulLabel a c))! :=
      Finset.prod_pos fun a _ => Nat.factorial_pos _
    exact Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt hpos) hmult
  let S := {p : (Fin n → PauliLabel) × (Fin n → PauliLabel) //
      (∀ j, pauliMulLabel (p.1 j) (p.2 j) = w₃ j) ∧
      (∀ a b, (Finset.univ.filter fun j => p.1 j = a ∧ p.2 j = b).card = f.1 a b)}
  let T (c : PauliLabel) := {g : {j : Fin n // w₃ j = c} → PauliLabel //
      ∀ a : PauliLabel, (Finset.univ.filter fun j : {j : Fin n // w₃ j = c} => g j = a).card =
        f.1 a (pauliMulLabel a c)}
  let equivST : S ≃ (∀ c : PauliLabel, T c) :=
    { toFun := fun ⟨⟨u, v⟩, huv, hcnt⟩ c =>
        ⟨fun j => u j.1, fun a => by
          rw [← hcnt a (pauliMulLabel a c)]
          refine Finset.card_bij (fun j _ => j.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro ⟨j, hj⟩ hja
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hja ⊢
            refine ⟨hja, ?_⟩
            have hmul : pauliMulLabel (u j) (v j) = w₃ j := huv j
            rw [hja, hj] at hmul
            exact (pauliMulLabel_eq_iff a (v j) c).mp hmul
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hmul : pauliMulLabel (u j) (v j) = w₃ j := huv j
            have hwc : w₃ j = c := by
              rw [← hmul, hj.1, hj.2, pauliMulLabel_invol]
            exact ⟨⟨j, hwc⟩, by simp [hj.1], rfl⟩⟩
      invFun := fun G =>
        ⟨(fun j => (G (w₃ j)).1 ⟨j, rfl⟩,
          fun j => pauliMulLabel ((G (w₃ j)).1 ⟨j, rfl⟩) (w₃ j)),
          ⟨fun j => pauliMulLabel_invol _ _, fun a b => by
            let c := pauliMulLabel a b
            have hbc : b = pauliMulLabel a c := (pauliMulLabel_eq_iff a b c).mp rfl
            rw [hbc, ← (G c).2 a]
            have hwc_of : ∀ j : Fin n, (G (w₃ j)).1 ⟨j, rfl⟩ = a →
                pauliMulLabel ((G (w₃ j)).1 ⟨j, rfl⟩) (w₃ j) = pauliMulLabel a c → w₃ j = c := by
              intro j h1 h2
              rw [h1] at h2
              have h3 := congrArg (pauliMulLabel a) h2
              simpa [pauliMulLabel_invol] using h3
            refine Finset.card_bij (fun j hj =>
                ⟨j, by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                  exact hwc_of j hj.1 hj.2⟩)
              ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              have hwc : w₃ j = c := hwc_of j hj.1 hj.2
              have hcast := fiber_equiv_congr (u := w₃) (fun c' x => (G c').1 x)
                hwc.symm ⟨j, hwc⟩ ⟨j, rfl⟩ rfl
              rw [hcast, hj.1]
            · intro ⟨j, hj⟩ hja
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hja ⊢
              refine ⟨j, ?_, rfl⟩
              have hcast := fiber_equiv_congr (u := w₃) (fun c' x => (G c').1 x)
                hj ⟨j, rfl⟩ ⟨j, hj⟩ rfl
              rw [hcast, hja, hj]
              exact ⟨rfl, rfl⟩⟩⟩
      left_inv := fun ⟨⟨u, v⟩, huv, _⟩ => by
        apply Subtype.ext
        ext j
        · rfl
        · exact ((pauliMulLabel_eq_iff (u j) (v j) (w₃ j)).mp (huv j)).symm
      right_inv := fun G => by
        ext c ⟨j, hj⟩
        exact fiber_equiv_congr (u := w₃) (fun c' x => (G c').1 x) hj ⟨j, rfl⟩ ⟨j, hj⟩ rfl }
  have hS : (Finset.univ.filter fun p : (Fin n → PauliLabel) × (Fin n → PauliLabel) =>
      (∀ j, pauliMulLabel (p.1 j) (p.2 j) = w₃ j) ∧
      (∀ a b, (Finset.univ.filter fun j => p.1 j = a ∧ p.2 j = b).card = f.1 a b)).card =
      Fintype.card S := (Fintype.card_subtype _).symm
  rw [hS, Fintype.card_congr equivST, Fintype.card_pi]
  have hTcard : ∀ c : PauliLabel, Fintype.card (T c) =
      (t₃.1 c)! / (∏ a : PauliLabel, (f.1 a (pauliMulLabel a c))!) := fun c => by
    rw [Fintype.card_subtype]
    exact hmul_eq c
  simp_rw [hTcard, prod_pauliLabel, pauliMulLabel, multinom4]
  congr 1
  · congr 1
    congr 1
    congr 1
    ring
  · congr 1
    ring

/-- **Appendix B Lemma (`lemma:x_struct_consts`, `main.tex:361-441`)**: Product expansion of
symmetrized Pauli operators `A_i · A_j = ∑_k X^{i,j}_k A_k` with the exact structure constants
`pauliStructConst` of Eqs. (365)–(386). -/
theorem symPauliOp_mul {n : ℕ} (t₁ t₂ : PauliCount n) :
    symPauliOp t₁ * symPauliOp t₂ =
      ∑ t₃ : PauliCount n, pauliStructConst t₁ t₂ t₃ • symPauliOp t₃ := by
  rw [symPauliOp_eq_sum, symPauliOp_eq_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, pauliWord_mul]
  rw [← Finset.sum_product']
  let prodWord : (Fin n → PauliLabel) × (Fin n → PauliLabel) → (Fin n → PauliLabel) :=
    fun p j => pauliMulLabel (p.1 j) (p.2 j)
  have hgroup_word :
      (∑ p ∈ pauliWordsOfCount t₁ ×ˢ pauliWordsOfCount t₂,
          (∏ j : Fin n, pauliMulPhase (p.1 j) (p.2 j)) • pauliWord (prodWord p)) =
        ∑ w₃ : Fin n → PauliLabel,
          (∑ p ∈ (pauliWordsOfCount t₁ ×ˢ pauliWordsOfCount t₂).filter (fun p => prodWord p = w₃),
              ∏ j : Fin n, pauliMulPhase (p.1 j) (p.2 j)) • pauliWord w₃ := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin n → PauliLabel)))
      (g := prodWord) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun w₃ _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_filter] at hp
    rw [hp.2]
  rw [hgroup_word]
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (PauliCount n)))
    (g := wordCount) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun t₃ _ => ?_
  rw [symPauliOp_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w₃ hw₃ => ?_
  simp only [pauliWordsOfCount, Finset.mem_filter, Finset.mem_univ, true_and] at hw₃
  congr 1
  let pairTable : (Fin n → PauliLabel) × (Fin n → PauliLabel) → PauliLabel → PauliLabel → ℕ :=
    fun p a b => (Finset.univ.filter fun j : Fin n => p.1 j = a ∧ p.2 j = b).card
  have hmem_table : ∀ p ∈ (pauliWordsOfCount t₁ ×ˢ pauliWordsOfCount t₂).filter
      (fun p => prodWord p = w₃),
      (∀ b, ∑ a : PauliLabel, pairTable p a b = t₂.1 b) ∧
      (∀ a, ∑ b : PauliLabel, pairTable p a b = t₁.1 a) ∧
      (∀ c, (∑ a : PauliLabel, ∑ b : PauliLabel,
          if pauliMulLabel a b = c then pairTable p a b else 0) = t₃.1 c) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, pauliWordsOfCount, Finset.mem_univ,
      true_and] at hp
    obtain ⟨⟨hu, hv⟩, hprod⟩ := hp
    refine ⟨fun b => ?_, fun a => ?_, fun c => ?_⟩
    · have hvb := congrFun (congrArg Subtype.val hv) b
      rw [← hvb]
      change (∑ a : PauliLabel, (Finset.univ.filter fun j => p.1 j = a ∧ p.2 j = b).card) =
        (Finset.univ.filter fun j => p.2 j = b).card
      rw [← Finset.card_biUnion]
      · congr 1; ext j; simp
      · intro a₁ _ a₂ _ ha
        simp only [Function.onFun, Finset.disjoint_left]
        intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact ha (h1.1.symm.trans h2.1)
    · have hua := congrFun (congrArg Subtype.val hu) a
      rw [← hua]
      change (∑ b : PauliLabel, (Finset.univ.filter fun j => p.1 j = a ∧ p.2 j = b).card) =
        (Finset.univ.filter fun j => p.1 j = a).card
      rw [← Finset.card_biUnion]
      · congr 1; ext j; simp
      · intro b₁ _ b₂ _ hb
        simp only [Function.onFun, Finset.disjoint_left]
        intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hb (h1.2.symm.trans h2.2)
    · have hwc := congrFun (congrArg Subtype.val hw₃) c
      rw [← hwc]
      change (∑ a : PauliLabel, ∑ b : PauliLabel,
          if pauliMulLabel a b = c then (Finset.univ.filter fun j => p.1 j = a ∧ p.2 j = b).card
          else 0) = (Finset.univ.filter fun j => w₃ j = c).card
      have hcard_eq :
          (∑ a : PauliLabel, ∑ b : PauliLabel,
            if pauliMulLabel a b = c then (Finset.univ.filter fun j => p.1 j = a ∧ p.2 j = b).card
            else 0) =
          ∑ ab ∈ Finset.univ.filter (fun ab : PauliLabel × PauliLabel =>
              pauliMulLabel ab.1 ab.2 = c),
            (Finset.univ.filter fun j : Fin n => p.1 j = ab.1 ∧ p.2 j = ab.2).card := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
      rw [hcard_eq, ← Finset.card_biUnion]
      · congr 1
        ext j
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
        constructor
        · rintro ⟨a, b, hab, hj1, hj2⟩
          have hpw : pauliMulLabel (p.1 j) (p.2 j) = w₃ j := congrFun hprod j
          rw [← hpw, hj1, hj2, hab]
        · intro hj
          refine ⟨p.1 j, p.2 j, ?_, rfl, rfl⟩
          exact (congrFun hprod j).trans hj
      · intro ab₁ _ ab₂ _ hab
        simp only [Function.onFun, Finset.disjoint_left]
        intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        apply hab
        exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
  rw [pauliStructConst]
  let S := (pauliWordsOfCount t₁ ×ˢ pauliWordsOfCount t₂).filter (fun p => prodWord p = w₃)
  have hfib : (∑ p ∈ S, ∏ j : Fin n, pauliMulPhase (p.1 j) (p.2 j)) =
      ∑ f : StructCountTable t₁ t₂ t₃,
        ∑ p ∈ S.filter (fun p => pairTable p = f.1),
          ∏ j : Fin n, pauliMulPhase (p.1 j) (p.2 j) := by
    have hdisj : ∀ f₁ ∈ (Finset.univ : Finset (StructCountTable t₁ t₂ t₃)),
        ∀ f₂ ∈ (Finset.univ : Finset (StructCountTable t₁ t₂ t₃)), f₁ ≠ f₂ →
        Disjoint (S.filter fun p => pairTable p = f₁.1) (S.filter fun p => pairTable p = f₂.1) := by
      intro f₁ _ f₂ _ hf
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hf (Subtype.ext (h1.2.symm.trans h2.2))
    rw [← Finset.sum_biUnion hdisj]
    congr 1
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    constructor
    · intro hp
      exact ⟨⟨pairTable p, hmem_table p hp⟩, hp, rfl⟩
    · rintro ⟨_, hp, _⟩; exact hp
  rw [hfib]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hphase : ∀ p ∈ S.filter (fun p => pairTable p = f.1),
      (∏ j : Fin n, pauliMulPhase (p.1 j) (p.2 j)) =
        Complex.I ^ (f.1 .x .y + f.1 .y .z + f.1 .z .x) *
          (-Complex.I) ^ (f.1 .y .x + f.1 .x .z + f.1 .z .y) := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    rw [prod_pauliMulPhase_eq]
    have hpt : ∀ a b, (Finset.univ.filter fun j => p.1 j = a ∧ p.2 j = b).card = f.1 a b :=
      fun a b => congrFun (congrFun hp.2 a) b
    simp_rw [hpt]
  rw [Finset.sum_congr rfl hphase, Finset.sum_const, nsmul_eq_mul]
  have hfilter_eq : S.filter (fun p => pairTable p = f.1) =
      Finset.univ.filter fun p : (Fin n → PauliLabel) × (Fin n → PauliLabel) =>
        (∀ j, pauliMulLabel (p.1 j) (p.2 j) = w₃ j) ∧
        (∀ a b, (Finset.univ.filter fun j => p.1 j = a ∧ p.2 j = b).card = f.1 a b) := by
    ext p
    simp only [S, Finset.mem_filter, Finset.mem_product, pauliWordsOfCount, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨_, hprod⟩, htab⟩
      exact ⟨fun j => congrFun hprod j, fun a b => congrFun (congrFun htab a) b⟩
    · rintro ⟨hprod, htab⟩
      refine ⟨⟨⟨?_, ?_⟩, funext hprod⟩, funext fun a => funext fun b => htab a b⟩
      · apply Subtype.ext; ext a
        rw [← f.2.2.1 a]
        change (Finset.univ.filter fun j => p.1 j = a).card = ∑ b : PauliLabel, f.1 a b
        simp_rw [← htab a]
        rw [← Finset.card_biUnion]
        · congr 1; ext j; simp
        · intro b₁ _ b₂ _ hb
          simp only [Function.onFun, Finset.disjoint_left]; intro j h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hb (h1.2.symm.trans h2.2)
      · apply Subtype.ext; ext b
        rw [← f.2.1 b]
        change (Finset.univ.filter fun j => p.2 j = b).card = ∑ a : PauliLabel, f.1 a b
        simp_rw [← fun a => htab a b]
        rw [← Finset.card_biUnion]
        · congr 1; ext j; simp
        · intro a₁ _ a₂ _ ha
          simp only [Function.onFun, Finset.disjoint_left]; intro j h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact ha (h1.1.symm.trans h2.1)
  rw [hfilter_eq, card_pair_words_with_table t₁ t₂ t₃ w₃ hw₃ f]
  ring

private theorem finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (g : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx]

/-- The structure constants of `symPauliBasis n` coincide with `pauliStructConst`. -/
theorem structureConstants_symPauliBasis {n : ℕ} (t₁ t₂ t₃ : PauliCount n) :
    structureConstants (symPauliBasis n) t₁ t₂ t₃ = pauliStructConst t₁ t₂ t₃ := by
  have hmul : symPauliBasis n t₁ * symPauliBasis n t₂ =
      ∑ t : PauliCount n, pauliStructConst t₁ t₂ t • symPauliBasis n t := by
    apply Subtype.ext
    change (symPauliBasis n t₁ : Matrix _ _ ℂ) * (symPauliBasis n t₂ : Matrix _ _ ℂ) =
      (invariantSubalgebra (permRep n)).subtype
        (∑ t : PauliCount n, pauliStructConst t₁ t₂ t • symPauliBasis n t)
    rw [map_sum]
    simp only [map_smul, StarSubalgebra.coe_subtype, symPauliBasis_apply]
    exact symPauliOp_mul t₁ t₂
  rw [structureConstants_eq, hmul, map_sum, finsupp_finset_sum_apply]
  rw [Finset.sum_eq_single t₃]
  · simp
  · intro t _ ht
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    simp only [ht, ↓reduceIte, smul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Appendix B summation complexity (`main.tex:443`): The 16-variable constrained sum in
`pauliStructConst` has at most `(n + 1)^6` valid summands (6 independent variables
`f_{xz}, f_{yx}, f_{yz}, f_{zx}, f_{zy}, f_{zz}` determine all 16 entries). -/
theorem card_structCountTable_le {n : ℕ} (t₁ t₂ t₃ : PauliCount n) :
    Fintype.card (StructCountTable t₁ t₂ t₃) ≤ (n + 1) ^ 6 := by
  let proj : StructCountTable t₁ t₂ t₃ → Fin 6 → Fin (n + 1) := fun f k =>
    match k with
    | ⟨0, _⟩ => ⟨f.1 .x .z, Nat.lt_succ_of_le (structCountTable_le f .x .z)⟩
    | ⟨1, _⟩ => ⟨f.1 .y .x, Nat.lt_succ_of_le (structCountTable_le f .y .x)⟩
    | ⟨2, _⟩ => ⟨f.1 .y .z, Nat.lt_succ_of_le (structCountTable_le f .y .z)⟩
    | ⟨3, _⟩ => ⟨f.1 .z .x, Nat.lt_succ_of_le (structCountTable_le f .z .x)⟩
    | ⟨4, _⟩ => ⟨f.1 .z .y, Nat.lt_succ_of_le (structCountTable_le f .z .y)⟩
    | ⟨5, _⟩ => ⟨f.1 .z .z, Nat.lt_succ_of_le (structCountTable_le f .z .z)⟩
  have hinj : Function.Injective proj := by
    intro f g hfg
    have hxz : f.1 .x .z = g.1 .x .z := congrArg Fin.val (congrFun hfg 0)
    have hyx : f.1 .y .x = g.1 .y .x := congrArg Fin.val (congrFun hfg 1)
    have hyz : f.1 .y .z = g.1 .y .z := congrArg Fin.val (congrFun hfg 2)
    have hzx : f.1 .z .x = g.1 .z .x := congrArg Fin.val (congrFun hfg 3)
    have hzy : f.1 .z .y = g.1 .z .y := congrArg Fin.val (congrFun hfg 4)
    have hzz : f.1 .z .z = g.1 .z .z := congrArg Fin.val (congrFun hfg 5)
    have hf_col : ∀ b, f.1 .id b + f.1 .x b + f.1 .y b + f.1 .z b = t₂.1 b := fun b => by
      simpa [sum_pauliLabel] using f.2.1 b
    have hg_col : ∀ b, g.1 .id b + g.1 .x b + g.1 .y b + g.1 .z b = t₂.1 b := fun b => by
      simpa [sum_pauliLabel] using g.2.1 b
    have hf_row : ∀ a, f.1 a .id + f.1 a .x + f.1 a .y + f.1 a .z = t₁.1 a := fun a => by
      simpa [sum_pauliLabel] using f.2.2.1 a
    have hg_row : ∀ a, g.1 a .id + g.1 a .x + g.1 a .y + g.1 a .z = t₁.1 a := fun a => by
      simpa [sum_pauliLabel] using g.2.2.1 a
    have hfk1 : f.1 .id .id + f.1 .x .x + f.1 .y .y + f.1 .z .z = t₃.1 .id := by
      simpa [sum_pauliLabel, pauliMulLabel] using f.2.2.2 .id
    have hgk1 : g.1 .id .id + g.1 .x .x + g.1 .y .y + g.1 .z .z = t₃.1 .id := by
      simpa [sum_pauliLabel, pauliMulLabel] using g.2.2.2 .id
    have hfkx : f.1 .id .x + f.1 .x .id + f.1 .y .z + f.1 .z .y = t₃.1 .x := by
      simpa [sum_pauliLabel, pauliMulLabel] using f.2.2.2 .x
    have hgkx : g.1 .id .x + g.1 .x .id + g.1 .y .z + g.1 .z .y = t₃.1 .x := by
      simpa [sum_pauliLabel, pauliMulLabel] using g.2.2.2 .x
    have hfky : f.1 .id .y + f.1 .x .z + f.1 .y .id + f.1 .z .x = t₃.1 .y := by
      simpa [sum_pauliLabel, pauliMulLabel] using f.2.2.2 .y
    have hgky : g.1 .id .y + g.1 .x .z + g.1 .y .id + g.1 .z .x = t₃.1 .y := by
      simpa [sum_pauliLabel, pauliMulLabel] using g.2.2.2 .y
    have hfkz : f.1 .id .z + f.1 .x .y + f.1 .y .x + f.1 .z .id = t₃.1 .z := by
      simpa [sum_pauliLabel, pauliMulLabel] using f.2.2.2 .z
    have hgkz : g.1 .id .z + g.1 .x .y + g.1 .y .x + g.1 .z .id = t₃.1 .z := by
      simpa [sum_pauliLabel, pauliMulLabel] using g.2.2.2 .z
    have hc1 := hf_col .id; have hc1' := hg_col .id
    have hcx := hf_col .x; have hcx' := hg_col .x
    have hcy := hf_col .y; have hcy' := hg_col .y
    have hcz := hf_col .z; have hcz' := hg_col .z
    have hr1 := hf_row .id; have hr1' := hg_row .id
    have hrx := hf_row .x; have hrx' := hg_row .x
    have hry := hf_row .y; have hry' := hg_row .y
    have hrz := hf_row .z; have hrz' := hg_row .z
    -- Eliminate step by step using targeted `linarith only`
    have hz1 : f.1 .z .id = g.1 .z .id := by linarith only [hrz, hrz', hzx, hzy, hzz]
    have h1z : f.1 .id .z = g.1 .id .z := by linarith only [hcz, hcz', hxz, hyz, hzz]
    have hxy : f.1 .x .y = g.1 .x .y := by linarith only [hfkz, hgkz, h1z, hyx, hz1]
    have hy1_1y : f.1 .id .y + f.1 .y .id = g.1 .id .y + g.1 .y .id := by
      linarith only [hfky, hgky, hxz, hzx]
    have h1y_yy : f.1 .id .y + f.1 .y .y = g.1 .id .y + g.1 .y .y := by
      linarith only [hcy, hcy', hxy, hzy]
    have hy1_yy : f.1 .y .id + f.1 .y .y = g.1 .y .id + g.1 .y .y := by
      linarith only [hry, hry', hyx, hyz]
    have hyy : f.1 .y .y = g.1 .y .y := by linarith only [hy1_1y, h1y_yy, hy1_yy]
    have h1y : f.1 .id .y = g.1 .id .y := by linarith only [h1y_yy, hyy]
    have hy1 : f.1 .y .id = g.1 .y .id := by linarith only [hy1_yy, hyy]
    have h1x_x1 : f.1 .id .x + f.1 .x .id = g.1 .id .x + g.1 .x .id := by
      linarith only [hfkx, hgkx, hyz, hzy]
    have h1x_xx : f.1 .id .x + f.1 .x .x = g.1 .id .x + g.1 .x .x := by
      linarith only [hcx, hcx', hyx, hzx]
    have hx1_xx : f.1 .x .id + f.1 .x .x = g.1 .x .id + g.1 .x .x := by
      linarith only [hrx, hrx', hxy, hxz]
    have hxx : f.1 .x .x = g.1 .x .x := by linarith only [h1x_x1, h1x_xx, hx1_xx]
    have h1x : f.1 .id .x = g.1 .id .x := by linarith only [h1x_xx, hxx]
    have hx1 : f.1 .x .id = g.1 .x .id := by linarith only [hx1_xx, hxx]
    have h11 : f.1 .id .id = g.1 .id .id := by linarith only [hfk1, hgk1, hxx, hyy, hzz]
    apply Subtype.ext
    ext a b
    cases a <;> cases b <;> assumption
  calc
    Fintype.card (StructCountTable t₁ t₂ t₃)
        ≤ Fintype.card (Fin 6 → Fin (n + 1)) := Fintype.card_le_of_injective proj hinj
    _ = (n + 1) ^ 6 := by simp

end AppendixBStructureConstants

end Papers.arxiv_2211_16998
