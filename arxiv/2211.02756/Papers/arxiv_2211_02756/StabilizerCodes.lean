module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ChunJun Cao, Brad Lackey, "Quantum Weight
   Enumerators and Tensor Networks", arXiv:2211.02756, https://arxiv.org/abs/2211.02756, DOI:
   https://doi.org/10.1109/tit.2023.3340503. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumCode.PauliStabilizer
public import Papers.arxiv_2211_02756.Defs
public import Papers.arxiv_2211_02756.ScalarEnumerators
public import Papers.arxiv_2211_02756.MacWilliams

import Mathlib.Tactic.Ring

/-!
# Binary Stabilizer Codes, Enumerator Traces, and Generator Bases

Formalizes the bridge from `qubitPauliMat` to
`PaperLib.InformationTheory.QuantumCode.PauliStabilizer`,
Example 3.1 of Section 3 (`\label{section:scalar}`, lines 228–248) of ChunJun Cao and Brad Lackey,
*Quantum weight enumerators and tensor networks* (`arXiv:2211.02756`,
`enumerators_journal.tex`) under standard Lean axioms, and a fast
symplectic generator-basis API for concrete stabilizer codes.

## Main declarations

* **Bridge**: `Papers.«arxiv-2211.02756».sitePiEquiv`, `Papers.«arxiv-2211.02756».pauliIdxEquiv`,
  `Papers.«arxiv-2211.02756».stabilizerProjFin2`, `Papers.«arxiv-2211.02756».pauliHermOpUnitary`,
  `Papers.«arxiv-2211.02756».pauliHermOpPauli`, `Papers.«arxiv-2211.02756».isSignedPauliMem`,
  `Papers.«arxiv-2211.02756».signedPauliFinset`, `Papers.«arxiv-2211.02756».hasSympReprIn`,
  `Papers.«arxiv-2211.02756».normalizerSympMem`, `Papers.«arxiv-2211.02756».normalizerSympFinset`,
  `negOneUnitary_mem_pauliGroup`, `finrank_stabilizerCodespace_pos`,
  `Papers.«arxiv-2211.02756».trace_pauliHermOp_mul_stabilizerProjector_mul_self`,
  `Papers.«arxiv-2211.02756».trace_pauliHermOp_mul_stabilizerProjector_mul`.
* **Example 3.1**: `Papers.«arxiv-2211.02756».scalarWeightA_stabilizerProjFin2`,
  `Papers.«arxiv-2211.02756».scalarWeightB_stabilizerProjFin2`,
  `Papers.«arxiv-2211.02756».scalarEnumA_stabilizerProjFin2`,
  `Papers.«arxiv-2211.02756».scalarEnumB_stabilizerProjFin2`,
  `Papers.«arxiv-2211.02756».homScalarEnumA_stabilizerProjFin2`,
  `Papers.«arxiv-2211.02756».homScalarEnumB_stabilizerProjFin2`,
  `Papers.«arxiv-2211.02756».card_signedPauliFinset`,
  `Papers.«arxiv-2211.02756».card_normalizerSympFinset`,
  `Papers.«arxiv-2211.02756».stabilizerMinDist_eq_sInf_weight_ne`.
* **Generator bases**: `Papers.«arxiv-2211.02756».genProd`,
  `Papers.«arxiv-2211.02756».isStabilizerSubgroup_closure_of_linIndep`,
  `Papers.«arxiv-2211.02756».natCard_closure_of_linIndep`,
  `Papers.«arxiv-2211.02756».finrank_stabilizerCodespace_closure_of_linIndep`,
  `Papers.«arxiv-2211.02756».isSignedPauliMem_closure_iff`,
  `Papers.«arxiv-2211.02756».normalizerSympMem_closure_iff`,
  `Papers.«arxiv-2211.02756».normalizerSympMem_closure_eq_span`,
  `Papers.«arxiv-2211.02756».card_filter_signedPauliFinset_closure`,
  `Papers.«arxiv-2211.02756».card_filter_normalizerSympFinset_closure`.

## Source correspondence

* `enumerators_journal.tex`, Section 3 (`\label{section:scalar}`),
  lines 228–248.

## Formalization notes

* Line 247 states that the code distance is the smallest `d` with `A_d ≠ B_d`, omitting the
  normalizations `4⁻ᵏ` and `2⁻ᵏ` from lines 236 and 246 (`stabilizerMinDist_eq_sInf_weight_ne`).
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_02756

open QuantumInformation QuantumCode

/-! ### Private algebraic and matrix helpers -/

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl

private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

private lemma zmod2_11 : (1 : ZMod 2) + 1 = 0 := by decide

private lemma complex_I_pow_mod4 (k : ℕ) : Complex.I ^ (k % 4) = Complex.I ^ k := by
  have h4 : (Complex.I : ℂ) ^ 4 = 1 := by simp [show (4 : ℕ) = 2 * 2 from rfl]
  conv_rhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, h4, one_pow, mul_one]

private lemma complex_I_pow_val_add (r₁ r₂ : ZMod 4) : Complex.I ^ r₁.val * Complex.I ^ r₂.val =
    Complex.I ^ (r₁ + r₂).val := by rw [← pow_add, ZMod.val_add, complex_I_pow_mod4]

private lemma complex_I_pow_nat_eq_zmod4 (k : ℕ) :
    Complex.I ^ k = Complex.I ^ (k : ZMod 4).val := by rw [ZMod.val_natCast, complex_I_pow_mod4]

private lemma complex_I_pow_zmod4_2 : Complex.I ^ (2 : ZMod 4).val = -1 := Complex.I_sq

private lemma unitary_pow_val_add {α : Type*} [Monoid α] {g : α} (hg : g ^ 2 = 1)
    (x y : ZMod 2) : g ^ (x + y).val = g ^ x.val * g ^ y.val := by
  have hg' : g * g = 1 := by simpa [sq] using hg
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
    simp [zmod2_val_one, zmod2_11, hg']

private lemma trace_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (M : Matrix β β ℂ) : (M.submatrix e e).trace = M.trace := Equiv.sum_comp e fun x ↦ M x x

private lemma unitary_mul_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) : U.1 * U.1ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2

/-! ### 1. Canonical bridge between `qubitPauliMat` and `PauliStabilizer` -/

section Bridge

/-- Additivity in the left argument of `symplecticPairing`. -/
theorem symplecticPairing_add_left {ι : Type*} [Fintype ι] (a₁ a₂ b₁ b₂ a' b' : ι → ZMod 2) :
    symplecticPairing (a₁ + a₂) (b₁ + b₂) a' b' =
      symplecticPairing a₁ b₁ a' b' + symplecticPairing a₂ b₂ a' b' := by
  simp only [symplecticPairing_def, dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

/-- Scalar homogeneity in the left argument of `symplecticPairing`. -/
theorem symplecticPairing_smul_left {ι : Type*} [Fintype ι] (c : ZMod 2)
    (a b a' b' : ι → ZMod 2) : symplecticPairing (c • a) (c • b) a' b' =
      c * symplecticPairing a b a' b' := by
  rcases zmod2_cases c with rfl | rfl <;> simp [symplecticPairing_zero_left]

/-- `Finset.sum` linearity in the left argument of `symplecticPairing`. -/
theorem symplecticPairing_finset_sum_left {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (f : κ → (ι → ZMod 2) × (ι → ZMod 2)) (c : κ → ZMod 2) (a' b' : ι → ZMod 2) :
    symplecticPairing (∑ j ∈ s, c j • (f j).1) (∑ j ∈ s, c j • (f j).2) a' b' =
      ∑ j ∈ s, c j * symplecticPairing (f j).1 (f j).2 a' b' := by
  classical induction s using Finset.induction_on with
  | empty => simp [symplecticPairing_zero_left]
  | @insert _ _ hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Finset.sum_insert hk,
      symplecticPairing_add_left, symplecticPairing_smul_left, ih]

/-- Finite set conversion of an `IsStabilizerSubgroup` carrier. -/
theorem stabilizer_set_finite {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) :
    (S : Set (Matrix.unitaryGroup (σ → ZMod 2) ℂ)).Finite :=
  have := hS.finite; Set.toFinite _

/-- Cardinality of `(stabilizer_set_finite hS).toFinset` equals `Nat.card S`. -/
theorem card_stabilizer_toFinset {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) :
    (stabilizer_set_finite hS).toFinset.card = Nat.card S := by
  have hf := stabilizer_set_finite hS
  rw [← Fintype.card_coe hf.toFinset, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ⟨fun x ↦ ⟨x.1, hf.mem_toFinset.mp x.2⟩,
    fun x ↦ ⟨x.1, hf.mem_toFinset.mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `negOneUnitary σ` lies in `Matrix.pauliGroup σ`. -/
theorem negOneUnitary_mem_pauliGroup (σ : Type*) [Fintype σ] [DecidableEq σ] :
    negOneUnitary σ ∈ Matrix.pauliGroup σ := Matrix.mem_pauliGroup_iff.mpr ⟨2, 0, 0, by
  rw [coe_negOneUnitary, Matrix.pauliOp_zero_zero, complex_I_pow_zmod4_2, neg_smul, one_smul]⟩

/-- Symplectic coordinates of `negOneUnitary σ` vanish. -/
@[simp] theorem pauliSymplecticRepr_negOneUnitary (σ : Type*) [Fintype σ] [DecidableEq σ] :
    Matrix.pauliSymplecticRepr ⟨negOneUnitary σ, negOneUnitary_mem_pauliGroup σ⟩ = (0, 0) :=
  (Matrix.pauliSymplecticRepr_eq_iff _ 0 0).mpr ⟨2, by
    rw [coe_negOneUnitary, Matrix.pauliOp_zero_zero, complex_I_pow_zmod4_2, neg_smul, one_smul]⟩

/-- Sitewise equivalence `(σ → Fin 2) ≃ (σ → ZMod 2)`. -/
def sitePiEquiv (σ : Type*) : (σ → Fin 2) ≃ (σ → ZMod 2) :=
  Equiv.piCongrRight fun _ ↦ finTwoEquivZModTwo

theorem sitePiEquiv_def (σ : Type*) : sitePiEquiv σ = Equiv.piCongrRight fun _ ↦
    finTwoEquivZModTwo := by rfl

@[simp, grind =] theorem sitePiEquiv_apply {σ : Type*} (x : σ → Fin 2) (s : σ) : sitePiEquiv σ x s
    = finTwoEquivZModTwo (x s) := by rfl

@[simp, grind =] theorem sitePiEquiv_symm_apply {σ : Type*} (x : σ → ZMod 2) (s : σ) :
    (sitePiEquiv σ).symm x s = finTwoEquivZModTwo.symm (x s) := by rfl

/-- Symplectic reindexing equivalence `(σ → Fin 2 × Fin 2) ≃ (σ → ZMod 2) × (σ → ZMod 2)`. -/
def pauliIdxEquiv (σ : Type*) : (σ → Fin 2 × Fin 2) ≃ ((σ → ZMod 2) × (σ → ZMod 2)) where
  toFun v := (fun s ↦ finTwoEquivZModTwo (v s).1, fun s ↦ finTwoEquivZModTwo (v s).2)
  invFun ab s := (finTwoEquivZModTwo.symm (ab.1 s), finTwoEquivZModTwo.symm (ab.2 s))
  left_inv _ := funext fun _ ↦ Prod.ext (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)
  right_inv _ := Prod.ext (funext fun _ ↦ Equiv.apply_symm_apply _ _)
    (funext fun _ ↦ Equiv.apply_symm_apply _ _)

theorem pauliIdxEquiv_def (σ : Type*) (v : σ → Fin 2 × Fin 2) : pauliIdxEquiv σ v = (fun s ↦
    finTwoEquivZModTwo (v s).1, fun s ↦ finTwoEquivZModTwo (v s).2) := by rfl

@[simp, grind =] theorem pauliIdxEquiv_apply {σ : Type*} (v : σ → Fin 2 × Fin 2) : pauliIdxEquiv σ
    v = (fun s ↦ finTwoEquivZModTwo (v s).1, fun s ↦ finTwoEquivZModTwo (v s).2) := by rfl

@[simp, grind =] theorem pauliIdxEquiv_symm_apply {σ : Type*} (ab : (σ → ZMod 2) × (σ → ZMod 2))
    (s : σ) : (pauliIdxEquiv σ).symm ab s = (finTwoEquivZModTwo.symm (ab.1 s),
    finTwoEquivZModTwo.symm (ab.2 s)) := by rfl

/-- Stabilizer projector `stabilizerProjector S` reindexed onto `Matrix (σ → Fin 2) _ ℂ`. -/
def stabilizerProjFin2 {σ : Type*} [Fintype σ] [DecidableEq σ] (S : Subgroup (Matrix.unitaryGroup
    (σ → ZMod 2) ℂ)) : Matrix (σ → Fin 2) (σ → Fin 2) ℂ :=
  (stabilizerProjector S).submatrix (sitePiEquiv σ) (sitePiEquiv σ)

theorem stabilizerProjFin2_def {σ : Type*} [Fintype σ] [DecidableEq σ] (S : Subgroup
    (Matrix.unitaryGroup (σ → ZMod 2) ℂ)) : stabilizerProjFin2 S = (stabilizerProjector
    S).submatrix (sitePiEquiv σ) (sitePiEquiv σ) := by rfl

@[simp, grind =] theorem stabilizerProjFin2_apply {σ : Type*} [Fintype σ] [DecidableEq σ] (S :
    Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)) (x y : σ → Fin 2) : stabilizerProjFin2 S x y =
    stabilizerProjector S (sitePiEquiv σ x) (sitePiEquiv σ y) := by rfl

theorem isHermitian_stabilizerProjector {σ : Type*} [Fintype σ] [DecidableEq σ] {S : Subgroup
    (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) : (stabilizerProjector
    S).IsHermitian := by
  have hf := stabilizer_set_finite hS; rw [Matrix.IsHermitian, stabilizerProjector_eq_sum hf,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]; simp only [star_inv₀, star_natCast]
  exact congrArg _ (Finset.sum_congr rfl fun U hU ↦ (hS.isHermitian (hf.mem_toFinset.mp hU)).eq)

theorem isHermitian_stabilizerProjFin2 {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) :
    (stabilizerProjFin2 S).IsHermitian := by
  rw [Matrix.IsHermitian, stabilizerProjFin2_def, Matrix.conjTranspose_submatrix,
    (isHermitian_stabilizerProjector hS).eq]

theorem finrank_stabilizerCodespace_pos {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) :
    0 < Module.finrank ℂ (stabilizerCodespace S) := Nat.pos_of_mul_pos_left
  ((natCard_mul_finrank_stabilizerCodespace hS).symm ▸ pow_pos (by decide) (Fintype.card σ))

theorem trace_stabilizerProjector_eq_finrank {σ : Type*} [Fintype σ] [DecidableEq σ] {S : Subgroup
    (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) : (stabilizerProjector
    S).trace = (Module.finrank ℂ (stabilizerCodespace S) : ℂ) := by
  have := hS.finite; rw [trace_stabilizerProjector hS]
  apply div_eq_of_eq_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne'); rw [mul_comm]
  exact_mod_cast (natCard_mul_finrank_stabilizerCodespace hS).symm

/-- Single-qubit Pauli bridge: `pauliHermSingle` reindexed via `finTwoEquivZModTwo`. -/
theorem qubitPauliMat_eq_submatrix_pauliHermSingle (p : Fin 2 × Fin 2) : (Matrix.pauliHermSingle
    (finTwoEquivZModTwo p.1) (finTwoEquivZModTwo p.2)).submatrix finTwoEquivZModTwo
    finTwoEquivZModTwo = qubitPauliMat p := by
  rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> ext i j <;>
    fin_cases i <;> fin_cases j <;> simp [zmod2_val_one, zmod2_11]

/-- Multi-qubit Pauli bridge: `Matrix.pauliHermOp` reindexed via `sitePiEquiv σ`. -/
theorem multiOp_qubitPauliMat_eq_submatrix_pauliHermOp {σ : Type*} [Fintype σ] (v : σ → Fin 2 ×
    Fin 2) : (Matrix.pauliHermOp (pauliIdxEquiv σ v).1 (pauliIdxEquiv σ v).2).submatrix
    (sitePiEquiv σ) (sitePiEquiv σ) = multiOp qubitPauliMat v := by
  ext x y; simp only [Matrix.submatrix_apply, Matrix.pauliHermOp_def, Matrix.piKronecker_apply,
    multiOp_apply, pauliIdxEquiv_apply, sitePiEquiv_apply]
  exact Finset.prod_congr rfl fun s _ ↦ by
    simpa [Matrix.submatrix_apply] using
      congr_fun₂ (qubitPauliMat_eq_submatrix_pauliHermSingle (v s)) (x s) (y s)

theorem opWeight_pauliIdxEquiv {σ : Type*} [Fintype σ] (v : σ → Fin 2 × Fin 2) : opWeight ((0 :
    Fin 2), (0 : Fin 2)) v = pauliSymplecticWeight (pauliIdxEquiv σ v).1 (pauliIdxEquiv σ v).2 :=
    by
  rw [opWeight_def, opSupport_def, pauliSymplecticWeight_def]
  refine congrArg Finset.card (Finset.filter_congr fun s _ ↦ ?_)
  simp only [pauliIdxEquiv_apply, finTwoEquivZModTwo_apply]
  rcases v s with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

/-- Single-qubit Hermitian Pauli matrix is Hermitian. -/
theorem isHermitian_pauliHermSingle (u v : ZMod 2) :
    (Matrix.pauliHermSingle u v).IsHermitian := by
  have h := qubitPauliMat_isHermitian (finTwoEquivZModTwo.symm u, finTwoEquivZModTwo.symm v)
  rw [← qubitPauliMat_eq_submatrix_pauliHermSingle] at h; simp only [Equiv.apply_symm_apply] at h
  ext i j; simpa using congr_fun₂ h (finTwoEquivZModTwo.symm i) (finTwoEquivZModTwo.symm j)

theorem isHermitian_pauliHermOp {σ : Type*} [Fintype σ] (a b : σ → ZMod 2) : (Matrix.pauliHermOp a
    b).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.pauliHermOp_def, Matrix.piKronecker_conjTranspose]
  simp_rw [(isHermitian_pauliHermSingle _ _).eq]

/-- Multi-qubit Hermitian Pauli operator `Matrix.pauliHermOp a b` as a unitary matrix. -/
def pauliHermOpUnitary {σ : Type*} [Fintype σ] [DecidableEq σ] (a b : σ → ZMod 2) :
    Matrix.unitaryGroup (σ → ZMod 2) ℂ :=
  ⟨Matrix.pauliHermOp a b, Matrix.mem_unitaryGroup_iff.mpr <| by rw [Matrix.star_eq_conjTranspose,
    (isHermitian_pauliHermOp a b).eq, Matrix.pauliHermOp_mul_self]⟩

theorem pauliHermOpUnitary_def {σ : Type*} [Fintype σ] [DecidableEq σ] (a b : σ → ZMod 2) :
    (pauliHermOpUnitary a b : Matrix (σ → ZMod 2) (σ → ZMod 2) ℂ) = Matrix.pauliHermOp a b := by
    rfl

@[simp, grind =] theorem coe_pauliHermOpUnitary {σ : Type*} [Fintype σ] [DecidableEq σ] (a b : σ →
    ZMod 2) : (pauliHermOpUnitary a b : Matrix (σ → ZMod 2) (σ → ZMod 2) ℂ) = Matrix.pauliHermOp a
    b := by rfl

theorem pauliHermOpUnitary_mem_pauliGroup {σ : Type*} [Fintype σ] [DecidableEq σ] (a b : σ → ZMod
    2) : pauliHermOpUnitary a b ∈ Matrix.pauliGroup σ :=
  Matrix.mem_pauliGroup_iff.mpr ⟨((∑ i : σ, (a i * b i).val : ℕ) : ZMod 4), a, b, by
    rw [coe_pauliHermOpUnitary, Matrix.pauliHermOp_eq_smul_pauliOp, complex_I_pow_nat_eq_zmod4]⟩

/-- Multi-qubit Hermitian Pauli operator `Matrix.pauliHermOp a b` in `Matrix.pauliGroup σ`. -/
def pauliHermOpPauli {σ : Type*} [Fintype σ] [DecidableEq σ] (a b : σ → ZMod 2) :
    Matrix.pauliGroup σ := ⟨pauliHermOpUnitary a b, pauliHermOpUnitary_mem_pauliGroup a b⟩

theorem pauliHermOpPauli_def {σ : Type*} [Fintype σ] [DecidableEq σ] (a b : σ → ZMod 2) :
    pauliHermOpPauli a b = ⟨pauliHermOpUnitary a b, pauliHermOpUnitary_mem_pauliGroup a b⟩ := by
    rfl

@[simp, grind =] theorem coe_pauliHermOpPauli {σ : Type*} [Fintype σ] [DecidableEq σ] (a b : σ →
    ZMod 2) : (pauliHermOpPauli a b : Matrix.unitaryGroup (σ → ZMod 2) ℂ).1 = Matrix.pauliHermOp a
    b := by rfl

@[simp] theorem pauliSymplecticRepr_pauliHermOpPauli {σ : Type*} [Fintype σ] [DecidableEq σ] (a b
    : σ → ZMod 2) : Matrix.pauliSymplecticRepr (pauliHermOpPauli a b) = (a, b) :=
  (Matrix.pauliSymplecticRepr_eq_iff _ a b).mpr ⟨((∑ i : σ, (a i * b i).val : ℕ) : ZMod 4), by
    rw [coe_pauliHermOpPauli, Matrix.pauliHermOp_eq_smul_pauliOp, complex_I_pow_nat_eq_zmod4]⟩

theorem pauliHermOpPauli_sq {σ : Type*} [Fintype σ] [DecidableEq σ] (a b : σ → ZMod 2) :
    (pauliHermOpPauli a b).1.1 ^ 2 = 1 := by
  rw [sq, coe_pauliHermOpPauli, Matrix.pauliHermOp_mul_self]

/-- Predicate asserting `(a, b)` appears in `S` as `± Matrix.pauliHermOp a b`. -/
def isSignedPauliMem {σ : Type*} [Fintype σ] [DecidableEq σ] (S : Subgroup (Matrix.unitaryGroup (σ
    → ZMod 2) ℂ)) (a b : σ → ZMod 2) : Prop :=
  ∃ (s : Bool) (U : Matrix.unitaryGroup (σ → ZMod 2) ℂ),
    U ∈ S ∧ U.1 = (if s then (1 : ℂ) else -1) • Matrix.pauliHermOp a b

theorem isSignedPauliMem_def {σ : Type*} [Fintype σ] [DecidableEq σ] (S : Subgroup
    (Matrix.unitaryGroup (σ → ZMod 2) ℂ)) (a b : σ → ZMod 2) : isSignedPauliMem S a b ↔ ∃ (s :
    Bool) (U : Matrix.unitaryGroup (σ → ZMod 2) ℂ), U ∈ S ∧ U.1 = (if s then (1 : ℂ) else -1) •
    Matrix.pauliHermOp a b := by rfl

/-- Finset of symplectic pairs `(a, b)` appearing in `S` up to `±1`. -/
def signedPauliFinset {σ : Type*} [Fintype σ] [DecidableEq σ] (S : Subgroup (Matrix.unitaryGroup
    (σ → ZMod 2) ℂ)) : Finset ((σ → ZMod 2) × (σ → ZMod 2)) := by
  classical exact Finset.univ.filter fun ab ↦ isSignedPauliMem S ab.1 ab.2

theorem signedPauliFinset_def {σ : Type*} [Fintype σ] [DecidableEq σ]
    (S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)) : signedPauliFinset S = by
      classical exact Finset.univ.filter fun ab ↦ isSignedPauliMem S ab.1 ab.2 := by rfl

@[simp, grind =] theorem mem_signedPauliFinset {σ : Type*} [Fintype σ] [DecidableEq σ] {S :
    Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} {ab : (σ → ZMod 2) × (σ → ZMod 2)} : ab ∈
    signedPauliFinset S ↔ isSignedPauliMem S ab.1 ab.2 := by
  classical simp [signedPauliFinset_def]

/-- Predicate asserting `(a, b)` is the symplectic representation of some `U ∈ S`. -/
def hasSympReprIn {σ : Type*} [Fintype σ] [DecidableEq σ]
    (S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)) (hS : IsStabilizerSubgroup S)
    (a b : σ → ZMod 2) : Prop := ∃ (U : Matrix.unitaryGroup (σ → ZMod 2) ℂ) (hU : U ∈ S),
  Matrix.pauliSymplecticRepr ⟨U, hS.1 hU⟩ = (a, b)

theorem hasSympReprIn_def {σ : Type*} [Fintype σ] [DecidableEq σ] (S : Subgroup
    (Matrix.unitaryGroup (σ → ZMod 2) ℂ)) (hS : IsStabilizerSubgroup S) (a b : σ → ZMod 2) :
    hasSympReprIn S hS a b ↔ ∃ (U : Matrix.unitaryGroup (σ → ZMod 2) ℂ) (hU : U ∈ S),
    Matrix.pauliSymplecticRepr ⟨U, hS.1 hU⟩ = (a, b) := by rfl

private lemma pm_smul_pauliHermOp_eq_phase {σ : Type*} [Fintype σ] (s : Bool) (a b : σ → ZMod 2) :
    (if s then (1 : ℂ) else -1) • Matrix.pauliHermOp a b = (Complex.I ^ (((if s then (0 : ZMod 4)
      else 2) + ((∑ i : σ, (a i * b i).val : ℕ) : ZMod 4)).val)) • Matrix.pauliOp a b := by
  rw [Matrix.pauliHermOp_eq_smul_pauliOp, smul_smul, complex_I_pow_nat_eq_zmod4,
    ← complex_I_pow_val_add]; cases s <;> simp [complex_I_pow_zmod4_2]

theorem isSignedPauliMem_iff_hasSympReprIn {σ : Type*} [Fintype σ] [DecidableEq σ] {S : Subgroup
    (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) (a b : σ → ZMod 2) :
    isSignedPauliMem S a b ↔ hasSympReprIn S hS a b := by
  refine ⟨fun ⟨s, U, hU, hmat⟩ ↦ ⟨U, hU, (Matrix.pauliSymplecticRepr_eq_iff ⟨U, hS.1 hU⟩ a b).mpr
      ⟨_, hmat.trans (pm_smul_pauliHermOp_eq_phase s a b)⟩⟩, fun ⟨U, hU, hrepr⟩ ↦ ?_⟩
  obtain ⟨s, _, _, hmat⟩ := hS.eq_pm_pauliHermOp hU
  obtain ⟨_, hr⟩ := (Matrix.pauliSymplecticRepr_eq_iff ⟨U, hS.1 hU⟩ a b).mp hrepr
  obtain ⟨_, rfl, rfl⟩ := Matrix.pauliGroup_repr_unique
    ((hmat.trans (pm_smul_pauliHermOp_eq_phase s _ _)).symm.trans hr); exact ⟨s, U, hU, hmat⟩

theorem isSignedPauliMem_iff_mem_center_sup {σ : Type*} [Fintype σ] [DecidableEq σ] {S : Subgroup
    (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) (a b : σ → ZMod 2) :
    isSignedPauliMem S a b ↔ pauliHermOpPauli a b ∈ Subgroup.center (Matrix.pauliGroup σ) ⊔
    S.subgroupOf (Matrix.pauliGroup σ) := by
  rw [mem_center_sup_subgroupOf_iff]
  refine ⟨fun ⟨s, V, hV, hmat⟩ ↦ ⟨if s then 0 else 2, V, hV, ?_⟩, fun ⟨r, V, hV, hmat⟩ ↦ ?_⟩
  · rw [coe_pauliHermOpPauli, show Matrix.pauliHermOp a b = (if s then (1 : ℂ) else -1) • V.1 from
      by rw [hmat, smul_smul]; cases s <;> simp]; cases s <;> simp [complex_I_pow_zmod4_2]
  · refine (isSignedPauliMem_iff_hasSympReprIn hS a b).mpr ⟨V, hV,
      (Matrix.pauliSymplecticRepr_eq_iff _ _ _).mpr ⟨-r +
        ((∑ i : σ, (a i * b i).val : ℕ) : ZMod 4), ?_⟩⟩
    have hk := pm_smul_pauliHermOp_eq_phase true a b; simp only [↓reduceIte, one_smul] at hk
    rw [zero_add] at hk; rw [← complex_I_pow_val_add, ← smul_smul, ← hk, ← coe_pauliHermOpPauli,
      hmat, smul_smul, complex_I_pow_val_add, neg_add_cancel, ZMod.val_zero, pow_zero, one_smul]

/-- Symplectic normalizer membership: `Matrix.pauliHermOp a b` commutes with every `U ∈ S`. -/
def normalizerSympMem {σ : Type*} [Fintype σ] [DecidableEq σ] (S : Subgroup (Matrix.unitaryGroup
    (σ → ZMod 2) ℂ)) (a b : σ → ZMod 2) : Prop :=
  ∀ U ∈ S, Matrix.pauliHermOp a b * U.1 = U.1 * Matrix.pauliHermOp a b

theorem normalizerSympMem_def {σ : Type*} [Fintype σ] [DecidableEq σ] (S : Subgroup
    (Matrix.unitaryGroup (σ → ZMod 2) ℂ)) (a b : σ → ZMod 2) : normalizerSympMem S a b ↔ ∀ U ∈ S,
    Matrix.pauliHermOp a b * U.1 = U.1 * Matrix.pauliHermOp a b := by rfl

/-- Finset of symplectic normalizer pairs `(a, b)` of `S`. -/
def normalizerSympFinset {σ : Type*} [Fintype σ] [DecidableEq σ] (S : Subgroup
    (Matrix.unitaryGroup (σ → ZMod 2) ℂ)) : Finset ((σ → ZMod 2) × (σ → ZMod 2)) := by
  classical exact Finset.univ.filter fun ab ↦ normalizerSympMem S ab.1 ab.2

theorem normalizerSympFinset_def {σ : Type*} [Fintype σ] [DecidableEq σ]
    (S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)) : normalizerSympFinset S = by
      classical exact Finset.univ.filter fun ab ↦ normalizerSympMem S ab.1 ab.2 := by rfl

@[simp, grind =] theorem mem_normalizerSympFinset {σ : Type*} [Fintype σ] [DecidableEq σ] {S :
    Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} {ab : (σ → ZMod 2) × (σ → ZMod 2)} : ab ∈
    normalizerSympFinset S ↔ normalizerSympMem S ab.1 ab.2 := by
  classical simp [normalizerSympFinset_def]

theorem normalizerSympMem_iff_symplecticPairing {σ : Type*} [Fintype σ] [DecidableEq σ] {S :
    Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) (a b : σ → ZMod
    2) : normalizerSympMem S a b ↔ ∀ (U : Matrix.unitaryGroup (σ → ZMod 2) ℂ) (hU : U ∈ S),
    symplecticPairing a b (Matrix.pauliSymplecticRepr ⟨U, hS.1 hU⟩).1 (Matrix.pauliSymplecticRepr
    ⟨U, hS.1 hU⟩).2 = 0 := by
  rw [normalizerSympMem_def]; refine ⟨fun h U hU ↦ ?_, fun h U hU ↦ ?_⟩
  · simpa [pauliSymplecticRepr_pauliHermOpPauli] using (Matrix.mem_pauliGroup_comm_iff
      (pauliHermOpPauli a b) ⟨U, hS.1 hU⟩).mp (Subtype.ext (Subtype.ext (h U hU)))
  · exact congrArg (fun g : Matrix.pauliGroup σ ↦ g.1.1) ((Matrix.mem_pauliGroup_comm_iff
      (pauliHermOpPauli a b) ⟨U, hS.1 hU⟩).mpr (by simpa using h U hU)).eq

theorem normalizerSympMem_iff_mem_normalizer {σ : Type*} [Fintype σ] [DecidableEq σ] {S : Subgroup
    (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) (a b : σ → ZMod 2) :
    normalizerSympMem S a b ↔ pauliHermOpPauli a b ∈ Subgroup.normalizer (S.subgroupOf
    (Matrix.pauliGroup σ) : Set (Matrix.pauliGroup σ)) := by
  rw [normalizerSympMem_def, hS.mem_normalizer_iff_commute]; exact forall₂_congr fun _ _ ↦ by
    rw [Subtype.ext_iff, Submonoid.coe_mul, Submonoid.coe_mul, coe_pauliHermOpPauli]

theorem isSignedPauliMem.normalizerSympMem {σ : Type*} [Fintype σ] [DecidableEq σ] {S : Subgroup
    (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) {a b : σ → ZMod 2} (hmem :
    isSignedPauliMem S a b) : normalizerSympMem S a b := by
  rcases hmem with ⟨s, U, hU, hmat⟩; intro V hV
  have hc : U.1 * V.1 = V.1 * U.1 := by
    simpa [Submonoid.coe_mul] using congrArg Subtype.val (hS.2.1 U hU V hV)
  rw [show Matrix.pauliHermOp a b = (if s then (1 : ℂ) else -1) • U.1 from by
    rw [hmat, smul_smul]; cases s <;> simp, Matrix.smul_mul, Matrix.mul_smul, hc]

/-- Trace orthogonality for `Matrix.pauliHermOp`: `Tr(P(a, b) P(a', b')) = 2^|σ|` iff equal. -/
theorem trace_pauliHermOp_mul_pauliHermOp {σ : Type*} [Fintype σ] [DecidableEq σ] (a b a' b' : σ →
    ZMod 2) : (Matrix.pauliHermOp a b * Matrix.pauliHermOp a' b').trace = if a = a' ∧ b = b' then
    ((2 ^ Fintype.card σ : ℕ) : ℂ) else 0 := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; rw [Matrix.pauliHermOp_mul_self, Matrix.trace_one]; simp
  · rw [← (isHermitian_pauliHermOp a b).eq, Matrix.pauliHermOp_eq_smul_pauliOp a b,
      Matrix.pauliHermOp_eq_smul_pauliOp a' b', Matrix.conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_conjTranspose_pauliOp_mul, ite_eq_right_iff.mpr fun heq ↦ absurd heq h]; simp

theorem trace_pauliHermOp_mul_stabilizerProjector_of_mem {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) {a b : σ →
    ZMod 2} {s : Bool} {U : Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hU : U ∈ S) (hmat : U.1 = (if s
    then (1 : ℂ) else -1) • Matrix.pauliHermOp a b) : (Matrix.pauliHermOp a b *
    stabilizerProjector S).trace = (if s then (1 : ℂ) else -1) * (Module.finrank ℂ
    (stabilizerCodespace S) : ℂ) := by
  rw [show Matrix.pauliHermOp a b = (if s then (1 : ℂ) else -1) • U.1 from by
    rw [hmat, smul_smul]; cases s <;> simp, Matrix.smul_mul,
    mul_stabilizerProjector_eq_self (stabilizer_set_finite hS) hU, Matrix.trace_smul, smul_eq_mul,
    trace_stabilizerProjector_eq_finrank hS]

theorem trace_pauliHermOp_mul_stabilizerProjector_of_notMem {σ : Type*} [Fintype σ] [DecidableEq
    σ] {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) {a b : σ
    → ZMod 2} (hnot : ¬ isSignedPauliMem S a b) : (Matrix.pauliHermOp a b * stabilizerProjector
    S).trace = 0 := by
  have hf := stabilizer_set_finite hS; rw [stabilizerProjector_eq_sum hf, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_zero, smul_zero]
  intro U hU; obtain ⟨s, a', b', hmat⟩ := hS.eq_pm_pauliHermOp (hf.mem_toFinset.mp hU)
  rw [hmat, Matrix.mul_smul, Matrix.trace_smul, trace_pauliHermOp_mul_pauliHermOp,
    ite_eq_right_iff.mpr fun (heq : a = a' ∧ b = b') ↦
      False.elim (hnot ⟨s, U, hf.mem_toFinset.mp hU, heq.1 ▸ heq.2 ▸ hmat⟩), smul_zero]

/-- Squared trace identity `Tr(Pᴴ Π_S) * Tr(P Π_S)` for `Matrix.pauliHermOp`. -/
theorem trace_pauliHermOp_mul_stabilizerProjector_mul_self {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) (a b : σ →
    ZMod 2) : ((Matrix.pauliHermOp a b)ᴴ * stabilizerProjector S).trace * (Matrix.pauliHermOp a b
    * stabilizerProjector S).trace = if (a, b) ∈ signedPauliFinset S then (Module.finrank ℂ
    (stabilizerCodespace S) : ℂ) ^ 2 else 0 := by
  rw [(isHermitian_pauliHermOp a b).eq]; split_ifs with hmem
  · rcases mem_signedPauliFinset.mp hmem with ⟨s, U, hU, hmat⟩
    rw [trace_pauliHermOp_mul_stabilizerProjector_of_mem hS hU hmat]; cases s <;> simp [sq]
  · rw [trace_pauliHermOp_mul_stabilizerProjector_of_notMem hS
      (mem_signedPauliFinset.not.mp hmem), mul_zero]

/-- Conjugated trace identity `Tr(Pᴴ Π_S P Π_S)` for `Matrix.pauliHermOp`. -/
theorem trace_pauliHermOp_mul_stabilizerProjector_mul {σ : Type*} [Fintype σ] [DecidableEq σ] {S :
    Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) (a b : σ → ZMod
    2) : ((Matrix.pauliHermOp a b)ᴴ * stabilizerProjector S * Matrix.pauliHermOp a b *
    stabilizerProjector S).trace = if (a, b) ∈ normalizerSympFinset S then (Module.finrank ℂ
    (stabilizerCodespace S) : ℂ) else 0 := by
  have hf := stabilizer_set_finite hS; rw [(isHermitian_pauliHermOp a b).eq]; split_ifs with hnorm
  · have hcomm : Matrix.pauliHermOp a b * stabilizerProjector S =
        stabilizerProjector S * Matrix.pauliHermOp a b := by
      rw [stabilizerProjector_eq_sum hf, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
        Matrix.sum_mul]; exact congrArg _ (Finset.sum_congr rfl fun U hU ↦
        mem_normalizerSympFinset.mp hnorm U (hf.mem_toFinset.mp hU))
    rw [hcomm, Matrix.mul_assoc (stabilizerProjector S), Matrix.pauliHermOp_mul_self,
      Matrix.mul_one, stabilizerProjector_mul_self hf, trace_stabilizerProjector_eq_finrank hS]
  · obtain ⟨U, hU, hnc⟩ : ∃ U ∈ S,
        Matrix.pauliHermOp a b * U.1 ≠ U.1 * Matrix.pauliHermOp a b := by
      simpa [mem_normalizerSympFinset, normalizerSympMem_def] using hnorm
    have hSPU : stabilizerProjector S * U.1 = stabilizerProjector S := by
      simpa [(isHermitian_stabilizerProjector hS).eq, (hS.isHermitian hU).eq] using
        congrArg Matrix.conjTranspose (mul_stabilizerProjector_eq_self hf hU)
    have hanti : Matrix.pauliHermOp a b * U.1 = -(U.1 * Matrix.pauliHermOp a b) := by
      have hc := Matrix.pauliGroup_mul_comm (pauliHermOpPauli a b) ⟨U, hS.1 hU⟩
      rw [pauliSymplecticRepr_pauliHermOpPauli, coe_pauliHermOpPauli] at hc
      have h1 := (zmod2_cases (symplecticPairing a b _ _)).resolve_left fun hz ↦ hnc <|
        congrArg (fun g : Matrix.pauliGroup σ ↦ g.1.1) ((Matrix.mem_pauliGroup_comm_iff
          (pauliHermOpPauli a b) ⟨U, hS.1 hU⟩).mpr (by simpa using hz)).eq
      simpa [h1, zmod2_val_one] using hc
    set P := Matrix.pauliHermOp a b; set SP := stabilizerProjector S
    have hM : (P * SP * P * SP).trace = -(P * SP * P * SP).trace := by
      rw [← Matrix.trace_neg]; congr 1; nth_rw 1 [← hSPU]
      simp only [Matrix.mul_assoc, ← neg_eq_iff_eq_neg.mpr hanti, Matrix.mul_neg, Matrix.neg_mul]
      rw [mul_stabilizerProjector_eq_self hf hU]
    exact mul_left_cancel₀ two_ne_zero (by linear_combination hM)

end Bridge

/-! ### 2. Example 3.1: Scalar weight enumerators and distance of stabilizer codes -/

section Ex31Priv

private lemma card_filter_weight_partition {σ : Type*} [Fintype σ]
    (s : Finset ((σ → ZMod 2) × (σ → ZMod 2))) : ∑ d ∈ Finset.Icc 0 (Fintype.card σ),
      (s.filter fun ab ↦ pauliSymplecticWeight ab.1 ab.2 = d).card = s.card := by
  have hp : s = (Finset.Icc 0 (Fintype.card σ)).biUnion fun d ↦
      s.filter fun ab ↦ pauliSymplecticWeight ab.1 ab.2 = d := by
    ext ab
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Nat.zero_le, true_and]
    exact ⟨fun h ↦ ⟨_, pauliSymplecticWeight_le_card ab.1 ab.2, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  conv_rhs => rw [hp]
  exact (Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr
    fun _ h1 h2 ↦ hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)).symm

private lemma scalarWeight_proj_count {σ : Type*} [Fintype σ] [DecidableEq σ] (d : ℕ) (c : ℂ)
    (T : Finset ((σ → ZMod 2) × (σ → ZMod 2))) (f : (σ → Fin 2 × Fin 2) → ℂ)
    (hf : ∀ v, f v = if pauliIdxEquiv σ v ∈ T then c else 0) :
    ∑ v ∈ weightShell ((0 : Fin 2), (0 : Fin 2)) d, f v =
      c * ((T.filter fun ab ↦ pauliSymplecticWeight ab.1 ab.2 = d).card : ℂ) := by
  classical
  have hs : ∑ v ∈ weightShell ((0 : Fin 2), (0 : Fin 2)) d, f v = ∑ ab ∈ Finset.univ.filter
      (fun ab : (σ → ZMod 2) × (σ → ZMod 2) ↦ pauliSymplecticWeight ab.1 ab.2 = d),
      if ab ∈ T then c else 0 := Finset.sum_bij (fun v _ ↦ pauliIdxEquiv σ v)
    (fun _ hv ↦ by simpa [mem_weightShell, opWeight_pauliIdxEquiv] using hv)
    (fun _ _ _ _ h ↦ (pauliIdxEquiv σ).injective h) (fun ab hab ↦ ⟨(pauliIdxEquiv σ).symm ab,
      by simpa [mem_weightShell, opWeight_pauliIdxEquiv] using hab,
      (pauliIdxEquiv σ).apply_symm_apply ab⟩) fun v _ ↦ hf v
  rw [hs]; simp only [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 3; ext; simp [and_comm]

private lemma exists_norm_not_mem_iff_card_lt {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) (d : ℕ) :
    (∃ U : Matrix.pauliGroup σ, U ∈ Subgroup.normalizer (S.subgroupOf (Matrix.pauliGroup σ) :
        Set (Matrix.pauliGroup σ)) ∧ U ∉ Subgroup.center (Matrix.pauliGroup σ) ⊔
        S.subgroupOf (Matrix.pauliGroup σ) ∧ pauliWeight U = d) ↔
      ((signedPauliFinset S).filter fun ab ↦ pauliSymplecticWeight ab.1 ab.2 = d).card <
        ((normalizerSympFinset S).filter fun ab ↦ pauliSymplecticWeight ab.1 ab.2 = d).card := by
  have hsub : ((signedPauliFinset S).filter fun x ↦ pauliSymplecticWeight x.1 x.2 = d) ⊆
      ((normalizerSympFinset S).filter fun x ↦ pauliSymplecticWeight x.1 x.2 = d) := fun _ hx ↦ by
    simp only [Finset.mem_filter, mem_signedPauliFinset, mem_normalizerSympFinset] at hx ⊢
    exact ⟨hx.1.normalizerSympMem hS, hx.2⟩
  constructor
  · rintro ⟨U, hnorm, hnot, rfl⟩; let ab := Matrix.pauliSymplecticRepr U
    have hnab : normalizerSympMem S ab.1 ab.2 :=
      (normalizerSympMem_iff_symplecticPairing hS ab.1 ab.2).mpr fun V hV ↦ by
        simpa [ab] using (Matrix.mem_pauliGroup_comm_iff U ⟨V, hS.1 hV⟩).mp
          (Subtype.ext ((hS.mem_normalizer_iff_commute).mp hnorm V hV))
    have hnotab : ¬ isSignedPauliMem S ab.1 ab.2 := fun hm ↦ by
      obtain ⟨r, V, hV, hmat⟩ := (mem_center_sup_subgroupOf_iff S _).mp
        ((isSignedPauliMem_iff_mem_center_sup hS _ _).mp hm)
      refine hnot ((mem_center_sup_subgroupOf_iff _ _).mpr
        ⟨Matrix.pauliPhase U - Matrix.pauliPhase (pauliHermOpPauli ab.1 ab.2) + r, V, hV, ?_⟩)
      have hP := Matrix.pauliGroup_coe_eq_phase_smul_pauliOp (pauliHermOpPauli ab.1 ab.2)
      rw [pauliSymplecticRepr_pauliHermOpPauli] at hP
      rw [← complex_I_pow_val_add, ← smul_smul, ← hmat, hP, smul_smul, complex_I_pow_val_add,
        sub_add_cancel, ← Matrix.pauliGroup_coe_eq_phase_smul_pauliOp]
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨ab,
      Finset.mem_filter.mpr ⟨mem_normalizerSympFinset.mpr hnab, rfl⟩,
      fun h ↦ hnotab (mem_signedPauliFinset.mp (Finset.mem_filter.mp h).1)⟩)
  · intro hlt; obtain ⟨ab, h1, h2⟩ := (Finset.ssubset_iff_of_subset hsub).mp
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hlt.ne (congrArg Finset.card heq)⟩)
    simp only [Finset.mem_filter, mem_normalizerSympFinset, mem_signedPauliFinset,
      not_and] at h1 h2
    exact ⟨pauliHermOpPauli ab.1 ab.2, (normalizerSympMem_iff_mem_normalizer hS _ _).mp h1.1,
      mt (isSignedPauliMem_iff_mem_center_sup hS _ _).mpr fun hm ↦ h2 hm h1.2,
      by simp [pauliWeight_def, h1.2]⟩

end Ex31Priv

section Example31

/-- Symplectic representations of elements of a stabilizer subgroup are injective. -/
theorem pauliSymplecticRepr_stabilizer_inj {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    {U₁ U₂ : Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hU₁ : U₁ ∈ S) (hU₂ : U₂ ∈ S)
    (h : Matrix.pauliSymplecticRepr ⟨U₁, hS.1 hU₁⟩ = Matrix.pauliSymplecticRepr ⟨U₂, hS.1 hU₂⟩) :
    U₁ = U₂ := by
  have hc : (⟨U₁, hS.1 hU₁⟩ * ⟨U₂, hS.1 hU₂⟩ : Matrix.pauliGroup σ) ∈
      Subgroup.center (Matrix.pauliGroup σ) := Matrix.mem_center_pauliGroup_iff.mpr <| by
    rw [Matrix.pauliSymplecticRepr_mul, h]
    exact Prod.ext (funext fun _ ↦ CharTwo.add_self_eq_zero _)
      (funext fun _ ↦ CharTwo.add_self_eq_zero _)
  calc U₁ = (U₁ * U₂) * U₂ := by
        rw [mul_assoc, show U₂ * U₂ = 1 from by simpa [sq] using hS.sq_eq_one hU₂, mul_one]
    _ = U₂ := by rw [hS.eq_one_of_mem_center (mul_mem hU₁ hU₂) hc, one_mul]

/-- The only weight-0 symplectic pair in `signedPauliFinset S` is `(0, 0)`. -/
theorem filter_signedPauliFinset_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    (S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)) :
    ((signedPauliFinset S).filter fun ab ↦ pauliSymplecticWeight ab.1 ab.2 = 0) =
      {((0 : σ → ZMod 2), (0 : σ → ZMod 2))} := by
  ext ab; simp only [Finset.mem_filter, mem_signedPauliFinset, Finset.mem_singleton,
    pauliSymplecticWeight_eq_zero_iff, Prod.ext_iff]
  exact ⟨fun ⟨_, h0⟩ ↦ h0, fun ⟨ha, hb⟩ ↦
    ⟨⟨true, 1, S.one_mem, by rw [ha, hb]; simp [Matrix.pauliHermOp_def]⟩, ha, hb⟩⟩

/-- Weight-`w` signed stabilizers form a subset of weight-`w` normalizer operators. -/
theorem filter_signed_subset_normalizer {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) (w : ℕ) :
    ((signedPauliFinset S).filter fun x ↦ pauliSymplecticWeight x.1 x.2 = w) ⊆
      ((normalizerSympFinset S).filter fun x ↦ pauliSymplecticWeight x.1 x.2 = w) := fun _ hx ↦ by
  simp only [Finset.mem_filter, mem_signedPauliFinset, mem_normalizerSympFinset] at hx ⊢
  exact ⟨hx.1.normalizerSympMem hS, hx.2⟩

/-- Shor–Laflamme `A`-weight of `stabilizerProjFin2 S` counts signed stabilizers of weight `d`. -/
theorem scalarWeightA_stabilizerProjFin2 {σ : Type*} [Fintype σ] [DecidableEq σ] {S : Subgroup
    (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) (d : ℕ) : scalarWeightA
    qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) d (stabilizerProjFin2 S) (stabilizerProjFin2 S) =
    (Module.finrank ℂ (stabilizerCodespace S) : ℂ) ^ 2 * (((signedPauliFinset S).filter fun ab ↦
    pauliSymplecticWeight ab.1 ab.2 = d).card : ℂ) := by
  rw [scalarWeightA_def, stabilizerProjFin2_def]
  refine scalarWeight_proj_count d _ _ _ fun _ ↦ ?_
  simp only [← multiOp_qubitPauliMat_eq_submatrix_pauliHermOp, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, trace_submatrix_equiv,
    trace_pauliHermOp_mul_stabilizerProjector_mul_self hS]

/-- Shor–Laflamme `B`-weight of `stabilizerProjFin2 S` counts normalizer operators. -/
theorem scalarWeightB_stabilizerProjFin2 {σ : Type*} [Fintype σ] [DecidableEq σ] {S : Subgroup
    (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) (d : ℕ) : scalarWeightB
    qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) d (stabilizerProjFin2 S) (stabilizerProjFin2 S) =
    (Module.finrank ℂ (stabilizerCodespace S) : ℂ) * (((normalizerSympFinset S).filter fun ab ↦
    pauliSymplecticWeight ab.1 ab.2 = d).card : ℂ) := by
  rw [scalarWeightB_def, stabilizerProjFin2_def]
  refine scalarWeight_proj_count d _ _ _ fun _ ↦ ?_
  simp only [← multiOp_qubitPauliMat_eq_submatrix_pauliHermOp, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, trace_submatrix_equiv,
    trace_pauliHermOp_mul_stabilizerProjector_mul hS]

/-- Normalized scalar `A`-enumerator of `stabilizerProjFin2 S` (Example 3.1). -/
theorem scalarEnumA_stabilizerProjFin2 {σ : Type*} [Fintype σ] [DecidableEq σ] {S : Subgroup
    (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) : ((Module.finrank ℂ
    (stabilizerCodespace S) : ℂ) ^ 2)⁻¹ • scalarEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
    (stabilizerProjFin2 S) (stabilizerProjFin2 S) = ∑ d ∈ Finset.Icc 0 (Fintype.card σ),
    Polynomial.C (((signedPauliFinset S).filter fun ab ↦ pauliSymplecticWeight ab.1 ab.2 = d).card
    : ℂ) * Polynomial.X ^ d := by
  rw [scalarEnumA_eq_sum_weightShell, Finset.smul_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [scalarWeightA_stabilizerProjFin2 hS d,
    Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel_left₀
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (finrank_stabilizerCodespace_pos hS).ne'))]

/-- Normalized scalar `B`-enumerator of `stabilizerProjFin2 S` (Example 3.1). -/
theorem scalarEnumB_stabilizerProjFin2 {σ : Type*} [Fintype σ] [DecidableEq σ] {S : Subgroup
    (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) : (Module.finrank ℂ
    (stabilizerCodespace S) : ℂ)⁻¹ • scalarEnumB qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
    (stabilizerProjFin2 S) (stabilizerProjFin2 S) = ∑ d ∈ Finset.Icc 0 (Fintype.card σ),
    Polynomial.C (((normalizerSympFinset S).filter fun ab ↦ pauliSymplecticWeight ab.1 ab.2 =
    d).card : ℂ) * Polynomial.X ^ d := by
  rw [scalarEnumB_eq_sum_weightShell, Finset.smul_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [scalarWeightB_stabilizerProjFin2 hS d,
    Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel_left₀
      (Nat.cast_ne_zero.mpr (finrank_stabilizerCodespace_pos hS).ne')]

/-- Normalized homogeneous scalar `A`-enumerator of `stabilizerProjFin2 S`. -/
theorem homScalarEnumA_stabilizerProjFin2 {σ : Type*} [Fintype σ] [DecidableEq σ] {S : Subgroup
    (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) : ((Module.finrank ℂ
    (stabilizerCodespace S) : ℂ) ^ 2)⁻¹ • homScalarEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
    (stabilizerProjFin2 S) (stabilizerProjFin2 S) = ∑ d ∈ Finset.Icc 0 (Fintype.card σ),
    MvPolynomial.C (((signedPauliFinset S).filter fun ab ↦ pauliSymplecticWeight ab.1 ab.2 =
    d).card : ℂ) * MvPolynomial.X 0 ^ (Fintype.card σ - d) * MvPolynomial.X 1 ^ d := by
  rw [homScalarEnumA_eq_sum_weightShell, Finset.smul_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [scalarWeightA_stabilizerProjFin2 hS d,
    Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc, ← mul_assoc, ← MvPolynomial.C_mul,
    inv_mul_cancel_left₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr
      (finrank_stabilizerCodespace_pos hS).ne')), mul_assoc]

/-- Normalized homogeneous scalar `B`-enumerator of `stabilizerProjFin2 S`. -/
theorem homScalarEnumB_stabilizerProjFin2 {σ : Type*} [Fintype σ] [DecidableEq σ] {S : Subgroup
    (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) : (Module.finrank ℂ
    (stabilizerCodespace S) : ℂ)⁻¹ • homScalarEnumB qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
    (stabilizerProjFin2 S) (stabilizerProjFin2 S) = ∑ d ∈ Finset.Icc 0 (Fintype.card σ),
    MvPolynomial.C (((normalizerSympFinset S).filter fun ab ↦ pauliSymplecticWeight ab.1 ab.2 =
    d).card : ℂ) * MvPolynomial.X 0 ^ (Fintype.card σ - d) * MvPolynomial.X 1 ^ d := by
  rw [homScalarEnumB_eq_sum_weightShell, Finset.smul_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [scalarWeightB_stabilizerProjFin2 hS d,
    Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc, ← mul_assoc, ← MvPolynomial.C_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (finrank_stabilizerCodespace_pos hS).ne'),
    mul_assoc]

/-- Symplectic representatives of `S` have total cardinality `Nat.card S`. -/
theorem card_signedPauliFinset {σ : Type*} [Fintype σ] [DecidableEq σ] {S : Subgroup
    (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) : (signedPauliFinset
    S).card = Nat.card S := by
  have hf := stabilizer_set_finite hS; rw [← card_stabilizer_toFinset hS]; symm
  refine Finset.card_bij (fun U hU ↦ Matrix.pauliSymplecticRepr ⟨U, hS.1 (hf.mem_toFinset.mp hU)⟩)
    (fun U hU ↦ mem_signedPauliFinset.mpr
      ((isSignedPauliMem_iff_hasSympReprIn hS _ _).mpr ⟨U, hf.mem_toFinset.mp hU, rfl⟩))
    (fun _ h₁ _ h₂ ↦ pauliSymplecticRepr_stabilizer_inj hS (hf.mem_toFinset.mp h₁)
      (hf.mem_toFinset.mp h₂)) fun ab hab ↦ let ⟨U, hU, hr⟩ :=
        (isSignedPauliMem_iff_hasSympReprIn hS ab.1 ab.2).mp (mem_signedPauliFinset.mp hab)
      ⟨U, hf.mem_toFinset.mpr hU, hr⟩

/-- Symplectic normalizer elements have cardinality `dim(C(S)) * 2 ^ |σ|` (Example 3.1). -/
theorem card_normalizerSympFinset {σ : Type*} [Fintype σ] [DecidableEq σ] {S : Subgroup
    (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) : (normalizerSympFinset
    S).card = Module.finrank ℂ (stabilizerCodespace S) * 2 ^ Fintype.card σ := by
  have hmw := congrArg (MvPolynomial.aeval ![(1 : ℂ), 1]) (homScalarEnumB_eq_aeval_homScalarEnumA
    isErrorBasis_qubitPauliMat (stabilizerProjFin2 S) (stabilizerProjFin2 S))
  have hlhs : MvPolynomial.aeval ![(1 : ℂ), 1] (homScalarEnumB qubitPauliMat ((0 : Fin 2),
      (0 : Fin 2)) (stabilizerProjFin2 S) (stabilizerProjFin2 S)) =
      (Module.finrank ℂ (stabilizerCodespace S) : ℂ) * ((normalizerSympFinset S).card : ℂ) := by
    rw [homScalarEnumB_eq_sum_weightShell, map_sum]; simp only [map_mul, map_pow,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Algebra.algebraMap_self, RingHom.id_apply, one_pow, mul_one,
      scalarWeightB_stabilizerProjFin2 hS]
    rw [← Finset.mul_sum, ← Nat.cast_sum, card_filter_weight_partition]
  have hcomp : (MvPolynomial.aeval (R := ℂ) ![(1 : ℂ), 1]).comp (MvPolynomial.aeval (R := ℂ)
        ![(Fintype.card (Fin 2) : ℂ)⁻¹ • (MvPolynomial.X 0 + ((Fintype.card (Fin 2) : ℂ) ^ 2 - 1)
            • MvPolynomial.X 1), (Fintype.card (Fin 2) : ℂ)⁻¹ • (MvPolynomial.X 0 -
            MvPolynomial.X 1)]) = MvPolynomial.aeval (R := ℂ) ![(2 : ℂ), 0] :=
    MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp; norm_num
  have hrhs : MvPolynomial.aeval ![(2 : ℂ), 0] (homScalarEnumA qubitPauliMat ((0 : Fin 2),
      (0 : Fin 2)) (stabilizerProjFin2 S) (stabilizerProjFin2 S)) =
      (Module.finrank ℂ (stabilizerCodespace S) : ℂ) ^ 2 * (2 ^ Fintype.card σ : ℂ) := by
    rw [homScalarEnumA_eq_sum_weightShell, map_sum, Finset.sum_eq_single 0
      (fun _ _ hd0 ↦ by simp [zero_pow hd0]) (by simp),
      scalarWeightA_stabilizerProjFin2 hS 0, filter_signedPauliFinset_zero]; simp
  rw [hlhs, ← AlgHom.comp_apply, hcomp, hrhs] at hmw
  exact Nat.cast_injective (R := ℂ) <| mul_left_cancel₀ (Nat.cast_ne_zero.mpr
    (finrank_stabilizerCodespace_pos hS).ne') (by push_cast; linear_combination hmw)

/-- Minimum distance of `S` equals the smallest weight `d` where normalized `A_d ≠ B_d`. -/
theorem stabilizerMinDist_eq_sInf_weight_ne {σ : Type*} [Fintype σ] [DecidableEq σ] {S : Subgroup
    (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) : stabilizerMinDist S =
    sInf {d : ℕ | (Module.finrank ℂ (stabilizerCodespace S) : ℂ)⁻¹ * scalarWeightB qubitPauliMat
    ((0 : Fin 2), (0 : Fin 2)) d (stabilizerProjFin2 S) (stabilizerProjFin2 S) ≠ ((Module.finrank
    ℂ (stabilizerCodespace S) : ℂ) ^ 2)⁻¹ * scalarWeightA qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
    d (stabilizerProjFin2 S) (stabilizerProjFin2 S)} := by
  have hk : (Module.finrank ℂ (stabilizerCodespace S) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_stabilizerCodespace_pos hS).ne'
  rw [stabilizerMinDist_def]; congr 1; ext d
  simp only [Set.mem_ofPred_eq, scalarWeightB_stabilizerProjFin2 hS d,
    scalarWeightA_stabilizerProjFin2 hS d, ← mul_assoc, inv_mul_cancel₀ hk,
    inv_mul_cancel₀ (pow_ne_zero 2 hk), one_mul, ne_eq, Nat.cast_inj,
    exists_norm_not_mem_iff_card_lt hS d]
  exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne
    (Finset.card_le_card (filter_signed_subset_normalizer hS d)) (fun heq ↦ h heq.symm)⟩

end Example31

/-! ### 3. Fast generator-basis API for concrete stabilizer codes -/

section GeneratorBasis

/-- Commutativity of two `pauliHermOpPauli` operators via their binary symplectic pairing. -/
theorem commute_pauliHermOpPauli_iff {σ : Type*} [Fintype σ] [DecidableEq σ] (a b a' b' : σ → ZMod
    2) : Commute (pauliHermOpPauli a b) (pauliHermOpPauli a' b') ↔
      symplecticPairing a b a' b' = 0 := by
  simpa [pauliSymplecticRepr_pauliHermOpPauli] using
    Matrix.mem_pauliGroup_comm_iff (pauliHermOpPauli a b) (pauliHermOpPauli a' b')

/-- Ordered generator product `∏_{i : Fin r} g i ^ (c i).val` in `Matrix.pauliGroup σ`. -/
def genProd {σ : Type*} [Fintype σ] [DecidableEq σ] {r : ℕ} (g : Fin r → Matrix.pauliGroup σ) (c :
    Fin r → ZMod 2) : Matrix.pauliGroup σ := (List.ofFn fun i : Fin r ↦ g i ^ (c i).val).prod

theorem genProd_def {σ : Type*} [Fintype σ] [DecidableEq σ] {r : ℕ} (g : Fin r → Matrix.pauliGroup
    σ) (c : Fin r → ZMod 2) : genProd g c = (List.ofFn fun i : Fin r ↦ g i ^ (c i).val).prod :=
  by rfl

private lemma genProd_succ {σ : Type*} [Fintype σ] [DecidableEq σ] {r : ℕ}
    (g : Fin (r + 1) → Matrix.pauliGroup σ) (c : Fin (r + 1) → ZMod 2) :
    genProd g c = g 0 ^ (c 0).val * genProd (fun i : Fin r ↦ g i.succ) (fun i ↦ c i.succ) := by
  simp [genProd_def, List.ofFn_succ]

@[simp] theorem genProd_zero {σ : Type*} [Fintype σ] [DecidableEq σ] {r : ℕ} (g : Fin r →
    Matrix.pauliGroup σ) : genProd g 0 = 1 := by
  simp only [genProd_def, Pi.zero_apply, ZMod.val_zero, pow_zero, List.ofFn_const,
    List.prod_replicate, one_pow]

theorem genProd_single {σ : Type*} [Fintype σ] [DecidableEq σ] {r : ℕ} (g : Fin r →
    Matrix.pauliGroup σ) (i : Fin r) : genProd g (Pi.single i 1) = g i := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    rw [genProd_succ]; rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [show (fun k : Fin r ↦ (Pi.single 0 (1 : ZMod 2) : Fin (r + 1) → ZMod 2) k.succ) = 0 from
        funext fun _ ↦ Pi.single_eq_of_ne (Fin.succ_ne_zero _) _, genProd_zero]
      simp [zmod2_val_one]
    · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm, show (fun k : Fin r ↦
        (Pi.single j.succ (1 : ZMod 2) : Fin (r + 1) → ZMod 2) k.succ) = Pi.single j 1 from
        funext fun _ ↦ by simp [Pi.single_apply], ih]; simp

private lemma commute_genProd {σ : Type*} [Fintype σ] [DecidableEq σ] {r : ℕ}
    {g : Fin r → Matrix.pauliGroup σ} {x : Matrix.pauliGroup σ} (hx : ∀ i, Commute x (g i))
    (c : Fin r → ZMod 2) : Commute x (genProd g c) := by
  induction r with
  | zero => simp [genProd_def]
  | succ _ ih => rw [genProd_succ]; exact (hx 0).pow_right _ |>.mul_right (ih (hx ·.succ) _)

theorem genProd_add {σ : Type*} [Fintype σ] [DecidableEq σ] {r : ℕ} {g : Fin r → Matrix.pauliGroup
    σ} (hcomm : ∀ i j, Commute (g i) (g j)) (hsq : ∀ i, (g i).1.1 ^ 2 = 1) (c₁ c₂ : Fin r → ZMod
    2) : genProd g (c₁ + c₂) = genProd g c₁ * genProd g c₂ := by
  induction r with
  | zero => simp [genProd_def]
  | succ r ih =>
    have h0 : g 0 ^ 2 = 1 := Subtype.ext (Subtype.ext (by simpa [sq] using hsq 0))
    have hc := (commute_genProd (fun i ↦ hcomm 0 i.succ) fun i ↦ c₁ i.succ).pow_left (c₂ 0).val
    rw [genProd_succ, Pi.add_apply, unitary_pow_val_add h0,
      show (fun i : Fin r ↦ (c₁ + c₂) i.succ) = (fun i ↦ c₁ i.succ) + fun i ↦ c₂ i.succ from rfl,
      ih (fun _ _ ↦ hcomm _ _) (fun _ ↦ hsq _), genProd_succ, genProd_succ, mul_assoc,
      ← mul_assoc (g 0 ^ (c₂ 0).val), hc.eq, mul_assoc, mul_assoc]

@[simp] theorem pauliSymplecticRepr_genProd {σ : Type*} [Fintype σ] [DecidableEq σ] {r : ℕ} (g :
    Fin r → Matrix.pauliGroup σ) (c : Fin r → ZMod 2) : Matrix.pauliSymplecticRepr (genProd g c) =
    ∑ i : Fin r, c i • Matrix.pauliSymplecticRepr (g i) := by
  induction r with
  | zero => simp [genProd_def]
  | succ _ ih =>
    rw [genProd_succ, Matrix.pauliSymplecticRepr_mul, ih, Fin.sum_univ_succ]; congr 1
    rcases zmod2_cases (c 0) with hc | hc <;> simp [hc, zmod2_val_one]

private lemma genProd_mem_closure {σ : Type*} [Fintype σ] [DecidableEq σ] {r : ℕ}
    (g : Fin r → Matrix.pauliGroup σ) (c : Fin r → ZMod 2) :
    (genProd g c).1 ∈ Subgroup.closure (Set.range fun i ↦ (g i).1) := by
  induction r with
  | zero => simp [genProd_def]
  | succ _ ih =>
    rw [genProd_succ]
    refine mul_mem (pow_mem (Subgroup.subset_closure (Set.mem_range.mpr ⟨0, rfl⟩)) _) ?_
    exact Subgroup.closure_mono
      (Set.range_subset_iff.mpr fun j : Fin _ ↦ Set.mem_range.mpr ⟨j.succ, rfl⟩) (ih _ _)

theorem mem_closure_range_iff_exists_genProd {σ : Type*} [Fintype σ] [DecidableEq σ] {r : ℕ} {g :
    Fin r → Matrix.pauliGroup σ} (hcomm : ∀ i j, Commute (g i) (g j)) (hsq : ∀ i, (g i).1.1 ^ 2 =
    1) (U : Matrix.unitaryGroup (σ → ZMod 2) ℂ) : U ∈ Subgroup.closure (Set.range fun i ↦ (g i).1)
    ↔ ∃ c : Fin r → ZMod 2, U = (genProd g c).1 := by
  refine ⟨fun hU ↦ Subgroup.closure_induction (p := fun V _ ↦ ∃ c : Fin r → ZMod 2,
      V = (genProd g c).1) (by rintro _ ⟨i, rfl⟩; exact ⟨Pi.single i 1, by rw [genProd_single]⟩)
    ⟨0, by simp⟩ (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by
      rw [h₁, h₂, ← Subgroup.coe_mul, genProd_add hcomm hsq]⟩) (fun _ _ ⟨c, hc⟩ ↦ ⟨c,
      inv_eq_of_mul_eq_one_right <| by
        have h := congrArg (fun x : Matrix.pauliGroup σ ↦ x.1) (genProd_add hcomm hsq c c)
        rw [show c + c = 0 from funext fun i ↦ CharTwo.add_self_eq_zero (c i), genProd_zero] at h
        simpa [hc, Subgroup.coe_mul] using h.symm⟩) hU, fun ⟨c, hc⟩ ↦ hc ▸ genProd_mem_closure g c⟩

private lemma sum_smul_inj {κ α : Type*} [Fintype κ] [AddCommGroup α] [Module (ZMod 2) α]
    {f : κ → α} (hli : ∀ c : κ → ZMod 2, (∑ i, c i • f i) = 0 → c = 0) :
    Function.Injective fun c : κ → ZMod 2 ↦ ∑ i, c i • f i := fun c₁ c₂ h ↦ sub_eq_zero.mp <|
  hli (c₁ - c₂) <| by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self]

/-- Commuting involutive family with independent symplectic vectors gives a stabilizer group. -/
theorem isStabilizerSubgroup_closure_of_linIndep {σ : Type*} [Fintype σ] [DecidableEq σ] {r : ℕ}
    {g : Fin r → Matrix.pauliGroup σ} (hcomm : ∀ i j, Commute (g i) (g j)) (hsq : ∀ i, (g i).1.1 ^
    2 = 1) (hli : ∀ c : Fin r → ZMod 2, (∑ i, c i • Matrix.pauliSymplecticRepr (g i)) = 0 → c = 0)
    : IsStabilizerSubgroup (Subgroup.closure (Set.range fun i ↦ (g i).1)) := by
  refine ⟨(Subgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact (g i).2), fun U hU V hV ↦ ?_,
    fun hneg ↦ ?_⟩
  · obtain ⟨c₁, rfl⟩ := (mem_closure_range_iff_exists_genProd hcomm hsq U).mp hU
    obtain ⟨c₂, rfl⟩ := (mem_closure_range_iff_exists_genProd hcomm hsq V).mp hV
    exact congrArg (fun x : Matrix.pauliGroup σ ↦ x.1)
      (by rw [← genProd_add hcomm hsq, add_comm, genProd_add hcomm hsq] :
        genProd g c₁ * genProd g c₂ = genProd g c₂ * genProd g c₁)
  · obtain ⟨c, hc⟩ := (mem_closure_range_iff_exists_genProd hcomm hsq _).mp hneg
    have hrepr := congrArg Matrix.pauliSymplecticRepr (Subtype.ext hc :
      (⟨negOneUnitary σ, negOneUnitary_mem_pauliGroup σ⟩ : Matrix.pauliGroup σ) = genProd g c)
    rw [pauliSymplecticRepr_negOneUnitary, pauliSymplecticRepr_genProd] at hrepr
    have hc0 := hli c hrepr.symm; subst hc0; simp only [genProd_zero, OneMemClass.coe_one] at hc
    have h00 := congr_fun₂ (congrArg Subtype.val hc) 0 0; simp at h00; norm_num at h00

/-- Cardinality of a stabilizer subgroup generated by `r` independent commuting generators. -/
theorem natCard_closure_of_linIndep {σ : Type*} [Fintype σ] [DecidableEq σ] {r : ℕ} {g : Fin r →
    Matrix.pauliGroup σ} (hcomm : ∀ i j, Commute (g i) (g j)) (hsq : ∀ i, (g i).1.1 ^ 2 = 1) (hli
    : ∀ c : Fin r → ZMod 2, (∑ i, c i • Matrix.pauliSymplecticRepr (g i)) = 0 → c = 0) : Nat.card
    (Subgroup.closure (Set.range fun i ↦ (g i).1)) = 2 ^ r := by
  let f : (Fin r → ZMod 2) → ↥(Subgroup.closure (Set.range fun i ↦ (g i).1)) :=
    fun c ↦ ⟨(genProd g c).1, genProd_mem_closure g c⟩
  have hbij : Function.Bijective f := ⟨fun c₁ c₂ (h : f c₁ = f c₂) ↦ sum_smul_inj hli <| by
      have hc : (genProd g c₁).1 = (genProd g c₂).1 :=
        congrArg (fun x : ↥(Subgroup.closure (Set.range fun i ↦ (g i).1)) ↦ x.1) h
      simpa [pauliSymplecticRepr_genProd] using
        congrArg Matrix.pauliSymplecticRepr (Subtype.ext hc),
    fun ⟨_, hU⟩ ↦ let ⟨c, hc⟩ := (mem_closure_range_iff_exists_genProd hcomm hsq _).mp hU
      ⟨c, Subtype.ext hc.symm⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]

/-- Dimension `2 ^ (|σ| - r)` of the stabilizer codespace from `r` independent generators. -/
theorem finrank_stabilizerCodespace_closure_of_linIndep {σ : Type*} [Fintype σ] [DecidableEq σ] {r
    : ℕ} {g : Fin r → Matrix.pauliGroup σ} (hcomm : ∀ i j, Commute (g i) (g j)) (hsq : ∀ i, (g
    i).1.1 ^ 2 = 1) (hli : ∀ c : Fin r → ZMod 2, (∑ i, c i • Matrix.pauliSymplecticRepr (g i)) = 0
    → c = 0) : Module.finrank ℂ (stabilizerCodespace (Subgroup.closure (Set.range fun i ↦ (g
    i).1))) = 2 ^ (Fintype.card σ - r) := by
  have hS := isStabilizerSubgroup_closure_of_linIndep hcomm hsq hli
  have hmul := natCard_mul_finrank_stabilizerCodespace hS
  rw [natCard_closure_of_linIndep hcomm hsq hli] at hmul
  have hle : r ≤ Fintype.card σ := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hmul ▸ Nat.le_mul_of_pos_right _ (finrank_stabilizerCodespace_pos hS))
  exact mul_left_cancel₀ (pow_ne_zero r (by decide : (2 : ℕ) ≠ 0))
    (by rw [hmul, ← pow_add, Nat.add_sub_of_le hle])

/-- Membership in `signedPauliFinset` for a generator-basis stabilizer subgroup. -/
theorem isSignedPauliMem_closure_iff {σ : Type*} [Fintype σ] [DecidableEq σ] {r : ℕ} {g : Fin r →
    Matrix.pauliGroup σ} (hcomm : ∀ i j, Commute (g i) (g j)) (hsq : ∀ i, (g i).1.1 ^ 2 = 1) (hli
    : ∀ c : Fin r → ZMod 2, (∑ i, c i • Matrix.pauliSymplecticRepr (g i)) = 0 → c = 0) (a b : σ →
    ZMod 2) : isSignedPauliMem (Subgroup.closure (Set.range fun i ↦ (g i).1)) a b ↔ ∃ c : Fin r →
    ZMod 2, ∑ i, c i • Matrix.pauliSymplecticRepr (g i) = (a, b) := by
  rw [isSignedPauliMem_iff_hasSympReprIn (isStabilizerSubgroup_closure_of_linIndep hcomm hsq hli),
    hasSympReprIn_def]
  exact ⟨fun ⟨U, hU, hr⟩ ↦ let ⟨c, hc⟩ := (mem_closure_range_iff_exists_genProd hcomm hsq U).mp hU
    ⟨c, by subst hc; simpa [pauliSymplecticRepr_genProd] using hr⟩, fun ⟨c, hc⟩ ↦
    ⟨(genProd g c).1, genProd_mem_closure g c, by simpa [pauliSymplecticRepr_genProd] using hc⟩⟩

/-- Symplectic normalizer membership for a generator-basis stabilizer subgroup. -/
theorem normalizerSympMem_closure_iff {σ : Type*} [Fintype σ] [DecidableEq σ] {r : ℕ} {g : Fin r →
    Matrix.pauliGroup σ} (hcomm : ∀ i j, Commute (g i) (g j)) (hsq : ∀ i, (g i).1.1 ^ 2 = 1) (a b
    : σ → ZMod 2) : normalizerSympMem (Subgroup.closure (Set.range fun i ↦ (g i).1)) a b ↔ ∀ i :
    Fin r, symplecticPairing a b (Matrix.pauliSymplecticRepr (g i)).1 (Matrix.pauliSymplecticRepr
    (g i)).2 = 0 := by
  rw [normalizerSympMem_def]; refine ⟨fun h i ↦ ?_, fun h U hU ↦ ?_⟩
  · simpa [pauliSymplecticRepr_pauliHermOpPauli] using (Matrix.mem_pauliGroup_comm_iff
      (pauliHermOpPauli a b) (g i)).mp (Subtype.ext (Subtype.ext (h _ (Subgroup.subset_closure
      ⟨i, rfl⟩))))
  · obtain ⟨c, rfl⟩ := (mem_closure_range_iff_exists_genProd hcomm hsq U).mp hU
    exact congrArg (fun x : Matrix.pauliGroup σ ↦ x.1.1) (commute_genProd (fun i ↦
      (Matrix.mem_pauliGroup_comm_iff (pauliHermOpPauli a b) (g i)).mpr
        (by simpa [pauliSymplecticRepr_pauliHermOpPauli] using h i)) c).eq

/-- Any `m = 2|σ| - r` independent operators orthogonal to all `g i` span `normalizerSympMem`. -/
theorem normalizerSympMem_closure_eq_span {σ : Type*} [Fintype σ] [DecidableEq σ] {r m : ℕ} {g :
    Fin r → Matrix.pauliGroup σ} (hcomm : ∀ i j, Commute (g i) (g j)) (hsq : ∀ i, (g i).1.1 ^ 2 =
    1) (hli : ∀ c : Fin r → ZMod 2, (∑ i, c i • Matrix.pauliSymplecticRepr (g i)) = 0 → c = 0) {L
    : Fin m → Matrix.pauliGroup σ} (hL_orth : ∀ (j : Fin m) (i : Fin r), symplecticPairing
    (Matrix.pauliSymplecticRepr (L j)).1 (Matrix.pauliSymplecticRepr (L j)).2
    (Matrix.pauliSymplecticRepr (g i)).1 (Matrix.pauliSymplecticRepr (g i)).2 = 0) (hL_li : ∀ c :
    Fin m → ZMod 2, (∑ j, c j • Matrix.pauliSymplecticRepr (L j)) = 0 → c = 0) (hm : m + r = 2 *
    Fintype.card σ) (a b : σ → ZMod 2) : normalizerSympMem (Subgroup.closure (Set.range fun i ↦ (g
    i).1)) a b ↔ ∃ c : Fin m → ZMod 2, ∑ j, c j • Matrix.pauliSymplecticRepr (L j) = (a, b) := by
  classical
  let S := Subgroup.closure (Set.range fun i ↦ (g i).1)
  have hS := isStabilizerSubgroup_closure_of_linIndep hcomm hsq hli
  let spanF : Finset ((σ → ZMod 2) × (σ → ZMod 2)) :=
    Finset.univ.image fun c : Fin m → ZMod 2 ↦ ∑ j, c j • Matrix.pauliSymplecticRepr (L j)
  have hsub : spanF ⊆ normalizerSympFinset S := fun _ hab ↦ by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hab
    rw [mem_normalizerSympFinset, normalizerSympMem_closure_iff hcomm hsq]
    intro i; simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      symplecticPairing_finset_sum_left]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hL_orth j i, mul_zero]
  have hcard_n : (normalizerSympFinset S).card = 2 ^ m := by
    rw [card_normalizerSympFinset hS, finrank_stabilizerCodespace_closure_of_linIndep hcomm hsq
      hli, ← pow_add]; congr 1
    have hle : r ≤ Fintype.card σ := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((natCard_closure_of_linIndep hcomm hsq hli).symm ▸
        natCard_mul_finrank_stabilizerCodespace hS ▸
        Nat.le_mul_of_pos_right _ (finrank_stabilizerCodespace_pos hS)); omega
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _
    (sum_smul_inj hL_li), Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    hcard_n])
  simpa [spanF] using (Finset.ext_iff.mp heq (a, b)).symm

private lemma card_filter_symp_of_span {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq κ]
    (s : Finset ((σ → ZMod 2) × (σ → ZMod 2))) (f : κ → (σ → ZMod 2) × (σ → ZMod 2))
    (hli : ∀ c : κ → ZMod 2, (∑ i, c i • f i) = 0 → c = 0)
    (hs : ∀ ab, ab ∈ s ↔ ∃ c : κ → ZMod 2, ∑ i, c i • f i = ab) (d : ℕ) :
    (s.filter fun ab ↦ pauliSymplecticWeight ab.1 ab.2 = d).card = ((Finset.univ :
      Finset (κ → ZMod 2)).filter fun c ↦ let ab := ∑ i, c i • f i;
        pauliSymplecticWeight ab.1 ab.2 = d).card := by
  classical
  refine (Finset.card_bij (fun (c : κ → ZMod 2) _ ↦ ∑ i, c i • f i)
    (fun c hc ↦ Finset.mem_filter.mpr ⟨(hs _).mpr ⟨c, rfl⟩, (Finset.mem_filter.mp hc).2⟩)
    (fun _ _ _ _ h ↦ sum_smul_inj hli h) fun ab hab ↦ ?_).symm
  obtain ⟨c, hc⟩ := (hs ab).mp (Finset.mem_filter.mp hab).1
  exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [hc]; exact (Finset.mem_filter.mp hab).2⟩, hc⟩

/-- Fast `Fin r → ZMod 2` cardinality reduction for filtered `signedPauliFinset`. -/
theorem card_filter_signedPauliFinset_closure {σ : Type*} [Fintype σ] [DecidableEq σ] {r : ℕ}
    {g : Fin r → Matrix.pauliGroup σ} (hcomm : ∀ i j, Commute (g i) (g j))
    (hsq : ∀ i, (g i).1.1 ^ 2 = 1)
    (hli : ∀ c : Fin r → ZMod 2, (∑ i, c i • Matrix.pauliSymplecticRepr (g i)) = 0 → c = 0)
    (d : ℕ) :
    ((signedPauliFinset (Subgroup.closure (Set.range fun i ↦ (g i).1))).filter fun ab ↦
        pauliSymplecticWeight ab.1 ab.2 = d).card =
      ((Finset.univ : Finset (Fin r → ZMod 2)).filter fun c ↦
        let ab := ∑ i, c i • Matrix.pauliSymplecticRepr (g i)
        pauliSymplecticWeight ab.1 ab.2 = d).card := card_filter_symp_of_span _ _ hli
  (fun ab ↦ mem_signedPauliFinset.trans (isSignedPauliMem_closure_iff hcomm hsq hli ab.1 ab.2)) d

/-- Fast `Fin m → ZMod 2` cardinality reduction for filtered `normalizerSympFinset`. -/
theorem card_filter_normalizerSympFinset_closure {σ : Type*} [Fintype σ] [DecidableEq σ] {r m : ℕ}
    {g : Fin r → Matrix.pauliGroup σ} (hcomm : ∀ i j, Commute (g i) (g j))
    (hsq : ∀ i, (g i).1.1 ^ 2 = 1)
    (hli : ∀ c : Fin r → ZMod 2, (∑ i, c i • Matrix.pauliSymplecticRepr (g i)) = 0 → c = 0)
    {L : Fin m → Matrix.pauliGroup σ} (hL_orth : ∀ (j : Fin m) (i : Fin r), symplecticPairing
      (Matrix.pauliSymplecticRepr (L j)).1 (Matrix.pauliSymplecticRepr (L j)).2
      (Matrix.pauliSymplecticRepr (g i)).1 (Matrix.pauliSymplecticRepr (g i)).2 = 0)
    (hL_li : ∀ c : Fin m → ZMod 2, (∑ j, c j • Matrix.pauliSymplecticRepr (L j)) = 0 → c = 0)
    (hm : m + r = 2 * Fintype.card σ) (d : ℕ) :
    ((normalizerSympFinset (Subgroup.closure (Set.range fun i ↦ (g i).1))).filter fun ab ↦
        pauliSymplecticWeight ab.1 ab.2 = d).card =
      ((Finset.univ : Finset (Fin m → ZMod 2)).filter fun c ↦
        let ab := ∑ j, c j • Matrix.pauliSymplecticRepr (L j)
        pauliSymplecticWeight ab.1 ab.2 = d).card := card_filter_symp_of_span _ _ hL_li
  (fun ab ↦ mem_normalizerSympFinset.trans
    (normalizerSympMem_closure_eq_span hcomm hsq hli hL_orth hL_li hm ab.1 ab.2)) d

end GeneratorBasis

end Papers.arxiv_2211_02756
