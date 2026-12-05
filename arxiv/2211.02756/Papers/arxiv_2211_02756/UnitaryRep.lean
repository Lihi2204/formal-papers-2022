module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ChunJun Cao, Brad Lackey, "Quantum Weight
   Enumerators and Tensor Networks", arXiv:2211.02756, https://arxiv.org/abs/2211.02756, DOI:
   https://doi.org/10.1109/tit.2023.3340503. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02756.Defs

/-!
# Adjoint Unitary Representation on Tensor Enumerator Spaces

Formalizes the adjoint unitary representation `Λ(U)` (`\label{definition:unitary-representation}`)
from Sections 4 (`\label{section:vector}`, lines 354–356) and 5 (`\label{section:tensor}`, lines
550–563) of ChunJun Cao and Brad Lackey, *Quantum weight enumerators and tensor networks*
(`arXiv:2211.02756`, `enumerators_journal.tex`) under standard Lean
axioms:

* **Conjugation coefficients and basis expansions**: `star_conjCoeff_eq`,
  `conjCoeff_conjTranspose`, `unitary_conj_eq_sum_conjCoeff`,
  `unitary_mul_conj_eq_sum_star_conjCoeff`, `unitary_conj_conjTranspose_eq_sum`,
  `unitary_mul_conjTranspose_conj_eq_sum`.
* **Group-representation laws**: `conjCoeff_one`, `conjCoeff_mul`, `unitaryRep_one`,
  `unitaryRep_mul`, `unitaryRep_comp_conjTranspose`, `unitaryRep_conjTranspose_comp`.
* **Identity-preservation and orthogonality**: `conjCoeff_idIdx_right`, `conjCoeff_idIdx_left`,
  `sum_star_conjCoeff_mul_conjCoeff_right`, `sum_star_conjCoeff_mul_conjCoeff_left`.
* **Multi-site factorization**: `conjCoeff_piKronecker`, `tensorUnitaryRep_one`,
  `tensorUnitaryRep_mul`.

## Main declarations

* `Papers.«arxiv-2211.02756».star_conjCoeff_eq`,
  `Papers.«arxiv-2211.02756».conjCoeff_conjTranspose`,
  `Papers.«arxiv-2211.02756».unitaryRep_conjTranspose_apply`.
* `Papers.«arxiv-2211.02756».unitaryRep_one`, `Papers.«arxiv-2211.02756».unitaryRep_mul`,
  `Papers.«arxiv-2211.02756».sum_star_conjCoeff_mul_conjCoeff_right`,
  `Papers.«arxiv-2211.02756».sum_star_conjCoeff_mul_conjCoeff_left`.
* `Papers.«arxiv-2211.02756».conjCoeff_piKronecker`,
  `Papers.«arxiv-2211.02756».tensorUnitaryRep_one`,
  `Papers.«arxiv-2211.02756».tensorUnitaryRep_mul`.

## Source correspondence

* `enumerators_journal.tex`:
  * Section 4 (`\label{section:vector}`), lines 354–356.
  * Section 5 (`\label{section:tensor}`), Definition 5.3
    (`\label{definition:unitary-representation}`, lines 552–563).

## Formalization notes

None.
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_02756

open QuantumInformation

/-! ### Adjoint unitary representation `Λ(U)` -/

section UnitaryRepresentation

section SingleSite
variable {α ι : Type*} [Fintype α]

/-- Conjugate expansion coefficient formula:
`star (conjCoeff op U e g) = |α|⁻¹ * Tr((op g)ᴴ * (U * op e * Uᴴ))`. -/
theorem star_conjCoeff_eq (op : ι → Matrix α α ℂ) (U : Matrix α α ℂ) (e g : ι) :
    star (conjCoeff op U e g) =
      (Fintype.card α : ℂ)⁻¹ * ((op g)ᴴ * (U * op e * Uᴴ)).trace := by
  rw [conjCoeff_def, star_mul', star_inv₀, star_natCast, ← Matrix.trace_conjTranspose]
  congr 1
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Uᴴ]; simp only [Matrix.mul_assoc]

/-- Adjoint unitary swaps conjugation coefficients:
`conjCoeff op Uᴴ g e = star (conjCoeff op U e g)`. -/
theorem conjCoeff_conjTranspose (op : ι → Matrix α α ℂ) (U : Matrix α α ℂ) (g e : ι) :
    conjCoeff op Uᴴ g e = star (conjCoeff op U e g) := by
  rw [conjCoeff_def, Matrix.conjTranspose_conjTranspose, star_conjCoeff_eq]

/-- Entrywise formula for `unitaryRep op Uᴴ` matching Definition 5.3. -/
theorem unitaryRep_conjTranspose_apply {R : Type*} [Fintype ι] [CommSemiring R] [Algebra ℂ R]
    (op : ι → Matrix α α ℂ) (U : Matrix α α ℂ) (T : Matrix ι ι R) (g g' : ι) :
    unitaryRep op Uᴴ T g g' =
      ∑ e : ι, ∑ e' : ι, (conjCoeff op U g e * star (conjCoeff op U g' e')) • T e e' := by
  simp only [unitaryRep_apply, conjCoeff_conjTranspose, star_star]

variable [DecidableEq α] [Fintype ι]

private lemma unitary_mul_conjTranspose_self {U : Matrix α α ℂ}
    (hU : U ∈ Matrix.unitaryGroup α ℂ) : U * Uᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

private lemma unitary_conjTranspose_mul_self {U : Matrix α α ℂ}
    (hU : U ∈ Matrix.unitaryGroup α ℂ) : Uᴴ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

/-- Completeness expansion `Uᴴ * op e * U = ∑ g, conjCoeff op U g e • op g`. -/
theorem unitary_conj_eq_sum_conjCoeff {op : ι → Matrix α α ℂ} {idIdx : ι}
    (hB : IsUnitaryBasis op idIdx) (U : Matrix α α ℂ) (e : ι) :
    Uᴴ * op e * U = ∑ g : ι, conjCoeff op U g e • op g := by
  conv_lhs => rw [hB.matrix_eq_inv_card_smul_sum_trace (Uᴴ * op e * U)]
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul, conjCoeff_def]

/-- Forward conjugation expansion `U * op e * Uᴴ = ∑ g, star (conjCoeff op U e g) • op g`. -/
theorem unitary_mul_conj_eq_sum_star_conjCoeff {op : ι → Matrix α α ℂ} {idIdx : ι}
    (hB : IsUnitaryBasis op idIdx) (U : Matrix α α ℂ) (e : ι) :
    U * op e * Uᴴ = ∑ g : ι, star (conjCoeff op U e g) • op g := by
  have h := unitary_conj_eq_sum_conjCoeff hB Uᴴ e
  rw [Matrix.conjTranspose_conjTranspose] at h; simp_rw [conjCoeff_conjTranspose] at h; exact h

/-- Conjugated adjoint expansion
`Uᴴ * (op e)ᴴ * U = ∑ g, star (conjCoeff op U g e) • (op g)ᴴ`. -/
theorem unitary_conj_conjTranspose_eq_sum {op : ι → Matrix α α ℂ} {idIdx : ι}
    (hB : IsUnitaryBasis op idIdx) (U : Matrix α α ℂ) (e : ι) :
    Uᴴ * (op e)ᴴ * U = ∑ g : ι, star (conjCoeff op U g e) • (op g)ᴴ := by
  have h := congrArg Matrix.conjTranspose (unitary_conj_eq_sum_conjCoeff hB U e)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.mul_assoc] at h
  simpa only [Matrix.mul_assoc] using h

/-- Forward conjugated adjoint expansion
`U * (op e)ᴴ * Uᴴ = ∑ g, conjCoeff op U e g • (op g)ᴴ`. -/
theorem unitary_mul_conjTranspose_conj_eq_sum {op : ι → Matrix α α ℂ} {idIdx : ι}
    (hB : IsUnitaryBasis op idIdx) (U : Matrix α α ℂ) (e : ι) :
    U * (op e)ᴴ * Uᴴ = ∑ g : ι, conjCoeff op U e g • (op g)ᴴ := by
  have h := unitary_conj_conjTranspose_eq_sum hB Uᴴ e
  rw [Matrix.conjTranspose_conjTranspose] at h; simp_rw [conjCoeff_conjTranspose, star_star] at h
  exact h

/-- Identity matrix has Kronecker-delta conjugation coefficients. -/
theorem conjCoeff_one [DecidableEq ι] {op : ι → Matrix α α ℂ} {idIdx : ι}
    (hB : IsUnitaryBasis op idIdx) (g e : ι) :
    conjCoeff op 1 g e = if g = e then 1 else 0 := by
  rw [conjCoeff_def, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    hB.trace_conjTranspose_mul_ite]
  split_ifs; exacts [inv_mul_cancel₀ hB.card_carrier_ne_zero, mul_zero _]

/-- Composition law: `conjCoeff op (U * V) g e = ∑ h, conjCoeff op V g h * conjCoeff op U h e`. -/
theorem conjCoeff_mul {op : ι → Matrix α α ℂ} {idIdx : ι}
    (hB : IsUnitaryBasis op idIdx) (U V : Matrix α α ℂ) (g e : ι) :
    conjCoeff op (U * V) g e = ∑ h : ι, conjCoeff op V g h * conjCoeff op U h e := by
  rw [conjCoeff_def, Matrix.conjTranspose_mul,
    show (op g)ᴴ * (Vᴴ * Uᴴ * op e * (U * V)) = (op g)ᴴ * (Vᴴ * (Uᴴ * op e * U) * V) by
      simp only [Matrix.mul_assoc],
    unitary_conj_eq_sum_conjCoeff hB U e, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.trace_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      conjCoeff_def, conjCoeff_def]; ring

/-- `unitaryRep op 1 = LinearMap.id` for any unitary basis. -/
theorem unitaryRep_one {R : Type*} [CommSemiring R] [Algebra ℂ R]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx) :
    unitaryRep (R := R) op 1 = LinearMap.id := by
  classical
  refine LinearMap.ext fun _ ↦ Matrix.ext fun g g' ↦ ?_
  simp only [unitaryRep_apply, LinearMap.id_apply, conjCoeff_one hB, apply_ite star, star_one,
    star_zero]
  rw [Finset.sum_eq_single g]
  · rw [Finset.sum_eq_single g'] <;> simp +contextual [eq_comm]
  · intro _ _ he; simp [he]
  · intro hg; exact absurd (Finset.mem_univ g) hg

/-- Multiplicativity: `unitaryRep op (U * V) = (unitaryRep op U).comp (unitaryRep op V)`. -/
theorem unitaryRep_mul {R : Type*} [CommSemiring R] [Algebra ℂ R]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx) (U V : Matrix α α ℂ) :
    unitaryRep (R := R) op (U * V) = (unitaryRep op U).comp (unitaryRep op V) := by
  refine LinearMap.ext fun _ ↦ Matrix.ext fun g g' ↦ ?_
  simp only [LinearMap.comp_apply, unitaryRep_apply, Finset.smul_sum, smul_smul]
  conv_rhs =>
    arg 2; ext a; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext e; arg 2; ext a; rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext e; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun e' _ ↦ ?_
  rw [show star (conjCoeff op (U * V) e g) * conjCoeff op (U * V) e' g' =
      ∑ a : ι, ∑ b : ι, (star (conjCoeff op U a g) * conjCoeff op U b g' *
        (star (conjCoeff op V e a) * conjCoeff op V e' b)) by
      simp_rw [conjCoeff_mul hB, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  simp only [Finset.sum_smul]

/-- Right inverse of `unitaryRep`: `(unitaryRep op U).comp (unitaryRep op Uᴴ) = LinearMap.id`. -/
theorem unitaryRep_comp_conjTranspose {R : Type*} [CommSemiring R] [Algebra ℂ R]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    (unitaryRep (R := R) op U).comp (unitaryRep op Uᴴ) = LinearMap.id := by
  rw [← unitaryRep_mul hB, unitary_mul_conjTranspose_self hU, unitaryRep_one hB]

/-- Left inverse of `unitaryRep`: `(unitaryRep op Uᴴ).comp (unitaryRep op U) = LinearMap.id`. -/
theorem unitaryRep_conjTranspose_comp {R : Type*} [CommSemiring R] [Algebra ℂ R]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    (unitaryRep (R := R) op Uᴴ).comp (unitaryRep op U) = LinearMap.id := by
  rw [← unitaryRep_mul hB, unitary_conjTranspose_mul_self hU, unitaryRep_one hB]

/-- Unitary conjugation preserves the identity index `idIdx` on the right. -/
theorem conjCoeff_idIdx_right [DecidableEq ι] {op : ι → Matrix α α ℂ} {idIdx : ι}
    (hB : IsUnitaryBasis op idIdx) {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ)
    (g : ι) : conjCoeff op U g idIdx = if g = idIdx then 1 else 0 := by
  rw [conjCoeff_def, hB.op_idIdx, Matrix.mul_one, unitary_conjTranspose_mul_self hU,
    ← hB.op_idIdx, hB.trace_conjTranspose_mul_ite]
  split_ifs; exacts [inv_mul_cancel₀ hB.card_carrier_ne_zero, mul_zero _]

/-- Unitary conjugation preserves the identity index `idIdx` on the left. -/
theorem conjCoeff_idIdx_left [DecidableEq ι] {op : ι → Matrix α α ℂ} {idIdx : ι}
    (hB : IsUnitaryBasis op idIdx) {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ)
    (e : ι) : conjCoeff op U idIdx e = if e = idIdx then 1 else 0 := by
  rw [conjCoeff_def, hB.op_idIdx, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.trace_mul_comm (Uᴴ * op e) U, ← Matrix.mul_assoc, unitary_mul_conjTranspose_self hU,
    Matrix.one_mul]
  split_ifs with he
  · subst he; rw [hB.trace_op_idIdx, inv_mul_cancel₀ hB.card_carrier_ne_zero]
  · rw [hB.trace_op_eq_zero_of_ne he, mul_zero]

/-- Column orthogonality: `∑ h, star (conjCoeff op U f h) * conjCoeff op U f' h = δ_{f,f'}`. -/
theorem sum_star_conjCoeff_mul_conjCoeff_right [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) (f f' : ι) :
    ∑ h : ι, star (conjCoeff op U f h) * conjCoeff op U f' h = if f = f' then 1 else 0 := by
  have h1 : conjCoeff op (Uᴴ * U) f' f =
      ∑ h : ι, conjCoeff op U f' h * star (conjCoeff op U f h) := by
    rw [conjCoeff_mul hB]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [conjCoeff_conjTranspose]
  rw [unitary_conjTranspose_mul_self hU, conjCoeff_one hB] at h1
  simp_rw [mul_comm (conjCoeff op U f' _) (star (conjCoeff op U f _))] at h1
  simpa [eq_comm] using h1.symm

/-- Row orthogonality: `∑ h, star (conjCoeff op U h g) * conjCoeff op U h g' = δ_{g,g'}`. -/
theorem sum_star_conjCoeff_mul_conjCoeff_left [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) (g g' : ι) :
    ∑ h : ι, star (conjCoeff op U h g) * conjCoeff op U h g' = if g = g' then 1 else 0 := by
  have h1 : conjCoeff op (U * Uᴴ) g g' =
      ∑ h : ι, star (conjCoeff op U h g) * conjCoeff op U h g' := by
    rw [conjCoeff_mul hB]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [conjCoeff_conjTranspose]
  rw [unitary_mul_conjTranspose_self hU, conjCoeff_one hB] at h1; exact h1.symm

end SingleSite

section MultiSite
variable {κ α ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype α]

/-- Factorization of `conjCoeff` for `Matrix.piKronecker U` across sites `κ`. -/
theorem conjCoeff_piKronecker (op : ι → Matrix α α ℂ) (U : κ → Matrix α α ℂ) (g e : κ → ι) :
    conjCoeff (multiOp op) (Matrix.piKronecker U) g e =
      ∏ s : κ, conjCoeff op (U s) (g s) (e s) := by
  have hcard : (Fintype.card (κ → α) : ℂ)⁻¹ = ∏ _s : κ, (Fintype.card α : ℂ)⁻¹ := by
    rw [Fintype.card_fun, Nat.cast_pow, ← inv_pow, Finset.prod_const, Finset.card_univ]
  rw [conjCoeff_def, multiOp_conjTranspose, multiOp_def, Matrix.piKronecker_conjTranspose,
    Matrix.piKronecker_mul, Matrix.piKronecker_mul, Matrix.piKronecker_mul,
    Matrix.trace_piKronecker, hcard, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp only [conjCoeff_def, Matrix.mul_assoc]

/-- Identity law for `tensorUnitaryRep`. -/
theorem tensorUnitaryRep_one {R : Type*} [DecidableEq α] [Fintype ι] [CommSemiring R]
    [Algebra ℂ R] {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx) :
    tensorUnitaryRep (R := R) (κ := κ) op 1 = LinearMap.id := by
  rw [tensorUnitaryRep_def]; exact unitaryRep_one (isUnitaryBasis_multiOp hB)

/-- Multiplicativity law for `tensorUnitaryRep`. -/
theorem tensorUnitaryRep_mul {R : Type*} [DecidableEq α] [Fintype ι] [CommSemiring R]
    [Algebra ℂ R] {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (Umat Vmat : Matrix (κ → α) (κ → α) ℂ) :
    tensorUnitaryRep (R := R) (κ := κ) op (Umat * Vmat) =
      (tensorUnitaryRep (R := R) op Umat).comp (tensorUnitaryRep (R := R) op Vmat) := by
  simp only [tensorUnitaryRep_def]; exact unitaryRep_mul (isUnitaryBasis_multiOp hB) Umat Vmat

end MultiSite

end UnitaryRepresentation

end Papers.arxiv_2211_02756
