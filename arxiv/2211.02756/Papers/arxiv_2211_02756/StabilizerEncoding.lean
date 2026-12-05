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

public import Papers.arxiv_2211_02756.StabilizerCodes
public import Papers.arxiv_2211_02756.RankOneEnumerators
public import Papers.arxiv_2211_02756.MacWilliamsInvariants
public import Papers.arxiv_2211_02756.DihedralInvariants

import Mathlib.Tactic.Ring

/-!
# Choi Encoding Tensors, Theorem 3.2, and Section 3 Invariant Rings

Formalizes Definition 3.1, Theorem 3.2 (`\label{thm:scalar-enumerator-encoded}`), and the
MacWilliams and `D_6` invariant-ring membership theorems of Section 3 (`\label{section:scalar}`,
lines 262–318) of ChunJun Cao and Brad Lackey, *Quantum weight enumerators and tensor networks*
(`arXiv:2211.02756`, `enumerators_journal.tex`) under standard Lean
axioms.

## Main declarations

* **Choi encoding & Theorem 3.2**: `Papers.«arxiv-2211.02756».choiEncodingState`,
  `Papers.«arxiv-2211.02756».optionEquivSumUnit`,
  `Papers.«arxiv-2211.02756».choiEncodingStateOption`, `Papers.«arxiv-2211.02756».optionPiEquiv`,
  `Papers.«arxiv-2211.02756».pauliHermSingleUnitary`,
  `Papers.«arxiv-2211.02756».optionKronUnitary`, `Papers.«arxiv-2211.02756».ybarUnitary`,
  `Papers.«arxiv-2211.02756».encodingStabilizer`,
  `Papers.«arxiv-2211.02756».mem_encodingStabilizer_iff`,
  `Papers.«arxiv-2211.02756».isStabilizerSubgroup_encodingStabilizer`,
  `Papers.«arxiv-2211.02756».natCard_encodingStabilizer`,
  `Papers.«arxiv-2211.02756».finrank_stabilizerCodespace_encodingStabilizer`,
  `Papers.«arxiv-2211.02756».stabilizerProjector_eq_inv_smul_ketBra`,
  `Papers.«arxiv-2211.02756».choiEncodingStateOption_mem_stabilizerCodespace`,
  `Papers.«arxiv-2211.02756».stabilizerProjector_encodingStabilizer_eq_ketBra`,
  `Papers.«arxiv-2211.02756».scalarWeightA_encodingStabilizer_zero`,
  `Papers.«arxiv-2211.02756».scalarWeightA_encodingStabilizer_succ`,
  `Papers.«arxiv-2211.02756».scalarWeightA_ketBra_encodingStabilizer_succ`,
  `Papers.«arxiv-2211.02756».stabilizerMinDist_eq_sInf_encoding`.
* **Invariant rings**:
  `Papers.«arxiv-2211.02756».homScalarEnumA_ketBra_mem_macWilliamsInvariantSubalgebra`,
  `Papers.«arxiv-2211.02756».homScalarEnumA_ketBra_mem_adjoin`,
  `Papers.«arxiv-2211.02756».homScalarEnumA_ketBra_mem_adjoin_two`,
  `Papers.«arxiv-2211.02756».signedPauliFinset_eq_normalizerSympFinset_of_finrank_eq_one`,
  `Papers.«arxiv-2211.02756».normalizerSympMem_iff_isSignedPauliMem_of_finrank_eq_one`,
  `Papers.«arxiv-2211.02756».homScalarEnumA_evenStabilizer_mem_d6InvariantSubalgebra`,
  `Papers.«arxiv-2211.02756».homScalarEnumA_evenStabilizer_mem_adjoin`.

## Source correspondence

* `enumerators_journal.tex`, Section 3 (`\label{section:scalar}`),
  lines 262–318.

## Formalization notes

* Theorem 3.2 (`\label{thm:scalar-enumerator-encoded}`, lines 269–271) holds for the trace-1
  stabilizer projector `stabilizerProjFin2 (encodingStabilizer S Xbar Zbar)`; the unnormalized Choi
  outer product `|T_C⟩⟨T_C|` (trace 2) scales weights by `4`
  (`scalarWeightA_ketBra_encodingStabilizer_succ`).
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_02756

open QuantumInformation QuantumCode

/-! ### Private algebraic helpers -/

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

private lemma unitary_pow_val_add {α : Type*} [Monoid α] {g : α} (hg : g ^ 2 = 1)
    (x y : ZMod 2) : g ^ (x + y).val = g ^ x.val * g ^ y.val := by
  have hg' : g * g = 1 := by simpa [sq] using hg
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
    simp [zmod2_val_one, zmod2_11, hg']

private lemma unitary_mul_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) : U.1 * U.1ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2

private lemma unitary_hermitian_sq {σ : Type*} [Fintype σ] [DecidableEq σ]
    {U : Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hU : U.1.IsHermitian) : U.1 * U.1 = 1 := by
  simpa [hU.eq] using unitary_mul_conjTranspose U

/-! ### 1. Definition 3.1 (Choi encoding state) and Theorem 3.2 -/

section EncodingTensor

/-- Unnormalized Choi encoding state `|T_C⟩ = ∑_{x ∈ 𝔽₂^k} U(|x⟩ ⊗ |0⟩) ⊗ |x⟩` (Def 3.2). -/
def choiEncodingState {σ σ_L σ_A : Type*} (U : Matrix (σ → ZMod 2) (σ_L ⊕ σ_A → ZMod 2) ℂ) :
    (σ ⊕ σ_L → ZMod 2) → ℂ := fun z ↦ U (z ∘ Sum.inl) (Sum.elim (z ∘ Sum.inr) (fun _ ↦ 0))

theorem choiEncodingState_def {σ σ_L σ_A : Type*} (U : Matrix (σ → ZMod 2) (σ_L ⊕ σ_A → ZMod 2) ℂ)
    : choiEncodingState U = fun z ↦ U (z ∘ Sum.inl) (Sum.elim (z ∘ Sum.inr) (fun _ ↦ 0)) := by rfl

@[simp, grind =] theorem choiEncodingState_apply {σ σ_L σ_A : Type*} (U : Matrix (σ → ZMod 2) (σ_L
    ⊕ σ_A → ZMod 2) ℂ) (z : σ ⊕ σ_L → ZMod 2) : choiEncodingState U z = U (z ∘ Sum.inl) (Sum.elim
    (z ∘ Sum.inr) (fun _ ↦ 0)) := by rfl

theorem choiEncodingState_eq_sum_ket {σ σ_L σ_A : Type*} [Fintype σ_L] [DecidableEq σ_L] [Fintype
    σ_A] [DecidableEq σ_A] (U : Matrix (σ → ZMod 2) (σ_L ⊕ σ_A → ZMod 2) ℂ) (z : σ ⊕ σ_L → ZMod 2)
    : choiEncodingState U z = ∑ x : σ_L → ZMod 2, (U *ᵥ Pi.single (Sum.elim x (fun _ ↦ 0)) (1 :
    ℂ)) (z ∘ Sum.inl) * (Pi.single x (1 : ℂ) : (σ_L → ZMod 2) → ℂ) (z ∘ Sum.inr) := by
  classical rw [Finset.sum_eq_single_of_mem (z ∘ Sum.inr) (Finset.mem_univ _)]
  · simp [Matrix.mulVec_single]
  · intro _ _ hx; rw [Pi.single_eq_of_ne hx.symm, mul_zero]

theorem sum_star_mul_choiEncodingState {σ σ_L σ_A : Type*} [Fintype σ] [DecidableEq σ] [Fintype
    σ_L] [DecidableEq σ_L] [Fintype σ_A] {U : Matrix (σ → ZMod 2) (σ_L ⊕ σ_A → ZMod 2) ℂ} (hU : Uᴴ
    * U = 1) : ∑ z : σ ⊕ σ_L → ZMod 2, star (choiEncodingState U z) * choiEncodingState U z = ((2
    ^ Fintype.card σ_L : ℕ) : ℂ) := by
  classical rw [← Equiv.sum_comp (sumPiEquiv σ σ_L (ZMod 2)).symm, Fintype.sum_prod_type,
    Finset.sum_comm]
  have hcol (x : σ_L → ZMod 2) : ∑ y : σ → ZMod 2,
      star (U y (Sum.elim x fun _ ↦ 0)) * U y (Sum.elim x fun _ ↦ 0) = 1 := by
    simpa [Matrix.mul_apply] using congr_fun₂ hU (Sum.elim x fun _ ↦ 0) (Sum.elim x fun _ ↦ 0)
  simp_rw [sumPiEquiv_symm_apply, choiEncodingState_apply, Function.comp_def, Sum.elim_inl,
    Sum.elim_inr, hcol]; simp [ZMod.card]

/-- Equivalence `Option σ ≃ σ ⊕ Unit` putting the auxiliary logical qubit at `none`. -/
def optionEquivSumUnit (σ : Type*) : Option σ ≃ σ ⊕ Unit where
  toFun | some s => Sum.inl s | none => Sum.inr ()
  invFun | Sum.inl s => some s | Sum.inr _ => none
  left_inv o := by cases o <;> rfl
  right_inv s := by rcases s with _ | ⟨⟩ <;> rfl

@[simp, grind =] theorem optionEquivSumUnit_some {σ : Type*} (s : σ) : optionEquivSumUnit σ (some
    s) = Sum.inl s := by rfl

@[simp, grind =] theorem optionEquivSumUnit_none {σ : Type*} : optionEquivSumUnit σ none = Sum.inr
    () := by rfl

@[simp, grind =] theorem optionEquivSumUnit_symm_inl {σ : Type*} (s : σ) : (optionEquivSumUnit
    σ).symm (Sum.inl s) = some s := by rfl

@[simp, grind =] theorem optionEquivSumUnit_symm_inr {σ : Type*} (u : Unit) : (optionEquivSumUnit
    σ).symm (Sum.inr u) = none := by rfl

/-- Choi encoding state reindexed onto `Option σ → ZMod 2` (auxiliary qubit at `none`). -/
def choiEncodingStateOption {σ σ_A : Type*} (U : Matrix (σ → ZMod 2) (Unit ⊕ σ_A → ZMod 2) ℂ) :
    (Option σ → ZMod 2) → ℂ := fun z ↦ choiEncodingState U (z ∘ (optionEquivSumUnit σ).symm)

theorem choiEncodingStateOption_def {σ σ_A : Type*} (U : Matrix (σ → ZMod 2) (Unit ⊕ σ_A → ZMod 2)
    ℂ) : choiEncodingStateOption U = fun z ↦ choiEncodingState U (z ∘ (optionEquivSumUnit σ).symm)
    := by rfl

@[simp, grind =] theorem choiEncodingStateOption_apply {σ σ_A : Type*} (U : Matrix (σ → ZMod 2)
    (Unit ⊕ σ_A → ZMod 2) ℂ) (z : Option σ → ZMod 2) : choiEncodingStateOption U z = U (z ∘ some)
    (Sum.elim (fun _ ↦ z none) (fun _ ↦ 0)) := by rfl

/-- Canonical bijection `(Option σ → α) ≃ (σ → α) × α`. -/
def optionPiEquiv (σ α : Type*) : (Option σ → α) ≃ (σ → α) × α where
  toFun f := (fun s ↦ f (some s), f none)
  invFun p o := Option.elim o p.2 p.1
  left_inv f := funext fun o ↦ by cases o <;> rfl
  right_inv _ := rfl

@[simp, grind =] theorem optionPiEquiv_apply {σ α : Type*} (f : Option σ → α) : optionPiEquiv σ α
    f = (fun s ↦ f (some s), f none) := by rfl

@[simp, grind =] theorem optionPiEquiv_symm_apply {σ α : Type*} (p : (σ → α) × α) (o : Option σ) :
    (optionPiEquiv σ α).symm p o = Option.elim o p.2 p.1 := by rfl

/-- Single-qubit Hermitian Pauli matrix `Matrix.pauliHermSingle u v` as a unitary matrix. -/
def pauliHermSingleUnitary (u v : ZMod 2) : Matrix.unitaryGroup (ZMod 2) ℂ :=
  ⟨Matrix.pauliHermSingle u v, Matrix.mem_unitaryGroup_iff.mpr <| by
    rw [Matrix.star_eq_conjTranspose, (isHermitian_pauliHermSingle u v).eq,
      Matrix.pauliHermSingle_mul_self]⟩

@[simp, grind =] theorem coe_pauliHermSingleUnitary (u v : ZMod 2) : (pauliHermSingleUnitary u v :
    Matrix (ZMod 2) (ZMod 2) ℂ) = Matrix.pauliHermSingle u v := by rfl

@[simp] theorem pauliHermSingleUnitary_zero_zero : pauliHermSingleUnitary 0 0 = 1 :=
  Subtype.ext (Matrix.pauliHermSingle_zero_zero.trans Matrix.pauliI_eq_one)

@[simp] theorem pauliHermSingleUnitary_sq (u v : ZMod 2) : pauliHermSingleUnitary u v ^ 2 = 1 :=
  Subtype.ext <| by rw [sq, Submonoid.coe_mul]; exact Matrix.pauliHermSingle_mul_self u v

private lemma optionKron_one_one_mat (σ : Type*) [Fintype σ] :
    ((1 : Matrix (σ → ZMod 2) (σ → ZMod 2) ℂ) ⊗ₖ (1 : Matrix (ZMod 2) (ZMod 2) ℂ)).submatrix
      (optionPiEquiv σ (ZMod 2)) (optionPiEquiv σ (ZMod 2)) = 1 := by
  ext y x; simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    optionPiEquiv_apply]; split_ifs <;> simp_all [funext_iff, Option.forall]

/-- Tensor product `U ⊗ V` on `Option σ → ZMod 2` with `V` acting on `none`. -/
def optionKronUnitary {σ : Type*} [Fintype σ] [DecidableEq σ] (U : Matrix.unitaryGroup (σ → ZMod
    2) ℂ) (V : Matrix.unitaryGroup (ZMod 2) ℂ) : Matrix.unitaryGroup (Option σ → ZMod 2) ℂ :=
  ⟨(U.1 ⊗ₖ V.1).submatrix (optionPiEquiv σ (ZMod 2)) (optionPiEquiv σ (ZMod 2)),
    Matrix.mem_unitaryGroup_iff.mpr <| by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
        Matrix.conjTranspose_kronecker, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
        unitary_mul_conjTranspose U, unitary_mul_conjTranspose V, optionKron_one_one_mat]⟩

theorem optionKronUnitary_def {σ : Type*} [Fintype σ] [DecidableEq σ] (U : Matrix.unitaryGroup (σ
    → ZMod 2) ℂ) (V : Matrix.unitaryGroup (ZMod 2) ℂ) : (optionKronUnitary U V : Matrix (Option σ
    → ZMod 2) (Option σ → ZMod 2) ℂ) = (U.1 ⊗ₖ V.1).submatrix (optionPiEquiv σ (ZMod 2))
    (optionPiEquiv σ (ZMod 2)) := by rfl

@[simp, grind =] theorem optionKronUnitary_apply {σ : Type*} [Fintype σ] [DecidableEq σ] (U :
    Matrix.unitaryGroup (σ → ZMod 2) ℂ) (V : Matrix.unitaryGroup (ZMod 2) ℂ) (y x : Option σ →
    ZMod 2) : (optionKronUnitary U V : Matrix (Option σ → ZMod 2) (Option σ → ZMod 2) ℂ) y x = U.1
    (y ∘ some) (x ∘ some) * V.1 (y none) (x none) := by rfl

@[simp] theorem optionKronUnitary_mul {σ : Type*} [Fintype σ] [DecidableEq σ] (U₁ U₂ :
    Matrix.unitaryGroup (σ → ZMod 2) ℂ) (V₁ V₂ : Matrix.unitaryGroup (ZMod 2) ℂ) :
    optionKronUnitary U₁ V₁ * optionKronUnitary U₂ V₂ = optionKronUnitary (U₁ * U₂) (V₁ * V₂) :=
  Subtype.ext <| by rw [Submonoid.coe_mul, optionKronUnitary_def, optionKronUnitary_def,
    optionKronUnitary_def, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]; rfl

@[simp] theorem optionKronUnitary_one_one {σ : Type*} [Fintype σ] [DecidableEq σ] :
    optionKronUnitary (1 : Matrix.unitaryGroup (σ → ZMod 2) ℂ) 1 = 1 :=
  Subtype.ext (optionKron_one_one_mat σ)

private lemma optionKronUnitary_pauliOp_eq {σ : Type*} [Fintype σ] [DecidableEq σ]
    {U : Matrix.unitaryGroup (σ → ZMod 2) ℂ} {r : ZMod 4} {a b : σ → ZMod 2}
    (hmat : U.1 = (Complex.I ^ r.val) • Matrix.pauliOp a b) (u v : ZMod 2) :
    (optionKronUnitary U (pauliHermSingleUnitary u v) :
        Matrix (Option σ → ZMod 2) (Option σ → ZMod 2) ℂ) =
      (Complex.I ^ (r + ((u * v).val : ZMod 4)).val) •
        Matrix.pauliOp (fun o ↦ Option.elim o u a) (fun o ↦ Option.elim o v b) := by
  ext y x
  have hphs : Matrix.pauliHermSingle u v =
      (Complex.I ^ (u * v).val) • Matrix.weylHeisenberg u v := Matrix.ext fun _ _ ↦ by
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
      simp [Matrix.weylHeisenberg_apply, Matrix.rootOfUnity_zmod_two, zmod2_val_one]
  simp only [optionKronUnitary_apply, hmat, Matrix.smul_apply, smul_eq_mul,
    coe_pauliHermSingleUnitary, hphs, Matrix.pauliOp_def, Matrix.piKronecker_apply,
    Fintype.prod_option, Option.elim_none, Option.elim_some, Function.comp_def]
  conv_rhs => rw [← complex_I_pow_val_add, ← complex_I_pow_nat_eq_zmod4]
  ring

theorem optionKronUnitary_mem_pauliGroup {σ : Type*} [Fintype σ] [DecidableEq σ] {U :
    Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hU : U ∈ Matrix.pauliGroup σ) (u v : ZMod 2) :
    optionKronUnitary U (pauliHermSingleUnitary u v) ∈ Matrix.pauliGroup (Option σ) :=
  let ⟨r, _, _, h⟩ := Matrix.mem_pauliGroup_iff.mp hU
  Matrix.mem_pauliGroup_iff.mpr
    ⟨r + ((u * v).val : ZMod 4), _, _, optionKronUnitary_pauliOp_eq h u v⟩

theorem pauliSymplecticRepr_optionKronUnitary_of_mem {σ : Type*} [Fintype σ] [DecidableEq σ] {U :
    Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hU : U ∈ Matrix.pauliGroup σ) (u v : ZMod 2) (hmem :
    optionKronUnitary U (pauliHermSingleUnitary u v) ∈ Matrix.pauliGroup (Option σ)) :
    Matrix.pauliSymplecticRepr ⟨optionKronUnitary U (pauliHermSingleUnitary u v), hmem⟩ = (fun o ↦
    Option.elim o u (Matrix.pauliSymplecticRepr ⟨U, hU⟩).1, fun o ↦ Option.elim o v
    (Matrix.pauliSymplecticRepr ⟨U, hU⟩).2) :=
  (Matrix.pauliSymplecticRepr_eq_iff _ _ _).mpr ⟨Matrix.pauliPhase ⟨U, hU⟩ +
    ((u * v).val : ZMod 4), optionKronUnitary_pauliOp_eq
      (Matrix.pauliGroup_coe_eq_phase_smul_pauliOp ⟨U, hU⟩) u v⟩

@[simp] theorem pauliSymplecticRepr_optionKronUnitary {σ : Type*} [Fintype σ] [DecidableEq σ] {U :
    Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hU : U ∈ Matrix.pauliGroup σ) (u v : ZMod 2) :
    Matrix.pauliSymplecticRepr ⟨optionKronUnitary U (pauliHermSingleUnitary u v),
    optionKronUnitary_mem_pauliGroup hU u v⟩ = (fun o ↦ Option.elim o u
    (Matrix.pauliSymplecticRepr ⟨U, hU⟩).1, fun o ↦ Option.elim o v (Matrix.pauliSymplecticRepr
    ⟨U, hU⟩).2) :=
  pauliSymplecticRepr_optionKronUnitary_of_mem hU u v _

private lemma optionKronUnitary_injOn {σ : Type*} [Fintype σ] [DecidableEq σ] (u v : ZMod 2)
    {U₁ U₂ : Matrix.unitaryGroup (σ → ZMod 2) ℂ} (h : optionKronUnitary U₁
      (pauliHermSingleUnitary u v) = optionKronUnitary U₂ (pauliHermSingleUnitary u v)) :
    U₁ = U₂ := by
  have ⟨r, c, hrc⟩ : ∃ r c : ZMod 2, Matrix.pauliHermSingle u v r c ≠ 0 := by
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
      [exact ⟨0, 0, by simp⟩; exact ⟨0, 0, by simp⟩; exact ⟨0, 1, by simp [zmod2_11]⟩;
       exact ⟨1, 0, by simp [Complex.I_ne_zero]⟩]
  refine Subtype.ext (Matrix.ext fun y x ↦ mul_right_cancel₀ hrc ?_)
  simpa [optionKronUnitary_apply, Function.comp_def] using
    congr_fun₂ (congrArg Subtype.val h) (fun o ↦ Option.elim o r y) (fun o ↦ Option.elim o c x)

/-- Logical `Y`-operator `i • (Xbar * Zbar)` for anti-commuting Hermitian Paulis `Xbar, Zbar`. -/
def ybarUnitary {σ : Type*} [Fintype σ] [DecidableEq σ] (Xbar Zbar : Matrix.unitaryGroup (σ → ZMod
    2) ℂ) : Matrix.unitaryGroup (σ → ZMod 2) ℂ :=
  ⟨Complex.I • (Xbar.1 * Zbar.1), Matrix.mem_unitaryGroup_iff.mpr <| by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_I]
    simp only [mul_neg, Complex.I_mul_I, neg_neg, one_smul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Zbar.1, unitary_mul_conjTranspose Zbar, Matrix.one_mul,
      unitary_mul_conjTranspose Xbar]⟩

theorem ybarUnitary_def {σ : Type*} [Fintype σ] [DecidableEq σ] (Xbar Zbar : Matrix.unitaryGroup
    (σ → ZMod 2) ℂ) : (ybarUnitary Xbar Zbar : Matrix (σ → ZMod 2) (σ → ZMod 2) ℂ) = Complex.I •
    (Xbar.1 * Zbar.1) := by rfl

@[simp, grind =] theorem coe_ybarUnitary {σ : Type*} [Fintype σ] [DecidableEq σ] (Xbar Zbar :
    Matrix.unitaryGroup (σ → ZMod 2) ℂ) : (ybarUnitary Xbar Zbar : Matrix (σ → ZMod 2) (σ → ZMod
    2) ℂ) = Complex.I • (Xbar.1 * Zbar.1) := by rfl

theorem isHermitian_ybarUnitary {σ : Type*} [Fintype σ] [DecidableEq σ] {Xbar Zbar :
    Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hX : Xbar.1.IsHermitian) (hZ : Zbar.1.IsHermitian) (hXZ :
    Xbar.1 * Zbar.1 = -(Zbar.1 * Xbar.1)) : (ybarUnitary Xbar Zbar).1.IsHermitian := by
  rw [Matrix.IsHermitian, coe_ybarUnitary, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    hX.eq, hZ.eq, Complex.star_def, Complex.conj_I, ← neg_eq_iff_eq_neg.mpr hXZ, smul_neg,
    neg_smul, neg_neg]

private lemma ybarUnitary_eq_pauliPhase_mul {σ : Type*} [Fintype σ] [DecidableEq σ]
    (Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ) :
    ybarUnitary Xbar Zbar = Matrix.pauliPhaseUnitary σ 1 * Xbar * Zbar := Subtype.ext <| by
  simp only [Submonoid.coe_mul, coe_ybarUnitary]
  change _ = ((Complex.I ^ (1 : ZMod 4).val) • (1 : Matrix _ _ ℂ)) * _ * _
  rw [show (1 : ZMod 4).val = 1 by rfl]; simp

theorem ybarUnitary_mem_pauliGroup {σ : Type*} [Fintype σ] [DecidableEq σ]
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hX : Xbar ∈ Matrix.pauliGroup σ) (hZ : Zbar ∈ Matrix.pauliGroup σ) :
    ybarUnitary Xbar Zbar ∈ Matrix.pauliGroup σ := (ybarUnitary_eq_pauliPhase_mul Xbar Zbar) ▸
  mul_mem (mul_mem (Matrix.pauliPhaseUnitary_mem_pauliGroup 1) hX) hZ

@[simp] theorem pauliSymplecticRepr_ybarUnitary {σ : Type*} [Fintype σ] [DecidableEq σ] {Xbar Zbar
    : Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hX : Xbar ∈ Matrix.pauliGroup σ) (hZ : Zbar ∈
    Matrix.pauliGroup σ) : Matrix.pauliSymplecticRepr ⟨ybarUnitary Xbar Zbar,
    ybarUnitary_mem_pauliGroup hX hZ⟩ = Matrix.pauliSymplecticRepr ⟨Xbar, hX⟩ +
    Matrix.pauliSymplecticRepr ⟨Zbar, hZ⟩ := by
  rw [show (⟨ybarUnitary Xbar Zbar, ybarUnitary_mem_pauliGroup hX hZ⟩ : Matrix.pauliGroup σ) =
    ⟨Matrix.pauliPhaseUnitary σ 1, Matrix.pauliPhaseUnitary_mem_pauliGroup 1⟩ * ⟨Xbar, hX⟩ *
      ⟨Zbar, hZ⟩ from Subtype.ext <| Subtype.ext <|
    congrArg Subtype.val (ybarUnitary_eq_pauliPhase_mul Xbar Zbar),
    Matrix.pauliSymplecticRepr_mul, Matrix.pauliSymplecticRepr_mul,
    Matrix.pauliSymplecticRepr_pauliPhase]; ext <;> simp

/-- Stabilizer subgroup on `Option σ` for the encoding tensor `|T_C⟩` of a `[[n, 1]]` code. -/
def encodingStabilizer {σ : Type*} [Fintype σ] [DecidableEq σ] (S : Subgroup (Matrix.unitaryGroup
    (σ → ZMod 2) ℂ)) (Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ) : Subgroup
    (Matrix.unitaryGroup (Option σ → ZMod 2) ℂ) :=
  Subgroup.closure ((fun U ↦ optionKronUnitary U 1) '' (S : Set _) ∪
    {optionKronUnitary Xbar (pauliHermSingleUnitary 1 0),
     optionKronUnitary Zbar (pauliHermSingleUnitary 0 1)})

theorem encodingStabilizer_def {σ : Type*} [Fintype σ] [DecidableEq σ] (S : Subgroup
    (Matrix.unitaryGroup (σ → ZMod 2) ℂ)) (Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ) :
    encodingStabilizer S Xbar Zbar = Subgroup.closure ((fun U ↦ optionKronUnitary U 1) '' (S : Set
      _) ∪ {optionKronUnitary Xbar (pauliHermSingleUnitary 1 0),
        optionKronUnitary Zbar (pauliHermSingleUnitary 0 1)}) := by rfl

section EncPriv1

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

private def encCommHyp (S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ))
    (Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ) : Prop :=
  Xbar.1.IsHermitian ∧ Zbar.1.IsHermitian ∧ (∀ U ∈ S, Xbar * U = U * Xbar) ∧
    (∀ U ∈ S, Zbar * U = U * Zbar) ∧ Xbar.1 * Zbar.1 = -(Zbar.1 * Xbar.1)

private def encHyp (S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ))
    (Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ) : Prop :=
  Xbar ∈ Matrix.pauliGroup σ ∧ Zbar ∈ Matrix.pauliGroup σ ∧ encCommHyp S Xbar Zbar

private noncomputable def encCosetRep (Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ)
    (a b : ZMod 2) : Matrix.unitaryGroup (σ → ZMod 2) ℂ :=
  if a = 0 then (if b = 0 then 1 else Zbar)
  else (if b = 0 then Xbar else negOneUnitary σ * ybarUnitary Xbar Zbar)

private noncomputable def encQuad (Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ) (a b : ZMod 2)
    (U : Matrix.unitaryGroup (σ → ZMod 2) ℂ) : Matrix.unitaryGroup (Option σ → ZMod 2) ℂ :=
  optionKronUnitary (encCosetRep Xbar Zbar a b * U) (pauliHermSingleUnitary a b)

private lemma encCosetRep_mem_pauliGroup {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ) (a b : ZMod 2) :
    encCosetRep Xbar Zbar a b ∈ Matrix.pauliGroup σ := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [encCosetRep, one_mem, hXm, hZm,
      mul_mem (negOneUnitary_mem_pauliGroup σ) (ybarUnitary_mem_pauliGroup hXm hZm)]

private lemma encQuad_mem_pauliGroup {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ) (a b : ZMod 2)
    {U : Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hU : U ∈ Matrix.pauliGroup σ) :
    encQuad Xbar Zbar a b U ∈ Matrix.pauliGroup (Option σ) :=
  optionKronUnitary_mem_pauliGroup (mul_mem (encCosetRep_mem_pauliGroup hXm hZm a b) hU) a b

private lemma pauliSymplecticRepr_encQuad {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ) (a b : ZMod 2)
    {U : Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hU : U ∈ Matrix.pauliGroup σ)
    (hm : encQuad Xbar Zbar a b U ∈ Matrix.pauliGroup (Option σ)) :
    let ab := Matrix.pauliSymplecticRepr
      (⟨encCosetRep Xbar Zbar a b, encCosetRep_mem_pauliGroup hXm hZm a b⟩ * ⟨U, hU⟩)
    Matrix.pauliSymplecticRepr ⟨encQuad Xbar Zbar a b U, hm⟩ =
      (fun o ↦ Option.elim o a ab.1, fun o ↦ Option.elim o b ab.2) :=
  pauliSymplecticRepr_optionKronUnitary_of_mem
    (mul_mem (encCosetRep_mem_pauliGroup hXm hZm a b) hU) a b hm

private lemma encCosetRep_comm {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)}
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hXc : ∀ U ∈ S, Xbar * U = U * Xbar)
    (hZc : ∀ U ∈ S, Zbar * U = U * Zbar) {U : Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hU : U ∈ S)
    (a b : ZMod 2) : encCosetRep Xbar Zbar a b * U = U * encCosetRep Xbar Zbar a b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp only [encCosetRep, ↓reduceIte, one_mul, mul_one]
  · simp only [encCosetRep, ↓reduceIte, one_ne_zero, hZc U hU]
  · simp only [encCosetRep, one_ne_zero, ↓reduceIte, hXc U hU]
  · simp only [encCosetRep, one_ne_zero, ↓reduceIte]
    have hcX := congrArg Subtype.val (hXc U hU); have hcZ := congrArg Subtype.val (hZc U hU)
    refine Subtype.ext ?_; simp only [Submonoid.coe_mul, coe_negOneUnitary, coe_ybarUnitary,
      neg_one_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc] at hcX hcZ ⊢
    rw [hcZ, ← Matrix.mul_assoc Xbar.1 U.1, hcX, Matrix.mul_assoc]

private lemma optionKronUnitary_smul_eq (c₁ c₂ : ℂ) {A A' : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    {V V' : Matrix.unitaryGroup (ZMod 2) ℂ} (hc : c₁ * c₂ = 1) (hA : A.1 = c₁ • A'.1)
    (hV : V.1 = c₂ • V'.1) : optionKronUnitary A V = optionKronUnitary A' V' := Subtype.ext <|
  Matrix.ext fun _ _ ↦ by simp [optionKronUnitary_apply, hA, hV, mul_mul_mul_comm, hc]

private lemma encCosetRep_kron_eq_pow (Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ)
    (a b : ZMod 2) : optionKronUnitary (encCosetRep Xbar Zbar a b) (pauliHermSingleUnitary a b) =
      optionKronUnitary Xbar (pauliHermSingleUnitary 1 0) ^ a.val *
        optionKronUnitary Zbar (pauliHermSingleUnitary 0 1) ^ b.val := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp only [encCosetRep, ↓reduceIte, ZMod.val_zero, pow_zero, mul_one,
      pauliHermSingleUnitary_zero_zero, optionKronUnitary_one_one]
  · simp only [encCosetRep, ↓reduceIte, one_ne_zero, ZMod.val_zero, pow_zero, zmod2_val_one,
      pow_one, one_mul]
  · simp only [encCosetRep, one_ne_zero, ↓reduceIte, ZMod.val_zero, pow_zero, zmod2_val_one,
      pow_one, mul_one]
  · simp only [encCosetRep, one_ne_zero, ↓reduceIte, zmod2_val_one, pow_one, optionKronUnitary_mul]
    refine (optionKronUnitary_smul_eq Complex.I (-Complex.I) (by simp) ?_ ?_).symm <;>
      simp [Submonoid.coe_mul, coe_negOneUnitary, Matrix.pauliHermSingle_one_zero,
        Matrix.pauliY_def, Matrix.pauliHermSingle_zero_one, Matrix.pauliHermSingle_one_one,
        smul_smul]

private lemma encCosetRep_mul_kron {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXh : Xbar.1.IsHermitian) (hZh : Zbar.1.IsHermitian)
    (hXZ : Xbar.1 * Zbar.1 = -(Zbar.1 * Xbar.1)) (a₁ b₁ a₂ b₂ : ZMod 2) :
    optionKronUnitary (encCosetRep Xbar Zbar a₁ b₁) (pauliHermSingleUnitary a₁ b₁) *
        optionKronUnitary (encCosetRep Xbar Zbar a₂ b₂) (pauliHermSingleUnitary a₂ b₂) =
      optionKronUnitary (encCosetRep Xbar Zbar (a₁ + a₂) (b₁ + b₂))
        (pauliHermSingleUnitary (a₁ + a₂) (b₁ + b₂)) := by
  have hsq {A : Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hA : A.1.IsHermitian) (u v) :
      optionKronUnitary A (pauliHermSingleUnitary u v) ^ 2 = 1 := by
    rw [sq, optionKronUnitary_mul, show A * A = 1 from Subtype.ext (unitary_hermitian_sq hA),
      show pauliHermSingleUnitary u v * pauliHermSingleUnitary u v = 1 from
        by simpa [sq] using pauliHermSingleUnitary_sq u v, optionKronUnitary_one_one]
  have hc : Commute (optionKronUnitary Xbar (pauliHermSingleUnitary 1 0))
      (optionKronUnitary Zbar (pauliHermSingleUnitary 0 1)) := by
    rw [Commute, SemiconjBy, optionKronUnitary_mul, optionKronUnitary_mul]
    exact optionKronUnitary_smul_eq (-1) (-1) (by norm_num)
      (by simpa [Submonoid.coe_mul] using hXZ)
      (by simp [Submonoid.coe_mul, Matrix.pauliZ_mul_pauliX])
  simp only [encCosetRep_kron_eq_pow, unitary_pow_val_add (hsq hXh 1 0),
    unitary_pow_val_add (hsq hZh 0 1), mul_assoc]
  rw [← mul_assoc _ _ (optionKronUnitary Zbar _ ^ _),
    ((hc.symm.pow_right a₂.val).pow_left b₁.val).eq, mul_assoc]

private lemma encQuad_mul {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)}
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hC : encCommHyp S Xbar Zbar)
    (a₁ b₁ a₂ b₂ : ZMod 2) {U V : Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hU : U ∈ S) :
    encQuad Xbar Zbar a₁ b₁ U * encQuad Xbar Zbar a₂ b₂ V =
      encQuad Xbar Zbar (a₁ + a₂) (b₁ + b₂) (U * V) := by
  have h1 : encQuad Xbar Zbar a₁ b₁ U * encQuad Xbar Zbar a₂ b₂ V =
      (optionKronUnitary (encCosetRep Xbar Zbar a₁ b₁) (pauliHermSingleUnitary a₁ b₁) *
        optionKronUnitary (encCosetRep Xbar Zbar a₂ b₂) (pauliHermSingleUnitary a₂ b₂)) *
      optionKronUnitary (U * V) 1 := by
    simp only [encQuad, optionKronUnitary_mul, mul_one, mul_assoc]
    rw [← mul_assoc U, ← encCosetRep_comm hC.2.2.1 hC.2.2.2.1 hU a₂ b₂, mul_assoc]
  rw [h1, encCosetRep_mul_kron hC.1 hC.2.1 hC.2.2.2.2, optionKronUnitary_mul, mul_one]; rfl

private lemma mem_encodingStabilizer_encQuad_iff
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hC : encCommHyp S Xbar Zbar)
    (W : Matrix.unitaryGroup (Option σ → ZMod 2) ℂ) : W ∈ encodingStabilizer S Xbar Zbar ↔
      ∃ a b : ZMod 2, ∃ U ∈ S, W = encQuad Xbar Zbar a b U := by
  let H : Subgroup (Matrix.unitaryGroup (Option σ → ZMod 2) ℂ) :=
    { carrier := {W | ∃ a b : ZMod 2, ∃ U ∈ S, W = encQuad Xbar Zbar a b U}
      one_mem' := ⟨0, 0, 1, S.one_mem, by simp [encQuad, encCosetRep]⟩
      mul_mem' := by rintro _ _ ⟨_, _, U, hU, rfl⟩ ⟨_, _, _, hV, rfl⟩
                     exact ⟨_, _, _, mul_mem hU hV, encQuad_mul hC _ _ _ _ hU⟩
      inv_mem' := by
        rintro _ ⟨a, b, U, hU, rfl⟩; refine ⟨a, b, U, hU, inv_eq_of_mul_eq_one_right ?_⟩
        rw [encQuad_mul hC a b a b hU, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero,
          show U * U = 1 from by simpa [sq] using hS.sq_eq_one hU]
        simp [encQuad, encCosetRep] }
  refine ⟨fun hW ↦ (Subgroup.closure_le H).mpr (by
    rintro _ (⟨U, hU, rfl⟩ | rfl | rfl)
    · exact ⟨0, 0, U, hU, by simp [encQuad, encCosetRep]⟩
    · exact ⟨1, 0, 1, S.one_mem, by simp [encQuad, encCosetRep]⟩
    · exact ⟨0, 1, 1, S.one_mem, by simp [encQuad, encCosetRep]⟩) hW, ?_⟩
  rintro ⟨a, b, U, hU, rfl⟩
  rw [show encQuad Xbar Zbar a b U = optionKronUnitary Xbar (pauliHermSingleUnitary 1 0) ^ a.val *
    optionKronUnitary Zbar (pauliHermSingleUnitary 0 1) ^ b.val * optionKronUnitary U 1 by
      rw [← encCosetRep_kron_eq_pow, encQuad, optionKronUnitary_mul, mul_one]]
  exact mul_mem (mul_mem (pow_mem (Subgroup.subset_closure (Or.inr (Or.inl rfl))) _)
    (pow_mem (Subgroup.subset_closure (Or.inr (Or.inr rfl))) _))
    (Subgroup.subset_closure (Or.inl ⟨U, hU, rfl⟩))

end EncPriv1

/-- Exact 4-coset characterization of `encodingStabilizer` (Theorem 3.5). -/
theorem mem_encodingStabilizer_iff {σ : Type*} [Fintype σ] [DecidableEq σ] {S : Subgroup
    (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) {Xbar Zbar :
    Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hXh : Xbar.1.IsHermitian) (hZh : Zbar.1.IsHermitian) (hXc
    : ∀ U ∈ S, Xbar * U = U * Xbar) (hZc : ∀ U ∈ S, Zbar * U = U * Zbar) (hXZ : Xbar.1 * Zbar.1 =
    -(Zbar.1 * Xbar.1)) (W : Matrix.unitaryGroup (Option σ → ZMod 2) ℂ) : W ∈ encodingStabilizer S
    Xbar Zbar ↔ (∃ U ∈ S, W = optionKronUnitary U 1) ∨ (∃ U ∈ S, W = optionKronUnitary (Xbar * U)
    (pauliHermSingleUnitary 1 0)) ∨ (∃ U ∈ S, W = optionKronUnitary (negOneUnitary σ * ybarUnitary
    Xbar Zbar * U) (pauliHermSingleUnitary 1 1)) ∨ (∃ U ∈ S, W = optionKronUnitary (Zbar * U)
    (pauliHermSingleUnitary 0 1)) := by
  rw [mem_encodingStabilizer_encQuad_iff hS ⟨hXh, hZh, hXc, hZc, hXZ⟩]; constructor
  · rintro ⟨a, b, U, hU, rfl⟩; rcases zmod2_cases a with rfl | rfl <;>
      rcases zmod2_cases b with rfl | rfl <;>
      [exact .inl ⟨U, hU, by simp [encQuad, encCosetRep]⟩;
       exact .inr (.inr (.inr ⟨U, hU, by simp [encQuad, encCosetRep]⟩));
       exact .inr (.inl ⟨U, hU, by simp [encQuad, encCosetRep]⟩);
       exact .inr (.inr (.inl ⟨U, hU, by simp [encQuad, encCosetRep]⟩))]
  · rintro (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩) <;>
      [exact ⟨0, 0, U, hU, by simp [encQuad, encCosetRep]⟩;
       exact ⟨1, 0, U, hU, by simp [encQuad, encCosetRep]⟩;
       exact ⟨1, 1, U, hU, by simp [encQuad, encCosetRep]⟩;
       exact ⟨0, 1, U, hU, by simp [encQuad, encCosetRep]⟩]

/-- `encodingStabilizer S Xbar Zbar` is a stabilizer subgroup on `Option σ`. -/
theorem isStabilizerSubgroup_encodingStabilizer {σ : Type*} [Fintype σ] [DecidableEq σ] {S :
    Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) {Xbar Zbar :
    Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈
    Matrix.pauliGroup σ) (hXh : Xbar.1.IsHermitian) (hZh : Zbar.1.IsHermitian) (hXc : ∀ U ∈ S,
    Xbar * U = U * Xbar) (hZc : ∀ U ∈ S, Zbar * U = U * Zbar) (hXZ : Xbar.1 * Zbar.1 = -(Zbar.1 *
    Xbar.1)) : IsStabilizerSubgroup (encodingStabilizer S Xbar Zbar) := by
  have hC : encCommHyp S Xbar Zbar := ⟨hXh, hZh, hXc, hZc, hXZ⟩
  have hle : encodingStabilizer S Xbar Zbar ≤ Matrix.pauliGroup (Option σ) :=
    (Subgroup.closure_le _).mpr <| by rintro _ (⟨U, hU, rfl⟩ | rfl | rfl) <;>
      [exact pauliHermSingleUnitary_zero_zero ▸ optionKronUnitary_mem_pauliGroup (hS.1 hU) 0 0;
       exact optionKronUnitary_mem_pauliGroup hXm 1 0;
       exact optionKronUnitary_mem_pauliGroup hZm 0 1]
  refine ⟨hle, fun A hA B hB ↦ ?_, fun hneg ↦ ?_⟩
  · obtain ⟨a₁, b₁, U, hU, rfl⟩ := (mem_encodingStabilizer_encQuad_iff hS hC _).mp hA
    obtain ⟨a₂, b₂, V, hV, rfl⟩ := (mem_encodingStabilizer_encQuad_iff hS hC _).mp hB
    rw [encQuad_mul hC _ _ _ _ hU, encQuad_mul hC _ _ _ _ hV, add_comm a₁ a₂, add_comm b₁ b₂,
      hS.2.1 U hU V hV]
  · obtain ⟨a, b, U, hU, h⟩ := (mem_encodingStabilizer_encQuad_iff hS hC _).mp hneg
    have hr := congrArg (fun W ↦ ((Matrix.pauliSymplecticRepr W).1 none,
      (Matrix.pauliSymplecticRepr W).2 none)) (Subtype.ext h :
      (⟨negOneUnitary (Option σ), hle hneg⟩ : Matrix.pauliGroup (Option σ)) =
        ⟨_, encQuad_mem_pauliGroup hXm hZm a b (hS.1 hU)⟩)
    rw [pauliSymplecticRepr_negOneUnitary,
      pauliSymplecticRepr_encQuad hXm hZm a b (hS.1 hU)] at hr
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hr.symm
    have hneg_eq : negOneUnitary (Option σ) =
        optionKronUnitary (negOneUnitary σ) (pauliHermSingleUnitary 0 0) := Subtype.ext <|
      Matrix.ext fun y x ↦ by
        have h1 := congr_fun₂ (congrArg Subtype.val (optionKronUnitary_one_one (σ := σ))) y x
        simp only [OneMemClass.coe_one, optionKronUnitary_apply] at h1 ⊢; simp [h1]
    exact hS.2.2 (optionKronUnitary_injOn 0 0
      (hneg_eq.symm.trans (by simpa [encQuad, encCosetRep] using h)) ▸ hU)

/-- `|encodingStabilizer S Xbar Zbar| = 4 * |S|`. -/
theorem natCard_encodingStabilizer {σ : Type*} [Fintype σ] [DecidableEq σ] {S : Subgroup
    (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) {Xbar Zbar :
    Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈
    Matrix.pauliGroup σ) (hXh : Xbar.1.IsHermitian) (hZh : Zbar.1.IsHermitian) (hXc : ∀ U ∈ S,
    Xbar * U = U * Xbar) (hZc : ∀ U ∈ S, Zbar * U = U * Zbar) (hXZ : Xbar.1 * Zbar.1 = -(Zbar.1 *
    Xbar.1)) : Nat.card (encodingStabilizer S Xbar Zbar) = 4 * Nat.card S := by
  have hC : encCommHyp S Xbar Zbar := ⟨hXh, hZh, hXc, hZc, hXZ⟩
  let f : S × (ZMod 2 × ZMod 2) → encodingStabilizer S Xbar Zbar := fun p ↦
    ⟨encQuad Xbar Zbar p.2.1 p.2.2 p.1.1,
      (mem_encodingStabilizer_encQuad_iff hS hC _).mpr ⟨_, _, _, p.1.2, rfl⟩⟩
  have hbij : Function.Bijective f := ⟨fun ⟨⟨U₁, hU₁⟩, ⟨a₁, b₁⟩⟩ ⟨⟨U₂, hU₂⟩, ⟨a₂, b₂⟩⟩ heq ↦ by
    have heq' : encQuad Xbar Zbar a₁ b₁ U₁ = encQuad Xbar Zbar a₂ b₂ U₂ :=
      congrArg Subtype.val heq
    have hrepr := congrArg (fun W ↦ ((Matrix.pauliSymplecticRepr W).1 none,
      (Matrix.pauliSymplecticRepr W).2 none)) (Subtype.ext heq' :
      (⟨_, encQuad_mem_pauliGroup hXm hZm a₁ b₁ (hS.1 hU₁)⟩ : Matrix.pauliGroup (Option σ)) =
        ⟨_, encQuad_mem_pauliGroup hXm hZm a₂ b₂ (hS.1 hU₂)⟩)
    rw [pauliSymplecticRepr_encQuad hXm hZm a₁ b₁ (hS.1 hU₁),
      pauliSymplecticRepr_encQuad hXm hZm a₂ b₂ (hS.1 hU₂)] at hrepr
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hrepr
    exact Prod.ext (Subtype.ext (mul_left_cancel (optionKronUnitary_injOn a₁ b₁ heq'))) rfl,
    fun ⟨_, hW⟩ ↦ let ⟨a, b, U, hU, h⟩ := (mem_encodingStabilizer_encQuad_iff hS hC _).mp hW
      ⟨⟨⟨U, hU⟩, (a, b)⟩, Subtype.ext h.symm⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod,
    Nat.card_eq_fintype_card (α := ZMod 2 × ZMod 2), Fintype.card_prod, ZMod.card, mul_comm]

/-- For a `[[n, 1]]` code `S`, `encodingStabilizer S Xbar Zbar` has `dim = 1`. -/
theorem finrank_stabilizerCodespace_encodingStabilizer {σ : Type*} [Fintype σ] [DecidableEq σ] {S
    : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) (hk :
    Module.finrank ℂ (stabilizerCodespace S) = 2) {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ) (hXh :
    Xbar.1.IsHermitian) (hZh : Zbar.1.IsHermitian) (hXc : ∀ U ∈ S, Xbar * U = U * Xbar) (hZc : ∀ U
    ∈ S, Zbar * U = U * Zbar) (hXZ : Xbar.1 * Zbar.1 = -(Zbar.1 * Xbar.1)) : Module.finrank ℂ
    (stabilizerCodespace (encodingStabilizer S Xbar Zbar)) = 1 := by
  have := hS.finite; have h1 := natCard_mul_finrank_stabilizerCodespace hS
  have h2 := natCard_mul_finrank_stabilizerCodespace
    (isStabilizerSubgroup_encodingStabilizer hS hXm hZm hXh hZh hXc hZc hXZ)
  rw [natCard_encodingStabilizer hS hXm hZm hXh hZh hXc hZc hXZ, Fintype.card_option, pow_succ,
    ← h1, hk] at h2
  have := Nat.card_pos (α := S); nlinarith

/-- Any nonzero `ψ ∈ stabilizerCodespace T` in a 1-dim codespace gives `Π_T = ‖ψ‖⁻² |ψ⟩⟨ψ|`. -/
theorem stabilizerProjector_eq_inv_smul_ketBra {ι : Type*} [Fintype ι] [DecidableEq ι] {T :
    Subgroup (Matrix.unitaryGroup (ι → ZMod 2) ℂ)} (hT : IsStabilizerSubgroup T) (hdim :
    Module.finrank ℂ (stabilizerCodespace T) = 1) {ψ : (ι → ZMod 2) → ℂ} (hψ : ψ ∈
    stabilizerCodespace T) {c : ℂ} (hc : c ≠ 0) (hnorm : (∑ z : ι → ZMod 2, star (ψ z) * ψ z) = c)
    : stabilizerProjector T = c⁻¹ • ketBra ψ := by
  have hfin := stabilizer_set_finite hT
  have hψ0 : (⟨ψ, hψ⟩ : stabilizerCodespace T) ≠ 0 :=
    fun h0 ↦ hc <| by have hψz : ψ = 0 := congrArg Subtype.val h0; simpa [hψz] using hnorm.symm
  have hspan : Submodule.span ℂ ({⟨ψ, hψ⟩} : Set ↥(stabilizerCodespace T)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hψ0).trans hdim.symm)
  have hcol (y : ι → ZMod 2) : ∃ α : ℂ, α • ψ = stabilizerProjector T *ᵥ Pi.single y 1 := by
    have hy : stabilizerProjector T *ᵥ Pi.single y 1 ∈ stabilizerCodespace T :=
      (range_mulVecLin_stabilizerProjector hfin) ▸ ⟨Pi.single y 1, rfl⟩
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp
      (hspan ▸ (Submodule.mem_top : (⟨_, hy⟩ : stabilizerCodespace T) ∈ ⊤))
    exact ⟨α, congrArg Subtype.val hα⟩
  choose α hα using hcol
  have hprojψ : stabilizerProjector T *ᵥ ψ = ψ := by
    obtain ⟨φ, hφ⟩ := (range_mulVecLin_stabilizerProjector hfin).symm ▸ hψ
    change stabilizerProjector T *ᵥ φ = ψ at hφ
    rw [← hφ, Matrix.mulVec_mulVec, stabilizerProjector_mul_self hfin]
  have hleft (y) : ∑ z, star (ψ z) * stabilizerProjector T z y = α y * c := by
    rw [← hnorm, Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    simpa [Matrix.mulVec_single, smul_eq_mul, mul_left_comm] using
      congrArg (star (ψ z) * ·) (congrFun (hα y) z).symm
  have hright (y) : ∑ z, star (ψ z) * stabilizerProjector T z y = star (ψ y) := by
    rw [← congrArg star (congrFun hprojψ y), Matrix.mulVec, dotProduct, star_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hH := (congr_fun₂ (isHermitian_stabilizerProjector hT).eq z y).symm
    rw [Matrix.conjTranspose_apply] at hH; rw [hH, star_mul, mul_comm]
  ext x y; have hxy : stabilizerProjector T x y = α y * ψ x := by
    simpa [Matrix.mulVec_single, smul_eq_mul] using (congrFun (hα y) x).symm
  have hαy : α y = c⁻¹ * star (ψ y) := by
    rw [← (hleft y).symm.trans (hright y), mul_comm (α y), inv_mul_cancel_left₀ hc]
  rw [hxy, hαy, Matrix.smul_apply, ketBra_apply, smul_eq_mul]; ring

/-- Coherently mapped `choiEncodingStateOption U` lies in `encodingStabilizer`. -/
theorem choiEncodingStateOption_mem_stabilizerCodespace {σ σ_A : Type*} [Fintype σ] [DecidableEq
    σ] [Fintype σ_A] [DecidableEq σ_A] {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} {Xbar
    Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ} {U : Matrix (σ → ZMod 2) (Unit ⊕ σ_A → ZMod 2) ℂ}
    (hcode : ∀ b : ZMod 2, (U *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) (1 : ℂ)) ∈
    stabilizerCodespace S) (hX_act : ∀ b : ZMod 2, Xbar.1 *ᵥ (U *ᵥ Pi.single (Sum.elim (fun _ ↦ b)
    (fun _ ↦ 0)) (1 : ℂ)) = U *ᵥ Pi.single (Sum.elim (fun _ ↦ b + 1) (fun _ ↦ 0)) (1 : ℂ)) (hZ_act
    : ∀ b : ZMod 2, Zbar.1 *ᵥ (U *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) (1 : ℂ)) = ((-1 :
    ℂ) ^ b.val) • (U *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) (1 : ℂ))) :
    choiEncodingStateOption U ∈ stabilizerCodespace (encodingStabilizer S Xbar Zbar) := by
  let ketb (b : ZMod 2) := U *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) (1 : ℂ)
  have hketb (b w) : ketb b w = U w (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) := by
    simp [ketb, Matrix.mulVec_single]
  have hZ2 (f : ZMod 2 → ℂ) : (∑ b : ZMod 2, f b) = f 0 + f 1 := by
    rw [← Equiv.sum_comp finTwoEquivZModTwo, Fin.sum_univ_two]; rfl
  have hmulVec (A : Matrix.unitaryGroup (σ → ZMod 2) ℂ) (V : Matrix.unitaryGroup (ZMod 2) ℂ)
      (y : Option σ → ZMod 2) : ((optionKronUnitary A V : Matrix _ _ ℂ) *ᵥ
        choiEncodingStateOption U) y =
      ∑ b : ZMod 2, V.1 (y none) b * (A.1 *ᵥ ketb b) (y ∘ some) := by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (optionPiEquiv σ (ZMod 2)).symm,
      Fintype.sum_prod_type, Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, optionPiEquiv_symm_apply, optionKronUnitary_apply,
      choiEncodingStateOption_apply, Function.comp_def, Option.elim_some, Option.elim_none, hketb,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hS_gen : ∀ W ∈ ((fun U' ↦ optionKronUnitary U' 1) '' (S : Set _) ∪
      {optionKronUnitary Xbar (pauliHermSingleUnitary 1 0),
       optionKronUnitary Zbar (pauliHermSingleUnitary 0 1)}),
      W.1 *ᵥ choiEncodingStateOption U = choiEncodingStateOption U := by
    rintro _ (⟨V, hV, rfl⟩ | rfl | rfl) <;> ext y <;> rw [hmulVec, hZ2]
    · rcases zmod2_cases (y none) with hy | hy <;>
        simp [hy, show ∀ b, V.1 *ᵥ ketb b = ketb b from fun b ↦
          mem_stabilizerCodespace_iff.mp (hcode b) V hV, OneMemClass.coe_one, hketb]
    · rcases zmod2_cases (y none) with hy | hy <;>
        simp [hy, show ∀ b, Xbar.1 *ᵥ ketb b = ketb (b + 1) from hX_act,
          Matrix.pauliX_apply, zmod2_11, hketb]
    · rcases zmod2_cases (y none) with hy | hy <;>
        simp [hy, show ∀ b, Zbar.1 *ᵥ ketb b = ((-1 : ℂ) ^ b.val) • ketb b from hZ_act,
          Matrix.pauliZ_apply, zmod2_val_one, hketb]
  refine mem_stabilizerCodespace_iff.mpr fun W hW ↦ Subgroup.closure_induction
    (p := fun W _ ↦ W.1 *ᵥ choiEncodingStateOption U = choiEncodingStateOption U) hS_gen (by simp)
    (fun A B _ _ hA hB ↦ by rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hB, hA])
    (fun A _ hA ↦ by simpa [Matrix.mulVec_mulVec, ← Submonoid.coe_mul] using
      (congrArg (A⁻¹.1 *ᵥ ·) hA).symm) hW

/-- Isometric encoding `U` of `[[n, 1]]` code `S` gives `Π(T_C) = 2⁻¹ • |T_C⟩⟨T_C|` (Thm 3.5). -/
theorem stabilizerProjector_encodingStabilizer_eq_ketBra {σ σ_A : Type*} [Fintype σ] [DecidableEq
    σ] [Fintype σ_A] [DecidableEq σ_A] {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS :
    IsStabilizerSubgroup S) (hk : Module.finrank ℂ (stabilizerCodespace S) = 2) {Xbar Zbar :
    Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈
    Matrix.pauliGroup σ) (hXh : Xbar.1.IsHermitian) (hZh : Zbar.1.IsHermitian) (hXc : ∀ U ∈ S,
    Xbar * U = U * Xbar) (hZc : ∀ U ∈ S, Zbar * U = U * Zbar) (hXZ : Xbar.1 * Zbar.1 = -(Zbar.1 *
    Xbar.1)) {U : Matrix (σ → ZMod 2) (Unit ⊕ σ_A → ZMod 2) ℂ} (hU : Uᴴ * U = 1) (hcode : ∀ b :
    ZMod 2, (U *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) (1 : ℂ)) ∈ stabilizerCodespace S)
    (hX_act : ∀ b : ZMod 2, Xbar.1 *ᵥ (U *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) (1 : ℂ))
    = U *ᵥ Pi.single (Sum.elim (fun _ ↦ b + 1) (fun _ ↦ 0)) (1 : ℂ)) (hZ_act : ∀ b : ZMod 2,
    Zbar.1 *ᵥ (U *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) (1 : ℂ)) = ((-1 : ℂ) ^ b.val) •
    (U *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) (1 : ℂ))) : stabilizerProjector
    (encodingStabilizer S Xbar Zbar) = (2 : ℂ)⁻¹ • ketBra (choiEncodingStateOption U) := by
  have hnorm : (∑ z : Option σ → ZMod 2,
      star (choiEncodingStateOption U z) * choiEncodingStateOption U z) = 2 := by
    have h2 := sum_star_mul_choiEncodingState (σ_L := Unit) hU
    simp only [Fintype.card_unit, pow_one, Nat.cast_ofNat] at h2
    exact (Equiv.sum_comp (⟨(· ∘ (optionEquivSumUnit σ).symm), (· ∘ optionEquivSumUnit σ),
      fun _ ↦ funext fun | none | some _ => rfl,
      fun _ ↦ funext fun | .inl _ | .inr () => rfl⟩ : (Option σ → ZMod 2) ≃ (σ ⊕ Unit → ZMod 2))
      (fun z ↦ star (choiEncodingState U z) * choiEncodingState U z)).trans h2
  exact stabilizerProjector_eq_inv_smul_ketBra
    (isStabilizerSubgroup_encodingStabilizer hS hXm hZm hXh hZh hXc hZc hXZ)
    (finrank_stabilizerCodespace_encodingStabilizer hS hk hXm hZm hXh hZh hXc hZc hXZ)
    (choiEncodingStateOption_mem_stabilizerCodespace hcode hX_act hZ_act) two_ne_zero hnorm

private lemma pauliSymplecticWeight_optionElim {σ : Type*} [Fintype σ] (u v : ZMod 2)
    (a b : σ → ZMod 2) : pauliSymplecticWeight (fun o ↦ Option.elim o u a)
      (fun o ↦ Option.elim o v b) =
    pauliSymplecticWeight a b + (if u = 0 ∧ v = 0 then 0 else 1) := by
  classical
  rw [pauliSymplecticWeight_def, pauliSymplecticWeight_def]
  let s : Finset (Option σ) :=
    (Finset.univ.filter fun i : σ ↦ a i ≠ 0 ∨ b i ≠ 0).map ⟨some, Option.some_injective σ⟩
  have hs : s.card = (Finset.univ.filter fun i : σ ↦ a i ≠ 0 ∨ b i ≠ 0).card := Finset.card_map _
  split_ifs with huv
  · rw [add_zero, ← hs]; congr 1; ext o; cases o <;> simp [s, huv]
  · rw [← hs, ← Finset.card_insert_of_notMem (by simp [s] : none ∉ s)]
    congr 1; ext o; rcases o with _ | x <;> simp [s, not_and_or.mp huv]

section EncPriv2

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

private noncomputable def cosetSympFinset
    (S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)) (hS : IsStabilizerSubgroup S)
    (G : Matrix.pauliGroup σ) : Finset ((σ → ZMod 2) × (σ → ZMod 2)) := by
  classical exact Finset.univ.filter fun ab ↦ ∃ (U : _) (hU : U ∈ S),
    Matrix.pauliSymplecticRepr (G * ⟨U, hS.1 hU⟩) = ab

private lemma mem_cosetSympFinset {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) {G : Matrix.pauliGroup σ} {ab : (σ → ZMod 2) × (σ → ZMod 2)} :
    ab ∈ cosetSympFinset S hS G ↔ ∃ (U : Matrix.unitaryGroup (σ → ZMod 2) ℂ) (hU : U ∈ S),
      Matrix.pauliSymplecticRepr (G * ⟨U, hS.1 hU⟩) = ab := by classical simp [cosetSympFinset]

private lemma symplecticPairing_rX_rZ {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ)
    (hXh : Xbar.1.IsHermitian) (hZh : Zbar.1.IsHermitian)
    (hXZ : Xbar.1 * Zbar.1 = -(Zbar.1 * Xbar.1)) :
    symplecticPairing (Matrix.pauliSymplecticRepr ⟨Xbar, hXm⟩).1
      (Matrix.pauliSymplecticRepr ⟨Xbar, hXm⟩).2 (Matrix.pauliSymplecticRepr ⟨Zbar, hZm⟩).1
      (Matrix.pauliSymplecticRepr ⟨Zbar, hZm⟩).2 = 1 := by
  refine (zmod2_cases _).resolve_left fun h0 ↦ ?_
  have hcm := congrArg (fun g : Matrix.pauliGroup σ ↦ g.1.1)
    ((Matrix.mem_pauliGroup_comm_iff ⟨Xbar, hXm⟩ ⟨Zbar, hZm⟩).mpr h0).eq
  have hmul : (Zbar.1 * Xbar.1) * (Xbar.1 * Zbar.1) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xbar.1, unitary_hermitian_sq hXh, Matrix.one_mul,
      unitary_hermitian_sq hZh]
  have h00 := congr_fun₂ (show (1 : Matrix (σ → ZMod 2) (σ → ZMod 2) ℂ) = -1 from by
    simp only [Subgroup.coe_mul, Submonoid.coe_mul] at hcm
    conv_lhs => rw [← hmul, hcm.symm.trans hXZ, Matrix.neg_mul, hmul]) 0 0
  simp at h00; norm_num at h00

private lemma pauliSymplecticRepr_encCosetRep {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ) (u v : ZMod 2) :
    Matrix.pauliSymplecticRepr
        ⟨encCosetRep Xbar Zbar u v, encCosetRep_mem_pauliGroup hXm hZm u v⟩ =
      u • Matrix.pauliSymplecticRepr ⟨Xbar, hXm⟩ +
        v • Matrix.pauliSymplecticRepr ⟨Zbar, hZm⟩ := by
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl
  · rw [show (⟨encCosetRep Xbar Zbar 0 0, _⟩ : Matrix.pauliGroup σ) = 1 from
      Subtype.ext <| Subtype.ext <| by simp [encCosetRep]]; simp
  · rw [show (⟨encCosetRep Xbar Zbar 0 1, _⟩ : Matrix.pauliGroup σ) = ⟨Zbar, hZm⟩ from
      Subtype.ext <| Subtype.ext <| by simp [encCosetRep]]; simp
  · rw [show (⟨encCosetRep Xbar Zbar 1 0, _⟩ : Matrix.pauliGroup σ) = ⟨Xbar, hXm⟩ from
      Subtype.ext <| Subtype.ext <| by simp [encCosetRep]]; simp
  · rw [show (⟨encCosetRep Xbar Zbar 1 1, _⟩ : Matrix.pauliGroup σ) = ⟨negOneUnitary σ,
        negOneUnitary_mem_pauliGroup σ⟩ * ⟨ybarUnitary Xbar Zbar, ybarUnitary_mem_pauliGroup hXm
        hZm⟩ from Subtype.ext <| Subtype.ext <| by simp [encCosetRep, Submonoid.coe_mul],
      Matrix.pauliSymplecticRepr_mul, pauliSymplecticRepr_negOneUnitary,
      pauliSymplecticRepr_ybarUnitary hXm hZm]; simp

private lemma cosetSympFinset_card {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) (G : Matrix.pauliGroup σ) :
    (cosetSympFinset S hS G).card = Nat.card S := by
  classical have hf := stabilizer_set_finite hS; rw [← card_stabilizer_toFinset hS]; symm
  exact Finset.card_bij (fun U hU ↦ Matrix.pauliSymplecticRepr (G * ⟨U, hS.1 (hf.mem_toFinset.mp
      hU)⟩)) (fun U hU ↦ (mem_cosetSympFinset hS).mpr ⟨U, hf.mem_toFinset.mp hU, rfl⟩)
    (fun _ h₁ _ h₂ hr ↦ pauliSymplecticRepr_stabilizer_inj hS (hf.mem_toFinset.mp h₁)
      (hf.mem_toFinset.mp h₂) (by simpa [Matrix.pauliSymplecticRepr_mul] using hr))
    fun _ hab ↦ let ⟨U, hU, hr⟩ := (mem_cosetSympFinset hS).mp hab
      ⟨U, hf.mem_toFinset.mpr hU, hr⟩

private lemma cosetSympFinset_disjoint_encCosetRep
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hE : encHyp S Xbar Zbar)
    {uv₁ uv₂ : ZMod 2 × ZMod 2} (hne : uv₁ ≠ uv₂) :
    Disjoint (cosetSympFinset S hS ⟨encCosetRep Xbar Zbar uv₁.1 uv₁.2,
        encCosetRep_mem_pauliGroup hE.1 hE.2.1 uv₁.1 uv₁.2⟩)
      (cosetSympFinset S hS ⟨encCosetRep Xbar Zbar uv₂.1 uv₂.2,
        encCosetRep_mem_pauliGroup hE.1 hE.2.1 uv₂.1 uv₂.2⟩) := by
  classical rcases hE with ⟨hXm, hZm, hXh, hZh, hXc, hZc, hXZ⟩
  have hsp := symplecticPairing_rX_rZ hXm hZm hXh hZh hXZ
  have hpair (u v : ZMod 2) {ab} (hab : ab ∈ cosetSympFinset S hS
      ⟨encCosetRep Xbar Zbar u v, encCosetRep_mem_pauliGroup hXm hZm u v⟩) :
      symplecticPairing ab.1 ab.2 (Matrix.pauliSymplecticRepr ⟨Zbar, hZm⟩).1
        (Matrix.pauliSymplecticRepr ⟨Zbar, hZm⟩).2 = u ∧
      symplecticPairing ab.1 ab.2 (Matrix.pauliSymplecticRepr ⟨Xbar, hXm⟩).1
        (Matrix.pauliSymplecticRepr ⟨Xbar, hXm⟩).2 = v := by
    obtain ⟨U, hU, rfl⟩ := (mem_cosetSympFinset hS).mp hab
    rw [Matrix.pauliSymplecticRepr_mul, pauliSymplecticRepr_encCosetRep hXm hZm u v]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      symplecticPairing_add_left, symplecticPairing_smul_left, hsp,
      (symplecticPairing_comm _ _ _ _).trans hsp, symplecticPairing_self,
      (Matrix.mem_pauliGroup_comm_iff ⟨U, hS.1 hU⟩ ⟨Zbar, hZm⟩).mp (Subtype.ext (hZc U hU).symm),
      (Matrix.mem_pauliGroup_comm_iff ⟨U, hS.1 hU⟩ ⟨Xbar, hXm⟩).mp (Subtype.ext (hXc U hU).symm)]
    constructor <;> ring
  exact Finset.disjoint_left.mpr fun _ h1 h2 ↦ hne <| Prod.ext
    ((hpair uv₁.1 uv₁.2 h1).1.symm.trans (hpair uv₂.1 uv₂.2 h2).1)
    ((hpair uv₁.1 uv₁.2 h1).2.symm.trans (hpair uv₂.1 uv₂.2 h2).2)

private lemma normalizerSympFinset_eq_biUnion_encCosetRep
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    (hk : Module.finrank ℂ (stabilizerCodespace S) = 2)
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hE : encHyp S Xbar Zbar) :
    normalizerSympFinset S = (Finset.univ : Finset (ZMod 2 × ZMod 2)).biUnion fun uv ↦
      cosetSympFinset S hS ⟨encCosetRep Xbar Zbar uv.1 uv.2,
        encCosetRep_mem_pauliGroup hE.1 hE.2.1 uv.1 uv.2⟩ := by
  classical
  refine (Finset.eq_of_subset_of_card_le (fun _ hab ↦ ?_) ?_).symm
  · obtain ⟨_, _, hab'⟩ := Finset.mem_biUnion.mp hab
    obtain ⟨U, hU, rfl⟩ := (mem_cosetSympFinset hS).mp hab'
    refine mem_normalizerSympFinset.mpr
      ((normalizerSympMem_iff_symplecticPairing hS _ _).mpr fun V hV ↦
        (Matrix.mem_pauliGroup_comm_iff _ ⟨V, hS.1 hV⟩).mp (Subtype.ext <| by
          simp only [Subgroup.coe_mul, mul_assoc]
          rw [hS.2.1 U hU V hV, ← mul_assoc,
            encCosetRep_comm hE.2.2.2.2.1 hE.2.2.2.2.2.1 hV, mul_assoc]))
  · rw [Finset.card_biUnion fun _ _ _ _ hne ↦ cosetSympFinset_disjoint_encCosetRep hS hE hne,
      card_normalizerSympFinset hS, hk]
    simp only [cosetSympFinset_card, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      ZMod.card, smul_eq_mul]
    have hnat := natCard_mul_finrank_stabilizerCodespace hS; rw [hk] at hnat; nlinarith

private lemma card_encodingStabilizer_filter_succ
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    (hk : Module.finrank ℂ (stabilizerCodespace S) = 2)
    {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hE : encHyp S Xbar Zbar) (d : ℕ) :
    ((signedPauliFinset (encodingStabilizer S Xbar Zbar)).filter fun xy ↦
        pauliSymplecticWeight xy.1 xy.2 = d + 1).card +
      ((signedPauliFinset S).filter fun ab ↦ pauliSymplecticWeight ab.1 ab.2 = d).card =
      ((signedPauliFinset S).filter fun ab ↦ pauliSymplecticWeight ab.1 ab.2 = d + 1).card +
        ((normalizerSympFinset S).filter fun ab ↦ pauliSymplecticWeight ab.1 ab.2 = d).card := by
  classical
  have hXm := hE.1; have hZm := hE.2.1; have hC := hE.2.2
  have hT := isStabilizerSubgroup_encodingStabilizer hS hXm hZm hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1
    hC.2.2.2.2
  let C (uv : ZMod 2 × ZMod 2) := cosetSympFinset S hS
    ⟨encCosetRep Xbar Zbar uv.1 uv.2, encCosetRep_mem_pauliGroup hXm hZm uv.1 uv.2⟩
  have hC00 : C (0, 0) = signedPauliFinset S := by
    ext ab; simp only [C, mem_cosetSympFinset, mem_signedPauliFinset,
      isSignedPauliMem_iff_hasSympReprIn hS, hasSympReprIn_def]
    exact exists₂_congr fun U hU ↦ by rw [show (⟨encCosetRep Xbar Zbar 0 0, _⟩ :
      Matrix.pauliGroup σ) * ⟨U, hS.1 hU⟩ = ⟨U, hS.1 hU⟩ from Subtype.ext <| Subtype.ext <| by
        simp [encCosetRep]]
  let w (uv : ZMod 2 × ZMod 2) (k : ℕ) :=
    ((C uv).filter fun ab ↦ pauliSymplecticWeight ab.1 ab.2 = k).card
  let src := (Finset.univ : Finset (ZMod 2 × ZMod 2)).sigma fun uv ↦ (C uv).filter fun ab ↦
    pauliSymplecticWeight ab.1 ab.2 + (if uv.1 = 0 ∧ uv.2 = 0 then 0 else 1) = d + 1
  have hbij : ((signedPauliFinset (encodingStabilizer S Xbar Zbar)).filter fun xy ↦
      pauliSymplecticWeight xy.1 xy.2 = d + 1).card = src.card := by
    symm; refine Finset.card_bij
      (fun p _ ↦ (fun o ↦ Option.elim o p.1.1 p.2.1, fun o ↦ Option.elim o p.1.2 p.2.2))
      (fun p hp ↦ ?_) (fun _ _ _ _ heq ↦ ?_) (fun _ hxy ↦ ?_)
    · simp only [src, C, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
        mem_cosetSympFinset, true_and] at hp
      rcases hp with ⟨⟨U, hU, hr⟩, hw⟩
      have hWm := (mem_encodingStabilizer_encQuad_iff hS hC _).mpr ⟨p.1.1, p.1.2, U, hU, rfl⟩
      exact Finset.mem_filter.mpr ⟨mem_signedPauliFinset.mpr
        ((isSignedPauliMem_iff_hasSympReprIn hT _ _).mpr ((hasSympReprIn_def _ hT _ _).mpr
          ⟨_, hWm, hr ▸ pauliSymplecticRepr_encQuad hXm hZm p.1.1 p.1.2 (hS.1 hU) (hT.1 hWm)⟩)),
        by rw [pauliSymplecticWeight_optionElim]; exact hw⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
      exact Sigma.ext (Prod.ext (congrFun h1 none) (congrFun h2 none)) (heq_of_eq <|
        Prod.ext (funext fun s ↦ congrFun h1 (some s)) (funext fun s ↦ congrFun h2 (some s)))
    · simp only [Finset.mem_filter, mem_signedPauliFinset, isSignedPauliMem_iff_hasSympReprIn hT,
        hasSympReprIn_def] at hxy
      obtain ⟨⟨W, hW, hr⟩, hw⟩ := hxy
      have hWm : W ∈ Matrix.pauliGroup (Option σ) := hT.1 hW
      obtain ⟨u, v, U, hU, rfl⟩ := (mem_encodingStabilizer_encQuad_iff hS hC _).mp hW
      have hU' : U ∈ Matrix.pauliGroup σ := hS.1 hU
      have hxy_eq := (pauliSymplecticRepr_encQuad hXm hZm u v hU' hWm).symm.trans hr
      let ab := Matrix.pauliSymplecticRepr
        (⟨encCosetRep Xbar Zbar u v, encCosetRep_mem_pauliGroup hXm hZm u v⟩ * ⟨U, hU'⟩)
      exact ⟨⟨(u, v), ab⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨(mem_cosetSympFinset hS).mpr ⟨U, hU, rfl⟩,
          (pauliSymplecticWeight_optionElim u v ab.1 ab.2).symm.trans
            ((congrArg₂ pauliSymplecticWeight (congrArg Prod.fst hxy_eq)
              (congrArg Prod.snd hxy_eq)).trans hw)⟩⟩, hxy_eq⟩
  have hZ2 (f : ZMod 2 → ℕ) : (∑ x : ZMod 2, f x) = f 0 + f 1 := by
    rw [← Equiv.sum_comp finTwoEquivZModTwo, Fin.sum_univ_two]; rfl
  have hsum_src : src.card = w (0, 0) (d + 1) + w (1, 0) d + w (1, 1) d + w (0, 1) d := by
    rw [Finset.card_sigma, Fintype.sum_prod_type]
    simp only [hZ2, one_ne_zero, and_self, false_and, and_false, ↓reduceIte, add_zero,
      add_right_cancel_iff]; dsimp only [w]; ring
  have hnorm_card : ((normalizerSympFinset S).filter fun ab ↦
      pauliSymplecticWeight ab.1 ab.2 = d).card =
      w (0, 0) d + w (1, 0) d + w (1, 1) d + w (0, 1) d := by
    rw [normalizerSympFinset_eq_biUnion_encCosetRep hS hk hE, Finset.filter_biUnion,
      Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_of_subset_left (Finset.filter_subset
        _ _) (Finset.disjoint_of_subset_right (Finset.filter_subset _ _)
        (cosetSympFinset_disjoint_encCosetRep hS hE hne)), Fintype.sum_prod_type]
    simp only [hZ2]; dsimp only [w]; ring
  have hw0 (k) : w (0, 0) k =
      ((signedPauliFinset S).filter fun ab ↦ pauliSymplecticWeight ab.1 ab.2 = k).card := by
    simp [w, hC00]
  rw [hbij, hsum_src, hnorm_card, hw0 (d + 1), hw0 d]; ring

end EncPriv2

/-- Weight-`0` scalar `A`-enumerator of `encodingStabilizer` (Theorem 3.5, `d = 0`). -/
theorem scalarWeightA_encodingStabilizer_zero {σ : Type*} [Fintype σ] [DecidableEq σ] {S :
    Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) (hk :
    Module.finrank ℂ (stabilizerCodespace S) = 2) {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ) (hXh :
    Xbar.1.IsHermitian) (hZh : Zbar.1.IsHermitian) (hXc : ∀ U ∈ S, Xbar * U = U * Xbar) (hZc : ∀ U
    ∈ S, Zbar * U = U * Zbar) (hXZ : Xbar.1 * Zbar.1 = -(Zbar.1 * Xbar.1)) : scalarWeightA
    qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) 0 (stabilizerProjFin2 (encodingStabilizer S Xbar
    Zbar)) (stabilizerProjFin2 (encodingStabilizer S Xbar Zbar)) = (4 : ℂ)⁻¹ * scalarWeightA
    qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) 0 (stabilizerProjFin2 S) (stabilizerProjFin2 S) := by
  rw [scalarWeightA_stabilizerProjFin2 (isStabilizerSubgroup_encodingStabilizer hS hXm hZm hXh hZh
      hXc hZc hXZ) 0, scalarWeightA_stabilizerProjFin2 hS 0, hk,
    finrank_stabilizerCodespace_encodingStabilizer hS hk hXm hZm hXh hZh hXc hZc hXZ,
    filter_signedPauliFinset_zero S, filter_signedPauliFinset_zero _, Finset.card_singleton]
  norm_num

/-- **Theorem 3.5**: `A_{d+1}(Π_T) = ¼ A_{d+1}(Π_S) + ½ B_d(Π_S) - ¼ A_d(Π_S)`. -/
theorem scalarWeightA_encodingStabilizer_succ {σ : Type*} [Fintype σ] [DecidableEq σ] {S :
    Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) (hk :
    Module.finrank ℂ (stabilizerCodespace S) = 2) {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ) (hXh :
    Xbar.1.IsHermitian) (hZh : Zbar.1.IsHermitian) (hXc : ∀ U ∈ S, Xbar * U = U * Xbar) (hZc : ∀ U
    ∈ S, Zbar * U = U * Zbar) (hXZ : Xbar.1 * Zbar.1 = -(Zbar.1 * Xbar.1)) (d : ℕ) : scalarWeightA
    qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (d + 1) (stabilizerProjFin2 (encodingStabilizer S
    Xbar Zbar)) (stabilizerProjFin2 (encodingStabilizer S Xbar Zbar)) = (4 : ℂ)⁻¹ * scalarWeightA
    qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (d + 1) (stabilizerProjFin2 S) (stabilizerProjFin2 S)
    + (2 : ℂ)⁻¹ * scalarWeightB qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) d (stabilizerProjFin2 S)
    (stabilizerProjFin2 S) - (4 : ℂ)⁻¹ * scalarWeightA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) d
    (stabilizerProjFin2 S) (stabilizerProjFin2 S) := by
  have hcast := congrArg (Nat.cast (R := ℂ))
    (card_encodingStabilizer_filter_succ hS hk ⟨hXm, hZm, hXh, hZh, hXc, hZc, hXZ⟩ d)
  push_cast at hcast
  rw [scalarWeightA_stabilizerProjFin2 (isStabilizerSubgroup_encodingStabilizer hS hXm hZm hXh hZh
      hXc hZc hXZ) (d + 1), scalarWeightA_stabilizerProjFin2 hS (d + 1),
    scalarWeightB_stabilizerProjFin2 hS d, scalarWeightA_stabilizerProjFin2 hS d, hk,
    finrank_stabilizerCodespace_encodingStabilizer hS hk hXm hZm hXh hZh hXc hZc hXZ,
    eq_sub_of_add_eq hcast]; norm_num; ring

/-- Unnormalized Choi outer-product `|T_C⟩⟨T_C|` form of Theorem 3.5 (trace-2 factor `4`). -/
theorem scalarWeightA_ketBra_encodingStabilizer_succ {σ σ_A : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype σ_A] [DecidableEq σ_A] {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS :
    IsStabilizerSubgroup S) (hk : Module.finrank ℂ (stabilizerCodespace S) = 2) {Xbar Zbar :
    Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hXm : Xbar ∈ Matrix.pauliGroup σ) (hZm : Zbar ∈
    Matrix.pauliGroup σ) (hXh : Xbar.1.IsHermitian) (hZh : Zbar.1.IsHermitian) (hXc : ∀ U ∈ S,
    Xbar * U = U * Xbar) (hZc : ∀ U ∈ S, Zbar * U = U * Zbar) (hXZ : Xbar.1 * Zbar.1 = -(Zbar.1 *
    Xbar.1)) {U : Matrix (σ → ZMod 2) (Unit ⊕ σ_A → ZMod 2) ℂ} (hU : Uᴴ * U = 1) (hcode : ∀ b :
    ZMod 2, (U *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) (1 : ℂ)) ∈ stabilizerCodespace S)
    (hX_act : ∀ b : ZMod 2, Xbar.1 *ᵥ (U *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) (1 : ℂ))
    = U *ᵥ Pi.single (Sum.elim (fun _ ↦ b + 1) (fun _ ↦ 0)) (1 : ℂ)) (hZ_act : ∀ b : ZMod 2,
    Zbar.1 *ᵥ (U *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) (1 : ℂ)) = ((-1 : ℂ) ^ b.val) •
    (U *ᵥ Pi.single (Sum.elim (fun _ ↦ b) (fun _ ↦ 0)) (1 : ℂ))) (d : ℕ) : scalarWeightA
    qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (d + 1) ((ketBra (choiEncodingStateOption
    U)).submatrix (sitePiEquiv (Option σ)) (sitePiEquiv (Option σ))) ((ketBra
    (choiEncodingStateOption U)).submatrix (sitePiEquiv (Option σ)) (sitePiEquiv (Option σ))) =
    scalarWeightA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (d + 1) (stabilizerProjFin2 S)
    (stabilizerProjFin2 S) + 2 * scalarWeightB qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) d
    (stabilizerProjFin2 S) (stabilizerProjFin2 S) - scalarWeightA qubitPauliMat ((0 : Fin 2), (0 :
    Fin 2)) d (stabilizerProjFin2 S) (stabilizerProjFin2 S) := by
  have hsub : (ketBra (choiEncodingStateOption U)).submatrix (sitePiEquiv (Option σ))
      (sitePiEquiv (Option σ)) =
      (2 : ℂ) • stabilizerProjFin2 (encodingStabilizer S Xbar Zbar) := by
    ext; simp [stabilizerProjFin2_apply, stabilizerProjector_encodingStabilizer_eq_ketBra hS hk
      hXm hZm hXh hZh hXc hZc hXZ hU hcode hX_act hZ_act]
  rw [hsub, scalarWeightA_def]
  simp_rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, show ∀ x y : ℂ, 2 * x * (2 * y) =
    4 * (x * y) from fun _ _ ↦ by ring, ← Finset.mul_sum, ← scalarWeightA_def,
    scalarWeightA_encodingStabilizer_succ hS hk hXm hZm hXh hZh hXc hZc hXZ d]; ring

/-- Distance of `[[n, 1]]` code `S` via `¼ A_{d+1}(Π_S) < A_{d+1}(Π_T)` (Theorem 3.5). -/
theorem stabilizerMinDist_eq_sInf_encoding {σ : Type*} [Fintype σ] [DecidableEq σ] {S : Subgroup
    (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) (hk : Module.finrank ℂ
    (stabilizerCodespace S) = 2) {Xbar Zbar : Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hXm : Xbar ∈
    Matrix.pauliGroup σ) (hZm : Zbar ∈ Matrix.pauliGroup σ) (hXh : Xbar.1.IsHermitian) (hZh :
    Zbar.1.IsHermitian) (hXc : ∀ U ∈ S, Xbar * U = U * Xbar) (hZc : ∀ U ∈ S, Zbar * U = U * Zbar)
    (hXZ : Xbar.1 * Zbar.1 = -(Zbar.1 * Xbar.1)) : stabilizerMinDist S = sInf {d : ℕ | (4 : ℝ)⁻¹ *
    (scalarWeightA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (d + 1) (stabilizerProjFin2 S)
    (stabilizerProjFin2 S)).re < (scalarWeightA qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) (d + 1)
    (stabilizerProjFin2 (encodingStabilizer S Xbar Zbar)) (stabilizerProjFin2 (encodingStabilizer
    S Xbar Zbar))).re} := by
  have hT := isStabilizerSubgroup_encodingStabilizer hS hXm hZm hXh hZh hXc hZc hXZ
  have hkT := finrank_stabilizerCodespace_encodingStabilizer hS hk hXm hZm hXh hZh hXc hZc hXZ
  rw [stabilizerMinDist_eq_sInf_weight_ne hS]; congr 1; ext d
  have hcard := card_encodingStabilizer_filter_succ hS hk ⟨hXm, hZm, hXh, hZh, hXc, hZc, hXZ⟩ d
  have hsub := Finset.card_le_card (filter_signed_subset_normalizer hS d)
  simp only [Set.mem_ofPred_eq, scalarWeightB_stabilizerProjFin2 hS d,
    scalarWeightA_stabilizerProjFin2 hS d, scalarWeightA_stabilizerProjFin2 hS (d + 1),
    scalarWeightA_stabilizerProjFin2 hT (d + 1), hk, hkT]
  push_cast; simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero,
    sub_zero, ← mul_assoc]; norm_num; omega

end EncodingTensor

/-! ### 2. Section 3 invariant-ring membership -/

section InvariantRings

private lemma map_ofRealHom_macWilliamsAlgEquiv (q : ℕ) [NeZero q] (p : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.map Complex.ofRealHom (macWilliamsAlgEquiv ℝ q p) = MvPolynomial.aeval
      ![(q : ℂ)⁻¹ • (MvPolynomial.X 0 + ((q : ℂ) ^ 2 - 1) • MvPolynomial.X 1),
        (q : ℂ)⁻¹ • (MvPolynomial.X 0 - MvPolynomial.X 1)]
      (MvPolynomial.map Complex.ofRealHom p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq,
      MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | mul_X _ i hp =>
    rw [map_mul, map_mul, hp, map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X]; congr 1
    fin_cases i <;> dsimp <;> simp [macWilliamsAlgEquiv_X_zero, macWilliamsAlgEquiv_X_one,
      Algebra.smul_def, MvPolynomial.algebraMap_eq]

private lemma map_ofRealHom_signFlipAlgEquiv (p : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.map Complex.ofRealHom (signFlipAlgEquiv ℝ p) =
      signFlipAlgEquiv ℂ (MvPolynomial.map Complex.ofRealHom p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq,
      MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | mul_X _ i hp =>
    fin_cases i <;> simp [map_mul, hp, signFlipAlgEquiv_X_zero, signFlipAlgEquiv_X_one]

/-- The real homogeneous `A`-enumerator of `|ψ⟩⟨ψ|` is MacWilliams-invariant (lines 300–303). -/
theorem homScalarEnumA_ketBra_mem_macWilliamsInvariantSubalgebra {σ α ι : Type*} [Fintype σ]
    [DecidableEq σ] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] {op : ι → Matrix α α
    ℂ} {idIdx : ι} {commPhase : ι → ι → ℂ} {rootOrder : ℕ} (hE : IsErrorBasis op idIdx commPhase
    rootOrder) [NeZero (Fintype.card α)] (ψ : (σ → α) → ℂ) {p : MvPolynomial (Fin 2) ℝ} (hp :
    MvPolynomial.map Complex.ofRealHom p = homScalarEnumA op idIdx (ketBra ψ) (ketBra ψ)) : p ∈
    macWilliamsInvariantSubalgebra ℝ (Fintype.card α) := by
  rw [mem_macWilliamsInvariantSubalgebra]
  refine MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective ?_
  rw [map_ofRealHom_macWilliamsAlgEquiv, hp, ← homScalarEnumB_eq_aeval_homScalarEnumA hE,
    ← homScalarEnumA_ketBra_eq_homScalarEnumB]

/-- Real homogeneous `A`-enumerator of `|ψ⟩⟨ψ|` lies in MacWilliams adjoin (line 303). -/
theorem homScalarEnumA_ketBra_mem_adjoin {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [DecidableEq α] [Fintype ι] [DecidableEq ι] {op : ι → Matrix α α ℂ} {idIdx : ι} {commPhase : ι
    → ι → ℂ} {rootOrder : ℕ} (hE : IsErrorBasis op idIdx commPhase rootOrder) (ψ : (σ → α) → ℂ) {p
    : MvPolynomial (Fin 2) ℝ} (hp : MvPolynomial.map Complex.ofRealHom p = homScalarEnumA op idIdx
    (ketBra ψ) (ketBra ψ)) : p ∈ Algebra.adjoin ℝ {macWilliamsGen₁ ℝ (Fintype.card α),
    macWilliamsGen₂ ℝ (Fintype.card α)} := by
  have : NeZero (Fintype.card α) := ⟨hE.card_carrier_pos.ne'⟩
  rw [← macWilliamsInvariantSubalgebra_eq_adjoin]
  exact homScalarEnumA_ketBra_mem_macWilliamsInvariantSubalgebra hE ψ hp

/-- At `q = 2`, real homogeneous `A`-enumerator of `|ψ⟩⟨ψ|` lies in `ℝ[w + z, w^2 + 3z^2]`. -/
theorem homScalarEnumA_ketBra_mem_adjoin_two {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype
    α] [DecidableEq α] [Fintype ι] [DecidableEq ι] {op : ι → Matrix α α ℂ} {idIdx : ι} {commPhase
    : ι → ι → ℂ} {rootOrder : ℕ} (hE : IsErrorBasis op idIdx commPhase rootOrder) (hq :
    Fintype.card α = 2) (ψ : (σ → α) → ℂ) {p : MvPolynomial (Fin 2) ℝ} (hp : MvPolynomial.map
    Complex.ofRealHom p = homScalarEnumA op idIdx (ketBra ψ) (ketBra ψ)) : p ∈ Algebra.adjoin ℝ
    {MvPolynomial.X 0 + MvPolynomial.X 1, (MvPolynomial.X 0) ^ 2 + 3 • (MvPolynomial.X 1) ^ 2} := by
  have : NeZero (Fintype.card α) := ⟨hE.card_carrier_pos.ne'⟩
  have hmem := homScalarEnumA_ketBra_mem_macWilliamsInvariantSubalgebra hE ψ hp
  have heq : ∀ (q : ℕ) [NeZero q], q = 2 →
      macWilliamsInvariantSubalgebra ℝ q = macWilliamsInvariantSubalgebra ℝ 2 := by
    rintro _ _ rfl; rfl
  rw [← macWilliamsInvariantSubalgebra_two_eq_adjoin, ← heq (Fintype.card α) hq]
  exact hmem

/-- For a `[[n, 0]]` stabilizer state (`dim = 1`), `signedPauliFinset = normalizerSympFinset`. -/
theorem signedPauliFinset_eq_normalizerSympFinset_of_finrank_eq_one {σ : Type*} [Fintype σ]
    [DecidableEq σ] {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup
    S) (hk : Module.finrank ℂ (stabilizerCodespace S) = 1) : signedPauliFinset S =
    normalizerSympFinset S := by
  refine Finset.eq_of_subset_of_card_le (fun _ h ↦ mem_normalizerSympFinset.mpr
    ((mem_signedPauliFinset.mp h).normalizerSympMem hS)) ?_
  rw [card_signedPauliFinset hS, card_normalizerSympFinset hS, hk, one_mul,
    ← natCard_mul_finrank_stabilizerCodespace hS, hk, mul_one]

/-- For a `[[n, 0]]` stabilizer state (`dim = 1`), normalizer and stabilizer coincide. -/
theorem normalizerSympMem_iff_isSignedPauliMem_of_finrank_eq_one {σ : Type*} [Fintype σ]
    [DecidableEq σ] {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup
    S) (hk : Module.finrank ℂ (stabilizerCodespace S) = 1) (a b : σ → ZMod 2) : normalizerSympMem
    S a b ↔ isSignedPauliMem S a b := by
  simpa [mem_signedPauliFinset, mem_normalizerSympFinset] using Finset.ext_iff.mp
    (signedPauliFinset_eq_normalizerSympFinset_of_finrank_eq_one hS hk).symm (a, b)

/-- Real homogeneous `A`-enumerator of an even `[[n, 0]]` stabilizer state lies in `D₆` ring. -/
theorem homScalarEnumA_evenStabilizer_mem_d6InvariantSubalgebra {σ : Type*} [Fintype σ]
    [DecidableEq σ] {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup
    S) (hk : Module.finrank ℂ (stabilizerCodespace S) = 1) (heven : ∀ (U : Matrix.unitaryGroup (σ
    → ZMod 2) ℂ) (hU : U ∈ S), Even (pauliWeight ⟨U, hS.1 hU⟩)) {p : MvPolynomial (Fin 2) ℝ} (hp :
    MvPolynomial.map Complex.ofRealHom p = homScalarEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
    (stabilizerProjFin2 S) (stabilizerProjFin2 S)) : p ∈ d6InvariantSubalgebra ℝ := by
  have heq_set := signedPauliFinset_eq_normalizerSympFinset_of_finrank_eq_one hS hk
  have hA := homScalarEnumA_stabilizerProjFin2 hS; have hB := homScalarEnumB_stabilizerProjFin2 hS
  rw [hk] at hA hB; simp only [Nat.cast_one, one_pow, inv_one, one_smul] at hA hB
  rw [mem_d6InvariantSubalgebra]
  refine ⟨MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective ?_,
    MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective ?_⟩
  · have hmw := homScalarEnumB_eq_aeval_homScalarEnumA isErrorBasis_qubitPauliMat
      (stabilizerProjFin2 S) (stabilizerProjFin2 S)
    simp only [Fintype.card_fin] at hmw
    rw [map_ofRealHom_macWilliamsAlgEquiv, hp, ← hmw, hB, ← heq_set, ← hA]
  · rw [map_ofRealHom_signFlipAlgEquiv, hp, hA, map_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rcases Nat.even_or_odd d with hd | hd
    · simp only [map_mul, map_pow, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
        signFlipAlgEquiv_X_zero, signFlipAlgEquiv_X_one, hd.neg_pow]
    · have hempty : ((signedPauliFinset S).filter fun ab ↦
          pauliSymplecticWeight ab.1 ab.2 = d) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun ab hab heq ↦ Nat.not_even_iff_odd.mpr hd <|
          let ⟨U, hU, hr⟩ := (hasSympReprIn_def S hS _ _).mp
            ((isSignedPauliMem_iff_hasSympReprIn hS _ _).mp (mem_signedPauliFinset.mp hab))
          heq ▸ (by rw [← congrArg Prod.fst hr, ← congrArg Prod.snd hr, ← pauliWeight_def]
                    exact heven U hU)
      simp [hempty]

/-- Real homogeneous `A`-enumerator of an even `[[n, 0]]` stabilizer state lies in `D₆` adjoin. -/
theorem homScalarEnumA_evenStabilizer_mem_adjoin {σ : Type*} [Fintype σ] [DecidableEq σ] {S :
    Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S) (hk :
    Module.finrank ℂ (stabilizerCodespace S) = 1) (heven : ∀ (U : Matrix.unitaryGroup (σ → ZMod 2)
    ℂ) (hU : U ∈ S), Even (pauliWeight ⟨U, hS.1 hU⟩)) {p : MvPolynomial (Fin 2) ℝ} (hp :
    MvPolynomial.map Complex.ofRealHom p = homScalarEnumA qubitPauliMat ((0 : Fin 2), (0 : Fin 2))
    (stabilizerProjFin2 S) (stabilizerProjFin2 S)) : p ∈ Algebra.adjoin ℝ {evenTensorGen₁ ℝ,
    evenTensorGen₂ ℝ} := by
  rw [← d6InvariantSubalgebra_eq_adjoin]
  exact homScalarEnumA_evenStabilizer_mem_d6InvariantSubalgebra hS hk heven hp

end InvariantRings

end Papers.arxiv_2211_02756
