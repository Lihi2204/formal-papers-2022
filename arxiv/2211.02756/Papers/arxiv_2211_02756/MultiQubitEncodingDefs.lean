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

public import Papers.arxiv_2211_02756.StabilizerCleaning

/-!
# Multi-Qubit Encoding Definitions and Coset Membership (`arXiv:2211.02756`)

Definitions and foundational algebraic lemmas for the `[[n, k]]` multi-qubit Choi encoding
stabilizer `encodingStabilizerK`, sum-indexed Kronecker unitaries `sumKronUnitary`, logical leg
substructures `logicalLegs`, site encoding generators `siteEncOp`, and the exact coset
characterization `mem_encodingStabilizerK_iff` under standard Lean axioms.
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_02756

open QuantumInformation QuantumCode
open Matrix (unitaryGroup pauliGroup pauliSymplecticRepr pauliHermOp pauliOp pauliHermSingle)

/-! ### Private algebraic helpers -/

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl

private lemma complex_I_pow_val_add (r₁ r₂ : ZMod 4) :
    Complex.I ^ r₁.val * Complex.I ^ r₂.val = Complex.I ^ (r₁ + r₂).val := by
  have h4 : ∀ k : ℕ, Complex.I ^ (k % 4) = Complex.I ^ k := fun k ↦ by
    have h : (Complex.I : ℂ) ^ 4 = 1 := by simp [show (4 : ℕ) = 2 * 2 from rfl]
    conv_rhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, h, one_pow, mul_one]
  rw [← pow_add, ZMod.val_add, h4]

private lemma unitary_pow_val_add {α : Type*} [Monoid α] {g : α} (hg : g ^ 2 = 1)
    (x y : ZMod 2) : g ^ (x + y).val = g ^ x.val * g ^ y.val := by
  have hg' : g * g = 1 := by simpa [sq] using hg
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
    simp [show (1 : ZMod 2).val = 1 from rfl, show (1 : ZMod 2) + 1 = 0 from by decide, hg']

private lemma unitary_mul_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    (U : unitaryGroup α ℂ) : U.1 * U.1ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2

private lemma unitary_hermitian_sq {σ : Type*} [Fintype σ] [DecidableEq σ]
    {U : unitaryGroup (σ → ZMod 2) ℂ} (hU : U.1.IsHermitian) : U.1 * U.1 = 1 := by
  simpa [hU.eq] using unitary_mul_conjTranspose U

/-! ### 1. Sum-indexed Kronecker unitary `sumKronUnitary` -/

private lemma prodToSumMatrix_one_one {σ₁ σ₂ : Type*} [Fintype σ₁] [Fintype σ₂] :
    prodToSumMatrix (1 : Matrix (σ₁ → ZMod 2) (σ₁ → ZMod 2) ℂ)
      (1 : Matrix (σ₂ → ZMod 2) (σ₂ → ZMod 2) ℂ) = 1 := by
  classical
  ext y x; simp only [prodToSumMatrix_apply, Matrix.one_apply, funext_iff, Sum.forall]
  split_ifs <;> simp_all

section SumKronUnitary

variable {σ₁ σ₂ : Type*} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₂] [DecidableEq σ₂]

/-- Tensor product `A ⊗ B` of unitaries on `σ₁ → ZMod 2` and `σ₂ → ZMod 2`. -/
def sumKronUnitary (A : unitaryGroup (σ₁ → ZMod 2) ℂ) (B : unitaryGroup (σ₂ → ZMod 2) ℂ) :
    unitaryGroup (σ₁ ⊕ σ₂ → ZMod 2) ℂ :=
  ⟨prodToSumMatrix A.1 B.1, Matrix.mem_unitaryGroup_iff.mpr <| by
    rw [Matrix.star_eq_conjTranspose, prodToSumMatrix_conjTranspose, prodToSumMatrix_mul,
      unitary_mul_conjTranspose A, unitary_mul_conjTranspose B, prodToSumMatrix_one_one]⟩

theorem sumKronUnitary_def (A : unitaryGroup (σ₁ → ZMod 2) ℂ) (B : unitaryGroup (σ₂ → ZMod 2) ℂ) :
    (sumKronUnitary A B : Matrix (σ₁ ⊕ σ₂ → ZMod 2) (σ₁ ⊕ σ₂ → ZMod 2) ℂ) =
      prodToSumMatrix A.1 B.1 := by rfl

@[simp, grind =] theorem sumKronUnitary_apply (A : unitaryGroup (σ₁ → ZMod 2) ℂ)
    (B : unitaryGroup (σ₂ → ZMod 2) ℂ) (y x : σ₁ ⊕ σ₂ → ZMod 2) :
    (sumKronUnitary A B : Matrix (σ₁ ⊕ σ₂ → ZMod 2) (σ₁ ⊕ σ₂ → ZMod 2) ℂ) y x =
      A.1 (y ∘ Sum.inl) (x ∘ Sum.inl) * B.1 (y ∘ Sum.inr) (x ∘ Sum.inr) := by
  simp [sumKronUnitary_def]

@[simp] theorem sumKronUnitary_mul (A₁ A₂ : unitaryGroup (σ₁ → ZMod 2) ℂ)
    (B₁ B₂ : unitaryGroup (σ₂ → ZMod 2) ℂ) :
    sumKronUnitary A₁ B₁ * sumKronUnitary A₂ B₂ = sumKronUnitary (A₁ * A₂) (B₁ * B₂) :=
  Subtype.ext <| by rw [Submonoid.coe_mul, sumKronUnitary_def, sumKronUnitary_def,
    sumKronUnitary_def, prodToSumMatrix_mul]; rfl

@[simp] theorem sumKronUnitary_one_one :
    sumKronUnitary (1 : unitaryGroup (σ₁ → ZMod 2) ℂ) (1 : unitaryGroup (σ₂ → ZMod 2) ℂ) = 1 :=
  Subtype.ext prodToSumMatrix_one_one

private lemma sumKronUnitary_pauliOp_eq {A : unitaryGroup (σ₁ → ZMod 2) ℂ}
    {B : unitaryGroup (σ₂ → ZMod 2) ℂ} {rA rB : ZMod 4} {aA bA : σ₁ → ZMod 2}
    {aB bB : σ₂ → ZMod 2} (hA : A.1 = (Complex.I ^ rA.val) • pauliOp aA bA)
    (hB : B.1 = (Complex.I ^ rB.val) • pauliOp aB bB) :
    (sumKronUnitary A B : Matrix (σ₁ ⊕ σ₂ → ZMod 2) (σ₁ ⊕ σ₂ → ZMod 2) ℂ) =
      (Complex.I ^ (rA + rB).val) • pauliOp (Sum.elim aA aB) (Sum.elim bA bB) := by
  ext y x; simp only [sumKronUnitary_apply, hA, hB, Matrix.smul_apply, smul_eq_mul,
    Matrix.pauliOp_def, Matrix.piKronecker_apply, Fintype.prod_sum_type, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr, ← complex_I_pow_val_add]; ring

/-- Tensor product of Pauli-group elements stays in `Matrix.pauliGroup (σ₁ ⊕ σ₂)`. -/
theorem sumKronUnitary_mem_pauliGroup {A : unitaryGroup (σ₁ → ZMod 2) ℂ}
    {B : unitaryGroup (σ₂ → ZMod 2) ℂ} (hA : A ∈ pauliGroup σ₁) (hB : B ∈ pauliGroup σ₂) :
    sumKronUnitary A B ∈ pauliGroup (σ₁ ⊕ σ₂) := by
  obtain ⟨rA, _, _, hA'⟩ := Matrix.mem_pauliGroup_iff.mp hA
  obtain ⟨rB, _, _, hB'⟩ := Matrix.mem_pauliGroup_iff.mp hB
  exact Matrix.mem_pauliGroup_iff.mpr ⟨rA + rB, _, _, sumKronUnitary_pauliOp_eq hA' hB'⟩

theorem pauliSymplecticRepr_sumKronUnitary_of_mem {A : unitaryGroup (σ₁ → ZMod 2) ℂ}
    {B : unitaryGroup (σ₂ → ZMod 2) ℂ} (hA : A ∈ pauliGroup σ₁) (hB : B ∈ pauliGroup σ₂)
    (hmem : sumKronUnitary A B ∈ pauliGroup (σ₁ ⊕ σ₂)) :
    pauliSymplecticRepr ⟨sumKronUnitary A B, hmem⟩ =
      (Sum.elim (pauliSymplecticRepr ⟨A, hA⟩).1 (pauliSymplecticRepr ⟨B, hB⟩).1,
       Sum.elim (pauliSymplecticRepr ⟨A, hA⟩).2 (pauliSymplecticRepr ⟨B, hB⟩).2) :=
  (Matrix.pauliSymplecticRepr_eq_iff _ _ _).mpr ⟨Matrix.pauliPhase ⟨A, hA⟩ +
    Matrix.pauliPhase ⟨B, hB⟩, sumKronUnitary_pauliOp_eq
      (Matrix.pauliGroup_coe_eq_phase_smul_pauliOp ⟨A, hA⟩)
      (Matrix.pauliGroup_coe_eq_phase_smul_pauliOp ⟨B, hB⟩)⟩

@[simp] theorem pauliSymplecticRepr_sumKronUnitary {A : unitaryGroup (σ₁ → ZMod 2) ℂ}
    {B : unitaryGroup (σ₂ → ZMod 2) ℂ} (hA : A ∈ pauliGroup σ₁) (hB : B ∈ pauliGroup σ₂) :
    pauliSymplecticRepr ⟨sumKronUnitary A B, sumKronUnitary_mem_pauliGroup hA hB⟩ =
      (Sum.elim (pauliSymplecticRepr ⟨A, hA⟩).1 (pauliSymplecticRepr ⟨B, hB⟩).1,
       Sum.elim (pauliSymplecticRepr ⟨A, hA⟩).2 (pauliSymplecticRepr ⟨B, hB⟩).2) :=
  pauliSymplecticRepr_sumKronUnitary_of_mem hA hB _

/-- Left injectivity of `sumKronUnitary`. -/
theorem sumKronUnitary_inj_left {A₁ A₂ : unitaryGroup (σ₁ → ZMod 2) ℂ}
    {B : unitaryGroup (σ₂ → ZMod 2) ℂ} (h : sumKronUnitary A₁ B = sumKronUnitary A₂ B) :
    A₁ = A₂ := by
  have ⟨c, hc⟩ : ∃ c : σ₂ → ZMod 2, B.1 0 c ≠ 0 := by
    by_contra! h0; have h1 := congr_fun₂ (unitary_mul_conjTranspose B) 0 0
    simp [Matrix.mul_apply, h0] at h1
  refine Subtype.ext (Matrix.ext fun y x ↦ mul_right_cancel₀ hc ?_)
  have h' := congr_fun₂ (congrArg Subtype.val h) (Sum.elim y 0) (Sum.elim x c)
  rwa [sumKronUnitary_apply, sumKronUnitary_apply] at h'

theorem sumKronUnitary_smul_eq (c₁ c₂ : ℂ) {A A' : unitaryGroup (σ₁ → ZMod 2) ℂ}
    {B B' : unitaryGroup (σ₂ → ZMod 2) ℂ} (hc : c₁ * c₂ = 1)
    (hA : A.1 = c₁ • A'.1) (hB : B.1 = c₂ • B'.1) : sumKronUnitary A B = sumKronUnitary A' B' :=
  Subtype.ext <| Matrix.ext fun _ _ ↦ by simp [sumKronUnitary_apply, hA, hB, mul_mul_mul_comm, hc]

end SumKronUnitary

/-! ### 2. Multi-qubit logical operator family and `encodingStabilizerK` -/

section EncodingStabilizerK

/-- Logical leg subset `Sum.inr '' univ` of the Choi encoding state qubits `σ ⊕ σ_L`. -/
def logicalLegs (σ σ_L : Type*) [Fintype σ_L] [DecidableEq (σ ⊕ σ_L)] : Finset (σ ⊕ σ_L) :=
  Finset.univ.image Sum.inr

@[simp] theorem mem_logicalLegs_iff {σ σ_L : Type*} [Fintype σ_L] [DecidableEq (σ ⊕ σ_L)]
    {s : σ ⊕ σ_L} : s ∈ logicalLegs σ σ_L ↔ ∃ j : σ_L, Sum.inr j = s := by simp [logicalLegs]

theorem inr_mem_logicalLegs {σ σ_L : Type*} [Fintype σ_L] [DecidableEq (σ ⊕ σ_L)]
    (j : σ_L) : Sum.inr j ∈ logicalLegs σ σ_L := mem_logicalLegs_iff.mpr ⟨j, rfl⟩

theorem not_inl_mem_logicalLegs {σ σ_L : Type*} [Fintype σ_L] [DecidableEq (σ ⊕ σ_L)]
    (s : σ) : Sum.inl s ∉ logicalLegs σ σ_L := by simp

/-- Canonical equivalence identifying logical qubit index `σ_L` with `logicalLegs σ σ_L`. -/
def logicalLegEquiv (σ σ_L : Type*) [Fintype σ_L] [DecidableEq (σ ⊕ σ_L)] :
    σ_L ≃ logicalLegs σ σ_L where
  toFun j := ⟨Sum.inr j, inr_mem_logicalLegs j⟩
  invFun s := match hs : s.1 with
    | Sum.inr j => j | Sum.inl x => absurd (hs ▸ s.2) (not_inl_mem_logicalLegs x)
  left_inv _ := rfl
  right_inv s := by rcases s with ⟨_ | _, h⟩ <;> [exact absurd h (not_inl_mem_logicalLegs _); rfl]

@[simp] theorem coe_logicalLegEquiv {σ σ_L : Type*} [Fintype σ_L] [DecidableEq (σ ⊕ σ_L)]
    (j : σ_L) : (logicalLegEquiv σ σ_L j : σ ⊕ σ_L) = Sum.inr j := by rfl

@[simp] theorem logicalLegEquiv_symm_inr {σ σ_L : Type*} [Fintype σ_L] [DecidableEq (σ ⊕ σ_L)]
    (j : σ_L) (h : Sum.inr j ∈ logicalLegs σ σ_L) :
    (logicalLegEquiv σ σ_L).symm ⟨Sum.inr j, h⟩ = j := by rfl

variable {σ σ_L : Type*} [Fintype σ] [DecidableEq σ]

/-- Single-logical-qubit encoded Pauli operator on the physical register `σ`. -/
def encLogicalOp (Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ) (j : σ_L) (a b : ZMod 2) :
    unitaryGroup (σ → ZMod 2) ℂ :=
  if a = 0 then (if b = 0 then 1 else Zbar j)
  else (if b = 0 then Xbar j else negOneUnitary σ * ybarUnitary (Xbar j) (Zbar j))

theorem encLogicalOp_def (Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ) (j : σ_L)
    (a b : ZMod 2) : encLogicalOp Xbar Zbar j a b = if a = 0 then (if b = 0 then 1 else Zbar j)
      else (if b = 0 then Xbar j else negOneUnitary σ * ybarUnitary (Xbar j) (Zbar j)) := by rfl

@[simp] theorem encLogicalOp_zero_zero (Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ)
    (j : σ_L) : encLogicalOp Xbar Zbar j 0 0 = 1 := by simp [encLogicalOp]

@[simp] theorem encLogicalOp_one_zero (Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ)
    (j : σ_L) : encLogicalOp Xbar Zbar j 1 0 = Xbar j := by simp [encLogicalOp]

@[simp] theorem encLogicalOp_zero_one (Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ)
    (j : σ_L) : encLogicalOp Xbar Zbar j 0 1 = Zbar j := by simp [encLogicalOp]

@[simp] theorem encLogicalOp_one_one (Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ) (j : σ_L) :
    encLogicalOp Xbar Zbar j 1 1 = negOneUnitary σ * ybarUnitary (Xbar j) (Zbar j) := by
  simp [encLogicalOp]

private structure EncCommHyp (S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ))
    (Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ) : Prop where
  hS : IsStabilizerSubgroup S
  hXh : ∀ j, (Xbar j).1.IsHermitian
  hZh : ∀ j, (Zbar j).1.IsHermitian
  hXc : ∀ j, ∀ U ∈ S, Xbar j * U = U * Xbar j
  hZc : ∀ j, ∀ U ∈ S, Zbar j * U = U * Zbar j
  hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1)
  hXX_diff : ∀ j l, j ≠ l → Xbar j * Xbar l = Xbar l * Xbar j
  hZZ_diff : ∀ j l, j ≠ l → Zbar j * Zbar l = Zbar l * Zbar j
  hXZ_diff : ∀ j l, j ≠ l → Xbar j * Zbar l = Zbar l * Xbar j

private lemma encLogicalOp_mem_pauliGroup {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : ∀ j, Xbar j ∈ pauliGroup σ) (hZm : ∀ j, Zbar j ∈ pauliGroup σ)
    (j : σ_L) (a b : ZMod 2) : encLogicalOp Xbar Zbar j a b ∈ pauliGroup σ := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [one_mem, hXm j, hZm j,
      mul_mem (negOneUnitary_mem_pauliGroup σ) (ybarUnitary_mem_pauliGroup (hXm j) (hZm j))]

private lemma encLogicalOp_comm_diff {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)}
    {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ} (hC : EncCommHyp S Xbar Zbar)
    {j l : σ_L} (hne : j ≠ l) (a b c d : ZMod 2) :
    Commute (encLogicalOp Xbar Zbar j a b) (encLogicalOp Xbar Zbar l c d) := by
  have cyb {A B C : unitaryGroup (σ → ZMod 2) ℂ} (hA : Commute A C) (hB : Commute B C) :
      Commute (ybarUnitary A B) C := Subtype.ext <| by
    have ha := congrArg Subtype.val hA.eq; have hb := congrArg Subtype.val hB.eq
    simp only [Submonoid.coe_mul, coe_ybarUnitary, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc] at ha hb ⊢; rw [hb, ← Matrix.mul_assoc A.1 C.1, ha, Matrix.mul_assoc]
  have cL (i : σ_L) (u v : ZMod 2) (C : unitaryGroup (σ → ZMod 2) ℂ)
      (h1 : Commute (Xbar i) C) (h2 : Commute (Zbar i) C) :
      Commute (encLogicalOp Xbar Zbar i u v) C := by
    have hcN : Commute (negOneUnitary σ) C := Subtype.ext (by simp)
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl
    · simp
    · rw [encLogicalOp_zero_one]; exact h2
    · rw [encLogicalOp_one_zero]; exact h1
    · rw [encLogicalOp_one_one]; exact hcN.mul_left (cyb h1 h2)
  exact cL j a b _ (cL l c d (Xbar j) (hC.hXX_diff j l hne).symm (hC.hXZ_diff j l hne).symm).symm
    (cL l c d (Zbar j) (hC.hXZ_diff l j hne.symm) (hC.hZZ_diff j l hne).symm).symm

private lemma encLogicalOp_comm_S {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)}
    {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ} (hC : EncCommHyp S Xbar Zbar)
    (j : σ_L) (a b : ZMod 2) {U : unitaryGroup (σ → ZMod 2) ℂ} (hU : U ∈ S) :
    Commute (encLogicalOp Xbar Zbar j a b) U := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp
  · rw [encLogicalOp_zero_one]; exact hC.hZc j U hU
  · rw [encLogicalOp_one_zero]; exact hC.hXc j U hU
  · rw [encLogicalOp_one_one]; refine Subtype.ext ?_
    have hcX := congrArg Subtype.val (hC.hXc j U hU)
    have hcZ := congrArg Subtype.val (hC.hZc j U hU)
    simp only [Submonoid.coe_mul, coe_negOneUnitary, coe_ybarUnitary, neg_one_mul,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      at hcX hcZ ⊢; rw [hcZ, ← Matrix.mul_assoc (Xbar j).1 U.1, hcX, Matrix.mul_assoc]

section ProdK

variable [Fintype σ_L]

private def encLogicalProdK {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)}
    {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ} (hC : EncCommHyp S Xbar Zbar)
    (u v : σ_L → ZMod 2) : unitaryGroup (σ → ZMod 2) ℂ :=
  Finset.univ.noncommProd (fun j ↦ encLogicalOp Xbar Zbar j (u j) (v j))
    fun {_} _ {_} _ hne ↦ encLogicalOp_comm_diff hC hne _ _ _ _

private lemma encLogicalProdK_mem_pauliGroup {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)}
    {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ} (hC : EncCommHyp S Xbar Zbar)
    (hXm : ∀ j, Xbar j ∈ pauliGroup σ) (hZm : ∀ j, Zbar j ∈ pauliGroup σ)
    (u v : σ_L → ZMod 2) : encLogicalProdK hC u v ∈ pauliGroup σ :=
  Subgroup.noncommProd_mem _ _ fun j _ ↦ encLogicalOp_mem_pauliGroup hXm hZm j _ _

private lemma pauliSymplecticRepr_encLogicalProdK
    {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)} {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ}
    (hC : EncCommHyp S Xbar Zbar) (hXm : ∀ j, Xbar j ∈ pauliGroup σ)
    (hZm : ∀ j, Zbar j ∈ pauliGroup σ) (u v : σ_L → ZMod 2) :
    pauliSymplecticRepr ⟨encLogicalProdK hC u v,
        encLogicalProdK_mem_pauliGroup hC hXm hZm u v⟩ =
      ∑ j : σ_L, (u j • pauliSymplecticRepr ⟨Xbar j, hXm j⟩ +
        v j • pauliSymplecticRepr ⟨Zbar j, hZm j⟩) := by
  let sympHom : pauliGroup σ →* Multiplicative ((σ → ZMod 2) × (σ → ZMod 2)) :=
    { toFun := fun U ↦ Multiplicative.ofAdd (pauliSymplecticRepr U)
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp [Matrix.pauliSymplecticRepr_mul] }
  have hcP : ((Finset.univ : Finset σ_L) : Set σ_L).Pairwise (Function.onFun Commute fun j ↦
      (⟨encLogicalOp Xbar Zbar j (u j) (v j), encLogicalOp_mem_pauliGroup hXm hZm j _ _⟩ :
        pauliGroup σ)) :=
    fun {_} _ {_} _ hne ↦ Subtype.ext <| (encLogicalOp_comm_diff hC hne _ _ _ _).eq
  have heq : (⟨encLogicalProdK hC u v,
      encLogicalProdK_mem_pauliGroup hC hXm hZm u v⟩ : pauliGroup σ) =
      Finset.univ.noncommProd _ hcP :=
    Subtype.ext (Finset.univ.map_noncommProd _ hcP (pauliGroup σ).subtype).symm
  have hOp (j : σ_L) : pauliSymplecticRepr ⟨encLogicalOp Xbar Zbar j (u j) (v j),
      encLogicalOp_mem_pauliGroup hXm hZm j (u j) (v j)⟩ = u j • pauliSymplecticRepr
        ⟨Xbar j, hXm j⟩ + v j • pauliSymplecticRepr ⟨Zbar j, hZm j⟩ := by
    rcases zmod2_cases (u j) with hu | hu <;> rcases zmod2_cases (v j) with hv | hv
    · rw [show (⟨encLogicalOp Xbar Zbar j (u j) (v j), _⟩ : pauliGroup σ) = 1 from
        Subtype.ext <| Subtype.ext <| by simp [hu, hv]]; simp [hu, hv]
    · rw [show (⟨encLogicalOp Xbar Zbar j (u j) (v j), _⟩ : pauliGroup σ) =
        ⟨Zbar j, hZm j⟩ from Subtype.ext <| Subtype.ext <| by simp [hu, hv]]; simp [hu, hv]
    · rw [show (⟨encLogicalOp Xbar Zbar j (u j) (v j), _⟩ : pauliGroup σ) =
        ⟨Xbar j, hXm j⟩ from Subtype.ext <| Subtype.ext <| by simp [hu, hv]]; simp [hu, hv]
    · rw [show (⟨encLogicalOp Xbar Zbar j (u j) (v j), _⟩ : pauliGroup σ) =
          ⟨negOneUnitary σ, negOneUnitary_mem_pauliGroup σ⟩ *
            ⟨ybarUnitary (Xbar j) (Zbar j), ybarUnitary_mem_pauliGroup (hXm j) (hZm j)⟩ from
          Subtype.ext <| Subtype.ext <| by simp [hu, hv, Submonoid.coe_mul],
        Matrix.pauliSymplecticRepr_mul, pauliSymplecticRepr_negOneUnitary,
        pauliSymplecticRepr_ybarUnitary (hXm j) (hZm j)]; simp [hu, hv]
  have hmap := congrArg Multiplicative.toAdd (Finset.univ.map_noncommProd _ hcP sympHom)
  rw [← heq] at hmap; simpa [sympHom, Finset.noncommProd_eq_prod, toAdd_prod, hOp] using hmap

end ProdK

variable [Fintype σ_L] [DecidableEq σ_L]

/-- Single-site encoding stabilizer generator `encLogicalOp ⊗ P_j(a, b)` on `σ ⊕ σ_L`. -/
def siteEncOp (Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ) (j : σ_L) (a b : ZMod 2) :
    unitaryGroup (σ ⊕ σ_L → ZMod 2) ℂ :=
  sumKronUnitary (encLogicalOp Xbar Zbar j a b) (pauliHermOpUnitary (Pi.single j a) (Pi.single j b))

theorem siteEncOp_def (Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ) (j : σ_L) (a b : ZMod 2) :
    siteEncOp Xbar Zbar j a b = sumKronUnitary (encLogicalOp Xbar Zbar j a b)
      (pauliHermOpUnitary (Pi.single j a) (Pi.single j b)) := by rfl

theorem pauliHermOpUnitary_zero_zero (ι : Type*) [Fintype ι] [DecidableEq ι] :
    pauliHermOpUnitary (0 : ι → ZMod 2) 0 = 1 := Subtype.ext <| by
  rw [coe_pauliHermOpUnitary, Matrix.pauliHermOp_eq_smul_pauliOp, Matrix.pauliOp_zero_zero]; simp

theorem pauliHermOpUnitary_sq (a b : σ_L → ZMod 2) :
    pauliHermOpUnitary a b * pauliHermOpUnitary a b = 1 := Subtype.ext <| by
  rw [Submonoid.coe_mul, coe_pauliHermOpUnitary, Matrix.pauliHermOp_mul_self]; rfl

@[simp] theorem pauliSymplecticRepr_pauliHermOpUnitary (a b : σ_L → ZMod 2) :
    pauliSymplecticRepr ⟨pauliHermOpUnitary a b, pauliHermOpUnitary_mem_pauliGroup a b⟩ =
      (a, b) := by
  rw [← pauliHermOpPauli_def]; exact pauliSymplecticRepr_pauliHermOpPauli a b

@[simp] theorem siteEncOp_zero_zero (Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ) (j : σ_L) :
    siteEncOp Xbar Zbar j 0 0 = 1 := by simp [siteEncOp, pauliHermOpUnitary_zero_zero]

private lemma pauliHermOp_single_one_zero_mul_zero_one (j : σ_L) :
    pauliHermOp (Pi.single j (1 : ZMod 2)) 0 * pauliHermOp 0 (Pi.single j 1) =
      (-Complex.I) • pauliHermOp (Pi.single j 1) (Pi.single j 1) := by
  rw [Matrix.pauliHermOp_def, Matrix.pauliHermOp_def, Matrix.pauliHermOp_def,
    Matrix.piKronecker_mul]
  ext y x; simp only [Matrix.piKronecker_apply, Matrix.smul_apply, smul_eq_mul, Pi.zero_apply]
  have hf (i : σ_L) : (pauliHermSingle ((Pi.single j (1 : ZMod 2) : σ_L → ZMod 2) i) 0 *
      pauliHermSingle 0 ((Pi.single j (1 : ZMod 2) : σ_L → ZMod 2) i)) (y i) (x i) =
      (if i = j then -Complex.I else 1) *
        pauliHermSingle ((Pi.single j (1 : ZMod 2) : σ_L → ZMod 2) i)
          ((Pi.single j (1 : ZMod 2) : σ_L → ZMod 2) i) (y i) (x i) := by
    by_cases hij : i = j
    · subst hij; have hXZ : Matrix.pauliX * Matrix.pauliZ = (-Complex.I) • Matrix.pauliY := by
        rw [Matrix.pauliY_def, smul_smul]; simp
      simp [Matrix.pauliHermSingle_one_zero, Matrix.pauliHermSingle_zero_one,
        Matrix.pauliHermSingle_one_one, hXZ]
    · simp [hij, Matrix.pauliHermSingle_zero_zero, Matrix.pauliI_eq_one]
  simp_rw [hf, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ]; simp

theorem siteEncOp_eq_pow (Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ) (j : σ_L)
    (a b : ZMod 2) : siteEncOp Xbar Zbar j a b =
      siteEncOp Xbar Zbar j 1 0 ^ a.val * siteEncOp Xbar Zbar j 0 1 ^ b.val := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp
  · simp [show (1 : ZMod 2).val = 1 from rfl, siteEncOp_def]
  · simp [show (1 : ZMod 2).val = 1 from rfl, siteEncOp_def]
  · simp only [show (1 : ZMod 2).val = 1 from rfl, pow_one, siteEncOp_def, sumKronUnitary_mul,
      encLogicalOp_one_one, encLogicalOp_one_zero, encLogicalOp_zero_one]
    refine (sumKronUnitary_smul_eq Complex.I (-Complex.I) (by simp) ?_ ?_).symm
    · simp [Submonoid.coe_mul, coe_negOneUnitary, coe_ybarUnitary, smul_smul]
    · simpa [Submonoid.coe_mul] using pauliHermOp_single_one_zero_mul_zero_one j

private lemma commute_pauliHermOp_single_ne {j l : σ_L} (hne : j ≠ l) (a b c d : ZMod 2) :
    Commute (pauliHermOpUnitary (Pi.single j a) (Pi.single j b))
      (pauliHermOpUnitary (Pi.single l c) (Pi.single l d)) := by
  have hsp : symplecticPairing (Pi.single j a) (Pi.single j b)
      (Pi.single l c) (Pi.single l d) = 0 := by
    rw [symplecticPairing_def, dotProduct, dotProduct, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ by by_cases hij : i = j <;> simp [hij, hne]
  have hc := congrArg (fun x : pauliGroup σ_L ↦ x.1.1)
    ((commute_pauliHermOpPauli_iff _ _ _ _).mpr hsp).eq
  simp only [Subgroup.coe_mul, Submonoid.coe_mul, coe_pauliHermOpPauli] at hc
  exact Subtype.ext (by simp only [Submonoid.coe_mul, coe_pauliHermOpUnitary, hc])

private lemma commute_siteEncOp_same {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ}
    (hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1)) (j : σ_L) :
    Commute (siteEncOp Xbar Zbar j 1 0) (siteEncOp Xbar Zbar j 0 1) := by
  rw [Commute, SemiconjBy, siteEncOp_def, siteEncOp_def, sumKronUnitary_mul, sumKronUnitary_mul,
    encLogicalOp_one_zero, encLogicalOp_zero_one]
  have hc := Matrix.pauliGroup_mul_comm (pauliHermOpPauli (Pi.single j (1 : ZMod 2)) 0)
    (pauliHermOpPauli 0 (Pi.single j 1))
  have hsp : symplecticPairing (Pi.single j (1 : ZMod 2)) 0 0 (Pi.single j 1) = 1 := by
    simp only [symplecticPairing_def, dotProduct, Pi.zero_apply]
    rw [Finset.sum_eq_single j (fun _ _ hb ↦ by simp [Pi.single_eq_of_ne hb]) (by simp)]; simp
  rw [pauliSymplecticRepr_pauliHermOpPauli, pauliSymplecticRepr_pauliHermOpPauli, hsp,
    show (1 : ZMod 2).val = 1 from rfl, pow_one, neg_one_smul] at hc
  exact sumKronUnitary_smul_eq (-1) (-1) (by norm_num)
    (by simpa [Submonoid.coe_mul] using hXZ_same j) (by simpa [Submonoid.coe_mul] using hc)

/-- Pairwise commutation of `siteEncOp Xbar Zbar j a b` across all `j, l : σ_L` and `a, b, c, d`.
-/
theorem siteEncOp_comm {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ}
    (hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1))
    (hXX_diff : ∀ j l, j ≠ l → Xbar j * Xbar l = Xbar l * Xbar j)
    (hZZ_diff : ∀ j l, j ≠ l → Zbar j * Zbar l = Zbar l * Zbar j)
    (hXZ_diff : ∀ j l, j ≠ l → Xbar j * Zbar l = Zbar l * Xbar j) (j l : σ_L) (a b c d : ZMod 2) :
    siteEncOp Xbar Zbar j a b * siteEncOp Xbar Zbar l c d =
      siteEncOp Xbar Zbar l c d * siteEncOp Xbar Zbar j a b := by
  have cXX (p q : σ_L) : Commute (siteEncOp Xbar Zbar p 1 0) (siteEncOp Xbar Zbar q 1 0) := by
    by_cases hpq : p = q; · subst hpq; rfl
    · rw [Commute, SemiconjBy, siteEncOp_def, siteEncOp_def, sumKronUnitary_mul, sumKronUnitary_mul,
        encLogicalOp_one_zero, encLogicalOp_one_zero, hXX_diff p q hpq,
        (commute_pauliHermOp_single_ne hpq 1 0 1 0).eq]
  have cZZ (p q : σ_L) : Commute (siteEncOp Xbar Zbar p 0 1) (siteEncOp Xbar Zbar q 0 1) := by
    by_cases hpq : p = q; · subst hpq; rfl
    · rw [Commute, SemiconjBy, siteEncOp_def, siteEncOp_def, sumKronUnitary_mul, sumKronUnitary_mul,
        encLogicalOp_zero_one, encLogicalOp_zero_one, hZZ_diff p q hpq,
        (commute_pauliHermOp_single_ne hpq 0 1 0 1).eq]
  have cXZ (p q : σ_L) : Commute (siteEncOp Xbar Zbar p 1 0) (siteEncOp Xbar Zbar q 0 1) := by
    by_cases hpq : p = q; · subst hpq; exact commute_siteEncOp_same hXZ_same p
    · rw [Commute, SemiconjBy, siteEncOp_def, siteEncOp_def, sumKronUnitary_mul, sumKronUnitary_mul,
        encLogicalOp_one_zero, encLogicalOp_zero_one, hXZ_diff p q hpq,
        (commute_pauliHermOp_single_ne hpq 1 0 0 1).eq]
  rw [siteEncOp_eq_pow Xbar Zbar j a b, siteEncOp_eq_pow Xbar Zbar l c d]
  exact (((cXX j l).pow_left _ |>.pow_right _).mul_right
    ((cXZ j l).pow_left _ |>.pow_right _)).mul_left
    (((cXZ l j).symm.pow_left _ |>.pow_right _).mul_right ((cZZ j l).pow_left _ |>.pow_right _))

theorem siteEncOp_mul_same {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ}
    (hXh : ∀ j, (Xbar j).1.IsHermitian) (hZh : ∀ j, (Zbar j).1.IsHermitian)
    (hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1))
    (j : σ_L) (a₁ b₁ a₂ b₂ : ZMod 2) :
    siteEncOp Xbar Zbar j a₁ b₁ * siteEncOp Xbar Zbar j a₂ b₂ =
      siteEncOp Xbar Zbar j (a₁ + a₂) (b₁ + b₂) := by
  have hsqX : siteEncOp Xbar Zbar j 1 0 ^ 2 = 1 := by
    rw [sq, siteEncOp_def, sumKronUnitary_mul, encLogicalOp_one_zero,
      show Xbar j * Xbar j = 1 from Subtype.ext (unitary_hermitian_sq (hXh j)), Pi.single_zero,
      pauliHermOpUnitary_sq, sumKronUnitary_one_one]
  have hsqZ : siteEncOp Xbar Zbar j 0 1 ^ 2 = 1 := by
    rw [sq, siteEncOp_def, sumKronUnitary_mul, encLogicalOp_zero_one,
      show Zbar j * Zbar j = 1 from Subtype.ext (unitary_hermitian_sq (hZh j)), Pi.single_zero,
      pauliHermOpUnitary_sq, sumKronUnitary_one_one]
  have hc := commute_siteEncOp_same hXZ_same j
  rw [siteEncOp_eq_pow Xbar Zbar j a₁ b₁, siteEncOp_eq_pow Xbar Zbar j a₂ b₂,
    siteEncOp_eq_pow Xbar Zbar j (a₁ + a₂) (b₁ + b₂), unitary_pow_val_add hsqX,
    unitary_pow_val_add hsqZ]
  simp only [mul_assoc]
  rw [← mul_assoc (siteEncOp Xbar Zbar j 0 1 ^ b₁.val),
    ((hc.symm.pow_right a₂.val).pow_left b₁.val).eq, mul_assoc]

/-- Stabilizer subgroup on `σ ⊕ σ_L` for the Choi encoding tensor `|T_C⟩` of a `[[n, k]]` code. -/
def encodingStabilizerK (S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ))
    (Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ) :
    Subgroup (unitaryGroup (σ ⊕ σ_L → ZMod 2) ℂ) :=
  Subgroup.closure ((fun U ↦ sumKronUnitary U 1) '' (S : Set _) ∪
    Set.range (fun j ↦ siteEncOp Xbar Zbar j 1 0) ∪
    Set.range (fun j ↦ siteEncOp Xbar Zbar j 0 1))

theorem encodingStabilizerK_def (S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ))
    (Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ) :
    encodingStabilizerK S Xbar Zbar = Subgroup.closure ((fun U ↦ sumKronUnitary U 1) '' (S : Set _)
      ∪ Set.range (fun j ↦ siteEncOp Xbar Zbar j 1 0) ∪
      Set.range (fun j ↦ siteEncOp Xbar Zbar j 0 1)) := by rfl

/-- Multi-qubit encoding coset factor `∏_{j : σ_L} siteEncOp Xbar Zbar j (u j) (v j)`. -/
def encFactorK (Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ) (u v : σ_L → ZMod 2) :
    unitaryGroup (σ ⊕ σ_L → ZMod 2) ℂ := by
  classical
  exact if h : ((Finset.univ : Finset σ_L) : Set σ_L).Pairwise
      (Function.onFun Commute fun j ↦ siteEncOp Xbar Zbar j (u j) (v j))
    then Finset.univ.noncommProd (fun j ↦ siteEncOp Xbar Zbar j (u j) (v j)) h else 1

theorem encFactorK_def (Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ) (u v : σ_L → ZMod 2) :
    encFactorK Xbar Zbar u v = by
      classical
      exact if h : ((Finset.univ : Finset σ_L) : Set σ_L).Pairwise
          (Function.onFun Commute fun j ↦ siteEncOp Xbar Zbar j (u j) (v j))
        then Finset.univ.noncommProd (fun j ↦ siteEncOp Xbar Zbar j (u j) (v j)) h else 1 := by
  rfl

/-- Multi-qubit encoding stabilizer element `encFactorK Xbar Zbar u v * sumKronUnitary U 1`. -/
def encQuadK (Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ) (u v : σ_L → ZMod 2)
    (U : unitaryGroup (σ → ZMod 2) ℂ) : unitaryGroup (σ ⊕ σ_L → ZMod 2) ℂ :=
  encFactorK Xbar Zbar u v * sumKronUnitary U 1

theorem encQuadK_def (Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ) (u v : σ_L → ZMod 2)
    (U : unitaryGroup (σ → ZMod 2) ℂ) :
    encQuadK Xbar Zbar u v U = encFactorK Xbar Zbar u v * sumKronUnitary U 1 := by rfl

theorem encFactorK_eq {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ} {u v : σ_L → ZMod 2}
    (hc : ((Finset.univ : Finset σ_L) : Set σ_L).Pairwise
      (Function.onFun Commute fun j ↦ siteEncOp Xbar Zbar j (u j) (v j))) :
    encFactorK Xbar Zbar u v =
      Finset.univ.noncommProd (fun j ↦ siteEncOp Xbar Zbar j (u j) (v j)) hc := by
  classical dsimp only [encFactorK]; exact dite_eq_left hc

private lemma noncommProd_siteEncOp {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ}
    (u v : σ_L → ZMod 2) (s : Finset σ_L)
    (hcS : (s : Set σ_L).Pairwise
      (Function.onFun Commute fun j ↦ siteEncOp Xbar Zbar j (u j) (v j)))
    (hcL : (s : Set σ_L).Pairwise
      (Function.onFun Commute fun j ↦ encLogicalOp Xbar Zbar j (u j) (v j))) :
    s.noncommProd (fun j ↦ siteEncOp Xbar Zbar j (u j) (v j)) hcS =
      sumKronUnitary (s.noncommProd (fun j ↦ encLogicalOp Xbar Zbar j (u j) (v j)) hcL)
        (pauliHermOpUnitary (fun i ↦ if i ∈ s then u i else 0)
          (fun i ↦ if i ∈ s then v i else 0)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.noncommProd_empty, Finset.notMem_empty, ↓reduceIte]
    rw [show (fun _ : σ_L ↦ (0 : ZMod 2)) = 0 from rfl,
      pauliHermOpUnitary_zero_zero, sumKronUnitary_one_one]
  | @insert j s hj ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ hcS hj,
      Finset.noncommProd_insert_of_notMem _ _ _ hcL hj,
      ih (hcS.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)))
        (hcL.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))),
      siteEncOp_def, sumKronUnitary_mul]
    congr 1; refine Subtype.ext ?_
    simp only [Submonoid.coe_mul, coe_pauliHermOpUnitary, Matrix.pauliHermOp_def,
      Matrix.piKronecker_mul]
    ext y x; simp only [Matrix.piKronecker_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hij : i = j <;> simp [hij, hj, Matrix.pauliHermSingle_zero_zero, Matrix.pauliI_eq_one]

private lemma encFactorK_eq_sumKronUnitary {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)}
    {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ} (hC : EncCommHyp S Xbar Zbar)
    (u v : σ_L → ZMod 2) : encFactorK Xbar Zbar u v =
      sumKronUnitary (encLogicalProdK hC u v) (pauliHermOpUnitary u v) := by
  have hcS : ((Finset.univ : Finset σ_L) : Set σ_L).Pairwise
      (Function.onFun Commute fun j ↦ siteEncOp Xbar Zbar j (u j) (v j)) :=
    fun {_} _ {_} _ _ ↦ siteEncOp_comm hC.hXZ_same hC.hXX_diff hC.hZZ_diff hC.hXZ_diff _ _ _ _ _ _
  have hcL : ((Finset.univ : Finset σ_L) : Set σ_L).Pairwise
      (Function.onFun Commute fun j ↦ encLogicalOp Xbar Zbar j (u j) (v j)) :=
    fun {_} _ {_} _ hne ↦ encLogicalOp_comm_diff hC hne _ _ _ _
  rw [encFactorK_eq hcS, encLogicalProdK, noncommProd_siteEncOp u v _ hcS hcL]; simp

private lemma encQuadK_eq_sumKronUnitary {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)}
    {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ} (hC : EncCommHyp S Xbar Zbar)
    (u v : σ_L → ZMod 2) (U : unitaryGroup (σ → ZMod 2) ℂ) :
    encQuadK Xbar Zbar u v U =
      sumKronUnitary (encLogicalProdK hC u v * U) (pauliHermOpUnitary u v) := by
  rw [encQuadK_def, encFactorK_eq_sumKronUnitary hC, sumKronUnitary_mul, mul_one]

theorem encQuadK_mem_pauliGroup {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : ∀ j, Xbar j ∈ pauliGroup σ) (hZm : ∀ j, Zbar j ∈ pauliGroup σ)
    (hXh : ∀ j, (Xbar j).1.IsHermitian) (hZh : ∀ j, (Zbar j).1.IsHermitian)
    (hXc : ∀ j, ∀ U ∈ S, Xbar j * U = U * Xbar j) (hZc : ∀ j, ∀ U ∈ S, Zbar j * U = U * Zbar j)
    (hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1))
    (hXX_diff : ∀ j l, j ≠ l → Xbar j * Xbar l = Xbar l * Xbar j)
    (hZZ_diff : ∀ j l, j ≠ l → Zbar j * Zbar l = Zbar l * Zbar j)
    (hXZ_diff : ∀ j l, j ≠ l → Xbar j * Zbar l = Zbar l * Xbar j)
    (u v : σ_L → ZMod 2) {U : unitaryGroup (σ → ZMod 2) ℂ} (hU : U ∈ S) :
    encQuadK Xbar Zbar u v U ∈ pauliGroup (σ ⊕ σ_L) := by
  let hC : EncCommHyp S Xbar Zbar :=
    ⟨hS, hXh, hZh, hXc, hZc, hXZ_same, hXX_diff, hZZ_diff, hXZ_diff⟩
  rw [encQuadK_eq_sumKronUnitary hC]
  exact sumKronUnitary_mem_pauliGroup
    (mul_mem (encLogicalProdK_mem_pauliGroup hC hXm hZm u v) (hS.1 hU))
    (pauliHermOpUnitary_mem_pauliGroup u v)

theorem pauliSymplecticRepr_encQuadK {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ}
    (hXm : ∀ j, Xbar j ∈ pauliGroup σ) (hZm : ∀ j, Zbar j ∈ pauliGroup σ)
    (hXh : ∀ j, (Xbar j).1.IsHermitian) (hZh : ∀ j, (Zbar j).1.IsHermitian)
    (hXc : ∀ j, ∀ U ∈ S, Xbar j * U = U * Xbar j) (hZc : ∀ j, ∀ U ∈ S, Zbar j * U = U * Zbar j)
    (hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1))
    (hXX_diff : ∀ j l, j ≠ l → Xbar j * Xbar l = Xbar l * Xbar j)
    (hZZ_diff : ∀ j l, j ≠ l → Zbar j * Zbar l = Zbar l * Zbar j)
    (hXZ_diff : ∀ j l, j ≠ l → Xbar j * Zbar l = Zbar l * Xbar j)
    (u v : σ_L → ZMod 2) {U : unitaryGroup (σ → ZMod 2) ℂ} (hU : U ∈ S)
    (hm : encQuadK Xbar Zbar u v U ∈ pauliGroup (σ ⊕ σ_L)) :
    let ab := (∑ j : σ_L, (u j • pauliSymplecticRepr ⟨Xbar j, hXm j⟩ +
        v j • pauliSymplecticRepr ⟨Zbar j, hZm j⟩)) + pauliSymplecticRepr ⟨U, hS.1 hU⟩
    pauliSymplecticRepr ⟨encQuadK Xbar Zbar u v U, hm⟩ = (Sum.elim ab.1 u, Sum.elim ab.2 v) := by
  let hC : EncCommHyp S Xbar Zbar :=
    ⟨hS, hXh, hZh, hXc, hZc, hXZ_same, hXX_diff, hZZ_diff, hXZ_diff⟩
  have heq : (⟨encQuadK Xbar Zbar u v U, hm⟩ : pauliGroup (σ ⊕ σ_L)) =
      ⟨sumKronUnitary (encLogicalProdK hC u v * U) (pauliHermOpUnitary u v),
        sumKronUnitary_mem_pauliGroup (mul_mem
          (encLogicalProdK_mem_pauliGroup hC hXm hZm u v) (hS.1 hU))
          (pauliHermOpUnitary_mem_pauliGroup u v)⟩ :=
    Subtype.ext (encQuadK_eq_sumKronUnitary hC u v U)
  rw [heq, pauliSymplecticRepr_sumKronUnitary
    (mul_mem (encLogicalProdK_mem_pauliGroup hC hXm hZm u v) (hS.1 hU))
    (pauliHermOpUnitary_mem_pauliGroup u v),
    pauliSymplecticRepr_pauliHermOpUnitary]
  have hmul : pauliSymplecticRepr (⟨encLogicalProdK hC u v,
      encLogicalProdK_mem_pauliGroup hC hXm hZm u v⟩ * ⟨U, hS.1 hU⟩) =
      (∑ j : σ_L, (u j • pauliSymplecticRepr ⟨Xbar j, hXm j⟩ +
        v j • pauliSymplecticRepr ⟨Zbar j, hZm j⟩)) + pauliSymplecticRepr ⟨U, hS.1 hU⟩ := by
    rw [Matrix.pauliSymplecticRepr_mul, pauliSymplecticRepr_encLogicalProdK]
  have hmul' : pauliSymplecticRepr ⟨encLogicalProdK hC u v * U,
      mul_mem (encLogicalProdK_mem_pauliGroup hC hXm hZm u v) (hS.1 hU)⟩ =
      (∑ j : σ_L, (u j • pauliSymplecticRepr ⟨Xbar j, hXm j⟩ +
        v j • pauliSymplecticRepr ⟨Zbar j, hZm j⟩)) + pauliSymplecticRepr ⟨U, hS.1 hU⟩ := hmul
  rw [hmul']

theorem encFactorK_zero_zero {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ} :
    encFactorK Xbar Zbar 0 0 = 1 := by
  have hc : ((Finset.univ : Finset σ_L) : Set σ_L).Pairwise
      (Function.onFun Commute fun j ↦ siteEncOp Xbar Zbar j 0 0) := fun {_} _ {_} _ _ ↦ by simp
  rw [encFactorK_eq (u := 0) (v := 0) hc,
    Finset.noncommProd_eq_pow_card _ _ _ 1 (fun _ _ ↦ by simp), one_pow]

private lemma encFactorK_single {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)}
    {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ} (hC : EncCommHyp S Xbar Zbar)
    (j : σ_L) (a b : ZMod 2) :
    encFactorK Xbar Zbar (Pi.single j a) (Pi.single j b) = siteEncOp Xbar Zbar j a b := by
  have hc : ((Finset.univ : Finset σ_L) : Set σ_L).Pairwise (Function.onFun Commute fun l ↦
      siteEncOp Xbar Zbar l ((Pi.single j a : σ_L → ZMod 2) l)
        ((Pi.single j b : σ_L → ZMod 2) l)) := fun {_} _ {_} _ _ ↦
    siteEncOp_comm hC.hXZ_same hC.hXX_diff hC.hZZ_diff hC.hXZ_diff _ _ _ _ _ _
  have hc' : ((insert j (Finset.univ.erase j) : Finset σ_L) : Set σ_L).Pairwise
      (Function.onFun Commute fun l ↦
        siteEncOp Xbar Zbar l ((Pi.single j a : σ_L → ZMod 2) l)
          ((Pi.single j b : σ_L → ZMod 2) l)) := by
    rw [Finset.insert_erase (Finset.mem_univ j)]; exact hc
  have hcongr : Finset.univ.noncommProd (fun l ↦ siteEncOp Xbar Zbar l
        ((Pi.single j a : σ_L → ZMod 2) l) ((Pi.single j b : σ_L → ZMod 2) l)) hc =
      (insert j (Finset.univ.erase j)).noncommProd (fun l ↦ siteEncOp Xbar Zbar l
        ((Pi.single j a : σ_L → ZMod 2) l) ((Pi.single j b : σ_L → ZMod 2) l)) hc' :=
    Finset.noncommProd_congr (Finset.insert_erase (Finset.mem_univ j)).symm (fun _ _ ↦ rfl) hc
  rw [encFactorK_eq hc, hcongr,
    Finset.noncommProd_insert_of_notMem _ _ _ hc' (Finset.notMem_erase j _)]
  have h1 (hc_er : ((Finset.univ.erase j : Finset σ_L) : Set σ_L).Pairwise
      (Function.onFun Commute fun l ↦
        siteEncOp Xbar Zbar l ((Pi.single j a : σ_L → ZMod 2) l)
          ((Pi.single j b : σ_L → ZMod 2) l))) :
      (Finset.univ.erase j).noncommProd
        (fun l ↦ siteEncOp Xbar Zbar l ((Pi.single j a : σ_L → ZMod 2) l)
          ((Pi.single j b : σ_L → ZMod 2) l)) hc_er = 1 :=
    (Finset.noncommProd_eq_pow_card _ _ hc_er 1 fun l hl ↦ by
      simp [Finset.ne_of_mem_erase hl]).trans (one_pow _)
  rw [h1, mul_one, Pi.single_eq_same, Pi.single_eq_same]

private lemma encFactorK_mul {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)}
    {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ} (hC : EncCommHyp S Xbar Zbar)
    (u₁ v₁ u₂ v₂ : σ_L → ZMod 2) :
    encFactorK Xbar Zbar u₁ v₁ * encFactorK Xbar Zbar u₂ v₂ =
      encFactorK Xbar Zbar (u₁ + u₂) (v₁ + v₂) := by
  have hc (a b : σ_L → ZMod 2) : ((Finset.univ : Finset σ_L) : Set σ_L).Pairwise
      (Function.onFun Commute fun j ↦ siteEncOp Xbar Zbar j (a j) (b j)) :=
    fun {_} _ {_} _ _ ↦ siteEncOp_comm hC.hXZ_same hC.hXX_diff hC.hZZ_diff hC.hXZ_diff _ _ _ _ _ _
  rw [encFactorK_eq (hc u₁ v₁), encFactorK_eq (hc u₂ v₂), encFactorK_eq (hc (u₁ + u₂) (v₁ + v₂)),
    ← Finset.noncommProd_mul_distrib _ _ (hc u₁ v₁) (hc u₂ v₂) (fun {_} _ {_} _ _ ↦
      siteEncOp_comm hC.hXZ_same hC.hXX_diff hC.hZZ_diff hC.hXZ_diff _ _ _ _ _ _)]
  exact Finset.noncommProd_congr rfl (fun j _ ↦
    siteEncOp_mul_same hC.hXh hC.hZh hC.hXZ_same j _ _ _ _) _

private lemma encQuadK_mul_hyp {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)}
    {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ} (hC : EncCommHyp S Xbar Zbar)
    (u₁ v₁ u₂ v₂ : σ_L → ZMod 2) {U V : unitaryGroup (σ → ZMod 2) ℂ} (hU : U ∈ S) :
    encQuadK Xbar Zbar u₁ v₁ U * encQuadK Xbar Zbar u₂ v₂ V =
      encQuadK Xbar Zbar (u₁ + u₂) (v₁ + v₂) (U * V) := by
  have hcU : Commute (sumKronUnitary U 1) (encFactorK Xbar Zbar u₂ v₂) := by
    rw [encFactorK_eq_sumKronUnitary hC]
    have hc : Commute U (encLogicalProdK hC u₂ v₂) :=
      Finset.noncommProd_induction Finset.univ _ _ (Commute U ·)
        (fun _ _ h1 h2 ↦ h1.mul_right h2) (Commute.one_right _)
        fun j _ ↦ (encLogicalOp_comm_S hC j (u₂ j) (v₂ j) hU).symm
    rw [Commute, SemiconjBy, sumKronUnitary_mul, sumKronUnitary_mul, hc.eq, one_mul, mul_one]
  calc encQuadK Xbar Zbar u₁ v₁ U * encQuadK Xbar Zbar u₂ v₂ V
      = encFactorK Xbar Zbar u₁ v₁ * (sumKronUnitary U 1 * encFactorK Xbar Zbar u₂ v₂) *
          sumKronUnitary V 1 := by simp only [encQuadK_def, mul_assoc]
    _ = (encFactorK Xbar Zbar u₁ v₁ * encFactorK Xbar Zbar u₂ v₂) *
          (sumKronUnitary U 1 * sumKronUnitary V 1) := by rw [hcU.eq]; simp only [mul_assoc]
    _ = encQuadK Xbar Zbar (u₁ + u₂) (v₁ + v₂) (U * V) := by
        rw [encFactorK_mul hC, sumKronUnitary_mul, one_mul, encQuadK_def]

theorem encQuadK_mul {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ}
    (hXh : ∀ j, (Xbar j).1.IsHermitian) (hZh : ∀ j, (Zbar j).1.IsHermitian)
    (hXc : ∀ j, ∀ U ∈ S, Xbar j * U = U * Xbar j) (hZc : ∀ j, ∀ U ∈ S, Zbar j * U = U * Zbar j)
    (hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1))
    (hXX_diff : ∀ j l, j ≠ l → Xbar j * Xbar l = Xbar l * Xbar j)
    (hZZ_diff : ∀ j l, j ≠ l → Zbar j * Zbar l = Zbar l * Zbar j)
    (hXZ_diff : ∀ j l, j ≠ l → Xbar j * Zbar l = Zbar l * Xbar j)
    (u₁ v₁ u₂ v₂ : σ_L → ZMod 2) {U V : unitaryGroup (σ → ZMod 2) ℂ} (hU : U ∈ S) :
    encQuadK Xbar Zbar u₁ v₁ U * encQuadK Xbar Zbar u₂ v₂ V =
      encQuadK Xbar Zbar (u₁ + u₂) (v₁ + v₂) (U * V) :=
  encQuadK_mul_hyp ⟨hS, hXh, hZh, hXc, hZc, hXZ_same, hXX_diff, hZZ_diff, hXZ_diff⟩
    u₁ v₁ u₂ v₂ hU

private lemma mem_encodingStabilizerK_hyp {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)}
    {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ} (hC : EncCommHyp S Xbar Zbar)
    (W : unitaryGroup (σ ⊕ σ_L → ZMod 2) ℂ) :
    W ∈ encodingStabilizerK S Xbar Zbar ↔
      ∃ u v : σ_L → ZMod 2, ∃ U ∈ S, W = encQuadK Xbar Zbar u v U := by
  let H : Subgroup (unitaryGroup (σ ⊕ σ_L → ZMod 2) ℂ) :=
    { carrier := {W | ∃ u v : σ_L → ZMod 2, ∃ U ∈ S, W = encQuadK Xbar Zbar u v U}
      one_mem' := ⟨0, 0, 1, S.one_mem, by
        simp [encQuadK_def, encFactorK_zero_zero, sumKronUnitary_one_one]⟩
      mul_mem' := by rintro _ _ ⟨_, _, U, hU, rfl⟩ ⟨_, _, _, hV, rfl⟩
                     exact ⟨_, _, _, mul_mem hU hV, encQuadK_mul_hyp hC _ _ _ _ hU⟩
      inv_mem' := by
        rintro _ ⟨u, v, U, hU, rfl⟩; refine ⟨u, v, U, hU, inv_eq_of_mul_eq_one_right ?_⟩
        rw [encQuadK_mul_hyp hC u v u v hU,
          show u + u = 0 from funext fun _ ↦ CharTwo.add_self_eq_zero _,
          show v + v = 0 from funext fun _ ↦ CharTwo.add_self_eq_zero _,
          show U * U = 1 from by simpa [sq] using hC.hS.sq_eq_one hU]
        simp [encQuadK_def, encFactorK_zero_zero, sumKronUnitary_one_one] }
  refine ⟨fun hW ↦ (Subgroup.closure_le H).mpr (by
    rintro _ ((⟨U, hU, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · exact ⟨0, 0, U, hU, by simp [encQuadK_def, encFactorK_zero_zero]⟩
    · refine ⟨Pi.single j 1, 0, 1, S.one_mem, ?_⟩
      simp only [encQuadK_def, sumKronUnitary_one_one, mul_one]
      rw [← Pi.single_zero (M := fun _ : σ_L ↦ ZMod 2) j, encFactorK_single hC]
    · refine ⟨0, Pi.single j 1, 1, S.one_mem, ?_⟩
      simp only [encQuadK_def, sumKronUnitary_one_one, mul_one]
      rw [← Pi.single_zero (M := fun _ : σ_L ↦ ZMod 2) j, encFactorK_single hC]) hW, ?_⟩
  rintro ⟨u, v, U, hU, rfl⟩
  have hfac : encFactorK Xbar Zbar u v ∈ encodingStabilizerK S Xbar Zbar := by
    have hc : ((Finset.univ : Finset σ_L) : Set σ_L).Pairwise
        (Function.onFun Commute fun j ↦ siteEncOp Xbar Zbar j (u j) (v j)) :=
      fun {_} _ {_} _ _ ↦ siteEncOp_comm hC.hXZ_same hC.hXX_diff hC.hZZ_diff hC.hXZ_diff _ _ _ _ _ _
    rw [encFactorK_eq hc]; refine Subgroup.noncommProd_mem _ _ fun j _ ↦ ?_; rw [siteEncOp_eq_pow]
    exact mul_mem (pow_mem (Subgroup.subset_closure (Or.inl (Or.inr ⟨j, rfl⟩))) _)
      (pow_mem (Subgroup.subset_closure (Or.inr ⟨j, rfl⟩)) _)
  exact mul_mem hfac (Subgroup.subset_closure (Or.inl (Or.inl ⟨U, hU, rfl⟩)))

/-- Exact coset characterization of `encodingStabilizerK S Xbar Zbar`. -/
theorem mem_encodingStabilizerK_iff {S : Subgroup (unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) {Xbar Zbar : σ_L → unitaryGroup (σ → ZMod 2) ℂ}
    (hXh : ∀ j, (Xbar j).1.IsHermitian) (hZh : ∀ j, (Zbar j).1.IsHermitian)
    (hXc : ∀ j, ∀ U ∈ S, Xbar j * U = U * Xbar j) (hZc : ∀ j, ∀ U ∈ S, Zbar j * U = U * Zbar j)
    (hXZ_same : ∀ j, (Xbar j).1 * (Zbar j).1 = -((Zbar j).1 * (Xbar j).1))
    (hXX_diff : ∀ j l, j ≠ l → Xbar j * Xbar l = Xbar l * Xbar j)
    (hZZ_diff : ∀ j l, j ≠ l → Zbar j * Zbar l = Zbar l * Zbar j)
    (hXZ_diff : ∀ j l, j ≠ l → Xbar j * Zbar l = Zbar l * Xbar j)
    (W : unitaryGroup (σ ⊕ σ_L → ZMod 2) ℂ) :
    W ∈ encodingStabilizerK S Xbar Zbar ↔
      ∃ u v : σ_L → ZMod 2, ∃ U ∈ S, W = encQuadK Xbar Zbar u v U :=
  mem_encodingStabilizerK_hyp ⟨hS, hXh, hZh, hXc, hZc, hXZ_same, hXX_diff, hZZ_diff, hXZ_diff⟩ W

end EncodingStabilizerK

end Papers.arxiv_2211_02756
