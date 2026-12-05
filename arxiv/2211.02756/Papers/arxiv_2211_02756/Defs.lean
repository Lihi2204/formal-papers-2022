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

public import PaperLib.InformationTheory.QuantumCode.ErrorBasis
public import PaperLib.InformationTheory.QuantumCode.GeneralizedPauli
public import Mathlib.Algebra.MvPolynomial.Eval

import Mathlib.Algebra.Polynomial.Coeff

/-!
# Core Definitions for Quantum Weight Enumerators and Tensor Networks

Formalizes the foundational definitions across Sections 2, 4, 5, and 6 of ChunJun Cao and Brad
Lackey, *Quantum weight enumerators and tensor networks* (`arXiv:2211.02756`,
`enumerators_journal.tex`) under standard Lean axioms:

* **Hamming support, weight, and shells** (`opSupport`, `opWeight`, `weightShell`).
* **Scalar weight enumerators** (`scalarWeightA`, `scalarWeightB`, `scalarEnumA`, `scalarEnumB`,
  `homScalarEnumA`, `homScalarEnumB`), **complete weight enumerators** (`occCount`,
  `completeEnumE`, `completeEnumF`), and **double weight enumerators** (`pauliWeightX`,
  `pauliWeightZ`, `doubleEnumC`, `doubleEnumD`, `homDoubleEnumC`, `homDoubleEnumD`).
* **Leg insertion** (`legInsert`, `legsInsert`), **vector and reduced enumerators**
  (`vectorWeightA`, `vectorWeightB`, `vectorEnumA`, `vectorEnumB`, `homVectorEnumA`,
  `homVectorEnumB`, `reducedVectorEnumA`, `reducedVectorEnumB`, `homReducedVectorEnumA`,
  `homReducedVectorEnumB`), and **tensor enumerators** (`tensorWeightA`, `tensorWeightB`,
  `tensorEnumA`, `tensorEnumB`, `homTensorEnumA`, `homTensorEnumB`).
* **Adjoint unitary representation and generalized discrete Wigner transform**
  (`conjCoeff`, `unitaryRep`, `tensorUnitaryRep`, `wignerTransform`, `tensorWignerTransform`,
  `reducedWignerTransform`).

## Main declarations

* `Papers.«arxiv-2211.02756».opSupport`, `Papers.«arxiv-2211.02756».opWeight`,
  `Papers.«arxiv-2211.02756».weightShell`.
* `Papers.«arxiv-2211.02756».scalarWeightA`, `Papers.«arxiv-2211.02756».scalarWeightB`,
  `Papers.«arxiv-2211.02756».scalarEnumA`, `Papers.«arxiv-2211.02756».scalarEnumB`,
  `Papers.«arxiv-2211.02756».homScalarEnumA`, `Papers.«arxiv-2211.02756».homScalarEnumB`.
* `Papers.«arxiv-2211.02756».completeEnumE`, `Papers.«arxiv-2211.02756».completeEnumF`,
  `Papers.«arxiv-2211.02756».doubleEnumC`, `Papers.«arxiv-2211.02756».doubleEnumD`,
  `Papers.«arxiv-2211.02756».homDoubleEnumC`, `Papers.«arxiv-2211.02756».homDoubleEnumD`.
* `Papers.«arxiv-2211.02756».legInsert`, `Papers.«arxiv-2211.02756».legsInsert`,
  `Papers.«arxiv-2211.02756».vectorEnumA`, `Papers.«arxiv-2211.02756».vectorEnumB`,
  `Papers.«arxiv-2211.02756».reducedVectorEnumA`, `Papers.«arxiv-2211.02756».reducedVectorEnumB`,
  `Papers.«arxiv-2211.02756».tensorEnumA`, `Papers.«arxiv-2211.02756».tensorEnumB`,
  `Papers.«arxiv-2211.02756».homTensorEnumA`, `Papers.«arxiv-2211.02756».homTensorEnumB`.
* `Papers.«arxiv-2211.02756».unitaryRep`, `Papers.«arxiv-2211.02756».tensorUnitaryRep`,
  `Papers.«arxiv-2211.02756».wignerTransform`, `Papers.«arxiv-2211.02756».tensorWignerTransform`,
  `Papers.«arxiv-2211.02756».reducedWignerTransform`.

## Source correspondence

* `enumerators_journal.tex`:
  * Section 2, lines 100–148 (`\label{equation:scalar-A-weight}`,
    `\label{equation:scalar-B-weight}`, Definition 2.2, complete and double enumerators).
  * Section 4 (`\label{section:vector}`), lines 324–356 and 448–479
    (`\label{equation:vector-A-weight}`, `\label{equation:vector-B-weight}`, Definition 4.1,
    Definition 4.8).
  * Section 5 (`\label{section:tensor}`), lines 517–563 and 667–671
    (`\label{equation:tensor-A-weight}`, `\label{equation:tensor-B-weight}`, Definition 5.1,
    `\label{definition:unitary-representation}`).

## Formalization notes

None.
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_02756

open QuantumInformation

/-! ### 1. Hamming support, weight, and weight shells -/

section SupportWeight

section Basic
variable {σ ι : Type*} [Fintype σ] [DecidableEq ι]

/-- Support of `v : σ → ι` relative to identity index `idIdx : ι`: `{s : σ | v s ≠ idIdx}`. -/
def opSupport (idIdx : ι) (v : σ → ι) : Finset σ :=
  Finset.univ.filter fun s ↦ v s ≠ idIdx

/-- Definitional expansion of `opSupport`. -/
theorem opSupport_def (idIdx : ι) (v : σ → ι) :
    opSupport idIdx v = Finset.univ.filter fun s ↦ v s ≠ idIdx := by rfl

@[simp, grind =]
theorem mem_opSupport {idIdx : ι} {v : σ → ι} {s : σ} :
    s ∈ opSupport idIdx v ↔ v s ≠ idIdx := by
  simp [opSupport_def]

@[simp]
theorem opSupport_const_idIdx (idIdx : ι) :
    opSupport idIdx (fun _ : σ ↦ idIdx) = ∅ := by
  ext s; simp

@[simp]
theorem opSupport_eq_empty_iff {idIdx : ι} {v : σ → ι} :
    opSupport idIdx v = ∅ ↔ v = fun _ ↦ idIdx := by
  simp [Finset.ext_iff, funext_iff]

/-- Hamming weight of `v : σ → ι` relative to `idIdx : ι`. -/
def opWeight (idIdx : ι) (v : σ → ι) : ℕ :=
  (opSupport idIdx v).card

/-- Definitional expansion of `opWeight`. -/
theorem opWeight_def (idIdx : ι) (v : σ → ι) :
    opWeight idIdx v = (opSupport idIdx v).card := by rfl

@[simp]
theorem opWeight_const_idIdx (idIdx : ι) :
    opWeight idIdx (fun _ : σ ↦ idIdx) = 0 := by
  simp [opWeight_def]

@[simp, grind =]
theorem opWeight_eq_zero_iff {idIdx : ι} {v : σ → ι} :
    opWeight idIdx v = 0 ↔ v = fun _ ↦ idIdx := by
  rw [opWeight_def, Finset.card_eq_zero, opSupport_eq_empty_iff]

/-- Hamming weight is at most `Fintype.card σ`. -/
theorem opWeight_le_card (idIdx : ι) (v : σ → ι) :
    opWeight idIdx v ≤ Fintype.card σ :=
  (opSupport idIdx v).card_le_univ

/-- Subset splitting for `opWeight` via intersection and set difference. -/
theorem opWeight_eq_card_inter_add_sdiff [DecidableEq σ] (idIdx : ι) (v : σ → ι) (J : Finset σ) :
    opWeight idIdx v = (opSupport idIdx v ∩ J).card + (opSupport idIdx v \ J).card := by
  rw [opWeight_def, Finset.card_inter_add_card_sdiff]

/-- Subset splitting for `opWeight` across `{s : σ // s ∈ J}` and `{s : σ // s ∉ J}`. -/
theorem opWeight_eq_subtype_add [DecidableEq σ] (idIdx : ι) (v : σ → ι) (J : Finset σ) :
    opWeight idIdx v =
      opWeight idIdx (fun s : {s : σ // s ∈ J} ↦ v s.1) +
        opWeight idIdx (fun s : {s : σ // s ∉ J} ↦ v s.1) := by
  have h1 : opWeight idIdx (fun s : {s : σ // s ∈ J} ↦ v s.1) = (opSupport idIdx v ∩ J).card := by
    rw [opWeight_def]
    refine Finset.card_bij (fun s _ ↦ s.1)
      (fun s hs ↦ by simp only [mem_opSupport] at hs; simp [hs, s.2])
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun s hs ↦ ?_)
    simp only [Finset.mem_inter, mem_opSupport] at hs
    exact ⟨⟨s, hs.2⟩, by simp [hs.1], rfl⟩
  have h2 : opWeight idIdx (fun s : {s : σ // s ∉ J} ↦ v s.1) = (opSupport idIdx v \ J).card := by
    rw [opWeight_def]
    refine Finset.card_bij (fun s _ ↦ s.1)
      (fun s hs ↦ by simp only [mem_opSupport] at hs; simp [hs, s.2])
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun s hs ↦ ?_)
    simp only [Finset.mem_sdiff, mem_opSupport] at hs
    exact ⟨⟨s, hs.2⟩, by simp [hs.1], rfl⟩
  rw [h1, h2, opWeight_def, Finset.card_inter_add_card_sdiff]

end Basic

@[simp]
theorem opSupport_sum {σ₁ σ₂ ι : Type*} [Fintype σ₁] [Fintype σ₂] [DecidableEq ι]
    (idIdx : ι) (v : σ₁ ⊕ σ₂ → ι) :
    opSupport idIdx v =
      (opSupport idIdx (v ∘ Sum.inl)).disjSum (opSupport idIdx (v ∘ Sum.inr)) := by
  ext s; cases s <;> simp

/-- Support of `Sum.elim v₁ v₂` decomposes as `Finset.disjSum`. -/
theorem opSupport_sumElim {σ₁ σ₂ ι : Type*} [Fintype σ₁] [Fintype σ₂] [DecidableEq ι]
    (idIdx : ι) (v₁ : σ₁ → ι) (v₂ : σ₂ → ι) :
    opSupport idIdx (Sum.elim v₁ v₂) = (opSupport idIdx v₁).disjSum (opSupport idIdx v₂) := by
  ext s; cases s <;> simp

@[simp]
theorem opWeight_sum {σ₁ σ₂ ι : Type*} [Fintype σ₁] [Fintype σ₂] [DecidableEq ι]
    (idIdx : ι) (v : σ₁ ⊕ σ₂ → ι) :
    opWeight idIdx v = opWeight idIdx (v ∘ Sum.inl) + opWeight idIdx (v ∘ Sum.inr) := by
  rw [opWeight_def, opSupport_sum, Finset.card_disjSum, ← opWeight_def, ← opWeight_def]

/-- Weight of `Sum.elim v₁ v₂` equals `opWeight idIdx v₁ + opWeight idIdx v₂`. -/
theorem opWeight_sumElim {σ₁ σ₂ ι : Type*} [Fintype σ₁] [Fintype σ₂] [DecidableEq ι]
    (idIdx : ι) (v₁ : σ₁ → ι) (v₂ : σ₂ → ι) :
    opWeight idIdx (Sum.elim v₁ v₂) = opWeight idIdx v₁ + opWeight idIdx v₂ := by
  rw [opWeight_def, opSupport_sumElim, Finset.card_disjSum, ← opWeight_def, ← opWeight_def]

@[simp]
theorem opWeight_comp_equiv {σ σ' ι : Type*} [Fintype σ] [Fintype σ'] [DecidableEq ι]
    (idIdx : ι) (e : σ' ≃ σ) (v : σ → ι) :
    opWeight idIdx (v ∘ e) = opWeight idIdx v := by
  rw [opWeight_def, opWeight_def]
  exact Finset.card_bij (fun s _ ↦ e s) (fun s hs ↦ by simpa using hs)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun s hs ↦ ⟨e.symm s, by simpa using hs, e.apply_symm_apply s⟩)

@[simp]
theorem opSupport_conjIdx {σ α ι : Type*} [Fintype σ] [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] {op : ι → Matrix α α ℂ} {idIdx : ι}
    {commPhase : ι → ι → ℂ} {rootOrder : ℕ}
    (hE : IsErrorBasis op idIdx commPhase rootOrder) (v : σ → ι) :
    opSupport idIdx (fun s ↦ hE.conjIdx (v s)) = opSupport idIdx v := by
  ext s; simp [hE.conjIdx_eq_idIdx_iff]

@[simp]
theorem opWeight_conjIdx {σ α ι : Type*} [Fintype σ] [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] {op : ι → Matrix α α ℂ} {idIdx : ι}
    {commPhase : ι → ι → ℂ} {rootOrder : ℕ}
    (hE : IsErrorBasis op idIdx commPhase rootOrder) (v : σ → ι) :
    opWeight idIdx (fun s ↦ hE.conjIdx (v s)) = opWeight idIdx v := by
  rw [opWeight_def, opSupport_conjIdx hE v, ← opWeight_def]

section Shell
variable {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]

/-- Shell of multi-site error indices of exact Hamming weight `d`. -/
def weightShell (idIdx : ι) (d : ℕ) : Finset (σ → ι) :=
  Finset.univ.filter fun v ↦ opWeight idIdx v = d

/-- Definitional expansion of `weightShell`. -/
theorem weightShell_def (idIdx : ι) (d : ℕ) :
    weightShell idIdx d = Finset.univ.filter fun v : σ → ι ↦ opWeight idIdx v = d := by rfl

@[simp, grind =]
theorem mem_weightShell {idIdx : ι} {d : ℕ} {v : σ → ι} :
    v ∈ weightShell idIdx d ↔ opWeight idIdx v = d := by
  simp [weightShell_def]

@[simp]
theorem weightShell_zero (idIdx : ι) :
    weightShell (σ := σ) idIdx 0 = {fun _ ↦ idIdx} := by
  ext v; simp

/-- Any weight shell with `d > Fintype.card σ` is empty. -/
theorem weightShell_eq_empty_of_lt (idIdx : ι) {d : ℕ} (hd : Fintype.card σ < d) :
    weightShell (σ := σ) idIdx d = ∅ := by
  ext v
  simp only [mem_weightShell, Finset.notMem_empty, iff_false]
  exact Nat.ne_of_lt (lt_of_le_of_lt (opWeight_le_card idIdx v) hd)

/-- Weight shells of distinct weights are pairwise disjoint. -/
theorem pairwiseDisjoint_weightShell (idIdx : ι) (s : Set ℕ) :
    s.PairwiseDisjoint (weightShell (σ := σ) idIdx) := by
  intro d₁ _ d₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_weightShell] at hv₁ hv₂
  exact hne (hv₁.symm.trans hv₂)

/-- The weight shells `0 ≤ d ≤ Fintype.card σ` partition `Finset.univ : Finset (σ → ι)`. -/
theorem biUnion_weightShell (idIdx : ι) :
    (Finset.Icc 0 (Fintype.card σ)).biUnion (weightShell (σ := σ) idIdx) = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_Icc, zero_le, true_and, mem_weightShell,
    Finset.mem_univ, iff_true]
  exact ⟨opWeight idIdx v, opWeight_le_card idIdx v, rfl⟩

end Shell

end SupportWeight

/-! ### 2. Scalar, complete, and double weight enumerators -/

section ScalarEnumerators

variable {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype ι] [DecidableEq ι]

/-- Shor–Laflamme scalar `A`-weight at Hamming weight `d`:
`A_d(M₁, M₂) = ∑_{E ∈ 𝓔^n[d]} Tr(Eᴴ M₁) Tr(E M₂)`. -/
def scalarWeightA (op : ι → Matrix α α ℂ) (idIdx : ι) (d : ℕ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : ℂ :=
  ∑ v ∈ weightShell idIdx d,
    ((multiOp op v)ᴴ * M₁).trace * (multiOp op v * M₂).trace

/-- Definitional expansion of `scalarWeightA`. -/
theorem scalarWeightA_def (op : ι → Matrix α α ℂ) (idIdx : ι) (d : ℕ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    scalarWeightA op idIdx d M₁ M₂ =
      ∑ v ∈ weightShell idIdx d,
        ((multiOp op v)ᴴ * M₁).trace * (multiOp op v * M₂).trace := by rfl

/-- Shor–Laflamme scalar `B`-weight at Hamming weight `d`:
`B_d(M₁, M₂) = ∑_{E ∈ 𝓔^n[d]} Tr(Eᴴ M₁ E M₂)`. -/
def scalarWeightB (op : ι → Matrix α α ℂ) (idIdx : ι) (d : ℕ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : ℂ :=
  ∑ v ∈ weightShell idIdx d,
    ((multiOp op v)ᴴ * M₁ * multiOp op v * M₂).trace

/-- Definitional expansion of `scalarWeightB`. -/
theorem scalarWeightB_def (op : ι → Matrix α α ℂ) (idIdx : ι) (d : ℕ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    scalarWeightB op idIdx d M₁ M₂ =
      ∑ v ∈ weightShell idIdx d,
        ((multiOp op v)ᴴ * M₁ * multiOp op v * M₂).trace := by rfl

/-- Univariate Shor–Laflamme `A`-enumerator polynomial `A(z; M₁, M₂)`. -/
def scalarEnumA (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : Polynomial ℂ :=
  ∑ v : σ → ι,
    Polynomial.C (((multiOp op v)ᴴ * M₁).trace * (multiOp op v * M₂).trace) *
      Polynomial.X ^ opWeight idIdx v

/-- Definitional expansion of `scalarEnumA`. -/
theorem scalarEnumA_def (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    scalarEnumA op idIdx M₁ M₂ =
      ∑ v : σ → ι,
        Polynomial.C (((multiOp op v)ᴴ * M₁).trace * (multiOp op v * M₂).trace) *
          Polynomial.X ^ opWeight idIdx v := by rfl

/-- Univariate Shor–Laflamme `B`-enumerator polynomial `B(z; M₁, M₂)`. -/
def scalarEnumB (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : Polynomial ℂ :=
  ∑ v : σ → ι,
    Polynomial.C (((multiOp op v)ᴴ * M₁ * multiOp op v * M₂).trace) *
      Polynomial.X ^ opWeight idIdx v

/-- Definitional expansion of `scalarEnumB`. -/
theorem scalarEnumB_def (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    scalarEnumB op idIdx M₁ M₂ =
      ∑ v : σ → ι,
        Polynomial.C (((multiOp op v)ᴴ * M₁ * multiOp op v * M₂).trace) *
          Polynomial.X ^ opWeight idIdx v := by rfl

@[simp]
theorem coeff_scalarEnumA (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (d : ℕ) :
    (scalarEnumA op idIdx M₁ M₂).coeff d = scalarWeightA op idIdx d M₁ M₂ := by
  simp [scalarEnumA_def, scalarWeightA_def, weightShell_def, Finset.sum_filter, mul_assoc, eq_comm]

@[simp]
theorem coeff_scalarEnumB (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (d : ℕ) :
    (scalarEnumB op idIdx M₁ M₂).coeff d = scalarWeightB op idIdx d M₁ M₂ := by
  simp [scalarEnumB_def, scalarWeightB_def, weightShell_def, Finset.sum_filter, eq_comm]

/-- Shell-sum representation `A(z) = ∑_{d=0}^n A_d z^d`. -/
theorem scalarEnumA_eq_sum_weightShell (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    scalarEnumA op idIdx M₁ M₂ =
      ∑ d ∈ Finset.Icc 0 (Fintype.card σ),
        Polynomial.C (scalarWeightA op idIdx d M₁ M₂) * Polynomial.X ^ d := by
  ext k
  simp only [coeff_scalarEnumA, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_Icc, zero_le, true_and]
  split_ifs with hk
  · rfl
  · rw [scalarWeightA_def, weightShell_eq_empty_of_lt idIdx (not_le.mp hk), Finset.sum_empty]

/-- Shell-sum representation `B(z) = ∑_{d=0}^n B_d z^d`. -/
theorem scalarEnumB_eq_sum_weightShell (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    scalarEnumB op idIdx M₁ M₂ =
      ∑ d ∈ Finset.Icc 0 (Fintype.card σ),
        Polynomial.C (scalarWeightB op idIdx d M₁ M₂) * Polynomial.X ^ d := by
  ext k
  simp only [coeff_scalarEnumB, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_Icc, zero_le, true_and]
  split_ifs with hk
  · rfl
  · rw [scalarWeightB_def, weightShell_eq_empty_of_lt idIdx (not_le.mp hk), Finset.sum_empty]

/-- Homogeneous bivariate `A`-enumerator `A(w, z) = ∑_E Tr(Eᴴ M₁) Tr(E M₂) w^{n - wt(E)} z^{wt(E)}`,
with `X 0 = w` and `X 1 = z`. -/
def homScalarEnumA (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ v : σ → ι,
    MvPolynomial.C (((multiOp op v)ᴴ * M₁).trace * (multiOp op v * M₂).trace) *
      MvPolynomial.X 0 ^ (Fintype.card σ - opWeight idIdx v) *
      MvPolynomial.X 1 ^ opWeight idIdx v

/-- Definitional expansion of `homScalarEnumA`. -/
theorem homScalarEnumA_def (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    homScalarEnumA op idIdx M₁ M₂ =
      ∑ v : σ → ι,
        MvPolynomial.C (((multiOp op v)ᴴ * M₁).trace * (multiOp op v * M₂).trace) *
          MvPolynomial.X 0 ^ (Fintype.card σ - opWeight idIdx v) *
          MvPolynomial.X 1 ^ opWeight idIdx v := by rfl

/-- Homogeneous bivariate `B`-enumerator `B(w, z) = ∑_E Tr(Eᴴ M₁ E M₂) w^{n - wt(E)} z^{wt(E)}`,
with `X 0 = w` and `X 1 = z`. -/
def homScalarEnumB (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ v : σ → ι,
    MvPolynomial.C (((multiOp op v)ᴴ * M₁ * multiOp op v * M₂).trace) *
      MvPolynomial.X 0 ^ (Fintype.card σ - opWeight idIdx v) *
      MvPolynomial.X 1 ^ opWeight idIdx v

/-- Definitional expansion of `homScalarEnumB`. -/
theorem homScalarEnumB_def (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    homScalarEnumB op idIdx M₁ M₂ =
      ∑ v : σ → ι,
        MvPolynomial.C (((multiOp op v)ᴴ * M₁ * multiOp op v * M₂).trace) *
          MvPolynomial.X 0 ^ (Fintype.card σ - opWeight idIdx v) *
          MvPolynomial.X 1 ^ opWeight idIdx v := by rfl

@[simp]
theorem aeval_one_X_homScalarEnumA (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    MvPolynomial.aeval ![1, Polynomial.X] (homScalarEnumA op idIdx M₁ M₂) =
      scalarEnumA op idIdx M₁ M₂ := by
  simp [homScalarEnumA_def, scalarEnumA_def, Polynomial.algebraMap_eq]

@[simp]
theorem aeval_one_X_homScalarEnumB (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    MvPolynomial.aeval ![1, Polynomial.X] (homScalarEnumB op idIdx M₁ M₂) =
      scalarEnumB op idIdx M₁ M₂ := by
  simp [homScalarEnumB_def, scalarEnumB_def, Polynomial.algebraMap_eq]

end ScalarEnumerators

section CompleteEnumerators

/-- Number of occurrences `wt_r(v) = |{s : σ | v s = r}|` of basis index `r` in `v : σ → ι`. -/
def occCount {σ ι : Type*} [Fintype σ] [DecidableEq ι] (r : ι) (v : σ → ι) : ℕ :=
  (Finset.univ.filter fun s ↦ v s = r).card

/-- Definitional expansion of `occCount`. -/
theorem occCount_def {σ ι : Type*} [Fintype σ] [DecidableEq ι] (r : ι) (v : σ → ι) :
    occCount r v = (Finset.univ.filter fun s ↦ v s = r).card := by rfl

variable {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype ι] [DecidableEq ι]

/-- Complete `E`-enumerator `E(u; M₁, M₂) = ∑_G Tr(Gᴴ M₁) Tr(G M₂) ∏_R u_R^{wt_R(G)}`. -/
def completeEnumE (op : ι → Matrix α α ℂ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : MvPolynomial ι ℂ :=
  ∑ v : σ → ι,
    MvPolynomial.C (((multiOp op v)ᴴ * M₁).trace * (multiOp op v * M₂).trace) *
      ∏ r : ι, MvPolynomial.X r ^ occCount r v

/-- Definitional expansion of `completeEnumE`. -/
theorem completeEnumE_def (op : ι → Matrix α α ℂ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    completeEnumE op M₁ M₂ =
      ∑ v : σ → ι,
        MvPolynomial.C (((multiOp op v)ᴴ * M₁).trace * (multiOp op v * M₂).trace) *
          ∏ r : ι, MvPolynomial.X r ^ occCount r v := by rfl

/-- Complete `F`-enumerator `F(u; M₁, M₂) = ∑_G Tr(Gᴴ M₁ G M₂) ∏_R u_R^{wt_R(G)}`. -/
def completeEnumF (op : ι → Matrix α α ℂ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : MvPolynomial ι ℂ :=
  ∑ v : σ → ι,
    MvPolynomial.C (((multiOp op v)ᴴ * M₁ * multiOp op v * M₂).trace) *
      ∏ r : ι, MvPolynomial.X r ^ occCount r v

/-- Definitional expansion of `completeEnumF`. -/
theorem completeEnumF_def (op : ι → Matrix α α ℂ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    completeEnumF op M₁ M₂ =
      ∑ v : σ → ι,
        MvPolynomial.C (((multiOp op v)ᴴ * M₁ * multiOp op v * M₂).trace) *
          ∏ r : ι, MvPolynomial.X r ^ occCount r v := by rfl

end CompleteEnumerators

section DoubleEnumerators

/-- `X`-weight `|{s : σ | (v s).1 ≠ z₁}|` of a product-indexed Pauli string `v : σ → κ₁ × κ₂`. -/
def pauliWeightX {σ κ₁ κ₂ : Type*} [Fintype σ] [DecidableEq κ₁]
    (z₁ : κ₁) (v : σ → κ₁ × κ₂) : ℕ :=
  (Finset.univ.filter fun s ↦ (v s).1 ≠ z₁).card

/-- Definitional expansion of `pauliWeightX`. -/
theorem pauliWeightX_def {σ κ₁ κ₂ : Type*} [Fintype σ] [DecidableEq κ₁]
    (z₁ : κ₁) (v : σ → κ₁ × κ₂) :
    pauliWeightX z₁ v = (Finset.univ.filter fun s ↦ (v s).1 ≠ z₁).card := by rfl

/-- `Z`-weight `|{s : σ | (v s).2 ≠ z₂}|` of a product-indexed Pauli string `v : σ → κ₁ × κ₂`. -/
def pauliWeightZ {σ κ₁ κ₂ : Type*} [Fintype σ] [DecidableEq κ₂]
    (z₂ : κ₂) (v : σ → κ₁ × κ₂) : ℕ :=
  (Finset.univ.filter fun s ↦ (v s).2 ≠ z₂).card

/-- Definitional expansion of `pauliWeightZ`. -/
theorem pauliWeightZ_def {σ κ₁ κ₂ : Type*} [Fintype σ] [DecidableEq κ₂]
    (z₂ : κ₂) (v : σ → κ₁ × κ₂) :
    pauliWeightZ z₂ v = (Finset.univ.filter fun s ↦ (v s).2 ≠ z₂).card := by rfl

variable {σ α κ₁ κ₂ : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
  [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

/-- Inhomogeneous double enumerator `C(x, z; M₁, M₂)` (`X 0 = x`, `X 1 = z`). -/
def doubleEnumC (op : κ₁ × κ₂ → Matrix α α ℂ) (z₁ : κ₁) (z₂ : κ₂)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ v : σ → κ₁ × κ₂,
    MvPolynomial.C (((multiOp op v)ᴴ * M₁).trace * (multiOp op v * M₂).trace) *
      MvPolynomial.X 0 ^ pauliWeightX z₁ v * MvPolynomial.X 1 ^ pauliWeightZ z₂ v

/-- Definitional expansion of `doubleEnumC`. -/
theorem doubleEnumC_def (op : κ₁ × κ₂ → Matrix α α ℂ) (z₁ : κ₁) (z₂ : κ₂)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    doubleEnumC op z₁ z₂ M₁ M₂ =
      ∑ v : σ → κ₁ × κ₂,
        MvPolynomial.C (((multiOp op v)ᴴ * M₁).trace * (multiOp op v * M₂).trace) *
          MvPolynomial.X 0 ^ pauliWeightX z₁ v * MvPolynomial.X 1 ^ pauliWeightZ z₂ v := by rfl

/-- Inhomogeneous double enumerator `D(x, z; M₁, M₂)` (`X 0 = x`, `X 1 = z`). -/
def doubleEnumD (op : κ₁ × κ₂ → Matrix α α ℂ) (z₁ : κ₁) (z₂ : κ₂)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ v : σ → κ₁ × κ₂,
    MvPolynomial.C (((multiOp op v)ᴴ * M₁ * multiOp op v * M₂).trace) *
      MvPolynomial.X 0 ^ pauliWeightX z₁ v * MvPolynomial.X 1 ^ pauliWeightZ z₂ v

/-- Definitional expansion of `doubleEnumD`. -/
theorem doubleEnumD_def (op : κ₁ × κ₂ → Matrix α α ℂ) (z₁ : κ₁) (z₂ : κ₂)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    doubleEnumD op z₁ z₂ M₁ M₂ =
      ∑ v : σ → κ₁ × κ₂,
        MvPolynomial.C (((multiOp op v)ᴴ * M₁ * multiOp op v * M₂).trace) *
          MvPolynomial.X 0 ^ pauliWeightX z₁ v * MvPolynomial.X 1 ^ pauliWeightZ z₂ v := by rfl

/-- Homogeneous bidegree-`(n, n)` double enumerator `C(w, x, y, z; M₁, M₂) = w^n y^n C(x/y, z/w)`,
with `X 0 = w`, `X 1 = x`, `X 2 = y`, `X 3 = z`. -/
def homDoubleEnumC (op : κ₁ × κ₂ → Matrix α α ℂ) (z₁ : κ₁) (z₂ : κ₂)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : MvPolynomial (Fin 4) ℂ :=
  ∑ v : σ → κ₁ × κ₂,
    MvPolynomial.C (((multiOp op v)ᴴ * M₁).trace * (multiOp op v * M₂).trace) *
      MvPolynomial.X 0 ^ (Fintype.card σ - pauliWeightZ z₂ v) *
      MvPolynomial.X 1 ^ pauliWeightX z₁ v *
      MvPolynomial.X 2 ^ (Fintype.card σ - pauliWeightX z₁ v) *
      MvPolynomial.X 3 ^ pauliWeightZ z₂ v

/-- Definitional expansion of `homDoubleEnumC`. -/
theorem homDoubleEnumC_def (op : κ₁ × κ₂ → Matrix α α ℂ) (z₁ : κ₁) (z₂ : κ₂)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    homDoubleEnumC op z₁ z₂ M₁ M₂ =
      ∑ v : σ → κ₁ × κ₂,
        MvPolynomial.C (((multiOp op v)ᴴ * M₁).trace * (multiOp op v * M₂).trace) *
          MvPolynomial.X 0 ^ (Fintype.card σ - pauliWeightZ z₂ v) *
          MvPolynomial.X 1 ^ pauliWeightX z₁ v *
          MvPolynomial.X 2 ^ (Fintype.card σ - pauliWeightX z₁ v) *
          MvPolynomial.X 3 ^ pauliWeightZ z₂ v := by rfl

/-- Homogeneous bidegree-`(n, n)` double enumerator `D(w, x, y, z; M₁, M₂) = w^n y^n D(x/y, z/w)`,
with `X 0 = w`, `X 1 = x`, `X 2 = y`, `X 3 = z`. -/
def homDoubleEnumD (op : κ₁ × κ₂ → Matrix α α ℂ) (z₁ : κ₁) (z₂ : κ₂)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : MvPolynomial (Fin 4) ℂ :=
  ∑ v : σ → κ₁ × κ₂,
    MvPolynomial.C (((multiOp op v)ᴴ * M₁ * multiOp op v * M₂).trace) *
      MvPolynomial.X 0 ^ (Fintype.card σ - pauliWeightZ z₂ v) *
      MvPolynomial.X 1 ^ pauliWeightX z₁ v *
      MvPolynomial.X 2 ^ (Fintype.card σ - pauliWeightX z₁ v) *
      MvPolynomial.X 3 ^ pauliWeightZ z₂ v

/-- Definitional expansion of `homDoubleEnumD`. -/
theorem homDoubleEnumD_def (op : κ₁ × κ₂ → Matrix α α ℂ) (z₁ : κ₁) (z₂ : κ₂)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    homDoubleEnumD op z₁ z₂ M₁ M₂ =
      ∑ v : σ → κ₁ × κ₂,
        MvPolynomial.C (((multiOp op v)ᴴ * M₁ * multiOp op v * M₂).trace) *
          MvPolynomial.X 0 ^ (Fintype.card σ - pauliWeightZ z₂ v) *
          MvPolynomial.X 1 ^ pauliWeightX z₁ v *
          MvPolynomial.X 2 ^ (Fintype.card σ - pauliWeightX z₁ v) *
          MvPolynomial.X 3 ^ pauliWeightZ z₂ v := by rfl

end DoubleEnumerators

/-! ### 3. Leg insertion, vector enumerators, reduced enumerators, and tensor enumerators -/

section LegInsertion

variable {σ ι : Type*} [DecidableEq σ]

/-- Single-leg splice `e ⊗_j f : σ → ι`, placing `e` at site `j` and `f` on `{s : σ // s ≠ j}`. -/
def legInsert (j : σ) (e : ι) (f : {s : σ // s ≠ j} → ι) : σ → ι :=
  fun s ↦ if h : s = j then e else f ⟨s, h⟩

/-- Definitional expansion of `legInsert`. -/
theorem legInsert_def (j : σ) (e : ι) (f : {s : σ // s ≠ j} → ι) :
    legInsert j e f = fun s ↦ if h : s = j then e else f ⟨s, h⟩ := by rfl

@[simp, grind =]
theorem legInsert_self (j : σ) (e : ι) (f : {s : σ // s ≠ j} → ι) :
    legInsert j e f j = e := by
  simp [legInsert_def]

@[simp, grind =]
theorem legInsert_of_ne {j s : σ} (hs : s ≠ j) (e : ι) (f : {s : σ // s ≠ j} → ι) :
    legInsert j e f s = f ⟨s, hs⟩ := by
  simp [legInsert_def, hs]

/-- Canonical bijection `(ι × ({s : σ // s ≠ j} → ι)) ≃ (σ → ι)` given by `legInsert j`. -/
def legInsertEquiv (j : σ) : (ι × ({s : σ // s ≠ j} → ι)) ≃ (σ → ι) where
  toFun p := legInsert j p.1 p.2
  invFun v := (v j, fun s ↦ v s.1)
  left_inv p := by
    ext s
    · simp
    · exact legInsert_of_ne s.2 p.1 p.2
  right_inv v := by
    ext s
    by_cases hs : s = j
    · subst hs; simp
    · simp [hs]

@[simp]
theorem legInsertEquiv_apply (j : σ) (p : ι × ({s : σ // s ≠ j} → ι)) :
    legInsertEquiv j p = legInsert j p.1 p.2 := by rfl

@[simp]
theorem legInsertEquiv_symm_apply (j : σ) (v : σ → ι) :
    (legInsertEquiv j).symm v = (v j, fun s ↦ v s.1) := by rfl

/-- Multi-leg splice `e ⊗_J f : σ → ι`, placing `e` on `J : Finset σ` and `f` on `{s // s ∉ J}`. -/
def legsInsert (J : Finset σ) (e : J → ι) (f : {s : σ // s ∉ J} → ι) : σ → ι :=
  fun s ↦ if h : s ∈ J then e ⟨s, h⟩ else f ⟨s, h⟩

/-- Definitional expansion of `legsInsert`. -/
theorem legsInsert_def (J : Finset σ) (e : J → ι) (f : {s : σ // s ∉ J} → ι) :
    legsInsert J e f = fun s ↦ if h : s ∈ J then e ⟨s, h⟩ else f ⟨s, h⟩ := by rfl

@[simp, grind =]
theorem legsInsert_of_mem {J : Finset σ} {s : σ} (hs : s ∈ J)
    (e : J → ι) (f : {s : σ // s ∉ J} → ι) :
    legsInsert J e f s = e ⟨s, hs⟩ := by
  simp [legsInsert_def, hs]

@[simp, grind =]
theorem legsInsert_of_notMem {J : Finset σ} {s : σ} (hs : s ∉ J)
    (e : J → ι) (f : {s : σ // s ∉ J} → ι) :
    legsInsert J e f s = f ⟨s, hs⟩ := by
  simp [legsInsert_def, hs]

/-- Canonical bijection `((J → ι) × ({s : σ // s ∉ J} → ι)) ≃ (σ → ι)` given by `legsInsert J`. -/
def legsInsertEquiv (J : Finset σ) : ((J → ι) × ({s : σ // s ∉ J} → ι)) ≃ (σ → ι) where
  toFun p := legsInsert J p.1 p.2
  invFun v := (fun s ↦ v s.1, fun s ↦ v s.1)
  left_inv p := by
    ext s
    · exact legsInsert_of_mem s.2 p.1 p.2
    · exact legsInsert_of_notMem s.2 p.1 p.2
  right_inv v := by
    ext s
    by_cases hs : s ∈ J <;> simp [hs]

@[simp]
theorem legsInsertEquiv_apply (J : Finset σ) (p : (J → ι) × ({s : σ // s ∉ J} → ι)) :
    legsInsertEquiv J p = legsInsert J p.1 p.2 := by rfl

@[simp]
theorem legsInsertEquiv_symm_apply (J : Finset σ) (v : σ → ι) :
    (legsInsertEquiv J).symm v = (fun s ↦ v s.1, fun s ↦ v s.1) := by rfl

/-- Single-leg `legInsert j` agrees with `legsInsert {j}` on `J = {j}`. -/
theorem legInsert_eq_legsInsert_singleton (j : σ) (e : ι) (f : {s : σ // s ≠ j} → ι) :
    legInsert j e f =
      legsInsert {j} (fun _ ↦ e) (fun s ↦ f ⟨s.1, by simpa using s.2⟩) := by
  ext s
  by_cases hs : s = j
  · subst hs; simp
  · simp [hs]

end LegInsertion

section VectorAndTensorEnumerators

variable {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype ι] [DecidableEq ι]

/-- Vector `A`-weight `A^{(j)}_d(e, e'; M₁, M₂)` at leg `j` and off-leg weight `d`. -/
def vectorWeightA (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ) (d : ℕ) (e e' : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : ℂ :=
  ∑ f ∈ weightShell idIdx d,
    ((multiOp op (legInsert j e f))ᴴ * M₁).trace *
      (multiOp op (legInsert j e' f) * M₂).trace

/-- Definitional expansion of `vectorWeightA`. -/
theorem vectorWeightA_def (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ) (d : ℕ) (e e' : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    vectorWeightA op idIdx j d e e' M₁ M₂ =
      ∑ f ∈ weightShell idIdx d,
        ((multiOp op (legInsert j e f))ᴴ * M₁).trace *
          (multiOp op (legInsert j e' f) * M₂).trace := by rfl

/-- Vector `B`-weight `B^{(j)}_d(e, e'; M₁, M₂)` at leg `j` and off-leg weight `d`. -/
def vectorWeightB (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ) (d : ℕ) (e e' : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : ℂ :=
  ∑ f ∈ weightShell idIdx d,
    ((multiOp op (legInsert j e f))ᴴ * M₁ * multiOp op (legInsert j e' f) * M₂).trace

/-- Definitional expansion of `vectorWeightB`. -/
theorem vectorWeightB_def (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ) (d : ℕ) (e e' : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    vectorWeightB op idIdx j d e e' M₁ M₂ =
      ∑ f ∈ weightShell idIdx d,
        ((multiOp op (legInsert j e f))ᴴ * M₁ *
          multiOp op (legInsert j e' f) * M₂).trace := by rfl

/-- Vector `A`-enumerator `𝐀^{(j)}(z; M₁, M₂)` at leg `j`, valued in `Matrix ι ι (Polynomial ℂ)`. -/
def vectorEnumA (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : Matrix ι ι (Polynomial ℂ) :=
  Matrix.of fun e e' ↦
    ∑ f : {s : σ // s ≠ j} → ι,
      Polynomial.C (((multiOp op (legInsert j e f))ᴴ * M₁).trace *
        (multiOp op (legInsert j e' f) * M₂).trace) * Polynomial.X ^ opWeight idIdx f

/-- Definitional expansion of `vectorEnumA`. -/
theorem vectorEnumA_def (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    vectorEnumA op idIdx j M₁ M₂ =
      Matrix.of fun e e' ↦
        ∑ f : {s : σ // s ≠ j} → ι,
          Polynomial.C (((multiOp op (legInsert j e f))ᴴ * M₁).trace *
            (multiOp op (legInsert j e' f) * M₂).trace) * Polynomial.X ^ opWeight idIdx f := by rfl

@[simp]
theorem vectorEnumA_apply (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e e' : ι) :
    vectorEnumA op idIdx j M₁ M₂ e e' =
      ∑ f : {s : σ // s ≠ j} → ι,
        Polynomial.C (((multiOp op (legInsert j e f))ᴴ * M₁).trace *
          (multiOp op (legInsert j e' f) * M₂).trace) * Polynomial.X ^ opWeight idIdx f := by rfl

/-- Coefficient extraction for `vectorEnumA`. -/
theorem coeff_vectorEnumA_apply (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e e' : ι) (d : ℕ) :
    (vectorEnumA op idIdx j M₁ M₂ e e').coeff d = vectorWeightA op idIdx j d e e' M₁ M₂ := by
  simp [vectorEnumA_apply, vectorWeightA_def, weightShell_def, Finset.sum_filter,
    mul_assoc, eq_comm]

/-- Vector `B`-enumerator `𝐁^{(j)}(z; M₁, M₂)` at leg `j`, valued in `Matrix ι ι (Polynomial ℂ)`. -/
def vectorEnumB (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : Matrix ι ι (Polynomial ℂ) :=
  Matrix.of fun e e' ↦
    ∑ f : {s : σ // s ≠ j} → ι,
      Polynomial.C (((multiOp op (legInsert j e f))ᴴ * M₁ *
        multiOp op (legInsert j e' f) * M₂).trace) * Polynomial.X ^ opWeight idIdx f

/-- Definitional expansion of `vectorEnumB`. -/
theorem vectorEnumB_def (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    vectorEnumB op idIdx j M₁ M₂ =
      Matrix.of fun e e' ↦
        ∑ f : {s : σ // s ≠ j} → ι,
          Polynomial.C (((multiOp op (legInsert j e f))ᴴ * M₁ *
            multiOp op (legInsert j e' f) * M₂).trace) * Polynomial.X ^ opWeight idIdx f := by rfl

@[simp]
theorem vectorEnumB_apply (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e e' : ι) :
    vectorEnumB op idIdx j M₁ M₂ e e' =
      ∑ f : {s : σ // s ≠ j} → ι,
        Polynomial.C (((multiOp op (legInsert j e f))ᴴ * M₁ *
          multiOp op (legInsert j e' f) * M₂).trace) * Polynomial.X ^ opWeight idIdx f := by rfl

/-- Coefficient extraction for `vectorEnumB`. -/
theorem coeff_vectorEnumB_apply (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e e' : ι) (d : ℕ) :
    (vectorEnumB op idIdx j M₁ M₂ e e').coeff d = vectorWeightB op idIdx j d e e' M₁ M₂ := by
  simp [vectorEnumB_apply, vectorWeightB_def, weightShell_def, Finset.sum_filter, eq_comm]

/-- Homogeneous vector `A`-enumerator `𝐀^{(j)}(w, z; M₁, M₂)` of degree `|σ| - 1`. -/
def homVectorEnumA (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : Matrix ι ι (MvPolynomial (Fin 2) ℂ) :=
  Matrix.of fun e e' ↦
    ∑ f : {s : σ // s ≠ j} → ι,
      MvPolynomial.C (((multiOp op (legInsert j e f))ᴴ * M₁).trace *
        (multiOp op (legInsert j e' f) * M₂).trace) *
        MvPolynomial.X 0 ^ (Fintype.card {s : σ // s ≠ j} - opWeight idIdx f) *
        MvPolynomial.X 1 ^ opWeight idIdx f

/-- Definitional expansion of `homVectorEnumA`. -/
theorem homVectorEnumA_def (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    homVectorEnumA op idIdx j M₁ M₂ =
      Matrix.of fun e e' ↦
        ∑ f : {s : σ // s ≠ j} → ι,
          MvPolynomial.C (((multiOp op (legInsert j e f))ᴴ * M₁).trace *
            (multiOp op (legInsert j e' f) * M₂).trace) *
            MvPolynomial.X 0 ^ (Fintype.card {s : σ // s ≠ j} - opWeight idIdx f) *
            MvPolynomial.X 1 ^ opWeight idIdx f := by rfl

@[simp]
theorem homVectorEnumA_apply (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e e' : ι) :
    homVectorEnumA op idIdx j M₁ M₂ e e' =
      ∑ f : {s : σ // s ≠ j} → ι,
        MvPolynomial.C (((multiOp op (legInsert j e f))ᴴ * M₁).trace *
          (multiOp op (legInsert j e' f) * M₂).trace) *
          MvPolynomial.X 0 ^ (Fintype.card {s : σ // s ≠ j} - opWeight idIdx f) *
          MvPolynomial.X 1 ^ opWeight idIdx f := by rfl

/-- Homogeneous vector `B`-enumerator `𝐁^{(j)}(w, z; M₁, M₂)` of degree `|σ| - 1`. -/
def homVectorEnumB (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : Matrix ι ι (MvPolynomial (Fin 2) ℂ) :=
  Matrix.of fun e e' ↦
    ∑ f : {s : σ // s ≠ j} → ι,
      MvPolynomial.C (((multiOp op (legInsert j e f))ᴴ * M₁ *
        multiOp op (legInsert j e' f) * M₂).trace) *
        MvPolynomial.X 0 ^ (Fintype.card {s : σ // s ≠ j} - opWeight idIdx f) *
        MvPolynomial.X 1 ^ opWeight idIdx f

/-- Definitional expansion of `homVectorEnumB`. -/
theorem homVectorEnumB_def (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    homVectorEnumB op idIdx j M₁ M₂ =
      Matrix.of fun e e' ↦
        ∑ f : {s : σ // s ≠ j} → ι,
          MvPolynomial.C (((multiOp op (legInsert j e f))ᴴ * M₁ *
            multiOp op (legInsert j e' f) * M₂).trace) *
            MvPolynomial.X 0 ^ (Fintype.card {s : σ // s ≠ j} - opWeight idIdx f) *
            MvPolynomial.X 1 ^ opWeight idIdx f := by rfl

@[simp]
theorem homVectorEnumB_apply (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e e' : ι) :
    homVectorEnumB op idIdx j M₁ M₂ e e' =
      ∑ f : {s : σ // s ≠ j} → ι,
        MvPolynomial.C (((multiOp op (legInsert j e f))ᴴ * M₁ *
          multiOp op (legInsert j e' f) * M₂).trace) *
          MvPolynomial.X 0 ^ (Fintype.card {s : σ // s ≠ j} - opWeight idIdx f) *
          MvPolynomial.X 1 ^ opWeight idIdx f := by rfl

/-- Reduced vector `A`-enumerator `𝐀̃^{(j)}(z; M₁, M₂)`: restriction of `vectorEnumA` to the
diagonal `e ↦ vectorEnumA ... e e`. -/
def reducedVectorEnumA (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : ι → Polynomial ℂ :=
  Matrix.diag (vectorEnumA op idIdx j M₁ M₂)

/-- Definitional expansion of `reducedVectorEnumA`. -/
theorem reducedVectorEnumA_def (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    reducedVectorEnumA op idIdx j M₁ M₂ = Matrix.diag (vectorEnumA op idIdx j M₁ M₂) := by rfl

@[simp]
theorem reducedVectorEnumA_apply (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e : ι) :
    reducedVectorEnumA op idIdx j M₁ M₂ e = vectorEnumA op idIdx j M₁ M₂ e e := by rfl

/-- Reduced vector `B`-enumerator `𝐁̃^{(j)}(z; M₁, M₂)`: restriction of `vectorEnumB` to the
diagonal `e ↦ vectorEnumB ... e e`. -/
def reducedVectorEnumB (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : ι → Polynomial ℂ :=
  Matrix.diag (vectorEnumB op idIdx j M₁ M₂)

/-- Definitional expansion of `reducedVectorEnumB`. -/
theorem reducedVectorEnumB_def (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    reducedVectorEnumB op idIdx j M₁ M₂ = Matrix.diag (vectorEnumB op idIdx j M₁ M₂) := by rfl

@[simp]
theorem reducedVectorEnumB_apply (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e : ι) :
    reducedVectorEnumB op idIdx j M₁ M₂ e = vectorEnumB op idIdx j M₁ M₂ e e := by rfl

/-- Homogeneous reduced vector `A`-enumerator `𝐀̃^{(j)}(w, z; M₁, M₂)`. -/
def homReducedVectorEnumA (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : ι → MvPolynomial (Fin 2) ℂ :=
  Matrix.diag (homVectorEnumA op idIdx j M₁ M₂)

/-- Definitional expansion of `homReducedVectorEnumA`. -/
theorem homReducedVectorEnumA_def (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    homReducedVectorEnumA op idIdx j M₁ M₂ = Matrix.diag (homVectorEnumA op idIdx j M₁ M₂) := by
  rfl

@[simp]
theorem homReducedVectorEnumA_apply (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e : ι) :
    homReducedVectorEnumA op idIdx j M₁ M₂ e = homVectorEnumA op idIdx j M₁ M₂ e e := by rfl

/-- Homogeneous reduced vector `B`-enumerator `𝐁̃^{(j)}(w, z; M₁, M₂)`. -/
def homReducedVectorEnumB (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : ι → MvPolynomial (Fin 2) ℂ :=
  Matrix.diag (homVectorEnumB op idIdx j M₁ M₂)

/-- Definitional expansion of `homReducedVectorEnumB`. -/
theorem homReducedVectorEnumB_def (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    homReducedVectorEnumB op idIdx j M₁ M₂ = Matrix.diag (homVectorEnumB op idIdx j M₁ M₂) := by
  rfl

@[simp]
theorem homReducedVectorEnumB_apply (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e : ι) :
    homReducedVectorEnumB op idIdx j M₁ M₂ e = homVectorEnumB op idIdx j M₁ M₂ e e := by rfl

/-- Tensor `A`-weight `A^{(J)}_d(e, e'; M₁, M₂)` on leg subset `J : Finset σ`. -/
def tensorWeightA (op : ι → Matrix α α ℂ) (idIdx : ι) (J : Finset σ) (d : ℕ) (e e' : J → ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : ℂ :=
  ∑ f ∈ weightShell idIdx d,
    ((multiOp op (legsInsert J e f))ᴴ * M₁).trace *
      (multiOp op (legsInsert J e' f) * M₂).trace

/-- Definitional expansion of `tensorWeightA`. -/
theorem tensorWeightA_def (op : ι → Matrix α α ℂ) (idIdx : ι) (J : Finset σ) (d : ℕ)
    (e e' : J → ι) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    tensorWeightA op idIdx J d e e' M₁ M₂ =
      ∑ f ∈ weightShell idIdx d,
        ((multiOp op (legsInsert J e f))ᴴ * M₁).trace *
          (multiOp op (legsInsert J e' f) * M₂).trace := by rfl

/-- Tensor `B`-weight `B^{(J)}_d(e, e'; M₁, M₂)` on leg subset `J : Finset σ`. -/
def tensorWeightB (op : ι → Matrix α α ℂ) (idIdx : ι) (J : Finset σ) (d : ℕ) (e e' : J → ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : ℂ :=
  ∑ f ∈ weightShell idIdx d,
    ((multiOp op (legsInsert J e f))ᴴ * M₁ * multiOp op (legsInsert J e' f) * M₂).trace

/-- Definitional expansion of `tensorWeightB`. -/
theorem tensorWeightB_def (op : ι → Matrix α α ℂ) (idIdx : ι) (J : Finset σ) (d : ℕ)
    (e e' : J → ι) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    tensorWeightB op idIdx J d e e' M₁ M₂ =
      ∑ f ∈ weightShell idIdx d,
        ((multiOp op (legsInsert J e f))ᴴ * M₁ *
          multiOp op (legsInsert J e' f) * M₂).trace := by rfl

/-- Tensor `A`-enumerator `𝐀^{(J)}(z; M₁, M₂)` on leg subset `J : Finset σ`. -/
def tensorEnumA (op : ι → Matrix α α ℂ) (idIdx : ι) (J : Finset σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : Matrix (J → ι) (J → ι) (Polynomial ℂ) :=
  Matrix.of fun e e' ↦
    ∑ f : {s : σ // s ∉ J} → ι,
      Polynomial.C (((multiOp op (legsInsert J e f))ᴴ * M₁).trace *
        (multiOp op (legsInsert J e' f) * M₂).trace) * Polynomial.X ^ opWeight idIdx f

/-- Definitional expansion of `tensorEnumA`. -/
theorem tensorEnumA_def (op : ι → Matrix α α ℂ) (idIdx : ι) (J : Finset σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    tensorEnumA op idIdx J M₁ M₂ =
      Matrix.of fun e e' ↦
        ∑ f : {s : σ // s ∉ J} → ι,
          Polynomial.C (((multiOp op (legsInsert J e f))ᴴ * M₁).trace *
            (multiOp op (legsInsert J e' f) * M₂).trace) * Polynomial.X ^ opWeight idIdx f := by rfl

@[simp]
theorem tensorEnumA_apply (op : ι → Matrix α α ℂ) (idIdx : ι) (J : Finset σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e e' : J → ι) :
    tensorEnumA op idIdx J M₁ M₂ e e' =
      ∑ f : {s : σ // s ∉ J} → ι,
        Polynomial.C (((multiOp op (legsInsert J e f))ᴴ * M₁).trace *
          (multiOp op (legsInsert J e' f) * M₂).trace) * Polynomial.X ^ opWeight idIdx f := by rfl

/-- Coefficient extraction for `tensorEnumA`. -/
theorem coeff_tensorEnumA_apply (op : ι → Matrix α α ℂ) (idIdx : ι) (J : Finset σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e e' : J → ι) (d : ℕ) :
    (tensorEnumA op idIdx J M₁ M₂ e e').coeff d = tensorWeightA op idIdx J d e e' M₁ M₂ := by
  simp [tensorEnumA_apply, tensorWeightA_def, weightShell_def, Finset.sum_filter,
    mul_assoc, eq_comm]

/-- Tensor `B`-enumerator `𝐁^{(J)}(z; M₁, M₂)` on leg subset `J : Finset σ`. -/
def tensorEnumB (op : ι → Matrix α α ℂ) (idIdx : ι) (J : Finset σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : Matrix (J → ι) (J → ι) (Polynomial ℂ) :=
  Matrix.of fun e e' ↦
    ∑ f : {s : σ // s ∉ J} → ι,
      Polynomial.C (((multiOp op (legsInsert J e f))ᴴ * M₁ *
        multiOp op (legsInsert J e' f) * M₂).trace) * Polynomial.X ^ opWeight idIdx f

/-- Definitional expansion of `tensorEnumB`. -/
theorem tensorEnumB_def (op : ι → Matrix α α ℂ) (idIdx : ι) (J : Finset σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    tensorEnumB op idIdx J M₁ M₂ =
      Matrix.of fun e e' ↦
        ∑ f : {s : σ // s ∉ J} → ι,
          Polynomial.C (((multiOp op (legsInsert J e f))ᴴ * M₁ *
            multiOp op (legsInsert J e' f) * M₂).trace) * Polynomial.X ^ opWeight idIdx f := by rfl

@[simp]
theorem tensorEnumB_apply (op : ι → Matrix α α ℂ) (idIdx : ι) (J : Finset σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e e' : J → ι) :
    tensorEnumB op idIdx J M₁ M₂ e e' =
      ∑ f : {s : σ // s ∉ J} → ι,
        Polynomial.C (((multiOp op (legsInsert J e f))ᴴ * M₁ *
          multiOp op (legsInsert J e' f) * M₂).trace) * Polynomial.X ^ opWeight idIdx f := by rfl

/-- Coefficient extraction for `tensorEnumB`. -/
theorem coeff_tensorEnumB_apply (op : ι → Matrix α α ℂ) (idIdx : ι) (J : Finset σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e e' : J → ι) (d : ℕ) :
    (tensorEnumB op idIdx J M₁ M₂ e e').coeff d = tensorWeightB op idIdx J d e e' M₁ M₂ := by
  simp [tensorEnumB_apply, tensorWeightB_def, weightShell_def, Finset.sum_filter, eq_comm]

/-- Homogeneous tensor `A`-enumerator `𝐀^{(J)}(w, z; M₁, M₂)` of degree `|σ| - |J|`. -/
def homTensorEnumA (op : ι → Matrix α α ℂ) (idIdx : ι) (J : Finset σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : Matrix (J → ι) (J → ι) (MvPolynomial (Fin 2) ℂ) :=
  Matrix.of fun e e' ↦
    ∑ f : {s : σ // s ∉ J} → ι,
      MvPolynomial.C (((multiOp op (legsInsert J e f))ᴴ * M₁).trace *
        (multiOp op (legsInsert J e' f) * M₂).trace) *
        MvPolynomial.X 0 ^ (Fintype.card {s : σ // s ∉ J} - opWeight idIdx f) *
        MvPolynomial.X 1 ^ opWeight idIdx f

/-- Definitional expansion of `homTensorEnumA`. -/
theorem homTensorEnumA_def (op : ι → Matrix α α ℂ) (idIdx : ι) (J : Finset σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    homTensorEnumA op idIdx J M₁ M₂ =
      Matrix.of fun e e' ↦
        ∑ f : {s : σ // s ∉ J} → ι,
          MvPolynomial.C (((multiOp op (legsInsert J e f))ᴴ * M₁).trace *
            (multiOp op (legsInsert J e' f) * M₂).trace) *
            MvPolynomial.X 0 ^ (Fintype.card {s : σ // s ∉ J} - opWeight idIdx f) *
            MvPolynomial.X 1 ^ opWeight idIdx f := by rfl

@[simp]
theorem homTensorEnumA_apply (op : ι → Matrix α α ℂ) (idIdx : ι) (J : Finset σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e e' : J → ι) :
    homTensorEnumA op idIdx J M₁ M₂ e e' =
      ∑ f : {s : σ // s ∉ J} → ι,
        MvPolynomial.C (((multiOp op (legsInsert J e f))ᴴ * M₁).trace *
          (multiOp op (legsInsert J e' f) * M₂).trace) *
          MvPolynomial.X 0 ^ (Fintype.card {s : σ // s ∉ J} - opWeight idIdx f) *
          MvPolynomial.X 1 ^ opWeight idIdx f := by rfl

/-- Homogeneous tensor `B`-enumerator `𝐁^{(J)}(w, z; M₁, M₂)` of degree `|σ| - |J|`. -/
def homTensorEnumB (op : ι → Matrix α α ℂ) (idIdx : ι) (J : Finset σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : Matrix (J → ι) (J → ι) (MvPolynomial (Fin 2) ℂ) :=
  Matrix.of fun e e' ↦
    ∑ f : {s : σ // s ∉ J} → ι,
      MvPolynomial.C (((multiOp op (legsInsert J e f))ᴴ * M₁ *
        multiOp op (legsInsert J e' f) * M₂).trace) *
        MvPolynomial.X 0 ^ (Fintype.card {s : σ // s ∉ J} - opWeight idIdx f) *
        MvPolynomial.X 1 ^ opWeight idIdx f

/-- Definitional expansion of `homTensorEnumB`. -/
theorem homTensorEnumB_def (op : ι → Matrix α α ℂ) (idIdx : ι) (J : Finset σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    homTensorEnumB op idIdx J M₁ M₂ =
      Matrix.of fun e e' ↦
        ∑ f : {s : σ // s ∉ J} → ι,
          MvPolynomial.C (((multiOp op (legsInsert J e f))ᴴ * M₁ *
            multiOp op (legsInsert J e' f) * M₂).trace) *
            MvPolynomial.X 0 ^ (Fintype.card {s : σ // s ∉ J} - opWeight idIdx f) *
            MvPolynomial.X 1 ^ opWeight idIdx f := by rfl

@[simp]
theorem homTensorEnumB_apply (op : ι → Matrix α α ℂ) (idIdx : ι) (J : Finset σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e e' : J → ι) :
    homTensorEnumB op idIdx J M₁ M₂ e e' =
      ∑ f : {s : σ // s ∉ J} → ι,
        MvPolynomial.C (((multiOp op (legsInsert J e f))ᴴ * M₁ *
          multiOp op (legsInsert J e' f) * M₂).trace) *
          MvPolynomial.X 0 ^ (Fintype.card {s : σ // s ∉ J} - opWeight idIdx f) *
          MvPolynomial.X 1 ^ opWeight idIdx f := by rfl

end VectorAndTensorEnumerators

/-! ### 4. Adjoint unitary representation `Λ` and generalized discrete Wigner transform `Ψ` -/

section Transforms

/-- Expansion coefficient `c_{g, e}(U) = (1 / |α|) Tr(Gᴴ Uᴴ E U)` satisfying
`Uᴴ E U = ∑_g c_{g, e}(U) • G`. -/
def conjCoeff {α ι : Type*} [Fintype α] (op : ι → Matrix α α ℂ)
    (U : Matrix α α ℂ) (g e : ι) : ℂ :=
  (Fintype.card α : ℂ)⁻¹ * ((op g)ᴴ * (Uᴴ * op e * U)).trace

/-- Definitional expansion of `conjCoeff`. -/
theorem conjCoeff_def {α ι : Type*} [Fintype α] (op : ι → Matrix α α ℂ)
    (U : Matrix α α ℂ) (g e : ι) :
    conjCoeff op U g e = (Fintype.card α : ℂ)⁻¹ * ((op g)ᴴ * (Uᴴ * op e * U)).trace := by rfl

variable {α ι R : Type*} [Fintype α] [Fintype ι] [CommSemiring R] [Algebra ℂ R]

/-- Single-leg adjoint representation `Λ(U) : Matrix ι ι R →ₗ[R] Matrix ι ι R`, mapping
`e_{E, E'} ↦ ∑_{G, G'} star(c_{E, G}) * c_{E', G'} • e_{G, G'}` (so entry `(g, g')` of `Λ(U)(T)`
is `∑_{e, e'} star(c_{e, g}) * c_{e', g'} • T e e'`). -/
def unitaryRep (op : ι → Matrix α α ℂ) (U : Matrix α α ℂ) :
    Matrix ι ι R →ₗ[R] Matrix ι ι R where
  toFun T := Matrix.of fun g g' ↦
    ∑ e : ι, ∑ e' : ι, (star (conjCoeff op U e g) * conjCoeff op U e' g') • T e e'
  map_add' T₁ T₂ := by
    ext g g'
    simp only [Matrix.of_apply, Matrix.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r T := by
    ext g g'
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun e' _ ↦ ?_
    exact smul_comm _ r (T e e')

@[simp]
theorem unitaryRep_apply (op : ι → Matrix α α ℂ) (U : Matrix α α ℂ)
    (T : Matrix ι ι R) (g g' : ι) :
    unitaryRep op U T g g' =
      ∑ e : ι, ∑ e' : ι, (star (conjCoeff op U e g) * conjCoeff op U e' g') • T e e' := by rfl

/-- Multi-leg adjoint representation
`Λ(U_J) : Matrix (κ → ι) (κ → ι) R →ₗ[R] Matrix (κ → ι) (κ → ι) R`. -/
def tensorUnitaryRep {κ : Type*} [Fintype κ] [DecidableEq κ]
    (op : ι → Matrix α α ℂ) (Umat : Matrix (κ → α) (κ → α) ℂ) :
    Matrix (κ → ι) (κ → ι) R →ₗ[R] Matrix (κ → ι) (κ → ι) R :=
  unitaryRep (multiOp op) Umat

/-- Definitional expansion of `tensorUnitaryRep` as `unitaryRep (multiOp op) Umat`. -/
theorem tensorUnitaryRep_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (op : ι → Matrix α α ℂ) (Umat : Matrix (κ → α) (κ → α) ℂ) :
    tensorUnitaryRep (R := R) op Umat = unitaryRep (multiOp op) Umat := by rfl

@[simp]
theorem tensorUnitaryRep_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (op : ι → Matrix α α ℂ) (Umat : Matrix (κ → α) (κ → α) ℂ)
    (T : Matrix (κ → ι) (κ → ι) R) (g g' : κ → ι) :
    tensorUnitaryRep op Umat T g g' =
      ∑ e : κ → ι, ∑ e' : κ → ι,
        (star (conjCoeff (multiOp op) Umat e g) * conjCoeff (multiOp op) Umat e' g') •
          T e e' := by rfl

/-- Single-leg generalized discrete Wigner transform `Ψ : Matrix ι ι R →ₗ[R] Matrix ι ι R`,
mapping `e_{E, E'} ↦ (1 / |α|^2) ∑_{F, F'} Tr(Fᴴ E F' (E')ᴴ) e_{F, F'}`. -/
def wignerTransform (op : ι → Matrix α α ℂ) :
    Matrix ι ι R →ₗ[R] Matrix ι ι R where
  toFun T := Matrix.of fun f f' ↦
    ∑ e : ι, ∑ e' : ι,
      (((Fintype.card α : ℂ) ^ 2)⁻¹ *
        ((op f)ᴴ * op e * op f' * (op e')ᴴ).trace) • T e e'
  map_add' T₁ T₂ := by
    ext f f'
    simp only [Matrix.of_apply, Matrix.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r T := by
    ext f f'
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun e' _ ↦ ?_
    exact smul_comm _ r (T e e')

@[simp]
theorem wignerTransform_apply (op : ι → Matrix α α ℂ) (T : Matrix ι ι R) (f f' : ι) :
    wignerTransform op T f f' =
      ∑ e : ι, ∑ e' : ι,
        (((Fintype.card α : ℂ) ^ 2)⁻¹ *
          ((op f)ᴴ * op e * op f' * (op e')ᴴ).trace) • T e e' := by rfl

/-- Multi-leg generalized discrete Wigner transform `Ψ^{(κ)}` on `Matrix (κ → ι) (κ → ι) R`. -/
def tensorWignerTransform {κ : Type*} [Fintype κ] [DecidableEq κ]
    (op : ι → Matrix α α ℂ) :
    Matrix (κ → ι) (κ → ι) R →ₗ[R] Matrix (κ → ι) (κ → ι) R :=
  wignerTransform (multiOp op)

/-- Definitional expansion of `tensorWignerTransform` as `wignerTransform (multiOp op)`. -/
theorem tensorWignerTransform_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (op : ι → Matrix α α ℂ) :
    tensorWignerTransform (R := R) (κ := κ) op = wignerTransform (multiOp op) := by rfl

@[simp]
theorem tensorWignerTransform_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (op : ι → Matrix α α ℂ) (T : Matrix (κ → ι) (κ → ι) R) (f f' : κ → ι) :
    tensorWignerTransform op T f f' =
      ∑ e : κ → ι, ∑ e' : κ → ι,
        (((Fintype.card (κ → α) : ℂ) ^ 2)⁻¹ *
          ((multiOp op f)ᴴ * multiOp op e * multiOp op f' * (multiOp op e')ᴴ).trace) •
            T e e' := by rfl

end Transforms

section ReducedWigner

variable {ι R : Type*} [Fintype ι] [CommSemiring R] [Algebra ℂ R]

/-- Diagonal discrete Wigner transform `Ψ(e_E) = (1 / |α|) ∑_F ω(E, F) e_F` on `ι → R`
(Section 4, Corollary 4.9, line 478). -/
def reducedWignerTransform (α : Type*) [Fintype α] (commPhase : ι → ι → ℂ) :
    (ι → R) →ₗ[R] (ι → R) where
  toFun v f := ∑ e : ι, ((Fintype.card α : ℂ)⁻¹ * commPhase e f) • v e
  map_add' v₁ v₂ := by
    ext f; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    ext f
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ smul_comm _ r (v e)

@[simp]
theorem reducedWignerTransform_apply (α : Type*) [Fintype α] (commPhase : ι → ι → ℂ)
    (v : ι → R) (f : ι) :
    reducedWignerTransform α commPhase v f =
      ∑ e : ι, ((Fintype.card α : ℂ)⁻¹ * commPhase e f) • v e := by rfl

end ReducedWigner

end Papers.arxiv_2211_02756
