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

public import Papers.arxiv_2211_02756.Defs

import Mathlib.Tactic.Ring

/-!
# Scalar Quantum Weight Enumerators: Specializations, Reality, and Tensor Products

Formalizes the specialization maps and concrete Pauli weights in Section 2 (lines 133–148),
and the reality and tensor-product multiplicativity (`\label{lemma:scalar-homomorphism}`) in
Section 3 (lines 152–155, 210–226) of ChunJun Cao and Brad Lackey, *Quantum weight enumerators
and tensor networks* (`arXiv:2211.02756`, `enumerators_journal.tex`)
under standard Lean axioms:

* **Specializations and concrete qubit Pauli weights**:
  `aeval_completeEnumE_eq_homScalarEnumA`, `aeval_completeEnumF_eq_homScalarEnumB`,
  `aeval_homDoubleEnumC_eq_doubleEnumC`, `aeval_homDoubleEnumD_eq_doubleEnumD`, and single-qubit
  `pauliWeightX`/`pauliWeightZ` evaluations.
* **Reality of scalar enumerators**: `star_scalarWeightA`, `im_scalarWeightA_eq_zero`,
  `star_scalarWeightB`, `im_scalarWeightB_eq_zero`, `exists_real_homScalarEnumA`,
  `exists_real_homScalarEnumB`.
* **Tensor-product multiplicativity**: `sumPiEquiv`, `prodToSumMatrix`,
  `scalarEnumA_prodToSumMatrix`, `scalarEnumB_prodToSumMatrix`, `homScalarEnumA_prodToSumMatrix`,
  `homScalarEnumB_prodToSumMatrix`, `doubleEnumC_prodToSumMatrix`, `doubleEnumD_prodToSumMatrix`,
  `homDoubleEnumC_prodToSumMatrix`, `homDoubleEnumD_prodToSumMatrix`,
  `completeEnumE_prodToSumMatrix`, `completeEnumF_prodToSumMatrix`.

## Source correspondence

* `enumerators_journal.tex`:
  * Section 2, lines 133–148.
  * Section 3 (`\label{section:scalar}`), lines 152–155 and 210–226
    (`\label{lemma:scalar-homomorphism}`).

## Formalization notes

None.
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_02756

open QuantumInformation

/-! ### 1. Enumerator specializations and single-qubit Pauli weights -/

section Specializations

private lemma sum_occCount_erase_idIdx {σ ι : Type*} [Fintype σ]
    [Fintype ι] [DecidableEq ι] (idIdx : ι) (v : σ → ι) :
    ∑ r ∈ Finset.univ.erase idIdx, occCount r v = opWeight idIdx v := by
  classical
  simp only [occCount_def, opWeight_def, opSupport_def]
  rw [← Finset.card_biUnion]
  · congr 1
    ext s
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_filter, true_and]
    exact ⟨fun ⟨r, hr, hvs⟩ ↦ hvs ▸ hr, fun h ↦ ⟨v s, h, rfl⟩⟩
  · intro r₁ _ r₂ _ hne
    change Disjoint (Finset.univ.filter fun s ↦ v s = r₁) (Finset.univ.filter fun s ↦ v s = r₂)
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
    exact hne (hs₁.symm.trans hs₂)

private lemma occCount_idIdx_eq_card_sub_opWeight {σ ι : Type*} [Fintype σ] [DecidableEq ι]
    (idIdx : ι) (v : σ → ι) :
    occCount idIdx v = Fintype.card σ - opWeight idIdx v := by
  have hsum : occCount idIdx v + opWeight idIdx v = Fintype.card σ := by
    rw [occCount_def, opWeight_def, opSupport_def]
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset σ)) (p := fun s ↦ v s ≠ idIdx)
    simpa [not_ne_iff, add_comm] using h
  omega

private lemma aeval_prod_occCount {σ ι : Type*} [Fintype σ]
    [Fintype ι] [DecidableEq ι] (idIdx : ι) (v : σ → ι) :
    MvPolynomial.aeval
        (fun r ↦ if r = idIdx then (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)
          else MvPolynomial.X 1)
        (∏ r : ι, (MvPolynomial.X r : MvPolynomial ι ℂ) ^ occCount r v) =
      MvPolynomial.X (0 : Fin 2) ^ (Fintype.card σ - opWeight idIdx v) *
        MvPolynomial.X 1 ^ opWeight idIdx v := by
  rw [map_prod]
  simp_rw [map_pow, MvPolynomial.aeval_X]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idIdx)]
  simp only [↓reduceIte]
  rw [occCount_idIdx_eq_card_sub_opWeight]
  congr 1
  calc ∏ x ∈ Finset.univ.erase idIdx,
          (if x = idIdx then (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)
            else MvPolynomial.X 1) ^ occCount x v
      = ∏ x ∈ Finset.univ.erase idIdx,
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ occCount x v := by
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hx)]
    _ = MvPolynomial.X 1 ^ ∑ x ∈ Finset.univ.erase idIdx, occCount x v :=
          (Finset.prod_pow_eq_pow_sum (Finset.univ.erase idIdx)
            (fun x ↦ occCount x v) (MvPolynomial.X (1 : Fin 2))).symm.symm
    _ = MvPolynomial.X 1 ^ opWeight idIdx v := by rw [sum_occCount_erase_idIdx]

/-- Evaluating the complete `E`-enumerator at `u_{idIdx} = w` and `u_r = z` (`r ≠ idIdx`)
recovers the homogeneous scalar `A`-enumerator `homScalarEnumA`. -/
theorem aeval_completeEnumE_eq_homScalarEnumA {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [Fintype ι] [DecidableEq ι]
    (op : ι → Matrix α α ℂ) (idIdx : ι) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    MvPolynomial.aeval
        (fun r ↦ if r = idIdx then (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)
          else MvPolynomial.X 1)
        (completeEnumE op M₁ M₂) =
      homScalarEnumA op idIdx M₁ M₂ := by
  rw [completeEnumE_def, homScalarEnumA_def, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, aeval_prod_occCount, mul_assoc]

/-- Evaluating the complete `F`-enumerator at `u_{idIdx} = w` and `u_r = z` (`r ≠ idIdx`)
recovers the homogeneous scalar `B`-enumerator `homScalarEnumB`. -/
theorem aeval_completeEnumF_eq_homScalarEnumB {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [Fintype ι] [DecidableEq ι]
    (op : ι → Matrix α α ℂ) (idIdx : ι) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    MvPolynomial.aeval
        (fun r ↦ if r = idIdx then (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)
          else MvPolynomial.X 1)
        (completeEnumF op M₁ M₂) =
      homScalarEnumB op idIdx M₁ M₂ := by
  rw [completeEnumF_def, homScalarEnumB_def, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, aeval_prod_occCount, mul_assoc]
  ring

/-- Dehomogenizing `homDoubleEnumC` at `(w, x, y, z) = (1, x, 1, z)` recovers `doubleEnumC`. -/
theorem aeval_homDoubleEnumC_eq_doubleEnumC {σ α κ₁ κ₂ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (op : κ₁ × κ₂ → Matrix α α ℂ) (z₁ : κ₁) (z₂ : κ₂)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    MvPolynomial.aeval ![1, MvPolynomial.X (0 : Fin 2), 1, MvPolynomial.X 1]
        (homDoubleEnumC op z₁ z₂ M₁ M₂) =
      doubleEnumC op z₁ z₂ M₁ M₂ := by
  simp [homDoubleEnumC_def, doubleEnumC_def, MvPolynomial.algebraMap_eq]

/-- Dehomogenizing `homDoubleEnumD` at `(w, x, y, z) = (1, x, 1, z)` recovers `doubleEnumD`. -/
theorem aeval_homDoubleEnumD_eq_doubleEnumD {σ α κ₁ κ₂ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (op : κ₁ × κ₂ → Matrix α α ℂ) (z₁ : κ₁) (z₂ : κ₂)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    MvPolynomial.aeval ![1, MvPolynomial.X (0 : Fin 2), 1, MvPolynomial.X 1]
        (homDoubleEnumD op z₁ z₂ M₁ M₂) =
      doubleEnumD op z₁ z₂ M₁ M₂ := by
  simp [homDoubleEnumD_def, doubleEnumD_def, MvPolynomial.algebraMap_eq]

/-- Single-site `X`-weight of a constant product-indexed string on `Fin 1`. -/
@[simp]
theorem pauliWeightX_fin_one {κ₁ κ₂ : Type*} [DecidableEq κ₁] (z₁ : κ₁) (p : κ₁ × κ₂) :
    pauliWeightX z₁ (fun _ : Fin 1 ↦ p) = if p.1 = z₁ then 0 else 1 := by
  rw [pauliWeightX_def]
  by_cases hp : p.1 = z₁ <;> simp [hp]

/-- Single-site `Z`-weight of a constant product-indexed string on `Fin 1`. -/
@[simp]
theorem pauliWeightZ_fin_one {κ₁ κ₂ : Type*} [DecidableEq κ₂] (z₂ : κ₂) (p : κ₁ × κ₂) :
    pauliWeightZ z₂ (fun _ : Fin 1 ↦ p) = if p.2 = z₂ then 0 else 1 := by
  rw [pauliWeightZ_def]
  by_cases hp : p.2 = z₂ <;> simp [hp]

/-- Single-qubit `X`-weight of the identity index `(0, 0)` vanishes. -/
theorem pauliWeightX_zero_zero_fin_one :
    pauliWeightX (0 : Fin 2) (fun _ : Fin 1 ↦ ((0 : Fin 2), (0 : Fin 2))) = 0 := by simp

/-- Single-qubit `Z`-weight of the identity index `(0, 0)` vanishes. -/
theorem pauliWeightZ_zero_zero_fin_one :
    pauliWeightZ (0 : Fin 2) (fun _ : Fin 1 ↦ ((0 : Fin 2), (0 : Fin 2))) = 0 := by simp

/-- Single-qubit `X`-weight of the Pauli-`X` index `(1, 0)` equals `1`. -/
theorem pauliWeightX_one_zero_fin_one :
    pauliWeightX (0 : Fin 2) (fun _ : Fin 1 ↦ ((1 : Fin 2), (0 : Fin 2))) = 1 := by simp

/-- Single-qubit `Z`-weight of the Pauli-`X` index `(1, 0)` vanishes. -/
theorem pauliWeightZ_one_zero_fin_one :
    pauliWeightZ (0 : Fin 2) (fun _ : Fin 1 ↦ ((1 : Fin 2), (0 : Fin 2))) = 0 := by simp

/-- Single-qubit `X`-weight of the Pauli-`Y` index `(1, 1)` equals `1`. -/
theorem pauliWeightX_one_one_fin_one :
    pauliWeightX (0 : Fin 2) (fun _ : Fin 1 ↦ ((1 : Fin 2), (1 : Fin 2))) = 1 := by simp

/-- Single-qubit `Z`-weight of the Pauli-`Y` index `(1, 1)` equals `1`. -/
theorem pauliWeightZ_one_one_fin_one :
    pauliWeightZ (0 : Fin 2) (fun _ : Fin 1 ↦ ((1 : Fin 2), (1 : Fin 2))) = 1 := by simp

/-- Single-qubit `X`-weight of the Pauli-`Z` index `(0, 1)` vanishes. -/
theorem pauliWeightX_zero_one_fin_one :
    pauliWeightX (0 : Fin 2) (fun _ : Fin 1 ↦ ((0 : Fin 2), (1 : Fin 2))) = 0 := by simp

/-- Single-qubit `Z`-weight of the Pauli-`Z` index `(0, 1)` equals `1`. -/
theorem pauliWeightZ_zero_one_fin_one :
    pauliWeightZ (0 : Fin 2) (fun _ : Fin 1 ↦ ((0 : Fin 2), (1 : Fin 2))) = 1 := by simp

end Specializations

/-! ### 2. Reality of scalar enumerators for Hermitian operators -/

section Reality

private lemma star_prod_conjScalar_mul_self {σ α ι : Type*} [Fintype σ] [Fintype α]
    [DecidableEq α] [Fintype ι] {op : ι → Matrix α α ℂ} {idIdx : ι}
    {commPhase : ι → ι → ℂ} {rootOrder : ℕ}
    (hE : IsErrorBasis op idIdx commPhase rootOrder) (v : σ → ι) :
    star (∏ s, hE.conjScalar (v s)) * (∏ s, hE.conjScalar (v s)) = 1 := by
  rw [star_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun s _ ↦ ?_
  rw [hE.star_conjScalar, inv_mul_cancel₀ (hE.conjScalar_ne_zero (v s))]

/-- In any nice error basis, the scalar `A`-weight of a pair of Hermitian matrices is real
(`star`-invariant). -/
theorem star_scalarWeightA {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} {commPhase : ι → ι → ℂ} {rootOrder : ℕ}
    (hE : IsErrorBasis op idIdx commPhase rootOrder) (d : ℕ)
    {M₁ M₂ : Matrix (σ → α) (σ → α) ℂ} (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) :
    star (scalarWeightA op idIdx d M₁ M₂) = scalarWeightA op idIdx d M₁ M₂ := by
  rw [scalarWeightA_def, star_sum]
  refine Finset.sum_bij (fun v _ s ↦ hE.conjIdx (v s))
    (fun v hv ↦ by simpa [mem_weightShell, opWeight_conjIdx hE] using hv)
    (fun v₁ _ v₂ _ h ↦ funext fun s ↦ hE.conjIdx_injective (congr_fun h s))
    (fun v hv ↦ ⟨fun s ↦ hE.conjIdx (v s),
      by simpa [mem_weightShell, opWeight_conjIdx hE] using hv,
      funext fun s ↦ hE.conjIdx_conjIdx (v s)⟩)
    fun v _ ↦ ?_
  let c : ℂ := ∏ s, hE.conjScalar (v s)
  let v' : σ → ι := fun s ↦ hE.conjIdx (v s)
  have hconj : (multiOp op v)ᴴ = c • multiOp op v' := hE.multiOp_conjTranspose_eq_smul v
  have hop : multiOp op v = star c • (multiOp op v')ᴴ := by
    calc multiOp op v = ((multiOp op v)ᴴ)ᴴ := (Matrix.conjTranspose_conjTranspose _).symm
      _ = (c • multiOp op v')ᴴ := by rw [hconj]
      _ = star c • (multiOp op v')ᴴ := Matrix.conjTranspose_smul _ _
  have htr1 : star (((multiOp op v)ᴴ * M₁).trace) = star c * ((multiOp op v')ᴴ * M₁).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hM₁.eq,
      Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm, hop, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul]
  have htr2 : star ((multiOp op v * M₂).trace) = c * (multiOp op v' * M₂).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hM₂.eq, Matrix.trace_mul_comm,
      hconj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [star_mul, htr1, htr2]
  calc (c * (multiOp op v' * M₂).trace) * (star c * ((multiOp op v')ᴴ * M₁).trace)
      = (star c * c) * (((multiOp op v')ᴴ * M₁).trace * (multiOp op v' * M₂).trace) := by ring
    _ = ((multiOp op v')ᴴ * M₁).trace * (multiOp op v' * M₂).trace := by
        rw [star_prod_conjScalar_mul_self hE v, one_mul]

/-- The imaginary part of `scalarWeightA` vanishes for Hermitian matrices in a nice error
basis. -/
theorem im_scalarWeightA_eq_zero {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} {commPhase : ι → ι → ℂ} {rootOrder : ℕ}
    (hE : IsErrorBasis op idIdx commPhase rootOrder) (d : ℕ)
    {M₁ M₂ : Matrix (σ → α) (σ → α) ℂ} (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) :
    (scalarWeightA op idIdx d M₁ M₂).im = 0 :=
  Complex.conj_eq_iff_im.mp (star_scalarWeightA hE d hM₁ hM₂)

/-- For any Hermitian matrices `M₁, M₂`, the scalar `B`-weight is real (`star`-invariant). -/
theorem star_scalarWeightB {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι) (d : ℕ)
    {M₁ M₂ : Matrix (σ → α) (σ → α) ℂ} (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) :
    star (scalarWeightB op idIdx d M₁ M₂) = scalarWeightB op idIdx d M₁ M₂ := by
  rw [scalarWeightB_def, star_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hM₁.eq, hM₂.eq]
  calc (M₂ * ((multiOp op v)ᴴ * (M₁ * multiOp op v))).trace
      = (((multiOp op v)ᴴ * (M₁ * multiOp op v)) * M₂).trace := Matrix.trace_mul_comm _ _
    _ = ((multiOp op v)ᴴ * M₁ * multiOp op v * M₂).trace := by simp only [Matrix.mul_assoc]

/-- The imaginary part of `scalarWeightB` vanishes for Hermitian matrices. -/
theorem im_scalarWeightB_eq_zero {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι) (d : ℕ)
    {M₁ M₂ : Matrix (σ → α) (σ → α) ℂ} (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) :
    (scalarWeightB op idIdx d M₁ M₂).im = 0 :=
  Complex.conj_eq_iff_im.mp (star_scalarWeightB op idIdx d hM₁ hM₂)

/-- Shell-sum representation of `homScalarEnumA`:
`A(w, z) = ∑_{d=0}^{|σ|} A_d w^{|σ|-d} z^d`. -/
theorem homScalarEnumA_eq_sum_weightShell {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    homScalarEnumA op idIdx M₁ M₂ =
      ∑ d ∈ Finset.Icc 0 (Fintype.card σ),
        MvPolynomial.C (scalarWeightA op idIdx d M₁ M₂) *
          MvPolynomial.X 0 ^ (Fintype.card σ - d) * MvPolynomial.X 1 ^ d := by
  rw [homScalarEnumA_def]
  have hpart : (Finset.univ : Finset (σ → ι)) =
      (Finset.Icc 0 (Fintype.card σ)).biUnion (weightShell idIdx) :=
    (biUnion_weightShell idIdx).symm
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [scalarWeightA_def, map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [(mem_weightShell.mp hv)]
  · intro d₁ hd₁ d₂ hd₂ hne
    exact pairwiseDisjoint_weightShell idIdx (Finset.Icc 0 (Fintype.card σ) : Set ℕ)
      hd₁ hd₂ hne

/-- Shell-sum representation of `homScalarEnumB`:
`B(w, z) = ∑_{d=0}^{|σ|} B_d w^{|σ|-d} z^d`. -/
theorem homScalarEnumB_eq_sum_weightShell {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    homScalarEnumB op idIdx M₁ M₂ =
      ∑ d ∈ Finset.Icc 0 (Fintype.card σ),
        MvPolynomial.C (scalarWeightB op idIdx d M₁ M₂) *
          MvPolynomial.X 0 ^ (Fintype.card σ - d) * MvPolynomial.X 1 ^ d := by
  rw [homScalarEnumB_def]
  have hpart : (Finset.univ : Finset (σ → ι)) =
      (Finset.Icc 0 (Fintype.card σ)).biUnion (weightShell idIdx) :=
    (biUnion_weightShell idIdx).symm
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [scalarWeightB_def, map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [(mem_weightShell.mp hv)]
  · intro d₁ hd₁ d₂ hd₂ hne
    exact pairwiseDisjoint_weightShell idIdx (Finset.Icc 0 (Fintype.card σ) : Set ℕ)
      hd₁ hd₂ hne

/-- For Hermitian matrices in a nice error basis, `homScalarEnumA` has real coefficients
(`A ∈ ℝ[w, z]`). -/
theorem exists_real_homScalarEnumA {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} {commPhase : ι → ι → ℂ} {rootOrder : ℕ}
    (hE : IsErrorBasis op idIdx commPhase rootOrder)
    {M₁ M₂ : Matrix (σ → α) (σ → α) ℂ} (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) :
    ∃ p : MvPolynomial (Fin 2) ℝ, MvPolynomial.map Complex.ofRealHom p =
      homScalarEnumA op idIdx M₁ M₂ := by
  refine ⟨∑ d ∈ Finset.Icc 0 (Fintype.card σ),
      MvPolynomial.C (scalarWeightA op idIdx d M₁ M₂).re *
        MvPolynomial.X 0 ^ (Fintype.card σ - d) * MvPolynomial.X 1 ^ d, ?_⟩
  rw [homScalarEnumA_eq_sum_weightShell, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X, Complex.ofRealHom_eq_coe]
  have him := im_scalarWeightA_eq_zero hE d hM₁ hM₂
  have hre : ((scalarWeightA op idIdx d M₁ M₂).re : ℂ) = scalarWeightA op idIdx d M₁ M₂ := by
    apply Complex.ext <;> simp [him]
  rw [hre]

/-- For Hermitian matrices, `homScalarEnumB` has real coefficients (`B ∈ ℝ[w, z]`). -/
theorem exists_real_homScalarEnumB {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι)
    {M₁ M₂ : Matrix (σ → α) (σ → α) ℂ} (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) :
    ∃ p : MvPolynomial (Fin 2) ℝ, MvPolynomial.map Complex.ofRealHom p =
      homScalarEnumB op idIdx M₁ M₂ := by
  refine ⟨∑ d ∈ Finset.Icc 0 (Fintype.card σ),
      MvPolynomial.C (scalarWeightB op idIdx d M₁ M₂).re *
        MvPolynomial.X 0 ^ (Fintype.card σ - d) * MvPolynomial.X 1 ^ d, ?_⟩
  rw [homScalarEnumB_eq_sum_weightShell, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X, Complex.ofRealHom_eq_coe]
  have him := im_scalarWeightB_eq_zero op idIdx d hM₁ hM₂
  have hre : ((scalarWeightB op idIdx d M₁ M₂).re : ℂ) = scalarWeightB op idIdx d M₁ M₂ := by
    apply Complex.ext <;> simp [him]
  rw [hre]

end Reality

/-! ### 3. Tensor-product multiplicativity (Lemma 3.2) -/

section TensorHomomorphism

/-- Canonical bijection `(σ₁ ⊕ σ₂ → α) ≃ (σ₁ → α) × (σ₂ → α)` identifying functions on a disjoint
sum of sites with pairs of site functions. -/
def sumPiEquiv (σ₁ σ₂ α : Type*) : (σ₁ ⊕ σ₂ → α) ≃ (σ₁ → α) × (σ₂ → α) :=
  Equiv.sumArrowEquivProdArrow σ₁ σ₂ α

/-- Definitional expansion of `sumPiEquiv`. -/
theorem sumPiEquiv_def (σ₁ σ₂ α : Type*) :
    sumPiEquiv σ₁ σ₂ α = Equiv.sumArrowEquivProdArrow σ₁ σ₂ α := by rfl

@[simp, grind =]
theorem sumPiEquiv_apply {σ₁ σ₂ α : Type*} (f : σ₁ ⊕ σ₂ → α) :
    sumPiEquiv σ₁ σ₂ α f = (f ∘ Sum.inl, f ∘ Sum.inr) := by rfl

@[simp, grind =]
theorem sumPiEquiv_symm_apply {σ₁ σ₂ α : Type*} (p : (σ₁ → α) × (σ₂ → α)) :
    (sumPiEquiv σ₁ σ₂ α).symm p = Sum.elim p.1 p.2 := by
  ext s; cases s <;> rfl

/-- Tensor product of matrices on `σ₁ → α` and `σ₂ → α` reindexed onto `σ₁ ⊕ σ₂ → α`. -/
def prodToSumMatrix {σ₁ σ₂ α : Type*} (M : Matrix (σ₁ → α) (σ₁ → α) ℂ)
    (N : Matrix (σ₂ → α) (σ₂ → α) ℂ) : Matrix (σ₁ ⊕ σ₂ → α) (σ₁ ⊕ σ₂ → α) ℂ :=
  (M ⊗ₖ N).submatrix (sumPiEquiv σ₁ σ₂ α) (sumPiEquiv σ₁ σ₂ α)

/-- Definitional expansion of `prodToSumMatrix`. -/
theorem prodToSumMatrix_def {σ₁ σ₂ α : Type*} (M : Matrix (σ₁ → α) (σ₁ → α) ℂ)
    (N : Matrix (σ₂ → α) (σ₂ → α) ℂ) :
    prodToSumMatrix M N = (M ⊗ₖ N).submatrix (sumPiEquiv σ₁ σ₂ α) (sumPiEquiv σ₁ σ₂ α) := by rfl

@[simp, grind =]
theorem prodToSumMatrix_apply {σ₁ σ₂ α : Type*} (M : Matrix (σ₁ → α) (σ₁ → α) ℂ)
    (N : Matrix (σ₂ → α) (σ₂ → α) ℂ) (x y : σ₁ ⊕ σ₂ → α) :
    prodToSumMatrix M N x y = M (x ∘ Sum.inl) (y ∘ Sum.inl) * N (x ∘ Sum.inr) (y ∘ Sum.inr) := by
  simp [prodToSumMatrix_def]

/-- Conjugation by `sumPiEquiv` splits `multiOp op (Sum.elim v₁ v₂)` into `prodToSumMatrix`. -/
@[simp]
theorem multiOp_sumElim {σ₁ σ₂ α ι : Type*} [Fintype σ₁] [Fintype σ₂]
    (op : ι → Matrix α α ℂ) (v₁ : σ₁ → ι) (v₂ : σ₂ → ι) :
    multiOp op (Sum.elim v₁ v₂) = prodToSumMatrix (multiOp op v₁) (multiOp op v₂) := by
  ext x y
  simp only [multiOp_apply, prodToSumMatrix_apply, Function.comp_apply]
  rw [Fintype.prod_sum_type]
  rfl

/-- `prodToSumMatrix` respects matrix multiplication. -/
theorem prodToSumMatrix_mul {σ₁ σ₂ α : Type*} [Fintype σ₁] [Fintype σ₂] [Fintype α]
    [DecidableEq σ₁] [DecidableEq σ₂]
    (M₁ M₂ : Matrix (σ₁ → α) (σ₁ → α) ℂ) (N₁ N₂ : Matrix (σ₂ → α) (σ₂ → α) ℂ) :
    prodToSumMatrix M₁ N₁ * prodToSumMatrix M₂ N₂ = prodToSumMatrix (M₁ * M₂) (N₁ * N₂) := by
  classical
  rw [prodToSumMatrix_def, prodToSumMatrix_def, prodToSumMatrix_def,
    Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

/-- `prodToSumMatrix` respects conjugate transpose. -/
@[simp]
theorem prodToSumMatrix_conjTranspose {σ₁ σ₂ α : Type*}
    (M : Matrix (σ₁ → α) (σ₁ → α) ℂ) (N : Matrix (σ₂ → α) (σ₂ → α) ℂ) :
    (prodToSumMatrix M N)ᴴ = prodToSumMatrix Mᴴ Nᴴ := by
  rw [prodToSumMatrix_def, prodToSumMatrix_def, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_kronecker]

/-- Trace of `prodToSumMatrix M N` equals `M.trace * N.trace`. -/
@[simp]
theorem trace_prodToSumMatrix {σ₁ σ₂ α : Type*} [Fintype σ₁] [DecidableEq σ₁]
    [Fintype σ₂] [DecidableEq σ₂] [Fintype α]
    (M : Matrix (σ₁ → α) (σ₁ → α) ℂ) (N : Matrix (σ₂ → α) (σ₂ → α) ℂ) :
    (prodToSumMatrix M N).trace = M.trace * N.trace := by
  rw [← Matrix.trace_kronecker M N]
  simp only [Matrix.trace, Matrix.diag_apply, prodToSumMatrix_def, Matrix.submatrix_apply]
  exact Fintype.sum_equiv (sumPiEquiv σ₁ σ₂ α) _ _ fun _ ↦ rfl

private lemma pauliWeightX_sumElim {σ₁ σ₂ κ₁ κ₂ : Type*} [Fintype σ₁] [Fintype σ₂]
    [DecidableEq κ₁] (z₁ : κ₁) (v₁ : σ₁ → κ₁ × κ₂) (v₂ : σ₂ → κ₁ × κ₂) :
    pauliWeightX z₁ (Sum.elim v₁ v₂) = pauliWeightX z₁ v₁ + pauliWeightX z₁ v₂ := by
  simp only [pauliWeightX_def]
  rw [← Finset.card_disjSum (Finset.univ.filter fun s : σ₁ ↦ (v₁ s).1 ≠ z₁)
    (Finset.univ.filter fun s : σ₂ ↦ (v₂ s).1 ≠ z₁)]
  congr 1; ext s; cases s <;> simp

private lemma pauliWeightZ_sumElim {σ₁ σ₂ κ₁ κ₂ : Type*} [Fintype σ₁] [Fintype σ₂]
    [DecidableEq κ₂] (z₂ : κ₂) (v₁ : σ₁ → κ₁ × κ₂) (v₂ : σ₂ → κ₁ × κ₂) :
    pauliWeightZ z₂ (Sum.elim v₁ v₂) = pauliWeightZ z₂ v₁ + pauliWeightZ z₂ v₂ := by
  simp only [pauliWeightZ_def]
  rw [← Finset.card_disjSum (Finset.univ.filter fun s : σ₁ ↦ (v₁ s).2 ≠ z₂)
    (Finset.univ.filter fun s : σ₂ ↦ (v₂ s).2 ≠ z₂)]
  congr 1; ext s; cases s <;> simp

private lemma occCount_sumElim {σ₁ σ₂ ι : Type*} [Fintype σ₁] [Fintype σ₂]
    [DecidableEq ι] (r : ι) (v₁ : σ₁ → ι) (v₂ : σ₂ → ι) :
    occCount r (Sum.elim v₁ v₂) = occCount r v₁ + occCount r v₂ := by
  simp only [occCount_def]
  rw [← Finset.card_disjSum (Finset.univ.filter fun s : σ₁ ↦ v₁ s = r)
    (Finset.univ.filter fun s : σ₂ ↦ v₂ s = r)]
  congr 1; ext s; cases s <;> simp

private lemma sum_sumEquiv_prod {σ₁ σ₂ ι R : Type*} [Fintype σ₁] [DecidableEq σ₁]
    [Fintype σ₂] [DecidableEq σ₂] [Fintype ι] [AddCommMonoid R] (f : (σ₁ ⊕ σ₂ → ι) → R) :
    ∑ v : σ₁ ⊕ σ₂ → ι, f v = ∑ v₁ : σ₁ → ι, ∑ v₂ : σ₂ → ι, f (Sum.elim v₁ v₂) := by
  rw [← Fintype.sum_prod_type fun p : (σ₁ → ι) × (σ₂ → ι) ↦ f (Sum.elim p.1 p.2)]
  exact Fintype.sum_equiv (sumPiEquiv σ₁ σ₂ ι) f
    (fun p ↦ f (Sum.elim p.1 p.2)) fun v ↦ by
      have hv : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by ext s; cases s <;> rfl
      simp [hv]

/-- Tensor-product multiplicativity of the univariate scalar `A`-enumerator (Lemma 3.2). -/
theorem scalarEnumA_prodToSumMatrix {σ₁ σ₂ α ι : Type*} [Fintype σ₁] [DecidableEq σ₁]
    [Fintype σ₂] [DecidableEq σ₂] [Fintype α] [Fintype ι] [DecidableEq ι]
    (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ₁ → α) (σ₁ → α) ℂ) (N₁ N₂ : Matrix (σ₂ → α) (σ₂ → α) ℂ) :
    scalarEnumA op idIdx (prodToSumMatrix M₁ N₁) (prodToSumMatrix M₂ N₂) =
      scalarEnumA op idIdx M₁ M₂ * scalarEnumA op idIdx N₁ N₂ := by
  classical
  rw [scalarEnumA_def, scalarEnumA_def, scalarEnumA_def, sum_sumEquiv_prod, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
  rw [multiOp_sumElim, prodToSumMatrix_conjTranspose, prodToSumMatrix_mul, prodToSumMatrix_mul,
    trace_prodToSumMatrix, trace_prodToSumMatrix, opWeight_sumElim, pow_add,
    show (((multiOp op v₁)ᴴ * M₁).trace * ((multiOp op v₂)ᴴ * N₁).trace) *
        ((multiOp op v₁ * M₂).trace * (multiOp op v₂ * N₂).trace) =
      (((multiOp op v₁)ᴴ * M₁).trace * (multiOp op v₁ * M₂).trace) *
        (((multiOp op v₂)ᴴ * N₁).trace * (multiOp op v₂ * N₂).trace) by ring,
    Polynomial.C_mul]
  ring

/-- Tensor-product multiplicativity of the univariate scalar `B`-enumerator (Lemma 3.2). -/
theorem scalarEnumB_prodToSumMatrix {σ₁ σ₂ α ι : Type*} [Fintype σ₁] [DecidableEq σ₁]
    [Fintype σ₂] [DecidableEq σ₂] [Fintype α] [Fintype ι] [DecidableEq ι]
    (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ₁ → α) (σ₁ → α) ℂ) (N₁ N₂ : Matrix (σ₂ → α) (σ₂ → α) ℂ) :
    scalarEnumB op idIdx (prodToSumMatrix M₁ N₁) (prodToSumMatrix M₂ N₂) =
      scalarEnumB op idIdx M₁ M₂ * scalarEnumB op idIdx N₁ N₂ := by
  classical
  rw [scalarEnumB_def, scalarEnumB_def, scalarEnumB_def, sum_sumEquiv_prod, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
  rw [multiOp_sumElim, prodToSumMatrix_conjTranspose, prodToSumMatrix_mul, prodToSumMatrix_mul,
    prodToSumMatrix_mul, trace_prodToSumMatrix, opWeight_sumElim, Polynomial.C_mul, pow_add]
  ring

/-- Tensor-product multiplicativity of the homogeneous scalar `A`-enumerator. -/
theorem homScalarEnumA_prodToSumMatrix {σ₁ σ₂ α ι : Type*} [Fintype σ₁] [DecidableEq σ₁]
    [Fintype σ₂] [DecidableEq σ₂] [Fintype α] [Fintype ι] [DecidableEq ι]
    (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ₁ → α) (σ₁ → α) ℂ) (N₁ N₂ : Matrix (σ₂ → α) (σ₂ → α) ℂ) :
    homScalarEnumA op idIdx (prodToSumMatrix M₁ N₁) (prodToSumMatrix M₂ N₂) =
      homScalarEnumA op idIdx M₁ M₂ * homScalarEnumA op idIdx N₁ N₂ := by
  classical
  rw [homScalarEnumA_def, homScalarEnumA_def, homScalarEnumA_def, sum_sumEquiv_prod,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
  have h1 := opWeight_le_card idIdx v₁
  have h2 := opWeight_le_card idIdx v₂
  have hsub : Fintype.card (σ₁ ⊕ σ₂) - (opWeight idIdx v₁ + opWeight idIdx v₂) =
      (Fintype.card σ₁ - opWeight idIdx v₁) + (Fintype.card σ₂ - opWeight idIdx v₂) := by
    rw [Fintype.card_sum]; omega
  rw [multiOp_sumElim, prodToSumMatrix_conjTranspose, prodToSumMatrix_mul, prodToSumMatrix_mul,
    trace_prodToSumMatrix, trace_prodToSumMatrix, opWeight_sumElim, hsub, pow_add, pow_add,
    show (((multiOp op v₁)ᴴ * M₁).trace * ((multiOp op v₂)ᴴ * N₁).trace) *
        ((multiOp op v₁ * M₂).trace * (multiOp op v₂ * N₂).trace) =
      (((multiOp op v₁)ᴴ * M₁).trace * (multiOp op v₁ * M₂).trace) *
        (((multiOp op v₂)ᴴ * N₁).trace * (multiOp op v₂ * N₂).trace) by ring,
    map_mul]
  ring

/-- Tensor-product multiplicativity of the homogeneous scalar `B`-enumerator. -/
theorem homScalarEnumB_prodToSumMatrix {σ₁ σ₂ α ι : Type*} [Fintype σ₁] [DecidableEq σ₁]
    [Fintype σ₂] [DecidableEq σ₂] [Fintype α] [Fintype ι] [DecidableEq ι]
    (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ₁ → α) (σ₁ → α) ℂ) (N₁ N₂ : Matrix (σ₂ → α) (σ₂ → α) ℂ) :
    homScalarEnumB op idIdx (prodToSumMatrix M₁ N₁) (prodToSumMatrix M₂ N₂) =
      homScalarEnumB op idIdx M₁ M₂ * homScalarEnumB op idIdx N₁ N₂ := by
  classical
  rw [homScalarEnumB_def, homScalarEnumB_def, homScalarEnumB_def, sum_sumEquiv_prod,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
  have h1 := opWeight_le_card idIdx v₁
  have h2 := opWeight_le_card idIdx v₂
  have hsub : Fintype.card (σ₁ ⊕ σ₂) - (opWeight idIdx v₁ + opWeight idIdx v₂) =
      (Fintype.card σ₁ - opWeight idIdx v₁) + (Fintype.card σ₂ - opWeight idIdx v₂) := by
    rw [Fintype.card_sum]; omega
  rw [multiOp_sumElim, prodToSumMatrix_conjTranspose, prodToSumMatrix_mul, prodToSumMatrix_mul,
    prodToSumMatrix_mul, trace_prodToSumMatrix, opWeight_sumElim, hsub, map_mul, pow_add, pow_add]
  ring

/-- Tensor-product multiplicativity of the double `C`-enumerator (Lemma 3.2). -/
theorem doubleEnumC_prodToSumMatrix {σ₁ σ₂ α κ₁ κ₂ : Type*} [Fintype σ₁] [DecidableEq σ₁]
    [Fintype σ₂] [DecidableEq σ₂] [Fintype α]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (op : κ₁ × κ₂ → Matrix α α ℂ) (z₁ : κ₁) (z₂ : κ₂)
    (M₁ M₂ : Matrix (σ₁ → α) (σ₁ → α) ℂ) (N₁ N₂ : Matrix (σ₂ → α) (σ₂ → α) ℂ) :
    doubleEnumC op z₁ z₂ (prodToSumMatrix M₁ N₁) (prodToSumMatrix M₂ N₂) =
      doubleEnumC op z₁ z₂ M₁ M₂ * doubleEnumC op z₁ z₂ N₁ N₂ := by
  classical
  rw [doubleEnumC_def, doubleEnumC_def, doubleEnumC_def, sum_sumEquiv_prod, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
  rw [multiOp_sumElim, prodToSumMatrix_conjTranspose, prodToSumMatrix_mul, prodToSumMatrix_mul,
    trace_prodToSumMatrix, trace_prodToSumMatrix, pauliWeightX_sumElim, pauliWeightZ_sumElim,
    pow_add, pow_add,
    show (((multiOp op v₁)ᴴ * M₁).trace * ((multiOp op v₂)ᴴ * N₁).trace) *
        ((multiOp op v₁ * M₂).trace * (multiOp op v₂ * N₂).trace) =
      (((multiOp op v₁)ᴴ * M₁).trace * (multiOp op v₁ * M₂).trace) *
        (((multiOp op v₂)ᴴ * N₁).trace * (multiOp op v₂ * N₂).trace) by ring,
    map_mul]
  ring

/-- Tensor-product multiplicativity of the double `D`-enumerator (Lemma 3.2). -/
theorem doubleEnumD_prodToSumMatrix {σ₁ σ₂ α κ₁ κ₂ : Type*} [Fintype σ₁] [DecidableEq σ₁]
    [Fintype σ₂] [DecidableEq σ₂] [Fintype α]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (op : κ₁ × κ₂ → Matrix α α ℂ) (z₁ : κ₁) (z₂ : κ₂)
    (M₁ M₂ : Matrix (σ₁ → α) (σ₁ → α) ℂ) (N₁ N₂ : Matrix (σ₂ → α) (σ₂ → α) ℂ) :
    doubleEnumD op z₁ z₂ (prodToSumMatrix M₁ N₁) (prodToSumMatrix M₂ N₂) =
      doubleEnumD op z₁ z₂ M₁ M₂ * doubleEnumD op z₁ z₂ N₁ N₂ := by
  classical
  rw [doubleEnumD_def, doubleEnumD_def, doubleEnumD_def, sum_sumEquiv_prod, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
  rw [multiOp_sumElim, prodToSumMatrix_conjTranspose, prodToSumMatrix_mul, prodToSumMatrix_mul,
    prodToSumMatrix_mul, trace_prodToSumMatrix, pauliWeightX_sumElim, pauliWeightZ_sumElim,
    map_mul, pow_add, pow_add]
  ring

private lemma pauliWeightX_le_card {σ κ₁ κ₂ : Type*} [Fintype σ] [DecidableEq κ₁]
    (z₁ : κ₁) (v : σ → κ₁ × κ₂) : pauliWeightX z₁ v ≤ Fintype.card σ := by
  rw [pauliWeightX_def]; exact Finset.card_filter_le _ _

private lemma pauliWeightZ_le_card {σ κ₁ κ₂ : Type*} [Fintype σ] [DecidableEq κ₂]
    (z₂ : κ₂) (v : σ → κ₁ × κ₂) : pauliWeightZ z₂ v ≤ Fintype.card σ := by
  rw [pauliWeightZ_def]; exact Finset.card_filter_le _ _

/-- Tensor-product multiplicativity of the homogeneous double `C`-enumerator (Lemma 3.2). -/
theorem homDoubleEnumC_prodToSumMatrix {σ₁ σ₂ α κ₁ κ₂ : Type*} [Fintype σ₁] [DecidableEq σ₁]
    [Fintype σ₂] [DecidableEq σ₂] [Fintype α]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (op : κ₁ × κ₂ → Matrix α α ℂ) (z₁ : κ₁) (z₂ : κ₂)
    (M₁ M₂ : Matrix (σ₁ → α) (σ₁ → α) ℂ) (N₁ N₂ : Matrix (σ₂ → α) (σ₂ → α) ℂ) :
    homDoubleEnumC op z₁ z₂ (prodToSumMatrix M₁ N₁) (prodToSumMatrix M₂ N₂) =
      homDoubleEnumC op z₁ z₂ M₁ M₂ * homDoubleEnumC op z₁ z₂ N₁ N₂ := by
  classical
  rw [homDoubleEnumC_def, homDoubleEnumC_def, homDoubleEnumC_def, sum_sumEquiv_prod,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
  have hx1 := pauliWeightX_le_card z₁ v₁
  have hx2 := pauliWeightX_le_card z₁ v₂
  have hz1 := pauliWeightZ_le_card z₂ v₁
  have hz2 := pauliWeightZ_le_card z₂ v₂
  have hsubX : Fintype.card (σ₁ ⊕ σ₂) - (pauliWeightX z₁ v₁ + pauliWeightX z₁ v₂) =
      (Fintype.card σ₁ - pauliWeightX z₁ v₁) + (Fintype.card σ₂ - pauliWeightX z₁ v₂) := by
    rw [Fintype.card_sum]; omega
  have hsubZ : Fintype.card (σ₁ ⊕ σ₂) - (pauliWeightZ z₂ v₁ + pauliWeightZ z₂ v₂) =
      (Fintype.card σ₁ - pauliWeightZ z₂ v₁) + (Fintype.card σ₂ - pauliWeightZ z₂ v₂) := by
    rw [Fintype.card_sum]; omega
  rw [multiOp_sumElim, prodToSumMatrix_conjTranspose, prodToSumMatrix_mul, prodToSumMatrix_mul,
    trace_prodToSumMatrix, trace_prodToSumMatrix, pauliWeightX_sumElim, pauliWeightZ_sumElim,
    hsubX, hsubZ, pow_add, pow_add, pow_add, pow_add,
    show (((multiOp op v₁)ᴴ * M₁).trace * ((multiOp op v₂)ᴴ * N₁).trace) *
        ((multiOp op v₁ * M₂).trace * (multiOp op v₂ * N₂).trace) =
      (((multiOp op v₁)ᴴ * M₁).trace * (multiOp op v₁ * M₂).trace) *
        (((multiOp op v₂)ᴴ * N₁).trace * (multiOp op v₂ * N₂).trace) by ring,
    map_mul]
  ring

/-- Tensor-product multiplicativity of the homogeneous double `D`-enumerator (Lemma 3.2). -/
theorem homDoubleEnumD_prodToSumMatrix {σ₁ σ₂ α κ₁ κ₂ : Type*} [Fintype σ₁] [DecidableEq σ₁]
    [Fintype σ₂] [DecidableEq σ₂] [Fintype α]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (op : κ₁ × κ₂ → Matrix α α ℂ) (z₁ : κ₁) (z₂ : κ₂)
    (M₁ M₂ : Matrix (σ₁ → α) (σ₁ → α) ℂ) (N₁ N₂ : Matrix (σ₂ → α) (σ₂ → α) ℂ) :
    homDoubleEnumD op z₁ z₂ (prodToSumMatrix M₁ N₁) (prodToSumMatrix M₂ N₂) =
      homDoubleEnumD op z₁ z₂ M₁ M₂ * homDoubleEnumD op z₁ z₂ N₁ N₂ := by
  classical
  rw [homDoubleEnumD_def, homDoubleEnumD_def, homDoubleEnumD_def, sum_sumEquiv_prod,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
  have hx1 := pauliWeightX_le_card z₁ v₁
  have hx2 := pauliWeightX_le_card z₁ v₂
  have hz1 := pauliWeightZ_le_card z₂ v₁
  have hz2 := pauliWeightZ_le_card z₂ v₂
  have hsubX : Fintype.card (σ₁ ⊕ σ₂) - (pauliWeightX z₁ v₁ + pauliWeightX z₁ v₂) =
      (Fintype.card σ₁ - pauliWeightX z₁ v₁) + (Fintype.card σ₂ - pauliWeightX z₁ v₂) := by
    rw [Fintype.card_sum]; omega
  have hsubZ : Fintype.card (σ₁ ⊕ σ₂) - (pauliWeightZ z₂ v₁ + pauliWeightZ z₂ v₂) =
      (Fintype.card σ₁ - pauliWeightZ z₂ v₁) + (Fintype.card σ₂ - pauliWeightZ z₂ v₂) := by
    rw [Fintype.card_sum]; omega
  rw [multiOp_sumElim, prodToSumMatrix_conjTranspose, prodToSumMatrix_mul, prodToSumMatrix_mul,
    prodToSumMatrix_mul, trace_prodToSumMatrix, pauliWeightX_sumElim, pauliWeightZ_sumElim,
    hsubX, hsubZ, map_mul, pow_add, pow_add, pow_add, pow_add]
  ring

/-- Tensor-product multiplicativity of the complete `E`-enumerator (Lemma 3.2). -/
theorem completeEnumE_prodToSumMatrix {σ₁ σ₂ α ι : Type*} [Fintype σ₁] [DecidableEq σ₁]
    [Fintype σ₂] [DecidableEq σ₂] [Fintype α] [Fintype ι] [DecidableEq ι]
    (op : ι → Matrix α α ℂ)
    (M₁ M₂ : Matrix (σ₁ → α) (σ₁ → α) ℂ) (N₁ N₂ : Matrix (σ₂ → α) (σ₂ → α) ℂ) :
    completeEnumE op (prodToSumMatrix M₁ N₁) (prodToSumMatrix M₂ N₂) =
      completeEnumE op M₁ M₂ * completeEnumE op N₁ N₂ := by
  classical
  rw [completeEnumE_def, completeEnumE_def, completeEnumE_def, sum_sumEquiv_prod,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
  have hprod : (∏ r : ι, MvPolynomial.X r ^ occCount r (Sum.elim v₁ v₂) : MvPolynomial ι ℂ) =
      (∏ r : ι, MvPolynomial.X r ^ occCount r v₁) *
        (∏ r : ι, MvPolynomial.X r ^ occCount r v₂) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ by rw [occCount_sumElim, pow_add]
  rw [multiOp_sumElim, prodToSumMatrix_conjTranspose, prodToSumMatrix_mul, prodToSumMatrix_mul,
    trace_prodToSumMatrix, trace_prodToSumMatrix, hprod,
    show (((multiOp op v₁)ᴴ * M₁).trace * ((multiOp op v₂)ᴴ * N₁).trace) *
        ((multiOp op v₁ * M₂).trace * (multiOp op v₂ * N₂).trace) =
      (((multiOp op v₁)ᴴ * M₁).trace * (multiOp op v₁ * M₂).trace) *
        (((multiOp op v₂)ᴴ * N₁).trace * (multiOp op v₂ * N₂).trace) by ring,
    map_mul]
  ring

/-- Tensor-product multiplicativity of the complete `F`-enumerator (Lemma 3.2). -/
theorem completeEnumF_prodToSumMatrix {σ₁ σ₂ α ι : Type*} [Fintype σ₁] [DecidableEq σ₁]
    [Fintype σ₂] [DecidableEq σ₂] [Fintype α] [Fintype ι] [DecidableEq ι]
    (op : ι → Matrix α α ℂ)
    (M₁ M₂ : Matrix (σ₁ → α) (σ₁ → α) ℂ) (N₁ N₂ : Matrix (σ₂ → α) (σ₂ → α) ℂ) :
    completeEnumF op (prodToSumMatrix M₁ N₁) (prodToSumMatrix M₂ N₂) =
      completeEnumF op M₁ M₂ * completeEnumF op N₁ N₂ := by
  classical
  rw [completeEnumF_def, completeEnumF_def, completeEnumF_def, sum_sumEquiv_prod,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
  have hprod : (∏ r : ι, MvPolynomial.X r ^ occCount r (Sum.elim v₁ v₂) : MvPolynomial ι ℂ) =
      (∏ r : ι, MvPolynomial.X r ^ occCount r v₁) *
        (∏ r : ι, MvPolynomial.X r ^ occCount r v₂) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ by rw [occCount_sumElim, pow_add]
  rw [multiOp_sumElim, prodToSumMatrix_conjTranspose, prodToSumMatrix_mul, prodToSumMatrix_mul,
    prodToSumMatrix_mul, trace_prodToSumMatrix, hprod, map_mul]
  ring

end TensorHomomorphism

end Papers.arxiv_2211_02756
