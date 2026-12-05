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
public import Papers.arxiv_2211_02756.WeightFunctions

import Mathlib.Tactic.FieldSimp

/-!
# Quantum MacWilliams Identities for Error Bases, Tensors, and Vectors

Formalizes Corollaries 6.1–6.6 (lines 776–884) of Section 6 (`\label{section:macwilliams}`),
Theorem 5.2 (`\label{theorem:tensor-macwilliams-identity}`, lines 667–671), Theorem 4.3
(`\label{theorem:vector-macwilliams-identity}`, lines 459–463), and Corollary 4.2 (lines 467–479)
of ChunJun Cao and Brad Lackey, *Quantum weight enumerators and tensor networks*
(`arXiv:2211.02756`, `enumerators_journal.tex`) under standard Lean
axioms, building on `Papers.«arxiv-2211.02756».WeightFunctions`:

* **Scalar, complete, and double corollaries** (Corollaries 6.1–6.5):
  `trace_conjTranspose_mul_op_mul_conjTranspose`, `genWigner_scalarWeight_eq_of_isErrorBasis`,
  `completeEnumF_eq_aeval_completeEnumE`, `homScalarEnumB_eq_aeval_homScalarEnumA`,
  `refinedDoubleEnumB_weylPauliMat`, `homDoubleEnumD_weylPauliMat`,
  `homDoubleEnumD_qubitPauliMat`, `completeEnumF_weylPauliMat`.
* **Tensor, vector, and reduced vector identities** (Corollary 6.6, Theorem 5.2, Theorem 4.3,
  Corollary 4.2): `genTensorEnumA`, `genTensorEnumB`, `corollary_tensor_macwilliams`,
  `homTensorEnumB_eq_tensorWignerTransform`, `homVectorEnumB_eq_wignerTransform`,
  `diag_wignerTransform_eq_reducedWignerTransform`,
  `homReducedVectorEnumB_eq_reducedWignerTransform`.

## Main declarations

* `Papers.«arxiv-2211.02756».trace_conjTranspose_mul_op_mul_conjTranspose`,
  `Papers.«arxiv-2211.02756».genWigner_scalarWeight_eq_of_isErrorBasis`,
  `Papers.«arxiv-2211.02756».completeEnumF_eq_aeval_completeEnumE`,
  `Papers.«arxiv-2211.02756».homScalarEnumB_eq_aeval_homScalarEnumA`,
  `Papers.«arxiv-2211.02756».refinedDoubleEnumB_weylPauliMat`,
  `Papers.«arxiv-2211.02756».homDoubleEnumD_weylPauliMat`,
  `Papers.«arxiv-2211.02756».homDoubleEnumD_qubitPauliMat`,
  `Papers.«arxiv-2211.02756».completeEnumF_weylPauliMat`.
* `Papers.«arxiv-2211.02756».genTensorEnumA`, `Papers.«arxiv-2211.02756».genTensorEnumB`,
  `Papers.«arxiv-2211.02756».corollary_tensor_macwilliams`,
  `Papers.«arxiv-2211.02756».homTensorEnumB_eq_tensorWignerTransform`,
  `Papers.«arxiv-2211.02756».homVectorEnumB_eq_wignerTransform`,
  `Papers.«arxiv-2211.02756».diag_wignerTransform_eq_reducedWignerTransform`,
  `Papers.«arxiv-2211.02756».homReducedVectorEnumB_eq_reducedWignerTransform`.

## Source correspondence

* `enumerators_journal.tex`:
  Section 4 (Theorem 4.3, lines 459–463; Corollary 4.2, lines 467–479),
  Section 5 (Theorem 5.2, lines 667–671), and Section 6 (Corollaries 6.1–6.6, lines 776–884).

## Formalization notes

* In Section 6, Corollaries 6.3 (lines 818, 826–831) and 6.5 (lines 857, 864), the printed source
  writes the Weyl–Pauli phase as `ζ^{ad - bc}` (with `Θ_a` using `ζ^{ad}` and `Ψ_b` using
  `ζ^{-bc}`). Under the paper's own commutator convention `EF = ω(E, F) FE` and
  `E_{a,b} = X^a Z^b` (`XZ = ζ^{-1} ZX`, yielding `ω(X^a Z^b, X^c Z^d) = ζ^{bc - ad}`), the
  Wigner kernel produces `ω(E_{a,b}, E_{c,d}) = ζ^{bc - ad}`, so `Θ_a` carries `ζ^{-ad}` and `Ψ_b`
  carries `ζ^{bc}`; we formalize these corrected phase signs.
* In Section 6, Corollary 6.4 (line 839), the third argument of `C` prints `w + (q - 1)` with `z`
  omitted; the proof on line 845 gives `Θ_0 = (w + (q - 1)z) / √q`, which we formalize.
* In Section 4, Corollary 4.2 (line 476), the leg range is printed as `j = 1, ..., q` instead of
  `j = 1, ..., n` (`j : σ`), and Theorem 4.3, Corollary 4.2, Theorem 5.2, and Corollary 6.6 hold
  for arbitrary matrices `M₁, M₂` without needing Hermiticity.
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_02756

open QuantumInformation

/-! ### 1. Error-basis Wigner kernel and Corollaries 6.1–6.5 -/

section ErrorBasisCorollaries

/-- Key trace identity for any nice error basis (`L783–788`):
`Tr(Eᴴ D E (D')ᴴ) = if d = d' then |α| * ω(d, e) else 0`. -/
theorem trace_conjTranspose_mul_op_mul_conjTranspose {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] {op : ι → Matrix α α ℂ} {idIdx : ι} {commPhase : ι → ι → ℂ}
    {rootOrder : ℕ} (hE : IsErrorBasis op idIdx commPhase rootOrder) (e d d' : ι) :
    ((op e)ᴴ * op d * op e * (op d')ᴴ).trace =
      if d = d' then (Fintype.card α : ℂ) * commPhase d e else 0 := by
  have hmul : (op e)ᴴ * op d * op e * (op d')ᴴ = commPhase d e • (op d * (op d')ᴴ) := by
    calc (op e)ᴴ * op d * op e * (op d')ᴴ
        = (op e)ᴴ * (op d * op e) * (op d')ᴴ := by simp only [Matrix.mul_assoc]
      _ = (op e)ᴴ * (commPhase d e • (op e * op d)) * (op d')ᴴ := by rw [hE.comm_mul d e]
      _ = commPhase d e • (((op e)ᴴ * op e) * (op d * (op d')ᴴ)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = commPhase d e • (op d * (op d')ᴴ) := by
            rw [hE.conjTranspose_mul_op e, Matrix.one_mul]
  rw [hmul, Matrix.trace_smul, smul_eq_mul, hE.trace_mul_conjTranspose_ite d d']
  split_ifs <;> simp [mul_comm]

/-- Specialization of `genWigner` to any scalar weight function on an error basis (`L783–788`). -/
theorem genWigner_scalarWeight_eq_of_isErrorBasis {α ι κ R : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [CommSemiring R] [Algebra ℂ R]
    {op : ι → Matrix α α ℂ} {idIdx : ι} {commPhase : ι → ι → ℂ} {rootOrder : ℕ}
    (hE : IsErrorBasis op idIdx commPhase rootOrder)
    {wt : WeightFunction ι κ} (hwt : IsScalarWeightFunction wt) (u : κ → R) (d d' : ι) :
    genWigner op (fun e e' ↦ weightMonomial u (wt (e, e'))) d d' =
      if d = d' then
        ∑ e : ι, ((Fintype.card α : ℂ)⁻¹ * commPhase d e) • weightMonomial u (wt (e, e))
      else 0 := by
  rw [genWigner_apply]
  have hdiag (e : ι) :
      (∑ e' : ι,
        (((Fintype.card α : ℂ) ^ 2)⁻¹ * ((op e)ᴴ * op d * op e' * (op d')ᴴ).trace) •
          weightMonomial u (wt (e, e'))) =
        (((Fintype.card α : ℂ) ^ 2)⁻¹ * ((op e)ᴴ * op d * op e * (op d')ᴴ).trace) •
          weightMonomial u (wt (e, e)) :=
    Finset.sum_eq_single e
      (fun e' _ hee' ↦ by rw [hwt.eq_none_of_ne hee'.symm, weightMonomial_none, smul_zero])
      (fun he ↦ absurd (Finset.mem_univ e) he)
  simp_rw [hdiag, trace_conjTranspose_mul_op_mul_conjTranspose hE]
  split_ifs with h
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    congr 1
    field_simp [hE.card_carrier_ne_zero]
  · simp

/-- **Corollary 6.1**: Complete quantum MacWilliams identity for any nice error basis. -/
theorem completeEnumF_eq_aeval_completeEnumE {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} {commPhase : ι → ι → ℂ} {rootOrder : ℕ}
    (hE : IsErrorBasis op idIdx commPhase rootOrder)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    completeEnumF op M₁ M₂ =
      MvPolynomial.aeval
        (fun d ↦ ∑ e : ι, ((Fintype.card α : ℂ)⁻¹ * commPhase d e) • MvPolynomial.X e)
        (completeEnumE op M₁ M₂) := by
  rw [← genEnumB_completeWeight, ← genEnumA_completeWeight]
  refine genEnumB_eq_aeval_genEnumA hE.toIsUnitaryBasis (fun _ ↦ completeWeight) _
    (fun _ d d' ↦ ?_) M₁ M₂
  rw [genWigner_scalarWeight_eq_of_isErrorBasis hE isScalarWeightFunction_completeWeight]
  simp only [weightMonomial_completeWeight]
  split_ifs with h
  · subst h; simp
  · rfl

/-- Condition `\label{equation:condition}` for `shorLaflammeWeight` over any nice error basis. -/
theorem shorLaflammeWeight_condition {α ι R : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℂ R]
    {op : ι → Matrix α α ℂ} {idIdx : ι} {commPhase : ι → ι → ℂ} {rootOrder : ℕ}
    (hE : IsErrorBasis op idIdx commPhase rootOrder) (u : Fin 2 → R) (d d' : ι) :
    weightMonomial
        ![(Fintype.card α : ℂ)⁻¹ • (u 0 + ((Fintype.card α : ℂ) ^ 2 - 1) • u 1),
          (Fintype.card α : ℂ)⁻¹ • (u 0 - u 1)]
        (shorLaflammeWeight idIdx (d, d')) =
      genWigner op (fun e e' ↦ weightMonomial u (shorLaflammeWeight idIdx (e, e'))) d d' := by
  rw [genWigner_scalarWeight_eq_of_isErrorBasis hE
    (isScalarWeightFunction_shorLaflammeWeight idIdx)]
  simp only [weightMonomial_shorLaflammeWeight, ↓reduceIte]
  by_cases hdd' : d = d'
  · subst hdd'
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hsplit :
        (∑ e : ι, ((Fintype.card α : ℂ)⁻¹ * commPhase d e) • (if e = idIdx then u 0 else u 1)) =
          ((Fintype.card α : ℂ)⁻¹ * commPhase d idIdx) • u 0 +
            ∑ e ∈ Finset.univ.erase idIdx, ((Fintype.card α : ℂ)⁻¹ * commPhase d e) • u 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idIdx)]
      simp only [↓reduceIte]
      congr 1
      exact Finset.sum_congr rfl fun e he ↦ by simp [Finset.ne_of_mem_erase he]
    rw [hsplit, hE.commPhase_id_right d, mul_one]
    by_cases hdid : d = idIdx
    · subst hdid
      have hsum : (∑ e ∈ Finset.univ.erase d, commPhase d e) =
          (Fintype.card α : ℂ) ^ 2 - 1 := by
        simp_rw [hE.commPhase_id_left]
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ d), Finset.card_univ,
          hE.card_eq_sq, nsmul_eq_mul, mul_one]
        have hpos : 1 ≤ Fintype.card α ^ 2 := by have := hE.card_carrier_pos; nlinarith
        rw [Nat.cast_sub hpos]; push_cast; rfl
      have heval : (∑ e ∈ Finset.univ.erase d, ((Fintype.card α : ℂ)⁻¹ * commPhase d e) • u 1) =
          (Fintype.card α : ℂ)⁻¹ • (((Fintype.card α : ℂ) ^ 2 - 1) • u 1) := by
        rw [← Finset.sum_smul, ← Finset.mul_sum, hsum, smul_smul]
      simp [heval, smul_add]
    · have hsum : (∑ e ∈ Finset.univ.erase idIdx, commPhase d e) = -1 := by
        have htot := hE.sum_commPhase_eq_zero_of_ne_idIdx hdid
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idIdx),
          hE.commPhase_id_right d] at htot
        exact eq_neg_of_add_eq_zero_right htot
      have heval :
          (∑ e ∈ Finset.univ.erase idIdx, ((Fintype.card α : ℂ)⁻¹ * commPhase d e) • u 1) =
            -((Fintype.card α : ℂ)⁻¹ • u 1) := by
        rw [← Finset.sum_smul, ← Finset.mul_sum, hsum, mul_neg_one, neg_smul]
      simp [hdid, heval, ← sub_eq_add_neg, smul_sub]
  · simp [hdd']

/-- **Corollary 6.2**: Shor–Laflamme scalar quantum MacWilliams identity for any nice error basis
(`\label{corollary:scalar-macwilliams}`). -/
theorem homScalarEnumB_eq_aeval_homScalarEnumA {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} {commPhase : ι → ι → ℂ} {rootOrder : ℕ}
    (hE : IsErrorBasis op idIdx commPhase rootOrder)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    homScalarEnumB op idIdx M₁ M₂ =
      MvPolynomial.aeval
        ![(Fintype.card α : ℂ)⁻¹ •
            (MvPolynomial.X 0 + ((Fintype.card α : ℂ) ^ 2 - 1) • MvPolynomial.X 1),
          (Fintype.card α : ℂ)⁻¹ • (MvPolynomial.X 0 - MvPolynomial.X 1)]
        (homScalarEnumA op idIdx M₁ M₂) := by
  rw [← genEnumB_shorLaflammeWeight, ← genEnumA_shorLaflammeWeight]
  exact genEnumB_eq_aeval_genEnumA hE.toIsUnitaryBasis (fun _ ↦ shorLaflammeWeight idIdx) _
    (fun _ d d' ↦ shorLaflammeWeight_condition hE (MvPolynomial.X : Fin 2 → _) d d') M₁ M₂

/-- Factorization of `weylCommPhase q (a, b) (c, d) = ζ^{(bc)} * ζ^{-(ad)}`. -/
theorem weylCommPhase_eq_mul_pow_val (q : ℕ) [NeZero q] (a b c d : ZMod q) :
    weylCommPhase q (a, b) (c, d) =
      stdPrimitiveRoot q ^ (b * c).val * stdPrimitiveRoot q ^ (-(a * d)).val := by
  have h1 : stdPrimitiveRoot q ^ (b.val * c.val) = stdPrimitiveRoot q ^ (b * c).val := by
    simpa [ZMod.val_zero] using (weylCommPhase_eq_mul_inv q (0, b) (c, 0)).symm.trans
      (weylCommPhase_eq_pow_val q (0, b) (c, 0))
  have h2 : (stdPrimitiveRoot q ^ (a.val * d.val))⁻¹ = stdPrimitiveRoot q ^ (-(a * d)).val := by
    simpa [ZMod.val_zero] using (weylCommPhase_eq_mul_inv q (a, 0) (0, d)).symm.trans
      (weylCommPhase_eq_pow_val q (a, 0) (0, d))
  rw [weylCommPhase_eq_mul_inv, h1, h2]

private lemma inv_sqrt_mul_inv_sqrt_nat (q : ℕ) :
    ((Real.sqrt q : ℂ))⁻¹ * ((Real.sqrt q : ℂ))⁻¹ = (q : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg q),
    Complex.ofReal_natCast]

/-- **Corollary 6.3 (repaired phase)**: Refined double quantum MacWilliams identity for the
generalized Weyl–Pauli basis `weylPauliMat q`. -/
theorem refinedDoubleEnumB_weylPauliMat {σ : Type*} [Fintype σ] [DecidableEq σ]
    (q : ℕ) [NeZero q] (M₁ M₂ : Matrix (σ → ZMod q) (σ → ZMod q) ℂ) :
    refinedDoubleEnumB (weylPauliMat q) M₁ M₂ =
      MvPolynomial.aeval
        (Sum.elim
          (fun a : ZMod q ↦
            ∑ d : ZMod q,
              ((Real.sqrt q : ℂ)⁻¹ * stdPrimitiveRoot q ^ (-(a * d)).val) •
                MvPolynomial.X (Sum.inr d))
          (fun b : ZMod q ↦
            ∑ c : ZMod q,
              ((Real.sqrt q : ℂ)⁻¹ * stdPrimitiveRoot q ^ (b * c).val) •
                MvPolynomial.X (Sum.inl c)))
        (refinedDoubleEnumA (weylPauliMat q) M₁ M₂) := by
  rw [← genEnumB_refinedDoubleWeight, ← genEnumA_refinedDoubleWeight]
  refine genEnumB_eq_aeval_genEnumA (isUnitaryBasis_weylPauliMat q)
    (fun _ ↦ refinedDoubleWeight (ZMod q) (ZMod q)) _ (fun _ p p' ↦ ?_) M₁ M₂
  rw [genWigner_scalarWeight_eq_of_isErrorBasis (isErrorBasis_weylPauliMat q)
    (isScalarWeightFunction_refinedDoubleWeight (ZMod q) (ZMod q))]
  simp only [weightMonomial_refinedDoubleWeight]
  by_cases hpp' : p = p'
  · subst hpp'
    rcases p with ⟨a, b⟩
    simp only [↓reduceIte, Sum.elim_inl, Sum.elim_inr, ZMod.card, Finset.mul_sum, Finset.sum_mul,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    have hcoeff :
        (((Real.sqrt q : ℂ)⁻¹ * stdPrimitiveRoot q ^ (-(a * d)).val) *
            ((Real.sqrt q : ℂ)⁻¹ * stdPrimitiveRoot q ^ (b * c).val)) =
          (q : ℂ)⁻¹ * weylCommPhase q (a, b) (c, d) := by
      rw [weylCommPhase_eq_mul_pow_val, ← inv_sqrt_mul_inv_sqrt_nat q]; ring
    calc (MvPolynomial.C ((Real.sqrt q : ℂ)⁻¹ * stdPrimitiveRoot q ^ (-(a * d)).val) *
            MvPolynomial.X (Sum.inr d)) *
            (MvPolynomial.C ((Real.sqrt q : ℂ)⁻¹ * stdPrimitiveRoot q ^ (b * c).val) *
              MvPolynomial.X (Sum.inl c))
        = (MvPolynomial.C ((Real.sqrt q : ℂ)⁻¹ * stdPrimitiveRoot q ^ (-(a * d)).val) *
            MvPolynomial.C ((Real.sqrt q : ℂ)⁻¹ * stdPrimitiveRoot q ^ (b * c).val)) *
            (MvPolynomial.X (Sum.inl c) * MvPolynomial.X (Sum.inr d)) := by ring
      _ = MvPolynomial.C ((q : ℂ)⁻¹ * weylCommPhase q (a, b) (c, d)) *
            (MvPolynomial.X (Sum.inl c) * MvPolynomial.X (Sum.inr d)) := by
              rw [← map_mul, hcoeff]
  · simp [hpp']

private lemma sum_zmod_phase_ite (q : ℕ) [NeZero q] (k : ZMod q)
    (u0 u1 : MvPolynomial (Fin 4) ℂ) :
    (∑ c : ZMod q, ((Real.sqrt q : ℂ)⁻¹ * stdPrimitiveRoot q ^ (c * k).val) •
        (if c = 0 then u0 else u1)) =
      if k = 0 then ((Real.sqrt q : ℂ))⁻¹ • (u0 + ((q : ℂ) - 1) • u1)
      else ((Real.sqrt q : ℂ))⁻¹ • (u0 - u1) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod q))]
  have h0 : ((Real.sqrt q : ℂ)⁻¹ * stdPrimitiveRoot q ^ ((0 : ZMod q) * k).val) •
      (if (0 : ZMod q) = 0 then u0 else u1) = (Real.sqrt q : ℂ)⁻¹ • u0 := by simp
  have hrest :
      (∑ c ∈ Finset.univ.erase (0 : ZMod q),
        ((Real.sqrt q : ℂ)⁻¹ * stdPrimitiveRoot q ^ (c * k).val) •
          (if c = 0 then u0 else u1)) =
        ((Real.sqrt q : ℂ)⁻¹ *
          ∑ c ∈ Finset.univ.erase (0 : ZMod q), stdPrimitiveRoot q ^ (c * k).val) • u1 := by
    rw [Finset.mul_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun c hc ↦ by simp [Finset.ne_of_mem_erase hc]
  rw [h0, hrest]
  by_cases hk : k = 0
  · subst hk
    have hsum : (∑ c ∈ Finset.univ.erase (0 : ZMod q),
        stdPrimitiveRoot q ^ (c * (0 : ZMod q)).val) = (q : ℂ) - 1 := by
      simp only [mul_zero, ZMod.val_zero, pow_zero, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod q)), Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub (NeZero.pos q)]; push_cast; rfl
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hsum, ← smul_smul, ← smul_add]
  · have htot := sum_stdPrimitiveRoot_pow_val_mul q k
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod q)),
      zero_mul, ZMod.val_zero, pow_zero] at htot
    have hsum : (∑ c ∈ Finset.univ.erase (0 : ZMod q), stdPrimitiveRoot q ^ (c * k).val) = -1 :=
      eq_neg_of_add_eq_zero_right htot
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), hsum, mul_neg_one, neg_smul,
      ← sub_eq_add_neg, ← smul_sub]

/-- **Corollary 6.4**: Hu–Yang–Yau double quantum MacWilliams identity for `weylPauliMat q`
(`\label{corollary:double-macwilliams}`, with the repaired `z` factor). -/
theorem homDoubleEnumD_weylPauliMat {σ : Type*} [Fintype σ] [DecidableEq σ]
    (q : ℕ) [NeZero q] (M₁ M₂ : Matrix (σ → ZMod q) (σ → ZMod q) ℂ) :
    homDoubleEnumD (weylPauliMat q) 0 0 M₁ M₂ =
      MvPolynomial.aeval
        ![((Real.sqrt q : ℂ))⁻¹ • (MvPolynomial.X 2 + ((q : ℂ) - 1) • MvPolynomial.X 1),
          ((Real.sqrt q : ℂ))⁻¹ • (MvPolynomial.X 0 - MvPolynomial.X 3),
          ((Real.sqrt q : ℂ))⁻¹ • (MvPolynomial.X 0 + ((q : ℂ) - 1) • MvPolynomial.X 3),
          ((Real.sqrt q : ℂ))⁻¹ • (MvPolynomial.X 2 - MvPolynomial.X 1)]
        (homDoubleEnumC (weylPauliMat q) 0 0 M₁ M₂) := by
  rw [← genEnumB_pauliDoubleWeight, ← genEnumA_pauliDoubleWeight]
  refine genEnumB_eq_aeval_genEnumA (isUnitaryBasis_weylPauliMat q)
    (fun _ ↦ pauliDoubleWeight 0 0) _ (fun _ p p' ↦ ?_) M₁ M₂
  rw [genWigner_scalarWeight_eq_of_isErrorBasis (isErrorBasis_weylPauliMat q)
    (isScalarWeightFunction_pauliDoubleWeight (0 : ZMod q) (0 : ZMod q))]
  simp only [weightMonomial_pauliDoubleWeight, ↓reduceIte]
  by_cases hpp' : p = p'
  · subst hpp'
    rcases p with ⟨a, b⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hfactor :
        (∑ cd : ZMod q × ZMod q,
          ((Fintype.card (ZMod q) : ℂ)⁻¹ * weylCommPhase q (a, b) cd) •
            ((if cd.2 = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℂ)
              else MvPolynomial.X 3) *
              (if cd.1 = 0 then MvPolynomial.X 2 else MvPolynomial.X 1))) =
          (∑ c : ZMod q,
            ((Real.sqrt q : ℂ)⁻¹ * stdPrimitiveRoot q ^ (c * b).val) •
              (if c = 0 then (MvPolynomial.X 2 : MvPolynomial (Fin 4) ℂ) else MvPolynomial.X 1)) *
            (∑ d : ZMod q,
              ((Real.sqrt q : ℂ)⁻¹ * stdPrimitiveRoot q ^ (d * (-a)).val) •
                (if d = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℂ)
                  else MvPolynomial.X 3)) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [ZMod.card, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      rw [weylCommPhase_eq_mul_pow_val, ← inv_sqrt_mul_inv_sqrt_nat q,
        show b * c = c * b from mul_comm b c, show -(a * d) = d * (-a) from by ring]
      simp only [map_mul]; ring
    rw [hfactor, sum_zmod_phase_ite q b _ _, sum_zmod_phase_ite q (-a) _ _]
    simp only [neg_eq_zero]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, Fin.isValue]
  · simp [hpp']

private lemma sum_fin2_phase_ite (k : Fin 2) (u0 u1 : MvPolynomial (Fin 4) ℂ) :
    (∑ c : Fin 2, ((Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (k.val * c.val)) •
        (if c = 0 then u0 else u1)) =
      if k = 0 then ((Real.sqrt 2 : ℂ))⁻¹ • (u0 + ((2 : ℂ) - 1) • u1)
      else ((Real.sqrt 2 : ℂ))⁻¹ • (u0 - u1) := by
  fin_cases k <;>
    simp [Fin.sum_univ_two, show (2 : ℂ) - 1 = 1 by norm_num, smul_add, sub_eq_add_neg]

/-- **Corollary 6.4** specialized to the Hermitian single-qubit Pauli basis `qubitPauliMat`
(`q = 2`). -/
theorem homDoubleEnumD_qubitPauliMat {σ : Type*} [Fintype σ] [DecidableEq σ]
    (M₁ M₂ : Matrix (σ → Fin 2) (σ → Fin 2) ℂ) :
    homDoubleEnumD qubitPauliMat 0 0 M₁ M₂ =
      MvPolynomial.aeval
        ![((Real.sqrt 2 : ℂ))⁻¹ • (MvPolynomial.X 2 + ((2 : ℂ) - 1) • MvPolynomial.X 1),
          ((Real.sqrt 2 : ℂ))⁻¹ • (MvPolynomial.X 0 - MvPolynomial.X 3),
          ((Real.sqrt 2 : ℂ))⁻¹ • (MvPolynomial.X 0 + ((2 : ℂ) - 1) • MvPolynomial.X 3),
          ((Real.sqrt 2 : ℂ))⁻¹ • (MvPolynomial.X 2 - MvPolynomial.X 1)]
        (homDoubleEnumC qubitPauliMat 0 0 M₁ M₂) := by
  rw [← genEnumB_pauliDoubleWeight, ← genEnumA_pauliDoubleWeight]
  refine genEnumB_eq_aeval_genEnumA isUnitaryBasis_qubitPauliMat
    (fun _ ↦ pauliDoubleWeight 0 0) _ (fun _ p p' ↦ ?_) M₁ M₂
  rw [genWigner_scalarWeight_eq_of_isErrorBasis isErrorBasis_qubitPauliMat
    (isScalarWeightFunction_pauliDoubleWeight (0 : Fin 2) (0 : Fin 2))]
  simp only [weightMonomial_pauliDoubleWeight, ↓reduceIte]
  by_cases hpp' : p = p'
  · subst hpp'
    rcases p with ⟨a, b⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hfactor :
        (∑ cd : Fin 2 × Fin 2,
          ((Fintype.card (Fin 2) : ℂ)⁻¹ * pauliFinTwoCommPhase (a, b) cd) •
            ((if cd.2 = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℂ)
              else MvPolynomial.X 3) *
              (if cd.1 = 0 then MvPolynomial.X 2 else MvPolynomial.X 1))) =
          (∑ c : Fin 2,
            ((Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (b.val * c.val)) •
              (if c = 0 then (MvPolynomial.X 2 : MvPolynomial (Fin 4) ℂ) else MvPolynomial.X 1)) *
            (∑ d : Fin 2,
              ((Real.sqrt 2 : ℂ)⁻¹ * (-1 : ℂ) ^ (a.val * d.val)) •
                (if d = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℂ)
                  else MvPolynomial.X 3)) := by
      have hs2 : (2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ := by
        simpa using (inv_sqrt_mul_inv_sqrt_nat 2).symm
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [Fintype.card_fin, Nat.cast_ofNat, pauliFinTwoCommPhase_apply, Algebra.smul_def,
        MvPolynomial.algebraMap_eq]
      rw [hs2, pow_add]
      simp only [map_mul]; ring
    rw [hfactor, sum_fin2_phase_ite b _ _, sum_fin2_phase_ite a _ _]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, Fin.isValue]
  · simp [hpp']

/-- **Corollary 6.5 (repaired phase)**: Complete Pauli MacWilliams identity for `weylPauliMat q`
(`\label{corollary:complete-macwilliams}`). -/
theorem completeEnumF_weylPauliMat {σ : Type*} [Fintype σ] [DecidableEq σ]
    (q : ℕ) [NeZero q] (M₁ M₂ : Matrix (σ → ZMod q) (σ → ZMod q) ℂ) :
    completeEnumF (weylPauliMat q) M₁ M₂ =
      MvPolynomial.aeval
        (fun p : ZMod q × ZMod q ↦
          ∑ cd : ZMod q × ZMod q,
            ((q : ℂ)⁻¹ * stdPrimitiveRoot q ^ (p.2 * cd.1 - p.1 * cd.2).val) •
              MvPolynomial.X cd)
        (completeEnumE (weylPauliMat q) M₁ M₂) := by
  have h := completeEnumF_eq_aeval_completeEnumE (σ := σ) (isErrorBasis_weylPauliMat q) M₁ M₂
  simp_rw [weylCommPhase_eq_pow_val, ZMod.card] at h
  exact h

end ErrorBasisCorollaries

/-! ### 2. Tensor, vector, and reduced vector MacWilliams identities -/

section TensorAndVectorMacWilliams

/-- General scalar-weighted tensor `A`-enumerator `𝐀^{(J)}(u; M₁, M₂)` over `J : Finset σ`. -/
def genTensorEnumA {σ α ι κ R : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype ι]
    [Fintype κ] [CommSemiring R] [Algebra ℂ R] (op : ι → Matrix α α ℂ)
    (wt : σ → WeightFunction ι κ) (J : Finset σ) (u : κ → R)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : Matrix (J → ι) (J → ι) R :=
  Matrix.of fun e e' ↦ ∑ f : {s : σ // s ∉ J} → ι,
    (((multiOp op (legsInsert J e f))ᴴ * M₁).trace *
      (multiOp op (legsInsert J e' f) * M₂).trace) •
      weightMonomial u (tupleWeight (fun s : {s : σ // s ∉ J} ↦ wt s.1) f f)

/-- Definitional expansion of `genTensorEnumA`. -/
theorem genTensorEnumA_def {σ α ι κ R : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [Fintype κ] [CommSemiring R] [Algebra ℂ R] (op : ι → Matrix α α ℂ)
    (wt : σ → WeightFunction ι κ) (J : Finset σ) (u : κ → R)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    genTensorEnumA op wt J u M₁ M₂ = Matrix.of fun e e' ↦ ∑ f : {s : σ // s ∉ J} → ι,
      (((multiOp op (legsInsert J e f))ᴴ * M₁).trace *
        (multiOp op (legsInsert J e' f) * M₂).trace) •
        weightMonomial u (tupleWeight (fun s : {s : σ // s ∉ J} ↦ wt s.1) f f) := by rfl

@[simp]
theorem genTensorEnumA_apply {σ α ι κ R : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [Fintype κ] [CommSemiring R] [Algebra ℂ R] (op : ι → Matrix α α ℂ)
    (wt : σ → WeightFunction ι κ) (J : Finset σ) (u : κ → R)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e e' : J → ι) :
    genTensorEnumA op wt J u M₁ M₂ e e' = ∑ f : {s : σ // s ∉ J} → ι,
      (((multiOp op (legsInsert J e f))ᴴ * M₁).trace *
        (multiOp op (legsInsert J e' f) * M₂).trace) •
        weightMonomial u (tupleWeight (fun s : {s : σ // s ∉ J} ↦ wt s.1) f f) := by rfl

/-- General scalar-weighted tensor `B`-enumerator `𝐁^{(J)}(u; M₁, M₂)` over `J : Finset σ`. -/
def genTensorEnumB {σ α ι κ R : Type*} [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype ι]
    [Fintype κ] [CommSemiring R] [Algebra ℂ R] (op : ι → Matrix α α ℂ)
    (wt : σ → WeightFunction ι κ) (J : Finset σ) (u : κ → R)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) : Matrix (J → ι) (J → ι) R :=
  Matrix.of fun e e' ↦ ∑ f : {s : σ // s ∉ J} → ι,
    ((multiOp op (legsInsert J e f))ᴴ * M₁ * multiOp op (legsInsert J e' f) * M₂).trace •
      weightMonomial u (tupleWeight (fun s : {s : σ // s ∉ J} ↦ wt s.1) f f)

/-- Definitional expansion of `genTensorEnumB`. -/
theorem genTensorEnumB_def {σ α ι κ R : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [Fintype κ] [CommSemiring R] [Algebra ℂ R] (op : ι → Matrix α α ℂ)
    (wt : σ → WeightFunction ι κ) (J : Finset σ) (u : κ → R)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    genTensorEnumB op wt J u M₁ M₂ = Matrix.of fun e e' ↦ ∑ f : {s : σ // s ∉ J} → ι,
      ((multiOp op (legsInsert J e f))ᴴ * M₁ * multiOp op (legsInsert J e' f) * M₂).trace •
        weightMonomial u (tupleWeight (fun s : {s : σ // s ∉ J} ↦ wt s.1) f f) := by rfl

@[simp]
theorem genTensorEnumB_apply {σ α ι κ R : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [Fintype κ] [CommSemiring R] [Algebra ℂ R] (op : ι → Matrix α α ℂ)
    (wt : σ → WeightFunction ι κ) (J : Finset σ) (u : κ → R)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e e' : J → ι) :
    genTensorEnumB op wt J u M₁ M₂ e e' = ∑ f : {s : σ // s ∉ J} → ι,
      ((multiOp op (legsInsert J e f))ᴴ * M₁ * multiOp op (legsInsert J e' f) * M₂).trace •
        weightMonomial u (tupleWeight (fun s : {s : σ // s ∉ J} ↦ wt s.1) f f) := by rfl

@[simp]
theorem map_aeval_genTensorEnumA_X {σ α ι κ R : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [Fintype κ] [CommSemiring R] [Algebra ℂ R]
    (op : ι → Matrix α α ℂ) (wt : σ → WeightFunction ι κ) (J : Finset σ) (Φ : κ → R)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    (genTensorEnumA op wt J (MvPolynomial.X (R := ℂ)) M₁ M₂).map (MvPolynomial.aeval Φ) =
      genTensorEnumA op wt J Φ M₁ M₂ := by
  ext e e'
  simp only [Matrix.map_apply, genTensorEnumA_apply, map_sum, AlgHom.map_smul_of_tower,
    aeval_weightMonomial_X]

/-- `genTensorEnumA` over `shorLaflammeWeight` recovers `homTensorEnumA`. -/
theorem genTensorEnumA_shorLaflammeWeight {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι) (J : Finset σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    genTensorEnumA op (fun _ ↦ shorLaflammeWeight idIdx) J (MvPolynomial.X (R := ℂ)) M₁ M₂ =
      homTensorEnumA op idIdx J M₁ M₂ := by
  ext e e'
  simp only [genTensorEnumA_apply, homTensorEnumA_apply,
    weightMonomial_tupleWeight_shorLaflammeWeight, Algebra.smul_def, MvPolynomial.algebraMap_eq,
    mul_assoc]

/-- `genTensorEnumB` over `shorLaflammeWeight` recovers `homTensorEnumB`. -/
theorem genTensorEnumB_shorLaflammeWeight {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι) (J : Finset σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    genTensorEnumB op (fun _ ↦ shorLaflammeWeight idIdx) J (MvPolynomial.X (R := ℂ)) M₁ M₂ =
      homTensorEnumB op idIdx J M₁ M₂ := by
  ext e e'
  simp only [genTensorEnumB_apply, homTensorEnumB_apply,
    weightMonomial_tupleWeight_shorLaflammeWeight, Algebra.smul_def, MvPolynomial.algebraMap_eq,
    mul_assoc]

private lemma inv_sq_card_legs_split {σ α : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    (J : Finset σ) :
    ((Fintype.card (σ → α) : ℂ) ^ 2)⁻¹ =
      ((Fintype.card (J → α) : ℂ) ^ 2)⁻¹ *
        ((Fintype.card ({s : σ // s ∉ J} → α) : ℂ) ^ 2)⁻¹ := by
  have hcard : Fintype.card σ = Fintype.card J + Fintype.card {s : σ // s ∉ J} := by
    simpa [Fintype.card_subtype] using (Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun s : σ ↦ s ∈ J)).symm
  simp only [Fintype.card_fun, hcard, pow_add, Nat.cast_mul, mul_pow, mul_inv]

private lemma legsInsert_four_trace {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    (op : ι → Matrix α α ℂ) (J : Finset σ) (f f' e e' : J → ι)
    (g d d' : {s : σ // s ∉ J} → ι) :
    ((multiOp op (legsInsert J f g))ᴴ * multiOp op (legsInsert J e d) *
        multiOp op (legsInsert J f' g) * (multiOp op (legsInsert J e' d'))ᴴ).trace =
      ((multiOp op f)ᴴ * multiOp op e * multiOp op f' * (multiOp op e')ᴴ).trace *
        ((multiOp op g)ᴴ * multiOp op d * multiOp op g * (multiOp op d')ᴴ).trace := by
  rw [multiOp_four_trace, multiOp_four_trace, multiOp_four_trace,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s : σ ↦ s ∈ J)]
  congr 1
  · refine Finset.prod_bij (fun s hs ↦ ⟨s, (Finset.mem_filter.mp hs).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun s _ ↦ ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩, rfl⟩)
      (fun s hs ↦ by simp [(Finset.mem_filter.mp hs).2])
  · refine Finset.prod_bij (fun s hs ↦ ⟨s, (Finset.mem_filter.mp hs).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun s _ ↦ ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩, rfl⟩)
      (fun s hs ↦ by simp [(Finset.mem_filter.mp hs).2])

/-- **Corollary 6.6 (`\label{corollary:tensor-macwilliams}`)**: General tensor quantum MacWilliams
identity over any scalar weight function satisfying `\label{equation:condition}` off `J`. -/
theorem corollary_tensor_macwilliams {σ α ι κ R : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype ι] [Fintype κ] [CommSemiring R] [Algebra ℂ R]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (wt : σ → WeightFunction ι κ) (J : Finset σ)
    (hwt : ∀ s, s ∉ J → IsScalarWeightFunction (wt s)) (u Φ : κ → R)
    (hcond : ∀ s, s ∉ J → ∀ d d' : ι,
      weightMonomial Φ (wt s (d, d')) =
        genWigner op (fun e e' ↦ weightMonomial u (wt s (e, e'))) d d')
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    genTensorEnumB op wt J u M₁ M₂ =
      tensorWignerTransform op (genTensorEnumA op wt J Φ M₁ M₂) := by
  have hBm : IsUnitaryBasis (multiOp (σ := σ) op) (fun _ ↦ idIdx) := isUnitaryBasis_multiOp hB
  have hM₁ := hBm.matrix_eq_inv_card_smul_sum_trace M₁
  have hM₂ := hBm.matrix_eq_inv_card_smul_sum_trace_conjTranspose M₂
  have hwtJ : ∀ s : {s : σ // s ∉ J}, IsScalarWeightFunction (wt s.1) := fun s ↦ hwt s.1 s.2
  refine Matrix.ext fun f f' ↦ ?_
  rw [genTensorEnumB_apply, tensorWignerTransform_apply]
  have htrace (g : {s : σ // s ∉ J} → ι) :
      ((multiOp op (legsInsert J f g))ᴴ * M₁ * multiOp op (legsInsert J f' g) * M₂).trace =
        ∑ e : J → ι, ∑ d : {s : σ // s ∉ J} → ι, ∑ e' : J → ι, ∑ d' : {s : σ // s ∉ J} → ι,
          (((Fintype.card (J → α) : ℂ) ^ 2)⁻¹ *
              ((multiOp op f)ᴴ * multiOp op e * multiOp op f' * (multiOp op e')ᴴ).trace) *
            ((((multiOp op (legsInsert J e d))ᴴ * M₁).trace *
                (multiOp op (legsInsert J e' d') * M₂).trace) *
              (((Fintype.card ({s : σ // s ∉ J} → α) : ℂ) ^ 2)⁻¹ *
                ((multiOp op g)ᴴ * multiOp op d * multiOp op g * (multiOp op d')ᴴ).trace)) := by
    conv_lhs => rw [hM₁, hM₂]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, ← Fintype.sum_equiv (legsInsertEquiv J) _ _ fun _ ↦ rfl,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Fintype.sum_equiv (legsInsertEquiv J) _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e' _ ↦ Finset.sum_congr rfl fun d' _ ↦ ?_
    simp only [legsInsertEquiv_apply]
    have hcard : (Fintype.card (σ → α) : ℂ)⁻¹ * (Fintype.card (σ → α) : ℂ)⁻¹ =
        ((Fintype.card (J → α) : ℂ) ^ 2)⁻¹ *
          ((Fintype.card ({s : σ // s ∉ J} → α) : ℂ) ^ 2)⁻¹ := by
      rw [← mul_inv, ← sq, inv_sq_card_legs_split J]
    rw [legsInsert_four_trace]
    linear_combination
      ((multiOp op (legsInsert J e d))ᴴ * M₁).trace *
        (multiOp op (legsInsert J e' d') * M₂).trace *
        ((multiOp op f)ᴴ * multiOp op e * multiOp op f' * (multiOp op e')ᴴ).trace *
        ((multiOp op g)ᴴ * multiOp op d * multiOp op g * (multiOp op d')ᴴ).trace * hcard
  simp_rw [htrace, Finset.sum_smul]
  have hdouble (d d' : {s : σ // s ∉ J} → ι) :
      (∑ g : {s : σ // s ∉ J} → ι,
        (((Fintype.card ({s : σ // s ∉ J} → α) : ℂ) ^ 2)⁻¹ *
          ((multiOp op g)ᴴ * multiOp op d * multiOp op g * (multiOp op d')ᴴ).trace) •
          weightMonomial u (tupleWeight (fun s : {s : σ // s ∉ J} ↦ wt s.1) g g)) =
        weightMonomial Φ (tupleWeight (fun s : {s : σ // s ∉ J} ↦ wt s.1) d d') := by
    symm
    rw [← prod_genWigner_eq_weightMonomial_tupleWeight op (fun s : {s : σ // s ∉ J} ↦ wt s.1)
      u Φ (fun s d₀ d₀' ↦ hcond s.1 s.2 d₀ d₀') d d']
    exact Finset.sum_congr rfl fun g _ ↦ Finset.sum_eq_single g
      (fun g' _ hgg' ↦ by
        rw [weightMonomial_tupleWeight_eq_zero_of_ne _ hwtJ hgg'.symm, smul_zero])
      (fun hg ↦ absurd (Finset.mem_univ g) hg)
  have hsplit : ∀ (c k : ℂ) (x : R), (c * k) • x = c • (k • x) := mul_smul
  conv_lhs => arg 2; ext g; arg 2; ext e; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ ↦ ?_
  simp_rw [hsplit (((Fintype.card (J → α) : ℂ) ^ 2)⁻¹ *
    ((multiOp op f)ᴴ * multiOp op e * multiOp op f' * (multiOp op e')ᴴ).trace), ← Finset.smul_sum]
  congr 1
  rw [genTensorEnumA_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_eq_single d
    (fun d' _ hdd' ↦ by
      simp_rw [hsplit (((multiOp op (legsInsert J e d))ᴴ * M₁).trace *
        (multiOp op (legsInsert J e' d') * M₂).trace), ← Finset.smul_sum, hdouble d d',
        weightMonomial_tupleWeight_eq_zero_of_ne _ hwtJ hdd'.symm, smul_zero])
    (fun hd ↦ absurd (Finset.mem_univ d) hd)).trans ?_
  simp_rw [hsplit (((multiOp op (legsInsert J e d))ᴴ * M₁).trace *
    (multiOp op (legsInsert J e' d) * M₂).trace), ← Finset.smul_sum, hdouble d d]

/-- **Theorem 5.2 (`\label{theorem:tensor-macwilliams-identity}`)**: Quantum MacWilliams identity
for homogeneous Shor–Laflamme tensor enumerators. -/
theorem homTensorEnumB_eq_tensorWignerTransform {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} {commPhase : ι → ι → ℂ} {rootOrder : ℕ}
    (hE : IsErrorBasis op idIdx commPhase rootOrder)
    (J : Finset σ) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    homTensorEnumB op idIdx J M₁ M₂ =
      tensorWignerTransform op
        ((homTensorEnumA op idIdx J M₁ M₂).map
          (MvPolynomial.aeval
            ![(Fintype.card α : ℂ)⁻¹ •
                (MvPolynomial.X 0 + ((Fintype.card α : ℂ) ^ 2 - 1) • MvPolynomial.X 1),
              (Fintype.card α : ℂ)⁻¹ • (MvPolynomial.X 0 - MvPolynomial.X 1)])) := by
  rw [← genTensorEnumB_shorLaflammeWeight, ← genTensorEnumA_shorLaflammeWeight,
    map_aeval_genTensorEnumA_X]
  exact corollary_tensor_macwilliams hE.toIsUnitaryBasis (fun _ ↦ shorLaflammeWeight idIdx) J
    (fun _ _ ↦ isScalarWeightFunction_shorLaflammeWeight idIdx) MvPolynomial.X _
    (fun _ _ d d' ↦ shorLaflammeWeight_condition hE (MvPolynomial.X : Fin 2 → _) d d') M₁ M₂

private def singletonFunEquiv {σ γ : Type*} (j : σ) : γ ≃ (({j} : Finset σ) → γ) where
  toFun a _ := a
  invFun g := g ⟨j, Finset.mem_singleton_self j⟩
  left_inv _ := rfl
  right_inv g := funext fun s ↦ by
    have hs : s = ⟨j, Finset.mem_singleton_self j⟩ := Subtype.ext (Finset.mem_singleton.mp s.2)
    subst hs; rfl

private def complSingletonEquiv {σ : Type*} (j : σ) :
    {s : σ // s ∉ ({j} : Finset σ)} ≃ {s : σ // s ≠ j} where
  toFun s := ⟨s.1, by simpa using s.2⟩
  invFun s := ⟨s.1, by simpa using s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma homVectorEnumA_eq_singleton {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e e' : ι) :
    homVectorEnumA op idIdx j M₁ M₂ e e' =
      homTensorEnumA op idIdx {j} M₁ M₂ (singletonFunEquiv j e) (singletonFunEquiv j e') := by
  rw [homVectorEnumA_apply, homTensorEnumA_apply]
  refine Fintype.sum_equiv (Equiv.arrowCongr (complSingletonEquiv j).symm (Equiv.refl ι)) _ _
    fun f ↦ ?_
  have hcard : Fintype.card {s : σ // s ≠ j} = Fintype.card {s : σ // s ∉ ({j} : Finset σ)} :=
    Fintype.card_congr (complSingletonEquiv j).symm
  have hwt : opWeight idIdx (Equiv.arrowCongr (complSingletonEquiv j).symm (Equiv.refl ι) f) =
      opWeight idIdx f := by simp [Equiv.arrowCongr]
  rw [hcard, hwt, legInsert_eq_legsInsert_singleton, legInsert_eq_legsInsert_singleton]; rfl

private lemma homVectorEnumB_eq_singleton {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) (e e' : ι) :
    homVectorEnumB op idIdx j M₁ M₂ e e' =
      homTensorEnumB op idIdx {j} M₁ M₂ (singletonFunEquiv j e) (singletonFunEquiv j e') := by
  rw [homVectorEnumB_apply, homTensorEnumB_apply]
  refine Fintype.sum_equiv (Equiv.arrowCongr (complSingletonEquiv j).symm (Equiv.refl ι)) _ _
    fun f ↦ ?_
  have hcard : Fintype.card {s : σ // s ≠ j} = Fintype.card {s : σ // s ∉ ({j} : Finset σ)} :=
    Fintype.card_congr (complSingletonEquiv j).symm
  have hwt : opWeight idIdx (Equiv.arrowCongr (complSingletonEquiv j).symm (Equiv.refl ι) f) =
      opWeight idIdx f := by simp [Equiv.arrowCongr]
  rw [hcard, hwt, legInsert_eq_legsInsert_singleton, legInsert_eq_legsInsert_singleton]; rfl

/-- **Theorem 4.3 (`\label{theorem:vector-macwilliams-identity}`)**: Quantum MacWilliams identity
for homogeneous vector enumerators, deduced from Theorem 5.2 at `J = {j}`. -/
theorem homVectorEnumB_eq_wignerTransform {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} {commPhase : ι → ι → ℂ} {rootOrder : ℕ}
    (hE : IsErrorBasis op idIdx commPhase rootOrder)
    (j : σ) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    homVectorEnumB op idIdx j M₁ M₂ =
      wignerTransform op
        ((homVectorEnumA op idIdx j M₁ M₂).map
          (MvPolynomial.aeval
            ![(Fintype.card α : ℂ)⁻¹ •
                (MvPolynomial.X 0 + ((Fintype.card α : ℂ) ^ 2 - 1) • MvPolynomial.X 1),
              (Fintype.card α : ℂ)⁻¹ • (MvPolynomial.X 0 - MvPolynomial.X 1)])) := by
  have hT := congr_fun₂ (homTensorEnumB_eq_tensorWignerTransform hE {j} M₁ M₂)
  refine Matrix.ext fun f f' ↦ ?_
  rw [homVectorEnumB_eq_singleton, hT (singletonFunEquiv j f) (singletonFunEquiv j f'),
    tensorWignerTransform_apply, wignerTransform_apply]
  have hcard : Fintype.card (({j} : Finset σ) → α) = Fintype.card α := by
    rw [Fintype.card_fun, Fintype.card_coe, Finset.card_singleton, pow_one]
  symm
  refine Fintype.sum_equiv (singletonFunEquiv j) _ _ fun e ↦ ?_
  refine Fintype.sum_equiv (singletonFunEquiv j) _ _ fun e' ↦ ?_
  rw [hcard, multiOp_four_trace, Matrix.map_apply, Matrix.map_apply, homVectorEnumA_eq_singleton]
  simp [singletonFunEquiv]

/-- Diagonal invariance of `wignerTransform` under any nice error basis (`L468–472`):
`Matrix.diag (wignerTransform op T) = reducedWignerTransform α commPhase (Matrix.diag T)`. -/
theorem diag_wignerTransform_eq_reducedWignerTransform {α ι R : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [CommSemiring R] [Algebra ℂ R]
    {op : ι → Matrix α α ℂ} {idIdx : ι} {commPhase : ι → ι → ℂ} {rootOrder : ℕ}
    (hE : IsErrorBasis op idIdx commPhase rootOrder) (T : Matrix ι ι R) :
    Matrix.diag (wignerTransform op T) = reducedWignerTransform α commPhase (Matrix.diag T) := by
  classical
  ext f
  simp only [Matrix.diag_apply, wignerTransform_apply, reducedWignerTransform_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hinv : ((Fintype.card α : ℂ) ^ 2)⁻¹ * ((Fintype.card α : ℂ) * commPhase e f) =
      (Fintype.card α : ℂ)⁻¹ * commPhase e f := by field_simp [hE.card_carrier_ne_zero]
  refine (Finset.sum_eq_single e (fun e' _ hee' ↦ ?_)
    (fun he ↦ absurd (Finset.mem_univ e) he)).trans ?_
  · rw [trace_conjTranspose_mul_op_mul_conjTranspose hE f e e',
      ite_eq_right_iff.mpr (fun h ↦ absurd h hee'.symm), mul_zero, zero_smul]
  · rw [trace_conjTranspose_mul_op_mul_conjTranspose hE f e e,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hinv]

/-- **Corollary 4.2** (lines 467–479): Quantum MacWilliams identity for reduced vector enumerators
via the discrete Wigner transform `reducedWignerTransform`. -/
theorem homReducedVectorEnumB_eq_reducedWignerTransform {σ α ι : Type*} [Fintype σ]
    [DecidableEq σ] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} {commPhase : ι → ι → ℂ} {rootOrder : ℕ}
    (hE : IsErrorBasis op idIdx commPhase rootOrder)
    (j : σ) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    homReducedVectorEnumB op idIdx j M₁ M₂ =
      reducedWignerTransform α commPhase
        (fun e ↦
          MvPolynomial.aeval
            ![(Fintype.card α : ℂ)⁻¹ •
                (MvPolynomial.X 0 + ((Fintype.card α : ℂ) ^ 2 - 1) • MvPolynomial.X 1),
              (Fintype.card α : ℂ)⁻¹ • (MvPolynomial.X 0 - MvPolynomial.X 1)]
            (homReducedVectorEnumA op idIdx j M₁ M₂ e)) := by
  rw [homReducedVectorEnumB_def, homVectorEnumB_eq_wignerTransform hE j M₁ M₂,
    diag_wignerTransform_eq_reducedWignerTransform hE]
  congr 1; ext e; simp [homReducedVectorEnumA_apply]

end TensorAndVectorMacWilliams

end Papers.arxiv_2211_02756
