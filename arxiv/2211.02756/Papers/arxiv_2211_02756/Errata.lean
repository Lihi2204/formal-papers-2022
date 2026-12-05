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
public import Papers.arxiv_2211_02756.LocalUnitaryCovariance
public import Papers.arxiv_2211_02756.MacWilliams
public import Papers.arxiv_2211_02756.TensorNetworks

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_02756.RankOneEnumerators

/-!
# Counterexamples for Literal Source Statements (Sections 4–7)

Formalizes explicit counterexamples refuting the literal printed statements of non-stabilizer
results in Sections 4–7 of ChunJun Cao and Brad Lackey, *Quantum weight enumerators and tensor
networks* (`arXiv:2211.02756`, `enumerators_journal.tex`) under
standard Lean axioms:

* **Discrete Wigner covariance and `B`-enumerator covariance** (Lemma 4.3, Theorem 4.4,
  Corollary 5.1): `not_wignerTransform_comp_unitaryRep_eq_adjoint`,
  `not_vectorEnumB_contravariant`, `not_tensorEnumB_contravariant`.
* **Pauli MacWilliams phase and variable typos** (Corollaries 6.3, 6.4, 6.5):
  `not_refinedDoubleEnumB_printed_signs`, `not_homDoubleEnumD_printed_omitted_z`,
  `not_completeEnumF_printed_signs`.
* **Tensor-network enumerator trace scaling and complex conjugation** (Theorem 7.1 and
  `E* ∈ 𝓔`): `not_enumTracePure_pauliFinTwoOp_unscaled`,
  `not_enumTracePure_qubitPauliMat_unscaled`, `qubitPauliMat_one_one_map_star_ne`,
  `not_enumTracePure_qubitPauliMat_phaseFree`.

## Main declarations

* `Papers.«arxiv-2211.02756».not_wignerTransform_comp_unitaryRep_eq_adjoint`,
  `Papers.«arxiv-2211.02756».not_vectorEnumB_contravariant`,
  `Papers.«arxiv-2211.02756».not_tensorEnumB_contravariant`.
* `Papers.«arxiv-2211.02756».not_refinedDoubleEnumB_printed_signs`,
  `Papers.«arxiv-2211.02756».not_homDoubleEnumD_printed_omitted_z`,
  `Papers.«arxiv-2211.02756».not_completeEnumF_printed_signs`.
* `Papers.«arxiv-2211.02756».not_enumTracePure_pauliFinTwoOp_unscaled`,
  `Papers.«arxiv-2211.02756».not_enumTracePure_qubitPauliMat_unscaled`,
  `Papers.«arxiv-2211.02756».qubitPauliMat_one_one_map_star_ne`,
  `Papers.«arxiv-2211.02756».not_enumTracePure_qubitPauliMat_phaseFree`.

## Source correspondence

* `enumerators_journal.tex`:
  * Section 4: Lemma 4.3 (`\label{lemma:Wigner-transform-covariance}`, lines 483–498) and
    Theorem 4.4 (lines 500–512).
  * Section 5: Corollary 5.1 (lines 675–689).
  * Section 6: Corollary 6.3 (lines 814–821), Corollary 6.4 (lines 835–841), and Corollary 6.5
    (lines 855–859).
  * Section 7: lines 925, 931–934, 979, and Theorem 7.1 (`\label{theorem:enumerator-trace}`,
    lines 936–940).
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_02756

open QuantumInformation

/-! ### 1. Sections 4–5: Discrete Wigner and `B`-enumerator covariance sign -/

section CovarianceErrata

private def rotMat : Matrix (Fin 2) (Fin 2) ℂ :=
  ((5 : ℂ)⁻¹) • Matrix.of fun i j : Fin 2 ↦
    if i = j then (3 : ℂ) else if i = 0 then (4 : ℂ) else (-4 : ℂ)

private lemma rotMat_mem_unitaryGroup : rotMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num)

private lemma conjTranspose_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup α ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr
    (by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU)

private lemma conjCoeff_rotMat_ne_conjTranspose :
    conjCoeff qubitPauliMat rotMat (0, 1) (1, 0) ≠
      conjCoeff qubitPauliMat rotMatᴴ (0, 1) (1, 0) := by
  have hL : conjCoeff qubitPauliMat rotMat (0, 1) (1, 0) = -(24 : ℂ) / 25 := by
    simp [conjCoeff_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      rotMat, map_ofNat]
    norm_num
  have hR : conjCoeff qubitPauliMat rotMatᴴ (0, 1) (1, 0) = (24 : ℂ) / 25 := by
    simp [conjCoeff_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      rotMat, map_ofNat]
    norm_num
  rw [hL, hR]
  norm_num

/-- Counterexample to literal Lemma 4.3 (`\label{lemma:Wigner-transform-covariance}`,
lines 484 and 494): `Ψ ∘ Λ(U) ≠ Λ(Uᴴ) ∘ Ψ` for the non-Hermitian rotation `rotMat`. -/
theorem not_wignerTransform_comp_unitaryRep_eq_adjoint :
    ∃ (U : Matrix.unitaryGroup (Fin 2) ℂ)
      (T : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      wignerTransform qubitPauliMat (unitaryRep qubitPauliMat U.1 T) ≠
        unitaryRep qubitPauliMat (U.1)ᴴ (wignerTransform qubitPauliMat T) := by
  let U : Matrix.unitaryGroup (Fin 2) ℂ := ⟨rotMat, rotMat_mem_unitaryGroup⟩
  let T : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.single (0, 0) (0, 1) 1
  refine ⟨U, T, fun hEq ↦ ?_⟩
  have hcomm :=
    LinearMap.congr_fun (wignerTransform_comp_unitaryRep isUnitaryBasis_qubitPauliMat U.1) T
  simp only [LinearMap.comp_apply] at hcomm
  rw [hcomm] at hEq
  have hEntry := congr_fun₂ hEq (0, 0) (1, 0)
  have hT (e' : Fin 2 × Fin 2) :
      wignerTransform qubitPauliMat T (0, 0) e' = if e' = (0, 1) then (2 : ℂ)⁻¹ else 0 := by
    rw [wignerTransform_apply]
    rw [Finset.sum_eq_single (0, 0)
      (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [T, ha.symm])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    rw [Finset.sum_eq_single (0, 1)
      (fun b _ hb ↦ by simp [T, hb.symm])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp only [T, Matrix.single_apply, true_and, ↓reduceIte, smul_eq_mul, mul_one,
      Fintype.card_fin, Nat.cast_ofNat, qubitPauliMat_zero_zero, Matrix.conjTranspose_one,
      Matrix.one_mul]
    rw [show ((2 : ℂ) ^ 2)⁻¹ * (qubitPauliMat e' * (qubitPauliMat (0, 1))ᴴ).trace =
        (4 : ℂ)⁻¹ * ((qubitPauliMat (0, 1))ᴴ * qubitPauliMat e').trace by
      rw [Matrix.trace_mul_comm]; norm_num]
    rw [isUnitaryBasis_qubitPauliMat.trace_conjTranspose_mul_ite]
    by_cases he' : e' = (0, 1)
    · simp [he']; norm_num
    · simp [he', Ne.symm he']
  have hEval (V : Matrix (Fin 2) (Fin 2) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
      unitaryRep qubitPauliMat V (wignerTransform qubitPauliMat T) (0, 0) (1, 0) =
        conjCoeff qubitPauliMat V (0, 1) (1, 0) * (2 : ℂ)⁻¹ := by
    rw [unitaryRep_apply]
    rw [Finset.sum_eq_single (0, 0)
      (fun e _ he ↦ Finset.sum_eq_zero fun e' _ ↦ by
        rw [conjCoeff_idIdx_right isUnitaryBasis_qubitPauliMat hV e,
          ite_eq_right_iff.mpr (fun h ↦ absurd h he), star_zero, zero_mul, zero_smul])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    rw [Finset.sum_eq_single (0, 1)
      (fun e' _ he' ↦ by rw [hT e', ite_eq_right_iff.mpr (fun h ↦ absurd h he'), smul_zero])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [conjCoeff_idIdx_right isUnitaryBasis_qubitPauliMat hV, hT]
  rw [hEval U.1 U.2, hEval (U.1)ᴴ (conjTranspose_mem_unitaryGroup U.2)] at hEntry
  exact conjCoeff_rotMat_ne_conjTranspose (mul_right_cancel₀ (by norm_num) hEntry)

private lemma vecEnumB_rot_witness :
    let U : Fin 1 → Matrix.unitaryGroup (Fin 2) ℂ := fun _ ↦ ⟨rotMat, rotMat_mem_unitaryGroup⟩
    let M₁ : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ := 1
    let M₂ : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ := multiOp qubitPauliMat (fun _ ↦ (0, 1))
    vectorEnumB qubitPauliMat (0, 0) 0
        (Matrix.piKronecker (fun s ↦ (U s).1) * M₁ * (Matrix.piKronecker (fun s ↦ (U s).1))ᴴ)
        (Matrix.piKronecker (fun s ↦ (U s).1) * M₂ * (Matrix.piKronecker (fun s ↦ (U s).1))ᴴ)
        (0, 0) (1, 0) ≠
      unitaryRep qubitPauliMat ((U 0).1)ᴴ (vectorEnumB qubitPauliMat (0, 0) 0 M₁ M₂)
        (0, 0) (1, 0) := by
  intro U M₁ M₂ hEntry
  rw [vectorEnumB_localUnitary_conj isUnitaryBasis_qubitPauliMat 0 U M₁ M₂] at hEntry
  have hsub : ∀ f : {s : Fin 1 // s ≠ 0} → Fin 2 × Fin 2,
      f = fun s ↦ False.elim (s.2 (Subsingleton.elim s.1 0)) :=
    fun f ↦ funext fun s ↦ False.elim (s.2 (Subsingleton.elim s.1 0))
  have hB (e' : Fin 2 × Fin 2) :
      vectorEnumB qubitPauliMat (0, 0) 0 M₁ M₂ (0, 0) e' =
        if e' = (0, 1) then Polynomial.C (2 : ℂ) else 0 := by
    rw [vectorEnumB_apply,
      Finset.sum_eq_single (fun s ↦ False.elim (s.2 (Subsingleton.elim s.1 0)))
        (fun f _ hf ↦ absurd (hsub f) hf) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    have hleg (a : Fin 2 × Fin 2) (f : {s : Fin 1 // s ≠ 0} → Fin 2 × Fin 2) :
        legInsert (0 : Fin 1) a f = fun _ ↦ a := by
      funext s; fin_cases s; simp
    have hwt (f : {s : Fin 1 // s ≠ 0} → Fin 2 × Fin 2) : opWeight (0, 0) f = 0 := by
      rw [opWeight_eq_zero_iff]
      funext s; exact False.elim (s.2 (Subsingleton.elim s.1 0))
    rw [hleg (0, 0), hleg e', multiOp_const_idIdx qubitPauliMat_zero_zero,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_mul, hwt]
    have htr : (multiOp qubitPauliMat (fun _ : Fin 1 ↦ e') * M₂).trace =
        ((qubitPauliMat e')ᴴ * qubitPauliMat (0, 1)).trace := by
      dsimp only [M₂]
      rw [multiOp_def, multiOp_def, Matrix.piKronecker_mul, Matrix.trace_piKronecker,
        Fin.prod_univ_one, qubitPauliMat_conjTranspose]
    rw [htr, isUnitaryBasis_qubitPauliMat.trace_conjTranspose_mul_ite]
    split_ifs <;> simp
  have hEval (V : Matrix (Fin 2) (Fin 2) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
      (unitaryRep qubitPauliMat V (vectorEnumB qubitPauliMat (0, 0) 0 M₁ M₂) (0, 0) (1, 0)).coeff
        0 = conjCoeff qubitPauliMat V (0, 1) (1, 0) * 2 := by
    rw [unitaryRep_apply]
    rw [Finset.sum_eq_single (0, 0)
      (fun e _ he ↦ Finset.sum_eq_zero fun e' _ ↦ by
        rw [conjCoeff_idIdx_right isUnitaryBasis_qubitPauliMat hV e,
          ite_eq_right_iff.mpr (fun h ↦ absurd h he), star_zero, zero_mul, zero_smul])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    rw [Finset.sum_eq_single (0, 1)
      (fun e' _ he' ↦ by rw [hB e', ite_eq_right_iff.mpr (fun h ↦ absurd h he'), smul_zero])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    rw [hB (0, 1), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    simp [conjCoeff_idIdx_right isUnitaryBasis_qubitPauliMat hV, Polynomial.smul_eq_C_mul]
  have hCoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) hEntry
  rw [hEval (U 0).1 (U 0).2, hEval ((U 0).1)ᴴ (conjTranspose_mem_unitaryGroup (U 0).2)] at hCoeff
  exact conjCoeff_rotMat_ne_conjTranspose (mul_right_cancel₀ (by norm_num) hCoeff)

/-- Counterexample to literal Theorem 4.4 (`L501`): `vectorEnumB` transforms covariantly under
`Λ(U_j)`, not contravariantly under `Λ(U_jᴴ)`. -/
theorem not_vectorEnumB_contravariant :
    ∃ (U : Fin 1 → Matrix.unitaryGroup (Fin 2) ℂ)
      (M₁ M₂ : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ),
      M₁.IsHermitian ∧ M₂.IsHermitian ∧
        vectorEnumB qubitPauliMat (0, 0) 0
            (Matrix.piKronecker (fun s ↦ (U s).1) * M₁ *
              (Matrix.piKronecker (fun s ↦ (U s).1))ᴴ)
            (Matrix.piKronecker (fun s ↦ (U s).1) * M₂ *
              (Matrix.piKronecker (fun s ↦ (U s).1))ᴴ) ≠
          unitaryRep qubitPauliMat ((U 0).1)ᴴ (vectorEnumB qubitPauliMat (0, 0) 0 M₁ M₂) := by
  let U : Fin 1 → Matrix.unitaryGroup (Fin 2) ℂ := fun _ ↦ ⟨rotMat, rotMat_mem_unitaryGroup⟩
  let M₁ : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ := 1
  let M₂ : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ := multiOp qubitPauliMat (fun _ ↦ (0, 1))
  have hM₂ : M₂.IsHermitian := by
    change M₂ᴴ = M₂
    simp only [M₂, multiOp_conjTranspose, qubitPauliMat_conjTranspose, ← multiOp_def]
  exact ⟨U, M₁, M₂, Matrix.isHermitian_one, hM₂, fun hEq ↦
    vecEnumB_rot_witness (congr_fun₂ hEq (0, 0) (1, 0))⟩

/-- Counterexample to literal Corollary 5.1 (`L677`): `tensorEnumB` transforms covariantly under
`Λ(U_J)`, not contravariantly under `Λ(U_Jᴴ)`. -/
theorem not_tensorEnumB_contravariant :
    ∃ (U : Fin 1 → Matrix.unitaryGroup (Fin 2) ℂ) (J : Finset (Fin 1))
      (M₁ M₂ : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ),
      M₁.IsHermitian ∧ M₂.IsHermitian ∧
        tensorEnumB qubitPauliMat (0, 0) J
            (Matrix.piKronecker (fun s ↦ (U s).1) * M₁ *
              (Matrix.piKronecker (fun s ↦ (U s).1))ᴴ)
            (Matrix.piKronecker (fun s ↦ (U s).1) * M₂ *
              (Matrix.piKronecker (fun s ↦ (U s).1))ᴴ) ≠
          tensorUnitaryRep qubitPauliMat
            (Matrix.piKronecker fun s : J ↦ (U s.1).1)ᴴ
            (tensorEnumB qubitPauliMat (0, 0) J M₁ M₂) := by
  let U : Fin 1 → Matrix.unitaryGroup (Fin 2) ℂ := fun _ ↦ ⟨rotMat, rotMat_mem_unitaryGroup⟩
  let M₁ : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ := 1
  let M₂ : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ := multiOp qubitPauliMat (fun _ ↦ (0, 1))
  have hM₂ : M₂.IsHermitian := by
    change M₂ᴴ = M₂
    simp only [M₂, multiOp_conjTranspose, qubitPauliMat_conjTranspose, ← multiOp_def]
  refine ⟨U, {0}, M₁, M₂, Matrix.isHermitian_one, hM₂, fun hEq ↦ ?_⟩
  have hEntry := congr_fun₂ hEq
    (singletonLegEquiv (0 : Fin 1) (Fin 2 × Fin 2) (0, 0))
    (singletonLegEquiv (0 : Fin 1) (Fin 2 × Fin 2) (1, 0))
  rw [tensorEnumB_singleton_apply] at hEntry
  have hR :
      tensorUnitaryRep qubitPauliMat
          (Matrix.piKronecker fun s : ({0} : Finset (Fin 1)) ↦ (U s.1).1)ᴴ
          (tensorEnumB qubitPauliMat (0, 0) {0} M₁ M₂)
          (singletonLegEquiv (0 : Fin 1) (Fin 2 × Fin 2) (0, 0))
          (singletonLegEquiv (0 : Fin 1) (Fin 2 × Fin 2) (1, 0)) =
        unitaryRep qubitPauliMat ((U 0).1)ᴴ (vectorEnumB qubitPauliMat (0, 0) 0 M₁ M₂)
          (0, 0) (1, 0) := by
    rw [Matrix.piKronecker_conjTranspose, tensorUnitaryRep_apply, unitaryRep_apply,
      ← (singletonLegEquiv (0 : Fin 1) (Fin 2 × Fin 2)).sum_comp]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← (singletonLegEquiv (0 : Fin 1) (Fin 2 × Fin 2)).sum_comp]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    have hcoeff (a b : Fin 2 × Fin 2) :
        conjCoeff (multiOp qubitPauliMat)
            (Matrix.piKronecker fun s : ({0} : Finset (Fin 1)) ↦ ((U s.1).1)ᴴ)
            (singletonLegEquiv (0 : Fin 1) (Fin 2 × Fin 2) a)
            (singletonLegEquiv (0 : Fin 1) (Fin 2 × Fin 2) b) =
          conjCoeff qubitPauliMat ((U 0).1)ᴴ a b := by
      rw [conjCoeff_piKronecker, Finset.prod_eq_single
        (⟨0, Finset.mem_singleton_self 0⟩ : ↥({0} : Finset (Fin 1)))]
      · simp
      · intro ⟨x, hx⟩ _ hne; rw [Finset.mem_singleton] at hx; subst hx; exact absurd rfl hne
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hcoeff, hcoeff, tensorEnumB_singleton_apply]
  rw [hR] at hEntry
  exact vecEnumB_rot_witness hEntry

end CovarianceErrata

/-! ### 2. Section 6: Pauli MacWilliams phase and omitted-`z` errata -/

section MacWilliamsErrata

private lemma eval_aeval {σ τ : Type*} (u : τ → ℂ) (φ : σ → MvPolynomial τ ℂ)
    (p : MvPolynomial σ ℂ) :
    MvPolynomial.eval u (MvPolynomial.aeval φ p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval u (φ i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma inv_sqrt_mul_inv_sqrt_nat (n : ℕ) :
    ((Real.sqrt n : ℂ))⁻¹ * ((Real.sqrt n : ℂ))⁻¹ = (n : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n),
    Complex.ofReal_natCast]

private lemma stdPrimitiveRoot_3_pow_mul_neg (b : ZMod 3) :
    stdPrimitiveRoot 3 ^ b.val * stdPrimitiveRoot 3 ^ (-b).val = 1 := by
  have hζ : stdPrimitiveRoot 3 ^ 3 = 1 := (isPrimitiveRoot_stdPrimitiveRoot 3).pow_eq_one
  fin_cases b
  · change stdPrimitiveRoot 3 ^ 0 * stdPrimitiveRoot 3 ^ 0 = 1; simp
  · change stdPrimitiveRoot 3 ^ 1 * stdPrimitiveRoot 3 ^ 2 = 1; rw [← pow_add, hζ]
  · change stdPrimitiveRoot 3 ^ 2 * stdPrimitiveRoot 3 ^ 1 = 1; rw [← pow_add, hζ]

private def basisVec3 (k : ZMod 3) : (Fin 1 → ZMod 3) → ℂ :=
  fun i ↦ if i 0 = k then 1 else 0

private lemma trace_mul_ketBra_basis_fin1 (k : ZMod 3)
    (A : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) :
    (A * ketBra (basisVec3 k)).trace = A (fun _ ↦ k) (fun _ ↦ k) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ketBra_apply, basisVec3]
  rw [Finset.sum_eq_single (fun _ ↦ k)
    (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by
      have hx0 : x 0 ≠ k := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
      simp [hx0])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  rw [Finset.sum_eq_single (fun _ ↦ k)
    (fun y _ hy ↦ by
      have hy0 : y 0 ≠ k := fun h ↦ hy (funext fun i ↦ by fin_cases i; exact h)
      simp [hy0])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp

private lemma trace_ketBra0_mul_weyl10_ketBra1 :
    ((multiOp (weylPauliMat 3) (fun _ : Fin 1 ↦ (1, 0)))ᴴ * ketBra (basisVec3 0) *
      multiOp (weylPauliMat 3) (fun _ : Fin 1 ↦ (1, 0)) * ketBra (basisVec3 1)).trace = 0 := by
  rw [trace_mul_ketBra_basis_fin1 (1 : ZMod 3)]
  simp only [Matrix.mul_apply, multiOp_apply, Fin.prod_univ_one, Matrix.conjTranspose_apply,
    ketBra_apply, weylPauliMat_apply, basisVec3]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx0 : x 0 = 0
  · have hneq : (0 : ZMod 3) ≠ (1 : ZMod 3) + (1 : ZMod 3) := by decide
    simp [hx0, hneq]
  · simp [hx0]

private lemma trace_weyl_ketBra0_mul_weyl_ketBra1 (v : Fin 1 → ZMod 3 × ZMod 3) :
    ((multiOp (weylPauliMat 3) v)ᴴ * ketBra (basisVec3 0)).trace *
        (multiOp (weylPauliMat 3) v * ketBra (basisVec3 1)).trace =
      if (v 0).1 = 0 then stdPrimitiveRoot 3 ^ (v 0).2.val else 0 := by
  rw [trace_mul_ketBra_basis_fin1 0, trace_mul_ketBra_basis_fin1 1]
  simp only [Matrix.conjTranspose_apply, multiOp_apply, Fin.prod_univ_one, weylPauliMat_apply]
  by_cases ha : (v 0).1 = 0
  · simp [ha, ZMod.val_one]
  · simp [ha]

/-- Counterexample to literal Corollary 6.3 (`L818`): the printed phase exponents `ζ^{ad}` and
`ζ^{-bc}` disagree with `refinedDoubleEnumB` (`ζ^{-ad}` and `ζ^{bc}`). -/
theorem not_refinedDoubleEnumB_printed_signs :
    ∃ M₁ M₂ : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ,
      M₁.IsHermitian ∧ M₂.IsHermitian ∧
        refinedDoubleEnumB (weylPauliMat 3) M₁ M₂ ≠
          MvPolynomial.aeval
            (Sum.elim
              (fun a : ZMod 3 ↦
                ∑ d : ZMod 3,
                  ((Real.sqrt 3 : ℂ)⁻¹ * stdPrimitiveRoot 3 ^ (a * d).val) •
                    MvPolynomial.X (Sum.inr d))
              (fun b : ZMod 3 ↦
                ∑ c : ZMod 3,
                  ((Real.sqrt 3 : ℂ)⁻¹ * stdPrimitiveRoot 3 ^ (-(b * c)).val) •
                    MvPolynomial.X (Sum.inl c)))
            (refinedDoubleEnumA (weylPauliMat 3) M₁ M₂) := by
  refine ⟨ketBra (basisVec3 0), ketBra (basisVec3 1), isHermitian_ketBra (basisVec3 0),
    isHermitian_ketBra (basisVec3 1), fun hEq ↦ ?_⟩
  let u : ZMod 3 ⊕ ZMod 3 → ℂ :=
    Sum.elim (fun a ↦ if a = 1 then 1 else 0) (fun b ↦ if b = 0 then 1 else 0)
  have hEv := congrArg (MvPolynomial.eval u) hEq
  have hL :
      MvPolynomial.eval u
          (refinedDoubleEnumB (weylPauliMat 3) (ketBra (basisVec3 0)) (ketBra (basisVec3 1))) =
        0 := by
    rw [refinedDoubleEnumB_def, map_sum]
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ ((1 : ZMod 3), (0 : ZMod 3)))
      (fun v _ hv ↦ by
        have hv0 : v 0 ≠ (1, 0) := fun h ↦ hv (funext fun i ↦ by fin_cases i; exact h)
        simp only [map_mul, MvPolynomial.eval_C, Fin.prod_univ_one, MvPolynomial.eval_X, u]
        by_cases h1 : (v 0).1 = 1
        · have h2 : (v 0).2 ≠ 0 := fun h2 ↦ hv0 (Prod.ext h1 h2)
          simp [h1, h2]
        · simp [h1])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simpa [u, Fin.prod_univ_one] using trace_ketBra0_mul_weyl10_ketBra1
  have hR :
      MvPolynomial.eval u
          (MvPolynomial.aeval
            (Sum.elim
              (fun a : ZMod 3 ↦
                ∑ d : ZMod 3,
                  ((Real.sqrt 3 : ℂ)⁻¹ * stdPrimitiveRoot 3 ^ (a * d).val) •
                    MvPolynomial.X (Sum.inr d))
              (fun b : ZMod 3 ↦
                ∑ c : ZMod 3,
                  ((Real.sqrt 3 : ℂ)⁻¹ * stdPrimitiveRoot 3 ^ (-(b * c)).val) •
                    MvPolynomial.X (Sum.inl c)))
            (refinedDoubleEnumA (weylPauliMat 3) (ketBra (basisVec3 0))
              (ketBra (basisVec3 1)))) = 1 := by
    rw [eval_aeval, refinedDoubleEnumA_def, map_sum]
    have hev_inl (a : ZMod 3) :
        MvPolynomial.eval u
            (∑ d : ZMod 3,
              ((Real.sqrt 3 : ℂ)⁻¹ * stdPrimitiveRoot 3 ^ (a * d).val) •
                MvPolynomial.X (Sum.inr d)) =
          (Real.sqrt 3 : ℂ)⁻¹ := by
      simp only [map_sum, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [Finset.sum_eq_single (0 : ZMod 3)
        (fun d _ hd ↦ by simp [u, hd]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp [u]
    have hev_inr (b : ZMod 3) :
        MvPolynomial.eval u
            (∑ c : ZMod 3,
              ((Real.sqrt 3 : ℂ)⁻¹ * stdPrimitiveRoot 3 ^ (-(b * c)).val) •
                MvPolynomial.X (Sum.inl c)) =
          (Real.sqrt 3 : ℂ)⁻¹ * stdPrimitiveRoot 3 ^ (-b).val := by
      simp only [map_sum, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [Finset.sum_eq_single (1 : ZMod 3)
        (fun c _ hc ↦ by simp [u, hc]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp [u]
    simp only [map_mul, MvPolynomial.eval_C, Fin.prod_univ_one, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr, hev_inl, hev_inr]
    simp_rw [trace_weyl_ketBra0_mul_weyl_ketBra1]
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 3 × ZMod 3))
      (fun x : Fin 1 → ZMod 3 × ZMod 3 ↦
        (if (x 0).1 = 0 then stdPrimitiveRoot 3 ^ (x 0).2.val else 0) *
          ((Real.sqrt 3 : ℂ)⁻¹ *
            ((Real.sqrt 3 : ℂ)⁻¹ * stdPrimitiveRoot 3 ^ (-(x 0).2).val)))
      (fun p : ZMod 3 × ZMod 3 ↦
        (if p.1 = 0 then stdPrimitiveRoot 3 ^ p.2.val else 0) *
          ((Real.sqrt 3 : ℂ)⁻¹ * ((Real.sqrt 3 : ℂ)⁻¹ * stdPrimitiveRoot 3 ^ (-p.2).val)))
      (fun _ ↦ rfl), Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : ZMod 3)
      (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    have hsqrt : (Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹ = (3 : ℂ)⁻¹ := by
      simpa using inv_sqrt_mul_inv_sqrt_nat 3
    have hterm (b : ZMod 3) :
        stdPrimitiveRoot 3 ^ b.val * ((Real.sqrt 3 : ℂ)⁻¹ *
          ((Real.sqrt 3 : ℂ)⁻¹ * stdPrimitiveRoot 3 ^ (-b).val)) = (3 : ℂ)⁻¹ := by
      calc stdPrimitiveRoot 3 ^ b.val * ((Real.sqrt 3 : ℂ)⁻¹ *
              ((Real.sqrt 3 : ℂ)⁻¹ * stdPrimitiveRoot 3 ^ (-b).val))
          = ((Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹) *
              (stdPrimitiveRoot 3 ^ b.val * stdPrimitiveRoot 3 ^ (-b).val) := by ring
        _ = (3 : ℂ)⁻¹ * 1 := by rw [hsqrt, stdPrimitiveRoot_3_pow_mul_neg]
        _ = (3 : ℂ)⁻¹ := mul_one _
    simp only [↓reduceIte]
    simp_rw [hterm]
    norm_num
  rw [hL, hR] at hEv
  norm_num at hEv

/-- Counterexample to literal Corollary 6.4 (`L839`): the printed third argument
`(w + (q - 1)) / √q` omits `z` (`MvPolynomial.X 3`). -/
theorem not_homDoubleEnumD_printed_omitted_z :
    ∃ M₁ M₂ : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ,
      M₁.IsHermitian ∧ M₂.IsHermitian ∧
        homDoubleEnumD (weylPauliMat 2) 0 0 M₁ M₂ ≠
          MvPolynomial.aeval
            ![((Real.sqrt 2 : ℂ))⁻¹ • (MvPolynomial.X 2 + ((2 : ℂ) - 1) • MvPolynomial.X 1),
              ((Real.sqrt 2 : ℂ))⁻¹ • (MvPolynomial.X 0 - MvPolynomial.X 3),
              ((Real.sqrt 2 : ℂ))⁻¹ • (MvPolynomial.X 0 + MvPolynomial.C ((2 : ℂ) - 1)),
              ((Real.sqrt 2 : ℂ))⁻¹ • (MvPolynomial.X 2 - MvPolynomial.X 1)]
            (homDoubleEnumC (weylPauliMat 2) 0 0 M₁ M₂) := by
  let I₁ : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ := 1
  refine ⟨I₁, I₁, Matrix.isHermitian_one, Matrix.isHermitian_one, fun hEq ↦ ?_⟩
  let u : Fin 4 → ℂ := ![0, 1, 0, 0]
  have hEv := congrArg (MvPolynomial.eval u) hEq
  have hL : MvPolynomial.eval u (homDoubleEnumD (weylPauliMat 2) 0 0 I₁ I₁) = 0 := by
    rw [homDoubleEnumD_def, map_sum]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    simp only [map_mul, map_pow, MvPolynomial.eval_X, u, Fintype.card_fin]
    have hZ : pauliWeightZ (0 : ZMod 2) v = 0 ∨ pauliWeightZ (0 : ZMod 2) v = 1 := by
      have hle : pauliWeightZ (0 : ZMod 2) v ≤ 1 := by
        rw [pauliWeightZ_def]
        exact (Finset.card_filter_le Finset.univ _).trans (by simp)
      omega
    rcases hZ with hZ | hZ <;> simp [hZ]
  have hR :
      MvPolynomial.eval u
          (MvPolynomial.aeval
            ![((Real.sqrt 2 : ℂ))⁻¹ • (MvPolynomial.X 2 + ((2 : ℂ) - 1) • MvPolynomial.X 1),
              ((Real.sqrt 2 : ℂ))⁻¹ • (MvPolynomial.X 0 - MvPolynomial.X 3),
              ((Real.sqrt 2 : ℂ))⁻¹ • (MvPolynomial.X 0 + MvPolynomial.C ((2 : ℂ) - 1)),
              ((Real.sqrt 2 : ℂ))⁻¹ • (MvPolynomial.X 2 - MvPolynomial.X 1)]
            (homDoubleEnumC (weylPauliMat 2) 0 0 I₁ I₁)) = 2 := by
    rw [eval_aeval, homDoubleEnumC_def, map_sum]
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ ((0 : ZMod 2), (0 : ZMod 2)))
      (fun v _ hv ↦ by
        have hv0 : v 0 ≠ (0, 0) := fun h ↦ hv (funext fun i ↦ by fin_cases i; exact h)
        have htr : (multiOp (weylPauliMat 2) v * I₁).trace = 0 := by
          rw [show I₁ = 1 from rfl, Matrix.mul_one, multiOp_def, Matrix.trace_piKronecker,
            Fin.prod_univ_one, weylPauliMat_trace, ite_eq_right_iff.mpr (fun h ↦ absurd h hv0)]
        simp [htr])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    have htr0 :
        ((multiOp (weylPauliMat 2) (fun _ : Fin 1 ↦ ((0 : ZMod 2), (0 : ZMod 2))))ᴴ * I₁).trace *
          (multiOp (weylPauliMat 2) (fun _ : Fin 1 ↦ ((0 : ZMod 2), (0 : ZMod 2))) * I₁).trace =
          4 := by
      simp only [I₁, multiOp_const_idIdx (weylPauliMat_zero_zero 2), Matrix.conjTranspose_one,
        Matrix.mul_one, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_one,
        Nat.cast_ofNat]
      norm_num
    have hwX : pauliWeightX (0 : ZMod 2) (fun _ : Fin 1 ↦ ((0 : ZMod 2), (0 : ZMod 2))) = 0 := by
      simp [pauliWeightX_def]
    have hwZ : pauliWeightZ (0 : ZMod 2) (fun _ : Fin 1 ↦ ((0 : ZMod 2), (0 : ZMod 2))) = 0 := by
      simp [pauliWeightZ_def]
    have hsqrt : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      simpa using inv_sqrt_mul_inv_sqrt_nat 2
    simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, htr0, hwX, hwZ,
      Fintype.card_fin, tsub_zero, pow_zero, pow_one, mul_one]
    dsimp only [u]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, smul_add, map_sub,
      Matrix.cons_val_zero, map_add, MvPolynomial.smul_eval, MvPolynomial.eval_X,
      Matrix.cons_val, MvPolynomial.eval_C, map_one, mul_zero, zero_add, mul_one]
    rw [show (2 : ℂ) - 1 = 1 by norm_num, mul_one, mul_assoc, hsqrt]
    norm_num
  rw [hL, hR] at hEv
  norm_num at hEv

/-- Counterexample to literal Corollary 6.5 (`L857`): the printed exponent `ζ^{ad - bc}`
disagrees with `completeEnumF_weylPauliMat` (`ζ^{bc - ad}`). -/
theorem not_completeEnumF_printed_signs :
    ∃ M₁ M₂ : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ,
      M₁.IsHermitian ∧ M₂.IsHermitian ∧
        completeEnumF (weylPauliMat 3) M₁ M₂ ≠
          MvPolynomial.aeval
            (fun p : ZMod 3 × ZMod 3 ↦
              ∑ cd : ZMod 3 × ZMod 3,
                ((3 : ℂ)⁻¹ * stdPrimitiveRoot 3 ^ (p.1 * cd.2 - p.2 * cd.1).val) •
                  MvPolynomial.X cd)
            (completeEnumE (weylPauliMat 3) M₁ M₂) := by
  refine ⟨ketBra (basisVec3 0), ketBra (basisVec3 1), isHermitian_ketBra (basisVec3 0),
    isHermitian_ketBra (basisVec3 1), fun hEq ↦ ?_⟩
  let u : ZMod 3 × ZMod 3 → ℂ := fun p ↦ if p = (1, 0) then 1 else 0
  have hEv := congrArg (MvPolynomial.eval u) hEq
  have hprod (v : Fin 1 → ZMod 3 × ZMod 3) (f : ZMod 3 × ZMod 3 → ℂ) :
      (∏ r : ZMod 3 × ZMod 3, f r ^ occCount r v) = f (v 0) := by
    rw [Finset.prod_eq_single (v 0)
      (fun r _ hr ↦ by
        have hc : occCount r v = 0 := by
          rw [occCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro s _; fin_cases s; exact hr.symm
        rw [hc, pow_zero])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    have hc : occCount (v 0) v = 1 := by
      rw [occCount_def, Finset.filter_eq_self.mpr (fun s _ ↦ by fin_cases s; rfl)]
      simp
    rw [hc, pow_one]
  have hL :
      MvPolynomial.eval u
          (completeEnumF (weylPauliMat 3) (ketBra (basisVec3 0)) (ketBra (basisVec3 1))) = 0 := by
    rw [completeEnumF_def, map_sum]
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ ((1 : ZMod 3), (0 : ZMod 3)))
      (fun v _ hv ↦ by
        have hv0 : v 0 ≠ (1, 0) := fun h ↦ hv (funext fun i ↦ by fin_cases i; exact h)
        simp only [map_mul, MvPolynomial.eval_C, map_prod, map_pow, MvPolynomial.eval_X, hprod, u,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hv0), mul_zero])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp only [map_mul, MvPolynomial.eval_C, map_prod, map_pow, MvPolynomial.eval_X, hprod, u,
      ↓reduceIte, mul_one]
    exact trace_ketBra0_mul_weyl10_ketBra1
  have hR :
      MvPolynomial.eval u
          (MvPolynomial.aeval
            (fun p : ZMod 3 × ZMod 3 ↦
              ∑ cd : ZMod 3 × ZMod 3,
                ((3 : ℂ)⁻¹ * stdPrimitiveRoot 3 ^ (p.1 * cd.2 - p.2 * cd.1).val) •
                  MvPolynomial.X cd)
            (completeEnumE (weylPauliMat 3) (ketBra (basisVec3 0))
              (ketBra (basisVec3 1)))) = 1 := by
    rw [eval_aeval, completeEnumE_def, map_sum]
    have hev (p : ZMod 3 × ZMod 3) :
        MvPolynomial.eval u
            (∑ cd : ZMod 3 × ZMod 3,
              ((3 : ℂ)⁻¹ * stdPrimitiveRoot 3 ^ (p.1 * cd.2 - p.2 * cd.1).val) •
                MvPolynomial.X cd) =
          (3 : ℂ)⁻¹ * stdPrimitiveRoot 3 ^ (-p.2).val := by
      simp only [map_sum, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [Finset.sum_eq_single ((1 : ZMod 3), (0 : ZMod 3))
        (fun cd _ hcd ↦ by simp [u, hcd]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp [u]
    simp only [map_mul, MvPolynomial.eval_C, map_prod, map_pow, MvPolynomial.eval_X, hprod, hev]
    simp_rw [trace_weyl_ketBra0_mul_weyl_ketBra1]
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 3 × ZMod 3))
      (fun x : Fin 1 → ZMod 3 × ZMod 3 ↦
        (if (x 0).1 = 0 then stdPrimitiveRoot 3 ^ (x 0).2.val else 0) *
          ((3 : ℂ)⁻¹ * stdPrimitiveRoot 3 ^ (-(x 0).2).val))
      (fun p : ZMod 3 × ZMod 3 ↦
        (if p.1 = 0 then stdPrimitiveRoot 3 ^ p.2.val else 0) *
          ((3 : ℂ)⁻¹ * stdPrimitiveRoot 3 ^ (-p.2).val))
      (fun _ ↦ rfl), Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : ZMod 3)
      (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    have hterm (b : ZMod 3) :
        stdPrimitiveRoot 3 ^ b.val * ((3 : ℂ)⁻¹ * stdPrimitiveRoot 3 ^ (-b).val) = (3 : ℂ)⁻¹ := by
      calc stdPrimitiveRoot 3 ^ b.val * ((3 : ℂ)⁻¹ * stdPrimitiveRoot 3 ^ (-b).val)
          = (3 : ℂ)⁻¹ * (stdPrimitiveRoot 3 ^ b.val * stdPrimitiveRoot 3 ^ (-b).val) := by ring
        _ = (3 : ℂ)⁻¹ * 1 := by rw [stdPrimitiveRoot_3_pow_mul_neg]
        _ = (3 : ℂ)⁻¹ := mul_one _
    simp only [↓reduceIte]
    simp_rw [hterm]
    norm_num
  rw [hL, hR] at hEv
  norm_num at hEv

end MacWilliamsErrata

/-! ### 3. Section 7: Theorem 7.1 `q^4` scaling factor and `E* = E` phase-free adjustments -/

section TensorNetworkErrata

private lemma fin2_ne01_false (s : {s : Fin 2 // s ≠ 0 ∧ s ≠ 1}) : False := by
  rcases s with ⟨s, hs⟩; fin_cases s <;> simp at hs

private lemma fin2_not_mem01_false (s : {s : Fin 2 // s ∉ ({0, 1} : Finset (Fin 2))}) : False := by
  rcases s with ⟨s, hs⟩; fin_cases s <;> simp at hs

private lemma sub01_ne01_false {hj : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))}
    {hk : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))}
    (s : {s : ↥({0, 1} : Finset (Fin 2)) // s ≠ ⟨0, hj⟩ ∧ s ≠ ⟨1, hk⟩}) : False := by
  rcases s with ⟨⟨s, _⟩, hs⟩; fin_cases s <;> simp at hs

private def emptySubLeg01 {α : Type*} (hj : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)))
    (hk : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))) :
    {s : ↥({0, 1} : Finset (Fin 2)) // s ≠ ⟨0, hj⟩ ∧ s ≠ ⟨1, hk⟩} → α :=
  fun s ↦ False.elim (sub01_ne01_false s)

private lemma sum_of_false_dom {α β M : Type*} [Fintype (α → β)] [AddCommMonoid M]
    (hα : ∀ _ : α, False) (f : (α → β) → M) :
    (∑ x : α → β, f x) = f (fun a ↦ False.elim (hα a)) :=
  Finset.sum_eq_single _
    (fun _ _ hx ↦ absurd (funext fun a ↦ False.elim (hα a)) hx)
    (fun hm ↦ absurd (Finset.mem_univ _) hm)

private lemma wedgeOp_zero_one_one :
    wedgeOp (0 : Fin 2) 1 (1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) = 1 := by
  ext x y
  have hxy : x = y := funext fun s ↦ False.elim (fin2_ne01_false s)
  subst hxy
  rw [wedgeOp_apply, Matrix.one_apply_eq, Fintype.card_fin, Nat.cast_ofNat]
  have hdiag (a b : Fin 2) :
      (1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)
        (twoLegsInsert 0 1 a a x) (twoLegsInsert 0 1 b b x) = if a = b then 1 else 0 := by
    rw [Matrix.one_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; exact h2 (by simpa using congr_fun h1 0)
    · exfalso; subst h2; exact h1 rfl
    · rfl
  simp_rw [hdiag]
  simp

private lemma wedgeOp_zero_one_YY :
    wedgeOp (0 : Fin 2) 1 (multiOp qubitPauliMat ![(1, 1), (1, 1)]) = -1 := by
  ext x y
  have hxy : x = y := funext fun s ↦ False.elim (fin2_ne01_false s)
  subst hxy
  rw [wedgeOp_apply, Matrix.neg_apply, Matrix.one_apply_eq, Fintype.card_fin, Nat.cast_ofNat]
  simp [multiOp_apply, Fin.prod_univ_two, Complex.I_mul_I]
  norm_num

private lemma homTensorEnumA_empty_smul_one (op : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (c₁ c₂ : ℂ)
    (e0 e1 : ↥(({0, 1} : Finset (Fin 2)).subtype fun s : Fin 2 ↦ s ≠ 0 ∧ s ≠ 1) →
      Fin 2 × Fin 2) :
    homTensorEnumA op (0, 0)
        (({0, 1} : Finset (Fin 2)).subtype fun s : Fin 2 ↦ s ≠ 0 ∧ s ≠ 1)
        (c₁ • (1 : Matrix ({s : Fin 2 // s ≠ 0 ∧ s ≠ 1} → Fin 2) _ ℂ)) (c₂ • 1) e0 e1 =
      MvPolynomial.C (c₁ * c₂) := by
  have hnotK :
      ∀ s : {s : {s : Fin 2 // s ≠ 0 ∧ s ≠ 1} //
        s ∉ ({0, 1} : Finset (Fin 2)).subtype fun s : Fin 2 ↦ s ≠ 0 ∧ s ≠ 1}, False :=
    fun s ↦ fin2_ne01_false s.1
  rw [homTensorEnumA_apply, sum_of_false_dom hnotK]
  have hcard1 :
      Fintype.card {s : {s : Fin 2 // s ≠ 0 ∧ s ≠ 1} //
        s ∉ ({0, 1} : Finset (Fin 2)).subtype fun s : Fin 2 ↦ s ≠ 0 ∧ s ≠ 1} = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨hnotK⟩
  have hwt (f : {s : {s : Fin 2 // s ≠ 0 ∧ s ≠ 1} //
      s ∉ ({0, 1} : Finset (Fin 2)).subtype fun s : Fin 2 ↦ s ≠ 0 ∧ s ≠ 1} → Fin 2 × Fin 2) :
      opWeight (0, 0) f = 0 := by
    rw [opWeight_eq_zero_iff]
    funext s; exact False.elim (hnotK s)
  have htr (e : ↥(({0, 1} : Finset (Fin 2)).subtype fun s : Fin 2 ↦ s ≠ 0 ∧ s ≠ 1) →
      Fin 2 × Fin 2)
      (f : {s : {s : Fin 2 // s ≠ 0 ∧ s ≠ 1} //
        s ∉ ({0, 1} : Finset (Fin 2)).subtype fun s : Fin 2 ↦ s ≠ 0 ∧ s ≠ 1} →
        Fin 2 × Fin 2) :
      (multiOp op (legsInsert (({0, 1} : Finset (Fin 2)).subtype fun s : Fin 2 ↦ s ≠ 0 ∧ s ≠ 1)
        e f)).trace = 1 := by
    rw [multiOp_def, Matrix.trace_piKronecker]
    exact Finset.prod_eq_one fun s _ ↦ False.elim (fin2_ne01_false s)
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_one,
    Matrix.trace_conjTranspose]
  rw [hcard1, hwt _, htr e0 _, htr e1 _]
  simp

private lemma legsInsert_01_twoLegsInsert {hj : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))}
    {hk : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2))} (g : Fin 2 × Fin 2)
    (e : {s : ↥({0, 1} : Finset (Fin 2)) // s ≠ ⟨0, hj⟩ ∧ s ≠ ⟨1, hk⟩} → Fin 2 × Fin 2)
    (f : {s : Fin 2 // s ∉ ({0, 1} : Finset (Fin 2))} → Fin 2 × Fin 2) :
    legsInsert ({0, 1} : Finset (Fin 2)) (twoLegsInsert ⟨0, hj⟩ ⟨1, hk⟩ g g e) f =
      fun _ ↦ g := by
  funext s; fin_cases s <;> simp

/-- Counterexample to the unscaled Theorem 7.1 (`\label{theorem:enumerator-trace}`, `L938`) for
the real conjugation-closed basis `pauliFinTwoOp` (`(op e).map star = op e`), showing the missing
`q ^ 4 = 16` scalar factor. -/
theorem not_enumTracePure_pauliFinTwoOp_unscaled :
    ∃ (J : Finset (Fin 2)) (hj : (0 : Fin 2) ∈ J) (hk : (1 : Fin 2) ∈ J)
      (M₁ M₂ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ),
      M₁.IsHermitian ∧ M₂.IsHermitian ∧
        enumTracePure (id : Fin 2 × Fin 2 → Fin 2 × Fin 2) ⟨0, hj⟩ ⟨1, hk⟩
            (homTensorEnumA pauliFinTwoOp (0, 0) J M₁ M₂) ≠
          (homTensorEnumA pauliFinTwoOp (0, 0) (J.subtype fun s : Fin 2 ↦ s ≠ 0 ∧ s ≠ 1)
            (wedgeOp 0 1 M₁) (wedgeOp 0 1 M₂)).reindex
            (traceLegsArrowEquiv (Fin 2 × Fin 2) J hj hk)
            (traceLegsArrowEquiv (Fin 2 × Fin 2) J hj hk) := by
  have hj : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
  have hk : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
  refine ⟨{0, 1}, hj, hk, 1, 1, Matrix.isHermitian_one, Matrix.isHermitian_one, fun hEq ↦ ?_⟩
  rw [enumTracePure_homTensorEnumA_pauliFinTwoOp {0, 1} hj hk (by decide)] at hEq
  have hEntry := congr_fun₂ hEq (emptySubLeg01 hj hk) (emptySubLeg01 hj hk)
  simp only [Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Algebra.smul_def,
    MvPolynomial.algebraMap_eq, wedgeOp_zero_one_one] at hEntry
  have h1 := homTensorEnumA_empty_smul_one pauliFinTwoOp 1 1
    ((traceLegsArrowEquiv (Fin 2 × Fin 2) {0, 1} hj hk).symm (emptySubLeg01 hj hk))
    ((traceLegsArrowEquiv (Fin 2 × Fin 2) {0, 1} hj hk).symm (emptySubLeg01 hj hk))
  simp only [one_smul, mul_one] at h1
  rw [h1] at hEntry
  have hC := congrArg (MvPolynomial.eval 0) hEntry
  simp at hC
  norm_num at hC

/-- Counterexample to the unscaled Theorem 7.1 (`L938`) instantiated on `qubitPauliMat`. -/
theorem not_enumTracePure_qubitPauliMat_unscaled :
    ∃ (J : Finset (Fin 2)) (hj : (0 : Fin 2) ∈ J) (hk : (1 : Fin 2) ∈ J)
      (M₁ M₂ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ),
      M₁.IsHermitian ∧ M₂.IsHermitian ∧
        enumTracePure (id : Fin 2 × Fin 2 → Fin 2 × Fin 2) ⟨0, hj⟩ ⟨1, hk⟩
            (homTensorEnumA qubitPauliMat (0, 0) J M₁ M₂) ≠
          (homTensorEnumA qubitPauliMat (0, 0) (J.subtype fun s : Fin 2 ↦ s ≠ 0 ∧ s ≠ 1)
            (wedgeOp 0 1 M₁) (wedgeOp 0 1 M₂)).reindex
            (traceLegsArrowEquiv (Fin 2 × Fin 2) J hj hk)
            (traceLegsArrowEquiv (Fin 2 × Fin 2) J hj hk) := by
  have hj : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
  have hk : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
  let I₂ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := 1
  refine ⟨{0, 1}, hj, hk, I₂, I₂, Matrix.isHermitian_one, Matrix.isHermitian_one, fun hEq ↦ ?_⟩
  have hPureEq :
      enumTracePure (id : Fin 2 × Fin 2 → Fin 2 × Fin 2) ⟨0, hj⟩ ⟨1, hk⟩
          (homTensorEnumA qubitPauliMat (0, 0) ({0, 1} : Finset (Fin 2)) I₂ I₂) =
        enumTrace (id : Fin 2 × Fin 2 → Fin 2 × Fin 2)
          (fun p : Fin 2 × Fin 2 ↦ if p = (1, 1) then (-1 : ℂ) else 1) ⟨0, hj⟩ ⟨1, hk⟩
          (homTensorEnumA qubitPauliMat (0, 0) ({0, 1} : Finset (Fin 2)) I₂ I₂) := by
    refine Matrix.ext fun e0 e1 ↦ ?_
    simp only [enumTracePure_apply, enumTrace_apply, id_eq]
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun g' _ ↦ ?_
    rw [homTensorEnumA_apply, sum_of_false_dom fin2_not_mem01_false,
      legsInsert_01_twoLegsInsert, legsInsert_01_twoLegsInsert]
    by_cases hg : g = (1, 1) <;> by_cases hg' : g' = (1, 1)
    · have htr : ((multiOp qubitPauliMat (fun _ : Fin 2 ↦ g))ᴴ * I₂).trace = 0 := by
        rw [show I₂ = 1 from rfl, Matrix.mul_one, Matrix.trace_conjTranspose, multiOp_def,
          Matrix.trace_piKronecker, Fin.prod_univ_two, hg, qubitPauliMat_trace]
        simp
      simp [htr]
    · have htr : ((multiOp qubitPauliMat (fun _ : Fin 2 ↦ g))ᴴ * I₂).trace = 0 := by
        rw [show I₂ = 1 from rfl, Matrix.mul_one, Matrix.trace_conjTranspose, multiOp_def,
          Matrix.trace_piKronecker, Fin.prod_univ_two, hg, qubitPauliMat_trace]
        simp
      simp [htr]
    · have htr' : (multiOp qubitPauliMat (fun _ : Fin 2 ↦ g') * I₂).trace = 0 := by
        rw [show I₂ = 1 from rfl, Matrix.mul_one, multiOp_def, Matrix.trace_piKronecker,
          Fin.prod_univ_two, hg', qubitPauliMat_trace]
        simp
      simp [htr']
    · simp [hg, hg']
  rw [hPureEq, enumTrace_homTensorEnumA_qubitPauliMat {0, 1} hj hk (by decide)] at hEq
  have hEntry := congr_fun₂ hEq (emptySubLeg01 hj hk) (emptySubLeg01 hj hk)
  simp only [Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Algebra.smul_def,
    MvPolynomial.algebraMap_eq, show I₂ = 1 from rfl, wedgeOp_zero_one_one] at hEntry
  have h1 := homTensorEnumA_empty_smul_one qubitPauliMat 1 1
    ((traceLegsArrowEquiv (Fin 2 × Fin 2) {0, 1} hj hk).symm (emptySubLeg01 hj hk))
    ((traceLegsArrowEquiv (Fin 2 × Fin 2) {0, 1} hj hk).symm (emptySubLeg01 hj hk))
  simp only [one_smul, mul_one] at h1
  rw [h1] at hEntry
  have hC := congrArg (MvPolynomial.eval 0) hEntry
  simp at hC
  norm_num at hC

/-- Witness that entrywise complex conjugation `E ↦ E*` does not fix `qubitPauliMat (1, 1)` (`Y`),
contradicting lines 925, 933, and 979 when applied to the Hermitian qubit Pauli basis. -/
theorem qubitPauliMat_one_one_map_star_ne :
    (qubitPauliMat (1, 1)).map star ≠ qubitPauliMat (1, 1) := by
  rw [qubitPauliMat_map_star]
  simp only [↓reduceIte]
  intro h
  have h01 := congr_fun₂ h 0 1
  simp only [Matrix.neg_apply, qubitPauliMat_one_one, pauliYMat_apply_zero_one, neg_neg] at h01
  have h2 : (2 : ℂ) * Complex.I = 0 := by
    calc (2 : ℂ) * Complex.I = Complex.I - (-Complex.I) := by ring
      _ = 0 := sub_eq_zero.mpr h01
  exact Complex.I_ne_zero ((mul_eq_zero.mp h2).resolve_left (by norm_num))

/-- Counterexample showing that even after dividing by `q ^ 4 = 16`, the phase-free enumerator
trace `enumTracePure` fails Theorem 7.1 for `qubitPauliMat` because `Y* = -Y`. -/
theorem not_enumTracePure_qubitPauliMat_phaseFree :
    ∃ (J : Finset (Fin 2)) (hj : (0 : Fin 2) ∈ J) (hk : (1 : Fin 2) ∈ J)
      (M₁ M₂ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ),
      M₁.IsHermitian ∧ M₂.IsHermitian ∧
        ((2 : ℂ) ^ 4)⁻¹ •
            enumTracePure (id : Fin 2 × Fin 2 → Fin 2 × Fin 2) ⟨0, hj⟩ ⟨1, hk⟩
              (homTensorEnumA qubitPauliMat (0, 0) J M₁ M₂) ≠
          (homTensorEnumA qubitPauliMat (0, 0) (J.subtype fun s : Fin 2 ↦ s ≠ 0 ∧ s ≠ 1)
            (wedgeOp 0 1 M₁) (wedgeOp 0 1 M₂)).reindex
            (traceLegsArrowEquiv (Fin 2 × Fin 2) J hj hk)
            (traceLegsArrowEquiv (Fin 2 × Fin 2) J hj hk) := by
  have hj : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
  have hk : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
  let M₁ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := multiOp qubitPauliMat ![(1, 1), (1, 1)]
  let M₂ : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := 1
  have hM₁ : M₁.IsHermitian := by
    change M₁ᴴ = M₁
    simp only [M₁, multiOp_conjTranspose, qubitPauliMat_conjTranspose, ← multiOp_def]
  refine ⟨{0, 1}, hj, hk, M₁, M₂, hM₁, Matrix.isHermitian_one, fun hEq ↦ ?_⟩
  have hPure :
      enumTracePure (id : Fin 2 × Fin 2 → Fin 2 × Fin 2) ⟨0, hj⟩ ⟨1, hk⟩
          (homTensorEnumA qubitPauliMat (0, 0) ({0, 1} : Finset (Fin 2)) M₁ M₂) =
        -(enumTrace (id : Fin 2 × Fin 2 → Fin 2 × Fin 2)
          (fun p : Fin 2 × Fin 2 ↦ if p = (1, 1) then (-1 : ℂ) else 1) ⟨0, hj⟩ ⟨1, hk⟩
          (homTensorEnumA qubitPauliMat (0, 0) ({0, 1} : Finset (Fin 2)) M₁ M₂)) := by
    refine Matrix.ext fun e0 e1 ↦ ?_
    simp only [enumTracePure_apply, enumTrace_apply, Matrix.neg_apply, ← Finset.sum_neg_distrib,
      id_eq]
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun g' _ ↦ ?_
    rw [homTensorEnumA_apply, sum_of_false_dom fin2_not_mem01_false,
      legsInsert_01_twoLegsInsert, legsInsert_01_twoLegsInsert]
    have htr1 (hg : g ≠ (1, 1)) :
        ((multiOp qubitPauliMat (fun _ : Fin 2 ↦ g))ᴴ * M₁).trace = 0 := by
      dsimp only [M₁]
      rw [multiOp_conjTranspose, multiOp_def, Matrix.piKronecker_mul,
        Matrix.trace_piKronecker, Fin.prod_univ_two]
      have h0 : ((qubitPauliMat g)ᴴ * qubitPauliMat (1, 1)).trace = 0 :=
        isUnitaryBasis_qubitPauliMat.trace_conjTranspose_mul_ne hg
      simp only [Fin.isValue, Matrix.cons_val_zero, h0, zero_mul]
    by_cases hg : g = (1, 1) <;> by_cases hg' : g' = (1, 1)
    · have htr2 : (multiOp qubitPauliMat (fun _ : Fin 2 ↦ g') * M₂).trace = 0 := by
        dsimp only [M₂]
        rw [Matrix.mul_one, multiOp_def, Matrix.trace_piKronecker, Fin.prod_univ_two, hg',
          qubitPauliMat_trace]
        simp
      simp [htr2]
    · simp only [hg, hg', ↓reduceIte, star_neg, star_one, mul_one, neg_smul, neg_neg, one_smul]
    · simp [htr1 hg]
    · simp [htr1 hg]
  rw [hPure, enumTrace_homTensorEnumA_qubitPauliMat {0, 1} hj hk (by decide), smul_neg,
    smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at hEq
  have hEntry := congr_fun₂ hEq (emptySubLeg01 hj hk) (emptySubLeg01 hj hk)
  have hneg :
      (-1 : Matrix ({s : Fin 2 // s ≠ 0 ∧ s ≠ 1} → Fin 2)
        ({s : Fin 2 // s ≠ 0 ∧ s ≠ 1} → Fin 2) ℂ) = (-1 : ℂ) • 1 :=
    (neg_one_smul ℂ (1 : Matrix _ _ ℂ)).symm
  simp only [Matrix.neg_apply, Matrix.reindex_apply, Matrix.submatrix_apply, M₁, M₂,
    wedgeOp_zero_one_YY, wedgeOp_zero_one_one, hneg] at hEntry
  have hNeg := homTensorEnumA_empty_smul_one qubitPauliMat (-1 : ℂ) 1
    ((traceLegsArrowEquiv (Fin 2 × Fin 2) {0, 1} hj hk).symm (emptySubLeg01 hj hk))
    ((traceLegsArrowEquiv (Fin 2 × Fin 2) {0, 1} hj hk).symm (emptySubLeg01 hj hk))
  simp only [one_smul, mul_one] at hNeg
  rw [hNeg] at hEntry
  have hC := congrArg (MvPolynomial.eval 0) hEntry
  simp at hC
  norm_num at hC

end TensorNetworkErrata

end Papers.arxiv_2211_02756
