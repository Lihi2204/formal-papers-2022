module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Majee, Amit Maji, "Wold-type
   decomposition for Un-twisted contractions", arXiv:2207.02115,
   https://arxiv.org/abs/2207.02115, DOI: https://doi.org/10.1016/j.jmaa.2023.127148. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_02115.TwistedTuple

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.HilbertSum

/-!
# Iterated Twist Algebra, Defect Commutation, and Kernel Reduction (`arXiv:2207.02115`, §3)

Formalization of Remark 3.2 (lines 544–553), Lemma 3.3 (`\label{commuting operators-cor1}`,
lines 558–587), and the wandering-kernel reduction identities (lines 994–995, 1035–1037) of
Satyabrata Majee and Amit Maji, *Wold-type decomposition for $\mathcal{U}_n$-twisted
contractions* (`arXiv:2207.02115`), under standard Lean axioms:

1. **Automatic twist commutation for isometries vs failure for contractions**:
   `isTwistedIsometryWith_of_adjoint_comm`, `isDoublyTwistedIsometry_of_adjoint_comm`, and
   `exists_contraction_adjoint_twist_not_isTwistedContraction`.
2. **Iterated twist algebra, defect-power commutation, and kernel reduction**:
   `IsTwistedTupleWith.adjoint_comm_twist`, `IsTwistedTupleWith.comp_pow`,
   `IsTwistedTupleWith.adjoint_comp_pow`, `IsTwistedTupleWith.comp_adjoint_pow`,
   `IsTwistedTupleWith.adjoint_comp_adjoint_pow`, `twistedContraction_commute_pow_adjoint` (and
   `IsTwistedTuple` generalizations), and reduction and surjectivity of `U i j` and `T j` on
   `ker (T k)†`.

## Main declarations

* `Papers.«arxiv-2207.02115».isTwistedIsometryWith_of_adjoint_comm`,
  `Papers.«arxiv-2207.02115».isDoublyTwistedIsometry_of_adjoint_comm`,
  `Papers.«arxiv-2207.02115».exists_contraction_adjoint_twist_not_isTwistedContraction`.
* `Papers.«arxiv-2207.02115».IsTwistedTupleWith.comp_pow`,
  `Papers.«arxiv-2207.02115».IsTwistedTuple.commute_pow_comp_adjoint_pow`,
  `Papers.«arxiv-2207.02115».IsTwistedTuple.commute_adjoint_pow_comp_pow`,
  `Papers.«arxiv-2207.02115».twistedContraction_commute_pow_adjoint`.
* `Papers.«arxiv-2207.02115».IsTwistedTupleWith.isReducing_ker_adjoint_twist`,
  `Papers.«arxiv-2207.02115».IsTwistedTupleWith.map_twist_ker_adjoint`,
  `Papers.«arxiv-2207.02115».IsTwistedTuple.isReducing_ker_adjoint`.

## Source correspondence

Corresponds to `main.tex` (Section 3, lines 544–587, 994–995,
1035–1037):
* Remark 3.2 (lines 544–553): `isTwistedIsometryWith_of_adjoint_comm`,
  `isDoublyTwistedIsometry_of_adjoint_comm`,
  `exists_contraction_adjoint_twist_not_isTwistedContraction`.
* `\label{commuting operators-cor1}` (Lemma 3.3, lines 558–587):
  `IsTwistedTupleWith.comp_pow`, `IsTwistedTupleWith.adjoint_comp_pow`,
  `IsTwistedTupleWith.comp_adjoint_pow`, `IsTwistedTupleWith.adjoint_comp_adjoint_pow`,
  `IsTwistedTuple.commute_pow_comp_adjoint_pow`, `IsTwistedTuple.commute_adjoint_pow_comp_pow`,
  `IsTwistedTuple.adjoint_commute_pow_comp_adjoint_pow`,
  `IsTwistedTuple.adjoint_commute_adjoint_pow_comp_pow`,
  `twistedContraction_commute_pow_adjoint`.
* Wandering-kernel reduction (lines 994–995, 1035–1037):
  `IsTwistedTupleWith.isReducing_ker_adjoint_twist`,
  `IsTwistedTupleWith.map_twist_ker_adjoint`, `IsTwistedTuple.isReducing_ker_adjoint`.
-/

public section

namespace Papers.arxiv_2207_02115

open ContinuousLinearMap OperatorDilation
open scoped InnerProduct InnerProductSpace

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma one_comp_eq (A : H →L[ℂ] H) : (1 : H →L[ℂ] H) ∘L A = A := one_mul A

omit [CompleteSpace H] in
private lemma comp_one_eq (A : H →L[ℂ] H) : A ∘L (1 : H →L[ℂ] H) = A := mul_one A

private lemma adjoint_one_eq : (1 : H →L[ℂ] H)† = 1 := star_one (H →L[ℂ] H)

private lemma commute_adjoint_left_of_unitary {A B : H →L[ℂ] H}
    (hA : A ∈ unitary (H →L[ℂ] H)) (h : Commute A B) : Commute (A†) B := by
  obtain ⟨hA₁, hA₂⟩ := Unitary.mem_iff.mp hA
  rw [star_eq_adjoint] at hA₁ hA₂
  change A† * B = B * A†
  calc A† * B = A† * B * (A * A†) := by rw [hA₂, mul_one]
    _ = A† * (B * A) * A† := by simp only [mul_assoc]
    _ = (A† * A) * B * A† := by rw [← h.eq]; simp only [mul_assoc]
    _ = B * A† := by rw [hA₁, one_mul]

private lemma commute_adjoint_right_of_unitary {A B : H →L[ℂ] H}
    (hB : B ∈ unitary (H →L[ℂ] H)) (h : Commute A B) : Commute A (B†) :=
  (commute_adjoint_left_of_unitary hB h.symm).symm

private lemma eq_zero_of_adjoint_comp_self_eq_zero {D : H →L[ℂ] H} (hD : D† ∘L D = 0) : D = 0 := by
  ext x
  have hx : ⟪(D† ∘L D) x, x⟫_ℂ = 0 := by rw [hD]; simp
  rw [comp_apply, adjoint_inner_left] at hx
  simpa using inner_self_eq_zero.mp hx

omit [CompleteSpace H] in
private lemma twist_comp_pow {A B W : H →L[ℂ] H}
    (hAB : A ∘L B = W ∘L B ∘L A) (hBW : B ∘L W = W ∘L B) (m : ℕ) :
    A ∘L (B ^ m) = (W ^ m) ∘L (B ^ m) ∘L A := by
  induction m with
  | zero => rw [pow_zero, pow_zero, comp_one_eq, one_comp_eq, one_comp_eq]
  | succ k ih =>
    have hBWk : B ∘L (W ^ k) = (W ^ k) ∘L B := (show Commute B W from hBW).pow_right k
    calc A ∘L (B ^ (k + 1)) = (A ∘L B) ∘L (B ^ k) := by
          rw [pow_succ', ContinuousLinearMap.mul_def, comp_assoc]
      _ = W ∘L B ∘L (A ∘L (B ^ k)) := by rw [hAB, comp_assoc, comp_assoc]
      _ = W ∘L (B ∘L (W ^ k)) ∘L (B ^ k) ∘L A := by rw [ih]; simp only [comp_assoc]
      _ = (W ^ (k + 1)) ∘L (B ^ (k + 1)) ∘L A := by
          rw [hBWk, pow_succ' W, pow_succ' B, ContinuousLinearMap.mul_def,
            ContinuousLinearMap.mul_def]; simp only [comp_assoc]

end Helpers

/-! ### 3. Automatic Twist Commutation for Isometries vs Failure for Contractions -/

section AutomaticIsometryTwist

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For an `n`-tuple of isometries `T` and a unitary twist `U`, the adjoint-twist relation
`(T i)† ∘L T j = (U i j)† ∘L T j ∘L (T i)†` and unitary commutation `T k ∘L U i j = U i j ∘L T k`
automatically imply `T i ∘L T j = U i j ∘L T j ∘L T i` and hence `IsTwistedIsometryWith U T`. -/
theorem isTwistedIsometryWith_of_adjoint_comm {n : ℕ} {U : Fin n → Fin n → H →L[ℂ] H}
    {T : Fin n → H →L[ℂ] H} (hiso : ∀ i, Isometry (T i)) (hU : IsUnitaryTwist U)
    (hadj : ∀ i j, i ≠ j → (T i)† ∘L T j = (U i j)† ∘L T j ∘L (T i)†)
    (hcomm : ∀ i j k, i ≠ j → T k ∘L U i j = U i j ∘L T k) :
    IsTwistedIsometryWith U T := by
  refine ⟨hiso, hU, fun i j hij ↦ ?_, hadj, hcomm⟩
  have hi : (T i)† ∘L T i = 1 := (isometry_iff_adjoint_comp_self (T i)).mp (hiso i)
  have hj : (T j)† ∘L T j = 1 := (isometry_iff_adjoint_comp_self (T j)).mp (hiso j)
  have hTi_U : (T i)† ∘L U i j = U i j ∘L (T i)† := by
    have h1 := hcomm j i i hij.symm
    rw [hU.swap_eq_adjoint hij] at h1
    simpa [adjoint_comp, adjoint_adjoint] using (congrArg adjoint h1).symm
  set A : H →L[ℂ] H := T i ∘L T j
  set B : H →L[ℂ] H := U i j ∘L T j ∘L T i
  have hAA : A† ∘L A = 1 := by
    dsimp only [A]
    calc (T i ∘L T j)† ∘L (T i ∘L T j) = (T j)† ∘L ((T i)† ∘L T i) ∘L T j := by
          rw [adjoint_comp]; simp only [comp_assoc]
      _ = 1 := by rw [hi, one_comp_eq, hj]
  have hBB : B† ∘L B = 1 := by
    dsimp only [B]
    calc (U i j ∘L T j ∘L T i)† ∘L (U i j ∘L T j ∘L T i)
        = (T i)† ∘L (T j)† ∘L ((U i j)† ∘L U i j) ∘L T j ∘L T i := by
          simp only [adjoint_comp, comp_assoc]
      _ = (T i)† ∘L ((T j)† ∘L T j) ∘L T i := by
          rw [hU.adjoint_comp_self hij, one_comp_eq]; simp only [comp_assoc]
      _ = 1 := by rw [hj, one_comp_eq, hi]
  have hAB : A† ∘L B = 1 := by
    dsimp only [A, B]
    calc (T i ∘L T j)† ∘L (U i j ∘L T j ∘L T i)
        = (T j)† ∘L ((T i)† ∘L U i j) ∘L T j ∘L T i := by
          rw [adjoint_comp]; simp only [comp_assoc]
      _ = (T j)† ∘L U i j ∘L ((T i)† ∘L T j) ∘L T i := by rw [hTi_U]; simp only [comp_assoc]
      _ = (T j)† ∘L (U i j ∘L (U i j)†) ∘L T j ∘L ((T i)† ∘L T i) := by
          rw [hadj i j hij]; simp only [comp_assoc]
      _ = 1 := by rw [hU.comp_adjoint_self hij, hi, one_comp_eq, comp_one_eq, hj]
  have hBA : B† ∘L A = 1 := by
    have h1 := congrArg adjoint hAB
    rwa [adjoint_comp, adjoint_adjoint, adjoint_one_eq] at h1
  have hD : (A - B)† ∘L (A - B) = 0 := by
    rw [map_sub, sub_comp, comp_sub, comp_sub, hAA, hAB, hBA, hBB]; simp
  exact sub_eq_zero.mp (eq_zero_of_adjoint_comp_self_eq_zero hD)

/-- Pair specialization: for two isometries `T₁, T₂` commuting with a unitary `U`, the single
adjoint relation `T₁† ∘L T₂ = U† ∘L T₂ ∘L T₁†` implies `IsDoublyTwistedIsometry T₁ T₂`. -/
theorem isDoublyTwistedIsometry_of_adjoint_comm {U T₁ T₂ : H →L[ℂ] H}
    (hiso₁ : Isometry T₁) (hiso₂ : Isometry T₂) (hU : U ∈ unitary (H →L[ℂ] H))
    (hadj : T₁† ∘L T₂ = U† ∘L T₂ ∘L T₁†) (hcomm₁ : T₁ ∘L U = U ∘L T₁)
    (hcomm₂ : T₂ ∘L U = U ∘L T₂) : IsDoublyTwistedIsometry T₁ T₂ := by
  have hadj21 : T₂† ∘L T₁ = U ∘L T₁ ∘L T₂† := by
    have hc₂_adj : T₂† ∘L U = U ∘L T₂† := by
      have hU' : T₂ ∘L U† = U† ∘L T₂ := commute_adjoint_right_of_unitary hU hcomm₂
      simpa [adjoint_comp, adjoint_adjoint] using (congrArg adjoint hU').symm
    have hadj' := congrArg adjoint hadj
    simp only [adjoint_comp, adjoint_adjoint] at hadj'
    calc T₂† ∘L T₁ = (T₁ ∘L T₂†) ∘L U := hadj'
      _ = (T₁ ∘L U) ∘L T₂† := by rw [comp_assoc, hc₂_adj, comp_assoc]
      _ = U ∘L T₁ ∘L T₂† := by rw [hcomm₁, comp_assoc]
  have hc₁_U : T₁ ∘L U† = U† ∘L T₁ := commute_adjoint_right_of_unitary hU hcomm₁
  have hc₂_U : T₂ ∘L U† = U† ∘L T₂ := commute_adjoint_right_of_unitary hU hcomm₂
  have hpair : IsTwistedIsometryWith (pairUnitaryTwist U) ![T₁, T₂] :=
    isTwistedIsometryWith_of_adjoint_comm
      (Fin.forall_fin_two.mpr ⟨hiso₁, hiso₂⟩)
      (isUnitaryTwist_pairUnitaryTwist_iff.mpr hU)
      (fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · simpa using hadj
        · simpa using hadj21
        · exact absurd rfl hij)
      (fun i j k hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · fin_cases k
          · simpa using hcomm₁
          · simpa using hcomm₂
        · fin_cases k
          · simpa using hc₁_U
          · simpa using hc₂_U
        · exact absurd rfl hij)
  exact isTwistedIsometry_fin_two_iff.mp ⟨hpair.1, pairUnitaryTwist U, hpair.2⟩

/-- For every `n ≥ 2`, there exist a complex Hilbert space `H` (namely `EuclideanSpace ℂ (Fin 2)`),
an `n`-tuple of contractions `T : Fin n → H →L[ℂ] H`, and a unitary twist `U` satisfying
`(T i)† ∘L T j = (U i j)† ∘L T j ∘L (T i)†` and `T k ∘L U i j = U i j ∘L T k` for all `i ≠ j` and
all `k`, such that `T i ∘L T j ≠ U i j ∘L T j ∘L T i` for some `i ≠ j` (and in fact `T` is not a
$\mathcal{U}_n$-twisted contraction with respect to any twist). -/
theorem exists_contraction_adjoint_twist_not_isTwistedContraction {n : ℕ} (hn : 2 ≤ n) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (T : Fin n → H →L[ℂ] H) (U : Fin n → Fin n → H →L[ℂ] H),
      (∀ i, ‖T i‖ ≤ 1) ∧ IsUnitaryTwist U ∧
        (∀ i j, i ≠ j → (T i)† ∘L T j = (U i j)† ∘L T j ∘L (T i)†) ∧
        (∀ i j k, i ≠ j → T k ∘L U i j = U i j ∘L T k) ∧
        (∃ i j, i ≠ j ∧ T i ∘L T j ≠ U i j ∘L T j ∘L T i) ∧
        ¬ IsTwistedContraction T := by
  let E := EuclideanSpace ℂ (Fin 2)
  let b : OrthonormalBasis (Fin 2) ℂ E := EuclideanSpace.basisFun (Fin 2) ℂ
  let A : E →L[ℂ] E := InnerProductSpace.rankOne ℂ (b 0) (b 1)
  let B : E →L[ℂ] E := InnerProductSpace.rankOne ℂ (b 1) (b 0)
  let T : Fin n → E →L[ℂ] E := fun i ↦ if i.val = 0 then A else if i.val = 1 then B else 0
  let U : Fin n → Fin n → E →L[ℂ] E := constPairTwist n (-1 : E →L[ℂ] E)
  have hneg_unit : (-1 : E →L[ℂ] E) ∈ unitary (E →L[ℂ] E) := by
    rw [Unitary.mem_iff, star_neg, star_one, neg_mul_neg, one_mul]; exact ⟨rfl, rfl⟩
  have hBB : B ∘L B = 0 := by
    simp [B, InnerProductSpace.rankOne_comp_rankOne, b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)]
  have hAA : A ∘L A = 0 := by
    simp [A, InnerProductSpace.rankOne_comp_rankOne, b.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)]
  have hadj_zero : ∀ i j : Fin n, i ≠ j → (T i)† ∘L T j = 0 ∧ T j ∘L (T i)† = 0 := by
    intro i j hij
    have hval : i.val ≠ j.val := Fin.val_ne_of_ne hij
    rcases eq_or_ne i.val 0 with hi0 | hi0
    · have hTi : T i = A := by simp [T, hi0]
      rcases eq_or_ne j.val 0 with hj0 | hj0
      · exact absurd (hi0.trans hj0.symm) hval
      · rcases eq_or_ne j.val 1 with hj1 | hj1
        · have hTj : T j = B := by simp [T, hj1]
          rw [hTi, hTj]; exact ⟨by simpa [A, B] using hBB, by simpa [A, B] using hBB⟩
        · have hTj : T j = 0 := by simp [T, hj0, hj1]
          rw [hTi, hTj]; simp
    · rcases eq_or_ne i.val 1 with hi1 | hi1
      · have hTi : T i = B := by simp [T, hi1]
        rcases eq_or_ne j.val 0 with hj0 | hj0
        · have hTj : T j = A := by simp [T, hj0]
          rw [hTi, hTj]; exact ⟨by simpa [A, B] using hAA, by simpa [A, B] using hAA⟩
        · rcases eq_or_ne j.val 1 with hj1 | hj1
          · exact absurd (hi1.trans hj1.symm) hval
          · have hTj : T j = 0 := by simp [T, hj0, hj1]
            rw [hTi, hTj]; simp
      · have hTi : T i = 0 := by simp [T, hi0, hi1]
        rw [hTi]; simp
  have hno_twist : ∀ W : E →L[ℂ] E, T ⟨0, by omega⟩ ∘L T ⟨1, by omega⟩ ≠
      W ∘L T ⟨1, by omega⟩ ∘L T ⟨0, by omega⟩ := by
    intro W heq
    have heval := DFunLike.congr_fun heq (b 0)
    have hTi0 : T ⟨0, by omega⟩ = A := by simp [T]
    have hTi1 : T ⟨1, by omega⟩ = B := by simp [T]
    have hB0 : B (b 0) = b 1 := by simp [B]
    have hA1 : A (b 1) = b 0 := by simp [A]
    have hA0 : A (b 0) = 0 := by simp [A, b.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)]
    rw [hTi0, hTi1, comp_apply, comp_apply, comp_apply, hB0, hA1, hA0, B.map_zero,
      W.map_zero] at heval
    have hb0 : ‖b 0‖ = 1 := b.norm_eq_one 0
    rw [heval, norm_zero] at hb0
    exact one_ne_zero hb0.symm
  have hi01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h ↦
    Nat.zero_ne_one (congrArg Fin.val h)
  refine ⟨E, inferInstance, inferInstance, inferInstance, T, U, fun i ↦ ?_,
    isUnitaryTwist_constPairTwist hneg_unit, fun i j hij ↦ ?_, fun i j k _ ↦ ?_,
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, hi01, hno_twist _⟩,
    fun ⟨_, W, _, hW, _, _⟩ ↦ hno_twist (W _ _) (hW _ _ hi01)⟩
  · dsimp only [T]; split_ifs <;> simp [A, B]
  · rw [(hadj_zero i j hij).1, (hadj_zero i j hij).2, comp_zero]
  · dsimp only [U]; rw [constPairTwist_def]
    have hneg_adj : (-1 : E →L[ℂ] E)† = -1 := by rw [← star_eq_adjoint, star_neg, star_one]
    split_ifs
    · ext x; simp
    · rw [hneg_adj]; ext x; simp
    · ext x; simp

end AutomaticIsometryTwist

/-! ### 4. Iterated Twist Identities, Defect-Power Commutation, and Kernel Reduction -/

section IteratedTwistAndCommutation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every `(T k)†` commutes with every off-diagonal twist entry `U i j` (`i ≠ j`). -/
theorem IsTwistedTupleWith.adjoint_comm_twist {n : ℕ} {U : Fin n → Fin n → H →L[ℂ] H}
    {T : Fin n → H →L[ℂ] H} (hT : IsTwistedTupleWith U T) {i j k : Fin n} (hij : i ≠ j) :
    (T k)† ∘L U i j = U i j ∘L (T k)† := by
  have h := hT.2.2.2 j i k hij.symm
  rw [hT.1.swap_eq_adjoint hij] at h
  simpa [adjoint_comp, adjoint_adjoint] using (congrArg adjoint h).symm

private lemma comm_twist_adjoint {n : ℕ} {U : Fin n → Fin n → H →L[ℂ] H}
    {T : Fin n → H →L[ℂ] H} (hT : IsTwistedTupleWith U T) {i j k : Fin n} (hij : i ≠ j) :
    T k ∘L (U i j)† = (U i j)† ∘L T k := by
  simpa [hT.1.swap_eq_adjoint hij] using hT.2.2.2 j i k hij.symm

private lemma adjoint_comm_twist_adjoint {n : ℕ} {U : Fin n → Fin n → H →L[ℂ] H}
    {T : Fin n → H →L[ℂ] H} (hT : IsTwistedTupleWith U T) {i j k : Fin n} (hij : i ≠ j) :
    (T k)† ∘L (U i j)† = (U i j)† ∘L (T k)† := by
  simpa [adjoint_comp] using (congrArg adjoint (hT.2.2.2 i j k hij)).symm

/-- Iterated twist relation `T i ∘L (T j ^ m) = (U i j ^ m) ∘L (T j ^ m) ∘L T i` for `i ≠ j`. -/
theorem IsTwistedTupleWith.comp_pow {n : ℕ} {U : Fin n → Fin n → H →L[ℂ] H}
    {T : Fin n → H →L[ℂ] H} (hT : IsTwistedTupleWith U T) {i j : Fin n} (hij : i ≠ j)
    (m : ℕ) : T i ∘L (T j ^ m) = (U i j ^ m) ∘L (T j ^ m) ∘L T i :=
  twist_comp_pow (hT.2.1 i j hij) (hT.2.2.2 i j j hij) m

/-- Iterated adjoint-left twist relation
`(T i)† ∘L (T j ^ m) = ((U i j)† ^ m) ∘L (T j ^ m) ∘L (T i)†` for `i ≠ j`. -/
theorem IsTwistedTupleWith.adjoint_comp_pow {n : ℕ} {U : Fin n → Fin n → H →L[ℂ] H}
    {T : Fin n → H →L[ℂ] H} (hT : IsTwistedTupleWith U T) {i j : Fin n} (hij : i ≠ j)
    (m : ℕ) : (T i)† ∘L (T j ^ m) = ((U i j)† ^ m) ∘L (T j ^ m) ∘L (T i)† :=
  twist_comp_pow (hT.2.2.1 i j hij) (comm_twist_adjoint hT hij) m

/-- Iterated adjoint-right twist relation
`T i ∘L ((T j)† ^ m) = ((U i j)† ^ m) ∘L ((T j)† ^ m) ∘L T i` for `i ≠ j`. -/
theorem IsTwistedTupleWith.comp_adjoint_pow {n : ℕ} {U : Fin n → Fin n → H →L[ℂ] H}
    {T : Fin n → H →L[ℂ] H} (hT : IsTwistedTupleWith U T) {i j : Fin n} (hij : i ≠ j)
    (m : ℕ) : T i ∘L ((T j)† ^ m) = ((U i j)† ^ m) ∘L ((T j)† ^ m) ∘L T i := by
  have h1 : T i ∘L (T j)† = (U i j)† ∘L (T j)† ∘L T i := by
    have hadj := hT.2.2.1 j i hij.symm
    rw [hT.1.swap_eq_adjoint hij, adjoint_adjoint] at hadj
    calc T i ∘L (T j)† = ((U i j)† ∘L U i j) ∘L (T i ∘L (T j)†) := by
          rw [hT.1.adjoint_comp_self hij, one_comp_eq]
      _ = (U i j)† ∘L (U i j ∘L T i ∘L (T j)†) := by simp only [comp_assoc]
      _ = (U i j)† ∘L (T j)† ∘L T i := by rw [← hadj]
  exact twist_comp_pow h1 (adjoint_comm_twist_adjoint hT hij) m

/-- Iterated double-adjoint twist relation
`(T i)† ∘L ((T j)† ^ m) = (U i j ^ m) ∘L ((T j)† ^ m) ∘L (T i)†` for `i ≠ j`. -/
theorem IsTwistedTupleWith.adjoint_comp_adjoint_pow {n : ℕ} {U : Fin n → Fin n → H →L[ℂ] H}
    {T : Fin n → H →L[ℂ] H} (hT : IsTwistedTupleWith U T) {i j : Fin n} (hij : i ≠ j)
    (m : ℕ) : (T i)† ∘L ((T j)† ^ m) = (U i j ^ m) ∘L ((T j)† ^ m) ∘L (T i)† := by
  have h1 : (T i)† ∘L (T j)† = U i j ∘L (T j)† ∘L (T i)† := by
    have hji := congrArg adjoint (hT.2.1 j i hij.symm)
    rw [hT.1.swap_eq_adjoint hij] at hji
    simp only [adjoint_comp, adjoint_adjoint] at hji
    calc (T i)† ∘L (T j)† = (T j)† ∘L ((T i)† ∘L U i j) := by rw [hji, comp_assoc]
      _ = ((T j)† ∘L U i j) ∘L (T i)† := by rw [hT.adjoint_comm_twist hij, comp_assoc]
      _ = U i j ∘L (T j)† ∘L (T i)† := by rw [hT.adjoint_comm_twist hij, comp_assoc]
  exact twist_comp_pow h1 (hT.adjoint_comm_twist hij) m

/-- For any $\mathcal{U}_n$-twisted tuple `T` and `i ≠ j`, `T i` commutes with
`(T j ^ m) ∘L ((T j)† ^ m)`. -/
theorem IsTwistedTuple.commute_pow_comp_adjoint_pow {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedTuple T) {i j : Fin n} (hij : i ≠ j) (m : ℕ) :
    Commute (T i) ((T j ^ m) ∘L ((T j)† ^ m)) := by
  obtain ⟨U, hU⟩ := hT
  have hTj_U : (T j ^ m) ∘L ((U i j)† ^ m) = ((U i j)† ^ m) ∘L (T j ^ m) :=
    (show Commute (T j) ((U i j)†) from comm_twist_adjoint hU hij).pow_pow m m
  change T i ∘L ((T j ^ m) ∘L ((T j)† ^ m)) = ((T j ^ m) ∘L ((T j)† ^ m)) ∘L T i
  calc T i ∘L ((T j ^ m) ∘L ((T j)† ^ m))
      = (U i j ^ m) ∘L (T j ^ m) ∘L (T i ∘L ((T j)† ^ m)) := by
        rw [← comp_assoc, hU.comp_pow hij m]; simp only [comp_assoc]
    _ = ((U i j ^ m) ∘L ((U i j)† ^ m)) ∘L ((T j ^ m) ∘L ((T j)† ^ m)) ∘L T i := by
        rw [hU.comp_adjoint_pow hij m, ← comp_assoc (T j ^ m) ((U i j)† ^ m), hTj_U]
        simp only [comp_assoc]
    _ = ((T j ^ m) ∘L ((T j)† ^ m)) ∘L T i := by
        rw [hU.1.pow_comp_adjoint_pow hij m, one_comp_eq, comp_assoc]

/-- For any $\mathcal{U}_n$-twisted tuple `T` and `i ≠ j`, `T i` commutes with
`((T j)† ^ m) ∘L (T j ^ m)`. -/
theorem IsTwistedTuple.commute_adjoint_pow_comp_pow {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedTuple T) {i j : Fin n} (hij : i ≠ j) (m : ℕ) :
    Commute (T i) (((T j)† ^ m) ∘L (T j ^ m)) := by
  obtain ⟨U, hU⟩ := hT
  have hTj_U : ((T j)† ^ m) ∘L (U i j ^ m) = (U i j ^ m) ∘L ((T j)† ^ m) :=
    (show Commute ((T j)†) (U i j) from hU.adjoint_comm_twist hij).pow_pow m m
  change T i ∘L (((T j)† ^ m) ∘L (T j ^ m)) = (((T j)† ^ m) ∘L (T j ^ m)) ∘L T i
  calc T i ∘L (((T j)† ^ m) ∘L (T j ^ m))
      = ((U i j)† ^ m) ∘L ((T j)† ^ m) ∘L (T i ∘L (T j ^ m)) := by
        rw [← comp_assoc, hU.comp_adjoint_pow hij m]; simp only [comp_assoc]
    _ = (((U i j)† ^ m) ∘L (U i j ^ m)) ∘L (((T j)† ^ m) ∘L (T j ^ m)) ∘L T i := by
        rw [hU.comp_pow hij m, ← comp_assoc ((T j)† ^ m) (U i j ^ m), hTj_U]
        simp only [comp_assoc]
    _ = (((T j)† ^ m) ∘L (T j ^ m)) ∘L T i := by
        rw [hU.1.adjoint_pow_comp_pow hij m, one_comp_eq, comp_assoc]

/-- For any $\mathcal{U}_n$-twisted tuple `T` and `i ≠ j`, `(T i)†` commutes with
`(T j ^ m) ∘L ((T j)† ^ m)`. -/
theorem IsTwistedTuple.adjoint_commute_pow_comp_adjoint_pow {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedTuple T) {i j : Fin n} (hij : i ≠ j) (m : ℕ) :
    Commute ((T i)†) ((T j ^ m) ∘L ((T j)† ^ m)) := by
  have hsa : ((T j ^ m) ∘L ((T j)† ^ m))† = (T j ^ m) ∘L ((T j)† ^ m) := by
    rw [adjoint_comp, ← star_eq_adjoint (T j), ← star_pow, star_eq_adjoint, adjoint_adjoint,
      ← star_eq_adjoint (T j ^ m), star_pow, star_eq_adjoint]
  change (T i)† ∘L ((T j ^ m) ∘L ((T j)† ^ m)) = ((T j ^ m) ∘L ((T j)† ^ m)) ∘L (T i)†
  calc (T i)† ∘L ((T j ^ m) ∘L ((T j)† ^ m))
      = (((T j ^ m) ∘L ((T j)† ^ m)) ∘L T i)† := by rw [adjoint_comp, hsa]
    _ = (T i ∘L ((T j ^ m) ∘L ((T j)† ^ m)))† :=
        congrArg adjoint (hT.commute_pow_comp_adjoint_pow hij m).eq.symm
    _ = ((T j ^ m) ∘L ((T j)† ^ m)) ∘L (T i)† := by rw [adjoint_comp, hsa]

/-- For any $\mathcal{U}_n$-twisted tuple `T` and `i ≠ j`, `(T i)†` commutes with
`((T j)† ^ m) ∘L (T j ^ m)`. -/
theorem IsTwistedTuple.adjoint_commute_adjoint_pow_comp_pow {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedTuple T) {i j : Fin n} (hij : i ≠ j) (m : ℕ) :
    Commute ((T i)†) (((T j)† ^ m) ∘L (T j ^ m)) := by
  have hsa : (((T j)† ^ m) ∘L (T j ^ m))† = ((T j)† ^ m) ∘L (T j ^ m) := by
    rw [adjoint_comp, ← star_eq_adjoint (T j), ← star_pow, star_eq_adjoint, adjoint_adjoint,
      ← star_eq_adjoint (T j ^ m), star_pow, star_eq_adjoint]
  change (T i)† ∘L (((T j)† ^ m) ∘L (T j ^ m)) = (((T j)† ^ m) ∘L (T j ^ m)) ∘L (T i)†
  calc (T i)† ∘L (((T j)† ^ m) ∘L (T j ^ m))
      = ((((T j)† ^ m) ∘L (T j ^ m)) ∘L T i)† := by rw [adjoint_comp, hsa]
    _ = (T i ∘L (((T j)† ^ m) ∘L (T j ^ m)))† :=
        congrArg adjoint (hT.commute_adjoint_pow_comp_pow hij m).eq.symm
    _ = (((T j)† ^ m) ∘L (T j ^ m)) ∘L (T i)† := by rw [adjoint_comp, hsa]

/-- Commutation of `(T i ^ l) ∘L ((T i)† ^ l)` and `((T i)† ^ l) ∘L (T i ^ l)` with the defect
power operators `1 - (T j ^ m) ∘L ((T j)† ^ m)` and `1 - ((T j)† ^ m) ∘L (T j ^ m)` for any
$\mathcal{U}_n$-twisted tuple `T` and `i ≠ j`. -/
theorem IsTwistedTuple.commute_defect_pow {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedTuple T) (l m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    Commute ((T i ^ l) ∘L ((T i)† ^ l)) (1 - (T j ^ m) ∘L ((T j)† ^ m)) ∧
      Commute ((T i ^ l) ∘L ((T i)† ^ l)) (1 - ((T j)† ^ m) ∘L (T j ^ m)) ∧
      Commute (((T i)† ^ l) ∘L (T i ^ l)) (1 - (T j ^ m) ∘L ((T j)† ^ m)) ∧
      Commute (((T i)† ^ l) ∘L (T i ^ l)) (1 - ((T j)† ^ m) ∘L (T j ^ m)) := by
  have hc1 := hT.commute_pow_comp_adjoint_pow hij m
  have hc2 := hT.commute_adjoint_pow_comp_pow hij m
  have ha1 := hT.adjoint_commute_pow_comp_adjoint_pow hij m
  have ha2 := hT.adjoint_commute_adjoint_pow_comp_pow hij m
  exact ⟨Commute.one_right _ |>.sub_right ((hc1.pow_left l).mul_left (ha1.pow_left l)),
    Commute.one_right _ |>.sub_right ((hc2.pow_left l).mul_left (ha2.pow_left l)),
    Commute.one_right _ |>.sub_right ((ha1.pow_left l).mul_left (hc1.pow_left l)),
    Commute.one_right _ |>.sub_right ((ha2.pow_left l).mul_left (hc2.pow_left l))⟩

/-- For an `n`-tuple of $\mathcal{U}_n$-twisted contractions `T`, integers `l, m : ℕ`, and
`i ≠ j`:
(1) `T i` commutes with `(T j ^ m) ∘L ((T j)† ^ m)` and `((T j)† ^ m) ∘L (T j ^ m)`;
(2) `(T i)†` commutes with `(T j ^ m) ∘L ((T j)† ^ m)` and `((T j)† ^ m) ∘L (T j ^ m)`;
(3) `(T i ^ l) ∘L ((T i)† ^ l)` and `((T i)† ^ l) ∘L (T i ^ l)` commute with
`1 - (T j ^ m) ∘L ((T j)† ^ m)` and `1 - ((T j)† ^ m) ∘L (T j ^ m)`. -/
theorem twistedContraction_commute_pow_adjoint {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedContraction T) (l m : ℕ) {i j : Fin n} (hij : i ≠ j) :
    (Commute (T i) ((T j ^ m) ∘L ((T j)† ^ m)) ∧
      Commute (T i) (((T j)† ^ m) ∘L (T j ^ m))) ∧
    (Commute ((T i)†) ((T j ^ m) ∘L ((T j)† ^ m)) ∧
      Commute ((T i)†) (((T j)† ^ m) ∘L (T j ^ m))) ∧
    (Commute ((T i ^ l) ∘L ((T i)† ^ l)) (1 - (T j ^ m) ∘L ((T j)† ^ m)) ∧
      Commute ((T i ^ l) ∘L ((T i)† ^ l)) (1 - ((T j)† ^ m) ∘L (T j ^ m)) ∧
      Commute (((T i)† ^ l) ∘L (T i ^ l)) (1 - (T j ^ m) ∘L ((T j)† ^ m)) ∧
      Commute (((T i)† ^ l) ∘L (T i ^ l)) (1 - ((T j)† ^ m) ∘L (T j ^ m))) :=
  ⟨⟨hT.2.commute_pow_comp_adjoint_pow hij m, hT.2.commute_adjoint_pow_comp_pow hij m⟩,
   ⟨hT.2.adjoint_commute_pow_comp_adjoint_pow hij m,
    hT.2.adjoint_commute_adjoint_pow_comp_pow hij m⟩,
   hT.2.commute_defect_pow l m hij⟩

/-- For `hT : IsTwistedTupleWith U T` and `i ≠ j`, the wandering subspace
`LinearMap.ker ((T k)†).toLinearMap` reduces the unitary operator `U i j`. -/
theorem IsTwistedTupleWith.isReducing_ker_adjoint_twist {n : ℕ}
    {U : Fin n → Fin n → H →L[ℂ] H} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedTupleWith U T) {i j : Fin n} (k : Fin n) (hij : i ≠ j) :
    (LinearMap.ker ((T k)†).toLinearMap).IsReducing (U i j).toLinearMap := by
  have hinv : ∀ {a b : Fin n}, a ≠ b →
      LinearMap.ker ((T k)†).toLinearMap ∈ Module.End.invtSubmodule (U a b).toLinearMap := by
    intro a b hab
    rw [Module.End.mem_invtSubmodule]
    intro x hx
    simp only [Submodule.mem_comap, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
    change ((T k)† ∘L U a b) x = 0
    rw [hT.adjoint_comm_twist hab, comp_apply, hx, map_zero]
  rw [Submodule.isReducing_iff]
  refine ⟨hinv hij, ?_⟩
  rw [Module.End.mem_invtSubmodule]
  intro y hy
  rw [Submodule.mem_comap]
  intro x hx
  have hx' : ((U i j)†) x ∈ LinearMap.ker ((T k)†).toLinearMap := by
    rw [← hT.1.swap_eq_adjoint hij]; exact hinv hij.symm hx
  change ⟪x, U i j y⟫_ℂ = 0
  rw [← adjoint_inner_left]
  exact hy _ hx'

/-- For `hT : IsTwistedTupleWith U T` and `i ≠ j`, the unitary operator `U i j` maps
`LinearMap.ker ((T k)†).toLinearMap` onto itself. -/
theorem IsTwistedTupleWith.map_twist_ker_adjoint {n : ℕ}
    {U : Fin n → Fin n → H →L[ℂ] H} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedTupleWith U T) {i j : Fin n} (k : Fin n) (hij : i ≠ j) :
    Submodule.map (U i j).toLinearMap (LinearMap.ker ((T k)†).toLinearMap) =
      LinearMap.ker ((T k)†).toLinearMap := by
  refine le_antisymm
    ((Module.End.mem_invtSubmodule_iff_map_le _).mp
      (hT.isReducing_ker_adjoint_twist k hij).mem_invtSubmodule) ?_
  intro y hy
  have hx_mem : ((U i j)†) y ∈ LinearMap.ker ((T k)†).toLinearMap := by
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy ⊢
    change ((T k)† ∘L (U i j)†) y = 0
    rw [adjoint_comm_twist_adjoint hT hij, comp_apply, hy, map_zero]
  refine ⟨((U i j)†) y, hx_mem, ?_⟩
  change (U i j ∘L (U i j)†) y = (1 : H →L[ℂ] H) y
  rw [hT.1.comp_adjoint_self hij]

/-- For any $\mathcal{U}_n$-twisted tuple `T` and `i ≠ j`, `LinearMap.ker ((T i)†).toLinearMap`
reduces `T j`. -/
theorem IsTwistedTuple.isReducing_ker_adjoint {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedTuple T) {i j : Fin n} (hij : i ≠ j) :
    (LinearMap.ker ((T i)†).toLinearMap).IsReducing (T j).toLinearMap := by
  obtain ⟨U, hU⟩ := hT
  rw [Submodule.isReducing_iff]
  refine ⟨?_, ?_⟩
  · rw [Module.End.mem_invtSubmodule]
    intro x hx
    simp only [Submodule.mem_comap, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
    change ((T i)† ∘L T j) x = 0
    rw [hU.2.2.1 i j hij, comp_apply, comp_apply, hx, map_zero, map_zero]
  · rw [Module.End.mem_invtSubmodule]
    intro y hy
    rw [Submodule.mem_comap]
    intro x hx
    have hx' : ((T j)†) x ∈ LinearMap.ker ((T i)†).toLinearMap := by
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
      have h1 := hU.adjoint_comp_adjoint_pow hij 1
      simp only [pow_one] at h1
      change ((T i)† ∘L (T j)†) x = 0
      rw [h1, comp_apply, comp_apply, hx, map_zero, map_zero]
    change ⟪x, T j y⟫_ℂ = 0
    rw [← adjoint_inner_left]
    exact hy _ hx'

end IteratedTwistAndCommutation

end Papers.arxiv_2207_02115
