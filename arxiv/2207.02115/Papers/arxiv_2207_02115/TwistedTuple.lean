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

public import PaperLib.Analysis.OperatorDilation.BrehmerDilation
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

/-!
# $\mathcal{U}_n$-Twisted Operator Tuples, Contractions, and Isometries (`arXiv:2207.02115`, §3)

Formalization of Definition 3.1 (lines 519–541) of Satyabrata Majee and Amit Maji,
*Wold-type decomposition for $\mathcal{U}_n$-twisted contractions* (`arXiv:2207.02115`), proved
under standard Lean axioms:

1. **Unitary twists**: `IsUnitaryTwist` for $\binom{n}{2}$ pairwise commuting unitaries
   `U : Fin n → Fin n → H →L[ℂ] H` with `U j i = (U i j)†` (`i < j`), off-diagonal unitary,
   adjoint, power, and commutation APIs (`isUnitaryTwist_iff_of_ne`, `commute_of_ne`), trivial
   twist `isUnitaryTwist_const_one`, pair twist `pairUnitaryTwist`, and single-unitary twist
   `constPairTwist`.
2. **$\mathcal{U}_n$-twisted tuples, contractions, and isometries**: `IsTwistedTupleWith`,
   `IsTwistedTuple`, `IsTwistedContractionWith`, `IsTwistedContraction`, `IsTwistedIsometryWith`,
   `IsTwistedIsometry`, pair predicates (`IsDoublyTwistedWith`, `IsDoublyTwisted`,
   `IsDoublyTwistedContraction`, `IsDoublyTwistedIsometry`) with `Fin 2` equivalences, swap
   symmetry, `T₂† ∘L T₁ = U ∘L T₁ ∘L T₂†` characterization, `U = 1` equivalence with
   `OperatorDilation.IsDoublyCommuting`, and `n = 1` single-contraction reduction.

## Main declarations

* `Papers.«arxiv-2207.02115».IsUnitaryTwist`,
  `Papers.«arxiv-2207.02115».isUnitaryTwist_iff_of_ne`,
  `Papers.«arxiv-2207.02115».pairUnitaryTwist`,
  `Papers.«arxiv-2207.02115».constPairTwist`.
* `Papers.«arxiv-2207.02115».IsTwistedTupleWith`,
  `Papers.«arxiv-2207.02115».IsTwistedTuple`,
  `Papers.«arxiv-2207.02115».IsTwistedContractionWith`,
  `Papers.«arxiv-2207.02115».IsTwistedContraction`,
  `Papers.«arxiv-2207.02115».IsTwistedIsometryWith`,
  `Papers.«arxiv-2207.02115».IsTwistedIsometry`.
* `Papers.«arxiv-2207.02115».IsDoublyTwistedWith`,
  `Papers.«arxiv-2207.02115».IsDoublyTwisted`,
  `Papers.«arxiv-2207.02115».IsDoublyTwistedContraction`,
  `Papers.«arxiv-2207.02115».IsDoublyTwistedIsometry`,
  `Papers.«arxiv-2207.02115».isDoublyTwistedWith_iff_adjoint_snd`,
  `Papers.«arxiv-2207.02115».isTwistedTupleWith_pairUnitaryTwist_iff`,
  `Papers.«arxiv-2207.02115».isTwistedTuple_fin_two_iff`,
  `Papers.«arxiv-2207.02115».isTwistedContraction_fin_two_iff`,
  `Papers.«arxiv-2207.02115».isTwistedIsometry_fin_two_iff`,
  `Papers.«arxiv-2207.02115».isTwistedTupleWith_const_one_iff`,
  `Papers.«arxiv-2207.02115».isTwistedContraction_fin_one_iff`.

## Source correspondence

Corresponds to `main.tex` (Section 3, lines 516–542):
* Definition 3.1 (lines 519–541): `IsUnitaryTwist`, `IsTwistedTupleWith`, `IsTwistedTuple`,
  `IsTwistedContractionWith`, `IsTwistedContraction`, `IsTwistedIsometryWith`,
  `IsTwistedIsometry`, `IsDoublyTwistedWith`, `IsDoublyTwisted`, `IsDoublyTwistedContraction`,
  `IsDoublyTwistedIsometry`, `isTwistedTupleWith_const_one_iff`,
  `isTwistedContractionWith_const_one_iff`, `isTwistedTuple_fin_two_iff`,
  `isTwistedContraction_fin_two_iff`, `isTwistedContraction_fin_one_iff`.
-/

@[expose] public section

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

private lemma opNorm_le_one_of_isometry {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {V : E →L[ℂ] F} (hV : Isometry V) : ‖V‖ ≤ 1 :=
  opNorm_le_bound V zero_le_one fun x ↦ by rw [one_mul, hV.norm_map_of_map_zero (map_zero V)]

private lemma opNorm_le_one_of_mem_unitary {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) : ‖U‖ ≤ 1 := by
  have h1 : U† ∘L U = 1 := by
    have h := (Unitary.mem_iff.mp hU).1
    rwa [star_eq_adjoint, ContinuousLinearMap.mul_def] at h
  exact opNorm_le_one_of_isometry ((isometry_iff_adjoint_comp_self U).mpr h1)


end Helpers

/-! ### 1. Unitary Twists -/

section UnitaryTwist

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A family `U : Fin n → Fin n → H →L[ℂ] H` is a **unitary twist** if the strict upper-triangular
entries `U i j` (`i < j`) are pairwise commuting unitary operators on `H` and `U j i = (U i j)†`
for all `i < j`. -/
def IsUnitaryTwist {n : ℕ} (U : Fin n → Fin n → H →L[ℂ] H) : Prop :=
  (∀ i j, i < j → U i j ∈ unitary (H →L[ℂ] H)) ∧
    (∀ i j, i < j → U j i = (U i j)†) ∧
    (∀ i j k l, i < j → k < l → Commute (U i j) (U k l))

theorem isUnitaryTwist_iff {n : ℕ} {U : Fin n → Fin n → H →L[ℂ] H} :
    IsUnitaryTwist U ↔
      (∀ i j, i < j → U i j ∈ unitary (H →L[ℂ] H)) ∧
        (∀ i j, i < j → U j i = (U i j)†) ∧
        (∀ i j k l, i < j → k < l → Commute (U i j) (U k l)) := Iff.rfl

/-- Every off-diagonal entry `U i j` (`i ≠ j`) of a unitary twist is unitary. -/
theorem IsUnitaryTwist.mem_unitary_of_ne {n : ℕ} {U : Fin n → Fin n → H →L[ℂ] H}
    (hU : IsUnitaryTwist U) {i j : Fin n} (hij : i ≠ j) : U i j ∈ unitary (H →L[ℂ] H) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hU.1 i j hlt
  · rw [hU.2.1 j i hgt, ← star_eq_adjoint]; exact Unitary.star_mem (hU.1 j i hgt)

/-- Swapping off-diagonal indices in a unitary twist takes the Hilbert-space adjoint. -/
theorem IsUnitaryTwist.swap_eq_adjoint {n : ℕ} {U : Fin n → Fin n → H →L[ℂ] H}
    (hU : IsUnitaryTwist U) {i j : Fin n} (hij : i ≠ j) : U j i = (U i j)† := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hU.2.1 i j hlt
  · rw [hU.2.1 j i hgt, adjoint_adjoint]

/-- Left unitary cancellation `(U i j)† ∘L U i j = 1` for `i ≠ j`. -/
theorem IsUnitaryTwist.adjoint_comp_self {n : ℕ} {U : Fin n → Fin n → H →L[ℂ] H}
    (hU : IsUnitaryTwist U) {i j : Fin n} (hij : i ≠ j) : (U i j)† ∘L U i j = 1 := by
  have h := (Unitary.mem_iff.mp (hU.mem_unitary_of_ne hij)).1
  rwa [star_eq_adjoint, ContinuousLinearMap.mul_def] at h

/-- Right unitary cancellation `U i j ∘L (U i j)† = 1` for `i ≠ j`. -/
theorem IsUnitaryTwist.comp_adjoint_self {n : ℕ} {U : Fin n → Fin n → H →L[ℂ] H}
    (hU : IsUnitaryTwist U) {i j : Fin n} (hij : i ≠ j) : U i j ∘L (U i j)† = 1 := by
  have h := (Unitary.mem_iff.mp (hU.mem_unitary_of_ne hij)).2
  rwa [star_eq_adjoint, ContinuousLinearMap.mul_def] at h

/-- Iterated left unitary cancellation `((U i j)† ^ m) ∘L (U i j ^ m) = 1` for `i ≠ j`. -/
theorem IsUnitaryTwist.adjoint_pow_comp_pow {n : ℕ} {U : Fin n → Fin n → H →L[ℂ] H}
    (hU : IsUnitaryTwist U) {i j : Fin n} (hij : i ≠ j) (m : ℕ) :
    ((U i j)† ^ m) ∘L (U i j ^ m) = 1 := by
  induction m with
  | zero => rw [pow_zero, pow_zero, one_comp_eq]
  | succ k ih =>
    change ((U i j)† ^ (k + 1)) * (U i j ^ (k + 1)) = 1
    calc ((U i j)† ^ (k + 1)) * (U i j ^ (k + 1))
        = ((U i j)† ^ k * (U i j)†) * (U i j * U i j ^ k) := by rw [pow_succ, pow_succ']
      _ = ((U i j)† ^ k) * ((U i j)† * U i j) * (U i j ^ k) := by simp only [mul_assoc]
      _ = ((U i j)† ^ k) * (U i j ^ k) := by
          rw [ContinuousLinearMap.mul_def ((U i j)†) (U i j), hU.adjoint_comp_self hij, mul_one]
      _ = 1 := ih

/-- Iterated right unitary cancellation `(U i j ^ m) ∘L ((U i j)† ^ m) = 1` for `i ≠ j`. -/
theorem IsUnitaryTwist.pow_comp_adjoint_pow {n : ℕ} {U : Fin n → Fin n → H →L[ℂ] H}
    (hU : IsUnitaryTwist U) {i j : Fin n} (hij : i ≠ j) (m : ℕ) :
    (U i j ^ m) ∘L ((U i j)† ^ m) = 1 := by
  induction m with
  | zero => rw [pow_zero, pow_zero, one_comp_eq]
  | succ k ih =>
    change (U i j ^ (k + 1)) * ((U i j)† ^ (k + 1)) = 1
    calc (U i j ^ (k + 1)) * ((U i j)† ^ (k + 1))
        = (U i j ^ k * U i j) * ((U i j)† * (U i j)† ^ k) := by rw [pow_succ, pow_succ']
      _ = (U i j ^ k) * (U i j * (U i j)†) * ((U i j)† ^ k) := by simp only [mul_assoc]
      _ = (U i j ^ k) * ((U i j)† ^ k) := by
          rw [ContinuousLinearMap.mul_def (U i j) ((U i j)†), hU.comp_adjoint_self hij, mul_one]
      _ = 1 := ih

/-- All off-diagonal entries of a unitary twist commute pairwise, including lower-triangular
adjoints. -/
theorem IsUnitaryTwist.commute_of_ne {n : ℕ} {U : Fin n → Fin n → H →L[ℂ] H}
    (hU : IsUnitaryTwist U) {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    Commute (U i j) (U k l) := by
  rcases lt_or_gt_of_ne hij with hij_lt | hij_gt
  · rcases lt_or_gt_of_ne hkl with hkl_lt | hkl_gt
    · exact hU.2.2 i j k l hij_lt hkl_lt
    · rw [hU.2.1 l k hkl_gt]
      exact commute_adjoint_right_of_unitary (hU.1 l k hkl_gt) (hU.2.2 i j l k hij_lt hkl_gt)
  · rw [hU.2.1 j i hij_gt]
    rcases lt_or_gt_of_ne hkl with hkl_lt | hkl_gt
    · exact commute_adjoint_left_of_unitary (hU.1 j i hij_gt) (hU.2.2 j i k l hij_gt hkl_lt)
    · rw [hU.2.1 l k hkl_gt]
      exact commute_adjoint_right_of_unitary (hU.1 l k hkl_gt)
        (commute_adjoint_left_of_unitary (hU.1 j i hij_gt) (hU.2.2 j i l k hij_gt hkl_gt))

/-- Off-diagonal (`i ≠ j`) characterization of `IsUnitaryTwist`. -/
theorem isUnitaryTwist_iff_of_ne {n : ℕ} {U : Fin n → Fin n → H →L[ℂ] H} :
    IsUnitaryTwist U ↔
      (∀ i j, i ≠ j → U i j ∈ unitary (H →L[ℂ] H)) ∧
        (∀ i j, i ≠ j → U j i = (U i j)†) ∧
        (∀ i j k l, i ≠ j → k ≠ l → Commute (U i j) (U k l)) :=
  ⟨fun hU ↦ ⟨fun _ _ hij ↦ hU.mem_unitary_of_ne hij, fun _ _ hij ↦ hU.swap_eq_adjoint hij,
      fun _ _ _ _ hij hkl ↦ hU.commute_of_ne hij hkl⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨fun i j h ↦ h₁ i j (ne_of_lt h), fun i j h ↦ h₂ i j (ne_of_lt h),
      fun i j k l h h' ↦ h₃ i j k l (ne_of_lt h) (ne_of_lt h')⟩⟩

/-- The constant identity matrix is a unitary twist. -/
@[simp]
theorem isUnitaryTwist_const_one {n : ℕ} :
    IsUnitaryTwist (fun (_ _ : Fin n) ↦ (1 : H →L[ℂ] H)) :=
  ⟨fun _ _ _ ↦ Submonoid.one_mem _, fun _ _ _ ↦ adjoint_one_eq.symm,
    fun _ _ _ _ _ _ ↦ Commute.one_left 1⟩

/-- Canonical `Fin 2 × Fin 2` unitary twist matrix built from a single operator `U : H →L[ℂ] H`,
with `(0, 1) ↦ U`, `(1, 0) ↦ U†`, and diagonal entries `1`. -/
noncomputable def pairUnitaryTwist (U : H →L[ℂ] H) : Fin 2 → Fin 2 → H →L[ℂ] H :=
  fun i j ↦ if i < j then U else if j < i then U† else 1

theorem pairUnitaryTwist_def (U : H →L[ℂ] H) (i j : Fin 2) :
    pairUnitaryTwist U i j = if i < j then U else if j < i then U† else 1 := rfl

@[simp, grind =]
theorem pairUnitaryTwist_zero_one (U : H →L[ℂ] H) : pairUnitaryTwist U 0 1 = U := by
  rw [pairUnitaryTwist_def]; simp

@[simp, grind =]
theorem pairUnitaryTwist_one_zero (U : H →L[ℂ] H) : pairUnitaryTwist U 1 0 = U† := by
  rw [pairUnitaryTwist_def]; simp

@[simp, grind =]
theorem pairUnitaryTwist_zero_zero (U : H →L[ℂ] H) : pairUnitaryTwist U 0 0 = 1 := by
  rw [pairUnitaryTwist_def]; simp

@[simp, grind =]
theorem pairUnitaryTwist_one_one (U : H →L[ℂ] H) : pairUnitaryTwist U 1 1 = 1 := by
  rw [pairUnitaryTwist_def]; simp

/-- `pairUnitaryTwist U` is a unitary twist if and only if `U` is unitary. -/
@[simp, grind =]
theorem isUnitaryTwist_pairUnitaryTwist_iff {U : H →L[ℂ] H} :
    IsUnitaryTwist (pairUnitaryTwist U) ↔ U ∈ unitary (H →L[ℂ] H) := by
  refine ⟨fun hU ↦ by simpa using hU.1 0 1 (by decide), fun hU ↦ ⟨fun i j hij ↦ ?_,
    fun i j hij ↦ ?_, fun i j k l hij hkl ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all [Commute.refl]

/-- Single-unitary `n`-variable twist constructor setting `i < j` to `W`, `j < i` to `W†`, and
diagonal entries `i = j` to `1`. -/
noncomputable def constPairTwist (n : ℕ) (W : H →L[ℂ] H) : Fin n → Fin n → H →L[ℂ] H :=
  fun i j ↦ if i < j then W else if j < i then W† else 1

theorem constPairTwist_def (n : ℕ) (W : H →L[ℂ] H) (i j : Fin n) :
    constPairTwist n W i j = if i < j then W else if j < i then W† else 1 := rfl

@[simp, grind =]
theorem constPairTwist_of_lt {n : ℕ} (W : H →L[ℂ] H) {i j : Fin n} (hij : i < j) :
    constPairTwist n W i j = W := by
  rw [constPairTwist_def]; split_ifs; rfl

@[simp, grind =]
theorem constPairTwist_of_gt {n : ℕ} (W : H →L[ℂ] H) {i j : Fin n} (hji : j < i) :
    constPairTwist n W i j = W† := by
  rw [constPairTwist_def]
  split_ifs with hij
  · exact absurd hji (lt_asymm hij)
  · rfl

@[simp, grind =]
theorem constPairTwist_self {n : ℕ} (W : H →L[ℂ] H) (i : Fin n) :
    constPairTwist n W i i = 1 := by rw [constPairTwist_def]; simp

/-- Any single unitary operator `W` induces an `n`-variable unitary twist `constPairTwist n W`. -/
theorem isUnitaryTwist_constPairTwist {n : ℕ} {W : H →L[ℂ] H}
    (hW : W ∈ unitary (H →L[ℂ] H)) : IsUnitaryTwist (constPairTwist n W) :=
  ⟨fun i j hij ↦ by simpa [constPairTwist_of_lt W hij] using hW,
   fun i j hij ↦ by rw [constPairTwist_of_gt W hij, constPairTwist_of_lt W hij],
   fun i j k l hij hkl ↦ by rw [constPairTwist_of_lt W hij, constPairTwist_of_lt W hkl]⟩

end UnitaryTwist

/-! ### 2. $\mathcal{U}_n$-Twisted Tuples, Contractions, Isometries, and Pair Specializations -/

section TwistedTuples

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An `n`-tuple `T : Fin n → H →L[ℂ] H` is **$\mathcal{U}_n$-twisted with respect to `U`** if
`U` is a unitary twist and for all `i ≠ j` and all `k`,
`T i ∘L T j = U i j ∘L T j ∘L T i`, `(T i)† ∘L T j = (U i j)† ∘L T j ∘L (T i)†`, and
`T k ∘L U i j = U i j ∘L T k`. -/
def IsTwistedTupleWith {n : ℕ} (U : Fin n → Fin n → H →L[ℂ] H)
    (T : Fin n → H →L[ℂ] H) : Prop :=
  IsUnitaryTwist U ∧
    (∀ i j, i ≠ j → T i ∘L T j = U i j ∘L T j ∘L T i) ∧
    (∀ i j, i ≠ j → (T i)† ∘L T j = (U i j)† ∘L T j ∘L (T i)†) ∧
    (∀ i j k, i ≠ j → T k ∘L U i j = U i j ∘L T k)

theorem isTwistedTupleWith_iff {n : ℕ} {U : Fin n → Fin n → H →L[ℂ] H}
    {T : Fin n → H →L[ℂ] H} :
    IsTwistedTupleWith U T ↔
      IsUnitaryTwist U ∧
        (∀ i j, i ≠ j → T i ∘L T j = U i j ∘L T j ∘L T i) ∧
        (∀ i j, i ≠ j → (T i)† ∘L T j = (U i j)† ∘L T j ∘L (T i)†) ∧
        (∀ i j k, i ≠ j → T k ∘L U i j = U i j ∘L T k) := Iff.rfl

/-- An `n`-tuple `T : Fin n → H →L[ℂ] H` is a **$\mathcal{U}_n$-twisted tuple** if it is twisted
with respect to some unitary twist `U`. -/
def IsTwistedTuple {n : ℕ} (T : Fin n → H →L[ℂ] H) : Prop := ∃ U, IsTwistedTupleWith U T

theorem isTwistedTuple_iff {n : ℕ} {T : Fin n → H →L[ℂ] H} :
    IsTwistedTuple T ↔ ∃ U, IsTwistedTupleWith U T := Iff.rfl

/-- An `n`-tuple `T` is a **$\mathcal{U}_n$-twisted contraction with respect to `U`** if every
`T i` is a contraction (`‖T i‖ ≤ 1`) and `IsTwistedTupleWith U T` holds. -/
def IsTwistedContractionWith {n : ℕ} (U : Fin n → Fin n → H →L[ℂ] H)
    (T : Fin n → H →L[ℂ] H) : Prop := (∀ i, ‖T i‖ ≤ 1) ∧ IsTwistedTupleWith U T

theorem isTwistedContractionWith_iff {n : ℕ} {U : Fin n → Fin n → H →L[ℂ] H}
    {T : Fin n → H →L[ℂ] H} :
    IsTwistedContractionWith U T ↔ (∀ i, ‖T i‖ ≤ 1) ∧ IsTwistedTupleWith U T := Iff.rfl

/-- An `n`-tuple `T` is a **$\mathcal{U}_n$-twisted contraction** if every `T i` is a contraction
and `T` is a $\mathcal{U}_n$-twisted tuple. -/
def IsTwistedContraction {n : ℕ} (T : Fin n → H →L[ℂ] H) : Prop :=
  (∀ i, ‖T i‖ ≤ 1) ∧ IsTwistedTuple T

theorem isTwistedContraction_iff {n : ℕ} {T : Fin n → H →L[ℂ] H} :
    IsTwistedContraction T ↔ (∀ i, ‖T i‖ ≤ 1) ∧ IsTwistedTuple T := Iff.rfl

theorem isTwistedContraction_iff_exists {n : ℕ} {T : Fin n → H →L[ℂ] H} :
    IsTwistedContraction T ↔ ∃ U, IsTwistedContractionWith U T :=
  ⟨fun ⟨hc, U, hT⟩ ↦ ⟨U, hc, hT⟩, fun ⟨U, hc, hT⟩ ↦ ⟨hc, U, hT⟩⟩

/-- An `n`-tuple `T` is a **$\mathcal{U}_n$-twisted isometry with respect to `U`** if every `T i`
is an isometry and `IsTwistedTupleWith U T` holds. -/
def IsTwistedIsometryWith {n : ℕ} (U : Fin n → Fin n → H →L[ℂ] H)
    (T : Fin n → H →L[ℂ] H) : Prop := (∀ i, Isometry (T i)) ∧ IsTwistedTupleWith U T

theorem isTwistedIsometryWith_iff {n : ℕ} {U : Fin n → Fin n → H →L[ℂ] H}
    {T : Fin n → H →L[ℂ] H} :
    IsTwistedIsometryWith U T ↔ (∀ i, Isometry (T i)) ∧ IsTwistedTupleWith U T := Iff.rfl

/-- An `n`-tuple `T` is a **$\mathcal{U}_n$-twisted isometry** if every `T i` is an isometry and
`T` is a $\mathcal{U}_n$-twisted tuple. -/
def IsTwistedIsometry {n : ℕ} (T : Fin n → H →L[ℂ] H) : Prop :=
  (∀ i, Isometry (T i)) ∧ IsTwistedTuple T

theorem isTwistedIsometry_iff {n : ℕ} {T : Fin n → H →L[ℂ] H} :
    IsTwistedIsometry T ↔ (∀ i, Isometry (T i)) ∧ IsTwistedTuple T := Iff.rfl

theorem isTwistedIsometry_iff_exists {n : ℕ} {T : Fin n → H →L[ℂ] H} :
    IsTwistedIsometry T ↔ ∃ U, IsTwistedIsometryWith U T :=
  ⟨fun ⟨hi, U, hT⟩ ↦ ⟨U, hi, hT⟩, fun ⟨U, hi, hT⟩ ↦ ⟨hi, U, hT⟩⟩

/-- Every $\mathcal{U}_n$-twisted isometry with twist `U` is a $\mathcal{U}_n$-twisted contraction
with twist `U`. -/
theorem IsTwistedIsometryWith.isTwistedContractionWith {n : ℕ}
    {U : Fin n → Fin n → H →L[ℂ] H} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedIsometryWith U T) : IsTwistedContractionWith U T :=
  ⟨fun i ↦ opNorm_le_one_of_isometry (hT.1 i), hT.2⟩

/-- Every $\mathcal{U}_n$-twisted isometry is a $\mathcal{U}_n$-twisted contraction. -/
theorem IsTwistedIsometry.isTwistedContraction {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsTwistedIsometry T) : IsTwistedContraction T :=
  ⟨fun i ↦ opNorm_le_one_of_isometry (hT.1 i), hT.2⟩

/-- A pair `(T₁, T₂)` on `H` is **doubly twisted with respect to `U`** if `U` is unitary and
`T₁ ∘L T₂ = U ∘L T₂ ∘L T₁`, `T₁† ∘L T₂ = U† ∘L T₂ ∘L T₁†`, `T₁ ∘L U = U ∘L T₁`, and
`T₂ ∘L U = U ∘L T₂`. -/
def IsDoublyTwistedWith (U T₁ T₂ : H →L[ℂ] H) : Prop :=
  U ∈ unitary (H →L[ℂ] H) ∧ T₁ ∘L T₂ = U ∘L T₂ ∘L T₁ ∧
    T₁† ∘L T₂ = U† ∘L T₂ ∘L T₁† ∧ T₁ ∘L U = U ∘L T₁ ∧ T₂ ∘L U = U ∘L T₂

theorem isDoublyTwistedWith_iff {U T₁ T₂ : H →L[ℂ] H} :
    IsDoublyTwistedWith U T₁ T₂ ↔
      U ∈ unitary (H →L[ℂ] H) ∧ T₁ ∘L T₂ = U ∘L T₂ ∘L T₁ ∧
        T₁† ∘L T₂ = U† ∘L T₂ ∘L T₁† ∧ T₁ ∘L U = U ∘L T₁ ∧ T₂ ∘L U = U ∘L T₂ := Iff.rfl

/-- A pair `(T₁, T₂)` is **doubly twisted** ($\mathcal{U}_2$-twisted) if it is doubly twisted with
respect to some unitary `U`. -/
def IsDoublyTwisted (T₁ T₂ : H →L[ℂ] H) : Prop := ∃ U, IsDoublyTwistedWith U T₁ T₂

theorem isDoublyTwisted_iff {T₁ T₂ : H →L[ℂ] H} :
    IsDoublyTwisted T₁ T₂ ↔ ∃ U, IsDoublyTwistedWith U T₁ T₂ := Iff.rfl

/-- A pair `(T₁, T₂)` is a **doubly twisted contraction** ($\mathcal{U}_2$-twisted contraction) if
`‖T₁‖ ≤ 1`, `‖T₂‖ ≤ 1`, and `IsDoublyTwisted T₁ T₂` holds. -/
def IsDoublyTwistedContraction (T₁ T₂ : H →L[ℂ] H) : Prop :=
  ‖T₁‖ ≤ 1 ∧ ‖T₂‖ ≤ 1 ∧ IsDoublyTwisted T₁ T₂

theorem isDoublyTwistedContraction_iff {T₁ T₂ : H →L[ℂ] H} :
    IsDoublyTwistedContraction T₁ T₂ ↔ ‖T₁‖ ≤ 1 ∧ ‖T₂‖ ≤ 1 ∧ IsDoublyTwisted T₁ T₂ := Iff.rfl

/-- A pair `(T₁, T₂)` is a **doubly twisted isometry** ($\mathcal{U}_2$-twisted isometry) if `T₁`
and `T₂` are isometries and `IsDoublyTwisted T₁ T₂` holds. -/
def IsDoublyTwistedIsometry (T₁ T₂ : H →L[ℂ] H) : Prop :=
  Isometry T₁ ∧ Isometry T₂ ∧ IsDoublyTwisted T₁ T₂

theorem isDoublyTwistedIsometry_iff {T₁ T₂ : H →L[ℂ] H} :
    IsDoublyTwistedIsometry T₁ T₂ ↔ Isometry T₁ ∧ Isometry T₂ ∧ IsDoublyTwisted T₁ T₂ := Iff.rfl

/-- Every doubly twisted isometry is a doubly twisted contraction. -/
theorem IsDoublyTwistedIsometry.isDoublyTwistedContraction {T₁ T₂ : H →L[ℂ] H}
    (h : IsDoublyTwistedIsometry T₁ T₂) : IsDoublyTwistedContraction T₁ T₂ :=
  ⟨opNorm_le_one_of_isometry h.1, opNorm_le_one_of_isometry h.2.1, h.2.2⟩

/-- Equivalent characterization of `IsDoublyTwistedWith U T₁ T₂` using the transposed adjoint
relation `T₂† ∘L T₁ = U ∘L T₁ ∘L T₂†`. -/
theorem isDoublyTwistedWith_iff_adjoint_snd {U T₁ T₂ : H →L[ℂ] H} :
    IsDoublyTwistedWith U T₁ T₂ ↔
      U ∈ unitary (H →L[ℂ] H) ∧ T₁ ∘L T₂ = U ∘L T₂ ∘L T₁ ∧
        T₂† ∘L T₁ = U ∘L T₁ ∘L T₂† ∧ T₁ ∘L U = U ∘L T₁ ∧ T₂ ∘L U = U ∘L T₂ := by
  refine ⟨fun ⟨hU, h12, hadj, hc₁, hc₂⟩ ↦ ⟨hU, h12, ?_, hc₁, hc₂⟩,
    fun ⟨hU, h12, hadj, hc₁, hc₂⟩ ↦ ⟨hU, h12, ?_, hc₁, hc₂⟩⟩
  · have hc₂_adj : T₂† ∘L U = U ∘L T₂† := by
      have hU' : T₂ ∘L U† = U† ∘L T₂ := commute_adjoint_right_of_unitary hU hc₂
      simpa [adjoint_comp, adjoint_adjoint] using (congrArg adjoint hU').symm
    have hadj' := congrArg adjoint hadj
    simp only [adjoint_comp, adjoint_adjoint] at hadj'
    calc T₂† ∘L T₁ = (T₁ ∘L T₂†) ∘L U := hadj'
      _ = (T₁ ∘L U) ∘L T₂† := by rw [comp_assoc, hc₂_adj, comp_assoc]
      _ = U ∘L T₁ ∘L T₂† := by rw [hc₁, comp_assoc]
  · have hc₁_adj : T₁† ∘L U† = U† ∘L T₁† := by
      simpa [adjoint_comp] using (congrArg adjoint hc₁).symm
    have hc₂_U : T₂ ∘L U† = U† ∘L T₂ := commute_adjoint_right_of_unitary hU hc₂
    have hadj' := congrArg adjoint hadj
    simp only [adjoint_comp, adjoint_adjoint] at hadj'
    calc T₁† ∘L T₂ = (T₂ ∘L T₁†) ∘L U† := hadj'
      _ = (T₂ ∘L U†) ∘L T₁† := by rw [comp_assoc, hc₁_adj, comp_assoc]
      _ = U† ∘L T₂ ∘L T₁† := by rw [hc₂_U, comp_assoc]

/-- Swapping `(T₁, T₂)` in `IsDoublyTwistedWith` replaces the unitary twist `U` by `U†`. -/
theorem IsDoublyTwistedWith.symm {U T₁ T₂ : H →L[ℂ] H}
    (h : IsDoublyTwistedWith U T₁ T₂) : IsDoublyTwistedWith (U†) T₂ T₁ := by
  obtain ⟨hU, h12, h21_adj, hc₁, hc₂⟩ := isDoublyTwistedWith_iff_adjoint_snd.mp h
  have hU_star : U† ∈ unitary (H →L[ℂ] H) := by rw [← star_eq_adjoint]; exact Unitary.star_mem hU
  have hU_cancel : U† ∘L U = 1 := by
    have hu := (Unitary.mem_iff.mp hU).1
    rwa [star_eq_adjoint, ContinuousLinearMap.mul_def] at hu
  have h21 : T₂ ∘L T₁ = U† ∘L T₁ ∘L T₂ := by
    calc T₂ ∘L T₁ = (U† ∘L U) ∘L (T₂ ∘L T₁) := by rw [hU_cancel, one_comp_eq]
      _ = U† ∘L (U ∘L T₂ ∘L T₁) := by simp only [comp_assoc]
      _ = U† ∘L T₁ ∘L T₂ := by rw [← h12]
  exact ⟨hU_star, h21, by simpa [adjoint_adjoint] using h21_adj,
    commute_adjoint_right_of_unitary hU hc₂, commute_adjoint_right_of_unitary hU hc₁⟩

@[simp]
theorem isDoublyTwistedWith_adjoint_swap_iff {U T₁ T₂ : H →L[ℂ] H} :
    IsDoublyTwistedWith (U†) T₂ T₁ ↔ IsDoublyTwistedWith U T₁ T₂ :=
  ⟨fun h ↦ by simpa [adjoint_adjoint] using IsDoublyTwistedWith.symm h, IsDoublyTwistedWith.symm⟩

/-- `IsDoublyTwisted` is symmetric in `(T₁, T₂)`. -/
theorem IsDoublyTwisted.symm {T₁ T₂ : H →L[ℂ] H} (h : IsDoublyTwisted T₁ T₂) :
    IsDoublyTwisted T₂ T₁ := let ⟨U, hU⟩ := h; ⟨U†, IsDoublyTwistedWith.symm hU⟩

/-- `IsDoublyTwistedContraction` is symmetric in `(T₁, T₂)`. -/
theorem IsDoublyTwistedContraction.symm {T₁ T₂ : H →L[ℂ] H}
    (h : IsDoublyTwistedContraction T₁ T₂) : IsDoublyTwistedContraction T₂ T₁ :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- `IsDoublyTwistedIsometry` is symmetric in `(T₁, T₂)`. -/
theorem IsDoublyTwistedIsometry.symm {T₁ T₂ : H →L[ℂ] H}
    (h : IsDoublyTwistedIsometry T₁ T₂) : IsDoublyTwistedIsometry T₂ T₁ :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- A `Fin 2` tuple `![T₁, T₂]` is twisted with respect to `pairUnitaryTwist U` if and only if
`(T₁, T₂)` is doubly twisted with respect to `U`. -/
theorem isTwistedTupleWith_pairUnitaryTwist_iff {U T₁ T₂ : H →L[ℂ] H} :
    IsTwistedTupleWith (pairUnitaryTwist U) ![T₁, T₂] ↔ IsDoublyTwistedWith U T₁ T₂ := by
  constructor
  · rintro ⟨hU, hcomp, hadj, hcomm⟩
    exact ⟨isUnitaryTwist_pairUnitaryTwist_iff.mp hU,
      by simpa using hcomp 0 1 (by decide), by simpa using hadj 0 1 (by decide),
      by simpa using hcomm 0 1 0 (by decide), by simpa using hcomm 0 1 1 (by decide)⟩
  · intro hd
    have hd' := IsDoublyTwistedWith.symm hd
    refine ⟨isUnitaryTwist_pairUnitaryTwist_iff.mpr hd.1,
      fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j k hij ↦ ?_⟩
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa using hd.2.1
      · simpa using hd'.2.1
      · exact absurd rfl hij
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa using hd.2.2.1
      · simpa using hd'.2.2.1
      · exact absurd rfl hij
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · fin_cases k
        · simpa using hd.2.2.2.1
        · simpa using hd.2.2.2.2
      · fin_cases k
        · simpa using hd'.2.2.2.2
        · simpa using hd'.2.2.2.1
      · exact absurd rfl hij

/-- Equivalence between $\mathcal{U}_2$-twisted tuples `![T₁, T₂]` and doubly twisted pairs. -/
theorem isTwistedTuple_fin_two_iff {T₁ T₂ : H →L[ℂ] H} :
    IsTwistedTuple ![T₁, T₂] ↔ IsDoublyTwisted T₁ T₂ := by
  refine ⟨fun ⟨U, hU, hcomp, hadj, hcomm⟩ ↦
    ⟨U 0 1, hU.1 0 1 (by decide), by simpa using hcomp 0 1 (by decide),
      by simpa using hadj 0 1 (by decide), by simpa using hcomm 0 1 0 (by decide),
      by simpa using hcomm 0 1 1 (by decide)⟩,
    fun ⟨U, hd⟩ ↦ ⟨pairUnitaryTwist U, isTwistedTupleWith_pairUnitaryTwist_iff.mpr hd⟩⟩

/-- Equivalence between $\mathcal{U}_2$-twisted contractions `![T₁, T₂]` and doubly twisted
contraction pairs. -/
theorem isTwistedContraction_fin_two_iff {T₁ T₂ : H →L[ℂ] H} :
    IsTwistedContraction ![T₁, T₂] ↔ IsDoublyTwistedContraction T₁ T₂ := by
  rw [isTwistedContraction_iff, isDoublyTwistedContraction_iff, isTwistedTuple_fin_two_iff,
    Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, and_assoc]

/-- Equivalence between $\mathcal{U}_2$-twisted isometries `![T₁, T₂]` and doubly twisted isometry
pairs. -/
theorem isTwistedIsometry_fin_two_iff {T₁ T₂ : H →L[ℂ] H} :
    IsTwistedIsometry ![T₁, T₂] ↔ IsDoublyTwistedIsometry T₁ T₂ := by
  rw [isTwistedIsometry_iff, isDoublyTwistedIsometry_iff, isTwistedTuple_fin_two_iff,
    Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, and_assoc]

/-- Specialization to the identity twist `U i j = 1`: `IsTwistedTupleWith (fun _ _ ↦ 1) T` holds
if and only if `T` is doubly commuting. -/
theorem isTwistedTupleWith_const_one_iff {n : ℕ} {T : Fin n → H →L[ℂ] H} :
    IsTwistedTupleWith (fun _ _ ↦ 1) T ↔ IsDoublyCommuting T := by
  rw [isTwistedTupleWith_iff, isDoublyCommuting_iff]
  refine ⟨fun ⟨_, hcomp, hadj, _⟩ ↦ ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩,
    fun ⟨hcomm, hadj⟩ ↦ ⟨isUnitaryTwist_const_one,
      fun i j _ ↦ by simpa [one_comp_eq] using hcomm i j,
      fun i j hij ↦ by simpa [adjoint_one_eq, one_comp_eq] using hadj j i hij.symm,
      fun _ _ k _ ↦ by rw [comp_one_eq, one_comp_eq]⟩⟩
  · by_cases hij : i = j
    · subst hij; rfl
    · simpa [one_comp_eq] using hcomp i j hij
  · simpa [adjoint_one_eq, one_comp_eq] using hadj j i hij.symm

/-- Specialization of `IsTwistedContractionWith` to the identity twist `U i j = 1`. -/
theorem isTwistedContractionWith_const_one_iff {n : ℕ} {T : Fin n → H →L[ℂ] H} :
    IsTwistedContractionWith (fun _ _ ↦ 1) T ↔ (∀ i, ‖T i‖ ≤ 1) ∧ IsDoublyCommuting T := by
  rw [isTwistedContractionWith_iff, isTwistedTupleWith_const_one_iff]

/-- Every doubly commuting `n`-tuple is a $\mathcal{U}_n$-twisted tuple (with trivial twist `1`). -/
theorem isTwistedTuple_of_isDoublyCommuting {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsDoublyCommuting T) : IsTwistedTuple T :=
  ⟨fun _ _ ↦ 1, isTwistedTupleWith_const_one_iff.mpr hT⟩

/-- Every doubly commuting contraction tuple is a $\mathcal{U}_n$-twisted contraction. -/
theorem isTwistedContraction_of_isDoublyCommuting {n : ℕ} {T : Fin n → H →L[ℂ] H}
    (hT : IsDoublyCommuting T) (hc : ∀ i, ‖T i‖ ≤ 1) : IsTwistedContraction T :=
  ⟨hc, isTwistedTuple_of_isDoublyCommuting hT⟩

/-- Specialization of `IsDoublyTwistedWith` to the identity unitary `1`. -/
theorem isDoublyTwistedWith_one_iff {T₁ T₂ : H →L[ℂ] H} :
    IsDoublyTwistedWith 1 T₁ T₂ ↔ T₁ ∘L T₂ = T₂ ∘L T₁ ∧ T₁† ∘L T₂ = T₂ ∘L T₁† := by
  rw [isDoublyTwistedWith_iff]
  simp [adjoint_one_eq, one_comp_eq, comp_one_eq]

/-- Every `Fin 1` tuple is vacuously a $\mathcal{U}_1$-twisted tuple. -/
theorem isTwistedTuple_fin_one (T : Fin 1 → H →L[ℂ] H) : IsTwistedTuple T :=
  ⟨fun _ _ ↦ 1, isUnitaryTwist_const_one,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
    fun i j _ hij ↦ absurd (Subsingleton.elim i j) hij⟩

/-- For `n = 1`, `IsTwistedContraction T` reduces to `∀ i, ‖T i‖ ≤ 1`. -/
@[simp]
theorem isTwistedContraction_fin_one_iff {T : Fin 1 → H →L[ℂ] H} :
    IsTwistedContraction T ↔ ∀ i, ‖T i‖ ≤ 1 :=
  ⟨fun h ↦ h.1, fun hc ↦ ⟨hc, isTwistedTuple_fin_one T⟩⟩

/-- For `n = 1`, `IsTwistedIsometry T` reduces to `∀ i, Isometry (T i)`. -/
@[simp]
theorem isTwistedIsometry_fin_one_iff {T : Fin 1 → H →L[ℂ] H} :
    IsTwistedIsometry T ↔ ∀ i, Isometry (T i) :=
  ⟨fun h ↦ h.1, fun hi ↦ ⟨hi, isTwistedTuple_fin_one T⟩⟩

end TwistedTuples

end Papers.arxiv_2207_02115
