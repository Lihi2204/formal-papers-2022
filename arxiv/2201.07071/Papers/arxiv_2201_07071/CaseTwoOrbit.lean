module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maria Loukaki, "Counting characters of small degree in upper unitriangular groups",
arXiv:2201.07071 (v1), https://arxiv.org/abs/2201.07071 (also J. Pure Appl. Algebra 215, no. 2,
154-160, 2011). Original paper copyright (c) 2011 Maria Loukaki, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2201_07071.CaseOneReduction

/-!
# Case 2 (`t = 2`) Stabilizers and the Eq. (3.7) Reduction Formula

This module classifies the stabilizers and orbit indices of all quasimonomial matrices in
`F^{s × 2}` under the action of `U_s(F) × U_2(F)`, documents the sign correction in the `i₁ < i₂`
length-2 stabilizer relation over `ZMod 3`, and derives the Case 2 character-degree reduction
formula Eq. (3.7) for `n ≥ 4`.

## Main declarations

* `Papers.arxiv_2201_07071.unitriangularStabilizerZeroTwoEquiv`: stabilizer of
  `0 ∈ F^{s × 2}`.
* `Papers.arxiv_2201_07071.mem_unitriangularStabilizer_single_zero_two_iff`,
  `Papers.arxiv_2201_07071.unitriangularStabilizerSingleZeroTwoEquiv`,
  `Papers.arxiv_2201_07071.index_unitriangularStabilizer_single_zero_two`: stabilizer and
  index for `f E_{i, 0}`.
* `Papers.arxiv_2201_07071.mem_unitriangularStabilizer_single_one_two_iff`,
  `Papers.arxiv_2201_07071.unitriangularStabilizerSingleOneTwoEquiv`,
  `Papers.arxiv_2201_07071.index_unitriangularStabilizer_single_one_two`: stabilizer and
  index for `f E_{i, 1}`.
* `Papers.arxiv_2201_07071.mem_unitriangularStabilizer_lengthTwo_gt_iff`,
  `Papers.arxiv_2201_07071.unitriangularStabilizerLengthTwoGtEquiv`,
  `Papers.arxiv_2201_07071.index_unitriangularStabilizer_lengthTwo_gt`: stabilizer and
  index for `f₁ E_{i₁, 0} + f₂ E_{i₂, 1}` when `i₂ < i₁`.
* `Papers.arxiv_2201_07071.mem_unitriangularStabilizer_lengthTwo_lt_iff`,
  `Papers.arxiv_2201_07071.unitriangularStabilizerLengthTwoLtEquiv`,
  `Papers.arxiv_2201_07071.index_unitriangularStabilizer_lengthTwo_lt`,
  `Papers.arxiv_2201_07071.stabilizer_lengthTwo_sign_counterexample`: stabilizer
  characterization, isomorphism, and index for `f₁ E_{i₁, 0} + f₂ E_{i₂, 1}` when `i₁ < i₂`,
  together with the counterexample over `ZMod 3` correcting the sign of the `(i₁, i₂)` relation.
* `Papers.arxiv_2201_07071.numIrredChar_case2_eq_s3`: the `t = 2` character-degree
  reduction identity for `n ≥ 4`.

## Source correspondence

* Maria Loukaki, *Counting characters of small degree in upper unitriangular groups*,
  `arXiv:2201.07071v1`, Section 3 (lines 355–396):
  - Orbit and stabilizer classification for `Ω_{n - 2, 2}` and Eq. (3.7)
    (`numIrredChar_case2_eq_s3`).
-/

public section

namespace Papers.arxiv_2201_07071

open Matrix TauCeti TauCeti.UpperUnitriangularGroup
open scoped Papers.arxiv_2201_07071

open Matrix

section CaseTwo

private lemma card_nonzero_subtype {F : Type*} [Field F] [Fintype F] :
    Nat.card {x : F // x ≠ 0} = Fintype.card F - 1 := by
  classical
  let e : {x : F // x ≠ 0} ≃ ↥(Finset.univ.erase (0 : F)) :=
    { toFun x := ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
      invFun x := ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

private lemma sum_nonzero_const {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : ℕ) : (∑ _ : {x : F // x ≠ 0}, a) = (Fintype.card F - 1) * a := by
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card (α := {x : F // x ≠ 0}),
    card_nonzero_subtype, smul_eq_mul]

private lemma index_eq_of_card_eq {G H : Type*} [Group G] [Group H] [Finite H]
    (K : Subgroup G) (e : K ≃* H) {d : ℕ} (hd : Nat.card H * d = Nat.card G) :
    K.index = d := by
  have hcard : Nat.card K = Nat.card H := Nat.card_congr e.toEquiv
  exact Nat.mul_right_cancel Nat.card_pos
    (by rw [← hcard, Subgroup.index_mul_card, hcard, ← hd, mul_comm])

private lemma twoUpperUnitriangular_eq_one_iff {F : Type*} [Ring F]
    (B : upperUnitriangularGroup (Fin 2) F) :
    B = 1 ↔ ((B : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 :=
  ⟨fun h ↦ by subst h; simp, fun h ↦ UpperUnitriangularGroup.ext fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩

private lemma mul_two_col_zero {s : ℕ} {F : Type*} [Ring F]
    (T : Matrix (Fin s) (Fin 2) F) (B : upperUnitriangularGroup (Fin 2) F) (r : Fin s) :
    (T * ((B : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) r 0 = T r 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two, apply_diag B, mul_one,
    isUpperTriangular B (by decide : (0 : Fin 2) < 1), mul_zero, add_zero]

private lemma mul_two_col_one {s : ℕ} {F : Type*} [Ring F]
    (T : Matrix (Fin s) (Fin 2) F) (B : upperUnitriangularGroup (Fin 2) F) (r : Fin s) :
    (T * ((B : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) r 1 =
      T r 0 * ((B : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 + T r 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two, apply_diag B, mul_one]

private lemma upper_mul_single_same {s : ℕ} {F : Type*} [Ring F]
    (A : upperUnitriangularGroup (Fin s) F) (i : Fin s) (j : Fin 2) (f : F) (r : Fin s) :
    (((A : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) * Matrix.single i j f) r j =
      ((A : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) r i * f := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [Matrix.single_apply_same]
  · intro k _ hki; simp [Matrix.single_apply_of_row_ne (Ne.symm hki)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma upper_mul_single_ne {s : ℕ} {F : Type*} [Ring F]
    (A : upperUnitriangularGroup (Fin s) F) (i : Fin s) {j₁ j₂ : Fin 2} (hj : j₁ ≠ j₂)
    (f : F) (r : Fin s) :
    (((A : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) * Matrix.single i j₁ f) r j₂ = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [Matrix.single_apply_of_col_ne _ _ hj, mul_zero]

private lemma mul_col_eq_single_iff {s : ℕ} {F : Type*} [Field F]
    (A : upperUnitriangularGroup (Fin s) F) {i : Fin s} {f : F} (hf : f ≠ 0) :
    (∀ r : Fin s, ((A : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) r i * f =
        if i = r then f else 0) ↔
      ∀ y < i, ((A : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) y i = 0 := by
  constructor
  · intro h y hy
    have hy' := h y
    rw [ite_eq_right (fun h' ↦ absurd h'.symm hy.ne)] at hy'
    exact (mul_eq_zero.mp hy').resolve_right hf
  · intro h r
    rcases lt_trichotomy r i with hri | rfl | hir
    · rw [h r hri, zero_mul, ite_eq_right (fun h' ↦ absurd h'.symm hri.ne)]
    · simp
    · rw [isUpperTriangular A hir, zero_mul, ite_eq_right (fun h' ↦ absurd h'.symm hir.ne')]

/-- For `t = 2`, the stabilizer of `0 ∈ F^{s × 2}` is isomorphic to `U_s(F) × U_2(F)`. -/
def unitriangularStabilizerZeroTwoEquiv (s : ℕ) (F : Type*) [Ring F] :
    unitriangularStabilizer (0 : Matrix (Fin s) (Fin 2) F) ≃*
      (upperUnitriangularGroup (Fin s) F × upperUnitriangularGroup (Fin 2) F) :=
  (MulEquiv.subgroupCongr unitriangularStabilizer_zero_eq_top).trans Subgroup.topEquiv

/-- Membership characterization for the stabilizer of `Matrix.single i 0 f` (`f ≠ 0`) in
`U_s(F) × U_2(F)`. -/
theorem mem_unitriangularStabilizer_single_zero_two_iff {s : ℕ} {F : Type*} [Field F]
    {i : Fin s} {f : F} (hf : f ≠ 0)
    (g : upperUnitriangularGroup (Fin s) F × upperUnitriangularGroup (Fin 2) F) :
    g ∈ unitriangularStabilizer (Matrix.single i (0 : Fin 2) f) ↔
      g.1 ∈ trivialColSubgroup s i F ∧ g.2 = 1 := by
  rcases g with ⟨A, B⟩
  rw [mem_unitriangularStabilizer_iff, unitriangularAct_eq_iff, mem_trivialColSubgroup_iff,
    ← mul_col_eq_single_iff A hf, twoUpperUnitriangular_eq_one_iff B]
  constructor
  · intro h
    refine ⟨fun r ↦ ?_, ?_⟩
    · have he := congrFun (congrFun h r) 0
      rw [mul_two_col_zero, upper_mul_single_same] at he
      simpa [Matrix.single_apply] using he.symm
    · have he := congrFun (congrFun h i) 1
      rw [mul_two_col_one, upper_mul_single_ne A i (by decide : (0 : Fin 2) ≠ 1),
        Matrix.single_apply_of_col_ne _ _ (by decide : (0 : Fin 2) ≠ 1), add_zero,
        Matrix.single_apply_same] at he
      exact (mul_eq_zero.mp he).resolve_left hf
  · rintro ⟨hA, hB01⟩
    refine Matrix.ext fun r c ↦ ?_; revert c; rw [Fin.forall_fin_two]
    exact ⟨by simpa [mul_two_col_zero, upper_mul_single_same, Matrix.single_apply] using
        (hA r).symm,
      by rw [mul_two_col_one, hB01, mul_zero, zero_add,
        upper_mul_single_ne A i (by decide : (0 : Fin 2) ≠ 1),
        Matrix.single_apply_of_col_ne _ _ (by decide : (0 : Fin 2) ≠ 1)]⟩

/-- For `f ≠ 0`, the stabilizer of `Matrix.single i 0 f` in `U_s(F) × U_2(F)` is isomorphic to
`P_{s, i}`. -/
def unitriangularStabilizerSingleZeroTwoEquiv {s : ℕ} {F : Type*} [Field F]
    {i : Fin s} {f : F} (hf : f ≠ 0) :
    unitriangularStabilizer (Matrix.single i (0 : Fin 2) f) ≃* trivialColSubgroup s i F where
  toFun g := ⟨g.1.1, ((mem_unitriangularStabilizer_single_zero_two_iff hf g.1).mp g.2).1⟩
  invFun A := ⟨(A.1, 1),
    (mem_unitriangularStabilizer_single_zero_two_iff hf (A.1, 1)).mpr ⟨A.2, rfl⟩⟩
  left_inv g := Subtype.ext (Prod.ext rfl
    ((mem_unitriangularStabilizer_single_zero_two_iff hf g.1).mp g.2).2.symm)
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Over a finite field `F`, the stabilizer of `Matrix.single i 0 f` (`f ≠ 0`) in
`U_s(F) × U_2(F)` has index `|F| ^ (i.val + 1)`. -/
theorem index_unitriangularStabilizer_single_zero_two {s : ℕ} {F : Type*} [Field F] [Fintype F]
    {i : Fin s} {f : F} (hf : f ≠ 0) :
    (unitriangularStabilizer (Matrix.single i (0 : Fin 2) f)).index =
      (Fintype.card F) ^ (i.val + 1) := by
  refine index_eq_of_card_eq _ (unitriangularStabilizerSingleZeroTwoEquiv hf) ?_
  rw [Nat.card_prod, card_upperUnitriangularGroup s, card_upperUnitriangularGroup_two,
    Nat.card_congr (MulEquiv.subgroupCongr (trivialColSubgroup_eq_patternSubgroup s i F)).toEquiv,
    card_patternSubgroup, pow_succ, ← mul_assoc, ← pow_add, card_trivialColPattern_add]

/-- Membership characterization for the stabilizer of `Matrix.single i 1 f` (`f ≠ 0`) in
`U_s(F) × U_2(F)`. -/
theorem mem_unitriangularStabilizer_single_one_two_iff {s : ℕ} {F : Type*} [Field F]
    {i : Fin s} {f : F} (hf : f ≠ 0)
    (g : upperUnitriangularGroup (Fin s) F × upperUnitriangularGroup (Fin 2) F) :
    g ∈ unitriangularStabilizer (Matrix.single i (1 : Fin 2) f) ↔
      g.1 ∈ trivialColSubgroup s i F := by
  rcases g with ⟨A, B⟩
  rw [mem_unitriangularStabilizer_iff, unitriangularAct_eq_iff, mem_trivialColSubgroup_iff,
    ← mul_col_eq_single_iff A hf]
  constructor
  · intro h r
    have he := congrFun (congrFun h r) 1
    rw [mul_two_col_one, upper_mul_single_same,
      Matrix.single_apply_of_col_ne _ _ (by decide : (1 : Fin 2) ≠ 0), zero_mul, zero_add] at he
    simpa [Matrix.single_apply] using he.symm
  · intro hA
    refine Matrix.ext fun r c ↦ ?_; revert c; rw [Fin.forall_fin_two]
    exact ⟨by rw [mul_two_col_zero, upper_mul_single_ne A i (by decide : (1 : Fin 2) ≠ 0),
        Matrix.single_apply_of_col_ne _ _ (by decide : (1 : Fin 2) ≠ 0)],
      by simpa [mul_two_col_one, upper_mul_single_same,
        Matrix.single_apply_of_col_ne _ _ (by decide : (1 : Fin 2) ≠ 0),
        Matrix.single_apply] using (hA r).symm⟩

/-- For `f ≠ 0`, the stabilizer of `Matrix.single i 1 f` in `U_s(F) × U_2(F)` is isomorphic to
`P_{s, i} × U_2(F)`. -/
def unitriangularStabilizerSingleOneTwoEquiv {s : ℕ} {F : Type*} [Field F]
    {i : Fin s} {f : F} (hf : f ≠ 0) :
    unitriangularStabilizer (Matrix.single i (1 : Fin 2) f) ≃*
      (trivialColSubgroup s i F × upperUnitriangularGroup (Fin 2) F) where
  toFun g := (⟨g.1.1, (mem_unitriangularStabilizer_single_one_two_iff hf g.1).mp g.2⟩, g.1.2)
  invFun p :=
    ⟨(p.1.1, p.2), (mem_unitriangularStabilizer_single_one_two_iff hf (p.1.1, p.2)).mpr p.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Over a finite field `F`, the stabilizer of `Matrix.single i 1 f` (`f ≠ 0`) in
`U_s(F) × U_2(F)` has index `|F| ^ i.val`. -/
theorem index_unitriangularStabilizer_single_one_two {s : ℕ} {F : Type*} [Field F] [Fintype F]
    {i : Fin s} {f : F} (hf : f ≠ 0) :
    (unitriangularStabilizer (Matrix.single i (1 : Fin 2) f)).index =
      (Fintype.card F) ^ i.val := by
  refine index_eq_of_card_eq _ (unitriangularStabilizerSingleOneTwoEquiv hf) ?_
  have hsub := MulEquiv.subgroupCongr (trivialColSubgroup_eq_patternSubgroup s i F)
  rw [Nat.card_prod, Nat.card_prod, card_upperUnitriangularGroup s,
    card_upperUnitriangularGroup_two, Nat.card_congr hsub.toEquiv, card_patternSubgroup,
    mul_comm _ (Fintype.card F), mul_assoc, ← pow_add, card_trivialColPattern_add, mul_comm]

/-- Membership characterization for the stabilizer of `f₁ E_{i₁, 0} + f₂ E_{i₂, 1}` with
`i₂ < i₁` and `f₁, f₂ ≠ 0` in `U_s(F) × U_2(F)`. -/
theorem mem_unitriangularStabilizer_lengthTwo_gt_iff {s : ℕ} {F : Type*} [Field F]
    {i₁ i₂ : Fin s} (h : i₂ < i₁) {f₁ f₂ : F} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (g : upperUnitriangularGroup (Fin s) F × upperUnitriangularGroup (Fin 2) F) :
    g ∈ unitriangularStabilizer
        (Matrix.single i₁ (0 : Fin 2) f₁ + Matrix.single i₂ (1 : Fin 2) f₂) ↔
      g.1 ∈ trivialColSubgroup s i₁ F ∧ g.1 ∈ trivialColSubgroup s i₂ F ∧ g.2 = 1 := by
  rcases g with ⟨A, B⟩
  rw [mem_unitriangularStabilizer_iff, unitriangularAct_eq_iff, Matrix.mul_add,
    mem_trivialColSubgroup_iff, mem_trivialColSubgroup_iff, ← mul_col_eq_single_iff A hf₁,
    ← mul_col_eq_single_iff A hf₂, twoUpperUnitriangular_eq_one_iff B]
  constructor
  · intro heq
    have h1 : ∀ r : Fin s,
        ((A : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) r i₁ * f₁ = if i₁ = r then f₁ else 0 := by
      intro r
      have he := congrFun (congrFun heq r) 0
      rw [mul_two_col_zero, Matrix.add_apply, Matrix.add_apply, upper_mul_single_same,
        upper_mul_single_ne A i₂ (by decide : (1 : Fin 2) ≠ 0),
        Matrix.single_apply_of_col_ne _ _ (by decide : (1 : Fin 2) ≠ 0), add_zero, add_zero] at he
      simpa [Matrix.single_apply] using he.symm
    have hB01 : ((B : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 := by
      have he := congrFun (congrFun heq i₁) 1
      rw [mul_two_col_one, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
        upper_mul_single_ne A i₁ (by decide : (0 : Fin 2) ≠ 1), upper_mul_single_same, zero_add,
        Matrix.single_apply_of_col_ne _ _ (by decide : (1 : Fin 2) ≠ 0),
        Matrix.single_apply_of_col_ne _ _ (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add,
        Matrix.single_apply_same, Matrix.single_apply_of_row_ne h.ne, add_zero,
        isUpperTriangular A h, zero_mul] at he
      exact (mul_eq_zero.mp he).resolve_left hf₁
    have h2 : ∀ r : Fin s,
        ((A : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) r i₂ * f₂ = if i₂ = r then f₂ else 0 := by
      intro r
      have he := congrFun (congrFun heq r) 1
      rw [mul_two_col_one, hB01, mul_zero, zero_add, Matrix.add_apply, Matrix.add_apply,
        upper_mul_single_ne A i₁ (by decide : (0 : Fin 2) ≠ 1), upper_mul_single_same, zero_add,
        Matrix.single_apply_of_col_ne _ _ (by decide : (0 : Fin 2) ≠ 1), zero_add] at he
      simpa [Matrix.single_apply] using he.symm
    exact ⟨h1, h2, hB01⟩
  · rintro ⟨h1, h2, hB01⟩
    refine Matrix.ext fun r c ↦ ?_; revert c; rw [Fin.forall_fin_two]
    exact ⟨by simpa [mul_two_col_zero, upper_mul_single_same,
          upper_mul_single_ne A i₂ (by decide : (1 : Fin 2) ≠ 0),
          Matrix.single_apply_of_col_ne _ _ (by decide : (1 : Fin 2) ≠ 0),
          Matrix.single_apply] using (h1 r).symm,
      by simpa [mul_two_col_one, hB01, upper_mul_single_ne A i₁ (by decide : (0 : Fin 2) ≠ 1),
          upper_mul_single_same, Matrix.single_apply_of_col_ne _ _ (by decide : (0 : Fin 2) ≠ 1),
          Matrix.single_apply] using (h2 r).symm⟩

/-- For `i₂ < i₁` and `f₁, f₂ ≠ 0`, the stabilizer of `f₁ E_{i₁, 0} + f₂ E_{i₂, 1}` in
`U_s(F) × U_2(F)` is isomorphic to `P_{s, i₁} ⊓ P_{s, i₂}`. -/
def unitriangularStabilizerLengthTwoGtEquiv {s : ℕ} {F : Type*} [Field F]
    {i₁ i₂ : Fin s} (h : i₂ < i₁) {f₁ f₂ : F} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) :
    unitriangularStabilizer
        (Matrix.single i₁ (0 : Fin 2) f₁ + Matrix.single i₂ (1 : Fin 2) f₂) ≃*
      ((trivialColSubgroup s i₁ F ⊓ trivialColSubgroup s i₂ F : Subgroup _) : Type _) where
  toFun g :=
    ⟨g.1.1, Subgroup.mem_inf.mpr
      ⟨((mem_unitriangularStabilizer_lengthTwo_gt_iff h hf₁ hf₂ g.1).mp g.2).1,
        ((mem_unitriangularStabilizer_lengthTwo_gt_iff h hf₁ hf₂ g.1).mp g.2).2.1⟩⟩
  invFun A :=
    ⟨(A.1, 1), (mem_unitriangularStabilizer_lengthTwo_gt_iff h hf₁ hf₂ (A.1, 1)).mpr
      ⟨(Subgroup.mem_inf.mp A.2).1, (Subgroup.mem_inf.mp A.2).2, rfl⟩⟩
  left_inv g := Subtype.ext (Prod.ext rfl
    ((mem_unitriangularStabilizer_lengthTwo_gt_iff h hf₁ hf₂ g.1).mp g.2).2.2.symm)
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Over a finite field `F`, for `i₂ < i₁` and `f₁, f₂ ≠ 0`, the stabilizer of
`f₁ E_{i₁, 0} + f₂ E_{i₂, 1}` in `U_s(F) × U_2(F)` has index `|F| ^ (i₁.val + i₂.val + 1)`. -/
theorem index_unitriangularStabilizer_lengthTwo_gt {s : ℕ} {F : Type*} [Field F] [Fintype F]
    {i₁ i₂ : Fin s} (h : i₂ < i₁) {f₁ f₂ : F} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) :
    (unitriangularStabilizer
        (Matrix.single i₁ (0 : Fin 2) f₁ + Matrix.single i₂ (1 : Fin 2) f₂)).index =
      (Fintype.card F) ^ (i₁.val + i₂.val + 1) := by
  refine index_eq_of_card_eq _ (unitriangularStabilizerLengthTwoGtEquiv h hf₁ hf₂) ?_
  have hinf := trivialColSubgroup_inf_eq_patternSubgroup (s := s) (i₁ := i₁) (i₂ := i₂) (F := F)
  rw [Nat.card_prod, card_upperUnitriangularGroup s, card_upperUnitriangularGroup_two,
    Nat.card_congr (MulEquiv.subgroupCongr hinf).toEquiv, card_patternSubgroup, pow_succ,
    ← mul_assoc, ← pow_add, card_trivialColPattern_inter_add h]

/-- Membership characterization for the stabilizer of `f₁ E_{i₁, 0} + f₂ E_{i₂, 1}` with
`i₁ < i₂` and `f₁, f₂ ≠ 0` in `U_s(F) × U_2(F)`: the repaired condition at `(i₁, i₂)` is
`A i₁ i₂ = +(f₁ / f₂) * B 0 1`. -/
theorem mem_unitriangularStabilizer_lengthTwo_lt_iff {s : ℕ} {F : Type*} [Field F]
    {i₁ i₂ : Fin s} (h : i₁ < i₂) {f₁ f₂ : F} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (g : upperUnitriangularGroup (Fin s) F × upperUnitriangularGroup (Fin 2) F) :
    g ∈ unitriangularStabilizer
        (Matrix.single i₁ (0 : Fin 2) f₁ + Matrix.single i₂ (1 : Fin 2) f₂) ↔
      g.1 ∈ qSubgroup s i₁ i₂ h F ∧
        ((g.1 : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) i₁ i₂ =
          (f₁ / f₂) * ((g.2 : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 := by
  rcases g with ⟨A, B⟩
  rw [mem_unitriangularStabilizer_iff, unitriangularAct_eq_iff, Matrix.mul_add, mem_qSubgroup_iff]
  constructor
  · intro heq
    have h1 : ∀ y < i₁, ((A : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) y i₁ = 0 := by
      rw [← mul_col_eq_single_iff A hf₁]
      intro r
      have he := congrFun (congrFun heq r) 0
      rw [mul_two_col_zero, Matrix.add_apply, Matrix.add_apply, upper_mul_single_same,
        upper_mul_single_ne A i₂ (by decide : (1 : Fin 2) ≠ 0),
        Matrix.single_apply_of_col_ne _ _ (by decide : (1 : Fin 2) ≠ 0), add_zero, add_zero] at he
      simpa [Matrix.single_apply] using he.symm
    have h2 : ∀ x < i₂, x ≠ i₁ → ((A : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) x i₂ = 0 := by
      intro x hx hne
      have he := congrFun (congrFun heq x) 1
      rw [mul_two_col_one, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
        upper_mul_single_ne A i₁ (by decide : (0 : Fin 2) ≠ 1), upper_mul_single_same, zero_add,
        Matrix.single_apply_of_col_ne _ _ (by decide : (1 : Fin 2) ≠ 0),
        Matrix.single_apply_of_col_ne _ _ (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add,
        Matrix.single_apply_of_row_ne hne.symm, zero_mul, zero_add,
        Matrix.single_apply_of_row_ne hx.ne'] at he
      exact (mul_eq_zero.mp he.symm).resolve_right hf₂
    have h12 : ((A : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) i₁ i₂ =
        (f₁ / f₂) * ((B : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 := by
      have he := congrFun (congrFun heq i₁) 1
      rw [mul_two_col_one, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
        upper_mul_single_ne A i₁ (by decide : (0 : Fin 2) ≠ 1), upper_mul_single_same, zero_add,
        Matrix.single_apply_of_col_ne _ _ (by decide : (1 : Fin 2) ≠ 0),
        Matrix.single_apply_of_col_ne _ _ (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add,
        Matrix.single_apply_same, Matrix.single_apply_of_row_ne h.ne', add_zero] at he
      have hmul : ((A : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) i₁ i₂ * f₂ =
          f₁ * ((B : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 := he.symm
      rw [← mul_div_cancel_right₀ (((A : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) i₁ i₂) hf₂,
        hmul, div_mul_eq_mul_div]
    exact ⟨⟨h1, h2⟩, h12⟩
  · rintro ⟨⟨h1, h2⟩, h12⟩
    refine Matrix.ext fun r c ↦ ?_; revert c; rw [Fin.forall_fin_two]; constructor
    · simpa [mul_two_col_zero, upper_mul_single_same,
        upper_mul_single_ne A i₂ (by decide : (1 : Fin 2) ≠ 0),
        Matrix.single_apply_of_col_ne _ _ (by decide : (1 : Fin 2) ≠ 0),
        Matrix.single_apply] using ((mul_col_eq_single_iff A hf₁).mpr h1 r).symm
    · rw [mul_two_col_one, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
        upper_mul_single_ne A i₁ (by decide : (0 : Fin 2) ≠ 1), upper_mul_single_same, zero_add,
        Matrix.single_apply_of_col_ne _ _ (by decide : (1 : Fin 2) ≠ 0),
        Matrix.single_apply_of_col_ne _ _ (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
      by_cases hr1 : r = i₁
      · subst hr1
        rw [Matrix.single_apply_same, Matrix.single_apply_of_row_ne h.ne', add_zero, h12]
        field_simp
      · rw [Matrix.single_apply_of_row_ne (Ne.symm hr1), zero_mul, zero_add]
        rcases lt_trichotomy r i₂ with hri | rfl | hir
        · rw [h2 r hri hr1, zero_mul, Matrix.single_apply_of_row_ne hri.ne']
        · rw [apply_diag A, one_mul, Matrix.single_apply_same]
        · rw [isUpperTriangular A hir, zero_mul, Matrix.single_apply_of_row_ne hir.ne]

/-- For `i₁ < i₂` and `f₁, f₂ ≠ 0`, the stabilizer of `f₁ E_{i₁, 0} + f₂ E_{i₂, 1}` in
`U_s(F) × U_2(F)` is isomorphic to `Q_{s, i₁, i₂}`. -/
noncomputable def unitriangularStabilizerLengthTwoLtEquiv {s : ℕ} {F : Type*} [Field F]
    {i₁ i₂ : Fin s} (h : i₁ < i₂) {f₁ f₂ : F} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) :
    unitriangularStabilizer
        (Matrix.single i₁ (0 : Fin 2) f₁ + Matrix.single i₂ (1 : Fin 2) f₂) ≃*
      qSubgroup s i₁ i₂ h F := by
  let φ :
      unitriangularStabilizer
          (Matrix.single i₁ (0 : Fin 2) f₁ + Matrix.single i₂ (1 : Fin 2) f₂) →*
        qSubgroup s i₁ i₂ h F :=
    { toFun g := ⟨g.1.1, ((mem_unitriangularStabilizer_lengthTwo_lt_iff h hf₁ hf₂ g.1).mp g.2).1⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  refine MulEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro g₁ g₂ heq
    have hA : g₁.1.1 = g₂.1.1 := congrArg Subtype.val heq
    have h1 := ((mem_unitriangularStabilizer_lengthTwo_lt_iff h hf₁ hf₂ g₁.1).mp g₁.2).2
    have h2 := ((mem_unitriangularStabilizer_lengthTwo_lt_iff h hf₁ hf₂ g₂.1).mp g₂.2).2
    have hB01 :
        ((g₁.1.2 : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 =
          ((g₂.1.2 : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 := by
      apply mul_left_cancel₀ (div_ne_zero hf₁ hf₂)
      calc
        (f₁ / f₂) * ((g₁.1.2 : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1
            = ((g₁.1.1 : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) i₁ i₂ := h1.symm
        _ = ((g₂.1.1 : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) i₁ i₂ := by rw [hA]
        _ = (f₁ / f₂) * ((g₂.1.2 : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 := h2
    rw [← twoUpperUnitriangularEquiv_apply g₁.1.2, ← twoUpperUnitriangularEquiv_apply g₂.1.2]
      at hB01
    exact Subtype.ext (Prod.ext hA
      (twoUpperUnitriangularEquiv.injective (Multiplicative.toAdd.injective hB01)))
  · intro A
    let B : upperUnitriangularGroup (Fin 2) F :=
      twoUpperUnitriangularEquiv.symm (Multiplicative.ofAdd
        ((f₂ / f₁) * ((A.1 : GL (Fin s) F) : Matrix (Fin s) (Fin s) F) i₁ i₂))
    refine ⟨⟨(A.1, B), (mem_unitriangularStabilizer_lengthTwo_lt_iff h hf₁ hf₂ (A.1, B)).mpr
      ⟨A.2, by simp only [B, twoUpperUnitriangularEquiv_symm_apply, toAdd_ofAdd]; field_simp⟩⟩,
      rfl⟩

/-- Over a finite field `F`, for `i₁ < i₂` and `f₁, f₂ ≠ 0`, the stabilizer of
`f₁ E_{i₁, 0} + f₂ E_{i₂, 1}` in `U_s(F) × U_2(F)` has index `|F| ^ (i₁.val + i₂.val)`. -/
theorem index_unitriangularStabilizer_lengthTwo_lt {s : ℕ} {F : Type*} [Field F] [Fintype F]
    {i₁ i₂ : Fin s} (h : i₁ < i₂) {f₁ f₂ : F} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) :
    (unitriangularStabilizer
        (Matrix.single i₁ (0 : Fin 2) f₁ + Matrix.single i₂ (1 : Fin 2) f₂)).index =
      (Fintype.card F) ^ (i₁.val + i₂.val) := by
  refine index_eq_of_card_eq _ (unitriangularStabilizerLengthTwoLtEquiv h hf₁ hf₂) ?_
  rw [Nat.card_prod, card_upperUnitriangularGroup s, card_upperUnitriangularGroup_two,
    Nat.card_congr (MulEquiv.subgroupCongr (qSubgroup_eq_patternSubgroup s i₁ i₂ h F)).toEquiv,
    card_patternSubgroup, ← pow_add, card_qPattern_add h, pow_succ]

/-- Counterexample over `ZMod 3` witnessing the sign discrepancy in `arXiv:2201.07071v1`,
Section 3 (line 380): with `s = 2`, `i₁ = 0`, `i₂ = 1`, `f₁ = f₂ = 1`, `b_{0, 1} = 1`, and
`a_{0, 1} = -1`, the matrix pair `(A, B)` satisfies `A ∈ Q_{2, 0, 1}` and
`a_{0, 1} = -(f₁ * f₂⁻¹) b_{0, 1}`, yet `(A, B)` does not stabilize `T = E_{0, 0} + E_{1, 1}`. -/
theorem stabilizer_lengthTwo_sign_counterexample :
    let i₁ : Fin 2 := 0
    let i₂ : Fin 2 := 1
    let h₁₂ : i₁ < i₂ := by decide
    let f₁ : ZMod 3 := 1
    let f₂ : ZMod 3 := 1
    let T : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
      Matrix.single i₁ (0 : Fin 2) f₁ + Matrix.single i₂ (1 : Fin 2) f₂
    let A : upperUnitriangularGroup (Fin 2) (ZMod 3) := upperTransvection h₁₂ (-1)
    let B : upperUnitriangularGroup (Fin 2) (ZMod 3) := upperTransvection h₁₂ 1
    IsQuasimonomial T ∧
      A ∈ qSubgroup 2 i₁ i₂ h₁₂ (ZMod 3) ∧
      ((A : GL (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)) i₁ i₂ =
        -(f₁ * f₂⁻¹) * ((B : GL (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 1 ∧
      (A, B) ∉ unitriangularStabilizer T := by
  intro i₁ i₂ h₁₂ f₁ f₂ T A B
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isQuasimonomial_def]
    refine ⟨fun r c₁ c₂ h₁ h₂ ↦ ?_, fun r₁ r₂ c h₁ h₂ ↦ ?_⟩
    · fin_cases r <;> fin_cases c₁ <;> fin_cases c₂ <;> simp [T, i₁, i₂, f₁, f₂] at h₁ h₂ ⊢
    · fin_cases r₁ <;> fin_cases r₂ <;> fin_cases c <;> simp [T, i₁, i₂, f₁, f₂] at h₁ h₂ ⊢
  · rw [mem_qSubgroup_iff]
    exact ⟨fun y hy ↦ absurd hy (Fin.not_lt_zero y),
      fun x hx hne ↦ absurd (Fin.ext (by change x.val < 1 at hx; change x.val = 0; omega)) hne⟩
  · rw [upperTransvection_apply_same h₁₂, upperTransvection_apply_same h₁₂]
    change (-1 : ZMod 3) = -(1 * (1 : ZMod 3)⁻¹) * 1
    rw [ZMod.inv_one]; decide
  · intro hmem
    rw [mem_unitriangularStabilizer_iff, unitriangularAct_eq_iff] at hmem
    have he := congrFun (congrFun hmem 0) 1
    rw [mul_two_col_one] at he
    simp only [T, i₁, i₂, f₁, f₂, Matrix.add_apply, Matrix.mul_add,
      upper_mul_single_ne A 0 (by decide : (0 : Fin 2) ≠ 1), upper_mul_single_same, zero_add,
      Matrix.single_apply_same, Matrix.single_apply_of_row_ne (by decide : (1 : Fin 2) ≠ 0),
      add_zero] at he
    rw [upperTransvection_apply_same h₁₂, upperTransvection_apply_same h₁₂] at he
    exact absurd he (by decide)

private lemma isQuasimonomial_single_pair {s : ℕ} {F : Type*} [Ring F]
    {i₁ i₂ : Fin s} (hne : i₁ ≠ i₂) (a b : F) :
    IsQuasimonomial (Matrix.single i₁ (0 : Fin 2) a + Matrix.single i₂ (1 : Fin 2) b) := by
  have hsupp : ∀ r c,
      (Matrix.single i₁ (0 : Fin 2) a + Matrix.single i₂ (1 : Fin 2) b) r c ≠ 0 →
        (r = i₁ ∧ c = 0) ∨ (r = i₂ ∧ c = 1) := by
    intro r c hc; by_contra hnot; push Not at hnot; apply hc
    rw [Matrix.add_apply, Matrix.single_apply, Matrix.single_apply]
    split_ifs <;> simp_all
  rw [isQuasimonomial_def]
  refine ⟨fun r c₁ c₂ h₁ h₂ ↦ ?_, fun r₁ r₂ c h₁ h₂ ↦ ?_⟩
  · rcases hsupp r c₁ h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hsupp r c₂ h₂ with ⟨h', rfl⟩ | ⟨h', rfl⟩ <;>
      first | rfl | exact absurd h' hne | exact absurd h'.symm hne
  · rcases hsupp r₁ c h₁ with ⟨rfl, hc1⟩ | ⟨rfl, hc1⟩ <;>
      rcases hsupp r₂ c h₂ with ⟨rfl, hc2⟩ | ⟨rfl, hc2⟩ <;>
      first | rfl | exact absurd (hc1.symm.trans hc2) (by decide)

private def optionCol {s : ℕ} {F : Type*} [Zero F] (o : Option (Fin s × {x : F // x ≠ 0}))
    (r : Fin s) : F :=
  match o with
  | none => 0
  | some (i, c) => if i = r then c.1 else 0

private lemma optionCol_inj {s : ℕ} {F : Type*} [Zero F]
    {o₁ o₂ : Option (Fin s × {x : F // x ≠ 0})}
    (hr : ∀ r : Fin s, optionCol o₁ r = optionCol o₂ r) : o₁ = o₂ := by
  rcases o₁ with _ | ⟨i, c⟩ <;> rcases o₂ with _ | ⟨j, d⟩
  · rfl
  · exact absurd (hr j).symm (by simp [optionCol, d.2])
  · exact absurd (hr i) (by simp [optionCol, c.2])
  · have hij : i = j := by
      by_contra hne
      have hri := hr i
      simp only [optionCol, ↓reduceIte] at hri
      rw [ite_eq_right (fun hji ↦ absurd hji.symm hne)] at hri
      exact c.2 hri
    subst hij
    exact congrArg some (Prod.ext rfl (Subtype.ext (by simpa [optionCol] using hr i)))

private lemma sum_quasimonomialFinset_two {M : Type*} [AddCommMonoid M] (s : ℕ) (F : Type*)
    [Field F] [Fintype F] [DecidableEq F] (g : Matrix (Fin s) (Fin 2) F → M) :
    ∑ T ∈ quasimonomialFinset s 2 F, g T =
      g 0 +
      (∑ i : Fin s, ∑ c : {x : F // x ≠ 0}, g (Matrix.single i (0 : Fin 2) c.1)) +
      (∑ i : Fin s, ∑ c : {x : F // x ≠ 0}, g (Matrix.single i (1 : Fin 2) c.1)) +
      (∑ p ∈ (Finset.univ : Finset (Fin s × Fin s)).filter (fun p ↦ p.2 < p.1),
        ∑ c₁ : {x : F // x ≠ 0}, ∑ c₂ : {x : F // x ≠ 0},
          g (Matrix.single p.1 (0 : Fin 2) c₁.1 + Matrix.single p.2 (1 : Fin 2) c₂.1)) +
      (∑ p ∈ (Finset.univ : Finset (Fin s × Fin s)).filter (fun p ↦ p.1 < p.2),
        ∑ c₁ : {x : F // x ≠ 0}, ∑ c₂ : {x : F // x ≠ 0},
          g (Matrix.single p.1 (0 : Fin 2) c₁.1 + Matrix.single p.2 (1 : Fin 2) c₂.1)) := by
  let NZ := {x : F // x ≠ 0}
  let Pgt := {p : Fin s × Fin s // p.2 < p.1}
  let Plt := {p : Fin s × Fin s // p.1 < p.2}
  let Rep := Unit ⊕ (Fin s × NZ) ⊕ (Fin s × NZ) ⊕ (Pgt × NZ × NZ) ⊕ (Plt × NZ × NZ)
  let toMat : Rep → Matrix (Fin s) (Fin 2) F
    | Sum.inl () => 0
    | Sum.inr (Sum.inl (i, c)) => Matrix.single i (0 : Fin 2) c.1
    | Sum.inr (Sum.inr (Sum.inl (i, c))) => Matrix.single i (1 : Fin 2) c.1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, c₁, c₂)))) =>
        Matrix.single p.1.1 (0 : Fin 2) c₁.1 + Matrix.single p.1.2 (1 : Fin 2) c₂.1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (p, c₁, c₂)))) =>
        Matrix.single p.1.1 (0 : Fin 2) c₁.1 + Matrix.single p.1.2 (1 : Fin 2) c₂.1
  let row0? : Rep → Option (Fin s × NZ)
    | Sum.inl () => none
    | Sum.inr (Sum.inl (i, c)) => some (i, c)
    | Sum.inr (Sum.inr (Sum.inl _)) => none
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, c₁, _)))) => some (p.1.1, c₁)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (p, c₁, _)))) => some (p.1.1, c₁)
  let row1? : Rep → Option (Fin s × NZ)
    | Sum.inl () => none
    | Sum.inr (Sum.inl _) => none
    | Sum.inr (Sum.inr (Sum.inl (i, c))) => some (i, c)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, _, c₂)))) => some (p.1.2, c₂)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (p, _, c₂)))) => some (p.1.2, c₂)
  have hcol0_eq : ∀ x r, toMat x r 0 = optionCol (row0? x) r := by
    rintro (⟨⟩ | ⟨i, c⟩ | ⟨i, c⟩ | ⟨p, c₁, c₂⟩ | ⟨p, c₁, c₂⟩) r <;>
      simp [toMat, row0?, optionCol, Matrix.single_apply]
  have hcol1_eq : ∀ x r, toMat x r 1 = optionCol (row1? x) r := by
    rintro (⟨⟩ | ⟨i, c⟩ | ⟨i, c⟩ | ⟨p, c₁, c₂⟩ | ⟨p, c₁, c₂⟩) r <;>
      simp [toMat, row1?, optionCol, Matrix.single_apply]
  have hinj : Function.Injective toMat := by
    intro x y h
    have h0 := optionCol_inj fun r ↦
      (hcol0_eq x r).symm.trans ((congrFun (congrFun h r) 0).trans (hcol0_eq y r))
    have h1 := optionCol_inj fun r ↦
      (hcol1_eq x r).symm.trans ((congrFun (congrFun h r) 1).trans (hcol1_eq y r))
    rcases x with ⟨⟩ | ⟨i₁, c₁⟩ | ⟨i₁, c₁⟩ | ⟨⟨⟨i₁, i₂⟩, h12⟩, c₁, c₂⟩ |
      ⟨⟨⟨i₁, i₂⟩, h12⟩, c₁, c₂⟩ <;>
      rcases y with ⟨⟩ | ⟨j₁, d₁⟩ | ⟨j₁, d₁⟩ | ⟨⟨⟨j₁, j₂⟩, h34⟩, d₁, d₂⟩ |
      ⟨⟨⟨j₁, j₂⟩, h34⟩, d₁, d₂⟩ <;>
      simp only [row0?, row1?, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h0 h1
    · rfl
    · simp [h0]
    · simp [h1]
    · rcases h0 with ⟨rfl, rfl⟩; rcases h1 with ⟨rfl, rfl⟩; rfl
    · rcases h0 with ⟨rfl, _⟩; rcases h1 with ⟨rfl, _⟩; exact absurd h12 (lt_asymm h34)
    · rcases h0 with ⟨rfl, _⟩; rcases h1 with ⟨rfl, _⟩; exact absurd h12 (lt_asymm h34)
    · rcases h0 with ⟨rfl, rfl⟩; rcases h1 with ⟨rfl, rfl⟩; rfl
  have heq : quasimonomialFinset s 2 F = Finset.univ.image toMat := by
    ext T
    simp only [mem_quasimonomialFinset_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hT
      by_cases hc0 : ∃ i₁ : Fin s, T i₁ 0 ≠ 0
      · obtain ⟨i₁, hi₁⟩ := hc0
        by_cases hc1 : ∃ i₂ : Fin s, T i₂ 1 ≠ 0
        · obtain ⟨i₂, hi₂⟩ := hc1
          have hne : i₁ ≠ i₂ := fun he ↦
            absurd (hT.col_eq_of_ne_zero (he ▸ hi₁) hi₂) (by decide)
          have hTeq : T = Matrix.single i₁ (0 : Fin 2) (T i₁ 0) +
              Matrix.single i₂ (1 : Fin 2) (T i₂ 1) := by
            refine Matrix.ext fun r c ↦ ?_; revert c; rw [Fin.forall_fin_two]; constructor
            · by_cases hr : r = i₁
              · subst hr; simp
              · simp [hT.eq_zero_of_ne_row hi₁ hr, Ne.symm hr]
            · by_cases hr : r = i₂
              · subst hr; simp
              · simp [hT.eq_zero_of_ne_row hi₂ hr, Ne.symm hr]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr
              (⟨(i₁, i₂), hlt⟩, ⟨T i₁ 0, hi₁⟩, ⟨T i₂ 1, hi₂⟩)))), hTeq.symm⟩
          · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl
              (⟨(i₁, i₂), hgt⟩, ⟨T i₁ 0, hi₁⟩, ⟨T i₂ 1, hi₂⟩)))), hTeq.symm⟩
        · push Not at hc1
          refine ⟨Sum.inr (Sum.inl (i₁, ⟨T i₁ 0, hi₁⟩)), Matrix.ext fun r c ↦ ?_⟩
          revert c; rw [Fin.forall_fin_two]; constructor
          · by_cases hr : r = i₁
            · subst hr; simp [toMat]
            · simp [toMat, hT.eq_zero_of_ne_row hi₁ hr, Ne.symm hr]
          · simp [toMat, hc1 r]
      · push Not at hc0
        by_cases hc1 : ∃ i₂ : Fin s, T i₂ 1 ≠ 0
        · obtain ⟨i₂, hi₂⟩ := hc1
          refine ⟨Sum.inr (Sum.inr (Sum.inl (i₂, ⟨T i₂ 1, hi₂⟩))), Matrix.ext fun r c ↦ ?_⟩
          revert c; rw [Fin.forall_fin_two]; constructor
          · simp [toMat, hc0 r]
          · by_cases hr : r = i₂
            · subst hr; simp [toMat]
            · simp [toMat, hT.eq_zero_of_ne_row hi₂ hr, Ne.symm hr]
        · push Not at hc1
          refine ⟨Sum.inl (), Matrix.ext fun r c ↦ ?_⟩
          revert c; rw [Fin.forall_fin_two]; exact ⟨(hc0 r).symm, (hc1 r).symm⟩
    · rintro ⟨x, rfl⟩
      rcases x with ⟨⟩ | ⟨i, c⟩ | ⟨i, c⟩ | ⟨⟨⟨i₁, i₂⟩, h12⟩, c₁, c₂⟩ |
        ⟨⟨⟨i₁, i₂⟩, h12⟩, c₁, c₂⟩
      · exact isQuasimonomial_zero
      · exact isQuasimonomial_single i (0 : Fin 2) c.1
      · exact isQuasimonomial_single i (1 : Fin 2) c.1
      · exact isQuasimonomial_single_pair h12.ne' c₁.1 c₂.1
      · exact isQuasimonomial_single_pair h12.ne c₁.1 c₂.1
  rw [heq, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
  change (∑ x : Unit ⊕ (Fin s × NZ) ⊕ (Fin s × NZ) ⊕ (Pgt × NZ × NZ) ⊕ (Plt × NZ × NZ),
    g (toMat x)) = _
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
  dsimp only [toMat]
  let Sgt := (Finset.univ : Finset (Fin s × Fin s)).filter fun p ↦ p.2 < p.1
  let Slt := (Finset.univ : Finset (Fin s × Fin s)).filter fun p ↦ p.1 < p.2
  let eGt : Pgt ≃ ↥Sgt := Equiv.subtypeEquivRight fun p ↦ by simp [Sgt]
  let eLt : Plt ≃ ↥Slt := Equiv.subtypeEquivRight fun p ↦ by simp [Slt]
  let fPair : Fin s × Fin s → M := fun p ↦
    ∑ c₁ : NZ, ∑ c₂ : NZ,
      g (Matrix.single p.1 (0 : Fin 2) c₁.1 + Matrix.single p.2 (1 : Fin 2) c₂.1)
  have hgt : (∑ p : Pgt, fPair p.1) = ∑ p ∈ Sgt, fPair p :=
    (Fintype.sum_equiv eGt (fun p : Pgt ↦ fPair p.1) (fun p : ↥Sgt ↦ fPair p.1)
      (fun _ ↦ rfl)).trans (Finset.sum_coe_sort Sgt fPair)
  have hlt : (∑ p : Plt, fPair p.1) = ∑ p ∈ Slt, fPair p :=
    (Fintype.sum_equiv eLt (fun p : Plt ↦ fPair p.1) (fun p : ↥Slt ↦ fPair p.1)
      (fun _ ↦ rfl)).trans (Finset.sum_coe_sort Slt fPair)
  change g 0 + _ = _
  rw [hgt, hlt]
  abel

/-- **Case 2 character-degree reduction** (Eq. (3.7)): for every finite field `F`, `n ≥ 4`,
and `k : ℕ`, with `q = Fintype.card F`,
`N_k(U_n(F)) = q N_k(U_{n - 1}(F)) + N_{k / q}(U_{n - 1}(F)) - N_{k / q}(U_{n - 2}(F)) + ...`. -/
theorem numIrredChar_case2_eq_s3 {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 4 ≤ n)
    (k : ℕ) :
    (numIrredCharOfDegree (upperUnitriangularGroup (Fin n) F) k : ℤ) =
      (Fintype.card F : ℤ) *
          numIrredCharOfDegree (upperUnitriangularGroup (Fin (n - 1)) F) k +
        numIrredCharDiv (upperUnitriangularGroup (Fin (n - 1)) F) k (Fintype.card F) -
        numIrredCharDiv (upperUnitriangularGroup (Fin (n - 2)) F) k (Fintype.card F) +
        (((Fintype.card F : ℤ) - 1) ^ 2) *
          ∑ p ∈ (Finset.univ : Finset (Fin (n - 2) × Fin (n - 2))).filter (fun p ↦ p.2 < p.1),
            (numIrredCharDiv
              (trivialColSubgroup (n - 2) p.1 F ⊓
                trivialColSubgroup (n - 2) p.2 F : Subgroup _)
              k (Fintype.card F ^ (p.1.val + p.2.val + 1)) : ℤ) +
        (((Fintype.card F : ℤ) - 1) ^ 2) *
          ∑ p ∈ (Finset.univ : Finset (Fin (n - 2) × Fin (n - 2))).filter (fun p ↦ p.1 < p.2),
            (if h : p.1 < p.2 then
              (numIrredCharDiv (qSubgroup (n - 2) p.1 p.2 h F) k
                (Fintype.card F ^ (p.1.val + p.2.val)) : ℤ)
            else 0) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
  let e := (Fin.castOrderIso (Nat.add_comm (m + 2) 2)).reindexUpperUnitriangularGroup F
  have h0 :
      numIrredCharDiv (unitriangularStabilizer (0 : Matrix (Fin (m + 2)) (Fin 2) F)) k
        (unitriangularStabilizer (0 : Matrix (Fin (m + 2)) (Fin 2) F)).index =
      Fintype.card F *
        numIrredCharOfDegree (upperUnitriangularGroup (Fin (m + 2)) F) k := by
    rw [index_unitriangularStabilizer_zero, numIrredCharDiv_one,
      numIrredCharOfDegree_congr (unitriangularStabilizerZeroTwoEquiv (m + 2) F) k,
      numIrredCharOfDegree_prod_of_isMulCommutative, card_upperUnitriangularGroup_two,
      mul_comm]
  have hcol0 :
      (∑ i : Fin (m + 2), ∑ c : {x : F // x ≠ 0},
        numIrredCharDiv (unitriangularStabilizer (Matrix.single i (0 : Fin 2) c.1)) k
          (unitriangularStabilizer (Matrix.single i (0 : Fin 2) c.1)).index) =
      (Fintype.card F - 1) * ∑ i : Fin (m + 2),
        numIrredCharDiv (trivialColSubgroup (m + 2) i F) k (Fintype.card F ^ (i.val + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcongr : ∀ c : {x : F // x ≠ 0},
        numIrredCharDiv (unitriangularStabilizer (Matrix.single i (0 : Fin 2) c.1)) k
          (unitriangularStabilizer (Matrix.single i (0 : Fin 2) c.1)).index =
        numIrredCharDiv (trivialColSubgroup (m + 2) i F) k
          (Fintype.card F ^ (i.val + 1)) := fun c ↦ by
      rw [index_unitriangularStabilizer_single_zero_two c.2]
      exact numIrredCharDiv_congr (unitriangularStabilizerSingleZeroTwoEquiv c.2) k _
    simp_rw [hcongr, sum_nonzero_const]
  have hcol1 :
      (∑ i : Fin (m + 2), ∑ c : {x : F // x ≠ 0},
        numIrredCharDiv (unitriangularStabilizer (Matrix.single i (1 : Fin 2) c.1)) k
          (unitriangularStabilizer (Matrix.single i (1 : Fin 2) c.1)).index) =
      Fintype.card F * ((Fintype.card F - 1) * ∑ i : Fin (m + 2),
        numIrredCharDiv (trivialColSubgroup (m + 2) i F) k (Fintype.card F ^ i.val)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcongr : ∀ c : {x : F // x ≠ 0},
        numIrredCharDiv (unitriangularStabilizer (Matrix.single i (1 : Fin 2) c.1)) k
          (unitriangularStabilizer (Matrix.single i (1 : Fin 2) c.1)).index =
        Fintype.card F *
          numIrredCharDiv (trivialColSubgroup (m + 2) i F) k (Fintype.card F ^ i.val) :=
      fun c ↦ by
        rw [index_unitriangularStabilizer_single_one_two c.2,
          numIrredCharDiv_congr (unitriangularStabilizerSingleOneTwoEquiv c.2) k _,
          numIrredCharDiv_prod_of_isMulCommutative, card_upperUnitriangularGroup_two]
    simp_rw [hcongr, sum_nonzero_const]; ring
  have hgt :
      (∑ p ∈ (Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter (fun p ↦ p.2 < p.1),
        ∑ c₁ : {x : F // x ≠ 0}, ∑ c₂ : {x : F // x ≠ 0},
          numIrredCharDiv
            (unitriangularStabilizer
              (Matrix.single p.1 (0 : Fin 2) c₁.1 + Matrix.single p.2 (1 : Fin 2) c₂.1)) k
            (unitriangularStabilizer
              (Matrix.single p.1 (0 : Fin 2) c₁.1 +
                Matrix.single p.2 (1 : Fin 2) c₂.1)).index) =
      (Fintype.card F - 1) ^ 2 *
        ∑ p ∈ (Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter (fun p ↦ p.2 < p.1),
          numIrredCharDiv
            (trivialColSubgroup (m + 2) p.1 F ⊓ trivialColSubgroup (m + 2) p.2 F : Subgroup _)
            k (Fintype.card F ^ (p.1.val + p.2.val + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_lt : p.2 < p.1 := (Finset.mem_filter.mp hp).2
    have hcongr : ∀ c₁ c₂ : {x : F // x ≠ 0},
        numIrredCharDiv
          (unitriangularStabilizer
            (Matrix.single p.1 (0 : Fin 2) c₁.1 + Matrix.single p.2 (1 : Fin 2) c₂.1)) k
          (unitriangularStabilizer
            (Matrix.single p.1 (0 : Fin 2) c₁.1 +
              Matrix.single p.2 (1 : Fin 2) c₂.1)).index =
        numIrredCharDiv
          (trivialColSubgroup (m + 2) p.1 F ⊓ trivialColSubgroup (m + 2) p.2 F : Subgroup _)
          k (Fintype.card F ^ (p.1.val + p.2.val + 1)) := fun c₁ c₂ ↦ by
      rw [index_unitriangularStabilizer_lengthTwo_gt hp_lt c₁.2 c₂.2]
      exact numIrredCharDiv_congr (unitriangularStabilizerLengthTwoGtEquiv hp_lt c₁.2 c₂.2) k _
    simp_rw [hcongr, sum_nonzero_const, sq, mul_assoc]
  have hlt :
      (∑ p ∈ (Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter (fun p ↦ p.1 < p.2),
        ∑ c₁ : {x : F // x ≠ 0}, ∑ c₂ : {x : F // x ≠ 0},
          numIrredCharDiv
            (unitriangularStabilizer
              (Matrix.single p.1 (0 : Fin 2) c₁.1 + Matrix.single p.2 (1 : Fin 2) c₂.1)) k
            (unitriangularStabilizer
              (Matrix.single p.1 (0 : Fin 2) c₁.1 +
                Matrix.single p.2 (1 : Fin 2) c₂.1)).index) =
      (Fintype.card F - 1) ^ 2 *
        ∑ p ∈ (Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter (fun p ↦ p.1 < p.2),
          (if h : p.1 < p.2 then
            numIrredCharDiv (qSubgroup (m + 2) p.1 p.2 h F) k
              (Fintype.card F ^ (p.1.val + p.2.val))
          else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hcongr : ∀ c₁ c₂ : {x : F // x ≠ 0},
        numIrredCharDiv
          (unitriangularStabilizer
            (Matrix.single p.1 (0 : Fin 2) c₁.1 + Matrix.single p.2 (1 : Fin 2) c₂.1)) k
          (unitriangularStabilizer
            (Matrix.single p.1 (0 : Fin 2) c₁.1 +
              Matrix.single p.2 (1 : Fin 2) c₂.1)).index =
        if h : p.1 < p.2 then
          numIrredCharDiv (qSubgroup (m + 2) p.1 p.2 h F) k (Fintype.card F ^ (p.1.val + p.2.val))
        else 0 := fun c₁ c₂ ↦ by
      rw [index_unitriangularStabilizer_lengthTwo_lt hp_lt c₁.2 c₂.2]
      simp only [hp_lt, ↓reduceDIte]
      exact numIrredCharDiv_congr (unitriangularStabilizerLengthTwoLtEquiv hp_lt c₁.2 c₂.2) k _
    simp_rw [hcongr, sum_nonzero_const, sq, mul_assoc]
  have hcol0_id :
      (Fintype.card F - 1) * ∑ i : Fin (m + 2), numIrredCharDiv (trivialColSubgroup (m + 2) i F) k
          (Fintype.card F ^ (i.val + 1)) +
        numIrredCharDiv (upperUnitriangularGroup (Fin (m + 2)) F) k (Fintype.card F) =
      numIrredCharDiv (upperUnitriangularGroup (Fin (m + 3)) F) k (Fintype.card F) := by
    have h1 := numIrredCharDiv_case1 (F := F) (m + 2) k (Fintype.card F)
    refine Eq.trans ?_ h1.symm
    congr 1; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']
  have hcol1_id :
      Fintype.card F * numIrredCharOfDegree (upperUnitriangularGroup (Fin (m + 2)) F) k +
        Fintype.card F * ((Fintype.card F - 1) * ∑ i : Fin (m + 2),
          numIrredCharDiv (trivialColSubgroup (m + 2) i F) k (Fintype.card F ^ i.val)) =
      Fintype.card F *
        numIrredCharOfDegree (upperUnitriangularGroup (Fin (m + 3)) F) k := by
    rw [← mul_add, add_comm, numIrredChar_case1 (F := F) (m + 2) k]
  have hnat :
      numIrredCharOfDegree (upperUnitriangularGroup (Fin (m + 4)) F) k +
        numIrredCharDiv (upperUnitriangularGroup (Fin (m + 2)) F) k (Fintype.card F) =
      Fintype.card F * numIrredCharOfDegree (upperUnitriangularGroup (Fin (m + 3)) F) k +
        numIrredCharDiv (upperUnitriangularGroup (Fin (m + 3)) F) k (Fintype.card F) +
        (Fintype.card F - 1) ^ 2 *
          ∑ p ∈ (Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter (fun p ↦ p.2 < p.1),
            numIrredCharDiv
              (trivialColSubgroup (m + 2) p.1 F ⊓ trivialColSubgroup (m + 2) p.2 F : Subgroup _)
              k (Fintype.card F ^ (p.1.val + p.2.val + 1)) +
        (Fintype.card F - 1) ^ 2 *
          ∑ p ∈ (Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter (fun p ↦ p.1 < p.2),
            (if h : p.1 < p.2 then
              numIrredCharDiv (qSubgroup (m + 2) p.1 p.2 h F) k
                (Fintype.card F ^ (p.1.val + p.2.val))
            else 0) := by
    rw [numIrredCharOfDegree_congr e k,
      numIrredCharOfDegree_upperUnitriangularGroup_add_eq_sum_div 2 (m + 2) k,
      sum_quasimonomialFinset_two, h0, hcol0, hcol1, hgt, hlt]
    linarith [hcol0_id, hcol1_id]
  have hcast : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 :=
    Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card)
  have hz := congrArg (Nat.cast : ℕ → ℤ) hnat
  push_cast [hcast] at hz
  simp_rw [apply_dite (Nat.cast : ℕ → ℤ), Nat.cast_zero] at hz
  linarith

end CaseTwo

end Papers.arxiv_2201_07071
