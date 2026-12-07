module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Ciobanu, Albert Garreta, "Group
   equations with abelian predicates", arXiv:2204.13946 (v1), https://arxiv.org/abs/2204.13946.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Equations.EquationReduction
public import PaperLib.GroupTheory.Equations.RingReduction
public import Papers.arxiv_2204_13946.Preliminaries

import TauCeti.GroupTheory.FreeGroup.MaximalRoot.Basic

/-!
# Free Groups: Exponent-Sum Relations, Ring Interpretation, and Undecidability

Formalization of the free-group results in Section 3 (lines 550–621) of
Laura Ciobanu and Albert Garreta, *Group equations with abelian predicates*
(`main__1_.tex`).

## Main declarations

- **Free-group exponent-sum vs abelianization (Lemma 3.2(a))**:
  `Papers.arxiv_2204_13946.FreeGroups.expSumRelSpec`,
  `Papers.arxiv_2204_13946.FreeGroups.expSumRels`,
  `Papers.arxiv_2204_13946.FreeGroups.crossExpSumRelSpec`,
  `Papers.arxiv_2204_13946.FreeGroups.crossExpSumRels`,
  `Papers.arxiv_2204_13946.FreeGroups.abelianization_eq_iff_forall_expSum`,
  `Papers.arxiv_2204_13946.FreeGroups.isPEInterpretableGroup_ab_in_expSum`,
  `Papers.arxiv_2204_13946.FreeGroups.isPEInterpretableGroup_crossExpSum_in_ab`,
  `Papers.arxiv_2204_13946.FreeGroups.isPEInterpretableGroup_expSum_in_crossExpSum`,
  `Papers.arxiv_2204_13946.FreeGroups.dp_implications_freeGroup_expSum_iff_ab`,
  `Papers.arxiv_2204_13946.FreeGroups.dp_implications_freeGroup_crossExpSum_iff_ab`.
- **Ring interpretation and undecidability (Theorem 3.3, Remark 3.4)**:
  `Papers.arxiv_2204_13946.FreeGroups.isPEDefinableIn_expSumPowMul`,
  `Papers.arxiv_2204_13946.FreeGroups.isPEInterpretableRing_int_in_crossExpSum`,
  `Papers.arxiv_2204_13946.FreeGroups.isPEInterpretableRing_int_in_ab`,
  `Papers.arxiv_2204_13946.FreeGroups.not_isDecidableDPAb`,
  `Papers.arxiv_2204_13946.FreeGroups.not_isDecidableDP_expSum`,
  `Papers.arxiv_2204_13946.FreeGroups.not_isDecidableDP_crossExpSum`,
  `Papers.arxiv_2204_13946.FreeGroups.fin2_not_isDecidableDPAb`.

## Source correspondence

Anchored to `main__1_.tex` (Section 3, lines 550–621):

- Lemma 3.2(a): `Papers.arxiv_2204_13946.FreeGroups.dp_implications_freeGroup_expSum_iff_ab`,
  `Papers.arxiv_2204_13946.FreeGroups.dp_implications_freeGroup_crossExpSum_iff_ab`.
- Remark 3.4: `Papers.arxiv_2204_13946.FreeGroups.isPEDefinableIn_expSumPowMul`,
  `Papers.arxiv_2204_13946.FreeGroups.isPEInterpretableRing_int_in_ab`.
- Theorem 3.3: `Papers.arxiv_2204_13946.FreeGroups.isPEInterpretableRing_int_in_crossExpSum`,
  `Papers.arxiv_2204_13946.FreeGroups.not_isDecidableDPAb`,
  `Papers.arxiv_2204_13946.FreeGroups.not_isDecidableDP_expSum`,
  `Papers.arxiv_2204_13946.FreeGroups.not_isDecidableDP_crossExpSum`,
  `Papers.arxiv_2204_13946.FreeGroups.fin2_not_isDecidableDPAb`.

## Formalization notes

None for the free-group statements in Section 3 (the omitted rank hypothesis `|Σ| ≥ 2` in
Theorem 3.3 is explicitly recorded as `2 ≤ Nat.card ι`, matching the free-group rank
assumption in the surrounding proof).
-/

public section

namespace Papers.arxiv_2204_13946.FreeGroups

open FreeGroup Papers.arxiv_2204_13946

section ExpSumAndAbelianization

/-- Binary same-generator exponent-sum relation `|x|_s = |y|_s` on `FreeGroup ι`. -/
@[expose]
noncomputable def expSumRelSpec {ι : Type*} (s : ι) : RelSpec (FreeGroup ι) :=
  ⟨2, fun v ↦ expSum s (v 0) = expSum s (v 1)⟩

@[simp]
theorem expSumRelSpec_fst {ι : Type*} (s : ι) : (expSumRelSpec s).1 = 2 := rfl

theorem expSumRelSpec_iff {ι : Type*} (s : ι) (v : Fin 2 → FreeGroup ι) :
    (expSumRelSpec s).2 v ↔ expSum s (v 0) = expSum s (v 1) := Iff.rfl

/-- List of equal-exponent-sum relations `|x|_s = |y|_s` over a generator enumeration `L`. -/
@[expose]
noncomputable def expSumRels {ι : Type*} (L : List ι) : List (RelSpec (FreeGroup ι)) :=
  L.map expSumRelSpec

/-- Binary cross-generator exponent-sum relation `|x|_s = |y|_t` on `FreeGroup ι`. -/
@[expose]
noncomputable def crossExpSumRelSpec {ι : Type*} (s t : ι) : RelSpec (FreeGroup ι) :=
  ⟨2, fun v ↦ expSum s (v 0) = expSum t (v 1)⟩

/-- List of all cross-generator exponent-sum relations `|x|_s = |y|_t` for `s, t ∈ L`. -/
@[expose]
noncomputable def crossExpSumRels {ι : Type*} (L : List ι) : List (RelSpec (FreeGroup ι)) :=
  (L.product L).map fun p ↦ crossExpSumRelSpec p.1 p.2

/-- Two elements of `FreeGroup ι` have equal abelianizations if and only if they have equal
exponent-sum in every generator `s : ι`. -/
theorem abelianization_eq_iff_forall_expSum {ι : Type*} (x y : FreeGroup ι) :
    Group.Abelianization.of x = Group.Abelianization.of y ↔ ∀ s : ι, expSum s x = expSum s y := by
  classical
  constructor
  · intro h s
    let φ : FreeGroup ι →* Multiplicative ℤ :=
      { toFun := fun w ↦ Multiplicative.ofAdd (expSum s w)
        map_one' := by simp
        map_mul' := fun u v ↦ by simp [← ofAdd_add] }
    have hφ : Group.Abelianization.lift φ (Group.Abelianization.of x) =
        Group.Abelianization.lift φ (Group.Abelianization.of y) :=
          congrArg (Group.Abelianization.lift φ) h
    change Multiplicative.ofAdd (expSum s x) = Multiplicative.ofAdd (expSum s y) at hφ
    exact Multiplicative.ofAdd.injective hφ
  · intro h
    let ψ : FreeGroup ι →* Multiplicative (ι →₀ ℤ) :=
      FreeGroup.lift fun s ↦ Multiplicative.ofAdd (Finsupp.single s (1 : ℤ))
    have hψ_apply : ∀ w : FreeGroup ι, ∀ s : ι,
        Multiplicative.toAdd (ψ w) s = expSum s w := by
      intro w s
      induction w with
      | one => simp
      | of i =>
        by_cases hi : i = s
        · subst hi; simp [ψ]
        · simp [ψ, expSum_of_ne hi, Finsupp.single_eq_of_ne (Ne.symm hi)]
      | inv_of i =>
        by_cases hi : i = s
        · subst hi; simp [ψ]
        · simp [ψ, expSum_of_ne hi, Finsupp.single_eq_of_ne (Ne.symm hi)]
      | mul u v ihu ihv =>
        simp [ihu, ihv]
    have hψ_xy : ψ x = ψ y := by
      apply Multiplicative.toAdd.injective
      ext s
      rw [hψ_apply, hψ_apply, h s]
    have hx_inv : Group.Abelianization.of (x * y⁻¹) = 1 := by
      let back : Multiplicative (ι →₀ ℤ) →* Group.Abelianization (FreeGroup ι) :=
        { toFun := fun f ↦ Finsupp.prod (Multiplicative.toAdd f)
            fun s k ↦ (Group.Abelianization.of (FreeGroup.of s)) ^ k
          map_one' := by simp
          map_mul' := fun f g ↦ by
            simp only [toAdd_mul]
            rw [Finsupp.prod_add_index']
            · simp
            · intro s a b; rw [zpow_add] }
      have hhom : back.comp ψ = Group.Abelianization.of := by
        ext i
        change back (ψ (FreeGroup.of i)) = Group.Abelianization.of (FreeGroup.of i)
        have h1 : ψ (FreeGroup.of i) = Multiplicative.ofAdd (Finsupp.single i (1 : ℤ)) :=
          FreeGroup.lift_apply_of
        rw [h1]
        change Finsupp.prod (Multiplicative.toAdd (Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))))
            (fun s k ↦ (Group.Abelianization.of (FreeGroup.of s)) ^ k) =
          Group.Abelianization.of (FreeGroup.of i)
        rw [toAdd_ofAdd, Finsupp.prod_single_index (by simp), zpow_one]
      have hback : ∀ w : FreeGroup ι, back (ψ w) = Group.Abelianization.of w :=
        DFunLike.congr_fun hhom
      rw [← hback (x * y⁻¹), MonoidHom.map_mul, MonoidHom.map_inv, hψ_xy, mul_inv_cancel,
        MonoidHom.map_one]
    exact eq_of_mul_inv_eq_one (by simpa [map_mul, map_inv] using hx_inv)

private lemma expSum_listProd {ι : Type*} (s : ι) (l : List (FreeGroup ι)) :
    expSum s l.prod = (l.map (expSum s)).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp [ih]

private lemma not_isProperPower_of_mul_of_zpow {ι : Type*} {s₁ s₂ : ι} (hne : s₁ ≠ s₂) (t : ℤ) :
    ¬ Group.IsProperPower (FreeGroup.of s₁ * (FreeGroup.of s₂) ^ t) := by
  intro hp
  let φ : FreeGroup ι →* Multiplicative ℤ :=
    FreeGroup.lift (fun i ↦ by classical exact if i = s₁ then Multiplicative.ofAdd 1 else 1)
  have hφ : φ (FreeGroup.of s₁ * (FreeGroup.of s₂) ^ t) = Multiplicative.ofAdd 1 := by
    classical simp [φ, hne.symm]
  exact Group.not_isProperPower_ofAdd_one (hφ ▸ Group.IsProperPower.map φ hp)

private lemma commute_of_mul_of_zpow_iff {ι : Type*} {s₁ s₂ : ι} (hne : s₁ ≠ s₂) (t : ℤ)
    (z : FreeGroup ι) :
    z * (FreeGroup.of s₁ * (FreeGroup.of s₂) ^ t) =
        (FreeGroup.of s₁ * (FreeGroup.of s₂) ^ t) * z ↔
      ∃ k : ℤ, z = (FreeGroup.of s₁ * (FreeGroup.of s₂) ^ t) ^ k := by
  constructor
  · intro h
    have hcen :=
      IsFreeGroup.centralizer_singleton_eq_zpowers_self (not_isProperPower_of_mul_of_zpow hne t)
    have hz : z ∈ Subgroup.centralizer {FreeGroup.of s₁ * (FreeGroup.of s₂) ^ t} :=
      Subgroup.mem_centralizer_singleton_iff.mpr h
    rw [hcen] at hz
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hz
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, rfl⟩
    exact (Commute.self_zpow _ k).symm.eq

private lemma commute_of_mul_of_ne {ι : Type*} {s t : ι} (hst : s ≠ t) (z : FreeGroup ι) :
    z * (FreeGroup.of s * FreeGroup.of t) = (FreeGroup.of s * FreeGroup.of t) * z ↔
      ∃ k : ℤ, z = (FreeGroup.of s * FreeGroup.of t) ^ k := by
  simpa using commute_of_mul_of_zpow_iff hst 1 z

private lemma isPEInterpretableGroup_of_univ_rels {G ι : Type*} [Group G]
    (R_H : List (RelSpec G)) (P : Group.Generators G ι) (R_G : List (RelSpec G))
    (hrels : ∀ r ∈ R_H, Set.IsPEDefinableIn P R_G r.1 (Set.ofPred r.2)) :
    IsPEInterpretableGroup R_H P R_G := by
  refine IsPEInterpretableGroup.of_dimOne R_H P R_G
    Set.univ Subtype.val (fun y ↦ ⟨⟨y, trivial⟩, rfl⟩)
    ⟨[⟨[], []⟩], fun a ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_univ, GroupEqFormula.satisfies_def, List.mem_singleton,
        exists_eq_left, GroupEqClause.satisfies_def, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_self, and_true, true_iff]
      exact ⟨fun _ ↦ a 0, fun i ↦ by fin_cases i; rfl⟩⟩ ?_ ?_ fun r hr ↦ ?_
  · refine ⟨[⟨[FreeGroup.of (.inr 0) * FreeGroup.of (.inr 1) * (FreeGroup.of (.inr 2))⁻¹], []⟩],
      fun a ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_univ, forall_const, exists_true_left,
      GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
      GroupEqClause.satisfies_def, forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true, GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr]
    constructor
    · intro h; refine ⟨fun i ↦ a ⟨min i 2, by omega⟩, fun i ↦ by fin_cases i <;> rfl, ?_⟩
      simp [h]
    · rintro ⟨σ, hσ, hEq⟩
      have h0 : σ 0 = a 0 := hσ 0; have h1 : σ 1 = a 1 := hσ 1; have h2 : σ 2 = a 2 := hσ 2
      rw [h0, h1, h2] at hEq; exact eq_of_mul_inv_eq_one hEq
  · refine ⟨[⟨[FreeGroup.of (.inr 0) * (FreeGroup.of (.inr 1))⁻¹], []⟩], fun a ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_univ, forall_const, exists_true_left,
      GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
      GroupEqClause.satisfies_def, forall_eq, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true, GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr]
    constructor
    · intro h; refine ⟨fun i ↦ a ⟨min i 1, by omega⟩, fun i ↦ by fin_cases i <;> rfl, ?_⟩
      simp [h]
    · rintro ⟨σ, hσ, hEq⟩
      have h0 : σ 0 = a 0 := hσ 0; have h1 : σ 1 = a 1 := hσ 1
      rw [h0, h1] at hEq; exact eq_of_mul_inv_eq_one hEq
  · obtain ⟨φ, hφ⟩ := hrels r hr
    refine ⟨φ, fun a ↦ ?_⟩
    simpa [Set.mem_ofPred_eq] using hφ a

/-- Every abelianization predicate `abelianPredSpec (FreeGroup ι)` is PE-interpretable in
`(FreeGroup ι, expSumRels L)` whenever `L` contains all generators. -/
theorem isPEInterpretableGroup_ab_in_expSum {ι : Type*} (L : List ι) (hL : ∀ s : ι, s ∈ L)
    (P : Group.Generators (FreeGroup ι) ι) :
    IsPEInterpretableGroup (abelianPredSpec (FreeGroup ι)) P (expSumRels L) := by
  refine isPEInterpretableGroup_of_univ_rels (abelianPredSpec (FreeGroup ι)) P (expSumRels L) ?_
  intro r hr
  simp only [abelianPredSpec_def, List.mem_singleton] at hr
  subst hr
  let atoms : List (GroupRelAtom ι) := (List.range L.length).map fun idx ↦
    ⟨idx, [FreeGroup.of (.inr 0), FreeGroup.of (.inr 1)]⟩
  refine ⟨[⟨[], atoms⟩], fun a ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
    GroupEqClause.satisfies_def, List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and,
    abelianization_eq_iff_forall_expSum]
  constructor
  · intro h
    refine ⟨fun i ↦ if hi : i < 2 then a ⟨i, hi⟩ else 1,
      fun i ↦ by fin_cases i <;> rfl, fun at0 hat ↦ ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hat
    have hidx' : idx < L.length := List.mem_range.mp hidx
    have hget : (expSumRels L)[idx]? = some (expSumRelSpec L[idx]) := by
      simp [expSumRels, hidx']
    rw [GroupRelAtom.satisfies_def, hget]
    refine ⟨rfl, ?_⟩
    simpa [expSumRelSpec] using h L[idx]
  · rintro ⟨σ, hσ, hatoms⟩ s
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (hL s)
    have hat := hatoms ⟨idx, [FreeGroup.of (.inr 0), FreeGroup.of (.inr 1)]⟩
      (List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, rfl⟩)
    have hget : (expSumRels L)[idx]? = some (expSumRelSpec L[idx]) := by
      simp [expSumRels, hidx]
    rw [GroupRelAtom.satisfies_def, hget] at hat
    obtain ⟨_, hsat⟩ := hat
    have h0 : σ 0 = a 0 := hσ 0
    have h1 : σ 1 = a 1 := hσ 1
    rw [← h0, ← h1]
    simpa [expSumRelSpec] using hsat

/-- Every cross-generator exponent-sum relation `|x|_s = |y|_t` is PE-interpretable in
`(FreeGroup ι, abelianPredSpec (FreeGroup ι))` when `P.val = FreeGroup.of` and `L` contains
all generators. -/
theorem isPEInterpretableGroup_crossExpSum_in_ab {ι : Type*} (L : List ι) (hL : ∀ s : ι, s ∈ L)
    (P : Group.Generators (FreeGroup ι) ι) (hP : P.val = FreeGroup.of) :
    IsPEInterpretableGroup (crossExpSumRels L) P (abelianPredSpec (FreeGroup ι)) := by
  classical
  let Ld : List ι := L.dedup
  have hLd_nd : Ld.Nodup := List.nodup_dedup L
  have hLd_mem : ∀ s : ι, s ∈ Ld := fun s ↦ List.mem_dedup.mpr (hL s)
  let nL := Ld.length
  refine isPEInterpretableGroup_of_univ_rels (crossExpSumRels L) P
      (abelianPredSpec (FreeGroup ι)) fun r hr ↦ by
    obtain ⟨⟨s, t⟩, _, rfl⟩ := List.mem_map.mp hr
    let elem : ℕ → ι := fun idx ↦ if h : idx < nL then Ld[idx] else s
    let commW (k : ℕ) (c : GroupEqWord ι) : GroupEqWord ι :=
      FreeGroup.of (.inr k) * c * (FreeGroup.of (.inr k))⁻¹ * c⁻¹
    let eqW :=
      [commW 2 (FreeGroup.of (.inl s)), commW 3 (FreeGroup.of (.inl t))] ++
      (if s = t then [FreeGroup.of (.inr 2) * (FreeGroup.of (.inr 3))⁻¹]
       else [commW 4 (FreeGroup.of (.inl s) * FreeGroup.of (.inl t))]) ++
      ((List.range nL).map fun idx ↦ commW (5 + idx) (FreeGroup.of (.inl (elem idx)))) ++
      ((List.range nL).map fun idx ↦ commW (5 + nL + idx) (FreeGroup.of (.inl (elem idx))))
    let prodX : GroupEqWord ι :=
      FreeGroup.of (.inr 2) *
        ((List.range nL).map fun idx ↦
          if elem idx = s then 1 else FreeGroup.of (.inr (5 + idx))).prod
    let prodY : GroupEqWord ι :=
      FreeGroup.of (.inr 3) *
        ((List.range nL).map fun idx ↦
          if elem idx = t then 1 else FreeGroup.of (.inr (5 + nL + idx))).prod
    let atoms : List (GroupRelAtom ι) :=
      [⟨0, [FreeGroup.of (.inr 0), prodX]⟩, ⟨0, [FreeGroup.of (.inr 1), prodY]⟩] ++
      (if s = t then [] else [⟨0, [FreeGroup.of (.inr 4),
        FreeGroup.of (.inr 2) * FreeGroup.of (.inr 3)]⟩])
    refine ⟨[⟨eqW, atoms⟩], ?_⟩
    dsimp only [crossExpSumRelSpec]
    intro a
    erw [Set.mem_ofPred_eq]
    simp only [GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
      GroupEqClause.satisfies_def]
    have hcommW_iff (σ : ℕ → FreeGroup ι) (k : ℕ) (c : GroupEqWord ι) :
        GroupEqWord.eval P σ (commW k c) = 1 ↔
          σ k * GroupEqWord.eval P σ c = GroupEqWord.eval P σ c * σ k := by
      simp only [commW, GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr]
      constructor
      · intro h
        exact eq_of_mul_inv_eq_one (by simpa [mul_assoc] using h)
      · intro h
        rw [h, mul_assoc (GroupEqWord.eval P σ c), mul_inv_cancel, mul_one, mul_inv_cancel]
    have heval_prod (σ : ℕ → FreeGroup ι) (off : ℕ) (u : ι) :
        GroupEqWord.eval P σ ((List.range nL).map fun idx ↦
          if elem idx = u then 1 else FreeGroup.of (.inr (off + idx))).prod =
          ((List.range nL).map fun idx ↦ if elem idx = u then 1 else σ (off + idx)).prod := by
      rw [GroupEqWord.eval_def, map_list_prod, List.map_map]
      congr 1
      refine List.map_congr_left fun idx _ ↦ ?_
      by_cases hiu : elem idx = u <;> simp [hiu]
    have hLd_get : ∀ i : ι, ∃ idx < nL, elem idx = i := fun i ↦ by
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (hLd_mem i)
      exact ⟨idx, hidx, by simp [elem, nL, hidx]⟩
    have hLd_inj : ∀ {i₁ i₂ : ℕ}, i₁ < nL → i₂ < nL → elem i₁ = elem i₂ → i₁ = i₂ := by
      intro i₁ i₂ h₁ h₂ heq
      have heq' : Ld[i₁] = Ld[i₂] := by simpa [elem, h₁, h₂] using heq
      exact Fin.val_eq_of_eq (hLd_nd.get_inj_iff.mp heq')
    constructor
    · intro hst
      let k := expSum s (a 0)
      let σ : ℕ → FreeGroup ι := fun v ↦
        if v = 0 then a 0
        else if v = 1 then a 1
        else if v = 2 then (FreeGroup.of s) ^ k
        else if v = 3 then (FreeGroup.of t) ^ k
        else if v = 4 then (FreeGroup.of s * FreeGroup.of t) ^ k
        else if v < 5 + nL then (FreeGroup.of (elem (v - 5))) ^ (expSum (elem (v - 5)) (a 0))
        else if v < 5 + 2 * nL then
          (FreeGroup.of (elem (v - (5 + nL)))) ^ (expSum (elem (v - (5 + nL))) (a 1))
        else 1
      have hσ_a : ∀ i : Fin 2, σ i.1 = a i := fun i ↦ by fin_cases i <;> simp [σ]
      have hσ0 : σ 0 = a 0 := hσ_a 0
      have hσ1 : σ 1 = a 1 := hσ_a 1
      refine ⟨σ, hσ_a, ?_, ?_⟩
      · intro w hw
        rcases List.mem_append.mp hw with hw123 | hw4
        · rcases List.mem_append.mp hw123 with hw12 | hw3
          · rcases List.mem_append.mp hw12 with hw1 | hw2
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1
              rcases hw1 with rfl | rfl
              · rw [hcommW_iff]
                simp only [σ, GroupEqWord.eval_of_inl, hP]
                exact (Commute.self_zpow _ k).symm.eq
              · rw [hcommW_iff]
                simp only [σ, GroupEqWord.eval_of_inl, hP]
                exact (Commute.self_zpow _ k).symm.eq
            · by_cases hEq : s = t
              · simp only [hEq, ↓reduceIte, List.mem_singleton] at hw2
                subst hw2
                simp [σ, hEq]
              · simp only [hEq, ↓reduceIte, List.mem_singleton] at hw2
                subst hw2
                rw [hcommW_iff]
                simp only [σ, GroupEqWord.eval_mul, GroupEqWord.eval_of_inl, hP]
                exact (Commute.self_zpow _ k).symm.eq
          · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hw3
            have hidx' : idx < nL := List.mem_range.mp hidx
            rw [hcommW_iff]
            have h5 : 5 + idx ≠ 0 ∧ 5 + idx ≠ 1 ∧ 5 + idx ≠ 2 ∧ 5 + idx ≠ 3 ∧ 5 + idx ≠ 4 ∧
                5 + idx < 5 + nL := by omega
            simp only [σ, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2.1, h5.2.2.2.2.2,
              ↓reduceIte, Nat.add_sub_cancel_left, GroupEqWord.eval_of_inl, hP]
            exact (Commute.self_zpow _ _).symm.eq
        · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hw4
          have hidx' : idx < nL := List.mem_range.mp hidx
          rw [hcommW_iff]
          have h5 : 5 + nL + idx ≠ 0 ∧ 5 + nL + idx ≠ 1 ∧ 5 + nL + idx ≠ 2 ∧
              5 + nL + idx ≠ 3 ∧ 5 + nL + idx ≠ 4 ∧ ¬ (5 + nL + idx < 5 + nL) ∧
              5 + nL + idx < 5 + 2 * nL := by omega
          simp only [σ, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2.1, h5.2.2.2.2.2.1,
            h5.2.2.2.2.2.2, ↓reduceIte, Nat.add_sub_cancel_left, GroupEqWord.eval_of_inl, hP]
          exact (Commute.self_zpow _ _).symm.eq
      · have hsum_coord (u : ι) (b : FreeGroup ι) (hbu : expSum u b = k)
            (coordVar off : ℕ) (hσ_u : σ coordVar = (FreeGroup.of u) ^ k)
            (hσ_rest : ∀ idx < nL, σ (off + idx) =
              (FreeGroup.of (elem idx)) ^ (expSum (elem idx) b)) :
            Group.Abelianization.of b =
              Group.Abelianization.of (σ coordVar *
                ((List.range nL).map fun idx ↦
                  if elem idx = u then 1 else σ (off + idx)).prod) := by
          refine (abelianization_eq_iff_forall_expSum _ _).mpr fun i ↦ ?_
          rw [expSum_mul, hσ_u, expSum_listProd, List.map_map]
          by_cases hiu : i = u
          · subst hiu
            have hzero : ((List.range nL).map (expSum i ∘ fun idx ↦
                if elem idx = i then 1 else σ (off + idx))).sum = 0 := by
              refine List.sum_eq_zero fun y hy ↦ ?_
              obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hy
              have hidx' : idx < nL := List.mem_range.mp hidx
              simp only [Function.comp_def]
              by_cases hli : elem idx = i
              · simp [hli]
              · simp [hli, hσ_rest idx hidx', expSum_of_ne hli]
            simp [hzero, hbu]
          · obtain ⟨idx0, hidx0, hi0⟩ := hLd_get i
            have h1 : expSum i ((FreeGroup.of u) ^ k) = 0 := by
              simp [expSum_of_ne (Ne.symm hiu)]
            have hmap : ((List.range nL).map (expSum i ∘ fun idx ↦
                if elem idx = u then 1 else σ (off + idx))) =
                (List.range nL).map fun idx ↦ if idx = idx0 then expSum i b else 0 := by
              refine List.map_congr_left fun idx hidx ↦ ?_
              have hidx' : idx < nL := List.mem_range.mp hidx
              simp only [Function.comp_def]
              by_cases hlu : elem idx = u
              · have hne : idx ≠ idx0 := fun h ↦ hiu (hi0.symm.trans (h ▸ hlu))
                simp [hlu, hne]
              · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hlu h)), hσ_rest idx hidx',
                  expSum_zpow]
                by_cases heq : idx = idx0
                · subst heq; simp [hi0]
                · have hne_l : elem idx ≠ i := fun h ↦
                    heq (hLd_inj hidx' hidx0 (h.trans hi0.symm))
                  simp [heq, expSum_of_ne hne_l]
            have hsum_ite (m : ℕ) (hm : idx0 < m) :
                ((List.range m).map fun idx ↦ if idx = idx0 then expSum i b else 0).sum =
                  expSum i b := by
              induction m with
              | zero => omega
              | succ m ih =>
                rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                  List.sum_singleton]
                rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
                · have hne : m ≠ idx0 := by omega
                  simp [ih hlt, hne]
                · subst heq
                  have h0 : ((List.range idx0).map fun idx ↦
                      if idx = idx0 then expSum i b else 0).sum = 0 := by
                    refine List.sum_eq_zero fun y hy ↦ ?_
                    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
                    have hj' : j < idx0 := List.mem_range.mp hj
                    simp [Nat.ne_of_lt hj']
                  simp [h0]
            rw [h1, zero_add, hmap, hsum_ite nL hidx0]
        have hσ5 (idx : ℕ) (hidx : idx < nL) :
            σ (5 + idx) = (FreeGroup.of (elem idx)) ^ (expSum (elem idx) (a 0)) := by
          have h5 : 5 + idx ≠ 1 ∧ 5 + idx ≠ 2 ∧ 5 + idx ≠ 3 ∧ 5 + idx ≠ 4 ∧
              5 + idx < 5 + nL := by omega
          simp [σ, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2]
        have hσ5n (idx : ℕ) (hidx : idx < nL) :
            σ (5 + nL + idx) = (FreeGroup.of (elem idx)) ^ (expSum (elem idx) (a 1)) := by
          have h5 : 5 + nL + idx ≠ 1 ∧ 5 + nL + idx ≠ 2 ∧
              5 + nL + idx ≠ 3 ∧ 5 + nL + idx ≠ 4 ∧ ¬ (5 + nL + idx < 5 + nL) ∧
              5 + nL + idx < 5 + 2 * nL := by omega
          simp [σ, h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2.1, h5.2.2.2.2.2]
        intro at0 hat
        rcases List.mem_append.mp hat with hat12 | hat3
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hat12
          rcases hat12 with rfl | rfl
          · simp only [prodX, GroupRelAtom.satisfies_def, abelianPredSpec_def,
              List.getElem?_cons_zero, List.length_cons, List.length_nil, zero_add,
              exists_true_left, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
              List.getElem_cons_succ, GroupEqWord.eval_of_inr, GroupEqWord.eval_mul, heval_prod]
            rw [hσ0]
            exact hsum_coord s (a 0) rfl 2 5 (by simp [σ]) hσ5
          · simp only [prodY, GroupRelAtom.satisfies_def, abelianPredSpec_def,
              List.getElem?_cons_zero, List.length_cons, List.length_nil, zero_add,
              exists_true_left, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
              List.getElem_cons_succ, GroupEqWord.eval_of_inr, GroupEqWord.eval_mul, heval_prod]
            rw [hσ1]
            exact hsum_coord t (a 1) hst.symm 3 (5 + nL) (by simp [σ]) hσ5n
        · by_cases hEq : s = t
          · simp [hEq] at hat3
          · simp only [hEq, ↓reduceIte, List.mem_singleton] at hat3
            subst hat3
            simp only [GroupRelAtom.satisfies_def, abelianPredSpec_def, List.getElem?_cons_zero,
              List.length_cons, List.length_nil, zero_add, exists_true_left, Fin.val_zero,
              Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ, GroupEqWord.eval_of_inr,
              GroupEqWord.eval_mul]
            refine (abelianization_eq_iff_forall_expSum _ _).mpr fun i ↦ ?_
            have hσ2 : σ 2 = (FreeGroup.of s) ^ k := by simp [σ]
            have hσ3 : σ 3 = (FreeGroup.of t) ^ k := by simp [σ]
            have hσ4 : σ 4 = (FreeGroup.of s * FreeGroup.of t) ^ k := by simp [σ]
            rw [hσ2, hσ3, hσ4, expSum_mul, expSum_zpow, expSum_zpow, expSum_zpow, expSum_mul,
              mul_add]
    · rintro ⟨σ, hσ, heqs, hatoms⟩
      have heq_w (w : GroupEqWord ι) (hw : w ∈ eqW) : GroupEqWord.eval P σ w = 1 := heqs w hw
      have h0 : σ 0 = a 0 := hσ 0
      have h1 : σ 1 = a 1 := hσ 1
      have hw2 : σ 2 * FreeGroup.of s = FreeGroup.of s * σ 2 := by
        have hm := heq_w (commW 2 (FreeGroup.of (.inl s)))
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp))))
        rw [hcommW_iff] at hm
        simpa [hP] using hm
      have hw3 : σ 3 * FreeGroup.of t = FreeGroup.of t * σ 3 := by
        have hm := heq_w (commW 3 (FreeGroup.of (.inl t)))
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (by simp))))
        rw [hcommW_iff] at hm
        simpa [hP] using hm
      obtain ⟨ks, hks⟩ :=
        Subgroup.mem_zpowers_iff.mp (FreeGroup.mem_zpowers_of_of_commute hw2)
      obtain ⟨kt, hkt⟩ :=
        Subgroup.mem_zpowers_iff.mp (FreeGroup.mem_zpowers_of_of_commute hw3)
      have hz_mem : ∀ idx ∈ List.range nL,
          ∃ k : ℤ, σ (5 + idx) = (FreeGroup.of (elem idx)) ^ k := by
        intro idx hidx
        have hm := heq_w (commW (5 + idx) (FreeGroup.of (.inl (elem idx))))
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨idx, hidx, rfl⟩)))
        rw [hcommW_iff] at hm
        simp only [GroupEqWord.eval_of_inl, hP] at hm
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (FreeGroup.mem_zpowers_of_of_commute hm)
        exact ⟨k, hk.symm⟩
      have hu_mem : ∀ idx ∈ List.range nL,
          ∃ k : ℤ, σ (5 + nL + idx) = (FreeGroup.of (elem idx)) ^ k := by
        intro idx hidx
        have hm := heq_w (commW (5 + nL + idx) (FreeGroup.of (.inl (elem idx))))
          (List.mem_append_right _ (List.mem_map.mpr ⟨idx, hidx, rfl⟩))
        rw [hcommW_iff] at hm
        simp only [GroupEqWord.eval_of_inl, hP] at hm
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (FreeGroup.mem_zpowers_of_of_commute hm)
        exact ⟨k, hk.symm⟩
      have hatX := hatoms ⟨0, [FreeGroup.of (.inr 0), prodX]⟩
        (List.mem_append_left _ (by simp))
      have hatY := hatoms ⟨0, [FreeGroup.of (.inr 1), prodY]⟩
        (List.mem_append_left _ (by simp))
      simp only [prodX, prodY, GroupRelAtom.satisfies_def, abelianPredSpec_def,
        List.getElem?_cons_zero, List.length_cons, List.length_nil, zero_add, exists_true_left,
        Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ,
        GroupEqWord.eval_of_inr, GroupEqWord.eval_mul, heval_prod, h0, h1] at hatX hatY
      have hx_s : expSum s (a 0) = ks := by
        have h := (abelianization_eq_iff_forall_expSum _ _).mp hatX s
        rw [expSum_mul, ← hks, expSum_zpow, expSum_of_self, mul_one,
          expSum_listProd, List.map_map] at h
        have hzero : ((List.range nL).map (expSum s ∘ fun idx ↦
            if elem idx = s then 1 else σ (5 + idx))).sum = 0 := by
          refine List.sum_eq_zero fun y hy ↦ ?_
          obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hy
          simp only [Function.comp_def]
          by_cases hls : elem idx = s
          · simp [hls]
          · obtain ⟨k, hk⟩ := hz_mem idx hidx
            simp [hls, hk, expSum_of_ne hls]
        omega
      have hy_t : expSum t (a 1) = kt := by
        have h := (abelianization_eq_iff_forall_expSum _ _).mp hatY t
        rw [expSum_mul, ← hkt, expSum_zpow, expSum_of_self, mul_one,
          expSum_listProd, List.map_map] at h
        have hzero : ((List.range nL).map (expSum t ∘ fun idx ↦
            if elem idx = t then 1 else σ (5 + nL + idx))).sum = 0 := by
          refine List.sum_eq_zero fun y hy ↦ ?_
          obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hy
          simp only [Function.comp_def]
          by_cases hlt : elem idx = t
          · simp [hlt]
          · obtain ⟨k, hk⟩ := hu_mem idx hidx
            simp [hlt, hk, expSum_of_ne hlt]
        omega
      by_cases hEq : s = t
      · subst hEq
        have hm := heq_w (FreeGroup.of (.inr 2) * (FreeGroup.of (.inr 3))⁻¹)
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp))))
        simp only [GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr] at hm
        have h23 : σ 2 = σ 3 := eq_of_mul_inv_eq_one hm
        have hkk : ks = kt := by
          have h := congrArg (expSum s) h23
          rw [← hks, ← hkt, expSum_zpow, expSum_zpow, expSum_of_self] at h
          omega
        rw [hx_s, hy_t, hkk]
      · have hcomm4 : σ 4 * (FreeGroup.of s * FreeGroup.of t) =
            (FreeGroup.of s * FreeGroup.of t) * σ 4 := by
          have hm := heq_w (commW 4 (FreeGroup.of (.inl s) * FreeGroup.of (.inl t)))
            (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (by simp [hEq]))))
          rw [hcommW_iff] at hm
          simp only [GroupEqWord.eval_mul, GroupEqWord.eval_of_inl, hP] at hm
          exact hm
        obtain ⟨k4, hk4⟩ := (commute_of_mul_of_ne hEq (σ 4)).mp hcomm4
        have hatZ := hatoms ⟨0, [FreeGroup.of (.inr 4),
            FreeGroup.of (.inr 2) * FreeGroup.of (.inr 3)]⟩
          (List.mem_append_right _ (by simp [hEq]))
        simp only [GroupRelAtom.satisfies_def, abelianPredSpec_def, List.getElem?_cons_zero,
          List.length_cons, List.length_nil, zero_add, exists_true_left, Fin.val_zero, Fin.val_one,
          List.getElem_cons_zero, List.getElem_cons_succ, GroupEqWord.eval_of_inr,
          GroupEqWord.eval_mul] at hatZ
        have hs1 := (abelianization_eq_iff_forall_expSum _ _).mp hatZ s
        have hs2 := (abelianization_eq_iff_forall_expSum _ _).mp hatZ t
        rw [hk4, expSum_zpow, expSum_mul, expSum_of_self, expSum_of_ne (Ne.symm hEq),
          add_zero, mul_one, expSum_mul, ← hks, ← hkt, expSum_zpow, expSum_zpow,
          expSum_of_self, expSum_of_ne (Ne.symm hEq), mul_one, mul_zero, add_zero] at hs1
        rw [hk4, expSum_zpow, expSum_mul, expSum_of_self, expSum_of_ne hEq,
          zero_add, mul_one, expSum_mul, ← hks, ← hkt, expSum_zpow, expSum_zpow,
          expSum_of_self, expSum_of_ne hEq, mul_one, mul_zero, zero_add] at hs2
        rw [hx_s, hy_t, ← hs1, ← hs2]

/-- `expSumRels L` is PE-interpretable in `(FreeGroup ι, crossExpSumRels L)`. -/
theorem isPEInterpretableGroup_expSum_in_crossExpSum {ι : Type*} (L : List ι)
    (P : Group.Generators (FreeGroup ι) ι) :
    IsPEInterpretableGroup (expSumRels L) P (crossExpSumRels L) := by
  classical
  refine isPEInterpretableGroup_of_univ_rels (expSumRels L) P (crossExpSumRels L) fun r hr ↦ by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    have hmem_ss : crossExpSumRelSpec s s ∈ crossExpSumRels L :=
      List.mem_map.mpr ⟨(s, s), List.mem_product.mpr ⟨hs, hs⟩, rfl⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem_ss
    refine ⟨[⟨[], [⟨idx, [FreeGroup.of (.inr 0), FreeGroup.of (.inr 1)]⟩]⟩], ?_⟩
    dsimp only [expSumRelSpec]
    intro a
    erw [Set.mem_ofPred_eq]
    simp only [GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
      GroupEqClause.satisfies_def, List.not_mem_nil, IsEmpty.forall_iff, implies_true, true_and,
      forall_eq, GroupRelAtom.satisfies_def, List.getElem?_eq_getElem hidx, hget]
    constructor
    · intro h
      refine ⟨fun i ↦ if hi : i < 2 then a ⟨i, hi⟩ else 1, fun i ↦ by fin_cases i <;> rfl,
        rfl, ?_⟩
      change expSum s (GroupEqWord.eval P (fun i ↦ if hi : i < 2 then a ⟨i, hi⟩ else 1)
        ([FreeGroup.of (.inr 0), FreeGroup.of (.inr 1)][0])) =
        expSum s (GroupEqWord.eval P (fun i ↦ if hi : i < 2 then a ⟨i, hi⟩ else 1)
        ([FreeGroup.of (.inr 0), FreeGroup.of (.inr 1)][1]))
      simpa using h
    · rintro ⟨σ, hσ, _, hSat⟩
      have h0 : σ 0 = a 0 := hσ 0
      have h1 : σ 1 = a 1 := hσ 1
      change expSum s (GroupEqWord.eval P σ
        ([FreeGroup.of (.inr 0), FreeGroup.of (.inr 1)][0])) =
        expSum s (GroupEqWord.eval P σ
        ([FreeGroup.of (.inr 0), FreeGroup.of (.inr 1)][1])) at hSat
      simpa [h0, h1] using hSat

/-- **Lemma 3.2(a) (same-letter exponent-sum relations)**:
for any finite `Primcodable` alphabet `ι`, enumeration `L` of `ι`, and finite `Primcodable`
generating family `P'` of `FreeGroup ι`, `DP(F(ι), {|·|_i}_i)` is decidable if and only if
`DP(F(ι), ab)` is decidable. -/
theorem dp_implications_freeGroup_expSum_iff_ab {ι ι' : Type*} [Finite ι] [Primcodable ι]
    [Finite ι'] [Primcodable ι'] (L : List ι) (hL : ∀ s : ι, s ∈ L)
    (P' : Group.Generators (FreeGroup ι) ι') :
    IsDecidableDP P' (expSumRels L) ↔ IsDecidableDPAb P' := by
  let P₀ : Group.Generators (FreeGroup ι) ι :=
    Group.Generators.ofFreeGroupHom (MonoidHom.id (FreeGroup ι)) Function.surjective_id
  have hP₀ : P₀.val = FreeGroup.of := rfl
  have h1 : IsDecidableDP P' (expSumRels L) ↔ IsDecidableDP P₀ (expSumRels L) :=
    isDecidableDP_iff_of_generators P' P₀ (expSumRels L)
  have h2 : IsDecidableDPAb P' ↔ IsDecidableDPAb P₀ :=
    isDecidableDPAb_iff_of_generators P' P₀
  rw [h1, h2]
  constructor
  · intro hexp
    exact isDecidableDP_of_isPEInterpretableGroup P₀ (abelianPredSpec (FreeGroup ι)) P₀
      (expSumRels L) (isPEInterpretableGroup_ab_in_expSum L hL P₀) hexp
  · intro hab
    have hcross : IsDecidableDP P₀ (crossExpSumRels L) :=
      isDecidableDP_of_isPEInterpretableGroup P₀ (crossExpSumRels L) P₀
        (abelianPredSpec (FreeGroup ι)) (isPEInterpretableGroup_crossExpSum_in_ab L hL P₀ hP₀) hab
    exact isDecidableDP_of_isPEInterpretableGroup P₀ (expSumRels L) P₀ (crossExpSumRels L)
      (isPEInterpretableGroup_expSum_in_crossExpSum L P₀) hcross

/-- **Lemma 3.2(a) (cross-generator exponent-sum relations)**:
`DP(F(ι), {|·|_s = |·|_t}_{s, t})` is decidable if and only if `DP(F(ι), ab)` is decidable. -/
theorem dp_implications_freeGroup_crossExpSum_iff_ab {ι ι' : Type*} [Finite ι] [Primcodable ι]
    [Finite ι'] [Primcodable ι'] (L : List ι) (hL : ∀ s : ι, s ∈ L)
    (P' : Group.Generators (FreeGroup ι) ι') :
    IsDecidableDP P' (crossExpSumRels L) ↔ IsDecidableDPAb P' := by
  let P₀ : Group.Generators (FreeGroup ι) ι :=
    Group.Generators.ofFreeGroupHom (MonoidHom.id (FreeGroup ι)) Function.surjective_id
  have hP₀ : P₀.val = FreeGroup.of := rfl
  rw [isDecidableDP_iff_of_generators P' P₀ (crossExpSumRels L),
    isDecidableDPAb_iff_of_generators P' P₀]
  constructor
  · intro hcross
    have hexp := isDecidableDP_of_isPEInterpretableGroup P₀ (expSumRels L) P₀ (crossExpSumRels L)
      (isPEInterpretableGroup_expSum_in_crossExpSum L P₀) hcross
    exact isDecidableDP_of_isPEInterpretableGroup P₀ (abelianPredSpec (FreeGroup ι)) P₀
      (expSumRels L) (isPEInterpretableGroup_ab_in_expSum L hL P₀) hexp
  · intro hab
    exact isDecidableDP_of_isPEInterpretableGroup P₀ (crossExpSumRels L) P₀
      (abelianPredSpec (FreeGroup ι)) (isPEInterpretableGroup_crossExpSum_in_ab L hL P₀ hP₀) hab

end ExpSumAndAbelianization

section UndecidabilityAndInterpretation

/-- Observation in Remark 3.4: for distinct generators `s₁ ≠ s₂`, the set
`{(of s₁ * (of s₂)^t₁)^t₂ | t₁, t₂ ∈ ℤ}` is positive-existentially definable in `FreeGroup ι`
without any extra relations (`R = []`). -/
theorem isPEDefinableIn_expSumPowMul {ι : Type*} (P : Group.Generators (FreeGroup ι) ι)
    (hP : P.val = FreeGroup.of) {s₁ s₂ : ι} (hne : s₁ ≠ s₂) :
    Set.IsPEDefinableIn P [] 1
      {a : Fin 1 → FreeGroup ι |
        ∃ t₁ t₂ : ℤ, a 0 = (FreeGroup.of s₁ * (FreeGroup.of s₂) ^ t₁) ^ t₂} := by
  let commB : GroupEqWord ι :=
    FreeGroup.of (.inr 1) * FreeGroup.of (.inl s₂) *
      (FreeGroup.of (.inr 1))⁻¹ * (FreeGroup.of (.inl s₂))⁻¹
  let commA : GroupEqWord ι :=
    FreeGroup.of (.inr 0) * (FreeGroup.of (.inl s₁) * FreeGroup.of (.inr 1)) *
      (FreeGroup.of (.inr 0))⁻¹ * (FreeGroup.of (.inl s₁) * FreeGroup.of (.inr 1))⁻¹
  refine ⟨[⟨[commB, commA], []⟩], fun a ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, GroupEqFormula.satisfies_def, exists_eq_left,
    GroupEqClause.satisfies_def, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, IsEmpty.forall_iff, implies_true, and_true, commB, commA, GroupEqWord.eval_mul,
    GroupEqWord.eval_inv, GroupEqWord.eval_of_inr, GroupEqWord.eval_of_inl, hP]
  constructor
  · rintro ⟨t₁, t₂, ht⟩
    refine ⟨fun k ↦ if k = 0 then a 0 else (FreeGroup.of s₂) ^ t₁,
      fun i ↦ by fin_cases i; rfl, ?_, ?_⟩
    · simp only [one_ne_zero, ↓reduceIte]
      have hcomm : (FreeGroup.of s₂) ^ t₁ * FreeGroup.of s₂ =
          FreeGroup.of s₂ * (FreeGroup.of s₂) ^ t₁ := (Commute.self_zpow _ t₁).symm.eq
      rw [hcomm, mul_assoc (FreeGroup.of s₂), mul_inv_cancel, mul_one, mul_inv_cancel]
    · simp only [one_ne_zero, ↓reduceIte, ht]
      have hcomm : (FreeGroup.of s₁ * (FreeGroup.of s₂) ^ t₁) ^ t₂ *
          (FreeGroup.of s₁ * (FreeGroup.of s₂) ^ t₁) =
          (FreeGroup.of s₁ * (FreeGroup.of s₂) ^ t₁) *
          (FreeGroup.of s₁ * (FreeGroup.of s₂) ^ t₁) ^ t₂ := (Commute.self_zpow _ t₂).symm.eq
      rw [hcomm, mul_assoc (FreeGroup.of s₁ * (FreeGroup.of s₂) ^ t₁), mul_inv_cancel, mul_one,
        mul_inv_cancel]
  · rintro ⟨σ, hσ, hcb, hca⟩
    have h0 : σ 0 = a 0 := hσ 0
    have hcb' : σ 1 * FreeGroup.of s₂ = FreeGroup.of s₂ * σ 1 :=
      eq_of_mul_inv_eq_one (by simpa [mul_assoc] using hcb)
    obtain ⟨t₁, ht₁⟩ := Subgroup.mem_zpowers_iff.mp (FreeGroup.mem_zpowers_of_of_commute hcb')
    have hca' : a 0 * (FreeGroup.of s₁ * (FreeGroup.of s₂) ^ t₁) =
        (FreeGroup.of s₁ * (FreeGroup.of s₂) ^ t₁) * a 0 := by
      rw [← h0, ht₁]
      exact eq_of_mul_inv_eq_one (by simpa [mul_assoc] using hca)
    obtain ⟨t₂, ht₂⟩ := (commute_of_mul_of_zpow_iff hne t₁ (a 0)).mp hca'
    exact ⟨t₁, t₂, ht₂⟩

/-- Proof of Theorem 3.3: when `2 ≤ Nat.card ι`, the ring `ℤ` is
positive-existentially interpretable in `(FreeGroup ι, crossExpSumRels L)`. -/
theorem isPEInterpretableRing_int_in_crossExpSum {ι : Type*} [Finite ι] (hcard : 2 ≤ Nat.card ι)
    (L : List ι) (hL : ∀ s : ι, s ∈ L) (P : Group.Generators (FreeGroup ι) ι)
    (hP : P.val = FreeGroup.of) :
    IsPEInterpretableRing ℤ [] P (crossExpSumRels L) := by
  classical
  have : Nontrivial ι := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨s₁, s₂, hne⟩ := exists_pair_ne ι
  let D : Set (FreeGroup ι) := {x | ∃ t : ℤ, x = (FreeGroup.of s₁) ^ t}
  let φ : D → ℤ := fun x ↦ expSum s₁ x.1
  have hD_iff (x : FreeGroup ι) : x ∈ D ↔ x * FreeGroup.of s₁ = FreeGroup.of s₁ * x :=
    ⟨fun ⟨t, ht⟩ ↦ ht ▸ (Commute.self_zpow _ t).symm.eq,
     fun h ↦ let ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp (FreeGroup.mem_zpowers_of_of_commute h)
       ⟨t, ht.symm⟩⟩
  have hφ_zpow (t : ℤ) (h : (FreeGroup.of s₁) ^ t ∈ D) :
      φ ⟨(FreeGroup.of s₁) ^ t, h⟩ = t := by
    simp [φ]
  have hφ_eq (x : FreeGroup ι) (hx : x ∈ D) : x = (FreeGroup.of s₁) ^ (φ ⟨x, hx⟩) := by
    obtain ⟨t, rfl⟩ := hx
    rw [hφ_zpow]
  have hsurj : Function.Surjective φ := fun t ↦
    ⟨⟨(FreeGroup.of s₁) ^ t, ⟨t, rfl⟩⟩, hφ_zpow t ⟨t, rfl⟩⟩
  let commS1 (k : ℕ) : GroupEqWord ι :=
    FreeGroup.of (.inr k) * FreeGroup.of (.inl s₁) *
      (FreeGroup.of (.inr k))⁻¹ * (FreeGroup.of (.inl s₁))⁻¹
  have hcomm_eval (σ : ℕ → FreeGroup ι) (k : ℕ) (w : GroupEqWord ι) :
      GroupEqWord.eval P σ (FreeGroup.of (.inr k) * w * (FreeGroup.of (.inr k))⁻¹ * w⁻¹) = 1 ↔
        σ k * GroupEqWord.eval P σ w = GroupEqWord.eval P σ w * σ k := by
    simp only [GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr]
    constructor
    · intro h; exact eq_of_mul_inv_eq_one (by simpa [mul_assoc] using h)
    · intro h; rw [h, mul_assoc (GroupEqWord.eval P σ w), mul_inv_cancel, mul_one, mul_inv_cancel]
  refine IsPEInterpretableRing.of_dimOne ℤ [] P (crossExpSumRels L) D φ hsurj ?_ ?_ ?_ ?_
    (fun r hr ↦ False.elim (List.not_mem_nil hr))
  · refine ⟨[⟨[commS1 0], []⟩], fun a ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, GroupEqFormula.satisfies_def, List.mem_singleton,
      exists_eq_left, GroupEqClause.satisfies_def, forall_eq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true, hD_iff]
    dsimp only [commS1]
    simp_rw [hcomm_eval _ 0 (FreeGroup.of (.inl s₁))]
    simp only [GroupEqWord.eval_of_inl, hP]
    exact ⟨fun h ↦ ⟨fun _ ↦ a 0, fun i ↦ by fin_cases i; rfl, h⟩,
      fun ⟨σ, hσ, hEq⟩ ↦ (hσ 0) ▸ hEq⟩
  · refine ⟨[⟨[commS1 0, commS1 1, commS1 2,
        FreeGroup.of (.inr 0) * FreeGroup.of (.inr 1) * (FreeGroup.of (.inr 2))⁻¹], []⟩],
      fun a ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, GroupEqFormula.satisfies_def, exists_eq_left,
      GroupEqClause.satisfies_def, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, and_true]
    constructor
    · rintro ⟨hD, hadd⟩
      refine ⟨fun i ↦ a ⟨min i 2, by omega⟩, fun i ↦ by fin_cases i <;> rfl, ?_, ?_, ?_, ?_⟩
      · dsimp only [commS1]; rw [hcomm_eval _ 0 (FreeGroup.of (.inl s₁))]
        simp [GroupEqWord.eval_of_inl, hP, ← hD_iff, hD 0]
      · dsimp only [commS1]; rw [hcomm_eval _ 1 (FreeGroup.of (.inl s₁))]
        simp [GroupEqWord.eval_of_inl, hP, ← hD_iff, hD 1]
      · dsimp only [commS1]; rw [hcomm_eval _ 2 (FreeGroup.of (.inl s₁))]
        simp [GroupEqWord.eval_of_inl, hP, ← hD_iff, hD 2]
      · have ha2 : a 0 * a 1 = a 2 := by
          conv_lhs => rw [hφ_eq (a 0) (hD 0), hφ_eq (a 1) (hD 1)]
          conv_rhs => rw [hφ_eq (a 2) (hD 2)]
          rw [← zpow_add, hadd]
        simp [ha2]
    · rintro ⟨σ, hσ, hc0, hc1, hc2, hmul⟩
      have h0 : σ 0 = a 0 := hσ 0
      have h1 : σ 1 = a 1 := hσ 1
      have h2 : σ 2 = a 2 := hσ 2
      have hD : ∀ i : Fin 3, a i ∈ D := fun i ↦ by
        fin_cases i
        · change a 0 ∈ D; rw [hD_iff, ← h0]; simpa [GroupEqWord.eval_of_inl, hP] using
            (hcomm_eval σ 0 (FreeGroup.of (.inl s₁))).mp hc0
        · change a 1 ∈ D; rw [hD_iff, ← h1]; simpa [GroupEqWord.eval_of_inl, hP] using
            (hcomm_eval σ 1 (FreeGroup.of (.inl s₁))).mp hc1
        · change a 2 ∈ D; rw [hD_iff, ← h2]; simpa [GroupEqWord.eval_of_inl, hP] using
            (hcomm_eval σ 2 (FreeGroup.of (.inl s₁))).mp hc2
      refine ⟨hD, ?_⟩
      simp only [GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr,
        h0, h1, h2] at hmul
      have ha2 : a 0 * a 1 = a 2 := eq_of_mul_inv_eq_one hmul
      have hsum := congrArg (expSum s₁) ha2
      rw [expSum_mul] at hsum
      exact hsum
  · have hmem11 : crossExpSumRelSpec s₁ s₁ ∈ crossExpSumRels L :=
      List.mem_map.mpr ⟨(s₁, s₁), List.mem_product.mpr ⟨hL s₁, hL s₁⟩, rfl⟩
    have hmem12 : crossExpSumRelSpec s₁ s₂ ∈ crossExpSumRels L :=
      List.mem_map.mpr ⟨(s₁, s₂), List.mem_product.mpr ⟨hL s₁, hL s₂⟩, rfl⟩
    obtain ⟨idx11, hidx11, hget11⟩ := List.mem_iff_getElem.mp hmem11
    obtain ⟨idx12, hidx12, hget12⟩ := List.mem_iff_getElem.mp hmem12
    let commB : GroupEqWord ι :=
      FreeGroup.of (.inr 3) * FreeGroup.of (.inl s₂) *
        (FreeGroup.of (.inr 3))⁻¹ * (FreeGroup.of (.inl s₂))⁻¹
    let commC : GroupEqWord ι :=
      FreeGroup.of (.inr 4) * (FreeGroup.of (.inl s₁) * FreeGroup.of (.inr 3)) *
        (FreeGroup.of (.inr 4))⁻¹ * (FreeGroup.of (.inl s₁) * FreeGroup.of (.inr 3))⁻¹
    let atoms : List (GroupRelAtom ι) :=
      [⟨idx12, [FreeGroup.of (.inr 0), FreeGroup.of (.inr 3)]⟩,
       ⟨idx11, [FreeGroup.of (.inr 1), FreeGroup.of (.inr 4)]⟩,
       ⟨idx12, [FreeGroup.of (.inr 2), FreeGroup.of (.inr 4)]⟩]
    refine ⟨[⟨[commS1 0, commS1 1, commS1 2, commB, commC], atoms⟩], fun a ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, GroupEqFormula.satisfies_def, exists_eq_left,
      GroupEqClause.satisfies_def, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨hD, hmul⟩
      let t₁ := φ ⟨a 0, hD 0⟩
      let t₂ := φ ⟨a 1, hD 1⟩
      let t₃ := φ ⟨a 2, hD 2⟩
      have ht₁₂₃ : t₁ * t₂ = t₃ := hmul
      let b := (FreeGroup.of s₂) ^ t₁
      let c := (FreeGroup.of s₁ * b) ^ t₂
      let σ : ℕ → FreeGroup ι := fun v ↦
        if v = 0 then a 0
        else if v = 1 then a 1
        else if v = 2 then a 2
        else if v = 3 then b
        else if v = 4 then c
        else 1
      refine ⟨σ, fun i ↦ by fin_cases i <;> simp [σ], ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [commS1]; rw [hcomm_eval _ 0 (FreeGroup.of (.inl s₁))]
          simp [σ, GroupEqWord.eval_of_inl, hP, ← hD_iff, hD 0]
        · dsimp only [commS1]; rw [hcomm_eval _ 1 (FreeGroup.of (.inl s₁))]
          simp [σ, GroupEqWord.eval_of_inl, hP, ← hD_iff, hD 1]
        · dsimp only [commS1]; rw [hcomm_eval _ 2 (FreeGroup.of (.inl s₁))]
          simp [σ, GroupEqWord.eval_of_inl, hP, ← hD_iff, hD 2]
        · dsimp only [commB]; rw [hcomm_eval _ 3 (FreeGroup.of (.inl s₂))]
          simp [σ, GroupEqWord.eval_of_inl, hP, b, (Commute.self_zpow _ t₁).symm.eq]
        · dsimp only [commC]
          rw [hcomm_eval]
          simp [σ, GroupEqWord.eval_of_inl, hP, c, (Commute.self_zpow _ t₂).symm.eq]
      · intro at0 hat
        simp only [atoms, List.mem_cons, List.not_mem_nil, or_false] at hat
        rcases hat with rfl | rfl | rfl
        · simp only [GroupRelAtom.satisfies_def, List.getElem?_eq_getElem hidx12, hget12,
            List.length_cons, List.length_nil, zero_add, exists_true_left, Fin.val_zero,
            Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ, GroupEqWord.eval_of_inr,
            crossExpSumRelSpec]
          simp [σ, b, t₁, φ]
        · simp only [GroupRelAtom.satisfies_def, List.getElem?_eq_getElem hidx11, hget11,
            List.length_cons, List.length_nil, zero_add, exists_true_left, Fin.val_zero,
            Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ, GroupEqWord.eval_of_inr,
            crossExpSumRelSpec]
          simp [σ, c, b, expSum_of_ne hne.symm, t₂, φ]
        · simp only [GroupRelAtom.satisfies_def, List.getElem?_eq_getElem hidx12, hget12,
            List.length_cons, List.length_nil, zero_add, exists_true_left, Fin.val_zero,
            Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ, GroupEqWord.eval_of_inr,
            crossExpSumRelSpec]
          simp [σ, c, b, expSum_of_ne hne, ← ht₁₂₃, mul_comm t₁ t₂, t₃, φ]
    · rintro ⟨σ, hσ, ⟨hc0, hc1, hc2, hcb, hcc⟩, hatoms⟩
      have h0 : σ 0 = a 0 := hσ 0
      have h1 : σ 1 = a 1 := hσ 1
      have h2 : σ 2 = a 2 := hσ 2
      have hD : ∀ i : Fin 3, a i ∈ D := fun i ↦ by
        fin_cases i
        · change a 0 ∈ D; rw [hD_iff, ← h0]; simpa [GroupEqWord.eval_of_inl, hP] using
            (hcomm_eval σ 0 (FreeGroup.of (.inl s₁))).mp hc0
        · change a 1 ∈ D; rw [hD_iff, ← h1]; simpa [GroupEqWord.eval_of_inl, hP] using
            (hcomm_eval σ 1 (FreeGroup.of (.inl s₁))).mp hc1
        · change a 2 ∈ D; rw [hD_iff, ← h2]; simpa [GroupEqWord.eval_of_inl, hP] using
            (hcomm_eval σ 2 (FreeGroup.of (.inl s₁))).mp hc2
      refine ⟨hD, ?_⟩
      have hcb' : σ 3 * FreeGroup.of s₂ = FreeGroup.of s₂ * σ 3 := by
        simpa [GroupEqWord.eval_of_inl, hP] using (hcomm_eval σ 3 (FreeGroup.of (.inl s₂))).mp hcb
      obtain ⟨t₁, ht₁⟩ := Subgroup.mem_zpowers_iff.mp (FreeGroup.mem_zpowers_of_of_commute hcb')
      have hcc' : σ 4 * (FreeGroup.of s₁ * (FreeGroup.of s₂) ^ t₁) =
          (FreeGroup.of s₁ * (FreeGroup.of s₂) ^ t₁) * σ 4 := by
        rw [ht₁]
        have hm := (hcomm_eval σ 4 (FreeGroup.of (.inl s₁) * FreeGroup.of (.inr 3))).mp hcc
        simp only [GroupEqWord.eval_mul, GroupEqWord.eval_of_inl, GroupEqWord.eval_of_inr,
          hP] at hm
        exact hm
      obtain ⟨t₂, ht₂⟩ := (commute_of_mul_of_zpow_iff hne t₁ (σ 4)).mp hcc'
      have ha1 := hatoms ⟨idx12, [FreeGroup.of (.inr 0), FreeGroup.of (.inr 3)]⟩
        (by simp [atoms])
      have ha2 := hatoms ⟨idx11, [FreeGroup.of (.inr 1), FreeGroup.of (.inr 4)]⟩
        (by simp [atoms])
      have ha3 := hatoms ⟨idx12, [FreeGroup.of (.inr 2), FreeGroup.of (.inr 4)]⟩
        (by simp [atoms])
      simp only [GroupRelAtom.satisfies_def, List.getElem?_eq_getElem hidx12, hget12,
        List.getElem?_eq_getElem hidx11, hget11, List.length_cons, List.length_nil, zero_add,
        exists_true_left, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
        List.getElem_cons_succ, GroupEqWord.eval_of_inr, crossExpSumRelSpec,
        h0, h1, h2] at ha1 ha2 ha3
      rw [← ht₁, expSum_zpow, expSum_of_self, mul_one] at ha1
      rw [ht₂, expSum_zpow, expSum_mul, expSum_of_self, expSum_zpow,
        expSum_of_ne hne.symm, mul_zero, add_zero, mul_one] at ha2
      rw [ht₂, expSum_zpow, expSum_mul, expSum_of_ne hne, expSum_zpow,
        expSum_of_self, mul_one, zero_add] at ha3
      dsimp only [φ]
      rw [ha1, ha2, ha3, mul_comm]
  · refine ⟨[⟨[commS1 0, commS1 1, FreeGroup.of (.inr 0) * (FreeGroup.of (.inr 1))⁻¹], []⟩],
      fun a ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, GroupEqFormula.satisfies_def, exists_eq_left,
      GroupEqClause.satisfies_def, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, and_true]
    constructor
    · rintro ⟨hD, heq⟩
      refine ⟨fun i ↦ a ⟨min i 1, by omega⟩, fun i ↦ by fin_cases i <;> rfl, ?_, ?_, ?_⟩
      · dsimp only [commS1]; rw [hcomm_eval _ 0 (FreeGroup.of (.inl s₁))]
        simp [GroupEqWord.eval_of_inl, hP, ← hD_iff, hD 0]
      · dsimp only [commS1]; rw [hcomm_eval _ 1 (FreeGroup.of (.inl s₁))]
        simp [GroupEqWord.eval_of_inl, hP, ← hD_iff, hD 1]
      · have h01 : a 0 = a 1 := by
          rw [hφ_eq (a 0) (hD 0), hφ_eq (a 1) (hD 1), heq]
        simp [h01]
    · rintro ⟨σ, hσ, hc0, hc1, heq⟩
      have h0 : σ 0 = a 0 := hσ 0
      have h1 : σ 1 = a 1 := hσ 1
      have hD : ∀ i : Fin 2, a i ∈ D := fun i ↦ by
        fin_cases i
        · change a 0 ∈ D; rw [hD_iff, ← h0]; simpa [GroupEqWord.eval_of_inl, hP] using
            (hcomm_eval σ 0 (FreeGroup.of (.inl s₁))).mp hc0
        · change a 1 ∈ D; rw [hD_iff, ← h1]; simpa [GroupEqWord.eval_of_inl, hP] using
            (hcomm_eval σ 1 (FreeGroup.of (.inl s₁))).mp hc1
      refine ⟨hD, ?_⟩
      simp only [GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr,
        h0, h1] at heq
      have heq' : a 0 = a 1 := eq_of_mul_inv_eq_one heq
      dsimp only [φ]
      rw [heq']

/-- Observation in Remark 3.4: when `2 ≤ Nat.card ι`, the ring `ℤ` is
positive-existentially interpretable in `(FreeGroup ι, abelianPredSpec (FreeGroup ι))`. -/
theorem isPEInterpretableRing_int_in_ab {ι : Type*} [Finite ι] (hcard : 2 ≤ Nat.card ι)
    (P : Group.Generators (FreeGroup ι) ι) (hP : P.val = FreeGroup.of) :
    IsPEInterpretableRing ℤ [] P (abelianPredSpec (FreeGroup ι)) := by
  classical
  have : Nontrivial ι := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨s₁, s₂, hne⟩ := exists_pair_ne ι
  let D : Set (FreeGroup ι) := {x | ∃ t : ℤ, x = (FreeGroup.of s₁) ^ t}
  let φ : D → ℤ := fun x ↦ expSum s₁ x.1
  have hD_iff (x : FreeGroup ι) : x ∈ D ↔ x * FreeGroup.of s₁ = FreeGroup.of s₁ * x :=
    ⟨fun ⟨t, ht⟩ ↦ ht ▸ (Commute.self_zpow _ t).symm.eq,
     fun h ↦ let ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp (FreeGroup.mem_zpowers_of_of_commute h)
       ⟨t, ht.symm⟩⟩
  have hφ_zpow (t : ℤ) (h : (FreeGroup.of s₁) ^ t ∈ D) :
      φ ⟨(FreeGroup.of s₁) ^ t, h⟩ = t := by
    simp [φ]
  have hφ_eq (x : FreeGroup ι) (hx : x ∈ D) : x = (FreeGroup.of s₁) ^ (φ ⟨x, hx⟩) := by
    obtain ⟨t, rfl⟩ := hx
    rw [hφ_zpow]
  have hsurj : Function.Surjective φ := fun t ↦
    ⟨⟨(FreeGroup.of s₁) ^ t, ⟨t, rfl⟩⟩, hφ_zpow t ⟨t, rfl⟩⟩
  let commW (k : ℕ) (w : GroupEqWord ι) : GroupEqWord ι :=
    FreeGroup.of (.inr k) * w * (FreeGroup.of (.inr k))⁻¹ * w⁻¹
  have hcomm_eval (σ : ℕ → FreeGroup ι) (k : ℕ) (w : GroupEqWord ι) :
      GroupEqWord.eval P σ (commW k w) = 1 ↔
        σ k * GroupEqWord.eval P σ w = GroupEqWord.eval P σ w * σ k := by
    simp only [commW, GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr]
    constructor
    · intro h; exact eq_of_mul_inv_eq_one (by simpa [mul_assoc] using h)
    · intro h; rw [h, mul_assoc (GroupEqWord.eval P σ w), mul_inv_cancel, mul_one, mul_inv_cancel]
  refine IsPEInterpretableRing.of_dimOne ℤ [] P (abelianPredSpec (FreeGroup ι)) D φ hsurj ?_ ?_ ?_
    ?_ (fun r hr ↦ False.elim (List.not_mem_nil hr))
  · refine ⟨[⟨[commW 0 (FreeGroup.of (.inl s₁))], []⟩], fun a ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, GroupEqFormula.satisfies_def, List.mem_singleton,
      exists_eq_left, GroupEqClause.satisfies_def, forall_eq, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true, hD_iff]
    simp_rw [hcomm_eval _ 0 (FreeGroup.of (.inl s₁))]
    simp only [GroupEqWord.eval_of_inl, hP]
    exact ⟨fun h ↦ ⟨fun _ ↦ a 0, fun i ↦ by fin_cases i; rfl, h⟩,
      fun ⟨σ, hσ, hEq⟩ ↦ (hσ 0) ▸ hEq⟩
  · refine ⟨[⟨[commW 0 (FreeGroup.of (.inl s₁)), commW 1 (FreeGroup.of (.inl s₁)),
        commW 2 (FreeGroup.of (.inl s₁)),
        FreeGroup.of (.inr 0) * FreeGroup.of (.inr 1) * (FreeGroup.of (.inr 2))⁻¹], []⟩],
      fun a ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, GroupEqFormula.satisfies_def, exists_eq_left,
      GroupEqClause.satisfies_def, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, and_true]
    constructor
    · rintro ⟨hD, hadd⟩
      refine ⟨fun i ↦ a ⟨min i 2, by omega⟩, fun i ↦ by fin_cases i <;> rfl, ?_, ?_, ?_, ?_⟩
      · rw [hcomm_eval]; simp [GroupEqWord.eval_of_inl, hP, ← hD_iff, hD 0]
      · rw [hcomm_eval]; simp [GroupEqWord.eval_of_inl, hP, ← hD_iff, hD 1]
      · rw [hcomm_eval]; simp [GroupEqWord.eval_of_inl, hP, ← hD_iff, hD 2]
      · have ha2 : a 0 * a 1 = a 2 := by
          conv_lhs => rw [hφ_eq (a 0) (hD 0), hφ_eq (a 1) (hD 1)]
          conv_rhs => rw [hφ_eq (a 2) (hD 2)]
          rw [← zpow_add, hadd]
        simp [ha2]
    · rintro ⟨σ, hσ, hc0, hc1, hc2, hmul⟩
      have h0 : σ 0 = a 0 := hσ 0
      have h1 : σ 1 = a 1 := hσ 1
      have h2 : σ 2 = a 2 := hσ 2
      have hD : ∀ i : Fin 3, a i ∈ D := fun i ↦ by
        fin_cases i
        · change a 0 ∈ D; rw [hD_iff, ← h0]
          simpa [GroupEqWord.eval_of_inl, hP] using (hcomm_eval _ _ _).mp hc0
        · change a 1 ∈ D; rw [hD_iff, ← h1]
          simpa [GroupEqWord.eval_of_inl, hP] using (hcomm_eval _ _ _).mp hc1
        · change a 2 ∈ D; rw [hD_iff, ← h2]
          simpa [GroupEqWord.eval_of_inl, hP] using (hcomm_eval _ _ _).mp hc2
      refine ⟨hD, ?_⟩
      simp only [GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr,
        h0, h1, h2] at hmul
      have hsum := congrArg (expSum s₁) (eq_of_mul_inv_eq_one hmul)
      rw [expSum_mul] at hsum
      exact hsum
  · let eqs : List (GroupEqWord ι) :=
      [commW 0 (FreeGroup.of (.inl s₁)), commW 1 (FreeGroup.of (.inl s₁)),
       commW 2 (FreeGroup.of (.inl s₁)), commW 3 (FreeGroup.of (.inl s₂)),
       commW 4 (FreeGroup.of (.inl s₁) * FreeGroup.of (.inr 3)),
       commW 5 (FreeGroup.of (.inl s₁) * FreeGroup.of (.inl s₂)),
       commW 6 (FreeGroup.of (.inl s₂)),
       commW 7 (FreeGroup.of (.inl s₁)),
       commW 8 (FreeGroup.of (.inl s₂)),
       commW 9 (FreeGroup.of (.inl s₁) * FreeGroup.of (.inl s₂))]
    let atoms : List (GroupRelAtom ι) :=
      [⟨0, [FreeGroup.of (.inr 5), FreeGroup.of (.inr 0) * FreeGroup.of (.inr 3)]⟩,
       ⟨0, [FreeGroup.of (.inr 4), FreeGroup.of (.inr 1) * FreeGroup.of (.inr 6)]⟩,
       ⟨0, [FreeGroup.of (.inr 4), FreeGroup.of (.inr 7) * FreeGroup.of (.inr 8)]⟩,
       ⟨0, [FreeGroup.of (.inr 9), FreeGroup.of (.inr 2) * FreeGroup.of (.inr 8)]⟩]
    refine ⟨[⟨eqs, atoms⟩], fun a ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, GroupEqFormula.satisfies_def, List.mem_singleton, exists_eq_left,
      GroupEqClause.satisfies_def]
    constructor
    · rintro ⟨hD, hmul⟩
      let t₁ := φ ⟨a 0, hD 0⟩
      let t₂ := φ ⟨a 1, hD 1⟩
      let t₃ := φ ⟨a 2, hD 2⟩
      have ht₁₂₃ : t₁ * t₂ = t₃ := hmul
      let b := (FreeGroup.of s₂) ^ t₁
      let c := (FreeGroup.of s₁ * b) ^ t₂
      let σ : ℕ → FreeGroup ι := fun v ↦
        if v = 0 then a 0
        else if v = 1 then a 1
        else if v = 2 then a 2
        else if v = 3 then b
        else if v = 4 then c
        else if v = 5 then (FreeGroup.of s₁ * FreeGroup.of s₂) ^ t₁
        else if v = 6 then (FreeGroup.of s₂) ^ (t₁ * t₂)
        else if v = 7 then (FreeGroup.of s₁) ^ t₂
        else if v = 8 then (FreeGroup.of s₂) ^ (t₁ * t₂)
        else if v = 9 then (FreeGroup.of s₁ * FreeGroup.of s₂) ^ t₃
        else 1
      refine ⟨σ, fun i ↦ by fin_cases i <;> simp [σ], ?_, ?_⟩
      · intro w hw
        simp only [eqs, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rw [hcomm_eval]
        · simp [σ, GroupEqWord.eval_of_inl, hP, ← hD_iff, hD 0]
        · simp [σ, GroupEqWord.eval_of_inl, hP, ← hD_iff, hD 1]
        · simp [σ, GroupEqWord.eval_of_inl, hP, ← hD_iff, hD 2]
        · simp [σ, GroupEqWord.eval_of_inl, hP, b, (Commute.self_zpow _ t₁).symm.eq]
        · simp [σ, GroupEqWord.eval_of_inl, hP, c, (Commute.self_zpow _ t₂).symm.eq]
        · simp [σ, GroupEqWord.eval_of_inl, hP, (Commute.self_zpow _ t₁).symm.eq]
        · simp [σ, GroupEqWord.eval_of_inl, hP, (Commute.self_zpow _ (t₁ * t₂)).symm.eq]
        · simp [σ, GroupEqWord.eval_of_inl, hP, (Commute.self_zpow _ t₂).symm.eq]
        · simp [σ, GroupEqWord.eval_of_inl, hP, (Commute.self_zpow _ (t₁ * t₂)).symm.eq]
        · simp [σ, GroupEqWord.eval_of_inl, hP, (Commute.self_zpow _ t₃).symm.eq]
      · intro at0 hat
        simp only [atoms, List.mem_cons, List.not_mem_nil, or_false] at hat
        rcases hat with rfl | rfl | rfl | rfl <;>
          simp only [GroupRelAtom.satisfies_def, abelianPredSpec_def, List.getElem?_cons_zero,
            List.length_cons, List.length_nil, zero_add, exists_true_left, Fin.val_zero,
            Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ, GroupEqWord.eval_of_inr,
            GroupEqWord.eval_mul, abelianization_eq_iff_forall_expSum] <;>
          intro s
        · have ha0 : σ 0 = (FreeGroup.of s₁) ^ t₁ := by simp [σ, t₁, ← hφ_eq (a 0) (hD 0)]
          have hσ3 : σ 3 = (FreeGroup.of s₂) ^ t₁ := by simp [σ, b]
          have hσ5 : σ 5 = (FreeGroup.of s₁ * FreeGroup.of s₂) ^ t₁ := by simp [σ]
          rw [hσ5, ha0, hσ3, expSum_zpow, expSum_mul, expSum_mul, expSum_zpow,
            expSum_zpow, mul_add]
        · have ha1 : σ 1 = (FreeGroup.of s₁) ^ t₂ := by simp [σ, t₂, ← hφ_eq (a 1) (hD 1)]
          have hσ4 : σ 4 = (FreeGroup.of s₁ * (FreeGroup.of s₂) ^ t₁) ^ t₂ := by simp [σ, c, b]
          have hσ6 : σ 6 = (FreeGroup.of s₂) ^ (t₁ * t₂) := by simp [σ]
          rw [hσ4, ha1, hσ6, expSum_zpow, expSum_mul, expSum_mul, expSum_zpow,
            expSum_zpow, expSum_zpow]
          ring
        · have hσ4 : σ 4 = (FreeGroup.of s₁ * (FreeGroup.of s₂) ^ t₁) ^ t₂ := by simp [σ, c, b]
          have hσ7 : σ 7 = (FreeGroup.of s₁) ^ t₂ := by simp [σ]
          have hσ8 : σ 8 = (FreeGroup.of s₂) ^ (t₁ * t₂) := by simp [σ]
          rw [hσ4, hσ7, hσ8, expSum_zpow, expSum_mul, expSum_mul, expSum_zpow,
            expSum_zpow, expSum_zpow]
          ring
        · have ha2 : σ 2 = (FreeGroup.of s₁) ^ (t₁ * t₂) := by
            simp [σ, ht₁₂₃, t₃, ← hφ_eq (a 2) (hD 2)]
          have hσ8 : σ 8 = (FreeGroup.of s₂) ^ (t₁ * t₂) := by simp [σ]
          have hσ9 : σ 9 = (FreeGroup.of s₁ * FreeGroup.of s₂) ^ (t₁ * t₂) := by simp [σ, ht₁₂₃]
          rw [hσ9, ha2, hσ8, expSum_zpow, expSum_mul, expSum_mul, expSum_zpow,
            expSum_zpow, mul_add]
    · rintro ⟨σ, hσ, heqs, hatoms⟩
      have heq_w (w : GroupEqWord ι) (hw : w ∈ eqs) : GroupEqWord.eval P σ w = 1 := heqs w hw
      have h0 : σ 0 = a 0 := hσ 0
      have h1 : σ 1 = a 1 := hσ 1
      have h2 : σ 2 = a 2 := hσ 2
      have hD : ∀ i : Fin 3, a i ∈ D := fun i ↦ by
        fin_cases i
        · change a 0 ∈ D; rw [hD_iff, ← h0]
          simpa [GroupEqWord.eval_of_inl, hP] using
            (hcomm_eval σ 0 (FreeGroup.of (.inl s₁))).mp (heq_w _ (by simp [eqs]))
        · change a 1 ∈ D; rw [hD_iff, ← h1]
          simpa [GroupEqWord.eval_of_inl, hP] using
            (hcomm_eval σ 1 (FreeGroup.of (.inl s₁))).mp (heq_w _ (by simp [eqs]))
        · change a 2 ∈ D; rw [hD_iff, ← h2]
          simpa [GroupEqWord.eval_of_inl, hP] using
            (hcomm_eval σ 2 (FreeGroup.of (.inl s₁))).mp (heq_w _ (by simp [eqs]))
      refine ⟨hD, ?_⟩
      have hcb : σ 3 * FreeGroup.of s₂ = FreeGroup.of s₂ * σ 3 := by
        simpa [GroupEqWord.eval_of_inl, hP] using
          (hcomm_eval σ 3 (FreeGroup.of (.inl s₂))).mp (heq_w _ (by simp [eqs]))
      obtain ⟨t₁, ht₁⟩ := Subgroup.mem_zpowers_iff.mp (FreeGroup.mem_zpowers_of_of_commute hcb)
      have hcc : σ 4 * (FreeGroup.of s₁ * (FreeGroup.of s₂) ^ t₁) =
          (FreeGroup.of s₁ * (FreeGroup.of s₂) ^ t₁) * σ 4 := by
        rw [ht₁]
        have hm := (hcomm_eval σ 4 (FreeGroup.of (.inl s₁) * FreeGroup.of (.inr 3))).mp
          (heq_w _ (by simp [eqs]))
        simpa [GroupEqWord.eval_mul, GroupEqWord.eval_of_inl, GroupEqWord.eval_of_inr, hP] using hm
      obtain ⟨t₂, ht₂⟩ := (commute_of_mul_of_zpow_iff hne t₁ (σ 4)).mp hcc
      have hz5 : σ 5 * (FreeGroup.of s₁ * FreeGroup.of s₂) =
          (FreeGroup.of s₁ * FreeGroup.of s₂) * σ 5 := by
        have hm := (hcomm_eval σ 5 (FreeGroup.of (.inl s₁) * FreeGroup.of (.inl s₂))).mp
          (heq_w _ (by simp [eqs]))
        simp only [GroupEqWord.eval_mul, GroupEqWord.eval_of_inl, hP] at hm
        exact hm
      obtain ⟨k₅, hk₅⟩ := (commute_of_mul_of_ne hne (σ 5)).mp hz5
      have hy6 : σ 6 * FreeGroup.of s₂ = FreeGroup.of s₂ * σ 6 := by
        simpa [GroupEqWord.eval_of_inl, hP] using
          (hcomm_eval σ 6 (FreeGroup.of (.inl s₂))).mp (heq_w _ (by simp [eqs]))
      obtain ⟨k₆, hk₆⟩ := Subgroup.mem_zpowers_iff.mp (FreeGroup.mem_zpowers_of_of_commute hy6)
      have hx7 : σ 7 * FreeGroup.of s₁ = FreeGroup.of s₁ * σ 7 := by
        simpa [GroupEqWord.eval_of_inl, hP] using
          (hcomm_eval σ 7 (FreeGroup.of (.inl s₁))).mp (heq_w _ (by simp [eqs]))
      obtain ⟨k₇, hk₇⟩ := Subgroup.mem_zpowers_iff.mp (FreeGroup.mem_zpowers_of_of_commute hx7)
      have hy8 : σ 8 * FreeGroup.of s₂ = FreeGroup.of s₂ * σ 8 := by
        simpa [GroupEqWord.eval_of_inl, hP] using
          (hcomm_eval σ 8 (FreeGroup.of (.inl s₂))).mp (heq_w _ (by simp [eqs]))
      obtain ⟨k₈, hk₈⟩ := Subgroup.mem_zpowers_iff.mp (FreeGroup.mem_zpowers_of_of_commute hy8)
      have hz9 : σ 9 * (FreeGroup.of s₁ * FreeGroup.of s₂) =
          (FreeGroup.of s₁ * FreeGroup.of s₂) * σ 9 := by
        have hm := (hcomm_eval σ 9 (FreeGroup.of (.inl s₁) * FreeGroup.of (.inl s₂))).mp
          (heq_w _ (by simp [eqs]))
        simp only [GroupEqWord.eval_mul, GroupEqWord.eval_of_inl, hP] at hm
        exact hm
      obtain ⟨k₉, hk₉⟩ := (commute_of_mul_of_ne hne (σ 9)).mp hz9
      have hat1 :=
        hatoms ⟨0, [FreeGroup.of (.inr 5), FreeGroup.of (.inr 0) * FreeGroup.of (.inr 3)]⟩
          (by simp [atoms])
      have hat2 :=
        hatoms ⟨0, [FreeGroup.of (.inr 4), FreeGroup.of (.inr 1) * FreeGroup.of (.inr 6)]⟩
          (by simp [atoms])
      have hat3 :=
        hatoms ⟨0, [FreeGroup.of (.inr 4), FreeGroup.of (.inr 7) * FreeGroup.of (.inr 8)]⟩
          (by simp [atoms])
      have hat4 :=
        hatoms ⟨0, [FreeGroup.of (.inr 9), FreeGroup.of (.inr 2) * FreeGroup.of (.inr 8)]⟩
          (by simp [atoms])
      simp only [GroupRelAtom.satisfies_def, abelianPredSpec_def, List.getElem?_cons_zero,
        List.length_cons, List.length_nil, zero_add, exists_true_left, Fin.val_zero, Fin.val_one,
        List.getElem_cons_zero, List.getElem_cons_succ, GroupEqWord.eval_of_inr,
        GroupEqWord.eval_mul, abelianization_eq_iff_forall_expSum, h0, h1, h2]
        at hat1 hat2 hat3 hat4
      have h1a := hat1 s₁; have h1b := hat1 s₂
      rw [hk₅, ← ht₁, hφ_eq (a 0) (hD 0)] at h1a h1b
      simp only [expSum_zpow, expSum_mul, expSum_of_self, expSum_of_ne hne,
        expSum_of_ne hne.symm, add_zero, zero_add, mul_one, mul_zero] at h1a h1b
      have h2a := hat2 s₁
      rw [ht₂, ← hk₆, hφ_eq (a 1) (hD 1)] at h2a
      simp only [expSum_zpow, expSum_mul, expSum_of_self, expSum_of_ne hne.symm, add_zero,
        mul_one, mul_zero] at h2a
      have h3b := hat3 s₂
      rw [ht₂, ← hk₇, ← hk₈] at h3b
      simp only [expSum_zpow, expSum_mul, expSum_of_self, expSum_of_ne hne, zero_add,
        mul_one, mul_zero] at h3b
      have h4a := hat4 s₁; have h4b := hat4 s₂
      rw [hk₉, ← hk₈, hφ_eq (a 2) (hD 2)] at h4a h4b
      simp only [expSum_zpow, expSum_mul, expSum_of_self, expSum_of_ne hne,
        expSum_of_ne hne.symm, add_zero, zero_add, mul_one, mul_zero] at h4a h4b
      rw [← h2a, ← h4a, h4b, ← h3b, ← h1b, h1a, mul_comm]
  · refine ⟨[⟨[commW 0 (FreeGroup.of (.inl s₁)), commW 1 (FreeGroup.of (.inl s₁)),
        FreeGroup.of (.inr 0) * (FreeGroup.of (.inr 1))⁻¹], []⟩], fun a ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, GroupEqFormula.satisfies_def, exists_eq_left,
      GroupEqClause.satisfies_def, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, IsEmpty.forall_iff, implies_true, and_true]
    constructor
    · rintro ⟨hD, heq⟩
      refine ⟨fun i ↦ a ⟨min i 1, by omega⟩, fun i ↦ by fin_cases i <;> rfl, ?_, ?_, ?_⟩
      · rw [hcomm_eval]; simp [GroupEqWord.eval_of_inl, hP, ← hD_iff, hD 0]
      · rw [hcomm_eval]; simp [GroupEqWord.eval_of_inl, hP, ← hD_iff, hD 1]
      · have h01 : a 0 = a 1 := by
          rw [hφ_eq (a 0) (hD 0), hφ_eq (a 1) (hD 1), heq]
        simp [h01]
    · rintro ⟨σ, hσ, hc0, hc1, heq⟩
      have h0 : σ 0 = a 0 := hσ 0
      have h1 : σ 1 = a 1 := hσ 1
      have hD : ∀ i : Fin 2, a i ∈ D := fun i ↦ by
        fin_cases i
        · change a 0 ∈ D; rw [hD_iff, ← h0]
          simpa [GroupEqWord.eval_of_inl, hP] using (hcomm_eval _ _ _).mp hc0
        · change a 1 ∈ D; rw [hD_iff, ← h1]
          simpa [GroupEqWord.eval_of_inl, hP] using (hcomm_eval _ _ _).mp hc1
      refine ⟨hD, ?_⟩
      simp only [GroupEqWord.eval_mul, GroupEqWord.eval_inv, GroupEqWord.eval_of_inr,
        h0, h1] at heq
      have heq' : a 0 = a 1 := eq_of_mul_inv_eq_one heq
      dsimp only [φ]
      rw [heq']

/-- **Theorem 3.3 (abelianization constraints)**: for any finite `Primcodable`
generating set `ι` with `2 ≤ Nat.card ι` and any finite `Primcodable` generating family `P'` of
`FreeGroup ι`, `DP(F(ι), ab)` is undecidable. -/
theorem not_isDecidableDPAb {ι ι' : Type*} [Finite ι] [Primcodable ι] (hcard : 2 ≤ Nat.card ι)
    [Finite ι'] [Primcodable ι'] (P' : Group.Generators (FreeGroup ι) ι') :
    ¬ IsDecidableDPAb P' := by
  let P₀ : Group.Generators (FreeGroup ι) ι :=
    Group.Generators.ofFreeGroupHom (MonoidHom.id (FreeGroup ι)) Function.surjective_id
  rw [isDecidableDPAb_iff_of_generators P' P₀]
  exact not_isDecidableDP_of_isPEInterpretableRing_int P₀ (abelianPredSpec (FreeGroup ι))
    (isPEInterpretableRing_int_in_ab hcard P₀ rfl)

/-- **Theorem 3.3 (same-letter exponent-sum constraints)**: for any finite
`Primcodable` alphabet `ι` with `2 ≤ Nat.card ι`, enumeration `L` of `ι`, and finite `Primcodable`
generating family `P'` of `FreeGroup ι`, `DP(F(ι), {|·|_i}_i)` is undecidable. -/
theorem not_isDecidableDP_expSum {ι ι' : Type*} [Finite ι] [Primcodable ι]
    (hcard : 2 ≤ Nat.card ι) (L : List ι) (hL : ∀ s : ι, s ∈ L)
    [Finite ι'] [Primcodable ι'] (P' : Group.Generators (FreeGroup ι) ι') :
    ¬ IsDecidableDP P' (expSumRels L) := by
  rw [dp_implications_freeGroup_expSum_iff_ab L hL P']
  exact not_isDecidableDPAb hcard P'

/-- **Theorem 3.3 (cross-generator exponent-sum constraints)**:
`DP(F(ι), {|·|_s = |·|_t}_{s, t})` is undecidable when `2 ≤ Nat.card ι`. -/
theorem not_isDecidableDP_crossExpSum {ι ι' : Type*} [Finite ι] [Primcodable ι]
    (hcard : 2 ≤ Nat.card ι) (L : List ι) (hL : ∀ s : ι, s ∈ L)
    [Finite ι'] [Primcodable ι'] (P' : Group.Generators (FreeGroup ι) ι') :
    ¬ IsDecidableDP P' (crossExpSumRels L) := by
  rw [dp_implications_freeGroup_crossExpSum_iff_ab L hL P']
  exact not_isDecidableDPAb hcard P'

/-- Concrete non-degenerate witness: `DP(F₂, ab)` is undecidable on `FreeGroup (Fin 2)`. -/
theorem fin2_not_isDecidableDPAb :
    ¬ IsDecidableDPAb
      (Group.Generators.ofFreeGroupHom (MonoidHom.id (FreeGroup (Fin 2)))
        Function.surjective_id) :=
  not_isDecidableDPAb (by simp) _

end UndecidabilityAndInterpretation

end Papers.arxiv_2204_13946.FreeGroups

end
