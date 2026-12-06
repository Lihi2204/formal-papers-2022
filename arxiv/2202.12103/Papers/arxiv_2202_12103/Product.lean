module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Sam
Hopkins, "A note on Möbius functions of upho posets", arXiv:2202.12103,
https://arxiv.org/abs/2202.12103 (Electron. J. Combin., 2022, https://doi.org/10.37236/11084).
Original paper copyright (c) 2022 Sam Hopkins, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Data.Pi.Interval
public import Papers.arxiv_2202_12103.Defs

import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Products and Finite Powers of Graded and Upho Posets

This module develops the coordinate-sum `ℕ`-grading, upper-homogeneity preservation, and
generating-function multiplicativity on binary products `P × Q` and finite indexed products
`∀ i : ι, P i` (in particular `Fin n → P`) inside `namespace Papers.arxiv_2202_12103`.

## Main declarations

- `Papers.arxiv_2202_12103.instIsUphoProd` and `Papers.arxiv_2202_12103.instIsUphoPi`:
  closure of upper homogeneous preorders under binary and arbitrary indexed products.
- `Papers.arxiv_2202_12103.instGradeOrderProd`,
  `Papers.arxiv_2202_12103.instGradeMinOrderProd`,
  `Papers.arxiv_2202_12103.instGradeOrderPi`, and
  `Papers.arxiv_2202_12103.instGradeMinOrderPi`: scoped coordinate-sum `ℕ`-gradings on binary
  and finite indexed products.
- `Papers.arxiv_2202_12103.instIsFiniteTypeGradedProd` and
  `Papers.arxiv_2202_12103.instIsFiniteTypeGradedPi`: preservation of finite-type gradings under
  binary and finite indexed products.
- `Papers.arxiv_2202_12103.rankGenFun_prod`, `Papers.arxiv_2202_12103.charGenFun_prod`,
  `Papers.arxiv_2202_12103.rankGenFun_pi`, and `Papers.arxiv_2202_12103.charGenFun_pi`:
  multiplicativity of $F_P(x)$ and $\chi_P(x)$ on `P × Q` and `Fin n → P`.

## Source correspondence

- `upho_moebius.tex`:
  - Product infrastructure supporting `P = ℕⁿ` (, l. 84) and `P^m`
    (, ll. 154–173).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_12103

open Finset PowerSeries

section UphoProducts

/-- Binary products of upper homogeneous preorders are upper homogeneous. -/
scoped instance instIsUphoProd {P Q : Type*} [Preorder P] [Preorder Q] [IsUpho P] [IsUpho Q] :
    IsUpho (P × Q) where
  nonempty_orderIso_Ici pq := by
    obtain ⟨eP⟩ := IsUpho.nonempty_orderIso_Ici (P := P) pq.1
    obtain ⟨eQ⟩ := IsUpho.nonempty_orderIso_Ici (P := Q) pq.2
    refine ⟨{
      toFun := fun x ↦ (eP ⟨x.1.1, x.2.1⟩, eQ ⟨x.1.2, x.2.2⟩)
      invFun := fun y ↦ ⟨((eP.symm y.1).1, (eQ.symm y.2).1),
        ⟨(eP.symm y.1).2, (eQ.symm y.2).2⟩⟩
      left_inv := fun x ↦ by
        ext
        · exact congrArg Subtype.val (eP.symm_apply_apply ⟨x.1.1, x.2.1⟩)
        · exact congrArg Subtype.val (eQ.symm_apply_apply ⟨x.1.2, x.2.2⟩)
      right_inv := fun y ↦ Prod.ext (eP.apply_symm_apply y.1) (eQ.apply_symm_apply y.2)
      map_rel_iff' := fun {x₁ x₂} ↦ by
        change eP ⟨x₁.1.1, x₁.2.1⟩ ≤ eP ⟨x₂.1.1, x₂.2.1⟩ ∧
          eQ ⟨x₁.1.2, x₁.2.2⟩ ≤ eQ ⟨x₂.1.2, x₂.2.2⟩ ↔ x₁.1.1 ≤ x₂.1.1 ∧ x₁.1.2 ≤ x₂.1.2
        rw [eP.le_iff_le, eQ.le_iff_le]
        rfl }⟩

/-- Arbitrary indexed products of upper homogeneous preorders are upper homogeneous. -/
scoped instance instIsUphoPi {ι : Type*} {P : ι → Type*} [∀ i, Preorder (P i)]
    [∀ i, IsUpho (P i)] : IsUpho (∀ i, P i) where
  nonempty_orderIso_Ici f := by
    have hex : ∀ i : ι, ∃ e : Set.Ici (f i) ≃o P i, True := fun i ↦
      let ⟨e⟩ := IsUpho.nonempty_orderIso_Ici (P := P i) (f i)
      ⟨e, trivial⟩
    choose e _ using hex
    refine ⟨{
      toFun := fun g i ↦ e i ⟨g.1 i, g.2 i⟩
      invFun := fun h ↦ ⟨fun i ↦ ((e i).symm (h i)).1, fun i ↦ ((e i).symm (h i)).2⟩
      left_inv := fun g ↦ Subtype.ext (funext fun i ↦
        congrArg Subtype.val ((e i).symm_apply_apply ⟨g.1 i, g.2 i⟩))
      right_inv := fun h ↦ funext fun i ↦ (e i).apply_symm_apply (h i)
      map_rel_iff' := fun {g₁ g₂} ↦ by
        change (∀ i, e i ⟨g₁.1 i, g₁.2 i⟩ ≤ e i ⟨g₂.1 i, g₂.2 i⟩) ↔ ∀ i, g₁.1 i ≤ g₂.1 i
        exact forall_congr' fun i ↦ (e i).le_iff_le }⟩

end UphoProducts

section ProdGrading

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- Coordinate-sum `ℕ`-grading on the Cartesian product `P × Q` of two `ℕ`-graded partial orders. -/
scoped instance instGradeOrderProd [GradeOrder ℕ P] [GradeOrder ℕ Q] : GradeOrder ℕ (P × Q) where
  grade p := grade ℕ p.1 + grade ℕ p.2
  grade_strictMono := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    dsimp only
    rcases Prod.lt_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only at h1 h2
      have := grade_strictMono (𝕆 := ℕ) h1
      have := grade_mono (𝕆 := ℕ) h2
      omega
    · dsimp only at h1 h2
      have := grade_mono (𝕆 := ℕ) h1
      have := grade_strictMono (𝕆 := ℕ) h2
      omega
  covBy_grade := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    dsimp only
    rw [Nat.covBy_iff_add_one_eq]
    rcases Prod.mk_covBy_mk_iff.mp h with ⟨hc, rfl⟩ | ⟨hc, rfl⟩
    · have hstep := Nat.covBy_iff_add_one_eq.mp (hc.grade ℕ)
      omega
    · have hstep := Nat.covBy_iff_add_one_eq.mp (hc.grade ℕ)
      omega

@[scoped simp, scoped grind =]
theorem grade_prod [GradeOrder ℕ P] [GradeOrder ℕ Q] (p : P × Q) :
    grade ℕ p = grade ℕ p.1 + grade ℕ p.2 := rfl

/-- Coordinate-sum `GradeMinOrder ℕ` on `P × Q`. -/
scoped instance instGradeMinOrderProd [GradeMinOrder ℕ P] [GradeMinOrder ℕ Q] :
    GradeMinOrder ℕ (P × Q) :=
  { instGradeOrderProd with
    isMin_grade := fun ⟨a, b⟩ h ↦ by
      rw [Prod.isMin_iff] at h
      have ha : grade ℕ a = 0 := by simpa [bot_eq_zero] using (h.1.grade ℕ).eq_bot
      have hb : grade ℕ b = 0 := by simpa [bot_eq_zero] using (h.2.grade ℕ).eq_bot
      change IsMin (grade ℕ a + grade ℕ b)
      rw [ha, hb, add_zero]
      exact isMin_bot }

/-- The Cartesian product of two finite-type `ℕ`-graded partial orders has finite type. -/
scoped instance instIsFiniteTypeGradedProd [GradeOrder ℕ P] [GradeOrder ℕ Q]
    [IsFiniteTypeGraded P] [IsFiniteTypeGraded Q] :
    IsFiniteTypeGraded (P × Q) := by
  refine ⟨fun n ↦ ?_⟩
  have hsub : rankLevel (P × Q) n ⊆
      ⋃ ij ∈ Finset.antidiagonal n, rankLevel P ij.1 ×ˢ rankLevel Q ij.2 := by
    intro ⟨a, b⟩ hab
    refine Set.mem_biUnion (x := (grade ℕ a, grade ℕ b)) ?_
      ⟨mem_rankLevel.mpr rfl, mem_rankLevel.mpr rfl⟩
    exact Finset.mem_antidiagonal.mpr (mem_rankLevel.mp hab)
  exact ((Finset.antidiagonal n).finite_toSet.biUnion fun ij _ ↦
    (IsFiniteTypeGraded.finite_rankLevel (P := P) ij.1).prod
      (IsFiniteTypeGraded.finite_rankLevel (P := Q) ij.2)).subset hsub

private theorem rankLevelFinset_prod_eq_biUnion [DecidableEq P] [DecidableEq Q]
    [GradeOrder ℕ P] [GradeOrder ℕ Q] [IsFiniteTypeGraded P] [IsFiniteTypeGraded Q] (n : ℕ) :
    rankLevelFinset (P × Q) n =
      (Finset.antidiagonal n).biUnion fun ij ↦
        rankLevelFinset P ij.1 ×ˢ rankLevelFinset Q ij.2 := by
  ext ⟨a, b⟩
  simp only [mem_rankLevelFinset, grade_prod, Finset.mem_biUnion, Finset.mem_antidiagonal,
    Finset.mem_product]
  constructor
  · intro h
    exact ⟨(grade ℕ a, grade ℕ b), h, rfl, rfl⟩
  · rintro ⟨⟨i, j⟩, hij, rfl, rfl⟩
    exact hij

/-- Multiplicativity of `rankGenFun` on binary products `P × Q`. -/
@[scoped simp]
theorem rankGenFun_prod {R : Type*} [Semiring R] [GradeOrder ℕ P] [GradeOrder ℕ Q]
    [IsFiniteTypeGraded P] [IsFiniteTypeGraded Q] :
    rankGenFun R (P × Q) = rankGenFun R P * rankGenFun R Q := by
  classical
  ext n
  rw [coeff_rankGenFun, PowerSeries.coeff_mul, rankLevelFinset_prod_eq_biUnion]
  have hdisj : Set.PairwiseDisjoint (Finset.antidiagonal n : Set (ℕ × ℕ))
      (fun ij ↦ rankLevelFinset P ij.1 ×ˢ rankLevelFinset Q ij.2) := by
    intro ij₁ _ ij₂ _ hne
    refine Finset.disjoint_left.mpr fun ⟨a, b⟩ h₁ h₂ ↦ hne ?_
    rw [Finset.mem_product, mem_rankLevelFinset, mem_rankLevelFinset] at h₁ h₂
    exact Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2)
  rw [Finset.card_biUnion hdisj, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Finset.card_product, Nat.cast_mul, coeff_rankGenFun, coeff_rankGenFun]

/-- Multiplicativity of `charGenFun` on binary products `P × Q`. -/
@[scoped simp]
theorem charGenFun_prod {R : Type*} [Ring R] [OrderBot P] [OrderBot Q] [LocallyFiniteOrder P]
    [LocallyFiniteOrder Q] [DecidableLE P] [DecidableLE Q] [GradeOrder ℕ P] [GradeOrder ℕ Q]
    [IsFiniteTypeGraded P] [IsFiniteTypeGraded Q] :
    charGenFun R (P × Q) = charGenFun R P * charGenFun R Q := by
  classical
  ext n
  rw [coeff_charGenFun, PowerSeries.coeff_mul, rankLevelFinset_prod_eq_biUnion]
  have hdisj : Set.PairwiseDisjoint (Finset.antidiagonal n : Set (ℕ × ℕ))
      (fun ij ↦ rankLevelFinset P ij.1 ×ˢ rankLevelFinset Q ij.2) := by
    intro ij₁ _ ij₂ _ hne
    refine Finset.disjoint_left.mpr fun ⟨a, b⟩ h₁ h₂ ↦ hne ?_
    rw [Finset.mem_product, mem_rankLevelFinset, mem_rankLevelFinset] at h₁ h₂
    exact Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2)
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [coeff_charGenFun, coeff_charGenFun, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← IncidenceAlgebra.mu_prod_mu R (α := P) (β := Q), IncidenceAlgebra.prod_apply]
  rfl

end ProdGrading

section PiGrading

/-- Coordinate-sum `ℕ`-grading on a finite indexed product `∀ i, P i` of `ℕ`-graded partial
orders. -/
scoped instance instGradeOrderPi {ι : Type*} {P : ι → Type*} [Fintype ι] [∀ i, PartialOrder (P i)]
    [∀ i, GradeOrder ℕ (P i)] : GradeOrder ℕ (∀ i, P i) where
  grade f := ∑ i : ι, grade ℕ (f i)
  grade_strictMono := fun f g hfg ↦ by
    dsimp only
    obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp hfg
    have hex : ∃ i : ι, f i < g i := by
      by_contra hall
      push Not at hall
      exact hne (funext fun i ↦ eq_of_le_of_not_lt (hle i) (hall i))
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.sum_lt_sum (fun i _ ↦ grade_mono (hle i))
      ⟨i₀, Finset.mem_univ i₀, grade_strictMono hi₀⟩
  covBy_grade := fun f g hfg ↦ by
    classical
    obtain ⟨i₀, hcov, heq⟩ := Pi.covBy_iff.mp hfg
    change (∑ i : ι, grade ℕ (f i)) ⋖ (∑ i : ι, grade ℕ (g i))
    rw [Nat.covBy_iff_add_one_eq]
    have hstep : grade ℕ (f i₀) + 1 = grade ℕ (g i₀) :=
      Nat.covBy_iff_add_one_eq.mp (hcov.grade ℕ)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest : ∑ x ∈ Finset.univ.erase i₀, grade ℕ (f x) =
        ∑ x ∈ Finset.univ.erase i₀, grade ℕ (g x) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [heq j (Finset.ne_of_mem_erase hj)]
    omega

@[scoped simp, scoped grind =]
theorem grade_pi {ι : Type*} {P : ι → Type*} [Fintype ι] [∀ i, PartialOrder (P i)]
    [∀ i, GradeOrder ℕ (P i)] (f : ∀ i, P i) :
    grade ℕ f = ∑ i : ι, grade ℕ (f i) := rfl

/-- Coordinate-sum `GradeMinOrder ℕ` on a finite indexed product `∀ i, P i`. -/
scoped instance instGradeMinOrderPi {ι : Type*} {P : ι → Type*} [Fintype ι]
    [∀ i, PartialOrder (P i)] [∀ i, GradeMinOrder ℕ (P i)] : GradeMinOrder ℕ (∀ i, P i) :=
  { instGradeOrderPi with
    isMin_grade := fun f hf ↦ by
      classical
      have hzero : ∀ i : ι, grade ℕ (f i) = 0 := by
        intro i
        have hmin : IsMin (f i) := by
          intro x hx
          let g : ∀ j, P j := Function.update f i x
          have hgf : g ≤ f := by
            intro j
            by_cases hj : j = i
            · subst hj; simpa [g] using hx
            · simp [g, hj]
          have hfg : f ≤ g := hf hgf
          simpa [g] using hfg i
        simpa [bot_eq_zero] using (hmin.grade ℕ).eq_bot
      change IsMin (∑ i : ι, grade ℕ (f i))
      simp only [hzero, Finset.sum_const_zero]
      exact isMin_bot }

/-- Any finite indexed product of finite-type `ℕ`-graded partial orders has finite type. -/
scoped instance instIsFiniteTypeGradedPi {ι : Type*} {P : ι → Type*} [Fintype ι]
    [∀ i, PartialOrder (P i)] [∀ i, GradeOrder ℕ (P i)] [∀ i, IsFiniteTypeGraded (P i)] :
    IsFiniteTypeGraded (∀ i, P i) := by
  refine ⟨fun k ↦ ?_⟩
  have hsub : rankLevel (∀ i, P i) k ⊆
      Set.pi Set.univ fun i : ι ↦ ⋃ j ∈ Finset.Iic k, rankLevel (P i) j := by
    intro f hf i _
    refine Set.mem_biUnion ?_ (mem_rankLevel.mpr rfl)
    have hsum : ∑ j : ι, grade ℕ (f j) = k := mem_rankLevel.mp hf
    have hle : grade ℕ (f i) ≤ ∑ j : ι, grade ℕ (f j) :=
      Finset.single_le_sum (f := fun j : ι ↦ grade ℕ (f j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact Finset.mem_Iic.mpr (hsum ▸ hle)
  refine (Set.Finite.pi fun i ↦ ?_).subset hsub
  exact (Finset.Iic k).finite_toSet.biUnion fun j _ ↦
    IsFiniteTypeGraded.finite_rankLevel (P := P i) j

variable {P : Type*} [PartialOrder P]

/-- Canonical order isomorphism `(Fin (n + 1) → P) ≃o P × (Fin n → P)` splitting coordinate `0`. -/
private def piFinSuccOrderIso (n : ℕ) : (Fin (n + 1) → P) ≃o P × (Fin n → P) where
  toFun f := (f 0, fun i ↦ f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    ext
    · simp
    · simp
  map_rel_iff' := by
    intro f g
    simp only [Pi.le_def]
    constructor
    · rintro ⟨h0, hs⟩ i
      exact Fin.cases h0 hs i
    · intro h
      exact ⟨h 0, fun i ↦ h i.succ⟩

/-- Multiplicativity of `rankGenFun` on finite powers `Fin n → P`. -/
@[scoped simp]
theorem rankGenFun_pi {R : Type*} [Semiring R] [GradeOrder ℕ P] [IsFiniteTypeGraded P] (n : ℕ) :
    rankGenFun R (Fin n → P) = (rankGenFun R P) ^ n := by
  induction n with
  | zero =>
    ext k
    rw [coeff_rankGenFun, pow_zero, PowerSeries.coeff_one]
    split_ifs with hk
    · subst hk
      have huniv : rankLevelFinset (Fin 0 → P) 0 = {Fin.elim0} := by
        ext f
        simp only [mem_rankLevelFinset, grade_pi, Finset.univ_eq_empty, Finset.sum_empty,
          Finset.mem_singleton, true_iff]
        ext i
        exact i.elim0
      rw [huniv, Finset.card_singleton, Nat.cast_one]
    · have hempty : rankLevelFinset (Fin 0 → P) k = ∅ := by
        ext f
        simp only [mem_rankLevelFinset, grade_pi, Finset.univ_eq_empty, Finset.sum_empty,
          Finset.notMem_empty, iff_false]
        exact Ne.symm hk
      rw [hempty, Finset.card_empty, Nat.cast_zero]
  | succ n ih =>
    have hsplit : rankGenFun R (Fin (n + 1) → P) = rankGenFun R (P × (Fin n → P)) := by
      ext k
      rw [coeff_rankGenFun, coeff_rankGenFun]
      congr 1
      let e := piFinSuccOrderIso (P := P) n
      refine Finset.card_bij (fun f _ ↦ e f) ?_ ?_ ?_
      · intro f hf
        rw [mem_rankLevelFinset] at hf ⊢
        simpa [e, piFinSuccOrderIso, Fin.sum_univ_succ] using hf
      · intro f₁ _ f₂ _ hEq
        exact e.injective hEq
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        rw [mem_rankLevelFinset] at hp ⊢
        simpa [e, piFinSuccOrderIso, Fin.sum_univ_succ] using hp
    rw [hsplit, rankGenFun_prod, ih, pow_succ']

/-- Multiplicativity of `charGenFun` on finite powers `Fin n → P`. -/
@[scoped simp]
theorem charGenFun_pi {R : Type*} [Ring R] [OrderBot P] [LocallyFiniteOrder P] [DecidableEq P]
    [GradeOrder ℕ P] [IsFiniteTypeGraded P] (n : ℕ) :
    charGenFun R (Fin n → P) = (charGenFun R P) ^ n := by
  classical
  induction n with
  | zero =>
    ext k
    rw [coeff_charGenFun, pow_zero, PowerSeries.coeff_one]
    split_ifs with hk
    · subst hk
      have huniv : rankLevelFinset (Fin 0 → P) 0 = {(⊥ : Fin 0 → P)} := by
        ext f
        simp only [mem_rankLevelFinset, grade_pi, Finset.univ_eq_empty, Finset.sum_empty,
          Finset.mem_singleton, true_iff]
        ext i
        exact i.elim0
      rw [huniv, Finset.sum_singleton, IncidenceAlgebra.mu_self]
    · have hempty : rankLevelFinset (Fin 0 → P) k = ∅ := by
        ext f
        simp only [mem_rankLevelFinset, grade_pi, Finset.univ_eq_empty, Finset.sum_empty,
          Finset.notMem_empty, iff_false]
        exact Ne.symm hk
      rw [hempty, Finset.sum_empty]
  | succ n ih =>
    have hsplit : charGenFun R (Fin (n + 1) → P) = charGenFun R (P × (Fin n → P)) := by
      ext k
      rw [coeff_charGenFun, coeff_charGenFun]
      let e := piFinSuccOrderIso (P := P) n
      refine Finset.sum_bij (fun f _ ↦ e f) ?_ ?_ ?_ ?_
      · intro f hf
        rw [mem_rankLevelFinset] at hf ⊢
        simpa [e, piFinSuccOrderIso, Fin.sum_univ_succ] using hf
      · intro f₁ _ f₂ _ hEq
        exact e.injective hEq
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        rw [mem_rankLevelFinset] at hp ⊢
        simpa [e, piFinSuccOrderIso, Fin.sum_univ_succ] using hp
      · intro f _
        rw [← e.map_bot, e.mu_map]
    rw [hsplit, charGenFun_prod, ih, pow_succ']

end PiGrading

end Papers.arxiv_2202_12103
