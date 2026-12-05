module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Couceiro, Erkko Lehtonen, "Galois
   theory for analogical classifiers", arXiv:2205.04593 (v1), https://arxiv.org/abs/2205.04593.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04593.AnalogyModels
public import Papers.arxiv_2205_04593.GaloisTheory
import Mathlib.Tactic.FinCases

/-!
# Galois Theory for Analogical Classifiers: Clonoid Constraints and Analogical Galois Theorems

This module formalizes the dual Galois characterization for $(C_1, C_2)$-constraints (Section 2,
Theorem 4), $\mathcal{R}$-localities, $\mathcal{Q}$-local closure, and the primal and dual Galois
characterizations of analogical classifiers and analogical constraints (Section 4, Theorems 9 and
10), together with counterexamples for literal prose definitions on lines 222 and 283, from Miguel
Couceiro and Erkko Lehtonen, *Galois theory for analogical classifiers* (`arXiv:2205.04593v1`). All
proofs are carried out under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_04593.IsCloneRelaxation`,
  `Papers.arxiv_2205_04593.IsClosedUnderCloneRelaxations`,
  `Papers.arxiv_2205_04593.IsCloneLocallyClosed`,
  `Papers.arxiv_2205_04593.IsCloneConstraintDefinable`,
  `Papers.arxiv_2205_04593.isCloneConstraintDefinable_iff`: Galois characterization of
  function-definable sets of $(C_1, C_2)$-constraints (Theorem 4).
- `Papers.arxiv_2205_04593.derivedAnalogySet`,
  `Papers.arxiv_2205_04593.analogicalConstraints`,
  `Papers.arxiv_2205_04593.analogicalCloneConstraints`,
  `Papers.arxiv_2205_04593.anticAnalogicalConstraints`,
  `Papers.arxiv_2205_04593.anticAnalogicalCloneConstraints`,
  `Papers.arxiv_2205_04593.IsLocalityOfRel`,
  `Papers.arxiv_2205_04593.firstProjConstraintSet`, `Papers.arxiv_2205_04593.IsLocality`,
  `Papers.arxiv_2205_04593.IsQLocallyClosed`,
  `Papers.arxiv_2205_04593.IsCloneAnalogicallyLocallyClosed`,
  `Papers.arxiv_2205_04593.IsAnalogicallyLocallyClosed`: analogical constraints and
  $\mathcal{Q}$-local closure.
- `Papers.arxiv_2205_04593.isDefinableByAnalogicalCloneConstraints_iff`,
  `Papers.arxiv_2205_04593.isDefinableByAnalogicalConstraints_iff`,
  `Papers.arxiv_2205_04593.isDefinableByAnticAnalogicalCloneConstraints_iff`,
  `Papers.arxiv_2205_04593.isDefinableByAnticAnalogicalConstraints_iff`,
  `Papers.arxiv_2205_04593.isAnalogicalCloneConstraintDefinable_iff`,
  `Papers.arxiv_2205_04593.isAnalogicalConstraintDefinable_iff`,
  `Papers.arxiv_2205_04593.isAnticAnalogicalCloneConstraintDefinable_iff`,
  `Papers.arxiv_2205_04593.isAnticAnalogicalConstraintDefinable_iff`: primal and dual Galois
  characterizations of analogical classifiers and analogical constraints (Theorems 9 and 10), both
  for arbitrary analogy families and specialized to $\mathcal{A}_A, \mathcal{A}_B$.
- `Papers.arxiv_2205_04593.not_isPaperLiteralLocallyClosed_pol_boolR5`,
  `Papers.arxiv_2205_04593.not_isDefinableByNaryFunctions_one_inv_xorMultiFunc`,
  `Papers.arxiv_2205_04593.not_isNLocallyClosedConstraintSet_one_inv_andMultiFunc`:
  counterexamples for the literal prose local-closure formulations on lines 222 and 283.

## Source correspondence

- Section 2, Theorem 4 (lines 312–326):
  `IsCloneRelaxation`, `IsClosedUnderCloneRelaxations`, `IsCloneLocallyClosed`,
  `isCloneLocallyClosed_iff_of_subset`, `IsCloneConstraintDefinable`,
  `isCloneConstraintDefinable_iff`.
- Section 4, Theorem 9 (lines 504–560):
  `derivedAnalogySet`, `analogicalConstraints`, `analogicalCloneConstraints`,
  `anticAnalogicalConstraints`, `anticAnalogicalCloneConstraints`,
  `analogicalCloneConstraints_projections`, `IsLocalityOfRel`, `firstProjConstraintSet`,
  `IsLocality`, `IsQLocallyClosed`, `IsCloneAnalogicallyLocallyClosed`,
  `IsAnalogicallyLocallyClosed`, `IsDefinableByAnalogicalCloneConstraints`,
  `IsDefinableByAnalogicalConstraints`, `isDefinableByAnalogicalCloneConstraints_iff`,
  `isDefinableByAnalogicalConstraints_iff`, `isDefinableByAnticAnalogicalCloneConstraints_iff`,
  `isDefinableByAnticAnalogicalConstraints_iff`.
- Section 4, Theorem 10 (lines 563–578):
  `IsAnalogicalCloneConstraintDefinable`, `IsAnalogicalConstraintDefinable`,
  `isAnalogicalCloneConstraintDefinable_iff`, `isAnalogicalConstraintDefinable_iff`,
  `isAnticAnalogicalCloneConstraintDefinable_iff`, `isAnticAnalogicalConstraintDefinable_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2205_04593

universe u v

/-! ### Section 2: $(C_1, C_2)$-constraint closures and Theorem 4 -/

/-- A relaxation $c'$ of a relational constraint $c$ is a $(C_1, C_2)$-relaxation if $c'$ is itself
a $(C_1, C_2)$-constraint. -/
def IsCloneRelaxation {A B : Type*} (C₁ : Set (MultiOp A)) (C₂ : Set (MultiOp B))
    (c' c : RelConstraint A B) : Prop :=
  IsRelaxation c' c ∧ c' ∈ cloneConstraints C₁ C₂

/-- A set of relational constraints $\mathcal{Q} \subseteq \mathcal{R}_{AB}$ is closed under
$(C_1, C_2)$-relaxations if every $(C_1, C_2)$-relaxation of a member of $\mathcal{Q}$ belongs to
$\mathcal{Q}$. -/
def IsClosedUnderCloneRelaxations {A B : Type*} (C₁ : Set (MultiOp A)) (C₂ : Set (MultiOp B))
    (Q : Set (RelConstraint A B)) : Prop :=
  ∀ ⦃c c' : RelConstraint A B⦄, c ∈ Q → IsCloneRelaxation C₁ C₂ c' c → c' ∈ Q

/-- A set $\mathcal{Q}_0$ of $(C_1, C_2)$-constraints is $(C_1, C_2)$-locally closed if its
relaxation closure in $\mathcal{R}_{AB}$ is locally closed. -/
def IsCloneLocallyClosed {A B : Type*} (C₁ : Set (MultiOp A)) (C₂ : Set (MultiOp B))
    (Q₀ : Set (RelConstraint A B)) : Prop :=
  IsLocallyClosedConstraintSet (relaxationClosure (Q₀ ∩ cloneConstraints C₁ C₂))

/-- When $\mathcal{Q}_0 \subseteq \mathcal{R}_{AB}^{(C_1, C_2)}$, $(C_1, C_2)$-local closure
coincides with local closure of `relaxationClosure Q₀`. -/
theorem isCloneLocallyClosed_iff_of_subset {A B : Type*} {C₁ : Set (MultiOp A)}
    {C₂ : Set (MultiOp B)} {Q₀ : Set (RelConstraint A B)}
    (hQ₀ : Q₀ ⊆ cloneConstraints C₁ C₂) :
    IsCloneLocallyClosed C₁ C₂ Q₀ ↔ IsLocallyClosedConstraintSet (relaxationClosure Q₀) := by
  simp only [IsCloneLocallyClosed, Set.inter_eq_self_of_subset_left hQ₀]

/-- A set $\mathcal{Q}$ of $(C_1, C_2)$-constraints is definable by a set of functions if
$\mathcal{Q} = \mathrm{Inv}\ \mathcal{C} \cap \mathcal{R}_{AB}^{(C_1, C_2)}$ for some
$\mathcal{C} \subseteq \mathcal{F}_{AB}$. -/
def IsCloneConstraintDefinable {A B : Type*} (C₁ : Set (MultiOp A)) (C₂ : Set (MultiOp B))
    (Q : Set (RelConstraint A B)) : Prop :=
  ∃ C : Set (MultiFunc A B), Q = inv C ∩ cloneConstraints C₁ C₂

/-- The $m$-ary relation on $D$ obtained by applying functions in $M \subseteq \mathcal{F}_{AD}$
componentwise to column tuples from $R \subseteq A^m$. -/
private def imageRel {A D : Type*} {m : ℕ+} (M : Set (MultiFunc A D)) (R : Rel A m) : Rel D m :=
  {b | ∃ (n : ℕ+) (g : (Fin n → A) → D) (cols : Fin n → Fin m → A),
    ⟨n, g⟩ ∈ M ∧ (∀ i : Fin n, cols i ∈ R) ∧ evalMatrix g cols = b}

/-- In a minion $M \subseteq \mathcal{F}_{AD}$, any finite family of tuples in `imageRel M R` (for
nonempty $R$) can be realized simultaneously over a common arity $N \in \mathbb{N}_+$ and a common
matrix of columns in $R$. -/
private theorem exists_common_arity_of_isMinion {A D : Type*} {m : ℕ+}
    {M : Set (MultiFunc A D)} (hM : IsMinion M) {R : Rel A m} (hR : R.Nonempty) :
    ∀ {k : ℕ} (bcols : Fin k → Fin m → D), (∀ l : Fin k, bcols l ∈ imageRel M R) →
      ∃ (N : ℕ+) (cols : Fin N → Fin m → A) (g : Fin k → (Fin N → A) → D),
        (∀ j : Fin N, cols j ∈ R) ∧
        (∀ l : Fin k, ⟨N, g l⟩ ∈ M) ∧
        (∀ l : Fin k, evalMatrix (g l) cols = bcols l)
  | 0, _, _ => by
      rcases hR with ⟨r₀, hr₀⟩
      refine ⟨1, fun _ ↦ r₀, Fin.elim0, fun _ ↦ hr₀, fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l⟩
  | k + 1, bcols, hb => by
      rcases exists_common_arity_of_isMinion hM hR (fun l : Fin k ↦ bcols l.castSucc)
        (fun l ↦ hb l.castSucc) with ⟨N₁, cols₁, g₁, hcols₁, hg₁, heval₁⟩
      rcases hb (Fin.last k) with ⟨N₂, g₂, cols₂, hg₂, hcols₂, heval₂⟩
      let N : ℕ+ := N₁ + N₂
      let leftIdx : Fin N₁ → Fin N :=
        fun i ↦ ⟨i.1, Nat.lt_add_right (N₂ : ℕ) i.2⟩
      let rightIdx : Fin N₂ → Fin N :=
        fun i ↦ ⟨(N₁ : ℕ) + i.1, Nat.add_lt_add_left i.2 (N₁ : ℕ)⟩
      let cols : Fin N → Fin m → A := fun j ↦
        if h : j.1 < (N₁ : ℕ) then cols₁ ⟨j.1, h⟩
        else cols₂ ⟨j.1 - (N₁ : ℕ), Nat.sub_lt_left_of_lt_add (not_lt.mp h) j.2⟩
      have hcols_left : ∀ i : Fin N₁, cols (leftIdx i) = cols₁ i := by
        intro i
        dsimp only [cols, leftIdx]
        split_ifs with h
        · rfl
        · exact False.elim (h i.2)
      have hcols_right : ∀ i : Fin N₂, cols (rightIdx i) = cols₂ i := by
        intro i
        dsimp only [cols, rightIdx]
        split_ifs with h
        · exact False.elim (not_lt.mpr (Nat.le_add_right _ _) h)
        · congr 1
          ext
          exact Nat.add_sub_cancel_left (N₁ : ℕ) i.1
      let g₁' : Fin k → (Fin N → A) → D :=
        fun l a ↦ g₁ l (fun i ↦ a (leftIdx i))
      let g₂' : (Fin N → A) → D :=
        fun a ↦ g₂ (fun i ↦ a (rightIdx i))
      refine ⟨N, cols, Fin.snoc g₁' g₂', ?_, ?_, ?_⟩
      · intro j
        dsimp only [cols]
        split_ifs with h
        · exact hcols₁ ⟨j.1, h⟩
        · exact hcols₂ ⟨j.1 - (N₁ : ℕ), _⟩
      · intro l
        refine Fin.lastCases ?_ ?_ l
        · rw [Fin.snoc_last]
          exact isMinion_iff_forall_isMinor.mp hM hg₂ ⟨rightIdx, fun _ ↦ rfl⟩
        · intro l₀
          rw [Fin.snoc_castSucc]
          exact isMinion_iff_forall_isMinor.mp hM (hg₁ l₀) ⟨leftIdx, fun _ ↦ rfl⟩
      · intro l
        refine Fin.lastCases ?_ ?_ l
        · rw [Fin.snoc_last, ← heval₂]
          funext j
          change g₂ (fun i ↦ cols (rightIdx i) j) = g₂ (fun i ↦ cols₂ i j)
          congr 1
          funext i
          exact congrFun (hcols_right i) j
        · intro l₀
          rw [Fin.snoc_castSucc, ← heval₁ l₀]
          funext j
          change g₁ l₀ (fun i ↦ cols (leftIdx i) j) = g₁ l₀ (fun i ↦ cols₁ i j)
          congr 1
          funext i
          exact congrFun (hcols_left i) j

/-- For clones $C_1, C_2$ and a $(C_1, C_2)$-clonoid $K$, the relaxation closure of
$\mathrm{Inv}\ K \cap \mathcal{R}_{AB}^{(C_1, C_2)}$ coincides with $\mathrm{Inv}\ K$. -/
private theorem relaxationClosure_inv_inter_cloneConstraints_eq_inv {A B : Type*}
    {C₁ : Set (MultiOp A)} {C₂ : Set (MultiOp B)} (hC₁ : IsClone C₁) (hC₂ : IsClone C₂)
    {K : Set (MultiFunc A B)} (hK : IsClonoid K C₁ C₂) :
    relaxationClosure (inv K ∩ cloneConstraints C₁ C₂) = inv K := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro c' ⟨c, ⟨hc, _⟩, hrel⟩
    exact isClosedUnderRelaxations_inv K hc hrel
  · rintro ⟨m, R, S⟩ hc
    by_cases hR : R.Nonempty
    · have hMinC₁ : IsMinion C₁ := (compSet_mono_right C₁ hC₁.2).trans hC₁.1
      have hMinK : IsMinion K := hK.isMinion hC₁
      have hK_eq : compSet C₂ K = K :=
        Set.Subset.antisymm hK.2 (fun f hf ↦
          ⟨1, (projOp B 1 0).toFun, fun _ ↦ f.toFun,
            hC₂.2 (projOp_mem_projections B 1 0), fun _ ↦ hf, rfl⟩)
      let R₀ : Rel A m := imageRel C₁ R
      let S₀ : Rel B m := imageRel (compSet C₂ K) R
      have hR_sub : R ⊆ R₀ := fun a ha ↦
        ⟨1, (projOp A 1 0).toFun, fun _ ↦ a,
          hC₁.2 (projOp_mem_projections A 1 0), fun _ ↦ ha, rfl⟩
      have hS_sub : S₀ ⊆ S := by
        rintro _ ⟨n, g, cols, hgK, hcolsR, rfl⟩
        rw [hK_eq] at hgK
        exact hc ⟨n, g⟩ hgK cols hcolsR
      have h_invK : (⟨m, R₀, S₀⟩ : RelConstraint A B) ∈ inv K := by
        intro f hf acols hacols
        rcases exists_common_arity_of_isMinion hMinC₁ hR acols hacols with
          ⟨N, cols, u, hcolsR, huC₁, hu_eq⟩
        have hcomp : (⟨N, compFunc f.toFun u⟩ : MultiFunc A B) ∈ compSet C₂ K := by
          rw [hK_eq]
          exact hK.1 ⟨f.arity, f.toFun, u, hf, huC₁, rfl⟩
        refine ⟨N, compFunc f.toFun u, cols, hcomp, hcolsR, ?_⟩
        rw [evalMatrix_compFunc]
        congr 1
        funext l
        exact hu_eq l
      have h_invC₁ : (⟨m, R₀⟩ : MultiRel A) ∈ invRel C₁ := by
        intro v hv acols hacols
        rcases exists_common_arity_of_isMinion hMinC₁ hR acols hacols with
          ⟨N, cols, u, hcolsR, huC₁, hu_eq⟩
        refine ⟨N, compFunc v.toFun u, cols,
          hC₁.1 ⟨v.arity, v.toFun, u, hv, huC₁, rfl⟩, hcolsR, ?_⟩
        rw [evalMatrix_compFunc]
        congr 1
        funext l
        exact hu_eq l
      have h_invC₂ : (⟨m, S₀⟩ : MultiRel B) ∈ invRel C₂ := by
        intro w hw bcols hbcols
        have hbcols' : ∀ l, bcols l ∈ imageRel K R := by
          simpa [S₀, hK_eq] using hbcols
        rcases exists_common_arity_of_isMinion hMinK hR bcols hbcols' with
          ⟨N, cols, g, hcolsR, hgK, hg_eq⟩
        refine ⟨N, compFunc w.toFun g, cols, ⟨w.arity, w.toFun, g, hw, hgK, rfl⟩, hcolsR, ?_⟩
        rw [evalMatrix_compFunc]
        congr 1
        funext l
        exact hg_eq l
      exact ⟨⟨m, R₀, S₀⟩, ⟨h_invK, h_invC₁, h_invC₂⟩,
        isRelaxation_mk_iff.mpr ⟨hR_sub, hS_sub⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hR
      subst hR
      have hempty : (⟨m, ∅, ∅⟩ : RelConstraint A B) ∈ inv K ∩ cloneConstraints C₁ C₂ :=
        ⟨fun f _ _ hcols ↦ False.elim (Set.notMem_empty _ (hcols ⟨0, f.arity.pos⟩)),
         fun u _ _ hcols ↦ False.elim (Set.notMem_empty _ (hcols ⟨0, u.arity.pos⟩)),
         fun v _ _ hcols ↦ False.elim (Set.notMem_empty _ (hcols ⟨0, v.arity.pos⟩))⟩
      exact ⟨⟨m, ∅, ∅⟩, hempty, isRelaxation_mk_iff.mpr ⟨Set.Subset.rfl, Set.empty_subset _⟩⟩

/-- Given clones $C_1$ on $A$ and $C_2$ on $B$, a set
$\mathcal{Q} \subseteq \mathcal{R}_{AB}^{(C_1, C_2)}$ of $(C_1, C_2)$-constraints is definable by
some set of functions $\mathcal{C} \subseteq \mathcal{F}_{AB}$ if and only if $\mathcal{Q}$ is
$(C_1, C_2)$-locally closed, contains the empty and binary equality constraints, and is closed
under $(C_1, C_2)$-relaxations and conjunctive minors. -/
theorem isCloneConstraintDefinable_iff {A : Type u} {B : Type v}
    {C₁ : Set (MultiOp A)} {C₂ : Set (MultiOp B)} (hC₁ : IsClone C₁) (hC₂ : IsClone C₂)
    {Q : Set (RelConstraint A B)} (hQ : Q ⊆ cloneConstraints C₁ C₂) :
    IsCloneConstraintDefinable C₁ C₂ Q ↔
      IsCloneLocallyClosed C₁ C₂ Q ∧
      emptyConstraint A B ∈ Q ∧
      eqConstraint A B ∈ Q ∧
      IsClosedUnderCloneRelaxations C₁ C₂ Q ∧
      IsClosedUnderConjunctiveMinors Q := by
  have hQ_inter : Q ∩ cloneConstraints C₁ C₂ = Q := Set.inter_eq_self_of_subset_left hQ
  constructor
  · rintro ⟨C, hQC⟩
    let K : Set (MultiFunc A B) := pol Q
    have hK_clonoid : IsClonoid K C₁ C₂ := isClonoid_pol_of_subset_cloneConstraints hQ
    have hQ_eq : Q = inv K ∩ cloneConstraints C₁ C₂ := by
      refine Set.Subset.antisymm (Set.subset_inter (subset_inv_pol Q) hQ) ?_
      have hCK : C ⊆ K := subset_pol_iff_subset_inv.mpr (hQC.trans_subset Set.inter_subset_left)
      rw [hQC]
      exact Set.inter_subset_inter_left _ (inv_antitone hCK)
    have hrel_eq : relaxationClosure Q = inv K := by
      rw [hQ_eq]
      exact relaxationClosure_inv_inter_cloneConstraints_eq_inv hC₁ hC₂ hK_clonoid
    have hLC : IsCloneLocallyClosed C₁ C₂ Q := by
      dsimp only [IsCloneLocallyClosed]
      rw [hQ_inter, hrel_eq]
      exact ((isDefinableByFunctions_iff (Q := inv K)).mp ⟨K, rfl⟩).1
    refine ⟨hLC, ?_, ?_, ?_, ?_⟩
    · rw [hQC]
      exact ⟨emptyConstraint_mem_inv C, emptyConstraint_mem_cloneConstraints C₁ C₂⟩
    · rw [hQC]
      exact ⟨eqConstraint_mem_inv C, eqConstraint_mem_cloneConstraints C₁ C₂⟩
    · rw [hQC]
      exact fun _ _ hc hcrel ↦ ⟨isClosedUnderRelaxations_inv C hc.1 hcrel.1, hcrel.2⟩
    · rw [hQC]
      rintro c ⟨X, ι, hι, d, σ, τ, hd, hR, hS⟩
      exact ⟨isClosedUnderConjunctiveMinors_inv C
          ⟨X, ι, hι, d, σ, τ, fun i ↦ (hd i).1, hR, hS⟩,
        isClosedUnderConjunctiveMinors_cloneConstraints C₁ C₂
          ⟨X, ι, hι, d, σ, τ, fun i ↦ (hd i).2, hR, hS⟩⟩
  · rintro ⟨hLC, hEmpty, hEq, hCRel, hCM⟩
    dsimp only [IsCloneLocallyClosed] at hLC
    rw [hQ_inter] at hLC
    have hDef : IsDefinableByFunctions (relaxationClosure Q) := by
      rw [isDefinableByFunctions_iff]
      exact ⟨hLC, subset_relaxationClosure Q hEmpty, subset_relaxationClosure Q hEq,
        isClosedUnderRelaxations_relaxationClosure Q,
        isClosedUnderConjunctiveMinors_relaxationClosure hCM⟩
    rcases hDef with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rw [← hC]
    refine Set.Subset.antisymm (Set.subset_inter (subset_relaxationClosure Q) hQ) ?_
    rintro c' ⟨⟨c, hcQ, hrel⟩, hc'_clone⟩
    exact hCRel hcQ ⟨hrel, hc'_clone⟩

/-! ### Section 4: Localities, $\mathcal{Q}$-local closure, and Theorems 9 and 10 -/

/-- The set $\mathcal{A}'_B = \{S' \mid S \in \mathcal{A}_B\}$ of derived quaternary relations of a
family $\mathcal{A}_B$ of analogies on $B$. -/
def derivedAnalogySet {B : Type*} (AB : Set (QuatRel B)) : Set (QuatRel B) :=
  derivedRel '' AB

/-- The set $\mathcal{A}_{AB} = \{(R, S') \mid R \in \mathcal{A}_A,\ S \in \mathcal{A}_B\}$ of
analogical constraints from $A$ to $B$ relative to analogy families $\mathcal{A}_A$ and
$\mathcal{A}_B$. -/
def analogicalConstraints {A B : Type*} (AA : Set (QuatRel A)) (AB : Set (QuatRel B)) :
    Set (RelConstraint A B) :=
  {c | ∃ R ∈ AA, ∃ S ∈ AB, c = constraintOfQuat R (derivedRel S)}

/-- The set $\mathcal{A}_{AB}^{(C_1, C_2)} = \mathcal{A}_{AB} \cap \mathcal{R}_{AB}^{(C_1, C_2)}$
of analogical $(C_1, C_2)$-constraints from $A$ to $B$. -/
def analogicalCloneConstraints {A B : Type*} (AA : Set (QuatRel A)) (AB : Set (QuatRel B))
    (C₁ : Set (MultiOp A)) (C₂ : Set (MultiOp B)) : Set (RelConstraint A B) :=
  analogicalConstraints AA AB ∩ cloneConstraints C₁ C₂

/-- When $C_1 = \mathcal{J}_A$ and $C_2 = \mathcal{J}_B$ are the clones of projections, the set of
analogical $(C_1, C_2)$-constraints coincides with all analogical constraints
$\mathcal{A}_{AB}$. -/
@[simp]
theorem analogicalCloneConstraints_projections {A B : Type*} (AA : Set (QuatRel A))
    (AB : Set (QuatRel B)) :
    analogicalCloneConstraints AA AB (projections A) (projections B) =
      analogicalConstraints AA AB := by
  simp [analogicalCloneConstraints, cloneConstraints_projections_eq_univ]

/-- An $m \times n$ matrix $D$ (represented by its $n$ columns in $A^m$) satisfies $D \preceq R$
if all of its columns belong to $R \subseteq A^m$. -/
def IsLocalityOfRel {A : Type*} {m n : ℕ+} (cols : Fin n → Fin m → A) (R : Rel A m) : Prop :=
  ∀ i : Fin n, cols i ∈ R

/-- The first projection $\mathcal{Q}_1 = \{R \in \mathcal{R}_A \mid \exists S \in \mathcal{R}_B,\
(R, S) \in \mathcal{Q}\}$ of a set of relational constraints
$\mathcal{Q} \subseteq \mathcal{R}_{AB}$. -/
def firstProjConstraintSet {A B : Type*} (Q : Set (RelConstraint A B)) : Set (MultiRel A) :=
  {r | ∃ S : Rel B r.arity, ⟨r.arity, r.rel, S⟩ ∈ Q}

/-- An $m \times n$ matrix $D$ is an $\mathcal{R}$-locality if all of its columns belong to some
$m$-ary relation $R \in \mathcal{R}$. -/
def IsLocality {A : Type*} {m n : ℕ+} (Rset : Set (MultiRel A))
    (cols : Fin n → Fin m → A) : Prop :=
  ∃ R : Rel A m, ⟨m, R⟩ ∈ Rset ∧ IsLocalityOfRel cols R

/-- A set of functions $\mathcal{C} \subseteq \mathcal{F}_{AB}$ is $\mathcal{Q}$-locally closed if
every function $f \in \mathcal{F}_{AB}$ belongs to $\mathcal{C}$ whenever for every
$\mathcal{Q}_1$-locality $D$, either $f D = g D$ for some $g \in \mathcal{C}$ of the same arity, or
for every $R \in \mathcal{Q}_1$ with $D \preceq R$ and every $T$ with $(R, T) \in \mathcal{Q} \cap
\mathrm{Inv}\ \mathcal{C}$ we have $f \triangleright (R, T)$. -/
def IsQLocallyClosed {A B : Type*} (Q : Set (RelConstraint A B))
    (C : Set (MultiFunc A B)) : Prop :=
  ∀ f : MultiFunc A B,
    (∀ (m : ℕ+) (D : Fin f.arity → Fin m → A),
      IsLocality (firstProjConstraintSet Q) D →
        (∃ g : (Fin f.arity → A) → B, ⟨f.arity, g⟩ ∈ C ∧
          evalMatrix f.toFun D = evalMatrix g D) ∨
        (∀ (R : Rel A m), ⟨m, R⟩ ∈ firstProjConstraintSet Q → IsLocalityOfRel D R →
          ∀ (T : Rel B m), ⟨m, R, T⟩ ∈ Q → ⟨m, R, T⟩ ∈ inv C →
            Preserves f ⟨m, R, T⟩)) →
    f ∈ C

/-- A set of functions $\mathcal{C} \subseteq \mathcal{F}_{AB}$ is $(C_1, C_2)$-analogically
locally closed (relative to $\mathcal{A}_A$ and $\mathcal{A}_B$) if it is
$\mathcal{A}_{AB}^{(C_1, C_2)}$-locally closed. -/
def IsCloneAnalogicallyLocallyClosed {A B : Type*} (AA : Set (QuatRel A)) (AB : Set (QuatRel B))
    (C₁ : Set (MultiOp A)) (C₂ : Set (MultiOp B)) (C : Set (MultiFunc A B)) : Prop :=
  IsQLocallyClosed (analogicalCloneConstraints AA AB C₁ C₂) C

/-- A set of functions $\mathcal{C} \subseteq \mathcal{F}_{AB}$ is analogically locally closed
(relative to $\mathcal{A}_A$ and $\mathcal{A}_B$) if it is $\mathcal{A}_{AB}$-locally closed. -/
def IsAnalogicallyLocallyClosed {A B : Type*} (AA : Set (QuatRel A)) (AB : Set (QuatRel B))
    (C : Set (MultiFunc A B)) : Prop :=
  IsQLocallyClosed (analogicalConstraints AA AB) C

/-- Equivalence between $\mathcal{Q}_0$-local closure of $\mathcal{C}$ and definability of
$\mathcal{C}$ by a subset of $\mathcal{Q}_0$. -/
theorem isQLocallyClosed_iff_exists_subset_pol_eq {A B : Type*}
    (Q₀ : Set (RelConstraint A B)) {C : Set (MultiFunc A B)} :
    IsQLocallyClosed Q₀ C ↔ ∃ Q ⊆ Q₀, C = pol Q := by
  constructor
  · intro hLC
    refine ⟨inv C ∩ Q₀, Set.inter_subset_right,
      Set.Subset.antisymm (fun f hf c hc ↦ hc.1 f hf) ?_⟩
    intro f hf
    apply hLC f
    intro m D _
    exact Or.inr (fun R _ _ T hTQ₀ hTinv ↦ hf ⟨m, R, T⟩ ⟨hTinv, hTQ₀⟩)
  · rintro ⟨Q, hQ, rfl⟩ f hf ⟨m, R, T⟩ hcQ D hDR
    rcases hf m D ⟨R, ⟨T, hQ hcQ⟩, hDR⟩ with ⟨g, hg, hfg⟩ | hpres
    · rw [hfg]
      exact hg ⟨m, R, T⟩ hcQ D hDR
    · exact hpres R ⟨T, hQ hcQ⟩ hDR T (hQ hcQ) (subset_inv_pol Q hcQ) D hDR

/-- A set of functions $\mathcal{C} \subseteq \mathcal{F}_{AB}$ is definable by analogical
$(C_1, C_2)$-constraints if $\mathcal{C} = \mathrm{Pol}\ \mathcal{Q}$ for some
$\mathcal{Q} \subseteq \mathcal{A}_{AB}^{(C_1, C_2)}$. -/
def IsDefinableByAnalogicalCloneConstraints {A B : Type*} (AA : Set (QuatRel A))
    (AB : Set (QuatRel B)) (C₁ : Set (MultiOp A)) (C₂ : Set (MultiOp B))
    (C : Set (MultiFunc A B)) : Prop :=
  ∃ Q ⊆ analogicalCloneConstraints AA AB C₁ C₂, C = pol Q

/-- A set of functions $\mathcal{C} \subseteq \mathcal{F}_{AB}$ is definable by analogical
constraints if $\mathcal{C} = \mathrm{Pol}\ \mathcal{Q}$ for some
$\mathcal{Q} \subseteq \mathcal{A}_{AB}$. -/
def IsDefinableByAnalogicalConstraints {A B : Type*} (AA : Set (QuatRel A))
    (AB : Set (QuatRel B)) (C : Set (MultiFunc A B)) : Prop :=
  ∃ Q ⊆ analogicalConstraints AA AB, C = pol Q

/-- A set $\mathcal{C} \subseteq \mathcal{F}_{AB}$ is definable by analogical
$(C_1, C_2)$-constraints if and only if $\mathcal{C}$ is a $(C_1, C_2)$-analogically locally closed
$(C_1, C_2)$-clonoid. -/
theorem isDefinableByAnalogicalCloneConstraints_iff {A B : Type*}
    (AA : Set (QuatRel A)) (AB : Set (QuatRel B))
    (C₁ : Set (MultiOp A)) (C₂ : Set (MultiOp B)) {C : Set (MultiFunc A B)} :
    IsDefinableByAnalogicalCloneConstraints AA AB C₁ C₂ C ↔
      IsCloneAnalogicallyLocallyClosed AA AB C₁ C₂ C ∧ IsClonoid C C₁ C₂ := by
  constructor
  · intro h
    have hLC : IsCloneAnalogicallyLocallyClosed AA AB C₁ C₂ C :=
      (isQLocallyClosed_iff_exists_subset_pol_eq
        (analogicalCloneConstraints AA AB C₁ C₂)).mpr h
    rcases h with ⟨Q, hQ, rfl⟩
    exact ⟨hLC,
      isClonoid_pol_of_subset_cloneConstraints (hQ.trans Set.inter_subset_right)⟩
  · rintro ⟨hLC, _⟩
    exact (isQLocallyClosed_iff_exists_subset_pol_eq
      (analogicalCloneConstraints AA AB C₁ C₂)).mp hLC

/-- A set $\mathcal{C} \subseteq \mathcal{F}_{AB}$ is definable by analogical constraints if and
only if $\mathcal{C}$ is an analogically locally closed minion. -/
theorem isDefinableByAnalogicalConstraints_iff {A B : Type*}
    (AA : Set (QuatRel A)) (AB : Set (QuatRel B)) {C : Set (MultiFunc A B)} :
    IsDefinableByAnalogicalConstraints AA AB C ↔
      IsAnalogicallyLocallyClosed AA AB C ∧ IsMinion C := by
  constructor
  · intro h
    have hLC : IsAnalogicallyLocallyClosed AA AB C :=
      (isQLocallyClosed_iff_exists_subset_pol_eq (analogicalConstraints AA AB)).mpr h
    rcases h with ⟨Q, _, rfl⟩
    exact ⟨hLC, isMinion_pol Q⟩
  · rintro ⟨hLC, _⟩
    exact (isQLocallyClosed_iff_exists_subset_pol_eq (analogicalConstraints AA AB)).mp hLC

/-- A set $\mathcal{Q}$ of analogical $(C_1, C_2)$-constraints is definable by a set of functions
if $\mathcal{Q} = \mathrm{Inv}\ \mathcal{C} \cap \mathcal{A}_{AB}^{(C_1, C_2)}$ for some
$\mathcal{C} \subseteq \mathcal{F}_{AB}$. -/
def IsAnalogicalCloneConstraintDefinable {A B : Type*} (AA : Set (QuatRel A))
    (AB : Set (QuatRel B)) (C₁ : Set (MultiOp A)) (C₂ : Set (MultiOp B))
    (Q : Set (RelConstraint A B)) : Prop :=
  ∃ C : Set (MultiFunc A B), Q = inv C ∩ analogicalCloneConstraints AA AB C₁ C₂

/-- A set $\mathcal{Q}$ of analogical constraints is definable by a set of functions if
$\mathcal{Q} = \mathrm{Inv}\ \mathcal{C} \cap \mathcal{A}_{AB}$ for some
$\mathcal{C} \subseteq \mathcal{F}_{AB}$. -/
def IsAnalogicalConstraintDefinable {A B : Type*} (AA : Set (QuatRel A))
    (AB : Set (QuatRel B)) (Q : Set (RelConstraint A B)) : Prop :=
  ∃ C : Set (MultiFunc A B), Q = inv C ∩ analogicalConstraints AA AB

/-- Given clones $C_1$ on $A$ and $C_2$ on $B$, a set $\mathcal{Q}$ of analogical
$(C_1, C_2)$-constraints is definable by some set of functions
$\mathcal{C} \subseteq \mathcal{F}_{AB}$ if and only if $\mathcal{Q} = \mathcal{A}_{AB} \cap
\mathcal{Q}_0$ for some set $\mathcal{Q}_0 \subseteq \mathcal{R}_{AB}^{(C_1, C_2)}$ of
$(C_1, C_2)$-constraints that is $(C_1, C_2)$-locally closed, contains the empty and binary
equality constraints, and is closed under $(C_1, C_2)$-relaxations and conjunctive minors. -/
theorem isAnalogicalCloneConstraintDefinable_iff {A : Type u} {B : Type v}
    (AA : Set (QuatRel A)) (AB : Set (QuatRel B))
    {C₁ : Set (MultiOp A)} {C₂ : Set (MultiOp B)} (hC₁ : IsClone C₁) (hC₂ : IsClone C₂)
    {Q : Set (RelConstraint A B)} :
    IsAnalogicalCloneConstraintDefinable AA AB C₁ C₂ Q ↔
      ∃ Q₀ ⊆ cloneConstraints C₁ C₂,
        IsCloneLocallyClosed C₁ C₂ Q₀ ∧
        emptyConstraint A B ∈ Q₀ ∧
        eqConstraint A B ∈ Q₀ ∧
        IsClosedUnderCloneRelaxations C₁ C₂ Q₀ ∧
        IsClosedUnderConjunctiveMinors Q₀ ∧
        Q = analogicalConstraints AA AB ∩ Q₀ := by
  constructor
  · rintro ⟨C, rfl⟩
    let Q₀ : Set (RelConstraint A B) := inv C ∩ cloneConstraints C₁ C₂
    have hQ₀_sub : Q₀ ⊆ cloneConstraints C₁ C₂ := Set.inter_subset_right
    have hQ₀_def : IsCloneConstraintDefinable C₁ C₂ Q₀ := ⟨C, rfl⟩
    rw [isCloneConstraintDefinable_iff hC₁ hC₂ hQ₀_sub] at hQ₀_def
    rcases hQ₀_def with ⟨hLC, hEmpty, hEq, hCRel, hCM⟩
    refine ⟨Q₀, hQ₀_sub, hLC, hEmpty, hEq, hCRel, hCM, ?_⟩
    ext c
    simp only [analogicalCloneConstraints, Q₀, Set.mem_inter_iff]
    tauto
  · rintro ⟨Q₀, hQ₀_sub, hLC, hEmpty, hEq, hCRel, hCM, rfl⟩
    have hQ₀_def : IsCloneConstraintDefinable C₁ C₂ Q₀ :=
      (isCloneConstraintDefinable_iff hC₁ hC₂ hQ₀_sub).mpr ⟨hLC, hEmpty, hEq, hCRel, hCM⟩
    rcases hQ₀_def with ⟨C, rfl⟩
    refine ⟨C, ?_⟩
    ext c
    simp only [analogicalCloneConstraints, Set.mem_inter_iff]
    tauto

/-- A set $\mathcal{Q}$ of analogical constraints is definable by some set of functions
$\mathcal{C} \subseteq \mathcal{F}_{AB}$ if and only if $\mathcal{Q} = \mathcal{A}_{AB} \cap
\mathcal{Q}_0$ for some set $\mathcal{Q}_0 \subseteq \mathcal{R}_{AB}$ that is locally closed,
contains the empty and binary equality constraints, and is closed under relaxations and conjunctive
minors. -/
theorem isAnalogicalConstraintDefinable_iff {A : Type u} {B : Type v}
    (AA : Set (QuatRel A)) (AB : Set (QuatRel B))
    {Q : Set (RelConstraint A B)} :
    IsAnalogicalConstraintDefinable AA AB Q ↔
      ∃ Q₀ : Set (RelConstraint A B),
        IsLocallyClosedConstraintSet Q₀ ∧
        emptyConstraint A B ∈ Q₀ ∧
        eqConstraint A B ∈ Q₀ ∧
        IsClosedUnderRelaxations Q₀ ∧
        IsClosedUnderConjunctiveMinors Q₀ ∧
        Q = analogicalConstraints AA AB ∩ Q₀ := by
  constructor
  · rintro ⟨C, rfl⟩
    have h_def : IsDefinableByFunctions (inv C) := ⟨C, rfl⟩
    rw [isDefinableByFunctions_iff] at h_def
    rcases h_def with ⟨hLC, hEmpty, hEq, hRel, hCM⟩
    exact ⟨inv C, hLC, hEmpty, hEq, hRel, hCM, Set.inter_comm _ _⟩
  · rintro ⟨Q₀, hLC, hEmpty, hEq, hRel, hCM, rfl⟩
    have h_def : IsDefinableByFunctions Q₀ :=
      isDefinableByFunctions_iff.mpr ⟨hLC, hEmpty, hEq, hRel, hCM⟩
    rcases h_def with ⟨C, rfl⟩
    exact ⟨C, Set.inter_comm _ _⟩

/-- The canonical set $\mathcal{A}_{AB} = \mathcal{A}_A \times \mathcal{A}'_B$ of analogical
constraints from $A$ to $B$ obtained from the families `anticAnalogies A` and `anticAnalogies B`
of single-domain Antić analogy models. -/
def anticAnalogicalConstraints (A : Type u) (B : Type v) : Set (RelConstraint A B) :=
  analogicalConstraints (anticAnalogies A) (anticAnalogies B)

/-- The canonical set $\mathcal{A}_{AB}^{(C_1, C_2)} = \mathcal{A}_{AB} \cap
\mathcal{R}_{AB}^{(C_1, C_2)}$ of analogical $(C_1, C_2)$-constraints over `anticAnalogies A` and
`anticAnalogies B`. -/
def anticAnalogicalCloneConstraints {A : Type u} {B : Type v}
    (C₁ : Set (MultiOp A)) (C₂ : Set (MultiOp B)) : Set (RelConstraint A B) :=
  analogicalCloneConstraints (anticAnalogies A) (anticAnalogies B) C₁ C₂

/-- Primal Galois characterization (Theorem 9(1)) specialized to the canonical single-domain Antić
analogy families $\mathcal{A}_A$ and $\mathcal{A}_B$: a set $\mathcal{C} \subseteq \mathcal{F}_{AB}$
is definable by analogical $(C_1, C_2)$-constraints if and only if $\mathcal{C}$ is a
$(C_1, C_2)$-analogically locally closed $(C_1, C_2)$-clonoid. -/
theorem isDefinableByAnticAnalogicalCloneConstraints_iff {A : Type u} {B : Type v}
    (C₁ : Set (MultiOp A)) (C₂ : Set (MultiOp B)) {C : Set (MultiFunc A B)} :
    IsDefinableByAnalogicalCloneConstraints (anticAnalogies A) (anticAnalogies B) C₁ C₂ C ↔
      IsCloneAnalogicallyLocallyClosed (anticAnalogies A) (anticAnalogies B) C₁ C₂ C ∧
      IsClonoid C C₁ C₂ :=
  isDefinableByAnalogicalCloneConstraints_iff (anticAnalogies A) (anticAnalogies B) C₁ C₂

/-- Primal Galois characterization (Theorem 9(2)) specialized to the canonical single-domain Antić
analogy families $\mathcal{A}_A$ and $\mathcal{A}_B$: a set $\mathcal{C} \subseteq \mathcal{F}_{AB}$
is definable by analogical constraints if and only if $\mathcal{C}$ is an analogically locally
closed minion. -/
theorem isDefinableByAnticAnalogicalConstraints_iff {A : Type u} {B : Type v}
    {C : Set (MultiFunc A B)} :
    IsDefinableByAnalogicalConstraints (anticAnalogies A) (anticAnalogies B) C ↔
      IsAnalogicallyLocallyClosed (anticAnalogies A) (anticAnalogies B) C ∧ IsMinion C :=
  isDefinableByAnalogicalConstraints_iff (anticAnalogies A) (anticAnalogies B)

/-- Dual Galois characterization (Theorem 10(1)) specialized to the canonical single-domain Antić
analogy families $\mathcal{A}_A$ and $\mathcal{A}_B$. -/
theorem isAnticAnalogicalCloneConstraintDefinable_iff {A : Type u} {B : Type v}
    {C₁ : Set (MultiOp A)} {C₂ : Set (MultiOp B)} (hC₁ : IsClone C₁) (hC₂ : IsClone C₂)
    {Q : Set (RelConstraint A B)} :
    IsAnalogicalCloneConstraintDefinable (anticAnalogies A) (anticAnalogies B) C₁ C₂ Q ↔
      ∃ Q₀ ⊆ cloneConstraints C₁ C₂,
        IsCloneLocallyClosed C₁ C₂ Q₀ ∧
        emptyConstraint A B ∈ Q₀ ∧
        eqConstraint A B ∈ Q₀ ∧
        IsClosedUnderCloneRelaxations C₁ C₂ Q₀ ∧
        IsClosedUnderConjunctiveMinors Q₀ ∧
        Q = anticAnalogicalConstraints A B ∩ Q₀ :=
  isAnalogicalCloneConstraintDefinable_iff (anticAnalogies A) (anticAnalogies B) hC₁ hC₂

/-- Dual Galois characterization (Theorem 10(2)) specialized to the canonical single-domain Antić
analogy families $\mathcal{A}_A$ and $\mathcal{A}_B$. -/
theorem isAnticAnalogicalConstraintDefinable_iff {A : Type u} {B : Type v}
    {Q : Set (RelConstraint A B)} :
    IsAnalogicalConstraintDefinable (anticAnalogies A) (anticAnalogies B) Q ↔
      ∃ Q₀ : Set (RelConstraint A B),
        IsLocallyClosedConstraintSet Q₀ ∧
        emptyConstraint A B ∈ Q₀ ∧
        eqConstraint A B ∈ Q₀ ∧
        IsClosedUnderRelaxations Q₀ ∧
        IsClosedUnderConjunctiveMinors Q₀ ∧
        Q = anticAnalogicalConstraints A B ∩ Q₀ :=
  isAnalogicalConstraintDefinable_iff (anticAnalogies A) (anticAnalogies B)

/-! ### Counterexamples for alternative local-closure formulations and non-vacuity checks -/

/-- Outer-quantifier local closure for a set of functions $\mathcal{C} \subseteq \mathcal{F}_{AB}$:
$\mathcal{C}$ is $m$-locally closed for every $m \in \mathbb{N}_+$. -/
def IsPaperLiteralLocallyClosed {A B : Type*} (C : Set (MultiFunc A B)) : Prop :=
  ∀ m : ℕ+, IsMLocallyClosed m C

/-- The polymorphism class $\mathrm{Pol}\{(R_5, R_5)\}$ on $\{0, 1\}$ is definable by relational
constraints. -/
theorem isDefinableByConstraints_pol_boolR5 :
    IsDefinableByConstraints (pol {constraintOfQuat boolR5 boolR5}) :=
  ⟨{constraintOfQuat boolR5 boolR5}, rfl⟩

/-- $\mathrm{Pol}\{(R_5, R_5)\}$ on $\{0, 1\}$ is definable by relational constraints, yet fails
outer-quantifier local closure because binary conjunction agrees with a constant polymorphism on
every $1$-element subset of $\{0, 1\}^2$ without preserving $(R_5, R_5)$. -/
theorem not_isPaperLiteralLocallyClosed_pol_boolR5 :
    ¬ IsPaperLiteralLocallyClosed (pol {constraintOfQuat boolR5 boolR5}) := by
  intro h
  have h1 : IsMLocallyClosed 1 (pol {constraintOfQuat boolR5 boolR5}) := h 1
  let f : MultiFunc Bool Bool := ⟨2, fun a ↦ a 0 && a 1⟩
  have hf_mem : f ∈ pol {constraintOfQuat boolR5 boolR5} := by
    apply h1 f
    intro S hScard
    by_cases hS : S.Nonempty
    · rcases hS with ⟨a₀, ha₀⟩
      refine ⟨fun _ ↦ f.toFun a₀, ?_, ?_⟩
      · intro c hc cols _
        rw [Set.mem_singleton_iff] at hc
        subst hc
        exact (mem_boolR5_iff (fun _ ↦ f.toFun a₀)).mpr rfl
      · intro a ha
        have ha_eq : a = a₀ := Finset.card_le_one.mp hScard a ha a₀ ha₀
        rw [ha_eq]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      refine ⟨fun _ ↦ false, ?_, fun _ ha ↦ False.elim (Finset.notMem_empty _ ha)⟩
      intro c hc cols _
      rw [Set.mem_singleton_iff] at hc
      subst hc
      exact (mem_boolR5_iff (fun _ ↦ false)).mpr rfl
  have hpres : Preserves f (constraintOfQuat boolR5 boolR5) :=
    hf_mem (constraintOfQuat boolR5 boolR5) (Set.mem_singleton _)
  let cols : Fin (2 : ℕ+) → Fin (4 : ℕ+) → Bool :=
    ![quatTuple false false true true, quatTuple false true false true]
  have hcols : ∀ i : Fin (2 : ℕ+), cols i ∈ boolR5 := by
    intro (i : Fin 2)
    fin_cases i <;> exact (mem_boolR5_iff _).mpr rfl
  have heval : evalMatrix f.toFun cols ∈ boolR5 := hpres cols hcols
  have hxor := (mem_boolR5_iff (evalMatrix f.toFun cols)).mp heval
  exact Bool.noConfusion hxor

/-- Member-relaxation $n$-local closure of a constraint set
$\mathcal{Q} \subseteq \mathcal{R}_{AB}$: $\mathcal{Q}$ contains every relaxation of its
members whose antecedent has size at most $n$. -/
def IsPaperLiteralNLocallyClosedConstraintSet {A B : Type*} (n : ℕ+)
    (Q : Set (RelConstraint A B)) : Prop :=
  ∀ c ∈ Q, ∀ c' : RelConstraint A B,
    IsRelaxation c' c → HasAntecedentCardLe n c' → c' ∈ Q

/-- Any constraint set closed under relaxations satisfies member-relaxation $n$-local closure for
every $n \in \mathbb{N}_+$. -/
theorem IsClosedUnderRelaxations.isPaperLiteralNLocallyClosedConstraintSet {A B : Type*}
    {Q : Set (RelConstraint A B)} (hQ : IsClosedUnderRelaxations Q) (n : ℕ+) :
    IsPaperLiteralNLocallyClosedConstraintSet n Q :=
  fun _ hc _ hrel _ ↦ hQ hc hrel

/-- The binary Boolean XOR function packaged as a `MultiFunc Bool Bool` of arity $2$. -/
def xorMultiFunc : MultiFunc Bool Bool :=
  ⟨2, fun a ↦ xor (a 0) (a 1)⟩

/-- On $\{0, 1\}$, $\mathcal{Q} = \mathrm{Inv}\{\oplus\}$ satisfies member-relaxation $1$-local
closure together with the empty, equality, relaxation, and conjunctive-minor closure
conditions, yet is not definable by unary functions. -/
theorem not_isDefinableByNaryFunctions_one_inv_xorMultiFunc :
    IsPaperLiteralNLocallyClosedConstraintSet 1 (inv {xorMultiFunc}) ∧
    emptyConstraint Bool Bool ∈ inv {xorMultiFunc} ∧
    eqConstraint Bool Bool ∈ inv {xorMultiFunc} ∧
    IsClosedUnderRelaxations (inv {xorMultiFunc}) ∧
    IsClosedUnderConjunctiveMinors (inv {xorMultiFunc}) ∧
    ¬ IsDefinableByNaryFunctions 1 (inv {xorMultiFunc}) := by
  have hLit :=
    (isClosedUnderRelaxations_inv {xorMultiFunc}).isPaperLiteralNLocallyClosedConstraintSet 1
  refine ⟨hLit, emptyConstraint_mem_inv {xorMultiFunc}, eqConstraint_mem_inv {xorMultiFunc},
    isClosedUnderRelaxations_inv {xorMultiFunc},
    isClosedUnderConjunctiveMinors_inv {xorMultiFunc}, ?_⟩
  rintro ⟨C, hC_ar, h_eq⟩
  let c₁ : RelConstraint Bool Bool := ⟨1, {fun _ ↦ false}, {fun _ ↦ false}⟩
  have hc₁ : c₁ ∈ inv {xorMultiFunc} := by
    intro f hf cols hcols
    rw [Set.mem_singleton_iff] at hf
    subst hf
    have h0 : cols 0 = fun _ ↦ false := hcols 0
    have h1 : cols 1 = fun _ ↦ false := hcols 1
    funext j
    change xor (cols 0 j) (cols 1 j) = false
    rw [h0, h1]
    rfl
  let c₂ : RelConstraint Bool Bool :=
    ⟨2, {![false, true], ![true, false]}, {b | b 0 = b 1}⟩
  have hc₂ : c₂ ∈ inv {xorMultiFunc} := by
    intro f hf cols hcols
    rw [Set.mem_singleton_iff] at hf
    subst hf
    change xor (cols 0 0) (cols 1 0) = xor (cols 0 1) (cols 1 1)
    rcases hcols 0 with h0 | h0 <;> rcases hcols 1 with h1 | h1 <;> (rw [h0, h1]; rfl)
  let c_all : RelConstraint Bool Bool := ⟨1, Set.univ, {fun _ ↦ false}⟩
  have hc_all_C : c_all ∈ inv C := by
    intro f hf cols _
    have hfar : f.arity = 1 := hC_ar f hf
    rcases f with ⟨m, g⟩
    change m = 1 at hfar
    subst hfar
    have hg₁ : Preserves ⟨1, g⟩ c₁ := by
      have hmem := hc₁
      rw [h_eq] at hmem
      exact hmem ⟨1, g⟩ hf
    have hg₂ : Preserves ⟨1, g⟩ c₂ := by
      have hmem := hc₂
      rw [h_eq] at hmem
      exact hmem ⟨1, g⟩ hf
    have hg_false : g (fun _ ↦ false) = false :=
      congrFun (hg₁ (fun _ _ ↦ false) (fun _ ↦ rfl)) 0
    have hg_eq : g (fun _ ↦ false) = g (fun _ ↦ true) :=
      hg₂ (fun _ ↦ ![false, true]) (fun _ ↦ Or.inl rfl)
    funext j
    have hconst : (fun i ↦ cols i j) = fun _ ↦ cols 0 j := by
      funext (i : Fin 1)
      exact congrArg (cols · j) (Subsingleton.elim i 0)
    change g (fun i ↦ cols i j) = false
    rw [hconst]
    cases cols 0 j
    · exact hg_false
    · rw [← hg_eq, hg_false]
  rw [← h_eq] at hc_all_C
  have hpres_xor : Preserves xorMultiFunc c_all := hc_all_C xorMultiFunc (Set.mem_singleton _)
  let cols_xor : Fin (2 : ℕ+) → Fin (1 : ℕ+) → Bool := ![fun _ ↦ true, fun _ ↦ false]
  have heval : evalMatrix xorMultiFunc.toFun cols_xor = fun _ ↦ false :=
    hpres_xor cols_xor (fun _ ↦ trivial)
  exact Bool.noConfusion (congrFun heval 0)

/-- The binary Boolean conjunction function packaged as a `MultiFunc Bool Bool` of arity $2$. -/
def andMultiFunc : MultiFunc Bool Bool :=
  ⟨2, fun a ↦ a 0 && a 1⟩

/-- On $\{0, 1\}$, $\mathcal{Q} = \mathrm{Inv}\{\wedge\}$ is definable by functions, yet is not
$1$-locally closed because the binary constraint $(\{(1, 0), (0, 1)\}, \{(1, 0), (0, 1)\})$ has all
its antecedent-size-at-most-$1$ relaxations in $\mathrm{Inv}\{\wedge\}$ without belonging to
$\mathrm{Inv}\{\wedge\}$. -/
theorem not_isNLocallyClosedConstraintSet_one_inv_andMultiFunc :
    IsDefinableByFunctions (inv {andMultiFunc}) ∧
    ¬ IsNLocallyClosedConstraintSet 1 (inv {andMultiFunc}) := by
  refine ⟨⟨{andMultiFunc}, rfl⟩, fun h1 ↦ ?_⟩
  let R : Rel Bool 2 := {![true, false], ![false, true]}
  let c : RelConstraint Bool Bool := ⟨2, R, R⟩
  have hc : c ∈ inv {andMultiFunc} := by
    apply h1 c
    intro c' hrel hcard f hf cols hcols
    rw [Set.mem_singleton_iff] at hf
    subst hf
    rcases c' with ⟨m, R', S'⟩
    rcases hrel with ⟨hm, hR', hS'⟩
    change m = 2 at hm
    subst hm
    have hR'_sub : R' ⊆ R := fun a ha ↦ hR' a ha
    have hS'_sup : R ⊆ S' := fun b hb ↦ hS' b hb
    rcases hcard with ⟨S, hScard, hR'S⟩
    have h0 : cols 0 ∈ R' := hcols 0
    have h1' : cols 1 ∈ R' := hcols 1
    have hcols_eq : cols 0 = cols 1 := by
      exact Finset.card_le_one.mp hScard (cols 0) (hR'S h0) (cols 1) (hR'S h1')
    apply hS'_sup
    have heval : evalMatrix andMultiFunc.toFun cols = cols 0 := by
      funext j
      change (cols 0 j && cols 1 j) = cols 0 j
      rw [← hcols_eq]
      cases cols 0 j <;> rfl
    rw [heval]
    exact hR'_sub h0
  have hpres : Preserves andMultiFunc c := hc andMultiFunc (Set.mem_singleton _)
  let cols : Fin (2 : ℕ+) → Fin (2 : ℕ+) → Bool := ![![true, false], ![false, true]]
  have hcols : ∀ i : Fin (2 : ℕ+), cols i ∈ R := by
    intro (i : Fin 2)
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  have heval : evalMatrix andMultiFunc.toFun cols ∈ R := hpres cols hcols
  have heval_eq : evalMatrix andMultiFunc.toFun cols = ![false, false] := by
    funext (j : Fin 2)
    fin_cases j <;> rfl
  rw [heval_eq] at heval
  rcases heval with h | h
  · exact Bool.noConfusion (congrFun h 0)
  · exact Bool.noConfusion (congrFun h 1)

/-- Non-vacuity witness on $\{0, 1\}$ for the primal and dual Galois characterizations: with the
non-projection clone $C_0 = \mathrm{Pol}\{R_5\}$ (which contains $\oplus$ and excludes $\wedge$)
and analogy relation $R_5 \in \mathcal{A}_{\{0, 1\}}$, $\mathsf{AP}(R_5, R_5)$ is a non-trivial
locally closed $(C_0, C_0)$-clonoid and $(C_0, C_0)$-analogically locally closed clonoid (both for
$\{R_5\}$ and for the canonical family `anticAnalogies Bool`), while $\mathrm{Inv}\{\oplus\}$ and
its intersections with $(C_0, C_0)$-constraints and analogical constraints satisfy all dual closure
conditions. -/
theorem bool_galois_nonvacuity :
    let C₀ : Set (MultiOp Bool) := polRel {⟨4, boolR5⟩}
    let AA : Set (QuatRel Bool) := {boolR5}
    xorMultiFunc ∈ C₀ ∧ andMultiFunc ∉ C₀ ∧
    IsDefinableByArityConstraints 4 (analogicalClassifiers boolR5 boolR5) ∧
    IsDefinableByCloneConstraints C₀ C₀ (analogicalClassifiers boolR5 boolR5) ∧
    IsDefinableByAnalogicalCloneConstraints AA AA C₀ C₀ (analogicalClassifiers boolR5 boolR5) ∧
    IsDefinableByAnalogicalCloneConstraints (anticAnalogies Bool) (anticAnalogies Bool) C₀ C₀
      (analogicalClassifiers boolR5 boolR5) ∧
    IsCloneConstraintDefinable C₀ C₀ (inv {xorMultiFunc} ∩ cloneConstraints C₀ C₀) ∧
    IsAnalogicalCloneConstraintDefinable AA AA C₀ C₀
      (inv {xorMultiFunc} ∩ analogicalCloneConstraints AA AA C₀ C₀) ∧
    IsAnalogicalCloneConstraintDefinable (anticAnalogies Bool) (anticAnalogies Bool) C₀ C₀
      (inv {xorMultiFunc} ∩ anticAnalogicalCloneConstraints C₀ C₀) := by
  intro C₀ AA
  have hxor : xorMultiFunc ∈ C₀ := by
    intro r hr cols hcols
    rw [Set.mem_singleton_iff] at hr
    subst hr
    change evalMatrix xorMultiFunc.toFun cols ∈ boolR5
    rw [mem_boolR5_iff]
    have h0 := (mem_boolR5_iff (cols 0)).mp (hcols 0)
    have h1 := (mem_boolR5_iff (cols 1)).mp (hcols 1)
    have h4 (a b c d : Bool) : xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    change xor (xor (cols 0 0) (cols 1 0)) (xor (cols 0 1) (cols 1 1)) =
      xor (xor (cols 0 2) (cols 1 2)) (xor (cols 0 3) (cols 1 3))
    rw [h4 (cols 0 0) (cols 1 0) (cols 0 1) (cols 1 1), h0, h1,
      h4 (cols 0 2) (cols 0 3) (cols 1 2) (cols 1 3)]
  have hand : andMultiFunc ∉ C₀ := by
    intro h
    have hpres := h ⟨4, boolR5⟩ (Set.mem_singleton _)
      ![quatTuple false false true true, quatTuple false true false true] (by
        intro (i : Fin 2)
        fin_cases i <;> exact (mem_boolR5_iff _).mpr rfl)
    exact Bool.noConfusion ((mem_boolR5_iff _).mp hpres)
  have hc5 : constraintOfQuat boolR5 (derivedRel boolR5) ∈ cloneConstraints C₀ C₀ := by
    rw [derivedRel_boolR5]
    exact ⟨fun f hf ↦ hf ⟨4, boolR5⟩ (Set.mem_singleton _),
      fun f hf ↦ hf ⟨4, boolR5⟩ (Set.mem_singleton _)⟩
  refine ⟨hxor, hand,
    ⟨{constraintOfQuat boolR5 (derivedRel boolR5)}, fun _ hc ↦ hc ▸ rfl,
      analogicalClassifiers_eq_pol_derivedRel boolR5 boolR5⟩,
    ⟨{constraintOfQuat boolR5 (derivedRel boolR5)}, Set.singleton_subset_iff.mpr hc5,
      analogicalClassifiers_eq_pol_derivedRel boolR5 boolR5⟩,
    ⟨{constraintOfQuat boolR5 (derivedRel boolR5)},
      Set.singleton_subset_iff.mpr ⟨⟨boolR5, rfl, boolR5, rfl, rfl⟩, hc5⟩,
      analogicalClassifiers_eq_pol_derivedRel boolR5 boolR5⟩,
    ⟨{constraintOfQuat boolR5 (derivedRel boolR5)},
      Set.singleton_subset_iff.mpr
        ⟨⟨boolR5, boolR5_mem_anticAnalogies, boolR5, boolR5_mem_anticAnalogies, rfl⟩, hc5⟩,
      analogicalClassifiers_eq_pol_derivedRel boolR5 boolR5⟩,
    ⟨{xorMultiFunc}, rfl⟩, ⟨{xorMultiFunc}, rfl⟩, ⟨{xorMultiFunc}, rfl⟩⟩

end Papers.arxiv_2205_04593
