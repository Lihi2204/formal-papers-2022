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

public import Papers.arxiv_2205_04593.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Galois Theory for Analogical Classifiers: Minion, Clonoid, and Constraint Galois Theorems

This module formalizes the Couceiro–Foldes Galois characterization theorems for classes of
multi-argument functions and sets of relational constraints—including minions,
$(C_1, C_2)$-clonoids, constraint relaxations, and conjunctive minors—from Section 2 (Theorems 1,
2, and 3) of Miguel Couceiro and Erkko Lehtonen, *Galois theory for analogical classifiers*
(`arXiv:2205.04593v1`). All proofs are carried out under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_04593.IsDefinableByConstraints`,
  `Papers.arxiv_2205_04593.IsDefinableByArityConstraints`: classes of functions definable by
  relational constraints or by relational constraints of fixed arity $m$.
- `Papers.arxiv_2205_04593.isDefinableByConstraints_iff_isLocallyClosed_isMinion`,
  `Papers.arxiv_2205_04593.isDefinableByArityConstraints_iff_isMLocallyClosed_isMinion`:
  Galois characterization of constraint-definable function classes as locally closed (or
  $m$-locally closed) minions (Theorem 1).
- `Papers.arxiv_2205_04593.IsDefinableByCloneConstraints`,
  `Papers.arxiv_2205_04593.isDefinableByCloneConstraints_iff_isLocallyClosed_isClonoid`:
  Galois characterization of $(C_1, C_2)$-constraint-definable function classes as locally closed
  $(C_1, C_2)$-clonoids (Theorem 3).
- `Papers.arxiv_2205_04593.emptyConstraint`, `Papers.arxiv_2205_04593.eqConstraint`,
  `Papers.arxiv_2205_04593.IsRelaxation`, `Papers.arxiv_2205_04593.IsConjunctiveMinor`,
  `Papers.arxiv_2205_04593.IsNLocallyClosedConstraintSet`,
  `Papers.arxiv_2205_04593.IsLocallyClosedConstraintSet`: relational constraint closure
  operations and local closure of constraint sets.
- `Papers.arxiv_2205_04593.isDefinableByFunctions_iff`,
  `Papers.arxiv_2205_04593.isDefinableByNaryFunctions_iff`: Galois characterization of
  function-definable sets of relational constraints (Theorem 2).

## Source correspondence

- Section 2, Theorem 1 (lines 270–276):
  `IsDefinableByConstraints`, `IsDefinableByArityConstraints`,
  `isDefinableByConstraints_iff_isLocallyClosed_isMinion`,
  `isDefinableByArityConstraints_iff_isMLocallyClosed_isMinion`.
- Section 2, Theorem 2 (lines 281–293):
  `emptyConstraint`, `eqConstraint`, `IsRelaxation`, `IsClosedUnderRelaxations`,
  `relaxationClosure`, `IsConjunctiveMinor`, `IsClosedUnderConjunctiveMinors`,
  `HasAntecedentCardLe`, `IsNLocallyClosedConstraintSet`, `IsLocallyClosedConstraintSet`,
  `IsDefinableByFunctions`, `IsDefinableByNaryFunctions`, `isDefinableByFunctions_iff`,
  `isDefinableByNaryFunctions_iff`.
- Section 2, Theorem 3 (`\label{C12clonoids}`, lines 305–310):
  `IsDefinableByCloneConstraints`,
  `isDefinableByCloneConstraints_iff_isLocallyClosed_isClonoid`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers.arxiv_2205_04593.AnalogicalGalois` for
the quantifier-scope notes on Section 2, line 222 and line 283.
-/

@[expose] public section

namespace Papers.arxiv_2205_04593

universe u v

/-! ### Helper lemmas on finite subset enumerations and minions -/

/-- Any nonempty finite set $S$ of cardinality at most $m \in \mathbb{N}_+$ can be enumerated by a
map $r \colon \mathrm{Fin}\ m \to \alpha$ whose values lie in $S$ and cover $S$. -/
private theorem exists_fin_surj_of_card_le {α : Type*} {S : Finset α} (hS : S.Nonempty)
    (m : ℕ+) (hm : S.card ≤ (m : ℕ)) :
    ∃ r : Fin m → α, (∀ j : Fin m, r j ∈ S) ∧ ∀ a ∈ S, ∃ j : Fin m, r j = a := by
  classical
  rcases hS with ⟨x₀, hx₀⟩
  let e := S.equivFin
  let r : Fin m → α := fun j ↦
    if h : (j : ℕ) < S.card then (e.symm ⟨j.1, h⟩ : α) else x₀
  refine ⟨r, fun j ↦ ?_, fun a ha ↦ ?_⟩
  · dsimp only [r]
    split_ifs with h
    · exact (e.symm ⟨j.1, h⟩).2
    · exact hx₀
  · let k : Fin S.card := e ⟨a, ha⟩
    have hk : (k : ℕ) < (m : ℕ) := lt_of_lt_of_le k.2 hm
    refine ⟨⟨k.1, hk⟩, ?_⟩
    dsimp only [r]
    split_ifs with h
    · exact congrArg Subtype.val (e.symm_apply_apply ⟨a, ha⟩)
    · exact False.elim (h k.2)

/-- If a minion $C \subseteq \mathcal{F}_{AB}$ is nonempty, then it contains an $n$-ary function
for every positive arity $n \in \mathbb{N}_+$. -/
theorem exists_nary_mem_of_isMinion_of_nonempty {A B : Type*}
    {C : Set (MultiFunc A B)} (hMin : IsMinion C) (hC : C.Nonempty) (n : ℕ+) :
    ∃ g : (Fin n → A) → B, ⟨n, g⟩ ∈ C := by
  rcases hC with ⟨h, hh⟩
  let i₀ : Fin n := ⟨0, n.pos⟩
  exact ⟨fun a ↦ h.toFun (fun _ ↦ a i₀),
    isMinion_iff_forall_isMinor.mp hMin hh ⟨fun _ ↦ i₀, fun _ ↦ rfl⟩⟩

/-! ### Section 2: Definability of function classes by constraints (Theorem 1 and Theorem 3) -/

/-- A class of functions $C \subseteq \mathcal{F}_{AB}$ is definable by relational constraints if
$C = \mathrm{Pol}\ \mathcal{Q}$ for some set of relational constraints
$\mathcal{Q} \subseteq \mathcal{R}_{AB}$. -/
def IsDefinableByConstraints {A B : Type*} (C : Set (MultiFunc A B)) : Prop :=
  ∃ Q : Set (RelConstraint A B), C = pol Q

/-- A class of functions $C \subseteq \mathcal{F}_{AB}$ is definable by relational constraints of
arity $m \in \mathbb{N}_+$ if $C = \mathrm{Pol}\ \mathcal{Q}$ for some
$\mathcal{Q} \subseteq \mathcal{R}_{AB}^{(m)}$. -/
def IsDefinableByArityConstraints {A B : Type*} (m : ℕ+) (C : Set (MultiFunc A B)) : Prop :=
  ∃ Q : Set (RelConstraint A B), (∀ c ∈ Q, c.arity = m) ∧ C = pol Q

/-- A class of functions $C \subseteq \mathcal{F}_{AB}$ is definable by $(C_1, C_2)$-constraints if
$C = \mathrm{Pol}\ \mathcal{Q}$ for some $\mathcal{Q} \subseteq \mathcal{R}_{AB}^{(C_1, C_2)}$. -/
def IsDefinableByCloneConstraints {A B : Type*} (C₁ : Set (MultiOp A)) (C₂ : Set (MultiOp B))
    (C : Set (MultiFunc A B)) : Prop :=
  ∃ Q ⊆ cloneConstraints C₁ C₂, C = pol Q

/-- A set of functions $C \subseteq \mathcal{F}_{AB}$ on a nonempty set $A$ is definable by
relational constraints of arity $m$ if and only if $C$ is an $m$-locally closed minion. -/
theorem isDefinableByArityConstraints_iff_isMLocallyClosed_isMinion {A B : Type*}
    [Nonempty A] (m : ℕ+) {C : Set (MultiFunc A B)} :
    IsDefinableByArityConstraints m C ↔ IsMLocallyClosed m C ∧ IsMinion C := by
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨isMLocallyClosed_pol Q (fun c hc ↦ le_of_eq (hQ c hc)), isMinion_pol Q⟩
  · rintro ⟨hLC, hMin⟩
    let Q : Set (RelConstraint A B) := {c | c ∈ inv C ∧ c.arity = m}
    refine ⟨Q, fun c hc ↦ hc.2, Set.Subset.antisymm (fun f hf c hc ↦ hc.1 f hf) ?_⟩
    intro f hf
    apply hLC f
    intro S hScard
    by_cases hS : S.Nonempty
    · rcases exists_fin_surj_of_card_le hS m hScard with ⟨r, _, hr_surj⟩
      let cols : Fin f.arity → Fin m → A := fun i j ↦ r j i
      let R : Rel A m := Set.range cols
      let T : Rel B m :=
        {b | ∃ g : (Fin f.arity → A) → B, ⟨f.arity, g⟩ ∈ C ∧ evalMatrix g cols = b}
      have hcQ : (⟨m, R, T⟩ : RelConstraint A B) ∈ Q := by
        refine ⟨fun h hh cols' hcols' ↦ ?_, rfl⟩
        choose σ hσ using hcols'
        let g : (Fin f.arity → A) → B := fun a ↦ h.toFun (fun l ↦ a (σ l))
        refine ⟨g, isMinion_iff_forall_isMinor.mp hMin hh ⟨σ, fun _ ↦ rfl⟩, ?_⟩
        funext j
        change h.toFun (fun l ↦ cols (σ l) j) = h.toFun (fun l ↦ cols' l j)
        congr 1
        funext l
        exact congrFun (hσ l) j
      rcases hf ⟨m, R, T⟩ hcQ cols (fun i ↦ ⟨i, rfl⟩) with ⟨g, hgC, hgf⟩
      refine ⟨g, hgC, fun a ha ↦ ?_⟩
      rcases hr_surj a ha with ⟨j, rfl⟩
      exact (congrFun hgf j).symm
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      by_cases hC : C.Nonempty
      · rcases exists_nary_mem_of_isMinion_of_nonempty hMin hC f.arity with ⟨g, hgC⟩
        exact ⟨g, hgC, fun _ ha ↦ False.elim (Finset.notMem_empty _ ha)⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hC
        have hc₀ : (⟨m, Set.univ, ∅⟩ : RelConstraint A B) ∈ Q :=
          ⟨fun h hh ↦ False.elim (Set.notMem_empty h (hC ▸ hh)), rfl⟩
        have hA : A := Classical.arbitrary A
        exact False.elim (Set.notMem_empty _
          (hf ⟨m, Set.univ, ∅⟩ hc₀ (fun _ _ ↦ hA) (fun _ ↦ trivial)))

/-- Given clones $C_1$ on $A$ and $C_2$ on $B$ with $A$ nonempty, a set of functions
$C \subseteq \mathcal{F}_{AB}$ is definable by $(C_1, C_2)$-constraints if and only if $C$ is a
locally closed $(C_1, C_2)$-clonoid. -/
theorem isDefinableByCloneConstraints_iff_isLocallyClosed_isClonoid {A B : Type*}
    [Nonempty A] {C₁ : Set (MultiOp A)} {C₂ : Set (MultiOp B)}
    (hC₁ : IsClone C₁) (hC₂ : IsClone C₂) {C : Set (MultiFunc A B)} :
    IsDefinableByCloneConstraints C₁ C₂ C ↔ IsLocallyClosed C ∧ IsClonoid C C₁ C₂ := by
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨isLocallyClosed_pol Q, isClonoid_pol_of_subset_cloneConstraints hQ⟩
  · rintro ⟨hLC, hClonoid⟩
    let Q : Set (RelConstraint A B) := inv C ∩ cloneConstraints C₁ C₂
    refine ⟨Q, Set.inter_subset_right, Set.Subset.antisymm (fun f hf c hc ↦ hc.1 f hf) ?_⟩
    intro f hf
    apply hLC f
    intro S
    by_cases hS : S.Nonempty
    · let m : ℕ+ := ⟨S.card, hS.card_pos⟩
      rcases exists_fin_surj_of_card_le hS m le_rfl with ⟨r, _, hr_surj⟩
      let cols : Fin f.arity → Fin m → A := fun i j ↦ r j i
      let R : Rel A m :=
        {a | ∃ u : (Fin f.arity → A) → A, ⟨f.arity, u⟩ ∈ C₁ ∧ evalMatrix u cols = a}
      let T : Rel B m :=
        {b | ∃ g : (Fin f.arity → A) → B, ⟨f.arity, g⟩ ∈ compSet C₂ C ∧ evalMatrix g cols = b}
      have hc_inv : (⟨m, R, T⟩ : RelConstraint A B) ∈ inv C := by
        intro h hh cols' hcols'
        choose u huC₁ hu_eq using hcols'
        have hcomp : (⟨f.arity, compFunc h.toFun u⟩ : MultiFunc A B) ∈ compSet C₂ C :=
          ⟨1, (projOp B 1 0).toFun, fun _ ↦ compFunc h.toFun u,
            hC₂.2 (projOp_mem_projections B 1 0),
            fun _ ↦ hClonoid.1 ⟨h.arity, h.toFun, u, hh, huC₁, rfl⟩, rfl⟩
        refine ⟨compFunc h.toFun u, hcomp, ?_⟩
        rw [evalMatrix_compFunc]
        congr 1
        funext l
        exact hu_eq l
      have hR_inv : (⟨m, R⟩ : MultiRel A) ∈ invRel C₁ := by
        intro v hv cols' hcols'
        choose u huC₁ hu_eq using hcols'
        refine ⟨compFunc v.toFun u, hC₁.1 ⟨v.arity, v.toFun, u, hv, huC₁, rfl⟩, ?_⟩
        rw [evalMatrix_compFunc]
        congr 1
        funext l
        exact hu_eq l
      have hT_inv : (⟨m, T⟩ : MultiRel B) ∈ invRel C₂ := by
        intro w hw cols' hcols'
        choose g hgC hg_eq using hcols'
        have hcomp : (⟨f.arity, compFunc w.toFun g⟩ : MultiFunc A B) ∈ compSet C₂ C :=
          ⟨w.arity, w.toFun, g, hw, fun l ↦ hClonoid.2 (hgC l), rfl⟩
        refine ⟨compFunc w.toFun g, hcomp, ?_⟩
        rw [evalMatrix_compFunc]
        congr 1
        funext l
        exact hg_eq l
      have hcolsR : ∀ i : Fin f.arity, cols i ∈ R := fun i ↦
        ⟨(projOp A f.arity i).toFun, hC₁.2 (projOp_mem_projections A f.arity i), rfl⟩
      rcases hf ⟨m, R, T⟩ ⟨hc_inv, hR_inv, hT_inv⟩ cols hcolsR with ⟨g, hgC, hgf⟩
      refine ⟨g, hClonoid.2 hgC, fun a ha ↦ ?_⟩
      rcases hr_surj a ha with ⟨j, rfl⟩
      exact (congrFun hgf j).symm
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      by_cases hC : C.Nonempty
      · rcases exists_nary_mem_of_isMinion_of_nonempty
          (hClonoid.isMinion hC₁) hC f.arity with ⟨g, hgC⟩
        exact ⟨g, hgC, fun _ ha ↦ False.elim (Finset.notMem_empty _ ha)⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hC
        let c₀ : RelConstraint A B := ⟨1, Set.univ, ∅⟩
        have hc₀ : c₀ ∈ Q :=
          ⟨fun h hh ↦ False.elim (Set.notMem_empty h (hC ▸ hh)),
           fun _ _ _ _ ↦ trivial,
           fun w _ _ hcols' ↦ False.elim (Set.notMem_empty _ (hcols' ⟨0, w.arity.pos⟩))⟩
        have hA : A := Classical.arbitrary A
        exact False.elim (Set.notMem_empty _
          (hf c₀ hc₀ (fun _ _ ↦ hA) (fun _ ↦ trivial)))

/-- A set of functions $C \subseteq \mathcal{F}_{AB}$ on a nonempty set $A$ is definable by
relational constraints if and only if $C$ is a locally closed minion. -/
theorem isDefinableByConstraints_iff_isLocallyClosed_isMinion {A B : Type*}
    [Nonempty A] {C : Set (MultiFunc A B)} :
    IsDefinableByConstraints C ↔ IsLocallyClosed C ∧ IsMinion C := by
  have h := isDefinableByCloneConstraints_iff_isLocallyClosed_isClonoid
    (isClone_projections A) (isClone_projections B) (C := C)
  rw [isClonoid_projections_iff_isMinion] at h
  refine Iff.trans ?_ h
  simp [IsDefinableByConstraints, IsDefinableByCloneConstraints,
    cloneConstraints_projections_eq_univ]

/-! ### Section 2: Relational constraint closures and Theorem 2 -/

/-- The unary empty relational constraint
$(\varnothing, \varnothing) \in \mathcal{R}_{AB}^{(1)}$. -/
def emptyConstraint (A B : Type*) : RelConstraint A B :=
  ⟨1, ∅, ∅⟩

/-- The binary equality relational constraint $(=_A, =_B) \in \mathcal{R}_{AB}^{(2)}$. -/
def eqConstraint (A B : Type*) : RelConstraint A B :=
  ⟨2, {a | a 0 = a 1}, {b | b 0 = b 1}⟩

/-- Every multi-argument function preserves the empty constraint. -/
theorem preserves_emptyConstraint {A B : Type*} (f : MultiFunc A B) :
    Preserves f (emptyConstraint A B) :=
  fun _ hcols ↦ False.elim (Set.notMem_empty _ (hcols ⟨0, f.arity.pos⟩))

/-- Every multi-argument function preserves the binary equality constraint. -/
theorem preserves_eqConstraint {A B : Type*} (f : MultiFunc A B) :
    Preserves f (eqConstraint A B) :=
  fun _ hcols ↦ congrArg f.toFun (funext hcols)

/-- The empty constraint belongs to $\mathrm{Inv}\ \mathcal{F}$ for every set of functions
$\mathcal{F} \subseteq \mathcal{F}_{AB}$. -/
theorem emptyConstraint_mem_inv {A B : Type*} (F : Set (MultiFunc A B)) :
    emptyConstraint A B ∈ inv F :=
  fun f _ ↦ preserves_emptyConstraint f

/-- The binary equality constraint belongs to $\mathrm{Inv}\ \mathcal{F}$ for every set of
functions $\mathcal{F} \subseteq \mathcal{F}_{AB}$. -/
theorem eqConstraint_mem_inv {A B : Type*} (F : Set (MultiFunc A B)) :
    eqConstraint A B ∈ inv F :=
  fun f _ ↦ preserves_eqConstraint f

/-- The empty constraint is a $(C_1, C_2)$-constraint for any sets of operations $C_1$ and
$C_2$. -/
theorem emptyConstraint_mem_cloneConstraints {A B : Type*} (C₁ : Set (MultiOp A))
    (C₂ : Set (MultiOp B)) :
    emptyConstraint A B ∈ cloneConstraints C₁ C₂ :=
  ⟨fun f _ ↦ preserves_emptyConstraint f, fun f _ ↦ preserves_emptyConstraint f⟩

/-- The binary equality constraint is a $(C_1, C_2)$-constraint for any sets of operations $C_1$
and $C_2$. -/
theorem eqConstraint_mem_cloneConstraints {A B : Type*} (C₁ : Set (MultiOp A))
    (C₂ : Set (MultiOp B)) :
    eqConstraint A B ∈ cloneConstraints C₁ C₂ :=
  ⟨fun f _ ↦ preserves_eqConstraint f, fun f _ ↦ preserves_eqConstraint f⟩

/-- A constraint $c' = (R', S')$ is a relaxation of $c = (R, S)$ if they have the same arity,
$R' \subseteq R$, and $S \subseteq S'$. -/
def IsRelaxation {A B : Type*} (c' c : RelConstraint A B) : Prop :=
  ∃ h : c'.arity = c.arity,
    (∀ a ∈ c'.antecedent, a ∘ Fin.cast (congrArg PNat.val h.symm) ∈ c.antecedent) ∧
    (∀ b ∈ c.consequent, b ∘ Fin.cast (congrArg PNat.val h) ∈ c'.consequent)

/-- Characterization of `IsRelaxation` for constraints of judgmentally equal arity $m$. -/
@[simp]
theorem isRelaxation_mk_iff {A B : Type*} {m : ℕ+} {R' R : Rel A m} {S' S : Rel B m} :
    IsRelaxation (⟨m, R', S'⟩ : RelConstraint A B) ⟨m, R, S⟩ ↔ R' ⊆ R ∧ S ⊆ S' := by
  constructor
  · rintro ⟨_, hR, hS⟩
    exact ⟨fun a ha ↦ hR a ha, fun b hb ↦ hS b hb⟩
  · rintro ⟨hR, hS⟩
    exact ⟨rfl, fun a ha ↦ hR ha, fun b hb ↦ hS hb⟩

/-- The relaxation relation on relational constraints is reflexive. -/
theorem IsRelaxation.refl {A B : Type*} (c : RelConstraint A B) : IsRelaxation c c :=
  ⟨rfl, fun _ ha ↦ ha, fun _ hb ↦ hb⟩

/-- The relaxation relation on relational constraints is transitive. -/
theorem IsRelaxation.trans {A B : Type*} {c₁ c₂ c₃ : RelConstraint A B}
    (h₁₂ : IsRelaxation c₁ c₂) (h₂₃ : IsRelaxation c₂ c₃) :
    IsRelaxation c₁ c₃ := by
  rcases c₁ with ⟨m₁, R₁, S₁⟩
  rcases c₂ with ⟨m₂, R₂, S₂⟩
  rcases c₃ with ⟨m₃, R₃, S₃⟩
  rcases h₁₂ with ⟨h1, hR1, hS1⟩
  rcases h₂₃ with ⟨h2, hR2, hS2⟩
  change m₁ = m₂ at h1
  change m₂ = m₃ at h2
  subst h1
  subst h2
  exact ⟨rfl, fun a ha ↦ hR2 _ (hR1 a ha), fun b hb ↦ hS1 _ (hS2 b hb)⟩

/-- If a function $f$ preserves a constraint $c$ and $c'$ is a relaxation of $c$, then $f$
preserves $c'$. -/
theorem Preserves.of_isRelaxation {A B : Type*} {f : MultiFunc A B}
    {c' c : RelConstraint A B} (hf : Preserves f c) (hrel : IsRelaxation c' c) :
    Preserves f c' := by
  rcases c' with ⟨m', R', S'⟩
  rcases c with ⟨m, R, S⟩
  rcases hrel with ⟨h, hR, hS⟩
  change m' = m at h
  subst h
  intro cols hcols
  exact hS _ (hf cols (fun i ↦ hR _ (hcols i)))

/-- A set of relational constraints $\mathcal{Q} \subseteq \mathcal{R}_{AB}$ is closed under
relaxations if every relaxation of a member of $\mathcal{Q}$ belongs to $\mathcal{Q}$. -/
def IsClosedUnderRelaxations {A B : Type*} (Q : Set (RelConstraint A B)) : Prop :=
  ∀ ⦃c c' : RelConstraint A B⦄, c ∈ Q → IsRelaxation c' c → c' ∈ Q

/-- For any set of functions $\mathcal{F} \subseteq \mathcal{F}_{AB}$, the invariant constraint set
$\mathrm{Inv}\ \mathcal{F}$ is closed under relaxations. -/
theorem isClosedUnderRelaxations_inv {A B : Type*} (F : Set (MultiFunc A B)) :
    IsClosedUnderRelaxations (inv F) :=
  fun _ _ hc hrel f hf ↦ (hc f hf).of_isRelaxation hrel

/-- The closure of a constraint set $\mathcal{Q} \subseteq \mathcal{R}_{AB}$ under relaxations. -/
def relaxationClosure {A B : Type*} (Q : Set (RelConstraint A B)) : Set (RelConstraint A B) :=
  {c' | ∃ c ∈ Q, IsRelaxation c' c}

/-- Every constraint set $\mathcal{Q}$ is contained in its relaxation closure. -/
theorem subset_relaxationClosure {A B : Type*} (Q : Set (RelConstraint A B)) :
    Q ⊆ relaxationClosure Q :=
  fun c hc ↦ ⟨c, hc, IsRelaxation.refl c⟩

/-- The relaxation closure of any constraint set $\mathcal{Q}$ is closed under relaxations. -/
theorem isClosedUnderRelaxations_relaxationClosure {A B : Type*}
    (Q : Set (RelConstraint A B)) :
    IsClosedUnderRelaxations (relaxationClosure Q) := by
  rintro c c' ⟨c₀, hc₀, hrel₀⟩ hrel
  exact ⟨c₀, hc₀, hrel.trans hrel₀⟩

/-- A relational constraint $c \in \mathcal{R}_{AB}$ is a conjunctive minor of a set of constraints
$\mathcal{Q} \subseteq \mathcal{R}_{AB}$ if its antecedent and consequent are obtained by applying
the same positive primitive (existential nonempty conjunctive) definition scheme to a nonempty
family of constraints in $\mathcal{Q}$. -/
def IsConjunctiveMinor {A : Type u} {B : Type v} (Q : Set (RelConstraint A B))
    (c : RelConstraint A B) : Prop :=
  ∃ (X : Type (max u v)) (ι : Type (max u v)) (_ : Nonempty ι) (d : ι → RelConstraint A B)
    (σ : ∀ i, Fin (d i).arity → X) (τ : Fin c.arity → X),
    (∀ i, d i ∈ Q) ∧
    c.antecedent = {a | ∃ α : X → A, a = α ∘ τ ∧ ∀ i, α ∘ σ i ∈ (d i).antecedent} ∧
    c.consequent = {b | ∃ β : X → B, b = β ∘ τ ∧ ∀ i, β ∘ σ i ∈ (d i).consequent}

/-- A set of relational constraints $\mathcal{Q} \subseteq \mathcal{R}_{AB}$ is closed under
conjunctive minors if every conjunctive minor of $\mathcal{Q}$ belongs to $\mathcal{Q}$. -/
def IsClosedUnderConjunctiveMinors {A : Type u} {B : Type v}
    (Q : Set (RelConstraint A B)) : Prop :=
  ∀ ⦃c : RelConstraint A B⦄, IsConjunctiveMinor Q c → c ∈ Q

/-- If a function $f$ preserves every constraint in $\mathcal{Q}$, then $f$ preserves every
conjunctive minor of $\mathcal{Q}$. -/
theorem Preserves.of_isConjunctiveMinor {A : Type u} {B : Type v} {f : MultiFunc A B}
    {Q : Set (RelConstraint A B)} {c : RelConstraint A B}
    (hcm : IsConjunctiveMinor Q c) (hf : ∀ d ∈ Q, Preserves f d) :
    Preserves f c := by
  rcases hcm with ⟨X, ι, _, d, σ, τ, hd, hR, hS⟩
  intro cols hcols
  have hcols' : ∀ l : Fin f.arity,
      ∃ α : X → A, cols l = α ∘ τ ∧ ∀ i, α ∘ σ i ∈ (d i).antecedent := by
    intro l
    have hl := hcols l
    rw [hR] at hl
    exact hl
  choose α hα_eq hα_mem using hcols'
  rw [hS]
  refine ⟨fun x ↦ f.toFun (fun l ↦ α l x), ?_, fun i ↦ ?_⟩
  · funext j
    change f.toFun (fun l ↦ cols l j) = f.toFun (fun l ↦ α l (τ j))
    congr 1
    funext l
    exact congrFun (hα_eq l) j
  · exact hf (d i) (hd i) (fun l j ↦ α l (σ i j)) (fun l ↦ hα_mem l i)

/-- For any set of functions $\mathcal{F} \subseteq \mathcal{F}_{AB}$, the invariant constraint set
$\mathrm{Inv}\ \mathcal{F}$ is closed under conjunctive minors. -/
theorem isClosedUnderConjunctiveMinors_inv {A : Type u} {B : Type v}
    (F : Set (MultiFunc A B)) :
    IsClosedUnderConjunctiveMinors (inv F) :=
  fun _ hcm f hf ↦ Preserves.of_isConjunctiveMinor hcm (fun _ hd ↦ hd f hf)

/-- For any sets of operations $C_1 \subseteq \mathcal{O}_A$ and $C_2 \subseteq \mathcal{O}_B$, the
set $\mathcal{R}_{AB}^{(C_1, C_2)}$ of $(C_1, C_2)$-constraints is closed under conjunctive
minors. -/
theorem isClosedUnderConjunctiveMinors_cloneConstraints {A : Type u} {B : Type v}
    (C₁ : Set (MultiOp A)) (C₂ : Set (MultiOp B)) :
    IsClosedUnderConjunctiveMinors (cloneConstraints C₁ C₂) := by
  rintro c ⟨X, ι, _, d, σ, τ, hd, hR, hS⟩
  refine ⟨fun u hu cols hcols ↦ ?_, fun v hv cols hcols ↦ ?_⟩
  · have hcols' : ∀ l : Fin u.arity,
        ∃ α : X → A, cols l = α ∘ τ ∧ ∀ i, α ∘ σ i ∈ (d i).antecedent := by
      intro l
      have hl : cols l ∈ c.antecedent := hcols l
      rw [hR] at hl
      exact hl
    choose α hα_eq hα_mem using hcols'
    change evalMatrix u.toFun cols ∈ c.antecedent
    rw [hR]
    refine ⟨fun x ↦ u.toFun (fun l ↦ α l x), ?_, fun i ↦ ?_⟩
    · funext j
      change u.toFun (fun l ↦ cols l j) = u.toFun (fun l ↦ α l (τ j))
      congr 1
      funext l
      exact congrFun (hα_eq l) j
    · exact (hd i).1 u hu (fun l j ↦ α l (σ i j)) (fun l ↦ hα_mem l i)
  · have hcols' : ∀ l : Fin v.arity,
        ∃ β : X → B, cols l = β ∘ τ ∧ ∀ i, β ∘ σ i ∈ (d i).consequent := by
      intro l
      have hl : cols l ∈ c.consequent := hcols l
      rw [hS] at hl
      exact hl
    choose β hβ_eq hβ_mem using hcols'
    change evalMatrix v.toFun cols ∈ c.consequent
    rw [hS]
    refine ⟨fun x ↦ v.toFun (fun l ↦ β l x), ?_, fun i ↦ ?_⟩
    · funext j
      change v.toFun (fun l ↦ cols l j) = v.toFun (fun l ↦ β l (τ j))
      congr 1
      funext l
      exact congrFun (hβ_eq l) j
    · exact (hd i).2 v hv (fun l j ↦ β l (σ i j)) (fun l ↦ hβ_mem l i)

/-- If a constraint set $\mathcal{Q}_0$ is closed under conjunctive minors, then its relaxation
closure is also closed under conjunctive minors. -/
theorem isClosedUnderConjunctiveMinors_relaxationClosure {A : Type u} {B : Type v}
    {Q₀ : Set (RelConstraint A B)} (hQ₀ : IsClosedUnderConjunctiveMinors Q₀) :
    IsClosedUnderConjunctiveMinors (relaxationClosure Q₀) := by
  rintro c ⟨X, ι, hι, d, σ, τ, hd, hR, hS⟩
  choose d₀ hd₀ hrel using hd
  have hrel' : ∀ i : ι, ∃ h : (d i).arity = (d₀ i).arity,
      (∀ a ∈ (d i).antecedent,
        a ∘ Fin.cast (congrArg PNat.val h.symm) ∈ (d₀ i).antecedent) ∧
      (∀ b ∈ (d₀ i).consequent,
        b ∘ Fin.cast (congrArg PNat.val h) ∈ (d i).consequent) := hrel
  choose h_ar h_ant h_con using hrel'
  let σ₀ : ∀ i : ι, Fin (d₀ i).arity → X :=
    fun i ↦ σ i ∘ Fin.cast (congrArg PNat.val (h_ar i).symm)
  let R₀ : Rel A c.arity :=
    {a | ∃ α : X → A, a = α ∘ τ ∧ ∀ i, α ∘ σ₀ i ∈ (d₀ i).antecedent}
  let S₀ : Rel B c.arity :=
    {b | ∃ β : X → B, b = β ∘ τ ∧ ∀ i, β ∘ σ₀ i ∈ (d₀ i).consequent}
  have hc₀ : (⟨c.arity, R₀, S₀⟩ : RelConstraint A B) ∈ Q₀ :=
    hQ₀ ⟨X, ι, hι, d₀, σ₀, τ, hd₀, rfl, rfl⟩
  refine ⟨⟨c.arity, R₀, S₀⟩, hc₀, rfl, ?_, ?_⟩
  · intro a ha
    rw [hR] at ha
    rcases ha with ⟨α, hα, hα_ant⟩
    exact ⟨α, hα, fun i ↦ h_ant i (α ∘ σ i) (hα_ant i)⟩
  · intro b hb
    rcases hb with ⟨β, hβ, hβ_con⟩
    rw [hS]
    refine ⟨β, hβ, fun i ↦ ?_⟩
    have hcon := h_con i (β ∘ σ₀ i) (hβ_con i)
    have h_eq : (β ∘ σ₀ i) ∘ Fin.cast (congrArg PNat.val (h_ar i)) = β ∘ σ i := by
      funext j
      rfl
    rw [h_eq] at hcon
    exact hcon

/-- A relational constraint $c \in \mathcal{R}_{AB}$ has antecedent of size at most
$n \in \mathbb{N}_+$ if $c.\mathrm{antecedent}$ is contained in a `Finset` of cardinality at most
$n$. -/
def HasAntecedentCardLe {A B : Type*} (n : ℕ+) (c : RelConstraint A B) : Prop :=
  ∃ S : Finset (Fin c.arity → A), S.card ≤ (n : ℕ) ∧
    c.antecedent ⊆ (S : Set (Fin c.arity → A))

/-- A set of relational constraints $\mathcal{Q} \subseteq \mathcal{R}_{AB}$ is $n$-locally closed
if a constraint $c \in \mathcal{R}_{AB}$ belongs to $\mathcal{Q}$ whenever every relaxation $c'$ of
$c$ whose antecedent has size at most $n$ belongs to $\mathcal{Q}$. -/
def IsNLocallyClosedConstraintSet {A B : Type*} (n : ℕ+)
    (Q : Set (RelConstraint A B)) : Prop :=
  ∀ c : RelConstraint A B,
    (∀ c' : RelConstraint A B, IsRelaxation c' c → HasAntecedentCardLe n c' → c' ∈ Q) →
    c ∈ Q

/-- A set of relational constraints $\mathcal{Q} \subseteq \mathcal{R}_{AB}$ is locally closed if a
constraint $c \in \mathcal{R}_{AB}$ belongs to $\mathcal{Q}$ whenever for every
$n \in \mathbb{N}_+$ and every relaxation $c'$ of $c$ whose antecedent has size at most $n$, we
have $c' \in \mathcal{Q}$. -/
def IsLocallyClosedConstraintSet {A B : Type*} (Q : Set (RelConstraint A B)) : Prop :=
  ∀ c : RelConstraint A B,
    (∀ (n : ℕ+) (c' : RelConstraint A B),
      IsRelaxation c' c → HasAntecedentCardLe n c' → c' ∈ Q) →
    c ∈ Q

/-- Every $n$-locally closed set of relational constraints is locally closed. -/
theorem IsNLocallyClosedConstraintSet.isLocallyClosedConstraintSet {A B : Type*} {n : ℕ+}
    {Q : Set (RelConstraint A B)} (hQ : IsNLocallyClosedConstraintSet n Q) :
    IsLocallyClosedConstraintSet Q :=
  fun c hc ↦ hQ c (fun c' hrel hcard ↦ hc n c' hrel hcard)

/-- A set of relational constraints $\mathcal{Q} \subseteq \mathcal{R}_{AB}$ is definable by
functions if $\mathcal{Q} = \mathrm{Inv}\ \mathcal{C}$ for some
$\mathcal{C} \subseteq \mathcal{F}_{AB}$. -/
def IsDefinableByFunctions {A B : Type*} (Q : Set (RelConstraint A B)) : Prop :=
  ∃ C : Set (MultiFunc A B), Q = inv C

/-- A set of relational constraints $\mathcal{Q} \subseteq \mathcal{R}_{AB}$ is definable by
$n$-ary functions if $\mathcal{Q} = \mathrm{Inv}\ \mathcal{C}$ for some
$\mathcal{C} \subseteq \mathcal{F}_{AB}^{(n)}$. -/
def IsDefinableByNaryFunctions {A B : Type*} (n : ℕ+) (Q : Set (RelConstraint A B)) : Prop :=
  ∃ C : Set (MultiFunc A B), (∀ f ∈ C, f.arity = n) ∧ Q = inv C

/-- Key conjunctive-minor separation lemma: if $\mathcal{Q}$ contains the empty and binary equality
constraints and is closed under relaxations and conjunctive minors, then every constraint $c'$ with
antecedent of size at most $n$ that is preserved by all $n$-ary polymorphisms of $\mathcal{Q}$
belongs to $\mathcal{Q}$. -/
private theorem mem_of_mem_inv_nary_pol_of_hasAntecedentCardLe {A : Type u} {B : Type v}
    (n : ℕ+) {Q : Set (RelConstraint A B)}
    (hEmpty : emptyConstraint A B ∈ Q)
    (hEq : eqConstraint A B ∈ Q)
    (hRel : IsClosedUnderRelaxations Q)
    (hCM : IsClosedUnderConjunctiveMinors Q)
    {c' : RelConstraint A B}
    (hc' : c' ∈ inv {f ∈ pol Q | f.arity = n})
    (hcard : HasAntecedentCardLe n c') :
    c' ∈ Q := by
  rcases c' with ⟨m, R', S'⟩
  rcases hcard with ⟨S, hScard, hR'S⟩
  by_cases hR' : R'.Nonempty
  · classical
    let S₀ : Finset (Fin m → A) := S.filter (· ∈ R')
    have hS₀_nonempty : S₀.Nonempty := by
      rcases hR' with ⟨a₀, ha₀⟩
      exact ⟨a₀, Finset.mem_filter.mpr ⟨hR'S ha₀, ha₀⟩⟩
    have hS₀_card : S₀.card ≤ (n : ℕ) :=
      le_trans (Finset.card_filter_le S _) hScard
    rcases exists_fin_surj_of_card_le hS₀_nonempty n hS₀_card with ⟨cols, hcols_mem, hcols_surj⟩
    have hcols_R' : ∀ r : Fin n, cols r ∈ R' :=
      fun r ↦ (Finset.mem_filter.mp (hcols_mem r)).2
    have hR'_surj : ∀ a ∈ R', ∃ r : Fin n, cols r = a :=
      fun a ha ↦ hcols_surj a (Finset.mem_filter.mpr ⟨hR'S ha, ha⟩)
    let X : Type (max u v) := ULift.{max u v} (Fin n → A)
    let ι : Type (max u v) :=
      {p : Σ d : RelConstraint A B, (Fin n → Fin d.arity → A) //
        p.1 ∈ Q ∧ ∀ r : Fin n, p.2 r ∈ p.1.antecedent}
    have hι : Nonempty ι :=
      ⟨⟨⟨eqConstraint A B, fun r _ ↦ cols r ⟨0, m.pos⟩⟩, hEq, fun _ ↦ rfl⟩⟩
    let d : ι → RelConstraint A B := fun i ↦ i.1.1
    let σ : ∀ i : ι, Fin (d i).arity → X :=
      fun i j ↦ ULift.up (fun r : Fin n ↦ i.1.2 r j)
    let τ : Fin m → X := fun j ↦ ULift.up (fun r : Fin n ↦ cols r j)
    let R_star : Rel A m :=
      {a | ∃ α : X → A, a = α ∘ τ ∧ ∀ i : ι, α ∘ σ i ∈ (d i).antecedent}
    let S_star : Rel B m :=
      {b | ∃ β : X → B, b = β ∘ τ ∧ ∀ i : ι, β ∘ σ i ∈ (d i).consequent}
    have hc_star : (⟨m, R_star, S_star⟩ : RelConstraint A B) ∈ Q :=
      hCM ⟨X, ι, hι, d, σ, τ, fun i ↦ i.2.1, rfl, rfl⟩
    refine hRel hc_star (isRelaxation_mk_iff.mpr ⟨?_, ?_⟩)
    · intro a ha
      rcases hR'_surj a ha with ⟨r, rfl⟩
      refine ⟨fun x ↦ x.down r, rfl, fun i ↦ i.2.2 r⟩
    · rintro b ⟨β, rfl, hβ⟩
      let g : (Fin n → A) → B := fun x ↦ β (ULift.up x)
      have hg_pol : (⟨n, g⟩ : MultiFunc A B) ∈ pol Q := by
        intro d₀ hd₀ u hu
        exact hβ ⟨⟨d₀, u⟩, hd₀, hu⟩
      exact hc' ⟨n, g⟩ ⟨hg_pol, rfl⟩ cols hcols_R'
  · rw [Set.not_nonempty_iff_eq_empty] at hR'
    subst hR'
    let X : Type (max u v) := PUnit.{max u v + 1}
    let ι : Type (max u v) := PUnit.{max u v + 1}
    have hempty_m : (⟨m, ∅, ∅⟩ : RelConstraint A B) ∈ Q := by
      refine hCM ⟨X, ι, ⟨PUnit.unit⟩, fun _ ↦ emptyConstraint A B, fun _ _ ↦ PUnit.unit,
        fun _ ↦ PUnit.unit, fun _ ↦ hEmpty, ?_, ?_⟩
      · ext a
        exact ⟨fun h ↦ False.elim (Set.notMem_empty a h),
          fun ⟨_, _, h⟩ ↦ False.elim (h PUnit.unit)⟩
      · ext b
        exact ⟨fun h ↦ False.elim (Set.notMem_empty b h),
          fun ⟨_, _, h⟩ ↦ False.elim (h PUnit.unit)⟩
    exact hRel hempty_m (isRelaxation_mk_iff.mpr ⟨Set.Subset.rfl, Set.empty_subset _⟩)

/-- A set of relational constraints $\mathcal{Q} \subseteq \mathcal{R}_{AB}$ is definable by a
set of $n$-ary functions if and only if $\mathcal{Q}$ is $n$-locally closed, contains the empty and
binary equality constraints, and is closed under relaxations and conjunctive minors. -/
theorem isDefinableByNaryFunctions_iff {A : Type u} {B : Type v}
    (n : ℕ+) {Q : Set (RelConstraint A B)} :
    IsDefinableByNaryFunctions n Q ↔
      IsNLocallyClosedConstraintSet n Q ∧
      emptyConstraint A B ∈ Q ∧
      eqConstraint A B ∈ Q ∧
      IsClosedUnderRelaxations Q ∧
      IsClosedUnderConjunctiveMinors Q := by
  constructor
  · rintro ⟨C, hC_ar, rfl⟩
    refine ⟨?_, emptyConstraint_mem_inv C, eqConstraint_mem_inv C,
      isClosedUnderRelaxations_inv C, isClosedUnderConjunctiveMinors_inv C⟩
    intro c hc f hf cols hcols
    classical
    let c' : RelConstraint A B := ⟨c.arity, Set.range cols, c.consequent⟩
    have hrel : IsRelaxation c' c :=
      ⟨rfl, by rintro _ ⟨i, rfl⟩; exact hcols i, fun _ hb ↦ hb⟩
    have hcard : HasAntecedentCardLe n c' := by
      refine ⟨Finset.univ.image cols, ?_, ?_⟩
      · calc
          (Finset.univ.image cols).card ≤ (Finset.univ : Finset (Fin f.arity)).card :=
            Finset.card_image_le
          _ = (f.arity : ℕ) := Finset.card_fin _
          _ ≤ (n : ℕ) := le_of_eq (congrArg PNat.val (hC_ar f hf))
      · rintro _ ⟨i, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem cols (Finset.mem_univ i))
    exact hc c' hrel hcard f hf cols (fun i ↦ ⟨i, rfl⟩)
  · intro h
    let C : Set (MultiFunc A B) := {f ∈ pol Q | f.arity = n}
    refine ⟨C, fun _ hf ↦ hf.2, Set.Subset.antisymm (fun c hc f hf ↦ hf.1 c hc) ?_⟩
    intro c hc
    apply h.1 c
    intro c' hrel hcard
    exact mem_of_mem_inv_nary_pol_of_hasAntecedentCardLe n h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
      (isClosedUnderRelaxations_inv C hc hrel) hcard

/-- A set of relational constraints $\mathcal{Q} \subseteq \mathcal{R}_{AB}$ is definable by some
set of functions $\mathcal{C} \subseteq \mathcal{F}_{AB}$ if and only if $\mathcal{Q}$ is locally
closed, contains the empty and binary equality constraints, and is closed under relaxations and
conjunctive minors. -/
theorem isDefinableByFunctions_iff {A : Type u} {B : Type v}
    {Q : Set (RelConstraint A B)} :
    IsDefinableByFunctions Q ↔
      IsLocallyClosedConstraintSet Q ∧
      emptyConstraint A B ∈ Q ∧
      eqConstraint A B ∈ Q ∧
      IsClosedUnderRelaxations Q ∧
      IsClosedUnderConjunctiveMinors Q := by
  constructor
  · rintro ⟨C, rfl⟩
    refine ⟨?_, emptyConstraint_mem_inv C, eqConstraint_mem_inv C,
      isClosedUnderRelaxations_inv C, isClosedUnderConjunctiveMinors_inv C⟩
    intro c hc f hf cols hcols
    classical
    let c' : RelConstraint A B := ⟨c.arity, Set.range cols, c.consequent⟩
    have hrel : IsRelaxation c' c :=
      ⟨rfl, by rintro _ ⟨i, rfl⟩; exact hcols i, fun _ hb ↦ hb⟩
    have hcard : HasAntecedentCardLe f.arity c' := by
      refine ⟨Finset.univ.image cols, ?_, ?_⟩
      · calc
          (Finset.univ.image cols).card ≤ (Finset.univ : Finset (Fin f.arity)).card :=
            Finset.card_image_le
          _ = (f.arity : ℕ) := Finset.card_fin _
      · rintro _ ⟨i, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem cols (Finset.mem_univ i))
    exact hc f.arity c' hrel hcard f hf cols (fun i ↦ ⟨i, rfl⟩)
  · intro h
    refine ⟨pol Q, Set.Subset.antisymm (subset_inv_pol Q) ?_⟩
    intro c hc
    apply h.1 c
    intro n c' hrel hcard
    have hc' : c' ∈ inv {f ∈ pol Q | f.arity = n} :=
      fun f hf ↦ (hc f hf.1).of_isRelaxation hrel
    exact mem_of_mem_inv_nary_pol_of_hasAntecedentCardLe n h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
      hc' hcard

end Papers.arxiv_2205_04593
