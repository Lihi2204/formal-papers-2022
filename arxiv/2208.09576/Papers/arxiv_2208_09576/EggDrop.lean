module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harold R. Parks, Dean C. Wills, "Two eggs
   any style -- generalizing egg-drop experiments", arXiv:2208.09576,
   https://arxiv.org/abs/2208.09576, DOI: https://doi.org/10.2478/rmm-2025-0001. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09576.Theory

/-!
# Egg-Drop Variations, Solution Ranges, and Non-Redundancy Normalization

Formalization of Section 2 (part II: egg-drop transition rules, Proposition 2.8, Definition 2.9
solution ranges with Observations (1)--(3), Proposition 2.10, Algorithm 2.11, and the Section 3
Knuth-shape optimality bridge) of Harold R. Parks and Dean C. Wills, "Two eggs any style --
generalizing egg-drop experiments" (`arXiv:2208.09576v1`), in Lean with standard axioms.

## Main declarations

- `EggRule`, `EggDropProblem`, `EggDropProblem.toDecisionProblem`, `ValidEggShape`,
  `ValidEggSupply`, `EggDropProblem.ValidSupply`, `ValidAlong`, `ValidEggSupplyAlong`,
  `EggDropProblem.ValidSupplyAlong`: egg-drop problem specifications, state dynamics, and
  egg-supply validity along paths and trees.
- `isNormalProblem_eggDropProblem`, `isNormalProblem_standard`, `isNormalProblem_replacement`,
  `isNormalProblem_bonus`, `isNormalProblem_constLossGain`: Proposition 2.8.
- `accessibleSolutions`, `accessibleLeafLabels`, `solutionRangeMin`, `solutionRangeMax`,
  `accessibleSolutions_eq_Icc`, `solutionRange_root`, `solutionRangeMin_eq`,
  `solutionRangeMax_eq`, `figEightTwo_solutionRange_right`,
  `figEightTwo_solutionRange_left_right`: Definition 2.9, Observations (1)--(3), and Figure 1
  solution-range witnesses.
- `makeNonRedundant`, `algNonRedundantBF`, `algNonRedundantBF_eq_makeNonRedundant`,
  `makeNonRedundant_correct`, `makeNonRedundant_eggDrop`, `exists_knuthShape_of_solves_eggDrop`,
  `redundantEggTree`: Proposition 2.10, Algorithm 2.11 (`Non-Redundancy`), optimality bridge to
  tree shapes, and a non-trivial redundancy-elimination witness.

## Source correspondence

- Proposition 2.8 (`\label{prop.normal}`): `isNormalProblem_eggDropProblem`,
  `isNormalProblem_standard`, `isNormalProblem_replacement`, `isNormalProblem_bonus`,
  `isNormalProblem_constLossGain`.
- Definition 2.9 (`\label{solution.range}`) and Observations (1)--(3): `accessibleSolutions`,
  `accessibleLeafLabels`, `solutionRangeMin`, `solutionRangeMax`, `accessibleSolutions_eq_Icc`,
  `solutionRange_root`, `solutionRangeMin_eq`, `solutionRangeMax_eq`,
  `figEightTwo_solutionRange_right`, `figEightTwo_solutionRange_left_right`.
- Proposition 2.10 (`\label{normal-non}`) and Algorithm 2.11 (`Non-Redundancy`):
  `makeNonRedundant`, `algNonRedundantBF`, `algNonRedundantBF_eq_makeNonRedundant`,
  `makeNonRedundant_correct`, `makeNonRedundant_eggDrop`, `makeNonRedundant_solvesProblem`,
  `makeNonRedundant_isNonRedundant`, `makeNonRedundant_validEggSupply`,
  `makeNonRedundant_dropsUsed_le`, `redundantEggTree_makeNonRedundant_height_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2208_09576

/-! ### Section 5: Egg-Drop Variations, Normality, and Solution Range -/

/-- Egg-supply transition rules for egg-drop experiments. -/
inductive EggRule : Type
  | standard | replacement | bonus | constLossGain (loss gain : ℕ)
  deriving DecidableEq, Repr

/-- Number of eggs remaining after a drop from initial supply `k` and current supply `e`. -/
def EggRule.nextEggs (rule : EggRule) (k e : ℕ) : Bool → ℕ
  | false => match rule with | .constLossGain loss _ => e - loss | _ => e - 1
  | true => match rule with
      | .standard => e | .replacement => k | .bonus => e + 1 | .constLossGain _ gain => e + gain

@[simp, grind =] theorem EggRule.nextEggs_standard_false (k e : ℕ) :
    EggRule.standard.nextEggs k e false = e - 1 := rfl
@[simp, grind =] theorem EggRule.nextEggs_standard_true (k e : ℕ) :
    EggRule.standard.nextEggs k e true = e := rfl
@[simp, grind =] theorem EggRule.nextEggs_replacement_false (k e : ℕ) :
    EggRule.replacement.nextEggs k e false = e - 1 := rfl
@[simp, grind =] theorem EggRule.nextEggs_replacement_true (k e : ℕ) :
    EggRule.replacement.nextEggs k e true = k := rfl
@[simp, grind =] theorem EggRule.nextEggs_bonus_false (k e : ℕ) :
    EggRule.bonus.nextEggs k e false = e - 1 := rfl
@[simp, grind =] theorem EggRule.nextEggs_bonus_true (k e : ℕ) :
    EggRule.bonus.nextEggs k e true = e + 1 := rfl
@[simp, grind =] theorem EggRule.nextEggs_constLossGain_false (loss gain k e : ℕ) :
    (EggRule.constLossGain loss gain).nextEggs k e false = e - loss := rfl
@[simp, grind =] theorem EggRule.nextEggs_constLossGain_true (loss gain k e : ℕ) :
    (EggRule.constLossGain loss gain).nextEggs k e true = e + gain := rfl

/-- An egg-drop problem specification: transition rule, initial egg supply, and building
height. -/
structure EggDropProblem : Type where
  /-- Egg-supply transition rule (`standard`, `replacement`, `bonus`, or `constLossGain`). -/
  rule : EggRule
  /-- Initial number of eggs. -/
  initialEggs : ℕ
  /-- Number of floors `N` of the building (solutions range over `[0, N]`). -/
  floors : ℕ
  deriving DecidableEq, Repr

/-- Underlying binary decision problem of an egg-drop problem over `[0, E.floors]`. -/
def EggDropProblem.toDecisionProblem (E : EggDropProblem) : BinaryDecisionProblem E.floors :=
  canonicalProblem E.floors

lemma EggDropProblem.toDecisionProblem_def (E : EggDropProblem) :
    E.toDecisionProblem = canonicalProblem E.floors := rfl

/-- Proposition 2.8: every egg-drop variation defines a normal binary decision problem. -/
theorem isNormalProblem_eggDropProblem (E : EggDropProblem) :
    IsNormalProblem E.toDecisionProblem := isNormalProblem_canonicalProblem E.floors

theorem isNormalProblem_standard (k N : ℕ) :
    IsNormalProblem (EggDropProblem.mk .standard k N).toDecisionProblem :=
  isNormalProblem_eggDropProblem ⟨.standard, k, N⟩
theorem isNormalProblem_replacement (k N : ℕ) :
    IsNormalProblem (EggDropProblem.mk .replacement k N).toDecisionProblem :=
  isNormalProblem_eggDropProblem ⟨.replacement, k, N⟩
theorem isNormalProblem_bonus (k N : ℕ) :
    IsNormalProblem (EggDropProblem.mk .bonus k N).toDecisionProblem :=
  isNormalProblem_eggDropProblem ⟨.bonus, k, N⟩
theorem isNormalProblem_constLossGain (loss gain k N : ℕ) :
    IsNormalProblem (EggDropProblem.mk (.constLossGain loss gain) k N).toDecisionProblem :=
  isNormalProblem_eggDropProblem ⟨.constLossGain loss gain, k, N⟩

/-- Shape-level egg-supply validity starting from `e` eggs (with initial supply `k`). -/
def ValidEggShapeFrom (rule : EggRule) (k : ℕ) : ℕ → BinaryTree Unit → Prop
  | _, .nil => True
  | e, .node _ l r => 1 ≤ e ∧ ValidEggShapeFrom rule k (rule.nextEggs k e false) l ∧
      ValidEggShapeFrom rule k (rule.nextEggs k e true) r

@[simp, grind =] theorem validEggShapeFrom_nil (rule : EggRule) (k e : ℕ) :
    ValidEggShapeFrom rule k e .nil = True := rfl
@[simp, grind =] theorem validEggShapeFrom_node (rule : EggRule) (k e : ℕ)
    (l r : BinaryTree Unit) :
    ValidEggShapeFrom rule k e (.node () l r) =
      (1 ≤ e ∧ ValidEggShapeFrom rule k (rule.nextEggs k e false) l ∧
        ValidEggShapeFrom rule k (rule.nextEggs k e true) r) := rfl

/-- Shape-level egg-supply validity starting with `k` eggs. -/
def ValidEggShape (rule : EggRule) (k : ℕ) (S : BinaryTree Unit) : Prop :=
  ValidEggShapeFrom rule k k S

/-- Decision-tree egg-supply validity starting from `e` eggs (with initial supply `k`). -/
def ValidEggSupplyFrom (rule : EggRule) (k : ℕ) : ℕ → DecisionTree → Prop
  | _, .leaf _ => True
  | e, .branch _ l r => 1 ≤ e ∧ ValidEggSupplyFrom rule k (rule.nextEggs k e false) l ∧
      ValidEggSupplyFrom rule k (rule.nextEggs k e true) r

@[simp, grind =] theorem validEggSupplyFrom_leaf (rule : EggRule) (k e s : ℕ) :
    ValidEggSupplyFrom rule k e (.leaf s) = True := rfl
@[simp, grind =] theorem validEggSupplyFrom_branch (rule : EggRule) (k e x : ℕ)
    (l r : DecisionTree) :
    ValidEggSupplyFrom rule k e (.branch x l r) =
      (1 ≤ e ∧ ValidEggSupplyFrom rule k (rule.nextEggs k e false) l ∧
        ValidEggSupplyFrom rule k (rule.nextEggs k e true) r) := rfl

/-- Decision-tree egg-supply validity starting with `k` eggs. -/
def ValidEggSupply (rule : EggRule) (k : ℕ) (t : DecisionTree) : Prop :=
  ValidEggSupplyFrom rule k k t

/-- Decision-tree egg-supply validity for an egg-drop problem `E`. -/
def EggDropProblem.ValidSupply (E : EggDropProblem) (t : DecisionTree) : Prop :=
  ValidEggSupply E.rule E.initialEggs t

@[simp, grind =] theorem EggDropProblem.validSupply_iff (E : EggDropProblem) (t : DecisionTree) :
    E.ValidSupply t ↔ ValidEggSupply E.rule E.initialEggs t := Iff.rfl

@[simp, grind =] theorem validEggSupplyFrom_iff_shape (rule : EggRule) (k e : ℕ)
    (t : DecisionTree) : ValidEggSupplyFrom rule k e t ↔ ValidEggShapeFrom rule k e t.shape := by
  induction t generalizing e <;> simp [*]

@[simp, grind =] theorem validEggSupply_iff_shape (rule : EggRule) (k : ℕ) (t : DecisionTree) :
    ValidEggSupply rule k t ↔ ValidEggShape rule k t.shape :=
  validEggSupplyFrom_iff_shape rule k k t

theorem validEggSupplyFrom_standard_iff_maxLeftBranches_le (k e : ℕ) (t : DecisionTree) :
    ValidEggSupplyFrom .standard k e t ↔ t.maxLeftBranches ≤ e := by
  induction t generalizing e with
  | leaf _ => simp
  | branch _ l r ihl ihr =>
      simp only [validEggSupplyFrom_branch, EggRule.nextEggs_standard_false,
        EggRule.nextEggs_standard_true, FullBinTree.maxLeftBranches_branch, max_le_iff, ihl, ihr]
      omega

theorem validEggSupply_standard_iff_maxLeftBranches_le (k : ℕ) (t : DecisionTree) :
    ValidEggSupply .standard k t ↔ t.maxLeftBranches ≤ k :=
  validEggSupplyFrom_standard_iff_maxLeftBranches_le k k t

theorem figEightTwo_validEggSupply : ValidEggSupply .standard 2 figEightTwo := by
  rw [validEggSupply_standard_iff_maxLeftBranches_le, figEightTwo_maxLeftBranches]

/-- Egg-supply validity along the single execution path induced by oracle `exp`. -/
def ValidAlong (rule : EggRule) (k : ℕ) (exp : ℕ → Bool) : ℕ → DecisionTree → Prop
  | _, .leaf _ => True
  | e, .branch x l r => 1 ≤ e ∧
      if exp x then ValidAlong rule k exp (rule.nextEggs k e true) r
      else ValidAlong rule k exp (rule.nextEggs k e false) l

@[simp, grind =] theorem validAlong_leaf (rule : EggRule) (k : ℕ) (exp : ℕ → Bool) (e s : ℕ) :
    ValidAlong rule k exp e (.leaf s) = True := rfl
@[simp, grind =] theorem validAlong_branch (rule : EggRule) (k : ℕ) (exp : ℕ → Bool)
    (e x : ℕ) (l r : DecisionTree) :
    ValidAlong rule k exp e (.branch x l r) = (1 ≤ e ∧
      if exp x then ValidAlong rule k exp (rule.nextEggs k e true) r
      else ValidAlong rule k exp (rule.nextEggs k e false) l) := rfl

/-- Egg-supply validity on all reachable execution paths of `P`. -/
def ValidEggSupplyAlong {N : ℕ} (P : BinaryDecisionProblem N) (rule : EggRule) (k : ℕ)
    (t : DecisionTree) : Prop :=
  ∀ ω : P.Inst, ValidAlong rule k (P.experiment ω) k t

/-- Pathwise egg-supply validity on all reachable execution paths of an egg-drop problem `E`. -/
def EggDropProblem.ValidSupplyAlong (E : EggDropProblem) (t : DecisionTree) : Prop :=
  ValidEggSupplyAlong E.toDecisionProblem E.rule E.initialEggs t

@[simp, grind =] theorem EggDropProblem.validSupplyAlong_iff (E : EggDropProblem)
    (t : DecisionTree) :
    E.ValidSupplyAlong t ↔ ValidEggSupplyAlong E.toDecisionProblem E.rule E.initialEggs t := Iff.rfl

theorem ValidEggSupplyFrom.validAlong {rule : EggRule} {k e : ℕ} {t : DecisionTree}
    (ht : ValidEggSupplyFrom rule k e t) (exp : ℕ → Bool) : ValidAlong rule k exp e t := by
  induction t generalizing e with | leaf _ => simp | branch _ _ _ ihl ihr =>
    rcases ht with ⟨he, hl, hr⟩; refine ⟨he, ?_⟩; split_ifs <;> [exact ihr hr; exact ihl hl]

theorem ValidEggSupply.validEggSupplyAlong {N : ℕ} (P : BinaryDecisionProblem N) {rule : EggRule}
    {k : ℕ} {t : DecisionTree} (ht : ValidEggSupply rule k t) :
    ValidEggSupplyAlong P rule k t := fun ω ↦ ht.validAlong (P.experiment ω)

theorem validAlong_congr_validExperiments {N : ℕ} {t : DecisionTree} (ht : t.ValidExperiments N)
    (rule : EggRule) (k e : ℕ) {e₁ e₂ : ℕ → Bool}
    (he : ∀ x, 1 ≤ x → x ≤ N → e₁ x = e₂ x) :
    ValidAlong rule k e₁ e t ↔ ValidAlong rule k e₂ e t := by
  induction t generalizing e with | leaf _ => simp | branch x _ _ ihl ihr =>
    rcases ht with ⟨⟨h1, hN⟩, hl, hr⟩
    simp only [validAlong_branch, he x h1 hN]; split_ifs <;> simp [ihl hl, ihr hr]

/-! #### Solution Range (Definition 2.9 and Observations (1)--(3)) -/

/-- Targets `s ∈ [0, N]` realized by instances reaching node position `p` in `t`. -/
noncomputable def accessibleSolutions {N : ℕ} (P : BinaryDecisionProblem N)
    (t : DecisionTree) (p : NodePos) : Finset ℕ :=
  @Finset.filter ℕ
    (fun s ↦ ∃ ω : P.Inst, P.target ω = s ∧ t.reachesPos (P.experiment ω) p = true)
    (Classical.decPred _) (Finset.Icc 0 N)

/-- List of `(position, label)` pairs for all leaves in `t`. -/
def leafPositionsWithVal : DecisionTree → List (NodePos × ℕ)
  | .leaf s => [([], s)]
  | .branch _ l r =>
      (leafPositionsWithVal l).map (fun qs ↦ (false :: qs.1, qs.2)) ++
      (leafPositionsWithVal r).map (fun qs ↦ (true :: qs.1, qs.2))

private theorem mem_leafPositionsWithVal_iff (t : DecisionTree) (q : NodePos) (s : ℕ) :
    (q, s) ∈ leafPositionsWithVal t ↔ t.subtreeAt? q = some (.leaf s) := by
  induction t generalizing q with
  | leaf _ => cases q with | nil => simp [leafPositionsWithVal, eq_comm] | cons _ _ =>
      simp [leafPositionsWithVal]
  | branch _ l r ihl ihr => cases q with | nil => simp [leafPositionsWithVal] | cons d ps =>
      cases d with
      | false =>
          simp only [leafPositionsWithVal, List.mem_append, List.mem_map, Prod.exists,
            FullBinTree.subtreeAt?_branch_false]
          constructor
          · rintro (⟨_, _, hq, h⟩ | ⟨_, _, _, h⟩)
            · cases h; exact (ihl ps).mp hq
            · cases h
          · intro h; exact Or.inl ⟨ps, s, (ihl ps).mpr h, rfl⟩
      | true =>
          simp only [leafPositionsWithVal, List.mem_append, List.mem_map, Prod.exists,
            FullBinTree.subtreeAt?_branch_true]
          constructor
          · rintro (⟨_, _, _, h⟩ | ⟨_, _, hq, h⟩)
            · cases h
            · cases h; exact (ihr ps).mp hq
          · intro h; exact Or.inr ⟨ps, s, (ihr ps).mpr h, rfl⟩

private theorem reachesLeafPos_prefix_and_reaches (t : DecisionTree) (exp : ℕ → Bool)
    {p : NodePos} (hp : t.reachesPos exp p = true) :
    p <+: t.reachesLeafPos exp ∨ t.reachesLeafPos exp <+: p := by
  induction t generalizing p with
  | leaf _ => cases p with | nil => exact Or.inl ⟨[], rfl⟩ | cons _ _ => simp at hp
  | branch _ _ _ ihl ihr => cases p with | nil => exact Or.inl ⟨_, rfl⟩ | cons d _ => cases d with
    | false =>
        simp only [FullBinTree.reachesPos_branch_false, Bool.and_eq_true, Bool.not_eq_true'] at hp
        simp only [FullBinTree.reachesLeafPos_branch, hp.1, Bool.false_eq_true, ↓reduceIte]
        exact (ihl hp.2).imp (fun h ↦ List.cons_prefix_cons.mpr ⟨rfl, h⟩)
          (fun h ↦ List.cons_prefix_cons.mpr ⟨rfl, h⟩)
    | true =>
        simp only [FullBinTree.reachesPos_branch_true, Bool.and_eq_true] at hp
        simp only [FullBinTree.reachesLeafPos_branch, hp.1, ↓reduceIte]
        exact (ihr hp.2).imp (fun h ↦ List.cons_prefix_cons.mpr ⟨rfl, h⟩)
          (fun h ↦ List.cons_prefix_cons.mpr ⟨rfl, h⟩)

private theorem reachesPos_prefix_leaf_eq (t : DecisionTree) (exp : ℕ → Bool) {p q : NodePos}
    {s : ℕ} (hq : t.subtreeAt? q = some (.leaf s)) (hpre : p <+: q)
    (hre : t.reachesPos exp q = true) : t.reachesPos exp p = true := by
  induction t generalizing p q with
  | leaf _ => cases q with
    | nil => rcases hpre with ⟨_, h⟩; cases p with | nil => rfl | cons _ _ => simp at h
    | cons _ _ => simp at hq
  | branch _ _ _ ihl ihr => cases p with | nil => rfl | cons d _ =>
      rcases hpre with ⟨suf, hsuf⟩
      cases q with | nil => simp at hsuf | cons _ _ =>
        rcases List.cons.inj hsuf with ⟨rfl, hsuf'⟩
        cases d with
        | false =>
            simp only [FullBinTree.subtreeAt?_branch_false] at hq
            simp only [FullBinTree.reachesPos_branch_false, Bool.and_eq_true] at hre ⊢
            exact ⟨hre.1, ihl hq ⟨suf, hsuf'⟩ hre.2⟩
        | true =>
            simp only [FullBinTree.subtreeAt?_branch_true] at hq
            simp only [FullBinTree.reachesPos_branch_true, Bool.and_eq_true] at hre ⊢
            exact ⟨hre.1, ihr hq ⟨suf, hsuf'⟩ hre.2⟩

private theorem not_leaf_append_isPos (t : DecisionTree) :
    ∀ {q p d rest}, t.IsLeafPos q → t.IsPos p → q ++ d :: rest = p → False := by
  induction t with
  | leaf _ =>
      rintro q p d rest ⟨_, hq⟩ hp heq
      cases q with
      | nil => rw [← heq] at hp; exact FullBinTree.isPos_leaf_cons _ _ _ hp
      | cons _ _ => simp at hq
  | branch _ l r ihl ihr =>
      rintro q p d rest ⟨s, hq⟩ hp heq
      cases q with
      | nil => simp at hq
      | cons b qs => cases p with
        | nil => simp at heq
        | cons b' ps =>
            rcases List.cons.inj heq with ⟨rfl, heq'⟩
            cases b with
            | false =>
                exact ihl ⟨s, by simpa using hq⟩ ((FullBinTree.isPos_branch_false _ _ _ _).mp hp)
                  heq'
            | true =>
                exact ihr ⟨s, by simpa using hq⟩ ((FullBinTree.isPos_branch_true _ _ _ _).mp hp)
                  heq'

/-- Set of leaf labels in the subtree at `p` that are reachable by at least one instance. -/
noncomputable def accessibleLeafLabels {N : ℕ} (P : BinaryDecisionProblem N)
    (t : DecisionTree) (p : NodePos) : Finset ℕ :=
  @List.toFinset _ _ (@List.map (NodePos × ℕ) ℕ Prod.snd
    (@List.filter (NodePos × ℕ)
      (fun qs ↦ @decide (p <+: qs.1 ∧ ∃ ω : P.Inst, t.reachesPos (P.experiment ω) qs.1 = true)
        (Classical.propDecidable _))
      (leafPositionsWithVal t)))

theorem accessibleLeafLabels_eq_accessibleSolutions {N : ℕ} {P : BinaryDecisionProblem N}
    (hP : IsNormalProblem P) {t : DecisionTree} (hsol : SolvesProblem P t) {p : NodePos}
    (hpos : t.IsPos p) : accessibleLeafLabels P t p = accessibleSolutions P t p := by
  classical
  ext s
  simp only [accessibleLeafLabels, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.exists, accessibleSolutions, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨q, s', ⟨hq, hpre, ω, hre⟩, rfl⟩
    have hq_sub := (mem_leafPositionsWithVal_iff t q s').mp hq
    have htar : P.target ω = s' :=
      (t.eval_eq_of_reachesPos_leaf _ hq_sub hre) ▸
        ((isSolution_iff_eq_target hP ω _).mp (hsol ω)).symm
    exact ⟨⟨Nat.zero_le _, htar ▸ hP.target_le ω⟩, ω, htar,
      reachesPos_prefix_leaf_eq t (P.experiment ω) hq_sub hpre hre⟩
  · rintro ⟨⟨_, _⟩, ω, htar, hre⟩
    set q := t.reachesLeafPos (P.experiment ω)
    have hq_sub : t.subtreeAt? q = some (.leaf s) := by
      have := t.subtreeAt?_reachesLeafPos (P.experiment ω)
      rwa [((isSolution_iff_eq_target hP ω _).mp (hsol ω)).trans htar] at this
    refine ⟨q, s, ⟨(mem_leafPositionsWithVal_iff t q s).mpr hq_sub, ?_, ω,
      t.reachesPos_reachesLeafPos (P.experiment ω)⟩, rfl⟩
    rcases reachesLeafPos_prefix_and_reaches t (P.experiment ω) hre with h1 | ⟨suf, hsuf⟩
    · exact h1
    · cases suf with
      | nil => simp only [List.append_nil] at hsuf; exact hsuf ▸ List.prefix_rfl
      | cons d rest => exact False.elim (not_leaf_append_isPos t ⟨s, hq_sub⟩ hpos hsuf)

/-- Left endpoint `y` of the solution range `[y, z]` at node position `p` (Definition 2.9). -/
noncomputable def solutionRangeMin {N : ℕ} (P : BinaryDecisionProblem N) (t : DecisionTree)
    (p : NodePos) (hacc : (accessibleSolutions P t p).Nonempty) : ℕ :=
  (accessibleSolutions P t p).min' hacc
/-- Right endpoint `z` of the solution range `[y, z]` at node position `p` (Definition 2.9). -/
noncomputable def solutionRangeMax {N : ℕ} (P : BinaryDecisionProblem N) (t : DecisionTree)
    (p : NodePos) (hacc : (accessibleSolutions P t p).Nonempty) : ℕ :=
  (accessibleSolutions P t p).max' hacc

/-- Experiment labels along path `p` where the branch taken was `true` (success). -/
def succLabels : DecisionTree → NodePos → List ℕ
  | _, [] => []
  | .leaf _, _ :: _ => []
  | .branch x l r, d :: ps => if d then x :: succLabels r ps else succLabels l ps

/-- Experiment labels along path `p` where the branch taken was `false` (failure). -/
def failLabels : DecisionTree → NodePos → List ℕ
  | _, [] => []
  | .leaf _, _ :: _ => []
  | .branch x l r, d :: ps => if d then failLabels r ps else x :: failLabels l ps

/-- Lower endpoint `y` determined by successful experiments along path `p`. -/
def pathLowerBound (t : DecisionTree) (p : NodePos) : ℕ := (succLabels t p).foldl max 0
/-- Upper endpoint `z` determined by failing experiments along path `p`. -/
def pathUpperBound (N : ℕ) (t : DecisionTree) (p : NodePos) : ℕ :=
  (failLabels t p).foldl (fun acc x ↦ min acc (x - 1)) N

private theorem le_foldl_max_iff (L : List ℕ) (init s : ℕ) :
    L.foldl max init ≤ s ↔ init ≤ s ∧ ∀ x ∈ L, x ≤ s := by
  induction L generalizing init with | nil => simp | cons _ _ ih => simp [ih, max_le_iff, and_assoc]

private theorem foldl_min_sub_one_le_iff (L : List ℕ) (init s : ℕ) (hpos : ∀ x ∈ L, 1 ≤ x) :
    s ≤ L.foldl (fun acc x ↦ min acc (x - 1)) init ↔ s ≤ init ∧ ∀ x ∈ L, s < x := by
  induction L generalizing init with
  | nil => simp
  | cons x xs ih =>
      have hx1 : 1 ≤ x := hpos x (by simp)
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      rw [ih (min init (x - 1)) (fun y hy ↦ hpos y (by simp [hy])), le_min_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, by omega, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, by omega⟩, h3⟩⟩

private theorem reachesPos_iff_labels (t : DecisionTree) (exp : ℕ → Bool) {p : NodePos}
    (hpos : t.IsPos p) :
    t.reachesPos exp p = true ↔
      (∀ x ∈ succLabels t p, exp x = true) ∧ (∀ x ∈ failLabels t p, exp x = false) := by
  induction t generalizing p with
  | leaf _ => cases p with | nil => simp [succLabels, failLabels] | cons _ _ =>
      exact absurd hpos (FullBinTree.isPos_leaf_cons _ _ _)
  | branch x l r ihl ihr => cases p with | nil => simp [succLabels, failLabels] | cons d _ =>
      cases d with
      | false =>
          rw [FullBinTree.isPos_branch_false] at hpos
          simp only [FullBinTree.reachesPos_branch_false, Bool.and_eq_true, Bool.not_eq_true',
            succLabels, failLabels, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
            forall_eq_or_imp, ihl hpos]
          exact ⟨fun ⟨hf, h1, h2⟩ ↦ ⟨h1, hf, h2⟩, fun ⟨h1, hf, h2⟩ ↦ ⟨hf, h1, h2⟩⟩
      | true =>
          rw [FullBinTree.isPos_branch_true] at hpos
          simp only [FullBinTree.reachesPos_branch_true, Bool.and_eq_true, succLabels, failLabels,
            ↓reduceIte, List.mem_cons, forall_eq_or_imp, ihr hpos]
          exact ⟨fun ⟨ht, h1, h2⟩ ↦ ⟨⟨ht, h1⟩, h2⟩, fun ⟨⟨ht, h1⟩, h2⟩ ↦ ⟨ht, h1, h2⟩⟩

theorem accessibleSolutions_eq_Icc_bounds {N : ℕ} {P : BinaryDecisionProblem N}
    (hP : IsNormalProblem P) {t : DecisionTree} {p : NodePos} (hpos : t.IsPos p)
    (hacc : (accessibleSolutions P t p).Nonempty) :
    accessibleSolutions P t p = Finset.Icc (pathLowerBound t p) (pathUpperBound N t p) := by
  have hfail_pos : ∀ x ∈ failLabels t p, 1 ≤ x := by
    rcases hacc with ⟨_, hs₀⟩
    simp only [accessibleSolutions, Finset.mem_filter, Finset.mem_Icc] at hs₀
    rcases hs₀ with ⟨_, ω₀, _, hre₀⟩
    rw [reachesPos_iff_labels t _ hpos] at hre₀
    intro x hx
    have hlt := hP.partition_false ω₀ x (hre₀.2 x hx)
    omega
  ext s
  simp only [accessibleSolutions, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hsN⟩, ω, rfl, hre⟩
    rw [reachesPos_iff_labels t _ hpos] at hre
    have hlo : pathLowerBound t p ≤ P.target ω := by
      rw [pathLowerBound, le_foldl_max_iff]
      exact ⟨Nat.zero_le _, fun x hx ↦ hP.partition_true ω x (hre.1 x hx)⟩
    have hhi : P.target ω ≤ pathUpperBound N t p := by
      rw [pathUpperBound, foldl_min_sub_one_le_iff _ _ _ hfail_pos]
      exact ⟨hsN, fun x hx ↦ hP.partition_false ω x (hre.2 x hx)⟩
    exact ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩
    have hsN := ((foldl_min_sub_one_le_iff (failLabels t p) N s hfail_pos).mp hhi).1
    rcases hP.complete s hsN with ⟨ω, hω⟩
    refine ⟨⟨Nat.zero_le _, hsN⟩, ω, hω, ?_⟩
    rw [reachesPos_iff_labels t _ hpos]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hle := ((le_foldl_max_iff (succLabels t p) 0 s).mp hlo).2 x hx
      rw [hP.experiment_eq_decide ω x, decide_eq_true_eq, hω]; exact hle
    · have hlt := ((foldl_min_sub_one_le_iff (failLabels t p) N s hfail_pos).mp hhi).2 x hx
      rw [hP.experiment_eq_decide ω x, decide_eq_false_iff_not, hω]; omega

private theorem solutionRange_bounds_le {N : ℕ} {P : BinaryDecisionProblem N}
    (hP : IsNormalProblem P) {t : DecisionTree} {p : NodePos}
    (hpos : t.IsPos p) (hacc : (accessibleSolutions P t p).Nonempty) :
    pathLowerBound t p ≤ pathUpperBound N t p := by
  rw [accessibleSolutions_eq_Icc_bounds hP hpos hacc] at hacc
  rcases hacc with ⟨s, hs⟩; rw [Finset.mem_Icc] at hs; omega

theorem solutionRangeMin_eq {N : ℕ} {P : BinaryDecisionProblem N} (hP : IsNormalProblem P)
    {t : DecisionTree} {p : NodePos} (hpos : t.IsPos p)
    (hacc : (accessibleSolutions P t p).Nonempty) :
    solutionRangeMin P t p hacc = pathLowerBound t p := by
  have heq := accessibleSolutions_eq_Icc_bounds hP hpos hacc
  have hle := solutionRange_bounds_le hP hpos hacc
  rw [solutionRangeMin]; apply le_antisymm
  · apply Finset.min'_le; rw [heq, Finset.mem_Icc]; exact ⟨le_rfl, hle⟩
  · apply Finset.le_min'; intro s hs; rw [heq, Finset.mem_Icc] at hs; exact hs.1

theorem solutionRangeMax_eq {N : ℕ} {P : BinaryDecisionProblem N} (hP : IsNormalProblem P)
    {t : DecisionTree} {p : NodePos} (hpos : t.IsPos p)
    (hacc : (accessibleSolutions P t p).Nonempty) :
    solutionRangeMax P t p hacc = pathUpperBound N t p := by
  have heq := accessibleSolutions_eq_Icc_bounds hP hpos hacc
  have hle := solutionRange_bounds_le hP hpos hacc
  rw [solutionRangeMax]; apply le_antisymm
  · apply Finset.max'_le; intro s hs; rw [heq, Finset.mem_Icc] at hs; exact hs.2
  · apply Finset.le_max'; rw [heq, Finset.mem_Icc]; exact ⟨hle, le_rfl⟩

theorem accessibleSolutions_eq_Icc {N : ℕ} {P : BinaryDecisionProblem N}
    (hP : IsNormalProblem P) {t : DecisionTree}
    {p : NodePos} (hpos : t.IsPos p) (hacc : (accessibleSolutions P t p).Nonempty) :
    accessibleSolutions P t p =
      Finset.Icc (solutionRangeMin P t p hacc) (solutionRangeMax P t p hacc) := by
  rw [solutionRangeMin_eq hP hpos hacc, solutionRangeMax_eq hP hpos hacc,
    accessibleSolutions_eq_Icc_bounds hP hpos hacc]

theorem solutionRange_root {N : ℕ} {P : BinaryDecisionProblem N} (hP : IsNormalProblem P)
    (t : DecisionTree) : accessibleSolutions P t [] = Finset.Icc 0 N := by
  ext s
  simp only [accessibleSolutions, Finset.mem_filter, Finset.mem_Icc, FullBinTree.reachesPos_nil]
  exact ⟨fun h ↦ h.1, fun hs ↦ let ⟨ω, hω⟩ := hP.complete s hs.2; ⟨hs, ω, hω, trivial⟩⟩

/-- Nonemptiness of the solution range at the right child `[true]` of `figEightTwo`. -/
theorem figEightTwo_accessibleSolutions_right_nonempty :
    (accessibleSolutions (canonicalProblem 10) figEightTwo [true]).Nonempty := by
  refine ⟨4, ?_⟩
  simp only [accessibleSolutions, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨by omega, by omega⟩, ⟨4, by omega⟩, rfl, by decide⟩

/-- Non-degenerate Definition 2.9 witness: at `[true]` in `figEightTwo`, the solution range is
`[4, 10]`. -/
theorem figEightTwo_solutionRange_right :
    accessibleSolutions (canonicalProblem 10) figEightTwo [true] = Finset.Icc 4 10 := by
  have hpos : figEightTwo.IsPos [true] := rfl
  rw [accessibleSolutions_eq_Icc_bounds (isNormalProblem_canonicalProblem 10) hpos
    figEightTwo_accessibleSolutions_right_nonempty]
  rfl

/-- Lower endpoint of the solution range at `[true]` in `figEightTwo` is `4`. -/
theorem figEightTwo_solutionRangeMin_right :
    solutionRangeMin (canonicalProblem 10) figEightTwo [true]
      figEightTwo_accessibleSolutions_right_nonempty = 4 := by
  have hpos : figEightTwo.IsPos [true] := rfl
  rw [solutionRangeMin_eq (isNormalProblem_canonicalProblem 10) hpos
    figEightTwo_accessibleSolutions_right_nonempty]
  rfl

/-- Upper endpoint of the solution range at `[true]` in `figEightTwo` is `10`. -/
theorem figEightTwo_solutionRangeMax_right :
    solutionRangeMax (canonicalProblem 10) figEightTwo [true]
      figEightTwo_accessibleSolutions_right_nonempty = 10 := by
  have hpos : figEightTwo.IsPos [true] := rfl
  rw [solutionRangeMax_eq (isNormalProblem_canonicalProblem 10) hpos
    figEightTwo_accessibleSolutions_right_nonempty]
  rfl

/-- Non-degenerate Definition 2.9 witness: at `[false, true]` in `figEightTwo`, the solution range
is `[1, 3]`. -/
theorem figEightTwo_solutionRange_left_right :
    accessibleSolutions (canonicalProblem 10) figEightTwo [false, true] = Finset.Icc 1 3 := by
  have hpos : figEightTwo.IsPos [false, true] := rfl
  have hacc : (accessibleSolutions (canonicalProblem 10) figEightTwo [false, true]).Nonempty := by
    refine ⟨1, ?_⟩
    simp only [accessibleSolutions, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, ⟨1, by omega⟩, rfl, by decide⟩
  rw [accessibleSolutions_eq_Icc_bounds (isNormalProblem_canonicalProblem 10) hpos hacc]
  rfl

/-! ### Section 6: Proposition 2.10 and Algorithm 2.11 (`Non-Redundancy`) -/

/-- Top-down non-redundancy transformation of `t` on solution range `[y, z]`
(Proposition 2.10). -/
def makeNonRedundantOn (y z : ℕ) : DecisionTree → DecisionTree
  | .leaf _ => .leaf y
  | .branch x l r =>
      if y = z then .leaf z
      else if z < x then .branch z (makeNonRedundantOn y (z - 1) l) (.leaf z)
      else if x ≤ y then .branch (y + 1) (.leaf y) (makeNonRedundantOn (y + 1) z r)
      else .branch x (makeNonRedundantOn y (x - 1) l) (makeNonRedundantOn x z r)

/-- Non-redundancy transformation of `t` on `[0, N]` (Proposition 2.10). -/
def makeNonRedundant (N : ℕ) (t : DecisionTree) : DecisionTree := makeNonRedundantOn 0 N t

/-- Single-node transformation step of Algorithm 2.11 (`Non-Redundancy`, lines 4--10). -/
def algNonRedundantNodeStep (y z : ℕ) : DecisionTree → DecisionTree
  | .leaf _ => .leaf y
  | .branch x l r =>
      if y = z then .leaf z
      else if z < x then .branch z l (.leaf z)
      else if x ≤ y then .branch (y + 1) (.leaf y) r
      else .branch x l r

/-- Depth-`d` layer pass of Algorithm 2.11 (`Non-Redundancy`). -/
def algNonRedundantDepth : ℕ → ℕ → ℕ → DecisionTree → DecisionTree
  | 0, y, z, t => algNonRedundantNodeStep y z t
  | _ + 1, _, _, .leaf s => .leaf s
  | d + 1, y, z, .branch x l r =>
      if y < x ∧ x ≤ z then
        .branch x (algNonRedundantDepth d y (x - 1) l) (algNonRedundantDepth d x z r)
      else .branch x l r

/-- Breadth-first iteration of Algorithm 2.11 through depth `D` on `[y, z]`. -/
def algNonRedundantBFOn (y z : ℕ) : ℕ → DecisionTree → DecisionTree
  | 0, t => algNonRedundantDepth 0 y z t
  | d + 1, t => algNonRedundantDepth (d + 1) y z (algNonRedundantBFOn y z d t)

/-- Full breadth-first execution of Algorithm 2.11 (`Non-Redundancy`) on `t` over `[0, N]`. -/
def algNonRedundantBF (N : ℕ) (t : DecisionTree) : DecisionTree :=
  algNonRedundantBFOn 0 N t.height t

private def runDepthsFrom (s : ℕ) : ℕ → ℕ → ℕ → DecisionTree → DecisionTree
  | 0, y, z, t => algNonRedundantDepth s y z t
  | k + 1, y, z, t => algNonRedundantDepth (s + k + 1) y z (runDepthsFrom s k y z t)

private theorem runDepthsFrom_zero_eq (k y z : ℕ) (t : DecisionTree) :
    runDepthsFrom 0 k y z t = algNonRedundantBFOn y z k t := by
  induction k with | zero => rfl | succ k ih => simp [runDepthsFrom, algNonRedundantBFOn, ih]

private theorem algNonRedundantBFOn_succ_eq (k y z : ℕ) (t : DecisionTree) :
    algNonRedundantBFOn y z (k + 1) t = runDepthsFrom 1 k y z (algNonRedundantDepth 0 y z t) := by
  induction k with | zero => rfl | succ k ih =>
    simp only [algNonRedundantBFOn, runDepthsFrom] at ih ⊢
    rw [← ih, show k + 1 + 1 = 1 + k + 1 by omega]

private theorem runDepthsFrom_leaf (s k y z a : ℕ) :
    runDepthsFrom (s + 1) k y z (.leaf a) = .leaf a := by
  induction k with | zero => rfl | succ k ih => simp only [runDepthsFrom, ih, algNonRedundantDepth]

private theorem runDepthsFrom_branch_of_lt (s k y z x : ℕ) (l r : DecisionTree)
    (hxy : y < x) (hxz : x ≤ z) :
    runDepthsFrom (s + 1) k y z (.branch x l r) =
      .branch x (runDepthsFrom s k y (x - 1) l) (runDepthsFrom s k x z r) := by
  induction k with
  | zero => simp [runDepthsFrom, algNonRedundantDepth, hxy, hxz]
  | succ k ih =>
      simp only [runDepthsFrom]; rw [ih, show s + 1 + k + 1 = s + k + 1 + 1 by omega]
      simp [algNonRedundantDepth, hxy, hxz]

private theorem algNonRedundantBFOn_eq_makeNonRedundantOn (y z d : ℕ) (t : DecisionTree)
    (hyz : y ≤ z) (ht : t.height ≤ d) : algNonRedundantBFOn y z d t = makeNonRedundantOn y z t := by
  induction d generalizing y z t with
  | zero => cases t with
    | leaf _ => simp [algNonRedundantBFOn, algNonRedundantDepth, algNonRedundantNodeStep,
        makeNonRedundantOn]
    | branch _ _ _ => simp at ht
  | succ d ih => cases t with
    | leaf _ =>
        rw [algNonRedundantBFOn_succ_eq]
        simp [algNonRedundantDepth, algNonRedundantNodeStep, runDepthsFrom_leaf, makeNonRedundantOn]
    | branch x l r =>
        simp only [FullBinTree.height_branch] at ht
        rw [algNonRedundantBFOn_succ_eq]
        simp only [algNonRedundantDepth, algNonRedundantNodeStep, makeNonRedundantOn]
        split_ifs with h1 h2 h3
        · exact runDepthsFrom_leaf 0 d y z z
        · rw [runDepthsFrom_branch_of_lt 0 d y z z l (.leaf z) (by omega) le_rfl,
            runDepthsFrom_zero_eq, runDepthsFrom_zero_eq, ih y (z - 1) l (by omega) (by omega),
            ih z z (.leaf z) le_rfl (by simp)]
          simp [makeNonRedundantOn]
        · rw [runDepthsFrom_branch_of_lt 0 d y z (y + 1) (.leaf y) r (by omega) (by omega),
            runDepthsFrom_zero_eq, runDepthsFrom_zero_eq, show y + 1 - 1 = y by omega,
            ih y y (.leaf y) le_rfl (by simp), ih (y + 1) z r (by omega) (by omega)]
          simp [makeNonRedundantOn]
        · rw [runDepthsFrom_branch_of_lt 0 d y z x l r (by omega) (by omega),
            runDepthsFrom_zero_eq, runDepthsFrom_zero_eq,
            ih y (x - 1) l (by omega) (by omega), ih x z r (by omega) (by omega)]

theorem algNonRedundantBF_eq_makeNonRedundant (N : ℕ) (t : DecisionTree) :
    algNonRedundantBF N t = makeNonRedundant N t :=
  algNonRedundantBFOn_eq_makeNonRedundantOn 0 N t.height t (Nat.zero_le N) le_rfl

private theorem makeNonRedundantOn_invariants (rule : EggRule) (k : ℕ) :
    ∀ (t : DecisionTree) (y z e : ℕ), y ≤ z →
      (∀ s, y ≤ s → s ≤ z → t.eval (fun x ↦ decide (x ≤ s)) = s) →
      (∀ s, y ≤ s → s ≤ z → ValidAlong rule k (fun x ↦ decide (x ≤ s)) e t) →
      (∀ s, y ≤ s → s ≤ z → (makeNonRedundantOn y z t).eval (fun x ↦ decide (x ≤ s)) = s) ∧
      (∀ s, y ≤ s → s ≤ z →
        (makeNonRedundantOn y z t).dropsUsed (fun x ↦ decide (x ≤ s)) ≤
          t.dropsUsed (fun x ↦ decide (x ≤ s))) ∧
      (makeNonRedundantOn y z t).height ≤ t.height ∧
      ValidEggSupplyFrom rule k e (makeNonRedundantOn y z t) ∧
      (∀ u x l' r', (makeNonRedundantOn y z t).subtreeAt? u = some (.branch x l' r') →
        y < x ∧ x ≤ z ∧
        (∃ s, y ≤ s ∧ s ≤ z ∧
          (makeNonRedundantOn y z t).reachesPos (fun q ↦ decide (q ≤ s)) u = true ∧ s < x) ∧
        (∃ s, y ≤ s ∧ s ≤ z ∧
          (makeNonRedundantOn y z t).reachesPos (fun q ↦ decide (q ≤ s)) u = true ∧ x ≤ s)) := by
  intro t
  induction t with
  | leaf _ =>
      intro y z e hyz hsol _
      obtain rfl : y = z := (hsol y le_rfl hyz).symm.trans (hsol z hyz le_rfl)
      exact ⟨fun s hs1 hs2 ↦ by simp [makeNonRedundantOn]; omega,
        fun _ _ _ ↦ by simp [makeNonRedundantOn], by simp [makeNonRedundantOn],
        by simp [makeNonRedundantOn],
        fun u _ _ _ hu ↦ by cases u <;> simp [makeNonRedundantOn] at hu⟩
  | branch x l r ihl ihr =>
      intro y z e hyz hsol heggs
      dsimp only [makeNonRedundantOn]
      split_ifs with h1 h2 h3
      · subst h1
        exact ⟨fun s hs1 hs2 ↦ by simp; omega, fun _ _ _ ↦ by simp, by simp, by simp,
          fun u _ _ _ hu ↦ by cases u <;> simp at hu⟩
      · have he1 : 1 ≤ e := (heggs z hyz le_rfl).1
        rcases ihl y (z - 1) (rule.nextEggs k e false) (by omega)
          (fun s hs1 hs2 ↦ by simpa [show ¬ x ≤ s by omega] using hsol s hs1 (by omega))
          (fun s hs1 hs2 ↦ by simpa [show ¬ x ≤ s by omega] using (heggs s hs1 (by omega)).2) with
          ⟨hl_ev, hl_dr, hl_ht, hl_eg, hl_nr⟩
        refine ⟨fun s hs1 hs2 ↦ ?_, fun s hs1 hs2 ↦ ?_, ?_, ⟨he1, hl_eg, trivial⟩,
          fun u x' l' r' hu ↦ ?_⟩
        · by_cases hsz : s = z
          · subst hsz; simp
          · simp only [FullBinTree.eval_branch, show ¬ z ≤ s by omega, decide_false,
              Bool.false_eq_true, ↓reduceIte]; exact hl_ev s hs1 (by omega)
        · simp only [FullBinTree.dropsUsed_branch, decide_eq_false (show ¬ x ≤ s by omega),
            Bool.false_eq_true, ↓reduceIte]
          by_cases hsz : s = z
          · subst hsz; simp
          · simp only [decide_eq_false (show ¬ z ≤ s by omega), Bool.false_eq_true, ↓reduceIte]
            exact Nat.add_le_add_left (hl_dr s hs1 (by omega)) 1
        · simp only [FullBinTree.height_branch, FullBinTree.height_leaf]; omega
        · cases u with
          | nil =>
              simp only [FullBinTree.subtreeAt?_nil, Option.some.injEq,
                FullBinTree.branch.injEq] at hu
              rcases hu with ⟨rfl, rfl, rfl⟩
              exact ⟨by omega, le_rfl, ⟨z - 1, by omega, by omega, rfl, by omega⟩,
                ⟨z, hyz, le_rfl, rfl, le_rfl⟩⟩
          | cons d ps => cases d with | true => cases ps <;> simp at hu | false =>
              rcases hl_nr ps x' l' r' hu with
                ⟨hx1, hx2, ⟨s0, hs0a, hs0b, hre0, hlt0⟩, ⟨s1, hs1a, hs1b, hre1, hge1⟩⟩
              exact ⟨hx1, by omega,
                ⟨s0, hs0a, by omega,
                  by simp [decide_eq_false (show ¬ z ≤ s0 by omega), hre0], hlt0⟩,
                ⟨s1, hs1a, by omega,
                  by simp [decide_eq_false (show ¬ z ≤ s1 by omega), hre1], hge1⟩⟩
      · have he1 : 1 ≤ e := (heggs y le_rfl hyz).1
        rcases ihr (y + 1) z (rule.nextEggs k e true) (by omega)
          (fun s hs1 hs2 ↦ by simpa [show x ≤ s by omega] using hsol s (by omega) hs2)
          (fun s hs1 hs2 ↦ by simpa [show x ≤ s by omega] using (heggs s (by omega) hs2).2) with
          ⟨hr_ev, hr_dr, hr_ht, hr_eg, hr_nr⟩
        refine ⟨fun s hs1 hs2 ↦ ?_, fun s hs1 hs2 ↦ ?_, ?_, ⟨he1, trivial, hr_eg⟩,
          fun u x' l' r' hu ↦ ?_⟩
        · by_cases hsy : s = y
          · subst hsy; simp
          · simp only [FullBinTree.eval_branch, show y + 1 ≤ s by omega, decide_true, ↓reduceIte]
            exact hr_ev s (by omega) hs2
        · simp only [FullBinTree.dropsUsed_branch, decide_eq_true (show x ≤ s by omega), ↓reduceIte]
          by_cases hsy : s = y
          · subst hsy
            simp only [decide_eq_false (show ¬ s + 1 ≤ s by omega), Bool.false_eq_true, ↓reduceIte,
              FullBinTree.dropsUsed_leaf, Nat.add_zero]
            exact Nat.le_add_right 1 _
          · simp only [decide_eq_true (show y + 1 ≤ s by omega), ↓reduceIte]
            exact Nat.add_le_add_left (hr_dr s (by omega) hs2) 1
        · simp only [FullBinTree.height_branch, FullBinTree.height_leaf]; omega
        · cases u with
          | nil =>
              simp only [FullBinTree.subtreeAt?_nil, Option.some.injEq,
                FullBinTree.branch.injEq] at hu
              rcases hu with ⟨rfl, rfl, rfl⟩
              exact ⟨by omega, by omega, ⟨y, le_rfl, hyz, rfl, by omega⟩,
                ⟨y + 1, by omega, by omega, rfl, le_rfl⟩⟩
          | cons d ps => cases d with | false => cases ps <;> simp at hu | true =>
              rcases hr_nr ps x' l' r' hu with
                ⟨hx1, hx2, ⟨s0, hs0a, hs0b, hre0, hlt0⟩, ⟨s1, hs1a, hs1b, hre1, hge1⟩⟩
              exact ⟨by omega, hx2,
                ⟨s0, by omega, hs0b,
                  by simp [decide_eq_true (show y + 1 ≤ s0 by omega), hre0], hlt0⟩,
                ⟨s1, by omega, hs1b,
                  by simp [decide_eq_true (show y + 1 ≤ s1 by omega), hre1], hge1⟩⟩
      · have he1 : 1 ≤ e := (heggs y le_rfl hyz).1
        rcases ihl y (x - 1) (rule.nextEggs k e false) (by omega)
          (fun s hs1 hs2 ↦ by simpa [show ¬ x ≤ s by omega] using hsol s hs1 (by omega))
          (fun s hs1 hs2 ↦ by simpa [show ¬ x ≤ s by omega] using (heggs s hs1 (by omega)).2) with
          ⟨hl_ev, hl_dr, hl_ht, hl_eg, hl_nr⟩
        rcases ihr x z (rule.nextEggs k e true) (by omega)
          (fun s hs1 hs2 ↦ by simpa [hs1] using hsol s (by omega) hs2)
          (fun s hs1 hs2 ↦ by simpa [hs1] using (heggs s (by omega) hs2).2) with
          ⟨hr_ev, hr_dr, hr_ht, hr_eg, hr_nr⟩
        refine ⟨fun s hs1 hs2 ↦ ?_, fun s hs1 hs2 ↦ ?_, ?_, ⟨he1, hl_eg, hr_eg⟩,
          fun u x' l' r' hu ↦ ?_⟩
        · by_cases hsx : x ≤ s
          · simp [hsx, hr_ev s hsx hs2]
          · simp [hsx, hl_ev s hs1 (by omega)]
        · by_cases hsx : x ≤ s
          · simp [hsx, Nat.add_le_add_left (hr_dr s hsx hs2) 1]
          · simp [hsx, Nat.add_le_add_left (hl_dr s hs1 (by omega)) 1]
        · simp only [FullBinTree.height_branch]; omega
        · cases u with
          | nil =>
              simp only [FullBinTree.subtreeAt?_nil, Option.some.injEq,
                FullBinTree.branch.injEq] at hu
              rcases hu with ⟨rfl, rfl, rfl⟩
              exact ⟨by omega, by omega, ⟨y, le_rfl, hyz, rfl, by omega⟩,
                ⟨x, by omega, by omega, rfl, le_rfl⟩⟩
          | cons d ps => cases d with
            | false =>
                rcases hl_nr ps x' l' r' hu with
                  ⟨hx1, hx2, ⟨s0, hs0a, hs0b, hre0, hlt0⟩, ⟨s1, hs1a, hs1b, hre1, hge1⟩⟩
                exact ⟨hx1, by omega,
                  ⟨s0, hs0a, by omega,
                    by simp [decide_eq_false (show ¬ x ≤ s0 by omega), hre0], hlt0⟩,
                  ⟨s1, hs1a, by omega,
                    by simp [decide_eq_false (show ¬ x ≤ s1 by omega), hre1], hge1⟩⟩
            | true =>
                rcases hr_nr ps x' l' r' hu with
                  ⟨hx1, hx2, ⟨s0, hs0a, hs0b, hre0, hlt0⟩, ⟨s1, hs1a, hs1b, hre1, hge1⟩⟩
                exact ⟨by omega, hx2,
                  ⟨s0, by omega, hs0b, by simp [decide_eq_true (show x ≤ s0 by omega), hre0], hlt0⟩,
                  ⟨s1, by omega, hs1b, by simp [decide_eq_true (show x ≤ s1 by omega), hre1], hge1⟩⟩

private theorem validExperiments_of_nodeBounds {N : ℕ} {t : DecisionTree}
    (hb : ∀ p x l r, t.subtreeAt? p = some (.branch x l r) → 1 ≤ x ∧ x ≤ N) :
    t.ValidExperiments N := by
  suffices ∀ (u : DecisionTree) (p : NodePos), t.subtreeAt? p = some u →
      (∀ u' x l' r', u.subtreeAt? u' = some (.branch x l' r') → 1 ≤ x ∧ x ≤ N) →
      u.ValidExperiments N from this t [] (t.subtreeAt?_nil) hb
  intro u; induction u with
  | leaf _ => intro _ _ _; simp
  | branch x l r ihl ihr => intro p hp hbu; exact ⟨hbu [] x l r rfl,
      ihl (p ++ [false]) (by simpa using t.subtreeAt?_append_child hp false)
        (fun u' ↦ hbu (false :: u')),
      ihr (p ++ [true]) (by simpa using t.subtreeAt?_append_child hp true)
        (fun u' ↦ hbu (true :: u'))⟩

private theorem height_le_of_nonRedundant {N : ℕ} {P : BinaryDecisionProblem N}
    (hP : IsNormalProblem P) {u : DecisionTree} (hnr : IsNonRedundant P u) {d : ℕ}
    (hdrop : ∀ ω : P.Inst, u.dropsUsed (P.experiment ω) ≤ d) : u.height ≤ d := by
  suffices ∀ (v : DecisionTree) (p : NodePos), u.subtreeAt? p = some v →
      (∃ ω : P.Inst, u.reachesPos (P.experiment ω) p = true) →
      (∀ ω : P.Inst, u.reachesPos (P.experiment ω) p = true →
        v.dropsUsed (P.experiment ω) ≤ d - p.length) →
      v.height ≤ d - p.length by
    rcases hP.complete 0 (Nat.zero_le N) with ⟨ω0, _⟩
    exact this u [] u.subtreeAt?_nil ⟨ω0, u.reachesPos_nil _⟩ (fun ω _ ↦ hdrop ω)
  intro v; induction v with
  | leaf _ => intro _ _ _ _; simp
  | branch x l r ihl ihr =>
      intro p hp hreach hdv
      rcases hnr p x l r hp hreach with ⟨⟨ω0, hr0, hf0⟩, ⟨ω1, hr1, hs1⟩⟩
      have h1 : 1 ≤ d - p.length := by
        have := hdv ω0 hr0
        simp only [FullBinTree.dropsUsed_branch, hf0, Bool.false_eq_true, ↓reduceIte] at this; omega
      have hl : l.height ≤ d - (p ++ [false]).length := by
        refine ihl (p ++ [false]) (by simpa using u.subtreeAt?_append_child hp false)
          ⟨ω0, (u.reachesPos_append_singleton _ hp false).mpr ⟨hr0, hf0⟩⟩ (fun ω hω ↦ ?_)
        rw [u.reachesPos_append_singleton _ hp false] at hω
        have hd' := hdv ω hω.1
        simp only [FullBinTree.dropsUsed_branch, hω.2, Bool.false_eq_true, ↓reduceIte] at hd'
        simp; omega
      have hr : r.height ≤ d - (p ++ [true]).length := by
        refine ihr (p ++ [true]) (by simpa using u.subtreeAt?_append_child hp true)
          ⟨ω1, (u.reachesPos_append_singleton _ hp true).mpr ⟨hr1, hs1⟩⟩ (fun ω hω ↦ ?_)
        rw [u.reachesPos_append_singleton _ hp true] at hω
        have hd' := hdv ω hω.1
        simp only [FullBinTree.dropsUsed_branch, hω.2, ↓reduceIte] at hd'
        simp; omega
      simp only [List.length_append, List.length_singleton] at hl hr
      simp only [FullBinTree.height_branch]; omega

/-- Proposition 2.10 (general normal problem). -/
theorem makeNonRedundant_correct {N : ℕ} {P : BinaryDecisionProblem N} (hP : IsNormalProblem P)
    (rule : EggRule) (k : ℕ) {t : DecisionTree}
    (hsol : SolvesProblem P t) (heggs : ValidEggSupplyAlong P rule k t) :
    let t' := makeNonRedundant N t
    SolvesProblem P t' ∧ IsNonRedundant P t' ∧ t'.ValidExperiments N ∧
    ValidEggSupply rule k t' ∧
    (∀ ω : P.Inst, t'.dropsUsed (P.experiment ω) ≤ t.dropsUsed (P.experiment ω)) ∧
    t'.height ≤ t.height := by
  have hexp (ω : P.Inst) : P.experiment ω = fun x ↦ decide (x ≤ P.target ω) :=
    funext (hP.experiment_eq_decide ω)
  have hsol_nat : ∀ s, 0 ≤ s → s ≤ N → t.eval (fun x ↦ decide (x ≤ s)) = s := fun s _ hsN ↦ by
    rcases hP.complete s hsN with ⟨ω, hω⟩
    have h1 := ((isSolution_iff_eq_target hP ω _).mp (hsol ω)).trans hω
    rwa [hexp ω, hω] at h1
  have heggs_nat : ∀ s, 0 ≤ s → s ≤ N → ValidAlong rule k (fun x ↦ decide (x ≤ s)) k t :=
    fun s _ hsN ↦ by
      rcases hP.complete s hsN with ⟨ω, hω⟩
      have h := heggs ω
      rwa [hexp ω, hω] at h
  rcases makeNonRedundantOn_invariants rule k t 0 N k (Nat.zero_le N) hsol_nat heggs_nat with
    ⟨ht'_ev, ht'_dr, ht'_ht, ht'_eg, ht'_nr⟩
  have ht'_val : (makeNonRedundant N t).ValidExperiments N :=
    validExperiments_of_nodeBounds (fun p x l r hp ↦ by
      have hb := ht'_nr p x l r hp; exact ⟨by omega, hb.2.1⟩)
  refine ⟨fun ω ↦ ?_, fun p x l r hp _ ↦ ?_, ht'_val, ht'_eg, fun ω ↦ ?_, ht'_ht⟩
  · rw [isSolution_iff_eq_target hP, hexp ω]
    exact ht'_ev (P.target ω) (Nat.zero_le _) (hP.target_le ω)
  · rcases ht'_nr p x l r hp with ⟨_, _, ⟨s0, _, hs0N, hre0, hlt0⟩, ⟨s1, _, hs1N, hre1, hge1⟩⟩
    rcases hP.complete s0 hs0N with ⟨ω0, hω0⟩
    rcases hP.complete s1 hs1N with ⟨ω1, hω1⟩
    refine ⟨⟨ω0, ?_, ?_⟩, ⟨ω1, ?_, ?_⟩⟩
    · rwa [hexp ω0, hω0]
    · rw [hP.experiment_eq_decide ω0 x, hω0, decide_eq_false_iff_not]; omega
    · rwa [hexp ω1, hω1]
    · rw [hP.experiment_eq_decide ω1 x, hω1, decide_eq_true_eq]; omega
  · rw [hexp ω]
    exact ht'_dr (P.target ω) (Nat.zero_le _) (hP.target_le ω)

/-- Proposition 2.10 specialized to an egg-drop problem `E`. -/
theorem makeNonRedundant_eggDrop (E : EggDropProblem) (t : DecisionTree)
    (hsol : SolvesProblem E.toDecisionProblem t) (heggs : E.ValidSupplyAlong t) :
    let t' := makeNonRedundant E.floors t
    SolvesProblem E.toDecisionProblem t' ∧ IsNonRedundant E.toDecisionProblem t' ∧
    t'.ValidExperiments E.floors ∧ E.ValidSupply t' ∧
    (∀ ω : E.toDecisionProblem.Inst,
      t'.dropsUsed (E.toDecisionProblem.experiment ω) ≤
        t.dropsUsed (E.toDecisionProblem.experiment ω)) ∧
    t'.height ≤ t.height :=
  makeNonRedundant_correct (isNormalProblem_eggDropProblem E) E.rule E.initialEggs hsol heggs

theorem makeNonRedundant_solvesProblem (E : EggDropProblem) (t : DecisionTree)
    (hsol : SolvesProblem E.toDecisionProblem t) (heggs : E.ValidSupplyAlong t) :
    SolvesProblem E.toDecisionProblem (makeNonRedundant E.floors t) :=
  (makeNonRedundant_eggDrop E t hsol heggs).1

theorem makeNonRedundant_isNonRedundant (E : EggDropProblem) (t : DecisionTree)
    (hsol : SolvesProblem E.toDecisionProblem t) (heggs : E.ValidSupplyAlong t) :
    IsNonRedundant E.toDecisionProblem (makeNonRedundant E.floors t) :=
  (makeNonRedundant_eggDrop E t hsol heggs).2.1

theorem makeNonRedundant_validEggSupply (E : EggDropProblem) (t : DecisionTree)
    (hsol : SolvesProblem E.toDecisionProblem t) (heggs : E.ValidSupplyAlong t) :
    E.ValidSupply (makeNonRedundant E.floors t) :=
  (makeNonRedundant_eggDrop E t hsol heggs).2.2.2.1

theorem makeNonRedundant_dropsUsed_le (E : EggDropProblem) (t : DecisionTree)
    (hsol : SolvesProblem E.toDecisionProblem t) (heggs : E.ValidSupplyAlong t)
    (ω : E.toDecisionProblem.Inst) :
    (makeNonRedundant E.floors t).dropsUsed (E.toDecisionProblem.experiment ω) ≤
      t.dropsUsed (E.toDecisionProblem.experiment ω) :=
  (makeNonRedundant_eggDrop E t hsol heggs).2.2.2.2.1 ω

/-- Non-trivial redundant decision tree solving the 2-egg, 2-floor standard egg-drop problem by
re-testing floor 1 on the success branch. -/
def redundantEggTree : DecisionTree :=
  .branch 1 (.leaf 0) (.branch 1 (.leaf 0) (.branch 2 (.leaf 1) (.leaf 2)))

theorem redundantEggTree_solvesProblem :
    SolvesProblem (EggDropProblem.mk .standard 2 2).toDecisionProblem redundantEggTree := by
  intro ω
  rw [isSolution_iff_eq_target (isNormalProblem_standard 2 2)]
  rcases ω with ⟨s, hs⟩
  have hs' : s ≤ 2 := hs
  have hcases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;> rfl

theorem redundantEggTree_validEggSupplyAlong :
    ValidEggSupplyAlong (EggDropProblem.mk .standard 2 2).toDecisionProblem .standard 2
      redundantEggTree := by
  apply ValidEggSupply.validEggSupplyAlong
  rw [validEggSupply_standard_iff_maxLeftBranches_le]
  decide

theorem redundantEggTree_not_isNonRedundant :
    ¬ IsNonRedundant (EggDropProblem.mk .standard 2 2).toDecisionProblem redundantEggTree := by
  intro hnr
  have hreach : ∃ ω : (EggDropProblem.mk .standard 2 2).toDecisionProblem.Inst,
      redundantEggTree.reachesPos
        ((EggDropProblem.mk .standard 2 2).toDecisionProblem.experiment ω) [true] = true :=
    ⟨⟨1, by decide⟩, by decide⟩
  rcases hnr [true] 1 (.leaf 0) (.branch 2 (.leaf 1) (.leaf 2)) rfl hreach with
    ⟨⟨ω0, hr0, hf0⟩, _⟩
  simp only [redundantEggTree, FullBinTree.reachesPos_branch_true, FullBinTree.reachesPos_nil,
    Bool.and_true] at hr0
  exact Bool.false_ne_true (hf0.symm.trans hr0)

theorem redundantEggTree_algNonRedundantBF :
    algNonRedundantBF 2 redundantEggTree = makeNonRedundant 2 redundantEggTree :=
  algNonRedundantBF_eq_makeNonRedundant 2 redundantEggTree

theorem redundantEggTree_makeNonRedundant_isNonRedundant :
    IsNonRedundant (EggDropProblem.mk .standard 2 2).toDecisionProblem
      (makeNonRedundant 2 redundantEggTree) :=
  makeNonRedundant_isNonRedundant ⟨.standard, 2, 2⟩ redundantEggTree
    redundantEggTree_solvesProblem redundantEggTree_validEggSupplyAlong

theorem redundantEggTree_makeNonRedundant_height_lt :
    (makeNonRedundant 2 redundantEggTree).height < redundantEggTree.height := by
  decide

/-- Optimality bridge: an `N`-story building is solvable starting with `k` eggs under `rule` in
at most `d` drops iff there exists a binary tree shape `S` with `S.numNodes = N`, `S.height ≤ d`,
and `ValidEggShape rule k S`. -/
theorem exists_knuthShape_of_solves_eggDrop (rule : EggRule) (k N d : ℕ) :
    (∃ t : DecisionTree, SolvesProblem (EggDropProblem.mk rule k N).toDecisionProblem t ∧
        ValidEggSupplyAlong (EggDropProblem.mk rule k N).toDecisionProblem rule k t ∧
        ∀ ω : (EggDropProblem.mk rule k N).toDecisionProblem.Inst,
          t.dropsUsed ((EggDropProblem.mk rule k N).toDecisionProblem.experiment ω) ≤ d) ↔
      ∃ S : BinaryTree Unit, S.numNodes = N ∧ S.height ≤ d ∧ ValidEggShape rule k S := by
  let E : EggDropProblem := ⟨rule, k, N⟩
  constructor
  · rintro ⟨t, hsol, heggs, hdrop⟩
    have hP := isNormalProblem_eggDropProblem E
    rcases makeNonRedundant_eggDrop E t hsol heggs with ⟨hsol', hnr', _, hegg', hdr', _⟩
    rcases nonRedundant_eq_knuthLabel hP hsol' hnr' with ⟨_, hinner, _, _, _⟩
    refine ⟨(makeNonRedundant N t).shape, by rwa [← FullBinTree.numInner_eq_shape], ?_,
      by rwa [← validEggSupply_iff_shape]⟩
    rw [← FullBinTree.height_eq_shape]
    exact height_le_of_nonRedundant hP hnr' (fun ω ↦ (hdr' ω).trans (hdrop ω))
  · rintro ⟨S, hnum, hht, hegg⟩
    refine ⟨knuthLabel S, knuthLabel_solvesProblem S hnum (isNormalProblem_eggDropProblem E),
      ValidEggSupply.validEggSupplyAlong E.toDecisionProblem
        ((validEggSupply_iff_shape rule k (knuthLabel S)).mpr (by simpa using hegg)), fun ω ↦ ?_⟩
    calc (knuthLabel S).dropsUsed (E.toDecisionProblem.experiment ω)
      _ ≤ (knuthLabel S).height := FullBinTree.dropsUsed_le_height _ _
      _ = S.height := knuthLabel_height S
      _ ≤ d := hht

end Papers.arxiv_2208_09576
