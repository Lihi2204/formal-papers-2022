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

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Sum
public import Papers.arxiv_2208_09576.EggDrop
import Mathlib.Data.Fintype.BigOperators

/-!
# Maximal Egg-Drop Decision Trees: Standard Eggs and Replacement Eggs

Formalization of Section 3 (general maximal egg-constrained trees, optimality bridge, saturation
`d ≤ k`, Figures 3 and 4, and Table 2 values) and Subsections 3.1 (Standard Eggs, Theorem 3.1) and
3.2 (Replacement Eggs, $k$-bonacci numbers, Lemma 3.2, Dunkel's identity (3), and Theorem 3.4) of
Harold R. Parks and Dean C. Wills, "Two eggs any style -- generalizing egg-drop experiments"
(`arXiv:2208.09576v1`), in Lean with standard axioms.

## Main declarations

- `eggShapeTree`, `eggShapeTreeFrom`, `eggDecisionTree`, `eggDropHeight`, `eggDropLeaves`:
  maximal valid binary tree shapes and decision trees for `EggRule`, `k` initial eggs, and depth
  `d`, plus exact optimality equivalences `maxEggDropFloors_iff`, `maxEggDropFloors_standard_iff`,
  and `maxEggDropFloors_replacement_iff`.
- `eggDropLeavesFrom_sat_le`, `eggDropHeight_le_eq`, `eggDropHeight_lt_eq`,
  `eggDropHeight_standard_le`, `eggDropHeight_replacement_le`, `eggDropHeight_bonus_le`,
  `eggDropLeaves_bonus_lt`: sharp saturation `H_{*,k}(d) = 2^d - 1` for `d ≤ k` (and `d < k`).
- `standardLeafEquiv`, `standardEggDropLeaves_eq_sum_choose`,
  `standardEggDropHeight_eq_sum_choose`: Theorem 3.1 (`\label{bkvw-eggs}`), proved via an
  explicit bijection between tree leaf positions and subsets of `Fin d` of size `≤ k`
  (equivalently padded binary words of length `d` with at most `k` breaks).
- `kBonacci`, `kBonacci_recur_Icc`, `noConsecFalse`, `noConsecFalse_eq_true_iff_not_infix`,
  `noConsecFalse_ofFn_iff`, `noConsecFalse_card_eq_kBonacci`: `kBonacci` recurrence
  (eqs. (1)--(2)) and Lemma 3.2 (`\label{consecutive}`) with explicit infix and indexed
  specifications.
- `dunkelSumZ_zero_k`, `dunkel_sum_eq`, `eggDropLeaves_replacement_eq_sum_kBonacci`,
  `replacementEggDropHeight_eq`: Dunkel's partial-sum identity (3) (`\label{dunkel}`) and
  unconditional closed form Theorem 3.4 for $H_{\mathcal{R}, k}(d)$ for all `k, d : ℕ`.
- `figBKVW_inner`, `figReplacement_inner`, `table2_standard_exact`, `table2_replacement_exact`,
  `section1_three_drops_two_eggs_six_not_seven`, `section3_sat_not_two_pow_sub_one`,
  `section3_2_kBonacci_not_two_pow_k`: exact values matching Figures 3, 4, Table 2, and
  counterexample witnesses for minor compiled prose/formula slips in Sections 1 and 3.

## Source correspondence

- Section 3 (`\label{section.edn}`): `eggShapeTree`, `eggDropHeight`, `eggDropHeight_max`,
  `maxEggDropFloors_iff`, `eggDropHeight_le_eq`, `eggDropHeight_lt_eq`, `figBKVW_inner`,
  `figReplacement_inner`.
- Theorem 3.1 (`\label{bkvw-eggs}`): `standardLeafEquiv`, `standardEggDropLeaves_eq_sum_choose`,
  `standardEggDropHeight_eq_sum_choose`, `maxEggDropFloors_standard_iff`.
- Equations (1)--(2) (`\label{fib.init}`, `\label{fib.recur}`): `kBonacci`,
  `kBonacci_recur_Icc`.
- Lemma 3.2 (`\label{consecutive}`): `noConsecFalse_eq_true_iff_not_infix`,
  `noConsecFalse_ofFn_iff`, `noConsecFalse_card_eq_kBonacci`.
- Equation (3) (`\label{dunkel}`): `dunkel_sum_eq`.
- Subsection 3.2 Theorem (`replacementEggDropHeight_eq`, `maxEggDropFloors_replacement_iff`):
  closed form for $H_{\mathcal{R}, k}(d)$ for all `k, d : ℕ`.
- Theorem 3.8 (`d < k` leaf count): `eggDropLeaves_bonus_lt`.
- Figure 2 (`\label{all.table}`): `table2_standard_exact`, `table2_replacement_exact`.
- Boundary and notation-slip witnesses (Sections 1 & 3):
  `section1_three_drops_two_eggs_six_not_seven`, `section3_sat_not_two_pow_sub_one`,
  `section3_2_kBonacci_not_two_pow_k` (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2208_09576

/-! ### Section 3: General Egg-Constrained Maximal Trees -/

/-- Maximal egg-constrained binary tree shape starting with current supply `e` (and initial supply
`k`) and depth budget `d`. -/
def eggShapeTreeFrom (rule : EggRule) (k : ℕ) : ℕ → ℕ → BinaryTree Unit
  | _, 0 => .nil
  | 0, _ + 1 => .nil
  | e + 1, d + 1 =>
      .node () (eggShapeTreeFrom rule k (rule.nextEggs k (e + 1) false) d)
        (eggShapeTreeFrom rule k (rule.nextEggs k (e + 1) true) d)

/-- Maximal egg-constrained binary tree shape for `(rule, k, d)`. -/
def eggShapeTree (rule : EggRule) (k d : ℕ) : BinaryTree Unit :=
  eggShapeTreeFrom rule k k d

/-- Knuth-labeled maximal binary decision tree for `(rule, k, d)`. -/
def eggDecisionTree (rule : EggRule) (k d : ℕ) : DecisionTree :=
  knuthLabel (eggShapeTree rule k d)

/-- Maximum number of leaves `L_{rule, k}(d)` starting with `e` eggs and depth budget `d`. -/
def eggDropLeavesFrom (rule : EggRule) (k : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 1
  | e + 1, d + 1 =>
      eggDropLeavesFrom rule k (rule.nextEggs k (e + 1) false) d +
        eggDropLeavesFrom rule k (rule.nextEggs k (e + 1) true) d

/-- Maximum number of leaves `L_{rule, k}(d)` for `(rule, k, d)`. -/
def eggDropLeaves (rule : EggRule) (k d : ℕ) : ℕ := eggDropLeavesFrom rule k k d

/-- Maximum building height `H_{rule, k}(d)` starting with `e` eggs and depth budget `d`. -/
def eggDropHeightFrom (rule : EggRule) (k e d : ℕ) : ℕ :=
  (eggShapeTreeFrom rule k e d).numNodes

/-- Maximum building height `H_{rule, k}(d)` solvable starting with `k` eggs in `≤ d` drops. -/
def eggDropHeight (rule : EggRule) (k d : ℕ) : ℕ :=
  (eggShapeTree rule k d).numNodes

@[simp, grind =] theorem eggDropLeavesFrom_zero_depth (rule : EggRule) (k e : ℕ) :
    eggDropLeavesFrom rule k e 0 = 1 := rfl
@[simp, grind =] theorem eggDropLeavesFrom_zero_eggs (rule : EggRule) (k d : ℕ) :
    eggDropLeavesFrom rule k 0 d = 1 := by cases d <;> rfl
@[simp, grind =] theorem eggDropLeavesFrom_succ_succ (rule : EggRule) (k e d : ℕ) :
    eggDropLeavesFrom rule k (e + 1) (d + 1) =
      eggDropLeavesFrom rule k (rule.nextEggs k (e + 1) false) d +
        eggDropLeavesFrom rule k (rule.nextEggs k (e + 1) true) d := rfl

@[simp, grind =] theorem eggShapeTreeFrom_numLeaves (rule : EggRule) (k e d : ℕ) :
    (eggShapeTreeFrom rule k e d).numLeaves = eggDropLeavesFrom rule k e d := by
  induction d generalizing e with
  | zero => simp [eggShapeTreeFrom]
  | succ d ih => cases e with
    | zero => simp [eggShapeTreeFrom]
    | succ e => simp [eggShapeTreeFrom, ih]

@[simp, grind =] theorem eggDropLeaves_eq_height_succ (rule : EggRule) (k d : ℕ) :
    eggDropLeaves rule k d = eggDropHeight rule k d + 1 := by
  rw [eggDropLeaves, ← eggShapeTreeFrom_numLeaves, BinaryTree.numLeaves_eq_numNodes_succ]; rfl

@[simp, grind =] theorem eggDropHeightFrom_zero_depth (rule : EggRule) (k e : ℕ) :
    eggDropHeightFrom rule k e 0 = 0 := rfl
@[simp, grind =] theorem eggDropHeightFrom_zero_eggs (rule : EggRule) (k d : ℕ) :
    eggDropHeightFrom rule k 0 d = 0 := by cases d <;> simp [eggDropHeightFrom, eggShapeTreeFrom]
@[simp, grind =] theorem eggDropHeightFrom_succ_succ (rule : EggRule) (k e d : ℕ) :
    eggDropHeightFrom rule k (e + 1) (d + 1) =
      1 + eggDropHeightFrom rule k (rule.nextEggs k (e + 1) false) d +
        eggDropHeightFrom rule k (rule.nextEggs k (e + 1) true) d := by
  simp only [eggDropHeightFrom, eggShapeTreeFrom, BinaryTree.numNodes]; omega

theorem eggShapeTreeFrom_height_le (rule : EggRule) (k e d : ℕ) :
    (eggShapeTreeFrom rule k e d).height ≤ d := by
  induction d generalizing e with
  | zero => simp [eggShapeTreeFrom]
  | succ d ih => cases e with
    | zero => simp [eggShapeTreeFrom]
    | succ e =>
        simp only [eggShapeTreeFrom, BinaryTree.height]
        have := ih (rule.nextEggs k (e + 1) false)
        have := ih (rule.nextEggs k (e + 1) true)
        omega

theorem eggShapeTreeFrom_validEggShape (rule : EggRule) (k e d : ℕ) :
    ValidEggShapeFrom rule k e (eggShapeTreeFrom rule k e d) := by
  induction d generalizing e with
  | zero => simp [eggShapeTreeFrom]
  | succ d ih => cases e with
    | zero => simp [eggShapeTreeFrom]
    | succ e =>
        simp only [eggShapeTreeFrom, validEggShapeFrom_node]
        exact ⟨Nat.succ_pos _, ih _, ih _⟩

theorem eggShapeTree_validEggShape (rule : EggRule) (k d : ℕ) :
    ValidEggShape rule k (eggShapeTree rule k d) :=
  eggShapeTreeFrom_validEggShape rule k k d

theorem numNodes_le_eggShapeTreeFrom (rule : EggRule) (k : ℕ) :
    ∀ (S : BinaryTree Unit) (e d : ℕ), S.height ≤ d → ValidEggShapeFrom rule k e S →
      S.numNodes ≤ (eggShapeTreeFrom rule k e d).numNodes := by
  intro S
  induction S with
  | nil => intro _ _ _ _; simp [BinaryTree.numNodes]
  | node _ l r ihl ihr =>
      intro e d hht hval
      cases d with
      | zero => simp [BinaryTree.height] at hht
      | succ d => cases e with
        | zero =>
            rcases hval with ⟨hpos, _, _⟩
            omega
        | succ e =>
            simp only [BinaryTree.height] at hht
            rcases hval with ⟨_, hl, hr⟩
            simp only [eggShapeTreeFrom, BinaryTree.numNodes]
            have hnl := ihl (rule.nextEggs k (e + 1) false) d (by omega) hl
            have hnr := ihr (rule.nextEggs k (e + 1) true) d (by omega) hr
            omega

/-- Every valid egg-drop shape of height `≤ d` has at most `eggDropHeight rule k d` inner nodes. -/
theorem eggDropHeight_max (rule : EggRule) (k d : ℕ) {S : BinaryTree Unit}
    (hht : S.height ≤ d) (hval : ValidEggShape rule k S) : S.numNodes ≤ eggDropHeight rule k d :=
  numNodes_le_eggShapeTreeFrom rule k S k d hht hval

/-- Every egg-drop problem on `N ≤ eggDropHeight rule k d` floors is solvable by pruning
`eggDecisionTree rule k d` via `makeNonRedundant` and `knuthLabel`. -/
theorem exists_tree_of_le_eggDropHeight (rule : EggRule) (k d N : ℕ)
    (hN : N ≤ eggDropHeight rule k d) :
    ∃ t : DecisionTree, SolvesProblem (EggDropProblem.mk rule k N).toDecisionProblem t ∧
      ValidEggSupply rule k t ∧ t.height ≤ d := by
  let Emax : EggDropProblem := ⟨rule, k, eggDropHeight rule k d⟩
  let E : EggDropProblem := ⟨rule, k, N⟩
  have hsol_max : SolvesProblem Emax.toDecisionProblem (eggDecisionTree rule k d) :=
    knuthLabel_solvesProblem (eggShapeTree rule k d) rfl (isNormalProblem_eggDropProblem Emax)
  have hval_max : ValidEggSupply rule k (eggDecisionTree rule k d) :=
    (validEggSupply_iff_shape rule k _).mpr
      (by simpa [eggDecisionTree] using eggShapeTree_validEggShape rule k d)
  have hht_max : (eggDecisionTree rule k d).height ≤ d := by
    rw [eggDecisionTree, knuthLabel_height]; exact eggShapeTreeFrom_height_le rule k k d
  have hsol_N : SolvesProblem E.toDecisionProblem (eggDecisionTree rule k d) := by
    intro ω
    have hs := (isSolution_iff_eq_target (isNormalProblem_eggDropProblem Emax)
      ⟨ω.1, ω.2.trans hN⟩ _).mp (hsol_max ⟨ω.1, ω.2.trans hN⟩)
    rw [isSolution_iff_eq_target (isNormalProblem_eggDropProblem E)]
    exact hs
  have heggs_N : E.ValidSupplyAlong (eggDecisionTree rule k d) :=
    hval_max.validEggSupplyAlong E.toDecisionProblem
  rcases makeNonRedundant_eggDrop E (eggDecisionTree rule k d) hsol_N heggs_N with
    ⟨hsol', _, _, hegg', _, hht'⟩
  exact ⟨makeNonRedundant N (eggDecisionTree rule k d), hsol', hegg', hht'.trans hht_max⟩

/-- Exact characterization: an `N`-story building under `(rule, k)` can be solved in `≤ d` drops
iff `N ≤ eggDropHeight rule k d`. -/
theorem maxEggDropFloors_iff (rule : EggRule) (k d N : ℕ) :
    (∃ t : DecisionTree, SolvesProblem (EggDropProblem.mk rule k N).toDecisionProblem t ∧
        ValidEggSupplyAlong (EggDropProblem.mk rule k N).toDecisionProblem rule k t ∧
        ∀ ω : (EggDropProblem.mk rule k N).toDecisionProblem.Inst,
          t.dropsUsed ((EggDropProblem.mk rule k N).toDecisionProblem.experiment ω) ≤ d) ↔
      N ≤ eggDropHeight rule k d := by
  constructor
  · intro h
    rcases (exists_knuthShape_of_solves_eggDrop rule k N d).mp h with ⟨S, rfl, hht, hval⟩
    exact eggDropHeight_max rule k d hht hval
  · intro hN
    rcases exists_tree_of_le_eggDropHeight rule k d N hN with ⟨t, hsol, hegg, hht⟩
    exact ⟨t, hsol, hegg.validEggSupplyAlong _, fun ω ↦ (t.dropsUsed_le_height _).trans hht⟩

theorem eggDropLeavesFrom_le_two_pow (rule : EggRule) (k e d : ℕ) :
    eggDropLeavesFrom rule k e d ≤ 2 ^ d := by
  induction d generalizing e with
  | zero => simp
  | succ d ih => cases e with
    | zero => simp [Nat.one_le_pow]
    | succ e =>
        rw [eggDropLeavesFrom_succ_succ, pow_succ]
        have := ih (rule.nextEggs k (e + 1) false)
        have := ih (rule.nextEggs k (e + 1) true)
        omega

/-- Sharp leaf-count saturation: whenever `d ≤ min k e`, the maximal decision tree achieves the
full binary leaf count `2 ^ d`. -/
theorem eggDropLeavesFrom_sat_le (rule : EggRule)
    (hloss : ∀ k e, e - 1 ≤ rule.nextEggs k e false)
    (hgain : ∀ k e, min k e ≤ rule.nextEggs k e true) :
    ∀ d k e : ℕ, d ≤ min k e → eggDropLeavesFrom rule k e d = 2 ^ d := by
  intro d
  induction d with
  | zero => intro _ _ _; simp
  | succ d ih =>
      intro k e hd
      obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
      rw [eggDropLeavesFrom_succ_succ, pow_succ]
      have hl : d ≤ min k (rule.nextEggs k (e' + 1) false) := by
        have := hloss k (e' + 1); omega
      have hr : d ≤ min k (rule.nextEggs k (e' + 1) true) := by
        have := hgain k (e' + 1); omega
      rw [ih k _ hl, ih k _ hr]; omega

theorem eggDropLeavesFrom_sat (rule : EggRule) (hloss : ∀ k e, e - 1 ≤ rule.nextEggs k e false)
    (hgain : ∀ k e, min k e ≤ rule.nextEggs k e true) :
    ∀ d k e : ℕ, d < min k e → eggDropLeavesFrom rule k e d = 2 ^ d :=
  fun d k e hd ↦ eggDropLeavesFrom_sat_le rule hloss hgain d k e (le_of_lt hd)

/-- Sharp saturation for `d ≤ k`: whenever `d ≤ k`, `H_{rule, k}(d) = 2^d - 1`. -/
theorem eggDropHeight_le_eq (rule : EggRule) (hloss : ∀ k e, e - 1 ≤ rule.nextEggs k e false)
    (hgain : ∀ k e, min k e ≤ rule.nextEggs k e true) {k d : ℕ} (hdk : d ≤ k) :
    eggDropHeight rule k d = 2 ^ d - 1 := by
  have h := eggDropLeavesFrom_sat_le rule hloss hgain d k k (by omega)
  rw [← eggDropLeaves, eggDropLeaves_eq_height_succ] at h; omega

/-- Saturation for `d < k`: whenever `d < k`, `H_{rule, k}(d) = 2^d - 1`. -/
theorem eggDropHeight_lt_eq (rule : EggRule) (hloss : ∀ k e, e - 1 ≤ rule.nextEggs k e false)
    (hgain : ∀ k e, min k e ≤ rule.nextEggs k e true) {k d : ℕ} (hdk : d < k) :
    eggDropHeight rule k d = 2 ^ d - 1 :=
  eggDropHeight_le_eq rule hloss hgain (le_of_lt hdk)

theorem eggDropHeight_standard_le {k d : ℕ} (hdk : d ≤ k) :
    eggDropHeight .standard k d = 2 ^ d - 1 :=
  eggDropHeight_le_eq .standard (fun _ _ ↦ le_rfl) (fun _ _ ↦ min_le_right _ _) hdk

theorem eggDropHeight_replacement_le {k d : ℕ} (hdk : d ≤ k) :
    eggDropHeight .replacement k d = 2 ^ d - 1 :=
  eggDropHeight_le_eq .replacement (fun _ _ ↦ le_rfl) (fun _ _ ↦ min_le_left _ _) hdk

theorem eggDropHeight_bonus_le {k d : ℕ} (hdk : d ≤ k) :
    eggDropHeight .bonus k d = 2 ^ d - 1 :=
  eggDropHeight_le_eq .bonus (fun _ _ ↦ le_rfl)
    (fun k e ↦ (min_le_right k e).trans (Nat.le_succ e)) hdk

theorem eggDropHeight_standard_lt {k d : ℕ} (hdk : d < k) :
    eggDropHeight .standard k d = 2 ^ d - 1 :=
  eggDropHeight_standard_le (le_of_lt hdk)

theorem eggDropHeight_replacement_lt {k d : ℕ} (hdk : d < k) :
    eggDropHeight .replacement k d = 2 ^ d - 1 :=
  eggDropHeight_replacement_le (le_of_lt hdk)

theorem eggDropHeight_bonus_lt {k d : ℕ} (hdk : d < k) :
    eggDropHeight .bonus k d = 2 ^ d - 1 :=
  eggDropHeight_bonus_le (le_of_lt hdk)

/-- Saturated leaf count for Bonus Eggs when `d < k`. -/
theorem eggDropLeaves_bonus_lt {k d : ℕ} (hdk : d < k) :
    eggDropLeaves .bonus k d = 2 ^ d :=
  eggDropLeavesFrom_sat_le .bonus (fun _ _ ↦ le_rfl)
    (fun k e ↦ (min_le_right k e).trans (Nat.le_succ e)) d k k (by omega)

/-! ### Subsection 3.1: Standard Eggs (Theorem 3.1) -/

/-- Leaf positions of a `BinaryTree Unit`, corresponding to root-to-leaf paths. -/
def shapeLeaves : BinaryTree Unit → List NodePos
  | .nil => [[]]
  | .node _ l r => (shapeLeaves l).map (false :: ·) ++ (shapeLeaves r).map (true :: ·)

private theorem shapeLeaves_length (S : BinaryTree Unit) :
    (shapeLeaves S).length = S.numLeaves := by
  induction S with | nil => rfl | node _ l r ihl ihr =>
    simp [shapeLeaves, BinaryTree.numLeaves, ihl, ihr]

private theorem shapeLeaves_nodup (S : BinaryTree Unit) : (shapeLeaves S).Nodup := by
  induction S with
  | nil => simp [shapeLeaves]
  | node _ l r ihl ihr =>
      rw [shapeLeaves, List.nodup_append]
      refine ⟨ihl.map (fun _ _ h ↦ (List.cons.inj h).2),
        ihr.map (fun _ _ h ↦ (List.cons.inj h).2), ?_⟩
      intro p hp1 q hp2 hne
      simp only [List.mem_map] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, rfl⟩; simp at hne

/-- Bijection between leaf positions of `eggShapeTreeFrom .standard k e d` and subsets of `Fin d`
of cardinality `≤ e` (equivalently, binary words of length `d` with at most `e` `false`s). -/
def standardLeafToFinset : ∀ (k e d : ℕ) (p : NodePos),
    p ∈ shapeLeaves (eggShapeTreeFrom .standard k e d) →
      {A : Finset (Fin d) // A.card ≤ e}
  | _, _, 0, _, _ => ⟨∅, Nat.zero_le _⟩
  | _, 0, _ + 1, _, _ => ⟨∅, le_rfl⟩
  | _, _ + 1, _ + 1, [], hp => by simp [eggShapeTreeFrom, shapeLeaves] at hp
  | k, e + 1, d + 1, false :: ps, hp =>
      let hp' : ps ∈ shapeLeaves (eggShapeTreeFrom .standard k e d) := by
        simpa [eggShapeTreeFrom, shapeLeaves] using hp
      let sub := standardLeafToFinset k e d ps hp'
      ⟨insert 0 (sub.1.map (Fin.succEmb d)), by
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]; exact Nat.succ_le_succ sub.2⟩
  | k, e + 1, d + 1, true :: ps, hp =>
      let hp' : ps ∈ shapeLeaves (eggShapeTreeFrom .standard k (e + 1) d) := by
        simpa [eggShapeTreeFrom, shapeLeaves] using hp
      let sub := standardLeafToFinset k (e + 1) d ps hp'
      ⟨sub.1.map (Fin.succEmb d), by rw [Finset.card_map]; exact sub.2⟩

/-- Inverse map sending a subset `A ⊆ Fin d` with `A.card ≤ e` to its leaf path in
`eggShapeTreeFrom .standard k e d`. -/
noncomputable def finsetToStandardLeaf : ∀ (e d : ℕ) (A : Finset (Fin d)),
    A.card ≤ e → NodePos
  | _, 0, _, _ => []
  | 0, _ + 1, _, _ => []
  | e + 1, d + 1, A, hA =>
      let A' : Finset (Fin d) :=
        Finset.preimage (Finset.erase A 0) Fin.succ (Fin.succ_injective d).injOn
      if h0 : (0 : Fin (d + 1)) ∈ A then
        false :: finsetToStandardLeaf e d A' (by
          have hinj : (Finset.erase A 0).card = A.card - 1 := Finset.card_erase_of_mem h0
          have hpre : A'.card ≤ (Finset.erase A 0).card := by
            rw [← Finset.card_image_of_injective A' (Fin.succ_injective d)]
            exact Finset.card_le_card (Finset.image_subset_iff.mpr fun x hx ↦
              (Finset.mem_preimage.mp hx))
          omega)
      else
        true :: finsetToStandardLeaf (e + 1) d A' (by
          have hpre : A'.card ≤ (Finset.erase A 0).card := by
            rw [← Finset.card_image_of_injective A' (Fin.succ_injective d)]
            exact Finset.card_le_card (Finset.image_subset_iff.mpr fun x hx ↦
              (Finset.mem_preimage.mp hx))
          have := Finset.card_erase_le (s := A) (a := (0 : Fin (d + 1)))
          omega)

theorem finsetToStandardLeaf_mem (k e d : ℕ) (A : Finset (Fin d)) (hA : A.card ≤ e) :
    finsetToStandardLeaf e d A hA ∈ shapeLeaves (eggShapeTreeFrom .standard k e d) := by
  induction d generalizing e with
  | zero => cases e <;> simp [finsetToStandardLeaf, eggShapeTreeFrom, shapeLeaves]
  | succ d ih => cases e with
    | zero => simp [finsetToStandardLeaf, eggShapeTreeFrom, shapeLeaves]
    | succ e =>
        dsimp only [finsetToStandardLeaf]
        split_ifs with h0
        · simp only [eggShapeTreeFrom, EggRule.nextEggs_standard_false,
            EggRule.nextEggs_standard_true, Nat.add_sub_cancel, shapeLeaves, List.mem_append,
            List.mem_map]
          exact Or.inl ⟨_, ih e _ _, rfl⟩
        · simp only [eggShapeTreeFrom, EggRule.nextEggs_standard_false,
            EggRule.nextEggs_standard_true, Nat.add_sub_cancel, shapeLeaves, List.mem_append,
            List.mem_map]
          exact Or.inr ⟨_, ih (e + 1) _ _, rfl⟩

private theorem finsetToStandardLeaf_congr (e d : ℕ) {A B : Finset (Fin d)}
    (hAB : A = B) (hA : A.card ≤ e) (hB : B.card ≤ e) :
    finsetToStandardLeaf e d A hA = finsetToStandardLeaf e d B hB := by
  subst hAB; rfl

theorem finsetToStandardLeaf_left_inv (k : ℕ) :
    ∀ (e d : ℕ) (p : NodePos) (hp : p ∈ shapeLeaves (eggShapeTreeFrom .standard k e d)),
      finsetToStandardLeaf e d (standardLeafToFinset k e d p hp).1
        (standardLeafToFinset k e d p hp).2 = p := by
  intro e d
  induction d generalizing e with
  | zero =>
      intro p hp
      simp only [eggShapeTreeFrom, shapeLeaves, List.mem_singleton] at hp
      subst hp; rfl
  | succ d ih =>
      intro p hp
      cases e with
      | zero =>
          simp only [eggShapeTreeFrom, shapeLeaves, List.mem_singleton] at hp
          subst hp; rfl
      | succ e =>
          cases p with
          | nil => simp [eggShapeTreeFrom, shapeLeaves] at hp
          | cons b ps => cases b with
            | false =>
                have hps : ps ∈ shapeLeaves (eggShapeTreeFrom .standard k e d) := by
                  simpa [eggShapeTreeFrom, shapeLeaves] using hp
                simp only [standardLeafToFinset, finsetToStandardLeaf, Finset.mem_insert, true_or,
                  ↓reduceDIte, List.cons.injEq, true_and]
                have hA' : Finset.preimage (Finset.erase (insert 0
                    ((standardLeafToFinset k e d ps hps).1.map (Fin.succEmb d))) 0)
                    Fin.succ (Fin.succ_injective d).injOn =
                    (standardLeafToFinset k e d ps hps).1 := by
                  ext i
                  simp [Finset.mem_preimage, Finset.mem_map, Fin.succ_ne_zero]
                rw [finsetToStandardLeaf_congr e d hA' _ (standardLeafToFinset k e d ps hps).2]
                exact ih e ps hps
            | true =>
                have hps : ps ∈ shapeLeaves (eggShapeTreeFrom .standard k (e + 1) d) := by
                  simpa [eggShapeTreeFrom, shapeLeaves] using hp
                simp only [standardLeafToFinset, finsetToStandardLeaf]
                have h0 : (0 : Fin (d + 1)) ∉
                    (standardLeafToFinset k (e + 1) d ps hps).1.map (Fin.succEmb d) := by simp
                simp only [h0, ↓reduceDIte, List.cons.injEq, true_and]
                have hA' : Finset.preimage (Finset.erase
                    ((standardLeafToFinset k (e + 1) d ps hps).1.map (Fin.succEmb d)) 0)
                    Fin.succ (Fin.succ_injective d).injOn =
                    (standardLeafToFinset k (e + 1) d ps hps).1 := by
                  ext i
                  simp [Finset.mem_preimage, Finset.mem_map, Fin.succ_ne_zero]
                rw [finsetToStandardLeaf_congr (e + 1) d hA' _
                  (standardLeafToFinset k (e + 1) d ps hps).2]
                exact ih (e + 1) ps hps

theorem finsetToStandardLeaf_right_inv (k : ℕ) :
    ∀ (e d : ℕ) (A : Finset (Fin d)) (hA : A.card ≤ e),
      (standardLeafToFinset k e d (finsetToStandardLeaf e d A hA)
        (finsetToStandardLeaf_mem k e d A hA)).1 = A := by
  intro e d
  induction d generalizing e with
  | zero =>
      intro A _
      ext i; exact Fin.elim0 i
  | succ d ih =>
      intro A hA
      cases e with
      | zero =>
          have hcard : A.card = 0 := Nat.le_zero.mp hA
          exact (Finset.card_eq_zero.mp hcard).symm
      | succ e =>
          dsimp only [finsetToStandardLeaf]
          split_ifs with h0
          · simp only [standardLeafToFinset]
            rw [ih e _ _]
            ext i
            refine Fin.cases ?_ ?_ i
            · simp [h0]
            · intro j
              simp [Finset.mem_map, Finset.mem_preimage, Finset.mem_erase, Fin.succ_ne_zero]
          · simp only [standardLeafToFinset]
            rw [ih (e + 1) _ _]
            ext i
            refine Fin.cases ?_ ?_ i
            · simp [h0]
            · intro j
              simp [Finset.mem_map, Finset.mem_preimage, Finset.mem_erase, Fin.succ_ne_zero]

/-- Explicit bijection between leaf positions of `eggShapeTree .standard k d` and subsets of
`Fin d` of cardinality `≤ k` (equivalently, padded binary words of length `d` with `≤ k` breaks). -/
noncomputable def standardLeafEquiv (k d : ℕ) :
    {p : NodePos // p ∈ shapeLeaves (eggShapeTree .standard k d)} ≃
      {A : Finset (Fin d) // A.card ≤ k} where
  toFun p := standardLeafToFinset k k d p.1 p.2
  invFun A := ⟨finsetToStandardLeaf k d A.1 A.2, finsetToStandardLeaf_mem k k d A.1 A.2⟩
  left_inv p := Subtype.ext (finsetToStandardLeaf_left_inv k k d p.1 p.2)
  right_inv A := Subtype.ext (finsetToStandardLeaf_right_inv k k d A.1 A.2)

/-- Leaf count formula for Standard Eggs: `L_{S, k}(d) = ∑ i ∈ range (k + 1), choose d i`. -/
theorem standardEggDropLeaves_eq_sum_choose (k d : ℕ) :
    eggDropLeaves .standard k d = ∑ i ∈ Finset.range (k + 1), Nat.choose d i := by
  classical
  have hL : eggDropLeaves .standard k d =
      Fintype.card {p : NodePos // p ∈ shapeLeaves (eggShapeTree .standard k d)} := by
    have hcard : (shapeLeaves (eggShapeTree .standard k d)).toFinset.card =
        eggDropLeaves .standard k d := by
      rw [List.toFinset_card_of_nodup (shapeLeaves_nodup _), shapeLeaves_length,
        eggShapeTree, eggShapeTreeFrom_numLeaves]; rfl
    rw [← hcard, ← Fintype.card_coe (shapeLeaves (eggShapeTree .standard k d)).toFinset]
    exact Fintype.card_congr ⟨fun x ↦ ⟨x.1, List.mem_toFinset.mp x.2⟩,
      fun x ↦ ⟨x.1, List.mem_toFinset.mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hL, Fintype.card_congr (standardLeafEquiv k d)]
  have hdec : (Finset.univ : Finset (Finset (Fin d))).filter (fun A ↦ A.card ≤ k) =
      (Finset.range (k + 1)).biUnion
        (fun i ↦ (Finset.univ : Finset (Fin d)).powersetCard i) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h ↦ ⟨A.card, Nat.lt_succ_of_le h, rfl⟩, fun ⟨_, hi, hA⟩ ↦ hA ▸ Nat.le_of_lt_succ hi⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (k + 1) : Set ℕ)
      (fun i ↦ (Finset.univ : Finset (Fin d)).powersetCard i) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro A hiA hjA
    rw [Finset.mem_powersetCard] at hiA hjA
    exact hij (hiA.2.symm.trans hjA.2)
  have hfin : Fintype.card {A : Finset (Fin d) // A.card ≤ k} =
      ((Finset.univ : Finset (Finset (Fin d))).filter (fun A ↦ A.card ≤ k)).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun ⟨A, hA⟩ ↦ ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩⟩,
      fun ⟨A, hA⟩ ↦ ⟨A, (Finset.mem_filter.mp hA).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hfin, hdec, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Theorem 3.1 (`\label{bkvw-eggs}`): with Standard Eggs, the tallest building solvable starting
with `k` eggs and at most `d` drops has height `∑ i = 1..k, choose d i`. -/
theorem standardEggDropHeight_eq_sum_choose (k d : ℕ) :
    eggDropHeight .standard k d = ∑ i ∈ Finset.Icc 1 k, Nat.choose d i := by
  have h1 := standardEggDropLeaves_eq_sum_choose k d
  rw [eggDropLeaves_eq_height_succ, Finset.sum_range_succ', Nat.choose_zero_right] at h1
  have hIcc : Finset.Icc 1 k = (Finset.range k).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hx1, hxk⟩; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨y, hyk, rfl⟩; omega
  rw [hIcc, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one] at h1 ⊢
  omega

/-- End-to-end solvability characterization for Standard Eggs: an `N`-story building is solvable
with `k` standard eggs in at most `d` drops iff `N ≤ ∑ i ∈ Icc 1 k, choose d i`. -/
theorem maxEggDropFloors_standard_iff (k d N : ℕ) :
    (∃ t : DecisionTree,
        SolvesProblem (EggDropProblem.mk .standard k N).toDecisionProblem t ∧
        ValidEggSupplyAlong (EggDropProblem.mk .standard k N).toDecisionProblem .standard k t ∧
        ∀ ω : (EggDropProblem.mk .standard k N).toDecisionProblem.Inst,
          t.dropsUsed
            ((EggDropProblem.mk .standard k N).toDecisionProblem.experiment ω) ≤ d) ↔
      N ≤ ∑ i ∈ Finset.Icc 1 k, Nat.choose d i := by
  rw [maxEggDropFloors_iff, standardEggDropHeight_eq_sum_choose]

/-! ### Subsection 3.2: Replacement Eggs (Lemma 3.2, Dunkel's Identity, Theorem 3.4) -/

/-- The `k`-bonacci sequence `F_n^{(k)}` (equations (1)--(2)):
`F_n^{(k)} = 0` for `n < k - 1`, `F_{k-1}^{(k)} = 1`, and
`F_n^{(k)} = ∑ i ∈ Finset.Ico (n - k) n, F_i^{(k)}` for `k ≤ n`. -/
def kBonacci (k n : ℕ) : ℕ :=
  if k = 0 then 0
  else if n < k - 1 then 0
  else if n = k - 1 then 1
  else (Finset.Ico (n - k) n).attach.sum (fun i ↦ kBonacci k i.1)
termination_by n
decreasing_by
  exact (Finset.mem_Ico.mp i.2).2

theorem kBonacci_eq_zero_of_lt {k n : ℕ} (hn : n < k - 1) : kBonacci k n = 0 := by
  rw [kBonacci]
  split_ifs <;> rfl

theorem kBonacci_sub_one {k : ℕ} (hk : 1 ≤ k) : kBonacci k (k - 1) = 1 := by
  rw [kBonacci]
  have h1 : k ≠ 0 := by omega
  simp [h1]

theorem kBonacci_eq_sum {k ℓ : ℕ} (hk : 1 ≤ k) (h : k ≤ ℓ) :
    kBonacci k ℓ = ∑ i ∈ Finset.Ico (ℓ - k) ℓ, kBonacci k i := by
  conv_lhs => rw [kBonacci]
  have h1 : k ≠ 0 := by omega
  have h2 : ¬ (ℓ < k - 1) := by omega
  have h3 : ℓ ≠ k - 1 := by omega
  simp only [h1, ↓reduceIte, h2, h3]
  exact Finset.sum_attach (Finset.Ico (ℓ - k) ℓ) (fun i ↦ kBonacci k i)

theorem kBonacci_add_eq_sum {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    kBonacci k (d + k) = ∑ i ∈ Finset.Ico d (d + k), kBonacci k i := by
  simpa [Nat.add_sub_cancel] using kBonacci_eq_sum hk (Nat.le_add_left k d)

theorem kBonacci_one_left (n : ℕ) : kBonacci 1 n = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      rcases n with _ | n
      · exact kBonacci_sub_one le_rfl
      · rw [kBonacci_eq_sum le_rfl (by omega : 1 ≤ n + 1)]
        have hico : Finset.Ico (n + 1 - 1) (n + 1) = {n} := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hico, Finset.sum_singleton]
        exact ih n (Nat.lt_succ_self n)

theorem kBonacci_add_eq_two_pow {k m : ℕ} (hk : 1 < k) (hm : m < k) :
    kBonacci k (k + m) = 2 ^ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
      rcases m with _ | m
      · rw [Nat.add_zero, kBonacci_eq_sum (by omega) le_rfl, Nat.sub_self]
        have hsplit : Finset.Ico 0 k = Finset.Ico 0 (k - 1) ∪ {k - 1} := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
        rw [hsplit, Finset.sum_union
          (Finset.disjoint_left.mpr (by intro x h1 h2; simp at h1 h2; omega)),
          Finset.sum_singleton, kBonacci_sub_one (by omega)]
        have h0 : ∑ i ∈ Finset.Ico 0 (k - 1), kBonacci k i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ kBonacci_eq_zero_of_lt (Finset.mem_Ico.mp hi).2
        rw [h0, Nat.zero_add, pow_zero]
      · rw [kBonacci_eq_sum (by omega) (by omega : k ≤ k + (m + 1)),
          show k + (m + 1) - k = m + 1 by omega]
        have hsplit1 : Finset.Ico (m + 1) (k + (m + 1)) =
            Finset.Ico (m + 1) (k + m) ∪ {k + m} := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
        rw [hsplit1, Finset.sum_union
          (Finset.disjoint_left.mpr (by intro x h1 h2; simp at h1 h2; omega)),
          Finset.sum_singleton]
        have hprev : kBonacci k (k + m) = ∑ i ∈ Finset.Ico (m + 1) (k + m), kBonacci k i := by
          rw [kBonacci_eq_sum (by omega) (by omega : k ≤ k + m), show k + m - k = m by omega]
          have hsplit2 : Finset.Ico m (k + m) = {m} ∪ Finset.Ico (m + 1) (k + m) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
          rw [hsplit2, Finset.sum_union
            (Finset.disjoint_left.mpr (by intro x h1 h2; simp at h1 h2; omega)),
            Finset.sum_singleton, kBonacci_eq_zero_of_lt (by omega : m < k - 1), Nat.zero_add]
        rw [← hprev, ih m (Nat.lt_succ_self m) (by omega), pow_succ']
        omega

/-- Backward-indexed recurrence for `kBonacci`, matching the sum over the previous
`k` terms `∑ i ∈ Icc 1 k, kBonacci k (ℓ - i)`. -/
theorem kBonacci_recur_Icc {k ℓ : ℕ} (hk : 1 ≤ k) (h : k ≤ ℓ) :
    kBonacci k ℓ = ∑ i ∈ Finset.Icc 1 k, kBonacci k (ℓ - i) := by
  rw [kBonacci_eq_sum hk h]
  have himg : Finset.Ico (ℓ - k) ℓ = (Finset.Icc 1 k).image (fun i ↦ ℓ - i) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨ℓ - x, ⟨by omega, by omega⟩, by omega⟩,
      fun ⟨i, ⟨hi1, hik⟩, hix⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [himg, Finset.sum_image (fun a ha b hb hab ↦ by
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega)]

private theorem finset_sum_Icc_eq_range {n : ℕ} (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 n, f i = ∑ j ∈ Finset.range n, f (j + 1) := by
  have hIcc : Finset.Icc 1 n = (Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨y, _, hyx⟩ ↦ by subst hyx; omega⟩
  rw [hIcc, Finset.sum_map]; simp

private theorem sum_range_two_pow (n : ℕ) : ∑ j ∈ Finset.range n, 2 ^ j + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- Power-of-two initial values of `kBonacci k` for all `k ≥ 1` and `n < k`. -/
theorem kBonacci_add_eq_two_pow_of_pos {k n : ℕ} (hk : 1 ≤ k) (hn : n < k) :
    kBonacci k (n + k) = 2 ^ n := by
  by_cases hk1 : k = 1
  · subst hk1
    have hn0 : n = 0 := by omega
    subst hn0
    simp [kBonacci_one_left]
  · rw [Nat.add_comm]
    exact kBonacci_add_eq_two_pow (by omega) hn

/-- Predicate testing whether a binary word (`List Bool`) lacks `k` consecutive `false`s (`0`s). -/
def noConsecFalse (k : ℕ) : List Bool → Bool
  | [] => true
  | w => go 0 w
where
  /-- Auxiliary worker tracking the current suffix length `run` of consecutive `false`s. -/
  go (run : ℕ) : List Bool → Bool
  | [] => true
  | false :: rest => if run + 1 ≥ k then false else go (run + 1) rest
  | true :: rest => go 0 rest

private theorem noConsecFalse_go_replicate_false (k run i : ℕ) :
    noConsecFalse.go k run (List.replicate i false) =
      if i = 0 then true else decide (run + i < k) := by
  induction i generalizing run with
  | zero => simp [noConsecFalse.go]
  | succ i ih =>
      simp only [List.replicate_succ, noConsecFalse.go, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte]
      split_ifs with h
      · simp; omega
      · rw [ih (run + 1)]; split_ifs with hi
        · subst hi; simp; omega
        · simp; omega

private theorem noConsecFalse_go_append_true_replicate {k : ℕ} (hk : 1 ≤ k) (run i : ℕ)
    (w : List Bool) :
    noConsecFalse.go k run (w ++ true :: List.replicate i false) =
      (noConsecFalse.go k run w && decide (i < k)) := by
  induction w generalizing run with
  | nil =>
      simp only [List.nil_append, noConsecFalse.go, Bool.true_and,
        noConsecFalse_go_replicate_false k 0 i]
      split_ifs with hi
      · subst hi; simp; omega
      · simp
  | cons b ws ih => cases b with
    | false =>
        simp only [List.cons_append, noConsecFalse.go]
        split_ifs with h
        · simp
        · exact ih (run + 1)
    | true => simp [noConsecFalse.go, ih 0]

private theorem noConsecFalse_eq_go (k : ℕ) (w : List Bool) :
    noConsecFalse k w = noConsecFalse.go k 0 w := by cases w <;> rfl

private theorem replicate_false_infix_append_true_iff {k run : ℕ} (hrun : run < k)
    (rest : List Bool) :
    List.replicate k false <:+: List.replicate run false ++ true :: rest ↔
      List.replicate k false <:+: rest := by
  constructor
  · rintro ⟨s, t, hst⟩
    have hlt : run < s.length := by
      by_contra hge
      have hsle : s.length ≤ run := Nat.le_of_not_lt hge
      have hlen : run < (s ++ List.replicate k false ++ t).length := by
        simp only [List.length_append, List.length_replicate]; omega
      have hgetL : (s ++ List.replicate k false ++ t)[run]'hlen = false := by
        have hlt1 : run < (s ++ List.replicate k false).length := by
          simp only [List.length_append, List.length_replicate]; omega
        rw [List.getElem_append_left hlt1, List.getElem_append_right hsle, List.getElem_replicate]
      have hlenR : run < (List.replicate run false ++ true :: rest).length := by
        simp only [List.length_append, List.length_replicate, List.length_cons]; omega
      have hgetR : (List.replicate run false ++ true :: rest)[run]'hlenR = true := by
        rw [List.getElem_append_right (by simp)]; simp
      have hgetEq : (s ++ List.replicate k false ++ t)[run]'hlen =
          (List.replicate run false ++ true :: rest)[run]'hlenR := by congr 1
      rw [hgetL, hgetR] at hgetEq; cases hgetEq
    have hpref : List.replicate run false ++ [true] = s.take (run + 1) := by
      apply List.ext_getElem
      · simp only [List.length_append, List.length_replicate, List.length_singleton,
          List.length_take]; omega
      · intro idx h1 _
        have hidx_bound : idx < run + 1 := by
          simp only [List.length_append, List.length_replicate, List.length_singleton] at h1; omega
        have hlenS : idx < (s ++ List.replicate k false ++ t).length := by
          simp only [List.length_append, List.length_replicate]; omega
        have hlenR : idx < (List.replicate run false ++ true :: rest).length := by
          simp only [List.length_append, List.length_replicate, List.length_cons]; omega
        have hgetEq : (s ++ List.replicate k false ++ t)[idx]'hlenS =
            (List.replicate run false ++ true :: rest)[idx]'hlenR := by congr 1
        have hidx_sl : idx < (s ++ List.replicate k false).length := by
          simp only [List.length_append, List.length_replicate]; omega
        rw [List.getElem_append_left hidx_sl, List.getElem_append_left (by omega)] at hgetEq
        rw [List.getElem_take, hgetEq]
        by_cases hidx : idx < run
        · rw [List.getElem_append_left (by simpa using hidx),
            List.getElem_append_left (by simpa using hidx)]
        · have heq : idx = run := by omega
          subst heq
          rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp)]; simp
    have hs_eq : s = (List.replicate run false ++ [true]) ++ s.drop (run + 1) := by
      rw [hpref, List.take_append_drop]
    refine ⟨s.drop (run + 1), t, ?_⟩
    rw [hs_eq] at hst
    have hrew : (List.replicate run false ++ [true]) ++
        (s.drop (run + 1) ++ List.replicate k false ++ t) =
        (List.replicate run false ++ [true]) ++ rest := by
      simpa [List.append_assoc] using hst
    exact List.append_cancel_left hrew
  · rintro ⟨s, t, hst⟩
    refine ⟨List.replicate run false ++ true :: s, t, ?_⟩
    simpa [List.append_assoc] using congrArg (List.replicate run false ++ true :: ·) hst

private theorem noConsecFalse_go_eq_true_iff_not_infix {k : ℕ} (hk : 1 ≤ k) :
    ∀ (w : List Bool) (run : ℕ), run < k →
      (noConsecFalse.go k run w = true ↔
        ¬ (List.replicate k false <:+: List.replicate run false ++ w)) := by
  intro w
  induction w with
  | nil =>
      intro run hrun
      simp only [noConsecFalse.go, List.append_nil, true_iff]
      rintro ⟨s, t, hst⟩
      have hlen := congrArg List.length hst
      simp only [List.length_append, List.length_replicate] at hlen; omega
  | cons b rest ih =>
      intro run hrun
      cases b with
      | false =>
          have hrep : List.replicate run false ++ false :: rest =
              List.replicate (run + 1) false ++ rest := by
            rw [List.replicate_succ', List.append_assoc, List.singleton_append]
          rw [hrep]
          simp only [noConsecFalse.go]
          split_ifs with hge
          · rw [show run + 1 = k by omega]
            simp only [false_iff, not_not]
            exact ⟨[], rest, by simp⟩
          · exact ih (run + 1) (by omega)
      | true =>
          simp only [noConsecFalse.go]
          rw [ih 0 (by omega), List.replicate_zero, List.nil_append,
            replicate_false_infix_append_true_iff hrun rest]

/-- Explicit infix specification for `noConsecFalse`: for `k ≥ 1`, `noConsecFalse k w = true` iff
`w` does not contain `k` consecutive `false` entries as a contiguous sublist. -/
theorem noConsecFalse_eq_true_iff_not_infix {k : ℕ} (hk : 1 ≤ k) (w : List Bool) :
    noConsecFalse k w = true ↔ ¬ (List.replicate k false <:+: w) := by
  rw [noConsecFalse_eq_go, noConsecFalse_go_eq_true_iff_not_infix hk w 0 (by omega)]; simp

/-- Indexed specification for `noConsecFalse` on finite binary words `Fin n → Bool`. -/
theorem noConsecFalse_ofFn_iff {k n : ℕ} (hk : 1 ≤ k) (f : Fin n → Bool) :
    noConsecFalse k (List.ofFn f) = true ↔
      ¬ ∃ (i : ℕ) (hi : i + k ≤ n), ∀ r (hr : r < k), f ⟨i + r, by omega⟩ = false := by
  rw [noConsecFalse_eq_true_iff_not_infix hk]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨s, t, hst⟩
    have hlen := congrArg List.length hst
    simp only [List.length_append, List.length_replicate, List.length_ofFn] at hlen
    refine ⟨s.length, by omega, fun r hr ↦ ?_⟩
    have hidx : s.length + r < (s ++ List.replicate k false ++ t).length := by
      simp only [List.length_append, List.length_replicate]; omega
    have hidxR : s.length + r < (List.ofFn f).length := by simp only [List.length_ofFn]; omega
    have hgetEq : (s ++ List.replicate k false ++ t)[s.length + r]'hidx =
        (List.ofFn f)[s.length + r]'hidxR := by congr 1
    have hidx_sl : s.length + r < (s ++ List.replicate k false).length := by
      simp only [List.length_append, List.length_replicate]; omega
    rw [List.getElem_append_left hidx_sl, List.getElem_append_right (Nat.le_add_right _ _),
      List.getElem_replicate, List.getElem_ofFn] at hgetEq
    exact hgetEq.symm
  · rintro ⟨i, hik, hfalse⟩
    refine ⟨(List.ofFn f).take i, (List.ofFn f).drop (i + k), ?_⟩
    apply List.ext_getElem
    · simp only [List.length_append, List.length_take, List.length_replicate, List.length_drop,
        List.length_ofFn]; omega
    · intro idx h1 h2
      rw [List.getElem_ofFn]
      have htake : ((List.ofFn f).take i).length = i := by
        simp only [List.length_take, List.length_ofFn]; omega
      by_cases hlt2 : idx < i + k
      · have hlt_sl : idx < ((List.ofFn f).take i ++ List.replicate k false).length := by
          simp only [List.length_append, List.length_replicate, htake]; omega
        rw [List.getElem_append_left hlt_sl]
        by_cases hlt1 : idx < i
        · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_ofFn]
        · rw [List.getElem_append_right (by omega), List.getElem_replicate]
          have hf := hfalse (idx - i) (by omega)
          have heq : (⟨i + (idx - i), by omega⟩ : Fin n) = ⟨idx, by simpa using h2⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq] at hf; exact hf.symm
      · have hge_sl : ((List.ofFn f).take i ++ List.replicate k false).length ≤ idx := by
          simp only [List.length_append, List.length_replicate, htake]; omega
        rw [List.getElem_append_right hge_sl, List.getElem_drop, List.getElem_ofFn]
        congr 1; apply Fin.ext
        simp only [List.length_append, List.length_replicate, htake]; omega

/-- Count of binary words of length `n` lacking `k` consecutive `false`s. -/
noncomputable def noConsecFalseCount (k n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → Bool)).filter
    (fun f ↦ noConsecFalse k (List.ofFn f) = true)).card

private theorem noConsecFalse_go_all_false_iff (k m : ℕ) (hk : 1 ≤ k) (hm : k ≤ m)
    (w : List Bool) (hw_len : w.length = m) (hw_all : ∀ x ∈ w, x = false) :
    noConsecFalse.go k 0 w = false := by
  suffices ∀ run : ℕ, 1 ≤ m → noConsecFalse.go k run w = true → run + m < k by
    by_contra h
    have ht : noConsecFalse.go k 0 w = true := Bool.eq_true_of_not_eq_false h
    have := this 0 (by omega) ht; omega
  clear hm hk
  induction m generalizing w with
  | zero => intro _ hm _; omega
  | succ m ih =>
      intro run _ hgo
      cases w with
      | nil => simp at hw_len
      | cons b ws =>
          have hb : b = false := hw_all b (by simp)
          subst hb
          simp only [noConsecFalse.go] at hgo
          split_ifs at hgo with h
          rcases m with _ | m'
          · omega
          · have hsub := ih ws (by simpa using hw_len)
              (fun x hx ↦ hw_all x (by simp [hx])) (run + 1) (Nat.succ_pos _) hgo
            omega

private lemma getElem_true_replicate_of_pos (c r : ℕ) (hr : 1 ≤ r)
    (h : r < (true :: List.replicate c false).length) :
    (true :: List.replicate c false)[r]'h = false := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp

private theorem list_ofFn_split_last_true {n : ℕ} (f : Fin n → Bool) (jmax : Fin n)
    (hjmax_true : f jmax = true) (hafter_false : ∀ t : Fin n, jmax < t → f t = false) :
    List.ofFn f =
      List.ofFn (fun u : Fin jmax.1 ↦ f ⟨u.1, by omega⟩) ++
        true :: List.replicate (n - 1 - jmax.1) false := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_cons, List.length_replicate]
    omega
  · intro idx h1 _
    rw [List.getElem_ofFn]
    by_cases hidx : idx < jmax.1
    · rw [List.getElem_append_left (by simpa [List.length_ofFn] using hidx), List.getElem_ofFn]
    · set k₀ := (List.ofFn (fun u : Fin jmax.1 ↦ f ⟨u.1, by omega⟩)).length
      have hk₀ : k₀ = jmax.1 := List.length_ofFn
      have hge : k₀ ≤ idx := by omega
      rw [List.getElem_append_right hge]
      by_cases heq : idx - k₀ = 0
      · have : idx = jmax.1 := by omega
        subst this; simp [hjmax_true]
      · have hlen_idx : idx - k₀ < (true :: List.replicate (n - 1 - jmax.1) false).length := by
          simp only [List.length_cons, List.length_replicate, List.length_ofFn] at h1 ⊢; omega
        have hget : (true :: List.replicate (n - 1 - jmax.1) false)[idx - k₀]'hlen_idx = false :=
          getElem_true_replicate_of_pos (n - 1 - jmax.1) (idx - k₀) (by omega) hlen_idx
        exact (hafter_false ⟨idx, by simpa [List.length_ofFn] using h1⟩
          (by change jmax.1 < idx; omega)).trans hget.symm

private def lastTrueIndex {n : ℕ} (f : Fin n → Bool) (hex : ∃ j : Fin n, f j = true) : Fin n :=
  let S := (Finset.univ : Finset (Fin n)).filter (fun j ↦ f j = true)
  S.max' (let ⟨j, hj⟩ := hex; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)

private theorem lastTrueIndex_true {n : ℕ} (f : Fin n → Bool) (hex : ∃ j : Fin n, f j = true) :
    f (lastTrueIndex f hex) = true := by
  unfold lastTrueIndex
  exact (Finset.mem_filter.mp (Finset.max'_mem
    ((Finset.univ : Finset (Fin n)).filter (fun j ↦ f j = true)) _)).2

private theorem lastTrueIndex_after_false {n : ℕ} (f : Fin n → Bool)
    (hex : ∃ j : Fin n, f j = true) (t : Fin n) (ht : lastTrueIndex f hex < t) :
    f t = false := by
  by_contra ht'
  have htt : f t = true := (Bool.not_eq_false (f t)).mp ht'
  have hle := Finset.le_max' ((Finset.univ : Finset (Fin n)).filter (fun j ↦ f j = true)) t
    (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htt⟩)
  exact Nat.not_le_of_gt ht hle

private theorem lastTrueIndex_eq {n : ℕ} (f : Fin n → Bool) (hex : ∃ j : Fin n, f j = true)
    (j0 : Fin n) (hj0 : f j0 = true) (hmax : ∀ t : Fin n, f t = true → t ≤ j0) :
    lastTrueIndex f hex = j0 := by
  apply le_antisymm
  · apply Finset.max'_le; intro t ht; exact hmax t (Finset.mem_filter.mp ht).2
  · exact Finset.le_max' _ j0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩)

attribute [local irreducible] lastTrueIndex

private theorem valid_word_split_last_true {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    ((Finset.univ : Finset (Fin n → Bool)).filter
      (fun f ↦ noConsecFalse k (List.ofFn f) = true)).card =
      ∑ i ∈ Finset.range k, noConsecFalseCount k (n - 1 - i) := by
  classical
  have hmem : ∀ (f : Fin n → Bool),
      noConsecFalse k (List.ofFn f) = true → ∃ j : Fin n, f j = true := by
    intro f hf
    by_contra hnone
    push Not at hnone
    have hall : ∀ x ∈ List.ofFn f, x = false := by
      intro x hx
      rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩
      exact Bool.eq_false_iff.mpr (hnone j)
    rw [noConsecFalse_eq_go] at hf
    have hfl := noConsecFalse_go_all_false_iff k n hk hn (List.ofFn f) List.length_ofFn hall
    rw [hf] at hfl; cases hfl
  let embed (i : ℕ) (g : Fin (n - 1 - i) → Bool) (u : Fin n) : Bool :=
    if hu : u.1 < n - 1 - i then g ⟨u.1, hu⟩
    else if u.1 = n - 1 - i then true else false
  let bucket (i : ℕ) : Finset (Fin n → Bool) :=
    ((Finset.univ : Finset (Fin (n - 1 - i) → Bool)).filter
      (fun g ↦ noConsecFalse k (List.ofFn g) = true)).image (embed i)
  have hembed_inj : ∀ i : ℕ, i < k → Function.Injective (embed i) := by
    intro i _ g₁ g₂ h
    funext u
    have hu := congrFun h ⟨u.1, by omega⟩
    dsimp only [embed] at hu
    simpa [u.2] using hu
  have hembed_valid : ∀ (i : ℕ) (hi : i < k) (g : Fin (n - 1 - i) → Bool),
      noConsecFalse k (List.ofFn g) = true →
      noConsecFalse k (List.ofFn (embed i g)) = true := by
    intro i hi g hg
    have hsplit : List.ofFn (embed i g) = List.ofFn g ++ true :: List.replicate i false := by
      apply List.ext_getElem
      · simp only [List.length_ofFn, List.length_append, List.length_cons, List.length_replicate]
        omega
      · intro idx h1 _
        rw [List.getElem_ofFn]
        by_cases hidx : idx < n - 1 - i
        · rw [List.getElem_append_left (by simpa [List.length_ofFn] using hidx), List.getElem_ofFn]
          dsimp only [embed]; simp [hidx]
        · set k₀ := (List.ofFn g).length
          have hk₀ : k₀ = n - 1 - i := List.length_ofFn
          have hge : k₀ ≤ idx := by omega
          rw [List.getElem_append_right hge]
          by_cases heq : idx = n - 1 - i
          · dsimp only [embed]; simp [heq]
          · dsimp only [embed]; simp only [hidx, heq, ↓reduceDIte, ↓reduceIte]
            exact (getElem_true_replicate_of_pos i _ (by omega) _).symm
    rw [noConsecFalse_eq_go, hsplit, noConsecFalse_go_append_true_replicate hk,
      Bool.and_eq_true, decide_eq_true_eq]
    rw [noConsecFalse_eq_go] at hg
    exact ⟨hg, hi⟩
  have hpart : ((Finset.univ : Finset (Fin n → Bool)).filter
      (fun f ↦ noConsecFalse k (List.ofFn f) = true)) = (Finset.range k).biUnion bucket := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, bucket, Finset.mem_image]
    constructor
    · intro hf
      set jmax := lastTrueIndex f (hmem f hf)
      have hjmax_true : f jmax = true := lastTrueIndex_true f (hmem f hf)
      have hafter_false : ∀ t : Fin n, jmax < t → f t = false :=
        lastTrueIndex_after_false f (hmem f hf)
      have hsplit := list_ofFn_split_last_true f jmax hjmax_true hafter_false
      have hi_lt : n - 1 - jmax.1 < k := by
        by_contra hi_ge
        rw [noConsecFalse_eq_go, hsplit, noConsecFalse_go_append_true_replicate hk,
          Bool.and_eq_true, decide_eq_true_eq] at hf
        exact hi_ge hf.2
      refine ⟨n - 1 - jmax.1, hi_lt,
        fun u : Fin (n - 1 - (n - 1 - jmax.1)) ↦ f ⟨u.1, by omega⟩, ?_, ?_⟩
      · rw [noConsecFalse_eq_go, hsplit, noConsecFalse_go_append_true_replicate hk,
          Bool.and_eq_true] at hf
        have hprefix : List.ofFn (fun u : Fin (n - 1 - (n - 1 - jmax.1)) ↦ f ⟨u.1, by omega⟩) =
            List.ofFn (fun u : Fin jmax.1 ↦ f ⟨u.1, by omega⟩) := by
          apply List.ext_getElem
          · simp only [List.length_ofFn]; omega
          · intro idx _ _; simp
        rw [noConsecFalse_eq_go, hprefix]; exact hf.1
      · ext u
        dsimp only [embed]
        split_ifs with h1 h2
        · rfl
        · have : u = jmax := Fin.ext (by omega)
          subst this; exact hjmax_true.symm
        · exact (hafter_false u (by change jmax.1 < u.1; omega)).symm
    · rintro ⟨i, hi, g, hg, rfl⟩
      exact hembed_valid i hi g hg
  have hdisj : Set.PairwiseDisjoint (Finset.range k : Set ℕ) bucket := by
    intro i₁ hi₁ i₂ hi₂ hne
    simp only [Finset.coe_range, Set.mem_Iio] at hi₁ hi₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    rcases Finset.mem_image.mp hf₁ with ⟨g₁, _, rfl⟩
    rcases Finset.mem_image.mp hf₂ with ⟨g₂, _, heq⟩
    have hidx1 : embed i₁ g₁ ⟨n - 1 - i₁, by omega⟩ = true := by
      dsimp only [embed]; simp
    have hidx2 : embed i₂ g₂ ⟨n - 1 - i₂, by omega⟩ = true := by
      dsimp only [embed]; simp
    by_cases hlt : i₁ < i₂
    · have hfalse : embed i₂ g₂ ⟨n - 1 - i₁, by omega⟩ = false := by
        dsimp only [embed]
        have h1 : ¬ (n - 1 - i₁ < n - 1 - i₂) := by omega
        have h2 : n - 1 - i₁ ≠ n - 1 - i₂ := by omega
        simp [h1, h2]
      have hsame := congrFun heq ⟨n - 1 - i₁, by omega⟩
      rw [hfalse, hidx1] at hsame; cases hsame
    · have hgt : i₂ < i₁ := by omega
      have hfalse : embed i₁ g₁ ⟨n - 1 - i₂, by omega⟩ = false := by
        dsimp only [embed]
        have h1 : ¬ (n - 1 - i₂ < n - 1 - i₁) := by omega
        have h2 : n - 1 - i₂ ≠ n - 1 - i₁ := by omega
        simp [h1, h2]
      have hsame := congrFun heq ⟨n - 1 - i₂, by omega⟩
      rw [hfalse, hidx2] at hsame; cases hsame
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.card_image_of_injective _ (hembed_inj i (Finset.mem_range.mp hi))]
  rfl

/-- For `k ≥ 1`, there are `kBonacci k (n + k)` binary words of length `n` lacking `k`
consecutive `false`s (`0`s). -/
theorem noConsecFalse_card_eq_kBonacci {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    noConsecFalseCount k n = kBonacci k (n + k) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases hnk : n < k
      · rw [kBonacci_add_eq_two_pow_of_pos hk hnk, noConsecFalseCount]
        have hall : (Finset.univ : Finset (Fin n → Bool)).filter
            (fun f ↦ noConsecFalse k (List.ofFn f) = true) = Finset.univ := by
          rw [Finset.filter_eq_self]
          intro f _
          rw [noConsecFalse_eq_true_iff_not_infix hk]
          rintro ⟨s, t, hst⟩
          have hlen := congrArg List.length hst
          simp only [List.length_append, List.length_replicate, List.length_ofFn] at hlen
          omega
        rw [hall, Finset.card_univ, Fintype.card_fun]; simp
      · have hkn : k ≤ n := Nat.le_of_not_lt hnk
        rw [kBonacci_recur_Icc hk (by omega), finset_sum_Icc_eq_range,
          noConsecFalseCount, valid_word_split_last_true hk hkn]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i < k := Finset.mem_range.mp hi
        rw [ih (n - 1 - i) (by omega), show n - 1 - i + k = n + k - (i + 1) by omega]

/-! #### Replacement Eggs Recurrence, Dunkel's Identity (3), and Theorem 3.4 -/

private theorem eggDropLeavesFrom_replacement_expand (k : ℕ) :
    ∀ (e d : ℕ), e ≤ d →
      eggDropLeavesFrom .replacement k e d =
        1 + ∑ i ∈ Finset.range e, eggDropLeaves .replacement k (d - 1 - i) := by
  intro e
  induction e with
  | zero => intro d _; simp
  | succ e ih =>
      intro d hed
      obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      rw [eggDropLeavesFrom_succ_succ, EggRule.nextEggs_replacement_false,
        EggRule.nextEggs_replacement_true, Nat.add_sub_cancel, ih d' (by omega),
        Finset.sum_range_succ']
      simp only [Nat.sub_zero]
      have hshift : ∑ i ∈ Finset.range e, eggDropLeaves .replacement k (d' - 1 - i) =
          ∑ i ∈ Finset.range e, eggDropLeaves .replacement k (d' + 1 - 1 - (i + 1)) :=
        Finset.sum_congr rfl fun i _ ↦ by congr 1; omega
      rw [hshift, show eggDropLeavesFrom .replacement k k d' = eggDropLeaves .replacement k d'
        from rfl, show d' + 1 - 1 = d' by omega]
      omega

private theorem eggDropLeaves_replacement_recur {k : ℕ} (hk : 1 ≤ k) {d : ℕ} (hd : k ≤ d) :
    eggDropLeaves .replacement k (d + 1) + eggDropLeaves .replacement k (d - k) =
      2 * eggDropLeaves .replacement k d := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_eq_add_one] at hd ⊢
  have h1 : eggDropLeaves .replacement (k' + 1) (d + 1) =
      1 + ∑ i ∈ Finset.range (k' + 1), eggDropLeaves .replacement (k' + 1) (d - i) := by
    simpa [eggDropLeaves] using
      eggDropLeavesFrom_replacement_expand (k' + 1) (k' + 1) (d + 1) (by omega)
  have h2 : eggDropLeaves .replacement (k' + 1) d =
      1 + ∑ i ∈ Finset.range (k' + 1), eggDropLeaves .replacement (k' + 1) (d - 1 - i) := by
    simpa [eggDropLeaves] using eggDropLeavesFrom_replacement_expand (k' + 1) (k' + 1) d hd
  rw [two_mul]
  conv_lhs => rw [h1, Finset.sum_range_succ']
  conv_rhs => arg 2; rw [h2, Finset.sum_range_succ]
  simp only [Nat.sub_zero]
  have heq : ∑ i ∈ Finset.range k', eggDropLeaves .replacement (k' + 1) (d - (i + 1)) =
      ∑ i ∈ Finset.range k', eggDropLeaves .replacement (k' + 1) (d - 1 - i) :=
    Finset.sum_congr rfl fun i _ ↦ by congr 1; omega
  have htail : d - 1 - k' = d - (k' + 1) := by omega
  rw [heq, htail]; omega

private theorem partial_sum_kBonacci_eq_shifted {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    1 + ∑ j ∈ Finset.range d, kBonacci k (j + k) =
      ∑ i ∈ Finset.range (d + k), kBonacci k i := by
  have hsplit : Finset.range (d + k) = Finset.range k ∪ (Finset.range d).image (· + k) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
    constructor
    · intro hx
      by_cases hxk : x < k
      · exact Or.inl hxk
      · exact Or.inr ⟨x - k, by omega, by omega⟩
    · rintro (hx | ⟨y, _, rfl⟩) <;> omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr (by
    intro x h1 h2
    simp only [Finset.mem_range, Finset.mem_image] at h1 h2
    rcases h2 with ⟨y, _, rfl⟩; omega))]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
  have hinit : ∑ i ∈ Finset.range k, kBonacci k i = 1 := by
    have hsplit2 : Finset.range k = Finset.range (k - 1) ∪ {k - 1} := by
      ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton]; omega
    rw [hsplit2, Finset.sum_union
      (Finset.disjoint_left.mpr (by intro x h1 h2; simp at h1 h2; omega)),
      Finset.sum_singleton, kBonacci_sub_one hk]
    have h0 : ∑ i ∈ Finset.range (k - 1), kBonacci k i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ kBonacci_eq_zero_of_lt (Finset.mem_range.mp hi)
    rw [h0, Nat.zero_add]
  rw [hinit]

private theorem kBonacci_sum_recur {k : ℕ} (hk : 1 ≤ k) {d : ℕ} (hd : k ≤ d) :
    (∑ i ∈ Finset.range (d + 1 + k), kBonacci k i) +
      (∑ i ∈ Finset.range ((d - k) + k), kBonacci k i) =
      2 * (∑ i ∈ Finset.range (d + k), kBonacci k i) := by
  have h1 : ∑ i ∈ Finset.range (d + 1 + k), kBonacci k i =
      (∑ i ∈ Finset.range (d + k), kBonacci k i) + kBonacci k (d + k) := by
    rw [show d + 1 + k = (d + k) + 1 by omega, Finset.sum_range_succ]
  have hsplit : Finset.range (d + k) =
      Finset.range ((d - k) + k) ∪ Finset.Ico ((d - k) + k) (d + k) := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range ((d - k) + k)) (Finset.Ico ((d - k) + k) (d + k)) :=
    Finset.disjoint_left.mpr (by simp; omega)
  have hico : ∑ x ∈ Finset.Ico ((d - k) + k) (d + k), kBonacci k x =
      kBonacci k (d + k) := by
    rw [Nat.sub_add_cancel hd, ← kBonacci_add_eq_sum hk d]
  have h2 : ∑ i ∈ Finset.range (d + k), kBonacci k i =
      (∑ i ∈ Finset.range ((d - k) + k), kBonacci k i) + kBonacci k (d + k) := by
    rw [hsplit, Finset.sum_union hdisj, hico]
  omega

theorem eggDropLeaves_replacement_eq_sum_kBonacci {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    eggDropLeaves .replacement k d = ∑ i ∈ Finset.range (d + k), kBonacci k i := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
      by_cases hdk : d ≤ k
      · have hsum : ∑ i ∈ Finset.range d, kBonacci k (i + k) =
            ∑ i ∈ Finset.range d, 2 ^ i :=
          Finset.sum_congr rfl fun i hi ↦
            kBonacci_add_eq_two_pow_of_pos hk (lt_of_lt_of_le (Finset.mem_range.mp hi) hdk)
        rw [← partial_sum_kBonacci_eq_shifted hk, hsum, add_comm, sum_range_two_pow]
        exact eggDropLeavesFrom_sat_le .replacement (fun _ _ ↦ le_rfl)
          (fun _ _ ↦ min_le_left _ _) d k k (by omega)
      · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
        rw [Nat.succ_eq_add_one]
        have h1 := eggDropLeaves_replacement_recur hk (by omega : k ≤ d')
        have h2 := kBonacci_sum_recur hk (by omega : k ≤ d')
        have ih1 := ih d' (by omega)
        have ih2 := ih (d' - k) (by omega)
        omega

/-- Dunkel's partial-sum formula, evaluated in `ℤ`. -/
def dunkelSumZ (k d : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (d / (k + 1) + 1),
    (-1 : ℤ) ^ i * ((Nat.choose (d - i * k) i : ℤ) * (2 : ℤ) ^ (d - i * (k + 1)))

/-- Boundary evaluation of Dunkel's sum at `k = 0`: `dunkelSumZ 0 d = 1` for all `d`. -/
@[simp] theorem dunkelSumZ_zero_k (d : ℕ) : dunkelSumZ 0 d = 1 := by
  have hpow : ((-1 : ℤ) + 2) ^ d =
      ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * (2 : ℤ) ^ (d - i) * (Nat.choose d i : ℤ) :=
    add_pow (-1 : ℤ) 2 d
  rw [dunkelSumZ, Nat.zero_add, Nat.div_one]
  trans ((-1 : ℤ) + 2) ^ d
  · rw [hpow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Nat.mul_zero, Nat.sub_zero, Nat.mul_one]
    ring
  · norm_num

private theorem dunkelSumZ_recur {k d : ℕ} (hk : 1 ≤ k) (hd : k ≤ d) :
    dunkelSumZ k (d + 1) + dunkelSumZ k (d - k) = 2 * dunkelSumZ k d := by
  let M := (d + 1) / (k + 1) + 1
  let term : ℕ → ℕ → ℤ := fun m i ↦
    (-1 : ℤ) ^ i * ((Nat.choose (m - i * k) i : ℤ) * (2 : ℤ) ^ (m - i * (k + 1)))
  have hpad : ∀ m : ℕ, m ≤ d + 1 →
      dunkelSumZ k m = ∑ i ∈ Finset.range M, term m i := by
    intro m hm
    have hdiv_le : m / (k + 1) + 1 ≤ M := by
      have := Nat.div_le_div_right (c := k + 1) hm
      dsimp only [M]; omega
    rw [dunkelSumZ, ← Finset.sum_subset (Finset.range_mono hdiv_le)]
    intro i _ hi
    simp only [Finset.mem_range] at hi
    have hi_ge : m / (k + 1) + 1 ≤ i := Nat.not_lt.mp hi
    have hlt : m < i * (k + 1) := by
      by_contra hle
      have hmul_le : i * (k + 1) ≤ m := Nat.not_lt.mp hle
      have hle2 : i ≤ m / (k + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr hmul_le
      exact Nat.lt_irrefl _ (Nat.lt_of_succ_le (le_trans hi_ge hle2))
    have hi1 : 1 ≤ i := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hi_ge
    have hchoose : Nat.choose (m - i * k) i = 0 := by
      apply Nat.choose_eq_zero_of_lt
      have hmul : i * (k + 1) = i * k + i := by ring
      rw [hmul] at hlt; omega
    simp [term, hchoose]
  rw [hpad (d + 1) le_rfl, hpad (d - k) (by omega), hpad d (by omega)]
  have hM_pos : 1 ≤ M := Nat.succ_pos _
  have htail_zero : term (d - k) (M - 1) = 0 := by
    have hM1_eq : M - 1 = (d + 1) / (k + 1) := rfl
    rw [hM1_eq]
    have hmul : d + 1 < ((d + 1) / (k + 1) + 1) * (k + 1) := by
      simpa [Nat.mul_comm] using Nat.lt_mul_div_succ (d + 1) (Nat.succ_pos k)
    rw [Nat.add_mul, one_mul] at hmul
    have hlt : d - k < ((d + 1) / (k + 1)) * (k + 1) := by
      have hd_lt : d < k + ((d + 1) / (k + 1)) * (k + 1) := by
        rw [Nat.add_comm]
        exact Nat.lt_of_succ_lt_succ (by simpa [Nat.add_assoc] using hmul)
      exact Nat.sub_lt_left_of_lt_add hd hd_lt
    have hchoose : Nat.choose (d - k - ((d + 1) / (k + 1)) * k) ((d + 1) / (k + 1)) = 0 := by
      apply Nat.choose_eq_zero_of_lt
      have hmul2 : ((d + 1) / (k + 1)) * (k + 1) =
          ((d + 1) / (k + 1)) * k + ((d + 1) / (k + 1)) := by ring
      rw [hmul2] at hlt
      by_cases hle_dk : ((d + 1) / (k + 1)) * k ≤ d - k
      · exact Nat.sub_lt_left_of_lt_add hle_dk hlt
      · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_le hle_dk)]
        exact Nat.div_pos (by omega) (Nat.succ_pos k)
    simp [term, hchoose]
  have hshift : ∑ i ∈ Finset.range M, term (d - k) i =
      ∑ j ∈ Finset.range M, if j = 0 then (0 : ℤ) else term (d - k) (j - 1) := by
    conv_lhs => rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ, htail_zero, add_zero]
    conv_rhs => rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ']
    simp
  rw [hshift, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  by_cases hi0 : i = 0
  · subst hi0; simp [term, pow_succ']
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have hmul_eq : i * (k + 1) = i * k + i := by ring
    have hmul_k : (i - 1) * k + k = i * k := by
      calc (i - 1) * k + k = (i - 1) * k + 1 * k := by ring
      _ = ((i - 1) + 1) * k := (Nat.add_mul (i - 1) 1 k).symm
      _ = i * k := by congr 1; omega
    have hsub_dk : d - k - (i - 1) * k = d - i * k := by
      rw [Nat.sub_sub, Nat.add_comm k, hmul_k]
    have hmul_k1 : (i - 1) * (k + 1) + (k + 1) = i * (k + 1) := by
      calc (i - 1) * (k + 1) + (k + 1) = (i - 1) * (k + 1) + 1 * (k + 1) := by ring
      _ = ((i - 1) + 1) * (k + 1) := (Nat.add_mul (i - 1) 1 (k + 1)).symm
      _ = i * (k + 1) := by congr 1; omega
    have hsub_dk2 : d - k - (i - 1) * (k + 1) = d + 1 - i * (k + 1) := by
      rw [Nat.sub_sub, ← hmul_k1]; omega
    by_cases hbound : i * (k + 1) ≤ d + 1
    · have hchoose : (Nat.choose (d + 1 - i * k) i : ℤ) =
          (Nat.choose (d - i * k) i : ℤ) + (Nat.choose (d - i * k) (i - 1) : ℤ) := by
        obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d + 1 - i * k ≠ 0)
        obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero hi0
        subst hi'
        have hmul_i' : (i' + 1) * k = i' * k + k := by ring
        have hmul_i'1 : (i' + 1) * (k + 1) = i' * k + k + i' + 1 := by ring
        have hbound' : i' * k + k + i' + 1 ≤ d + 1 := by rwa [hmul_i'1] at hbound
        have hn'' : d - (i' + 1) * k = n' := by rw [hmul_i'] at hn' ⊢; omega
        rw [hn', hn'']
        norm_cast; rw [Nat.add_comm]; exact Nat.choose_succ_succ n' i'
      have hsub1 : d + 1 - i * (k + 1) = (d - i * (k + 1)) + 1 ∨
          (d < i * (k + 1) ∧ d + 1 = i * (k + 1)) := by omega
      rcases hsub1 with hpos | ⟨hlt, _⟩
      · simp only [term, hi0, ↓reduceIte, hsub_dk, hsub_dk2, hpos, pow_succ]
        rw [hchoose]
        have hsign : (-1 : ℤ) ^ i = -((-1 : ℤ) ^ (i - 1)) := by
          obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0; simp [pow_succ]
        rw [hsign]; ring
      · have hd_lt : Nat.choose (d - i * k) i = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hchoose' : Nat.choose (d + 1 - i * k) i = Nat.choose (d - i * k) (i - 1) := by
          have : (Nat.choose (d + 1 - i * k) i : ℤ) =
              (Nat.choose (d - i * k) i : ℤ) + (Nat.choose (d - i * k) (i - 1) : ℤ) := hchoose
          rw [hd_lt, Nat.cast_zero, zero_add] at this; exact_mod_cast this
        simp only [term, hi0, ↓reduceIte, hd_lt, Nat.cast_zero, zero_mul, mul_zero,
          hsub_dk, hsub_dk2, hchoose']
        have hsign : (-1 : ℤ) ^ i = -((-1 : ℤ) ^ (i - 1)) := by
          obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0; simp [pow_succ]
        rw [hsign]; ring
    · have hgt : d + 1 < i * (k + 1) := by omega
      have hgt2 : d + 1 < i * k + i := by rwa [hmul_eq] at hgt
      have hc1 : Nat.choose (d + 1 - i * k) i = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hc2 : Nat.choose (d - i * k) i = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hd_lt_ik : d < (i - 1) + i * k := by
        have hstep : i * k + (i - 1) + 1 = i * k + i := by omega
        omega
      have hc3 : Nat.choose (d - k - (i - 1) * k) (i - 1) = 0 := by
        rw [hsub_dk]; apply Nat.choose_eq_zero_of_lt
        by_cases hik_le : i * k ≤ d
        · exact Nat.sub_lt_left_of_lt_add hik_le (by rwa [Nat.add_comm] at hd_lt_ik)
        · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_le hik_le)]
          have hi_ne_one : i ≠ 1 := by
            rintro rfl; simp only [one_mul] at hik_le; exact hik_le hd
          omega
      simp [term, hi0, hc1, hc2, hc3]

/-- Dunkel's identity: for `k ≥ 1` and `d ≥ 0`,
`∑ i ∈ range (d + k), kBonacci k i = dunkelSumZ k d`. -/
theorem dunkel_sum_eq {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    (∑ i ∈ Finset.range (d + k), (kBonacci k i : ℤ)) = dunkelSumZ k d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
      by_cases hdk : d ≤ k
      · have hdiv : d / (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
        rw [dunkelSumZ, hdiv, Finset.sum_range_one]
        simp only [pow_zero, one_mul, Nat.zero_mul, Nat.sub_zero, Nat.choose_zero_right,
          Nat.cast_one]
        have hL : ∑ i ∈ Finset.range (d + k), kBonacci k i = 2 ^ d := by
          rw [← partial_sum_kBonacci_eq_shifted hk]
          have hsum : ∑ j ∈ Finset.range d, kBonacci k (j + k) =
              ∑ j ∈ Finset.range d, 2 ^ j :=
            Finset.sum_congr rfl fun j hj ↦
              kBonacci_add_eq_two_pow_of_pos hk (lt_of_lt_of_le (Finset.mem_range.mp hj) hdk)
          rw [hsum, add_comm, sum_range_two_pow]
        exact_mod_cast hL
      · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
        rw [Nat.succ_eq_add_one]
        have hL := kBonacci_sum_recur hk (by omega : k ≤ d')
        have hR := dunkelSumZ_recur hk (by omega : k ≤ d')
        have ih1 := ih d' (by omega)
        have ih2 := ih (d' - k) (by omega)
        have hLZ : (∑ i ∈ Finset.range (d' + 1 + k), (kBonacci k i : ℤ)) +
            (∑ i ∈ Finset.range ((d' - k) + k), (kBonacci k i : ℤ)) =
            2 * ∑ i ∈ Finset.range (d' + k), (kBonacci k i : ℤ) := by exact_mod_cast hL
        linarith

/-- Replacement Eggs closed form for all `k, d : ℕ`:
`(eggDropHeight .replacement k d : ℤ) = -1 + dunkelSumZ k d`. -/
theorem replacementEggDropHeight_eq (k d : ℕ) :
    (eggDropHeight .replacement k d : ℤ) = -1 + dunkelSumZ k d := by
  cases k with
  | zero =>
      have h0 : eggDropHeight .replacement 0 d = 0 := eggDropHeightFrom_zero_eggs .replacement 0 d
      rw [h0, dunkelSumZ_zero_k]
      norm_num
  | succ k' =>
      have hk : 1 ≤ k' + 1 := Nat.succ_pos _
      have h1 := eggDropLeaves_replacement_eq_sum_kBonacci hk d
      have h2 := dunkel_sum_eq hk d
      rw [eggDropLeaves_eq_height_succ] at h1
      have h1Z : (eggDropHeight .replacement (k' + 1) d : ℤ) + 1 =
          ∑ i ∈ Finset.range (d + (k' + 1)), (kBonacci (k' + 1) i : ℤ) := by exact_mod_cast h1
      linarith

/-- End-to-end solvability characterization for Replacement Eggs: an `N`-story building is
solvable with `k` replacement eggs in at most `d` drops iff `(N : ℤ) ≤ -1 + dunkelSumZ k d`. -/
theorem maxEggDropFloors_replacement_iff (k d N : ℕ) :
    (∃ t : DecisionTree,
        SolvesProblem (EggDropProblem.mk .replacement k N).toDecisionProblem t ∧
        ValidEggSupplyAlong (EggDropProblem.mk .replacement k N).toDecisionProblem
          .replacement k t ∧
        ∀ ω : (EggDropProblem.mk .replacement k N).toDecisionProblem.Inst,
          t.dropsUsed
            ((EggDropProblem.mk .replacement k N).toDecisionProblem.experiment ω) ≤ d) ↔
      (N : ℤ) ≤ -1 + dunkelSumZ k d := by
  rw [maxEggDropFloors_iff, ← Int.ofNat_le, replacementEggDropHeight_eq]

/-! ### Exact Computations for Figures 3, 4, Table 2, and Section 1/3 Notation-Slip Witnesses -/

theorem figBKVW_inner : eggDropHeight .standard 2 4 = 10 := by decide
theorem figReplacement_inner : eggDropHeight .replacement 2 4 = 11 := by decide
theorem figBonus_one_four_inner : eggDropHeight .bonus 1 4 = 7 := by decide

theorem table2_standard_exact :
    [1, 2, 3, 4, 5, 6, 7, 8].map (eggDropHeight .standard 2) = [1, 3, 6, 10, 15, 21, 28, 36] ∧
    [1, 2, 3, 4, 5, 6, 7, 8].map (eggDropHeight .standard 3) = [1, 3, 7, 14, 25, 41, 63, 92] ∧
    [1, 2, 3, 4, 5, 6, 7, 8].map (eggDropHeight .standard 4) =
      [1, 3, 7, 15, 30, 56, 98, 162] := by decide

theorem table2_replacement_exact :
    [1, 2, 3, 4, 5, 6, 7, 8].map (eggDropHeight .replacement 2) =
      [1, 3, 6, 11, 19, 32, 53, 87] ∧
    [1, 2, 3, 4, 5, 6, 7, 8].map (eggDropHeight .replacement 3) =
      [1, 3, 7, 14, 27, 51, 95, 176] ∧
    [1, 2, 3, 4, 5, 6, 7, 8].map (eggDropHeight .replacement 4) =
      [1, 3, 7, 15, 30, 59, 115, 223] := by decide

/-- Counterexample witness for the introductory prose slip: with two standard eggs and three
drops, the maximum building height is `6` (not `7`). -/
theorem section1_three_drops_two_eggs_six_not_seven :
    eggDropHeight .standard 2 3 = 6 ∧ eggDropHeight .standard 2 3 ≠ 7 := by decide

/-- Counterexample witness for the saturation typo `2^{d-1}` vs `2^d - 1`: with three standard
eggs and two drops, the maximum building height is `3`, not `2 ^ (2 - 1) = 2`. -/
theorem section3_sat_not_two_pow_sub_one :
    eggDropHeight .standard 3 2 = 3 ∧ eggDropHeight .standard 3 2 ≠ 2 ^ (2 - 1) := by decide

/-- Counterexample witness for the `k`-bonacci initial-value typo `2^k` vs `2^n`: for `k = 2`
and `n = 0`, `kBonacci 2 (0 + 2) = 1`, not `2 ^ 2 = 4`. -/
theorem section3_2_kBonacci_not_two_pow_k :
    kBonacci 2 (0 + 2) = 1 ∧ kBonacci 2 (0 + 2) ≠ 2 ^ 2 := by
  have h : kBonacci 2 (0 + 2) = 1 := by
    simp [kBonacci_add_eq_two_pow (k := 2) (m := 0) (by omega) (by omega)]
  exact ⟨h, by omega⟩

end Papers.arxiv_2208_09576

