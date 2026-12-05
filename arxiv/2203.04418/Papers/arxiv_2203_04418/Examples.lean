module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Nishimura, Efe A. Ok, "A Class of
   Dissimilarity Semimetrics for Preference Relations", arXiv:2203.04418,
   https://arxiv.org/abs/2203.04418, DOI: https://doi.org/10.1287/moor.2022.0351. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2203_04418.Defs
public import Papers.arxiv_2203_04418.FormulasAndKendall

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Motivating Examples and Metric Subclasses

Formalization of the Kemeny–Snell–Bogart (KSB) metric, the modified KSB metric for indifferences,
motivating Examples 1.1 and 1.2 (Figures 1–2, Footnotes 3 and 4), and the metricity subclasses
of Examples 3.1 and 3.2 (including Footnote 8) from Nishimura and Ok (`arXiv:2203.04418`),
verified under standard Lean axioms.

## Main declarations

- `ksbIndicator`, `ksbDist`, `ksbModifiedIndicator`, `ksbModifiedDist`
- `ex11R`, `ex11R1`, `ex11R2`, `ex11R_ksbDist_ex11R1`, `ex11R_ksbDist_ex11R2`,
  `ex11_diff_menus_R1`, `ex11_diff_menus_R2`, `ex11_topDiffDist_R1`, `ex11_topDiffDist_R2`,
  `ex11_topDiffSemimetric_R1`, `ex11_topDiffSemimetric_R2`, `ex11_topDiffSemimetric_lt_iff`
- `ex12R`, `ex12R1`, `ex12R2`, `ex12R_ksbDist_ex12R1`, `ex12R_ksbDist_ex12R2`,
  `ex12R_ksbModifiedDist_ex12R1`, `ex12R_ksbModifiedDist_totalIndiff`, `ex12_diff_menus_R1`,
  `ex12_diff_menus_R2`, `ex12_diff_menus_totalIndiff`, `ex12_topDiffDist_R1`,
  `ex12_topDiffDist_R2`, `ex12_topDiffSemimetric_eq`, `ex12_footnote4_counterexample`,
  `ex12_footnote4_repair`
- `ex31_counterexample`, `ex31_repair`, `ex31_repair_partialOrders`, `partialOrdersMetricSpace`
- `indPart`, `IsRegularPreorder`, `indPart_equivalence`, `sym_subset_indPart`,
  `indPart_eq_sym_of_total`, `exists_preorder_sym_ne_indPart`, `ex32Footnote8R`,
  `ex32Footnote8_indPart_eq`, `regularPreorder_eq_of_maximals_doubleton`, `ex32_counterexample`,
  `ex32_repair`, `ex32_repair_totalPreorders`, `totalPreordersMetricSpace`

## Source correspondence

- Section 1 (`main.tex:106-114`, `142-292`, `441-448`, Figures 1–2, Footnotes 3–4): KSB and
  modified KSB metrics, Examples 1.1 and 1.2
- Section 3.1 (`main.tex:1209-1255`, Footnote 8): Examples 3.1 and 3.2, `indPart`, regular
  preorders, and `MetricSpace` instances on `partialOrdersSet X` and `totalPreordersSet X`

## Formalization Notes

- **Footnote 4 (`main.tex:447-448`)**: For Example 1.2, the printed inequality
  $D^\mu(\succsim, \succsim_1) > D^\mu(\succsim, \succsim_2)$ is reversed; in fact
  $D^\mu(\succsim, \succsim_1) \le D^\mu(\succsim, \succsim_2)$ for every finite measure $\mu$,
  with strict inequality `<` whenever $0 < \mu(\{x_2, x_3, x_4\})$ (including counting measure).
- **Examples 3.1 & 3.2 (`main.tex:1209-1212, 1251-1255`)**: Both examples omit the full-support
  assumption noted at `main.tex:1204` and fail for `Measure.dirac (0 : Fin 2)` (a nonzero finite
  measure); sharp repair holds under `∀ x : X, 0 < μ.real {x}`.
- **Footnote 8 (`main.tex:1231-1235`)**: For the coordinatewise order on
  $\{(0,5), (5,0), (6,1)\}$, the indifference part is $\Delta_X$ (`Eq`), not
  $(X \times X) \setminus \{(y,z), (z,y)\}$.
-/

namespace Papers.arxiv_2203_04418

open MeasureTheory

public section

/-! ### Kemeny–Snell–Bogart and Modified KSB Metrics -/

/-- Indicator `I_R(x, y)` equal to `1` if `x ≿ y` and `0` otherwise. -/
noncomputable def ksbIndicator {X : Type*} (R : AcyclicOrder X) (x y : X) : ℝ :=
  @ite _ (R.rel x y) (Classical.dec _) 1 0

theorem ksbIndicator_def {X : Type*} (R : AcyclicOrder X) (x y : X) :
    ksbIndicator R x y = @ite _ (R.rel x y) (Classical.dec _) 1 0 := by rfl

@[simp]
theorem ksbIndicator_of_rel {X : Type*} {R : AcyclicOrder X} {x y : X} (h : R.rel x y) :
    ksbIndicator R x y = 1 := by
  classical
  rw [ksbIndicator_def, ite_eq_left_iff.mpr fun hn => False.elim (hn h)]

@[simp]
theorem ksbIndicator_of_not_rel {X : Type*} {R : AcyclicOrder X} {x y : X} (h : ¬ R.rel x y) :
    ksbIndicator R x y = 0 := by
  classical
  rw [ksbIndicator_def, ite_eq_right_iff.mpr fun hp => False.elim (h hp)]

/-- Kemeny–Snell–Bogart distance `d_KSB(R₁, R₂)`. -/
noncomputable def ksbDist {X : Type*} [Fintype X] (R₁ R₂ : AcyclicOrder X) : ℝ :=
  ∑ x : X, ∑ y : X, |ksbIndicator R₁ x y - ksbIndicator R₂ x y|

theorem ksbDist_def {X : Type*} [Fintype X] (R₁ R₂ : AcyclicOrder X) :
    ksbDist R₁ R₂ = ∑ x : X, ∑ y : X, |ksbIndicator R₁ x y - ksbIndicator R₂ x y| := by rfl

/-- Modified KSB indicator equal to `1` if `x ≻ y`, `1/2` if `x ∼ y`, and `0` otherwise. -/
noncomputable def ksbModifiedIndicator {X : Type*} (R : AcyclicOrder X) (x y : X) : ℝ :=
  @ite _ (R.asym x y) (Classical.dec _) 1
    (@ite _ (R.sym x y) (Classical.dec _) (1 / 2 : ℝ) 0)

theorem ksbModifiedIndicator_def {X : Type*} (R : AcyclicOrder X) (x y : X) :
    ksbModifiedIndicator R x y = @ite _ (R.asym x y) (Classical.dec _) 1
      (@ite _ (R.sym x y) (Classical.dec _) (1 / 2 : ℝ) 0) := by rfl

theorem ksbModifiedIndicator_of_asym {X : Type*} {R : AcyclicOrder X} {x y : X}
    (h : R.asym x y) : ksbModifiedIndicator R x y = 1 := by
  classical
  rw [ksbModifiedIndicator_def, ite_eq_left_iff.mpr fun hn => False.elim (hn h)]

theorem ksbModifiedIndicator_of_sym {X : Type*} {R : AcyclicOrder X} {x y : X}
    (h : R.sym x y) : ksbModifiedIndicator R x y = 1 / 2 := by
  classical
  have hnot : ¬ R.asym x y :=
    fun ha => (AcyclicOrder.asym_iff.mp ha).2 (AcyclicOrder.sym_iff.mp h).2
  rw [ksbModifiedIndicator_def, ite_eq_right_iff.mpr fun hp => False.elim (hnot hp),
    ite_eq_left_iff.mpr fun hn => False.elim (hn h)]

theorem ksbModifiedIndicator_of_incomp {X : Type*} {R : AcyclicOrder X} {x y : X}
    (h : Incomp R.rel x y) : ksbModifiedIndicator R x y = 0 := by
  classical
  have hinc := incomp_iff.mp h
  have h1 : ¬ R.asym x y := fun ha => hinc.1 (AcyclicOrder.asym_iff.mp ha).1
  have h2 : ¬ R.sym x y := fun hs => hinc.1 (AcyclicOrder.sym_iff.mp hs).1
  rw [ksbModifiedIndicator_def, ite_eq_right_iff.mpr fun hp => False.elim (h1 hp),
    ite_eq_right_iff.mpr fun hp => False.elim (h2 hp)]

/-- Modified KSB distance accounting for symmetric indifference comparisons. -/
noncomputable def ksbModifiedDist {X : Type*} [Fintype X] (R₁ R₂ : AcyclicOrder X) : ℝ :=
  ∑ x : X, ∑ y : X, |ksbModifiedIndicator R₁ x y - ksbModifiedIndicator R₂ x y|

theorem ksbModifiedDist_def {X : Type*} [Fintype X] (R₁ R₂ : AcyclicOrder X) :
    ksbModifiedDist R₁ R₂ =
      ∑ x : X, ∑ y : X, |ksbModifiedIndicator R₁ x y - ksbModifiedIndicator R₂ x y| := by rfl

/-! ### Helper Machinery for Concrete Finite Examples -/

private theorem abs_ksbIndicator_sub_eq {X : Type*} (R₁ R₂ : AcyclicOrder X) (x y : X) :
    |ksbIndicator R₁ x y - ksbIndicator R₂ x y| =
      @ite _ (R₁.rel x y ↔ R₂.rel x y) (Classical.dec _) (0 : ℝ) 1 := by
  classical
  by_cases h1 : R₁.rel x y <;> by_cases h2 : R₂.rel x y <;> simp [h1, h2]

private theorem ksbModifiedIndicator_eq_piecewise {X : Type*} (R : AcyclicOrder X) (x y : X) :
    ksbModifiedIndicator R x y =
      @ite _ (R.asym x y) (Classical.dec _) (1 : ℝ)
        (@ite _ (R.sym x y) (Classical.dec _) (1 / 2 : ℝ) 0) :=
  ksbModifiedIndicator_def R x y

private def finOrderOfPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : AcyclicOrder (Fin n) where
  rel i j := (σ i).1 ≤ (σ j).1
  refl := isReflRel_def.mpr fun _ => le_rfl
  acyclic := isAcyclic_of_trans (isTransRel_def.mpr fun _ _ _ => le_trans)

private theorem finOrderOfPerm_rel {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : Fin n} :
    (finOrderOfPerm σ).rel i j ↔ (σ i).1 ≤ (σ j).1 := by rfl

private theorem finOrderOfPerm_isLinearOrder {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (finOrderOfPerm σ).IsLinearOrder := by
  rw [AcyclicOrder.isLinearOrder_def, AcyclicOrder.isPartialOrder_def,
    AcyclicOrder.isPreorder_def, AcyclicOrder.isAntisymm_def, AcyclicOrder.isTotal_def,
    isTransRel_def, isAntisymmRel_def, isTotalRel_def]
  refine ⟨⟨fun _ _ _ => le_trans, fun i j hij hji => ?_⟩, fun i j => le_total _ _⟩
  exact σ.injective (Fin.ext (le_antisymm hij hji))

private theorem finOrderOfPerm_asym {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : Fin n} :
    (finOrderOfPerm σ).asym i j ↔ (σ i).1 < (σ j).1 := by
  rw [AcyclicOrder.asym_iff, finOrderOfPerm_rel, finOrderOfPerm_rel]
  omega

private theorem finOrderOfPerm_sym {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : Fin n} :
    (finOrderOfPerm σ).sym i j ↔ i = j := by
  rw [AcyclicOrder.sym_iff, finOrderOfPerm_rel, finOrderOfPerm_rel]
  exact ⟨fun ⟨h1, h2⟩ => σ.injective (Fin.ext (le_antisymm h1 h2)),
    fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩

private abbrev Bool4 := Bool × Bool × Bool × Bool

private def toBool4 (S : Finset (Fin 4)) : Bool4 :=
  (decide ((0 : Fin 4) ∈ S), decide ((1 : Fin 4) ∈ S),
    decide ((2 : Fin 4) ∈ S), decide ((3 : Fin 4) ∈ S))

private def ofBool4 (q : Bool4) : Finset (Fin 4) :=
  (if q.1 then {0} else ∅) ∪ (if q.2.1 then {1} else ∅) ∪
    (if q.2.2.1 then {2} else ∅) ∪ (if q.2.2.2 then {3} else ∅)

private def bool4Equiv : Finset (Fin 4) ≃ Bool4 where
  toFun := toBool4
  invFun := ofBool4
  left_inv S := by
    ext i
    have hmem : ∀ (p : Prop) [Decidable p] (a x : Fin 4),
        x ∈ (if p then ({a} : Finset (Fin 4)) else ∅) ↔ (p ∧ x = a) := fun p _ a x => by
      by_cases hp : p <;> simp [hp]
    fin_cases i <;>
      simp only [toBool4, ofBool4, Finset.mem_union, decide_eq_true_eq, hmem] <;>
      tauto
  right_inv q := by
    rcases q with ⟨b0, b1, b2, b3⟩
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private def boolMax4 (r : Fin 4 → Fin 4 → Bool) (q : Bool4) (x : Fin 4) : Bool :=
  let b : Fin 4 → Bool
    | 0 => q.1
    | 1 => q.2.1
    | 2 => q.2.2.1
    | 3 => q.2.2.2
  b x && !(b 0 && r 0 x) && !(b 1 && r 1 x) && !(b 2 && r 2 x) && !(b 3 && r 3 x)

private theorem mem_maximalsFinset_iff_boolMax4 (S : Finset (Fin 4))
    (R : AcyclicOrder (Fin 4)) (r : Fin 4 → Fin 4 → Bool)
    (hr : ∀ x y, R.asym x y ↔ r x y = true) (x : Fin 4) :
    x ∈ maximalsFinset S R.rel ↔ boolMax4 r (toBool4 S) x = true := by
  have hnot : ∀ a b : Bool, (Bool.not (a && b) = true) ↔ ¬ (a = true ∧ b = true) := fun a b => by
    cases a <;> cases b <;> simp
  have hfor : (∀ y ∈ S, ¬ R.asym y x) ↔
      (¬ ((0 : Fin 4) ∈ S ∧ r 0 x = true)) ∧ (¬ ((1 : Fin 4) ∈ S ∧ r 1 x = true)) ∧
        (¬ ((2 : Fin 4) ∈ S ∧ r 2 x = true)) ∧ (¬ ((3 : Fin 4) ∈ S ∧ r 3 x = true)) := by
    simp only [← hr]
    constructor
    · intro h
      refine ⟨fun h0 => h 0 h0.1 h0.2, fun h1 => h 1 h1.1 h1.2,
        fun h2 => h 2 h2.1 h2.2, fun h3 => h 3 h3.1 h3.2⟩
    · rintro ⟨h0, h1, h2, h3⟩ y hyS hyx
      fin_cases y
      · exact h0 ⟨hyS, hyx⟩
      · exact h1 ⟨hyS, hyx⟩
      · exact h2 ⟨hyS, hyx⟩
      · exact h3 ⟨hyS, hyx⟩
  rw [mem_maximalsFinset, ← AcyclicOrder.asym_eq_asymPart, hfor]
  fin_cases x <;>
    · simp only [boolMax4, toBool4, Bool.and_eq_true]
      simp only [hnot, decide_eq_true_eq]
      tauto

private def sumBool4 (f : Bool4 → ℕ) : ℕ :=
  (f (false, false, false, false) + f (false, false, false, true) +
    f (false, false, true, false) + f (false, false, true, true)) +
  (f (false, true, false, false) + f (false, true, false, true) +
    f (false, true, true, false) + f (false, true, true, true)) +
  ((f (true, false, false, false) + f (true, false, false, true) +
    f (true, false, true, false) + f (true, false, true, true)) +
  (f (true, true, false, false) + f (true, true, false, true) +
    f (true, true, true, false) + f (true, true, true, true)))

private theorem sum_bool (f : Bool → ℕ) : (∑ b : Bool, f b) = f false + f true := by
  have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [huniv, Finset.sum_pair Bool.false_ne_true]

private theorem card_filter_finset4 (P : Finset (Fin 4) → Prop) (Q : Bool4 → Bool)
    (hPQ : ∀ S : Finset (Fin 4), P S ↔ Q (toBool4 S) = true) :
    (@Finset.filter (Finset (Fin 4)) P (Classical.decPred _) Finset.univ).card =
      sumBool4 (fun q => if Q q = true then 1 else 0) := by
  classical
  have h1 : (@Finset.filter (Finset (Fin 4)) P (Classical.decPred _) Finset.univ).card =
      ∑ S : Finset (Fin 4), if Q (bool4Equiv S) = true then 1 else 0 := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    change (if P S then 1 else 0) = if Q (toBool4 S) = true then 1 else 0
    simp [hPQ S]
  rw [h1, Equiv.sum_comp bool4Equiv (fun q : Bool4 => if Q q = true then 1 else 0)]
  change (∑ q : Bool4, if Q q = true then 1 else 0) = _
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, sum_bool]
  simp only [sumBool4]
  ring

/-! ### Motivating Example on Five Alternatives -/

/-- Baseline linear order `0 > 1 > 2 > 3 > 4` on `Fin 5`. -/
def ex11R : AcyclicOrder (Fin 5) :=
  finOrderOfPerm 1

/-- Linear order `1 > 0 > 2 > 3 > 4` on `Fin 5` obtained by swapping `0` and `1`. -/
def ex11R1 : AcyclicOrder (Fin 5) :=
  finOrderOfPerm (Equiv.swap 0 1)

/-- Linear order `0 > 1 > 2 > 4 > 3` on `Fin 5` obtained by swapping `3` and `4`. -/
def ex11R2 : AcyclicOrder (Fin 5) :=
  finOrderOfPerm (Equiv.swap 3 4)

@[simp]
theorem ex11R_rel {i j : Fin 5} : ex11R.rel i j ↔ i.1 ≤ j.1 := by rfl

@[simp]
theorem ex11R1_rel {i j : Fin 5} :
    ex11R1.rel i j ↔ (Equiv.swap (0 : Fin 5) 1 i).1 ≤ (Equiv.swap (0 : Fin 5) 1 j).1 := by
  rfl

@[simp]
theorem ex11R2_rel {i j : Fin 5} :
    ex11R2.rel i j ↔ (Equiv.swap (3 : Fin 5) 4 i).1 ≤ (Equiv.swap (3 : Fin 5) 4 j).1 := by
  rfl

/-- `ex11R` is a linear order on `Fin 5`. -/
theorem ex11R_isLinearOrder : ex11R.IsLinearOrder := finOrderOfPerm_isLinearOrder 1

/-- `ex11R1` is a linear order on `Fin 5`. -/
theorem ex11R1_isLinearOrder : ex11R1.IsLinearOrder :=
  finOrderOfPerm_isLinearOrder (Equiv.swap 0 1)

/-- `ex11R2` is a linear order on `Fin 5`. -/
theorem ex11R2_isLinearOrder : ex11R2.IsLinearOrder :=
  finOrderOfPerm_isLinearOrder (Equiv.swap 3 4)

private theorem ex11R_asym {i j : Fin 5} : ex11R.asym i j ↔ i.1 < j.1 :=
  finOrderOfPerm_asym 1

private theorem ex11R1_asym {i j : Fin 5} :
    ex11R1.asym i j ↔ (Equiv.swap (0 : Fin 5) 1 i).1 < (Equiv.swap (0 : Fin 5) 1 j).1 :=
  finOrderOfPerm_asym (Equiv.swap 0 1)

private theorem ex11R2_asym {i j : Fin 5} :
    ex11R2.asym i j ↔ (Equiv.swap (3 : Fin 5) 4 i).1 < (Equiv.swap (3 : Fin 5) 4 j).1 :=
  finOrderOfPerm_asym (Equiv.swap 3 4)

/-- `d_KSB(ex11R, ex11R1) = 2` on `Fin 5`. -/
theorem ex11R_ksbDist_ex11R1 : ksbDist ex11R ex11R1 = 2 := by
  rw [ksbDist_def]
  simp_rw [abs_ksbIndicator_sub_eq]
  have h : ∀ i j : Fin 5,
      (ex11R.rel i j ↔ ex11R1.rel i j) ↔ ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) := by
    intro i j; simp only [ex11R_rel, ex11R1_rel]; revert i j; decide
  simp_rw [h, Fin.sum_univ_five]
  simp; norm_num

/-- `d_KSB(ex11R, ex11R2) = 2` on `Fin 5`. -/
theorem ex11R_ksbDist_ex11R2 : ksbDist ex11R ex11R2 = 2 := by
  rw [ksbDist_def]
  simp_rw [abs_ksbIndicator_sub_eq]
  have h : ∀ i j : Fin 5,
      (ex11R.rel i j ↔ ex11R2.rel i j) ↔ ¬ ((i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3)) := by
    intro i j; simp only [ex11R_rel, ex11R2_rel]; revert i j; decide
  simp_rw [h, Fin.sum_univ_five]
  simp; norm_num

private theorem ex11_symmDiff_R1 (S : Finset (Fin 5)) :
    symmDiff (maximalsFinset S ex11R.rel) (maximalsFinset S ex11R1.rel) =
      if (0 : Fin 5) ∈ S ∧ (1 : Fin 5) ∈ S then ({0, 1} : Finset (Fin 5)) else ∅ := by
  by_cases h01 : (0 : Fin 5) ∈ S ∧ (1 : Fin 5) ∈ S
  · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn h01)]
    have hm0 : maximalsFinset S ex11R.rel = {0} := by
      ext x
      simp only [mem_maximalsFinset, Finset.mem_singleton, ← AcyclicOrder.asym_eq_asymPart,
        ex11R_asym]
      refine ⟨fun ⟨_, hx⟩ => ?_, ?_⟩
      · by_contra hx0
        exact hx 0 h01.1 (by omega)
      · rintro rfl
        exact ⟨h01.1, fun y _ hy => by omega⟩
    have hm1 : maximalsFinset S ex11R1.rel = {1} := by
      ext x
      simp only [mem_maximalsFinset, Finset.mem_singleton, ← AcyclicOrder.asym_eq_asymPart,
        ex11R1_asym]
      refine ⟨fun ⟨_, hx⟩ => ?_, ?_⟩
      · by_contra hx1
        have hpos : (Equiv.swap (0 : Fin 5) 1 x).1 ≠ 0 := fun h0 =>
          hx1 ((Equiv.swap (0 : Fin 5) 1).injective (Fin.ext (by simp [h0])))
        exact hx 1 h01.2 (by simp; omega)
      · rintro rfl
        exact ⟨h01.2, fun y _ hy => by simp at hy⟩
    rw [hm0, hm1]
    decide
  · rw [ite_eq_right_iff.mpr fun hp => False.elim (h01 hp)]
    have hagree : ∀ x y : Fin 5, x ∈ S → y ∈ S →
        ((Equiv.swap (0 : Fin 5) 1 y).1 < (Equiv.swap (0 : Fin 5) 1 x).1 ↔ y.1 < x.1) := by
      intro x y hxS hyS
      fin_cases x <;> fin_cases y <;>
        first
        | decide
        | exact False.elim (h01 ⟨hxS, hyS⟩)
        | exact False.elim (h01 ⟨hyS, hxS⟩)
    have heq : maximalsFinset S ex11R.rel = maximalsFinset S ex11R1.rel := by
      ext x
      simp only [mem_maximalsFinset, ← AcyclicOrder.asym_eq_asymPart, ex11R_asym, ex11R1_asym]
      exact and_congr_right fun hxS =>
        forall₂_congr fun y hyS => not_congr (hagree x y hxS hyS).symm
    rw [heq, symmDiff_self, Finset.bot_eq_empty]

private theorem ex11_symmDiff_R2 (S : Finset (Fin 5)) :
    symmDiff (maximalsFinset S ex11R.rel) (maximalsFinset S ex11R2.rel) =
      if S = ({3, 4} : Finset (Fin 5)) then ({3, 4} : Finset (Fin 5)) else ∅ := by
  by_cases hS : S = ({3, 4} : Finset (Fin 5))
  · subst hS
    rw [ite_eq_left_iff.mpr fun hn => False.elim (hn rfl)]
    have hm : maximalsFinset ({3, 4} : Finset (Fin 5)) ex11R.rel = {3} := by
      ext x
      simp only [mem_maximalsFinset, Finset.mem_insert, Finset.mem_singleton,
        ← AcyclicOrder.asym_eq_asymPart, ex11R_asym]
      fin_cases x <;> simp
    have hm2 : maximalsFinset ({3, 4} : Finset (Fin 5)) ex11R2.rel = {4} := by
      ext x
      simp only [mem_maximalsFinset, Finset.mem_insert, Finset.mem_singleton,
        ← AcyclicOrder.asym_eq_asymPart, ex11R2_asym]
      fin_cases x <;> simp
    rw [hm, hm2]
    decide
  · rw [ite_eq_right_iff.mpr fun hp => False.elim (hS hp)]
    have hnot34 : (0 : Fin 5) ∈ S ∨ (1 : Fin 5) ∈ S ∨ (2 : Fin 5) ∈ S ∨
        ¬ ((3 : Fin 5) ∈ S ∧ (4 : Fin 5) ∈ S) := by
      by_contra hbad
      push Not at hbad
      rcases hbad with ⟨h0, h1, h2, h34⟩
      apply hS; ext a; fin_cases a
      · simp [h0]
      · simp [h1]
      · simp [h2]
      · simp [h34.1]
      · simp [h34.2]
    have hagree : ∀ x y : Fin 5, ¬ ((x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3)) →
        ((Equiv.swap (3 : Fin 5) 4 y).1 < (Equiv.swap (3 : Fin 5) 4 x).1 ↔ y.1 < x.1) := by
      intro x y hne
      fin_cases x <;> fin_cases y <;> first | decide | exact False.elim (hne (by decide))
    have heq : maximalsFinset S ex11R.rel = maximalsFinset S ex11R2.rel := by
      ext x
      simp only [mem_maximalsFinset, ← AcyclicOrder.asym_eq_asymPart, ex11R_asym, ex11R2_asym]
      refine and_congr_right fun hxS => ?_
      have htop_imp : ∀ {a : Fin 5}, a ∈ S → a.1 < 3 →
          ((∀ y ∈ S, ¬ y.1 < x.1) ↔
            (∀ y ∈ S, ¬ (Equiv.swap (3 : Fin 5) 4 y).1 < (Equiv.swap (3 : Fin 5) 4 x).1)) := by
        intro a haS ha3
        have ha_orig : a.1 < (3 : Fin 5).1 ∧ a.1 < (4 : Fin 5).1 := by omega
        have ha_swap : (Equiv.swap (3 : Fin 5) 4 a).1 < (Equiv.swap (3 : Fin 5) 4 3).1 ∧
            (Equiv.swap (3 : Fin 5) 4 a).1 < (Equiv.swap (3 : Fin 5) 4 4).1 := by
          fin_cases a
          · decide
          · decide
          · decide
          · exact False.elim (Nat.not_lt.mpr (by decide) ha3)
          · exact False.elim (Nat.not_lt.mpr (by decide) ha3)
        constructor <;> intro hx y hyS hlt
        · by_cases hxy : (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3)
          · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hx a haS ha_orig.1
            · exact hx a haS ha_orig.2
          · exact hx y hyS ((hagree x y hxy).mp hlt)
        · by_cases hxy : (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3)
          · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hx a haS ha_swap.1
            · exact hx a haS ha_swap.2
          · exact hx y hyS ((hagree x y hxy).mpr hlt)
      rcases hnot34 with h0 | h1 | h2 | hn34
      · exact htop_imp h0 (by decide)
      · exact htop_imp h1 (by decide)
      · exact htop_imp h2 (by decide)
      · refine forall₂_congr fun y hyS => not_congr (hagree x y ?_).symm
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hn34 ⟨hxS, hyS⟩
        · exact hn34 ⟨hyS, hxS⟩
    rw [heq, symmDiff_self, Finset.bot_eq_empty]

private theorem ex11_symmDiff_R1_ne_iff (S : Finset (Fin 5)) :
    maximalsFinset S ex11R.rel ≠ maximalsFinset S ex11R1.rel ↔
      (0 : Fin 5) ∈ S ∧ (1 : Fin 5) ∈ S := by
  rw [ne_eq, ← symmDiff_eq_bot, Finset.bot_eq_empty, ex11_symmDiff_R1]
  by_cases h : (0 : Fin 5) ∈ S ∧ (1 : Fin 5) ∈ S
  · simp [h]
  · simp [h]

private theorem ex11_symmDiff_R2_ne_iff (S : Finset (Fin 5)) :
    maximalsFinset S ex11R.rel ≠ maximalsFinset S ex11R2.rel ↔
      S = ({3, 4} : Finset (Fin 5)) := by
  rw [ne_eq, ← symmDiff_eq_bot, Finset.bot_eq_empty, ex11_symmDiff_R2]
  by_cases h : S = ({3, 4} : Finset (Fin 5))
  · simp [h]
  · simp [h]

private theorem card_fin5_mem_0_and_1 :
    (@Finset.filter (Finset (Fin 5)) (fun S => (0 : Fin 5) ∈ S ∧ (1 : Fin 5) ∈ S)
      (Classical.decPred _) Finset.univ).card = 8 := by
  classical
  have hbij : (Finset.univ.filter
      fun S : Finset (Fin 5) => (0 : Fin 5) ∈ S ∧ (1 : Fin 5) ∈ S).card =
      (({2, 3, 4} : Finset (Fin 5)).powerset).card := by
    refine Finset.card_bij (fun S _ => S \ {0, 1})
      (fun S _ => Finset.mem_powerset.mpr fun a ha => by
        rw [Finset.mem_sdiff] at ha; fin_cases a <;> simp_all)
      (fun S₁ h₁ S₂ h₂ heq => by
        have h1 := (Finset.mem_filter.mp h₁).2
        have h2 := (Finset.mem_filter.mp h₂).2
        ext a
        have ha := Finset.ext_iff.mp heq a
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ha
        fin_cases a <;> simp_all)
      (fun T hT => ⟨insert 0 (insert 1 T),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp⟩,
        by
          have hTsub := Finset.mem_powerset.mp hT
          ext a
          have ha0 : a ∈ T → a ≠ 0 := fun ha h0 => by
            have := hTsub (h0 ▸ ha); simp at this
          have ha1 : a ∈ T → a ≠ 1 := fun ha h1 => by
            have := hTsub (h1 ▸ ha); simp at this
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          tauto⟩)
  rw [Finset.card_powerset] at hbij
  have h3 : ({2, 3, 4} : Finset (Fin 5)).card = 3 := by decide
  rw [h3] at hbij
  convert hbij

/-- `ex11R` and `ex11R1` induce different maximal choices on `8` menus of size `≥ 2`. -/
theorem ex11_diff_menus_R1 :
    (@Finset.filter (Finset (Fin 5))
      (fun S => 2 ≤ S.card ∧ maximalsFinset S ex11R.rel ≠ maximalsFinset S ex11R1.rel)
      (Classical.decPred _) Finset.univ).card = 8 := by
  classical
  have heq : (@Finset.filter (Finset (Fin 5))
      (fun S => 2 ≤ S.card ∧ maximalsFinset S ex11R.rel ≠ maximalsFinset S ex11R1.rel)
      (Classical.decPred _) Finset.univ) =
      (@Finset.filter (Finset (Fin 5)) (fun S => (0 : Fin 5) ∈ S ∧ (1 : Fin 5) ∈ S)
        (Classical.decPred _) Finset.univ) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ex11_symmDiff_R1_ne_iff]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    have hsub : ({0, 1} : Finset (Fin 5)) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> tauto
    calc 2 = ({0, 1} : Finset (Fin 5)).card := by decide
      _ ≤ S.card := Finset.card_le_card hsub
  rw [heq, card_fin5_mem_0_and_1]

/-- `ex11R` and `ex11R2` induce different maximal choices on `1` menu of size `≥ 2`. -/
theorem ex11_diff_menus_R2 :
    (@Finset.filter (Finset (Fin 5))
      (fun S => 2 ≤ S.card ∧ maximalsFinset S ex11R.rel ≠ maximalsFinset S ex11R2.rel)
      (Classical.decPred _) Finset.univ).card = 1 := by
  classical
  have heq : (@Finset.filter (Finset (Fin 5))
      (fun S => 2 ≤ S.card ∧ maximalsFinset S ex11R.rel ≠ maximalsFinset S ex11R2.rel)
      (Classical.decPred _) Finset.univ) = {({3, 4} : Finset (Fin 5))} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      ex11_symmDiff_R2_ne_iff]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    subst h; decide
  rw [heq, Finset.card_singleton]

/-- Exact formula `D^μ(ex11R, ex11R1) = 8 * μ({0, 1})`. -/
theorem ex11_topDiffSemimetric_R1 (μ : Measure (Fin 5)) :
    topDiffSemimetric μ ex11R ex11R1 = 8 * μ.real ({0, 1} : Set (Fin 5)) := by
  classical
  rw [topDiffSemimetric_def]
  have hterm : ∀ S : Finset (Fin 5),
      μ.real ((symmDiff (maximalsFinset S ex11R.rel) (maximalsFinset S ex11R1.rel) :
        Finset (Fin 5)) : Set (Fin 5)) =
        if (0 : Fin 5) ∈ S ∧ (1 : Fin 5) ∈ S then μ.real ({0, 1} : Set (Fin 5)) else 0 := by
    intro S; rw [ex11_symmDiff_R1]; split_ifs <;> simp
  simp_rw [hterm, Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter fun S : Finset (Fin 5) =>
      (0 : Fin 5) ∈ S ∧ (1 : Fin 5) ∈ S).card = 8 := by
    convert card_fin5_mem_0_and_1
  rw [hc]; norm_num

/-- Exact formula `D^μ(ex11R, ex11R2) = μ({3, 4})`. -/
theorem ex11_topDiffSemimetric_R2 (μ : Measure (Fin 5)) :
    topDiffSemimetric μ ex11R ex11R2 = μ.real ({3, 4} : Set (Fin 5)) := by
  classical
  rw [topDiffSemimetric_def]
  have hterm : ∀ S : Finset (Fin 5),
      μ.real ((symmDiff (maximalsFinset S ex11R.rel) (maximalsFinset S ex11R2.rel) :
        Finset (Fin 5)) : Set (Fin 5)) =
        if S = ({3, 4} : Finset (Fin 5)) then μ.real ({3, 4} : Set (Fin 5)) else 0 := by
    intro S; rw [ex11_symmDiff_R2]; split_ifs <;> simp
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
  simp

/-- Counting-measure distance `D(ex11R, ex11R1) = 16`. -/
theorem ex11_topDiffDist_R1 : topDiffDist ex11R ex11R1 = 16 := by
  rw [topDiffDist_def, ex11_topDiffSemimetric_R1]
  have hset : ({0, 1} : Set (Fin 5)) = (({0, 1} : Finset (Fin 5)) : Set (Fin 5)) := by simp
  rw [hset, Measure.real, Measure.count_apply_finset, ENNReal.toReal_natCast]
  norm_num

/-- Counting-measure distance `D(ex11R, ex11R2) = 2`. -/
theorem ex11_topDiffDist_R2 : topDiffDist ex11R ex11R2 = 2 := by
  rw [topDiffDist_def, ex11_topDiffSemimetric_R2]
  have hset : ({3, 4} : Set (Fin 5)) = (({3, 4} : Finset (Fin 5)) : Set (Fin 5)) := by simp
  rw [hset, Measure.real, Measure.count_apply_finset, ENNReal.toReal_natCast]
  norm_num

/-- Strict inequality `D^μ(ex11R, ex11R2) < D^μ(ex11R, ex11R1)` holds if and only if
`(1 / 8) * μ({3, 4}) < μ({0, 1})`. -/
theorem ex11_topDiffSemimetric_lt_iff (μ : Measure (Fin 5)) :
    topDiffSemimetric μ ex11R ex11R2 < topDiffSemimetric μ ex11R ex11R1 ↔
      (1 / 8 : ℝ) * μ.real ({3, 4} : Set (Fin 5)) < μ.real ({0, 1} : Set (Fin 5)) := by
  rw [ex11_topDiffSemimetric_R1, ex11_topDiffSemimetric_R2]
  constructor <;> intro h <;> linarith

/-! ### Motivating Example on Four Alternatives -/

/-- Linear order `0 > 1 > 2 > 3` on `Fin 4`. -/
def ex12R : AcyclicOrder (Fin 4) :=
  finOrderOfPerm 1

/-- Linear order `0 > 3 > 2 > 1` on `Fin 4` obtained by swapping `1` and `3`. -/
def ex12R1 : AcyclicOrder (Fin 4) :=
  finOrderOfPerm (Equiv.swap 1 3)

/-- Complete incomparability partial order `Δ` on `Fin 4`. -/
def ex12R2 : AcyclicOrder (Fin 4) :=
  diagOrder (Fin 4)

@[simp]
theorem ex12R_rel {i j : Fin 4} : ex12R.rel i j ↔ i.1 ≤ j.1 := by rfl

@[simp]
theorem ex12R1_rel {i j : Fin 4} :
    ex12R1.rel i j ↔ (Equiv.swap (1 : Fin 4) 3 i).1 ≤ (Equiv.swap (1 : Fin 4) 3 j).1 := by
  rfl

@[simp]
theorem ex12R2_rel {i j : Fin 4} : ex12R2.rel i j ↔ i = j := diagOrder_rel

/-- `ex12R` is a linear order on `Fin 4`. -/
theorem ex12R_isLinearOrder : ex12R.IsLinearOrder := finOrderOfPerm_isLinearOrder 1

/-- `ex12R1` is a linear order on `Fin 4`. -/
theorem ex12R1_isLinearOrder : ex12R1.IsLinearOrder :=
  finOrderOfPerm_isLinearOrder (Equiv.swap 1 3)

/-- `ex12R` is a partial order on `Fin 4`. -/
theorem ex12R_isPartialOrder : ex12R.IsPartialOrder :=
  (AcyclicOrder.isLinearOrder_def.mp ex12R_isLinearOrder).1

/-- `ex12R1` is a partial order on `Fin 4`. -/
theorem ex12R1_isPartialOrder : ex12R1.IsPartialOrder :=
  (AcyclicOrder.isLinearOrder_def.mp ex12R1_isLinearOrder).1

/-- `ex12R2` is a partial order on `Fin 4`. -/
theorem ex12R2_isPartialOrder : ex12R2.IsPartialOrder := diagOrder_isPartialOrder (Fin 4)

private theorem ex12R_asym {i j : Fin 4} : ex12R.asym i j ↔ i.1 < j.1 :=
  finOrderOfPerm_asym 1

private theorem ex12R1_asym {i j : Fin 4} :
    ex12R1.asym i j ↔ (Equiv.swap (1 : Fin 4) 3 i).1 < (Equiv.swap (1 : Fin 4) 3 j).1 :=
  finOrderOfPerm_asym (Equiv.swap 1 3)

private theorem ex12R_sym {i j : Fin 4} : ex12R.sym i j ↔ i = j :=
  finOrderOfPerm_sym 1

private theorem ex12R1_sym {i j : Fin 4} : ex12R1.sym i j ↔ i = j :=
  finOrderOfPerm_sym (Equiv.swap 1 3)

private theorem ex12R2_asym {i j : Fin 4} : ¬ ex12R2.asym i j := diagOrder_asym

/-- `d_KSB(ex12R, ex12R1) = 6` on `Fin 4`. -/
theorem ex12R_ksbDist_ex12R1 : ksbDist ex12R ex12R1 = 6 := by
  rw [ksbDist_def]
  simp_rw [abs_ksbIndicator_sub_eq]
  have h : ∀ i j : Fin 4,
      (ex12R.rel i j ↔ ex12R1.rel i j) ↔
        ¬ (i ≠ j ∧ (i = 1 ∨ i = 2 ∨ i = 3) ∧ (j = 1 ∨ j = 2 ∨ j = 3)) := by
    intro i j; simp only [ex12R_rel, ex12R1_rel]; revert i j; decide
  simp_rw [h, Fin.sum_univ_four]
  simp; norm_num

/-- `d_KSB(ex12R, ex12R2) = 6` on `Fin 4`. -/
theorem ex12R_ksbDist_ex12R2 : ksbDist ex12R ex12R2 = 6 := by
  rw [ksbDist_def]
  simp_rw [abs_ksbIndicator_sub_eq]
  have h : ∀ i j : Fin 4, (ex12R.rel i j ↔ ex12R2.rel i j) ↔ ¬ (i.1 < j.1) := by
    intro i j; simp only [ex12R_rel, ex12R2_rel]; revert i j; decide
  simp_rw [h, Fin.sum_univ_four]
  simp; norm_num

/-- Modified KSB distance `d_KSB^mod(ex12R, ex12R1) = 6` on `Fin 4`. -/
theorem ex12R_ksbModifiedDist_ex12R1 : ksbModifiedDist ex12R ex12R1 = 6 := by
  rw [ksbModifiedDist_def]
  have h1 : ∀ i j : Fin 4, ksbModifiedIndicator ex12R i j =
      if i.1 < j.1 then 1 else if i = j then (1 / 2 : ℝ) else 0 := fun i j => by
    rw [ksbModifiedIndicator_eq_piecewise, ex12R_asym, ex12R_sym]
    split_ifs <;> rfl
  have h2 : ∀ i j : Fin 4, ksbModifiedIndicator ex12R1 i j =
      if (Equiv.swap (1 : Fin 4) 3 i).1 < (Equiv.swap (1 : Fin 4) 3 j).1
      then 1 else if i = j then (1 / 2 : ℝ) else 0 := fun i j => by
    rw [ksbModifiedIndicator_eq_piecewise, ex12R1_asym, ex12R1_sym]
    split_ifs <;> rfl
  simp_rw [h1, h2, Fin.sum_univ_four]
  simp [Equiv.swap_apply_def]; norm_num

/-- Modified KSB distance `d_KSB^mod(ex12R, totalIndiffOrder (Fin 4)) = 6`. -/
theorem ex12R_ksbModifiedDist_totalIndiff :
    ksbModifiedDist ex12R (totalIndiffOrder (Fin 4)) = 6 := by
  rw [ksbModifiedDist_def]
  have hsym : ∀ i j : Fin 4, (totalIndiffOrder (Fin 4)).sym i j := fun _ _ =>
    AcyclicOrder.sym_iff.mpr ⟨totalIndiffOrder_rel, totalIndiffOrder_rel⟩
  have h1 : ∀ i j : Fin 4, ksbModifiedIndicator ex12R i j =
      if i.1 < j.1 then 1 else if i = j then (1 / 2 : ℝ) else 0 := fun i j => by
    rw [ksbModifiedIndicator_eq_piecewise, ex12R_asym, ex12R_sym]
    split_ifs <;> rfl
  have h2 : ∀ i j : Fin 4, ksbModifiedIndicator (totalIndiffOrder (Fin 4)) i j = 1 / 2 :=
    fun i j => ksbModifiedIndicator_of_sym (hsym i j)
  simp_rw [h1, h2, Fin.sum_univ_four]
  simp; norm_num

private def rEx12 (x y : Fin 4) : Bool := decide (x.1 < y.1)

private def swap13 (x : Fin 4) : ℕ :=
  if x = 1 then 3 else if x = 3 then 1 else x.1

private def rEx12_1 (x y : Fin 4) : Bool := decide (swap13 x < swap13 y)

private def boolAt4 (q : Bool4) : Fin 4 → Bool
  | 0 => q.1
  | 1 => q.2.1
  | 2 => q.2.2.1
  | 3 => q.2.2.2

private theorem rEx12_1_iff {x y : Fin 4} : ex12R1.asym x y ↔ rEx12_1 x y = true := by
  rw [ex12R1_asym]
  simp only [rEx12_1, swap13]
  fin_cases x <;> fin_cases y <;> decide

private theorem mem_maximalsFinset_ex12R2 (S : Finset (Fin 4)) (x : Fin 4) :
    x ∈ maximalsFinset S ex12R2.rel ↔ boolAt4 (toBool4 S) x = true := by
  rw [mem_maximalsFinset, ← AcyclicOrder.asym_eq_asymPart]
  have hS : x ∈ S ↔ boolAt4 (toBool4 S) x = true := by
    fin_cases x <;> simp [boolAt4, toBool4]
  simp only [ex12R2_asym, not_false_eq_true, implies_true, and_true, hS]

private theorem ex12_mem_symmDiff_R1_bool (S : Finset (Fin 4)) (x : Fin 4) :
    x ∈ symmDiff (maximalsFinset S ex12R.rel) (maximalsFinset S ex12R1.rel) ↔
      (boolMax4 rEx12 (toBool4 S) x != boolMax4 rEx12_1 (toBool4 S) x) = true := by
  rw [Finset.mem_symmDiff,
    mem_maximalsFinset_iff_boolMax4 S ex12R rEx12 (fun a b => by
      simp only [ex12R_asym, rEx12, decide_eq_true_eq]),
    mem_maximalsFinset_iff_boolMax4 S ex12R1 rEx12_1 (fun _ _ => rEx12_1_iff)]
  cases boolMax4 rEx12 (toBool4 S) x <;> cases boolMax4 rEx12_1 (toBool4 S) x <;> simp

private theorem ex12_mem_symmDiff_R2_bool (S : Finset (Fin 4)) (x : Fin 4) :
    x ∈ symmDiff (maximalsFinset S ex12R.rel) (maximalsFinset S ex12R2.rel) ↔
      (boolMax4 rEx12 (toBool4 S) x != boolAt4 (toBool4 S) x) = true := by
  rw [Finset.mem_symmDiff,
    mem_maximalsFinset_iff_boolMax4 S ex12R rEx12 (fun a b => by
      simp only [ex12R_asym, rEx12, decide_eq_true_eq]),
    mem_maximalsFinset_ex12R2 S x]
  cases boolMax4 rEx12 (toBool4 S) x <;> cases boolAt4 (toBool4 S) x <;> simp

private def cardBool4 (q : Bool4) : ℕ :=
  (if q.1 then 1 else 0) + (if q.2.1 then 1 else 0) +
    (if q.2.2.1 then 1 else 0) + (if q.2.2.2 then 1 else 0)

private theorem card_eq_cardBool4 (S : Finset (Fin 4)) : S.card = cardBool4 (toBool4 S) := by
  have hsum : S.card = ∑ i : Fin 4, if i ∈ S then 1 else 0 := by
    rw [← Finset.card_filter]; simp
  rw [hsum, Fin.sum_univ_four]
  simp [cardBool4, toBool4]

/-- `ex12R` and `ex12R1` induce different maximal choices on `4` menus of size `≥ 2`. -/
theorem ex12_diff_menus_R1 :
    (@Finset.filter (Finset (Fin 4))
      (fun S => 2 ≤ S.card ∧ maximalsFinset S ex12R.rel ≠ maximalsFinset S ex12R1.rel)
      (Classical.decPred _) Finset.univ).card = 4 := by
  rw [card_filter_finset4 _ (fun q : Bool4 =>
      decide (2 ≤ cardBool4 q) &&
        ((boolMax4 rEx12 q 0 != boolMax4 rEx12_1 q 0) ||
         (boolMax4 rEx12 q 1 != boolMax4 rEx12_1 q 1) ||
         (boolMax4 rEx12 q 2 != boolMax4 rEx12_1 q 2) ||
         (boolMax4 rEx12 q 3 != boolMax4 rEx12_1 q 3)))]
  · decide
  · intro S
    have hne : maximalsFinset S ex12R.rel ≠ maximalsFinset S ex12R1.rel ↔
        ∃ x : Fin 4,
          (boolMax4 rEx12 (toBool4 S) x != boolMax4 rEx12_1 (toBool4 S) x) = true := by
      rw [ne_eq, ← symmDiff_eq_bot, Finset.bot_eq_empty, ← ne_eq,
        ← Finset.nonempty_iff_ne_empty, Finset.Nonempty]
      simp [ex12_mem_symmDiff_R1_bool]
    rw [card_eq_cardBool4 S, hne]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨x, hx⟩
      fin_cases x <;> simp_all
    · rintro (((h0 | h1) | h2) | h3)
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
      · exact ⟨3, h3⟩

/-- `ex12R` and `ex12R2` differ on every menu of size `≥ 2` (`11` menus in total). -/
theorem ex12_diff_menus_R2 :
    (∀ S : Finset (Fin 4), 2 ≤ S.card →
      maximalsFinset S ex12R.rel ≠ maximalsFinset S ex12R2.rel) ∧
    (@Finset.filter (Finset (Fin 4))
      (fun S => 2 ≤ S.card ∧ maximalsFinset S ex12R.rel ≠ maximalsFinset S ex12R2.rel)
      (Classical.decPred _) Finset.univ).card = 11 := by
  have hall : ∀ S : Finset (Fin 4), 2 ≤ S.card →
      maximalsFinset S ex12R.rel ≠ maximalsFinset S ex12R2.rel := by
    intro S hS
    rw [ne_eq, ← symmDiff_eq_bot, Finset.bot_eq_empty, ← ne_eq,
      ← Finset.nonempty_iff_ne_empty, Finset.Nonempty]
    simp_rw [ex12_mem_symmDiff_R2_bool]
    rw [card_eq_cardBool4 S] at hS
    have h4 : ∃ x : Fin 4,
        (boolMax4 rEx12 (toBool4 S) x != boolAt4 (toBool4 S) x) = true := by
      have hdec : ∀ q : Bool4, 2 ≤ cardBool4 q →
          (boolMax4 rEx12 q 0 != boolAt4 q 0) = true ∨
          (boolMax4 rEx12 q 1 != boolAt4 q 1) = true ∨
          (boolMax4 rEx12 q 2 != boolAt4 q 2) = true ∨
          (boolMax4 rEx12 q 3 != boolAt4 q 3) = true := by decide
      rcases hdec (toBool4 S) hS with h0 | h1 | h2 | h3
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
      · exact ⟨3, h3⟩
    exact h4
  refine ⟨hall, ?_⟩
  rw [card_filter_finset4 _ (fun q : Bool4 => decide (2 ≤ cardBool4 q))]
  · decide
  · intro S
    rw [card_eq_cardBool4 S]
    have hiff : (2 ≤ cardBool4 (toBool4 S) ∧
        maximalsFinset S ex12R.rel ≠ maximalsFinset S ex12R2.rel) ↔
        2 ≤ cardBool4 (toBool4 S) :=
      ⟨And.left, fun h2 => ⟨h2, hall S (by rw [card_eq_cardBool4 S]; exact h2)⟩⟩
    simpa only [decide_eq_true_eq] using hiff

/-- `ex12R` and `totalIndiffOrder (Fin 4)` differ on every menu of size `≥ 2`. -/
theorem ex12_diff_menus_totalIndiff (S : Finset (Fin 4)) (hS : 2 ≤ S.card) :
    maximalsFinset S ex12R.rel ≠ maximalsFinset S (totalIndiffOrder (Fin 4)).rel := by
  have heq : maximalsFinset S (totalIndiffOrder (Fin 4)).rel = maximalsFinset S ex12R2.rel := by
    ext a
    simp only [mem_maximalsFinset, ← AcyclicOrder.asym_eq_asymPart]
    exact and_congr_right fun _ => forall₂_congr fun _ _ =>
      not_congr (iff_of_false totalIndiffOrder_asym ex12R2_asym)
  rw [heq]
  exact ex12_diff_menus_R2.1 S hS

/-- Exact `D^μ` formulas between `ex12R`, `ex12R1`, and `ex12R2` for any finite measure `μ`. -/
theorem ex12_topDiffSemimetric_eq (μ : Measure (Fin 4)) [IsFiniteMeasure μ] :
    topDiffSemimetric μ ex12R ex12R1 =
      3 * μ.real ({1} : Set (Fin 4)) + 2 * μ.real ({2} : Set (Fin 4)) +
        3 * μ.real ({3} : Set (Fin 4)) ∧
    topDiffSemimetric μ ex12R ex12R2 =
      4 * μ.real ({1} : Set (Fin 4)) + 6 * μ.real ({2} : Set (Fin 4)) +
        7 * μ.real ({3} : Set (Fin 4)) := by
  have c_R1 : ∀ x : Fin 4, thetaCount x ex12R ex12R1 =
      sumBool4 (fun q =>
        if (boolMax4 rEx12 q x != boolMax4 rEx12_1 q x) = true then 1 else 0) := fun x => by
    rw [thetaCount_def]
    exact card_filter_finset4 _ _ fun S => ex12_mem_symmDiff_R1_bool S x
  have c_R2 : ∀ x : Fin 4, thetaCount x ex12R ex12R2 =
      sumBool4 (fun q =>
        if (boolMax4 rEx12 q x != boolAt4 q x) = true then 1 else 0) := fun x => by
    rw [thetaCount_def]
    exact card_filter_finset4 _ _ fun S => ex12_mem_symmDiff_R2_bool S x
  constructor
  · rw [topDiffSemimetric_eq_sum_theta μ ex12R ex12R1, Fin.sum_univ_four]
    rw [c_R1 0, c_R1 1, c_R1 2, c_R1 3]
    have h0 : sumBool4 (fun q =>
        if (boolMax4 rEx12 q 0 != boolMax4 rEx12_1 q 0) = true then 1 else 0) = 0 := by decide
    have h1 : sumBool4 (fun q =>
        if (boolMax4 rEx12 q 1 != boolMax4 rEx12_1 q 1) = true then 1 else 0) = 3 := by decide
    have h2 : sumBool4 (fun q =>
        if (boolMax4 rEx12 q 2 != boolMax4 rEx12_1 q 2) = true then 1 else 0) = 2 := by decide
    have h3 : sumBool4 (fun q =>
        if (boolMax4 rEx12 q 3 != boolMax4 rEx12_1 q 3) = true then 1 else 0) = 3 := by decide
    rw [h0, h1, h2, h3]; norm_num
  · rw [topDiffSemimetric_eq_sum_theta μ ex12R ex12R2, Fin.sum_univ_four]
    rw [c_R2 0, c_R2 1, c_R2 2, c_R2 3]
    have h0 : sumBool4 (fun q =>
        if (boolMax4 rEx12 q 0 != boolAt4 q 0) = true then 1 else 0) = 0 := by decide
    have h1 : sumBool4 (fun q =>
        if (boolMax4 rEx12 q 1 != boolAt4 q 1) = true then 1 else 0) = 4 := by decide
    have h2 : sumBool4 (fun q =>
        if (boolMax4 rEx12 q 2 != boolAt4 q 2) = true then 1 else 0) = 6 := by decide
    have h3 : sumBool4 (fun q =>
        if (boolMax4 rEx12 q 3 != boolAt4 q 3) = true then 1 else 0) = 7 := by decide
    rw [h0, h1, h2, h3]; norm_num

/-- Counting-measure distance `D(ex12R, ex12R1) = 8`. -/
theorem ex12_topDiffDist_R1 : topDiffDist ex12R ex12R1 = 8 := by
  rw [topDiffDist_def, (ex12_topDiffSemimetric_eq (Measure.count : Measure (Fin 4))).1]
  have hcount : ∀ x : Fin 4, (Measure.count : Measure (Fin 4)).real {x} = 1 := fun x => by
    simp [Measure.real]
  rw [hcount 1, hcount 2, hcount 3]; norm_num

/-- Counting-measure distance `D(ex12R, ex12R2) = 17`. -/
theorem ex12_topDiffDist_R2 : topDiffDist ex12R ex12R2 = 17 := by
  rw [topDiffDist_def, (ex12_topDiffSemimetric_eq (Measure.count : Measure (Fin 4))).2]
  have hcount : ∀ x : Fin 4, (Measure.count : Measure (Fin 4)).real {x} = 1 := fun x => by
    simp [Measure.real]
  rw [hcount 1, hcount 2, hcount 3]; norm_num

/-- For counting measure on `Fin 4`, `D(ex12R, ex12R1) < D(ex12R, ex12R2)`, showing that the
reverse inequality `D^μ(ex12R, ex12R1) > D^μ(ex12R, ex12R2)` fails for `μ = Measure.count`. -/
theorem ex12_footnote4_counterexample :
    topDiffSemimetric Measure.count ex12R ex12R1 <
      topDiffSemimetric Measure.count ex12R ex12R2 := by
  have h1 : topDiffSemimetric Measure.count ex12R ex12R1 = 8 := by
    rw [← topDiffDist_def]; exact ex12_topDiffDist_R1
  have h2 : topDiffSemimetric Measure.count ex12R ex12R2 = 17 := by
    rw [← topDiffDist_def]; exact ex12_topDiffDist_R2
  linarith

/-- For every finite measure `μ` on `Fin 4`, `D^μ(ex12R, ex12R1) ≤ D^μ(ex12R, ex12R2)`, with
strict inequality `<` whenever `0 < μ({1, 2, 3})`. -/
theorem ex12_footnote4_repair (μ : Measure (Fin 4)) [IsFiniteMeasure μ] :
    topDiffSemimetric μ ex12R ex12R1 ≤ topDiffSemimetric μ ex12R ex12R2 ∧
      (0 < μ.real ({1, 2, 3} : Set (Fin 4)) →
        topDiffSemimetric μ ex12R ex12R1 < topDiffSemimetric μ ex12R ex12R2) := by
  obtain ⟨h1, h2⟩ := ex12_topDiffSemimetric_eq μ
  have hn1 : 0 ≤ μ.real ({1} : Set (Fin 4)) := measureReal_nonneg
  have hn2 : 0 ≤ μ.real ({2} : Set (Fin 4)) := measureReal_nonneg
  have hn3 : 0 ≤ μ.real ({3} : Set (Fin 4)) := measureReal_nonneg
  refine ⟨by linarith, fun hpos => ?_⟩
  have hset : ({1, 2, 3} : Set (Fin 4)) = (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    simp
  have hsum : μ.real ({1, 2, 3} : Set (Fin 4)) =
      μ.real ({1} : Set (Fin 4)) + μ.real ({2} : Set (Fin 4)) + μ.real ({3} : Set (Fin 4)) := by
    rw [hset, ← sum_measureReal_singleton ({1, 2, 3} : Finset (Fin 4))]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  linarith

/-! ### Metricity on Antisymmetric Orders and Partial Orders -/

private theorem isMetricOn_mono {X : Type*} {S₁ S₂ : Set (AcyclicOrder X)}
    {d : AcyclicOrder X → AcyclicOrder X → ℝ} (hsub : S₁ ⊆ S₂) (hd : IsMetricOn S₂ d) :
    IsMetricOn S₁ d where
  nonneg R₁ h₁ R₂ h₂ := hd.nonneg R₁ (hsub h₁) R₂ (hsub h₂)
  self R hR := hd.self R (hsub hR)
  symm R₁ h₁ R₂ h₂ := hd.symm R₁ (hsub h₁) R₂ (hsub h₂)
  triangle R₁ h₁ R₂ h₂ R₃ h₃ := hd.triangle R₁ (hsub h₁) R₂ (hsub h₂) R₃ (hsub h₃)
  eq_of_dist_eq_zero R₁ h₁ R₂ h₂ hzero :=
    hd.eq_of_dist_eq_zero R₁ (hsub h₁) R₂ (hsub h₂) hzero

private theorem topDiffSemimetric_isMetricOn_of_eq {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {S : Set (AcyclicOrder X)}
    (heq : ∀ R₁ ∈ S, ∀ R₂ ∈ S, topDiffSemimetric μ R₁ R₂ = 0 → R₁ = R₂) :
    IsMetricOn S (topDiffSemimetric μ) where
  nonneg R₁ _ R₂ _ := (topDiffSemimetric_isSemimetric μ).nonneg R₁ R₂
  self R _ := (topDiffSemimetric_isSemimetric μ).self R
  symm R₁ _ R₂ _ := (topDiffSemimetric_isSemimetric μ).symm R₁ R₂
  triangle R₁ _ R₂ _ R₃ _ := (topDiffSemimetric_isSemimetric μ).triangle R₁ R₂ R₃
  eq_of_dist_eq_zero := heq

private theorem asym_iff_of_topDiffSemimetric_eq_zero {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (hμ : ∀ x : X, 0 < μ.real {x})
    {R₁ R₂ : AcyclicOrder X} (hzero : topDiffSemimetric μ R₁ R₂ = 0) :
    R₁.asym = R₂.asym := by
  have hterm : ∀ S : Finset X,
      μ.real ((symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel) : Finset X) :
        Set X) = 0 := by
    rw [topDiffSemimetric_def] at hzero
    exact fun S => Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => measureReal_nonneg) |>.mp
      hzero S (Finset.mem_univ S)
  have hsub_asym : ∀ A B : AcyclicOrder X,
      (∀ S : Finset X,
        μ.real ((symmDiff (maximalsFinset S A.rel) (maximalsFinset S B.rel) : Finset X) :
          Set X) = 0) →
      ∀ x y : X, A.asym x y → B.asym x y := by
    intro A B hS x y hxy
    have h0 := hS {x, y}
    have hy_not_A : y ∉ maximalsFinset ({x, y} : Finset X) A.rel := by
      rw [mem_maximalsFinset]
      rintro ⟨_, hbad⟩
      exact hbad x (by simp) (AcyclicOrder.asym_eq_asymPart A ▸ hxy)
    have hy_not_B : y ∉ maximalsFinset ({x, y} : Finset X) B.rel := by
      intro hyB
      have hy_sd : ({y} : Set X) ⊆
          (symmDiff (maximalsFinset ({x, y} : Finset X) A.rel)
            (maximalsFinset ({x, y} : Finset X) B.rel) : Finset X) := by
        intro z hz
        rw [Set.mem_singleton_iff.mp hz, Finset.mem_coe, Finset.mem_symmDiff]
        exact Or.inr ⟨hyB, hy_not_A⟩
      have hpos : 0 < μ.real ({y} : Set X) := hμ y
      have hmono := measureReal_mono hy_sd (μ := μ)
      linarith
    rw [mem_maximalsFinset] at hy_not_B
    push Not at hy_not_B
    obtain ⟨z, hz, hzy⟩ := hy_not_B (by simp)
    rw [← AcyclicOrder.asym_eq_asymPart] at hzy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz
    · rw [← hz]; exact hzy
    · rw [← hz] at hzy; exact False.elim (B.asym_irrefl z hzy)
  funext x y
  refine propext ⟨hsub_asym R₁ R₂ hterm x y, hsub_asym R₂ R₁ (fun S => ?_) x y⟩
  rw [symmDiff_comm]; exact hterm S

/-- On `Fin 2`, `μ = Measure.dirac 0` is finite and nonzero, yet `D^μ` fails to be a metric
on `partialOrdersSet (Fin 2)`. -/
theorem ex31_counterexample :
    let μ : Measure (Fin 2) := Measure.dirac 0
    IsFiniteMeasure μ ∧ μ ≠ 0 ∧
      ¬ IsMetricOn (partialOrdersSet (Fin 2)) (topDiffSemimetric μ) := by
  intro μ
  refine ⟨inferInstance, ?_, fun hmetric => ?_⟩
  · intro h0
    have h1 : (μ Set.univ : ENNReal) = 0 := by rw [h0]; simp
    have h2 : μ Set.univ = 1 := by simp [μ]
    rw [h2] at h1; exact one_ne_zero h1
  · let R₁ : AcyclicOrder (Fin 2) := diagOrder (Fin 2)
    let R₂ : AcyclicOrder (Fin 2) := finOrderOfPerm 1
    have h₁ : R₁ ∈ partialOrdersSet (Fin 2) :=
      mem_partialOrdersSet.mpr (diagOrder_isPartialOrder (Fin 2))
    have h₂ : R₂ ∈ partialOrdersSet (Fin 2) :=
      mem_partialOrdersSet.mpr
        (AcyclicOrder.isLinearOrder_def.mp (finOrderOfPerm_isLinearOrder 1)).1
    have hzero : topDiffSemimetric μ R₁ R₂ = 0 := by
      rw [topDiffSemimetric_def]
      apply Finset.sum_eq_zero
      intro S _
      have h0not : (0 : Fin 2) ∉
          symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel) := by
        rw [Finset.mem_symmDiff, mem_maximalsFinset, mem_maximalsFinset]
        simp only [← AcyclicOrder.asym_eq_asymPart]
        have ha1 : ∀ y : Fin 2, ¬ R₁.asym y 0 := fun _ => diagOrder_asym
        have ha2 : ∀ y : Fin 2, ¬ R₂.asym y 0 := fun y => by
          rw [finOrderOfPerm_asym]; simp
        exact fun h => h.elim (fun ⟨⟨h0, _⟩, hb⟩ => hb ⟨h0, fun y _ => ha2 y⟩)
          (fun ⟨⟨h0, _⟩, hb⟩ => hb ⟨h0, fun y _ => ha1 y⟩)
      have h0not' : (0 : Fin 2) ∉ ((symmDiff (maximalsFinset S R₁.rel)
          (maximalsFinset S R₂.rel) : Finset (Fin 2)) : Set (Fin 2)) :=
        Finset.mem_coe.not.mpr h0not
      have hmeas : MeasurableSet ((symmDiff (maximalsFinset S R₁.rel)
          (maximalsFinset S R₂.rel) : Finset (Fin 2)) : Set (Fin 2)) :=
        MeasurableSet.of_discrete
      rw [Measure.real, Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem h0not']
      simp
    have heq : R₁ = R₂ := hmetric.eq_of_dist_eq_zero R₁ h₁ R₂ h₂ hzero
    have hrel : R₁.rel 0 1 ↔ R₂.rel 0 1 := by rw [heq]
    have hf : R₁.rel 0 1 := hrel.mpr ((finOrderOfPerm_rel 1).mpr (by decide))
    rw [diagOrder_rel] at hf
    exact zero_ne_one hf

/-- For any finite measure `μ` with full support (`∀ x, 0 < μ.real {x}`), `D^μ` is a metric
on the class of all antisymmetric acyclic orders on `X`. -/
theorem ex31_repair {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : ∀ x : X, 0 < μ.real {x}) :
    IsMetricOn {R : AcyclicOrder X | R.IsAntisymm} (topDiffSemimetric μ) := by
  refine topDiffSemimetric_isMetricOn_of_eq μ fun R₁ h₁ R₂ h₂ hzero => ?_
  exact AcyclicOrder.eq_of_antisymm_of_asym_eq h₁ h₂
    (asym_iff_of_topDiffSemimetric_eq_zero μ hμ hzero)

/-- Under full support (`∀ x, 0 < μ.real {x}`), `D^μ` is a metric on `partialOrdersSet X`. -/
theorem ex31_repair_partialOrders {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : ∀ x : X, 0 < μ.real {x}) :
    IsMetricOn (partialOrdersSet X) (topDiffSemimetric μ) :=
  isMetricOn_mono (fun _ h => (AcyclicOrder.isPartialOrder_def.mp (mem_partialOrdersSet.mp h)).2)
    (ex31_repair μ hμ)

/-- `MetricSpace` on `partialOrdersSet X` induced by `D^μ` when `μ` has full support. -/
@[instance_reducible]
noncomputable def partialOrdersMetricSpace {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (hμ : ∀ x : X, 0 < μ.real {x}) :
    MetricSpace (partialOrdersSet X) :=
  (ex31_repair_partialOrders μ hμ).toMetricSpace

/-! ### Indifference Part and Regular Preorders -/

/-- Indifference part `ind(R)` of an acyclic order `R`: `x` and `y` have identical strict
upper and lower comparisons with every `z : X`. -/
def indPart {X : Type*} (R : AcyclicOrder X) (x y : X) : Prop :=
  ∀ z : X, (R.asym x z ↔ R.asym y z) ∧ (R.asym z x ↔ R.asym z y)

@[simp]
theorem indPart_iff {X : Type*} {R : AcyclicOrder X} {x y : X} :
    indPart R x y ↔ ∀ z : X, (R.asym x z ↔ R.asym y z) ∧ (R.asym z x ↔ R.asym z y) :=
  Iff.rfl

/-- A preorder `R` is regular if its symmetric part equals its indifference part. -/
def IsRegularPreorder {X : Type*} (R : AcyclicOrder X) : Prop :=
  R.IsPreorder ∧ R.sym = indPart R

@[simp]
theorem isRegularPreorder_iff {X : Type*} {R : AcyclicOrder X} :
    IsRegularPreorder R ↔ R.IsPreorder ∧ R.sym = indPart R :=
  Iff.rfl

/-- The indifference part `ind(R)` is an equivalence relation on `X`. -/
theorem indPart_equivalence {X : Type*} (R : AcyclicOrder X) : Equivalence (indPart R) where
  refl _ _ := ⟨Iff.rfl, Iff.rfl⟩
  symm h z := ⟨(h z).1.symm, (h z).2.symm⟩
  trans h₁ h₂ z := ⟨(h₁ z).1.trans (h₂ z).1, (h₁ z).2.trans (h₂ z).2⟩

/-- For any preorder `R`, `R.sym ⊆ indPart R`. -/
theorem sym_subset_indPart {X : Type*} {R : AcyclicOrder X} (hR : R.IsPreorder) {x y : X}
    (hxy : R.sym x y) : indPart R x y := by
  have hs := AcyclicOrder.sym_iff.mp hxy
  have htr := isTransRel_def.mp (AcyclicOrder.isPreorder_def.mp hR)
  intro z
  simp only [AcyclicOrder.asym_iff]
  constructor
  · constructor <;> intro h
    · exact ⟨htr hs.2 h.1, fun hzy => h.2 (htr hzy hs.2)⟩
    · exact ⟨htr hs.1 h.1, fun hzx => h.2 (htr hzx hs.1)⟩
  · constructor <;> intro h
    · exact ⟨htr h.1 hs.1, fun hyz => h.2 (htr hs.1 hyz)⟩
    · exact ⟨htr h.1 hs.2, fun hxz => h.2 (htr hs.2 hxz)⟩

/-- For any total preorder `R`, `indPart R = R.sym`. -/
theorem indPart_eq_sym_of_total {X : Type*} {R : AcyclicOrder X} (hR : R.IsTotalPreorder) :
    indPart R = R.sym := by
  have hR' := AcyclicOrder.isTotalPreorder_def.mp hR
  funext x y
  refine propext ⟨fun h => ?_, sym_subset_indPart hR'.1⟩
  have htot := isTotalRel_def.mp (AcyclicOrder.isTotal_def.mp hR'.2)
  have hnxy : ¬ R.asym x y := by rw [(h y).1]; exact R.asym_irrefl y
  have hnyx : ¬ R.asym y x := by rw [← (h x).1]; exact R.asym_irrefl x
  rw [AcyclicOrder.sym_iff]
  rw [AcyclicOrder.asym_iff] at hnxy hnyx
  rcases htot x y with hxy | hyx
  · refine ⟨hxy, ?_⟩
    by_contra hnot
    exact hnxy ⟨hxy, hnot⟩
  · refine ⟨?_, hyx⟩
    by_contra hnot
    exact hnyx ⟨hyx, hnot⟩

/-- Every total preorder is regular. -/
theorem isRegularPreorder_of_isTotalPreorder {X : Type*} {R : AcyclicOrder X}
    (hR : R.IsTotalPreorder) : IsRegularPreorder R :=
  ⟨(AcyclicOrder.isTotalPreorder_def.mp hR).1, (indPart_eq_sym_of_total hR).symm⟩

/-- On any set with at least two elements, `diagOrder X` is a partial order whose symmetric
part differs strictly from its indifference part. -/
theorem exists_preorder_sym_ne_indPart {X : Type*} (hX : ∃ x y : X, x ≠ y) :
    ∃ R : AcyclicOrder X, R.IsPartialOrder ∧ R.sym ≠ indPart R := by
  obtain ⟨x, y, hxy⟩ := hX
  refine ⟨diagOrder X, diagOrder_isPartialOrder X, fun heq => ?_⟩
  have hind : indPart (diagOrder X) x y := fun z =>
    ⟨iff_of_false diagOrder_asym diagOrder_asym, iff_of_false diagOrder_asym diagOrder_asym⟩
  have hsym : (diagOrder X).sym x y := by rw [heq]; exact hind
  exact hxy (diagOrder_rel.mp (AcyclicOrder.sym_iff.mp hsym).1)

/-- The three 2-vectors `(0, 5)`, `(5, 0)`, and `(6, 1)` in `ℕ × ℕ`. -/
def ex32Vec : Fin 3 → ℕ × ℕ
  | 0 => (0, 5)
  | 1 => (5, 0)
  | 2 => (6, 1)

/-- Coordinatewise dominance partial order on `(0, 5)`, `(5, 0)`, and `(6, 1)`. -/
def ex32Footnote8R : AcyclicOrder (Fin 3) where
  rel i j := (ex32Vec j).1 ≤ (ex32Vec i).1 ∧ (ex32Vec j).2 ≤ (ex32Vec i).2
  refl := isReflRel_def.mpr fun _ => ⟨le_rfl, le_rfl⟩
  acyclic := isAcyclic_of_trans
    (isTransRel_def.mpr fun _ _ _ h1 h2 => ⟨le_trans h2.1 h1.1, le_trans h2.2 h1.2⟩)

@[simp]
theorem ex32Footnote8R_rel {i j : Fin 3} :
    ex32Footnote8R.rel i j ↔
      (ex32Vec j).1 ≤ (ex32Vec i).1 ∧ (ex32Vec j).2 ≤ (ex32Vec i).2 := by
  rfl

/-- `ex32Footnote8R` is a partial order on `Fin 3`. -/
theorem ex32Footnote8R_isPartialOrder : ex32Footnote8R.IsPartialOrder := by
  rw [AcyclicOrder.isPartialOrder_def, AcyclicOrder.isPreorder_def, AcyclicOrder.isAntisymm_def,
    isTransRel_def, isAntisymmRel_def]
  refine ⟨fun _ _ _ h1 h2 => ⟨le_trans h2.1 h1.1, le_trans h2.2 h1.2⟩, fun i j h1 h2 => ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [ex32Vec]

/-- For the coordinatewise order `ex32Footnote8R` on `{(0, 5), (5, 0), (6, 1)}`, the
indifference part `indPart ex32Footnote8R` equals `Eq`. -/
theorem ex32Footnote8_indPart_eq : indPart ex32Footnote8R = Eq := by
  funext i j
  refine propext ⟨fun h => ?_, fun h => h ▸ (indPart_equivalence ex32Footnote8R).refl i⟩
  have h21 : ex32Footnote8R.asym 2 1 := by
    rw [AcyclicOrder.asym_iff]; simp [ex32Vec]
  have h20 : ¬ ex32Footnote8R.asym 2 0 := by
    rw [AcyclicOrder.asym_iff]; simp [ex32Vec]
  have h01 : ¬ ex32Footnote8R.asym 0 1 := by
    rw [AcyclicOrder.asym_iff]; simp [ex32Vec]
  have h11 : ¬ ex32Footnote8R.asym 1 1 := ex32Footnote8R.asym_irrefl 1
  fin_cases i <;> fin_cases j <;> dsimp at h ⊢
  · exact False.elim (h20 (((h 2).2).mpr h21))
  · exact False.elim (h01 (((h 1).1).mpr h21))
  · exact False.elim (h20 (((h 2).2).mp h21))
  · exact False.elim (h11 (((h 1).1).mpr h21))
  · exact False.elim (h01 (((h 1).1).mp h21))
  · exact False.elim (h11 (((h 1).1).mp h21))

/-- Two regular preorders with identical maximal sets on all doubletons are equal. -/
theorem regularPreorder_eq_of_maximals_doubleton {X : Type*} {R₁ R₂ : AcyclicOrder X}
    (h₁ : IsRegularPreorder R₁) (h₂ : IsRegularPreorder R₂)
    (hmax : ∀ S : Finset X, S.card = 2 → maximalsFinset S R₁.rel = maximalsFinset S R₂.rel) :
    R₁ = R₂ := by
  classical
  have hasym_pair : ∀ (R : AcyclicOrder X) {x y : X}, x ≠ y →
      (R.asym x y ↔ maximalsFinset ({x, y} : Finset X) R.rel = {x}) := by
    intro R x y hne
    constructor
    · intro hxy
      ext z
      simp only [mem_maximalsFinset, Finset.mem_insert, Finset.mem_singleton,
        ← AcyclicOrder.asym_eq_asymPart]
      constructor
      · rintro ⟨rfl | rfl, hz⟩
        · rfl
        · exact False.elim (hz x (Or.inl rfl) hxy)
      · rintro rfl
        refine ⟨Or.inl rfl, fun w hw => ?_⟩
        rcases hw with hw | hw
        · rw [hw]; exact R.asym_irrefl z
        · rw [hw]; exact R.asym_asymm hxy
    · intro heq
      have hy_not : y ∉ maximalsFinset ({x, y} : Finset X) R.rel := by
        rw [heq, Finset.mem_singleton]
        exact hne.symm
      rw [mem_maximalsFinset] at hy_not
      push Not at hy_not
      obtain ⟨z, hz, hzy⟩ := hy_not (by simp)
      rw [← AcyclicOrder.asym_eq_asymPart] at hzy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz
      · rw [← hz]; exact hzy
      · rw [← hz] at hzy; exact False.elim (R.asym_irrefl z hzy)
  have hasym : R₁.asym = R₂.asym := by
    funext x y
    by_cases hxy : x = y
    · subst hxy
      exact propext (iff_of_false (R₁.asym_irrefl x) (R₂.asym_irrefl x))
    · rw [hasym_pair R₁ hxy, hasym_pair R₂ hxy, hmax {x, y} (Finset.card_pair hxy)]
  have hsym : R₁.sym = R₂.sym := by
    rw [h₁.2, h₂.2]
    funext a b
    simp only [indPart_iff, hasym]
  exact AcyclicOrder.eq_of_asym_eq_of_sym_eq hasym hsym

/-- On `Fin 2`, `μ = Measure.dirac 0` is finite and nonzero, yet `D^μ` fails to be a metric
on regular preorders and on `totalPreordersSet (Fin 2)`. -/
theorem ex32_counterexample :
    let μ : Measure (Fin 2) := Measure.dirac 0
    IsFiniteMeasure μ ∧ μ ≠ 0 ∧
      ¬ IsMetricOn {R : AcyclicOrder (Fin 2) | IsRegularPreorder R} (topDiffSemimetric μ) ∧
      ¬ IsMetricOn (totalPreordersSet (Fin 2)) (topDiffSemimetric μ) := by
  intro μ
  have hne : μ ≠ 0 := by
    intro h0
    have h1 : (μ Set.univ : ENNReal) = 0 := by rw [h0]; simp
    have h2 : μ Set.univ = 1 := by simp [μ]
    rw [h2] at h1; exact one_ne_zero h1
  have htot_fail : ¬ IsMetricOn (totalPreordersSet (Fin 2)) (topDiffSemimetric μ) := by
    intro hmetric
    let R₁ : AcyclicOrder (Fin 2) := totalIndiffOrder (Fin 2)
    let R₂ : AcyclicOrder (Fin 2) := finOrderOfPerm 1
    have h₁ : R₁ ∈ totalPreordersSet (Fin 2) :=
      mem_totalPreordersSet.mpr (totalIndiffOrder_isTotalPreorder (Fin 2))
    have h₂ : R₂ ∈ totalPreordersSet (Fin 2) :=
      linearOrdersSet_subset_totalPreordersSet (Fin 2)
        (mem_linearOrdersSet.mpr (finOrderOfPerm_isLinearOrder 1))
    have hzero : topDiffSemimetric μ R₁ R₂ = 0 := by
      rw [topDiffSemimetric_def]
      apply Finset.sum_eq_zero
      intro S _
      have h0not : (0 : Fin 2) ∉
          symmDiff (maximalsFinset S R₁.rel) (maximalsFinset S R₂.rel) := by
        rw [Finset.mem_symmDiff, mem_maximalsFinset, mem_maximalsFinset]
        simp only [← AcyclicOrder.asym_eq_asymPart]
        have ha1 : ∀ y : Fin 2, ¬ R₁.asym y 0 := fun _ => totalIndiffOrder_asym
        have ha2 : ∀ y : Fin 2, ¬ R₂.asym y 0 := fun y => by
          rw [finOrderOfPerm_asym]; simp
        exact fun h => h.elim (fun ⟨⟨h0, _⟩, hb⟩ => hb ⟨h0, fun y _ => ha2 y⟩)
          (fun ⟨⟨h0, _⟩, hb⟩ => hb ⟨h0, fun y _ => ha1 y⟩)
      have h0not' : (0 : Fin 2) ∉ ((symmDiff (maximalsFinset S R₁.rel)
          (maximalsFinset S R₂.rel) : Finset (Fin 2)) : Set (Fin 2)) :=
        Finset.mem_coe.not.mpr h0not
      have hmeas : MeasurableSet ((symmDiff (maximalsFinset S R₁.rel)
          (maximalsFinset S R₂.rel) : Finset (Fin 2)) : Set (Fin 2)) :=
        MeasurableSet.of_discrete
      rw [Measure.real, Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem h0not']
      simp
    have heq : R₁ = R₂ := hmetric.eq_of_dist_eq_zero R₁ h₁ R₂ h₂ hzero
    have hrel : R₁.rel 1 0 ↔ R₂.rel 1 0 := by rw [heq]
    have hf : R₂.rel 1 0 := hrel.mp totalIndiffOrder_rel
    rw [finOrderOfPerm_rel] at hf
    simp at hf
  have hreg_fail :
      ¬ IsMetricOn {R : AcyclicOrder (Fin 2) | IsRegularPreorder R} (topDiffSemimetric μ) :=
    fun h => htot_fail (isMetricOn_mono (fun _ hR =>
      isRegularPreorder_of_isTotalPreorder (mem_totalPreordersSet.mp hR)) h)
  exact ⟨inferInstance, hne, hreg_fail, htot_fail⟩

/-- Under full support (`∀ x, 0 < μ.real {x}`), `D^μ` is a metric on the class of all
regular preorders on `X`. -/
theorem ex32_repair {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : ∀ x : X, 0 < μ.real {x}) :
    IsMetricOn {R : AcyclicOrder X | IsRegularPreorder R} (topDiffSemimetric μ) := by
  refine topDiffSemimetric_isMetricOn_of_eq μ fun R₁ h₁ R₂ h₂ hzero => ?_
  have hasym := asym_iff_of_topDiffSemimetric_eq_zero μ hμ hzero
  have hsym : R₁.sym = R₂.sym := by
    rw [h₁.2, h₂.2]
    funext a b
    simp only [indPart_iff, hasym]
  exact AcyclicOrder.eq_of_asym_eq_of_sym_eq hasym hsym

/-- Under full support (`∀ x, 0 < μ.real {x}`), `D^μ` is a metric on `totalPreordersSet X`. -/
theorem ex32_repair_totalPreorders {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : ∀ x : X, 0 < μ.real {x}) :
    IsMetricOn (totalPreordersSet X) (topDiffSemimetric μ) :=
  isMetricOn_mono (fun _ hR =>
    isRegularPreorder_of_isTotalPreorder (mem_totalPreordersSet.mp hR)) (ex32_repair μ hμ)

/-- `MetricSpace` on `totalPreordersSet X` induced by `D^μ` when `μ` has full support. -/
@[instance_reducible]
noncomputable def totalPreordersMetricSpace {X : Type*} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (hμ : ∀ x : X, 0 < μ.real {x}) :
    MetricSpace (totalPreordersSet X) :=
  (ex32_repair_totalPreorders μ hμ).toMetricSpace

end

end Papers.arxiv_2203_04418
