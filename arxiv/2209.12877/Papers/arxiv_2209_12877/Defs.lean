module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Dahiya, Meena Mahajan, "On (Simple)
   Decision Tree Rank", arXiv:2209.12877, https://arxiv.org/abs/2209.12877, DOI:
   https://doi.org/10.1016/j.tcs.2023.114177. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Certificate
public import CslibFrontier.Computability.DecisionTree.Parity
public import CslibFrontier.Computability.DecisionTree.Restrict
public import CslibFrontier.Computability.DecisionTree.SpectralNorm
public import CslibFrontier.Computability.DecisionTree.Symmetric
public import CslibFrontier.Foundations.BooleanAnalysis.Tribes
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Logic.Equiv.Fin.Basic
public import PaperLib.Computability.QueryComplexity.DecisionTreeRank
public import Papers.arxiv_2209_12877.FourierSparsity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Preliminaries, and Table 1 for `arXiv:2209.12877`

Formalizes Section 2 (*Preliminaries*), Table 1 (*Some simple symmetric functions and their
associated complexity measures*), Proposition 4.2 (*Composition of Rank*), and Appendix A (*Proof
of Theorem 2.4*) of Yogesh Dahiya and Meena Mahajan, *"On (Simple) Decision Tree Rank"*
(`arXiv:2209.12877`, DOI `10.1016/j.tcs.2023.114177`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2209_12877.dtDepth`, `Papers.arxiv_2209_12877.dtSize`,
  `Papers.arxiv_2209_12877.wDepth`, `Papers.arxiv_2209_12877.dtRank`,
  `Papers.arxiv_2209_12877.IsEvasive`: decision tree depth, leaf size, weighted depth, rank,
  and evasiveness.
* `Papers.arxiv_2209_12877.IsCompleteRel`, `Papers.arxiv_2209_12877.SolvesSearch`,
  `Papers.arxiv_2209_12877.relRank`, `Papers.arxiv_2209_12877.relSize`,
  `Papers.arxiv_2209_12877.graphRel`: complete relations and search problems.
* `Papers.arxiv_2209_12877.certAt`, `Papers.arxiv_2209_12877.certZero`,
  `Papers.arxiv_2209_12877.certOne`, `Papers.arxiv_2209_12877.cert`,
  `Papers.arxiv_2209_12877.avgCert`, `Papers.arxiv_2209_12877.minCert`: certificate measures.
* `Papers.arxiv_2209_12877.spar`, `Papers.arxiv_2209_12877.sparNonempty`,
  `Papers.arxiv_2209_12877.pmSpar`, `Papers.arxiv_2209_12877.Subcube`,
  `Papers.arxiv_2209_12877.subcubeKillNumber`: Fourier sparsity measures and subcube kill number.
* `Papers.arxiv_2209_12877.symmEval`, `Papers.arxiv_2209_12877.symmGap`,
  `Papers.arxiv_2209_12877.symmMinGap`: symmetric weight profile, maximum gap, and minimum gap.
* `Papers.arxiv_2209_12877.blockComp`, `Papers.arxiv_2209_12877.hcomp`,
  `Papers.arxiv_2209_12877.comp`, `Papers.arxiv_2209_12877.tribes`,
  `Papers.arxiv_2209_12877.dualTribes`, `Papers.arxiv_2209_12877.iterComp`: composed and
  iterated composed Boolean functions.

## Main results

* `Papers.arxiv_2209_12877.fact_wtd_dec_tree`: Fact 2.1.
* `Papers.arxiv_2209_12877.prop_symm_evasive`: Proposition 2.2.
* `Papers.arxiv_2209_12877.thm_rest_sparsity`: Theorem 2.4 and Appendix A.
* `Papers.arxiv_2209_12877.prop_rank_tree_size_depth`,
  `Papers.arxiv_2209_12877.prop_rank_tree_mono`,
  `Papers.arxiv_2209_12877.prop_rank_tree_leaf_depth`: Proposition 2.5.
* `Papers.arxiv_2209_12877.prop_rank_subfn`, `Papers.arxiv_2209_12877.prop_rank_subfn_fill`:
  Proposition 2.6.
* `Papers.arxiv_2209_12877.prop_rank_size`: Proposition 2.7.
* `Papers.arxiv_2209_12877.lem_ABDORU`: Proposition 2.8 (`Rank(f) = n - Gap(f)`).
* `Papers.arxiv_2209_12877.rem_measures_neg_dual`: Remark 2.9.
* `Papers.arxiv_2209_12877.prop_compose_rank_dt`: Proposition 4.2.
-/

public section

open scoped BigOperators
open PaperLib Cslib Cslib.BitString Cslib.QueryComplexity

namespace Papers.arxiv_2209_12877

/-! ## Section 2: Decision Trees, Weighted Depth, and Ehrenfeucht–Haussler Rank -/

/-- Decision tree depth complexity `Depth(f)`. -/
noncomputable abbrev dtDepth {ι β : Type*} [Finite ι] (f : (ι → Bool) → β) : ℕ :=
  Cslib.DecisionTree.complexity f

/-- Decision tree leaf-size complexity `DTSize(f)`. -/
noncomputable abbrev dtSize {ι β : Type*} (f : (ι → Bool) → β) : ℕ :=
  PaperLib.DecisionTree.sizeComplexity f

/-- Weighted decision tree complexity `Depth_w(f, w)`. -/
noncomputable abbrev wDepth {ι β : Type*} (f : (ι → Bool) → β) (w : ι → ℕ) : ℕ :=
  PaperLib.DecisionTree.weightedComplexity f w

/-- Decision tree rank complexity `Rank(f)`. -/
noncomputable abbrev dtRank {ι β : Type*} (f : (ι → Bool) → β) : ℕ :=
  PaperLib.DecisionTree.rankComplexity f

/-- A function `f : (ι → Bool) → β` is evasive if `Depth(f) = |ι|`. -/
@[expose] def IsEvasive {ι β : Type*} [Fintype ι] (f : (ι → Bool) → β) : Prop :=
  dtDepth f = Fintype.card ι

/-- Output complement `¬f` of a Boolean function `f`. -/
@[expose] def complFn {ι : Type*} (f : (ι → Bool) → Bool) (x : ι → Bool) : Bool :=
  !f x

/-- Boolean dual `f^d(x) = ¬f(¬x)` of a Boolean function `f`. -/
@[expose] def dualFn {ι : Type*} (f : (ι → Bool) → Bool) (x : ι → Bool) : Bool :=
  !f fun i ↦ !x i

/-- `complFn (dualFn f)` negates the input coordinates of `f` without negating the output. -/
theorem complFn_dualFn {ι : Type*} (f : (ι → Bool) → Bool) :
    complFn (dualFn f) = fun x ↦ f fun i ↦ !x i := by
  ext x
  simp [complFn, dualFn]

/-- `fun x ↦ true ^^ f x` equals `complFn f`. -/
theorem true_xor_comp_eq_complFn {ι : Type*} (f : (ι → Bool) → Bool) :
    (fun x ↦ true ^^ f x) = complFn f := by
  ext x
  simp [complFn]

/-- `true ^^ complFn f x = f x` at every input `x`. -/
theorem true_xor_complFn_eq {ι : Type*} (f : (ι → Bool) → Bool) (x : ι → Bool) :
    (true ^^ complFn f x) = f x := by
  simp [complFn]

/-- `complFn f` is never equal to `f`. -/
theorem complFn_ne_self {ι : Type*} (f : (ι → Bool) → Bool) : complFn f ≠ f := fun h ↦ by
  have h0 := congrFun h (fun _ ↦ false)
  simp [complFn] at h0

/-- `dualFn f x = true` if and only if `f (fun i ↦ !x i) = false`. -/
theorem dualFn_eq_true_iff {ι : Type*} {f : (ι → Bool) → Bool} {x : ι → Bool} :
    dualFn f x = true ↔ f (fun i ↦ !x i) = false := by
  simp [dualFn]

/-- `dualFn f x = false` if and only if `f (fun i ↦ !x i) = true`. -/
theorem dualFn_eq_false_iff {ι : Type*} {f : (ι → Bool) → Bool} {x : ι → Bool} :
    dualFn f x = false ↔ f (fun i ↦ !x i) = true := by
  simp [dualFn]

/-- Unit-weight decision tree complexity coincides with `Depth(f)`. -/
theorem wDepth_ones_eq_dtDepth {ι β : Type*} [Finite ι] (f : (ι → Bool) → β) :
    wDepth f (fun _ ↦ 1) = dtDepth f := by
  simpa using PaperLib.DecisionTree.weightedComplexity_const f 1

/-- **Fact 2.1**: For any reduced decision tree `T`, weights `w`, and
coordinate `i`, incrementing `w i` by `1` increases `weightedDepth` by at most `1`. -/
theorem fact_wtd_dec_tree {ι β : Type*} [DecidableEq ι] {t : Cslib.DecisionTree ι β}
    (ht : PaperLib.DecisionTree.IsReduced t) (w : ι → ℕ) (i : ι) :
    t.weightedDepth (Function.update w i (w i + 1)) ≤ t.weightedDepth w + 1 :=
  PaperLib.DecisionTree.weightedDepth_update_succ_le ht w i

/-- Function-level corollary of Fact 2.1: incrementing `w i` by `1` increases `Depth_w(f, w)` by at
most `1`. -/
theorem wDepth_update_succ_le {ι β : Type*} [Finite ι] [DecidableEq ι] (f : (ι → Bool) → β)
    (w : ι → ℕ) (i : ι) :
    wDepth f (Function.update w i (w i + 1)) ≤ wDepth f w + 1 :=
  PaperLib.DecisionTree.weightedComplexity_update_succ_le f w i

/-- **Proposition 2.5(1)**:
For every binary decision tree `T`, `Rank(T) ≤ log₂(DTSize(T)) ≤ Depth(T)`. -/
theorem prop_rank_tree_size_depth {ι β : Type*} (t : Cslib.DecisionTree ι β) :
    (t.rank : ℝ) ≤ Real.logb 2 (t.leafCount : ℝ) ∧
      Real.logb 2 (t.leafCount : ℝ) ≤ (t.depth : ℝ) :=
  PaperLib.DecisionTree.rank_le_logb_leafCount_le_depth t

/-- **Proposition 2.5(2)**:
Replacing a subtree `t'` inside any context `c` by a tree `t''` of rank `≥ t'.rank` does not
decrease the rank of the resulting tree. -/
theorem prop_rank_tree_mono {ι β : Type*} (c : PaperLib.DecisionTree.Context ι β)
    {t' t'' : Cslib.DecisionTree ι β} (h : t'.rank ≤ t''.rank) :
    (c.plug t').rank ≤ (c.plug t'').rank :=
  c.rank_plug_mono h

/-- **Proposition 2.5(3)**:
If all leaves in `T` have depth at least `r`, then `Rank(T) ≥ r`. -/
theorem prop_rank_tree_leaf_depth {ι β : Type*} {r : ℕ} {t : Cslib.DecisionTree ι β}
    (h : PaperLib.DecisionTree.AllLeavesDepthGE r t) : r ≤ t.rank :=
  PaperLib.DecisionTree.le_rank_of_allLeavesDepthGE h

/-- **Proposition 2.6** (, hypercube partial-assignment form):
Fixing variables via `ρ : PartialAssignment ι` does not increase `Rank`. -/
theorem prop_rank_subfn_fill {ι β : Type*} [Finite ι] (f : (ι → Bool) → β)
    (ρ : PartialAssignment ι) : dtRank (f ∘ ρ.fill) ≤ dtRank f :=
  PaperLib.DecisionTree.rankComplexity_comp_fill_le f ρ

/-- **Proposition 2.6** (, subcube-domain form):
Fixing variables in `S : Finset ι` according to `ρ : S → Bool` does not increase `Rank`. -/
theorem prop_rank_subfn {ι β : Type*} [Finite ι] [DecidableEq ι] (f : (ι → Bool) → β)
    (S : Finset ι) (ρ : S → Bool) :
    dtRank (subcubeRestrict f S ρ) ≤ dtRank f := by
  let σ : PartialAssignment ι := fun i ↦ if h : i ∈ S then some (ρ ⟨i, h⟩) else none
  let e : {i : ι // σ i = none} ≃ {i : ι // i ∉ S} :=
    { toFun := fun j ↦ ⟨j.1, fun hS ↦ by
        have hj := j.2
        dsimp [σ] at hj
        rw [dite_eq_left hS] at hj
        cases hj⟩
      invFun := fun j ↦ ⟨j.1, by dsimp [σ]; rw [dite_eq_right j.2]⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have heq : subcubeRestrict f S ρ =
      fun y : {i : ι // i ∉ S} → Bool ↦
        f (PaperLib.DecisionTree.extendFree σ (y ∘ e)) := by
    ext y
    refine subcubeRestrict_congr_arg f S ρ y (fun ⟨i, hi⟩ ↦ ?_)
      (fun ⟨i, hi⟩ ↦ ?_)
    · have hσ : σ i = some (ρ ⟨i, hi⟩) := dite_eq_left hi
      rw [PaperLib.DecisionTree.extendFree_of_eq_some _ hσ]
    · have hσ : σ i = none := dite_eq_right hi
      rw [PaperLib.DecisionTree.extendFree_of_eq_none _ hσ]
      rfl
  rw [heq]
  dsimp only [dtRank]
  rw [← PaperLib.DecisionTree.rankComplexity_comp_equiv e.symm]
  exact PaperLib.DecisionTree.rankComplexity_restrictToFree_le f σ

/-- **Proposition 2.7** (, Ehrenfeucht–Haussler Lemma 1):
For every non-constant Boolean function `f : {0, 1}^ι → Bool`,
`Rank(f) ≤ log₂ DTSize(f) ≤ Rank(f) * log₂(e * |ι| / Rank(f))`. -/
theorem prop_rank_size {ι : Type*} [Fintype ι] {f : (ι → Bool) → Bool}
    (hf : ¬ Function.IsConst f) :
    (dtRank f : ℝ) ≤ Real.logb 2 (dtSize f : ℝ) ∧
      Real.logb 2 (dtSize f : ℝ) ≤
        (dtRank f : ℝ) *
          Real.logb 2 (Real.exp 1 * (Fintype.card ι : ℝ) / (dtRank f : ℝ)) :=
  ⟨PaperLib.DecisionTree.rankComplexity_le_logb_sizeComplexity f,
    PaperLib.DecisionTree.logb_sizeComplexity_le_rankComplexity_mul_logb hf⟩

/-- **Remark 2.9**:
Each of `DTSize`, `Depth`, `Depth_w`, and `Rank` is invariant under output complement `¬f` and
Boolean duality `f^d`. -/
theorem rem_measures_neg_dual {ι : Type*} [Finite ι] (f : (ι → Bool) → Bool) (w : ι → ℕ) :
    dtSize (complFn f) = dtSize f ∧
      dtSize (dualFn f) = dtSize f ∧
      dtDepth (complFn f) = dtDepth f ∧
      dtDepth (dualFn f) = dtDepth f ∧
      wDepth (complFn f) w = wDepth f w ∧
      wDepth (dualFn f) w = wDepth f w ∧
      dtRank (complFn f) = dtRank f ∧
      dtRank (dualFn f) = dtRank f :=
  ⟨PaperLib.DecisionTree.sizeComplexity_not f,
    PaperLib.DecisionTree.sizeComplexity_dual f,
    Cslib.DecisionTree.complexity_not f,
    Cslib.DecisionTree.complexity_dual f,
    PaperLib.DecisionTree.weightedComplexity_not f w,
    PaperLib.DecisionTree.weightedComplexity_dual f w,
    PaperLib.DecisionTree.rankComplexity_not f,
    PaperLib.DecisionTree.rankComplexity_dual f⟩

/-- **Proposition 4.2** (, Composition of Rank):
Laws for attaching `T₀` to `0`-leaves and `T₁` to `1`-leaves of a binary tree `T`. -/
theorem prop_compose_rank_dt {ι : Type*} (t t₀ t₁ : Cslib.DecisionTree ι Bool) :
    (PaperLib.DecisionTree.graftBool t t₀ t₁).rank ≤ t.rank + max t₀.rank t₁.rank ∧
      (PaperLib.DecisionTree.IsComplete t → t₀.rank = t₁.rank →
        (PaperLib.DecisionTree.graftBool t t₀ t₁).rank = t.rank + t₀.rank) ∧
      (1 ≤ t.depth → PaperLib.DecisionTree.AllSubtreesBivalent t →
        t.rank + max t₀.rank t₁.rank - 1 ≤ (PaperLib.DecisionTree.graftBool t t₀ t₁).rank) ∧
      (1 ≤ t.depth → PaperLib.DecisionTree.AllSubtreesBivalent t →
        PaperLib.DecisionTree.IsComplete t → t₀.rank ≠ t₁.rank →
        (PaperLib.DecisionTree.graftBool t t₀ t₁).rank = t.rank + max t₀.rank t₁.rank - 1) :=
  ⟨PaperLib.DecisionTree.rank_graftBool_le t t₀ t₁,
    fun hc hr ↦ PaperLib.DecisionTree.rank_graftBool_eq_of_isComplete hc hr,
    fun hd hb ↦ PaperLib.DecisionTree.le_rank_graftBool_of_allSubtreesBivalent hd hb,
    fun hd hb hc hne ↦ PaperLib.DecisionTree.rank_graftBool_eq_of_isComplete_of_ne hd hb hc hne⟩

/-! ## Section 2: Complete Relations and Search Problems -/

/-- A relation `R ⊆ X × W` is `X`-complete if every `x : X` has at least one witness `w : W` with
`(x, w) ∈ R`. -/
@[expose] def IsCompleteRel {X W : Type*} (R : Set (X × W)) : Prop :=
  ∀ x : X, ∃ w : W, (x, w) ∈ R

/-- A decision tree `t : DecisionTree ι W` solves the search problem `SearchR` for `R` if
`(x, t.eval x) ∈ R` for every input `x : ι → Bool`. -/
@[expose] def SolvesSearch {ι W : Type*} (t : Cslib.DecisionTree ι W)
    (R : Set ((ι → Bool) × W)) : Prop :=
  ∀ x : ι → Bool, (x, t.eval x) ∈ R

/-- Minimum rank `Rank(R)` of a decision tree solving `SearchR`. -/
noncomputable def relRank {ι W : Type*} (R : Set ((ι → Bool) × W)) : ℕ :=
  sInf {k : ℕ | ∃ t : Cslib.DecisionTree ι W, SolvesSearch t R ∧ t.rank = k}

/-- Minimum leaf count `DTSize(R)` of a decision tree solving `SearchR`. -/
noncomputable def relSize {ι W : Type*} (R : Set ((ι → Bool) × W)) : ℕ :=
  sInf {k : ℕ | ∃ t : Cslib.DecisionTree ι W, SolvesSearch t R ∧ t.leafCount = k}

/-- Functional graph relation `R_f = {(x, f(x)) | x ∈ X}` associated to `f : X → W`. -/
@[expose] def graphRel {X W : Type*} (f : X → W) : Set (X × W) :=
  {p | p.2 = f p.1}

/-- Every functional graph relation `R_f` is `X`-complete. -/
theorem isCompleteRel_graphRel {X W : Type*} (f : X → W) : IsCompleteRel (graphRel f) :=
  fun x ↦ ⟨f x, rfl⟩

/-- A decision tree solves `SearchR` for `R_f` if and only if it computes `f`. -/
theorem solvesSearch_graphRel_iff {ι W : Type*} {t : Cslib.DecisionTree ι W}
    {f : (ι → Bool) → W} : SolvesSearch t (graphRel f) ↔ t.Computes f :=
  Iff.rfl

/-- Upper-bound rule for `relRank`: any tree solving `R` bounds `relRank R` by its rank. -/
theorem relRank_le_rank {ι W : Type*} {R : Set ((ι → Bool) × W)} {t : Cslib.DecisionTree ι W}
    (ht : SolvesSearch t R) : relRank R ≤ t.rank :=
  Nat.sInf_le ⟨t, ht, rfl⟩

/-- Upper-bound rule for `relSize`: any tree solving `R` bounds `relSize R` by its leaf count. -/
theorem relSize_le_leafCount {ι W : Type*} {R : Set ((ι → Bool) × W)}
    {t : Cslib.DecisionTree ι W} (ht : SolvesSearch t R) : relSize R ≤ t.leafCount :=
  Nat.sInf_le ⟨t, ht, rfl⟩

/-- Every `X`-complete relation over a finite variable set `ι` admits a reduced rank-optimal
decision tree solving `SearchR`. -/
theorem exists_solvesSearch_rank_eq_relRank {ι W : Type*} [Finite ι]
    {R : Set ((ι → Bool) × W)} (hR : IsCompleteRel R) :
    ∃ t : Cslib.DecisionTree ι W,
      PaperLib.DecisionTree.IsReduced t ∧ SolvesSearch t R ∧ t.rank = relRank R := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  choose f hf using hR
  obtain ⟨t₀, ht₀, _⟩ := Cslib.DecisionTree.exists_computes f
  have hs₀ : SolvesSearch t₀ R := fun x ↦ by rw [ht₀ x]; exact hf x
  obtain ⟨t, ht, hr⟩ :=
    Nat.sInf_mem (s := {k : ℕ | ∃ q : Cslib.DecisionTree ι W, SolvesSearch q R ∧ q.rank = k})
      ⟨t₀.rank, t₀, hs₀, rfl⟩
  have hred_sol : SolvesSearch (PaperLib.DecisionTree.reduce t) R := fun x ↦ by
    rw [PaperLib.DecisionTree.eval_reduce]
    exact ht x
  exact ⟨PaperLib.DecisionTree.reduce t, PaperLib.DecisionTree.isReduced_reduce t, hred_sol,
    le_antisymm ((PaperLib.DecisionTree.rank_reduce_le t).trans_eq hr) (relRank_le_rank hred_sol)⟩

/-- Every `X`-complete relation over a finite variable set `ι` admits a reduced size-optimal
decision tree solving `SearchR`. -/
theorem exists_solvesSearch_leafCount_eq_relSize {ι W : Type*} [Finite ι]
    {R : Set ((ι → Bool) × W)} (hR : IsCompleteRel R) :
    ∃ t : Cslib.DecisionTree ι W,
      PaperLib.DecisionTree.IsReduced t ∧ SolvesSearch t R ∧ t.leafCount = relSize R := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  choose f hf using hR
  obtain ⟨t₀, ht₀, _⟩ := Cslib.DecisionTree.exists_computes f
  have hs₀ : SolvesSearch t₀ R := fun x ↦ by rw [ht₀ x]; exact hf x
  obtain ⟨t, ht, hs⟩ :=
    Nat.sInf_mem (s := {k : ℕ | ∃ q : Cslib.DecisionTree ι W, SolvesSearch q R ∧ q.leafCount = k})
      ⟨t₀.leafCount, t₀, hs₀, rfl⟩
  have hred_sol : SolvesSearch (PaperLib.DecisionTree.reduce t) R := fun x ↦ by
    rw [PaperLib.DecisionTree.eval_reduce]
    exact ht x
  exact ⟨PaperLib.DecisionTree.reduce t, PaperLib.DecisionTree.isReduced_reduce t, hred_sol,
    le_antisymm ((PaperLib.DecisionTree.leafCount_reduce_le t).trans_eq hs)
      (relSize_le_leafCount hred_sol)⟩

/-- `Rank(f) = Rank(R_f)` for every function `f : (ι → Bool) → W` over a finite variable set. -/
theorem dtRank_eq_relRank_graphRel {ι W : Type*} [Finite ι] (f : (ι → Bool) → W) :
    dtRank f = relRank (graphRel f) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨t, _, hs, hr⟩ := exists_solvesSearch_rank_eq_relRank (isCompleteRel_graphRel f)
    exact (PaperLib.DecisionTree.rankComplexity_le_rank (solvesSearch_graphRel_iff.mp hs)).trans_eq
      hr
  · obtain ⟨t, _, hc, hr⟩ := PaperLib.DecisionTree.exists_isReduced_computes_rankComplexity f
    exact (relRank_le_rank (solvesSearch_graphRel_iff.mpr hc)).trans_eq hr

/-- `DTSize(f) = DTSize(R_f)` for every function `f : (ι → Bool) → W` over a finite variable set. -/
theorem dtSize_eq_relSize_graphRel {ι W : Type*} [Finite ι] (f : (ι → Bool) → W) :
    dtSize f = relSize (graphRel f) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨t, _, hs, hl⟩ := exists_solvesSearch_leafCount_eq_relSize (isCompleteRel_graphRel f)
    exact (PaperLib.DecisionTree.sizeComplexity_le_leafCount
      (solvesSearch_graphRel_iff.mp hs)).trans_eq hl
  · obtain ⟨t, _, hc, hl⟩ := PaperLib.DecisionTree.exists_isReduced_computes_sizeComplexity f
    exact (relSize_le_leafCount (solvesSearch_graphRel_iff.mpr hc)).trans_eq hl

/-- Every `X`-complete relation over a finite variable set has `1 ≤ relSize R`. -/
theorem one_le_relSize {ι W : Type*} [Finite ι] {R : Set ((ι → Bool) × W)}
    (hR : IsCompleteRel R) : 1 ≤ relSize R := by
  obtain ⟨t, _, _, hs⟩ := exists_solvesSearch_leafCount_eq_relSize hR
  rw [← hs]
  exact t.leafCount_pos

/-! ## Section 2: Certificate Complexity Measures -/

/-- Pointwise certificate predicate `IsCertificate f a S`. -/
abbrev IsCertAt {n : ℕ} (f : BooleanFunction n) (a : BitString n)
    (S : Finset (Fin n)) : Prop :=
  Cslib.QueryComplexity.IsCertificate f a S

/-- Pointwise certificate complexity `C(f, a)`. -/
abbrev certAt {n : ℕ} (f : BooleanFunction n) (a : BitString n) : ℕ :=
  Cslib.QueryComplexity.certificateComplexityAt f a

/-- One-sided certificate complexity `C_b(f)` for `b : Bool`. -/
abbrev certBit {n : ℕ} (f : BooleanFunction n) (b : Bool) : ℕ :=
  Cslib.QueryComplexity.certificateComplexityFor f b

/-- `0`-certificate complexity `C_0(f) = max { C(f, a) | a ∈ f⁻¹(0) }`. -/
abbrev certZero {n : ℕ} (f : BooleanFunction n) : ℕ :=
  Cslib.QueryComplexity.certificateComplexityFor f false

/-- `1`-certificate complexity `C_1(f) = max { C(f, a) | a ∈ f⁻¹(1) }`. -/
abbrev certOne {n : ℕ} (f : BooleanFunction n) : ℕ :=
  Cslib.QueryComplexity.certificateComplexityFor f true

/-- Worst-case certificate complexity `C(f) = max_a C(f, a)`. -/
abbrev cert {n : ℕ} (f : BooleanFunction n) : ℕ :=
  Cslib.QueryComplexity.certificateComplexity f

/-- Average certificate complexity `C_avg(f) = 2⁻ⁿ ∑_{a ∈ {0,1}ⁿ} C(f, a)`. -/
noncomputable def avgCert {n : ℕ} (f : BooleanFunction n) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ∑ a : BitString n, (certAt f a : ℝ)

/-- Expansion of `avgCert f` as `2⁻ⁿ ∑_a C(f, a)`. -/
theorem avgCert_eq_inv_pow_mul_sum {n : ℕ} (f : BooleanFunction n) :
    avgCert f = (2 : ℝ)⁻¹ ^ n * ∑ a : BitString n, (certAt f a : ℝ) := by rfl

/-- Minimum certificate complexity `C_min(f) = min_{a ∈ {0,1}ⁿ} C(f, a)`. -/
def minCert {n : ℕ} (f : BooleanFunction n) : ℕ :=
  Finset.univ.inf' (⟨fun _ ↦ false, Finset.mem_univ _⟩) (certAt f)

/-- `C(f) = max { C_0(f), C_1(f) }`. -/
theorem cert_eq_max_certZero_certOne {n : ℕ} (f : BooleanFunction n) :
    cert f = max (certZero f) (certOne f) := by
  have hunion : (Finset.univ : Finset (BitString n)) =
      (Finset.univ.filter fun a ↦ f a = false) ∪ (Finset.univ.filter fun a ↦ f a = true) := by
    ext a
    cases f a <;> simp
  unfold cert Cslib.QueryComplexity.certificateComplexity
  rw [hunion, Finset.sup_union]
  rfl

/-- `C_min(f) ≤ C(f, a)` for every input `a : BitString n`. -/
theorem minCert_le_certAt {n : ℕ} (f : BooleanFunction n) (a : BitString n) :
    minCert f ≤ certAt f a :=
  Finset.inf'_le (certAt f) (Finset.mem_univ a)

/-- `k ≤ C_min(f)` whenever `k ≤ C(f, a)` for every input `a : BitString n`. -/
theorem le_minCert {n k : ℕ} {f : BooleanFunction n} (h : ∀ a : BitString n, k ≤ certAt f a) :
    k ≤ minCert f :=
  Finset.le_inf' _ _ fun a _ ↦ h a

/-- `C_min(f) ≤ C(f)` for every Boolean function `f : BooleanFunction n`. -/
theorem minCert_le_cert {n : ℕ} (f : BooleanFunction n) : minCert f ≤ cert f :=
  (minCert_le_certAt f fun _ ↦ false).trans (certificateComplexityAt_le_certificateComplexity f _)

/-- Every constant Boolean function has `C(f, a) = 0` at every input. -/
theorem certAt_of_isConst {n : ℕ} {f : BooleanFunction n} (hf : Function.IsConst f)
    (a : BitString n) : certAt f a = 0 :=
  Nat.eq_zero_of_le_zero
    ((certificateComplexityAt_le (S := ∅) fun y _ ↦ hf y a).trans_eq Finset.card_empty)

/-- `C_0(f) = 0` if and only if `f` is constant. -/
theorem certZero_eq_zero_iff_isConst {n : ℕ} {f : BooleanFunction n} :
    certZero f = 0 ↔ Function.IsConst f := by
  refine ⟨fun h0 x y ↦ ?_, fun hf ↦ ?_⟩
  · by_contra hxy
    wlog hx : f x = false generalizing x y
    · exact this y x (Ne.symm hxy) (by simpa [hx] using hxy)
    have hcx : certAt f x = 0 :=
      Nat.eq_zero_of_le_zero ((certificateComplexityAt_le_certificateComplexityFor hx).trans_eq h0)
    obtain ⟨S, hS, hScard⟩ := exists_isCertificate_card_eq f x
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp (hScard.trans hcx)
    exact hxy (hS y fun _ h ↦ (Finset.notMem_empty _ h).elim).symm
  · exact Nat.eq_zero_of_le_zero (Finset.sup_le fun a _ ↦ (certAt_of_isConst hf a).le)

/-- `C_1(f) = 0` if and only if `f` is constant. -/
theorem certOne_eq_zero_iff_isConst {n : ℕ} {f : BooleanFunction n} :
    certOne f = 0 ↔ Function.IsConst f := by
  have hnot : certZero (fun x ↦ !f x) = certOne f := by
    simpa [certZero, certOne] using certificateComplexityFor_not f false
  rw [← hnot, certZero_eq_zero_iff_isConst]
  exact ⟨fun h x y ↦ Bool.not_inj (h x y), fun h x y ↦ congrArg (!·) (h x y)⟩

/-! ## Section 2 & Appendix A: Fourier Sparsity, Subcubes, and Kill Number -/

/-- Total `{0, 1}`-valued Fourier sparsity `spar(f)`. -/
noncomputable abbrev spar {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) : ℕ :=
  fourierSparsity f

/-- Nonempty-frequency `{0, 1}`-valued Fourier sparsity `spar̃(f)`. -/
noncomputable abbrev sparNonempty {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) : ℕ :=
  nonemptyFourierSparsity f

/-- `±1`-encoding Fourier sparsity `spar̂(f)`. -/
noncomputable abbrev pmSpar {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) : ℕ :=
  signFourierSparsity f

/-- A subcube `J = (S, ρ)` of `{0, 1}^ι` fixing `S : Finset ι` according to `ρ : S → Bool`. -/
@[ext]
structure Subcube (ι : Type*) where
  /-- Subset of coordinates fixed by the subcube. -/
  fixedSet : Finset ι
  /-- Assignment to the fixed coordinates. -/
  assign : fixedSet → Bool

/-- Equivalence between `Subcube ι` and `Σ S : Finset ι, (S → Bool)`. -/
def Subcube.equivSigma (ι : Type*) : Subcube ι ≃ Σ S : Finset ι, (S → Bool) where
  toFun J := ⟨J.fixedSet, J.assign⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance Subcube.instFintype {ι : Type*} [Fintype ι] [DecidableEq ι] : Fintype (Subcube ι) :=
  Fintype.ofEquiv (Σ S : Finset ι, (S → Bool)) (Subcube.equivSigma ι).symm

/-- Empty subcube fixing no coordinates (`co-dim = 0`). -/
def Subcube.empty (ι : Type*) : Subcube ι where
  fixedSet := ∅
  assign i := (Finset.notMem_empty _ i.2).elim

/-- The empty subcube fixes the empty coordinate set. -/
@[simp] theorem Subcube.fixedSet_empty (ι : Type*) : (Subcube.empty ι).fixedSet = ∅ := by rfl

/-- Co-dimension `co-dim(J) = |S|` of a subcube `J = (S, ρ)`. -/
def Subcube.codim {ι : Type*} (J : Subcube ι) : ℕ :=
  J.fixedSet.card

/-- Co-dimension of a constructed subcube `⟨S, ρ⟩` is `S.card`. -/
@[simp] theorem Subcube.codim_mk {ι : Type*} (S : Finset ι) (ρ : S → Bool) :
    (Subcube.mk S ρ).codim = S.card := by rfl

/-- Co-dimension of the empty subcube is `0`. -/
@[simp] theorem Subcube.codim_empty (ι : Type*) : (Subcube.empty ι).codim = 0 :=
  Finset.card_empty

/-- `J.codim` equals `J.fixedSet.card`. -/
theorem Subcube.codim_eq_card_fixedSet {ι : Type*} (J : Subcube ι) :
    J.codim = J.fixedSet.card := by rfl

/-- Restriction `f|J` of `f : (ι → Bool) → α` to `{i : ι // i ∉ J.fixedSet}`. -/
def Subcube.restrict {ι α : Type*} [DecidableEq ι] (f : (ι → Bool) → α) (J : Subcube ι) :
    ({i : ι // i ∉ J.fixedSet} → Bool) → α :=
  subcubeRestrict f J.fixedSet J.assign

/-- If `x` agrees with `J.assign` on `J.fixedSet` and with `y` outside `J.fixedSet`, then
`J.restrict f y = f x`. -/
theorem Subcube.restrict_congr_arg {ι α : Type*} [DecidableEq ι] (f : (ι → Bool) → α)
    (J : Subcube ι) (y : {i : ι // i ∉ J.fixedSet} → Bool) {x : ι → Bool}
    (hS : ∀ i : J.fixedSet, x i.1 = J.assign i)
    (hnot : ∀ j : {i : ι // i ∉ J.fixedSet}, x j.1 = y j) :
    J.restrict f y = f x :=
  subcubeRestrict_congr_arg f J.fixedSet J.assign y hS hnot

/-- If `f` takes the constant value `c` on every input agreeing with `J`, then `J.restrict f` is
constant. -/
theorem Subcube.isConst_restrict_of_forall_eq {ι α : Type*} [DecidableEq ι]
    {f : (ι → Bool) → α} {J : Subcube ι} {c : α}
    (h : ∀ x : ι → Bool, (∀ i : J.fixedSet, x i.1 = J.assign i) → f x = c) :
    Function.IsConst (J.restrict f) := fun y₁ y₂ ↦ by
  have hv : ∀ y, J.restrict f y = c := fun y ↦
    (Subcube.restrict_congr_arg f J y
      (x := fun i ↦ if hi : i ∈ J.fixedSet then J.assign ⟨i, hi⟩ else y ⟨i, hi⟩)
      (fun i ↦ dite_eq_left i.2) (fun j ↦ dite_eq_right j.2)).trans (h _ fun i ↦ dite_eq_left i.2)
  rw [hv y₁, hv y₂]

/-- Subcube kill number `K(f) = min { co-dim(J) | f|J is constant }`. -/
noncomputable def subcubeKillNumber {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → Bool) : ℕ :=
  sInf {k : ℕ | ∃ J : Subcube ι, Function.IsConst (J.restrict f) ∧ J.codim = k}

/-- When no finite subcube makes `f` constant, `subcubeKillNumber f = 0`. -/
theorem subcubeKillNumber_eq_zero_of_not_exists {ι : Type*} [DecidableEq ι]
    {f : (ι → Bool) → Bool} (h : ¬ ∃ J : Subcube ι, Function.IsConst (J.restrict f)) :
    subcubeKillNumber f = 0 := by
  unfold subcubeKillNumber
  have hemp : {k : ℕ | ∃ J : Subcube ι, Function.IsConst (J.restrict f) ∧ J.codim = k} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨J, hJ, _⟩ ↦ h ⟨J, hJ⟩
  rw [hemp, Nat.sInf_empty]

/-- Any subcube `J` on which `f|J` is constant bounds `subcubeKillNumber f` by `J.codim`. -/
theorem subcubeKillNumber_le_of_isConst {ι : Type*} [DecidableEq ι] {f : (ι → Bool) → Bool}
    {J : Subcube ι} (hJ : Function.IsConst (J.restrict f)) :
    subcubeKillNumber f ≤ J.codim :=
  Nat.sInf_le ⟨J, hJ, rfl⟩

/-- Attainment of `subcubeKillNumber f` over a finite coordinate type `ι`. -/
theorem exists_subcube_isConst_codim_eq {ι : Type*} [Finite ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    ∃ J : Subcube ι, Function.IsConst (J.restrict f) ∧ J.codim = subcubeKillNumber f := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let J_all : Subcube ι := ⟨Finset.univ, fun _ ↦ false⟩
  have hconst_all : Function.IsConst (J_all.restrict f) := fun x y ↦ by
    have hxy : x = y := funext fun j ↦ (j.2 (Finset.mem_univ j.1)).elim
    rw [hxy]
  obtain ⟨J, hJ, hcodim⟩ :=
    Nat.sInf_mem (s := {k : ℕ | ∃ J : Subcube ι, Function.IsConst (J.restrict f) ∧ J.codim = k})
      ⟨J_all.codim, J_all, hconst_all, rfl⟩
  exact ⟨J, hJ, hcodim⟩

/-- **Theorem 2.4 & Appendix A** (, Shpilka–Tal–Volk / Mande–Sanyal):
If `f|(S, ρ)` is constant, then `spar̃(f|(S, ρ')) ≤ spar̃(f) / 2` for every `ρ' : S → Bool`. -/
theorem thm_rest_sparsity {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool)
    (S : Finset ι) (ρ ρ' : S → Bool)
    (hconst : Function.IsConst (subcubeRestrict f S ρ)) :
    (sparNonempty (subcubeRestrict f S ρ') : ℝ) ≤
      (sparNonempty f : ℝ) / 2 := by
  have hnat : 2 * sparNonempty (subcubeRestrict f S ρ') ≤ sparNonempty f :=
    two_mul_nonemptyFourierSparsity_subcubeRestrict_le f S ρ ρ' hconst
  have hreal : (2 : ℝ) * (sparNonempty (subcubeRestrict f S ρ') : ℝ) ≤
      (sparNonempty f : ℝ) := by exact_mod_cast hnat
  linarith

/-! ## Section 2 & Section 4: Standard & Symmetric Boolean Functions, Gap, and Table 1 -/

/-- Constant Boolean function on `n` bits. -/
@[expose] def constFn (n : ℕ) (b : Bool) : BooleanFunction n :=
  fun _ ↦ b

/-- Threshold function `Thr^k_n` (`1` iff Hamming weight `≥ k`). -/
abbrev thrFn (n k : ℕ) : BooleanFunction n :=
  Cslib.threshold n k

/-- Conjunction `AND_n = Thr^n_n` on `n` bits. -/
abbrev andFn (n : ℕ) : BooleanFunction n :=
  Cslib.threshold n n

/-- Disjunction `OR_n = Thr^1_n` on `n` bits. -/
abbrev orFn (n : ℕ) : BooleanFunction n :=
  Cslib.threshold n 1

/-- Parity function `Parity_n` on `n` bits. -/
abbrev parityFn (n : ℕ) : BooleanFunction n :=
  Cslib.parity n

/-- Majority function `Maj_n` (`1` iff strictly more than `⌊n/2⌋` bits are `1`, matching Table 1:
`Maj_{2k} = Thr^{k+1}_{2k}` and `Maj_{2k+1} = Thr^{k+1}_{2k+1}`). -/
abbrev majFn (n : ℕ) : BooleanFunction n :=
  Cslib.strictMajority n

/-- Symmetric function `Maj_n ∨ Parity_n` from Lemma 5.5. -/
@[expose] def majOrParity (n : ℕ) : BooleanFunction n :=
  fun x ↦ majFn n x || parityFn n x

/-- `andFn n x = true` iff all `n` coordinates of `x` are `true`. -/
theorem andFn_eq_true_iff {n : ℕ} {x : BitString n} :
    andFn n x = true ↔ ∀ i : Fin n, x i = true := by
  dsimp [andFn]
  rw [threshold_self, decide_eq_true_iff]

/-- `andFn n x = false` iff some coordinate of `x` is `false`. -/
theorem andFn_eq_false_iff {n : ℕ} {x : BitString n} :
    andFn n x = false ↔ ∃ i : Fin n, x i = false := by
  rw [← Bool.not_eq_true, andFn_eq_true_iff, not_forall]
  exact exists_congr fun _ ↦ Bool.eq_false_iff.symm

/-- `orFn n x = true` iff some coordinate of `x` is `true`. -/
theorem orFn_eq_true_iff {n : ℕ} {x : BitString n} :
    orFn n x = true ↔ ∃ i : Fin n, x i = true := by
  dsimp [orFn]
  rw [threshold_one_right, decide_eq_true_iff]

/-- `orFn n x = false` iff all coordinates of `x` are `false`. -/
theorem orFn_eq_false_iff {n : ℕ} {x : BitString n} :
    orFn n x = false ↔ ∀ i : Fin n, x i = false := by
  rw [← Bool.not_eq_true, orFn_eq_true_iff, not_exists]
  exact forall_congr' fun _ ↦ Bool.eq_false_iff.symm

/-- `parityFn n x` equals `parityOn Finset.univ x`. -/
theorem parityFn_eq_parityOn (n : ℕ) (x : BitString n) :
    parityFn n x = parityOn Finset.univ x := by rfl

/-- `parityFn n x` equals `decide (weight x % 2 = 1)`. -/
theorem parityFn_eq_decide_weight (n : ℕ) (x : BitString n) :
    parityFn n x = decide (weight x % 2 = 1) := by rfl

/-- `majFn n x = true` iff `n / 2 < weight x`. -/
theorem majFn_eq_true_iff {n : ℕ} {x : BitString n} :
    majFn n x = true ↔ n / 2 < weight x :=
  strictMajority_eq_true_iff

/-- `majFn n x = false` iff `weight x ≤ n / 2`. -/
theorem majFn_eq_false_iff {n : ℕ} {x : BitString n} :
    majFn n x = false ↔ weight x ≤ n / 2 :=
  strictMajority_eq_false_iff

/-- Pointwise expansion of `majOrParity n x`. -/
theorem majOrParity_eq_or (n : ℕ) (x : BitString n) :
    majOrParity n x = (majFn n x || parityFn n x) := by rfl

/-- Symmetry predicate on `BooleanFunction n`. -/
abbrev IsSymmetric {n : ℕ} (f : BooleanFunction n) : Prop :=
  f.IsSymmetric

/-- Canonical `n`-bit string `1^k 0^{n-k}` of Hamming weight `min k n`. -/
def canonicalInput (n k : ℕ) : BitString n :=
  fun i ↦ decide (i.1 < k)

/-- For `k ≤ n`, `canonicalInput n k` has Hamming weight `k`. -/
theorem weight_canonicalInput {n k : ℕ} (hk : k ≤ n) :
    weight (canonicalInput n k) = k := by
  let emb : Fin k ↪ Fin n :=
    ⟨fun j ↦ ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ canonicalInput n k i = true) =
      Finset.univ.map emb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, canonicalInput, decide_eq_true_eq,
      Finset.mem_map, emb]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [weight, hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Weight-indexed value `f_k` of a Boolean function `f : BooleanFunction n` at weight `k`. -/
def symmEval {n : ℕ} (f : BooleanFunction n) (k : ℕ) : Bool :=
  f (canonicalInput n k)

/-- `symmEval f k` evaluates `f` at `canonicalInput n k`. -/
theorem symmEval_canonical {n : ℕ} (f : BooleanFunction n) (k : ℕ) :
    symmEval f k = f (canonicalInput n k) := by rfl

/-- Every symmetric Boolean function `f` satisfies `f x = symmEval f (weight x)`. -/
theorem symmEval_weight {n : ℕ} {f : BooleanFunction n} (hf : IsSymmetric f) (x : BitString n) :
    symmEval f (weight x) = f x :=
  hf _ _ (weight_canonicalInput (weight_le_length x))

/-- Parity is symmetric: `parityFn n x = decide (weight x % 2 = 1)`. -/
theorem isSymmetric_parityFn (n : ℕ) : IsSymmetric (parityFn n) :=
  fun _ _ h ↦ congrArg (fun w ↦ decide (w % 2 = 1)) h

/-- `majOrParity n` is symmetric. -/
theorem isSymmetric_majOrParity (n : ℕ) : IsSymmetric (majOrParity n) :=
  fun x y h ↦ by simp [majOrParity, isSymmetric_strictMajority x y h, isSymmetric_parityFn n x y h]

/-- Predicate asserting `[a, b] ⊆ [0, n]` is a constant weight interval of `f`. -/
@[expose] def IsConstInterval {n : ℕ} (f : BooleanFunction n) (a b : ℕ) : Prop :=
  a ≤ b ∧ b ≤ n ∧ ∀ k, a ≤ k → k ≤ b → symmEval f k = symmEval f a

instance instDecidableIsConstInterval {n : ℕ} (f : BooleanFunction n) (a b : ℕ) :
    Decidable (IsConstInterval f a b) :=
  decidable_of_iff (a ≤ b ∧ b ≤ n ∧ ∀ k ∈ Finset.Icc a b, symmEval f k = symmEval f a)
    ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun k hak hkb ↦ h3 k (Finset.mem_Icc.mpr ⟨hak, hkb⟩)⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun k hk ↦ h3 k (Finset.mem_Icc.mp hk).1
        (Finset.mem_Icc.mp hk).2⟩⟩

/-- Finite set of all constant weight intervals `(a, b)` of `f` in `[0, n]`. -/
def constIntervals {n : ℕ} (f : BooleanFunction n) : Finset (ℕ × ℕ) :=
  (Finset.Icc 0 n ×ˢ Finset.Icc 0 n).filter fun p ↦ IsConstInterval f p.1 p.2

/-- `(0, 0)` is always a constant weight interval of `f`. -/
theorem zero_mem_constIntervals {n : ℕ} (f : BooleanFunction n) :
    (0, 0) ∈ constIntervals f := by
  unfold constIntervals
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨⟨le_rfl, Nat.zero_le n⟩, ⟨le_rfl, Nat.zero_le n⟩⟩, le_rfl, Nat.zero_le n,
    fun k _ h0k ↦ by rw [Nat.eq_zero_of_le_zero h0k]⟩

/-- Maximum constant-interval gap `Gap(f) = max_{0 ≤ a ≤ b ≤ n} { b - a | f_a = ... = f_b }`. -/
def symmGap {n : ℕ} (f : BooleanFunction n) : ℕ :=
  (constIntervals f).sup fun p ↦ p.2 - p.1

/-- Any constant interval `[a, b]` of `f` has length `b - a ≤ symmGap f`. -/
theorem sub_le_symmGap {n : ℕ} {f : BooleanFunction n} {a b : ℕ} (h : IsConstInterval f a b) :
    b - a ≤ symmGap f := by
  change (fun p : ℕ × ℕ ↦ p.2 - p.1) (a, b) ≤ symmGap f
  refine Finset.le_sup (f := fun p : ℕ × ℕ ↦ p.2 - p.1) ?_
  unfold constIntervals
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨⟨Nat.zero_le a, h.1.trans h.2.1⟩, ⟨Nat.zero_le b, h.2.1⟩⟩, h⟩

/-- Attainment of `symmGap f` by a constant weight interval `[a, b]`. -/
theorem exists_isConstInterval_symmGap {n : ℕ} (f : BooleanFunction n) :
    ∃ a b : ℕ, IsConstInterval f a b ∧ b - a = symmGap f := by
  obtain ⟨⟨a, b⟩, hmem, heq⟩ :=
    Finset.exists_mem_eq_sup (constIntervals f) ⟨(0, 0), zero_mem_constIntervals f⟩
      (fun p ↦ p.2 - p.1)
  exact ⟨a, b, (Finset.mem_filter.mp hmem).2, heq.symm⟩

/-- Predicate asserting `[a, b] ⊆ [0, n]` is a maximal constant weight interval of `f`, with
boundary conventions `f_{-1} ≠ f_0` and `f_{n+1} ≠ f_n`. -/
@[expose] def IsMaxConstInterval {n : ℕ} (f : BooleanFunction n) (a b : ℕ) : Prop :=
  IsConstInterval f a b ∧
    (0 < a → symmEval f (a - 1) ≠ symmEval f a) ∧
    (b < n → symmEval f b ≠ symmEval f (b + 1))

instance instDecidableIsMaxConstInterval {n : ℕ} (f : BooleanFunction n) (a b : ℕ) :
    Decidable (IsMaxConstInterval f a b) :=
  inferInstanceAs (Decidable (IsConstInterval f a b ∧ _ ∧ _))

/-- Finite set of all maximal constant weight intervals `(a, b)` of `f` in `[0, n]`. -/
def maxConstIntervals {n : ℕ} (f : BooleanFunction n) : Finset (ℕ × ℕ) :=
  (Finset.Icc 0 n ×ˢ Finset.Icc 0 n).filter fun p ↦ IsMaxConstInterval f p.1 p.2

/-- Every constant interval `[a₀, b₀]` of `f` extends to a maximal constant interval `[a, b]`
containing `[a₀, b₀]`. -/
theorem exists_isMaxConstInterval_containing {n : ℕ} (f : BooleanFunction n) {a₀ b₀ : ℕ}
    (h₀ : IsConstInterval f a₀ b₀) :
    ∃ a b : ℕ, a ≤ a₀ ∧ b₀ ≤ b ∧ IsMaxConstInterval f a b := by
  let leftSet := (Finset.Icc 0 a₀).filter
    fun a ↦ ∀ k, a ≤ k → k ≤ a₀ → symmEval f k = symmEval f a₀
  have hleft_ne : leftSet.Nonempty := ⟨a₀, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le a₀, le_rfl⟩, fun k h1 h2 ↦ by
      have hk : k = a₀ := by omega
      rw [hk]⟩⟩
  let a := leftSet.min' hleft_ne
  have ha_mem := leftSet.min'_mem hleft_ne
  obtain ⟨ha_icc, ha_const⟩ := Finset.mem_filter.mp ha_mem
  have ha_le : a ≤ a₀ := (Finset.mem_Icc.mp ha_icc).2
  let rightSet := (Finset.Icc b₀ n).filter
    fun b ↦ ∀ k, b₀ ≤ k → k ≤ b → symmEval f k = symmEval f a₀
  have hright_ne : rightSet.Nonempty := ⟨b₀, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, h₀.2.1⟩, fun k h1 h2 ↦ by
      have hk : k = b₀ := by omega
      rw [hk]
      exact h₀.2.2 b₀ h₀.1 le_rfl⟩⟩
  let b := rightSet.max' hright_ne
  have hb_mem := rightSet.max'_mem hright_ne
  obtain ⟨hb_icc, hb_const⟩ := Finset.mem_filter.mp hb_mem
  obtain ⟨hb₀_le, hb_le_n⟩ := Finset.mem_Icc.mp hb_icc
  have hfa : symmEval f a = symmEval f a₀ := ha_const a le_rfl ha_le
  have hci : IsConstInterval f a b := by
    refine ⟨ha_le.trans (h₀.1.trans hb₀_le), hb_le_n, fun k hak hkb ↦ ?_⟩
    rw [hfa]
    by_cases hka₀ : k ≤ a₀
    · exact ha_const k hak hka₀
    · by_cases hkb₀ : k ≤ b₀
      · exact h₀.2.2 k (by omega) hkb₀
      · exact hb_const k (by omega) hkb
  refine ⟨a, b, ha_le, hb₀_le, hci, fun ha_pos heq ↦ ?_, fun hb_lt heq ↦ ?_⟩
  · have hmem' : a - 1 ∈ leftSet := by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, fun k hk1 hk2 ↦ ?_⟩
      rcases eq_or_lt_of_le hk1 with rfl | hlt
      · exact heq.trans hfa
      · exact ha_const k (by omega) hk2
    have hmin := leftSet.min'_le (a - 1) hmem'
    omega
  · have hfb : symmEval f b = symmEval f a₀ := hb_const b hb₀_le le_rfl
    have hmem' : b + 1 ∈ rightSet := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun k hk1 hk2 ↦ ?_⟩
      rcases lt_or_eq_of_le hk2 with hlt | rfl
      · exact hb_const k hk1 (by omega)
      · exact heq.symm.trans hfb
    have hmax := rightSet.le_max' (b + 1) hmem'
    omega

/-- Every weight `w ≤ n` belongs to a maximal constant interval `[a, b]` of `f`. -/
theorem exists_isMaxConstInterval_of_le {n : ℕ} (f : BooleanFunction n) {w : ℕ} (hw : w ≤ n) :
    ∃ a b : ℕ, a ≤ w ∧ w ≤ b ∧ IsMaxConstInterval f a b :=
  exists_isMaxConstInterval_containing f
    ⟨le_rfl, hw, fun k h1 h2 ↦ by
      have hk : k = w := by omega
      rw [hk]⟩

/-- `maxConstIntervals f` is always nonempty. -/
theorem maxConstIntervals_nonempty {n : ℕ} (f : BooleanFunction n) :
    (maxConstIntervals f).Nonempty := by
  obtain ⟨a, b, _, _, hmax⟩ := exists_isMaxConstInterval_of_le f (Nat.zero_le n)
  exact ⟨(a, b), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le a, hmax.1.1.trans hmax.1.2.1⟩,
      Finset.mem_Icc.mpr ⟨Nat.zero_le b, hmax.1.2.1⟩⟩, hmax⟩⟩

/-- Minimum maximal-constant-interval gap
`Gap_min(f) = min_{0 ≤ a ≤ b ≤ n} { b - a | f_{a-1} ≠ f_a = ... = f_b ≠ f_{b+1} }`. -/
def symmMinGap {n : ℕ} (f : BooleanFunction n) : ℕ :=
  (maxConstIntervals f).inf' (maxConstIntervals_nonempty f) fun p ↦ p.2 - p.1

/-- `symmMinGap f ≤ b - a` for every maximal constant interval `[a, b]` of `f`. -/
theorem symmMinGap_le_sub {n : ℕ} {f : BooleanFunction n} {a b : ℕ}
    (h : IsMaxConstInterval f a b) : symmMinGap f ≤ b - a := by
  change symmMinGap f ≤ (fun p : ℕ × ℕ ↦ p.2 - p.1) (a, b)
  refine Finset.inf'_le (f := fun p : ℕ × ℕ ↦ p.2 - p.1) ?_
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le a, h.1.1.trans h.1.2.1⟩,
      Finset.mem_Icc.mpr ⟨Nat.zero_le b, h.1.2.1⟩⟩, h⟩

/-- Attainment of `symmMinGap f` by a maximal constant interval `[a, b]`. -/
theorem exists_isMaxConstInterval_symmMinGap {n : ℕ} (f : BooleanFunction n) :
    ∃ a b : ℕ, IsMaxConstInterval f a b ∧ b - a = symmMinGap f := by
  obtain ⟨⟨a, b⟩, hmem, heq⟩ :=
    Finset.exists_mem_eq_inf' (maxConstIntervals_nonempty f) (fun p ↦ p.2 - p.1)
  exact ⟨a, b, (Finset.mem_filter.mp hmem).2, heq.symm⟩

private lemma weightedDepth_queryAll_le {ι β : Type*} [DecidableEq ι] (f : (ι → Bool) → β)
    (l : List ι) (a : ι → Bool) (w : ι → ℕ) :
    (Cslib.DecisionTree.queryAll f l a).weightedDepth w ≤ (l.map w).sum := by
  induction l generalizing a with
  | nil => simp [Cslib.DecisionTree.queryAll]
  | cons i rest ih =>
    simp only [Cslib.DecisionTree.queryAll, Cslib.DecisionTree.graft_cons,
      Cslib.DecisionTree.weightedDepth_node, List.map_cons, List.sum_cons] at ih ⊢
    have h0 := ih (Function.update a i false)
    have h1 := ih (Function.update a i true)
    omega

/-- For any function `f : (ι → Bool) → β` over `[Fintype ι]`, `Depth_w(f, w) ≤ ∑ i, w i`. -/
theorem wDepth_le_sum {ι β : Type*} [Fintype ι] (f : (ι → Bool) → β) (w : ι → ℕ) :
    wDepth f w ≤ ∑ i : ι, w i := by
  classical
  let t := Cslib.DecisionTree.queryAll f Finset.univ.toList (fun _ ↦ false)
  have ht : t.Computes f := fun x ↦ by simp [t, Cslib.DecisionTree.eval_queryAll]
  refine (PaperLib.DecisionTree.weightedComplexity_le_weightedDepth ht w).trans ?_
  refine (weightedDepth_queryAll_le f Finset.univ.toList _ w).trans_eq ?_
  change (Finset.univ.toList.map w).sum = (Finset.univ.1.map w).sum
  rw [← Finset.coe_toList Finset.univ, Multiset.map_coe, Multiset.sum_coe]

/-- **Proposition 2.2**:
Every non-constant symmetric Boolean function `f : BooleanFunction n` is evasive (`Depth(f) = n`)
and satisfies `Depth_w(f, w) = ∑ i, w i` for every weight vector `w`. -/
theorem prop_symm_evasive {n : ℕ} {f : BooleanFunction n} (hf : IsSymmetric f)
    (hnc : ¬ Function.IsConst f) :
    IsEvasive f ∧ ∀ w : Fin n → ℕ, wDepth f w = ∑ i : Fin n, w i := by
  have hev : dtDepth f = n := Cslib.DecisionTree.complexity_eq_card_of_isSymmetric hf hnc
  refine ⟨by simpa [IsEvasive] using hev, fun w ↦ le_antisymm (wDepth_le_sum f w) ?_⟩
  obtain ⟨t, hred, hc, hw⟩ := PaperLib.DecisionTree.exists_isReduced_computes_weightedComplexity f w
  have hd : Fintype.card (Fin n) ≤ t.depth :=
    (Fintype.card_fin n).trans_le (hev.symm.trans_le (Cslib.DecisionTree.complexity_le_depth hc))
  exact (PaperLib.DecisionTree.sum_le_weightedDepth_of_isReduced_of_card_le_depth hred hd
    w).trans_eq hw

/-! ### Proof of Proposition 2.8 -/

private def insertBitAt {n : ℕ} (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) :
    Fin (n + 1) → Bool :=
  fun j ↦
    if hji : j = i then b
    else if hlt : j.1 < i.1 then y ⟨j.1, by have := i.2; omega⟩
    else y ⟨j.1 - 1, by have := j.2; have : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h); omega⟩

private lemma weight_insertBitAt {n : ℕ} (i : Fin (n + 1)) (b : Bool) (y : Fin n → Bool) :
    weight (insertBitAt i b y) = b.toNat + weight y := by
  rw [weight_eq_sum_toNat, weight_eq_sum_toNat,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ (insertBitAt i b y j).toNat) (Finset.mem_univ i)]
  have hi_val : insertBitAt i b y i = b := by simp [insertBitAt]
  rw [hi_val]
  congr 1
  let embFun (k : Fin n) : Fin (n + 1) :=
    if k.1 < i.1 then ⟨k.1, by have := i.2; omega⟩ else ⟨k.1 + 1, by have := k.2; omega⟩
  have hemb_inj : Function.Injective embFun := fun k₁ k₂ h ↦ by
    have hval := congrArg Fin.val h
    dsimp only [embFun] at hval
    split_ifs at hval <;> dsimp only at hval <;> exact Fin.ext (by omega)
  let emb : Fin n ↪ Fin (n + 1) := ⟨embFun, hemb_inj⟩
  have herase : Finset.univ.erase i = Finset.univ.map emb := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and]
    change j ≠ i ↔ ∃ k : Fin n, embFun k = j
    refine ⟨fun hne ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · by_cases hlt : j.1 < i.1
      · exact ⟨⟨j.1, by have := i.2; omega⟩, by simp [embFun, hlt]⟩
      · have hjne : j.1 ≠ i.1 := fun he ↦ hne (Fin.ext he)
        refine ⟨⟨j.1 - 1, by have := j.2; omega⟩, ?_⟩
        have hge : ¬ j.1 - 1 < i.1 := by omega
        dsimp only [embFun]
        rw [ite_eq_right hge]
        ext; dsimp; omega
    · rw [← hk]
      dsimp only [embFun]
      split_ifs <;> intro heq <;> have := congrArg Fin.val heq <;> dsimp at this <;> omega
  rw [herase, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (insertBitAt i b y (embFun k)).toNat = (y k).toNat
  by_cases hlt : k.1 < i.1
  · have hemb : embFun k = ⟨k.1, by have := i.2; omega⟩ := by simp [embFun, hlt]
    have hne : embFun k ≠ i := by
      rw [hemb]; intro he; have := congrArg Fin.val he; dsimp at this; omega
    have hlt' : (embFun k).1 < i.1 := by rw [hemb]; exact hlt
    rw [insertBitAt, dite_eq_right hne, dite_eq_left hlt']
    congr 2; ext; simp [hemb]
  · have hemb : embFun k = ⟨k.1 + 1, by have := k.2; omega⟩ := by simp [embFun, hlt]
    have hne : embFun k ≠ i := by
      rw [hemb]; intro he; have := congrArg Fin.val he; dsimp at this; omega
    have hnotlt : ¬ (embFun k).1 < i.1 := by rw [hemb]; dsimp; omega
    rw [insertBitAt, dite_eq_right hne, dite_eq_right hnotlt]
    congr 2; ext; simp [hemb]

private def restrictTreeFin {n : ℕ} (i : Fin (n + 1)) (b : Bool) :
    Cslib.DecisionTree (Fin (n + 1)) Bool → Cslib.DecisionTree (Fin n) Bool
  | .leaf c => .leaf c
  | .node j left right =>
    if hji : j = i then
      cond b (restrictTreeFin i b right) (restrictTreeFin i b left)
    else
      .node
        (if hlt : j.1 < i.1 then ⟨j.1, by have := i.2; omega⟩
          else ⟨j.1 - 1, by have := j.2; have : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h); omega⟩)
        (restrictTreeFin i b left) (restrictTreeFin i b right)

private lemma eval_restrictTreeFin {n : ℕ} (i : Fin (n + 1)) (b : Bool)
    (t : Cslib.DecisionTree (Fin (n + 1)) Bool) (y : Fin n → Bool) :
    (restrictTreeFin i b t).eval y = t.eval (insertBitAt i b y) := by
  induction t with
  | leaf _ => rfl
  | node j l r ihl ihr =>
    simp only [restrictTreeFin, Cslib.DecisionTree.eval_node]
    by_cases hji : j = i
    · subst hji
      have hval : insertBitAt j b y j = b := by simp [insertBitAt]
      rw [dite_eq_left rfl, hval]
      cases b <;> simp [ihl, ihr]
    · rw [dite_eq_right hji, Cslib.DecisionTree.eval_node]
      have hval' :
          y (if hlt : j.1 < i.1 then ⟨j.1, by have := i.2; omega⟩
            else ⟨j.1 - 1, by have := j.2; have : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h); omega⟩) =
            insertBitAt i b y j := by
        rw [insertBitAt, dite_eq_right hji]
        by_cases hlt : j.1 < i.1
        · rw [dite_eq_left hlt, dite_eq_left hlt]
        · rw [dite_eq_right hlt, dite_eq_right hlt]
      rw [hval']
      cases insertBitAt i b y j <;> simp [ihl, ihr]

private lemma rank_restrictTreeFin_le {n : ℕ} (i : Fin (n + 1)) (b : Bool)
    (t : Cslib.DecisionTree (Fin (n + 1)) Bool) :
    (restrictTreeFin i b t).rank ≤ t.rank := by
  induction t with
  | leaf _ => simp [restrictTreeFin]
  | node j l r ihl ihr =>
    simp only [restrictTreeFin]
    by_cases hji : j = i
    · rw [dite_eq_left hji]
      cases b
      · exact ihl.trans (Cslib.DecisionTree.rank_left_le_rank_node j l r)
      · exact ihr.trans (Cslib.DecisionTree.rank_right_le_rank_node j l r)
    · rw [dite_eq_right hji, Cslib.DecisionTree.rank_node, Cslib.DecisionTree.rank_node]
      split_ifs <;> omega

private def profileFn (n : ℕ) (g : ℕ → Bool) : BooleanFunction n :=
  fun x ↦ g (weight x)

private lemma symmEval_profileFn {n : ℕ} (g : ℕ → Bool) {k : ℕ} (hk : k ≤ n) :
    symmEval (profileFn n g) k = g k := by
  simp [symmEval, profileFn, weight_canonicalInput hk]

private lemma dtRank_profileFn (n : ℕ) (g : ℕ → Bool) :
    dtRank (profileFn n g) = n - symmGap (profileFn n g) := by
  induction n generalizing g with
  | zero =>
    have hconst : Function.IsConst (profileFn 0 g) := fun x y ↦ by
      rw [Subsingleton.elim x y]
    dsimp only [dtRank]
    rw [PaperLib.DecisionTree.rankComplexity_eq_zero_iff_isConst.mpr hconst, Nat.zero_sub]
  | succ n ih =>
    set F := profileFn (n + 1) g
    set G := symmGap F
    by_cases hG : G = n + 1
    · obtain ⟨a, b, hci, hba⟩ := exists_isConstInterval_symmGap F
      have ha0 : a = 0 := by have := hci.2.1; omega
      have hb1 : b = n + 1 := by have := hci.2.1; omega
      subst ha0 hb1
      have hconst : Function.IsConst F := fun x y ↦ by
        have hx := weight_le_length x
        have hy := weight_le_length y
        have h1 := (symmEval_profileFn g hx).symm.trans (hci.2.2 (weight x) (Nat.zero_le _) hx)
        have h2 := (symmEval_profileFn g hy).symm.trans (hci.2.2 (weight y) (Nat.zero_le _) hy)
        exact h1.trans h2.symm
      dsimp only [dtRank]
      rw [PaperLib.DecisionTree.rankComplexity_eq_zero_iff_isConst.mpr hconst, hG, Nat.sub_self]
    · have hGle : G ≤ n := by
        obtain ⟨a, b, hci, hba⟩ := exists_isConstInterval_symmGap F
        have := hci.2.1
        omega
      let g₀ : ℕ → Bool := g
      let g₁ : ℕ → Bool := fun k ↦ g (k + 1)
      set F₀ := profileFn n g₀
      set F₁ := profileFn n g₁
      set G₀ := symmGap F₀
      set G₁ := symmGap F₁
      have hG₀_le : G₀ ≤ G := by
        obtain ⟨a, b, hci, hba⟩ := exists_isConstInterval_symmGap F₀
        have hab := hci.1
        have hbn := hci.2.1
        dsimp only [G₀]
        rw [← hba]
        refine sub_le_symmGap ⟨hab, by omega, fun k hak hkb ↦ ?_⟩
        have hk_n : k ≤ n := hkb.trans hbn
        have ha_n : a ≤ n := hab.trans hbn
        rw [symmEval_profileFn g (by omega), symmEval_profileFn g (by omega)]
        have h := hci.2.2 k hak hkb
        rwa [symmEval_profileFn g₀ hk_n, symmEval_profileFn g₀ ha_n] at h
      have hG₁_le : G₁ ≤ G := by
        obtain ⟨a, b, hci, hba⟩ := exists_isConstInterval_symmGap F₁
        have hab := hci.1
        have hbn := hci.2.1
        have hba1 : (b + 1) - (a + 1) = G₁ := by dsimp only [G₁]; omega
        rw [← hba1]
        refine sub_le_symmGap ⟨by omega, by omega, fun k hak hkb ↦ ?_⟩
        rw [symmEval_profileFn g (by omega), symmEval_profileFn g (by omega)]
        have hk1 : k - 1 ≤ b := by omega
        have hk0 : a ≤ k - 1 := by omega
        have h := hci.2.2 (k - 1) hk0 hk1
        rw [symmEval_profileFn g₁ (hk1.trans hbn),
          symmEval_profileFn g₁ (hab.trans hbn)] at h
        have hk_add : k - 1 + 1 = k := by omega
        simpa [g₁, hk_add] using h
      obtain ⟨aM, bM, hciM, hbaM⟩ := exists_isConstInterval_symmGap F
      have habM := hciM.1
      have hbMn := hciM.2.1
      have hG_le_max : G ≤ max G₀ G₁ := by
        by_cases hbM : bM ≤ n
        · refine (le_max_left G₀ G₁).trans' ?_
          dsimp only [G]
          rw [← hbaM]
          refine sub_le_symmGap ⟨habM, hbM, fun k hak hkb ↦ ?_⟩
          rw [symmEval_profileFn g₀ (hkb.trans hbM), symmEval_profileFn g₀ (habM.trans hbM)]
          have h := hciM.2.2 k hak hkb
          rwa [symmEval_profileFn g (by omega), symmEval_profileFn g (by omega)] at h
        · have hbM_eq : bM = n + 1 := by omega
          have haM_pos : 1 ≤ aM := by dsimp only [G] at hG; omega
          refine (le_max_right G₀ G₁).trans' ?_
          have hsub : n - (aM - 1) = G := by dsimp only [G]; omega
          rw [← hsub]
          refine sub_le_symmGap ⟨by omega, le_rfl, fun k hak hkb ↦ ?_⟩
          rw [symmEval_profileFn g₁ hkb, symmEval_profileFn g₁ (by omega)]
          have h := hciM.2.2 (k + 1) (by omega) (by omega)
          rw [symmEval_profileFn g (by omega), symmEval_profileFn g (by omega)] at h
          have haM_add : aM - 1 + 1 = aM := by omega
          simpa [g₁, haM_add] using h
      have hG_le_G₀_succ : G ≤ G₀ + 1 := by
        by_cases haM : aM ≤ n
        · have hci₀ : IsConstInterval F₀ aM (min bM n) := by
            refine ⟨le_min habM haM, min_le_right bM n, fun k hak hkb ↦ ?_⟩
            rw [symmEval_profileFn g₀ (hkb.trans (min_le_right _ _)), symmEval_profileFn g₀ haM]
            have h := hciM.2.2 k hak (hkb.trans (min_le_left _ _))
            rwa [symmEval_profileFn g (by omega), symmEval_profileFn g (by omega)] at h
          have hle := sub_le_symmGap hci₀
          dsimp only [G, G₀]
          omega
        · dsimp only [G]
          omega
      have hG_le_G₁_succ : G ≤ G₁ + 1 := by
        by_cases hbM : 1 ≤ bM
        · have hci₁ : IsConstInterval F₁ (max aM 1 - 1) (bM - 1) := by
            have hb1 : bM - 1 ≤ n := by omega
            have hab1 : max aM 1 - 1 ≤ bM - 1 := by omega
            refine ⟨hab1, hb1, fun k hak hkb ↦ ?_⟩
            rw [symmEval_profileFn g₁ (hkb.trans hb1), symmEval_profileFn g₁ (hab1.trans hb1)]
            have hk_hi : k + 1 ≤ bM := by omega
            have hk_lo : aM ≤ k + 1 := by omega
            have hmax_lo : aM ≤ max aM 1 := le_max_left _ _
            have hmax_hi : max aM 1 ≤ bM := max_le habM hbM
            have h1 := hciM.2.2 (k + 1) hk_lo hk_hi
            have h2 := hciM.2.2 (max aM 1) hmax_lo hmax_hi
            rw [symmEval_profileFn g (by omega), symmEval_profileFn g (by omega)] at h1
            rw [symmEval_profileFn g (by omega), symmEval_profileFn g (by omega)] at h2
            have hmax_add : max aM 1 - 1 + 1 = max aM 1 := by omega
            simpa [g₁, hmax_add] using h1.trans h2.symm
          have hle := sub_le_symmGap hci₁
          dsimp only [G, G₁]
          omega
        · dsimp only [G]
          omega
      have ih₀ : PaperLib.DecisionTree.rankComplexity F₀ = n - G₀ := ih g₀
      have ih₁ : PaperLib.DecisionTree.rankComplexity F₁ = n - G₁ := ih g₁
      dsimp only [dtRank]
      refine le_antisymm ?_ ?_
      · obtain ⟨t₀, _, hc₀, hr₀⟩ :=
          PaperLib.DecisionTree.exists_isReduced_computes_rankComplexity F₀
        obtain ⟨t₁, _, hc₁, hr₁⟩ :=
          PaperLib.DecisionTree.exists_isReduced_computes_rankComplexity F₁
        let T : Cslib.DecisionTree (Fin (n + 1)) Bool :=
          .node 0 (t₀.mapQueries Fin.succ) (t₁.mapQueries Fin.succ)
        have hT : T.Computes F := fun z ↦ by
          have hw := weight_cons_succ z
          dsimp [T, F, profileFn]
          cases hz0 : z 0
          · simp only [hz0, Bool.cond_false, Cslib.DecisionTree.eval_mapQueries,
              hc₀ (z ∘ Fin.succ), F₀, g₀, profileFn, hw, Bool.toNat_false, Nat.zero_add]
            rfl
          · simp only [hz0, Bool.cond_true, Cslib.DecisionTree.eval_mapQueries,
              hc₁ (z ∘ Fin.succ), F₁, g₁, profileFn, hw, Bool.toNat_true]
            exact congrArg g (Nat.add_comm _ 1)
        refine (PaperLib.DecisionTree.rankComplexity_le_rank hT).trans ?_
        dsimp [T]
        rw [Cslib.DecisionTree.rank_node, Cslib.DecisionTree.rank_mapQueries,
          Cslib.DecisionTree.rank_mapQueries, hr₀, hr₁, ih₀, ih₁]
        split_ifs <;> omega
      · obtain ⟨t, _, hc, hr⟩ := PaperLib.DecisionTree.exists_isReduced_computes_rankComplexity F
        rw [← hr]
        cases t with
        | leaf c =>
          exfalso
          have hci_all : IsConstInterval F 0 (n + 1) := by
            refine ⟨Nat.zero_le _, le_rfl, fun k _ hk ↦ ?_⟩
            dsimp [symmEval]
            rw [← hc (canonicalInput (n + 1) k), ← hc (canonicalInput (n + 1) 0)]
            rfl
          have hle := sub_le_symmGap hci_all
          omega
        | node i l r =>
          have hl_comp : (restrictTreeFin i false l).Computes F₀ := fun y ↦ by
            rw [eval_restrictTreeFin]
            have h := hc (insertBitAt i false y)
            have hi : insertBitAt i false y i = false := by simp [insertBitAt]
            rw [Cslib.DecisionTree.eval_node, hi, Bool.cond_false] at h
            rw [h]
            simp [F, F₀, profileFn, g₀, weight_insertBitAt]
          have hr_comp : (restrictTreeFin i true r).Computes F₁ := fun y ↦ by
            rw [eval_restrictTreeFin]
            have h := hc (insertBitAt i true y)
            have hi : insertBitAt i true y i = true := by simp [insertBitAt]
            rw [Cslib.DecisionTree.eval_node, hi, Bool.cond_true] at h
            rw [h]
            simp [F, F₁, profileFn, g₁, weight_insertBitAt, Nat.add_comm]
          have hl_rk : n - G₀ ≤ l.rank :=
            ih₀ ▸ (PaperLib.DecisionTree.rankComplexity_le_rank hl_comp).trans
              (rank_restrictTreeFin_le i false l)
          have hr_rk : n - G₁ ≤ r.rank :=
            ih₁ ▸ (PaperLib.DecisionTree.rankComplexity_le_rank hr_comp).trans
              (rank_restrictTreeFin_le i true r)
          rw [Cslib.DecisionTree.rank_node]
          split_ifs <;> omega

/-- **Proposition 2.8** (, Ambainis et al. Lemma C.6):
For every symmetric Boolean function `f : BooleanFunction n`, `Rank(f) = n - Gap(f)`. -/
theorem lem_ABDORU {n : ℕ} {f : BooleanFunction n} (hf : IsSymmetric f) :
    dtRank f = n - symmGap f := by
  have hfeq : f = profileFn n (symmEval f) := funext fun x ↦ (symmEval_weight hf x).symm
  have hgap : symmGap (profileFn n (symmEval f)) = symmGap f := by
    rw [← hfeq]
  rw [hfeq, dtRank_profileFn, hgap]

/-! ## Section 2, Section 4, & Section 6: Composed and Iterated Composed Functions -/

/-- General disjoint-block composition `f ∘ (g_i)_{i ∈ ι}` over `(Σ i, κ i) → Bool`. -/
@[expose] def blockComp {ι : Type*} {κ : ι → Type*} (f : (ι → Bool) → Bool)
    (g : (i : ι) → (κ i → Bool) → Bool) (x : (Σ i, κ i) → Bool) : Bool :=
  f fun i ↦ g i fun j ↦ x ⟨i, j⟩

/-- Evaluation equation for `blockComp f g x`. -/
theorem blockComp_eq {ι : Type*} {κ : ι → Type*} (f : (ι → Bool) → Bool)
    (g : (i : ι) → (κ i → Bool) → Bool) (x : (Σ i, κ i) → Bool) :
    blockComp f g x = f (fun i ↦ g i fun j ↦ x ⟨i, j⟩) := by rfl

/-- `blockComp (andFn n) g x = true` iff every block `i` evaluates `g i` to `true`. -/
theorem blockComp_andFn_eq_true_iff {n : ℕ} {κ : Fin n → Type*}
    {g : (i : Fin n) → (κ i → Bool) → Bool} {x : (Σ i, κ i) → Bool} :
    blockComp (andFn n) g x = true ↔ ∀ i : Fin n, g i (fun j ↦ x ⟨i, j⟩) = true :=
  andFn_eq_true_iff

/-- Canonical row-major equivalence `(Σ i : Fin n, Fin (m i)) ≃ Fin (∑ i : Fin n, m i)`. -/
def sigmaFinEquiv : {n : ℕ} → (m : Fin n → ℕ) → (Σ i : Fin n, Fin (m i)) ≃ Fin (∑ i : Fin n, m i)
  | 0, m =>
    { toFun := fun p ↦ p.1.elim0
      invFun := fun k ↦ (Fin.elim0 (finCongr (Fin.sum_univ_zero m) k))
      left_inv := fun p ↦ p.1.elim0
      right_inv := fun k ↦ (Fin.elim0 (finCongr (Fin.sum_univ_zero m) k)) }
  | n + 1, m =>
    let splitSigma : (Σ i : Fin (n + 1), Fin (m i)) ≃
        Fin (m 0) ⊕ (Σ i : Fin n, Fin (m i.succ)) :=
      { toFun := fun ⟨i, j⟩ ↦
          Fin.cases (motive := fun k ↦ Fin (m k) → Fin (m 0) ⊕ (Σ l : Fin n, Fin (m l.succ)))
            Sum.inl (fun l jl ↦ Sum.inr ⟨l, jl⟩) i j
        invFun := fun
          | Sum.inl j0 => ⟨0, j0⟩
          | Sum.inr ⟨l, jl⟩ => ⟨l.succ, jl⟩
        left_inv := fun ⟨i, j⟩ ↦ by cases i using Fin.cases <;> rfl
        right_inv := fun s ↦ by rcases s with j0 | ⟨l, jl⟩ <;> simp }
    splitSigma.trans
      ((Equiv.sumCongr (Equiv.refl (Fin (m 0))) (sigmaFinEquiv (fun l ↦ m l.succ))).trans
        (finSumFinEquiv.trans (finCongr (Fin.sum_univ_succ m).symm)))

/-- Heterogeneous Boolean function composition `f ∘ (g_1, …, g_n) : BooleanFunction (∑ i, m i)`. -/
@[expose] def hcomp {n : ℕ} {m : Fin n → ℕ} (f : BooleanFunction n)
    (g : (i : Fin n) → BooleanFunction (m i)) : BooleanFunction (∑ i : Fin n, m i) :=
  fun x ↦ blockComp f g (x ∘ sigmaFinEquiv m)

/-- Homogeneous Boolean function composition `f ∘ g : BooleanFunction (n * m)`. -/
@[expose] def comp {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m) :
    BooleanFunction (n * m) :=
  fun x ↦ f fun i ↦ g fun j ↦ x (finProdFinEquiv (i, j))

/-- `comp (andFn n) g x = true` iff `g` evaluates to `true` on every row `i : Fin n`. -/
theorem comp_andFn_eq_true_iff {n m : ℕ} {g : BooleanFunction m} {x : BitString (n * m)} :
    comp (andFn n) g x = true ↔ ∀ i : Fin n, g (fun j ↦ x (finProdFinEquiv (i, j))) = true :=
  andFn_eq_true_iff

/-- `comp (andFn n) g x = false` iff `g` evaluates to `false` on some row `i : Fin n`. -/
theorem comp_andFn_eq_false_iff {n m : ℕ} {g : BooleanFunction m} {x : BitString (n * m)} :
    comp (andFn n) g x = false ↔ ∃ i : Fin n, g (fun j ↦ x (finProdFinEquiv (i, j))) = false :=
  andFn_eq_false_iff

/-- `Tribes_{n, m} = OR_n ∘ AND_m : BooleanFunction (n * m)`, reusing `Cslib.BitString.tribes`. -/
abbrev tribes (n m : ℕ) : BooleanFunction (n * m) :=
  Cslib.BitString.tribes m n

/-- `tribes n m x = true` iff some row `i : Fin n` has all `m` coordinates `true`. -/
theorem tribes_eq_true_iff' {n m : ℕ} {x : BitString (n * m)} :
    tribes n m x = true ↔ ∃ i : Fin n, ∀ j : Fin m, x (finProdFinEquiv (i, j)) = true :=
  Cslib.BitString.tribes_eq_true_iff

/-- `tribes n m x = false` iff every row `i : Fin n` has some coordinate `false`. -/
theorem tribes_eq_false_iff' {n m : ℕ} {x : BitString (n * m)} :
    tribes n m x = false ↔ ∀ i : Fin n, ∃ j : Fin m, x (finProdFinEquiv (i, j)) = false := by
  rw [← Bool.not_eq_true, tribes_eq_true_iff', not_exists]
  exact forall_congr' fun _ ↦ by
    rw [not_forall]
    exact exists_congr fun _ ↦ Bool.eq_false_iff.symm

/-- Square `Tribes_n = Tribes_{n, n} : BooleanFunction (n * n)`. -/
abbrev tribesSq (n : ℕ) : BooleanFunction (n * n) :=
  tribes n n

/-- Dual Tribes `Tribes^d_{n, m} = AND_n ∘ OR_m : BooleanFunction (n * m)`. -/
@[expose] def dualTribes (n m : ℕ) : BooleanFunction (n * m) :=
  comp (andFn n) (orFn m)

/-- `dualTribes n m` equals `comp (andFn n) (orFn m)`. -/
theorem dualTribes_eq_comp (n m : ℕ) : dualTribes n m = comp (andFn n) (orFn m) := by rfl

/-- Square dual Tribes `Tribes^d_n = Tribes^d_{n, n} : BooleanFunction (n * n)`. -/
abbrev dualTribesSq (n : ℕ) : BooleanFunction (n * n) :=
  dualTribes n n

/-- Base function `AND_2 ∘ OR_2 : BooleanFunction 4` for iterated composition. -/
abbrev andOrTwo : BooleanFunction 4 :=
  dualTribes 2 2

/-- Iterated composed function `f^{⊗ k} : BooleanFunction (n ^ k)` (`f^{⊗ 1} = f`,
`f^{⊗ (k+1)} = f ∘ f^{⊗ k}`). -/
def iterComp {n : ℕ} (f : BooleanFunction n) : (k : ℕ) → BooleanFunction (n ^ k)
  | 0 => fun x ↦ x ⟨0, Nat.zero_lt_one⟩
  | k + 1 => fun x ↦ comp f (iterComp f k) (x ∘ (finCongr (pow_succ' n k)).symm)

/-- Successor recursion equation for `iterComp f (k + 1)`. -/
theorem iterComp_succ {n : ℕ} (f : BooleanFunction n) (k : ℕ) :
    iterComp f (k + 1) =
      fun x ↦ comp f (iterComp f k) (x ∘ (finCongr (pow_succ' n k)).symm) := by rfl

/-- At `k = 1`, `iterComp f 1` agrees with `f` up to `finCongr (pow_one n)`. -/
theorem iterComp_one_eq {n : ℕ} (f : BooleanFunction n) :
    iterComp f 1 = fun x ↦ f (x ∘ (finCongr (pow_one n)).symm) := by
  ext x; dsimp [iterComp, comp]
  congr 1; ext i; congr 1; ext
  simp [finProdFinEquiv]; rfl

/-- `Rank(hcomp f g) = Rank(blockComp f g)`. -/
theorem dtRank_hcomp_eq_blockComp {n : ℕ} {m : Fin n → ℕ} (f : BooleanFunction n)
    (g : (i : Fin n) → BooleanFunction (m i)) :
    dtRank (hcomp f g) = dtRank (blockComp f g) :=
  PaperLib.DecisionTree.rankComplexity_comp_equiv (sigmaFinEquiv m) (blockComp f g)

/-- `Depth(hcomp f g) = Depth(blockComp f g)`. -/
theorem dtDepth_hcomp_eq_blockComp {n : ℕ} {m : Fin n → ℕ} (f : BooleanFunction n)
    (g : (i : Fin n) → BooleanFunction (m i)) :
    dtDepth (hcomp f g) = dtDepth (blockComp f g) :=
  PaperLib.DecisionTree.complexity_comp_equiv (sigmaFinEquiv m) (blockComp f g)

/-- `Rank(comp f g) = Rank(blockComp f (fun _ ↦ g))`. -/
theorem dtRank_comp_eq_blockComp {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m) :
    dtRank (comp f g) = dtRank (blockComp f (fun _ : Fin n ↦ g)) :=
  PaperLib.DecisionTree.rankComplexity_comp_equiv
    ((Equiv.sigmaEquivProd (Fin n) (Fin m)).trans finProdFinEquiv)
    (blockComp f (fun _ : Fin n ↦ g))

/-- `Depth(comp f g) = Depth(blockComp f (fun _ ↦ g))`. -/
theorem dtDepth_comp_eq_blockComp {n m : ℕ} (f : BooleanFunction n) (g : BooleanFunction m) :
    dtDepth (comp f g) = dtDepth (blockComp f (fun _ : Fin n ↦ g)) :=
  PaperLib.DecisionTree.complexity_comp_equiv
    ((Equiv.sigmaEquivProd (Fin n) (Fin m)).trans finProdFinEquiv)
    (blockComp f (fun _ : Fin n ↦ g))

/-- `Rank(iterComp f 1) = Rank(f)`. -/
@[simp] theorem dtRank_iterComp_one {n : ℕ} (f : BooleanFunction n) :
    dtRank (iterComp f 1) = dtRank f := by
  rw [iterComp_one_eq]
  exact PaperLib.DecisionTree.rankComplexity_comp_equiv (finCongr (pow_one n)).symm f

/-- `Depth(iterComp f 1) = Depth(f)`. -/
@[simp] theorem dtDepth_iterComp_one {n : ℕ} (f : BooleanFunction n) :
    dtDepth (iterComp f 1) = dtDepth f := by
  rw [iterComp_one_eq]
  exact PaperLib.DecisionTree.complexity_comp_equiv (finCongr (pow_one n)).symm f

/-- `Rank(iterComp f (k + 1)) = Rank(comp f (iterComp f k))`. -/
theorem dtRank_iterComp_succ {n : ℕ} (f : BooleanFunction n) (k : ℕ) :
    dtRank (iterComp f (k + 1)) = dtRank (comp f (iterComp f k)) :=
  PaperLib.DecisionTree.rankComplexity_comp_equiv (finCongr (pow_succ' n k)).symm
    (comp f (iterComp f k))

/-- `Depth(iterComp f (k + 1)) = Depth(comp f (iterComp f k))`. -/
theorem dtDepth_iterComp_succ {n : ℕ} (f : BooleanFunction n) (k : ℕ) :
    dtDepth (iterComp f (k + 1)) = dtDepth (comp f (iterComp f k)) :=
  PaperLib.DecisionTree.complexity_comp_equiv (finCongr (pow_succ' n k)).symm
    (comp f (iterComp f k))

/-- `tribes n m` coincides with `comp (orFn n) (andFn m)`. -/
theorem tribes_eq_comp (n m : ℕ) : tribes n m = comp (orFn n) (andFn m) := by
  ext x
  dsimp [tribes, Cslib.BitString.tribes, comp, orFn, andFn]
  rw [threshold_one_right]
  simp only [threshold_self, decide_eq_true_eq]

/-- Explicit characterization of `dualTribes n m x = true`. -/
theorem dualTribes_eq_true_iff {n m : ℕ} {x : BitString (n * m)} :
    dualTribes n m x = true ↔
      ∀ i : Fin n, ∃ j : Fin m, x (finProdFinEquiv (i, j)) = true := by
  dsimp [dualTribes, comp, andFn, orFn]
  rw [threshold_self, decide_eq_true_iff]
  refine forall_congr' fun _ ↦ ?_
  rw [threshold_one_right, decide_eq_true_iff]

/-- `dualTribes n m` is the Boolean dual of `tribes n m`. -/
theorem dualTribes_eq_dualFn_tribes {n m : ℕ} :
    dualTribes n m = dualFn (tribes n m) := by
  ext x
  rw [Bool.eq_iff_iff, dualTribes_eq_true_iff]
  dsimp [dualFn, tribes, Cslib.BitString.tribes]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_forall,
    Bool.not_eq_false]

/-- `Rank(tribes n m) = Rank(dualTribes n m)`. -/
theorem dtRank_tribes_eq_dualTribes {n m : ℕ} :
    dtRank (tribes n m) = dtRank (dualTribes n m) := by
  rw [dualTribes_eq_dualFn_tribes,
    (rem_measures_neg_dual (tribes n m) (fun _ ↦ 1)).2.2.2.2.2.2.2]

/-- `DTSize(tribes n m) = DTSize(dualTribes n m)`. -/
theorem dtSize_tribes_eq_dualTribes {n m : ℕ} :
    dtSize (tribes n m) = dtSize (dualTribes n m) := by
  rw [dualTribes_eq_dualFn_tribes, (rem_measures_neg_dual (tribes n m) (fun _ ↦ 1)).2.1]

/-- Universal affine-subfunction tree pullback: given `plan : α → Bool ⊕ γ`, answers fixed `.inl b`
queries immediately and relabels `.inr c` queries to `γ`, without increasing rank, depth, or leaf
count. -/
def pullbackTree {α γ β : Type*} (plan : α → Bool ⊕ γ) :
    Cslib.DecisionTree α β → Cslib.DecisionTree γ β
  | .leaf b => .leaf b
  | .node a left right =>
    match plan a with
    | .inl false => pullbackTree plan left
    | .inl true => pullbackTree plan right
    | .inr c => .node c (pullbackTree plan left) (pullbackTree plan right)

/-- Evaluation law for `pullbackTree`. -/
theorem eval_pullbackTree {α γ β : Type*} (plan : α → Bool ⊕ γ) (t : Cslib.DecisionTree α β)
    (z : γ → Bool) :
    (pullbackTree plan t).eval z =
      t.eval (fun a ↦ match plan a with | .inl b => b | .inr c => z c) := by
  induction t with
  | leaf _ => rfl
  | node a l r ihl ihr =>
    dsimp [pullbackTree]
    cases plan a with
    | inl b =>
      cases b <;> simp [ihl, ihr]
    | inr c =>
      simp only [Cslib.DecisionTree.eval_node]
      cases z c <;> simp [ihl, ihr]

/-- `pullbackTree` does not increase Strahler rank. -/
theorem rank_pullbackTree_le {α γ β : Type*} (plan : α → Bool ⊕ γ) (t : Cslib.DecisionTree α β) :
    (pullbackTree plan t).rank ≤ t.rank := by
  induction t with
  | leaf _ => simp [pullbackTree]
  | node a l r ihl ihr =>
    dsimp [pullbackTree]
    cases plan a with
    | inl b =>
      cases b
      · exact ihl.trans (Cslib.DecisionTree.rank_left_le_rank_node a l r)
      · exact ihr.trans (Cslib.DecisionTree.rank_right_le_rank_node a l r)
    | inr _ =>
      rw [Cslib.DecisionTree.rank_node, Cslib.DecisionTree.rank_node]
      split_ifs <;> omega

/-- `pullbackTree` does not increase depth. -/
theorem depth_pullbackTree_le {α γ β : Type*} (plan : α → Bool ⊕ γ) (t : Cslib.DecisionTree α β) :
    (pullbackTree plan t).depth ≤ t.depth := by
  induction t with
  | leaf _ => simp [pullbackTree]
  | node a l r ihl ihr =>
    dsimp [pullbackTree]
    cases plan a with
    | inl b => cases b <;> (dsimp only; omega)
    | inr _ => simp only [Cslib.DecisionTree.depth_node]; omega

/-- `pullbackTree` does not increase internal node count. -/
theorem nodeCount_pullbackTree_le {α γ β : Type*} (plan : α → Bool ⊕ γ)
    (t : Cslib.DecisionTree α β) : (pullbackTree plan t).nodeCount ≤ t.nodeCount := by
  induction t with
  | leaf _ => simp [pullbackTree]
  | node a l r ihl ihr =>
    dsimp [pullbackTree]
    cases plan a with
    | inl b => cases b <;> (dsimp only; omega)
    | inr _ => simp only [Cslib.DecisionTree.nodeCount_node]; omega

end Papers.arxiv_2209_12877
