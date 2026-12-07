module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. L. J. Fuentes-Maguiña and A. H. Tomita, "Comfort's question on powers in Q^(2^c) and a Wallace
semigroup whose cube is countably compact", arXiv:2210.08688 (v2),
https://arxiv.org/abs/2210.08688. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.Filter.SelectiveFamily
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Papers.arxiv_2210_08688.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Pivot Flag Elimination for Rational Stacks from Selective Ultrafilters

This module develops selective ultrafilter monotone-limit extraction together with constant-pivot
and moving-pivot flag elimination in $\mathrm{Ult}_p(\mathbb{Q}^{(\kappa)})$, providing the first
half of the rational stack existence construction.

## Main declarations

- `Papers.arxiv_2210_08688.RationalStack.allB`: the combined finite family
  $\bigcup_{i < k_1, j < l_i} \mathcal{B}_{i, j}$ of integer-valued coordinate sequences of a
  rational stack.
- `Papers.arxiv_2210_08688.ultrafilter_tendsto_real_trichotomy`,
  `Papers.arxiv_2210_08688.exists_mem_ordered_pairs_of_isSelective`,
  `Papers.arxiv_2210_08688.exists_mem_monotone_or_antitone_tendsto`: selective ultrafilter
  monotone/antitone convergence refinement for real sequences.
- `Papers.arxiv_2210_08688.germ_injOn_span_of_linearIndependent`,
  `Papers.arxiv_2210_08688.evalCoordUltrapowerLM`,
  `Papers.arxiv_2210_08688.exists_constPivot_reduction`,
  `Papers.arxiv_2210_08688.exists_movingPivots`: constant-pivot and moving-pivot elimination in
  `Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)`.

## Source correspondence

- `main.tex` (`arXiv:2210.08688v2`), Section 3:
  - Proposition 3.5, pivot-elimination infrastructure ->
    `Papers.arxiv_2210_08688.RationalStack.allB`,
    `Papers.arxiv_2210_08688.exists_constPivot_reduction`,
    `Papers.arxiv_2210_08688.exists_movingPivots`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_08688

section RationalStackBuild

variable {κ : Type*}

/-- The combined finite set $\bigcup_{i < k_1, j < l_i} \mathcal{B}_{i, j}$ of integer-valued
sequences associated with a rational stack `S`. -/
noncomputable def RationalStack.allB (S : RationalStack κ) : Finset (ℕ → (κ →₀ ℤ)) := by
  classical
  exact Finset.univ.biUnion fun i : Fin S.k1 ↦ Finset.univ.biUnion fun j : Fin (S.l i) ↦ S.B i j

@[simp]
lemma RationalStack.mem_allB_iff (S : RationalStack κ) (g : ℕ → (κ →₀ ℤ)) :
    g ∈ S.allB ↔ ∃ (i : Fin S.k1) (j : Fin (S.l i)), g ∈ S.B i j := by
  classical
  simp [RationalStack.allB]

/-! ### Selective Ultrafilter Combinatorics and Real Ultralimits -/

/-- Every real sequence either diverges along an ultrafilter `p` to `+∞` or `-∞`, or converges
along `p` to a real limit. -/
theorem ultrafilter_tendsto_real_trichotomy (p : Ultrafilter ℕ) (x : ℕ → ℝ) :
    Filter.Tendsto x (p : Filter ℕ) Filter.atTop ∨
      Filter.Tendsto x (p : Filter ℕ) Filter.atBot ∨
      ∃ L : ℝ, Filter.Tendsto x (p : Filter ℕ) (nhds L) := by
  by_cases htop : ∀ R : ℝ, {n : ℕ | R ≤ x n} ∈ p
  · exact Or.inl (Filter.tendsto_atTop.mpr htop)
  · push Not at htop
    rcases htop with ⟨B, hB⟩
    have hB_lt : {n : ℕ | x n < B} ∈ p := by
      have hcompl : {n : ℕ | B ≤ x n}ᶜ ∈ p := Ultrafilter.compl_mem_iff_notMem.mpr hB
      exact Filter.mem_of_superset hcompl fun n hn ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hn ⊢; linarith
    by_cases hbot : ∀ R : ℝ, {n : ℕ | x n ≤ R} ∈ p
    · exact Or.inr (Or.inl (Filter.tendsto_atBot.mpr hbot))
    · push Not at hbot
      rcases hbot with ⟨A, hA⟩
      have hA_gt : {n : ℕ | A < x n} ∈ p := by
        have hcompl : {n : ℕ | x n ≤ A}ᶜ ∈ p := Ultrafilter.compl_mem_iff_notMem.mpr hA
        exact Filter.mem_of_superset hcompl fun n hn ↦ by
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hn ⊢; linarith
      have hIcc : x ⁻¹' Set.Icc A B ∈ p :=
        Filter.mem_of_superset (Filter.inter_mem hA_gt hB_lt) fun n ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩
      have hmap : Set.Icc A B ∈ p.map x := Ultrafilter.mem_map.mpr hIcc
      obtain ⟨L, _, hL⟩ := isCompact_Icc.ultrafilter_le_nhds' (p.map x) hmap
      exact Or.inr (Or.inr ⟨L, hL⟩)

/-- Given a selective ultrafilter `p`, a base set `X ∈ p`, and a family of sets `U m ∈ p` indexed
by `m ∈ X`, there exists `Y ⊆ X` with `Y ∈ p` such that `n ∈ U m` for all `m, n ∈ Y` with `m < n`.
-/
theorem exists_mem_ordered_pairs_of_isSelective {p : Ultrafilter ℕ} (hp : p.IsSelective)
    {X : Set ℕ} (hX : X ∈ p) {U : ℕ → Set ℕ} (hU : ∀ m ∈ X, U m ∈ p) :
    ∃ Y ∈ p, Y ⊆ X ∧ ∀ ⦃m n : ℕ⦄, m ∈ Y → n ∈ Y → m < n → n ∈ U m := by
  classical
  let V : ℕ → Set ℕ := fun m ↦ if hm : m ∈ X then U m else Set.univ
  have hV : ∀ m : ℕ, V m ∈ p := fun m ↦ by
    by_cases hm : m ∈ X
    · simp [V, hm, hU m hm]
    · simp only [V, dite_eq_right hm]; exact Filter.univ_mem
  obtain ⟨W, hWp, hWfin⟩ :=
    (Ultrafilter.isPPoint_iff_pseudointersection.mp hp.isPPoint).2 V hV
  let W' : Set ℕ := W ∩ X
  have hW'p : W' ∈ p := Filter.inter_mem hWp hX
  have hW'fin : ∀ m : ℕ, (W' \ V m).Finite :=
    fun m ↦ (hWfin m).subset (Set.sdiff_subset_sdiff_left Set.inter_subset_left)
  let c : ℕ → ℕ := fun k ↦
    Nat.rec 0 (fun _ acc ↦
      max (acc + 1) (((Finset.range acc).sup fun m ↦ (hW'fin m).toFinset.sup id) + 1)) k
  have hc_strict : StrictMono c := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self (c k)) (le_max_left _ _)
  have hc_bound : ∀ {k m n : ℕ}, m < c k → n ∈ W' → c (k + 1) ≤ n → n ∈ V m :=
    fun {k m n} hmc hnW' hcn ↦ by
      by_contra hnotV
      have hn_le : n ≤ (hW'fin m).toFinset.sup id :=
        Finset.le_sup (f := id) ((Set.Finite.mem_toFinset (hW'fin m)).mpr ⟨hnW', hnotV⟩)
      have hm_le : (hW'fin m).toFinset.sup id ≤
          (Finset.range (c k)).sup fun j ↦ (hW'fin j).toFinset.sup id :=
        Finset.le_sup (f := fun j ↦ (hW'fin j).toFinset.sup id) (Finset.mem_range.mpr hmc)
      have hc_succ : ((Finset.range (c k)).sup fun j ↦ (hW'fin j).toFinset.sup id) + 1 ≤
          c (k + 1) := le_max_right _ _
      omega
  let I : ℕ → Set ℕ := fun k ↦ Set.Ico (c k) (c (k + 1))
  have hIdisj : Pairwise (fun k₁ k₂ : ℕ ↦ Disjoint (I k₁) (I k₂)) := fun k₁ k₂ hne ↦ by
    have hlt : ∀ {a b : ℕ}, a < b → Disjoint (I a) (I b) := fun {a b} hab ↦
      Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        have hle : c (a + 1) ≤ c b := hc_strict.monotone (Nat.succ_le_of_lt hab)
        have h1 : x < c (a + 1) := hx₁.2
        have h2 : c b ≤ x := hx₂.1
        omega
    exact (lt_or_gt_of_ne hne).elim hlt fun h ↦ (hlt h).symm
  have hIcov : (⋃ k : ℕ, I k) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    have hex : ∃ k : ℕ, x < c (k + 1) :=
      ⟨x, lt_of_lt_of_le (Nat.lt_succ_self x) (hc_strict.id_le (x + 1))⟩
    refine Set.mem_iUnion.mpr ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    cases hm : Nat.find hex with
    | zero => exact Nat.zero_le x
    | succ d =>
      have hnot : ¬ x < c (d + 1) := Nat.find_min hex (hm.symm ▸ Nat.lt_succ_self d)
      omega
  have hIpart : Filter.IsFiniteNatPartition I :=
    Filter.isFiniteNatPartition_iff.mpr ⟨fun k ↦ Set.finite_Ico _ _, hIdisj, hIcov⟩
  obtain ⟨S, hSp, hScard⟩ :=
    (Ultrafilter.isQPoint_iff_forall_finite_partition_selector.mp hp.isQPoint).2 I hIpart
  have hex_idx : ∀ x : ℕ, ∃ k : ℕ, x ∈ I k :=
    fun x ↦ Set.mem_iUnion.mp (hIcov ▸ Set.mem_univ x)
  let idx : ℕ → ℕ := fun x ↦ @Nat.find (fun k ↦ x ∈ I k) (Classical.decPred _) (hex_idx x)
  have hidx_mem : ∀ x : ℕ, x ∈ I (idx x) :=
    fun x ↦ @Nat.find_spec (fun k ↦ x ∈ I k) (Classical.decPred _) (hex_idx x)
  have hpar_cov : {x : ℕ | idx x % 2 = 0} ∪ {x : ℕ | idx x % 2 = 1} = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
  obtain ⟨t, htp⟩ : ∃ t : ℕ, {x : ℕ | idx x % 2 = t} ∈ p := by
    rcases Ultrafilter.union_mem_iff.mp (hpar_cov.symm ▸ Filter.univ_mem : _ ∈ p) with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  let Y : Set ℕ := W' ∩ S ∩ {x : ℕ | idx x % 2 = t}
  have hYp : Y ∈ p := Filter.inter_mem (Filter.inter_mem hW'p hSp) htp
  refine ⟨Y, hYp, fun x hx ↦ hx.1.1.2, fun m n hm hn hmn ↦ ?_⟩
  have hmI := hidx_mem m
  have hnI := hidx_mem n
  have hidx_le : idx m ≤ idx n := by
    by_contra! hgt
    have hle : c (idx n + 1) ≤ c (idx m) := hc_strict.monotone (Nat.succ_le_of_lt hgt)
    have h1 : n < c (idx n + 1) := hnI.2
    have h2 : c (idx m) ≤ m := hmI.1
    omega
  have hidx_ne : idx m ≠ idx n := fun hEq ↦ by
    have hmn_eq : m = n :=
      (Set.ncard_le_one_iff ((Set.finite_Ico (c (idx m)) (c (idx m + 1))).subset
        Set.inter_subset_right)).mp (hScard (idx m)) ⟨hm.1.2, hmI⟩ ⟨hn.1.2, hEq ▸ hnI⟩
    omega
  have hpar_m : idx m % 2 = t := hm.2
  have hpar_n : idx n % 2 = t := hn.2
  have hidx_gap : idx m + 2 ≤ idx n := by omega
  have hmc : m < c (idx m + 1) := hmI.2
  have hcn : c ((idx m + 1) + 1) ≤ n :=
    le_trans (hc_strict.monotone hidx_gap) hnI.1
  have hnV : n ∈ V m := hc_bound (k := idx m + 1) hmc hn.1.1 hcn
  simpa [V, hm.1.1.2] using hnV

/-- For a $p$-point ultrafilter `p` on `ℕ`, convergence along `p` to a real limit `L` upgrades to
convergence along `Filter.atTop ⊓ Filter.principal X` on some `X ∈ p`. -/
private lemma exists_mem_tendsto_atTop_principal_nhds {p : Ultrafilter ℕ} (hp : p.IsPPoint)
    {x : ℕ → ℝ} {L : ℝ} (hL : Filter.Tendsto x (p : Filter ℕ) (nhds L)) :
    ∃ X ∈ p, Filter.Tendsto x (Filter.atTop ⊓ Filter.principal X) (nhds L) := by
  let B : ℕ → Set ℕ := fun k ↦ {n : ℕ | dist (x n) L < 1 / ((k : ℝ) + 1)}
  have hB : ∀ k : ℕ, B k ∈ p := fun k ↦
    hL (Metric.ball_mem_nhds L (by positivity))
  obtain ⟨X, hXp, hXfin⟩ :=
    (Ultrafilter.isPPoint_iff_pseudointersection.mp hp).2 B hB
  refine ⟨X, hXp, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk1 : 1 / ((k : ℝ) + 1) < ε := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hk_pos]
    have hmul : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
    linarith
  classical
  let N : ℕ := (hXfin k).toFinset.sup id + 1
  refine Filter.mem_inf_principal.mpr (Filter.eventually_atTop.mpr ⟨N, fun n hn hnX ↦ ?_⟩)
  have hnB : n ∈ B k := by
    by_contra hnotB
    have hle : n ≤ (hXfin k).toFinset.sup id :=
      Finset.le_sup (f := id) ((Set.Finite.mem_toFinset (hXfin k)).mpr ⟨hnX, hnotB⟩)
    omega
  exact lt_trans hnB hk1

/-- For a selective ultrafilter `p` on `ℕ` and any sequence `x : ℕ → ℝ`, there exists `Y ∈ p` on
which `x` is monotone or antitone and converges along `Filter.atTop ⊓ Filter.principal Y` to `+∞`,
`-∞`, or its real ultralimit along `p`. -/
theorem exists_mem_monotone_or_antitone_tendsto {p : Ultrafilter ℕ} (hp : p.IsSelective)
    (x : ℕ → ℝ) :
    ∃ Y ∈ p, (MonotoneOn x Y ∨ AntitoneOn x Y) ∧
      ((Filter.Tendsto x (p : Filter ℕ) Filter.atTop ∧
          Filter.Tendsto x (Filter.atTop ⊓ Filter.principal Y) Filter.atTop) ∨
        (Filter.Tendsto x (p : Filter ℕ) Filter.atBot ∧
          Filter.Tendsto x (Filter.atTop ⊓ Filter.principal Y) Filter.atBot) ∨
        ∃ L : ℝ, Filter.Tendsto x (p : Filter ℕ) (nhds L) ∧
          Filter.Tendsto x (Filter.atTop ⊓ Filter.principal Y) (nhds L)) := by
  rcases ultrafilter_tendsto_real_trichotomy p x with htop | hbot | ⟨L, hL⟩
  · have hU : ∀ m ∈ (Set.univ : Set ℕ), {n : ℕ | max (x m) (m : ℝ) ≤ x n} ∈ p :=
      fun m _ ↦ Filter.tendsto_atTop.mp htop (max (x m) (m : ℝ))
    obtain ⟨Y, hYp, -, hYord⟩ :=
      exists_mem_ordered_pairs_of_isSelective hp Filter.univ_mem hU
    have hmono : MonotoneOn x Y := fun m hm n hn hmn ↦ by
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · exact le_rfl
      · exact (le_max_left _ _).trans (hYord hm hn hlt)
    refine ⟨Y, hYp, Or.inl hmono, Or.inl ⟨htop, Filter.tendsto_atTop.mpr fun R ↦ ?_⟩⟩
    have hYinf : Y.Infinite :=
      fun hfin ↦ (Ultrafilter.isFree_iff_notMem_of_finite p).mp hp.isFree Y hfin hYp
    obtain ⟨k, hk⟩ := exists_nat_gt R
    obtain ⟨m, hmY, hkm⟩ := hYinf.exists_gt k
    refine Filter.mem_inf_principal.mpr (Filter.eventually_atTop.mpr ⟨m + 1, fun n hn hnY ↦ ?_⟩)
    change R ≤ x n
    have hlt : m < n := by omega
    have h1 : (m : ℝ) ≤ max (x m) (m : ℝ) := le_max_right _ _
    have h2 : max (x m) (m : ℝ) ≤ x n := hYord hmY hnY hlt
    have h3 : (k : ℝ) < (m : ℝ) := by exact_mod_cast hkm
    linarith
  · have hU : ∀ m ∈ (Set.univ : Set ℕ), {n : ℕ | x n ≤ min (x m) (-(m : ℝ))} ∈ p :=
      fun m _ ↦ Filter.tendsto_atBot.mp hbot (min (x m) (-(m : ℝ)))
    obtain ⟨Y, hYp, -, hYord⟩ :=
      exists_mem_ordered_pairs_of_isSelective hp Filter.univ_mem hU
    have hanti : AntitoneOn x Y := fun m hm n hn hmn ↦ by
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · exact le_rfl
      · exact (hYord hm hn hlt).trans (min_le_left _ _)
    refine ⟨Y, hYp, Or.inr hanti, Or.inr (Or.inl ⟨hbot, Filter.tendsto_atBot.mpr fun R ↦ ?_⟩)⟩
    have hYinf : Y.Infinite :=
      fun hfin ↦ (Ultrafilter.isFree_iff_notMem_of_finite p).mp hp.isFree Y hfin hYp
    obtain ⟨k, hk⟩ := exists_nat_gt (-R)
    obtain ⟨m, hmY, hkm⟩ := hYinf.exists_gt k
    refine Filter.mem_inf_principal.mpr (Filter.eventually_atTop.mpr ⟨m + 1, fun n hn hnY ↦ ?_⟩)
    change x n ≤ R
    have hlt : m < n := by omega
    have h1 : x n ≤ min (x m) (-(m : ℝ)) := hYord hmY hnY hlt
    have h2 : min (x m) (-(m : ℝ)) ≤ -(m : ℝ) := min_le_right _ _
    have h3 : (k : ℝ) < (m : ℝ) := by exact_mod_cast hkm
    linarith
  · obtain ⟨X₀, hX₀p, hX₀lim⟩ := exists_mem_tendsto_atTop_principal_nhds hp.isPPoint hL
    have hcov : ({n : ℕ | x n = L} ∪ ({n : ℕ | L < x n} ∪ {n : ℕ | x n < L})) = Set.univ := by
      ext n
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rcases lt_trichotomy (x n) L with h1 | h2 | h3
      · exact Or.inr (Or.inr h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inl h3)
    rcases Ultrafilter.union_mem_iff.mp (hcov.symm ▸ Filter.univ_mem : _ ∈ p) with hEq | hStrict
    · let Y : Set ℕ := X₀ ∩ {n : ℕ | x n = L}
      have hYp : Y ∈ p := Filter.inter_mem hX₀p hEq
      have hmono : MonotoneOn x Y := fun m hm n hn _ ↦ by
        have hmL : x m = L := hm.2
        have hnL : x n = L := hn.2
        linarith
      have hlimY : Filter.Tendsto x (Filter.atTop ⊓ Filter.principal Y) (nhds L) :=
        hX₀lim.mono_left (inf_le_inf_left _ (Filter.principal_mono.mpr Set.inter_subset_left))
      exact ⟨Y, hYp, Or.inl hmono, Or.inr (Or.inr ⟨L, hL, hlimY⟩)⟩
    · rcases Ultrafilter.union_mem_iff.mp hStrict with hGt | hLt
      · let X₁ : Set ℕ := X₀ ∩ {n : ℕ | L < x n}
        have hX₁p : X₁ ∈ p := Filter.inter_mem hX₀p hGt
        have hU : ∀ m ∈ X₁, {n : ℕ | x n ≤ x m} ∈ p := fun m hm ↦
          hL (Iic_mem_nhds hm.2)
        obtain ⟨Y, hYp, hYX₁, hYord⟩ := exists_mem_ordered_pairs_of_isSelective hp hX₁p hU
        have hanti : AntitoneOn x Y := fun m hm n hn hmn ↦ by
          rcases eq_or_lt_of_le hmn with rfl | hlt
          · exact le_rfl
          · exact hYord hm hn hlt
        have hlimY : Filter.Tendsto x (Filter.atTop ⊓ Filter.principal Y) (nhds L) :=
          hX₀lim.mono_left (inf_le_inf_left _
            (Filter.principal_mono.mpr (hYX₁.trans Set.inter_subset_left)))
        exact ⟨Y, hYp, Or.inr hanti, Or.inr (Or.inr ⟨L, hL, hlimY⟩)⟩
      · let X₁ : Set ℕ := X₀ ∩ {n : ℕ | x n < L}
        have hX₁p : X₁ ∈ p := Filter.inter_mem hX₀p hLt
        have hU : ∀ m ∈ X₁, {n : ℕ | x m ≤ x n} ∈ p := fun m hm ↦
          hL (Ici_mem_nhds hm.2)
        obtain ⟨Y, hYp, hYX₁, hYord⟩ := exists_mem_ordered_pairs_of_isSelective hp hX₁p hU
        have hmono : MonotoneOn x Y := fun m hm n hn hmn ↦ by
          rcases eq_or_lt_of_le hmn with rfl | hlt
          · exact le_rfl
          · exact hYord hm hn hlt
        have hlimY : Filter.Tendsto x (Filter.atTop ⊓ Filter.principal Y) (nhds L) :=
          hX₀lim.mono_left (inf_le_inf_left _
            (Filter.principal_mono.mpr (hYX₁.trans Set.inter_subset_left)))
        exact ⟨Y, hYp, Or.inl hmono, Or.inr (Or.inr ⟨L, hL, hlimY⟩)⟩

/-- Given a selective ultrafilter `p` and a sequence of finite subsets `S : ℕ → Finset κ` such that
`{n | μ ∈ S n} ∉ p` for every `μ : κ`, together with a finite forbidden set `E : Finset κ`, there
exists `Y ∈ p` such that `{S n | n ∈ Y}` are pairwise disjoint and disjoint from `E`. -/
private lemma exists_mem_pairwise_disjoint_finset_of_isSelective {p : Ultrafilter ℕ}
    (hp : p.IsSelective) (S : ℕ → Finset κ) (hS : ∀ μ : κ, {n : ℕ | μ ∈ S n} ∉ p)
    (E : Finset κ) :
    ∃ Y ∈ p, (∀ n ∈ Y, Disjoint (S n) E) ∧
      ∀ ⦃m n : ℕ⦄, m ∈ Y → n ∈ Y → m ≠ n → Disjoint (S m) (S n) := by
  classical
  have hnot_mem : ∀ μ : κ, {n : ℕ | μ ∉ S n} ∈ p := fun μ ↦
    Ultrafilter.compl_mem_iff_notMem.mpr (hS μ)
  have hdisjE : {n : ℕ | Disjoint (S n) E} ∈ p := by
    have hEq : {n : ℕ | Disjoint (S n) E} = ⋂ μ ∈ E, {n : ℕ | μ ∉ S n} := by
      ext n
      simp [Finset.disjoint_right]
    rw [hEq]
    exact (Filter.biInter_mem E.finite_toSet).mpr fun μ _ ↦ hnot_mem μ
  have hU : ∀ m ∈ {n : ℕ | Disjoint (S n) E}, {n : ℕ | Disjoint (S m) (S n)} ∈ p := fun m _ ↦ by
    have hEq : {n : ℕ | Disjoint (S m) (S n)} = ⋂ μ ∈ S m, {n : ℕ | μ ∉ S n} := by
      ext n
      simp [Finset.disjoint_left]
    rw [hEq]
    exact (Filter.biInter_mem (S m).finite_toSet).mpr fun μ _ ↦ hnot_mem μ
  obtain ⟨Y, hYp, hYE, hYord⟩ := exists_mem_ordered_pairs_of_isSelective hp hdisjE hU
  refine ⟨Y, hYp, fun n hn ↦ hYE hn, fun m n hm hn hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hYord hm hn hlt
  · exact (hYord hn hm hgt).symm

/-! ### Step 1: Ultrapower Pivot Flag Elimination -/

/-- A `ℚ`-linearly independent finite subset of `ℕ → (κ →₀ ℚ)` projecting linearly independently
into `Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)` lifts to an injective map on `Submodule.span ℚ`. -/
theorem germ_injOn_span_of_linearIndependent {p : Ultrafilter ℕ}
    {s : Finset (ℕ → (κ →₀ ℚ))}
    (hs : LinearIndependent ℚ (fun x : s ↦ (x.1 : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)))) :
    Set.InjOn (Filter.Germ.ofFun (l := (p : Filter ℕ)))
      ((Submodule.span ℚ (s : Set (ℕ → (κ →₀ ℚ))) : Submodule ℚ (ℕ → (κ →₀ ℚ))) :
        Set (ℕ → (κ →₀ ℚ))) := by
  classical
  intro u hu v hv huv
  have hsub : u - v ∈ Submodule.span ℚ (s : Set (ℕ → (κ →₀ ℚ))) := Submodule.sub_mem _ hu hv
  rw [Submodule.mem_span_finset] at hsub
  rcases hsub with ⟨c, -, hc⟩
  have hsum :
      ∑ x ∈ s, (if hx : x ∈ s then c x else 0) •
          (x : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)) = 0 := by
    calc ∑ x ∈ s, (if hx : x ∈ s then c x else 0) •
            (x : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ))
        = ∑ x ∈ s, ((c x • x : ℕ → (κ →₀ ℚ)) : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)) :=
          Finset.sum_congr rfl fun x hx ↦ by simp [hx]
      _ = ((∑ x ∈ s, c x • x : ℕ → (κ →₀ ℚ)) : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)) := by
          rw [← Filter.Germ.coe_coeAddHom (l := (p : Filter ℕ)), map_sum]
      _ = ((u - v : ℕ → (κ →₀ ℚ)) : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)) := by rw [hc]
      _ = (u : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)) -
            (v : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)) := Filter.Germ.coe_sub u v
      _ = 0 := sub_eq_zero.mpr huv
  have hsum_sub : ∑ x : s, c x.1 • (x.1 : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)) = 0 := by
    have h1 : (∑ x : s, c x.1 • (x.1 : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ))) =
        ∑ x ∈ s.attach, c x.1 • (x.1 : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)) := rfl
    rw [h1, Finset.sum_attach s (fun x ↦ c x • (x : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)))]
    simpa [Finset.sum_congr] using
      (Finset.sum_congr rfl fun x hx ↦ by simp [hx] :
        (∑ x ∈ s, c x • (x : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ))) =
          ∑ x ∈ s, (if hx : x ∈ s then c x else 0) •
            (x : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ))).trans hsum
  have hcz := linearIndependent_iff'.mp hs Finset.univ (fun x : s ↦ c x.1)
    (by simpa using hsum_sub)
  have hsub0 : u - v = 0 := by
    rw [← hc]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have := hcz ⟨x, hx⟩ (Finset.mem_univ _)
    simp [this]
  exact sub_eq_zero.mp hsub0

/-- Coordinate evaluation at `ζ : ℕ → κ` induces a `ℚ`-linear map from `ℕ → (κ →₀ ℚ)` into
`Filter.Germ (p : Filter ℕ) ℚ`. -/
@[expose] def evalCoordUltrapowerLM (p : Ultrafilter ℕ) (ζ : ℕ → κ) :
    (ℕ → (κ →₀ ℚ)) →ₗ[ℚ] Filter.Germ (p : Filter ℕ) ℚ where
  toFun g := ((fun n ↦ g n (ζ n) : ℕ → ℚ) : Filter.Germ (p : Filter ℕ) ℚ)
  map_add' _ _ := Filter.Germ.coe_add _ _
  map_smul' q _ := Filter.Germ.coe_smul q _

@[simp]
lemma evalCoordUltrapowerLM_apply (p : Ultrafilter ℕ) (ζ : ℕ → κ) (g : ℕ → (κ →₀ ℚ)) :
    evalCoordUltrapowerLM p ζ g = ((fun n ↦ g n (ζ n) : ℕ → ℚ) : Filter.Germ (p : Filter ℕ) ℚ) :=
  rfl

/-- Membership in the kernel of `evalCoordUltrapowerLM p ζ` is eventual vanishing along `p`. -/
lemma mem_ker_evalCoordUltrapowerLM_iff {p : Ultrafilter ℕ} {ζ : ℕ → κ}
    {g : ℕ → (κ →₀ ℚ)} :
    g ∈ LinearMap.ker (evalCoordUltrapowerLM p ζ) ↔ {n : ℕ | g n (ζ n) = 0} ∈ p := by
  change ((fun n ↦ g n (ζ n) : ℕ → ℚ) : Filter.Germ (p : Filter ℕ) ℚ) =
      ((0 : ℕ → ℚ) : Filter.Germ (p : Filter ℕ) ℚ) ↔ _
  rw [Filter.Germ.coe_eq]
  rfl

/-- Full constant-pivot elimination: extracts `k0` distinct coordinates `ν : Fin k0 → κ` and a
subspace `W' ≤ W` whose elements are eventually zero at every coordinate `μ : κ`, together with
intermediate subspaces `V : Fin (k0 + 1) → Submodule ℚ (ℕ → (κ →₀ ℚ))`. -/
theorem exists_constPivot_reduction (p : Ultrafilter ℕ)
    (W : Submodule ℚ (ℕ → (κ →₀ ℚ))) [FiniteDimensional ℚ W] :
    ∃ (k0 : ℕ) (ν : Fin k0 → κ) (V : Fin (k0 + 1) → Submodule ℚ (ℕ → (κ →₀ ℚ))),
      Function.Injective ν ∧
      V 0 = W ∧
      (∀ i : Fin k0,
        V i.succ = V i.castSucc ⊓ LinearMap.ker (evalCoordUltrapowerLM p (constSeq (ν i)))) ∧
      (∀ i : Fin k0, V i.succ < V i.castSucc) ∧
      (∀ g ∈ V (Fin.last k0), ∀ μ : κ, {n : ℕ | g n μ = 0} ∈ p) := by
  classical
  have hind : ∀ d : ℕ, ∀ W₀ : Submodule ℚ (ℕ → (κ →₀ ℚ)),
      [FiniteDimensional ℚ W₀] → Module.finrank ℚ W₀ = d →
      ∃ (k0 : ℕ) (ν : Fin k0 → κ) (V : Fin (k0 + 1) → Submodule ℚ (ℕ → (κ →₀ ℚ))),
        Function.Injective ν ∧
        V 0 = W₀ ∧
        (∀ i : Fin k0,
          V i.succ = V i.castSucc ⊓ LinearMap.ker (evalCoordUltrapowerLM p (constSeq (ν i)))) ∧
        (∀ i : Fin k0, V i.succ < V i.castSucc) ∧
        (∀ g ∈ V (Fin.last k0), ∀ μ : κ, {n : ℕ | g n μ = 0} ∈ p) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro W₀ hfin hd
      by_cases hdone : ∀ g ∈ W₀, ∀ μ : κ, {n : ℕ | g n μ = 0} ∈ p
      · refine ⟨0, Fin.elim0, fun _ ↦ W₀, Function.injective_of_subsingleton _, rfl,
          fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun g hg μ ↦ hdone g hg μ⟩
      · push Not at hdone
        rcases hdone with ⟨g₀, hg₀, μ₀, hnot0⟩
        have hg₀_ne_ker : g₀ ∉ LinearMap.ker (evalCoordUltrapowerLM p (constSeq μ₀)) := by
          rw [mem_ker_evalCoordUltrapowerLM_iff]
          exact hnot0
        let W₁ : Submodule ℚ (ℕ → (κ →₀ ℚ)) :=
          W₀ ⊓ LinearMap.ker (evalCoordUltrapowerLM p (constSeq μ₀))
        have hW₁_lt : W₁ < W₀ := lt_of_le_of_ne inf_le_left fun hEq ↦
          hg₀_ne_ker ((hEq ▸ hg₀).2)
        have hfin₁ : FiniteDimensional ℚ W₁ :=
          Submodule.finiteDimensional_of_le (show W₁ ≤ W₀ from inf_le_left)
        have hrank_lt : Module.finrank ℚ W₁ < d := by
          rw [← hd]
          exact Submodule.finrank_lt_finrank_of_lt hW₁_lt
        obtain ⟨k', ν', V', hν'_inj, hV'0, hV'step, hV'lt, hV'last⟩ :=
          ih (Module.finrank ℚ W₁) hrank_lt W₁ rfl
        let ν : Fin (k' + 1) → κ := Fin.cons μ₀ ν'
        let V : Fin ((k' + 1) + 1) → Submodule ℚ (ℕ → (κ →₀ ℚ)) := Fin.cons W₀ V'
        have hV_mono : ∀ j : Fin (k' + 1), V' j ≤ W₁ := fun j ↦ by
          have hdec : ∀ m : ℕ, ∀ (hm : m < k' + 1), V' ⟨m, hm⟩ ≤ W₁ := fun m ↦ by
            induction m with
            | zero => intro hm; exact (hV'0 : V' 0 = W₁).le
            | succ m ih_m =>
              intro hm
              have hlt_m : m < k' := Nat.lt_of_succ_lt_succ hm
              have h1 := (hV'step ⟨m, hlt_m⟩).le
              exact h1.trans (inf_le_left.trans (ih_m (Nat.lt_succ_of_lt hlt_m)))
          exact hdec j.1 j.2
        have hμ₀_notMem : ∀ j : Fin k', ν' j ≠ μ₀ := fun j hEq ↦ by
          have hlt := hV'lt j
          obtain ⟨g₁, hg₁, hg₁_not⟩ := IsConcreteLE.exists_of_lt hlt
          have hg₁_W₁ : g₁ ∈ W₁ := hV_mono j.castSucc hg₁
          have hg₁_ker : g₁ ∈ LinearMap.ker (evalCoordUltrapowerLM p (constSeq μ₀)) := hg₁_W₁.2
          have h1 : g₁ ∈ V' j.castSucc ⊓
              LinearMap.ker (evalCoordUltrapowerLM p (constSeq (ν' j))) :=
            ⟨hg₁, hEq ▸ hg₁_ker⟩
          rw [← hV'step j] at h1
          exact hg₁_not h1
        have hν_inj : Function.Injective ν := by
          intro a b
          induction a using Fin.cases with
          | zero =>
            induction b using Fin.cases with
            | zero => intro _; rfl
            | succ j =>
              intro h
              exact absurd (h.symm : ν' j = μ₀) (hμ₀_notMem j)
          | succ i =>
            induction b using Fin.cases with
            | zero =>
              intro h
              exact absurd (h : ν' i = μ₀) (hμ₀_notMem i)
            | succ j =>
              intro h
              exact congrArg Fin.succ (hν'_inj h)
        refine ⟨k' + 1, ν, V, hν_inj, rfl, fun i ↦ ?_, fun i ↦ ?_, fun g hg μ ↦ hV'last g hg μ⟩
        · refine Fin.cases ?_ (fun j ↦ ?_) i
          · change V' 0 = W₀ ⊓ LinearMap.ker (evalCoordUltrapowerLM p (constSeq μ₀))
            exact hV'0
          · change V' j.succ =
              V' j.castSucc ⊓ LinearMap.ker (evalCoordUltrapowerLM p (constSeq (ν' j)))
            exact hV'step j
        · refine Fin.cases ?_ (fun j ↦ ?_) i
          · change V' 0 < W₀
            rw [hV'0]
            exact hW₁_lt
          · change V' j.succ < V' j.castSucc
            exact hV'lt j
  exact hind (Module.finrank ℚ W) W rfl

/-- Moving-pivot elimination on the residual subspace `W` whose elements vanish coordinatewise
almost everywhere along `p` and are injective into `Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)`:
produces a set `A_mov ∈ p`, `m` moving pivot sequences `ζ`, and complementary subspaces `U`
decomposing `W` with pairwise disjoint supports on `A_mov` disjoint from `E`. -/
theorem exists_movingPivots [Nonempty κ] {p : Ultrafilter ℕ} (hp : p.IsSelective)
    (W : Submodule ℚ (ℕ → (κ →₀ ℚ))) [FiniteDimensional ℚ W]
    (hW_inj : Set.InjOn (Filter.Germ.ofFun (l := (p : Filter ℕ))) (W : Set (ℕ → (κ →₀ ℚ))))
    (hW_zero : ∀ g ∈ W, ∀ μ : κ, {n : ℕ | g n μ = 0} ∈ p) (E : Finset κ) :
    ∃ (m : ℕ) (A_mov : Set ℕ) (ζ : Fin m → ℕ → κ)
      (U : Fin m → Submodule ℚ (ℕ → (κ →₀ ℚ))),
      A_mov ∈ p ∧
      (∀ i : Fin m, U i ≤ W) ∧
      (iSup U = W) ∧
      (∀ i : Fin m, Disjoint (U i) (⨆ j ∈ {j : Fin m | i.1 < j.1}, U j)) ∧
      (∀ i : Fin m, U i ≠ ⊥) ∧
      (∀ i : Fin m, U i ⊓ LinearMap.ker (evalCoordUltrapowerLM p (ζ i)) = ⊥) ∧
      (∀ i : Fin m, ∀ j : Fin m, i.1 < j.1 →
        U j ≤ LinearMap.ker (evalCoordUltrapowerLM p (ζ i))) ∧
      (∀ (i i_star : Fin m), i.1 < i_star.1 → ∀ g ∈ U i_star, ∀ n ∈ A_mov,
        ζ i n ∉ (g n).support) ∧
      (∀ i : Fin m, ∀ n ∈ A_mov, ζ i n ∉ E) ∧
      (∀ (i₁ i₂ : Fin m), ∀ n₁ ∈ A_mov, ∀ n₂ ∈ A_mov,
        ζ i₁ n₁ = ζ i₂ n₂ → i₁ = i₂ ∧ n₁ = n₂) ∧
      (∀ (μ : κ) (g : ℕ → (κ →₀ ℚ)), g ∈ W → {n : ℕ | n ∈ A_mov ∧ μ ∈ (g n).support}.Finite) := by
  classical
  let bW := Module.finBasis ℚ W
  let S : ℕ → Finset κ := fun n ↦ Finset.univ.biUnion fun k ↦ ((bW k).1 n).support
  have hS_supp : ∀ g ∈ W, ∀ n : ℕ, (g n).support ⊆ S n := fun g hg n ↦ by
    have hg_rep : (⟨g, hg⟩ : W) = ∑ k, bW.repr ⟨g, hg⟩ k • bW k := (bW.sum_repr ⟨g, hg⟩).symm
    have hg_val : g = ∑ k, bW.repr ⟨g, hg⟩ k • (bW k).1 := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hg_rep
    intro μ hμ
    by_contra hnot
    have hzero : g n μ = 0 := by
      rw [hg_val, Finset.sum_apply]
      change (Finsupp.applyAddHom μ) (∑ k, bW.repr ⟨g, hg⟩ k • (bW k).1 n) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk_not : μ ∉ ((bW k).1 n).support := fun hk ↦
        hnot (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hk⟩)
      simp [Finsupp.notMem_support_iff.mp hk_not]
    exact (Finsupp.mem_support_iff.mp hμ) hzero
  have hS_not : ∀ μ : κ, {n : ℕ | μ ∈ S n} ∉ p := fun μ hμ ↦ by
    have hcov : {n : ℕ | μ ∈ S n} ⊆
        ⋃ k ∈ (Set.univ : Set (Fin (Module.finrank ℚ W))),
          {n : ℕ | μ ∈ ((bW k).1 n).support} := fun n hn ↦ by
      rcases Finset.mem_biUnion.mp hn with ⟨k, _, hk⟩
      exact Set.mem_biUnion (Set.mem_univ k) hk
    have hunion :
        (⋃ k ∈ (Set.univ : Set (Fin (Module.finrank ℚ W))),
          {n : ℕ | μ ∈ ((bW k).1 n).support}) ∈ p :=
      Filter.mem_of_superset hμ hcov
    obtain ⟨k, -, hk⟩ :=
      (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).mp hunion
    have h0 : {n : ℕ | (bW k).1 n μ = 0} ∈ p := hW_zero (bW k).1 (bW k).2 μ
    obtain ⟨n, hn1, hn2⟩ := Filter.nonempty_of_mem (Filter.inter_mem hk h0)
    exact (Finsupp.mem_support_iff.mp hn1) hn2
  obtain ⟨A_disj, hA_disj_mem, hA_disjE, hA_disj_pair⟩ :=
    exists_mem_pairwise_disjoint_finset_of_isSelective hp S hS_not E
  have hind : ∀ d : ℕ, ∀ W₀ : Submodule ℚ (ℕ → (κ →₀ ℚ)),
      W₀ ≤ W → Module.finrank ℚ W₀ = d →
      ∃ (m : ℕ) (A_mov : Set ℕ) (ζ : Fin m → ℕ → κ)
        (U : Fin m → Submodule ℚ (ℕ → (κ →₀ ℚ))),
        A_mov ∈ p ∧ A_mov ⊆ A_disj ∧
        (∀ i : Fin m, U i ≤ W₀) ∧
        (iSup U = W₀) ∧
        (∀ i : Fin m, Disjoint (U i) (⨆ j ∈ {j : Fin m | i.1 < j.1}, U j)) ∧
        (∀ i : Fin m, U i ≠ ⊥) ∧
        (∀ i : Fin m, U i ⊓ LinearMap.ker (evalCoordUltrapowerLM p (ζ i)) = ⊥) ∧
        (∀ i : Fin m, ∀ j : Fin m, i.1 < j.1 →
          U j ≤ LinearMap.ker (evalCoordUltrapowerLM p (ζ i))) ∧
        (∀ (i i_star : Fin m), i.1 < i_star.1 → ∀ g ∈ U i_star, ∀ n ∈ A_mov,
          ζ i n ∉ (g n).support) ∧
        (∀ i : Fin m, ∀ n ∈ A_mov, ∃ g ∈ W₀, ζ i n ∈ (g n).support) ∧
        (∀ i : Fin m, ∀ n ∈ A_mov, ζ i n ∈ S n) ∧
        (∀ (i₁ i₂ : Fin m), ∀ n ∈ A_mov, ζ i₁ n = ζ i₂ n → i₁ = i₂) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro W₀ hW₀_le hd
      by_cases hbot : W₀ = ⊥
      · refine ⟨0, A_disj, Fin.elim0, Fin.elim0, hA_disj_mem, Set.Subset.rfl,
          fun i ↦ Fin.elim0 i, by simp [hbot], fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
          fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
          fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
      · have hW₀_fin : FiniteDimensional ℚ W₀ := Submodule.finiteDimensional_of_le hW₀_le
        have hnontriv : Nontrivial W₀ := by
          obtain ⟨v, hv⟩ := Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hbot)
          exact ⟨⟨v, 0, hv⟩⟩
        have hpos : 0 < Module.finrank ℚ W₀ := Module.finrank_pos
        let b₀ := Module.finBasis ℚ W₀
        let i0 : Fin (Module.finrank ℚ W₀) := ⟨0, hpos⟩
        let g₀ : ℕ → (κ →₀ ℚ) := (b₀ i0).1
        have hg₀_mem : g₀ ∈ W₀ := (b₀ i0).2
        have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ b₀.ne_zero i0 (Subtype.ext h0)
        have hg₀_ult : (g₀ : Filter.Germ (p : Filter ℕ) (κ →₀ ℚ)) ≠ 0 := fun hEq ↦
          hg₀_ne (hW_inj (hW₀_le hg₀_mem) W.zero_mem
            (hEq.trans (Filter.Germ.coe_zero (l := (p : Filter ℕ))).symm))
        have hsupp_ne : {n : ℕ | (g₀ n).support.Nonempty} ∈ p := by
          by_contra hnot
          have hcompl : {n : ℕ | (g₀ n).support.Nonempty}ᶜ ∈ p :=
            Ultrafilter.compl_mem_iff_notMem.mpr hnot
          have heq0 : g₀ =ᶠ[(p : Filter ℕ)] 0 :=
            Filter.mem_of_superset hcompl fun n hn ↦ by
              simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Finset.not_nonempty_iff_eq_empty,
                Finsupp.support_eq_empty] at hn
              exact hn
          exact hg₀_ult ((Filter.Germ.coe_eq.mpr heq0).trans
            (Filter.Germ.coe_zero (l := (p : Filter ℕ))))
        let ζ₀ : ℕ → κ := fun n ↦
          if h : (g₀ n).support.Nonempty then h.choose else Classical.arbitrary κ
        have hζ₀_supp : ∀ n ∈ {n : ℕ | (g₀ n).support.Nonempty}, ζ₀ n ∈ (g₀ n).support :=
          fun n hn ↦ by dsimp only [ζ₀]; split_ifs with h; exacts [h.choose_spec, absurd hn h]
        let ker₀ := LinearMap.ker (evalCoordUltrapowerLM p ζ₀)
        let W₁ : Submodule ℚ (ℕ → (κ →₀ ℚ)) := W₀ ⊓ ker₀
        have hg₀_not_ker : g₀ ∉ ker₀ := by
          rw [mem_ker_evalCoordUltrapowerLM_iff]
          intro h0
          obtain ⟨n, hn1, hn2⟩ := Filter.nonempty_of_mem (Filter.inter_mem hsupp_ne h0)
          exact (Finsupp.mem_support_iff.mp (hζ₀_supp n hn1)) hn2
        have hW₁_lt : W₁ < W₀ := lt_of_le_of_ne inf_le_left fun hEq ↦
          hg₀_not_ker ((hEq ▸ hg₀_mem).2)
        have hrank_lt : Module.finrank ℚ W₁ < d := by
          rw [← hd]
          exact Submodule.finrank_lt_finrank_of_lt hW₁_lt
        obtain ⟨m', A₁, ζ', U', hA₁_mem, hA₁_sub, hU'_le, hU'_sup, hU'_disj, hU'_ne_bot,
            hU'_ker_bot, hU'_ker_le, hU'_not_supp, hU'_ex_supp, hU'_inS, hU'_inj⟩ :=
          ih (Module.finrank ℚ W₁) hrank_lt W₁ (inf_le_left.trans hW₀_le) rfl
        let W₁_sub : Submodule ℚ W₀ := W₁.comap W₀.subtype
        obtain ⟨U₀_sub, hU₀_compl⟩ := Submodule.exists_isCompl W₁_sub
        let U₀ : Submodule ℚ (ℕ → (κ →₀ ℚ)) := U₀_sub.map W₀.subtype
        have hU₀_le : U₀ ≤ W₀ := Submodule.map_subtype_le W₀ U₀_sub
        have hU₀_disj : Disjoint U₀ W₁ := by
          rw [Submodule.disjoint_def]
          intro x hxU hxW
          rcases Submodule.mem_map.mp hxU with ⟨⟨y, hyW⟩, hyU, rfl⟩
          have hyW₁ : (⟨y, hyW⟩ : W₀) ∈ W₁_sub := hxW
          have hmem : (⟨y, hyW⟩ : W₀) ∈ U₀_sub ⊓ W₁_sub := ⟨hyU, hyW₁⟩
          rw [hU₀_compl.symm.disjoint.eq_bot] at hmem
          exact congrArg Subtype.val hmem
        have hU₀_sup : U₀ ⊔ W₁ = W₀ := by
          apply le_antisymm (sup_le hU₀_le inf_le_left)
          intro x hx
          have hx_top : (⟨x, hx⟩ : W₀) ∈ (⊤ : Submodule ℚ W₀) := Submodule.mem_top
          rw [← hU₀_compl.symm.sup_eq_top] at hx_top
          rcases Submodule.mem_sup.mp hx_top with ⟨a, ha, b, hb, hab⟩
          have hab' : a.1 + b.1 = x := congrArg Subtype.val hab
          rw [← hab']
          exact Submodule.add_mem_sup (Submodule.mem_map_of_mem ha) hb
        have hU₀_ne_bot : U₀ ≠ ⊥ := fun hU₀_bot ↦ by
          rw [hU₀_bot, bot_sup_eq] at hU₀_sup
          exact hW₁_lt.ne hU₀_sup
        have hU₀_ker_bot : U₀ ⊓ ker₀ = ⊥ := by
          rw [eq_bot_iff]
          intro x hx
          have hxU : x ∈ U₀ := hx.1
          have hxW₁ : x ∈ W₁ := ⟨hU₀_le hxU, hx.2⟩
          exact hU₀_disj.le_bot ⟨hxU, hxW₁⟩
        have hW₁_fin : FiniteDimensional ℚ W₁ :=
          Submodule.finiteDimensional_of_le (inf_le_left.trans hW₀_le)
        let b₁ := Module.finBasis ℚ W₁
        let A_W₁ : Set ℕ :=
          ⋂ k ∈ (Finset.univ : Finset (Fin (Module.finrank ℚ W₁))),
            {n : ℕ | (b₁ k).1 n (ζ₀ n) = 0}
        have hA_W₁_mem : A_W₁ ∈ p :=
          (Filter.biInter_mem (Finset.univ : Finset (Fin (Module.finrank ℚ W₁))).finite_toSet).mpr
            fun k _ ↦ (mem_ker_evalCoordUltrapowerLM_iff.mp ((b₁ k).2).2)
        let A_out : Set ℕ := A₁ ∩ {n : ℕ | (g₀ n).support.Nonempty} ∩ A_W₁
        have hA_out_mem : A_out ∈ p :=
          Filter.inter_mem (Filter.inter_mem hA₁_mem hsupp_ne) hA_W₁_mem
        let ζ : Fin (m' + 1) → ℕ → κ := Fin.cons ζ₀ ζ'
        let U : Fin (m' + 1) → Submodule ℚ (ℕ → (κ →₀ ℚ)) := Fin.cons U₀ U'
        have hU_le : ∀ i : Fin (m' + 1), U i ≤ W₀ := fun i ↦ by
          induction i using Fin.cases with
          | zero => exact hU₀_le
          | succ j => exact (hU'_le j).trans inf_le_left
        have hU_sup : iSup U = W₀ := by
          apply le_antisymm (iSup_le hU_le)
          rw [← hU₀_sup, ← hU'_sup]
          refine sup_le (le_iSup U 0) (iSup_le fun j ↦ ?_)
          exact le_iSup U j.succ
        have hU_disj : ∀ i : Fin (m' + 1),
            Disjoint (U i) (⨆ j ∈ {j : Fin (m' + 1) | i.1 < j.1}, U j) := fun i ↦ by
          induction i using Fin.cases with
          | zero =>
            refine Disjoint.mono_right (iSup₂_le fun j hj ↦ ?_) hU₀_disj
            induction j using Fin.cases with
            | zero => exact absurd hj (lt_irrefl 0)
            | succ k => exact hU'_le k
          | succ k =>
            have hsub : (⨆ j ∈ {j : Fin (m' + 1) | k.succ.1 < j.1}, U j) ≤
                ⨆ j' ∈ {j' : Fin m' | k.1 < j'.1}, U' j' := by
              refine iSup₂_le fun j hj ↦ ?_
              induction j using Fin.cases with
              | zero => exact absurd hj (by simp)
              | succ r =>
                have hkr : k.1 < r.1 := Nat.lt_of_succ_lt_succ hj
                exact le_biSup U' hkr
            exact (hU'_disj k).mono_right hsub
        have hW₁_eval_zero : ∀ g ∈ W₁, ∀ n ∈ A_out, ζ₀ n ∉ (g n).support := by
          intro g hg n hn hsupp
          have hg_rep : (⟨g, hg⟩ : W₁) = ∑ k, b₁.repr ⟨g, hg⟩ k • b₁ k := (b₁.sum_repr ⟨g, hg⟩).symm
          have hg_val : g = ∑ k, b₁.repr ⟨g, hg⟩ k • (b₁ k).1 := by
            simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hg_rep
          have h0 : g n (ζ₀ n) = 0 := by
            rw [hg_val, Finset.sum_apply]
            change (Finsupp.applyAddHom (ζ₀ n)) (∑ k, b₁.repr ⟨g, hg⟩ k • (b₁ k).1 n) = 0
            rw [map_sum]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            have hk0 : (b₁ k).1 n (ζ₀ n) = 0 :=
              Set.mem_iInter₂.mp hn.2 k (Finset.mem_univ k)
            simp [hk0]
          exact (Finsupp.mem_support_iff.mp hsupp) h0
        refine ⟨m' + 1, A_out, ζ, U, hA_out_mem, fun n hn ↦ hA₁_sub hn.1.1, hU_le, hU_sup,
          hU_disj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i
          induction i using Fin.cases with
          | zero => exact hU₀_ne_bot
          | succ j => exact hU'_ne_bot j
        · intro i
          induction i using Fin.cases with
          | zero => exact hU₀_ker_bot
          | succ j => exact hU'_ker_bot j
        · intro i j hij
          induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero => exact absurd hij (lt_irrefl 0)
            | succ k => exact (hU'_le k).trans inf_le_right
          | succ k =>
            induction j using Fin.cases with
            | zero => exact absurd hij (by simp)
            | succ r => exact hU'_ker_le k r (Nat.lt_of_succ_lt_succ hij)
        · intro i i_star hii g hg n hn
          induction i using Fin.cases with
          | zero =>
            induction i_star using Fin.cases with
            | zero => exact absurd hii (lt_irrefl 0)
            | succ k => exact hW₁_eval_zero g (hU'_le k hg) n hn
          | succ r =>
            induction i_star using Fin.cases with
            | zero => exact absurd hii (by simp)
            | succ s => exact hU'_not_supp r s (Nat.lt_of_succ_lt_succ hii) g hg n hn.1.1
        · intro i n hn
          induction i using Fin.cases with
          | zero => exact ⟨g₀, hg₀_mem, hζ₀_supp n hn.1.2⟩
          | succ j =>
            obtain ⟨g, hg, hgs⟩ := hU'_ex_supp j n hn.1.1
            exact ⟨g, hg.1, hgs⟩
        · intro i n hn
          induction i using Fin.cases with
          | zero => exact hS_supp g₀ (hW₀_le hg₀_mem) n (hζ₀_supp n hn.1.2)
          | succ j => exact hU'_inS j n hn.1.1
        · intro i₁ i₂ n hn hEq
          induction i₁ using Fin.cases with
          | zero =>
            induction i₂ using Fin.cases with
            | zero => rfl
            | succ k =>
              obtain ⟨gk, hgk, hgks⟩ := hU'_ex_supp k n hn.1.1
              have hEq' : ζ₀ n = ζ' k n := hEq
              exact absurd (hEq' ▸ hgks) (hW₁_eval_zero gk hgk n hn)
          | succ j =>
            induction i₂ using Fin.cases with
            | zero =>
              obtain ⟨gj, hgj, hgjs⟩ := hU'_ex_supp j n hn.1.1
              have hEq' : ζ' j n = ζ₀ n := hEq
              exact absurd (hEq'.symm ▸ hgjs) (hW₁_eval_zero gj hgj n hn)
            | succ k => exact congrArg Fin.succ (hU'_inj j k n hn.1.1 hEq)
  obtain ⟨m, A_mov, ζ, U, hA_mov_mem, hA_mov_sub, hU_le, hU_sup, hU_disj, hU_ne_bot,
      hU_ker_bot, hU_ker_le, hU_not_supp, -, hU_inS, hU_inj⟩ :=
    hind (Module.finrank ℚ W) W le_rfl rfl
  refine ⟨m, A_mov, ζ, U, hA_mov_mem, hU_le, hU_sup, hU_disj, hU_ne_bot, hU_ker_bot,
    hU_ker_le, hU_not_supp, ?_, ?_, ?_⟩
  · intro i n hn
    have hdisj := hA_disjE n (hA_mov_sub hn)
    exact Finset.disjoint_left.mp hdisj (hU_inS i n hn)
  · intro i₁ i₂ n₁ hn₁ n₂ hn₂ hEq
    by_cases hn : n₁ = n₂
    · subst hn
      exact ⟨hU_inj i₁ i₂ n₁ hn₁ hEq, rfl⟩
    · have h1 : ζ i₁ n₁ ∈ S n₁ := hU_inS i₁ n₁ hn₁
      have h2 : ζ i₂ n₂ ∈ S n₂ := hU_inS i₂ n₂ hn₂
      have hdisj := hA_disj_pair (hA_mov_sub hn₁) (hA_mov_sub hn₂) hn
      exact absurd (hEq ▸ h1) (Finset.disjoint_right.mp hdisj h2)
  · intro μ g hg
    by_cases hex : ∃ n₀ ∈ A_mov, μ ∈ S n₀
    · rcases hex with ⟨n₀, hn₀A, hn₀S⟩
      refine (Set.finite_singleton n₀).subset (fun n ⟨hnA, hnS⟩ ↦ ?_)
      by_contra hne
      have hdisj := hA_disj_pair (hA_mov_sub hnA) (hA_mov_sub hn₀A) hne
      exact Finset.disjoint_left.mp hdisj (hS_supp g hg n hnS) hn₀S
    · push Not at hex
      have hempty : {n : ℕ | n ∈ A_mov ∧ μ ∈ (g n).support} = ∅ :=
        Set.eq_empty_of_forall_notMem fun n ⟨hnA, hnS⟩ ↦ hex n hnA (hS_supp g hg n hnS)
      rw [hempty]
      exact Set.finite_empty

end RationalStackBuild

end Papers.arxiv_2210_08688
