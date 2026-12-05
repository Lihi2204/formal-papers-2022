module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramis Movassagh, Mario Szegedy, Guanyang
   Wang, "Repeated averages on graphs", arXiv:2205.04535, https://arxiv.org/abs/2205.04535, DOI:
   https://doi.org/10.1214/24-aap2050. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04535.GraphExamples
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.Lattice.Nat

/-!
# Repeated Averages on Graphs: Cycle Graph Splitting Process `PC₂` and `Θ(n³)` Mixing

Formalization of Section 3.2.2 (the cycle graph splitting process `PC₂`: `lem:comparison cycle`,
`lem: monotonicity Q(t)`, `thm:cycle`) and Section 6.3 (`para:cycle`) of
Movassagh–Szegedy–Wang (`arXiv:2205.04535`).

## Main declarations

- `cycleShiftIso`, `cycleEdge`, `cycleEdgeEquiv`: circular shift automorphisms of
  `SimpleGraph.cycleGraph n` and the canonical edge bijection `Fin n ≃ (cycleGraph n).edgeFinset`
  for `n ≥ 3`.
- `splitStep`, `splitList`, `splitSumVec`, `splitL1Potential` (`T̃_v(t)`), `cycleQ`
  (`Q(x) = ∑ᵢ (n - i) xᵢ`), and `splitQ` (`Q̃(t)`): the splitting process `PC₂` coupled on the
  canonical edge-sequence probability space `ℕ → (cycleGraph n).edgeFinset`.
- `splitList_antitone`, `splitList_nonneg`, `splitSumVec_zero_antitone`,
  `splitSumVec_last_monotone`, `splitL1Potential_le_two`: structural invariants of `PC₂`.
- `cycle_comparison_le` and `splitL1Potential_le_mul_diff` (`lem:comparison cycle`):
  `𝔼[T_v(t)] ≤ 𝔼[T̃_v(t)]` and `T̃_v(t) ≤ n (ṽ₀(t) - ṽ_{n-1}(t))`.
- `splitQ_antitone`, `splitQ_nonneg`, `splitQ_zero_stdBasis`, `splitQ_one_step_drift`
  (`lem: monotonicity Q(t)`): pointwise decay `n = Q̃(0) ≥ Q̃(1) ≥ ⋯ ≥ 0` and one-step
  conditional expected decrease `≥ (ṽ₀(t) - ṽ_{n-1}(t)) / (2 n)`.
- `cycle_mixingTimeL1_upper`, `cycle_mixingTimeL1_bounds`, and `cycle_mixingTimeL1_theta`
  (`thm:cycle`): explicit two-sided `Θ_ε(n³)` bounds on `t_{ε, 1}(C_n)` for all `n ≥ 3` and
  `ε > 0`, sharpening the spectral upper bound to `t_{ε, 1}(C_n) ≤ 16 n³ / ε²`.
-/

namespace Papers.arxiv_2205_04535

open MeasureTheory
open scoped BigOperators

public section

/-! ### Cycle graph circular shift automorphisms and canonical edge indexing -/

/-- Circular shift graph automorphism `i ↦ i + r` of `SimpleGraph.cycleGraph n`. -/
def cycleShiftIso (n : ℕ) (r : Fin n) :
    SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n :=
  let _ : NeZero n := ⟨(Fin.pos r).ne'⟩
  { toFun := fun i ↦ i + r
    invFun := fun i ↦ i - r
    left_inv := fun i ↦ add_sub_cancel_right i r
    right_inv := fun i ↦ sub_add_cancel i r
    map_rel_iff' := by
      intro i j
      simp only [Equiv.coe_fn_mk, SimpleGraph.cycleGraph_adj', add_sub_add_right_eq_sub] }

@[simp]
lemma cycleShiftIso_apply (n : ℕ) (r i : Fin n) :
    let _ : NeZero n := ⟨(Fin.pos r).ne'⟩
    cycleShiftIso n r i = i + r := by rfl

@[simp]
lemma cycleShiftIso_symm_apply (n : ℕ) (r i : Fin n) :
    let _ : NeZero n := ⟨(Fin.pos r).ne'⟩
    (cycleShiftIso n r).symm i = i - r := by rfl

/-- Canonical edge `s(j, j + 1)` of `SimpleGraph.cycleGraph n` indexed by `j : Fin n`. -/
def cycleEdge (n : ℕ) (j : Fin n) : Sym2 (Fin n) :=
  let _ : NeZero n := ⟨(Fin.pos j).ne'⟩
  s(j, j + 1)

lemma cycleEdge_def (n : ℕ) (j : Fin n) :
    let _ : NeZero n := ⟨(Fin.pos j).ne'⟩
    cycleEdge n j = s(j, j + 1) := by rfl

private lemma fin_add_one_val {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    let _ : NeZero n := ⟨by omega⟩
    (j + 1).val = if j.val + 1 < n then j.val + 1 else 0 := by
  dsimp only
  let _ : NeZero n := ⟨by omega⟩
  have h1 : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
  rw [Fin.val_add, h1]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have heq : j.val + 1 = n := by omega
    rw [heq, Nat.mod_self]

private lemma fin_sub_one_val {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    let _ : NeZero n := ⟨by omega⟩
    (i - ⟨1, by omega⟩).val = if i.val = 0 then n - 1 else i.val - 1 := by
  let _ : NeZero n := ⟨by omega⟩
  rw [Fin.val_sub]
  change (n - 1 + i.val) % n = _
  split_ifs with h
  · rw [h, add_zero]; exact Nat.mod_eq_of_lt (by omega)
  · have heq : n - 1 + i.val = n + (i.val - 1) := by omega
    rw [heq, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)

private lemma fin_sub_two_val {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    let _ : NeZero n := ⟨by omega⟩
    (i - ⟨2, by omega⟩).val =
      if i.val = 0 then n - 2 else if i.val = 1 then n - 1 else i.val - 2 := by
  let _ : NeZero n := ⟨by omega⟩
  rw [Fin.val_sub]
  change (n - 2 + i.val) % n = _
  split_ifs with h0 h1
  · rw [h0, add_zero]; exact Nat.mod_eq_of_lt (by omega)
  · rw [h1, show n - 2 + 1 = n - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
  · have heq : n - 2 + i.val = n + (i.val - 2) := by omega
    rw [heq, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)

lemma cycleEdge_mem_edgeFinset {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    cycleEdge n j ∈ (SimpleGraph.cycleGraph n).edgeFinset := by
  let _ : NeZero n := ⟨by omega⟩
  rw [SimpleGraph.mem_edgeFinset, cycleEdge_def, SimpleGraph.mem_edgeSet,
    SimpleGraph.cycleGraph_adj']
  refine Or.inr ?_
  rw [add_sub_cancel_left]
  exact Nat.mod_eq_of_lt (by omega : 1 < n)

/-- Canonical bijection `Fin n ≃ (SimpleGraph.cycleGraph n).edgeFinset` for `n ≥ 3`, mapping
`j ↦ s(j, j + 1)` with `j = n - 1` corresponding to the wrap-around edge `s(n - 1, 0)`. -/
noncomputable def cycleEdgeEquiv {n : ℕ} (hn : 3 ≤ n) :
    Fin n ≃ (SimpleGraph.cycleGraph n).edgeFinset :=
  Equiv.ofBijective (fun j ↦ ⟨cycleEdge n j, cycleEdge_mem_edgeFinset hn j⟩) (by
    let _ : NeZero n := ⟨by omega⟩
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · intro j k hjk
      have hsym : s(j, j + 1) = s(k, k + 1) := congrArg Subtype.val hjk
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h, _⟩ | ⟨h1, h2⟩
      · exact h
      · have h11 : k + ((1 : Fin n) + 1) = k + 0 := by
          rw [← add_assoc, ← h1, h2, add_zero]
        have h20 : (1 : Fin n) + 1 = 0 := add_left_cancel h11
        have hv : ((1 : Fin n) + 1).val = (0 : Fin n).val := congrArg Fin.val h20
        have h1v : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
        have h0v : (0 : Fin n).val = 0 := rfl
        rw [Fin.val_add, h1v, h0v, Nat.mod_eq_of_lt (by omega : 1 + 1 < n)] at hv
        omega
    · rw [Fintype.card_fin, Fintype.card_coe]
      exact_mod_cast (card_edgeFinset_cycleGraph hn).symm)

@[simp]
lemma cycleEdgeEquiv_coe {n : ℕ} (hn : 3 ≤ n) (j : Fin n) :
    ((cycleEdgeEquiv hn j : (SimpleGraph.cycleGraph n).edgeFinset) : Sym2 (Fin n)) =
      cycleEdge n j := by rfl

/-- Expected `L¹` distance to the mean on `C_n` is invariant under circular shifts of the initial
vector. -/
lemma avgExpect_l1Norm_cycleShift {n : ℕ} (hE : (SimpleGraph.cycleGraph n).edgeFinset.Nonempty)
    (r : Fin n) (v₀ : Fin n → ℝ) (t : ℕ) :
    let _ : NeZero n := ⟨(Fin.pos r).ne'⟩
    avgExpect (SimpleGraph.cycleGraph n) hE
      (fun ω ↦ l1Norm (avgWalk (SimpleGraph.cycleGraph n) (fun i ↦ v₀ (i - r)) t ω -
        vecMean (fun i ↦ v₀ (i - r)))) =
    avgExpect (SimpleGraph.cycleGraph n) hE
      (fun ω ↦ l1Norm (avgWalk (SimpleGraph.cycleGraph n) v₀ t ω - vecMean v₀)) := by
  let _ : NeZero n := ⟨(Fin.pos r).ne'⟩
  let e := cycleShiftIso n r
  have hmean : vecMean (v₀ ∘ e.symm) = vecMean v₀ := by
    funext k
    simp only [vecMean_apply, Function.comp_apply]
    congr 1
    exact Fintype.sum_equiv e.toEquiv.symm _ _ fun _ ↦ rfl
  have hcomp : (fun i : Fin n ↦ v₀ (i - r)) = v₀ ∘ e.symm := rfl
  rw [hcomp, hmean, avgExpect_state_iso e hE hE v₀ t (fun w ↦ l1Norm (w - vecMean v₀))]
  refine congrArg (avgExpect (SimpleGraph.cycleGraph n) hE) ?_
  funext ω
  have hsub : avgWalk (SimpleGraph.cycleGraph n) v₀ t ω ∘ e.symm - vecMean v₀ =
      (avgWalk (SimpleGraph.cycleGraph n) v₀ t ω - vecMean v₀) ∘ e.toEquiv.symm := by
    funext k; simp only [Pi.sub_apply, Function.comp_apply, vecMean_apply]; rfl
  rw [hsub, l1Norm_equiv]

/-! ### List-sum and prefix-expectation helpers -/

private lemma list_sum_apply {n : ℕ} (L : List (Fin n → ℝ)) (i : Fin n) :
    L.sum i = (L.map (fun u ↦ u i)).sum := by
  induction L with | nil => simp | cons _ _ ih => simp [ih]

private lemma list_sum_flatMap {α M : Type*} [AddCommMonoid M] (L : List α) (f : α → List M) :
    (L.flatMap f).sum = (L.map (fun a ↦ (f a).sum)).sum := by
  induction L with | nil => simp | cons _ _ ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma list_map_flatMap_sum {α β : Type*} (L : List α) (f : α → List β) (g : β → ℝ) :
    ((L.flatMap f).map g).sum = (L.map (fun a ↦ ((f a).map g).sum)).sum := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma finset_sum_list_map {ι α : Type*} (s : Finset ι) (L : List α) (F : ι → α → ℝ) :
    ∑ x ∈ s, (L.map (F x)).sum = (L.map (fun a ↦ ∑ x ∈ s, F x a)).sum := by
  induction L with | nil => simp | cons _ _ ih => simp [Finset.sum_add_distrib, ih]

private lemma mul_list_map_sum {α : Type*} (c : ℝ) (L : List α) (f : α → ℝ) :
    c * (L.map f).sum = (L.map (fun a ↦ c * f a)).sum := by
  induction L with | nil => simp | cons _ _ ih => simp [mul_add, ih]

private lemma list_map_sum_le_sum {α : Type*} (L : List α) {f g : α → ℝ}
    (h : ∀ a ∈ L, f a ≤ g a) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..))
      (ih fun b hb ↦ h b (List.mem_cons_of_mem a hb))

private lemma list_map_sum_nonneg {α : Type*} (L : List α) {f : α → ℝ}
    (h : ∀ a ∈ L, 0 ≤ f a) :
    0 ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (h a (List.mem_cons_self ..))
      (ih fun b hb ↦ h b (List.mem_cons_of_mem a hb))

private lemma list_map_sum_sub {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map (fun a ↦ f a - g a)).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma avgProb_prefix_eq_expect_ite {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (t : ℕ)
    (P : (Fin t → G.edgeFinset) → Prop) [DecidablePred P] :
    avgProb G hE {ω : ℕ → G.edgeFinset | P (fun i : Fin t ↦ ω i.val)} =
      avgExpect G hE (fun ω ↦ if P (fun i : Fin t ↦ ω i.val) then (1 : ℝ) else 0) := by
  let _ : MeasurableSpace G.edgeFinset := ⊤
  let _ : MeasurableSpace (ℕ → G.edgeFinset) := edgeSeqMeasurableSpace G
  have _ : DiscreteMeasurableSpace G.edgeFinset := ⟨fun _ ↦ trivial⟩
  let I : Finset ℕ := Finset.range t
  let eI : Fin t ≃ I :=
    { toFun := fun i ↦ ⟨i.val, Finset.mem_range.mpr i.isLt⟩
      invFun := fun i ↦ ⟨i.val, Finset.mem_range.mp i.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have _ : DiscreteMeasurableSpace (∀ _ : I, G.edgeFinset) :=
    ⟨fun s ↦ (Set.toFinite s).measurableSet⟩
  let S0 : Set (∀ _ : I, G.edgeFinset) := {y | P (fun i : Fin t ↦ y (eI i))}
  have hS0 : MeasurableSet S0 := MeasurableSet.of_discrete
  have hS_meas : @MeasurableSet (ℕ → G.edgeFinset) (edgeSeqMeasurableSpace G)
      (I.restrict ⁻¹' S0) :=
    hS0.preimage (@Finset.measurable_restrict ℕ (fun _ : ℕ ↦ G.edgeFinset) (fun _ ↦ ⊤) I)
  have hS_eq : {ω : ℕ → G.edgeFinset | P (fun i : Fin t ↦ ω i.val)} = I.restrict ⁻¹' S0 := rfl
  have hind : (fun ω : ℕ → G.edgeFinset ↦ if P (fun i : Fin t ↦ ω i.val) then (1 : ℝ) else 0) =
      (I.restrict ⁻¹' S0).indicator (1 : (ℕ → G.edgeFinset) → ℝ) := by
    funext ω; by_cases h : P (fun i : Fin t ↦ ω i.val) <;> simp [S0, eI, h]
  rw [avgExpect_def, avgProb_def, hS_eq, hind, ← Measure.real_def]
  exact (@integral_indicator_one (ℕ → G.edgeFinset) (edgeSeqMeasurableSpace G)
    (avgMeasure G hE) (I.restrict ⁻¹' S0) hS_meas).symm

private lemma avgProb_mono_set {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) {s t : Set (ℕ → G.edgeFinset)}
    (hst : s ⊆ t) :
    avgProb G hE s ≤ avgProb G hE t := by
  let _ : MeasurableSpace (ℕ → G.edgeFinset) := edgeSeqMeasurableSpace G
  have _ : IsProbabilityMeasure (avgMeasure G hE) := avgMeasure_isProbability G hE
  rw [avgProb_def, avgProb_def]
  exact ENNReal.toReal_mono (measure_ne_top (avgMeasure G hE) t) (measure_mono hst)

private lemma avgExpect_prefix_succ_last {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (t : ℕ)
    (g : (Fin (t + 1) → G.edgeFinset) → ℝ) :
    avgExpect G hE (fun ω ↦ g (fun i : Fin (t + 1) ↦ ω i.val)) =
      avgExpect G hE (fun ω ↦ (G.edgeFinset.card : ℝ)⁻¹ *
        ∑ e : G.edgeFinset, g (Fin.snoc (fun i : Fin t ↦ ω i.val) e)) := by
  classical
  rw [avgExpect_prefix_eq_finset_avg,
    avgExpect_prefix_eq_finset_avg G hE t
      (fun σ ↦ (G.edgeFinset.card : ℝ)⁻¹ * ∑ e : G.edgeFinset, g (Fin.snoc σ e))]
  simp_rw [← Finset.mul_sum]
  rw [← mul_assoc, mul_comm ((G.edgeFinset.card : ℝ)⁻¹ ^ t), ← pow_succ']
  congr 1
  rw [← Fintype.sum_prod_type_right (f := fun p : G.edgeFinset × (Fin t → G.edgeFinset) ↦
    g (Fin.snoc p.2 p.1))]
  refine Fintype.sum_equiv
    (Fin.snocEquiv (fun _ : Fin (t + 1) ↦ G.edgeFinset)).symm _ _ fun σ ↦ ?_
  simp only [Fin.snocEquiv, Equiv.coe_fn_symm_mk]
  exact congrArg g (Fin.snoc_init_self σ).symm

/-! ### Cycle splitting process `PC₂` (`splitStep`, `splitList`, `splitSumVec`) -/

private noncomputable def shiftWrap {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦
    if i.val ≤ 1 then (v ⟨0, by omega⟩ + v ⟨n - 1, by omega⟩) / 2
    else v ⟨i.val - 1, by omega⟩

private noncomputable def splitIndex {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ) : ℕ :=
  let m := (v ⟨0, by omega⟩ + v ⟨n - 1, by omega⟩) / 2
  let S := (Finset.Icc 1 (n - 2)).filter (fun i ↦ ∃ hi : i < n, m < v ⟨i, hi⟩)
  if hS : S.Nonempty then S.max' hS else 1

private lemma splitIndex_bounds {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ) :
    1 ≤ splitIndex hn v ∧ splitIndex hn v ≤ n - 2 := by
  dsimp only [splitIndex]
  split_ifs with hS
  · exact Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem _ hS)).1
  · omega

private lemma splitIndex_gt {n : ℕ} (hn : 3 ≤ n) {v : Fin n → ℝ}
    (hm : (v ⟨0, by omega⟩ + v ⟨n - 1, by omega⟩) / 2 < v ⟨1, by omega⟩) :
    (v ⟨0, by omega⟩ + v ⟨n - 1, by omega⟩) / 2 <
      v ⟨splitIndex hn v, by have := (splitIndex_bounds hn v).2; omega⟩ := by
  set m := (v ⟨0, by omega⟩ + v ⟨n - 1, by omega⟩) / 2
  set S := (Finset.Icc 1 (n - 2)).filter (fun i ↦ ∃ hi : i < n, m < v ⟨i, hi⟩)
  have h1 : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega, hm⟩
  have hS : S.Nonempty := ⟨1, h1⟩
  have hdef : splitIndex hn v = S.max' hS := by simp [splitIndex, m, S, hS]
  rcases (Finset.mem_filter.mp (Finset.max'_mem S hS)).2 with ⟨_, hlt⟩
  convert hlt using 2; exact Fin.ext hdef

private lemma splitIndex_le_of_gt {n : ℕ} (hn : 3 ≤ n) {v : Fin n → ℝ} (hv : Antitone v)
    (hm : (v ⟨0, by omega⟩ + v ⟨n - 1, by omega⟩) / 2 < v ⟨1, by omega⟩)
    {i : Fin n} (hi : splitIndex hn v < i.val) :
    v i ≤ (v ⟨0, by omega⟩ + v ⟨n - 1, by omega⟩) / 2 := by
  set m := (v ⟨0, by omega⟩ + v ⟨n - 1, by omega⟩) / 2
  set S := (Finset.Icc 1 (n - 2)).filter (fun j ↦ ∃ hj : j < n, m < v ⟨j, hj⟩)
  have h1 : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega, hm⟩
  have hS : S.Nonempty := ⟨1, h1⟩
  have hdef : splitIndex hn v = S.max' hS := by simp [splitIndex, m, S, hS]
  by_cases hlast : i.val = n - 1
  · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext hlast
    rw [hi_eq]
    have h0n : v ⟨n - 1, by omega⟩ ≤ v ⟨0, by omega⟩ := hv (Fin.mk_le_mk.mpr (by omega))
    dsimp only [m]; linarith
  · by_contra hlt
    push Not at hlt
    have hi_in : i.val ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by have := (splitIndex_bounds hn v).1; omega, by omega⟩, i.isLt, hlt⟩
    have hle : i.val ≤ S.max' hS := Finset.le_max' S i.val hi_in
    omega

private noncomputable def splitVec1 {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦
    if i.val ≤ splitIndex hn v + 1 then (v ⟨0, by omega⟩ + v ⟨n - 1, by omega⟩) / 2
    else v ⟨i.val - 1, by omega⟩

private noncomputable def splitVec2 {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦
    if _ : i.val < splitIndex hn v then
      v ⟨i.val + 1, by have := (splitIndex_bounds hn v).2; omega⟩ -
        (v ⟨0, by omega⟩ + v ⟨n - 1, by omega⟩) / 2
    else 0

/-- Single step of the cycle splitting process `PC₂` on a vector `v : Fin n → ℝ` for edge index
`j : Fin n`. -/
noncomputable def splitStep {n : ℕ} (hn : 3 ≤ n) (j : Fin n) (v : Fin n → ℝ) :
    List (Fin n → ℝ) :=
  if j.val + 1 < n then
    [avgStep (cycleEdge n j) v]
  else if v ⟨1, by omega⟩ ≤ (v ⟨0, by omega⟩ + v ⟨n - 1, by omega⟩) / 2 then
    [shiftWrap hn v]
  else
    [splitVec1 hn v, splitVec2 hn v]

/-- List of active vectors `v¹(t), …, v^{N_t}(t)` in the splitting process `PC₂` after `t` steps
along the infinite edge sequence `ω : ℕ → (SimpleGraph.cycleGraph n).edgeFinset`. -/
noncomputable def splitList {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ) :
    ℕ → (ℕ → (SimpleGraph.cycleGraph n).edgeFinset) → List (Fin n → ℝ)
  | 0, _ => [v]
  | t + 1, ω => (splitList hn v t ω).flatMap (splitStep hn ((cycleEdgeEquiv hn).symm (ω t)))

@[simp]
lemma splitList_zero {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ)
    (ω : ℕ → (SimpleGraph.cycleGraph n).edgeFinset) :
    splitList hn v 0 ω = [v] := by rfl

@[simp]
lemma splitList_succ {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ) (t : ℕ)
    (ω : ℕ → (SimpleGraph.cycleGraph n).edgeFinset) :
    splitList hn v (t + 1) ω =
      (splitList hn v t ω).flatMap (splitStep hn ((cycleEdgeEquiv hn).symm (ω t))) := by rfl

/-- Sum vector `ṽ(t) = ∑_{i=1}^{N_t} vⁱ(t)` of all split vectors at time `t`. -/
noncomputable def splitSumVec {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ) (t : ℕ)
    (ω : ℕ → (SimpleGraph.cycleGraph n).edgeFinset) : Fin n → ℝ :=
  (splitList hn v t ω).sum

lemma splitSumVec_def {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ) (t : ℕ)
    (ω : ℕ → (SimpleGraph.cycleGraph n).edgeFinset) :
    splitSumVec hn v t ω = (splitList hn v t ω).sum := by rfl

/-- Splitting process `L¹` potential `T̃_v(t) = ∑_{i=1}^{N_t} ‖vⁱ(t) - v̄ⁱ(t)‖₁`. -/
noncomputable def splitL1Potential {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ) (t : ℕ)
    (ω : ℕ → (SimpleGraph.cycleGraph n).edgeFinset) : ℝ :=
  ((splitList hn v t ω).map (fun u ↦ l1Norm (u - vecMean u))).sum

lemma splitL1Potential_def {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ) (t : ℕ)
    (ω : ℕ → (SimpleGraph.cycleGraph n).edgeFinset) :
    splitL1Potential hn v t ω =
      ((splitList hn v t ω).map (fun u ↦ l1Norm (u - vecMean u))).sum := by rfl

/-- Linear weight functional `Q(x) = ∑_{i=0}^{n-1} (n - i) xᵢ` (paper:
`∑_{r=1}^n (n + 1 - r) x_r`). -/
def cycleQ {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ((n : ℝ) - (i.val : ℝ)) * x i

lemma cycleQ_def {n : ℕ} (x : Fin n → ℝ) :
    cycleQ x = ∑ i : Fin n, ((n : ℝ) - (i.val : ℝ)) * x i := by rfl

/-- Splitting process potential `Q̃(t) = Q(ṽ(t))`. -/
noncomputable def splitQ {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ) (t : ℕ)
    (ω : ℕ → (SimpleGraph.cycleGraph n).edgeFinset) : ℝ :=
  cycleQ (splitSumVec hn v t ω)

lemma splitQ_def {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ) (t : ℕ)
    (ω : ℕ → (SimpleGraph.cycleGraph n).edgeFinset) :
    splitQ hn v t ω = cycleQ (splitSumVec hn v t ω) := by rfl

/-! ### Finite-horizon representation and structural invariants of `PC₂` -/

private noncomputable def splitListFin {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ) :
    {t : ℕ} → (Fin t → (SimpleGraph.cycleGraph n).edgeFinset) → List (Fin n → ℝ)
  | 0, _ => [v]
  | _ + 1, σ =>
      (splitListFin hn v (fun i ↦ σ i.castSucc)).flatMap
        (splitStep hn ((cycleEdgeEquiv hn).symm (σ (Fin.last _))))

private lemma splitList_eq_splitListFin {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ) (t : ℕ)
    (ω : ℕ → (SimpleGraph.cycleGraph n).edgeFinset) :
    splitList hn v t ω = splitListFin hn v (fun i : Fin t ↦ ω i.val) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [splitList_succ, splitListFin, Fin.val_last, Fin.val_castSucc, ih]

private lemma splitListFin_cons {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ)
    {t : ℕ} (e : (SimpleGraph.cycleGraph n).edgeFinset)
    (σ : Fin t → (SimpleGraph.cycleGraph n).edgeFinset) :
    splitListFin hn v (Fin.cons e σ) =
      (splitStep hn ((cycleEdgeEquiv hn).symm e) v).flatMap (fun w ↦ splitListFin hn w σ) := by
  induction t with
  | zero => simp [splitListFin]
  | succ m ih =>
    let τ : Fin (m + 2) → (SimpleGraph.cycleGraph n).edgeFinset := Fin.cons e σ
    have hlast : τ (Fin.last (m + 1)) = σ (Fin.last m) := by simp [τ, ← Fin.succ_last]
    have hinit : (fun i : Fin (m + 1) ↦ τ i.castSucc) =
        Fin.cons e (fun j : Fin m ↦ σ j.castSucc) := by
      funext i; refine Fin.cases ?_ ?_ i <;> simp [τ]
    change (splitListFin hn v (fun i : Fin (m + 1) ↦ τ i.castSucc)).flatMap
        (splitStep hn ((cycleEdgeEquiv hn).symm (τ (Fin.last (m + 1))))) = _
    rw [hlast, hinit, ih, List.flatMap_assoc]; rfl

private lemma splitList_congr_prefix {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ) {t : ℕ}
    {ω₁ ω₂ : ℕ → (SimpleGraph.cycleGraph n).edgeFinset} (h : ∀ k < t, ω₁ k = ω₂ k) :
    splitList hn v t ω₁ = splitList hn v t ω₂ := by
  rw [splitList_eq_splitListFin, splitList_eq_splitListFin]
  congr 1; funext i; exact h i.val i.isLt

private lemma shiftWrap_eq_avgStep_shift {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ) :
    let _ : NeZero n := ⟨by omega⟩
    shiftWrap hn v =
      fun i ↦ avgStep (cycleEdge n ⟨n - 1, by omega⟩) v (i - ⟨1, by omega⟩) := by
  let _ : NeZero n := ⟨by omega⟩
  funext i
  have h1 : (⟨n - 1, by omega⟩ + (1 : Fin n) : Fin n) = ⟨0, by omega⟩ := by
    apply Fin.ext; rw [fin_add_one_val hn]; simp only [show ¬(n - 1 + 1 < n) by omega, ↓reduceIte]
  rw [cycleEdge_def, h1, avgStep_mk]
  have hsub := fin_sub_one_val hn i
  dsimp only [shiftWrap]
  by_cases hi0 : i.val = 0
  · have hle1 : i.val ≤ 1 := by omega
    have heq : i - ⟨1, by omega⟩ = ⟨n - 1, by omega⟩ :=
      Fin.ext (by rw [hsub]; simp only [hi0, ↓reduceIte])
    simp only [hle1, heq, true_or, ↓reduceIte]; ring
  · by_cases hi1 : i.val = 1
    · have hle1 : i.val ≤ 1 := by omega
      have heq : i - ⟨1, by omega⟩ = ⟨0, by omega⟩ :=
        Fin.ext (by rw [hsub]; simp only [hi1, show ¬(1 = 0) by omega, ↓reduceIte])
      simp only [hle1, heq, or_true, ↓reduceIte]; ring
    · have hnot1 : ¬(i.val ≤ 1) := by omega
      have hval : (i - ⟨1, by omega⟩).val = i.val - 1 := by
        rw [hsub]; simp only [hi0, ↓reduceIte]
      have hne1 : i - ⟨1, by omega⟩ ≠ ⟨n - 1, by omega⟩ := by
        intro hc; have hv : (i - ⟨1, by omega⟩).val = n - 1 := congrArg Fin.val hc; omega
      have hne2 : i - ⟨1, by omega⟩ ≠ ⟨0, by omega⟩ := by
        intro hc; have hv : (i - ⟨1, by omega⟩).val = 0 := congrArg Fin.val hc; omega
      simp only [hnot1, hne1, hne2, or_self, ↓reduceIte]
      congr 1; exact Fin.ext hval.symm

private lemma shiftWrap_eq_splitVec1_add_shift2 {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ) :
    let _ : NeZero n := ⟨by omega⟩
    shiftWrap hn v = splitVec1 hn v + fun i ↦ splitVec2 hn v (i - ⟨2, by omega⟩) := by
  let _ : NeZero n := ⟨by omega⟩
  have ⟨hk1, hk2⟩ := splitIndex_bounds hn v
  funext i
  simp only [Pi.add_apply, shiftWrap, splitVec1, splitVec2]
  have hsub := fin_sub_two_val hn i
  by_cases hi0 : i.val = 0
  · have hle1 : i.val ≤ 1 := by omega
    have hlek : i.val ≤ splitIndex hn v + 1 := by omega
    have hval : (i - ⟨2, by omega⟩).val = n - 2 := by rw [hsub]; simp only [hi0, ↓reduceIte]
    have hnotk : ¬((i - ⟨2, by omega⟩).val < splitIndex hn v) := by omega
    simp only [hle1, hlek, hnotk, ↓reduceIte, ↓reduceDIte, add_zero]
  · by_cases hi1 : i.val = 1
    · have hle1 : i.val ≤ 1 := by omega
      have hlek : i.val ≤ splitIndex hn v + 1 := by omega
      have hval : (i - ⟨2, by omega⟩).val = n - 1 := by
        rw [hsub]; simp only [hi1, show ¬(1 = 0) by omega, ↓reduceIte]
      have hnotk : ¬((i - ⟨2, by omega⟩).val < splitIndex hn v) := by omega
      simp only [hle1, hlek, hnotk, ↓reduceIte, ↓reduceDIte, add_zero]
    · have hnot1 : ¬(i.val ≤ 1) := by omega
      have hval : (i - ⟨2, by omega⟩).val = i.val - 2 := by
        rw [hsub]; simp only [hi0, hi1, ↓reduceIte]
      by_cases hik : i.val ≤ splitIndex hn v + 1
      · have hltk : (i - ⟨2, by omega⟩).val < splitIndex hn v := by omega
        simp only [hnot1, hik, hltk, ↓reduceIte, ↓reduceDIte]
        have hidx : (⟨(i - ⟨2, by omega⟩).val + 1, by omega⟩ : Fin n) = ⟨i.val - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]; ring
      · have hnotk : ¬((i - ⟨2, by omega⟩).val < splitIndex hn v) := by omega
        simp only [hnot1, hik, hnotk, ↓reduceIte, ↓reduceDIte, add_zero]

private lemma antitone_avgStep_cycleEdge {n : ℕ} (hn : 3 ≤ n) {j : Fin n} (hj : j.val + 1 < n)
    {v : Fin n → ℝ} (hv : Antitone v) :
    Antitone (avgStep (cycleEdge n j) v) := by
  let _ : NeZero n := ⟨by omega⟩
  have hj1 : (j + 1).val = j.val + 1 := by
    rw [fin_add_one_val hn]; simp only [hj, ↓reduceIte]
  intro a b hab
  have habv : a.val ≤ b.val := Fin.le_iff_val_le_val.mp hab
  rw [cycleEdge_def, avgStep_mk, avgStep_mk]
  by_cases ha : a = j ∨ a = j + 1 <;> by_cases hb : b = j ∨ b = j + 1
  · simp only [ha, hb, ↓reduceIte, le_refl]
  · simp only [ha, hb, ↓reduceIte]
    have hbv : j.val + 1 < b.val := by
      have h1 : b.val ≠ j.val := fun hc ↦ hb (Or.inl (Fin.ext hc))
      have h2 : b.val ≠ j.val + 1 := fun hc ↦ hb (Or.inr (Fin.ext (by omega)))
      rcases ha with rfl | rfl <;> omega
    linarith [hv (Fin.le_iff_val_le_val.mpr (by omega : (j + 1).val ≤ b.val)),
      hv (Fin.le_iff_val_le_val.mpr (by omega : j.val ≤ (j + 1).val))]
  · simp only [ha, hb, ↓reduceIte]
    have hav : a.val < j.val := by
      have h1 : a.val ≠ j.val := fun hc ↦ ha (Or.inl (Fin.ext hc))
      have h2 : a.val ≠ j.val + 1 := fun hc ↦ ha (Or.inr (Fin.ext (by omega)))
      rcases hb with rfl | rfl <;> omega
    linarith [hv (Fin.le_iff_val_le_val.mpr (by omega : j.val ≤ (j + 1).val)),
      hv (Fin.le_iff_val_le_val.mpr (by omega : a.val ≤ j.val))]
  · simp only [ha, hb, ↓reduceIte]; exact hv hab

private lemma antitone_shiftWrap {n : ℕ} (hn : 3 ≤ n) {v : Fin n → ℝ} (hv : Antitone v)
    (hm : v ⟨1, by omega⟩ ≤ (v ⟨0, by omega⟩ + v ⟨n - 1, by omega⟩) / 2) :
    Antitone (shiftWrap hn v) := by
  intro a b hab
  have habv : a.val ≤ b.val := Fin.le_iff_val_le_val.mp hab
  dsimp only [shiftWrap]
  split_ifs with hb ha ha
  · exact le_rfl
  · omega
  · exact (hv (Fin.mk_le_mk.mpr (by omega) :
      (⟨1, by omega⟩ : Fin n) ≤ ⟨b.val - 1, by omega⟩)).trans hm
  · exact hv (Fin.mk_le_mk.mpr (by omega))

private lemma antitone_splitVec1 {n : ℕ} (hn : 3 ≤ n) {v : Fin n → ℝ} (hv : Antitone v)
    (hm : (v ⟨0, by omega⟩ + v ⟨n - 1, by omega⟩) / 2 < v ⟨1, by omega⟩) :
    Antitone (splitVec1 hn v) := by
  intro a b hab
  have habv : a.val ≤ b.val := Fin.le_iff_val_le_val.mp hab
  dsimp only [splitVec1]
  split_ifs with hb ha ha
  · exact le_rfl
  · omega
  · exact splitIndex_le_of_gt hn hv hm (i := ⟨b.val - 1, by omega⟩) (by dsimp; omega)
  · exact hv (Fin.mk_le_mk.mpr (by omega))

private lemma antitone_splitVec2 {n : ℕ} (hn : 3 ≤ n) {v : Fin n → ℝ} (hv : Antitone v)
    (hm : (v ⟨0, by omega⟩ + v ⟨n - 1, by omega⟩) / 2 < v ⟨1, by omega⟩) :
    Antitone (splitVec2 hn v) := by
  intro a b hab
  have habv : a.val ≤ b.val := Fin.le_iff_val_le_val.mp hab
  have hk2 := (splitIndex_bounds hn v).2
  dsimp only [splitVec2]
  split_ifs with hb ha ha
  · have hle := hv (Fin.mk_le_mk.mpr (by omega : a.val + 1 ≤ b.val + 1) :
      (⟨a.val + 1, by omega⟩ : Fin n) ≤ ⟨b.val + 1, by omega⟩)
    linarith
  · omega
  · have hgt := splitIndex_gt hn hm
    have hle : v ⟨splitIndex hn v, by omega⟩ ≤ v ⟨a.val + 1, by omega⟩ :=
      hv (Fin.mk_le_mk.mpr (by omega))
    linarith
  · exact le_rfl

private lemma splitStep_antitone {n : ℕ} (hn : 3 ≤ n) (j : Fin n) {v : Fin n → ℝ}
    (hv : Antitone v) :
    ∀ u ∈ splitStep hn j v, Antitone u := by
  dsimp only [splitStep]
  split_ifs with hj hm
  · intro u hu; rw [List.mem_singleton.mp hu]; exact antitone_avgStep_cycleEdge hn hj hv
  · intro u hu; rw [List.mem_singleton.mp hu]; exact antitone_shiftWrap hn hv hm
  · push Not at hm
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact antitone_splitVec1 hn hv hm
    · rw [List.mem_singleton.mp hu']; exact antitone_splitVec2 hn hv hm

/-- Every active vector in `splitList hn v t ω` remains non-increasing (`Antitone`) whenever `v`
is non-increasing. -/
theorem splitList_antitone {n : ℕ} (hn : 3 ≤ n) {v : Fin n → ℝ} (hv : Antitone v) (t : ℕ)
    (ω : ℕ → (SimpleGraph.cycleGraph n).edgeFinset) :
    ∀ u ∈ splitList hn v t ω, Antitone u := by
  induction t with
  | zero => intro u hu; rw [splitList_zero, List.mem_singleton] at hu; exact hu ▸ hv
  | succ t ih =>
    intro u hu; rw [splitList_succ, List.mem_flatMap] at hu
    rcases hu with ⟨w, hw, huw⟩
    exact splitStep_antitone hn _ (ih w hw) u huw

private lemma splitStep_nonneg {n : ℕ} (hn : 3 ≤ n) (j : Fin n) {v : Fin n → ℝ}
    (hv : Antitone v) (hv0 : ∀ i, 0 ≤ v i) :
    ∀ u ∈ splitStep hn j v, ∀ i, 0 ≤ u i := by
  dsimp only [splitStep]
  split_ifs with hj hm
  · intro u hu i; rw [List.mem_singleton.mp hu]; exact avgStep_nonneg _ hv0 i
  · intro u hu i; rw [List.mem_singleton.mp hu]; dsimp only [shiftWrap]
    split_ifs
    · linarith [hv0 ⟨0, by omega⟩, hv0 ⟨n - 1, by omega⟩]
    · exact hv0 _
  · push Not at hm; intro u hu i
    rcases List.mem_cons.mp hu with rfl | hu'
    · dsimp only [splitVec1]; split_ifs
      · linarith [hv0 ⟨0, by omega⟩, hv0 ⟨n - 1, by omega⟩]
      · exact hv0 _
    · rw [List.mem_singleton.mp hu']; dsimp only [splitVec2]
      split_ifs with hi
      · have hgt := splitIndex_gt hn hm
        have hle : v ⟨splitIndex hn v, by have := (splitIndex_bounds hn v).2; omega⟩ ≤
            v ⟨i.val + 1, by have := (splitIndex_bounds hn v).2; omega⟩ :=
          hv (Fin.mk_le_mk.mpr (by omega))
        linarith
      · exact le_rfl

/-- Every active vector in `splitList hn v t ω` remains coordinatewise nonnegative whenever `v`
is non-increasing and nonnegative. -/
theorem splitList_nonneg {n : ℕ} (hn : 3 ≤ n) {v : Fin n → ℝ} (hv : Antitone v)
    (hv0 : ∀ i, 0 ≤ v i) (t : ℕ) (ω : ℕ → (SimpleGraph.cycleGraph n).edgeFinset) :
    ∀ u ∈ splitList hn v t ω, ∀ i, 0 ≤ u i := by
  induction t with
  | zero => intro u hu; rw [splitList_zero, List.mem_singleton] at hu; exact hu ▸ hv0
  | succ t ih =>
    intro u hu; rw [splitList_succ, List.mem_flatMap] at hu
    rcases hu with ⟨w, hw, huw⟩
    exact splitStep_nonneg hn _ (splitList_antitone hn hv t ω w hw) (ih w hw) u huw

private lemma splitStep_sum_coord_eq {n : ℕ} (hn : 3 ≤ n) (j : Fin n) (v : Fin n → ℝ) :
    ∑ i : Fin n, (splitStep hn j v).sum i = ∑ i : Fin n, v i := by
  let _ : NeZero n := ⟨by omega⟩
  have hshift1 : ∀ w : Fin n → ℝ, ∑ i : Fin n, w (i - ⟨1, by omega⟩) = ∑ i : Fin n, w i :=
    fun w ↦ Fintype.sum_equiv (cycleShiftIso n ⟨1, by omega⟩).toEquiv.symm _ _ fun _ ↦ rfl
  dsimp only [splitStep]
  split_ifs with hj hm
  · simp only [List.sum_cons, List.sum_nil, add_zero]; exact sum_avgStep _ v
  · simp only [List.sum_cons, List.sum_nil, add_zero, shiftWrap_eq_avgStep_shift hn v]
    rw [hshift1, sum_avgStep]
  · simp only [List.sum_cons, List.sum_nil, add_zero, Pi.add_apply, Finset.sum_add_distrib]
    have hshift2 : ∑ i : Fin n, splitVec2 hn v (i - ⟨2, by omega⟩) =
        ∑ i : Fin n, splitVec2 hn v i :=
      Fintype.sum_equiv (cycleShiftIso n ⟨2, by omega⟩).toEquiv.symm _ _ fun _ ↦ rfl
    rw [← hshift2, ← Finset.sum_add_distrib]
    have hdecomp : ∀ i : Fin n,
        splitVec1 hn v i + splitVec2 hn v (i - ⟨2, by omega⟩) = shiftWrap hn v i := fun i ↦
      (congrFun (shiftWrap_eq_splitVec1_add_shift2 hn v) i).symm
    simp_rw [hdecomp, shiftWrap_eq_avgStep_shift hn v]; rw [hshift1, sum_avgStep]

private lemma sum_splitSumVec {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ) (t : ℕ)
    (ω : ℕ → (SimpleGraph.cycleGraph n).edgeFinset) :
    ∑ i : Fin n, splitSumVec hn v t ω i = ∑ i : Fin n, v i := by
  induction t with
  | zero => simp [splitSumVec_def]
  | succ t ih =>
    rw [splitSumVec_def, splitList_succ, list_sum_flatMap]
    simp_rw [list_sum_apply]; rw [finset_sum_list_map, List.map_map]
    have heq : ((splitList hn v t ω).map
          ((fun w : Fin n → ℝ ↦ ∑ i : Fin n, w i) ∘
            fun u ↦ (splitStep hn ((cycleEdgeEquiv hn).symm (ω t)) u).sum)).sum =
        ((splitList hn v t ω).map (fun u ↦ ∑ i : Fin n, u i)).sum := by
      congr 1; exact List.map_congr_left fun u _ ↦ splitStep_sum_coord_eq hn _ u
    rw [heq, ← finset_sum_list_map]; simp_rw [← list_sum_apply]; exact ih

private lemma splitStep_zero_le {n : ℕ} (hn : 3 ≤ n) (j : Fin n) {v : Fin n → ℝ}
    (hv : Antitone v) :
    (splitStep hn j v).sum ⟨0, by omega⟩ ≤ v ⟨0, by omega⟩ := by
  let _ : NeZero n := ⟨by omega⟩
  dsimp only [splitStep]
  split_ifs with hj hm
  · simp only [List.sum_cons, List.sum_nil, add_zero, cycleEdge_def, avgStep_mk]
    split_ifs
    · have h1 : v (j + 1) ≤ v ⟨0, by omega⟩ := hv (Fin.mk_le_mk.mpr (Nat.zero_le _))
      have h2 : v j ≤ v ⟨0, by omega⟩ := hv (Fin.mk_le_mk.mpr (Nat.zero_le _))
      linarith
    · exact le_rfl
  · simp only [List.sum_cons, List.sum_nil, add_zero, shiftWrap, show (0 : ℕ) ≤ 1 by omega,
      ↓reduceIte]
    linarith [hv (Fin.mk_le_mk.mpr (by omega) : (⟨0, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩)]
  · have ⟨hk1, _⟩ := splitIndex_bounds hn v
    simp only [List.sum_cons, List.sum_nil, add_zero, Pi.add_apply, splitVec1, splitVec2,
      show (0 : ℕ) ≤ splitIndex hn v + 1 by omega, show (0 : ℕ) < splitIndex hn v by omega,
      ↓reduceIte, ↓reduceDIte]
    linarith [hv (Fin.mk_le_mk.mpr (by omega) : (⟨0, by omega⟩ : Fin n) ≤ ⟨1, by omega⟩)]

private lemma splitStep_last_ge {n : ℕ} (hn : 3 ≤ n) (j : Fin n) {v : Fin n → ℝ}
    (hv : Antitone v) :
    v ⟨n - 1, by omega⟩ ≤ (splitStep hn j v).sum ⟨n - 1, by omega⟩ := by
  let _ : NeZero n := ⟨by omega⟩
  dsimp only [splitStep]
  split_ifs with hj hm
  · simp only [List.sum_cons, List.sum_nil, add_zero, cycleEdge_def, avgStep_mk]
    split_ifs
    · linarith [hv (Fin.le_iff_val_le_val.mpr (by dsimp; omega) : j ≤ ⟨n - 1, by omega⟩),
        hv (Fin.le_iff_val_le_val.mpr (by dsimp; have := (j + 1).isLt; omega) :
          j + 1 ≤ ⟨n - 1, by omega⟩)]
    · exact le_rfl
  · simp only [List.sum_cons, List.sum_nil, add_zero, shiftWrap, show ¬(n - 1 ≤ 1) by omega,
      ↓reduceIte]
    exact hv (Fin.mk_le_mk.mpr (by omega))
  · have ⟨_, hk2⟩ := splitIndex_bounds hn v
    simp only [List.sum_cons, List.sum_nil, add_zero, Pi.add_apply, splitVec1, splitVec2,
      show ¬(n - 1 < splitIndex hn v) by omega, ↓reduceDIte, add_zero]
    split_ifs
    · linarith [hv (Fin.mk_le_mk.mpr (by omega) : (⟨0, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩)]
    · exact hv (Fin.mk_le_mk.mpr (by omega))

/-- Coordinate `0` of `ṽ(t)` is pointwise non-increasing along every infinite edge sequence. -/
theorem splitSumVec_zero_antitone {n : ℕ} (hn : 3 ≤ n) {v : Fin n → ℝ} (hv : Antitone v)
    (ω : ℕ → (SimpleGraph.cycleGraph n).edgeFinset) :
    Antitone (fun t ↦ splitSumVec hn v t ω ⟨0, by omega⟩) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rw [splitSumVec_def, splitSumVec_def, splitList_succ, list_sum_flatMap, list_sum_apply,
    list_sum_apply, List.map_map]
  exact list_map_sum_le_sum _ fun u hu ↦ splitStep_zero_le hn _ (splitList_antitone hn hv t ω u hu)

/-- Last coordinate `n - 1` of `ṽ(t)` is pointwise non-decreasing along every infinite edge
sequence. -/
theorem splitSumVec_last_monotone {n : ℕ} (hn : 3 ≤ n) {v : Fin n → ℝ} (hv : Antitone v)
    (ω : ℕ → (SimpleGraph.cycleGraph n).edgeFinset) :
    Monotone (fun t ↦ splitSumVec hn v t ω ⟨n - 1, by omega⟩) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [splitSumVec_def, splitSumVec_def, splitList_succ, list_sum_flatMap, list_sum_apply,
    list_sum_apply, List.map_map]
  exact list_map_sum_le_sum _ fun u hu ↦ splitStep_last_ge hn _ (splitList_antitone hn hv t ω u hu)

/-- Uniform upper bound `T̃_v(t) ≤ 2` whenever `v` is non-increasing, nonnegative, and has
coordinate sum `≤ 1`. -/
theorem splitL1Potential_le_two {n : ℕ} (hn : 3 ≤ n) {v : Fin n → ℝ} (hv : Antitone v)
    (hv0 : ∀ i, 0 ≤ v i) (hsum : ∑ i : Fin n, v i ≤ 1) (t : ℕ)
    (ω : ℕ → (SimpleGraph.cycleGraph n).edgeFinset) :
    splitL1Potential hn v t ω ≤ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ u ∈ splitList hn v t ω, l1Norm (u - vecMean u) ≤ 2 * ∑ i : Fin n, u i := by
    intro u hu
    have hu0 := splitList_nonneg hn hv hv0 t ω u hu
    have hl1_u : l1Norm u = ∑ i : Fin n, u i := by
      rw [l1Norm_def]; exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hu0 i)
    have hmean_l1 : l1Norm (vecMean u) ≤ ∑ i : Fin n, u i := by
      rw [l1Norm_def]
      simp only [vecMean_apply, Fintype.card_fin, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, abs_mul, abs_inv, abs_of_pos hn_pos,
        abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hu0 i)]
      rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    calc l1Norm (u - vecMean u) = l1Norm (u + -vecMean u) := by rw [sub_eq_add_neg]
      _ ≤ l1Norm u + l1Norm (-vecMean u) := l1Norm_add_le _ _
      _ = l1Norm u + l1Norm (vecMean u) := by rw [l1Norm_neg]
      _ ≤ (∑ i : Fin n, u i) + ∑ i : Fin n, u i := by rw [hl1_u]; linarith
      _ = 2 * ∑ i : Fin n, u i := by ring
  calc splitL1Potential hn v t ω
      ≤ ((splitList hn v t ω).map (fun u ↦ 2 * ∑ i : Fin n, u i)).sum :=
        list_map_sum_le_sum _ hterm
    _ = 2 * ((splitList hn v t ω).map (fun u ↦ ∑ i : Fin n, u i)).sum :=
        (mul_list_map_sum 2 _ _).symm
    _ = 2 * ∑ i : Fin n, splitSumVec hn v t ω i := by
        congr 1; rw [← finset_sum_list_map]
        exact Finset.sum_congr rfl fun i _ ↦ (list_sum_apply _ i).symm
    _ = 2 * ∑ i : Fin n, v i := by rw [sum_splitSumVec]
    _ ≤ 2 := by linarith

/-! ### Comparison lemma (`lem:comparison cycle`) -/

/-- Second inequality of Lemma `lem:comparison cycle`:
`T̃_v(t) ≤ n (ṽ₀(t) - ṽ_{n-1}(t))` along every edge sequence for any non-increasing `v`. -/
theorem splitL1Potential_le_mul_diff {n : ℕ} (hn : 3 ≤ n) {v : Fin n → ℝ} (hv : Antitone v)
    (t : ℕ) (ω : ℕ → (SimpleGraph.cycleGraph n).edgeFinset) :
    splitL1Potential hn v t ω ≤
      (n : ℝ) * (splitSumVec hn v t ω ⟨0, by omega⟩ -
        splitSumVec hn v t ω ⟨n - 1, by omega⟩) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsingle : ∀ u : Fin n → ℝ, Antitone u →
      l1Norm (u - vecMean u) ≤ (n : ℝ) * (u ⟨0, by omega⟩ - u ⟨n - 1, by omega⟩) := by
    intro u hu
    have hmean_le : (n : ℝ)⁻¹ * ∑ i : Fin n, u i ≤ u ⟨0, by omega⟩ :=
      (inv_mul_le_iff₀ hn_pos).mpr <|
        (Finset.sum_le_sum (g := fun _ : Fin n ↦ u ⟨0, by omega⟩) fun i _ ↦
          hu (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))).trans (by simp)
    have hmean_ge : u ⟨n - 1, by omega⟩ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, u i :=
      (le_inv_mul_iff₀ hn_pos).mpr <|
        (by simp : (n : ℝ) * u ⟨n - 1, by omega⟩ ≤ ∑ _i : Fin n, u ⟨n - 1, by omega⟩).trans
          (Finset.sum_le_sum fun (i : Fin n) _ ↦ hu (Fin.le_iff_val_le_val.mpr (by dsimp; omega)))
    rw [l1Norm_def]
    calc ∑ i : Fin n, |(u - vecMean u) i|
        ≤ ∑ _i : Fin n, (u ⟨0, by omega⟩ - u ⟨n - 1, by omega⟩) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simp only [Pi.sub_apply, vecMean_apply, Fintype.card_fin]
          have h1 : u i ≤ u ⟨0, by omega⟩ := hu (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
          have h2 : u ⟨n - 1, by omega⟩ ≤ u i := hu (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
          rw [abs_le]; constructor <;> linarith
      _ = (n : ℝ) * (u ⟨0, by omega⟩ - u ⟨n - 1, by omega⟩) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  calc splitL1Potential hn v t ω
      ≤ ((splitList hn v t ω).map (fun u ↦ (n : ℝ) * (u ⟨0, by omega⟩ -
          u ⟨n - 1, by omega⟩))).sum :=
        list_map_sum_le_sum _ fun u hu ↦ hsingle u (splitList_antitone hn hv t ω u hu)
    _ = (n : ℝ) * ((splitList hn v t ω).map (fun u ↦ u ⟨0, by omega⟩ -
          u ⟨n - 1, by omega⟩)).sum := (mul_list_map_sum _ _ _).symm
    _ = (n : ℝ) * (splitSumVec hn v t ω ⟨0, by omega⟩ -
          splitSumVec hn v t ω ⟨n - 1, by omega⟩) := by
        rw [list_map_sum_sub, splitSumVec_def, list_sum_apply, list_sum_apply]

private lemma avgExpect_splitL1Potential_succ_first {n : ℕ} (hn : 3 ≤ n)
    (hE : (SimpleGraph.cycleGraph n).edgeFinset.Nonempty) (v : Fin n → ℝ) (t : ℕ) :
    avgExpect (SimpleGraph.cycleGraph n) hE (fun ω ↦ splitL1Potential hn v (t + 1) ω) =
      ((SimpleGraph.cycleGraph n).edgeFinset.card : ℝ)⁻¹ *
        ∑ e : (SimpleGraph.cycleGraph n).edgeFinset,
          ((splitStep hn ((cycleEdgeEquiv hn).symm e) v).map
            (fun w ↦ avgExpect (SimpleGraph.cycleGraph n) hE
              (fun ω ↦ splitL1Potential hn w t ω))).sum := by
  let Φ : (Fin n → ℝ) → ℝ := fun u ↦ l1Norm (u - vecMean u)
  have hpre : ∀ (w : Fin n → ℝ) (m : ℕ),
      avgExpect (SimpleGraph.cycleGraph n) hE (fun ω ↦ splitL1Potential hn w m ω) =
        (((SimpleGraph.cycleGraph n).edgeFinset.card : ℝ)⁻¹ ^ m) *
          ∑ σ : Fin m → (SimpleGraph.cycleGraph n).edgeFinset,
            ((splitListFin hn w σ).map Φ).sum := by
    intro w m
    have hfun : (fun ω : ℕ → (SimpleGraph.cycleGraph n).edgeFinset ↦
        splitL1Potential hn w m ω) =
        fun ω ↦ ((splitListFin hn w (fun i : Fin m ↦ ω i.val)).map Φ).sum := by
      funext ω; rw [splitL1Potential_def, splitList_eq_splitListFin]
    rw [hfun]
    exact avgExpect_prefix_eq_finset_avg (SimpleGraph.cycleGraph n) hE m
      (fun σ ↦ ((splitListFin hn w σ).map Φ).sum)
  have hmap : ∀ L : List (Fin n → ℝ),
      (L.map (fun w ↦ avgExpect (SimpleGraph.cycleGraph n) hE
        (fun ω ↦ splitL1Potential hn w t ω))).sum =
        (((SimpleGraph.cycleGraph n).edgeFinset.card : ℝ)⁻¹ ^ t) *
          (L.map (fun w ↦ ∑ σ : Fin t → (SimpleGraph.cycleGraph n).edgeFinset,
            ((splitListFin hn w σ).map Φ).sum)).sum := by
    intro L; induction L with
    | nil => simp
    | cons w L ih =>
      simp only [List.map_cons, List.sum_cons, ih, mul_add]; rw [hpre w t]
  rw [hpre v (t + 1)]; simp_rw [hmap, ← finset_sum_list_map]
  rw [← Finset.mul_sum, ← mul_assoc,
    mul_comm (((SimpleGraph.cycleGraph n).edgeFinset.card : ℝ)⁻¹), ← pow_succ]
  congr 1
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    (Fin.consEquiv (fun _ : Fin (t + 1) ↦ (SimpleGraph.cycleGraph n).edgeFinset)).symm _ _
    fun σ ↦ ?_
  have hcons := splitListFin_cons hn v (σ 0) (Fin.tail σ)
  rw [Fin.cons_self_tail σ] at hcons
  change ((splitListFin hn v σ).map Φ).sum =
    (((splitStep hn ((cycleEdgeEquiv hn).symm (σ 0)) v).map
      fun a ↦ ((splitListFin hn a (Fin.tail σ)).map Φ).sum)).sum
  rw [hcons, list_map_flatMap_sum]

private lemma avgExpect_l1Norm_add_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (u w : V → ℝ) (t : ℕ) :
    avgExpect G hE (fun ω ↦ l1Norm (avgWalk G (u + w) t ω - vecMean (u + w))) ≤
      avgExpect G hE (fun ω ↦ l1Norm (avgWalk G u t ω - vecMean u)) +
        avgExpect G hE (fun ω ↦ l1Norm (avgWalk G w t ω - vecMean w)) := by
  have hcomb := avgExpect_l1Norm_convex_comb G hE (Finset.univ : Finset Bool) (fun _ ↦ (1 : ℝ))
    (fun b ↦ if b then u else w) (fun _ _ ↦ zero_le_one) t
  have hsum_v : (∑ b ∈ (Finset.univ : Finset Bool), (1 : ℝ) • if b then u else w) = u + w := by
    simp
  simpa [hsum_v] using hcomb

/-- First inequality of Lemma `lem:comparison cycle`: for every non-increasing initialization `v`
on `C_n` (`n ≥ 3`) and every `t`, the expected `L¹` distance of the original averaging process
`PC₁` is bounded above by the expected `L¹` potential of the splitting process `PC₂`. -/
theorem cycle_comparison_le {n : ℕ} (hn : 3 ≤ n)
    (hE : (SimpleGraph.cycleGraph n).edgeFinset.Nonempty) {v : Fin n → ℝ} (hv : Antitone v)
    (t : ℕ) :
    avgExpect (SimpleGraph.cycleGraph n) hE
      (fun ω ↦ l1Norm (avgWalk (SimpleGraph.cycleGraph n) v t ω - vecMean v)) ≤
    avgExpect (SimpleGraph.cycleGraph n) hE (fun ω ↦ splitL1Potential hn v t ω) := by
  let _ : NeZero n := ⟨by omega⟩
  let G := SimpleGraph.cycleGraph n
  induction t generalizing v with
  | zero =>
    rw [avgExpect_state_zero G hE v (fun u ↦ l1Norm (u - vecMean v))]
    have h0 : (fun ω : ℕ → G.edgeFinset ↦ splitL1Potential hn v 0 ω) =
        fun _ ↦ l1Norm (v - vecMean v) := by funext ω; simp [splitL1Potential_def]
    rw [h0, avgExpect_const]
  | succ t ih =>
    rw [avgExpect_state_succ_first G hE v t (fun u ↦ l1Norm (u - vecMean v)),
      avgExpect_splitL1Potential_succ_first]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_) (by positivity)
    obtain ⟨j, rfl⟩ := (cycleEdgeEquiv hn).surjective e
    simp only [Equiv.symm_apply_apply]
    have hmean_eq : vecMean (avgStep (cycleEdgeEquiv hn j).1 v) = vecMean v := by
      funext k; simp [vecMean_apply, sum_avgStep]
    rw [← hmean_eq, cycleEdgeEquiv_coe]
    dsimp only [splitStep]
    split_ifs with hj hm
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact ih (antitone_avgStep_cycleEdge hn hj hv)
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hj_last : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
      rw [hj_last]
      have hshift := avgExpect_l1Norm_cycleShift hE ⟨1, by omega⟩
        (avgStep (cycleEdge n ⟨n - 1, by omega⟩) v) t
      rw [← shiftWrap_eq_avgStep_shift hn v] at hshift
      rw [← hshift]
      exact ih (antitone_shiftWrap hn hv hm)
    · push Not at hm
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hj_last : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
      rw [hj_last]
      have hshift1 := avgExpect_l1Norm_cycleShift hE ⟨1, by omega⟩
        (avgStep (cycleEdge n ⟨n - 1, by omega⟩) v) t
      rw [← shiftWrap_eq_avgStep_shift hn v] at hshift1
      rw [← hshift1, shiftWrap_eq_splitVec1_add_shift2 hn v]
      have htri := avgExpect_l1Norm_add_le G hE
        (splitVec1 hn v) (fun i ↦ splitVec2 hn v (i - ⟨2, by omega⟩)) t
      rw [avgExpect_l1Norm_cycleShift hE ⟨2, by omega⟩ (splitVec2 hn v) t] at htri
      exact htri.trans (add_le_add (ih (antitone_splitVec1 hn hv hm))
        (ih (antitone_splitVec2 hn hv hm)))

/-! ### Monotonicity and conditional drift of `Q̃(t)` (`lem: monotonicity Q(t)`) -/

private lemma cycleQ_list_sum {n : ℕ} (L : List (Fin n → ℝ)) :
    cycleQ L.sum = (L.map cycleQ).sum := by
  induction L with
  | nil => simp [cycleQ_def]
  | cons _ _ ih =>
    simp only [List.sum_cons, List.map_cons, ← ih, cycleQ_def, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]

private lemma cycleQ_avgStep_sub {n : ℕ} (hn : 3 ≤ n) {j : Fin n} (hj : j.val + 1 < n)
    (v : Fin n → ℝ) :
    cycleQ v - cycleQ (avgStep (cycleEdge n j) v) =
      (v j - v ⟨j.val + 1, hj⟩) / 2 := by
  let _ : NeZero n := ⟨by omega⟩
  set j1 : Fin n := ⟨j.val + 1, hj⟩
  have hj1_eq : j + 1 = j1 := Fin.ext (by rw [fin_add_one_val hn]; simp only [hj, ↓reduceIte]; rfl)
  have hne : j ≠ j1 := fun hc ↦ by have := congrArg Fin.val hc; dsimp [j1] at this; omega
  have hj1_mem : j1 ∈ (Finset.univ : Finset (Fin n)).erase j :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [cycleQ_def, cycleQ_def, cycleEdge_def, hj1_eq, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ hj1_mem]
  have hrest : ∑ i ∈ (Finset.univ.erase j).erase j1,
      (((n : ℝ) - (i.val : ℝ)) * v i -
        ((n : ℝ) - (i.val : ℝ)) * avgStep s(j, j1) v i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hi
    rw [avgStep_mk_of_ne hi.2.1 hi.1, sub_self]
  rw [hrest, add_zero, avgStep_mk_left, avgStep_mk_right,
    show (j1.val : ℝ) = (j.val : ℝ) + 1 by simp [j1]]
  ring

private noncomputable def wrapSumVec {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℝ) (k : ℕ)
    (hk : k ≤ n - 2) : Fin n → ℝ :=
  fun i ↦
    if _ : i.val < k then v ⟨i.val + 1, by omega⟩
    else if i.val ≤ k + 1 then (v ⟨0, by omega⟩ + v ⟨n - 1, by omega⟩) / 2
    else v ⟨i.val - 1, by omega⟩

private lemma cycleQ_wrapSumVec_le {n : ℕ} (hn : 3 ≤ n) {v : Fin n → ℝ} (hv : Antitone v)
    (k : ℕ) (hk : k ≤ n - 2) :
    cycleQ (wrapSumVec hn v k hk) ≤ cycleQ v := by
  set m : ℝ := (v ⟨0, by omega⟩ + v ⟨n - 1, by omega⟩) / 2
  let f : ℕ → ℝ := fun r ↦ if hr : r < n then v ⟨r, hr⟩ else 0
  have hQ_v : cycleQ v = ∑ r ∈ Finset.range n, ((n : ℝ) - (r : ℝ)) * f r := by
    rw [cycleQ_def, ← Fin.sum_univ_eq_sum_range (fun r ↦ ((n : ℝ) - (r : ℝ)) * f r)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [f, i.isLt]
  have hQ_w : cycleQ (wrapSumVec hn v k hk) = ∑ r ∈ Finset.range n,
      ((n : ℝ) - (r : ℝ)) * (if r < k then f (r + 1) else if r ≤ k + 1 then m else f (r - 1)) := by
    rw [cycleQ_def, ← Fin.sum_univ_eq_sum_range (fun r ↦
      ((n : ℝ) - (r : ℝ)) * (if r < k then f (r + 1) else if r ≤ k + 1 then m else f (r - 1)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [wrapSumVec]; split_ifs with h1 h2
    · simp [f, show i.val + 1 < n by omega]
    · rfl
    · simp [f, show i.val - 1 < n by omega]
  have hpart_w : Finset.range n =
      Finset.range k ∪ ({k, k + 1} : Finset ℕ) ∪ Finset.Ico (k + 2) n := by
    ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Ico]; omega
  have hd_w1 : Disjoint (Finset.range k) ({k, k + 1} : Finset ℕ) :=
    Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at h1 h2; omega
  have hd_w2 : Disjoint (Finset.range k ∪ ({k, k + 1} : Finset ℕ)) (Finset.Ico (k + 2) n) :=
    Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_Ico] at h1 h2; omega
  rw [hQ_w, hpart_w, Finset.sum_union hd_w2, Finset.sum_union hd_w1]
  have hw1 : ∑ r ∈ Finset.range k, ((n : ℝ) - (r : ℝ)) *
        (if r < k then f (r + 1) else if r ≤ k + 1 then m else f (r - 1)) =
      ∑ r ∈ Finset.range k, ((n : ℝ) - (r : ℝ)) * f (r + 1) :=
    Finset.sum_congr rfl fun r hr ↦ by simp [Finset.mem_range.mp hr]
  have hw2 : ∑ r ∈ ({k, k + 1} : Finset ℕ), ((n : ℝ) - (r : ℝ)) *
        (if r < k then f (r + 1) else if r ≤ k + 1 then m else f (r - 1)) =
      (2 * (n : ℝ) - 2 * (k : ℝ) - 1) * m := by
    rw [Finset.sum_pair (by omega : k ≠ k + 1)]
    simp only [lt_irrefl, show ¬(k + 1 < k) by omega, show k ≤ k + 1 by omega, le_rfl,
      ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
  have hw3 : ∑ r ∈ Finset.Ico (k + 2) n, ((n : ℝ) - (r : ℝ)) *
        (if r < k then f (r + 1) else if r ≤ k + 1 then m else f (r - 1)) =
      ∑ s ∈ Finset.Ico (k + 1) (n - 1), ((n : ℝ) - ((s : ℝ) + 1)) * f s := by
    refine Finset.sum_nbij (fun r ↦ r - 1) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_Ico] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ h; simp only [Finset.mem_coe, Finset.mem_Ico] at hr₁ hr₂; dsimp at h
      omega
    · intro s hs; simp only [Finset.mem_coe, Finset.mem_Ico] at hs
      exact ⟨s + 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by omega)), by simp⟩
    · intro r hr; rw [Finset.mem_Ico] at hr
      simp only [show ¬(r < k) by omega, show ¬(r ≤ k + 1) by omega, ↓reduceIte]
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; ring
  rw [hw1, hw2, hw3]
  have hpart_v : Finset.range n =
      ({0} : Finset ℕ) ∪ Finset.Ico 1 (k + 1) ∪ Finset.Ico (k + 1) (n - 1) ∪ {n - 1} := by
    ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
    omega
  have hd_v1 : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 (k + 1)) :=
    Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      simp only [Finset.mem_singleton, Finset.mem_Ico] at h1 h2; omega
  have hd_v2 : Disjoint (({0} : Finset ℕ) ∪ Finset.Ico 1 (k + 1)) (Finset.Ico (k + 1) (n - 1)) :=
    Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at h1 h2; omega
  have hd_v3 : Disjoint ((({0} : Finset ℕ) ∪ Finset.Ico 1 (k + 1)) ∪
      Finset.Ico (k + 1) (n - 1)) ({n - 1} : Finset ℕ) :=
    Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at h1 h2; omega
  rw [hQ_v, hpart_v, Finset.sum_union hd_v3, Finset.sum_union hd_v2, Finset.sum_union hd_v1,
    Finset.sum_singleton, Finset.sum_singleton]
  have hv1 : ∑ r ∈ Finset.Ico 1 (k + 1), ((n : ℝ) - (r : ℝ)) * f r =
      ∑ r ∈ Finset.range k, ((n : ℝ) - ((r : ℝ) + 1)) * f (r + 1) := by
    refine Finset.sum_nbij (fun r ↦ r - 1) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega
    · intro r₁ hr₁ r₂ hr₂ h; simp only [Finset.mem_coe, Finset.mem_Ico] at hr₁ hr₂; dsimp at h
      omega
    · intro s hs; simp only [Finset.mem_coe, Finset.mem_range] at hs
      exact ⟨s + 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by omega)), by simp⟩
    · intro r hr; rw [Finset.mem_Ico] at hr
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, show r - 1 + 1 = r by omega]; ring
  rw [hv1]
  have hf0 : f 0 = v ⟨0, by omega⟩ := by simp [f, show 0 < n by omega]
  have hfn : f (n - 1) = v ⟨n - 1, by omega⟩ := by simp [f, show n - 1 < n by omega]
  have hn1 : ((n : ℝ) - ((n - 1 : ℕ) : ℝ)) = 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
  have hs1 : (∑ r ∈ Finset.range k, ((n : ℝ) - (r : ℝ)) * f (r + 1)) -
      (∑ r ∈ Finset.range k, ((n : ℝ) - ((r : ℝ) + 1)) * f (r + 1)) =
      ∑ r ∈ Finset.range k, f (r + 1) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs2 : (∑ s ∈ Finset.Ico (k + 1) (n - 1), ((n : ℝ) - ((s : ℝ) + 1)) * f s) -
      (∑ s ∈ Finset.Ico (k + 1) (n - 1), ((n : ℝ) - (s : ℝ)) * f s) =
      -∑ s ∈ Finset.Ico (k + 1) (n - 1), f s := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hle1 : ∑ r ∈ Finset.range k, f (r + 1) ≤ (k : ℝ) * v ⟨0, by omega⟩ := by
    calc ∑ r ∈ Finset.range k, f (r + 1)
        ≤ ∑ _r ∈ Finset.range k, v ⟨0, by omega⟩ := Finset.sum_le_sum fun r hr ↦ by
          rw [Finset.mem_range] at hr; simp only [f, show r + 1 < n by omega, ↓reduceDIte]
          exact hv (Fin.mk_le_mk.mpr (Nat.zero_le _))
      _ = (k : ℝ) * v ⟨0, by omega⟩ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hle2 : ((n : ℝ) - 2 - (k : ℝ)) * v ⟨n - 1, by omega⟩ ≤
      ∑ s ∈ Finset.Ico (k + 1) (n - 1), f s := by
    have hcard : ((Finset.Ico (k + 1) (n - 1)).card : ℝ) = (n : ℝ) - 2 - (k : ℝ) := by
      rw [Nat.card_Ico, show n - 1 - (k + 1) = n - 2 - k by omega,
        Nat.cast_sub hk, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
    calc ((n : ℝ) - 2 - (k : ℝ)) * v ⟨n - 1, by omega⟩
        = ∑ _s ∈ Finset.Ico (k + 1) (n - 1), v ⟨n - 1, by omega⟩ := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ s ∈ Finset.Ico (k + 1) (n - 1), f s := Finset.sum_le_sum fun s hs ↦ by
          rw [Finset.mem_Ico] at hs; simp only [f, show s < n by omega, ↓reduceDIte]
          exact hv (Fin.mk_le_mk.mpr (by omega))
  have h0n : v ⟨n - 1, by omega⟩ ≤ v ⟨0, by omega⟩ := hv (Fin.mk_le_mk.mpr (Nat.zero_le _))
  rw [hf0, hfn, hn1, Nat.cast_zero, sub_zero, one_mul]; dsimp only [m]; linarith

private lemma cycleQ_splitStep_le {n : ℕ} (hn : 3 ≤ n) (j : Fin n) {v : Fin n → ℝ}
    (hv : Antitone v) :
    cycleQ (splitStep hn j v).sum ≤ cycleQ v := by
  dsimp only [splitStep]
  split_ifs with hj hm
  · simp only [List.sum_cons, List.sum_nil, add_zero]
    have hsub := cycleQ_avgStep_sub hn hj v
    have hle : v ⟨j.val + 1, hj⟩ ≤ v j := hv (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
    linarith
  · simp only [List.sum_cons, List.sum_nil, add_zero]
    have hwrap : shiftWrap hn v = wrapSumVec hn v 0 (by omega) := by
      funext i; simp [shiftWrap, wrapSumVec]
    rw [hwrap]; exact cycleQ_wrapSumVec_le hn hv 0 (by omega)
  · simp only [List.sum_cons, List.sum_nil, add_zero]
    have hwrap : splitVec1 hn v + splitVec2 hn v =
        wrapSumVec hn v (splitIndex hn v) (splitIndex_bounds hn v).2 := by
      funext i; simp only [Pi.add_apply, splitVec1, splitVec2, wrapSumVec]
      by_cases h1 : i.val < splitIndex hn v
      · simp only [h1, show i.val ≤ splitIndex hn v + 1 by omega, ↓reduceDIte, ↓reduceIte]; ring
      · by_cases h2 : i.val ≤ splitIndex hn v + 1
        · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, add_zero]
        · simp only [h1, h2, ↓reduceDIte, ↓reduceIte, add_zero]
    rw [hwrap]; exact cycleQ_wrapSumVec_le hn hv (splitIndex hn v) (splitIndex_bounds hn v).2

/-- Lemma `lem: monotonicity Q(t)` (monotonicity): for every non-increasing `v` and every fixed
infinite edge sequence `ω`, `t ↦ Q̃(t)` is non-increasing. -/
theorem splitQ_antitone {n : ℕ} (hn : 3 ≤ n) {v : Fin n → ℝ} (hv : Antitone v)
    (ω : ℕ → (SimpleGraph.cycleGraph n).edgeFinset) :
    Antitone (fun t ↦ splitQ hn v t ω) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rw [splitQ_def, splitQ_def, splitSumVec_def, splitSumVec_def, splitList_succ, list_sum_flatMap,
    cycleQ_list_sum, cycleQ_list_sum, List.map_map]
  refine list_map_sum_le_sum _ fun u hu ↦ ?_
  exact cycleQ_splitStep_le hn _ (splitList_antitone hn hv t ω u hu)

/-- Lemma `lem: monotonicity Q(t)` (nonnegativity): `Q̃(t) ≥ 0` along every edge sequence whenever
`v` is non-increasing and nonnegative. -/
theorem splitQ_nonneg {n : ℕ} (hn : 3 ≤ n) {v : Fin n → ℝ} (hv : Antitone v)
    (hv0 : ∀ i, 0 ≤ v i) (t : ℕ) (ω : ℕ → (SimpleGraph.cycleGraph n).edgeFinset) :
    0 ≤ splitQ hn v t ω := by
  rw [splitQ_def, cycleQ_def]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ ?_
  · have : (i.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.isLt.le
    linarith
  · rw [splitSumVec_def, list_sum_apply]
    exact list_map_sum_nonneg _ fun u hu ↦ splitList_nonneg hn hv hv0 t ω u hu i

/-- Lemma `lem: monotonicity Q(t)` (initial value): starting from `e₀ = (1, 0, …, 0)`,
`Q̃(0) = n` (indexed as `Q̃(1) = n` in `arXiv:2205.04535`). -/
theorem splitQ_zero_stdBasis {n : ℕ} (hn : 3 ≤ n)
    (ω : ℕ → (SimpleGraph.cycleGraph n).edgeFinset) :
    splitQ hn (stdBasis ⟨0, by omega⟩) 0 ω = (n : ℝ) := by
  rw [splitQ_def, splitSumVec_def, splitList_zero, List.sum_cons, List.sum_nil, add_zero,
    cycleQ_def]
  simp [stdBasis_apply]

private lemma single_vec_splitQ_drift {n : ℕ} (hn : 3 ≤ n) {u : Fin n → ℝ} (hu : Antitone u) :
    (u ⟨0, by omega⟩ - u ⟨n - 1, by omega⟩) / (2 * (n : ℝ)) ≤
      (n : ℝ)⁻¹ * ∑ j : Fin n, (cycleQ u - cycleQ (splitStep hn j u).sum) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_ge : (u ⟨0, by omega⟩ - u ⟨n - 1, by omega⟩) / 2 ≤
      ∑ j : Fin n, (cycleQ u - cycleQ (splitStep hn j u).sum) := by
    set last : Fin n := ⟨n - 1, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
    have hlast_nn : 0 ≤ cycleQ u - cycleQ (splitStep hn last u).sum :=
      sub_nonneg.mpr (cycleQ_splitStep_le hn last hu)
    let f : ℕ → ℝ := fun r ↦ if hr : r < n then u ⟨r, hr⟩ / 2 else 0
    have hbi : ∑ j ∈ (Finset.univ : Finset (Fin n)).erase last,
          (cycleQ u - cycleQ (splitStep hn j u).sum) =
        ∑ r ∈ Finset.range (n - 1), (f r - f (r + 1)) := by
      refine Finset.sum_nbij (fun j ↦ j.val) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_erase] at hj
        have hne : j.val ≠ n - 1 := fun hc ↦ hj.1 (Fin.ext hc)
        rw [Finset.mem_range]; omega
      · intro _ _ _ _ h; exact Fin.ext h
      · intro r hr; simp only [Finset.mem_coe, Finset.mem_range] at hr
        refine ⟨⟨r, by omega⟩, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun hc ↦ ?_,
          Finset.mem_univ _⟩), rfl⟩
        have := congrArg Fin.val hc; dsimp [last] at this; omega
      · intro j hj; rw [Finset.mem_erase] at hj
        have hne : j.val ≠ n - 1 := fun hc ↦ hj.1 (Fin.ext hc)
        have hjlt : j.val + 1 < n := by omega
        have hstep : (splitStep hn j u).sum = avgStep (cycleEdge n j) u := by simp [splitStep, hjlt]
        rw [hstep, cycleQ_avgStep_sub hn hjlt u]; simp only [f, j.isLt, hjlt, ↓reduceDIte]; ring
    rw [hbi, Finset.sum_range_sub' f (n - 1)]
    simp only [f, show 0 < n by omega, show n - 1 < n by omega, ↓reduceDIte]; linarith
  calc (u ⟨0, by omega⟩ - u ⟨n - 1, by omega⟩) / (2 * (n : ℝ))
      = (n : ℝ)⁻¹ * ((u ⟨0, by omega⟩ - u ⟨n - 1, by omega⟩) / 2) := by field_simp [hn_pos.ne']
    _ ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, (cycleQ u - cycleQ (splitStep hn j u).sum) :=
        mul_le_mul_of_nonneg_left hsum_ge (by positivity)

/-- Lemma `lem: monotonicity Q(t)` (conditional expected decrease): for every non-increasing `v`,
every time `t`, and every fixed history `ω`, averaging `Q̃(t) - Q̃(t + 1)` over the `(t + 1)`-th
uniform random edge gives at least `(ṽ₀(t) - ṽ_{n-1}(t)) / (2 n)`. -/
theorem splitQ_one_step_drift {n : ℕ} (hn : 3 ≤ n) {v : Fin n → ℝ} (hv : Antitone v)
    (t : ℕ) (ω : ℕ → (SimpleGraph.cycleGraph n).edgeFinset) :
    (splitSumVec hn v t ω ⟨0, by omega⟩ - splitSumVec hn v t ω ⟨n - 1, by omega⟩) /
        (2 * (n : ℝ)) ≤
      ((SimpleGraph.cycleGraph n).edgeFinset.card : ℝ)⁻¹ *
        ∑ e : (SimpleGraph.cycleGraph n).edgeFinset,
          (splitQ hn v t ω - splitQ hn v (t + 1) (Function.update ω t e)) := by
  rw [card_edgeFinset_cycleGraph hn]
  have heq_upd : ∀ e : (SimpleGraph.cycleGraph n).edgeFinset,
      splitQ hn v t ω - splitQ hn v (t + 1) (Function.update ω t e) =
        ((splitList hn v t ω).map
          (fun u ↦ cycleQ u - cycleQ (splitStep hn ((cycleEdgeEquiv hn).symm e) u).sum)).sum := by
    intro e
    have hpre := splitList_congr_prefix hn v fun k (hk : k < t) ↦ Function.update_of_ne hk.ne e ω
    rw [splitQ_def, splitQ_def, splitSumVec_def, splitSumVec_def, splitList_succ, hpre,
      Function.update_self, list_sum_flatMap, cycleQ_list_sum, cycleQ_list_sum, List.map_map,
      ← list_map_sum_sub]; rfl
  simp_rw [heq_upd]; rw [finset_sum_list_map, mul_list_map_sum]
  have hlhs : (splitSumVec hn v t ω ⟨0, by omega⟩ - splitSumVec hn v t ω ⟨n - 1, by omega⟩) /
        (2 * (n : ℝ)) =
      ((splitList hn v t ω).map
        (fun u ↦ (u ⟨0, by omega⟩ - u ⟨n - 1, by omega⟩) / (2 * (n : ℝ)))).sum := by
    rw [div_eq_mul_inv, mul_comm, splitSumVec_def, list_sum_apply, list_sum_apply,
      ← list_map_sum_sub, mul_list_map_sum]
    congr 1; exact List.map_congr_left fun _ _ ↦ by ring
  rw [hlhs]
  refine list_map_sum_le_sum (splitList hn v t ω) fun u hu ↦ ?_
  have hreindex : (n : ℝ)⁻¹ * ∑ e : (SimpleGraph.cycleGraph n).edgeFinset,
        (cycleQ u - cycleQ (splitStep hn ((cycleEdgeEquiv hn).symm e) u).sum) =
      (n : ℝ)⁻¹ * ∑ j : Fin n, (cycleQ u - cycleQ (splitStep hn j u).sum) := by
    congr 1; exact Fintype.sum_equiv (cycleEdgeEquiv hn).symm _ _ fun _ ↦ rfl
  rw [hreindex]; exact single_vec_splitQ_drift hn (splitList_antitone hn hv t ω u hu)

/-! ### Theorem `thm:cycle`: `t_{ε, 1}(C_n) = Θ_ε(n³)` -/

/-- Bad event `E(t) = {ω | ṽ₀(t) - ṽ_{n-1}(t) ≥ ε / (2 n)}` from the proof of `thm:cycle`. -/
def cycleSplitEvent {n : ℕ} (hn : 3 ≤ n) (ε : ℝ) (t : ℕ) :
    Set (ℕ → (SimpleGraph.cycleGraph n).edgeFinset) :=
  {ω | ε / (2 * (n : ℝ)) ≤
    splitSumVec hn (stdBasis ⟨0, by omega⟩) t ω ⟨0, by omega⟩ -
      splitSumVec hn (stdBasis ⟨0, by omega⟩) t ω ⟨n - 1, by omega⟩}

private lemma antitone_stdBasis_zero {n : ℕ} (hn : 3 ≤ n) :
    Antitone (stdBasis (V := Fin n) ⟨0, by omega⟩) := by
  intro a b hab
  have habv : a.val ≤ b.val := Fin.le_iff_val_le_val.mp hab
  simp only [stdBasis_apply]
  split_ifs with hb ha ha
  · exact le_rfl
  · exfalso; apply ha; have hbv : b.val = 0 := congrArg Fin.val hb; exact Fin.ext (by omega)
  · exact zero_le_one
  · exact le_rfl

private lemma cycleSplitEvent_antitone {n : ℕ} (hn : 3 ≤ n) (ε : ℝ) {s t : ℕ} (hst : s ≤ t) :
    cycleSplitEvent hn ε t ⊆ cycleSplitEvent hn ε s := fun ω hω ↦
  le_trans hω (sub_le_sub (splitSumVec_zero_antitone hn (antitone_stdBasis_zero hn) ω hst)
    (splitSumVec_last_monotone hn (antitone_stdBasis_zero hn) ω hst))

/-- Theorem `thm:cycle` (sharp `O_ε(n³)` upper bound): for every cycle graph `C_n` (`n ≥ 3`) and
every `ε > 0`, `t_{ε, 1}(C_n) ≤ 16 n³ / ε²`. -/
theorem cycle_mixingTimeL1_upper {n : ℕ} (hn : 3 ≤ n)
    (hE : (SimpleGraph.cycleGraph n).edgeFinset.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    (mixingTimeL1 (SimpleGraph.cycleGraph n) hE ε : ℝ) ≤ 16 * (n : ℝ) ^ 3 / ε ^ 2 := by
  let _ : NeZero n := ⟨by omega⟩
  let G := SimpleGraph.cycleGraph n
  set v₀ : Fin n → ℝ := stdBasis ⟨0, by omega⟩
  have hv₀_anti : Antitone v₀ := antitone_stdBasis_zero hn
  have hv₀_nn : ∀ i : Fin n, 0 ≤ v₀ i := fun i ↦ by
    simp only [v₀, stdBasis_apply]; split_ifs <;> norm_num
  have hv₀_sum : ∑ i : Fin n, v₀ i ≤ 1 := by simp [v₀, stdBasis_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let diffFin : ∀ m : ℕ, (Fin m → G.edgeFinset) → ℝ := fun m σ ↦
    (splitListFin hn v₀ σ).sum ⟨0, by omega⟩ - (splitListFin hn v₀ σ).sum ⟨n - 1, by omega⟩
  have hdiff_eq : ∀ m ω, diffFin m (fun i : Fin m ↦ ω i.val) =
      splitSumVec hn v₀ m ω ⟨0, by omega⟩ - splitSumVec hn v₀ m ω ⟨n - 1, by omega⟩ := fun m ω ↦ by
    simp only [diffFin, splitSumVec_def, splitList_eq_splitListFin]
  have hprob_eq : ∀ m : ℕ, avgProb G hE (cycleSplitEvent hn ε m) = avgExpect G hE (fun ω ↦
      if ε / (2 * (n : ℝ)) ≤ diffFin m (fun i : Fin m ↦ ω i.val) then (1 : ℝ) else 0) := by
    intro m
    have hset : cycleSplitEvent hn ε m =
        {ω : ℕ → G.edgeFinset | ε / (2 * (n : ℝ)) ≤ diffFin m (fun i : Fin m ↦ ω i.val)} := by
      ext ω; change _ ≤ _ ↔ _ ≤ diffFin m _; rw [hdiff_eq]
    rw [hset]; exact avgProb_prefix_eq_expect_ite G hE m (fun σ ↦ ε / (2 * (n : ℝ)) ≤ diffFin m σ)
  have hsplit_expect_le : ∀ m : ℕ, avgExpect G hE (fun ω ↦ splitL1Potential hn v₀ m ω) ≤
      ε / 2 + 2 * avgProb G hE (cycleSplitEvent hn ε m) := by
    intro m
    let g₁ : (Fin m → G.edgeFinset) → ℝ := fun σ ↦
      ((splitListFin hn v₀ σ).map (fun u ↦ l1Norm (u - vecMean u))).sum
    let g₂ : (Fin m → G.edgeFinset) → ℝ := fun σ ↦
      ε / 2 + 2 * if ε / (2 * (n : ℝ)) ≤ diffFin m σ then (1 : ℝ) else 0
    have h1 : (fun ω : ℕ → G.edgeFinset ↦ splitL1Potential hn v₀ m ω) =
        fun ω ↦ g₁ (fun i : Fin m ↦ ω i.val) := by
      funext ω; simp only [g₁, splitL1Potential_def, splitList_eq_splitListFin]
    have hle : ∀ σ : Fin m → G.edgeFinset, g₁ σ ≤ g₂ σ := by
      intro σ
      let ω : ℕ → G.edgeFinset :=
        fun k ↦ if hk : k < m then σ ⟨k, hk⟩ else ⟨hE.choose, hE.choose_spec⟩
      have hσ : splitListFin hn v₀ σ = splitList hn v₀ m ω := by
        rw [splitList_eq_splitListFin]; congr 1; funext i; simp [ω, i.isLt]
      dsimp only [g₁, g₂]; rw [hσ, ← splitL1Potential_def]
      have hdiff_ω : diffFin m σ =
          splitSumVec hn v₀ m ω ⟨0, by omega⟩ - splitSumVec hn v₀ m ω ⟨n - 1, by omega⟩ := by
        simp only [diffFin, splitSumVec_def, hσ]
      rw [hdiff_ω]
      by_cases hE_mem : ε / (2 * (n : ℝ)) ≤
          splitSumVec hn v₀ m ω ⟨0, by omega⟩ - splitSumVec hn v₀ m ω ⟨n - 1, by omega⟩
      · simp only [hE_mem, ↓reduceIte, mul_one]
        linarith [splitL1Potential_le_two hn hv₀_anti hv₀_nn hv₀_sum m ω]
      · push Not at hE_mem
        simp only [not_le.mpr hE_mem, ↓reduceIte, mul_zero, add_zero]
        have hmul := splitL1Potential_le_mul_diff hn hv₀_anti m ω
        have hprod : (n : ℝ) * (ε / (2 * (n : ℝ))) = ε / 2 := by field_simp [hn_pos.ne']
        linarith [mul_le_mul_of_nonneg_left hE_mem.le hn_pos.le]
    rw [h1, hprob_eq m]
    calc avgExpect G hE (fun ω ↦ g₁ (fun i : Fin m ↦ ω i.val))
        ≤ avgExpect G hE (fun ω ↦ g₂ (fun i : Fin m ↦ ω i.val)) := avgExpect_prefix_mono G hE m hle
      _ = avgExpect G hE (fun _ ↦ ε / 2) + avgExpect G hE (fun ω ↦ 2 *
            if ε / (2 * (n : ℝ)) ≤ diffFin m (fun i : Fin m ↦ ω i.val) then (1 : ℝ) else 0) :=
          avgExpect_prefix_add G hE m (fun _ ↦ ε / 2)
            (fun σ ↦ 2 * if ε / (2 * (n : ℝ)) ≤ diffFin m σ then (1 : ℝ) else 0)
      _ = ε / 2 + 2 * avgExpect G hE (fun ω ↦
            if ε / (2 * (n : ℝ)) ≤ diffFin m (fun i : Fin m ↦ ω i.val) then (1 : ℝ) else 0) := by
          rw [avgExpect_const, avgExpect_prefix_smul G hE m 2
            (fun σ ↦ if ε / (2 * (n : ℝ)) ≤ diffFin m σ then (1 : ℝ) else 0)]
  have hQ_step : ∀ s : ℕ, (ε / (4 * (n : ℝ) ^ 2)) * avgProb G hE (cycleSplitEvent hn ε s) ≤
      avgExpect G hE (fun ω ↦ splitQ hn v₀ s ω) -
        avgExpect G hE (fun ω ↦ splitQ hn v₀ (s + 1) ω) := by
    intro s
    let qFin : ∀ m : ℕ, (Fin m → G.edgeFinset) → ℝ := fun m σ ↦ cycleQ (splitListFin hn v₀ σ).sum
    have hq_eq : ∀ m ω, splitQ hn v₀ m ω = qFin m (fun i : Fin m ↦ ω i.val) := fun m ω ↦ by
      simp only [qFin, splitQ_def, splitSumVec_def, splitList_eq_splitListFin]
    have hq_succ : avgExpect G hE (fun ω ↦ splitQ hn v₀ (s + 1) ω) =
        avgExpect G hE (fun ω ↦ (G.edgeFinset.card : ℝ)⁻¹ *
          ∑ e : G.edgeFinset, qFin (s + 1) (Fin.snoc (fun i : Fin s ↦ ω i.val) e)) := by
      simp_rw [hq_eq (s + 1)]; exact avgExpect_prefix_succ_last G hE s (qFin (s + 1))
    rw [hq_succ, show (fun ω ↦ splitQ hn v₀ s ω) = fun ω ↦ qFin s (fun i : Fin s ↦ ω i.val) by
      funext ω; exact hq_eq s ω]
    let gL : (Fin s → G.edgeFinset) → ℝ := fun σ ↦
      (ε / (4 * (n : ℝ) ^ 2)) * if ε / (2 * (n : ℝ)) ≤ diffFin s σ then (1 : ℝ) else 0
    let gR : (Fin s → G.edgeFinset) → ℝ := fun σ ↦
      qFin s σ - (G.edgeFinset.card : ℝ)⁻¹ * ∑ e, qFin (s + 1) (Fin.snoc σ e)
    have hsub_eq : avgExpect G hE (fun ω ↦ qFin s (fun i : Fin s ↦ ω i.val)) -
          avgExpect G hE (fun ω ↦ (G.edgeFinset.card : ℝ)⁻¹ *
            ∑ e : G.edgeFinset, qFin (s + 1) (Fin.snoc (fun i : Fin s ↦ ω i.val) e)) =
        avgExpect G hE (fun ω ↦ gR (fun i : Fin s ↦ ω i.val)) := by
      have hadd := avgExpect_prefix_add G hE s gR
        (fun σ ↦ (G.edgeFinset.card : ℝ)⁻¹ * ∑ e, qFin (s + 1) (Fin.snoc σ e))
      have hsimp : (fun ω : ℕ → G.edgeFinset ↦ gR (fun i : Fin s ↦ ω i.val) +
          (G.edgeFinset.card : ℝ)⁻¹ *
            ∑ e : G.edgeFinset, qFin (s + 1) (Fin.snoc (fun i : Fin s ↦ ω i.val) e)) =
          fun ω ↦ qFin s (fun i : Fin s ↦ ω i.val) := by funext ω; dsimp [gR]; ring
      rw [hsimp] at hadd; linarith
    have hlhs_eq : (ε / (4 * (n : ℝ) ^ 2)) * avgProb G hE (cycleSplitEvent hn ε s) =
        avgExpect G hE (fun ω ↦ gL (fun i : Fin s ↦ ω i.val)) := by
      rw [hprob_eq s]
      exact (avgExpect_prefix_smul G hE s (ε / (4 * (n : ℝ) ^ 2))
        (fun σ ↦ if ε / (2 * (n : ℝ)) ≤ diffFin s σ then (1 : ℝ) else 0)).symm
    rw [hsub_eq, hlhs_eq]
    refine avgExpect_prefix_mono G hE s (g₁ := gL) (g₂ := gR) fun σ ↦ ?_
    let ω : ℕ → G.edgeFinset :=
      fun k ↦ if hk : k < s then σ ⟨k, hk⟩ else ⟨hE.choose, hE.choose_spec⟩
    have hσ_eq : (fun i : Fin s ↦ ω i.val) = σ := by funext i; simp [ω, i.isLt]
    have hsnoc_upd : ∀ e : G.edgeFinset,
        qFin (s + 1) (Fin.snoc σ e) = splitQ hn v₀ (s + 1) (Function.update ω s e) := by
      intro e; rw [hq_eq (s + 1)]; congr 1; funext i
      refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j ↦ ?_) i
      simp [Fin.snoc_castSucc, Function.update_of_ne j.isLt.ne, ω, j.isLt]
    have hcard_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := by
      rw [card_edgeFinset_cycleGraph hn]; exact hn_pos
    have hrhs_eq : gR σ = (G.edgeFinset.card : ℝ)⁻¹ * ∑ e : G.edgeFinset,
          (splitQ hn v₀ s ω - splitQ hn v₀ (s + 1) (Function.update ω s e)) := by
      dsimp only [gR]; simp_rw [hsnoc_upd, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_sub]
      rw [← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul, hq_eq s ω, hσ_eq]
    dsimp only [gL]; rw [hrhs_eq]
    have hdiff_ω : diffFin s σ =
        splitSumVec hn v₀ s ω ⟨0, by omega⟩ - splitSumVec hn v₀ s ω ⟨n - 1, by omega⟩ := by
      rw [← hσ_eq, hdiff_eq]
    refine le_trans ?_ (splitQ_one_step_drift hn hv₀_anti s ω)
    rw [← hdiff_ω]
    by_cases hE_mem : ε / (2 * (n : ℝ)) ≤ diffFin s σ
    · simp only [hE_mem, ↓reduceIte, mul_one]
      have hident : ε / (4 * (n : ℝ) ^ 2) = (ε / (2 * (n : ℝ))) / (2 * (n : ℝ)) := by
        field_simp [hn_pos.ne']; ring
      rw [hident]; exact div_le_div_of_nonneg_right hE_mem (by positivity)
    · simp only [hE_mem, ↓reduceIte, mul_zero]; refine div_nonneg ?_ (by positivity)
      rw [hdiff_ω, splitSumVec_def, list_sum_apply, list_sum_apply, ← list_map_sum_sub]
      refine list_map_sum_nonneg _ fun u hu ↦ ?_
      have h0n : u ⟨n - 1, by omega⟩ ≤ u ⟨0, by omega⟩ :=
        splitList_antitone hn hv₀_anti s ω u hu (Fin.mk_le_mk.mpr (Nat.zero_le (n - 1)))
      linarith
  set B : ℝ := 16 * (n : ℝ) ^ 3 / ε ^ 2
  have hB_nn : 0 ≤ B := by positivity
  set T : ℕ := ⌊B⌋₊ + 1
  have hB_le_T : B ≤ (T : ℝ) := by
    have hlt := Nat.lt_floor_add_one B
    have hcast : ((⌊B⌋₊ : ℝ) + 1) = (T : ℝ) := by simp [T]
    linarith
  have htele : (T : ℝ) * (ε / (4 * (n : ℝ) ^ 2)) * avgProb G hE (cycleSplitEvent hn ε (T - 1)) ≤
      (n : ℝ) := by
    have hQ0 : avgExpect G hE (fun ω ↦ splitQ hn v₀ 0 ω) = (n : ℝ) := by
      rw [show (fun ω : ℕ → G.edgeFinset ↦ splitQ hn v₀ 0 ω) = fun _ ↦ (n : ℝ) from
        funext fun ω ↦ splitQ_zero_stdBasis hn ω, avgExpect_const]
    have hQT_nn : 0 ≤ avgExpect G hE (fun ω ↦ splitQ hn v₀ T ω) := by
      let qT : (Fin T → G.edgeFinset) → ℝ := fun σ ↦ cycleQ (splitListFin hn v₀ σ).sum
      rw [show (fun ω : ℕ → G.edgeFinset ↦ splitQ hn v₀ T ω) = fun ω ↦ qT (fun i : Fin T ↦ ω i.val)
        from funext fun ω ↦ by
          simp only [qT, splitQ_def, splitSumVec_def, splitList_eq_splitListFin],
        avgExpect_prefix_eq_finset_avg G hE T qT]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ ↦ ?_)
      let ω : ℕ → G.edgeFinset :=
        fun k ↦ if hk : k < T then σ ⟨k, hk⟩ else ⟨hE.choose, hE.choose_spec⟩
      have hσ : splitListFin hn v₀ σ = splitList hn v₀ T ω := by
        rw [splitList_eq_splitListFin]; congr 1; funext i; simp [ω, i.isLt]
      dsimp only [qT]; rw [hσ]; exact splitQ_nonneg hn hv₀_anti hv₀_nn T ω
    calc (T : ℝ) * (ε / (4 * (n : ℝ) ^ 2)) * avgProb G hE (cycleSplitEvent hn ε (T - 1))
        = ∑ _s ∈ Finset.range T,
            (ε / (4 * (n : ℝ) ^ 2)) * avgProb G hE (cycleSplitEvent hn ε (T - 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ s ∈ Finset.range T,
            (ε / (4 * (n : ℝ) ^ 2)) * avgProb G hE (cycleSplitEvent hn ε s) :=
          Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left
            (avgProb_mono_set G hE
              (cycleSplitEvent_antitone hn ε (by have := Finset.mem_range.mp hs; omega)))
            (by positivity)
      _ ≤ ∑ s ∈ Finset.range T, (avgExpect G hE (fun ω ↦ splitQ hn v₀ s ω) -
            avgExpect G hE (fun ω ↦ splitQ hn v₀ (s + 1) ω)) :=
          Finset.sum_le_sum fun s _ ↦ hQ_step s
      _ = avgExpect G hE (fun ω ↦ splitQ hn v₀ 0 ω) -
            avgExpect G hE (fun ω ↦ splitQ hn v₀ T ω) :=
          Finset.sum_range_sub' (fun s ↦ avgExpect G hE (fun ω ↦ splitQ hn v₀ s ω)) T
      _ ≤ (n : ℝ) := by linarith
  have hprob_le : avgProb G hE (cycleSplitEvent hn ε (T - 1)) ≤ ε / 4 := by
    have h1 : avgProb G hE (cycleSplitEvent hn ε (T - 1)) ≤
        (n : ℝ) / ((T : ℝ) * (ε / (4 * (n : ℝ) ^ 2))) := (le_div_iff₀' (by positivity)).mpr htele
    have h2 : (n : ℝ) / ((T : ℝ) * (ε / (4 * (n : ℝ) ^ 2))) ≤
        (n : ℝ) / (B * (ε / (4 * (n : ℝ) ^ 2))) :=
      div_le_div_of_nonneg_left hn_pos.le (by positivity)
        (mul_le_mul_of_nonneg_right hB_le_T (by positivity))
    have h3 : (n : ℝ) / (B * (ε / (4 * (n : ℝ) ^ 2))) = ε / 4 := by
      dsimp only [B]; field_simp [hn_pos.ne', hε.ne']; ring
    linarith
  have hv₀_mix : avgExpect G hE
      (fun ω ↦ l1Norm (avgWalk G v₀ (T - 1) ω - vecMean v₀)) ≤ ε := by
    linarith [cycle_comparison_le hn hE hv₀_anti (T - 1), hsplit_expect_le (T - 1)]
  have hmix_le : mixingTimeL1 G hE ε ≤ T - 1 := by
    rw [mixingTimeL1_eq_sInf_corners]
    refine Nat.sInf_le fun r ↦ ?_
    have hbasis : (fun i : Fin n ↦ v₀ (i - r)) = stdBasis r := by
      funext i; simp only [v₀, stdBasis_apply]
      have hiff : i - r = ⟨0, by omega⟩ ↔ i = r := sub_eq_zero
      simp only [hiff]
    have hshift := avgExpect_l1Norm_cycleShift hE r v₀ (T - 1)
    rw [hbasis] at hshift; rw [hshift]; exact hv₀_mix
  calc (mixingTimeL1 G hE ε : ℝ) ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast hmix_le
    _ = (⌊B⌋₊ : ℝ) := by rw [Nat.add_sub_cancel _ 1]
    _ ≤ B := Nat.floor_le hB_nn

private lemma eight_pi_sq_le_three_cubed {n : ℕ} (hn : 3 ≤ n) :
    8 * Real.pi ^ 2 ≤ 3 * (n : ℝ) ^ 3 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h27 : (27 : ℝ) ≤ (n : ℝ) ^ 3 := by
    calc (27 : ℝ) = (3 : ℝ) ^ 3 := by norm_num
      _ ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hn3 3
  nlinarith [Real.pi_pos]

/-- Theorem `thm:cycle`: explicit two-sided `Θ_ε(n³)` bounds on the `L¹` mixing time
`t_{ε, 1}(C_n)` for every cycle graph `C_n` (`n ≥ 3`) and every `ε > 0`:
`(n³ / (2 π²) - 1) log(ε⁻¹) ≤ t_{ε, 1}(C_n) ≤ 16 n³ / ε²`. -/
theorem cycle_mixingTimeL1_bounds {n : ℕ} (hn : 3 ≤ n)
    (hE : (SimpleGraph.cycleGraph n).edgeFinset.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ((n : ℝ) ^ 3 / (2 * Real.pi ^ 2) - 1) * Real.log ε⁻¹ ≤
        (mixingTimeL1 (SimpleGraph.cycleGraph n) hE ε : ℝ) ∧
      (mixingTimeL1 (SimpleGraph.cycleGraph n) hE ε : ℝ) ≤ 16 * (n : ℝ) ^ 3 / ε ^ 2 := by
  have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  refine ⟨?_, cycle_mixingTimeL1_upper hn hE hε⟩
  obtain ⟨hl, _⟩ := mixingTimeL1_bounds (SimpleGraph.connected_cycleGraph (by omega)) hE hε
  obtain ⟨hgl, _⟩ := gammaParam_cycleGraph_bounds hn
  have hcoef : (n : ℝ) ^ 3 / (2 * Real.pi ^ 2) - 1 ≤
      2 * gammaParam (SimpleGraph.cycleGraph n) - 1 := by
    have : 2 * ((n : ℝ) ^ 3 / (4 * Real.pi ^ 2)) = (n : ℝ) ^ 3 / (2 * Real.pi ^ 2) := by ring
    linarith
  by_cases hlog : Real.log ε⁻¹ ≤ 0
  · have h8 := eight_pi_sq_le_three_cubed hn
    have hdiv : 1 ≤ (n : ℝ) ^ 3 / (2 * Real.pi ^ 2) :=
      (one_le_div (by positivity)).mpr (by nlinarith [sq_nonneg Real.pi])
    exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) hlog).trans (Nat.cast_nonneg _)
  · push Not at hlog; exact (mul_le_mul_of_nonneg_right hcoef hlog.le).trans hl

/-- Pure monomial `Θ_ε(n³)` form of `thm:cycle` for `n ≥ 3` and `0 < ε < 1`:
`(log(ε⁻¹) / (8 π²)) n³ ≤ t_{ε, 1}(C_n) ≤ (16 / ε²) n³`. -/
theorem cycle_mixingTimeL1_theta {n : ℕ} (hn : 3 ≤ n)
    (hE : (SimpleGraph.cycleGraph n).edgeFinset.Nonempty) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (Real.log ε⁻¹ / (8 * Real.pi ^ 2)) * (n : ℝ) ^ 3 ≤
        (mixingTimeL1 (SimpleGraph.cycleGraph n) hE ε : ℝ) ∧
      (mixingTimeL1 (SimpleGraph.cycleGraph n) hE ε : ℝ) ≤ (16 / ε ^ 2) * (n : ℝ) ^ 3 := by
  obtain ⟨hl, hu⟩ := cycle_mixingTimeL1_bounds hn hE hε
  have hlog_pos : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε).mpr hε1)
  have h1 : 1 ≤ 3 * (n : ℝ) ^ 3 / (8 * Real.pi ^ 2) :=
    (one_le_div (by positivity)).mpr (eight_pi_sq_le_three_cubed hn)
  have hident : (n : ℝ) ^ 3 / (2 * Real.pi ^ 2) - (n : ℝ) ^ 3 / (8 * Real.pi ^ 2) =
      3 * (n : ℝ) ^ 3 / (8 * Real.pi ^ 2) := by
    have : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [this]; ring
  refine ⟨?_, by simpa [mul_div_assoc, div_mul_eq_mul_div] using hu⟩
  calc (Real.log ε⁻¹ / (8 * Real.pi ^ 2)) * (n : ℝ) ^ 3
      = ((n : ℝ) ^ 3 / (8 * Real.pi ^ 2)) * Real.log ε⁻¹ := by ring
    _ ≤ ((n : ℝ) ^ 3 / (2 * Real.pi ^ 2) - 1) * Real.log ε⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) hlog_pos.le
    _ ≤ (mixingTimeL1 (SimpleGraph.cycleGraph n) hE ε : ℝ) := hl

end

end Papers.arxiv_2205_04535
