module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing Yao, Mingjun Zhang, Sihua Yang,
   Guoxing Wang, "New Techniques Based On Odd-Edge Total Colorings In Topological Cryptosystem",
   arXiv:2205.02477, https://arxiv.org/abs/2205.02477. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02477.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Set-Dual Transformations, Problem 3, and Coloring Matchings

Formalization of Section 2.3 (`Set-Dual-1`–`Set-Dual-4`, Problem 3, `Matching-1`–`Matching-4`,
and set-dual colorings) of `arXiv:2205.02477`.

## Main declarations

* **Finite-set extrema & structural lemma**: `setMax`, `setMin`, `setReflect`,
  `isSetOrdered_iff_setMax_lt_setMin`, `setOrderedGracefulCore_extrema`,
  `IsSetOrderedGracefulLabeling.extrema`, `IsSetOrderedGracefulColoring.extrema`.
* **Set-Dual-1 & Problem 3**: `setDualVertex`, `setDualColoring`, `setDualStarColoring`,
  `setDualTheorem_one`, `setDualTheorem_one_coloring`,
  `range_union_setDualVertex_eq_Icc_of_isTree`, `problem_three_counterexample`.
* **Set-Dual-2**: `xySetDualVertex`, `xySetDualColoring`, `xySetDualStarColoring`,
  `alphaSetVertex`, `alphaSet`, `setDualTheorem_two`, `setDualTheorem_two_coloring`.
* **Set-Dual-3**: `xSetDualVertex`, `xSetDualColoring`, `xSetDualStarColoring`,
  `setDualTheorem_three`, `setDualTheorem_three_coloring`.
* **Set-Dual-4**: `ySetDualVertex`, `ySetDualColoring`, `ySetDualStarColoring`,
  `setDualTheorem_four`, `setDualTheorem_four_coloring`.
* **Repaired Matchings 1–4**: `matching_one`–`matching_four`, `matching_one_coloring`–
  `matching_four_coloring`, and concrete intended-domain witnesses on `pathGraph 5`.

## Source correspondence

Corresponds to Section 2.3 (`Set-Dual-1`–`Set-Dual-4`, Problem 3, `Matching-1`–`Matching-4`,
and Definition 15) of `arXiv:2205.02477`
(`arXiv-odd-edge-4-magic-new.tex`, ending at `\end{document}`).

## Formalization Notes

* `Matching-3` and `Matching-4` swap `h_{setX}` and `h^*_{setX}` (and repeat
  `h_{setY}(x_i y_j) + h^*_{setY}(x_i y_j) = q + 1` in both items): `h^*_{setX}` and `h_{setY}`
  are the two set-ordered edge-magic total labelings (`h^*_{setX}(e) + h_{setY}(e) = q + 1`),
  while `h_{setX}` and `h^*_{setY}` are the two set-ordered felicitous-difference total labelings
  (`h_{setX}(e) + h^*_{setY}(e) = q + 1`).
-/

@[expose] public section

namespace Papers.arxiv_2205_02477

open SimpleGraph

/-! ### 1. Finite-Set Extrema, Subset Reflection, and Structural Lemma -/

section SetExtrema

variable {V : Type*}

/-- Maximum value of `f : V → ℕ` on a finite subset `S : Set V`, defaulting to `0` on `∅`. -/
noncomputable def setMax [Finite V] (S : Set V) (f : V → ℕ) : ℕ :=
  if h : S.toFinite.toFinset.Nonempty then S.toFinite.toFinset.sup' h f else 0

/-- Minimum value of `f : V → ℕ` on a finite subset `S : Set V`, defaulting to `0` on `∅`. -/
noncomputable def setMin [Finite V] (S : Set V) (f : V → ℕ) : ℕ :=
  if h : S.toFinite.toFinset.Nonempty then S.toFinite.toFinset.inf' h f else 0

lemma setMax_def [Finite V] (S : Set V) (f : V → ℕ) : setMax S f =
    if h : S.toFinite.toFinset.Nonempty then S.toFinite.toFinset.sup' h f else 0 := rfl

lemma setMin_def [Finite V] (S : Set V) (f : V → ℕ) : setMin S f =
    if h : S.toFinite.toFinset.Nonempty then S.toFinite.toFinset.inf' h f else 0 := rfl

lemma le_setMax [Finite V] {S : Set V} (f : V → ℕ) {v : V} (hv : v ∈ S) : f v ≤ setMax S f := by
  have hm := S.toFinite.mem_toFinset.mpr hv
  rw [setMax]; split_ifs with h <;> [exact Finset.le_sup' f hm; exact absurd ⟨v, hm⟩ h]

lemma setMax_le [Finite V] {S : Set V} (hS : S.Nonempty) (f : V → ℕ) {n : ℕ}
    (h : ∀ v ∈ S, f v ≤ n) : setMax S f ≤ n := by
  have hne := S.toFinite.toFinset_nonempty.mpr hS; rw [setMax]
  split_ifs with hn <;>
    [exact Finset.sup'_le hn f fun v hv ↦ h v (S.toFinite.mem_toFinset.mp hv); exact absurd hne hn]

lemma exists_eq_setMax [Finite V] {S : Set V} (hS : S.Nonempty) (f : V → ℕ) :
    ∃ v ∈ S, f v = setMax S f := by
  have hne := S.toFinite.toFinset_nonempty.mpr hS
  obtain ⟨v, hv, hfv⟩ := Finset.exists_mem_eq_sup' hne f
  refine ⟨v, S.toFinite.mem_toFinset.mp hv, ?_⟩
  rw [setMax]; split_ifs with hn <;> [exact hfv.symm; exact absurd hne hn]

lemma setMin_le [Finite V] {S : Set V} (f : V → ℕ) {v : V} (hv : v ∈ S) : setMin S f ≤ f v := by
  have hm := S.toFinite.mem_toFinset.mpr hv
  rw [setMin]; split_ifs with hn <;> [exact Finset.inf'_le f hm; exact absurd ⟨v, hm⟩ hn]

lemma le_setMin [Finite V] {S : Set V} (hS : S.Nonempty) (f : V → ℕ) {n : ℕ}
    (h : ∀ v ∈ S, n ≤ f v) : n ≤ setMin S f := by
  have hne := S.toFinite.toFinset_nonempty.mpr hS; rw [setMin]
  split_ifs with hn <;>
    [exact Finset.le_inf' hn f fun v hv ↦ h v (S.toFinite.mem_toFinset.mp hv); exact absurd hne hn]

lemma exists_eq_setMin [Finite V] {S : Set V} (hS : S.Nonempty) (f : V → ℕ) :
    ∃ v ∈ S, f v = setMin S f := by
  have hne := S.toFinite.toFinset_nonempty.mpr hS
  obtain ⟨v, hv, hfv⟩ := Finset.exists_mem_eq_inf' hne f
  refine ⟨v, S.toFinite.mem_toFinset.mp hv, ?_⟩
  rw [setMin]; split_ifs with hn <;> [exact hfv.symm; exact absurd hne hn]

lemma setMin_le_setMax [Finite V] {S : Set V} (hS : S.Nonempty) (f : V → ℕ) :
    setMin S f ≤ setMax S f := by
  obtain ⟨_, hv⟩ := hS; exact (setMin_le f hv).trans (le_setMax f hv)

lemma setMax_congr [Finite V] {S : Set V} {f g : V → ℕ} (h : ∀ v ∈ S, f v = g v) :
    setMax S f = setMax S g := by
  by_cases hS : S.Nonempty
  · obtain ⟨u, hu, hfu⟩ := exists_eq_setMax hS f; obtain ⟨w, hw, hgw⟩ := exists_eq_setMax hS g
    exact le_antisymm (hfu ▸ h u hu ▸ le_setMax g hu) (hgw ▸ (h w hw).symm ▸ le_setMax f hw)
  · simp [setMax, S.toFinite.toFinset_nonempty.not.mpr hS]

lemma setMin_congr [Finite V] {S : Set V} {f g : V → ℕ} (h : ∀ v ∈ S, f v = g v) :
    setMin S f = setMin S g := by
  by_cases hS : S.Nonempty
  · obtain ⟨u, hu, hfu⟩ := exists_eq_setMin hS f; obtain ⟨w, hw, hgw⟩ := exists_eq_setMin hS g
    exact le_antisymm (hgw ▸ (h w hw).symm ▸ setMin_le f hw) (hfu ▸ h u hu ▸ setMin_le g hu)
  · simp [setMin, S.toFinite.toFinset_nonempty.not.mpr hS]

lemma isSetOrdered_iff_setMax_lt_setMin [Finite V] {X Y : Set V}
    (hX : X.Nonempty) (hY : Y.Nonempty) (f : V → ℕ) :
    IsSetOrdered X Y f ↔ setMax X f < setMin Y f := by
  refine ⟨fun h ↦ ?_, fun h x hx y hy ↦ (le_setMax f hx).trans_lt (h.trans_le (setMin_le f hy))⟩
  obtain ⟨x, hx, hfx⟩ := exists_eq_setMax hX f; obtain ⟨y, hy, hfy⟩ := exists_eq_setMin hY f
  exact hfx ▸ hfy ▸ h x hx y hy

/-- Reflection of `f : V → ℕ` on a subset `S : Set V` within `[setMin S f, setMax S f]`,
leaving vertices outside `S` fixed. -/
noncomputable def setReflect [Finite V] (S : Set V) (f : V → ℕ) (w : V) : ℕ :=
  let _ := Classical.propDecidable; if w ∈ S then setMax S f + setMin S f - f w else f w

lemma setReflect_of_mem [Finite V] {S : Set V} (f : V → ℕ) {w : V} (hw : w ∈ S) :
    setReflect S f w = setMax S f + setMin S f - f w := by classical simp [setReflect, hw]

lemma setReflect_of_notMem [Finite V] {S : Set V} (f : V → ℕ) {w : V} (hw : w ∉ S) :
    setReflect S f w = f w := by classical simp [setReflect, hw]

lemma setReflect_setMax [Finite V] {S : Set V} (hS : S.Nonempty) (f : V → ℕ) :
    setMax S (setReflect S f) = setMax S f := by
  obtain ⟨v₀, hv₀, hfv₀⟩ := exists_eq_setMin hS f
  refine le_antisymm (setMax_le hS _ fun v hv ↦ ?_) ?_
  · rw [setReflect_of_mem f hv]; have := setMin_le f hv; have := le_setMax f hv; omega
  · have hg : setReflect S f v₀ = setMax S f := by
      rw [setReflect_of_mem f hv₀, hfv₀]; have := setMin_le_setMax hS f; omega
    exact hg ▸ le_setMax _ hv₀

lemma setReflect_setMin [Finite V] {S : Set V} (hS : S.Nonempty) (f : V → ℕ) :
    setMin S (setReflect S f) = setMin S f := by
  obtain ⟨v₀, hv₀, hfv₀⟩ := exists_eq_setMax hS f
  refine le_antisymm ?_ (le_setMin hS _ fun v hv ↦ ?_)
  · have hg : setReflect S f v₀ = setMin S f := by
      rw [setReflect_of_mem f hv₀, hfv₀]; have := setMin_le_setMax hS f; omega
    exact hg ▸ setMin_le _ hv₀
  · rw [setReflect_of_mem f hv]; have := setMin_le f hv; have := le_setMax f hv; omega

lemma setReflect_involutive [Finite V] (S : Set V) (f : V → ℕ) :
    setReflect S (setReflect S f) = f := by
  classical
  ext w; by_cases hw : w ∈ S
  · have hS : S.Nonempty := ⟨w, hw⟩
    rw [setReflect_of_mem _ hw, setReflect_setMax hS f, setReflect_setMin hS f,
      setReflect_of_mem _ hw]; have := setMin_le f hw; have := le_setMax f hw; omega
  · simp [setReflect, hw]

lemma setReflect_le_iff [Finite V] {S T : Set V} (hDisj : Disjoint S T)
    (hS : S.Nonempty) (hU : S ∪ T = Set.univ) (f : V → ℕ) (q : ℕ) :
    (∀ v, setReflect S f v ≤ q) ↔ (∀ v, f v ≤ q) := by
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · rcases (hU ▸ Set.mem_univ v : v ∈ S ∪ T) with hvS | hvT
    · obtain ⟨s₀, _, hgs₀⟩ := exists_eq_setMax hS (setReflect S f)
      exact (le_setMax f hvS).trans ((setReflect_setMax hS f).symm ▸ hgs₀ ▸ h s₀)
    · rw [← setReflect_of_notMem f (Set.disjoint_right.mp hDisj hvT)]; exact h v
  · by_cases hv : v ∈ S
    · rw [setReflect_of_mem f hv]; have := setMin_le f hv
      have := setMax_le hS f fun s _ ↦ h s; omega
    · rw [setReflect_of_notMem f hv]; exact h v

private lemma injective_iff_of_setOrdered_reflect {G : SimpleGraph V} {X Y : Set V}
    (hBip : IsBipartitePartition G X Y) {f g : V → ℕ}
    (hOrdF : IsSetOrdered X Y f) (hOrdG : IsSetOrdered X Y g)
    (heq : ∀ u v, (u ∈ X ∧ v ∈ X ∨ u ∈ Y ∧ v ∈ Y) → (g u = g v ↔ f u = f v)) :
    Function.Injective g ↔ Function.Injective f := by
  have hpt : ∀ u v, g u = g v ↔ f u = f v := fun u v ↦ by
    rcases hBip.mem_or_mem u with huX | huY <;> rcases hBip.mem_or_mem v with hvX | hvY
    · exact heq u v (Or.inl ⟨huX, hvX⟩)
    · have := hOrdF u huX v hvY; have := hOrdG u huX v hvY
      exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
    · have := hOrdF v hvX u huY; have := hOrdG v hvX u huY
      exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
    · exact heq u v (Or.inr ⟨huY, hvY⟩)
  exact ⟨fun hg u v huv ↦ hg ((hpt u v).mpr huv), fun hf u v huv ↦ hf ((hpt u v).mp huv)⟩

private lemma reflect_point_eq_iff [Finite V] {T : Set V} {f : V → ℕ} {u v : V}
    (hu : u ∈ T) (hv : v ∈ T) :
    setMax T f + setMin T f - f u = setMax T f + setMin T f - f v ↔ f u = f v := by
  have := setMin_le f hu; have := le_setMax f hu; have := setMin_le f hv; have := le_setMax f hv
  exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩

private lemma setReflect_injective_iff [Finite V] {G : SimpleGraph V} {S X Y : Set V}
    (hBip : IsBipartitePartition G X Y) (hS : S = X ∨ S = Y) {f : V → ℕ}
    (hOrdF : IsSetOrdered X Y f) (hOrdG : IsSetOrdered X Y (setReflect S f)) :
    Function.Injective (setReflect S f) ↔ Function.Injective f := by
  refine injective_iff_of_setOrdered_reflect hBip hOrdF hOrdG fun u v huv ↦ ?_
  rcases hS with rfl | rfl <;> rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · simpa [setReflect_of_mem f hu, setReflect_of_mem f hv] using reflect_point_eq_iff hu hv
  · rw [setReflect_of_notMem f (hBip.notMem_left_of_mem hu),
      setReflect_of_notMem f (hBip.notMem_left_of_mem hv)]
  · rw [setReflect_of_notMem f (hBip.notMem_right_of_mem hu),
      setReflect_of_notMem f (hBip.notMem_right_of_mem hv)]
  · simpa [setReflect_of_mem f hu, setReflect_of_mem f hv] using reflect_point_eq_iff hu hv

private lemma isSetOrdered_of_swap_reflect {X Y : Set V} {f : V → ℕ} (q : ℕ)
    (hle : ∀ v, f v ≤ q) (hOrd : IsSetOrdered Y X (fun v ↦ q - f v)) : IsSetOrdered X Y f :=
  fun x hx y hy ↦ by
    have hlt := hOrd y hy x hx; dsimp only at hlt; have := hle x; have := hle y; omega

/-- Every connected graph on a nontrivial vertex type has at least one edge. -/
lemma Connected.one_le_edgeSet_ncard [Finite V] {G : SimpleGraph V}
    [Nontrivial V] (hConn : G.Connected) : 1 ≤ G.edgeSet.ncard := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V; obtain ⟨w⟩ := hConn.preconnected u v
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ x _ h _ => exact (Set.ncard_pos G.edgeSet.toFinite).mpr ⟨s(u, x), h⟩

/-- Core structural lemma for set-ordered graceful labelings and colorings on graphs with `1 ≤ q`:
both bipartition parts are nonempty, `min f(X) = 0`, `max f(Y) = q`, and `min f(Y) = max f(X) + 1`.
-/
theorem setOrderedGracefulCore_extrema [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ}
    (hBip : IsBipartitePartition G X Y) (hle : ∀ v, f v ≤ G.edgeSet.ncard)
    (hzero : ∃ v, f v = 0)
    (hrange : Set.range (edgeDiffLabeling G f) = Set.Icc 1 G.edgeSet.ncard)
    (hOrd : IsSetOrdered X Y f) :
    X.Nonempty ∧ Y.Nonempty ∧ setMin X f = 0 ∧ setMax Y f = G.edgeSet.ncard ∧
      setMin Y f = setMax X f + 1 ∧ setMin Y f - setMax X f = 1 := by
  set q := G.edgeSet.ncard
  obtain ⟨e₀, he₀⟩ := (Set.ncard_pos G.edgeSet.toFinite).mp (by omega)
  induction e₀ using Sym2.inductionOn with | _ u₀ v₀ =>
  have ⟨hX, hY⟩ := hBip.nonempty_of_adj he₀
  have hminX : setMin X f = 0 := by
    obtain ⟨v₀, hv₀⟩ := hzero; rcases hBip.mem_or_mem v₀ with hvX | hvY
    · exact Nat.eq_zero_of_le_zero (hv₀ ▸ setMin_le f hvX)
    · exfalso; obtain ⟨x, hx⟩ := hX; have := hOrd x hx v₀ hvY; omega
  have hmaxY : setMax Y f = q := by
    obtain ⟨⟨e, he⟩, hqe⟩ : q ∈ Set.range (edgeDiffLabeling G f) := hrange ▸ ⟨hq, le_rfl⟩
    induction e using Sym2.inductionOn with | _ u v =>
    have hadj : G.Adj u v := he; change Int.natAbs ((f u : ℤ) - f v) = q at hqe
    rcases hBip.bipartite.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨huY, hvX⟩
    · have := hOrd u hu v hv; have := hle v; have hfy : f v = q := by omega
      exact le_antisymm (setMax_le hY f fun y _ ↦ hle y) (hfy ▸ le_setMax f hv)
    · have := hOrd v hvX u huY; have := hle u; have hfu : f u = q := by omega
      exact le_antisymm (setMax_le hY f fun y _ ↦ hle y) (hfu ▸ le_setMax f huY)
  have hgap : setMin Y f = setMax X f + 1 := by
    obtain ⟨⟨e, he⟩, h1e⟩ : 1 ∈ Set.range (edgeDiffLabeling G f) := hrange ▸ ⟨le_rfl, hq⟩
    induction e using Sym2.inductionOn with | _ u v =>
    have hadj : G.Adj u v := he; change Int.natAbs ((f u : ℤ) - f v) = 1 at h1e
    have := (isSetOrdered_iff_setMax_lt_setMin hX hY f).mp hOrd
    rcases hBip.bipartite.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨huY, hvX⟩
    · have := hOrd u hu v hv; have := le_setMax f hu; have := setMin_le f hv; omega
    · have := hOrd v hvX u huY; have := le_setMax f hvX; have := setMin_le f huY; omega
  exact ⟨hX, hY, hminX, hmaxY, hgap, by omega⟩

/-- Structural extrema for a set-ordered graceful labeling with `1 ≤ q`. -/
theorem IsSetOrderedGracefulLabeling.extrema [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ}
    (hf : IsSetOrderedGracefulLabeling G X Y f) :
    X.Nonempty ∧ Y.Nonempty ∧ setMin X f = 0 ∧ setMax Y f = G.edgeSet.ncard ∧
      setMin Y f = setMax X f + 1 ∧ setMin Y f - setMax X f = 1 :=
  setOrderedGracefulCore_extrema hq hf.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2 hf.2.2

/-- Structural extrema for a set-ordered graceful coloring with `1 ≤ q`. -/
theorem IsSetOrderedGracefulColoring.extrema [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ}
    (hf : IsSetOrderedGracefulColoring G X Y f) :
    X.Nonempty ∧ Y.Nonempty ∧ setMin X f = 0 ∧ setMax Y f = G.edgeSet.ncard ∧
      setMin Y f = setMax X f + 1 ∧ setMin Y f - setMax X f = 1 :=
  setOrderedGracefulCore_extrema hq hf.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2 hf.2.2

private lemma exists_adj_of_connected [Finite V] {G : SimpleGraph V}
    (hConn : G.Connected) (hq : 1 ≤ G.edgeSet.ncard) (v : V) : ∃ w : V, G.Adj v w := by
  obtain ⟨e, he⟩ := (Set.ncard_pos G.edgeSet.toFinite).mp (by omega)
  induction e using Sym2.inductionOn with | _ a b =>
  by_cases hva : v = a
  · exact ⟨b, hva ▸ he⟩
  · obtain ⟨w⟩ := hConn.preconnected v a
    cases w with | nil => exact absurd rfl hva | @cons _ x _ h _ => exact ⟨x, h⟩

private lemma edge_range_Icc_sum_eq [Finite V] {G : SimpleGraph V}
    (g : G.EdgeLabeling ℕ) (hrange : Set.range g = Set.Icc 1 G.edgeSet.ncard) :
    let _ := Fintype.ofFinite V; let _ := Classical.decEq V; let _ := Classical.decRel G.Adj
    ∑ e : G.edgeSet, g e = ∑ k ∈ Finset.Icc 1 G.edgeSet.ncard, k := by
  classical
  let _ := Fintype.ofFinite V; set q := G.edgeSet.ncard; let gFun : G.edgeSet → ℕ := g
  have hcard : Fintype.card G.edgeSet = q := by
    rw [← edgeFinset_card, ← edgeSet_ncard_eq_card_edgeFinset]
  have himg : Finset.univ.image gFun = Finset.Icc 1 q := by
    ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
    have hmem : k ∈ Set.range gFun ↔ k ∈ Set.Icc 1 q := by rw [← hrange]
    simpa [Set.mem_range, Set.mem_Icc] using hmem
  have hinj : Set.InjOn gFun (Finset.univ : Finset G.edgeSet) := by
    rw [← Finset.card_image_iff, himg, Nat.card_Icc, Finset.card_univ, hcard]; omega
  refine Finset.sum_bij (fun e _ ↦ gFun e) (fun e _ ↦ himg ▸ Finset.mem_image_of_mem _ (by simp))
    (fun _ _ _ _ h ↦ hinj (by simp) (by simp) h) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  rw [← himg] at hk; obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hk; exact ⟨e, Finset.mem_univ e, rfl⟩

private lemma setOrderedGracefulCore_of_dual {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ}
    (hBip : IsBipartitePartition G Y X) (hle : ∀ v, f v ≤ G.edgeSet.ncard)
    (hrange : Set.range (edgeDiffLabeling G f) = Set.Icc 1 G.edgeSet.ncard)
    (hOrd : IsSetOrdered X Y f) :
    IsBipartitePartition G X Y ∧ (∀ v, f v ≤ G.edgeSet.ncard) ∧
      (∃ v, f v = 0) ∧ Set.range (edgeDiffLabeling G f) = Set.Icc 1 G.edgeSet.ncard ∧
      IsSetOrdered X Y f := by
  set q := G.edgeSet.ncard
  obtain ⟨⟨e, he⟩, hqe⟩ : q ∈ Set.range (edgeDiffLabeling G f) := hrange ▸ ⟨hq, le_rfl⟩
  induction e using Sym2.inductionOn with | _ u v =>
  have hadj : G.Adj u v := he; change Int.natAbs ((f u : ℤ) - f v) = q at hqe
  refine ⟨hBip.symm, hle, ?_, hrange, hOrd⟩
  rcases hBip.bipartite.mem_of_adj hadj with ⟨huY, hvX⟩ | ⟨huX, hvY⟩
  · have := hOrd v hvX u huY; have := hle u; exact ⟨v, by omega⟩
  · have := hOrd u huX v hvY; have := hle v; exact ⟨u, by omega⟩

private lemma range_q_add_one_sub_edgeDiff {G : SimpleGraph V} {f : V → ℕ} {q : ℕ}
    (hrange : Set.range (edgeDiffLabeling G f) = Set.Icc 1 q) :
    Set.range (EdgeLabeling.mk (fun x y _ ↦ q + 1 - Int.natAbs ((f x : ℤ) - f y))
      (fun _ _ _ ↦ by rw [← Int.natAbs_neg, neg_sub]) : G.EdgeLabeling ℕ) = Set.Icc 1 q := by
  ext k; simp only [Set.mem_Icc]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨e, he⟩, rfl⟩; induction e using Sym2.inductionOn with | _ u v =>
    have hadj : G.Adj u v := he
    have hmem : (edgeDiffLabeling G f).get u v hadj ∈ Set.Icc 1 q :=
      hrange ▸ ⟨⟨s(u, v), hadj⟩, rfl⟩
    change q + 1 - Int.natAbs ((f u : ℤ) - f v) ∈ Set.Icc 1 q
    rw [edgeDiffLabeling_get] at hmem; rcases hmem with ⟨_, _⟩; simp only [Set.mem_Icc]; omega
  · rintro ⟨hk1, hkq⟩
    obtain ⟨⟨e, he⟩, hfe⟩ : q + 1 - k ∈ Set.range (edgeDiffLabeling G f) :=
      hrange ▸ ⟨by omega, by omega⟩
    induction e using Sym2.inductionOn with | _ u v =>
    refine ⟨⟨s(u, v), he⟩, ?_⟩
    change Int.natAbs ((f u : ℤ) - f v) = q + 1 - k at hfe
    change q + 1 - Int.natAbs ((f u : ℤ) - f v) = k; rw [hfe]; omega

end SetExtrema

/-! ### 2. Set-Dual-1 and Set-Dual Theorem 1 -/

section SetDual1

variable {V : Type*}

/-- Vertex component `f_{dual}(w) = q - f(w)` of the total set-dual transformation. -/
def setDualVertex (q : ℕ) (f : V → ℕ) (w : V) : ℕ := q - f w

lemma setDualVertex_def (q : ℕ) (f : V → ℕ) (w : V) : setDualVertex q f w = q - f w := rfl

@[simp, grind =] lemma setDualVertex_apply (q : ℕ) (f : V → ℕ) (w : V) :
    setDualVertex q f w = q - f w := rfl

lemma setDualVertex_involutive {q : ℕ} {f : V → ℕ} (hle : ∀ v, f v ≤ q) :
    setDualVertex q (setDualVertex q f) = f := by
  ext v; have := hle v; simp only [setDualVertex_apply]; omega

/-- Total set-dual labeling/coloring `f_{dual}` with `f_{dual}(w) = q - f(w)` and
induced edge difference `|f_{dual}(x) - f_{dual}(y)|`. -/
noncomputable def setDualColoring (G : SimpleGraph V) (f : V → ℕ) : TotalColoring G :=
  TotalColoring.ofVertex G (setDualVertex G.edgeSet.ncard f)

@[simp, grind =] lemma setDualColoring_vertex (G : SimpleGraph V) (f : V → ℕ) (w : V) :
    (setDualColoring G f).vertex w = G.edgeSet.ncard - f w := rfl

@[simp, grind =] lemma setDualColoring_edgeVal (G : SimpleGraph V) (f : V → ℕ) (x y : V)
    (h : G.Adj x y) : (setDualColoring G f).edgeVal x y h =
      Int.natAbs (((G.edgeSet.ncard - f x : ℕ) : ℤ) - (G.edgeSet.ncard - f y : ℕ)) := rfl

/-- Star total set-dual coloring `f^*_{dual}` with `f^*_{dual}(w) = q - f(w)` on vertices
and `f^*_{dual}(xy) = q + 1 - |f(x) - f(y)|` on edges. -/
noncomputable def setDualStarColoring (G : SimpleGraph V) (f : V → ℕ) : TotalColoring G :=
  TotalColoring.mk' (setDualVertex G.edgeSet.ncard f)
    (fun x y _ ↦ G.edgeSet.ncard + 1 - Int.natAbs ((f x : ℤ) - f y))
    (fun _ _ _ ↦ by rw [← Int.natAbs_neg, neg_sub])

@[simp, grind =] lemma setDualStarColoring_vertex (G : SimpleGraph V) (f : V → ℕ) (w : V) :
    (setDualStarColoring G f).vertex w = G.edgeSet.ncard - f w := rfl

@[simp, grind =] lemma setDualStarColoring_edgeVal (G : SimpleGraph V) (f : V → ℕ) (x y : V)
    (h : G.Adj x y) : (setDualStarColoring G f).edgeVal x y h =
      G.edgeSet.ncard + 1 - Int.natAbs ((f x : ℤ) - f y) := rfl

private lemma setDual_edgeDiff_eq {q : ℕ} (G : SimpleGraph V) {f : V → ℕ} (hle : ∀ v, f v ≤ q) :
    edgeDiffLabeling G (setDualVertex q f) = edgeDiffLabeling G f := by
  ext x y h; simp only [edgeDiffLabeling_get, setDualVertex_apply]
  have := hle x; have := hle y; omega

private lemma setDual_forward_spec [Finite V] {G : SimpleGraph V}
    {X Y : Set V} {f : V → ℕ} (hBip : IsBipartitePartition G X Y)
    (hle : ∀ v, f v ≤ G.edgeSet.ncard) (hzero : ∃ v, f v = 0)
    (hrange : Set.range (edgeDiffLabeling G f) = Set.Icc 1 G.edgeSet.ncard)
    (hOrd : IsSetOrdered X Y f) :
    IsBipartitePartition G Y X ∧ (∀ v, setDualVertex G.edgeSet.ncard f v ≤ G.edgeSet.ncard) ∧
      (∃ v, setDualVertex G.edgeSet.ncard f v = 0) ∧
      Set.range (edgeDiffLabeling G (setDualVertex G.edgeSet.ncard f)) = Set.Icc 1 G.edgeSet.ncard ∧
      IsSetOrdered Y X (setDualVertex G.edgeSet.ncard f) := by
  set q := G.edgeSet.ncard
  refine ⟨hBip.symm, fun _ ↦ Nat.sub_le _ _, ?_, setDual_edgeDiff_eq G hle ▸ hrange, ?_⟩
  · by_cases hq0 : q = 0
    · obtain ⟨v, _⟩ := hzero; exact ⟨v, by simp [setDualVertex_apply, hq0]⟩
    · obtain ⟨_, hY, _, hmaxY, _, _⟩ :=
        setOrderedGracefulCore_extrema (Nat.one_le_iff_ne_zero.mpr hq0) hBip hle hzero hrange hOrd
      obtain ⟨y, _, hfy⟩ := exists_eq_setMax hY f
      exact ⟨y, by simp [setDualVertex_apply, hfy, hmaxY, q]⟩
  · intro y hy x hx; have := hOrd x hx y hy; have := hle y; simp only [setDualVertex_apply]; omega

private lemma setDualStar_forward_spec [Finite V] {G : SimpleGraph V}
    {X Y : Set V} {f : V → ℕ} (hBip : IsBipartitePartition G X Y)
    (hle : ∀ v, f v ≤ G.edgeSet.ncard) (hzero : ∃ v, f v = 0)
    (hrange : Set.range (edgeDiffLabeling G f) = Set.Icc 1 G.edgeSet.ncard)
    (hOrd : IsSetOrdered X Y f) :
    IsBipartitePartition G Y X ∧
      IsWMagicTotalSpec .edgeDifference G (setDualStarColoring G f) (G.edgeSet.ncard + 1) ∧
      IsSetOrdered Y X (setDualStarColoring G f).vertex := by
  set q := G.edgeSet.ncard; have h1 := setDual_forward_spec hBip hle hzero hrange hOrd
  refine ⟨h1.1, ⟨fun _ ↦ Nat.sub_le _ _, range_q_add_one_sub_edgeDiff hrange, fun u v huv ↦ ?_⟩,
    h1.2.2.2.2⟩
  have hmem : (edgeDiffLabeling G f).get u v huv ∈ Set.Icc 1 q := hrange ▸ ⟨⟨s(u, v), huv⟩, rfl⟩
  have := hle u; have := hle v; simp only [edgeDiffLabeling_get, Set.mem_Icc] at hmem
  simp only [wMagicEq_edgeDifference, setDualStarColoring_vertex, setDualStarColoring_edgeVal]
  exact ⟨by omega, by omega⟩

/-- Forward direction of `Set-Dual-1` for `f_{dual}`. -/
theorem IsSetOrderedGracefulLabeling.setDual [Finite V] {G : SimpleGraph V}
    {X Y : Set V} {f : V → ℕ} (hf : IsSetOrderedGracefulLabeling G X Y f) :
    IsSetOrderedGracefulLabeling G Y X (setDualVertex G.edgeSet.ncard f) :=
  have hs := setDual_forward_spec hf.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2 hf.2.2
  ⟨hs.1, ⟨fun u v huv ↦ by
    have := hf.2.1.2.1 u; have := hf.2.1.2.1 v; simp at huv; exact hf.2.1.1 (by omega),
    hs.2.1, hs.2.2.1, hs.2.2.2.1⟩, hs.2.2.2.2⟩

/-- Forward direction of `Set-Dual-1` for `f^*_{dual}` with magic constant `q + 1`. -/
theorem IsSetOrderedGracefulLabeling.setDualStar [Finite V] {G : SimpleGraph V}
    {X Y : Set V} {f : V → ℕ} (hf : IsSetOrderedGracefulLabeling G X Y f) :
    IsSetOrderedWMagicTotalLabeling .edgeDifference G Y X
      (setDualStarColoring G f) (G.edgeSet.ncard + 1) :=
  have hs := setDualStar_forward_spec hf.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2 hf.2.2
  ⟨hs.1, ⟨hs.2.1, fun u v huv ↦ by
    have := hf.2.1.2.1 u; have := hf.2.1.2.1 v; simp at huv; exact hf.2.1.1 (by omega)⟩, hs.2.2⟩

/-- Set-Dual Theorem 1 (`Set-Dual-1`): `f` is a set-ordered graceful labeling with respect to
`(X, Y)` if and only if `f_{dual}` is a set-ordered graceful labeling with respect to `(Y, X)` and
`f^*_{dual}` is a set-ordered edge-difference total labeling with respect to `(Y, X)`. -/
theorem setDualTheorem_one [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ} :
    IsSetOrderedGracefulLabeling G X Y f ↔
      IsSetOrderedGracefulLabeling G Y X (setDualVertex G.edgeSet.ncard f) ∧
        ∃ k, IsSetOrderedWMagicTotalLabeling .edgeDifference
          G Y X (setDualStarColoring G f) k := by
  classical
  set q := G.edgeSet.ncard; refine ⟨fun hf ↦ ⟨hf.setDual, q + 1, hf.setDualStar⟩, ?_⟩
  rintro ⟨hdual, _, hstar⟩
  obtain ⟨⟨e, he⟩, hqe⟩ : q ∈ Set.range (edgeDiffLabeling G (setDualVertex q f)) :=
    hdual.2.1.2.2.2 ▸ ⟨hq, le_rfl⟩
  induction e using Sym2.inductionOn with | _ u v =>
  have hadj : G.Adj u v := he
  change Int.natAbs (((q - f u : ℕ) : ℤ) - (q - f v : ℕ)) = q at hqe
  have hpair : ∀ {a b : V}, a ∈ Y → b ∈ X → G.Adj a b →
      Int.natAbs (((q - f a : ℕ) : ℤ) - (q - f b : ℕ)) = q →
      ∃ y₁ : V, (∀ w ≠ y₁, f w < q) ∧ ∃ x₁ : V, G.Adj y₁ x₁ ∧ f x₁ = 0 := by
    intro a b ha hb hab hqab
    have := hdual.2.2 a ha b hb; have := hdual.2.1.2.1 b
    simp only [setDualVertex_apply] at *; have hda0 : q - f a = 0 := by omega
    refine ⟨a, fun w hw ↦ ?_, b, hab, by omega⟩
    have hne : setDualVertex q f w ≠ setDualVertex q f a := fun h ↦ hw (hdual.2.1.1 h)
    simp only [setDualVertex_apply, hda0] at hne; omega
  obtain ⟨y₁, hltq, x₁, hadj₁, hfx₁⟩ :
      ∃ y₁ : V, (∀ w ≠ y₁, f w < q) ∧ ∃ x₁ : V, G.Adj y₁ x₁ ∧ f x₁ = 0 := by
    rcases hdual.1.bipartite.mem_of_adj hadj with ⟨huY, hvX⟩ | ⟨huX, hvY⟩
    · exact hpair huY hvX hadj hqe
    · exact hpair hvY huX hadj.symm (by rw [← Int.natAbs_neg, neg_sub]; exact hqe)
  have hstar_edge : (setDualStarColoring G f).edgeVal y₁ x₁ hadj₁ ∈ Set.Icc 1 q :=
    hstar.2.1.1.2.1 ▸ ⟨⟨s(y₁, x₁), hadj₁⟩, rfl⟩
  have hfy₁_le : f y₁ ≤ q := by
    simp only [setDualStarColoring_edgeVal, Set.mem_Icc, hfx₁] at hstar_edge; omega
  have hle : ∀ w, f w ≤ q := fun w ↦ if hw : w = y₁ then hw ▸ hfy₁_le else (hltq w hw).le
  have hcore := setOrderedGracefulCore_of_dual hq hdual.1 hle
    (setDual_edgeDiff_eq G hle ▸ hdual.2.1.2.2.2) (isSetOrdered_of_swap_reflect q hle hdual.2.2)
  exact ⟨hcore.1, ⟨fun a b hab ↦ hdual.2.1.1 (by simp [hab]),
    hcore.2.1, hcore.2.2.1, hcore.2.2.2.1⟩, hcore.2.2.2.2⟩

/-- Forward direction of `Set-Dual-1` for set-ordered graceful colorings (`f_{dual}`). -/
theorem IsSetOrderedGracefulColoring.setDual [Finite V] {G : SimpleGraph V}
    {X Y : Set V} {f : V → ℕ} (hf : IsSetOrderedGracefulColoring G X Y f) :
    IsSetOrderedGracefulColoring G Y X (setDualVertex G.edgeSet.ncard f) :=
  have hs := setDual_forward_spec hf.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2 hf.2.2
  ⟨hs.1, ⟨fun h ↦ hf.2.1.1 fun _ _ hab ↦ h (by simp [hab]), hs.2.1, hs.2.2.1, hs.2.2.2.1⟩,
    hs.2.2.2.2⟩

/-- Forward direction of `Set-Dual-1` for set-ordered graceful colorings (`f^*_{dual}`). -/
theorem IsSetOrderedGracefulColoring.setDualStar [Finite V] {G : SimpleGraph V}
    {X Y : Set V} {f : V → ℕ} (hf : IsSetOrderedGracefulColoring G X Y f) :
    IsSetDualColoring .edgeDifference G Y X (setDualStarColoring G f) (G.edgeSet.ncard + 1) :=
  have hs := setDualStar_forward_spec hf.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2 hf.2.2
  ⟨hs.1, hs.2.1, hs.2.2, fun h ↦ hf.2.1.1 fun _ _ hab ↦ h (by simp [hab])⟩

/-- Set-Dual Theorem 1 for set-ordered graceful colorings on a connected bipartite graph. -/
theorem setDualTheorem_one_coloring [Finite V] {G : SimpleGraph V}
    (hConn : G.Connected) (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ} :
    IsSetOrderedGracefulColoring G X Y f ↔
      IsSetOrderedGracefulColoring G Y X (setDualVertex G.edgeSet.ncard f) ∧
        ∃ k, IsSetDualColoring .edgeDifference G Y X (setDualStarColoring G f) k := by
  set q := G.edgeSet.ncard; refine ⟨fun hf ↦ ⟨hf.setDual, q + 1, hf.setDualStar⟩, ?_⟩
  rintro ⟨hdual, _, hstar⟩
  have hBip : IsBipartitePartition G X Y := hdual.1.symm
  obtain ⟨e₀, he₀⟩ := (Set.ncard_pos G.edgeSet.toFinite).mp (by omega)
  induction e₀ using Sym2.inductionOn with | _ u₀ v₀ =>
  have ⟨_, hY⟩ := hBip.nonempty_of_adj he₀
  have hxlt : ∀ x ∈ X, f x < q := fun x hx ↦ by
    obtain ⟨y, hy⟩ := hY; have := hdual.2.2 y hy x hx; simp only [setDualVertex_apply] at *; omega
  have hedge_rel : ∀ u v (hadj : G.Adj u v), Int.natAbs ((f u : ℤ) - f v) ∈ Set.Icc 1 q ∧
      edgeDiffLabeling G (setDualVertex q f) ⟨s(u, v), hadj⟩ ≤
        edgeDiffLabeling G f ⟨s(u, v), hadj⟩ := fun u v hadj ↦ by
    have hmem : (setDualStarColoring G f).edgeVal u v hadj ∈ Set.Icc 1 q :=
      hstar.2.1.2.1 ▸ ⟨⟨s(u, v), hadj⟩, rfl⟩
    simp only [setDualStarColoring_edgeVal, Set.mem_Icc] at hmem; refine ⟨⟨by omega, by omega⟩, ?_⟩
    change Int.natAbs (((q - f u : ℕ) : ℤ) - (q - f v : ℕ)) ≤ Int.natAbs ((f u : ℤ) - f v)
    rcases hBip.bipartite.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have := hxlt u hu; have := hdual.2.2 v hv u hu; simp only [setDualVertex_apply] at *; omega
    · have := hxlt v hv; have := hdual.2.2 u hu v hv; simp only [setDualVertex_apply] at *; omega
  have hrange_f : Set.range (edgeDiffLabeling G f) = Set.Icc 1 q := by
    ext m; simp only [Set.mem_Icc]; refine ⟨?_, ?_⟩
    · rintro ⟨⟨e, he⟩, rfl⟩; induction e using Sym2.inductionOn with | _ u v =>
      exact (hedge_rel u v he).1
    · rintro ⟨hm1, hmq⟩
      obtain ⟨⟨e, he⟩, hfe⟩ : q + 1 - m ∈ Set.range (setDualStarColoring G f).edge :=
        hstar.2.1.2.1 ▸ ⟨by omega, by omega⟩
      induction e using Sym2.inductionOn with | _ u v =>
      have := (hedge_rel u v he).1; change q + 1 - Int.natAbs ((f u : ℤ) - f v) = q + 1 - m at hfe
      exact ⟨⟨s(u, v), he⟩, by change Int.natAbs ((f u : ℤ) - f v) = m; omega⟩
  have heq_edges : ∀ e : G.edgeSet,
      edgeDiffLabeling G (setDualVertex q f) e = edgeDiffLabeling G f e := by
    classical
    let _ := Fintype.ofFinite V
    have hsum :=
      (edge_range_Icc_sum_eq _ hdual.2.1.2.2.2).trans (edge_range_Icc_sum_eq _ hrange_f).symm
    have hle_e : ∀ e ∈ (Finset.univ : Finset G.edgeSet),
        (edgeDiffLabeling G (setDualVertex q f) : G.edgeSet → ℕ) e ≤
          (edgeDiffLabeling G f : G.edgeSet → ℕ) e := fun ⟨e, he⟩ _ ↦ by
      induction e using Sym2.inductionOn with | _ u v => exact (hedge_rel u v he).2
    exact fun e ↦ (Finset.sum_eq_sum_iff_of_le hle_e).mp hsum e (Finset.mem_univ e)
  have hle : ∀ w, f w ≤ q := fun w ↦ by
    rcases hBip.mem_or_mem w with hwX | hwY
    · exact (hxlt w hwX).le
    · obtain ⟨u, hadj⟩ := exists_adj_of_connected hConn hq w
      have := hxlt u (hBip.bipartite.symm.mem_of_mem_adj hwY hadj)
      have := hdual.2.2 w hwY u (hBip.bipartite.symm.mem_of_mem_adj hwY hadj)
      have heq := heq_edges ⟨s(w, u), hadj⟩
      change Int.natAbs (((q - f w : ℕ) : ℤ) - (q - f u : ℕ)) = Int.natAbs ((f w : ℤ) - f u) at heq
      simp only [setDualVertex_apply] at *; omega
  have hninj : ¬ Function.Injective f := fun hinj ↦ hdual.2.1.1 fun a b hab ↦ by
    have := hle a; have := hle b; simp only [setDualVertex_apply] at hab; exact hinj (by omega)
  have hcore := setOrderedGracefulCore_of_dual hq hdual.1 hle hrange_f
    (isSetOrdered_of_swap_reflect q hle hdual.2.2)
  exact ⟨hcore.1, ⟨hninj, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1⟩, hcore.2.2.2.2⟩

end SetDual1

/-! ### 3. Problem 3 (Trees vs. `K_{2,3}`) -/

section Problem3

variable {V : Type*}

/-- On every finite tree admitting a graceful labeling `f`, `Set.range f = Set.Icc 0 q`. -/
theorem range_eq_Icc_of_isTree [Finite V] {G : SimpleGraph V}
    (hTree : G.IsTree) {f : V → ℕ} (hf : IsGracefulLabeling G f) :
    Set.range f = Set.Icc 0 G.edgeSet.ncard := by
  classical
  let _ := Fintype.ofFinite V; set q := G.edgeSet.ncard
  have hcardE : q + 1 = Fintype.card V := by
    have := edgeSet_ncard_eq_card_edgeFinset G; have := hTree.card_edgeFinset; omega
  have hsub : Finset.univ.image f ⊆ Finset.Icc 0 q := fun k hk ↦ by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hk; exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, hf.2.1 v⟩
  have hcard_eq : (Finset.Icc 0 q).card ≤ (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ hf.1, Nat.card_Icc, Finset.card_univ, hcardE]; omega
  simpa [Finset.ext_iff, Set.ext_iff] using Finset.eq_of_subset_of_card_le hsub hcard_eq

/-- Problem 3 has a positive answer for every finite tree. -/
theorem range_union_setDualVertex_eq_Icc_of_isTree [Finite V] {G : SimpleGraph V}
    (hTree : G.IsTree) {f : V → ℕ} (hf : IsGracefulLabeling G f) :
    Set.range f ∪ Set.range (setDualVertex G.edgeSet.ncard f) = Set.Icc 0 G.edgeSet.ncard := by
  have hrf := range_eq_Icc_of_isTree hTree hf
  exact Set.Subset.antisymm (Set.union_subset (hrf ▸ Set.Subset.rfl)
    (fun k ⟨_, hk⟩ ↦ hk ▸ ⟨Nat.zero_le _, Nat.sub_le _ _⟩)) (hrf ▸ Set.subset_union_left)

/-- Problem 3 has a positive answer for every finite tree admitting a set-ordered graceful
labeling. -/
theorem IsSetOrderedGracefulLabeling.range_union_setDualVertex_eq_Icc
    [Finite V] {G : SimpleGraph V} (hTree : G.IsTree) {X Y : Set V} {f : V → ℕ}
    (hf : IsSetOrderedGracefulLabeling G X Y f) :
    Set.range f ∪ Set.range (setDualVertex G.edgeSet.ncard f) = Set.Icc 0 G.edgeSet.ncard :=
  range_union_setDualVertex_eq_Icc_of_isTree hTree hf.2.1

/-- Canonical left part of `completeBipartiteGraph (Fin 2) (Fin 3)`. -/
def k23X : Set (Fin 2 ⊕ Fin 3) := Set.range Sum.inl

/-- Canonical right part of `completeBipartiteGraph (Fin 2) (Fin 3)`. -/
def k23Y : Set (Fin 2 ⊕ Fin 3) := Set.range Sum.inr

/-- Concrete set-ordered graceful labeling on `K_{2,3}` with `X ↦ {0, 1}` and `Y ↦ {2, 4, 6}`,
omitting `3` from `range f ∪ range (setDualVertex 6 f)`. -/
def k23Labeling : Fin 2 ⊕ Fin 3 → ℕ
  | Sum.inl 0 => 0 | Sum.inl 1 => 1
  | Sum.inr 0 => 2 | Sum.inr 1 => 4 | Sum.inr 2 => 6

lemma k23_connected : (completeBipartiteGraph (Fin 2) (Fin 3)).Connected where
  preconnected u v := by
    rcases u with i | j <;> rcases v with i' | j'
    · exact Walk.reachable (@Walk.cons _ _ _ (Sum.inr 0) _ (by simp) (.cons (by simp) .nil))
    · exact Walk.reachable (.cons (by simp) .nil)
    · exact Walk.reachable (.cons (by simp) .nil)
    · exact Walk.reachable (@Walk.cons _ _ _ (Sum.inl 0) _ (by simp) (.cons (by simp) .nil))
  nonempty := ⟨Sum.inl 0⟩

lemma k23_isBipartitePartition :
    IsBipartitePartition (completeBipartiteGraph (Fin 2) (Fin 3)) k23X k23Y where
  bipartite :=
    { disjoint := Set.disjoint_left.mpr fun _ ⟨_, ha⟩ ⟨_, hb⟩ ↦ by subst ha; cases hb
      mem_of_adj := fun u v huv ↦ by
        rcases u with i | j <;> rcases v with i' | j'
        · simp at huv
        · exact Or.inl ⟨⟨i, rfl⟩, ⟨j', rfl⟩⟩
        · exact Or.inr ⟨⟨j, rfl⟩, ⟨i', rfl⟩⟩
        · simp at huv }
  union_univ := by ext v; rcases v with i | j <;> simp [k23X, k23Y]

lemma k23_edgeSet_ncard : (completeBipartiteGraph (Fin 2) (Fin 3)).edgeSet.ncard = 6 := by
  classical
  rw [edgeSet_ncard_eq_card_edgeFinset]
  have hcard : (completeBipartiteGraph (Fin 2) (Fin 3)).edgeFinset.card =
      (Finset.univ : Finset (Fin 2 × Fin 3)).card := by
    refine (Finset.card_bij (fun e _ ↦ s(Sum.inl e.1, Sum.inr e.2)) ?_ ?_ ?_).symm
    · intro ab _; simp
    · rintro ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, _⟩ | ⟨h1, _⟩ <;> simp_all
    · intro e he; induction e using Sym2.inductionOn with | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet, completeBipartiteGraph_adj] at he
      rcases u with i | j <;> rcases v with i' | j' <;> simp at he
      · exact ⟨(i, j'), Finset.mem_univ _, rfl⟩
      · exact ⟨(i', j), Finset.mem_univ _, Sym2.eq_swap⟩
  rw [hcard]; decide

/-- Concrete set-ordered graceful labeling witness on `K_{2,3}`. -/
theorem k23_setOrderedGracefulLabeling :
    IsSetOrderedGracefulLabeling (completeBipartiteGraph (Fin 2) (Fin 3))
      k23X k23Y k23Labeling := by
  refine ⟨k23_isBipartitePartition, ⟨by decide, fun v ↦ ?_, ⟨Sum.inl 0, rfl⟩, ?_⟩, ?_⟩
  · rw [k23_edgeSet_ncard]; revert v; decide
  · rw [k23_edgeSet_ncard]; ext n; simp only [Set.mem_Icc]; refine ⟨?_, ?_⟩
    · rintro ⟨⟨e, he⟩, rfl⟩; induction e using Sym2.inductionOn with | _ u v =>
      have hadj : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj u v := he
      change (edgeDiffLabeling (completeBipartiteGraph (Fin 2) (Fin 3)) k23Labeling).get
        u v hadj ∈ Set.Icc 1 6
      rw [edgeDiffLabeling_get]; rcases u with i | j <;> rcases v with i' | j'
      · simp at hadj
      · fin_cases i <;> fin_cases j' <;> decide
      · fin_cases j <;> fin_cases i' <;> decide
      · simp at hadj
    · rintro ⟨hn1, hn6⟩
      have hex : ∃ i : Fin 2, ∃ j : Fin 3,
          Int.natAbs ((k23Labeling (Sum.inl i) : ℤ) - k23Labeling (Sum.inr j)) = n := by
        interval_cases n <;> decide
      obtain ⟨i, j, hij⟩ := hex; exact ⟨⟨s(Sum.inl i, Sum.inr j), by simp⟩, hij⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; revert i j; decide

/-- `3` is omitted from `range k23Labeling ∪ range (setDualVertex 6 k23Labeling)`. -/
theorem three_notMem_k23_union :
    3 ∉ Set.range k23Labeling ∪ Set.range (setDualVertex 6 k23Labeling) := by
  rintro (⟨v, hv⟩ | ⟨v, hv⟩) <;> revert v hv <;> decide

/-- Problem 3 has a negative answer in general for connected bipartite graphs, witnessed by
`K_{2,3}`. -/
theorem problem_three_counterexample :
    ∃ (G : SimpleGraph (Fin 2 ⊕ Fin 3)) (X Y : Set (Fin 2 ⊕ Fin 3)) (f : Fin 2 ⊕ Fin 3 → ℕ),
      G.Connected ∧ 1 ≤ G.edgeSet.ncard ∧ IsSetOrderedGracefulLabeling G X Y f ∧
        Set.range f ∪ Set.range (setDualVertex G.edgeSet.ncard f) ≠ Set.Icc 0 G.edgeSet.ncard :=
  ⟨completeBipartiteGraph (Fin 2) (Fin 3), k23X, k23Y, k23Labeling, k23_connected,
    by rw [k23_edgeSet_ncard]; decide, k23_setOrderedGracefulLabeling, fun heq ↦ by
      rw [k23_edgeSet_ncard] at heq; exact three_notMem_k23_union (heq ▸ ⟨by omega, by omega⟩)⟩

end Problem3

/-! ### 4. Set-Dual-2 (`g_{setXY}`, `g^*_{setXY}`, `\alpha_{set}`) and Set-Dual Theorem 2 -/

section SetDual2

variable {V : Type*}

/-- Vertex component `g_{setXY}` of the `XY`-set-dual transformation: reflection within
`[min f(X), max f(X)]` on `X` and within `[min f(Y), max f(Y)]` on `Y`. -/
noncomputable def xySetDualVertex [Finite V] (X Y : Set V) (f : V → ℕ) (w : V) : ℕ :=
  let _ := Classical.propDecidable
  if w ∈ X then setMax X f + setMin X f - f w
  else if w ∈ Y then setMax Y f + setMin Y f - f w
  else f w

private lemma xySetDualVertex_eq_setReflect_comp [Finite V] {X Y : Set V}
    (hDisj : Disjoint X Y) (f : V → ℕ) :
    xySetDualVertex X Y f = setReflect X (setReflect Y f) := by
  classical
  have hmax := setMax_congr (f := setReflect Y f) (g := f) fun x hx ↦
    setReflect_of_notMem f (Set.disjoint_left.mp hDisj hx)
  have hmin := setMin_congr (f := setReflect Y f) (g := f) fun x hx ↦
    setReflect_of_notMem f (Set.disjoint_left.mp hDisj hx)
  ext w; by_cases hwX : w ∈ X
  · rw [setReflect_of_mem _ hwX, hmax, hmin,
      setReflect_of_notMem f (Set.disjoint_left.mp hDisj hwX)]
    simp [xySetDualVertex, hwX]
  · rw [setReflect_of_notMem _ hwX]; by_cases hwY : w ∈ Y
    · rw [setReflect_of_mem f hwY]; simp [xySetDualVertex, hwX, hwY]
    · rw [setReflect_of_notMem f hwY]; simp [xySetDualVertex, hwX, hwY]

lemma xySetDualVertex_of_mem_left [Finite V] {X Y : Set V} (f : V → ℕ) {x : V} (hx : x ∈ X) :
    xySetDualVertex X Y f x = setMax X f + setMin X f - f x := by
  classical simp [xySetDualVertex, hx]

lemma xySetDualVertex_of_mem_right [Finite V] {X Y : Set V} (hDisj : Disjoint X Y)
    (f : V → ℕ) {y : V} (hy : y ∈ Y) :
    xySetDualVertex X Y f y = setMax Y f + setMin Y f - f y := by
  classical simp [xySetDualVertex, Set.disjoint_right.mp hDisj hy, hy]

lemma xySetDualVertex_setMax_left [Finite V] {X Y : Set V} (hDisj : Disjoint X Y)
    (hX : X.Nonempty) (f : V → ℕ) : setMax X (xySetDualVertex X Y f) = setMax X f := by
  rw [xySetDualVertex_eq_setReflect_comp hDisj, setReflect_setMax hX]
  exact setMax_congr fun x hx ↦ setReflect_of_notMem f (Set.disjoint_left.mp hDisj hx)

lemma xySetDualVertex_setMin_left [Finite V] {X Y : Set V} (hDisj : Disjoint X Y)
    (hX : X.Nonempty) (f : V → ℕ) : setMin X (xySetDualVertex X Y f) = setMin X f := by
  rw [xySetDualVertex_eq_setReflect_comp hDisj, setReflect_setMin hX]
  exact setMin_congr fun x hx ↦ setReflect_of_notMem f (Set.disjoint_left.mp hDisj hx)

lemma xySetDualVertex_setMax_right [Finite V] {X Y : Set V} (hDisj : Disjoint X Y)
    (hY : Y.Nonempty) (f : V → ℕ) : setMax Y (xySetDualVertex X Y f) = setMax Y f := by
  rw [xySetDualVertex_eq_setReflect_comp hDisj,
    setMax_congr fun y hy ↦ setReflect_of_notMem _ (Set.disjoint_right.mp hDisj hy),
    setReflect_setMax hY]

lemma xySetDualVertex_setMin_right [Finite V] {X Y : Set V} (hDisj : Disjoint X Y)
    (hY : Y.Nonempty) (f : V → ℕ) : setMin Y (xySetDualVertex X Y f) = setMin Y f := by
  rw [xySetDualVertex_eq_setReflect_comp hDisj,
    setMin_congr fun y hy ↦ setReflect_of_notMem _ (Set.disjoint_right.mp hDisj hy),
    setReflect_setMin hY]

lemma xySetDualVertex_involutive [Finite V] {X Y : Set V} (hDisj : Disjoint X Y) (f : V → ℕ) :
    xySetDualVertex X Y (xySetDualVertex X Y f) = f := by
  classical
  ext w; by_cases hwX : w ∈ X
  · have hX : X.Nonempty := ⟨w, hwX⟩
    rw [xySetDualVertex_of_mem_left _ hwX, xySetDualVertex_setMax_left hDisj hX f,
      xySetDualVertex_setMin_left hDisj hX f, xySetDualVertex_of_mem_left _ hwX]
    have := setMin_le f hwX; have := le_setMax f hwX; omega
  · by_cases hwY : w ∈ Y
    · have hY : Y.Nonempty := ⟨w, hwY⟩
      rw [xySetDualVertex_of_mem_right hDisj _ hwY, xySetDualVertex_setMax_right hDisj hY f,
        xySetDualVertex_setMin_right hDisj hY f, xySetDualVertex_of_mem_right hDisj _ hwY]
      have := setMin_le f hwY; have := le_setMax f hwY; omega
    · simp [xySetDualVertex, hwX, hwY]

lemma xySetDualVertex_le_iff [Finite V] {X Y : Set V} (hDisj : Disjoint X Y)
    (hX : X.Nonempty) (hY : Y.Nonempty) (hU : X ∪ Y = Set.univ) (f : V → ℕ) (q : ℕ) :
    (∀ v, xySetDualVertex X Y f v ≤ q) ↔ (∀ v, f v ≤ q) := by
  rw [xySetDualVertex_eq_setReflect_comp hDisj, setReflect_le_iff hDisj hX hU,
    setReflect_le_iff hDisj.symm hY (Set.union_comm X Y ▸ hU)]

lemma xySetDualVertex_isSetOrdered_iff [Finite V] {X Y : Set V} (hDisj : Disjoint X Y)
    (hX : X.Nonempty) (hY : Y.Nonempty) (f : V → ℕ) :
    IsSetOrdered X Y (xySetDualVertex X Y f) ↔ IsSetOrdered X Y f := by
  rw [isSetOrdered_iff_setMax_lt_setMin hX hY, isSetOrdered_iff_setMax_lt_setMin hX hY,
    xySetDualVertex_setMax_left hDisj hX f, xySetDualVertex_setMin_right hDisj hY f]

private lemma xySetDualVertex_injective_iff [Finite V] {G : SimpleGraph V}
    {X Y : Set V} (hBip : IsBipartitePartition G X Y) {f : V → ℕ}
    (hOrdF : IsSetOrdered X Y f) (hOrdG : IsSetOrdered X Y (xySetDualVertex X Y f)) :
    Function.Injective (xySetDualVertex X Y f) ↔ Function.Injective f := by
  refine injective_iff_of_setOrdered_reflect hBip hOrdF hOrdG fun u v huv ↦ ?_
  rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · simpa [xySetDualVertex_of_mem_left f hu, xySetDualVertex_of_mem_left f hv] using
      reflect_point_eq_iff hu hv
  · simpa [xySetDualVertex_of_mem_right hBip.bipartite.disjoint f hu,
      xySetDualVertex_of_mem_right hBip.bipartite.disjoint f hv] using reflect_point_eq_iff hu hv

/-- The `XY`-set-dual total coloring `g_{setXY}` induced by `xySetDualVertex X Y f`. -/
noncomputable def xySetDualColoring [Finite V] (G : SimpleGraph V) (X Y : Set V)
    (f : V → ℕ) : TotalColoring G := TotalColoring.ofVertex G (xySetDualVertex X Y f)

@[simp, grind =] lemma xySetDualColoring_vertex [Finite V] (G : SimpleGraph V) (X Y : Set V)
    (f : V → ℕ) (w : V) : (xySetDualColoring G X Y f).vertex w = xySetDualVertex X Y f w := rfl

@[simp, grind =] lemma xySetDualColoring_edgeVal [Finite V] (G : SimpleGraph V) (X Y : Set V)
    (f : V → ℕ) (x y : V) (h : G.Adj x y) : (xySetDualColoring G X Y f).edgeVal x y h =
      Int.natAbs ((xySetDualVertex X Y f x : ℤ) - xySetDualVertex X Y f y) := rfl

/-- The star `XY`-set-dual total coloring `g^*_{setXY}` with vertex labels `g_{setXY}(w)` and
edge labels `q + 1 - |f(x) - f(y)|`. -/
noncomputable def xySetDualStarColoring [Finite V] (G : SimpleGraph V) (X Y : Set V)
    (f : V → ℕ) : TotalColoring G :=
  TotalColoring.mk' (xySetDualVertex X Y f)
    (fun x y _ ↦ G.edgeSet.ncard + 1 - Int.natAbs ((f x : ℤ) - f y))
    (fun _ _ _ ↦ by rw [← Int.natAbs_neg, neg_sub])

@[simp, grind =] lemma xySetDualStarColoring_vertex [Finite V] (G : SimpleGraph V) (X Y : Set V)
    (f : V → ℕ) (w : V) :
    (xySetDualStarColoring G X Y f).vertex w = xySetDualVertex X Y f w := rfl

@[simp, grind =] lemma xySetDualStarColoring_edgeVal [Finite V] (G : SimpleGraph V) (X Y : Set V)
    (f : V → ℕ) (x y : V) (h : G.Adj x y) : (xySetDualStarColoring G X Y f).edgeVal x y h =
      G.edgeSet.ncard + 1 - Int.natAbs ((f x : ℤ) - f y) := rfl

/-- Vertex component of the dual labeling `\alpha_{set}` of `g^*_{setXY}`:
`\alpha_{set}(w) = max g^*_{setXY}(V) + min g^*_{setXY}(V) - g^*_{setXY}(w)`. -/
noncomputable def alphaSetVertex [Finite V] (X Y : Set V) (f : V → ℕ) (w : V) : ℕ :=
  setMax Set.univ (xySetDualVertex X Y f) + setMin Set.univ (xySetDualVertex X Y f) -
    xySetDualVertex X Y f w

/-- The dual total coloring `\alpha_{set}` of `g^*_{setXY}` with `\alpha_{set}(e) = g^*_{setXY}(e)`.
-/
noncomputable def alphaSet [Finite V] (G : SimpleGraph V) (X Y : Set V)
    (f : V → ℕ) : TotalColoring G := ⟨alphaSetVertex X Y f, (xySetDualStarColoring G X Y f).edge⟩

@[simp, grind =] lemma alphaSet_vertex [Finite V] (G : SimpleGraph V) (X Y : Set V) (f : V → ℕ)
    (w : V) : (alphaSet G X Y f).vertex w = alphaSetVertex X Y f w := rfl

@[simp, grind =] lemma alphaSet_edgeVal [Finite V] (G : SimpleGraph V) (X Y : Set V) (f : V → ℕ)
    (x y : V) (h : G.Adj x y) : (alphaSet G X Y f).edgeVal x y h =
      G.edgeSet.ncard + 1 - Int.natAbs ((f x : ℤ) - f y) := rfl

private lemma xySetDual_edgeDiff_eq [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ}
    (hBip : IsBipartitePartition G X Y) (hle : ∀ v, f v ≤ G.edgeSet.ncard)
    (hzero : ∃ v, f v = 0)
    (hrange : Set.range (edgeDiffLabeling G f) = Set.Icc 1 G.edgeSet.ncard)
    (hOrd : IsSetOrdered X Y f) (x y : V) (hadj : G.Adj x y) :
    (edgeDiffLabeling G (xySetDualVertex X Y f)).get x y hadj =
      G.edgeSet.ncard + 1 - Int.natAbs ((f x : ℤ) - f y) := by
  obtain ⟨_, _, _, hmaxY, hgap, _⟩ := setOrderedGracefulCore_extrema hq hBip hle hzero hrange hOrd
  have h_lr : ∀ u v, u ∈ X → v ∈ Y →
      Int.natAbs ((xySetDualVertex X Y f u : ℤ) - xySetDualVertex X Y f v) =
        G.edgeSet.ncard + 1 - Int.natAbs ((f u : ℤ) - f v) := fun u v hu hv ↦ by
    rw [xySetDualVertex_of_mem_left f hu, xySetDualVertex_of_mem_right hBip.bipartite.disjoint f hv]
    have := hOrd u hu v hv; have := le_setMax f hu; have := setMin_le f hv; have := hle v; omega
  rw [edgeDiffLabeling_get]
  rcases hBip.bipartite.mem_of_adj hadj with ⟨hx, hy⟩ | ⟨hxY, hyX⟩
  · exact h_lr x y hx hy
  · rw [← Int.natAbs_neg, neg_sub, ← Int.natAbs_neg (a := (f x : ℤ) - f y), neg_sub]
    exact h_lr y x hyX hxY

private lemma xySetDual_forward_spec [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ}
    (hBip : IsBipartitePartition G X Y) (hle : ∀ v, f v ≤ G.edgeSet.ncard)
    (hzero : ∃ v, f v = 0)
    (hrange : Set.range (edgeDiffLabeling G f) = Set.Icc 1 G.edgeSet.ncard)
    (hOrd : IsSetOrdered X Y f) :
    IsBipartitePartition G X Y ∧ (∀ v, xySetDualVertex X Y f v ≤ G.edgeSet.ncard) ∧
      (∃ v, xySetDualVertex X Y f v = 0) ∧
      Set.range (edgeDiffLabeling G (xySetDualVertex X Y f)) = Set.Icc 1 G.edgeSet.ncard ∧
      IsSetOrdered X Y (xySetDualVertex X Y f) ∧
      IsWMagicTotalSpec .gracefulDifference G (xySetDualStarColoring G X Y f) 0 := by
  set q := G.edgeSet.ncard
  obtain ⟨hX, hY, hminX, _, _, _⟩ := setOrderedGracefulCore_extrema hq hBip hle hzero hrange hOrd
  have hle' := (xySetDualVertex_le_iff hBip.bipartite.disjoint hX hY hBip.union_univ f q).mpr hle
  have hzero' : ∃ v, xySetDualVertex X Y f v = 0 := by
    obtain ⟨x₀, hx₀, hfx₀⟩ := exists_eq_setMax hX f
    exact ⟨x₀, by rw [xySetDualVertex_of_mem_left f hx₀, hminX, hfx₀]; omega⟩
  have hEdgeEq : edgeDiffLabeling G (xySetDualVertex X Y f) =
      (xySetDualStarColoring G X Y f).edge :=
    EdgeLabeling.ext_get fun x y hadj ↦ xySetDual_edgeDiff_eq hq hBip hle hzero hrange hOrd x y hadj
  have hsr : Set.range (xySetDualStarColoring G X Y f).edge = Set.Icc 1 q :=
    range_q_add_one_sub_edgeDiff hrange
  have hOrd' := (xySetDualVertex_isSetOrdered_iff hBip.bipartite.disjoint hX hY f).mpr hOrd
  refine ⟨hBip, hle', hzero', hEdgeEq ▸ hsr, hOrd', hle', hsr, fun u v hadj ↦ ?_⟩
  have h1 := xySetDual_edgeDiff_eq hq hBip hle hzero hrange hOrd u v hadj
  rw [edgeDiffLabeling_get] at h1
  simp only [wMagicEq_gracefulDifference, xySetDualStarColoring_vertex,
    xySetDualStarColoring_edgeVal, ← h1]; simp

/-- Forward direction of `Set-Dual-2` for `g_{setXY}`. -/
theorem IsSetOrderedGracefulLabeling.xySetDual [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ}
    (hf : IsSetOrderedGracefulLabeling G X Y f) :
    IsSetOrderedGracefulLabeling G X Y (xySetDualVertex X Y f) :=
  have hs := xySetDual_forward_spec hq hf.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2 hf.2.2
  ⟨hs.1, ⟨(xySetDualVertex_injective_iff hf.1 hf.2.2 hs.2.2.2.2.1).mpr hf.2.1.1,
    hs.2.1, hs.2.2.1, hs.2.2.2.1⟩, hs.2.2.2.2.1⟩

/-- Forward direction of `Set-Dual-2` for `g^*_{setXY}` with magic constant `0`. -/
theorem IsSetOrderedGracefulLabeling.xySetDualStar [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ}
    (hf : IsSetOrderedGracefulLabeling G X Y f) :
    IsSetOrderedWMagicTotalLabeling .gracefulDifference G X Y
      (xySetDualStarColoring G X Y f) 0 :=
  have hs := xySetDual_forward_spec hq hf.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2 hf.2.2
  ⟨hs.1, ⟨hs.2.2.2.2.2, (hf.xySetDual hq).2.1.1⟩, hs.2.2.2.2.1⟩

/-- `\alpha_{set}` is a set-ordered graceful labeling with respect to `(Y, X)`. -/
theorem IsSetOrderedGracefulLabeling.alphaSet [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ}
    (hf : IsSetOrderedGracefulLabeling G X Y f) :
    IsSetOrderedGracefulLabeling G Y X (alphaSet G X Y f).vertex ∧
      (alphaSet G X Y f).edge = edgeDiffLabeling G (alphaSet G X Y f).vertex := by
  set q := G.edgeSet.ncard; have hg := hf.xySetDual hq
  obtain ⟨hX, hY, hminX, hmaxY, _, _⟩ := hg.extrema hq
  have hminU : setMin Set.univ (xySetDualVertex X Y f) = 0 := by
    obtain ⟨x₀, _, hx⟩ := exists_eq_setMin hX (xySetDualVertex X Y f)
    exact Nat.eq_zero_of_le_zero ((hx.trans hminX) ▸ setMin_le _ (Set.mem_univ x₀))
  have hmaxU : setMax Set.univ (xySetDualVertex X Y f) = q := by
    obtain ⟨y₀, _, hy⟩ := exists_eq_setMax hY (xySetDualVertex X Y f)
    refine le_antisymm (setMax_le ⟨y₀, Set.mem_univ _⟩ _ fun v _ ↦ hg.2.1.2.1 v) ?_
    dsimp only [q]; rw [← hmaxY, ← hy]; exact le_setMax _ (Set.mem_univ y₀)
  have ha : alphaSetVertex X Y f = setDualVertex q (xySetDualVertex X Y f) := by
    ext w; simp [alphaSetVertex, setDualVertex_apply, hmaxU, hminU]
  refine ⟨?_, EdgeLabeling.ext_get fun x y hadj ↦ ?_⟩
  · change IsSetOrderedGracefulLabeling G Y X (alphaSetVertex X Y f)
    rw [ha]; exact hg.setDual
  change (xySetDualStarColoring G X Y f).edgeVal x y hadj =
    (edgeDiffLabeling G (alphaSetVertex X Y f)).get x y hadj
  rw [xySetDualStarColoring_edgeVal, ha]
  have h1 := xySetDual_edgeDiff_eq hq hf.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2 hf.2.2 x y hadj
  exact h1.symm.trans (congrArg (fun e : G.EdgeLabeling ℕ ↦ e.get x y hadj)
    (setDual_edgeDiff_eq G hg.2.1.2.1)).symm

/-- Set-Dual Theorem 2 (`Set-Dual-2`): `f` is a set-ordered graceful labeling with respect to
`(X, Y)` if and only if `g_{setXY}` is a set-ordered graceful labeling with respect to `(X, Y)`
and `g^*_{setXY}` is a set-ordered graceful-difference total labeling with respect to `(X, Y)`. -/
theorem setDualTheorem_two [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ} :
    IsSetOrderedGracefulLabeling G X Y f ↔
      IsSetOrderedGracefulLabeling G X Y (xySetDualVertex X Y f) ∧
        ∃ k, IsSetOrderedWMagicTotalLabeling .gracefulDifference
          G X Y (xySetDualStarColoring G X Y f) k :=
  ⟨fun hf ↦ ⟨hf.xySetDual hq, 0, hf.xySetDualStar hq⟩, fun ⟨hg, _, _⟩ ↦ by
    simpa [xySetDualVertex_involutive hg.1.bipartite.disjoint f] using hg.xySetDual hq⟩

/-- Forward direction of `Set-Dual-2` for set-ordered graceful colorings (`g_{setXY}`). -/
theorem IsSetOrderedGracefulColoring.xySetDual [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ}
    (hf : IsSetOrderedGracefulColoring G X Y f) :
    IsSetOrderedGracefulColoring G X Y (xySetDualVertex X Y f) :=
  have hs := xySetDual_forward_spec hq hf.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2 hf.2.2
  ⟨hs.1, ⟨(xySetDualVertex_injective_iff hf.1 hf.2.2 hs.2.2.2.2.1).not.mpr hf.2.1.1,
    hs.2.1, hs.2.2.1, hs.2.2.2.1⟩, hs.2.2.2.2.1⟩

/-- Forward direction of `Set-Dual-2` for set-ordered graceful colorings (`g^*_{setXY}`). -/
theorem IsSetOrderedGracefulColoring.xySetDualStar [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ}
    (hf : IsSetOrderedGracefulColoring G X Y f) :
    IsSetDualColoring .gracefulDifference G X Y (xySetDualStarColoring G X Y f) 0 :=
  have hs := xySetDual_forward_spec hq hf.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2 hf.2.2
  ⟨hs.1, hs.2.2.2.2.2, hs.2.2.2.2.1, (hf.xySetDual hq).2.1.1⟩

/-- Set-Dual Theorem 2 for set-ordered graceful colorings. -/
theorem setDualTheorem_two_coloring [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ} :
    IsSetOrderedGracefulColoring G X Y f ↔
      IsSetOrderedGracefulColoring G X Y (xySetDualVertex X Y f) ∧
        ∃ k, IsSetDualColoring .gracefulDifference G X Y (xySetDualStarColoring G X Y f) k :=
  ⟨fun hf ↦ ⟨hf.xySetDual hq, 0, hf.xySetDualStar hq⟩, fun ⟨hg, _, _⟩ ↦ by
    simpa [xySetDualVertex_involutive hg.1.bipartite.disjoint f] using hg.xySetDual hq⟩

end SetDual2

/-! ### 5. Set-Dual-3 (`h_{setX}`, `h^*_{setX}`) and Set-Dual-4 (`h_{setY}`, `h^*_{setY}`) -/

section SetDual34

variable {V : Type*}

private lemma setReflect_wMagic_bipartite {G : SimpleGraph V} {X Y : Set V}
    (hBip : IsBipartitePartition G X Y) {C : TotalColoring G} {k : WMagicKind} {c : ℕ}
    (h : ∀ u v, u ∈ X → v ∈ Y → (hadj : G.Adj u v) →
      WMagicEq k c (C.vertex u) (C.vertex v) (C.edgeVal u v hadj)) :
    ∀ u v (hadj : G.Adj u v), WMagicEq k c (C.vertex u) (C.vertex v) (C.edgeVal u v hadj) :=
  fun u v hadj ↦ match hBip.bipartite.mem_of_adj hadj with
  | Or.inl ⟨hu, hv⟩ => h u v hu hv hadj
  | Or.inr ⟨huY, hvX⟩ => C.edgeVal_comm u v hadj ▸ (h v u hvX huY hadj.symm).symm

private lemma setReflect_labeling_of_spec [Finite V] {G : SimpleGraph V}
    {S X Y : Set V} (hS : S = X ∨ S = Y) {f : V → ℕ} {C : TotalColoring G} {k : WMagicKind}
    {c : ℕ} (hf : IsSetOrderedGracefulLabeling G X Y f) (hBip : IsBipartitePartition G X Y)
    (hW : IsWMagicTotalSpec k G C c) (hOrd' : IsSetOrdered X Y (setReflect S f))
    (hV : C.vertex = setReflect S f) : IsSetOrderedWMagicTotalLabeling k G X Y C c :=
  ⟨hBip, ⟨hW, hV ▸ (setReflect_injective_iff hf.1 hS hf.2.2 hOrd').mpr hf.2.1.1⟩, hV ▸ hOrd'⟩

private lemma setReflect_coloring_of_spec [Finite V] {G : SimpleGraph V}
    {S X Y : Set V} (hS : S = X ∨ S = Y) {f : V → ℕ} {C : TotalColoring G} {k : WMagicKind}
    {c : ℕ} (hf : IsSetOrderedGracefulColoring G X Y f) (hBip : IsBipartitePartition G X Y)
    (hW : IsWMagicTotalSpec k G C c) (hOrd' : IsSetOrdered X Y (setReflect S f))
    (hV : C.vertex = setReflect S f) : IsSetDualColoring k G X Y C c :=
  ⟨hBip, hW, hV ▸ hOrd', hV ▸ (setReflect_injective_iff hf.1 hS hf.2.2 hOrd').not.mpr hf.2.1.1⟩

private lemma isSetOrderedGracefulCore_of_setReflect [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {S X Y : Set V} {f : V → ℕ} (hS : S = X ∨ S = Y)
    (hBip : IsBipartitePartition G X Y) (hle : ∀ v, setReflect S f v ≤ G.edgeSet.ncard)
    (hrange : Set.range (edgeDiffLabeling G f) = Set.Icc 1 G.edgeSet.ncard)
    (hOrd : IsSetOrdered X Y (setReflect S f)) :
    (∀ v, f v ≤ G.edgeSet.ncard) ∧ (∃ v, f v = 0) ∧
      Set.range (edgeDiffLabeling G f) = Set.Icc 1 G.edgeSet.ncard ∧ IsSetOrdered X Y f := by
  obtain ⟨e₀, he₀⟩ := (Set.ncard_pos G.edgeSet.toFinite).mp (by omega)
  induction e₀ using Sym2.inductionOn with | _ u₀ v₀ =>
  have ⟨hX, hY⟩ := hBip.nonempty_of_adj he₀
  have hle' : ∀ v, f v ≤ G.edgeSet.ncard := by
    rcases hS with rfl | rfl
    · exact (setReflect_le_iff hBip.bipartite.disjoint hX hBip.union_univ f _).mp hle
    · exact (setReflect_le_iff hBip.bipartite.disjoint.symm hY
        (Set.union_comm _ _ ▸ hBip.union_univ) f _).mp hle
  have hOrd' : IsSetOrdered X Y f := by
    rw [isSetOrdered_iff_setMax_lt_setMin hX hY] at hOrd ⊢; rcases hS with rfl | rfl
    · rwa [setReflect_setMax hX f,
        setMin_congr fun y hy ↦ setReflect_of_notMem f (hBip.notMem_left_of_mem hy)] at hOrd
    · rwa [setReflect_setMin hY f,
        setMax_congr fun x hx ↦ setReflect_of_notMem f (hBip.notMem_right_of_mem hx)] at hOrd
  have hc := setOrderedGracefulCore_of_dual hq hBip.symm hle' hrange hOrd'
  exact ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩

private lemma setReflect_labeling_backward [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {S X Y : Set V} (hS : S = X ∨ S = Y) {f : V → ℕ}
    {C : TotalColoring G} {k : WMagicKind} {c : ℕ}
    (hh : IsSetOrderedWMagicTotalLabeling k G X Y C c)
    (hV : C.vertex = setReflect S f) (hE : C.edge = edgeDiffLabeling G f) :
    IsSetOrderedGracefulLabeling G X Y f :=
  have hc := isSetOrderedGracefulCore_of_setReflect hq hS hh.1 (hV ▸ hh.2.1.1.1)
    (hE ▸ hh.2.1.1.2.1) (hV ▸ hh.2.2)
  ⟨hh.1, ⟨(setReflect_injective_iff hh.1 hS hc.2.2.2 (hV ▸ hh.2.2)).mp (hV ▸ hh.2.1.2),
    hc.1, hc.2.1, hc.2.2.1⟩, hc.2.2.2⟩

private lemma setReflect_coloring_backward [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {S X Y : Set V} (hS : S = X ∨ S = Y) {f : V → ℕ}
    {C : TotalColoring G} {k : WMagicKind} {c : ℕ} (hh : IsSetDualColoring k G X Y C c)
    (hV : C.vertex = setReflect S f) (hE : C.edge = edgeDiffLabeling G f) :
    IsSetOrderedGracefulColoring G X Y f :=
  have hc := isSetOrderedGracefulCore_of_setReflect hq hS hh.1 (hV ▸ hh.2.1.1)
    (hE ▸ hh.2.1.2.1) (hV ▸ hh.2.2.1)
  ⟨hh.1, ⟨(setReflect_injective_iff hh.1 hS hc.2.2.2 (hV ▸ hh.2.2.1)).not.mp (hV ▸ hh.2.2.2),
    hc.1, hc.2.1, hc.2.2.1⟩, hc.2.2.2⟩

/-- Vertex component `h_{setX}` of the `X`-set-dual transformation: reflection within
`[min f(X), max f(X)]` on `X` and identity on `Y`. -/
noncomputable def xSetDualVertex [Finite V] (X : Set V) (f : V → ℕ) (w : V) : ℕ := setReflect X f w

lemma xSetDualVertex_def [Finite V] (X : Set V) (f : V → ℕ) (w : V) :
    xSetDualVertex X f w = setReflect X f w := rfl

lemma xSetDualVertex_isSetOrdered_iff [Finite V] {X Y : Set V} (hDisj : Disjoint X Y)
    (hX : X.Nonempty) (hY : Y.Nonempty) (f : V → ℕ) :
    IsSetOrdered X Y (xSetDualVertex X f) ↔ IsSetOrdered X Y f := by
  rw [isSetOrdered_iff_setMax_lt_setMin hX hY, isSetOrdered_iff_setMax_lt_setMin hX hY]
  change setMax X (setReflect X f) < setMin Y (setReflect X f) ↔ setMax X f < setMin Y f
  rw [setReflect_setMax hX f,
    setMin_congr fun y hy ↦ setReflect_of_notMem f (Set.disjoint_right.mp hDisj hy)]

/-- The `X`-set-dual total coloring `h_{setX}` with vertex labels `xSetDualVertex X f` and edge
labels `|f(x) - f(y)|`. -/
noncomputable def xSetDualColoring [Finite V] (G : SimpleGraph V) (X : Set V)
    (f : V → ℕ) : TotalColoring G := ⟨xSetDualVertex X f, edgeDiffLabeling G f⟩

@[simp, grind =] lemma xSetDualColoring_vertex [Finite V] (G : SimpleGraph V) (X : Set V)
    (f : V → ℕ) (w : V) : (xSetDualColoring G X f).vertex w = xSetDualVertex X f w := rfl

@[simp, grind =] lemma xSetDualColoring_edgeVal [Finite V] (G : SimpleGraph V) (X : Set V)
    (f : V → ℕ) (x y : V) (h : G.Adj x y) :
    (xSetDualColoring G X f).edgeVal x y h = Int.natAbs ((f x : ℤ) - f y) := rfl

/-- The star `X`-set-dual total coloring `h^*_{setX}` with vertex labels `xSetDualVertex X f` and
edge labels `q + 1 - |f(x) - f(y)|`. -/
noncomputable def xSetDualStarColoring [Finite V] (G : SimpleGraph V) (X : Set V)
    (f : V → ℕ) : TotalColoring G :=
  TotalColoring.mk' (xSetDualVertex X f)
    (fun x y _ ↦ G.edgeSet.ncard + 1 - Int.natAbs ((f x : ℤ) - f y))
    (fun _ _ _ ↦ by rw [← Int.natAbs_neg, neg_sub])

@[simp, grind =] lemma xSetDualStarColoring_vertex [Finite V] (G : SimpleGraph V) (X : Set V)
    (f : V → ℕ) (w : V) : (xSetDualStarColoring G X f).vertex w = xSetDualVertex X f w := rfl

@[simp, grind =] lemma xSetDualStarColoring_edgeVal [Finite V] (G : SimpleGraph V) (X : Set V)
    (f : V → ℕ) (x y : V) (h : G.Adj x y) : (xSetDualStarColoring G X f).edgeVal x y h =
      G.edgeSet.ncard + 1 - Int.natAbs ((f x : ℤ) - f y) := rfl

private lemma xSetDual_forward_spec [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ}
    (hBip : IsBipartitePartition G X Y) (hle : ∀ v, f v ≤ G.edgeSet.ncard)
    (hzero : ∃ v, f v = 0)
    (hrange : Set.range (edgeDiffLabeling G f) = Set.Icc 1 G.edgeSet.ncard)
    (hOrd : IsSetOrdered X Y f) :
    IsBipartitePartition G X Y ∧
      IsWMagicTotalSpec .felicitousDifference G (xSetDualColoring G X f) (setMax X f) ∧
      IsWMagicTotalSpec .edgeMagic G (xSetDualStarColoring G X f)
        (G.edgeSet.ncard + 1 + setMax X f) ∧ IsSetOrdered X Y (xSetDualVertex X f) := by
  set q := G.edgeSet.ncard
  obtain ⟨hX, hY, _, _, _, _⟩ := setOrderedGracefulCore_extrema hq hBip hle hzero hrange hOrd
  have hle' := (setReflect_le_iff hBip.bipartite.disjoint hX hBip.union_univ f q).mpr hle
  have hOrd' := (xSetDualVertex_isSetOrdered_iff hBip.bipartite.disjoint hX hY f).mpr hOrd
  refine ⟨hBip, ⟨hle', hrange, setReflect_wMagic_bipartite hBip fun u v hu hv _ ↦ ?_⟩,
    ⟨hle', range_q_add_one_sub_edgeDiff hrange,
      setReflect_wMagic_bipartite hBip fun u v hu hv hadj ↦ ?_⟩, hOrd'⟩
  · simp only [wMagicEq_felicitousDifference, xSetDualColoring_vertex, xSetDualColoring_edgeVal,
      xSetDualVertex_def, setReflect_of_mem f hu,
      setReflect_of_notMem f (hBip.notMem_left_of_mem hv)]
    have := hOrd _ hu _ hv; have := le_setMax f hu; omega
  · have hm : (edgeDiffLabeling G f).get u v hadj ∈ Set.Icc 1 q := hrange ▸ ⟨⟨s(u, v), hadj⟩, rfl⟩
    simp only [edgeDiffLabeling_get, Set.mem_Icc] at hm
    simp only [wMagicEq_edgeMagic, xSetDualStarColoring_vertex, xSetDualStarColoring_edgeVal,
      xSetDualVertex_def, setReflect_of_mem f hu,
      setReflect_of_notMem f (hBip.notMem_left_of_mem hv)]
    have := hOrd _ hu _ hv; have := le_setMax f hu; exact ⟨by omega, by omega⟩

/-- Forward direction of `Set-Dual-3` for `h_{setX}` with constant `max f(X)`. -/
theorem IsSetOrderedGracefulLabeling.xSetDual [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ}
    (hf : IsSetOrderedGracefulLabeling G X Y f) :
    IsSetOrderedWMagicTotalLabeling .felicitousDifference G X Y
      (xSetDualColoring G X f) (setMax X f) :=
  have hs := xSetDual_forward_spec hq hf.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2 hf.2.2
  setReflect_labeling_of_spec (Or.inl rfl) hf hs.1 hs.2.1 hs.2.2.2 rfl

/-- Forward direction of `Set-Dual-3` for `h^*_{setX}` with constant `q + 1 + max f(X)`. -/
theorem IsSetOrderedGracefulLabeling.xSetDualStar [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ}
    (hf : IsSetOrderedGracefulLabeling G X Y f) :
    IsSetOrderedWMagicTotalLabeling .edgeMagic G X Y
      (xSetDualStarColoring G X f) (G.edgeSet.ncard + 1 + setMax X f) :=
  have hs := xSetDual_forward_spec hq hf.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2 hf.2.2
  setReflect_labeling_of_spec (Or.inl rfl) hf hs.1 hs.2.2.1 hs.2.2.2 rfl

/-- Set-Dual Theorem 3 (`Set-Dual-3`): `f` is a set-ordered graceful labeling with respect to
`(X, Y)` if and only if `h_{setX}` is a set-ordered felicitous-difference total labeling and
`h^*_{setX}` is a set-ordered edge-magic total labeling with respect to `(X, Y)`. -/
theorem setDualTheorem_three [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ} :
    IsSetOrderedGracefulLabeling G X Y f ↔
      (∃ k₁, IsSetOrderedWMagicTotalLabeling .felicitousDifference
        G X Y (xSetDualColoring G X f) k₁) ∧
      (∃ k₂, IsSetOrderedWMagicTotalLabeling .edgeMagic G X Y (xSetDualStarColoring G X f) k₂) :=
  ⟨fun hf ↦ ⟨⟨_, hf.xSetDual hq⟩, ⟨_, hf.xSetDualStar hq⟩⟩,
    fun ⟨⟨_, hh⟩, ⟨_, _⟩⟩ ↦ setReflect_labeling_backward hq (Or.inl rfl) hh rfl rfl⟩

/-- Forward direction of `Set-Dual-3` for set-ordered graceful colorings (`h_{setX}`). -/
theorem IsSetOrderedGracefulColoring.xSetDual [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ}
    (hf : IsSetOrderedGracefulColoring G X Y f) :
    IsSetDualColoring .felicitousDifference G X Y (xSetDualColoring G X f) (setMax X f) :=
  have hs := xSetDual_forward_spec hq hf.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2 hf.2.2
  setReflect_coloring_of_spec (Or.inl rfl) hf hs.1 hs.2.1 hs.2.2.2 rfl

/-- Forward direction of `Set-Dual-3` for set-ordered graceful colorings (`h^*_{setX}`). -/
theorem IsSetOrderedGracefulColoring.xSetDualStar [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ}
    (hf : IsSetOrderedGracefulColoring G X Y f) :
    IsSetDualColoring .edgeMagic G X Y
      (xSetDualStarColoring G X f) (G.edgeSet.ncard + 1 + setMax X f) :=
  have hs := xSetDual_forward_spec hq hf.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2 hf.2.2
  setReflect_coloring_of_spec (Or.inl rfl) hf hs.1 hs.2.2.1 hs.2.2.2 rfl

/-- Set-Dual Theorem 3 for set-ordered graceful colorings. -/
theorem setDualTheorem_three_coloring [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ} :
    IsSetOrderedGracefulColoring G X Y f ↔
      (∃ k₁, IsSetDualColoring .felicitousDifference G X Y (xSetDualColoring G X f) k₁) ∧
      (∃ k₂, IsSetDualColoring .edgeMagic G X Y (xSetDualStarColoring G X f) k₂) :=
  ⟨fun hf ↦ ⟨⟨_, hf.xSetDual hq⟩, ⟨_, hf.xSetDualStar hq⟩⟩,
    fun ⟨⟨_, hh⟩, ⟨_, _⟩⟩ ↦ setReflect_coloring_backward hq (Or.inl rfl) hh rfl rfl⟩

/-- Vertex component `h_{setY}` of the `Y`-set-dual transformation: identity on `X` and
reflection within `[min f(Y), max f(Y)]` on `Y`. -/
noncomputable def ySetDualVertex [Finite V] (Y : Set V) (f : V → ℕ) (w : V) : ℕ := setReflect Y f w

lemma ySetDualVertex_def [Finite V] (Y : Set V) (f : V → ℕ) (w : V) :
    ySetDualVertex Y f w = setReflect Y f w := rfl

lemma ySetDualVertex_isSetOrdered_iff [Finite V] {X Y : Set V} (hDisj : Disjoint X Y)
    (hX : X.Nonempty) (hY : Y.Nonempty) (f : V → ℕ) :
    IsSetOrdered X Y (ySetDualVertex Y f) ↔ IsSetOrdered X Y f := by
  rw [isSetOrdered_iff_setMax_lt_setMin hX hY, isSetOrdered_iff_setMax_lt_setMin hX hY]
  change setMax X (setReflect Y f) < setMin Y (setReflect Y f) ↔ setMax X f < setMin Y f
  rw [setReflect_setMin hY f,
    setMax_congr fun x hx ↦ setReflect_of_notMem f (Set.disjoint_left.mp hDisj hx)]

/-- The `Y`-set-dual total coloring `h_{setY}` with vertex labels `ySetDualVertex Y f` and edge
labels `|f(x) - f(y)|`. -/
noncomputable def ySetDualColoring [Finite V] (G : SimpleGraph V) (Y : Set V)
    (f : V → ℕ) : TotalColoring G := ⟨ySetDualVertex Y f, edgeDiffLabeling G f⟩

@[simp, grind =] lemma ySetDualColoring_vertex [Finite V] (G : SimpleGraph V) (Y : Set V)
    (f : V → ℕ) (w : V) : (ySetDualColoring G Y f).vertex w = ySetDualVertex Y f w := rfl

@[simp, grind =] lemma ySetDualColoring_edgeVal [Finite V] (G : SimpleGraph V) (Y : Set V)
    (f : V → ℕ) (x y : V) (h : G.Adj x y) :
    (ySetDualColoring G Y f).edgeVal x y h = Int.natAbs ((f x : ℤ) - f y) := rfl

/-- The star `Y`-set-dual total coloring `h^*_{setY}` with vertex labels `ySetDualVertex Y f` and
edge labels `q + 1 - |f(x) - f(y)|`. -/
noncomputable def ySetDualStarColoring [Finite V] (G : SimpleGraph V) (Y : Set V)
    (f : V → ℕ) : TotalColoring G :=
  TotalColoring.mk' (ySetDualVertex Y f)
    (fun x y _ ↦ G.edgeSet.ncard + 1 - Int.natAbs ((f x : ℤ) - f y))
    (fun _ _ _ ↦ by rw [← Int.natAbs_neg, neg_sub])

@[simp, grind =] lemma ySetDualStarColoring_vertex [Finite V] (G : SimpleGraph V) (Y : Set V)
    (f : V → ℕ) (w : V) : (ySetDualStarColoring G Y f).vertex w = ySetDualVertex Y f w := rfl

@[simp, grind =] lemma ySetDualStarColoring_edgeVal [Finite V] (G : SimpleGraph V) (Y : Set V)
    (f : V → ℕ) (x y : V) (h : G.Adj x y) : (ySetDualStarColoring G Y f).edgeVal x y h =
      G.edgeSet.ncard + 1 - Int.natAbs ((f x : ℤ) - f y) := rfl

private lemma ySetDual_forward_spec [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ}
    (hBip : IsBipartitePartition G X Y) (hle : ∀ v, f v ≤ G.edgeSet.ncard)
    (hzero : ∃ v, f v = 0)
    (hrange : Set.range (edgeDiffLabeling G f) = Set.Icc 1 G.edgeSet.ncard)
    (hOrd : IsSetOrdered X Y f) :
    IsBipartitePartition G X Y ∧
      IsWMagicTotalSpec .edgeMagic G (ySetDualColoring G Y f) (G.edgeSet.ncard + setMin Y f) ∧
      IsWMagicTotalSpec .felicitousDifference G (ySetDualStarColoring G Y f) (setMin Y f - 1) ∧
      IsSetOrdered X Y (ySetDualVertex Y f) := by
  set q := G.edgeSet.ncard
  obtain ⟨hX, hY, _, _, _, _⟩ := setOrderedGracefulCore_extrema hq hBip hle hzero hrange hOrd
  have hle' := (setReflect_le_iff hBip.bipartite.disjoint.symm hY
    (Set.union_comm X Y ▸ hBip.union_univ) f q).mpr hle
  have hOrd' := (ySetDualVertex_isSetOrdered_iff hBip.bipartite.disjoint hX hY f).mpr hOrd
  refine ⟨hBip, ⟨hle', hrange, setReflect_wMagic_bipartite hBip fun u v hu hv _ ↦ ?_⟩,
    ⟨hle', range_q_add_one_sub_edgeDiff hrange,
      setReflect_wMagic_bipartite hBip fun u v hu hv hadj ↦ ?_⟩, hOrd'⟩
  · simp only [wMagicEq_edgeMagic, ySetDualColoring_vertex, ySetDualColoring_edgeVal,
      ySetDualVertex_def, setReflect_of_notMem f (hBip.notMem_right_of_mem hu),
      setReflect_of_mem f hv]
    have := hOrd _ hu _ hv; have := setMin_le f hv; have := hle v; exact ⟨by omega, by omega⟩
  · have hm : (edgeDiffLabeling G f).get u v hadj ∈ Set.Icc 1 q := hrange ▸ ⟨⟨s(u, v), hadj⟩, rfl⟩
    simp only [edgeDiffLabeling_get, Set.mem_Icc] at hm
    simp only [wMagicEq_felicitousDifference, ySetDualStarColoring_vertex,
      ySetDualStarColoring_edgeVal, ySetDualVertex_def,
      setReflect_of_notMem f (hBip.notMem_right_of_mem hu), setReflect_of_mem f hv]
    have := hOrd _ hu _ hv; have := setMin_le f hv; have := hle v; omega

/-- Forward direction of `Set-Dual-4` for `h_{setY}` with constant `q + min f(Y)`. -/
theorem IsSetOrderedGracefulLabeling.ySetDual [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ}
    (hf : IsSetOrderedGracefulLabeling G X Y f) :
    IsSetOrderedWMagicTotalLabeling .edgeMagic G X Y
      (ySetDualColoring G Y f) (G.edgeSet.ncard + setMin Y f) :=
  have hs := ySetDual_forward_spec hq hf.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2 hf.2.2
  setReflect_labeling_of_spec (Or.inr rfl) hf hs.1 hs.2.1 hs.2.2.2 rfl

/-- Forward direction of `Set-Dual-4` for `h^*_{setY}` with constant `min f(Y) - 1`. -/
theorem IsSetOrderedGracefulLabeling.ySetDualStar [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ}
    (hf : IsSetOrderedGracefulLabeling G X Y f) :
    IsSetOrderedWMagicTotalLabeling .felicitousDifference G X Y
      (ySetDualStarColoring G Y f) (setMin Y f - 1) :=
  have hs := ySetDual_forward_spec hq hf.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2 hf.2.2
  setReflect_labeling_of_spec (Or.inr rfl) hf hs.1 hs.2.2.1 hs.2.2.2 rfl

/-- Set-Dual Theorem 4 (`Set-Dual-4`): `f` is a set-ordered graceful labeling with respect to
`(X, Y)` if and only if `h_{setY}` is a set-ordered edge-magic total labeling and `h^*_{setY}`
is a set-ordered felicitous-difference total labeling with respect to `(X, Y)`. -/
theorem setDualTheorem_four [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ} :
    IsSetOrderedGracefulLabeling G X Y f ↔
      (∃ k₁, IsSetOrderedWMagicTotalLabeling .edgeMagic G X Y (ySetDualColoring G Y f) k₁) ∧
      (∃ k₂, IsSetOrderedWMagicTotalLabeling .felicitousDifference
        G X Y (ySetDualStarColoring G Y f) k₂) :=
  ⟨fun hf ↦ ⟨⟨_, hf.ySetDual hq⟩, ⟨_, hf.ySetDualStar hq⟩⟩,
    fun ⟨⟨_, hh⟩, ⟨_, _⟩⟩ ↦ setReflect_labeling_backward hq (Or.inr rfl) hh rfl rfl⟩

/-- Forward direction of `Set-Dual-4` for set-ordered graceful colorings (`h_{setY}`). -/
theorem IsSetOrderedGracefulColoring.ySetDual [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ}
    (hf : IsSetOrderedGracefulColoring G X Y f) :
    IsSetDualColoring .edgeMagic G X Y (ySetDualColoring G Y f) (G.edgeSet.ncard + setMin Y f) :=
  have hs := ySetDual_forward_spec hq hf.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2 hf.2.2
  setReflect_coloring_of_spec (Or.inr rfl) hf hs.1 hs.2.1 hs.2.2.2 rfl

/-- Forward direction of `Set-Dual-4` for set-ordered graceful colorings (`h^*_{setY}`). -/
theorem IsSetOrderedGracefulColoring.ySetDualStar [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ}
    (hf : IsSetOrderedGracefulColoring G X Y f) :
    IsSetDualColoring .felicitousDifference G X Y (ySetDualStarColoring G Y f) (setMin Y f - 1) :=
  have hs := ySetDual_forward_spec hq hf.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2 hf.2.2
  setReflect_coloring_of_spec (Or.inr rfl) hf hs.1 hs.2.2.1 hs.2.2.2 rfl

/-- Set-Dual Theorem 4 for set-ordered graceful colorings. -/
theorem setDualTheorem_four_coloring [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ} :
    IsSetOrderedGracefulColoring G X Y f ↔
      (∃ k₁, IsSetDualColoring .edgeMagic G X Y (ySetDualColoring G Y f) k₁) ∧
      (∃ k₂, IsSetDualColoring .felicitousDifference G X Y (ySetDualStarColoring G Y f) k₂) :=
  ⟨fun hf ↦ ⟨⟨_, hf.ySetDual hq⟩, ⟨_, hf.ySetDualStar hq⟩⟩,
    fun ⟨⟨_, hh⟩, ⟨_, _⟩⟩ ↦ setReflect_coloring_backward hq (Or.inr rfl) hh rfl rfl⟩

end SetDual34

/-! ### 6. Repaired Matchings 1–4 and Set-Dual Coloring Matchings (Definition 15) -/

section Matchings

variable {V : Type*}

private lemma sum_edge_diff_complement {q : ℕ} {f : V → ℕ} (hle : ∀ v, f v ≤ q) (u v : V) :
    Int.natAbs ((f u : ℤ) - f v) + (q + 1 - Int.natAbs ((f u : ℤ) - f v)) = q + 1 := by
  have := hle u; have := hle v; omega

private lemma diff_edge_xy_xyStar [Finite V] {G : SimpleGraph V}
    (hq : 1 ≤ G.edgeSet.ncard) {X Y : Set V} {f : V → ℕ}
    (hBip : IsBipartitePartition G X Y) (hle : ∀ v, f v ≤ G.edgeSet.ncard)
    (hzero : ∃ v, f v = 0) (hrange : Set.range (edgeDiffLabeling G f) = Set.Icc 1 G.edgeSet.ncard)
    (hOrd : IsSetOrdered X Y f) (u v : V) (h : G.Adj u v) :
    Int.natAbs (((xySetDualColoring G X Y f).edgeVal u v h : ℤ) -
      (xySetDualStarColoring G X Y f).edgeVal u v h) = 0 := by
  have h1 := xySetDual_edgeDiff_eq hq hBip hle hzero hrange hOrd u v h
  rw [edgeDiffLabeling_get] at h1
  simp only [xySetDualColoring_edgeVal, xySetDualStarColoring_edgeVal, h1]; simp

/-- `Matching-1`: `⟨f, f^*_{dual}⟩` pairs a set-ordered graceful labeling `f` on `(X, Y)` with
an edge-difference total labeling `f^*_{dual}` on `(Y, X)`. -/
theorem matching_one [Finite V] {G : SimpleGraph V} {X Y : Set V} {f : V → ℕ}
    (hf : IsSetOrderedGracefulLabeling G X Y f) :
    IsSetOrderedGracefulLabeling G X Y f ∧
      IsSetOrderedWMagicTotalLabeling .edgeDifference G Y X
        (setDualStarColoring G f) (G.edgeSet.ncard + 1) ∧
      (∀ w : V, f w + (setDualStarColoring G f).vertex w = G.edgeSet.ncard) ∧
      ∀ u v (h : G.Adj u v), (TotalColoring.ofVertex G f).edgeVal u v h +
        (setDualStarColoring G f).edgeVal u v h = G.edgeSet.ncard + 1 :=
  ⟨hf, hf.setDualStar, fun w ↦ by have := hf.2.1.2.1 w; simp; omega,
    fun u v _ ↦ sum_edge_diff_complement hf.2.1.2.1 u v⟩

/-- `Matching-2`: `⟨g_{setXY}, g^*_{setXY}⟩` pairs a set-ordered graceful labeling and a
graceful-difference total labeling with constant edge-label difference `0`. -/
theorem matching_two [Finite V] {G : SimpleGraph V} (hq : 1 ≤ G.edgeSet.ncard)
    {X Y : Set V} {f : V → ℕ} (hf : IsSetOrderedGracefulLabeling G X Y f) :
    IsSetOrderedGracefulLabeling G X Y (xySetDualColoring G X Y f).vertex ∧
      IsSetOrderedWMagicTotalLabeling .gracefulDifference G X Y (xySetDualStarColoring G X Y f) 0 ∧
      ∀ u v (h : G.Adj u v), Int.natAbs (((xySetDualColoring G X Y f).edgeVal u v h : ℤ) -
        (xySetDualStarColoring G X Y f).edgeVal u v h) = 0 :=
  ⟨hf.xySetDual hq, hf.xySetDualStar hq,
    diff_edge_xy_xyStar hq hf.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2 hf.2.2⟩

/-- Repaired `Matching-3`: `⟨h^*_{setX}, h_{setY}⟩` pairs two set-ordered edge-magic total
labelings on `(X, Y)` summing to `q + 1` on every edge. -/
theorem matching_three [Finite V] {G : SimpleGraph V} (hq : 1 ≤ G.edgeSet.ncard)
    {X Y : Set V} {f : V → ℕ} (hf : IsSetOrderedGracefulLabeling G X Y f) :
    IsSetOrderedWMagicTotalLabeling .edgeMagic G X Y
        (xSetDualStarColoring G X f) (G.edgeSet.ncard + 1 + setMax X f) ∧
      IsSetOrderedWMagicTotalLabeling .edgeMagic G X Y
        (ySetDualColoring G Y f) (G.edgeSet.ncard + setMin Y f) ∧
      ∀ u v (h : G.Adj u v), (xSetDualStarColoring G X f).edgeVal u v h +
        (ySetDualColoring G Y f).edgeVal u v h = G.edgeSet.ncard + 1 :=
  ⟨hf.xSetDualStar hq, hf.ySetDual hq, fun u v _ ↦ by
    rw [xSetDualStarColoring_edgeVal, ySetDualColoring_edgeVal, Nat.add_comm]
    exact sum_edge_diff_complement hf.2.1.2.1 u v⟩

/-- Repaired `Matching-4`: `⟨h_{setX}, h^*_{setY}⟩` pairs two set-ordered felicitous-difference
total labelings on `(X, Y)` summing to `q + 1` on every edge. -/
theorem matching_four [Finite V] {G : SimpleGraph V} (hq : 1 ≤ G.edgeSet.ncard)
    {X Y : Set V} {f : V → ℕ} (hf : IsSetOrderedGracefulLabeling G X Y f) :
    IsSetOrderedWMagicTotalLabeling .felicitousDifference G X Y
        (xSetDualColoring G X f) (setMax X f) ∧
      IsSetOrderedWMagicTotalLabeling .felicitousDifference G X Y
        (ySetDualStarColoring G Y f) (setMin Y f - 1) ∧
      ∀ u v (h : G.Adj u v), (xSetDualColoring G X f).edgeVal u v h +
        (ySetDualStarColoring G Y f).edgeVal u v h = G.edgeSet.ncard + 1 :=
  ⟨hf.xSetDual hq, hf.ySetDualStar hq, fun u v _ ↦ sum_edge_diff_complement hf.2.1.2.1 u v⟩

/-- Coloring counterpart of `Matching-1` for `WMagicKind.edgeDifference`. -/
theorem matching_one_coloring [Finite V] {G : SimpleGraph V} {X Y : Set V} {f : V → ℕ}
    (hf : IsSetOrderedGracefulColoring G X Y f) :
    IsSetOrderedGracefulColoring G X Y f ∧
      IsSetDualColoring .edgeDifference G Y X (setDualStarColoring G f) (G.edgeSet.ncard + 1) ∧
      (∀ w : V, f w + (setDualStarColoring G f).vertex w = G.edgeSet.ncard) ∧
      ∀ u v (h : G.Adj u v), (TotalColoring.ofVertex G f).edgeVal u v h +
        (setDualStarColoring G f).edgeVal u v h = G.edgeSet.ncard + 1 :=
  ⟨hf, hf.setDualStar, fun w ↦ by have := hf.2.1.2.1 w; simp; omega,
    fun u v _ ↦ sum_edge_diff_complement hf.2.1.2.1 u v⟩

/-- Coloring counterpart of `Matching-2` for `WMagicKind.gracefulDifference`. -/
theorem matching_two_coloring [Finite V] {G : SimpleGraph V} (hq : 1 ≤ G.edgeSet.ncard)
    {X Y : Set V} {f : V → ℕ} (hf : IsSetOrderedGracefulColoring G X Y f) :
    IsSetOrderedGracefulColoring G X Y (xySetDualColoring G X Y f).vertex ∧
      IsSetDualColoring .gracefulDifference G X Y (xySetDualStarColoring G X Y f) 0 ∧
      ∀ u v (h : G.Adj u v), Int.natAbs (((xySetDualColoring G X Y f).edgeVal u v h : ℤ) -
        (xySetDualStarColoring G X Y f).edgeVal u v h) = 0 :=
  ⟨hf.xySetDual hq, hf.xySetDualStar hq,
    diff_edge_xy_xyStar hq hf.1 hf.2.1.2.1 hf.2.1.2.2.1 hf.2.1.2.2.2 hf.2.2⟩

/-- Coloring counterpart of repaired `Matching-3` for `WMagicKind.edgeMagic`. -/
theorem matching_three_coloring [Finite V] {G : SimpleGraph V} (hq : 1 ≤ G.edgeSet.ncard)
    {X Y : Set V} {f : V → ℕ} (hf : IsSetOrderedGracefulColoring G X Y f) :
    IsSetDualColoring .edgeMagic G X Y
        (xSetDualStarColoring G X f) (G.edgeSet.ncard + 1 + setMax X f) ∧
      IsSetDualColoring .edgeMagic G X Y (ySetDualColoring G Y f) (G.edgeSet.ncard + setMin Y f) ∧
      ∀ u v (h : G.Adj u v), (xSetDualStarColoring G X f).edgeVal u v h +
        (ySetDualColoring G Y f).edgeVal u v h = G.edgeSet.ncard + 1 :=
  ⟨hf.xSetDualStar hq, hf.ySetDual hq, fun u v _ ↦ by
    rw [xSetDualStarColoring_edgeVal, ySetDualColoring_edgeVal, Nat.add_comm]
    exact sum_edge_diff_complement hf.2.1.2.1 u v⟩

/-- Coloring counterpart of repaired `Matching-4` for `WMagicKind.felicitousDifference`. -/
theorem matching_four_coloring [Finite V] {G : SimpleGraph V} (hq : 1 ≤ G.edgeSet.ncard)
    {X Y : Set V} {f : V → ℕ} (hf : IsSetOrderedGracefulColoring G X Y f) :
    IsSetDualColoring .felicitousDifference G X Y (xSetDualColoring G X f) (setMax X f) ∧
      IsSetDualColoring .felicitousDifference G X Y (ySetDualStarColoring G Y f) (setMin Y f - 1) ∧
      ∀ u v (h : G.Adj u v), (xSetDualColoring G X f).edgeVal u v h +
        (ySetDualStarColoring G Y f).edgeVal u v h = G.edgeSet.ncard + 1 :=
  ⟨hf.xSetDual hq, hf.ySetDualStar hq, fun u v _ ↦ sum_edge_diff_complement hf.2.1.2.1 u v⟩

end Matchings

/-! ### 7. Concrete Intended-Domain Witness on `pathGraph 5` for Set-Dual Colorings -/

section ColoringWitness

/-- Canonical left bipartition `{0, 2, 4}` of `pathGraph 5`. -/
def path5X : Set (Fin 5) := {0, 2, 4}

/-- Canonical right bipartition `{1, 3}` of `pathGraph 5`. -/
def path5Y : Set (Fin 5) := {1, 3}

/-- Non-injective set-ordered graceful coloring `0 ↦ 0, 1 ↦ 4, 2 ↦ 1, 3 ↦ 2, 4 ↦ 0` on
`pathGraph 5`. -/
def path5GracefulColoring : Fin 5 → ℕ
  | 0 => 0 | 1 => 4 | 2 => 1 | 3 => 2 | 4 => 0

private lemma isBipartitePartition_path5 :
    IsBipartitePartition (pathGraph 5) path5X path5Y where
  bipartite :=
    { disjoint := Set.disjoint_left.mpr fun v _ _ ↦ by fin_cases v <;> simp_all [path5X, path5Y]
      mem_of_adj := fun u v huv ↦ by
        rw [pathGraph_adj] at huv; fin_cases u <;> fin_cases v <;> simp_all [path5X, path5Y] }
  union_univ := by ext v; fin_cases v <;> simp [path5X, path5Y]

private lemma ncard_edgeSet_path5 : (pathGraph 5).edgeSet.ncard = 4 := by
  rw [edgeSet_ncard_eq_card_edgeFinset]
  simpa using (isTree_pathGraph.mpr (by decide : (5 : ℕ) ≠ 0)).card_edgeFinset

/-- Intended-domain witness: `path5GracefulColoring` is a set-ordered graceful coloring on
`pathGraph 5`, hence generates `IsSetDualColoring` instances across all four `WMagicKind`s. -/
theorem path5_isSetOrderedGracefulColoring :
    IsSetOrderedGracefulColoring (pathGraph 5) path5X path5Y path5GracefulColoring := by
  refine ⟨isBipartitePartition_path5, ⟨fun h ↦ ?_, fun v ↦ ?_, ⟨0, rfl⟩, ?_⟩, ?_⟩
  · have h04 : (0 : Fin 5) = 4 := h rfl; simp at h04
  · rw [ncard_edgeSet_path5]; revert v; decide
  · rw [ncard_edgeSet_path5]; ext n; simp only [Set.mem_Icc]; refine ⟨?_, ?_⟩
    · rintro ⟨⟨e, he⟩, rfl⟩; induction e using Sym2.inductionOn with | _ u v =>
      have hadj : (pathGraph 5).Adj u v := he
      change (edgeDiffLabeling (pathGraph 5) path5GracefulColoring).get u v hadj ∈ Set.Icc 1 4
      rw [edgeDiffLabeling_get, pathGraph_adj] at *
      fin_cases u <;> fin_cases v <;> simp_all [path5GracefulColoring]
    · rintro ⟨hn1, hn4⟩
      have hex : ∃ i : Fin 4, Int.natAbs ((path5GracefulColoring i.castSucc : ℤ) -
          path5GracefulColoring i.succ) = n := by interval_cases n <;> decide
      obtain ⟨i, hi⟩ := hex; exact ⟨⟨s(i.castSucc, i.succ), by simp [pathGraph_adj]⟩, hi⟩
  · intro x hx y hy; simp only [path5X, path5Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl <;> decide

/-- Concrete `IsSetDualColoring` witnesses for all four `WMagicKind`s on `pathGraph 5`. -/
theorem path5_all_setDualColorings :
    IsSetDualColoring .edgeDifference (pathGraph 5) path5Y path5X
        (setDualStarColoring (pathGraph 5) path5GracefulColoring) 5 ∧
      IsSetDualColoring .gracefulDifference (pathGraph 5) path5X path5Y
        (xySetDualStarColoring (pathGraph 5) path5X path5Y path5GracefulColoring) 0 ∧
      IsSetDualColoring .edgeMagic (pathGraph 5) path5X path5Y
        (xSetDualStarColoring (pathGraph 5) path5X path5GracefulColoring)
        (5 + setMax path5X path5GracefulColoring) ∧
      IsSetDualColoring .felicitousDifference (pathGraph 5) path5X path5Y
        (xSetDualColoring (pathGraph 5) path5X path5GracefulColoring)
        (setMax path5X path5GracefulColoring) := by
  have hq : 1 ≤ (pathGraph 5).edgeSet.ncard := by rw [ncard_edgeSet_path5]; decide
  have hf := path5_isSetOrderedGracefulColoring
  exact ⟨by simpa [ncard_edgeSet_path5] using hf.setDualStar, hf.xySetDualStar hq,
    by simpa [ncard_edgeSet_path5, Nat.add_assoc] using hf.xSetDualStar hq, hf.xSetDual hq⟩

end ColoringWitness

end Papers.arxiv_2205_02477
