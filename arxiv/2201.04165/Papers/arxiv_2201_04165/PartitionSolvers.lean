module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giannis Alonistiotis, Antonis Antonopoulos,
   Nikolaos Melissinos, Aris Pagourtzis, Stavros Petsalakis, Manolis Vasilakis, "Approximating
   Subset Sum Ratio via Partition Computations", arXiv:2201.04165,
   https://arxiv.org/abs/2201.04165. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.Sort.Merge.Defs
public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.Knapsack.FPTAS
public import Papers.arxiv_2201_04165.Approximation
public import Papers.arxiv_2201_04165.Defs

import Cslib.Algorithms.Lean.Query.Sort.Merge.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Verified Exact and Approximate Partition Solvers

Provides two concrete, unconditionally verified Partition solvers instantiating the algorithmic
framework of `arXiv:2201.04165`:

1. **Horowitz–Sahni [1974] Meet-in-the-Middle Exact Partition** (`main.tex:573–582`):
   splits `X` into two halves of sizes `⌊k/2⌋` and `⌈k/2⌉`, enumerates all subset-sum pairs of
   each half, sorts both lists with `Cslib.Query.mergeSort` (`Cslib.Algorithms.Lean.Query.Sort`),
   and runs a linear two-pointer scan (`twoPointerScanM` in `TimeM ℕ`), proving both optimality
   (`IsOptPartition`) and the exact `O(2^(|X|/2) · |X|)` step bound (`main.tex:581`).
2. **Approximate Partition via `Cslib.Algorithms.Lean.Knapsack.fptas`**
   (`CslibFrontier.Algorithms.Lean.Knapsack.FPTAS`, `main.tex:219–222, 601–626`):
   reduces `(1 - ε')`-approximate Partition to 0–1 Knapsack with `weight = value = a` and capacity
   `⌊Σ(X) / 2⌋`, proving `IsApproxPartition ε'`.

Both solvers instantiate Algorithm 2 (`ssr`) unconditionally (`ssrExact` and `ssrApprox`).
-/

public section

namespace Papers.arxiv_2201_04165

open Cslib.Algorithms.Lean Cslib.Query
open scoped List

/-! ### Meet-in-the-Middle Exact Partition (`main.tex:573–582`) -/

/-- Enumerate all `(subset, sum)` pairs for a list `ys` of elements. -/
def allSubsetSumPairs : List ℕ → List (Finset ℕ × ℕ)
  | [] => [(∅, 0)]
  | a :: rest =>
    let sub := allSubsetSumPairs rest
    sub ++ sub.map fun p ↦ (insert a p.1, a + p.2)

theorem length_allSubsetSumPairs (ys : List ℕ) :
    (allSubsetSumPairs ys).length = 2 ^ ys.length := by
  induction ys with
  | nil => simp [allSubsetSumPairs]
  | cons a rest ih =>
    simp only [allSubsetSumPairs, List.length_append, List.length_map, ih, List.length_cons,
      pow_succ]
    omega

theorem mem_allSubsetSumPairs_sound {ys : List ℕ} (hnodup : ys.Nodup)
    {p : Finset ℕ × ℕ} (hp : p ∈ allSubsetSumPairs ys) :
    p.1 ⊆ ys.toFinset ∧ setSum p.1 = p.2 := by
  induction ys generalizing p with
  | nil =>
    simp only [allSubsetSumPairs, List.mem_singleton] at hp
    subst hp
    simp
  | cons a rest ih =>
    have ha_not : a ∉ rest := (List.nodup_cons.mp hnodup).1
    have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnodup).2
    simp only [allSubsetSumPairs, List.mem_append, List.mem_map] at hp
    rcases hp with hp | ⟨q, hq, rfl⟩
    · obtain ⟨hsub, hsum⟩ := ih hrest_nd hp
      refine ⟨hsub.trans ?_, hsum⟩
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp hx))
    · obtain ⟨hsub, hsum⟩ := ih hrest_nd hq
      have ha_not_q : a ∉ q.1 := fun haq ↦ ha_not (List.mem_toFinset.mp (hsub haq))
      refine ⟨?_, by rw [setSum_insert ha_not_q, hsum]⟩
      intro x hx
      rw [Finset.mem_insert] at hx
      rw [List.mem_toFinset, List.mem_cons]
      rcases hx with rfl | hx'
      · exact Or.inl rfl
      · exact Or.inr (List.mem_toFinset.mp (hsub hx'))

theorem mem_allSubsetSumPairs_complete {ys : List ℕ} (hnodup : ys.Nodup)
    {S : Finset ℕ} (hS : S ⊆ ys.toFinset) :
    (S, setSum S) ∈ allSubsetSumPairs ys := by
  induction ys generalizing S with
  | nil =>
    have hSe : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hSe
    simp [allSubsetSumPairs]
  | cons a rest ih =>
    have ha_not : a ∉ rest := (List.nodup_cons.mp hnodup).1
    have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnodup).2
    simp only [allSubsetSumPairs, List.mem_append, List.mem_map]
    by_cases haS : a ∈ S
    · right
      set S' := S.erase a
      have hS'_sub : S' ⊆ rest.toFinset := by
        intro x hx
        have hxS : x ∈ S := Finset.mem_of_mem_erase hx
        have hxa : x ≠ a := Finset.ne_of_mem_erase hx
        have hx_cons := List.mem_toFinset.mp (hS hxS)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hx_cons).resolve_left hxa)
      refine ⟨(S', setSum S'), ih hrest_nd hS'_sub, ?_⟩
      have hins : insert a S' = S := Finset.insert_erase haS
      have ha_not_S' : a ∉ S' := Finset.notMem_erase a S
      exact Prod.ext hins (by dsimp only; rw [← setSum_insert ha_not_S', hins])
    · left
      have hS_sub : S ⊆ rest.toFinset := by
        intro x hx
        have hx_cons := List.mem_toFinset.mp (hS hx)
        have hxa : x ≠ a := fun h ↦ haS (h ▸ hx)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hx_cons).resolve_left hxa)
      exact ih hrest_nd hS_sub

/-- Comparison oracle ordering `(Finset ℕ × ℕ)` pairs by their subset sum `.2`. -/
def sumLEOracle : {ι : Type} → LEQuery (Finset ℕ × ℕ) ι → ι
  | _, .le p q => decide (p.2 ≤ q.2)

/-- Two-pointer linear scan in `TimeM ℕ` over an ascending list `as` and descending list `bs`,
finding the pair `(a.1 ∪ b.1, a.2 + b.2)` maximizing `a.2 + b.2 ≤ target`. -/
def twoPointerScanM (target : ℕ) :
    List (Finset ℕ × ℕ) → List (Finset ℕ × ℕ) → Finset ℕ × ℕ → TimeM ℕ (Finset ℕ × ℕ)
  | [], _, best => pure best
  | _, [], best => pure best
  | a :: as', b :: bs', best =>
    TimeM.tick 1 >>= fun _ ↦
      if a.2 + b.2 ≤ target then
        let best' := if best.2 < a.2 + b.2 then (a.1 ∪ b.1, a.2 + b.2) else best
        twoPointerScanM target as' (b :: bs') best'
      else
        twoPointerScanM target (a :: as') bs' best
termination_by as bs => as.length + bs.length

theorem twoPointerScanM_time_le (target : ℕ) (as bs : List (Finset ℕ × ℕ))
    (best : Finset ℕ × ℕ) :
    (twoPointerScanM target as bs best).time ≤ as.length + bs.length := by
  fun_induction twoPointerScanM target as bs best with
  | case1 => simp
  | case2 => simp
  | case3 a as' b bs' best ih1 ih2 =>
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons] at ih1 ih2 ⊢
    by_cases hle : a.2 + b.2 ≤ target
    · rw [ite_eq_left hle]
      have hih : (twoPointerScanM target as' (b :: bs')
          (if best.2 < a.2 + b.2 then (a.1 ∪ b.1, a.2 + b.2) else best)).time ≤
          as'.length + (bs'.length + 1) := ih1
      omega
    · rw [ite_eq_right hle]
      omega

theorem twoPointerScanM_sound (target : ℕ) (as bs : List (Finset ℕ × ℕ))
    (best : Finset ℕ × ℕ) (hbest : best.2 ≤ target) :
    let res := (twoPointerScanM target as bs best).ret
    res.2 ≤ target ∧ best.2 ≤ res.2 ∧
      (res = best ∨ ∃ a ∈ as, ∃ b ∈ bs, res = (a.1 ∪ b.1, a.2 + b.2)) := by
  fun_induction twoPointerScanM target as bs best with
  | case1 => exact ⟨hbest, le_rfl, Or.inl rfl⟩
  | case2 => exact ⟨hbest, le_rfl, Or.inl rfl⟩
  | case3 a as' b bs' best ih1 ih2 =>
    simp only [TimeM.ret_bind]
    by_cases hle : a.2 + b.2 ≤ target
    · rw [ite_eq_left hle]
      set best' := if best.2 < a.2 + b.2 then (a.1 ∪ b.1, a.2 + b.2) else best
      have hbest'_le : best'.2 ≤ target := by
        dsimp only [best']
        split_ifs
        · exact hle
        · exact hbest
      have hbest_le_best' : best.2 ≤ best'.2 := by
        dsimp only [best']
        split_ifs with hlt
        · exact hlt.le
        · exact le_rfl
      obtain ⟨h1, h2, h3⟩ := ih1 hbest'_le
      refine ⟨h1, hbest_le_best'.trans h2, ?_⟩
      rcases h3 with heq | ⟨a', ha', b', hb', heq⟩
      · have heq' : (twoPointerScanM target as' (b :: bs') best').ret = best' := heq
        by_cases hlt : best.2 < a.2 + b.2
        · exact Or.inr ⟨a, List.mem_cons_self, b, List.mem_cons_self,
            heq'.trans (ite_eq_left hlt)⟩
        · exact Or.inl (heq'.trans (ite_eq_right hlt))
      · exact Or.inr ⟨a', List.mem_cons_of_mem a ha', b', hb', heq⟩
    · rw [ite_eq_right hle]
      obtain ⟨h1, h2, h3⟩ := ih2 hbest
      refine ⟨h1, h2, ?_⟩
      rcases h3 with heq | ⟨a', ha', b', hb', heq⟩
      · exact Or.inl heq
      · exact Or.inr ⟨a', ha', b', List.mem_cons_of_mem b hb', heq⟩

theorem twoPointerScanM_opt (target : ℕ) (as bs : List (Finset ℕ × ℕ))
    (best : Finset ℕ × ℕ) (hbest : best.2 ≤ target)
    (has : as.Pairwise fun x y ↦ x.2 ≤ y.2)
    (hbs : bs.Pairwise fun x y ↦ y.2 ≤ x.2) :
    ∀ a ∈ as, ∀ b ∈ bs, a.2 + b.2 ≤ target →
      a.2 + b.2 ≤ (twoPointerScanM target as bs best).ret.2 := by
  fun_induction twoPointerScanM target as bs best with
  | case1 => intro _ ha; cases ha
  | case2 => intro _ _ _ hb; cases hb
  | case3 a₀ as' b₀ bs' best ih1 ih2 =>
    simp only [TimeM.ret_bind]
    by_cases hle : a₀.2 + b₀.2 ≤ target
    · rw [ite_eq_left hle]
      have has' : as'.Pairwise fun x y ↦ x.2 ≤ y.2 := (List.pairwise_cons.mp has).2
      have hb₀_max : ∀ b ∈ b₀ :: bs', b.2 ≤ b₀.2 := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact le_rfl
        · exact (List.pairwise_cons.mp hbs).1 b hb'
      set best' := if best.2 < a₀.2 + b₀.2 then (a₀.1 ∪ b₀.1, a₀.2 + b₀.2) else best
      have hbest'_le : best'.2 ≤ target := by
        dsimp only [best']
        split_ifs
        · exact hle
        · exact hbest
      have hbest'_ge : a₀.2 + b₀.2 ≤ best'.2 := by
        dsimp only [best']
        split_ifs with hlt
        · exact le_rfl
        · omega
      have hres_ge_best' : best'.2 ≤ (twoPointerScanM target as' (b₀ :: bs') best').ret.2 :=
        (twoPointerScanM_sound target as' (b₀ :: bs') best' hbest'_le).2.1
      intro a ha b hb hsum
      rcases List.mem_cons.mp ha with rfl | ha'
      · have hb_le := hb₀_max b hb
        omega
      · exact ih1 hbest'_le has' hbs a ha' b hb hsum
    · rw [ite_eq_right hle]
      have hbs' : bs'.Pairwise fun x y ↦ y.2 ≤ x.2 := (List.pairwise_cons.mp hbs).2
      have ha₀_min : ∀ a ∈ a₀ :: as', a₀.2 ≤ a.2 := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact le_rfl
        · exact (List.pairwise_cons.mp has).1 a ha'
      intro a ha b hb hsum
      rcases List.mem_cons.mp hb with rfl | hb'
      · have ha_ge := ha₀_min a ha
        omega
      · exact ih2 hbest has hbs' a ha b hb' hsum

/-- **Horowitz–Sahni [1974] Meet-in-the-Middle Exact Partition** (`main.tex:573–582`):
splits `X` into two halves of sizes `⌊|X|/2⌋` and `⌈|X|/2⌉`, sorts both half-subset lists with
`Cslib.Query.mergeSort`, and finds an optimal Partition subset via `twoPointerScanM`. -/
def meetInTheMiddlePartition (X : Finset ℕ) : Finset ℕ :=
  let xs := X.sort (· ≤ ·)
  let xs₁ := xs.take (xs.length / 2)
  let xs₂ := xs.drop (xs.length / 2)
  let A := (Cslib.Query.mergeSort (allSubsetSumPairs xs₁)).eval sumLEOracle
  let B := (Cslib.Query.mergeSort (allSubsetSumPairs xs₂)).eval sumLEOracle
  (twoPointerScanM (setSum X / 2) A B.reverse (∅, 0)).ret.1

/-- Explicit operation count of `meetInTheMiddlePartition X` summing subset generation,
`Cslib.Query.mergeSort` comparisons on both halves, and `twoPointerScanM` ticks. -/
def meetInTheMiddleCost (X : Finset ℕ) : ℕ :=
  let xs := X.sort (· ≤ ·)
  let xs₁ := xs.take (xs.length / 2)
  let xs₂ := xs.drop (xs.length / 2)
  let L₁ := allSubsetSumPairs xs₁
  let L₂ := allSubsetSumPairs xs₂
  let sort₁ := Cslib.Query.mergeSort L₁
  let sort₂ := Cslib.Query.mergeSort L₂
  let A := sort₁.eval sumLEOracle
  let B := sort₂.eval sumLEOracle
  L₁.length + L₂.length +
    sort₁.countQueries sumLEOracle + sort₂.countQueries sumLEOracle +
    (twoPointerScanM (setSum X / 2) A B.reverse (∅, 0)).time

private instance instTotalPairSndLE : Std.Total (fun x y : Finset ℕ × ℕ ↦ x.2 ≤ y.2) :=
  ⟨fun x y ↦ le_total x.2 y.2⟩

private instance instTransPairSndLE : IsTrans (Finset ℕ × ℕ) (fun x y ↦ x.2 ≤ y.2) :=
  ⟨fun _ _ _ h1 h2 ↦ le_trans h1 h2⟩

/-- **Correctness of Meet-in-the-Middle Partition**: `meetInTheMiddlePartition X` always returns
an optimal `Partition` subset `X*_p ⊆ X`. -/
theorem meetInTheMiddlePartition_isOpt (X : Finset ℕ) :
    IsOptPartition X (meetInTheMiddlePartition X) := by
  unfold meetInTheMiddlePartition
  dsimp only
  set xs := X.sort (· ≤ ·)
  set xs₁ := xs.take (xs.length / 2)
  set xs₂ := xs.drop (xs.length / 2)
  set L₁ := allSubsetSumPairs xs₁
  set L₂ := allSubsetSumPairs xs₂
  set A := (Cslib.Query.mergeSort L₁).eval sumLEOracle
  set B := (Cslib.Query.mergeSort L₂).eval sumLEOracle
  have hxs_nodup : xs.Nodup := X.sort_nodup (· ≤ ·)
  have hxs_fin : xs.toFinset = X := by
    ext x
    simp [xs]
  have happ : xs₁ ++ xs₂ = xs := List.take_append_drop (xs.length / 2) xs
  have hnodup_app : (xs₁ ++ xs₂).Nodup := happ ▸ hxs_nodup
  have hxs₁_nd : xs₁.Nodup := (List.nodup_append.mp hnodup_app).1
  have hxs₂_nd : xs₂.Nodup := (List.nodup_append.mp hnodup_app).2.1
  have hdisj_12 : Disjoint xs₁.toFinset xs₂.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (List.nodup_append.mp hnodup_app).2.2 x (List.mem_toFinset.mp hx1) x
      (List.mem_toFinset.mp hx2) rfl
  have hunion_12 : xs₁.toFinset ∪ xs₂.toFinset = X := by
    rw [← List.toFinset_append, happ, hxs_fin]
  have hpermA : A.Perm L₁ := Cslib.Query.mergeSort_perm sumLEOracle L₁
  have hpermB : B.Perm L₂ := Cslib.Query.mergeSort_perm sumLEOracle L₂
  have hsortA : A.Pairwise (fun x y ↦ x.2 ≤ y.2) :=
    Cslib.Query.mergeSort_sorted (fun x y ↦ x.2 ≤ y.2) sumLEOracle (fun _ _ ↦ rfl) L₁
  have hsortB : B.Pairwise (fun x y ↦ x.2 ≤ y.2) :=
    Cslib.Query.mergeSort_sorted (fun x y ↦ x.2 ≤ y.2) sumLEOracle (fun _ _ ↦ rfl) L₂
  have hsortB_rev : B.reverse.Pairwise (fun x y ↦ y.2 ≤ x.2) :=
    List.pairwise_reverse.mpr hsortB
  obtain ⟨hres_le, _, hres_mem⟩ :=
    twoPointerScanM_sound (setSum X / 2) A B.reverse (∅, 0) (Nat.zero_le _)
  set res := (twoPointerScanM (setSum X / 2) A B.reverse (∅, 0)).ret
  have hres_valid : res.1 ⊆ X ∧ setSum res.1 = res.2 := by
    rcases hres_mem with heq | ⟨a, ha, b, hb, heq⟩
    · rw [heq]; simp
    · obtain ⟨ha_sub, ha_sum⟩ := mem_allSubsetSumPairs_sound hxs₁_nd (hpermA.subset ha)
      obtain ⟨hb_sub, hb_sum⟩ :=
        mem_allSubsetSumPairs_sound hxs₂_nd (hpermB.subset (List.mem_reverse.mp hb))
      have hdisj_ab : Disjoint a.1 b.1 := hdisj_12.mono ha_sub hb_sub
      rw [heq]
      refine ⟨Finset.union_subset (ha_sub.trans (hunion_12 ▸ Finset.subset_union_left))
        (hb_sub.trans (hunion_12 ▸ Finset.subset_union_right)), ?_⟩
      rw [setSum_union_disjoint hdisj_ab, ha_sum, hb_sum]
  refine ⟨hres_valid.1, by omega, ?_⟩
  intro Z hZX h2Z
  set Z₁ := Z ∩ xs₁.toFinset
  set Z₂ := Z ∩ xs₂.toFinset
  have hZ_eq : Z = Z₁ ∪ Z₂ := by
    rw [← Finset.inter_union_distrib_left, hunion_12, Finset.inter_eq_left.mpr hZX]
  have hZ_sum : setSum Z = setSum Z₁ + setSum Z₂ := by
    conv_lhs => rw [hZ_eq]
    exact setSum_union_disjoint (hdisj_12.mono Finset.inter_subset_right Finset.inter_subset_right)
  have hZ₁_memA : (Z₁, setSum Z₁) ∈ A :=
    hpermA.symm.subset (mem_allSubsetSumPairs_complete hxs₁_nd Finset.inter_subset_right)
  have hZ₂_memB : (Z₂, setSum Z₂) ∈ B.reverse :=
    List.mem_reverse.mpr
      (hpermB.symm.subset (mem_allSubsetSumPairs_complete hxs₂_nd Finset.inter_subset_right))
  have hopt : setSum Z₁ + setSum Z₂ ≤ res.2 :=
    twoPointerScanM_opt (setSum X / 2) A B.reverse (∅, 0) (Nat.zero_le _) hsortA hsortB_rev
      (Z₁, setSum Z₁) hZ₁_memA (Z₂, setSum Z₂) hZ₂_memB (by omega)
  omega

/-- **Complexity of Meet-in-the-Middle Partition** (`main.tex:581`):
for any nonempty finite set `X` (`k = |X| ≥ 1`), the total step count of
`meetInTheMiddlePartition X` is at most `9 · 2 ^ (k / 2) · k` (`O(2^(|X|/2) · |X|)`). -/
theorem meetInTheMiddleCost_le {X : Finset ℕ} (hk : 1 ≤ X.card) :
    (meetInTheMiddleCost X : ℝ) ≤ 9 * (2 : ℝ) ^ ((X.card : ℝ) / 2) * (X.card : ℝ) := by
  unfold meetInTheMiddleCost
  dsimp only
  set xs := X.sort (· ≤ ·)
  set k := X.card
  have hxs_len : xs.length = k := X.length_sort (· ≤ ·)
  set xs₁ := xs.take (xs.length / 2)
  set xs₂ := xs.drop (xs.length / 2)
  set L₁ := allSubsetSumPairs xs₁
  set L₂ := allSubsetSumPairs xs₂
  set sort₁ := Cslib.Query.mergeSort L₁
  set sort₂ := Cslib.Query.mergeSort L₂
  set A := sort₁.eval sumLEOracle
  set B := sort₂.eval sumLEOracle
  have hlen₁ : xs₁.length = k / 2 := by
    simp only [xs₁, List.length_take, hxs_len, Nat.min_eq_left (Nat.div_le_self k 2)]
  have hlen₂ : xs₂.length = k - k / 2 := by
    simp [xs₂, hxs_len, List.length_drop]
  have hL₁_len : L₁.length = 2 ^ (k / 2) := by rw [length_allSubsetSumPairs, hlen₁]
  have hL₂_len : L₂.length = 2 ^ (k - k / 2) := by rw [length_allSubsetSumPairs, hlen₂]
  have hA_len : A.length = L₁.length := (Cslib.Query.mergeSort_perm sumLEOracle L₁).length_eq
  have hB_len : B.reverse.length = L₂.length := by
    rw [List.length_reverse]
    exact (Cslib.Query.mergeSort_perm sumLEOracle L₂).length_eq
  have hscan := twoPointerScanM_time_le (setSum X / 2) A B.reverse (∅, 0)
  rw [hA_len, hB_len, hL₁_len, hL₂_len] at hscan
  have hsort₁_le : sort₁.countQueries sumLEOracle ≤ L₁.length * Nat.clog 2 L₁.length :=
    Cslib.Query.mergeSort_countQueries_le sumLEOracle L₁
  have hsort₂_le : sort₂.countQueries sumLEOracle ≤ L₂.length * Nat.clog 2 L₂.length :=
    Cslib.Query.mergeSort_countQueries_le sumLEOracle L₂
  have hclog₁ : Nat.clog 2 L₁.length = k / 2 := by
    rw [hL₁_len, Nat.clog_pow 2 (k / 2) (by decide)]
  have hclog₂ : Nat.clog 2 L₂.length = k - k / 2 := by
    rw [hL₂_len, Nat.clog_pow 2 (k - k / 2) (by decide)]
  rw [hclog₁, hL₁_len] at hsort₁_le
  rw [hclog₂, hL₂_len] at hsort₂_le
  have hpow₁ : ((2 ^ (k / 2) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h2 : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
    have h2R : 2 * ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2
    linarith
  have hpow₂ : ((2 ^ (k - k / 2) : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ ((k : ℝ) / 2) := by
    have hle : k - k / 2 ≤ k / 2 + 1 := by omega
    have hnat : 2 ^ (k - k / 2) ≤ 2 * 2 ^ (k / 2) := by
      calc 2 ^ (k - k / 2) ≤ 2 ^ (k / 2 + 1) := Nat.pow_le_pow_right (by decide) hle
        _ = 2 * 2 ^ (k / 2) := by rw [pow_succ, mul_comm]
    have hnatR : ((2 ^ (k - k / 2) : ℕ) : ℝ) ≤ 2 * ((2 ^ (k / 2) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hsum_nat :
      L₁.length + L₂.length + sort₁.countQueries sumLEOracle +
        sort₂.countQueries sumLEOracle +
        (twoPointerScanM (setSum X / 2) A B.reverse (∅, 0)).time ≤
      2 * (2 ^ (k / 2) + 2 ^ (k - k / 2)) +
        2 ^ (k / 2) * k + 2 ^ (k - k / 2) * k := by
    rw [hL₁_len, hL₂_len]
    have h1 : k / 2 ≤ k := Nat.div_le_self k 2
    have h2 : k - k / 2 ≤ k := Nat.sub_le k (k / 2)
    have hm1 : 2 ^ (k / 2) * (k / 2) ≤ 2 ^ (k / 2) * k := Nat.mul_le_mul_left _ h1
    have hm2 : 2 ^ (k - k / 2) * (k - k / 2) ≤ 2 ^ (k - k / 2) * k := Nat.mul_le_mul_left _ h2
    omega
  have hsumR :
      ((L₁.length + L₂.length + sort₁.countQueries sumLEOracle +
        sort₂.countQueries sumLEOracle +
        (twoPointerScanM (setSum X / 2) A B.reverse (∅, 0)).time : ℕ) : ℝ) ≤
      2 * (((2 ^ (k / 2) : ℕ) : ℝ) + ((2 ^ (k - k / 2) : ℕ) : ℝ)) +
        ((2 ^ (k / 2) : ℕ) : ℝ) * (k : ℝ) + ((2 ^ (k - k / 2) : ℕ) : ℝ) * (k : ℝ) := by
    exact_mod_cast hsum_nat
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2pow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := by positivity
  nlinarith

/-! ### Approximate Partition via `Cslib.Algorithms.Lean.Knapsack.fptas` -/

/-- Approximate Partition solver built directly from `Cslib.Algorithms.Lean.Knapsack.fptas`
by encoding each element `a ∈ X` as a knapsack item `(weight := a, value := a)` with capacity
`⌊Σ(X) / 2⌋` (`main.tex:219–222, 620`). -/
noncomputable def knapsackApproxPartition (ε' : ℝ) (X : Finset ℕ) : Finset ℕ :=
  let xs := X.sort (· ≤ ·)
  let items := xs.map fun a ↦ (a, a)
  let sel := Cslib.Algorithms.Lean.Knapsack.fptas ⌈ε'⁻¹⌉₊ (items, setSum X / 2)
  (sel.map Prod.fst).toFinset

/-- **Correctness of `knapsackApproxPartition`**: for any `ε' > 0`, `knapsackApproxPartition ε' X`
is a `(1 - ε')`-approximate Partition solution on `X` (`main.tex:219–222`). -/
theorem knapsackApproxPartition_isApprox {ε' : ℝ} (hε' : 0 < ε') (X : Finset ℕ) :
    IsApproxPartition ε' X (knapsackApproxPartition ε' X) := by
  unfold knapsackApproxPartition
  dsimp only
  set xs := X.sort (· ≤ ·)
  set items := xs.map fun a ↦ (a, a)
  set sel := Cslib.Algorithms.Lean.Knapsack.fptas ⌈ε'⁻¹⌉₊ (items, setSum X / 2)
  have hxs_nd : xs.Nodup := X.sort_nodup (· ≤ ·)
  have hxs_fin : xs.toFinset = X := by ext x; simp [xs]
  have hsel_sub : sel <+ items := Cslib.Algorithms.Lean.Knapsack.fptas_sublist _ _
  have hsel_fst_sub : sel.map Prod.fst <+ xs := by
    have hmap := hsel_sub.map Prod.fst
    have hcomp : items.map Prod.fst = xs := by simp [items, Function.comp_def]
    rwa [hcomp] at hmap
  have hsel_fst_nd : (sel.map Prod.fst).Nodup := hxs_nd.sublist hsel_fst_sub
  have hsel_snd_eq : sel.map Prod.snd = sel.map Prod.fst := by
    apply List.map_congr_left
    intro p hp
    have hp_items : p ∈ items := hsel_sub.subset hp
    simp only [items, List.mem_map] at hp_items
    obtain ⟨a, _, rfl⟩ := hp_items
    rfl
  have hXp_sub : (sel.map Prod.fst).toFinset ⊆ X := by
    intro a ha
    rw [← hxs_fin, List.mem_toFinset]
    exact hsel_fst_sub.subset (List.mem_toFinset.mp ha)
  have hXp_sum : setSum (sel.map Prod.fst).toFinset = (sel.map Prod.fst).sum :=
    setSum_toFinset hsel_fst_nd
  have hXp_le_half : (sel.map Prod.fst).sum ≤ setSum X / 2 :=
    Cslib.Algorithms.Lean.Knapsack.sum_map_fst_fptas_le _ _
  have hXp_le_opt : setSum (sel.map Prod.fst).toFinset ≤ optPartitionSum X := by
    apply setSum_le_optPartitionSum hXp_sub
    omega
  -- Compare with an optimal Partition subset `XpOpt ⊆ X`.
  obtain ⟨XpOpt, hOptP⟩ := exists_isOptPartition X
  set optList := (xs.filter fun a ↦ decide (a ∈ XpOpt)).map fun a ↦ (a, a)
  have hopt_sub : optList <+ items :=
    (List.filter_sublist).map fun a ↦ (a, a)
  have hopt_fst : optList.map Prod.fst = xs.filter fun a ↦ decide (a ∈ XpOpt) := by
    simp [optList, Function.comp_def]
  have hopt_snd : optList.map Prod.snd = xs.filter fun a ↦ decide (a ∈ XpOpt) := by
    simp [optList, Function.comp_def]
  have hfilt_nd : (xs.filter fun a ↦ decide (a ∈ XpOpt)).Nodup := hxs_nd.filter _
  have hfilt_fin : (xs.filter fun a ↦ decide (a ∈ XpOpt)).toFinset = XpOpt := by
    ext a
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun ha ↦ ⟨List.mem_toFinset.mp (hxs_fin.symm ▸ hOptP.subset ha), ha⟩⟩
  have hfilt_sum : (xs.filter fun a ↦ decide (a ∈ XpOpt)).sum = optPartitionSum X := by
    have hsum : setSum (xs.filter fun a ↦ decide (a ∈ XpOpt)).toFinset =
        (xs.filter fun a ↦ decide (a ∈ XpOpt)).sum := setSum_toFinset hfilt_nd
    rw [← hOptP.setSum_eq]
    conv_rhs => rw [← hfilt_fin, hsum]
  have hopt_weight : (optList.map Prod.fst).sum ≤ setSum X / 2 := by
    rw [hopt_fst, hfilt_sum]
    have := two_mul_optPartitionSum_le X
    omega
  have hknap :=
    Cslib.Algorithms.Lean.Knapsack.one_sub_mul_value_le_fptas
      (x := (items, setSum X / 2)) hε' hopt_sub hopt_weight
  rw [hopt_snd, hfilt_sum, hsel_snd_eq, ← hXp_sum] at hknap
  exact ⟨hXp_sub, hknap, hXp_le_opt⟩

/-! ### Unconditional Concrete Instantiations of Algorithm 2 (`SSR`) -/

/-- Algorithm 2 (`SSR`) instantiated with exact Horowitz–Sahni Meet-in-the-Middle Partition. -/
noncomputable def ssrExact (as : List ℕ) (ε : ℝ) : Option (Finset ℕ × Finset ℕ) :=
  ssr as ε meetInTheMiddlePartition

/-- Unconditional `(1 + ε)`-approximation guarantee for `ssrExact`. -/
theorem ssrExact_correct {as : List ℕ} (hsorted : as.Pairwise (· < ·))
    (hcard : 2 ≤ as.length) (hpos : ∀ a ∈ as.toFinset, 0 < a)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ P₁ P₂, ssrExact as ε = some (P₁, P₂) ∧
      IsValidSSRPair as.toFinset P₁ P₂ ∧
      ∀ S₁ S₂, IsValidSSRPair as.toFinset S₁ S₂ →
        subsetSumRatio P₁ P₂ ≤ (1 + ε) * subsetSumRatio S₁ S₂ :=
  ssr_correct hsorted hcard hpos hε0 hε1 le_rfl zero_lt_one (by norm_num; linarith)
    (fun _ _ _ _ L' _ _ ↦ (meetInTheMiddlePartition_isOpt L').isApproxPartition le_rfl)

/-- Algorithm 2 (`SSR`) instantiated with the `CslibFrontier` Knapsack-FPTAS approximate Partition
solver at error margin `ε' = ε / (2 + ε)`. -/
noncomputable def ssrApprox (as : List ℕ) (ε : ℝ) : Option (Finset ℕ × Finset ℕ) :=
  ssr as ε (knapsackApproxPartition (epsPrime ε))

/-- Unconditional `(1 + ε)`-approximation guarantee for `ssrApprox`. -/
theorem ssrApprox_correct {as : List ℕ} (hsorted : as.Pairwise (· < ·))
    (hcard : 2 ≤ as.length) (hpos : ∀ a ∈ as.toFinset, 0 < a)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ P₁ P₂, ssrApprox as ε = some (P₁, P₂) ∧
      IsValidSSRPair as.toFinset P₁ P₂ ∧
      ∀ S₁ S₂, IsValidSSRPair as.toFinset S₁ S₂ →
        subsetSumRatio P₁ P₂ ≤ (1 + ε) * subsetSumRatio S₁ S₂ :=
  ssr_correct hsorted hcard hpos hε0 hε1
    (epsPrime_pos hε0).le (epsPrime_lt_one hε0)
    (one_add_div_one_sub_epsPrime hε0).le
    (fun _ _ _ _ L' _ _ ↦ knapsackApproxPartition_isApprox (epsPrime_pos hε0) L')

end Papers.arxiv_2201_04165
