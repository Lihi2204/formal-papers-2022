module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Dobrokhotova-Maikova, Alexander
   Kozachinskiy, Vladimir Podolskii, "Constant-Depth Sorting Networks", arXiv:2208.08394,
   https://arxiv.org/abs/2208.08394. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_08394.Basic
public import Papers.arxiv_2208_08394.ColumnSort
public import Papers.arxiv_2208_08394.Cubes
public import Papers.arxiv_2208_08394.Depth3
public import Papers.arxiv_2208_08394.Depth4
public import Papers.arxiv_2208_08394.Techniques
public import Papers.arxiv_2208_08394.TwoLayerCubes

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Degenerate Intended-Domain Witnesses

Concrete, non-degenerate joint-hypothesis witnesses confirming non-vacuity of the main definitions
and theorems formalized from Dobrokhotova-Maikova, Kozachinskiy, and Podolskii,
*Constant-Depth Sorting Networks* (`arXiv:2208.08394`):

* Depth-3 optimal sorting network on `n = 8` wires of arity `k = 4 = ⌈8 / 2⌉` (Figure 1 of
  `cubes_main.tex`).
* Depth-4 ColumnSort sorting network on `n = 16` wires of arity `≤ 8 < 16`.
* Non-trivial growing branch with `2` accessed cells before the last layer witnessing
  `ComparatorNetwork.last_layer_arity_ge_of_growing_branch` (`lem:method`).
* Concrete cube configurations witnessing `cubes_first_step`, `cubes_second_step`, `prob_lemma`,
  and `twoLayerCubes_greedy_walk`.
-/

public section

namespace Papers.arxiv_2208_08394

/-- Non-degenerate depth-3 witness on `n = 8` wires (Figure 1 of `cubes_main.tex`): there exists a
depth-3 sorting network on `8` wires of exact arity `4 = ⌈8 / 2⌉ < 8`. -/
theorem witness_depth3_n8 :
    ∃ N : ComparatorNetwork 8 3, N.IsSorting ∧ N.arity = 4 := by
  refine ⟨depth3NetworkEven 4, depth3NetworkEven_isSorting 4, ?_⟩
  have hle : (depth3NetworkEven 4).arity ≤ 4 := by
    simpa using depth3NetworkEven_arity_le 4
  have hge : 4 ≤ (depth3NetworkEven 4).arity :=
    depth3_lower_bound (by decide) (depth3NetworkEven 4) (depth3NetworkEven_isSorting 4)
  omega

/-- Non-degenerate depth-4 ColumnSort witness on `n = 16` wires (`s = 2`): there exists a depth-4
sorting network on `16` wires of arity at most `8 < 16`. -/
theorem witness_depth4_n16 :
    ∃ N : ComparatorNetwork 16 4, N.IsSorting ∧ N.arity ≤ 8 := by
  refine ⟨columnSortNetwork 2, columnSortNetwork_isSorting 2, ?_⟩
  simpa using columnSortNetwork_arity_le 2

/-- Non-degenerate joint-hypothesis witness for `IsGrowingBranch`, `HasAccess`, and
`ComparatorNetwork.last_layer_arity_ge_of_growing_branch` (`lem:method`): a depth-2 sorting network
on `4` wires with non-trivial first layer of arity `2 < 4`, together with a length-3 growing branch
having `2` distinct accessed cells before the last layer at every step. -/
theorem witness_growing_branch_method :
    ∃ (N : ComparatorNetwork 4 2) (xs : Fin 3 → Fin 4 → Bool),
      N.IsSorting ∧ layerArity (N.layers 0) = 2 ∧ IsGrowingBranch xs ∧
      (∀ t : Fin 3, ∃ b₁ b₂ : Fin 4, b₁ ≠ b₂ ∧
        N.HasAccess (xs t) (Fin.last 1).castSucc b₁ ∧
        N.HasAccess (xs t) (Fin.last 1).castSucc b₂) := by
  let L0 : ComparatorLayer 4 := layerOfFun fun i : Fin 4 ↦ i.val / 2
  let N : ComparatorNetwork 4 2 := { layers := Fin.cons L0 (fun _ ↦ ⊤) }
  have hN_sort : N.IsSorting := by
    rw [ComparatorNetwork.isSorting_iff_bool]
    intro x i j hij
    rw [ComparatorNetwork.eval_eq_evalArray_last]
    have hlast : (Fin.last 2 : Fin 3) = (1 : Fin 2).succ := rfl
    rw [hlast, ComparatorNetwork.evalArray_succ]
    have hlay1 : N.layers 1 = (⊤ : ComparatorLayer 4) := rfl
    rw [hlay1]
    have htop : (Finset.univ : Finset (Fin 4)) ∈ (⊤ : ComparatorLayer 4).parts := by
      have hmem := (⊤ : ComparatorLayer 4).part_mem.mpr (Finset.mem_univ (0 : Fin 4))
      have heq := Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hmem)
      convert hmem
      exact heq.symm
    exact applyLayer_monotoneOn_part ⊤ _ htop (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hL0_ar : layerArity (N.layers 0) = 2 := by
    have hlay0 : N.layers 0 = L0 := rfl
    rw [hlay0]
    have hle : layerArity L0 ≤ 2 := by
      rw [layerArity_le_iff]
      intro C hC
      obtain ⟨i, hi⟩ := L0.nonempty_of_mem_parts hC
      have hCeq : C = L0.part i := (L0.part_eq_of_mem hC hi).symm
      rw [hCeq]
      have hcard : (L0.part i).card ≤ 2 := by
        have hsub : L0.part i ⊆ ({⟨2 * (i.val / 2), by omega⟩,
            ⟨2 * (i.val / 2) + 1, by omega⟩} : Finset (Fin 4)) := by
          intro j hj
          rw [mem_part_layerOfFun_iff] at hj
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have : j.val = 2 * (i.val / 2) ∨ j.val = 2 * (i.val / 2) + 1 := by omega
          rcases this with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
      exact hcard
    have hge : 2 ≤ layerArity L0 := by
      have h0mem : L0.part 0 ∈ L0.parts := L0.part_mem.mpr (Finset.mem_univ 0)
      have hsub : ({0, 1} : Finset (Fin 4)) ⊆ L0.part 0 := by
        intro j hj
        rw [mem_part_layerOfFun_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> decide
      have h2 : 2 ≤ (L0.part 0).card := by
        calc 2 = ({0, 1} : Finset (Fin 4)).card := by decide
          _ ≤ (L0.part 0).card := Finset.card_le_card hsub
      exact h2.trans (card_le_layerArity h0mem)
    omega
  let x0 : Fin 4 → Bool := fun _ ↦ false
  let x1 : Fin 4 → Bool := Function.update x0 0 true
  let x2 : Fin 4 → Bool := Function.update x1 2 true
  let xs : Fin 3 → Fin 4 → Bool := ![x0, x1, x2]
  have hbranch : IsGrowingBranch xs := by
    rw [isGrowingBranch_iff]
    intro t ht
    have hcases : t = 0 ∨ t = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨2, by simp [xs, x1, x0], rfl⟩
  have hacc : ∀ t : Fin 3, ∃ b₁ b₂ : Fin 4, b₁ ≠ b₂ ∧
      N.HasAccess (xs t) (Fin.last 1).castSucc b₁ ∧
      N.HasAccess (xs t) (Fin.last 1).castSucc b₂ := by
    intro t
    have h1_0 : xs t 1 = false := by fin_cases t <;> simp [xs, x2, x1, x0]
    have h3_0 : xs t 3 = false := by fin_cases t <;> simp [xs, x2, x1, x0]
    obtain ⟨b₁, hb₁_part, hb₁0, _, hb₁_upd⟩ := applyLayer_bool_update_true L0 (xs t) h1_0
    obtain ⟨b₂, hb₂_part, hb₂0, _, hb₂_upd⟩ := applyLayer_bool_update_true L0 (xs t) h3_0
    have hb_ne : b₁ ≠ b₂ := by
      intro heq; subst heq
      rw [mem_part_layerOfFun_iff] at hb₁_part hb₂_part
      have h1 : (1 : Fin 4).val / 2 = 0 := rfl
      have h3 : (3 : Fin 4).val / 2 = 1 := rfl
      omega
    have h1eval : ∀ v : Fin 4 → Bool, N.evalArray v (Fin.last 1).castSucc = applyLayer L0 v := by
      intro v
      have hidx : (Fin.last 1 : Fin 2).castSucc = (0 : Fin 2).succ := rfl
      rw [hidx, ComparatorNetwork.evalArray_succ, Fin.castSucc_zero,
        ComparatorNetwork.evalArray_zero]
      rfl
    refine ⟨b₁, b₂, hb_ne, ?_, ?_⟩
    · rw [ComparatorNetwork.hasAccess_iff, h1eval]
      exact ⟨hb₁0, 1, h1_0, by rw [h1eval, hb₁_upd, Function.update_self]⟩
    · rw [ComparatorNetwork.hasAccess_iff, h1eval]
      exact ⟨hb₂0, 3, h3_0, by rw [h1eval, hb₂_upd, Function.update_self]⟩
  exact ⟨N, xs, hN_sort, hL0_ar, hbranch, hacc⟩

/-- Non-degenerate joint-hypothesis witness for `cubes_first_step` (`lem:first_step`) and
`cubes_second_step` (`lem:second_step`) on `s = 3` stacks and `n = 5` cubes. -/
theorem witness_cubes_depth3 :
    ∃ cfg : CubeConfig 3 (Fin 3),
      totalCubes cfg = 5 ∧
      (∀ j : Fin 3, (cfg j).length < (5 + 1) / 2) ∧
      (∀ c : Fin 3, colorCount cfg c < (5 + 1) / 2) ∧
      (∃ r ≤ ((5 + 1) / 2) / 2 - 1,
        ∃ cfgs : Fin (r + 1) → CubeConfig 3 (Fin 3),
          IsCubeWalk cfgs ∧ cfgs 0 = cfg ∧
            (CondA (cfgs (Fin.last r)) ∨ CondB (cfgs (Fin.last r)))) := by
  let cfg : CubeConfig 3 (Fin 3) := ![[0, 1], [1, 2], [2]]
  have htot : totalCubes cfg = 5 := by rw [totalCubes_eq_sum]; decide
  have hst : ∀ j : Fin 3, (cfg j).length < (5 + 1) / 2 := fun j ↦ by fin_cases j <;> decide
  have hcol : ∀ c : Fin 3, colorCount cfg c < (5 + 1) / 2 := fun c ↦ by
    rw [colorCount_eq_sum]; fin_cases c <;> decide
  exact ⟨cfg, htot, hst, hcol, cubes_first_step (by decide) cfg htot hst hcol⟩

/-- Non-degenerate joint-hypothesis witness for `TwoLayerCubesConfig`, `IsMatched`, and
`twoLayerCubes_greedy_walk` on `m = 11` left stacks, `a = 11` right stacks, `l = 2`, and `t = 2`. -/
theorem witness_twoLayerCubes_greedy :
    ∃ (cfg₀ : TwoLayerCubesConfig 11 11 (Fin 11))
      (u : ∀ j : Fin 11, Fin ((cfg₀.left j).length - 2 + 1)),
      cfg₀.IsMatched ∧
      (∀ c : Fin 11, cfg₀.colorCount c ≤ 2) ∧
      (∀ j : Fin 11, 2 ≤ (cfg₀.left j).length) ∧
      (∀ i : Fin 11,
        10 * (Finset.univ.filter fun j : Fin 11 ↦ i ∈ substack cfg₀.left 2 u j).card < 11) := by
  let cfg₀ : TwoLayerCubesConfig 11 11 (Fin 11) :=
    { left := fun j ↦ [j, j]
      right := fun i ↦ [i, i] }
  let u : ∀ j : Fin 11, Fin ((cfg₀.left j).length - 2 + 1) := fun _ ↦ ⟨0, Nat.succ_pos _⟩
  refine ⟨cfg₀, u, ?_, ?_, ?_, ?_⟩
  · rw [TwoLayerCubesConfig.isMatched_iff]
    intro i
    have hsum : ∑ j : Fin 11, (cfg₀.left j).count i = 2 := by
      have h1 : ∀ j : Fin 11, (cfg₀.left j).count i = if j = i then 2 else 0 := by
        intro j
        by_cases h : j = i
        · subst h; simp [cfg₀]
        · simp [cfg₀, h]
      simp_rw [h1]
      simp
    simp [cfg₀, hsum]
  · intro c
    rw [TwoLayerCubesConfig.colorCount_eq_sum]
    have h1 : ∀ i : Fin 11, (cfg₀.right i).count c = if i = c then 2 else 0 := by
      intro i
      by_cases h : i = c
      · subst h; simp [cfg₀]
      · simp [cfg₀, h]
    simp_rw [h1]
    simp
  · intro j; simp [cfg₀]
  · intro i
    have hfilt : (Finset.univ.filter fun j : Fin 11 ↦ i ∈ substack cfg₀.left 2 u j) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, substack_eq,
        cfg₀, u, List.drop_zero, List.take_succ_cons, List.take_zero, List.mem_cons,
        List.not_mem_nil, or_false, or_self]
      exact eq_comm
    rw [hfilt, Finset.card_singleton]
    decide

private theorem witness_prob_lemma_of (l : ℕ) (hl : 10 ^ 6 ≤ l) :
    ∃ (m a t l' : ℕ) (left : Fin m → List (Fin a)),
      0 < t ∧ 0 < l' ∧ 2 * l' ≤ t ∧
      (∀ j : Fin m, t ≤ (left j).length) ∧
      (∀ i : Fin a, ∑ j : Fin m, (left j).count i ≤ t) ∧
      30 * l' < m ∧
      ((∑ j : Fin m, (left j).length : ℕ) : ℝ) *
        Real.exp (-2 * (l' : ℝ) ^ 2 / (m : ℝ)) < 1 := by
  let m : ℕ := 30 * l + 1
  let t : ℕ := 2 * l
  refine ⟨m, m, t, l, fun j : Fin m ↦ List.replicate t j,
    by omega, by omega, by omega, ?_, ?_, by omega, ?_⟩
  · intro j; simp
  · intro i
    have h1 : ∀ j : Fin m, (List.replicate t j).count i = if j = i then t else 0 := by
      intro j
      by_cases h : j = i
      · subst h; simp
      · simp [List.count_replicate, h]
    simp_rw [h1]
    simp
  · have hsum : ∑ j : Fin m, (List.replicate t j).length = m * t := by
      simp [Finset.sum_const, smul_eq_mul]
    rw [hsum]
    have hlR : (10 : ℝ) ^ 6 ≤ (l : ℝ) := by exact_mod_cast hl
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hE_ge : (l : ℝ) / 16 ≤ 2 * (l : ℝ) ^ 2 / (m : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hm_pos]
      have hm_eq : (m : ℝ) = 30 * (l : ℝ) + 1 := by dsimp [m]; push_cast; ring
      rw [hm_eq]
      nlinarith
    have hexp_ge : ((l : ℝ) / 64) ^ 4 ≤ Real.exp (2 * (l : ℝ) ^ 2 / (m : ℝ)) := by
      have h1 : (l : ℝ) / 64 ≤ 1 + (2 * (l : ℝ) ^ 2 / (m : ℝ)) / 4 := by linarith
      have h2 : 1 + (2 * (l : ℝ) ^ 2 / (m : ℝ)) / 4 ≤
          Real.exp ((2 * (l : ℝ) ^ 2 / (m : ℝ)) / 4) := by
        linarith [Real.add_one_le_exp ((2 * (l : ℝ) ^ 2 / (m : ℝ)) / 4)]
      have h3 := pow_le_pow_left₀ (by positivity) (h1.trans h2) 4
      have h4 : (Real.exp ((2 * (l : ℝ) ^ 2 / (m : ℝ)) / 4)) ^ 4 =
          Real.exp (2 * (l : ℝ) ^ 2 / (m : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      linarith
    have hmt_lt : ((m * t : ℕ) : ℝ) < Real.exp (2 * (l : ℝ) ^ 2 / (m : ℝ)) := by
      have hmt_le : ((m * t : ℕ) : ℝ) ≤ 62 * (l : ℝ) ^ 2 := by
        have hm_eq : (m : ℝ) = 30 * (l : ℝ) + 1 := by dsimp [m]; push_cast; ring
        have ht_eq : (t : ℝ) = 2 * (l : ℝ) := by dsimp [t]; push_cast; ring
        rw [Nat.cast_mul, hm_eq, ht_eq]
        nlinarith
      have hstrict : 62 * (l : ℝ) ^ 2 < ((l : ℝ) / 64) ^ 4 := by
        have hl2_pos : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
        have hl2_ge : (10 : ℝ) ^ 12 ≤ (l : ℝ) ^ 2 := by nlinarith
        have h4eq : ((l : ℝ) / 64) ^ 4 = (l : ℝ) ^ 2 * ((l : ℝ) ^ 2 / 64 ^ 4) := by ring
        rw [h4eq]
        have hcoeff : (62 : ℝ) < (l : ℝ) ^ 2 / 64 ^ 4 := by
          have : (62 : ℝ) * 64 ^ 4 < (10 : ℝ) ^ 12 := by norm_num
          linarith
        nlinarith
      linarith
    have hneg : Real.exp (-2 * (l : ℝ) ^ 2 / (m : ℝ)) =
        (Real.exp (2 * (l : ℝ) ^ 2 / (m : ℝ)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hneg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact hmt_lt

/-- Non-degenerate joint-hypothesis witness for `prob_lemma_explicit` (`cubes_main.tex:805-807`),
confirming finite-`n` quantitative hypotheses are jointly satisfiable on concrete left stacks. -/
theorem witness_prob_lemma_explicit :
    ∃ (m a t l : ℕ) (left : Fin m → List (Fin a)),
      0 < t ∧ 0 < l ∧ 2 * l ≤ t ∧
      (∀ j : Fin m, t ≤ (left j).length) ∧
      (∀ i : Fin a, ∑ j : Fin m, (left j).count i ≤ t) ∧
      30 * l < m ∧
      ((∑ j : Fin m, (left j).length : ℕ) : ℝ) *
        Real.exp (-2 * (l : ℝ) ^ 2 / (m : ℝ)) < 1 :=
  witness_prob_lemma_of (10 ^ 6) le_rfl

/-- Non-degenerate joint-hypothesis witness for `prob_lemma` (`cubes_main.tex:805-807`): for
every threshold `N₀`, there exists a valid Second Cubes Problem configuration on `n ≥ N₀` cubes
satisfying all size and label-count hypotheses of `prob_lemma`. -/
theorem witness_prob_lemma (N₀ : ℕ) :
    ∃ (n m a : ℕ) (left : Fin m → List (Fin a)),
      N₀ ≤ n ∧
      ∑ j : Fin m, (left j).length = n ∧
      (∀ j : Fin m,
        (n : ℝ) ^ ((2 : ℝ) / 3) / 100 ≤ ((left j).length : ℝ) ∧
        ((left j).length : ℝ) ≤ 3 * ((n : ℝ) ^ ((2 : ℝ) / 3) / 100)) ∧
      (∀ i : Fin a,
        ((∑ j : Fin m, (left j).count i : ℕ) : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) / 100) := by
  let k : ℕ := N₀ + 1
  let l : ℕ := 10 * k
  let n : ℕ := l ^ 3
  let m : ℕ := 1000 * k
  let left : Fin m → List (Fin m) := fun j ↦ List.replicate (k ^ 2) j
  have hrpow : (n : ℝ) ^ ((2 : ℝ) / 3) / 100 = ((k ^ 2 : ℕ) : ℝ) := by
    have hnR : (n : ℝ) = ((l : ℝ) ^ 3) := by dsimp [n]; push_cast; ring
    rw [hnR, ← Real.rpow_natCast (l : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg l)]
    have hexp : ((3 : ℕ) : ℝ) * ((2 : ℝ) / 3) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    have hlR : (l : ℝ) = 10 * (k : ℝ) := by dsimp [l]; push_cast; ring
    rw [hlR]
    push_cast
    ring
  refine ⟨n, m, m, left, ?_, ?_, ?_, ?_⟩
  · have hkl : k ≤ l := by dsimp [l]; omega
    have hln : l ≤ n := by
      dsimp [n]
      exact Nat.le_self_pow (by decide : 3 ≠ 0) l
    dsimp [k] at hkl
    omega
  · have hlen : ∀ j : Fin m, (left j).length = k ^ 2 := fun j ↦ by simp [left]
    simp_rw [hlen]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    dsimp [m, n, l]
    ring
  · intro j
    rw [hrpow]
    have hlen : ((left j).length : ℝ) = ((k ^ 2 : ℕ) : ℝ) := by simp [left]
    rw [hlen]
    refine ⟨le_rfl, ?_⟩
    have hnn : (0 : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · intro i
    rw [hrpow]
    have hcnt : ∀ j : Fin m, (left j).count i = if j = i then k ^ 2 else 0 := fun j ↦ by
      by_cases h : j = i
      · subst h; simp [left]
      · simp [left, List.count_replicate, h]
    simp_rw [hcnt]
    simp

end Papers.arxiv_2208_08394
