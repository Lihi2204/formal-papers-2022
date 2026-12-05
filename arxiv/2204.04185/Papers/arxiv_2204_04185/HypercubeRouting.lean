module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Devulapalli, Eddie Schoute, Aniruddha
   Bapat, Andrew M. Childs, Alexey V. Gorshkov, "Quantum Routing with Teleportation",
   arXiv:2204.04185, https://arxiv.org/abs/2204.04185, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033313. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04185.GridRouting
public import Papers.arxiv_2204_04185.HarperIsoperimetric

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hypercube Routing, Expansion, and Teleportation Advantage (Section 6.4)

Formalizes the hypercube bounds of Section 6.4 (`main.tex` L802–819) of *Quantum Routing with
Teleportation* (`arXiv:2204.04185`), building on `HarperIsoperimetric.lean`:
- **Swap routing on `Q_d`**: `Q_d ≃g P_2^{□ d}` gives `d ≤ rt_swap(Q_d) ≤ 2 * d` for all `d ≥ 1`
  and all ancilla counts `a`.
- **Vertex expansion via Harper's theorem**: `C(d, ⌊d / 2⌋) / 2^(d + 1) ≤ c(Q_d) ≤
  4 * C(d, ⌊d / 2⌋) / 2^d`, together with `2^d / (2 √(d + 1)) ≤ C(d, ⌊d / 2⌋) ≤
  2^d / √(⌊d / 2⌋ + 1)`.
- **LOCC lower bound & teleportation advantage**: `√(⌊d / 2⌋ + 1) / 2 - 1 ≤ rt_LOCC(Q_d)` and
  `adv(Q_d) ≤ 16 * √(d + 1) = O(√(log N))`.

## Main results

* `Papers.arxiv_2204_04185.worstSwapRoutingTime_hypercube_bounds`: `d ≤ rt_swap(Q_d) ≤ 2 * d`.
* `Papers.arxiv_2204_04185.central_choose_bounds`: `Θ(2^d / √d)` central binomial bounds.
* `Papers.arxiv_2204_04185.vertexExpansion_hypercube_ge`,
  `Papers.arxiv_2204_04185.vertexExpansion_hypercube_le`: `c(Q_d) = Θ(1 / √d)`.
* `Papers.arxiv_2204_04185.worstLOCCRoutingTime_hypercube_ge`,
  `Papers.arxiv_2204_04185.teleAdvantage_hypercube_le`: `rt_LOCC(Q_d) = Ω(√d)` and
  `adv(Q_d) = O(√d)`.
-/

public section

namespace Papers.arxiv_2204_04185

open SimpleGraph

/-! ### 1. Hypercube Isomorphism `Q_d ≃g P_2^{□ d}` and `Θ(d)` Swap Routing -/

section HypercubeBasics

/-- Graph isomorphism `Q_d ≃g gridGraph 2 d`. -/
def hypercubeGraphIsoGrid (d : ℕ) : hypercubeGraph d ≃g gridGraph 2 d where
  toFun x i := if x i then ⟨1, by omega⟩ else ⟨0, by omega⟩
  invFun y i := decide ((y i).1 = 1)
  left_inv x := funext fun i ↦ by cases h : x i <;> simp [h]
  right_inv y := funext fun i ↦ by
    apply Fin.ext
    have hlt := (y i).isLt
    by_cases h : (y i).1 = 1
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  map_rel_iff' := by
    intro x y
    rw [gridGraph_adj_iff, hypercubeGraph_adj_iff]
    dsimp only [Equiv.coe_fn_mk]
    constructor
    · rintro ⟨i, hi, hother⟩
      refine ⟨i, ?_, fun j hj ↦ ?_⟩
      · intro heq
        have := congrArg (fun b : Bool ↦ if b then (⟨1, by omega⟩ : Fin 2) else ⟨0, by omega⟩) heq
        exact (pathGraph 2).loopless.irrefl _ (this ▸ hi)
      · have h := hother j hj
        cases hx : x j <;> cases hy : y j <;> simp [hx, hy] at h ⊢
    · rintro ⟨i, hne, hother⟩
      refine ⟨i, ?_, fun j hj ↦ by rw [hother j hj]⟩
      cases hx : x i <;> cases hy : y i
      · exact (hne (hx.trans hy.symm)).elim
      · simp [pathGraph_adj]
      · simp [pathGraph_adj]
      · exact (hne (hx.trans hy.symm)).elim

theorem hypercubeGraph_connected (d : ℕ) : (hypercubeGraph d).Connected :=
  (hypercubeGraphIsoGrid d).connected_iff.mpr (gridGraph_connected (n := 2) (d := d) (by omega))


/-- Hamming distance `d_H(x, y) = #{i | x i ≠ y i}`. -/
private def hammingDist {d : ℕ} (x y : Fin d → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin d ↦ x i ≠ y i).card

private theorem hammingDist_le_walk_length {d : ℕ} :
    ∀ {x y : Fin d → Bool} (w : (hypercubeGraph d).Walk x y), hammingDist x y ≤ w.length
  | x, _, Walk.nil => by simp [hammingDist]
  | x, z, @Walk.cons _ _ _ y _ hadj w => by
    have ih := hammingDist_le_walk_length w
    rcases (hypercubeGraph_adj_iff d x y).mp hadj with ⟨i, hne, hother⟩
    have hsub : (Finset.univ.filter fun j : Fin d ↦ x j ≠ z j) ⊆
        insert i (Finset.univ.filter fun j : Fin d ↦ y j ≠ z j) := by
      intro j hj
      have hxz := (Finset.mem_filter.mp hj).2
      by_cases hji : j = i
      · subst hji; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        rwa [← hother j hji]
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    simp only [Walk.length_cons, hammingDist] at ih ⊢
    omega

/-- **Section 6.4 Eq. (30) (`main.tex` L802–810)**: on the `d`-dimensional hypercube `Q_d`
(`d ≥ 1`), `d ≤ rt_swap(Q_d) ≤ 2 * d` for every ancilla count `a : ℕ`. -/
theorem worstSwapRoutingTime_hypercube_bounds {d : ℕ} (hd : 1 ≤ d) (a : ℕ) :
    d ≤ worstSwapRoutingTime (hypercubeGraph d) a ∧
      worstSwapRoutingTime (hypercubeGraph d) a ≤ 2 * d := by
  have hconn := hypercubeGraph_connected d
  constructor
  · let π : Equiv.Perm (Fin d → Bool) :=
      { toFun := fun x i ↦ !x i
        invFun := fun x i ↦ !x i
        left_inv := fun x ↦ funext fun i ↦ Bool.not_not (x i)
        right_inv := fun x ↦ funext fun i ↦ Bool.not_not (x i) }
    have hdist : d ≤ (hypercubeGraph d).dist (fun _ ↦ false) (fun _ ↦ true) := by
      obtain ⟨w, hw⟩ := (hconn (fun _ ↦ false) (fun _ ↦ true)).exists_walk_length_eq_dist
      have h1 := hammingDist_le_walk_length w
      have hhd : hammingDist (fun _ : Fin d ↦ false) (fun _ ↦ true) = d := by
        simp [hammingDist]
      omega
    have h2 := dist_le_swapRoutingTime hconn a π (fun _ ↦ false)
    have hπ0 : π (fun _ ↦ false) = (fun _ ↦ true) := funext fun _ ↦ rfl
    rw [hπ0] at h2
    exact (hdist.trans h2).trans (swapRoutingTime_le_worst a π)
  · rw [← worstSwapRoutingTime_iso (hypercubeGraphIsoGrid d) hconn a]
    -- `gridGraph 2 d` via `worstSwapRoutingTime_boxProd_le` and `rt_swap(P_2) = 1`
    have hP2_conn : (pathGraph 2).Connected := SimpleGraph.connected_pathGraph_add_one 1
    have hP2 : worstSwapRoutingTime (pathGraph 2) a = 1 := by
      have e2 : pathGraph 2 ≃g (⊤ : SimpleGraph (Fin 2)) :=
        { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
          map_rel_iff' := by
            intro x y; simp only [top_adj, Equiv.coe_fn_mk, id_eq]
            fin_cases x <;> fin_cases y <;> decide }
      rw [← worstSwapRoutingTime_iso e2 hP2_conn a]
      exact worstSwapRoutingTime_top_eq_one_of_card_two (by simp) a
    suffices h : ∀ k : ℕ, 1 ≤ k → worstSwapRoutingTime (gridGraph 2 k) a ≤ 2 * k - 1 by
      exact (h d hd).trans (by omega)
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        rw [← worstSwapRoutingTime_iso (gridGraph_one_iso 2) (gridGraph_connected (by omega)) a,
          hP2]
      | succ k =>
        rw [← worstSwapRoutingTime_iso (gridGraph_succ_iso 2 (k + 1))
          (gridGraph_connected (by omega)) a]
        have hbox := worstSwapRoutingTime_boxProd_le hP2_conn
          (gridGraph_connected (n := 2) (d := k + 1) (by omega)) a
        have hk' := ih (by omega)
        omega

end HypercubeBasics


/-! ### 3. Exact Central Binomial Bounds and `c(Q_d) = Θ(1 / √d)`, `adv(Q_d) = O(√d)` -/

section HypercubeExpansion

/-- Number of vertices of `Q_d` with Hamming weight `r` equals `Nat.choose d r`. -/
private theorem card_hammingLayer (d r : ℕ) :
    (Finset.univ.filter fun x : Fin d → Bool ↦ hammingWeight x = r).card = d.choose r := by
  let e : (Fin d → Bool) ≃ Finset (Fin d) :=
    { toFun := fun x ↦ Finset.univ.filter fun i ↦ x i = true
      invFun := fun s i ↦ decide (i ∈ s)
      left_inv := fun x ↦ funext fun i ↦ by cases h : x i <;> simp [h]
      right_inv := fun s ↦ by ext i; simp }
  have hbij : (Finset.univ.filter fun x : Fin d → Bool ↦ hammingWeight x = r) =
      (Finset.powersetCard r (Finset.univ : Finset (Fin d))).image e.symm := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · intro hx; exact ⟨e x, hx, e.symm_apply_apply x⟩
    · rintro ⟨s, hs, rfl⟩
      have : e (e.symm s) = s := e.apply_symm_apply s
      simpa [hammingWeight_eq_card, e] using hs
  rw [hbij, Finset.card_image_of_injective _ e.symm.injective, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

private theorem card_hammingBall (d r : ℕ) :
    (Finset.univ.filter fun x : Fin d → Bool ↦ hammingWeight x ≤ r).card =
      ∑ j ∈ Finset.range (r + 1), d.choose j := by
  have hpart : (Finset.univ.filter fun x : Fin d → Bool ↦ hammingWeight x ≤ r) =
      (Finset.range (r + 1)).biUnion fun j ↦
        Finset.univ.filter fun x : Fin d → Bool ↦ hammingWeight x = j := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range]; constructor
    · intro h; exact ⟨hammingWeight x, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩; omega
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ card_hammingLayer d j
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro x h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- Binomial prefix ratio monotonicity: `C(d, r) * S_{r + 1} ≥ C(d, r + 1) * S_r` where
`S_r = ∑_{j ≤ r} C(d, j)`. -/
private theorem choose_mul_ball_mono (d r : ℕ) :
    d.choose (r + 1) * (∑ j ∈ Finset.range (r + 1), d.choose j) ≤
      d.choose r * (∑ j ∈ Finset.range (r + 2), d.choose j) := by
  have hstep : ∀ j ≤ r, d.choose (r + 1) * d.choose j ≤ d.choose r * d.choose (j + 1) := by
    intro j hj
    by_cases hrd : r < d
    · have h1 : d.choose (j + 1) * (j + 1) = d.choose j * (d - j) := by
        simpa [mul_comm] using Nat.choose_succ_right_eq d j
      have h2 : d.choose (r + 1) * (r + 1) = d.choose r * (d - r) := by
        simpa [mul_comm] using Nat.choose_succ_right_eq d r
      have hmul : d.choose (r + 1) * d.choose j * ((j + 1) * (r + 1)) ≤
          d.choose r * d.choose (j + 1) * ((j + 1) * (r + 1)) := by
        have hL : d.choose (r + 1) * d.choose j * ((j + 1) * (r + 1)) =
            d.choose r * d.choose j * ((d - r) * (j + 1)) := by
          calc d.choose (r + 1) * d.choose j * ((j + 1) * (r + 1))
              = (d.choose (r + 1) * (r + 1)) * d.choose j * (j + 1) := by ring
            _ = (d.choose r * (d - r)) * d.choose j * (j + 1) := by rw [h2]
            _ = d.choose r * d.choose j * ((d - r) * (j + 1)) := by ring
        have hR : d.choose r * d.choose (j + 1) * ((j + 1) * (r + 1)) =
            d.choose r * d.choose j * ((d - j) * (r + 1)) := by
          calc d.choose r * d.choose (j + 1) * ((j + 1) * (r + 1))
              = d.choose r * (d.choose (j + 1) * (j + 1)) * (r + 1) := by ring
            _ = d.choose r * (d.choose j * (d - j)) * (r + 1) := by rw [h1]
            _ = d.choose r * d.choose j * ((d - j) * (r + 1)) := by ring
        rw [hL, hR]
        refine Nat.mul_le_mul_left _ ?_
        have hdj : (d - r) + (r - j) = d - j := by omega
        have : (d - r) * (j + 1) ≤ (d - j) * (r + 1) := by nlinarith
        exact this
      exact Nat.le_of_mul_le_mul_right hmul (by positivity)
    · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]; exact Nat.zero_le _
  have hsum : ∑ j ∈ Finset.range (r + 1), d.choose (r + 1) * d.choose j ≤
      ∑ j ∈ Finset.range (r + 1), d.choose r * d.choose (j + 1) :=
    Finset.sum_le_sum fun j hj ↦ hstep j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hshift : ∑ j ∈ Finset.range (r + 2), d.choose j =
      1 + ∑ j ∈ Finset.range (r + 1), d.choose (j + 1) := by
    rw [Finset.sum_range_succ']
    simp [add_comm]
  rw [hshift, mul_add]
  omega

/-- **Harper vertex expansion lower bound (`main.tex` L811–815)**:
for every `d ≥ 1`, `C(d, d / 2) / 2^(d + 1) ≤ vertexExpansion (hypercubeGraph d)`. -/
theorem vertexExpansion_hypercube_ge {d : ℕ} (hd : 1 ≤ d) :
    (d.choose (d / 2) : ℝ) / (2 ^ (d + 1) : ℝ) ≤ vertexExpansion (hypercubeGraph d) := by
  have hcard : 2 ≤ Fintype.card (Fin d → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hd)
  obtain ⟨A, hAne, hAcne, hEq⟩ := exists_vertexExpansion_eq (hypercubeGraph d) hcard
  rw [hEq]
  -- WLOG `A.card ≤ 2 ^ (d - 1)` by switching to `Aᶜ`? Wait: `vertexBoundary` is NOT symmetric
  -- between `A` and `Aᶜ`, so handle `A.card ≤ 2 ^ (d - 1)` and `Aᶜ.card ≤ 2 ^ (d - 1)` separately!
  -- Actually, in `Q_d`, `x ∈ δ A` iff `∃ u ∈ A, Adj u x` with `x ∈ Aᶜ`, while for `Aᶜ` it's
  -- `u ∈ δ(Aᶜ)`. Notice we can ALWAYS apply Harper to `A` if `A.card ≤ 2^(d-1)`, OR to `Aᶜ`?
  -- WAIT: for `A` with `A.card > 2^(d-1)`, `|δ A| = |N[A]| - |A| = (2^d - |A \ ...|)`:
  -- Use `B := (closedNbhd A)ᶜ`! Since `B` has `N[B] ⊆ Aᶜ`, we have `B ⊆ Aᶜ` and
  -- `|Aᶜ| - |B| = |δ A|`. Even simpler: in `Q_d`, if `A.card > 2^(d-1)`
  -- then `Aᶜ.card ≤ 2^(d-1)`, AND `N[Aᶜ \ δ A] ⊆ Aᶜ`? YES!! Look:
  -- Let `B := Aᶜ \ vertexBoundary (hypercubeGraph d) A`.
  -- Then `B ⊆ Aᶜ` and EVERY neighbor of `B` is in `Aᶜ` (if `u ∈ B` were adjacent to `v ∈ A`, then
  -- `u ∈ δ A`, contradiction!). Therefore `closedNbhd B ⊆ Aᶜ`!!
  -- Hence `|δ B| = |closedNbhd B| - |B| ≤ |Aᶜ| - |B| = |δ A|` (since `δ A ⊆ Aᶜ`)!!
  --Wait: what if `B = ∅`? Then `δ A = Aᶜ`, so `|δ A| / min |A| |Aᶜ| = 1 ≥ C(d, d/2) / 2^d`!!
  -- OH!! WHAT A 4-LINE TRICK!!
  have hmain : ∀ S : Finset (Fin d → Bool), 1 ≤ S.card → S.card ≤ 2 ^ (d - 1) →
      (d.choose (d / 2) : ℝ) / (2 ^ d : ℝ) * (S.card : ℝ) ≤
        ((vertexBoundary (hypercubeGraph d) S).card : ℝ) := by
    intro S hS1 hShalf
    have hharper := harper_vertex_isoperimetric d S
    rw [card_closedNbhd_eq, card_closedNbhd_eq,
      card_simInitSeg d S.card (hShalf.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      at hharper
    have hbd_ge : (vertexBoundary (hypercubeGraph d) (simInitSeg d S.card)).card ≤
        (vertexBoundary (hypercubeGraph d) S).card := by omega
    suffices hI : (d.choose (d / 2) : ℝ) / (2 ^ d : ℝ) * (S.card : ℝ) ≤
        ((vertexBoundary (hypercubeGraph d) (simInitSeg d S.card)).card : ℝ) by
      exact hI.trans (by exact_mod_cast hbd_ge)
    set m := S.card
    set I := simInitSeg d m
    have hI_card : I.card = m :=
      card_simInitSeg d m (hShalf.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    -- Let `r` be the maximum Hamming weight among elements of `I`
    have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
    let r : ℕ := I.sup' hIne hammingWeight
    -- First show `r ≤ d / 2`!
    have hr_le : r ≤ d / 2 := by
      by_contra hgt
      -- If `r > d / 2`, then EVERY element of weight `≤ d / 2` lies strictly below the max-weight
      -- element of `I`, so the entire Hamming ball `B(d / 2)` is a subset of `I`!
      obtain ⟨xmax, hxmaxI, hxmax_w⟩ := Finset.exists_mem_eq_sup' hIne hammingWeight
      have hball_sub : (Finset.univ.filter fun x : Fin d → Bool ↦ hammingWeight x ≤ d / 2) ⊆
          I.erase xmax := by
        intro x hx
        have hwx := (Finset.mem_filter.mp hx).2
        have hlt : simCode x < simCode xmax := (simCode_lt_iff x xmax).mpr (Or.inl (by omega))
        refine Finset.mem_erase.mpr ⟨fun h ↦ by subst h; exact lt_irrefl _ hlt,
          simInitSeg_downward hxmaxI hlt⟩
      have hball_card : 2 ^ (d - 1) ≤
          (Finset.univ.filter fun x : Fin d → Bool ↦ hammingWeight x ≤ d / 2).card := by
        -- Complement bijection `x ↦ !x` maps `{w > d / 2}` into `{w ≤ d / 2}`!
        let complF : (Fin d → Bool) ≃ (Fin d → Bool) :=
          { toFun := fun x i ↦ !x i, invFun := fun x i ↦ !x i,
            left_inv := fun x ↦ funext fun i ↦ Bool.not_not _,
            right_inv := fun x ↦ funext fun i ↦ Bool.not_not _ }
        have hsub_c : (Finset.univ.filter fun x : Fin d → Bool ↦ d / 2 < hammingWeight x).image
            complF ⊆ Finset.univ.filter fun x : Fin d → Bool ↦ hammingWeight x ≤ d / 2 := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          have hwx := (Finset.mem_filter.mp hx).2
          have hsum : hammingWeight x + hammingWeight (complF x) = d :=
            hammingWeight_add_compl x
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hle_c := Finset.card_le_card hsub_c
        rw [Finset.card_image_of_injective _ complF.injective] at hle_c
        have htot : (Finset.univ.filter fun x : Fin d → Bool ↦ hammingWeight x ≤ d / 2).card +
            (Finset.univ.filter fun x : Fin d → Bool ↦ d / 2 < hammingWeight x).card = 2 ^ d := by
          have hdisj : Disjoint
              (Finset.univ.filter fun x : Fin d → Bool ↦ hammingWeight x ≤ d / 2)
              (Finset.univ.filter fun x : Fin d → Bool ↦ d / 2 < hammingWeight x) := by
            rw [Finset.disjoint_left]; intro x h1 h2
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
          have hunion : (Finset.univ.filter fun x : Fin d → Bool ↦ hammingWeight x ≤ d / 2) ∪
              (Finset.univ.filter fun x : Fin d → Bool ↦ d / 2 < hammingWeight x) =
                Finset.univ := by
            ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              iff_true]; omega
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin]
        have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
        omega
      have hcard_le := Finset.card_le_card hball_sub
      rw [Finset.card_erase_of_mem hxmaxI, hI_card] at hcard_le
      omega
    -- Case `r = 0`: `m = 1`, `I = {0...0}`, `|δ I| = d`!
    by_cases hr0 : r = 0
    · have hI0 : I = {fun _ ↦ false} := by
        ext x; constructor
        · intro hx
          have hwx : hammingWeight x = 0 := by
            have := Finset.le_sup' hammingWeight hx; omega
          rw [Finset.mem_singleton]
          refine funext fun i ↦ ?_
          by_contra h; push Not at h
          have : 0 < hammingWeight x := Finset.card_pos.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h⟩⟩
          omega
        · intro hx; rw [Finset.mem_singleton.mp hx]
          obtain ⟨y, hy⟩ := hIne
          have hwy : hammingWeight y = 0 := by
            have := Finset.le_sup' hammingWeight hy; omega
          have hy0 : y = fun _ ↦ false := funext fun i ↦ by
            by_contra h; push Not at h
            have : 0 < hammingWeight y := Finset.card_pos.mpr
              ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h⟩⟩
            omega
          exact hy0 ▸ hy
      have hm1 : m = 1 := by rw [← hI_card, hI0]; simp
      have hbd_d : (vertexBoundary (hypercubeGraph d) I).card = d := by
        have hbij : vertexBoundary (hypercubeGraph d) I =
            Finset.univ.image (fun i : Fin d ↦ flipBit (fun _ ↦ false) i) := by
          ext z; rw [mem_vertexBoundary_iff, hI0]
          simp only [Finset.mem_singleton, exists_eq_left, Finset.mem_image, Finset.mem_univ,
            true_and, adj_iff_exists_flipBit]
          constructor
          · rintro ⟨_, i, rfl⟩; exact ⟨i, rfl⟩
          · rintro ⟨i, rfl⟩
            exact ⟨fun h ↦ by have := congrFun h i; simp [flipBit_apply_self] at this, i, rfl⟩
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro i j hij
          by_contra hne
          have := congrFun hij i
          simp [flipBit_apply_self, flipBit_apply_ne _ hne] at this
      rw [hm1, hbd_d]
      have hch_le : (d.choose (d / 2) : ℝ) ≤ (2 ^ d : ℝ) := by
        exact_mod_cast (by
          rw [← Nat.sum_range_choose d]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_range.mpr (by omega)))
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have h2pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
      have hle1 : (d.choose (d / 2) : ℝ) / (2 ^ d : ℝ) ≤ 1 := (div_le_one h2pos).mpr hch_le
      push_cast; linarith
    · -- `1 ≤ r ≤ d / 2`: split `δ I` into layer `r` (`L_r \ I`) and layer `r + 1`.
      have hr1 : 1 ≤ r := by omega
      let Ir : Finset (Fin d → Bool) := I.filter fun x ↦ hammingWeight x = r
      let Lr : Finset (Fin d → Bool) := Finset.univ.filter fun x ↦ hammingWeight x = r
      let Up : Finset (Fin d → Bool) :=
        Finset.univ.filter fun y ↦ hammingWeight y = r + 1 ∧ ∃ x ∈ Ir, (hypercubeGraph d).Adj x y
      -- Every element of `Lr \ Ir` is in `δ I` (since `B(r - 1) ⊆ I` and `r ≥ 1`)!
      have hBprev_sub :
          (Finset.univ.filter fun x : Fin d → Bool ↦ hammingWeight x ≤ r - 1) ⊆ I := by
        obtain ⟨xmax, hxmaxI, hxmax_w⟩ := Finset.exists_mem_eq_sup' hIne hammingWeight
        intro x hx
        have hwx := (Finset.mem_filter.mp hx).2
        exact simInitSeg_downward hxmaxI ((simCode_lt_iff x xmax).mpr (Or.inl (by omega)))
      have hLr_sub_bd : Lr \ Ir ⊆ vertexBoundary (hypercubeGraph d) I := by
        intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hyLr, hyIr⟩
        have hwy := (Finset.mem_filter.mp hyLr).2
        have hyI : y ∉ I := fun h ↦ hyIr (Finset.mem_filter.mpr ⟨h, hwy⟩)
        rw [mem_vertexBoundary_iff]
        refine ⟨hyI, ?_⟩
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hammingWeight_eq_card] at hwy; omega :
          0 < (Finset.univ.filter fun i : Fin d ↦ y i = true).card)
        have hyi := (Finset.mem_filter.mp hi).2
        refine ⟨flipBit y i, hBprev_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
          (flipBit_adj y i).symm⟩
        have := hammingWeight_flipBit_true y i hyi; omega
      have hUp_sub_bd : Up ⊆ vertexBoundary (hypercubeGraph d) I := by
        intro y hy
        rcases (Finset.mem_filter.mp hy).2 with ⟨hwy, x, hxIr, hxy⟩
        rw [mem_vertexBoundary_iff]
        refine ⟨fun hyI ↦ ?_, x, (Finset.mem_filter.mp hxIr).1, hxy⟩
        have := Finset.le_sup' hammingWeight hyI; omega
      have hdisj_bd : Disjoint (Lr \ Ir) Up := by
        rw [Finset.disjoint_left]; intro y h1 h2
        have w1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
        have w2 := (Finset.mem_filter.mp h2).2.1
        omega
      have hbd_ge_sum : (Lr \ Ir).card + Up.card ≤ (vertexBoundary (hypercubeGraph d) I).card := by
        rw [← Finset.card_union_of_disjoint hdisj_bd]
        exact Finset.card_le_card (Finset.union_subset hLr_sub_bd hUp_sub_bd)
      -- Double-count edges between `Ir` and `Up`: `(d - r) * Ir.card ≤ (r + 1) * Up.card`!
      have hdouble : (d - r) * Ir.card ≤ (r + 1) * Up.card := by
        let E : Finset ((Fin d → Bool) × (Fin d → Bool)) :=
          (Ir ×ˢ Up).filter fun p ↦ (hypercubeGraph d).Adj p.1 p.2
        have hE_left : (d - r) * Ir.card ≤ E.card := by
          have h1 : E.card = ∑ x ∈ Ir, (Up.filter fun y ↦ (hypercubeGraph d).Adj x y).card := by
            have hbi : E = Ir.biUnion fun x ↦
                (Up.filter fun y ↦ (hypercubeGraph d).Adj x y).map
                  ⟨fun y ↦ (x, y), fun _ _ h ↦ congrArg Prod.snd h⟩ := by
              ext ⟨x, y⟩
              simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
                Finset.mem_map]
              constructor
              · rintro ⟨⟨hx, hy⟩, hadj⟩; exact ⟨x, hx, y, ⟨hy, hadj⟩, rfl⟩
              · rintro ⟨_, hx, _, ⟨hy, hadj⟩, hEq⟩
                rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                exact ⟨⟨hx, hy⟩, hadj⟩
            rw [hbi, Finset.card_biUnion]
            · refine Finset.sum_congr rfl fun x _ ↦ Finset.card_map _
            · intro x₁ _ x₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]; intro p hp1 hp2
              rcases Finset.mem_map.mp hp1 with ⟨_, _, rfl⟩
              rcases Finset.mem_map.mp hp2 with ⟨_, _, heq⟩
              exact hne (congrArg Prod.fst heq).symm
          rw [h1]
          calc (d - r) * Ir.card = ∑ _x ∈ Ir, (d - r) := by simp [mul_comm]
            _ ≤ ∑ x ∈ Ir, (Up.filter fun y ↦ (hypercubeGraph d).Adj x y).card := by
                refine Finset.sum_le_sum fun x hx ↦ ?_
                have hwx := (Finset.mem_filter.mp hx).2
                have hfalse_card : (Finset.univ.filter fun i : Fin d ↦ x i = false).card =
                    d - r := by
                  have hdisj : Disjoint (Finset.univ.filter fun i : Fin d ↦ x i = true)
                      (Finset.univ.filter fun i : Fin d ↦ x i = false) := by
                    rw [Finset.disjoint_left]; intro i h1 h2
                    exact Bool.false_ne_true.symm
                      ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
                  have hunion : (Finset.univ.filter fun i : Fin d ↦ x i = true) ∪
                      (Finset.univ.filter fun i : Fin d ↦ x i = false) = Finset.univ := by
                    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                      true_and, iff_true]; cases x i <;> simp
                  have htot : (Finset.univ.filter fun i : Fin d ↦ x i = true).card +
                      (Finset.univ.filter fun i : Fin d ↦ x i = false).card = d := by
                    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
                      Fintype.card_fin]
                  rw [hammingWeight_eq_card] at hwx; omega
                rw [← hfalse_card]
                have hsub : (Finset.univ.filter fun i : Fin d ↦ x i = false).image (flipBit x) ⊆
                    Up.filter fun y ↦ (hypercubeGraph d).Adj x y := by
                  intro y hy
                  rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
                  have hxi := (Finset.mem_filter.mp hi).2
                  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
                    ⟨x, hx, flipBit_adj x i⟩⟩, flipBit_adj x i⟩
                  rw [hammingWeight_flipBit_false x i hxi, hwx]
                have hinj : Function.Injective (flipBit x) := fun i j hij ↦ by
                  by_contra hne
                  have := congrFun hij i
                  simp [flipBit_apply_self, flipBit_apply_ne _ hne] at this
                rw [← Finset.card_image_of_injective _ hinj]
                exact Finset.card_le_card hsub
        have hE_right : E.card ≤ (r + 1) * Up.card := by
          have h1 : E.card = ∑ y ∈ Up, (Ir.filter fun x ↦ (hypercubeGraph d).Adj x y).card := by
            have hbi : E = Up.biUnion fun y ↦
                (Ir.filter fun x ↦ (hypercubeGraph d).Adj x y).map
                  ⟨fun x ↦ (x, y), fun _ _ h ↦ congrArg Prod.fst h⟩ := by
              ext ⟨x, y⟩
              simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
                Finset.mem_map]
              constructor
              · rintro ⟨⟨hx, hy⟩, hadj⟩; exact ⟨y, hy, x, ⟨hx, hadj⟩, rfl⟩
              · rintro ⟨_, hy, _, ⟨hx, hadj⟩, hEq⟩
                rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                exact ⟨⟨hx, hy⟩, hadj⟩
            rw [hbi, Finset.card_biUnion]
            · refine Finset.sum_congr rfl fun y _ ↦ Finset.card_map _
            · intro y₁ _ y₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]; intro p hp1 hp2
              rcases Finset.mem_map.mp hp1 with ⟨_, _, rfl⟩
              rcases Finset.mem_map.mp hp2 with ⟨_, _, heq⟩
              exact hne (congrArg Prod.snd heq).symm
          rw [h1]
          calc ∑ y ∈ Up, (Ir.filter fun x ↦ (hypercubeGraph d).Adj x y).card
              ≤ ∑ _y ∈ Up, (r + 1) := by
                refine Finset.sum_le_sum fun y hy ↦ ?_
                have hwy := (Finset.mem_filter.mp hy).2.1
                have hsub : (Ir.filter fun x ↦ (hypercubeGraph d).Adj x y) ⊆
                    (Finset.univ.filter fun i : Fin d ↦ y i = true).image (flipBit y) := by
                  intro x hx
                  rcases Finset.mem_filter.mp hx with ⟨hxIr, hxy⟩
                  have hwx := (Finset.mem_filter.mp hxIr).2
                  rcases (adj_iff_exists_flipBit y x).mp hxy.symm with ⟨i, rfl⟩
                  refine Finset.mem_image.mpr
                    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
                  cases hyi : y i
                  · have := hammingWeight_flipBit_false y i hyi; omega
                  · rfl
                exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by
                  rw [hammingWeight_eq_card] at hwy; omega))
            _ = (r + 1) * Up.card := by simp [mul_comm]
        exact hE_left.trans hE_right
      -- Cardinality of `Lr \ Ir`
      have hIr_sub_Lr : Ir ⊆ Lr := fun x hx ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      have hLr_card : Lr.card = d.choose r := card_hammingLayer d r
      have hdiff_card : (Lr \ Ir).card = d.choose r - Ir.card := by
        rw [Finset.card_sdiff_of_subset hIr_sub_Lr, hLr_card]
      have hIr_le_ch : Ir.card ≤ d.choose r := by
        rw [← hLr_card]; exact Finset.card_le_card hIr_sub_Lr
      -- Also `m ≤ ∑_{j ≤ r} C(d, j)`
      have hm_le_ball : m ≤ ∑ j ∈ Finset.range (r + 1), d.choose j := by
        rw [← card_hammingBall d r, ← hI_card]
        exact Finset.card_le_card fun x hx ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.le_sup' hammingWeight hx⟩
      -- Case split: `2 * r + 1 ≤ d` vs even `d = 2 * r`!
      by_cases hodd_or_lt : 2 * r + 1 ≤ d
      · -- `d - r ≥ r + 1`, so `Ir.card ≤ Up.card`, hence `d.choose r ≤ |δ I|`.
        have hIr_le_Up : Ir.card ≤ Up.card := by
          have hdr : r + 1 ≤ d - r := by omega
          have hmul : (r + 1) * Ir.card ≤ (r + 1) * Up.card :=
            (Nat.mul_le_mul_right _ hdr).trans hdouble
          exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos r)
        have hch_le_bd : d.choose r ≤ (vertexBoundary (hypercubeGraph d) I).card := by omega
        -- By prefix ratio monotonicity, `C(d, d/2) * S_r ≤ C(d, r) * S_{d/2}`.
        have hmono : ∀ s : ℕ, r ≤ s →
            d.choose s * (∑ j ∈ Finset.range (r + 1), d.choose j) ≤
              d.choose r * (∑ j ∈ Finset.range (s + 1), d.choose j) := by
          intro s hs
          induction s with
          | zero =>
            have hr_eq0 : r = 0 := by omega
            rw [hr_eq0]
          | succ s ihs =>
            rcases Nat.eq_or_lt_of_le hs with heq | hlt
            · rw [heq]
            · have h1 := ihs (by omega)
              have h2 := choose_mul_ball_mono d s
              -- `C(d, s+1) * S_r * S_s ≤ C(d, s) * S_{s+1} * S_r ≤ C(d, r) * S_{s+1} * S_s`
              have hS_pos : 0 < ∑ j ∈ Finset.range (s + 1), d.choose j := by
                have h0 : d.choose 0 ≤ ∑ j ∈ Finset.range (s + 1), d.choose j :=
                  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
                simp at h0; omega
              have hmul : d.choose (s + 1) * (∑ j ∈ Finset.range (r + 1), d.choose j) *
                    (∑ j ∈ Finset.range (s + 1), d.choose j) ≤
                  d.choose r * (∑ j ∈ Finset.range (s + 2), d.choose j) *
                    (∑ j ∈ Finset.range (s + 1), d.choose j) := by
                calc d.choose (s + 1) * (∑ j ∈ Finset.range (r + 1), d.choose j) *
                      (∑ j ∈ Finset.range (s + 1), d.choose j)
                    = (d.choose (s + 1) * ∑ j ∈ Finset.range (s + 1), d.choose j) *
                      (∑ j ∈ Finset.range (r + 1), d.choose j) := by ring
                  _ ≤ (d.choose s * ∑ j ∈ Finset.range (s + 2), d.choose j) *
                      (∑ j ∈ Finset.range (r + 1), d.choose j) := Nat.mul_le_mul_right _ h2
                  _ = (d.choose s * ∑ j ∈ Finset.range (r + 1), d.choose j) *
                      (∑ j ∈ Finset.range (s + 2), d.choose j) := by ring
                  _ ≤ (d.choose r * ∑ j ∈ Finset.range (s + 1), d.choose j) *
                      (∑ j ∈ Finset.range (s + 2), d.choose j) := Nat.mul_le_mul_right _ h1
                  _ = d.choose r * (∑ j ∈ Finset.range (s + 2), d.choose j) *
                      (∑ j ∈ Finset.range (s + 1), d.choose j) := by ring
              exact Nat.le_of_mul_le_mul_right hmul hS_pos
        have hball_le_2d : ∑ j ∈ Finset.range (d / 2 + 1), d.choose j ≤ 2 ^ d := by
          rw [← card_hammingBall d (d / 2)]
          exact (Finset.card_le_univ _).trans (by simp)
        have hnat : d.choose (d / 2) * m ≤ (vertexBoundary (hypercubeGraph d) I).card * 2 ^ d := by
          calc d.choose (d / 2) * m
              ≤ d.choose (d / 2) * (∑ j ∈ Finset.range (r + 1), d.choose j) :=
                Nat.mul_le_mul_left _ hm_le_ball
            _ ≤ d.choose r * (∑ j ∈ Finset.range (d / 2 + 1), d.choose j) := hmono (d / 2) hr_le
            _ ≤ (vertexBoundary (hypercubeGraph d) I).card * 2 ^ d :=
                Nat.mul_le_mul hch_le_bd hball_le_2d
        have hreal : (d.choose (d / 2) : ℝ) * (m : ℝ) ≤
            ((vertexBoundary (hypercubeGraph d) I).card : ℝ) * (2 ^ d : ℝ) := by
          exact_mod_cast hnat
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (2 ^ d : ℝ))]
        exact hreal
      · -- Even `d = 2 * r`, `m ≤ 2 ^ (2 * r - 1)`: show `2 * Ir.card ≤ d.choose r`!
        have hd_eq : d = 2 * r := by omega
        have hIr_half : 2 * Ir.card ≤ d.choose r := by
          -- `I` contains `B(r - 1)` AND `Ir` disjointly, and `2 * |B(r - 1)| + C(2r, r) = 2^(2r)`!
          have hdisj_B : Disjoint
              (Finset.univ.filter fun x : Fin d → Bool ↦ hammingWeight x ≤ r - 1) Ir := by
            rw [Finset.disjoint_left]; intro x h1 h2
            have w1 := (Finset.mem_filter.mp h1).2
            have w2 := (Finset.mem_filter.mp h2).2
            omega
          have hsub_I :
              (Finset.univ.filter fun x : Fin d → Bool ↦ hammingWeight x ≤ r - 1) ∪ Ir ⊆ I :=
            Finset.union_subset hBprev_sub (Finset.filter_subset _ _)
          have hsum_I : (Finset.univ.filter fun x : Fin d → Bool ↦ hammingWeight x ≤ r - 1).card +
              Ir.card ≤ m := by
            rw [← Finset.card_union_of_disjoint hdisj_B, ← hI_card]
            exact Finset.card_le_card hsub_I
          -- Symmetry `x ↦ !x` shows `2 * |B(r - 1)| + |L_r| = 2^d`
          have hsym_card : 2 * (Finset.univ.filter fun x : Fin d → Bool ↦
              hammingWeight x ≤ r - 1).card + d.choose r = 2 ^ d := by
            let complF : (Fin d → Bool) ≃ (Fin d → Bool) :=
              { toFun := fun x i ↦ !x i, invFun := fun x i ↦ !x i,
                left_inv := fun x ↦ funext fun i ↦ Bool.not_not _,
                right_inv := fun x ↦ funext fun i ↦ Bool.not_not _ }
            have hhi : (Finset.univ.filter fun x : Fin d → Bool ↦ r < hammingWeight x) =
                (Finset.univ.filter fun x : Fin d → Bool ↦ hammingWeight x ≤ r - 1).image
                  complF := by
              ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              have hcompl_w :
                  ∀ z : Fin d → Bool, hammingWeight z + hammingWeight (complF z) = d :=
                fun z ↦ hammingWeight_add_compl z
              constructor
              · intro hy
                refine ⟨complF y, ?_, complF.apply_symm_apply y⟩
                have := hcompl_w y; omega
              · rintro ⟨x, hx, rfl⟩
                have := hcompl_w x; omega
            have hpart1 : (Finset.univ.filter fun x : Fin d → Bool ↦ hammingWeight x ≤ r - 1).card +
                Lr.card + (Finset.univ.filter fun x : Fin d → Bool ↦ r < hammingWeight x).card =
                2 ^ d := by
              have hdisj1 : Disjoint
                  (Finset.univ.filter fun x : Fin d → Bool ↦ hammingWeight x ≤ r - 1) Lr := by
                rw [Finset.disjoint_left]; intro x h1 h2
                have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
              have hdisj2 : Disjoint
                  ((Finset.univ.filter fun x : Fin d → Bool ↦ hammingWeight x ≤ r - 1) ∪ Lr)
                  (Finset.univ.filter fun x : Fin d → Bool ↦ r < hammingWeight x) := by
                rw [Finset.disjoint_left]; intro x h1 h2
                have w2 := (Finset.mem_filter.mp h2).2
                rcases Finset.mem_union.mp h1 with h | h <;>
                  · have := (Finset.mem_filter.mp h).2; omega
              have hunion : ((Finset.univ.filter fun x : Fin d → Bool ↦ hammingWeight x ≤ r - 1) ∪
                  Lr) ∪ (Finset.univ.filter fun x : Fin d → Bool ↦ r < hammingWeight x) =
                  Finset.univ := by
                ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                  iff_true, Lr]; omega
              rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2,
                hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
            rw [hhi, Finset.card_image_of_injective _ complF.injective, hLr_card] at hpart1
            omega
          have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
          omega
        -- Now `(Lr \ Ir).card + Up.card ≥ C(2r, r) / 2`.
        have hbd_half : d.choose r ≤ 2 * (vertexBoundary (hypercubeGraph d) I).card := by
          have hd_sub : d - r = r := by omega
          rw [hd_sub] at hdouble
          have h1 : (r + 1) * (d.choose r - Ir.card) + r * Ir.card ≤
              (r + 1) * (vertexBoundary (hypercubeGraph d) I).card := by
            have := Nat.mul_le_mul_left (r + 1) hbd_ge_sum
            rw [mul_add, hdiff_card] at this
            omega
          have h2 : (r + 1) * d.choose r ≤
              (r + 1) * (d.choose r - Ir.card) + (r + 1) * Ir.card := by
            rw [← mul_add, Nat.sub_add_cancel hIr_le_ch]
          nlinarith
        have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
        have hch_eq : d.choose (d / 2) = d.choose r := by congr 1; omega
        have hnat : d.choose (d / 2) * m ≤ (vertexBoundary (hypercubeGraph d) I).card * 2 ^ d := by
          rw [hch_eq, h2d]
          calc d.choose r * m ≤ d.choose r * 2 ^ (d - 1) := Nat.mul_le_mul_left _ hShalf
            _ ≤ (2 * (vertexBoundary (hypercubeGraph d) I).card) * 2 ^ (d - 1) :=
                Nat.mul_le_mul_right _ hbd_half
            _ = (vertexBoundary (hypercubeGraph d) I).card * (2 * 2 ^ (d - 1)) := by ring
        have hreal : (d.choose (d / 2) : ℝ) * (m : ℝ) ≤
            ((vertexBoundary (hypercubeGraph d) I).card : ℝ) * (2 ^ d : ℝ) := by
          exact_mod_cast hnat
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (2 ^ d : ℝ))]
        exact hreal
  -- Finish for arbitrary `A`: either `A.card ≤ 2^(d-1)` or `Aᶜ.card ≤ 2^(d-1)`.
  have htot_A : A.card + Aᶜ.card = 2 ^ d := by
    rw [Finset.card_add_card_compl A, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  have hmin_pos : (0 : ℝ) < ((min A.card Aᶜ.card : ℕ) : ℝ) := by
    exact_mod_cast lt_min hAne.card_pos hAcne.card_pos
  rw [le_div_iff₀ hmin_pos]
  have hch_le : (d.choose (d / 2) : ℝ) ≤ (2 ^ d : ℝ) := by
    exact_mod_cast (by
      rw [← Nat.sum_range_choose d]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega)))
  have hle1 : (d.choose (d / 2) : ℝ) / (2 ^ d : ℝ) ≤ 1 :=
    (div_le_one (by positivity : (0 : ℝ) < (2 ^ d : ℝ))).mpr hch_le
  have hhalf_rat : (d.choose (d / 2) : ℝ) / (2 ^ (d + 1) : ℝ) =
      ((d.choose (d / 2) : ℝ) / (2 ^ d : ℝ)) / 2 := by
    rw [pow_succ]; ring
  rw [hhalf_rat]
  by_cases hA_le : A.card ≤ 2 ^ (d - 1)
  · have hmin : min A.card Aᶜ.card = A.card := min_eq_left (by omega)
    rw [hmin]
    have h1 := hmain A hAne.card_pos hA_le
    have hnn : 0 ≤ (d.choose (d / 2) : ℝ) / (2 ^ d : ℝ) * (A.card : ℝ) := by positivity
    linarith
  · -- `Aᶜ.card ≤ 2^(d - 1)`: apply `hmain` to `B := Aᶜ \ δ A`, since `δ B ⊆ δ A`!
    have hAc_le : Aᶜ.card ≤ 2 ^ (d - 1) := by omega
    have hmin : min A.card Aᶜ.card = Aᶜ.card := min_eq_right (by omega)
    rw [hmin]
    let B : Finset (Fin d → Bool) := Aᶜ \ vertexBoundary (hypercubeGraph d) A
    have hbd_sub_Ac : vertexBoundary (hypercubeGraph d) A ⊆ Aᶜ := fun y hy ↦
      Finset.mem_compl.mpr (mem_vertexBoundary_iff.mp hy).1
    have hB_card : B.card + (vertexBoundary (hypercubeGraph d) A).card = Aᶜ.card := by
      have := Finset.card_sdiff_of_subset hbd_sub_Ac
      have := Finset.card_le_card hbd_sub_Ac
      dsimp only [B]; omega
    by_cases hB0 : B.card = 0
    · have hbd_eq : (vertexBoundary (hypercubeGraph d) A).card = Aᶜ.card := by omega
      rw [hbd_eq]
      nlinarith [Nat.cast_nonneg (α := ℝ) Aᶜ.card]
    · have hbdB_sub :
          vertexBoundary (hypercubeGraph d) B ⊆ vertexBoundary (hypercubeGraph d) A := by
        intro y hy
        rcases mem_vertexBoundary_iff.mp hy with ⟨hyB, u, huB, huy⟩
        rcases Finset.mem_sdiff.mp huB with ⟨huAc, hu_notbd⟩
        have hyAc : y ∈ Aᶜ := by
          rw [Finset.mem_compl]; intro hyA
          exact hu_notbd (mem_vertexBoundary_iff.mpr ⟨Finset.mem_compl.mp huAc, y, hyA, huy.symm⟩)
        by_contra hy_notbd
        exact hyB (Finset.mem_sdiff.mpr ⟨hyAc, hy_notbd⟩)
      have hbdB_le : ((vertexBoundary (hypercubeGraph d) B).card : ℝ) ≤
          ((vertexBoundary (hypercubeGraph d) A).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hbdB_sub
      have hB_le : B.card ≤ 2 ^ (d - 1) := by omega
      have h1 := (hmain B (by omega) hB_le).trans hbdB_le
      have hB_cast : (B.card : ℝ) =
          (Aᶜ.card : ℝ) - ((vertexBoundary (hypercubeGraph d) A).card : ℝ) := by
        have : (B.card : ℝ) + ((vertexBoundary (hypercubeGraph d) A).card : ℝ) = (Aᶜ.card : ℝ) := by
          exact_mod_cast hB_card
        linarith
      rw [hB_cast] at h1
      have hbd_nn : (0 : ℝ) ≤ ((vertexBoundary (hypercubeGraph d) A).card : ℝ) := Nat.cast_nonneg _
      nlinarith

/-- Elementary central binomial bounds for all `d ≥ 1`:
`2 ^ d / (2 * √(d + 1)) ≤ C(d, d / 2) ≤ 2 ^ d / √(d / 2 + 1)`. -/
theorem central_choose_bounds {d : ℕ} (hd : 1 ≤ d) :
    (2 ^ d : ℝ) / (2 * Real.sqrt ((d + 1 : ℕ) : ℝ)) ≤ (d.choose (d / 2) : ℝ) ∧
      (d.choose (d / 2) : ℝ) ≤ (2 ^ d : ℝ) / Real.sqrt (((d / 2 + 1 : ℕ) : ℝ)) := by
  -- Wallis product induction: `4^k / √(4 * k + 1) ≤ C(2k, k) ≤ 4^k / √(2 * k + 1)`.
  have heven : ∀ k : ℕ,
      (4 ^ k : ℝ) / Real.sqrt (4 * (k : ℝ) + 1) ≤ ((2 * k).choose k : ℝ) ∧
      ((2 * k).choose k : ℝ) ≤ (4 ^ k : ℝ) / Real.sqrt (2 * (k : ℝ) + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : (((2 * (k + 1)).choose (k + 1) : ℕ) : ℝ) =
          (((2 * k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * (2 * ((2 * k).choose k : ℝ)) := by
        have h1 : (2 * k + 2).choose (k + 1) * (k + 1) = (2 * k + 1).choose k * (2 * k + 2) := by
          have := Nat.add_one_mul_choose_eq (2 * k + 1) k
          linarith
        have h2 : (2 * k + 1).choose k * (k + 1) = (2 * k).choose k * (2 * k + 1) := by
          have hsym : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
            rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
            congr 1; omega
          have hpas : (2 * k + 1).choose (k + 1) = (2 * k).choose k + (2 * k).choose (k + 1) :=
            Nat.choose_succ_succ (2 * k) k
          have hrat : (2 * k).choose (k + 1) * (k + 1) = (2 * k).choose k * k := by
            simpa [show 2 * k - k = k by omega] using Nat.choose_succ_right_eq (2 * k) k
          nlinarith
        have h3 : (2 * (k + 1)).choose (k + 1) * (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
          have h22 : 2 * (k + 1) = 2 * k + 2 := by ring
          rw [h22]
          have : (2 * k + 2).choose (k + 1) * (k + 1) * (k + 1) =
              2 * (2 * k + 1) * (2 * k).choose k * (k + 1) := by nlinarith
          exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) this
        have h3R : (((2 * (k + 1)).choose (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
            2 * ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).choose k : ℝ) := by exact_mod_cast h3
        have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        rw [div_mul_eq_mul_div, eq_div_iff hkpos.ne']
        linarith
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h4k : (4 ^ (k + 1) : ℝ) = 4 * (4 ^ k : ℝ) := by ring
      constructor
      · have hlow := ih.1
        have hsq_in : (2 * (k : ℝ) + 2) ^ 2 * (4 * (k : ℝ) + 1) ≤
            (2 * (k : ℝ) + 1) ^ 2 * (4 * ((k + 1 : ℕ) : ℝ) + 1) := by
          push_cast; nlinarith
        have hsqrt_in : (2 * (k : ℝ) + 2) * Real.sqrt (4 * (k : ℝ) + 1) ≤
            (2 * (k : ℝ) + 1) * Real.sqrt (4 * ((k + 1 : ℕ) : ℝ) + 1) := by
          have hL : ((2 * (k : ℝ) + 2) * Real.sqrt (4 * (k : ℝ) + 1)) ^ 2 =
              (2 * (k : ℝ) + 2) ^ 2 * (4 * (k : ℝ) + 1) := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]
          have hR : ((2 * (k : ℝ) + 1) * Real.sqrt (4 * ((k + 1 : ℕ) : ℝ) + 1)) ^ 2 =
              (2 * (k : ℝ) + 1) ^ 2 * (4 * ((k + 1 : ℕ) : ℝ) + 1) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
          by_contra hlt; push Not at hlt
          have hmul := mul_lt_mul'' hlt hlt (by positivity) (by positivity)
          have hsq1 : ((2 * (k : ℝ) + 1) * Real.sqrt (4 * ((k + 1 : ℕ) : ℝ) + 1)) ^ 2 <
              ((2 * (k : ℝ) + 2) * Real.sqrt (4 * (k : ℝ) + 1)) ^ 2 := by
            simpa only [sq] using hmul
          linarith
        rw [hstep, h4k]
        have hrat : (4 : ℝ) / Real.sqrt (4 * ((k + 1 : ℕ) : ℝ) + 1) ≤
            (((2 * k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
              (2 / Real.sqrt (4 * (k : ℝ) + 1)) := by
          have hs1 : 0 < Real.sqrt (4 * ((k + 1 : ℕ) : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
          have hs2 : 0 < Real.sqrt (4 * (k : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
          have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          rw [div_mul_div_comm, div_le_div_iff₀ hs1 (by positivity)]
          push_cast at hsqrt_in ⊢
          nlinarith
        calc 4 * (4 ^ k : ℝ) / Real.sqrt (4 * ((k + 1 : ℕ) : ℝ) + 1)
            = (4 / Real.sqrt (4 * ((k + 1 : ℕ) : ℝ) + 1)) * (4 ^ k : ℝ) := by ring
          _ ≤ ((((2 * k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
                (2 / Real.sqrt (4 * (k : ℝ) + 1))) * (4 ^ k : ℝ) :=
              mul_le_mul_of_nonneg_right hrat (by positivity)
          _ = (((2 * k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
                (2 * ((4 ^ k : ℝ) / Real.sqrt (4 * (k : ℝ) + 1))) := by ring
          _ ≤ (((2 * k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * (2 * ((2 * k).choose k : ℝ)) := by
              gcongr
      · have hup := ih.2
        have hsq_in : (2 * (k : ℝ) + 1) ^ 2 * (2 * ((k + 1 : ℕ) : ℝ) + 1) ≤
            (2 * (k : ℝ) + 2) ^ 2 * (2 * (k : ℝ) + 1) := by
          push_cast; nlinarith
        have hsqrt_in : (2 * (k : ℝ) + 1) * Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1) ≤
            (2 * (k : ℝ) + 2) * Real.sqrt (2 * (k : ℝ) + 1) := by
          have hL : ((2 * (k : ℝ) + 1) * Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1)) ^ 2 =
              (2 * (k : ℝ) + 1) ^ 2 * (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hR : ((2 * (k : ℝ) + 2) * Real.sqrt (2 * (k : ℝ) + 1)) ^ 2 =
              (2 * (k : ℝ) + 2) ^ 2 * (2 * (k : ℝ) + 1) := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]
          by_contra hlt; push Not at hlt
          have hmul := mul_lt_mul'' hlt hlt (by positivity) (by positivity)
          have hsq1 : ((2 * (k : ℝ) + 2) * Real.sqrt (2 * (k : ℝ) + 1)) ^ 2 <
              ((2 * (k : ℝ) + 1) * Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1)) ^ 2 := by
            simpa only [sq] using hmul
          linarith
        rw [hstep, h4k]
        have hrat : (((2 * k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
              (2 / Real.sqrt (2 * (k : ℝ) + 1)) ≤
            (4 : ℝ) / Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
          have hs1 : 0 < Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
          have hs2 : 0 < Real.sqrt (2 * (k : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
          have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hs1]
          push_cast at hsqrt_in ⊢
          nlinarith
        calc (((2 * k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * (2 * ((2 * k).choose k : ℝ))
            ≤ (((2 * k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
                (2 * ((4 ^ k : ℝ) / Real.sqrt (2 * (k : ℝ) + 1))) := by gcongr
          _ = ((((2 * k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
                (2 / Real.sqrt (2 * (k : ℝ) + 1))) * (4 ^ k : ℝ) := by ring
          _ ≤ (4 / Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1)) * (4 ^ k : ℝ) :=
              mul_le_mul_of_nonneg_right hrat (by positivity)
          _ = 4 * (4 ^ k : ℝ) / Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1) := by ring
  -- Deduce for general `d` (even `2 * k` or odd `2 * k + 1`)
  rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by ring
    rw [h2k, show (2 * k) / 2 = k by omega]
    have h4 : (2 ^ (2 * k) : ℝ) = (4 ^ k : ℝ) := by
      rw [pow_mul]; norm_num
    rw [h4]
    rcases heven k with ⟨hL, hU⟩
    constructor
    · refine le_trans ?_ hL
      have hsq : Real.sqrt (4 * (k : ℝ) + 1) ≤ 2 * Real.sqrt ((2 * k + 1 : ℕ) : ℝ) := by
        have h1 : (4 * (k : ℝ) + 1) ≤ 4 * ((2 * k + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h2 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
        exact h2
      gcongr
    · refine hU.trans ?_
      have hsq : Real.sqrt (((k + 1 : ℕ) : ℝ)) ≤ Real.sqrt (2 * (k : ℝ) + 1) := by
        apply Real.sqrt_le_sqrt; push_cast; linarith
      gcongr
  · rw [show (2 * k + 1) / 2 = k by omega]
    -- `(2k + 1).choose k = (2k + 2).choose (k + 1) / 2`!
    have hodd_eq : 2 * (2 * k + 1).choose k = (2 * (k + 1)).choose (k + 1) := by
      have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
        rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]; congr 1; omega
      have hpas := Nat.choose_succ_succ (2 * k + 1) k
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, hpas, hsym]; ring
    have hoddR : ((2 * k + 1).choose k : ℝ) = (((2 * (k + 1)).choose (k + 1) : ℕ) : ℝ) / 2 := by
      have : (2 : ℝ) * ((2 * k + 1).choose k : ℝ) = (((2 * (k + 1)).choose (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast hodd_eq
      linarith
    have h2pow : (2 ^ (2 * k + 1) : ℝ) = (4 ^ (k + 1) : ℝ) / 2 := by
      rw [pow_succ, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, pow_succ]; ring
    rw [hoddR, h2pow]
    rcases heven (k + 1) with ⟨hL, hU⟩
    constructor
    · have h1 : (4 ^ (k + 1) : ℝ) / Real.sqrt (4 * ((k + 1 : ℕ) : ℝ) + 1) / 2 ≤
          (((2 * (k + 1)).choose (k + 1) : ℕ) : ℝ) / 2 := by gcongr
      refine le_trans ?_ h1
      rw [div_div, div_div, mul_comm (Real.sqrt (4 * ((k + 1 : ℕ) : ℝ) + 1)) 2]
      have hsq : Real.sqrt (4 * ((k + 1 : ℕ) : ℝ) + 1) ≤
          2 * Real.sqrt ((2 * k + 1 + 1 : ℕ) : ℝ) := by
        have hle : 4 * ((k + 1 : ℕ) : ℝ) + 1 ≤ 4 * ((2 * k + 1 + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        have h2 := Real.sqrt_le_sqrt hle
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
        exact h2
      gcongr
    · have h1 : (((2 * (k + 1)).choose (k + 1) : ℕ) : ℝ) / 2 ≤
          (4 ^ (k + 1) : ℝ) / Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1) / 2 := by gcongr
      refine h1.trans ?_
      rw [div_div, div_div, mul_comm (2 : ℝ) (Real.sqrt (((k + 1 : ℕ) : ℝ)))]
      have hsq : Real.sqrt (((k + 1 : ℕ) : ℝ)) ≤ Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
        apply Real.sqrt_le_sqrt; push_cast; linarith
      gcongr

/-- **Hypercube vertex expansion upper bound (`main.tex` L813–815)**:
taking the Hamming ball `X = {x | hammingWeight x ≤ d / 2}` yields
`c(Q_d) ≤ 4 * C(d, d / 2) / 2^d ≤ 4 / √(d / 2 + 1)`. -/
theorem vertexExpansion_hypercube_le {d : ℕ} (hd : 1 ≤ d) :
    vertexExpansion (hypercubeGraph d) ≤ 4 * (d.choose (d / 2) : ℝ) / (2 ^ d : ℝ) := by
  let X : Finset (Fin d → Bool) := Finset.univ.filter fun x ↦ hammingWeight x ≤ d / 2
  have hXne : X.Nonempty := ⟨fun _ ↦ false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [hammingWeight_const_false]; omega⟩⟩
  have hXcne : Xᶜ.Nonempty := ⟨fun _ ↦ true, Finset.mem_compl.mpr (by
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    rw [hammingWeight_const_true]; omega)⟩
  have hle := vertexExpansion_le_div (G := hypercubeGraph d) hXne hXcne
  -- `δ X ⊆ L_{d/2 + 1}`, so `|δ X| ≤ C(d, d / 2 + 1) ≤ C(d, d / 2)`!
  have hbd_le : (vertexBoundary (hypercubeGraph d) X).card ≤ d.choose (d / 2) := by
    have hsub : vertexBoundary (hypercubeGraph d) X ⊆
        Finset.univ.filter fun y : Fin d → Bool ↦ hammingWeight y = d / 2 + 1 := by
      intro y hy
      rcases mem_vertexBoundary_iff.mp hy with ⟨hyX, x, hxX, hxy⟩
      have hwx := (Finset.mem_filter.mp hxX).2
      have hwy : d / 2 < hammingWeight y := by
        by_contra h; push Not at h
        exact hyX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rcases (adj_iff_exists_flipBit x y).mp hxy with ⟨i, rfl⟩
      cases hxi : x i
      · have := hammingWeight_flipBit_false x i hxi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      · have := hammingWeight_flipBit_true x i hxi; omega
    have h1 := (Finset.card_le_card hsub).trans (card_hammingLayer d (d / 2 + 1)).le
    have h2 : d.choose (d / 2 + 1) ≤ d.choose (d / 2) := by
      have hrat := Nat.choose_succ_right_eq d (d / 2)
      have : d - d / 2 ≤ d / 2 + 1 := by omega
      have hmul : d.choose (d / 2 + 1) * (d / 2 + 1) ≤ d.choose (d / 2) * (d / 2 + 1) := by
        nlinarith
      exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos _)
    exact h1.trans h2
  -- Show `2 ^ d ≤ 4 * min X.card Xᶜ.card`!
  have hmin_ge : 2 ^ d ≤ 4 * min X.card Xᶜ.card := by
    let complF : (Fin d → Bool) ≃ (Fin d → Bool) :=
      { toFun := fun x i ↦ !x i, invFun := fun x i ↦ !x i,
        left_inv := fun x ↦ funext fun i ↦ Bool.not_not _,
        right_inv := fun x ↦ funext fun i ↦ Bool.not_not _ }
    have hcompl_w : ∀ z : Fin d → Bool, hammingWeight z + hammingWeight (complF z) = d :=
      fun z ↦ hammingWeight_add_compl z
    have htot : X.card + Xᶜ.card = 2 ^ d := by
      rw [Finset.card_add_card_compl X, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hXc_le_X : Xᶜ.card ≤ X.card := by
      have hsub : Xᶜ.image complF ⊆ X := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        have hwx : d / 2 < hammingWeight x := by
          by_contra h; push Not at h
          exact Finset.mem_compl.mp hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have := hcompl_w x
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injective _ complF.injective] at this
    rw [min_eq_right hXc_le_X]
    -- Show `2 ^ d ≤ 4 * Xᶜ.card` (exact `2 * Xᶜ.card = 2^d` if `d` odd, and
    -- `2 * Xᶜ.card = 2^d - C(d, d/2) ≥ 2^(d-1)` if `d` even!)
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk1 : 1 ≤ k := by omega
      have h2k : k + k = 2 * k := by ring
      -- `X \ (L_k) = Xᶜ.image complF`, so `2 * Xᶜ.card + C(2k, k) = 2^(2k)`!
      have hX_split : X.card = Xᶜ.card + (k + k).choose k := by
        have hdisj : Disjoint (Xᶜ.image complF)
            (Finset.univ.filter fun x : Fin (k + k) → Bool ↦ hammingWeight x = k) := by
          rw [Finset.disjoint_left]; intro y h1 h2
          rcases Finset.mem_image.mp h1 with ⟨x, hx, rfl⟩
          have hwx : (k + k) / 2 < hammingWeight x := by
            by_contra h; push Not at h
            exact Finset.mem_compl.mp hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hwy := (Finset.mem_filter.mp h2).2
          have := hcompl_w x; omega
        have hunion : X = Xᶜ.image complF ∪
            (Finset.univ.filter fun x : Fin (k + k) → Bool ↦ hammingWeight x = k) := by
          ext y
          simp only [X, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image, Finset.mem_compl]
          constructor
          · intro hy
            by_cases hyk : hammingWeight y = k
            · exact Or.inr hyk
            · refine Or.inl ⟨complF y, ?_, complF.apply_symm_apply y⟩
              have := hcompl_w y; omega
          · rintro (⟨x, hx, rfl⟩ | hyk)
            · have := hcompl_w x; omega
            · omega
        conv_lhs => rw [hunion]
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ complF.injective, card_hammingLayer]
      -- `C(2k, k) = C(2k - 1, k - 1) + C(2k - 1, k) ≤ 2^(2k - 1)` via two terms of `sum_range`.
      have hch_half : 2 * (k + k).choose k ≤ 2 ^ (k + k) := by
        have hpas : (k + k).choose k = (k + k - 1).choose (k - 1) + (k + k - 1).choose k := by
          have h1 : k + k = (k + k - 1) + 1 := by omega
          have h2 : k = (k - 1) + 1 := by omega
          calc (k + k).choose k
              = ((k + k - 1) + 1).choose ((k - 1) + 1) := by rw [← h1, ← h2]
            _ = (k + k - 1).choose (k - 1) + (k + k - 1).choose ((k - 1) + 1) :=
                Nat.choose_succ_succ _ _
            _ = (k + k - 1).choose (k - 1) + (k + k - 1).choose k := by rw [← h2]
        have htwo : (k + k - 1).choose (k - 1) + (k + k - 1).choose k ≤ 2 ^ (k + k - 1) := by
          rw [← Nat.sum_range_choose (k + k - 1)]
          have hsub : ({k - 1, k} : Finset ℕ) ⊆ Finset.range (k + k - 1 + 1) := by
            intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rw [Finset.mem_range]; rcases hj with rfl | rfl <;> omega
          have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun j ↦ (k + k - 1).choose j) hsub (fun _ _ _ ↦ Nat.zero_le _)
          rw [Finset.sum_pair (by omega : k - 1 ≠ k)] at hsum_le
          exact hsum_le
        have hpow : 2 ^ (k + k) = 2 * 2 ^ (k + k - 1) := by
          conv_lhs => rw [show k + k = (k + k - 1) + 1 by omega, pow_succ']
        omega
      omega
    · have hX_eq_Xc : X.card = Xᶜ.card := by
        have hbij : X = Xᶜ.image complF := by
          ext y
          simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_compl]
          constructor
          · intro hy
            refine ⟨complF y, ?_, complF.apply_symm_apply y⟩
            have := hcompl_w y; omega
          · rintro ⟨x, hx, rfl⟩
            have := hcompl_w x; omega
        conv_lhs => rw [hbij]
        rw [Finset.card_image_of_injective _ complF.injective]
      omega
  have hmin_pos : (0 : ℝ) < ((min X.card Xᶜ.card : ℕ) : ℝ) := by
    exact_mod_cast lt_min hXne.card_pos hXcne.card_pos
  have hminR : (2 ^ d : ℝ) ≤ 4 * ((min X.card Xᶜ.card : ℕ) : ℝ) := by exact_mod_cast hmin_ge
  have hbdR : ((vertexBoundary (hypercubeGraph d) X).card : ℝ) ≤ (d.choose (d / 2) : ℝ) := by
    exact_mod_cast hbd_le
  refine hle.trans ?_
  rw [div_le_div_iff₀ hmin_pos (by positivity : (0 : ℝ) < (2 ^ d : ℝ))]
  calc ((vertexBoundary (hypercubeGraph d) X).card : ℝ) * (2 ^ d : ℝ)
      ≤ (d.choose (d / 2) : ℝ) * (4 * ((min X.card Xᶜ.card : ℕ) : ℝ)) :=
        mul_le_mul hbdR hminR (by positivity) (by positivity)
    _ = 4 * (d.choose (d / 2) : ℝ) * ((min X.card Xᶜ.card : ℕ) : ℝ) := by ring

/-- **Section 6.4 (`main.tex` L816–819)**: on the `d`-dimensional hypercube `Q_d` (`d ≥ 1`),
`rt_LOCC(Q_d) ≥ (1 / 2) * √(d / 2 + 1) - 1 = Ω(√d)` and
`adv(Q_d) ≤ 16 * √(d + 1) = O(√d) = O(√(log N))` for all ancilla counts `a : ℕ`. -/
theorem worstLOCCRoutingTime_hypercube_ge {d : ℕ} (hd : 1 ≤ d) (a : ℕ) :
    Real.sqrt (((d / 2 + 1 : ℕ) : ℝ)) / 2 - 1 ≤
      (worstLOCCRoutingTime (hypercubeGraph d) a : ℝ) := by
  have hconn := hypercubeGraph_connected d
  have hcard : 2 ≤ Fintype.card (Fin d → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hd)
  have hcut := two_div_vertexExpansion_sub_one_le_worstLOCCRoutingTime hconn hcard a
  have hc_pos := vertexExpansion_pos hconn hcard
  have hc_le := vertexExpansion_hypercube_le hd
  have hch_ub := (central_choose_bounds hd).2
  have hc_sqrt : vertexExpansion (hypercubeGraph d) ≤ 4 / Real.sqrt (((d / 2 + 1 : ℕ) : ℝ)) := by
    refine hc_le.trans ?_
    have h2pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
    rw [div_le_iff₀ h2pos]
    calc 4 * (d.choose (d / 2) : ℝ)
        ≤ 4 * ((2 ^ d : ℝ) / Real.sqrt (((d / 2 + 1 : ℕ) : ℝ))) := by gcongr
      _ = 4 / Real.sqrt (((d / 2 + 1 : ℕ) : ℝ)) * (2 ^ d : ℝ) := by ring
  have hinv : Real.sqrt (((d / 2 + 1 : ℕ) : ℝ)) / 2 ≤ 2 / vertexExpansion (hypercubeGraph d) := by
    have hs_pos : 0 < Real.sqrt (((d / 2 + 1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_div_iff₀ (by norm_num) hc_pos]
    have := mul_le_mul_of_nonneg_left hc_sqrt hs_pos.le
    rw [mul_div_cancel₀ _ hs_pos.ne'] at this
    linarith
  linarith

theorem teleAdvantage_hypercube_le {d : ℕ} (hd : 1 ≤ d) (a : ℕ) :
    teleAdvantage (hypercubeGraph d) a ≤ 16 * Real.sqrt ((d + 1 : ℕ) : ℝ) := by
  have hconn := hypercubeGraph_connected d
  have hcard : 2 ≤ Fintype.card (Fin d → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hd)
  have hswap : (worstSwapRoutingTime (hypercubeGraph d) a : ℝ) ≤ 2 * (d : ℝ) := by
    exact_mod_cast (worstSwapRoutingTime_hypercube_bounds hd a).2
  -- Use `1 / c(Q_d) ≤ worstTeleRoutingTime (hypercubeGraph d) a` (from `GeneralBounds.lean`!)
  -- giving `√(d / 2 + 1) / 4 ≤ worstTeleRoutingTime` with NO `- 1` subtraction!
  have htele_ge : Real.sqrt (((d / 2 + 1 : ℕ) : ℝ)) / 4 ≤
      (worstTeleRoutingTime (hypercubeGraph d) a : ℝ) := by
    have hinv_c := inv_vertexExpansion_le_worstTeleRoutingTime hconn hcard a
    have hc_pos := vertexExpansion_pos hconn hcard
    have hc_le := vertexExpansion_hypercube_le hd
    have hch_ub := (central_choose_bounds hd).2
    have hc_sqrt : vertexExpansion (hypercubeGraph d) ≤ 4 / Real.sqrt (((d / 2 + 1 : ℕ) : ℝ)) := by
      refine hc_le.trans ?_
      have h2pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
      rw [div_le_iff₀ h2pos]
      calc 4 * (d.choose (d / 2) : ℝ)
          ≤ 4 * ((2 ^ d : ℝ) / Real.sqrt (((d / 2 + 1 : ℕ) : ℝ))) := by gcongr
        _ = 4 / Real.sqrt (((d / 2 + 1 : ℕ) : ℝ)) * (2 ^ d : ℝ) := by ring
    have hs_pos : 0 < Real.sqrt (((d / 2 + 1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have h1 : Real.sqrt (((d / 2 + 1 : ℕ) : ℝ)) / 4 ≤ 1 / vertexExpansion (hypercubeGraph d) := by
      rw [div_le_div_iff₀ (by norm_num) hc_pos]
      have := mul_le_mul_of_nonneg_left hc_sqrt hs_pos.le
      rw [mul_div_cancel₀ _ hs_pos.ne'] at this
      linarith
    exact h1.trans hinv_c
  have htele_pos : (0 : ℝ) < (worstTeleRoutingTime (hypercubeGraph d) a : ℝ) :=
    lt_of_lt_of_le (by positivity) htele_ge
  rw [teleAdvantage_eq, div_le_iff₀ htele_pos]
  -- Need `2 * d ≤ 16 * √(d + 1) * (√(d / 2 + 1) / 4) = 4 * √((d + 1) * (d / 2 + 1))`
  -- Since `d ≤ 2 * (d / 2 + 1)` and `d ≤ d + 1`, `d^2 ≤ 2 * (d + 1) * (d / 2 + 1)`, so
  -- `2 * d ≤ 4 * √((d + 1) * (d / 2 + 1))` (squaring: `4 d^2 ≤ 16 (d + 1)(d / 2 + 1)`)!!
  have hsq : (2 * (d : ℝ)) ≤
      16 * Real.sqrt ((d + 1 : ℕ) : ℝ) * (Real.sqrt (((d / 2 + 1 : ℕ) : ℝ)) / 4) := by
    have hd_le1 : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hd_le2 : (d : ℝ) ≤ 2 * (((d / 2 + 1 : ℕ) : ℝ)) := by
      have : d ≤ 2 * (d / 2 + 1) := by omega
      exact_mod_cast this
    have hprod : (2 * (d : ℝ)) ^ 2 ≤
        (4 * (Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.sqrt (((d / 2 + 1 : ℕ) : ℝ)))) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    have h4 : 2 * (d : ℝ) ≤
        4 * (Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.sqrt (((d / 2 + 1 : ℕ) : ℝ))) := by
      by_contra hlt; push Not at hlt
      have hmul := mul_lt_mul'' hlt hlt (by positivity) (by positivity)
      have hsq1 : (4 * (Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.sqrt (((d / 2 + 1 : ℕ) : ℝ)))) ^ 2 <
          (2 * (d : ℝ)) ^ 2 := by simpa only [sq] using hmul
      linarith
    linarith
  calc (worstSwapRoutingTime (hypercubeGraph d) a : ℝ)
      ≤ 2 * (d : ℝ) := hswap
    _ ≤ 16 * Real.sqrt ((d + 1 : ℕ) : ℝ) * (Real.sqrt (((d / 2 + 1 : ℕ) : ℝ)) / 4) := hsq
    _ ≤ 16 * Real.sqrt ((d + 1 : ℕ) : ℝ) * (worstTeleRoutingTime (hypercubeGraph d) a : ℝ) := by
        gcongr

end HypercubeExpansion

end Papers.arxiv_2204_04185
