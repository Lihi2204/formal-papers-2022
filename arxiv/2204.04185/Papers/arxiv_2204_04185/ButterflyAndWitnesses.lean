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

public import Papers.arxiv_2204_04185.HypercubeRouting
public import Papers.arxiv_2204_04185.ExpanderRouting
public import Papers.arxiv_2204_04185.WheelExamples

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclic Butterfly Graphs (Section 6.5) and Concrete Non-Vacuity Witnesses

Formalizes Section 6.5 (`main.tex` L825–838) of *Quantum Routing with Teleportation*
(`arXiv:2204.04185`) for the cyclic butterfly graph `B_r` (`cyclicButterfly r`, `N = r * 2^r`):
- `4`-regularity (`r ≥ 3`), connectivity, and diameter `≤ 2 * r = O(log N)`,
- vertex expansion `c(B_r) ≤ 2 / r` via the bit-0 bipartition `|X| = r * 2^(r - 1)`, `|δ X| ≤ 2^r`,
- LOCC cut lower bound `r - 1 ≤ rt_LOCC(B_r)`,
- Beneš-network swap routing `rt_swap(B_r) ≤ 8 * r` (`r ≥ 3`, `1 ≤ a`) via Hall row–column–row
  factorization and 3-step cyclic butterfly-shifts, yielding `adv(B_r) ≤ 16 = O(1)`.

Also collects unconditional concrete non-vacuity witness theorems instantiating the standing
hypotheses of every headline theorem on concrete non-degenerate graphs (`K_4`, `P_4`, `W_5`,
`L(3)`, `P_4^{□ 2}`, `Q_3`, `B_3`).

## Main results

* `Papers.arxiv_2204_04185.cyclicButterfly_isRegularOfDegree`: `B_r` is `4`-regular (`r ≥ 3`).
* `Papers.arxiv_2204_04185.cyclicButterfly_connected`,
  `Papers.arxiv_2204_04185.cyclicButterfly_diam_le`: `B_r` is connected with `diam ≤ 2 * r`.
* `Papers.arxiv_2204_04185.vertexExpansion_cyclicButterfly_le`: `c(B_r) ≤ 2 / r` (`r ≥ 2`).
* `Papers.arxiv_2204_04185.worstLOCCRoutingTime_cyclicButterfly_ge`: `r - 1 ≤ rt_LOCC(B_r)`.
* `Papers.arxiv_2204_04185.worstSwapRoutingTime_cyclicButterfly_le`: `rt_swap(B_r) ≤ 8 * r`.
* `Papers.arxiv_2204_04185.teleAdvantage_cyclicButterfly_le`: `adv(B_r) ≤ 16` (`O(1)`).
* `Papers.arxiv_2204_04185.headline_theorems_nonvacuity_witness`: concrete joint witnesses.
-/

public section

namespace Papers.arxiv_2204_04185

open SimpleGraph

/-! ### 1. Cyclic Butterfly Structural Properties (`B_r`: Degree 4, Diameter `≤ 2r`, `c ≤ 2/r`) -/

section CyclicButterflyBasics

private def nextCol {r : ℕ} (hr : 1 ≤ r) (i : Fin r) : Fin r :=
  ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩

private def prevCol {r : ℕ} (hr : 1 ≤ r) (i : Fin r) : Fin r :=
  ⟨(i.1 + r - 1) % r, Nat.mod_lt _ (by omega)⟩

private theorem nextCol_prevCol {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    nextCol hr (prevCol hr i) = i := by
  apply Fin.ext
  dsimp only [nextCol, prevCol]
  have hi := i.isLt
  by_cases h0 : i.1 = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : r - 1 < r),
      show r - 1 + 1 = r by omega, Nat.mod_self]
  · have h1 : i.1 + r - 1 = (i.1 - 1) + r := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 - 1 < r),
      show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi]

private theorem prevCol_nextCol {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    prevCol hr (nextCol hr i) = i := by
  apply Fin.ext
  dsimp only [nextCol, prevCol]
  have hi := i.isLt
  by_cases hlast : i.1 + 1 = r
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : r - 1 < r)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < r),
      show i.1 + 1 + r - 1 = i.1 + r by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private theorem nextCol_ne_self {r : ℕ} (hr : 2 ≤ r) (i : Fin r) : nextCol (by omega) i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [nextCol] at hv
  have hi := i.isLt
  by_cases hlast : i.1 + 1 = r
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

private theorem nextCol_ne_prevCol {r : ℕ} (hr : 3 ≤ r) (i : Fin r) :
    nextCol (by omega) i ≠ prevCol (by omega) i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [nextCol, prevCol] at hv
  have hi := i.isLt
  by_cases h0 : i.1 = 0
  · rw [h0] at hv
    simp only [zero_add, Nat.mod_eq_of_lt (by omega : 1 < r),
      Nat.mod_eq_of_lt (by omega : r - 1 < r)] at hv
    omega
  · by_cases hlast : i.1 + 1 = r
    · rw [hlast, Nat.mod_self] at hv
      have h1 : i.1 + r - 1 = (i.1 - 1) + r := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 - 1 < r)] at hv
      omega
    · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < r)] at hv
      have h1 : i.1 + r - 1 = (i.1 - 1) + r := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 - 1 < r)] at hv
      omega

private theorem cyclicButterfly_adj_same {r : ℕ} (hr : 2 ≤ r) (w : Fin r → Bool) (i : Fin r) :
    (cyclicButterfly r).Adj (w, i) (w, nextCol (by omega) i) := by
  rw [cyclicButterfly_adj_iff]
  refine ⟨fun h ↦ nextCol_ne_self hr i (congrArg Prod.snd h).symm, Or.inl ⟨rfl, fun _ _ ↦ rfl⟩⟩

private theorem cyclicButterfly_adj_flip {r : ℕ} (hr : 2 ≤ r) (w : Fin r → Bool) (i : Fin r) :
    (cyclicButterfly r).Adj (w, i) (flipBit w i, nextCol (by omega) i) := by
  rw [cyclicButterfly_adj_iff]
  refine ⟨fun h ↦ nextCol_ne_self hr i (congrArg Prod.snd h).symm,
    Or.inl ⟨rfl, fun k hk ↦ (flipBit_apply_ne w hk).symm⟩⟩

private theorem flipBit_ne_self {r : ℕ} (w : Fin r → Bool) (i : Fin r) : flipBit w i ≠ w := by
  intro h
  have := congrFun h i
  rw [flipBit_apply_self] at this
  exact Bool.not_ne_self _ this

/-- **Section 6.5 (`main.tex` L830)**: the cyclic butterfly `B_r` (`r ≥ 3`) is `4`-regular. -/
theorem cyclicButterfly_isRegularOfDegree {r : ℕ} (hr : 3 ≤ r) :
    (cyclicButterfly r).IsRegularOfDegree 4 := by
  intro ⟨w, i⟩
  have hr1 : 1 ≤ r := by omega
  have hr2 : 2 ≤ r := by omega
  let p1 : (Fin r → Bool) × Fin r := (w, nextCol hr1 i)
  let p2 : (Fin r → Bool) × Fin r := (flipBit w i, nextCol hr1 i)
  let p3 : (Fin r → Bool) × Fin r := (w, prevCol hr1 i)
  let p4 : (Fin r → Bool) × Fin r := (flipBit w (prevCol hr1 i), prevCol hr1 i)
  have hnb : (cyclicButterfly r).neighborFinset (w, i) = {p1, p2, p3, p4} := by
    ext ⟨v, j⟩
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    dsimp only [p1, p2, p3, p4]
    constructor
    · intro hadj
      rcases (cyclicButterfly_adj_iff r (w, i) (v, j)).mp hadj with
        ⟨_, ⟨hnext, hagree⟩ | ⟨hprev, hagree⟩⟩
      · have hj : j = nextCol hr1 i := Fin.ext hnext.symm
        cases hvi : Bool.eq_or_eq_not (v i) (w i) with
        | inl hEq =>
          left; refine Prod.ext (funext fun k ↦ ?_) hj
          by_cases hki : k = i
          · subst hki; exact hEq
          · exact (hagree k hki).symm
        | inr hNe =>
          right; left; refine Prod.ext (funext fun k ↦ ?_) hj
          dsimp only
          by_cases hki : k = i
          · subst hki; rw [flipBit_apply_self]; exact hNe
          · rw [flipBit_apply_ne w hki]; exact (hagree k hki).symm
      · have hj_next : nextCol hr1 j = i := Fin.ext hprev
        have hj : j = prevCol hr1 i := by rw [← hj_next, prevCol_nextCol]
        subst hj
        cases hvi : Bool.eq_or_eq_not (v (prevCol hr1 i)) (w (prevCol hr1 i)) with
        | inl hEq =>
          right; right; left; refine Prod.ext (funext fun k ↦ ?_) rfl
          by_cases hk : k = prevCol hr1 i
          · subst hk; exact hEq
          · exact hagree k hk
        | inr hNe =>
          right; right; right; refine Prod.ext (funext fun k ↦ ?_) rfl
          dsimp only
          by_cases hk : k = prevCol hr1 i
          · subst hk; rw [flipBit_apply_self]; exact hNe
          · rw [flipBit_apply_ne w hk]; exact hagree k hk
    · rintro (h | h | h | h) <;> rw [h]
      · exact cyclicButterfly_adj_same hr2 w i
      · exact cyclicButterfly_adj_flip hr2 w i
      · have hadj := (cyclicButterfly_adj_same hr2 w (prevCol hr1 i)).symm
        rwa [nextCol_prevCol] at hadj
      · have hadj := (cyclicButterfly_adj_flip hr2 (flipBit w (prevCol hr1 i)) (prevCol hr1 i)).symm
        rwa [flipBit_flipBit, nextCol_prevCol] at hadj
  change ((cyclicButterfly r).neighborFinset (w, i)).card = 4
  rw [hnb]
  have h12 : p1 ≠ p2 := fun h ↦ flipBit_ne_self w i (congrArg Prod.fst h).symm
  have h13 : p1 ≠ p3 := fun h ↦ nextCol_ne_prevCol hr i (congrArg Prod.snd h)
  have h14 : p1 ≠ p4 := fun h ↦ nextCol_ne_prevCol hr i (congrArg Prod.snd h)
  have h23 : p2 ≠ p3 := fun h ↦ nextCol_ne_prevCol hr i (congrArg Prod.snd h)
  have h24 : p2 ≠ p4 := fun h ↦ nextCol_ne_prevCol hr i (congrArg Prod.snd h)
  have h34 : p3 ≠ p4 := fun h ↦ flipBit_ne_self w (prevCol hr1 i) (congrArg Prod.fst h).symm
  rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
    Finset.card_insert_of_notMem (by simp [h23, h24]),
    Finset.card_insert_of_notMem (by simp [h34]),
    Finset.card_singleton]

private theorem exists_cyclicButterfly_walk_le {r : ℕ} (hr : 2 ≤ r)
    (x y : (Fin r → Bool) × Fin r) :
    ∃ p : (cyclicButterfly r).Walk x y, p.length ≤ 2 * r := by
  have hr1 : 1 ≤ r := by omega
  -- Phase 1: in `r` forward steps, transform `x.1` into `y.1` bit-by-bit, returning to column `x.2`
  have hcol_walk : ∀ (k : ℕ) (w : Fin r → Bool) (i : Fin r),
      ∃ (w' : Fin r → Bool) (p : (cyclicButterfly r).Walk (w, i)
          (w', ⟨(i.1 + k) % r, Nat.mod_lt _ (by omega)⟩)),
        p.length = k ∧
        (∀ t : ℕ, t < k → w' ⟨(i.1 + t) % r, Nat.mod_lt _ (by omega)⟩ =
          y.1 ⟨(i.1 + t) % r, Nat.mod_lt _ (by omega)⟩) ∧
        (∀ j : Fin r, (∀ t < k, j.1 ≠ (i.1 + t) % r) → w' j = w j) := by
    intro k
    induction k with
    | zero =>
      intro w i
      have hi : (⟨(i.1 + 0) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = i :=
        Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
      refine ⟨w, Walk.nil.copy rfl (by rw [hi]), by simp, fun _ ht ↦ (Nat.not_lt_zero _ ht).elim,
        fun _ _ ↦ rfl⟩
    | succ k ih =>
      intro w i
      let w1 : Fin r → Bool := if w i = y.1 i then w else flipBit w i
      have hadj1 : (cyclicButterfly r).Adj (w, i) (w1, nextCol hr1 i) := by
        dsimp only [w1]
        split_ifs
        · exact cyclicButterfly_adj_same hr w i
        · exact cyclicButterfly_adj_flip hr w i
      have hw1_i : w1 i = y.1 i := by
        dsimp only [w1]
        split_ifs with h
        · exact h
        · rw [flipBit_apply_self]
          cases hw : w i <;> cases hy : y.1 i <;> simp_all
      have hw1_other : ∀ j : Fin r, j ≠ i → w1 j = w j := by
        intro j hj; dsimp only [w1]
        split_ifs
        · rfl
        · exact flipBit_apply_ne w hj
      obtain ⟨w', p', hp'_len, hp'_set, hp'_keep⟩ := ih w1 (nextCol hr1 i)
      have hmod : (⟨((nextCol hr1 i).1 + k) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) =
          ⟨(i.1 + (k + 1)) % r, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp only [nextCol]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, add_comm 1 k]
      refine ⟨w', (Walk.cons hadj1 p').copy rfl (by rw [hmod]), by simp [hp'_len], ?_, ?_⟩
      · intro t ht
        cases t with
        | zero =>
          have ht0 : (⟨(i.1 + 0) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = i :=
            Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
          rw [ht0]
          by_cases hk_hit : ∃ t' < k, i.1 = ((nextCol hr1 i).1 + t') % r
          · rcases hk_hit with ⟨t', ht', heq⟩
            have hidx : i = ⟨((nextCol hr1 i).1 + t') % r, Nat.mod_lt _ (by omega)⟩ :=
              Fin.ext heq
            rw [hidx]; exact hp'_set t' ht'
          · push Not at hk_hit
            rw [hp'_keep i hk_hit, hw1_i]
        | succ t =>
          have hidx : (⟨(i.1 + (t + 1)) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) =
              ⟨((nextCol hr1 i).1 + t) % r, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp only [nextCol]
            symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, add_comm 1 t]
          rw [hidx]; exact hp'_set t (by omega)
      · intro j hj
        have hji : j ≠ i := fun h ↦ hj 0 (by omega) (by rw [h, add_zero, Nat.mod_eq_of_lt i.isLt])
        have hnot_k : ∀ t < k, j.1 ≠ ((nextCol hr1 i).1 + t) % r := by
          intro t ht heq
          apply hj (t + 1) (by omega)
          rw [heq]; dsimp only [nextCol]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, add_comm 1 t]
        rw [hp'_keep j hnot_k, hw1_other j hji]
  obtain ⟨w', p1, hp1_len, hp1_set, _⟩ := hcol_walk r x.1 x.2
  have hw'_eq : w' = y.1 := funext fun j ↦ by
    let t := (j.1 + r - x.2.1) % r
    have ht_lt : t < r := Nat.mod_lt _ (by omega)
    have hidx : (⟨(x.2.1 + t) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = j := by
      apply Fin.ext; dsimp only [t]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hx := x.2.isLt; have hj := j.isLt
      rw [show x.2.1 + (j.1 + r - x.2.1) = j.1 + r by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hj]
    have h := hp1_set t ht_lt
    rwa [hidx] at h
  have hcol_back : (⟨(x.2.1 + r) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = x.2 :=
    Fin.ext (by dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt x.2.isLt])
  let p1' : (cyclicButterfly r).Walk x (y.1, x.2) :=
    p1.copy rfl (Prod.ext hw'_eq hcol_back)
  -- Phase 2: walk `d = (y.2 - x.2) % r < r` steps along constant `y.1` to `(y.1, y.2)`
  have hshift_walk : ∀ (k : ℕ) (i : Fin r),
      ∃ p : (cyclicButterfly r).Walk (y.1, i)
          (y.1, ⟨(i.1 + k) % r, Nat.mod_lt _ (by omega)⟩), p.length = k := by
    intro k
    induction k with
    | zero =>
      intro i
      have hi : (⟨(i.1 + 0) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = i :=
        Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
      exact ⟨Walk.nil.copy rfl (by rw [hi]), by simp⟩
    | succ k ih =>
      intro i
      obtain ⟨p', hp'⟩ := ih (nextCol hr1 i)
      have hmod : (⟨((nextCol hr1 i).1 + k) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) =
          ⟨(i.1 + (k + 1)) % r, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp only [nextCol]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, add_comm 1 k]
      exact ⟨(Walk.cons (cyclicButterfly_adj_same hr y.1 i) p').copy rfl (by rw [hmod]),
        by simp [hp']⟩
  let d := (y.2.1 + r - x.2.1) % r
  have hd_lt : d < r := Nat.mod_lt _ (by omega)
  obtain ⟨p2, hp2_len⟩ := hshift_walk d x.2
  have hcol_y : (⟨(x.2.1 + d) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = y.2 := by
    apply Fin.ext; dsimp only [d]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hx := x.2.isLt; have hy := y.2.isLt
    rw [show x.2.1 + (y.2.1 + r - x.2.1) = y.2.1 + r by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hy]
  let p2' : (cyclicButterfly r).Walk (y.1, x.2) y := p2.copy rfl (Prod.ext rfl hcol_y)
  refine ⟨p1'.append p2', ?_⟩
  rw [Walk.length_append]
  simp only [p1', p2', Walk.length_copy, hp1_len, hp2_len]
  omega

theorem cyclicButterfly_connected {r : ℕ} (hr : 2 ≤ r) : (cyclicButterfly r).Connected := by
  have hne : Nonempty ((Fin r → Bool) × Fin r) := ⟨(fun _ ↦ false, ⟨0, by omega⟩)⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨p, _⟩ := exists_cyclicButterfly_walk_le hr x y
  exact ⟨p⟩

/-- **Section 6.5 (`main.tex` L830)**: the cyclic butterfly `B_r` (`r ≥ 2`) has diameter
`≤ 2 * r = O(log N)`. -/
theorem cyclicButterfly_diam_le {r : ℕ} (hr : 2 ≤ r) : (cyclicButterfly r).diam ≤ 2 * r := by
  have hconn := cyclicButterfly_connected hr
  have hreach : ∀ x y : (Fin r → Bool) × Fin r, (cyclicButterfly r).edist x y ≤ (2 * r : ℕ) := by
    intro x y
    obtain ⟨p, hp⟩ := exists_cyclicButterfly_walk_le hr x y
    exact (SimpleGraph.edist_le p).trans (by exact_mod_cast hp)
  have hediam : (cyclicButterfly r).ediam ≤ (2 * r : ℕ) := by
    unfold SimpleGraph.ediam
    exact iSup₂_le hreach
  unfold SimpleGraph.diam
  exact ENat.toNat_le_of_le_natCast hediam

/-- **Section 6.5 (`main.tex` L835)**: the bit-0 bipartition `X = {(w, i) | w 0 = false}` has
`|X| = |Xᶜ| = r * 2^(r - 1)` and `|δ X| ≤ 2^r`, so `c(B_r) ≤ 2 / r` for all `r ≥ 2`. -/
theorem vertexExpansion_cyclicButterfly_le {r : ℕ} (hr : 2 ≤ r) :
    vertexExpansion (cyclicButterfly r) ≤ 2 / (r : ℝ) := by
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  let X : Finset ((Fin r → Bool) × Fin r) := Finset.univ.filter fun x ↦ x.1 i0 = false
  let flip0 : ((Fin r → Bool) × Fin r) ≃ ((Fin r → Bool) × Fin r) :=
    { toFun := fun x ↦ (flipBit x.1 i0, x.2)
      invFun := fun x ↦ (flipBit x.1 i0, x.2)
      left_inv := fun ⟨w, j⟩ ↦ Prod.ext (flipBit_flipBit w i0) rfl
      right_inv := fun ⟨w, j⟩ ↦ Prod.ext (flipBit_flipBit w i0) rfl }
  have hXc_eq : Xᶜ = X.image flip0 := by
    ext ⟨w, j⟩
    simp only [X, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · intro hw
      have hwt : w i0 = true := by cases h : w i0 <;> simp_all
      refine ⟨(flipBit w i0, j), by dsimp only; rw [flipBit_apply_self, hwt]; rfl, ?_⟩
      exact flip0.apply_symm_apply (w, j)
    · rintro ⟨⟨u, k⟩, hu, heq⟩
      have h1 := congrArg (fun p : (Fin r → Bool) × Fin r ↦ p.1 i0) heq
      dsimp only [flip0, Equiv.coe_fn_mk] at h1 hu
      rw [flipBit_apply_self, hu] at h1
      rw [← h1]; decide
  have hX_eq_Xc : X.card = Xᶜ.card := by
    rw [hXc_eq, Finset.card_image_of_injective _ flip0.injective]
  have htot : X.card + Xᶜ.card = r * 2 ^ r := by
    have h := Finset.card_add_card_compl X
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, mul_comm] at h
    exact h
  have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hX_card : X.card = r * 2 ^ (r - 1) := by
    rw [← hX_eq_Xc, h2r] at htot
    have : 2 * X.card = 2 * (r * 2 ^ (r - 1)) := by linarith
    omega
  have hpow_pos : 0 < 2 ^ (r - 1) := pow_pos (by norm_num) _
  have hXne : X.Nonempty :=
    Finset.card_pos.mp (by rw [hX_card]; exact Nat.mul_pos (by omega) hpow_pos)
  have hXcne : Xᶜ.Nonempty := Finset.card_pos.mp (by
    rw [← hX_eq_Xc, hX_card]; exact Nat.mul_pos (by omega) hpow_pos)
  -- Every vertex in `δ X` has `w i0 = true` and `j ∈ {i0, i1}`!
  have hbd_sub : vertexBoundary (cyclicButterfly r) X ⊆
      Finset.univ.filter fun y : (Fin r → Bool) × Fin r ↦
        y.1 i0 = true ∧ (y.2 = i0 ∨ y.2 = i1) := by
    intro ⟨v, j⟩ hy
    rcases mem_vertexBoundary_iff.mp hy with ⟨hyX, ⟨w, k⟩, hwX, hadj⟩
    have hw0 : w i0 = false := (Finset.mem_filter.mp hwX).2
    have hv0 : v i0 = true := by
      have hnf : v i0 ≠ false := fun h ↦ hyX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      cases h : v i0 <;> simp_all
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0, ?_⟩
    rcases ((cyclicButterfly_adj_iff r _ _).mp hadj).2 with ⟨hnext, hagree⟩ | ⟨hprev, hagree⟩
    · have hk0 : k = i0 := by
        by_contra hne
        have := hagree i0 (Ne.symm hne)
        dsimp only at this
        rw [hw0, hv0] at this; exact Bool.false_ne_true this
      subst hk0
      right; apply Fin.ext
      dsimp only [i0, i1] at hnext ⊢
      rw [← hnext, zero_add, Nat.mod_eq_of_lt (by omega)]
    · have hj0 : j = i0 := by
        by_contra hne
        have := hagree i0 (Ne.symm hne)
        dsimp only at this
        rw [hv0, hw0] at this; exact Bool.false_ne_true.symm this
      exact Or.inl hj0
  have hbd_card : (vertexBoundary (cyclicButterfly r) X).card ≤ 2 ^ r := by
    have hcard_rhs : (Finset.univ.filter fun y : (Fin r → Bool) × Fin r ↦
        y.1 i0 = true ∧ (y.2 = i0 ∨ y.2 = i1)).card = 2 ^ r := by
      have hprod : (Finset.univ.filter fun y : (Fin r → Bool) × Fin r ↦
            y.1 i0 = true ∧ (y.2 = i0 ∨ y.2 = i1)) =
          (Finset.univ.filter fun w : Fin r → Bool ↦ w i0 = true) ×ˢ
            ({i0, i1} : Finset (Fin r)) := by
        ext ⟨w, j⟩; simp
      have hi01 : i0 ≠ i1 := fun h ↦ by
        have := congrArg Fin.val h; simp [i0, i1] at this
      rw [hprod, Finset.card_product, Finset.card_pair hi01]
      -- Half of `Fin r → Bool` has `w i0 = true`
      let flipW : (Fin r → Bool) ≃ (Fin r → Bool) :=
        { toFun := fun w ↦ flipBit w i0, invFun := fun w ↦ flipBit w i0,
          left_inv := fun w ↦ flipBit_flipBit w i0,
          right_inv := fun w ↦ flipBit_flipBit w i0 }
      have hhalf : (Finset.univ.filter fun w : Fin r → Bool ↦ w i0 = true).card = 2 ^ (r - 1) := by
        have himg : (Finset.univ.filter fun w : Fin r → Bool ↦ w i0 = false) =
            (Finset.univ.filter fun w : Fin r → Bool ↦ w i0 = true).image flipW := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hw
            refine ⟨flipW w, ?_, flipW.apply_symm_apply w⟩
            change flipBit w i0 i0 = true
            rw [flipBit_apply_self, hw]; rfl
          · rintro ⟨u, hu, rfl⟩
            change flipBit u i0 i0 = false
            rw [flipBit_apply_self, hu]; rfl
        have hdisj : Disjoint (Finset.univ.filter fun w : Fin r → Bool ↦ w i0 = true)
            (Finset.univ.filter fun w : Fin r → Bool ↦ w i0 = false) := by
          rw [Finset.disjoint_left]; intro w h1 h2
          exact Bool.false_ne_true.symm
            ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hunion : (Finset.univ.filter fun w : Fin r → Bool ↦ w i0 = true) ∪
            (Finset.univ.filter fun w : Fin r → Bool ↦ w i0 = false) = Finset.univ := by
          ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]; cases w i0 <;> simp
        have hsum : (Finset.univ.filter fun w : Fin r → Bool ↦ w i0 = true).card +
            (Finset.univ.filter fun w : Fin r → Bool ↦ w i0 = false).card = 2 ^ r := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin]
        rw [himg, Finset.card_image_of_injective _ flipW.injective, h2r] at hsum
        omega
      rw [hhalf, h2r, mul_comm]
    exact (Finset.card_le_card hbd_sub).trans hcard_rhs.le
  have hle := vertexExpansion_le_div (G := cyclicButterfly r) hXne hXcne
  rw [← hX_eq_Xc, min_self, hX_card] at hle
  have hbdR : ((vertexBoundary (cyclicButterfly r) X).card : ℝ) ≤ (2 ^ r : ℝ) := by
    exact_mod_cast hbd_card
  have hdenom_pos : (0 : ℝ) < ((r * 2 ^ (r - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) hpow_pos
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have h2rR : (2 ^ r : ℝ) = 2 * ((2 ^ (r - 1) : ℕ) : ℝ) := by exact_mod_cast h2r
  calc vertexExpansion (cyclicButterfly r)
      ≤ ((vertexBoundary (cyclicButterfly r) X).card : ℝ) / ((r * 2 ^ (r - 1) : ℕ) : ℝ) := hle
    _ ≤ (2 ^ r : ℝ) / ((r * 2 ^ (r - 1) : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hbdR hdenom_pos.le
    _ = 2 / (r : ℝ) := by
        rw [h2rR, Nat.cast_mul]
        have hp : (0 : ℝ) < ((2 ^ (r - 1) : ℕ) : ℝ) := by exact_mod_cast hpow_pos
        field_simp

/-- **Section 6.5 (`main.tex` L836–837)**: on `B_r` (`r ≥ 2`), `r - 1 ≤ rt_LOCC(B_r)` for all
ancilla counts `a`. -/
theorem worstLOCCRoutingTime_cyclicButterfly_ge {r : ℕ} (hr : 2 ≤ r) (a : ℕ) :
    (r : ℝ) - 1 ≤ (worstLOCCRoutingTime (cyclicButterfly r) a : ℝ) := by
  have hconn := cyclicButterfly_connected hr
  have hcard : 2 ≤ Fintype.card ((Fin r → Bool) × Fin r) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    nlinarith
  have hcut := two_div_vertexExpansion_sub_one_le_worstLOCCRoutingTime hconn hcard a
  have hc_pos := vertexExpansion_pos hconn hcard
  have hc_le := vertexExpansion_cyclicButterfly_le hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hdiv : (r : ℝ) ≤ 2 / vertexExpansion (cyclicButterfly r) := by
    rw [le_div_iff₀ hc_pos]
    have := mul_le_mul_of_nonneg_left hc_le hr_pos.le
    rw [mul_div_cancel₀ _ hr_pos.ne'] at this
    linarith
  linarith

end CyclicButterflyBasics

/-! ### 2. Beneš Swap Routing on `B_r` (`rt_swap(B_r) ≤ 8r`, `adv(B_r) ≤ 16`) -/

section CyclicButterflyRouting

private theorem swapRoutingTime_symm {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (a : ℕ) (π : Equiv.Perm V) :
    swapRoutingTime G a π.symm ≤ swapRoutingTime G a π := by
  obtain ⟨P, hdepth, hP⟩ := exists_swapProtocol_eq_swapRoutingTime hconn a π
  have h1 := swapRoutingTime_le_of_implements P.reverse hP.reverse
  rw [SwapProtocol.depth_reverse, hdepth] at h1
  exact h1

/-- Single-bit-flip condition at coordinate `k`: `f` either fixes `w` or flips bit `k`. -/
private def IsBitFlipPerm {r : ℕ} (k : Fin r) (f : Equiv.Perm (Fin r → Bool)) : Prop :=
  ∀ w : Fin r → Bool, f w = w ∨ f w = flipBit w k

/-- **Beneš network factorization**: every permutation `σ` of `Fin d → Bool` factors into `2 * d`
bit-flip permutations in palindromic coordinate order `0, 1, ..., d - 1, d - 1, ..., 1, 0`. -/
private theorem benes_factorization :
    ∀ (d : ℕ) (σ : Equiv.Perm (Fin d → Bool)),
      ∃ (F B : Fin d → Equiv.Perm (Fin d → Bool)),
        (∀ k : Fin d, IsBitFlipPerm k (F k)) ∧
        (∀ k : Fin d, IsBitFlipPerm k (B k)) ∧
        σ = (List.ofFn F ++ (List.ofFn B).reverse).foldl Equiv.trans (Equiv.refl _)
  | 0, σ => by
    refine ⟨fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, ?_⟩
    ext w j; exact j.elim0
  | d + 1, σ => by
    let e : (Fin (d + 1) → Bool) ≃ Bool × (Fin d → Bool) :=
      { toFun := fun x ↦ (x 0, fun j ↦ x j.succ)
        invFun := fun p i ↦ Fin.cases p.1 p.2 i
        left_inv := fun x ↦ funext fun i ↦ by refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
        right_inv := fun ⟨b, r⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl) }
    obtain ⟨R₁, R₂, C, hdecomp⟩ :=
      bipartite_row_col_row_decomp (e.symm.trans (σ.trans e))
    have hIH_f := benes_factorization d (C false)
    have hIH_t := benes_factorization d (C true)
    rcases hIH_f with ⟨Ff, Bf, hFf, hBf, hCf⟩
    rcases hIH_t with ⟨Ft, Bt, hFt, hBt, hCt⟩
    let lift0 (R : (Fin d → Bool) → Equiv.Perm Bool) : Equiv.Perm (Fin (d + 1) → Bool) :=
      e.trans ((rowPerm R).trans e.symm)
    let liftRest (pf pt : Equiv.Perm (Fin d → Bool)) : Equiv.Perm (Fin (d + 1) → Bool) :=
      e.trans ((colPerm (fun b ↦ if b then pt else pf)).trans e.symm)
    let F : Fin (d + 1) → Equiv.Perm (Fin (d + 1) → Bool) :=
      Fin.cases (lift0 R₁) (fun j ↦ liftRest (Ff j) (Ft j))
    let B : Fin (d + 1) → Equiv.Perm (Fin (d + 1) → Bool) :=
      Fin.cases (lift0 R₂) (fun j ↦ liftRest (Bf j) (Bt j))
    have hlift0_bf : ∀ R, IsBitFlipPerm (0 : Fin (d + 1)) (lift0 R) := by
      intro R w
      by_cases h : R (fun j ↦ w j.succ) (w 0) = w 0
      · left; funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa [lift0, e, rowPerm_apply] using h
        · simp [lift0, e, rowPerm_apply]
      · right; funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [lift0, e, rowPerm_apply, Equiv.trans_apply, Equiv.coe_fn_mk,
            Equiv.coe_fn_symm_mk, Fin.cases_zero, flipBit_apply_self]
          cases hw0 : w 0 <;> cases hR : R (fun j ↦ w j.succ) (w 0) <;> simp_all
        · rw [flipBit_apply_ne w (Fin.succ_ne_zero j)]
          simp [lift0, e, rowPerm_apply]
    have hliftRest_bf : ∀ (j : Fin d) (pf pt : Equiv.Perm (Fin d → Bool)),
        IsBitFlipPerm j pf → IsBitFlipPerm j pt →
        IsBitFlipPerm j.succ (liftRest pf pt) := by
      intro j pf pt hpf hpt w
      have hsub : (if w 0 then pt else pf) (fun r ↦ w r.succ) = (fun r ↦ w r.succ) ∨
          (if w 0 then pt else pf) (fun r ↦ w r.succ) = flipBit (fun r ↦ w r.succ) j := by
        cases w 0
        · simpa using hpf (fun r ↦ w r.succ)
        · simpa using hpt (fun r ↦ w r.succ)
      rcases hsub with heq | hfl
      · left; funext i
        refine Fin.cases ?_ (fun r ↦ ?_) i
        · simp [liftRest, e, colPerm_apply]
        · simpa [liftRest, e, colPerm_apply] using congrFun heq r
      · right; funext i
        refine Fin.cases ?_ (fun r ↦ ?_) i
        · rw [flipBit_apply_ne w (Fin.succ_ne_zero j).symm]
          simp [liftRest, e, colPerm_apply]
        · have hr := congrFun hfl r
          by_cases hrj : r = j
          · subst hrj
            rw [flipBit_apply_self] at hr ⊢
            simpa [liftRest, e, colPerm_apply] using hr
          · have hne : r.succ ≠ j.succ := fun h ↦ hrj (Fin.succ_inj.mp h)
            rw [flipBit_apply_ne _ hrj] at hr
            rw [flipBit_apply_ne _ hne]
            simpa [liftRest, e, colPerm_apply] using hr
    refine ⟨F, B, ?_, ?_, ?_⟩
    · intro k; refine Fin.cases (hlift0_bf R₁) (fun j ↦ hliftRest_bf j _ _ (hFf j) (hFt j)) k
    · intro k; refine Fin.cases (hlift0_bf R₂) (fun j ↦ hliftRest_bf j _ _ (hBf j) (hBt j)) k
    · -- Verify foldl equals `σ` via conjugation by `e`
      have hfold_conj : ∀ (L : List (Equiv.Perm (Bool × (Fin d → Bool))))
          (acc : Equiv.Perm (Bool × (Fin d → Bool))),
          (L.map fun p ↦ e.trans (p.trans e.symm)).foldl Equiv.trans
            (e.trans (acc.trans e.symm)) =
          e.trans ((L.foldl Equiv.trans acc).trans e.symm) := by
        intro L
        induction L with
        | nil => intro acc; rfl
        | cons hd tl ih =>
          intro acc
          simp only [List.map_cons, List.foldl_cons]
          have hstep : (e.trans (acc.trans e.symm)).trans (e.trans (hd.trans e.symm)) =
              e.trans ((acc.trans hd).trans e.symm) := by
            ext x; simp
          rw [hstep, ih]
      have hfold_col : ∀ (Lf Lt : List (Equiv.Perm (Fin d → Bool)))
          (af at_ : Equiv.Perm (Fin d → Bool)),
          Lf.length = Lt.length →
          ((Lf.zipWith (fun pf pt ↦ colPerm (fun b : Bool ↦ if b then pt else pf)) Lt).foldl
            Equiv.trans (colPerm (fun b : Bool ↦ if b then at_ else af))) =
          colPerm (fun b : Bool ↦
            if b then Lt.foldl Equiv.trans at_ else Lf.foldl Equiv.trans af) := by
        intro Lf
        induction Lf with
        | nil =>
          intro Lt af at_ hlen
          cases Lt with
          | nil => rfl
          | cons _ _ => simp at hlen
        | cons hf tf ih =>
          intro Lt af at_ hlen
          cases Lt with
          | nil => simp at hlen
          | cons ht tt =>
            simp only [List.zipWith_cons_cons, List.foldl_cons]
            have hstep : (colPerm (fun b : Bool ↦ if b then at_ else af)).trans
                (colPerm (fun b : Bool ↦ if b then ht else hf)) =
                colPerm (fun b : Bool ↦ if b then at_.trans ht else af.trans hf) := by
              refine Equiv.ext fun ⟨b, r⟩ ↦ ?_
              cases b <;> simp [colPerm_apply]
            rw [hstep]
            exact ih tt (af.trans hf) (at_.trans ht) (by simpa using hlen)
      have hofFn_F : List.ofFn F = lift0 R₁ :: List.ofFn (fun j : Fin d ↦ liftRest (Ff j) (Ft j)) :=
        List.ofFn_succ (f := F)
      have hofFn_B : (List.ofFn B).reverse =
          (List.ofFn (fun j : Fin d ↦ liftRest (Bf j) (Bt j))).reverse ++ [lift0 R₂] := by
        rw [List.ofFn_succ (f := B), List.reverse_cons]
        rfl
      have hmid_map : List.ofFn (fun j : Fin d ↦ liftRest (Ff j) (Ft j)) ++
          (List.ofFn (fun j : Fin d ↦ liftRest (Bf j) (Bt j))).reverse =
          ((List.ofFn Ff ++ (List.ofFn Bf).reverse).zipWith
            (fun pf pt ↦ colPerm (fun b : Bool ↦ if b then pt else pf))
            (List.ofFn Ft ++ (List.ofFn Bt).reverse)).map
              (fun p ↦ e.trans (p.trans e.symm)) := by
        have hzip_ofFn : ∀ (g h : Fin d → Equiv.Perm (Fin d → Bool)),
            List.ofFn (fun j ↦ liftRest (g j) (h j)) =
              ((List.ofFn g).zipWith (fun pf pt ↦ colPerm (fun b : Bool ↦ if b then pt else pf))
                (List.ofFn h)).map (fun p ↦ e.trans (p.trans e.symm)) := by
          intro g h
          apply List.ext_getElem
          · simp
          · intro k hk1 hk2
            simp [liftRest]
        rw [List.zipWith_append (by simp), List.map_append, ← hzip_ofFn Ff Ft]
        congr 1
        have hrev_zip : (List.ofFn (fun j ↦ liftRest (Bf j) (Bt j))).reverse =
            (((List.ofFn Bf).zipWith (fun pf pt ↦ colPerm (fun b : Bool ↦ if b then pt else pf))
              (List.ofFn Bt)).reverse).map (fun p ↦ e.trans (p.trans e.symm)) := by
          rw [hzip_ofFn Bf Bt, List.map_reverse]
        rw [hrev_zip]
        congr 1
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2
          simp only [List.length_reverse, List.length_zipWith, List.length_ofFn, min_self] at hk1
          simp [List.getElem_reverse]
      rw [hofFn_F, hofFn_B, List.cons_append, List.foldl_cons, Equiv.refl_trans,
        ← List.append_assoc, List.foldl_append, List.foldl_cons, List.foldl_nil, hmid_map]
      have hfold_init : ∀ (L : List (Equiv.Perm (Bool × (Fin d → Bool))))
          (p0 : Equiv.Perm (Bool × (Fin d → Bool))),
          L.foldl Equiv.trans p0 = p0.trans (L.foldl Equiv.trans (Equiv.refl _)) := by
        intro L
        induction L with
        | nil => intro p0; simp
        | cons hd tl ih =>
          intro p0
          simp only [List.foldl_cons, Equiv.refl_trans]
          rw [ih (p0.trans hd), ih hd, Equiv.trans_assoc]
      have h1 := hfold_conj ((List.ofFn Ff ++ (List.ofFn Bf).reverse).zipWith
        (fun pf pt ↦ colPerm (fun b : Bool ↦ if b then pt else pf))
        (List.ofFn Ft ++ (List.ofFn Bt).reverse)) (rowPerm R₁)
      rw [h1, hfold_init]
      have h2 := hfold_col (List.ofFn Ff ++ (List.ofFn Bf).reverse)
        (List.ofFn Ft ++ (List.ofFn Bt).reverse) (Equiv.refl _) (Equiv.refl _) (by simp)
      have hrefl_col : colPerm (fun _ : Bool ↦ Equiv.refl (Fin d → Bool)) =
          Equiv.refl (Bool × (Fin d → Bool)) :=
        Equiv.ext fun ⟨b, r⟩ ↦ by simp [colPerm_apply]
      have hrefl_cond : (fun b : Bool ↦ if b then Equiv.refl (Fin d → Bool) else Equiv.refl _) =
          fun _ ↦ Equiv.refl _ := funext fun b ↦ by cases b <;> rfl
      rw [hrefl_cond, hrefl_col] at h2
      rw [h2, ← hCf, ← hCt]
      have hC_eq : (fun b : Bool ↦ if b then C true else C false) = C :=
        funext fun b ↦ by cases b <;> rfl
      rw [hC_eq]
      ext w
      have hσ_eq :
          σ = e.trans (((rowPerm R₁).trans ((colPerm C).trans (rowPerm R₂))).trans e.symm) := by
        rw [← hdecomp]; ext x; simp
      rw [hσ_eq]
      simp [lift0, Equiv.trans_assoc]

/-- Forward cyclic butterfly-shift permutation `(w, j) ↦ (g j w, j + 1 mod r)` where each `g j`
either fixes `w` or flips bit `j`. -/
private def butterflyShiftPerm {r : ℕ} (hr : 1 ≤ r)
    (g : Fin r → Equiv.Perm (Fin r → Bool)) : Equiv.Perm ((Fin r → Bool) × Fin r) where
  toFun p := (g p.2 p.1, nextCol hr p.2)
  invFun p := ((g (prevCol hr p.2)).symm p.1, prevCol hr p.2)
  left_inv p := by simp [prevCol_nextCol]
  right_inv p := by simp [nextCol_prevCol]

/-- Single matching layer of `butterflyShiftPerm g` active on an independent column subset `S`. -/
private def butterflyShiftLayer {r : ℕ} (hr : 3 ≤ r)
    (g : Fin r → Equiv.Perm (Fin r → Bool)) (hg : ∀ j, IsBitFlipPerm j (g j))
    (S : Fin r → Prop) [DecidablePred S]
    (hind : ∀ j : Fin r, S j → ¬S (nextCol (by omega) j)) :
    SwapLayer (cyclicButterfly r) :=
  let hr1 : 1 ≤ r := by omega
  let F := butterflyShiftPerm hr1 g
  let f (p : (Fin r → Bool) × Fin r) : (Fin r → Bool) × Fin r :=
    if S p.2 then F p else if S (prevCol hr1 p.2) then F.symm p else p
  have hf_inv : Function.Involutive f := by
    intro p
    dsimp only [f]
    by_cases h1 : S p.2
    · simp only [h1, ↓reduceIte]
      have h2 : ¬S (F p).2 := hind p.2 h1
      have h3 : S (prevCol hr1 (F p).2) := by
        change S (prevCol hr1 (nextCol hr1 p.2))
        rwa [prevCol_nextCol]
      simp only [h2, h3, ↓reduceIte, Equiv.symm_apply_apply]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : S (prevCol hr1 p.2)
      · simp only [h2, ↓reduceIte]
        have h3 : S (F.symm p).2 := h2
        simp only [h3, ↓reduceIte, Equiv.apply_symm_apply]
      · simp only [h2, ↓reduceIte, h1]
  have hadj_F : ∀ p, (cyclicButterfly r).Adj p (F p) := by
    intro ⟨w, j⟩
    rcases hg j w with heq | hfl
    · change (cyclicButterfly r).Adj (w, j) (g j w, nextCol hr1 j)
      rw [heq]; exact cyclicButterfly_adj_same (by omega) w j
    · change (cyclicButterfly r).Adj (w, j) (g j w, nextCol hr1 j)
      rw [hfl]; exact cyclicButterfly_adj_flip (by omega) w j
  { perm := hf_inv.toPerm f
    involutive := hf_inv
    adj_of_ne := by
      intro p hne
      change f p ≠ p at hne
      change (cyclicButterfly r).Adj p (f p)
      dsimp only [f] at hne ⊢
      by_cases h1 : S p.2
      · simp only [h1, ↓reduceIte]
        exact hadj_F p
      · simp only [h1, ↓reduceIte] at hne ⊢
        by_cases h2 : S (prevCol hr1 p.2)
        · simp only [h2, ↓reduceIte]
          have h := (hadj_F (F.symm p)).symm
          rwa [Equiv.apply_symm_apply] at h
        · simp only [h2, ↓reduceIte] at hne
          exact (hne rfl).elim }

/-- **3-step cyclic butterfly shift**: any `butterflyShiftPerm g` (`r ≥ 3`, `1 ≤ a`) can be
implemented in depth `≤ 3` on `cyclicButterfly r` via the 3-phase odd/even/wrap matching schedule.
-/
private theorem swapRoutingTime_butterflyShift_le {r a : ℕ} (hr : 3 ≤ r) (ha : 1 ≤ a)
    (g : Fin r → Equiv.Perm (Fin r → Bool)) (hg : ∀ j, IsBitFlipPerm j (g j)) :
    swapRoutingTime (cyclicButterfly r) a (butterflyShiftPerm (by omega) g) ≤ 3 := by
  have hr1 : 1 ≤ r := by omega
  let F := butterflyShiftPerm hr1 g
  let s01 : Equiv.Perm (Fin (a + 1)) := Equiv.swap 0 ⟨1, by omega⟩
  have h10 : (⟨1, by omega⟩ : Fin (a + 1)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this
  let S0 (j : Fin r) : Prop := j.1 % 2 = 0 ∧ j.1 + 1 < r
  let S1 (j : Fin r) : Prop := j.1 % 2 = 1 ∧ j.1 + 1 < r
  let S2 (j : Fin r) : Prop := j.1 = r - 1
  have hS0_ind : ∀ j : Fin r, S0 j → ¬S0 (nextCol hr1 j) := by
    intro j hj hnext
    dsimp only [S0, nextCol] at hj hnext
    rw [Nat.mod_eq_of_lt hj.2] at hnext; omega
  have hS1_ind : ∀ j : Fin r, S1 j → ¬S1 (nextCol hr1 j) := by
    intro j hj hnext
    dsimp only [S1, nextCol] at hj hnext
    rw [Nat.mod_eq_of_lt hj.2] at hnext; omega
  have hS2_ind : ∀ j : Fin r, S2 j → ¬S2 (nextCol hr1 j) := by
    intro j hj hnext
    dsimp only [S2, nextCol] at hj hnext
    rw [hj, show r - 1 + 1 = r by omega, Nat.mod_self] at hnext; omega
  let L0 := butterflyShiftLayer hr g hg S0 hS0_ind
  let L1 := butterflyShiftLayer hr g hg S1 hS1_ind
  let L2 := butterflyShiftLayer hr g hg S2 hS2_ind
  let initL : (Fin r → Bool) × Fin r → Equiv.Perm (Fin (a + 1)) := fun p ↦
    if p.2.1 % 2 = 1 then s01 else 1
  let post0 : (Fin r → Bool) × Fin r → Equiv.Perm (Fin (a + 1)) := fun p ↦
    if (p.2.1 % 2 = 1 ∧ p.2.1 + 1 < r) ∨ (p.2.1 = r - 1 ∧ p.2.1 % 2 = 0) then s01 else 1
  let post1 : (Fin r → Bool) × Fin r → Equiv.Perm (Fin (a + 1)) := fun p ↦
    if p.2.1 = r - 1 then s01 else 1
  let post2 : (Fin r → Bool) × Fin r → Equiv.Perm (Fin (a + 1)) := fun p ↦
    if p.2.1 % 2 = 1 ∨ p.2.1 = r - 1 then s01 else 1
  let P : SwapProtocol (cyclicButterfly r) a :=
    { initLocal := initL
      steps := [(L0, post0), (L1, post1), (L2, post2)] }
  have hL_eval : ∀ (S : Fin r → Prop) [DecidablePred S]
      (hind : ∀ j, S j → ¬S (nextCol hr1 j)) (p : (Fin r → Bool) × Fin r),
      (butterflyShiftLayer hr g hg S hind).perm p =
        if S p.2 then F p else if S (prevCol hr1 p.2) then F.symm p else p := fun _ _ _ _ ↦ rfl
  have himp : P.Implements F := by
    rw [SwapProtocol.implements_iff]
    intro p
    rw [SwapProtocol.eval_eq]
    simp only [P, SwapProtocol.evalSteps_cons, SwapProtocol.evalSteps_nil, Equiv.trans_refl,
      Equiv.trans_apply, SwapLayer.localSitePerm_apply]
    have hprev_val : ∀ j : Fin r, (prevCol hr1 j).1 = if j.1 = 0 then r - 1 else j.1 - 1 := by
      intro j; dsimp only [prevCol]; have := j.isLt
      split_ifs with h0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
      · rw [show j.1 + r - 1 = (j.1 - 1) + r by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    have hF_snd : (F p).2 = nextCol hr1 p.2 := rfl
    have hnext_val : (nextCol hr1 p.2).1 = if p.2.1 + 1 = r then 0 else p.2.1 + 1 := by
      dsimp only [nextCol]; have := p.2.isLt
      split_ifs with hlast
      · rw [hlast, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (by omega)]
    have hplt := p.2.isLt
    by_cases hlast : p.2.1 = r - 1
    · -- Case 3: `p.2 = r - 1`, so `(F p).2 = 0`
      have hF0 : (F p).2.1 = 0 := by rw [hF_snd, hnext_val]; split_ifs <;> omega
      have hS2_p : S2 p.2 := hlast
      have hpost2_F : post2 (F p) = 1 := by
        dsimp only [post2]; rw [hF0]
        simp [show (0 : ℕ) ≠ r - 1 by omega]
      by_cases hodd : p.2.1 % 2 = 1
      · -- Subcase 3a: `r - 1` odd (`r` even)
        have hiL : initL p 0 = ⟨1, by omega⟩ := by simp [initL, hodd, s01]
        have hp0 : post0 p ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
          dsimp only [post0]; split_ifs
          · omega
          · rfl
        have hp1 : post1 p ⟨1, by omega⟩ = 0 := by
          dsimp only [post1]; simp only [hlast, ↓reduceIte, s01, Equiv.swap_apply_right]
        rw [hiL, SwapLayer.toSitePerm_ne_zero _ _ _ h10, SwapLayer.localSitePerm_apply post0, hp0,
          SwapLayer.toSitePerm_ne_zero _ _ _ h10, SwapLayer.localSitePerm_apply post1, hp1,
          SwapLayer.toSitePerm_zero, hL_eval S2 hS2_ind p]
        simp only [hS2_p, ↓reduceIte, SwapLayer.localSitePerm_apply post2, hpost2_F,
          Equiv.Perm.one_apply]
      · -- Subcase 3b: `r - 1` even (`r` odd)
        have heven : p.2.1 % 2 = 0 := by omega
        have hiL : initL p 0 = 0 := by simp [initL, hodd]
        have hnotS0_p : ¬S0 p.2 := by dsimp only [S0]; omega
        have hnotS0_prev : ¬S0 (prevCol hr1 p.2) := by
          dsimp only [S0]; rw [hprev_val]; split_ifs <;> omega
        have hp0 : post0 p 0 = ⟨1, by omega⟩ := by
          dsimp only [post0]
          have hc : (p.2.1 % 2 = 1 ∧ p.2.1 + 1 < r) ∨ (p.2.1 = r - 1 ∧ p.2.1 % 2 = 0) :=
            Or.inr ⟨hlast, heven⟩
          simp only [hc, ↓reduceIte, s01, Equiv.swap_apply_left]
        have hp1 : post1 p ⟨1, by omega⟩ = 0 := by
          dsimp only [post1]; simp only [hlast, ↓reduceIte, s01, Equiv.swap_apply_right]
        rw [hiL, SwapLayer.toSitePerm_zero, hL_eval S0 hS0_ind p]
        simp only [hnotS0_p, hnotS0_prev, ↓reduceIte]
        rw [SwapLayer.localSitePerm_apply post0, hp0, SwapLayer.toSitePerm_ne_zero _ _ _ h10,
          SwapLayer.localSitePerm_apply post1, hp1, SwapLayer.toSitePerm_zero, hL_eval S2 hS2_ind p]
        simp only [hS2_p, ↓reduceIte, SwapLayer.localSitePerm_apply post2, hpost2_F,
          Equiv.Perm.one_apply]
    · -- `p.2.1 + 1 < r`, so `(F p).2.1 = p.2.1 + 1`
      have hFsucc : (F p).2.1 = p.2.1 + 1 := by rw [hF_snd, hnext_val]; split_ifs <;> omega
      by_cases heven : p.2.1 % 2 = 0
      · -- Case 1: `p.2` even, `< r - 1`, so `(F p).2 = p.2 + 1` odd
        have hS0_p : S0 p.2 := ⟨heven, by omega⟩
        have hiL : initL p 0 = 0 := by
          dsimp only [initL]; split_ifs
          · omega
          · rfl
        have hp2_F : post2 (F p) ⟨1, by omega⟩ = 0 := by
          dsimp only [post2]
          have hc : (F p).2.1 % 2 = 1 ∨ (F p).2.1 = r - 1 := Or.inl (by omega)
          simp only [hc, ↓reduceIte, s01, Equiv.swap_apply_right]
        rw [hiL, SwapLayer.toSitePerm_zero, hL_eval S0 hS0_ind p]
        simp only [hS0_p, ↓reduceIte]
        by_cases hFlast : (F p).2.1 = r - 1
        · -- Subcase 1b: `(F p).2 = r - 1` (odd)
          have hp0_F : post0 (F p) 0 = 0 := by
            dsimp only [post0]; split_ifs
            · omega
            · rfl
          have hnotS1_F : ¬S1 (F p).2 := by dsimp only [S1]; omega
          have hnotS1_prev : ¬S1 (prevCol hr1 (F p).2) := by
            dsimp only [S1]; rw [hprev_val]; split_ifs <;> omega
          have hp1_F : post1 (F p) 0 = ⟨1, by omega⟩ := by
            dsimp only [post1]; simp only [hFlast, ↓reduceIte, s01, Equiv.swap_apply_left]
          rw [SwapLayer.localSitePerm_apply post0, hp0_F, SwapLayer.toSitePerm_zero,
            hL_eval S1 hS1_ind (F p)]
          simp only [hnotS1_F, hnotS1_prev, ↓reduceIte]
          rw [SwapLayer.localSitePerm_apply post1, hp1_F, SwapLayer.toSitePerm_ne_zero _ _ _ h10,
            SwapLayer.localSitePerm_apply post2, hp2_F]
        · -- Subcase 1a: `(F p).2 < r - 1` (odd)
          have hp0_F : post0 (F p) 0 = ⟨1, by omega⟩ := by
            dsimp only [post0]
            have hc : ((F p).2.1 % 2 = 1 ∧ (F p).2.1 + 1 < r) ∨
                ((F p).2.1 = r - 1 ∧ (F p).2.1 % 2 = 0) := Or.inl ⟨by omega, by omega⟩
            simp only [hc, ↓reduceIte, s01, Equiv.swap_apply_left]
          have hp1_F : post1 (F p) ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
            dsimp only [post1]; simp only [hFlast, ↓reduceIte, Equiv.Perm.one_apply]
          rw [SwapLayer.localSitePerm_apply post0, hp0_F, SwapLayer.toSitePerm_ne_zero _ _ _ h10,
            SwapLayer.localSitePerm_apply post1, hp1_F, SwapLayer.toSitePerm_ne_zero _ _ _ h10,
            SwapLayer.localSitePerm_apply post2, hp2_F]
      · -- Case 2: `p.2` odd, `< r - 1`, so `(F p).2 = p.2 + 1` even (`> 0`)
        have hodd : p.2.1 % 2 = 1 := by omega
        have hS1_p : S1 p.2 := ⟨hodd, by omega⟩
        have hiL : initL p 0 = ⟨1, by omega⟩ := by simp [initL, hodd, s01]
        have hp0 : post0 p ⟨1, by omega⟩ = 0 := by
          dsimp only [post0]
          have hc : (p.2.1 % 2 = 1 ∧ p.2.1 + 1 < r) ∨ (p.2.1 = r - 1 ∧ p.2.1 % 2 = 0) :=
            Or.inl ⟨hodd, by omega⟩
          simp only [hc, ↓reduceIte, s01, Equiv.swap_apply_right]
        rw [hiL, SwapLayer.toSitePerm_ne_zero _ _ _ h10, SwapLayer.localSitePerm_apply post0, hp0,
          SwapLayer.toSitePerm_zero, hL_eval S1 hS1_ind p]
        simp only [hS1_p, ↓reduceIte]
        by_cases hFlast : (F p).2.1 = r - 1
        · -- Subcase 2b: `(F p).2 = r - 1` (even)
          have hp1_F : post1 (F p) 0 = ⟨1, by omega⟩ := by
            dsimp only [post1]; simp only [hFlast, ↓reduceIte, s01, Equiv.swap_apply_left]
          have hp2_F : post2 (F p) ⟨1, by omega⟩ = 0 := by
            dsimp only [post2]
            have hc : (F p).2.1 % 2 = 1 ∨ (F p).2.1 = r - 1 := Or.inr hFlast
            simp only [hc, ↓reduceIte, s01, Equiv.swap_apply_right]
          rw [SwapLayer.localSitePerm_apply post1, hp1_F, SwapLayer.toSitePerm_ne_zero _ _ _ h10,
            SwapLayer.localSitePerm_apply post2, hp2_F]
        · -- Subcase 2a: `(F p).2 < r - 1` (even, `> 0`)
          have hp1_F : post1 (F p) 0 = 0 := by
            dsimp only [post1]; simp only [hFlast, ↓reduceIte, Equiv.Perm.one_apply]
          have hnotS2_F : ¬S2 (F p).2 := hFlast
          have hnotS2_prev : ¬S2 (prevCol hr1 (F p).2) := by
            dsimp only [S2]; rw [hprev_val]; split_ifs <;> omega
          have hp2_F : post2 (F p) 0 = 0 := by
            dsimp only [post2]; split_ifs
            · omega
            · rfl
          rw [SwapLayer.localSitePerm_apply post1, hp1_F, SwapLayer.toSitePerm_zero,
            hL_eval S2 hS2_ind (F p)]
          simp only [hnotS2_F, hnotS2_prev, ↓reduceIte, SwapLayer.localSitePerm_apply post2,
            hp2_F]
  exact (swapRoutingTime_le_of_implements P himp).trans (by simp [P, SwapProtocol.depth_eq])

/-- **Section 6.5 (`main.tex` L831)**: for every `r ≥ 3` and `1 ≤ a`, the worst-case swap routing
time on the cyclic butterfly `B_r` satisfies `rt_swap(B_r) ≤ 8 * r = O(log N)`. -/
theorem worstSwapRoutingTime_cyclicButterfly_le {r a : ℕ} (hr : 3 ≤ r) (ha : 1 ≤ a) :
    worstSwapRoutingTime (cyclicButterfly r) a ≤ 8 * r := by
  have hr1 : 1 ≤ r := by omega
  have hr2 : 2 ≤ r := by omega
  have hconn := cyclicButterfly_connected hr2
  refine worstSwapRoutingTime_le fun π ↦ ?_
  -- Step 1: Hall row-column-row decomposition on `(Fin r → Bool) × Fin r`:
  -- `π = permRow R₁ ∘ permCol C ∘ permRow R₂` (`R₁, R₂` act along rows `Fin r`, `C` along cols).
  let swapP : ((Fin r → Bool) × Fin r) ≃ (Fin r × (Fin r → Bool)) := Equiv.prodComm _ _
  obtain ⟨R₁, R₂, C, hdecomp⟩ := bipartite_row_col_row_decomp (swapP.symm.trans (π.trans swapP))
  let permRow (R : (Fin r → Bool) → Equiv.Perm (Fin r)) : Equiv.Perm ((Fin r → Bool) × Fin r) :=
    swapP.trans ((rowPerm R).trans swapP.symm)
  let permCol (C : Fin r → Equiv.Perm (Fin r → Bool)) : Equiv.Perm ((Fin r → Bool) × Fin r) :=
    swapP.trans ((colPerm C).trans swapP.symm)
  have hπ_eq : π = (permRow R₁).trans ((permCol C).trans (permRow R₂)) := by
    refine Equiv.ext fun x ↦ ?_
    have h := Equiv.congr_fun hdecomp (swapP x)
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at h
    have h' := congrArg swapP.symm h
    simpa [permRow, permCol] using h'
  -- Step 2: Each `permRow R` routes in depth `≤ r` via parallel `P_r` odd-even sort on rows!
  have hrow_le : ∀ R : (Fin r → Bool) → Equiv.Perm (Fin r),
      swapRoutingTime (cyclicButterfly r) a (permRow R) ≤ r := by
    intro R
    let S (w : Fin r → Bool) : Set ((Fin r → Bool) × Fin r) := {p | p.1 = w}
    have hdisj : ∀ w₁ ∈ (Finset.univ : Finset (Fin r → Bool)),
        ∀ w₂ ∈ (Finset.univ : Finset (Fin r → Bool)), w₁ ≠ w₂ → Disjoint (S w₁) (S w₂) := by
      intro w₁ _ w₂ _ hne; rw [Set.disjoint_left]; intro p h1 h2; exact hne (h1.symm.trans h2)
    let embRow (w : Fin r → Bool) : pathGraph r →g (cyclicButterfly r).induce (S w) :=
      { toFun := fun i ↦ ⟨(w, i), rfl⟩
        map_rel' := by
          intro i j hadj
          rcases pathGraph_adj.mp hadj with h1 | h2
          · have hj : j = nextCol hr1 i := Fin.ext (by
              dsimp only [nextCol]; rw [h1, Nat.mod_eq_of_lt j.isLt])
            rw [hj]; exact cyclicButterfly_adj_same hr2 w i
          · have hi : i = nextCol hr1 j := Fin.ext (by
              dsimp only [nextCol]; rw [h2, Nat.mod_eq_of_lt i.isLt])
            rw [hi]; exact (cyclicButterfly_adj_same hr2 w j).symm }
    have hex : ∀ w : Fin r → Bool, ∃ P : SwapProtocol (pathGraph r) a,
        P.depth ≤ r ∧ P.Implements (R w) := fun w ↦ by
      have hPconn : (pathGraph r).Connected := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hr1
        rw [hm]; exact SimpleGraph.connected_pathGraph_add_one m
      obtain ⟨P, hd, hi⟩ := exists_swapProtocol_eq_swapRoutingTime hPconn a (R w)
      exact ⟨P, hd.le.trans (swapRoutingTime_pathGraph_le r a (R w)), hi⟩
    let Pw (w : Fin r → Bool) := Classical.choose (hex w)
    have hPw : ∀ w, (Pw w).depth ≤ r ∧ (Pw w).Implements (R w) := fun w ↦
      Classical.choose_spec (hex w)
    -- Map each `Pw w` onto `induce (S w)` via graph isomorphism onto the comap path subgraph
    let eRowSub (w : Fin r → Bool) :
        pathGraph r ≃g (pathGraph r).comap (fun p : S w ↦ p.1.2) :=
      { toFun := fun i ↦ ⟨(w, i), rfl⟩
        invFun := fun p ↦ p.1.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨w', i⟩, hw⟩ ↦ by dsimp [S] at hw; subst hw; rfl
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    have hsub_le : ∀ w : Fin r → Bool,
        (pathGraph r).comap (fun p : S w ↦ p.1.2) ≤ (cyclicButterfly r).induce (S w) := by
      intro w ⟨⟨w₁, i⟩, hw₁⟩ ⟨⟨w₂, j⟩, hw₂⟩ hij
      dsimp [S] at hw₁ hw₂
      subst w₁; subst w₂
      exact (embRow w).map_rel' hij
    let P_all : SwapProtocol (cyclicButterfly r) a :=
      SwapProtocol.parallelDisjoint Finset.univ S hdisj r
        (fun w ↦ ((Pw w).mapIso (eRowSub w)).mono (hsub_le w))
    have hd_le : ∀ w ∈ (Finset.univ : Finset (Fin r → Bool)),
        (((Pw w).mapIso (eRowSub w)).mono (hsub_le w)).depth ≤ r := fun w _ ↦ by
      rw [SwapProtocol.depth_mono, SwapProtocol.depth_mapIso]; exact (hPw w).1
    have himp : P_all.Implements (permRow R) := by
      rw [SwapProtocol.implements_iff]
      intro ⟨w, j⟩
      have hmem : (w, j) ∈ S w := rfl
      rw [SwapProtocol.eval_parallelDisjoint_mem Finset.univ S hdisj r _ hd_le
        (Finset.mem_univ w) hmem 0]
      have hb := (SwapProtocol.implements_iff _ _).mp
        (((hPw w).2.mapIso (eRowSub w)).mono (hsub_le w)) ⟨(w, j), hmem⟩
      rw [hb]
      simp [permRow, swapP, rowPerm_apply, eRowSub]
    exact (swapRoutingTime_le_of_implements P_all himp).trans
      (SwapProtocol.depth_parallelDisjoint Finset.univ S hdisj r _).le
  -- Step 3: Route `permCol C` in depth `≤ 6 * r` using `r` forward + `r` backward butterfly shifts!
  have hcol_le : swapRoutingTime (cyclicButterfly r) a (permCol C) ≤ 6 * r := by
    -- Cyclic shift equivalence `rot c k = (c + k) % r` on `Fin r`
    let rot (c : Fin r) : Fin r ≃ Fin r :=
      { toFun := fun k ↦ ⟨(c.1 + k.1) % r, Nat.mod_lt _ (by omega)⟩
        invFun := fun j ↦ ⟨(j.1 + r - c.1) % r, Nat.mod_lt _ (by omega)⟩
        left_inv := fun k ↦ Fin.ext (by
          dsimp; have hc := c.isLt; have hk := k.isLt
          by_cases hlt : c.1 + k.1 < r
          · rw [Nat.mod_eq_of_lt hlt, show c.1 + k.1 + r - c.1 = k.1 + r by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hk]
          · rw [show c.1 + k.1 = (c.1 + k.1 - r) + r by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : c.1 + k.1 - r < r),
              show c.1 + k.1 - r + r - c.1 = k.1 by omega, Nat.mod_eq_of_lt hk])
        right_inv := fun j ↦ Fin.ext (by
          dsimp; have hc := c.isLt; have hj := j.isLt
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show c.1 + (j.1 + r - c.1) = j.1 + r by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hj]) }
    let conjRot (c : Fin r) : (Fin r → Bool) ≃ (Fin r → Bool) :=
      Equiv.arrowCongr (rot c) (Equiv.refl Bool)
    have hconj_bf : ∀ (c k : Fin r) (f : Equiv.Perm (Fin r → Bool)),
        IsBitFlipPerm k f →
        IsBitFlipPerm (rot c k) ((conjRot c).symm.trans (f.trans (conjRot c))) := by
      intro c k f hf w
      rcases hf ((conjRot c).symm w) with heq | hfl
      · left; simp [heq]
      · right; funext j
        have h1 : ((conjRot c).symm.trans (f.trans (conjRot c))) w j =
            f ((conjRot c).symm w) ((rot c).symm j) := rfl
        rw [h1, hfl]
        by_cases hj : j = rot c k
        · subst hj
          rw [Equiv.symm_apply_apply, flipBit_apply_self, flipBit_apply_self]
          simp [conjRot]
        · have hne : (rot c).symm j ≠ k := fun h ↦ hj (by rw [← h, Equiv.apply_symm_apply])
          rw [flipBit_apply_ne _ hne, flipBit_apply_ne _ hj]
          simp [conjRot]
    -- Apply `benes_factorization` to each column `c` (conjugated by `conjRot c`)
    have hex_benes : ∀ c : Fin r,
        ∃ (Fc Bc : Fin r → Equiv.Perm (Fin r → Bool)),
          (∀ k : Fin r, IsBitFlipPerm (rot c k) (Fc k)) ∧
          (∀ k : Fin r, IsBitFlipPerm (rot c k) (Bc k)) ∧
          C c = (List.ofFn Fc ++ (List.ofFn Bc).reverse).foldl Equiv.trans (Equiv.refl _) := by
      intro c
      obtain ⟨F0, B0, hF0, hB0, hEq0⟩ :=
        benes_factorization r ((conjRot c).trans ((C c).trans (conjRot c).symm))
      let Fc (k : Fin r) := (conjRot c).symm.trans ((F0 k).trans (conjRot c))
      let Bc (k : Fin r) := (conjRot c).symm.trans ((B0 k).trans (conjRot c))
      refine ⟨Fc, Bc, fun k ↦ hconj_bf c k _ (hF0 k), fun k ↦ hconj_bf c k _ (hB0 k), ?_⟩
      have hfold_c : ∀ (L : List (Equiv.Perm (Fin r → Bool))) (acc : Equiv.Perm (Fin r → Bool)),
          (L.map fun p ↦ (conjRot c).symm.trans (p.trans (conjRot c))).foldl Equiv.trans
            ((conjRot c).symm.trans (acc.trans (conjRot c))) =
          (conjRot c).symm.trans ((L.foldl Equiv.trans acc).trans (conjRot c)) := by
        intro L; induction L with
        | nil => intro acc; rfl
        | cons hd tl ih =>
          intro acc; simp only [List.map_cons, List.foldl_cons]
          have hst : ((conjRot c).symm.trans (acc.trans (conjRot c))).trans
              ((conjRot c).symm.trans (hd.trans (conjRot c))) =
              (conjRot c).symm.trans ((acc.trans hd).trans (conjRot c)) := by ext x; simp
          rw [hst, ih]
      have hmap : List.ofFn Fc ++ (List.ofFn Bc).reverse =
          (List.ofFn F0 ++ (List.ofFn B0).reverse).map
            (fun p ↦ (conjRot c).symm.trans (p.trans (conjRot c))) := by
        rw [List.map_append, List.map_reverse, List.map_ofFn, List.map_ofFn]
        rfl
      rw [hmap]
      have hrefl : Equiv.refl (Fin r → Bool) =
          (conjRot c).symm.trans ((Equiv.refl _).trans (conjRot c)) := by ext x; simp
      rw [hrefl, hfold_c, ← hEq0]
      ext x; simp
    let Fc (c : Fin r) := Classical.choose (hex_benes c)
    let Bc (c : Fin r) := Classical.choose (Classical.choose_spec (hex_benes c))
    have hFB : ∀ c : Fin r,
        (∀ k : Fin r, IsBitFlipPerm (rot c k) (Fc c k)) ∧
        (∀ k : Fin r, IsBitFlipPerm (rot c k) (Bc c k)) ∧
        C c = (List.ofFn (Fc c) ++ (List.ofFn (Bc c)).reverse).foldl Equiv.trans (Equiv.refl _) :=
      fun c ↦ Classical.choose_spec (Classical.choose_spec (hex_benes c))
    -- Build `r` forward shift steps `Fstep t` and `r` backward shift steps `Bstep t`.
    let subCol (j t : Fin r) : Fin r := ⟨(j.1 + r - t.1) % r, Nat.mod_lt _ (by omega)⟩
    have hrot_sub : ∀ j t : Fin r, rot (subCol j t) t = j := by
      intro j t; apply Fin.ext; dsimp only [rot, subCol, Equiv.coe_fn_mk]
      have hj := j.isLt; have ht := t.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show j.1 + r - t.1 + t.1 = j.1 + r by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have hsub_rot : ∀ c t : Fin r, subCol (rot c t) t = c := by
      intro c t; apply Fin.ext; dsimp only [rot, subCol, Equiv.coe_fn_mk]
      have hc := c.isLt; have ht := t.isLt
      by_cases hlt : c.1 + t.1 < r
      · rw [Nat.mod_eq_of_lt hlt, show c.1 + t.1 + r - t.1 = c.1 + r by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hc]
      · rw [show c.1 + t.1 = (c.1 + t.1 - r) + r by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : c.1 + t.1 - r < r),
          show c.1 + t.1 - r + r - t.1 = c.1 by omega, Nat.mod_eq_of_lt hc]
    let gFwd (t j : Fin r) : Equiv.Perm (Fin r → Bool) := Fc (subCol j t) t
    let gBwd (t j : Fin r) : Equiv.Perm (Fin r → Bool) := (Bc (subCol j t) t).symm
    have hgFwd_bf : ∀ t j, IsBitFlipPerm j (gFwd t j) := fun t j ↦ by
      simpa [gFwd, hrot_sub j t] using (hFB (subCol j t)).1 t
    have hgBwd_bf : ∀ t j, IsBitFlipPerm j (gBwd t j) := fun t j w ↦ by
      -- Any `IsBitFlipPerm j f` is an involution (`f.symm = f`)!
      have hf : IsBitFlipPerm j (Bc (subCol j t) t) := by
        simpa [hrot_sub j t] using (hFB (subCol j t)).2.1 t
      have hsymm_eq : (Bc (subCol j t) t).symm = Bc (subCol j t) t := by
        refine Equiv.ext fun u ↦ ?_
        apply (Bc (subCol j t) t).injective
        rw [Equiv.apply_symm_apply]
        rcases hf u with hfix | hfl
        · rw [hfix, hfix]
        · rw [hfl]
          rcases hf (flipBit u j) with hfix2 | hfl2
          · exfalso
            have := (Bc (subCol j t) t).injective (hfl.trans hfix2.symm)
            exact flipBit_ne_self u j this.symm
          · rw [hfl2, flipBit_flipBit]
      dsimp only [gBwd]; rw [hsymm_eq]; exact hf w
    let fwdList : List (Equiv.Perm ((Fin r → Bool) × Fin r)) :=
      List.ofFn fun t : Fin r ↦ butterflyShiftPerm hr1 (gFwd t)
    let bwdList : List (Equiv.Perm ((Fin r → Bool) × Fin r)) :=
      (List.ofFn fun t : Fin r ↦ (butterflyShiftPerm hr1 (gBwd t)).symm).reverse
    -- Trace forward list: `m` steps map `(w, c)` to `(foldl (take m) w, (c + m) % r)`
    have hfwd_trace : ∀ (m : ℕ) (hm : m ≤ r) (w : Fin r → Bool) (c : Fin r),
        ((fwdList.take m).foldl Equiv.trans (Equiv.refl _)) (w, c) =
          ((((List.ofFn (Fc c)).take m).foldl Equiv.trans (Equiv.refl _)) w,
            ⟨(c.1 + m) % r, Nat.mod_lt _ (by omega)⟩) := by
      intro m
      induction m with
      | zero =>
        intro _ w c; simp [Nat.mod_eq_of_lt c.isLt]
      | succ m ih =>
        intro hm w c
        have hm_lt : m < r := by omega
        have htake1 : fwdList.take (m + 1) =
            fwdList.take m ++ [butterflyShiftPerm hr1 (gFwd ⟨m, hm_lt⟩)] := by
          rw [List.take_succ_eq_append_getElem (by simp [fwdList]; omega)]
          simp [fwdList]
        have htake2 : (List.ofFn (Fc c)).take (m + 1) =
            (List.ofFn (Fc c)).take m ++ [Fc c ⟨m, hm_lt⟩] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]
          simp
        rw [htake1, htake2, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons,
          List.foldl_nil, List.foldl_nil, Equiv.trans_apply, Equiv.trans_apply, ih (by omega) w c]
        dsimp only [butterflyShiftPerm, Equiv.coe_fn_mk, gFwd]
        have hrot_m : (⟨(c.1 + m) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = rot c ⟨m, hm_lt⟩ := rfl
        refine Prod.ext ?_ ?_
        · rw [hrot_m, hsub_rot c ⟨m, hm_lt⟩]
        · apply Fin.ext; dsimp only [nextCol]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    -- Trace backward list: `m` steps from end map `(w, (c + r - m) % r)`? Even simpler:
    -- `bwdList.take m` applies `t = r - 1, r - 2, ..., r - m` in order!
    have hbwd_trace : ∀ (m : ℕ) (hm : m ≤ r) (w : Fin r → Bool) (c : Fin r),
        ((bwdList.take m).foldl Equiv.trans (Equiv.refl _)) (w, c) =
          ((((List.ofFn (Bc c)).reverse.take m).foldl Equiv.trans (Equiv.refl _)) w,
            ⟨(c.1 + r - m) % r, Nat.mod_lt _ (by omega)⟩) := by
      intro m
      induction m with
      | zero =>
        intro _ w c; simp [Nat.add_mod_right, Nat.mod_eq_of_lt c.isLt]
      | succ m ih =>
        intro hm w c
        have hm_lt : m < r := by omega
        let idx : Fin r := ⟨r - 1 - m, by omega⟩
        have htake1 : bwdList.take (m + 1) =
            bwdList.take m ++ [(butterflyShiftPerm hr1 (gBwd idx)).symm] := by
          rw [List.take_succ_eq_append_getElem (by simp [bwdList]; omega)]
          simp [bwdList, List.getElem_reverse, idx]
        have htake2 : (List.ofFn (Bc c)).reverse.take (m + 1) =
            (List.ofFn (Bc c)).reverse.take m ++ [Bc c idx] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]
          simp [List.getElem_reverse, idx]
        rw [htake1, htake2, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons,
          List.foldl_nil, List.foldl_nil, Equiv.trans_apply, Equiv.trans_apply, ih (by omega) w c]
        dsimp only [butterflyShiftPerm, Equiv.coe_fn_symm_mk, gBwd]
        have hprev_eq : prevCol hr1 ⟨(c.1 + r - m) % r, Nat.mod_lt _ (by omega)⟩ =
            ⟨(c.1 + r - (m + 1)) % r, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp only [prevCol]; have hc := c.isLt
          have h1 : (c.1 + r - m) % r + r - 1 ≡ (c.1 + r - m) + r - 1 [MOD r] := by
            have hmod : (c.1 + r - m) % r + r ≡ (c.1 + r - m) + r [MOD r] :=
              Nat.ModEq.add_right r (Nat.mod_modEq _ _)
            -- Do directly with `Nat.add_sub_assoc`
            have hle1 : 1 ≤ r := hr1
            rw [Nat.add_sub_assoc hle1, Nat.add_sub_assoc hle1]
            exact Nat.ModEq.add_right (r - 1) (Nat.mod_modEq _ _)
          change ((c.1 + r - m) % r + r - 1) % r = (c.1 + r - (m + 1)) % r
          rw [h1, show c.1 + r - m + r - 1 = (c.1 + r - (m + 1)) + r by omega,
            Nat.add_mod_right]
        have hprev_rot : prevCol hr1 ⟨(c.1 + r - m) % r, Nat.mod_lt _ (by omega)⟩ = rot c idx := by
          rw [hprev_eq]; apply Fin.ext; dsimp only [rot, idx, Equiv.coe_fn_mk]
          have := c.isLt; congr 1; omega
        refine Prod.ext ?_ hprev_eq
        rw [hprev_rot, hsub_rot c idx, Equiv.symm_symm]
    have hpermCol_eq : permCol C = (fwdList ++ bwdList).foldl Equiv.trans (Equiv.refl _) := by
      refine Equiv.ext fun ⟨w, c⟩ ↦ ?_
      rw [List.foldl_append]
      have hfold_init : ∀ (L : List (Equiv.Perm ((Fin r → Bool) × Fin r)))
          (p0 : Equiv.Perm ((Fin r → Bool) × Fin r)),
          L.foldl Equiv.trans p0 = p0.trans (L.foldl Equiv.trans (Equiv.refl _)) := by
        intro L; induction L with
        | nil => intro p0; simp
        | cons hd tl ih =>
          intro p0; simp only [List.foldl_cons, Equiv.refl_trans]
          rw [ih (p0.trans hd), ih hd, Equiv.trans_assoc]
      rw [hfold_init bwdList]
      simp only [permCol, swapP, Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodComm_symm,
        colPerm_apply]
      have hf_all := hfwd_trace r le_rfl w c
      have hb_all := hbwd_trace r le_rfl
        (((List.ofFn (Fc c)).foldl Equiv.trans (Equiv.refl _)) w) c
      rw [List.take_of_length_le (by simp [fwdList]), List.take_of_length_le (by simp)] at hf_all
      rw [List.take_of_length_le (by simp [bwdList]), List.take_of_length_le (by simp)] at hb_all
      have hcr : (⟨(c.1 + r) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = c :=
        Fin.ext (by dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt c.isLt])
      have hcr0 : (⟨(c.1 + r - r) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = c :=
        Fin.ext (by dsimp only; simp [Nat.mod_eq_of_lt c.isLt])
      rw [hcr] at hf_all; rw [hcr0] at hb_all
      rw [hf_all, hb_all]
      refine Prod.ext ?_ rfl
      dsimp only [Prod.swap]
      rw [(hFB c).2.2, List.foldl_append]
      have hfold_init' : ∀ (L : List (Equiv.Perm (Fin r → Bool)))
          (p0 : Equiv.Perm (Fin r → Bool)),
          L.foldl Equiv.trans p0 = p0.trans (L.foldl Equiv.trans (Equiv.refl _)) := by
        intro L; induction L with
        | nil => intro p0; simp
        | cons hd tl ih =>
          intro p0; simp only [List.foldl_cons, Equiv.refl_trans]
          rw [ih (p0.trans hd), ih hd, Equiv.trans_assoc]
      rw [hfold_init' (List.ofFn (Bc c)).reverse, Equiv.trans_apply]
    -- Bound routing time of any list of depth-`≤ 3` permutations by `3 * L.length`
    have hlist_le : ∀ (L : List (Equiv.Perm ((Fin r → Bool) × Fin r))),
        (∀ τ ∈ L, swapRoutingTime (cyclicButterfly r) a τ ≤ 3) →
        swapRoutingTime (cyclicButterfly r) a (L.foldl Equiv.trans (Equiv.refl _)) ≤
          3 * L.length := by
      intro L
      induction L with
      | nil =>
        intro _
        have h0 : swapRoutingTime (cyclicButterfly r) a (Equiv.refl _) ≤ 0 :=
          (swapRoutingTime_le_of_implements (SwapProtocol.id _ a) (by
            rw [SwapProtocol.implements_iff]; intro v; simp)).trans (by simp)
        simpa using h0
      | cons hd tl ih =>
        intro hall
        simp only [List.foldl_cons, Equiv.refl_trans, List.length_cons]
        have hfold_init : ∀ (M : List (Equiv.Perm ((Fin r → Bool) × Fin r)))
            (p0 : Equiv.Perm ((Fin r → Bool) × Fin r)),
            M.foldl Equiv.trans p0 = p0.trans (M.foldl Equiv.trans (Equiv.refl _)) := by
          intro M; induction M with
          | nil => intro p0; simp
          | cons h t iht =>
            intro p0; simp only [List.foldl_cons, Equiv.refl_trans]
            rw [iht (p0.trans h), iht h, Equiv.trans_assoc]
        rw [hfold_init tl hd]
        have h1 := swapRoutingTime_le_of_comp hconn a hd (tl.foldl Equiv.trans (Equiv.refl _))
        have h2 := hall hd List.mem_cons_self
        have h3 := ih fun τ hτ ↦ hall τ (List.mem_cons_of_mem hd hτ)
        omega
    rw [hpermCol_eq]
    have hall : ∀ τ ∈ fwdList ++ bwdList, swapRoutingTime (cyclicButterfly r) a τ ≤ 3 := by
      intro τ hτ
      rcases List.mem_append.mp hτ with hf | hb
      · rw [List.mem_ofFn] at hf
        rcases hf with ⟨t, rfl⟩
        exact swapRoutingTime_butterflyShift_le hr ha (gFwd t) (hgFwd_bf t)
      · rw [List.mem_reverse, List.mem_ofFn] at hb
        rcases hb with ⟨t, rfl⟩
        exact (swapRoutingTime_symm hconn a _).trans
          (swapRoutingTime_butterflyShift_le hr ha (gBwd t) (hgBwd_bf t))
    have hlen : (fwdList ++ bwdList).length = 2 * r := by simp [fwdList, bwdList]; ring
    have hbound := hlist_le (fwdList ++ bwdList) hall
    rw [hlen] at hbound
    omega
  -- Combine `R₁`, `C`, `R₂`: `r + 6 * r + r = 8 * r`
  rw [hπ_eq]
  have h1 := swapRoutingTime_le_of_comp hconn a (permRow R₁) ((permCol C).trans (permRow R₂))
  have h2 := swapRoutingTime_le_of_comp hconn a (permCol C) (permRow R₂)
  have hr1' := hrow_le R₁
  have hr2' := hrow_le R₂
  omega

/-- **Section 6.5 (`main.tex` L834–837)**: on every cyclic butterfly graph `B_r` (`r ≥ 3`,
`1 ≤ a`), the worst-case teleportation advantage is bounded by a universal constant:
`adv(B_r) ≤ 16 = O(1)`. -/
theorem teleAdvantage_cyclicButterfly_le {r a : ℕ} (hr : 3 ≤ r) (ha : 1 ≤ a) :
    teleAdvantage (cyclicButterfly r) a ≤ 16 := by
  have hr2 : 2 ≤ r := by omega
  have hconn := cyclicButterfly_connected hr2
  have hcard : 2 ≤ Fintype.card ((Fin r → Bool) × Fin r) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    nlinarith
  have hswap : (worstSwapRoutingTime (cyclicButterfly r) a : ℝ) ≤ 8 * (r : ℝ) := by
    exact_mod_cast worstSwapRoutingTime_cyclicButterfly_le hr ha
  have htele_ge : (r : ℝ) / 2 ≤ (worstTeleRoutingTime (cyclicButterfly r) a : ℝ) := by
    have hinv := inv_vertexExpansion_le_worstTeleRoutingTime hconn hcard a
    have hc_pos := vertexExpansion_pos hconn hcard
    have hc_le := vertexExpansion_cyclicButterfly_le hr2
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hdiv : (r : ℝ) / 2 ≤ 1 / vertexExpansion (cyclicButterfly r) := by
      rw [div_le_div_iff₀ (by norm_num) hc_pos]
      have := mul_le_mul_of_nonneg_left hc_le hr_pos.le
      rw [mul_div_cancel₀ _ hr_pos.ne'] at this
      linarith
    exact hdiv.trans hinv
  have htele_pos : (0 : ℝ) < (worstTeleRoutingTime (cyclicButterfly r) a : ℝ) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    linarith
  rw [teleAdvantage_eq, div_le_iff₀ htele_pos]
  nlinarith

end CyclicButterflyRouting

/-! ### 3. Concrete Non-Vacuity Witnesses for All Headline Theorems -/

section NonVacuityWitnesses

/-- Unconditional concrete non-vacuity witness on intended non-degenerate graphs (`K_4`, `P_4`,
`W_9`, `L(3)`, `P_4^{□ 2}`, `Q_3`, `B_3`), simultaneously instantiating the standing hypotheses of
every headline routing, expansion, and teleportation-advantage theorem in `arXiv:2204.04185`. -/
theorem headline_theorems_nonvacuity_witness :
    -- 1. Complete graph `K_4`: `adv(K_4) = 1`
    teleAdvantage (⊤ : SimpleGraph (Fin 4)) 2 = 1 ∧
    -- 2. Path graph `P_4`: `rt_swap(P_4) ≤ 4` and `adv(P_4) ≤ 48` (`a = 3`)
    (worstSwapRoutingTime (pathGraph 4) 3 ≤ 4 ∧
      teleAdvantage (pathGraph 4) 3 ≤ 48) ∧
    -- 3. 2D Grid `P_4^{□ 2}`: `rt_swap ≤ 12` and `adv ≤ 12`
    (worstSwapRoutingTime (gridGraph 4 2) 0 ≤ 12 ∧
      teleAdvantage (gridGraph 4 2) 0 ≤ 12) ∧
    -- 4. Hypercube `Q_3`: `3 ≤ rt_swap(Q_3) ≤ 6`, `adv(Q_3) ≤ 32`
    (3 ≤ worstSwapRoutingTime (hypercubeGraph 3) 0 ∧
      worstSwapRoutingTime (hypercubeGraph 3) 0 ≤ 6 ∧
      teleAdvantage (hypercubeGraph 3) 0 ≤ 32) ∧
    -- 5. Cyclic butterfly `B_3`: `4`-regular, `diam ≤ 6`, `rt_swap ≤ 24`, `adv ≤ 16`
    ((cyclicButterfly 3).IsRegularOfDegree 4 ∧
      (cyclicButterfly 3).diam ≤ 6 ∧
      worstSwapRoutingTime (cyclicButterfly 3) 1 ≤ 24 ∧
      teleAdvantage (cyclicButterfly 3) 1 ≤ 16) ∧
    -- 6. Spectral expander bound instantiated on `K_4` (`a = 2`)
    ((worstSwapRoutingTime (⊤ : SimpleGraph (Fin 4)) 2 : ℝ) ≤
      12000 * (degRatio (⊤ : SimpleGraph (Fin 4)) /
        (⊤ : SimpleGraph (Fin 4)).normSpectralGap ^ 2) * (Real.log 4) ^ 2) ∧
    -- 7. Wheel super-diametric example `W_9` (`l = 2`, `N = 8`, `a = 4`)
    (wheelGraph 8).diam = 2 ∧
    -- 8. Exponential ladder `L(3)` (`7` vertices, `diam = 2`)
    ((ladderGraph 3).Connected ∧ (ladderGraph 3).diam = 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact teleAdvantage_top_eq_one (by simp) 2
  · refine ⟨worstSwapRoutingTime_pathGraph_le 4 3, ?_⟩
    exact teleAdvantage_pathGraph_le (N := 4) (a := 3) (by omega) (by omega)
  · refine ⟨worstSwapRoutingTime_gridGraph_le (by omega) (by omega) 0, ?_⟩
    have hgrid := teleAdvantage_gridGraph_le (n := 4) (d := 2) (by omega) (by omega) 0
    have h62 : (6 * (2 : ℕ) : ℝ) = 12 := by norm_num
    linarith
  · have hq := worstSwapRoutingTime_hypercube_bounds (d := 3) (by omega) 0
    have ha := teleAdvantage_hypercube_le (d := 3) (by omega) 0
    have hsq : Real.sqrt ((3 + 1 : ℕ) : ℝ) = 2 := by
      rw [show ((3 + 1 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq] at ha
    exact ⟨hq.1, hq.2, by linarith⟩
  · exact ⟨cyclicButterfly_isRegularOfDegree (by omega),
      cyclicButterfly_diam_le (by omega),
      worstSwapRoutingTime_cyclicButterfly_le (by omega) (by omega),
      teleAdvantage_cyclicButterfly_le (by omega) (by omega)⟩
  · have h := worstSwapRoutingTime_le_expander (G := (⊤ : SimpleGraph (Fin 4)))
      SimpleGraph.connected_top (by simp) (a := 2) (by omega)
    simpa [Fintype.card_fin] using h
  · exact (wheel_superdiametric_advantage (l := 2) (a := 4) (by omega) (by omega)).1
  · exact ⟨ladderGraph_connected (by omega), ladderGraph_diam_eq (by omega)⟩

end NonVacuityWitnesses

end Papers.arxiv_2204_04185
