module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikolai Karol, "An existence criterion for a cycle such that the vertex set beyond this cycle is
independent", arXiv:2203.13549 (v2), https://arxiv.org/abs/2203.13549. Original paper copyright (c)
2020 Nikolai Karol, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin

/-!
# Path/Cycle `List`/`Fin` Surgery and Cyclic Counting Lemmas

This module provides reusable infrastructure for converting between `SimpleGraph.Walk` paths/cycles
and explicit `List` or `Fin` parametrizations, together with combinatorial counting bounds on
`Fin k` and cyclic `Fin r`, and path/cycle insertion and arc-splitting surgery lemmas.

## Main declarations

- **List / `Fin` ↔ Path & Cycle bridges**:
  `Papers.arxiv_2203_13549.exists_isPath_of_isChain`,
  `Papers.arxiv_2203_13549.exists_isCycle_of_isChain`,
  `Papers.arxiv_2203_13549.exists_isPath_of_fin`, `Papers.arxiv_2203_13549.exists_isCycle_of_fin`,
  `Papers.arxiv_2203_13549.Walk.IsPath.exists_fin_param`,
  `Papers.arxiv_2203_13549.Walk.IsCycle.exists_fin_param`,
  `Papers.arxiv_2203_13549.Walk.IsCycle.exists_fin_param_of_mem`.
- **Combinatorial counting lemmas**:
  `Papers.arxiv_2203_13549.two_mul_card_le_of_no_adj_fin`,
  `Papers.arxiv_2203_13549.two_mul_card_le_of_no_adj_cycle`,
  `Papers.arxiv_2203_13549.three_mul_card_le_of_no_close_cycle`,
  `Papers.arxiv_2203_13549.mul_le_of_cyclic_gap`,
  `Papers.arxiv_2203_13549.cyclic_three_type_gap_bound`,
  `Papers.arxiv_2203_13549.path_two_step_mark_bound`.
- **`Fin`-path/cycle surgery helpers**:
  `Papers.arxiv_2203_13549.fin_path_insert`, `Papers.arxiv_2203_13549.fin_cycle_insert`,
  `Papers.arxiv_2203_13549.fin_cycle_arc_walk`, `Papers.arxiv_2203_13549.fin_cycle_two_arcs`.

## Source correspondence

Infrastructure supporting the path/cycle surgery and cyclic counting arguments in Nikolai Karol,
*An existence criterion for a cycle such that the vertex set beyond this cycle is independent*
(`arXiv:2203.13549v2`).
-/

public section

open SimpleGraph

namespace Papers.arxiv_2203_13549

/-! ### Private modular arithmetic helpers -/

private lemma add_mod_eq_iff {r a b c : ℕ} (hb : b < r) (hc : c < r) :
    (a + b) % r = (a + c) % r ↔ b = c := by
  constructor
  · intro h
    have h' : (a % r + b) % r = (a % r + c) % r := by
      simpa [Nat.add_mod] using h
    have ha : a % r < r := Nat.mod_lt a (by omega)
    by_cases h1 : a % r + b < r <;> by_cases h2 : a % r + c < r
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h'
      omega
    · have h2' : (a % r + c) % r = a % r + c - r := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt h1, h2'] at h'
      omega
    · have h1' : (a % r + b) % r = a % r + b - r := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1', Nat.mod_eq_of_lt h2] at h'
      omega
    · have h1' : (a % r + b) % r = a % r + b - r := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h2' : (a % r + c) % r = a % r + c - r := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1', h2'] at h'
      omega
  · rintro rfl
    rfl

private lemma add_mod_left_eq_iff {r a b c : ℕ} (ha : a < r) (hb : b < r) :
    (a + c) % r = (b + c) % r ↔ a = b := by
  rw [Nat.add_comm a c, Nat.add_comm b c, add_mod_eq_iff ha hb]

private lemma cycDist_props {r : ℕ} {i j : Fin r} (hij : i ≠ j) :
    let d := (j.val + r - i.val) % r
    1 ≤ d ∧ d < r ∧ (i.val + d) % r = j.val ∧ (j.val + (r - d)) % r = i.val := by
  have hi := i.isLt
  have hj := j.isLt
  have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  dsimp only
  by_cases hlt : i.val < j.val
  · have hd : (j.val + r - i.val) % r = j.val - i.val := by
      rw [show j.val + r - i.val = (j.val - i.val) + r by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hd]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt hj]
    · rw [show j.val + (r - (j.val - i.val)) = i.val + r by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have hd : (j.val + r - i.val) % r = j.val + r - i.val :=
      Nat.mod_eq_of_lt (by omega)
    rw [hd]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [show i.val + (j.val + r - i.val) = j.val + r by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · rw [show j.val + (r - (j.val + r - i.val)) = i.val by omega, Nat.mod_eq_of_lt hi]

/-! ### Section 1: List / `Fin` ↔ Path & Cycle bridges -/

/-- A duplicate-free adjacency chain in `G` with given head `a` and last element `b` yields a path
from `a` to `b` whose support is the chain and whose length is `l.length - 1`. -/
theorem exists_isPath_of_isChain {V : Type*} {G : SimpleGraph V} {l : List V} {a b : V}
    (ha : l.head? = some a) (hb : l.getLast? = some b) (hnd : l.Nodup)
    (hch : l.IsChain G.Adj) :
    ∃ p : G.Walk a b, p.IsPath ∧ p.support = l ∧ p.length = l.length - 1 := by
  have hne : l ≠ [] := by
    rintro rfl
    simp at ha
  have hhead : l.head hne = a := by
    rw [List.head?_eq_some_head hne] at ha
    exact Option.some.inj ha
  have hlast : l.getLast hne = b := by
    rw [List.getLast?_eq_some_getLast hne] at hb
    exact Option.some.inj hb
  let q : G.Walk (l.head hne) (l.getLast hne) := Walk.ofSupport l hne hch
  refine ⟨q.copy hhead hlast, ?_, ?_, ?_⟩
  · rw [Walk.isPath_copy, Walk.isPath_def, Walk.support_ofSupport]
    exact hnd
  · rw [Walk.support_copy, Walk.support_ofSupport]
  · rw [Walk.length_copy, Walk.length_ofSupport]

/-- A duplicate-free adjacency chain of length at least `3` whose last vertex is adjacent to its
first vertex yields a cycle of length `l.length` with the same vertex support. -/
theorem exists_isCycle_of_isChain {V : Type*} {G : SimpleGraph V} {l : List V}
    (h3 : 3 ≤ l.length) (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hclose : G.Adj (l.getLast (List.ne_nil_of_length_pos (by omega)))
      (l.head (List.ne_nil_of_length_pos (by omega)))) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = l.length ∧
      ∀ v, v ∈ c.support ↔ v ∈ l := by
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  let p : G.Walk (l.head hne) (l.getLast hne) := Walk.ofSupport l hne hch
  let c : G.Walk (l.getLast hne) (l.getLast hne) := Walk.cons hclose p
  have hp : p.IsPath := Walk.IsPath.mk' (by rw [Walk.support_ofSupport]; exact hnd)
  have hclen : c.length = l.length := by
    rw [Walk.length_cons, Walk.length_ofSupport]
    omega
  refine ⟨l.getLast hne, c, ?_, hclen, fun v ↦ ?_⟩
  · rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    exact ⟨by simpa [c] using hp, by omega⟩
  · rw [show c.support = l.getLast hne :: l by rw [Walk.support_cons, Walk.support_ofSupport]]
    simp only [List.mem_cons, or_iff_right_iff_imp]
    rintro rfl
    exact List.getLast_mem hne

/-- An injective sequence `f : Fin k → V` (`k ≥ 1`) with consecutive vertices adjacent yields a
path from `f 0` to `f (k - 1)` of length `k - 1` whose support is `Set.range f`. -/
theorem exists_isPath_of_fin {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (f : Fin k → V) (hf : Function.Injective f)
    (hadj : ∀ i : ℕ, (hi : i + 1 < k) → G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) :
    ∃ p : G.Walk (f ⟨0, by omega⟩) (f ⟨k - 1, by omega⟩),
      p.IsPath ∧ p.length = k - 1 ∧ ∀ v, v ∈ p.support ↔ v ∈ Set.range f := by
  let l := List.ofFn f
  have hlen : l.length = k := List.length_ofFn
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have ha : l.head? = some (f ⟨0, by omega⟩) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simp [l]
  have hb : l.getLast? = some (f ⟨k - 1, by omega⟩) := by
    rw [List.getLast?_eq_getElem?, hlen, List.getElem?_eq_getElem (by omega)]
    simp [l]
  have hnd : l.Nodup := List.nodup_ofFn.mpr hf
  have hch : l.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [hlen] at hi
    simpa [l] using hadj i hi
  obtain ⟨p, hp, hsupp, hplen⟩ := exists_isPath_of_isChain ha hb hnd hch
  refine ⟨p, hp, by omega, fun v ↦ ?_⟩
  rw [hsupp]
  exact List.mem_ofFn

/-- An injective cyclic sequence `f : Fin r → V` (`r ≥ 3`) with cyclically consecutive vertices
adjacent yields a cycle of length `r` whose support is `Set.range f`. -/
theorem exists_isCycle_of_fin {V : Type*} {G : SimpleGraph V} {r : ℕ} (hr : 3 ≤ r)
    (f : Fin r → V) (hf : Function.Injective f)
    (hadj : ∀ i : Fin r, G.Adj (f i) (f ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = r ∧
      ∀ v, v ∈ c.support ↔ v ∈ Set.range f := by
  let l := List.ofFn f
  have hlen : l.length = r := List.length_ofFn
  have h3 : 3 ≤ l.length := by omega
  have hnd : l.Nodup := List.nodup_ofFn.mpr hf
  have hch : l.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [hlen] at hi
    have hmod : (i + 1) % r = i + 1 := Nat.mod_eq_of_lt hi
    simpa [l, hmod] using hadj ⟨i, by omega⟩
  have hclose : G.Adj (l.getLast (List.ne_nil_of_length_pos (by omega)))
      (l.head (List.ne_nil_of_length_pos (by omega))) := by
    have hlast : l.getLast (List.ne_nil_of_length_pos (by omega)) = f ⟨r - 1, by omega⟩ := by
      rw [List.getLast_eq_getElem]
      simp [l]
    have hhead : l.head (List.ne_nil_of_length_pos (by omega)) = f ⟨0, by omega⟩ := by
      rw [List.head_eq_getElem]
      simp [l]
    rw [hlast, hhead]
    have hmod : (r - 1 + 1) % r = 0 := by
      rw [show r - 1 + 1 = r by omega, Nat.mod_self]
    simpa [hmod] using hadj ⟨r - 1, by omega⟩
  obtain ⟨u, c, hc, hclen, hsupp⟩ := exists_isCycle_of_isChain h3 hnd hch hclose
  refine ⟨u, c, hc, by omega, fun v ↦ ?_⟩
  rw [hsupp]
  exact List.mem_ofFn

/-- A path `p : G.Walk a b` admits an injective `Fin (p.length + 1)` parametrization from `a` to
`b` preserving adjacency and vertex support. -/
theorem Walk.IsPath.exists_fin_param {V : Type*} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) :
    ∃ f : Fin (p.length + 1) → V,
      Function.Injective f ∧
      f ⟨0, by omega⟩ = a ∧
      f ⟨p.length, by omega⟩ = b ∧
      (∀ i : ℕ, (hi : i + 1 < p.length + 1) → G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) ∧
      (∀ v, v ∈ p.support ↔ v ∈ Set.range f) := by
  refine ⟨fun i ↦ p.getVert i.val, ?_, Walk.getVert_zero p, Walk.getVert_length p,
    fun i hi ↦ p.adj_getVert_succ (Nat.lt_of_succ_lt_succ hi), fun v ↦ ?_⟩
  · intro i j hij
    exact Fin.ext (hp.getVert_injOn (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt) hij)
  · rw [Walk.mem_support_iff_exists_getVert]
    constructor
    · rintro ⟨n, rfl, hn⟩
      exact ⟨⟨n, Nat.lt_succ_of_le hn⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, rfl, Nat.lt_succ_iff.mp i.isLt⟩

/-- A cycle `c : G.Walk u u` admits an injective `Fin c.length` parametrization starting at `u`
preserving cyclic adjacency and vertex support. -/
theorem Walk.IsCycle.exists_fin_param {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) :
    ∃ f : Fin c.length → V,
      Function.Injective f ∧
      f ⟨0, by have := hc.three_le_length; omega⟩ = u ∧
      (∀ i : Fin c.length,
        G.Adj (f i)
          (f ⟨(i.val + 1) % c.length, Nat.mod_lt _ (by have := hc.three_le_length; omega)⟩)) ∧
      (∀ v, v ∈ c.support ↔ v ∈ Set.range f) := by
  have h3 := hc.three_le_length
  refine ⟨fun i ↦ c.getVert i.val, ?_, Walk.getVert_zero c, fun i ↦ ?_, fun v ↦ ?_⟩
  · intro i j hij
    exact Fin.ext (hc.getVert_injOn' (Nat.le_sub_one_of_lt i.isLt)
      (Nat.le_sub_one_of_lt j.isLt) hij)
  · by_cases hi : i.val + 1 < c.length
    · simpa [Nat.mod_eq_of_lt hi] using c.adj_getVert_succ i.isLt
    · have heq : i.val + 1 = c.length := by omega
      have hmod : (i.val + 1) % c.length = 0 := by rw [heq, Nat.mod_self]
      have hstep := c.adj_getVert_succ i.isLt
      rw [heq, Walk.getVert_length] at hstep
      simpa [hmod] using hstep
  · rw [Walk.mem_support_iff_exists_getVert]
    constructor
    · rintro ⟨n, rfl, hn⟩
      by_cases hlt : n < c.length
      · exact ⟨⟨n, hlt⟩, rfl⟩
      · have hne : n = c.length := by omega
        subst hne
        exact ⟨⟨0, by omega⟩, by simp⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, rfl, le_of_lt i.isLt⟩

/-- A cycle `c : G.Walk u u` admits an injective `Fin c.length` parametrization starting at any
chosen vertex `w ∈ c.support`, preserving cyclic adjacency and vertex support. -/
theorem Walk.IsCycle.exists_fin_param_of_mem {V : Type*} {G : SimpleGraph V} {u w : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hw : w ∈ c.support) :
    ∃ f : Fin c.length → V,
      Function.Injective f ∧
      f ⟨0, by have := hc.three_le_length; omega⟩ = w ∧
      (∀ i : Fin c.length,
        G.Adj (f i)
          (f ⟨(i.val + 1) % c.length, Nat.mod_lt _ (by have := hc.three_le_length; omega)⟩)) ∧
      (∀ v, v ∈ c.support ↔ v ∈ Set.range f) := by
  have h3 := hc.three_le_length
  obtain ⟨f, hf, -, hadj, hsupp⟩ := Walk.IsCycle.exists_fin_param hc
  obtain ⟨i₀, hi₀⟩ := (hsupp w).mp hw
  let g : Fin c.length → V :=
    fun j ↦ f ⟨(i₀.val + j.val) % c.length, Nat.mod_lt _ (by omega)⟩
  refine ⟨g, ?_, ?_, fun j ↦ ?_, fun v ↦ ?_⟩
  · intro j₁ j₂ hj
    have hval := congrArg Fin.val (hf hj)
    exact Fin.ext ((add_mod_eq_iff j₁.isLt j₂.isLt).mp hval)
  · simp [g, Nat.mod_eq_of_lt i₀.isLt, hi₀]
  · have hstep := hadj ⟨(i₀.val + j.val) % c.length, Nat.mod_lt _ (by omega)⟩
    have hidx : ((i₀.val + j.val) % c.length + 1) % c.length =
        (i₀.val + (j.val + 1) % c.length) % c.length := by
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    simpa [g, hidx] using hstep
  · rw [hsupp v]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨⟨(k.val + c.length - i₀.val) % c.length, Nat.mod_lt _ (by omega)⟩, ?_⟩
      by_cases hkeq : i₀ = k
      · subst hkeq
        simp [g, Nat.mod_eq_of_lt i₀.isLt]
      · obtain ⟨-, -, hsum, -⟩ := cycDist_props hkeq
        simp [g, hsum]
    · rintro ⟨j, rfl⟩
      exact ⟨_, rfl⟩

/-! ### Section 2: Combinatorial counting lemmas on `Fin k` and cyclic `Fin r` -/

/-- A subset `S ⊆ Fin k` containing no two consecutive elements satisfies `2 * S.card ≤ k + 1`. -/
theorem two_mul_card_le_of_no_adj_fin {k : ℕ} (S : Finset (Fin k))
    (hS : ∀ i : ℕ, (hi : i + 1 < k) → ⟨i, by omega⟩ ∈ S → ⟨i + 1, hi⟩ ∉ S) :
    2 * S.card ≤ k + 1 := by
  classical
  let φ₀ : Fin k → Fin (k + 1) := fun x ↦ ⟨x.val, by omega⟩
  let φ₁ : Fin k → Fin (k + 1) := fun x ↦ ⟨x.val + 1, by omega⟩
  have hφ₀ : Function.Injective φ₀ := fun x y h ↦ Fin.ext (by simpa [φ₀] using congrArg Fin.val h)
  have hφ₁ : Function.Injective φ₁ := fun x y h ↦ Fin.ext (by
    have := congrArg Fin.val h
    simp only [φ₁] at this
    omega)
  have hdisj : Disjoint (S.image φ₀) (S.image φ₁) := by
    rw [Finset.disjoint_left]
    intro z hz₀ hz₁
    rcases Finset.mem_image.mp hz₀ with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hz₁ with ⟨y, hy, hxy⟩
    have hval : y.val + 1 = x.val := by simpa [φ₀, φ₁] using congrArg Fin.val hxy
    exact hS y.val (by omega) hy (by convert hx using 1; exact Fin.ext hval)
  have hcard : (S.image φ₀ ∪ S.image φ₁).card = 2 * S.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hφ₀,
      Finset.card_image_of_injective _ hφ₁, two_mul]
  calc 2 * S.card = (S.image φ₀ ∪ S.image φ₁).card := hcard.symm
    _ ≤ (Finset.univ : Finset (Fin (k + 1))).card := Finset.card_le_univ _
    _ = k + 1 := Fintype.card_fin (k + 1)

/-- A subset `S ⊆ Fin r` (`r ≥ 2`) containing no two cyclically adjacent elements satisfies
`2 * S.card ≤ r`. -/
theorem two_mul_card_le_of_no_adj_cycle {r : ℕ} (hr : 2 ≤ r) (S : Finset (Fin r))
    (hS : ∀ i : Fin r, i ∈ S → ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩ ∉ S) :
    2 * S.card ≤ r := by
  classical
  let shift : Fin r → Fin r := fun x ↦ ⟨(x.val + 1) % r, Nat.mod_lt _ (by omega)⟩
  have hshift : Function.Injective shift := fun x y h ↦ by
    have hval : (x.val + 1) % r = (y.val + 1) % r := congrArg Fin.val h
    exact Fin.ext ((add_mod_left_eq_iff x.isLt y.isLt).mp hval)
  have hdisj : Disjoint S (S.image shift) := by
    rw [Finset.disjoint_left]
    intro x hx hxi
    rcases Finset.mem_image.mp hxi with ⟨y, hy, rfl⟩
    exact hS y hy hx
  have hcard : (S ∪ S.image shift).card = 2 * S.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hshift, two_mul]
  calc 2 * S.card = (S ∪ S.image shift).card := hcard.symm
    _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
    _ = r := Fintype.card_fin r

/-- A subset `S ⊆ Fin r` (`r ≥ 3`) with no two elements at cyclic distance `1` or `2` satisfies
`3 * S.card ≤ r`. -/
theorem three_mul_card_le_of_no_close_cycle {r : ℕ} (hr : 3 ≤ r) (S : Finset (Fin r))
    (hS : ∀ i : Fin r, i ∈ S →
      ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩ ∉ S ∧
      ⟨(i.val + 2) % r, Nat.mod_lt _ (by omega)⟩ ∉ S) :
    3 * S.card ≤ r := by
  classical
  let shift1 : Fin r → Fin r := fun x ↦ ⟨(x.val + 1) % r, Nat.mod_lt _ (by omega)⟩
  let shift2 : Fin r → Fin r := fun x ↦ ⟨(x.val + 2) % r, Nat.mod_lt _ (by omega)⟩
  have hsh1 : Function.Injective shift1 := fun x y h ↦
    Fin.ext ((add_mod_left_eq_iff x.isLt y.isLt).mp (congrArg Fin.val h))
  have hsh2 : Function.Injective shift2 := fun x y h ↦
    Fin.ext ((add_mod_left_eq_iff x.isLt y.isLt).mp (congrArg Fin.val h))
  have h01 : Disjoint S (S.image shift1) := by
    rw [Finset.disjoint_left]
    intro x hx hxi
    rcases Finset.mem_image.mp hxi with ⟨y, hy, rfl⟩
    exact (hS y hy).1 hx
  have h02 : Disjoint S (S.image shift2) := by
    rw [Finset.disjoint_left]
    intro x hx hxi
    rcases Finset.mem_image.mp hxi with ⟨y, hy, rfl⟩
    exact (hS y hy).2 hx
  have h12 : Disjoint (S.image shift1) (S.image shift2) := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases Finset.mem_image.mp hz₁ with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨y, hy, hxy⟩
    have hval : (y.val + 2) % r = (x.val + 1) % r := congrArg Fin.val hxy
    have hstep : ((y.val + 1) % r + 1) % r = (x.val + 1) % r := by
      rw [Nat.mod_add_mod, Nat.add_assoc]
      exact hval
    have heq : (y.val + 1) % r = x.val :=
      (add_mod_left_eq_iff (Nat.mod_lt _ (by omega)) x.isLt).mp hstep
    exact (hS y hy).1 (by convert hx using 1; exact Fin.ext heq)
  have hcard : (S ∪ S.image shift1 ∪ S.image shift2).card = 3 * S.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩),
      Finset.card_union_of_disjoint h01,
      Finset.card_image_of_injective _ hsh1, Finset.card_image_of_injective _ hsh2]
    omega
  calc 3 * S.card = (S ∪ S.image shift1 ∪ S.image shift2).card := hcard.symm
    _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
    _ = r := Fintype.card_fin r

/-- If `S ⊆ Fin r` (`r ≥ 1`) has at least two elements and any two distinct elements of `S` are at
forward cyclic distance at least `d` (`d ≥ 1`), then `S.card * d ≤ r`. -/
theorem mul_le_of_cyclic_gap {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) (S : Finset (Fin r))
    (hS2 : 2 ≤ S.card)
    (hgap : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ t : ℕ, 1 ≤ t → t < d → (i.val + t) % r ≠ j.val) :
    S.card * d ≤ r := by
  classical
  have hdr : d ≤ r := by
    by_contra hlt
    push Not at hlt
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    obtain ⟨hd1, hdr', hsum, -⟩ := cycDist_props hij
    exact hgap i hi j hj hij _ hd1 (by omega) hsum
  have hd_pos : 0 < d := by omega
  let φ : Fin r × ℕ → Fin r := fun p ↦ ⟨(p.1.val + p.2) % r, Nat.mod_lt _ (by omega)⟩
  have hinj : Set.InjOn φ ↑(S ×ˢ Finset.range d) := by
    intro ⟨i₁, t₁⟩ h₁ ⟨i₂, t₂⟩ h₂ hEq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at h₁ h₂
    have hval : (i₁.val + t₁) % r = (i₂.val + t₂) % r := congrArg Fin.val hEq
    by_cases hij : i₁ = i₂
    · subst hij
      have ht : t₁ = t₂ := (add_mod_eq_iff (by omega) (by omega)).mp hval
      exact Prod.ext rfl ht
    · exfalso
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · have hmod : (i₂.val + (t₂ - t₁)) % r = i₁.val := by
          have h1 : (i₁.val + t₁) % r = ((i₂.val + (t₂ - t₁)) % r + t₁) % r := by
            rw [Nat.add_mod ((i₂.val + (t₂ - t₁)) % r), Nat.mod_mod, ← Nat.add_mod,
              show i₂.val + (t₂ - t₁) + t₁ = i₂.val + t₂ by omega]
            exact hval
          exact ((add_mod_left_eq_iff i₁.isLt (Nat.mod_lt _ (by omega))).mp h1).symm
        exact hgap i₂ h₂.1 i₁ h₁.1 (Ne.symm hij) (t₂ - t₁) (by omega) (by omega) hmod
      · exact hij (Fin.ext ((add_mod_left_eq_iff i₁.isLt i₂.isLt).mp hval))
      · have hmod : (i₁.val + (t₁ - t₂)) % r = i₂.val := by
          have h1 : (i₂.val + t₂) % r = ((i₁.val + (t₁ - t₂)) % r + t₂) % r := by
            rw [Nat.add_mod ((i₁.val + (t₁ - t₂)) % r), Nat.mod_mod, ← Nat.add_mod,
              show i₁.val + (t₁ - t₂) + t₂ = i₁.val + t₁ by omega]
            exact hval.symm
          exact ((add_mod_left_eq_iff i₂.isLt (Nat.mod_lt _ (by omega))).mp h1).symm
        exact hgap i₁ h₁.1 i₂ h₂.1 hij (t₁ - t₂) (by omega) (by omega) hmod
  calc S.card * d
      = (S ×ˢ Finset.range d).card := by rw [Finset.card_product, Finset.card_range]
    _ = ((S ×ˢ Finset.range d).image φ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
    _ = r := Fintype.card_fin r

/-- Three-type cyclic gap bound: if `A, B, AB ⊆ Fin r` (`r ≥ 3`, `d ≥ 3`) are pairwise disjoint
with at least two of them nonempty, such that neither `A` nor `B` contains two cyclically adjacent
elements, and any two distinct elements of `A ∪ B ∪ AB` not both in `A` and not both in `B` are at
forward cyclic distance at least `d`, then
`2 * (d - 3) + 2 * (A.card + B.card) + 3 * AB.card ≤ r`. -/
theorem cyclic_three_type_gap_bound {r d : ℕ} (hr : 3 ≤ r) (hd : 3 ≤ d)
    (A B AB : Finset (Fin r))
    (hAB_disj : Disjoint A B) (hA_AB : Disjoint A AB) (hB_AB : Disjoint B AB)
    (hA : ∀ i ∈ A, ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩ ∉ A)
    (hB : ∀ i ∈ B, ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩ ∉ B)
    (hgap : ∀ i ∈ A ∪ B ∪ AB, ∀ j ∈ A ∪ B ∪ AB, i ≠ j →
      ¬ (i ∈ A ∧ j ∈ A) → ¬ (i ∈ B ∧ j ∈ B) →
      ∀ t : ℕ, 1 ≤ t → t < d → (i.val + t) % r ≠ j.val)
    (hnonempty : (A.Nonempty ∧ B.Nonempty) ∨ (A.Nonempty ∧ AB.Nonempty) ∨
      (B.Nonempty ∧ AB.Nonempty)) :
    2 * (d - 3) + 2 * (A.card + B.card) + 3 * AB.card ≤ r := by
  classical
  let S : Finset (Fin r) := A ∪ B ∪ AB
  have hS2 : 2 ≤ S.card := by
    have hcardS : S.card = A.card + B.card + AB.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hA_AB, hB_AB⟩),
        Finset.card_union_of_disjoint hAB_disj]
    rcases hnonempty with ⟨hAn, hBn⟩ | ⟨hAn, hABn⟩ | ⟨hBn, hABn⟩
    · have := hAn.card_pos; have := hBn.card_pos; omega
    · have := hAn.card_pos; have := hABn.card_pos; omega
    · have := hBn.card_pos; have := hABn.card_pos; omega
  let fwdSet : Fin r → Finset ℕ := fun i ↦
    (Finset.Ioo 0 r).filter fun t ↦ (⟨(i.val + t) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) ∈ S
  have hfwd_ne : ∀ i ∈ S, (fwdSet i).Nonempty := by
    intro i _
    obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) i
    obtain ⟨hd1, hdr, hsum, -⟩ := cycDist_props (Ne.symm hji)
    refine ⟨(j.val + r - i.val) % r, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, hdr⟩, ?_⟩⟩
    convert hj using 1
    exact Fin.ext hsum
  let gap : Fin r → ℕ := fun i ↦ if hi : i ∈ S then (fwdSet i).min' (hfwd_ne i hi) else 0
  let next : Fin r → Fin r := fun i ↦ ⟨(i.val + gap i) % r, Nat.mod_lt _ (by omega)⟩
  have hgap_mem : ∀ i ∈ S, gap i ∈ fwdSet i := by
    intro i hi
    simp only [gap, dite_eq_left hi]
    exact Finset.min'_mem (fwdSet i) (hfwd_ne i hi)
  have hgap_pos : ∀ i ∈ S, 1 ≤ gap i := fun i hi ↦ by
    have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp (hgap_mem i hi)).1).1
    omega
  have hgap_lt : ∀ i ∈ S, gap i < r := fun i hi ↦
    (Finset.mem_Ioo.mp (Finset.mem_filter.mp (hgap_mem i hi)).1).2
  have hnext_mem : ∀ i ∈ S, next i ∈ S := fun i hi ↦
    (Finset.mem_filter.mp (hgap_mem i hi)).2
  have hnext_ne : ∀ i ∈ S, next i ≠ i := by
    intro i hi hEq
    have hval : (i.val + gap i) % r = i.val := congrArg Fin.val hEq
    have h0 : (i.val + gap i) % r = (i.val + 0) % r := by
      rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
      exact hval
    have := (add_mod_eq_iff (hgap_lt i hi) (by omega)).mp h0
    have := hgap_pos i hi
    omega
  have hgap_min : ∀ i ∈ S, ∀ t : ℕ, 1 ≤ t → t < r →
      (⟨(i.val + t) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) ∈ S → gap i ≤ t := by
    intro i hi t ht1 htr hmem
    simp only [gap, dite_eq_left hi]
    exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, htr⟩, hmem⟩)
  -- Injectivity of `(i, t) ↦ (i + t) mod r` over `{(i, t) | i ∈ S, t < gap i}` gives `∑ gap ≤ r`.
  have hsum_le : ∑ i ∈ S, gap i ≤ r := by
    let dom : Finset (Fin r × ℕ) := S.sigma (fun i ↦ Finset.range (gap i)) |>.map
      ⟨fun x ↦ (x.1, x.2), fun x y h ↦ by
        cases x; cases y
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl⟩
    let φ : Fin r × ℕ → Fin r := fun p ↦ ⟨(p.1.val + p.2) % r, Nat.mod_lt _ (by omega)⟩
    have hinj : Set.InjOn φ ↑dom := by
      intro p₁ h₁ p₂ h₂ hEq
      rcases p₁ with ⟨i₁, t₁⟩
      rcases p₂ with ⟨i₂, t₂⟩
      simp only [dom, Finset.mem_coe, Finset.mem_map, Finset.mem_sigma, Finset.mem_range,
        Sigma.exists] at h₁ h₂
      obtain ⟨j₁, s₁, ⟨hj₁, hs₁⟩, hpair₁⟩ := h₁
      obtain ⟨j₂, s₂, ⟨hj₂, hs₂⟩, hpair₂⟩ := h₂
      have heq₁ : j₁ = i₁ ∧ s₁ = t₁ := Prod.mk.inj hpair₁
      have heq₂ : j₂ = i₂ ∧ s₂ = t₂ := Prod.mk.inj hpair₂
      rcases heq₁ with ⟨rfl, rfl⟩
      rcases heq₂ with ⟨rfl, rfl⟩
      have hval : (j₁.val + s₁) % r = (j₂.val + s₂) % r := congrArg Fin.val hEq
      have hlt₁ : s₁ < r := lt_trans hs₁ (hgap_lt j₁ hj₁)
      have hlt₂ : s₂ < r := lt_trans hs₂ (hgap_lt j₂ hj₂)
      by_cases hij : j₁ = j₂
      · subst hij
        exact Prod.ext rfl ((add_mod_eq_iff hlt₁ hlt₂).mp hval)
      · exfalso
        rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
        · have hmod : (j₂.val + (s₂ - s₁)) % r = j₁.val := by
            have h1 : (j₁.val + s₁) % r = ((j₂.val + (s₂ - s₁)) % r + s₁) % r := by
              rw [Nat.mod_add_mod, show j₂.val + (s₂ - s₁) + s₁ = j₂.val + s₂ by omega]
              exact hval
            exact ((add_mod_left_eq_iff j₁.isLt (Nat.mod_lt _ (by omega))).mp h1).symm
          have hle := hgap_min j₂ hj₂ (s₂ - s₁) (by omega) (by omega)
            (by convert hj₁ using 1; exact Fin.ext hmod)
          omega
        · exact hij (Fin.ext ((add_mod_left_eq_iff j₁.isLt j₂.isLt).mp hval))
        · have hmod : (j₁.val + (s₁ - s₂)) % r = j₂.val := by
            have h1 : (j₂.val + s₂) % r = ((j₁.val + (s₁ - s₂)) % r + s₂) % r := by
              rw [Nat.mod_add_mod, show j₁.val + (s₁ - s₂) + s₂ = j₁.val + s₁ by omega]
              exact hval.symm
            exact ((add_mod_left_eq_iff j₂.isLt (Nat.mod_lt _ (by omega))).mp h1).symm
          have hle := hgap_min j₁ hj₁ (s₁ - s₂) (by omega) (by omega)
            (by convert hj₂ using 1; exact Fin.ext hmod)
          omega
    have hdom_card : dom.card = ∑ i ∈ S, gap i := by
      simp [dom, Finset.card_sigma]
    calc ∑ i ∈ S, gap i = dom.card := hdom_card.symm
      _ = (dom.image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
      _ = r := Fintype.card_fin r
  -- Exit lemma: any nonempty proper subset `X ⊂ S` has an element `x ∈ X` with `next x ∉ X`.
  have hexit : ∀ X : Finset (Fin r), X ⊆ S → X.Nonempty → (S \ X).Nonempty →
      ∃ x ∈ X, next x ∉ X := by
    intro X hXS hXne hSXne
    let pairs := X ×ˢ (S \ X)
    have hpne : pairs.Nonempty := hXne.product hSXne
    let dist : Fin r × Fin r → ℕ := fun p ↦ (p.2.val + r - p.1.val) % r
    obtain ⟨⟨x₀, y₀⟩, hxy₀, hmin⟩ := pairs.exists_min_image dist hpne
    have hx₀ : x₀ ∈ X := (Finset.mem_product.mp hxy₀).1
    have hy₀S : y₀ ∈ S := (Finset.mem_sdiff.mp (Finset.mem_product.mp hxy₀).2).1
    have hy₀X : y₀ ∉ X := (Finset.mem_sdiff.mp (Finset.mem_product.mp hxy₀).2).2
    have hxy_ne : x₀ ≠ y₀ := fun h ↦ hy₀X (h ▸ hx₀)
    obtain ⟨hd1, hdr, hsum, -⟩ := cycDist_props hxy_ne
    have hgle : gap x₀ ≤ dist (x₀, y₀) :=
      hgap_min x₀ (hXS hx₀) (dist (x₀, y₀)) hd1 hdr (by convert hy₀S using 1; exact Fin.ext hsum)
    refine ⟨x₀, hx₀, fun hnx ↦ ?_⟩
    have hne_eq : gap x₀ ≠ dist (x₀, y₀) := by
      intro heq
      have hny : next x₀ = y₀ := Fin.ext (by dsimp only [next]; rw [heq]; exact hsum)
      exact hy₀X (hny ▸ hnx)
    have hglt : gap x₀ < dist (x₀, y₀) := lt_of_le_of_ne hgle hne_eq
    have hmem' : (next x₀, y₀) ∈ pairs :=
      Finset.mem_product.mpr ⟨hnx, Finset.mem_sdiff.mpr ⟨hy₀S, hy₀X⟩⟩
    have hle' := hmin (next x₀, y₀) hmem'
    have hgp := hgap_pos x₀ (hXS hx₀)
    have hdist_eq : dist (next x₀, y₀) = dist (x₀, y₀) - gap x₀ := by
      have hny_ne : next x₀ ≠ y₀ := fun h ↦ hy₀X (h ▸ hnx)
      obtain ⟨-, hdnlt, hnsum, -⟩ := cycDist_props hny_ne
      have hsum2 : ((next x₀).val + (dist (x₀, y₀) - gap x₀)) % r = y₀.val := by
        dsimp only [next]
        rw [Nat.add_mod ((x₀.val + gap x₀) % r), Nat.mod_mod, ← Nat.add_mod,
          show x₀.val + gap x₀ + (dist (x₀, y₀) - gap x₀) = x₀.val + dist (x₀, y₀) by omega]
        exact hsum
      have hcomb : ((next x₀).val + dist (next x₀, y₀)) % r =
          ((next x₀).val + (dist (x₀, y₀) - gap x₀)) % r := hnsum.trans hsum2.symm
      have hdist_lt : dist (x₀, y₀) - gap x₀ < r := by
        have hlt_r : dist (x₀, y₀) < r := hdr
        omega
      exact (add_mod_eq_iff hdnlt hdist_lt).mp hcomb
    omega
  -- Lower bounds on `gap i` for each of the three types.
  have hgap_d : ∀ i ∈ S, ¬ (i ∈ A ∧ next i ∈ A) → ¬ (i ∈ B ∧ next i ∈ B) → d ≤ gap i := by
    intro i hi hnA hnB
    by_contra hlt
    push Not at hlt
    exact hgap i hi (next i) (hnext_mem i hi) (hnext_ne i hi).symm hnA hnB
      (gap i) (hgap_pos i hi) hlt rfl
  have hgap_AB : ∀ i ∈ AB, d ≤ gap i := by
    intro i hi
    have hiS : i ∈ S := Finset.mem_union_right _ hi
    have hiA : i ∉ A := Finset.disjoint_right.mp hA_AB hi
    have hiB : i ∉ B := Finset.disjoint_right.mp hB_AB hi
    exact hgap_d i hiS (fun h ↦ hiA h.1) (fun h ↦ hiB h.1)
  have hgap_A2 : ∀ i ∈ A, 2 ≤ gap i := by
    intro i hi
    have hiS : i ∈ S := Finset.mem_union_left _ (Finset.mem_union_left _ hi)
    by_cases hna : next i ∈ A
    · have h1 := hgap_pos i hiS
      have hne1 : gap i ≠ 1 := fun h ↦ hA i hi (by convert hna using 1; simp [next, h])
      omega
    · have hiB : i ∉ B := Finset.disjoint_left.mp hAB_disj hi
      have := hgap_d i hiS (fun h ↦ hna h.2) (fun h ↦ hiB h.1)
      omega
  have hgap_B2 : ∀ i ∈ B, 2 ≤ gap i := by
    intro i hi
    have hiS : i ∈ S := Finset.mem_union_left _ (Finset.mem_union_right _ hi)
    by_cases hnb : next i ∈ B
    · have h1 := hgap_pos i hiS
      have hne1 : gap i ≠ 1 := fun h ↦ hB i hi (by convert hnb using 1; simp [next, h])
      omega
    · have hiA : i ∉ A := Finset.disjoint_right.mp hAB_disj hi
      have := hgap_d i hiS (fun h ↦ hiA h.1) (fun h ↦ hnb h.2)
      omega
  -- Split `A` and `B` into exit vertices (`gap ≥ d`) and internal vertices (`gap ≥ 2`).
  let A' := A.filter (fun i ↦ next i ∉ A)
  let B' := B.filter (fun i ↦ next i ∉ B)
  have hsumA : (d - 2) * A'.card + 2 * A.card ≤ ∑ i ∈ A, gap i := by
    have hsplit : ∑ i ∈ A, gap i = (∑ i ∈ A', gap i) + ∑ i ∈ A \ A', gap i := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset
        (Finset.filter_subset _ _)]
    have h1 : A'.card * d ≤ ∑ i ∈ A', gap i := by
      calc A'.card * d = ∑ _i ∈ A', d := by simp
        _ ≤ ∑ i ∈ A', gap i := Finset.sum_le_sum fun i hi ↦ by
            have hiA := (Finset.mem_filter.mp hi).1
            have hna := (Finset.mem_filter.mp hi).2
            exact hgap_d i (Finset.mem_union_left _ (Finset.mem_union_left _ hiA))
              (fun h ↦ hna h.2) (fun h ↦ Finset.disjoint_left.mp hAB_disj hiA h.1)
    have h2 : (A \ A').card * 2 ≤ ∑ i ∈ A \ A', gap i := by
      calc (A \ A').card * 2 = ∑ _i ∈ A \ A', 2 := by simp
        _ ≤ ∑ i ∈ A \ A', gap i := Finset.sum_le_sum fun i hi ↦
            hgap_A2 i (Finset.mem_sdiff.mp hi).1
    have hsub : A'.card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hcard_sdiff : (A \ A').card = A.card - A'.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have hmul : A'.card * d = (d - 2) * A'.card + 2 * A'.card := by
      have : d = (d - 2) + 2 := by omega
      calc A'.card * d = A'.card * ((d - 2) + 2) := by rw [← this]
        _ = (d - 2) * A'.card + 2 * A'.card := by rw [Nat.mul_add, Nat.mul_comm A'.card,
            Nat.mul_comm A'.card]
    omega
  have hsumB : (d - 2) * B'.card + 2 * B.card ≤ ∑ i ∈ B, gap i := by
    have hsplit : ∑ i ∈ B, gap i = (∑ i ∈ B', gap i) + ∑ i ∈ B \ B', gap i := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset
        (Finset.filter_subset _ _)]
    have h1 : B'.card * d ≤ ∑ i ∈ B', gap i := by
      calc B'.card * d = ∑ _i ∈ B', d := by simp
        _ ≤ ∑ i ∈ B', gap i := Finset.sum_le_sum fun i hi ↦ by
            have hiB := (Finset.mem_filter.mp hi).1
            have hnb := (Finset.mem_filter.mp hi).2
            exact hgap_d i (Finset.mem_union_left _ (Finset.mem_union_right _ hiB))
              (fun h ↦ Finset.disjoint_right.mp hAB_disj hiB h.1) (fun h ↦ hnb h.2)
    have h2 : (B \ B').card * 2 ≤ ∑ i ∈ B \ B', gap i := by
      calc (B \ B').card * 2 = ∑ _i ∈ B \ B', 2 := by simp
        _ ≤ ∑ i ∈ B \ B', gap i := Finset.sum_le_sum fun i hi ↦
            hgap_B2 i (Finset.mem_sdiff.mp hi).1
    have hsub : B'.card ≤ B.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hcard_sdiff : (B \ B').card = B.card - B'.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have hmul : B'.card * d = (d - 2) * B'.card + 2 * B'.card := by
      have : d = (d - 2) + 2 := by omega
      calc B'.card * d = B'.card * ((d - 2) + 2) := by rw [← this]
        _ = (d - 2) * B'.card + 2 * B'.card := by rw [Nat.mul_add, Nat.mul_comm B'.card,
            Nat.mul_comm B'.card]
    omega
  have hsumAB : (d - 3) * AB.card + 3 * AB.card ≤ ∑ i ∈ AB, gap i := by
    have h1 : AB.card * d ≤ ∑ i ∈ AB, gap i := by
      calc AB.card * d = ∑ _i ∈ AB, d := by simp
        _ ≤ ∑ i ∈ AB, gap i := Finset.sum_le_sum hgap_AB
    have hmul : AB.card * d = (d - 3) * AB.card + 3 * AB.card := by
      have : d = (d - 3) + 3 := by omega
      calc AB.card * d = AB.card * ((d - 3) + 3) := by rw [← this]
        _ = (d - 3) * AB.card + 3 * AB.card := by rw [Nat.mul_add, Nat.mul_comm AB.card,
            Nat.mul_comm AB.card]
    omega
  have hsum_decomp : ∑ i ∈ S, gap i =
      (∑ i ∈ A, gap i) + (∑ i ∈ B, gap i) + ∑ i ∈ AB, gap i := by
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hA_AB, hB_AB⟩),
      Finset.sum_union hAB_disj]
  -- At least two types are nonempty, supplying at least `2 * (d - 3)` in excess.
  have hexcess : 2 * (d - 3) ≤ (d - 2) * A'.card + (d - 2) * B'.card + (d - 3) * AB.card := by
    rcases hnonempty with ⟨hAn, hBn⟩ | ⟨hAn, hABn⟩ | ⟨hBn, hABn⟩
    · have hA'_pos : 1 ≤ A'.card := by
        obtain ⟨b, hb⟩ := hBn
        have hSAn : (S \ A).Nonempty :=
          ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hb),
            Finset.disjoint_right.mp hAB_disj hb⟩⟩
        obtain ⟨a, ha, hna⟩ := hexit A (Finset.subset_union_left.trans Finset.subset_union_left)
          hAn hSAn
        exact Finset.one_le_card.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hna⟩⟩
      have hB'_pos : 1 ≤ B'.card := by
        obtain ⟨a, ha⟩ := hAn
        have hSBn : (S \ B).Nonempty :=
          ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ ha),
            Finset.disjoint_left.mp hAB_disj ha⟩⟩
        obtain ⟨b, hb, hnb⟩ := hexit B (Finset.subset_union_right.trans Finset.subset_union_left)
          hBn hSBn
        exact Finset.one_le_card.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hnb⟩⟩
      have h1 : d - 2 ≤ (d - 2) * A'.card := Nat.le_mul_of_pos_right _ (by omega)
      have h2 : d - 2 ≤ (d - 2) * B'.card := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · have hA'_pos : 1 ≤ A'.card := by
        obtain ⟨x, hx⟩ := hABn
        have hSAn : (S \ A).Nonempty :=
          ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hx,
            Finset.disjoint_right.mp hA_AB hx⟩⟩
        obtain ⟨a, ha, hna⟩ := hexit A (Finset.subset_union_left.trans Finset.subset_union_left)
          hAn hSAn
        exact Finset.one_le_card.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hna⟩⟩
      have hAB_pos : 1 ≤ AB.card := hABn.card_pos
      have h1 : d - 2 ≤ (d - 2) * A'.card := Nat.le_mul_of_pos_right _ (by omega)
      have h2 : d - 3 ≤ (d - 3) * AB.card := Nat.le_mul_of_pos_right _ (by omega)
      omega
    · have hB'_pos : 1 ≤ B'.card := by
        obtain ⟨x, hx⟩ := hABn
        have hSBn : (S \ B).Nonempty :=
          ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hx,
            Finset.disjoint_right.mp hB_AB hx⟩⟩
        obtain ⟨b, hb, hnb⟩ := hexit B (Finset.subset_union_right.trans Finset.subset_union_left)
          hBn hSBn
        exact Finset.one_le_card.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hnb⟩⟩
      have hAB_pos : 1 ≤ AB.card := hABn.card_pos
      have h1 : d - 2 ≤ (d - 2) * B'.card := Nat.le_mul_of_pos_right _ (by omega)
      have h2 : d - 3 ≤ (d - 3) * AB.card := Nat.le_mul_of_pos_right _ (by omega)
      omega
  omega

/-- If `P, Q ⊆ Fin η` satisfy that `P` contains no two consecutive indices and no element of `Q`
sits at index `i + 1` or `i + 2` for any `i ∈ P`, then `Q.card + 2 * P.card ≤ η + 2`. -/
theorem path_two_step_mark_bound {η : ℕ} (P Q : Finset (Fin η))
    (hP : ∀ i : ℕ, (hi : i + 1 < η) → ⟨i, by omega⟩ ∈ P → ⟨i + 1, hi⟩ ∉ P)
    (hPQ : ∀ i ∈ P, ∀ j ∈ Q, j.val ≠ i.val + 1 ∧ j.val ≠ i.val + 2) :
    Q.card + 2 * P.card ≤ η + 2 := by
  classical
  let φ₀ : Fin η → Fin (η + 2) := fun x ↦ ⟨x.val, by omega⟩
  let φ₁ : Fin η → Fin (η + 2) := fun x ↦ ⟨x.val + 1, by omega⟩
  let φ₂ : Fin η → Fin (η + 2) := fun x ↦ ⟨x.val + 2, by omega⟩
  have hφ₀ : Function.Injective φ₀ := fun x y h ↦ Fin.ext (by simpa [φ₀] using congrArg Fin.val h)
  have hφ₁ : Function.Injective φ₁ := fun x y h ↦ Fin.ext (by
    have := congrArg Fin.val h; simp only [φ₁] at this; omega)
  have hφ₂ : Function.Injective φ₂ := fun x y h ↦ Fin.ext (by
    have := congrArg Fin.val h; simp only [φ₂] at this; omega)
  have h01 : Disjoint (Q.image φ₀) (P.image φ₁) := by
    rw [Finset.disjoint_left]
    intro z hz₀ hz₁
    rcases Finset.mem_image.mp hz₀ with ⟨j, hj, rfl⟩
    rcases Finset.mem_image.mp hz₁ with ⟨i, hi, hij⟩
    have hval : i.val + 1 = j.val := by simpa [φ₀, φ₁] using congrArg Fin.val hij
    exact (hPQ i hi j hj).1 hval.symm
  have h02 : Disjoint (Q.image φ₀) (P.image φ₂) := by
    rw [Finset.disjoint_left]
    intro z hz₀ hz₂
    rcases Finset.mem_image.mp hz₀ with ⟨j, hj, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨i, hi, hij⟩
    have hval : i.val + 2 = j.val := by simpa [φ₀, φ₂] using congrArg Fin.val hij
    exact (hPQ i hi j hj).2 hval.symm
  have h12 : Disjoint (P.image φ₁) (P.image φ₂) := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases Finset.mem_image.mp hz₁ with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨i₂, hi₂, hij⟩
    have hval : i₂.val + 2 = i₁.val + 1 := by simpa [φ₁, φ₂] using congrArg Fin.val hij
    have hi₂_succ : i₂.val + 1 < η := by omega
    have hi_eq : (⟨i₂.val + 1, hi₂_succ⟩ : Fin η) = i₁ := by
      apply Fin.ext
      change i₂.val + 1 = i₁.val
      omega
    exact hP i₂.val hi₂_succ hi₂ (hi_eq ▸ hi₁)
  have hcard : (Q.image φ₀ ∪ P.image φ₁ ∪ P.image φ₂).card = Q.card + 2 * P.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩),
      Finset.card_union_of_disjoint h01,
      Finset.card_image_of_injective _ hφ₀,
      Finset.card_image_of_injective _ hφ₁,
      Finset.card_image_of_injective _ hφ₂]
    omega
  calc Q.card + 2 * P.card
      = (Q.image φ₀ ∪ P.image φ₁ ∪ P.image φ₂).card := hcard.symm
    _ ≤ (Finset.univ : Finset (Fin (η + 2))).card := Finset.card_le_univ _
    _ = η + 2 := Fintype.card_fin (η + 2)

/-! ### Section 3: Useful `Fin`-path/cycle surgery helpers -/

/-- Inserting an outside vertex `w` between consecutive vertices `f i` and `f (i + 1)` of an
injective path `f : Fin k → V` (`k ≥ 2`) produces a path of length `k` with the same endpoints
whose support is `{w} ∪ Set.range f`. -/
theorem fin_path_insert {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (f : Fin k → V) (hf : Function.Injective f)
    (hadj : ∀ j : ℕ, (hj : j + 1 < k) → G.Adj (f ⟨j, by omega⟩) (f ⟨j + 1, hj⟩))
    {w : V} (hw : w ∉ Set.range f)
    {i : ℕ} (hi : i + 1 < k)
    (h1 : G.Adj (f ⟨i, by omega⟩) w) (h2 : G.Adj w (f ⟨i + 1, hi⟩)) :
    ∃ p : G.Walk (f ⟨0, by omega⟩) (f ⟨k - 1, by omega⟩),
      p.IsPath ∧ p.length = k ∧ ∀ v, v ∈ p.support ↔ v = w ∨ v ∈ Set.range f := by
  let g : Fin (k + 1) → V := fun j ↦
    if hle : j.val ≤ i then f ⟨j.val, by omega⟩
    else if heq : j.val = i + 1 then w
    else f ⟨j.val - 1, by omega⟩
  have hg_inj : Function.Injective g := by
    intro a b hab
    dsimp only [g] at hab
    split_ifs at hab with ha1 ha2 hb1 hb2 hb1' hb2'
    · have hval : a.val = b.val := by simpa using congrArg Fin.val (hf hab)
      exact Fin.ext hval
    · exact absurd ⟨_, hab⟩ hw
    · have hval : a.val = b.val - 1 := by simpa using congrArg Fin.val (hf hab)
      omega
    · exact absurd ⟨_, hab.symm⟩ hw
    · exact Fin.ext (by omega)
    · exact absurd ⟨_, hab.symm⟩ hw
    · have hval : a.val - 1 = b.val := by simpa using congrArg Fin.val (hf hab)
      omega
    · exact absurd ⟨_, hab⟩ hw
    · have hval : a.val - 1 = b.val - 1 := by simpa using congrArg Fin.val (hf hab)
      exact Fin.ext (by omega)
  have hg_adj : ∀ j : ℕ, (hj : j + 1 < k + 1) →
      G.Adj (g ⟨j, by omega⟩) (g ⟨j + 1, hj⟩) := by
    intro j hj
    dsimp only [g]
    by_cases hj1 : j < i
    · rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      exact hadj j (by omega)
    · by_cases hj2 : j = i
      · subst hj2
        rw [dite_eq_left (le_refl _), dite_eq_right (by omega), dite_eq_left rfl]
        exact h1
      · by_cases hj3 : j = i + 1
        · subst hj3
          rw [dite_eq_right (by omega), dite_eq_left rfl, dite_eq_right (by omega),
            dite_eq_right (by omega)]
          simpa using h2
        · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega)]
          simpa [show j + 1 - 1 = j - 1 + 1 by omega] using hadj (j - 1) (by omega)
  have hg0 : g ⟨0, by omega⟩ = f ⟨0, by omega⟩ := by
    simp [g]
  have hgk : g ⟨k + 1 - 1, by omega⟩ = f ⟨k - 1, by omega⟩ := by
    dsimp only [g]
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    congr 1
  obtain ⟨p, hp, hplen, hpsupp⟩ := exists_isPath_of_fin (by omega : 1 ≤ k + 1) g hg_inj hg_adj
  refine ⟨p.copy hg0 hgk, (Walk.isPath_copy _ _ _).mpr hp,
    by rw [Walk.length_copy, hplen]; omega, fun v ↦ ?_⟩
  rw [Walk.support_copy, hpsupp]
  constructor
  · rintro ⟨j, rfl⟩
    dsimp only [g]
    split_ifs
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩
  · rintro (rfl | ⟨m, rfl⟩)
    · refine ⟨⟨i + 1, by omega⟩, ?_⟩
      dsimp only [g]
      rw [dite_eq_right (by omega), dite_eq_left rfl]
    · by_cases hm : m.val ≤ i
      · refine ⟨⟨m.val, by omega⟩, ?_⟩
        simp [g, hm]
      · refine ⟨⟨m.val + 1, by omega⟩, ?_⟩
        dsimp only [g]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        simp

/-- Inserting an outside vertex `w` between cyclically consecutive vertices `f i` and
`f ((i + 1) % r)` of an injective cycle `f : Fin r → V` (`r ≥ 3`) produces a cycle of length
`r + 1` whose support is `{w} ∪ Set.range f`. -/
theorem fin_cycle_insert {V : Type*} {G : SimpleGraph V} {r : ℕ} (hr : 3 ≤ r)
    (f : Fin r → V) (hf : Function.Injective f)
    (hadj : ∀ j : Fin r, G.Adj (f j) (f ⟨(j.val + 1) % r, Nat.mod_lt _ (by omega)⟩))
    {w : V} (hw : w ∉ Set.range f)
    (i : Fin r) (h1 : G.Adj (f i) w)
    (h2 : G.Adj w (f ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) :
    ∃ (u : V) (c : G.Walk u u),
      c.IsCycle ∧ c.length = r + 1 ∧ ∀ v, v ∈ c.support ↔ v = w ∨ v ∈ Set.range f := by
  let g : Fin (r + 1) → V := fun j ↦
    if hlt : j.val < r then f ⟨(i.val + 1 + j.val) % r, Nat.mod_lt _ (by omega)⟩ else w
  have hg_inj : Function.Injective g := by
    intro a b hab
    dsimp only [g] at hab
    split_ifs at hab with ha hb hb'
    · have hval := congrArg Fin.val (hf hab)
      exact Fin.ext ((add_mod_eq_iff ha hb).mp hval)
    · exact absurd ⟨_, hab⟩ hw
    · exact absurd ⟨_, hab.symm⟩ hw
    · exact Fin.ext (by omega)
  have hg_adj : ∀ j : Fin (r + 1),
      G.Adj (g j) (g ⟨(j.val + 1) % (r + 1), Nat.mod_lt _ (by omega)⟩) := by
    intro j
    by_cases hj1 : j.val + 1 < r
    · have hmod : (j.val + 1) % (r + 1) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hgj : g j = f ⟨(i.val + 1 + j.val) % r, Nat.mod_lt _ (by omega)⟩ := by
        dsimp only [g]; rw [dite_eq_left (by omega)]
      have hgj1 : g ⟨(j.val + 1) % (r + 1), Nat.mod_lt _ (by omega)⟩ =
          f ⟨(i.val + 1 + (j.val + 1)) % r, Nat.mod_lt _ (by omega)⟩ := by
        dsimp only [g]
        rw [dite_eq_left (by omega)]
        congr 1
        exact Fin.ext (by simp [hmod])
      rw [hgj, hgj1]
      have hstep := hadj ⟨(i.val + 1 + j.val) % r, Nat.mod_lt _ (by omega)⟩
      have hidx : ((i.val + 1 + j.val) % r + 1) % r = (i.val + 1 + (j.val + 1)) % r := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      simpa [hidx] using hstep
    · by_cases hj2 : j.val + 1 = r
      · have hmod : (j.val + 1) % (r + 1) = r := by
          rw [hj2, Nat.mod_eq_of_lt (by omega)]
        have hgj : g j = f i := by
          dsimp only [g]
          rw [dite_eq_left (by omega)]
          congr 1
          refine Fin.ext ?_
          change (i.val + 1 + j.val) % r = i.val
          rw [show i.val + 1 + j.val = i.val + r by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt i.isLt]
        have hgj1 : g ⟨(j.val + 1) % (r + 1), Nat.mod_lt _ (by omega)⟩ = w := by
          dsimp only [g]
          rw [dite_eq_right (by omega)]
        rw [hgj, hgj1]
        exact h1
      · have hjr : j.val = r := by omega
        have hmod : (j.val + 1) % (r + 1) = 0 := by rw [hjr, Nat.mod_self]
        have hgj : g j = w := by
          dsimp only [g]; rw [dite_eq_right (by omega)]
        have hgj1 : g ⟨(j.val + 1) % (r + 1), Nat.mod_lt _ (by omega)⟩ =
            f ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩ := by
          dsimp only [g]
          rw [dite_eq_left (by omega)]
          congr 1
          exact Fin.ext (by simp [hmod])
        rw [hgj, hgj1]
        exact h2
  obtain ⟨u, c, hc, hclen, hcsupp⟩ := exists_isCycle_of_fin (by omega : 3 ≤ r + 1) g hg_inj hg_adj
  refine ⟨u, c, hc, hclen, fun v ↦ ?_⟩
  rw [hcsupp]
  constructor
  · rintro ⟨j, rfl⟩
    dsimp only [g]
    split_ifs
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨m, rfl⟩)
    · refine ⟨⟨r, by omega⟩, ?_⟩
      simp [g]
    · let i1 : Fin r := ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩
      by_cases hm : i1 = m
      · subst hm
        refine ⟨⟨0, by omega⟩, ?_⟩
        dsimp only [g]
        rw [dite_eq_left (by omega)]
      · obtain ⟨-, hdr, hsum, -⟩ := cycDist_props hm
        refine ⟨⟨(m.val + r - i1.val) % r, by omega⟩, ?_⟩
        dsimp only [g]
        rw [dite_eq_left hdr]
        congr 1
        refine Fin.ext ?_
        change (i.val + 1 + (m.val + r - i1.val) % r) % r = m.val
        have hidx : (i.val + 1 + (m.val + r - i1.val) % r) % r =
            (i1.val + (m.val + r - i1.val) % r) % r := by
          dsimp only [i1]
          rw [Nat.mod_add_mod]
        rw [hidx, hsum]

/-- The forward arc `f i, f (i + 1), ..., f (i + m)` (`m < r`) along an injective cycle
`f : Fin r → V` (`r ≥ 3`) forms a path of length `m` whose support consists of
`{f ((i + t) % r) | t ≤ m}`. -/
theorem fin_cycle_arc_walk {V : Type*} {G : SimpleGraph V} {r : ℕ} (hr : 3 ≤ r)
    (f : Fin r → V) (hf : Function.Injective f)
    (hadj : ∀ j : Fin r, G.Adj (f j) (f ⟨(j.val + 1) % r, Nat.mod_lt _ (by omega)⟩))
    (i : Fin r) {m : ℕ} (hm : m < r) :
    ∃ p : G.Walk (f i) (f ⟨(i.val + m) % r, Nat.mod_lt _ (by omega)⟩),
      p.IsPath ∧ p.length = m ∧
      ∀ v, v ∈ p.support ↔ ∃ t ≤ m, f ⟨(i.val + t) % r, Nat.mod_lt _ (by omega)⟩ = v := by
  let g : Fin (m + 1) → V := fun t ↦ f ⟨(i.val + t.val) % r, Nat.mod_lt _ (by omega)⟩
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    have hval := congrArg Fin.val (hf hab)
    exact Fin.ext ((add_mod_eq_iff (by omega) (by omega)).mp hval)
  have hg_adj : ∀ t : ℕ, (ht : t + 1 < m + 1) →
      G.Adj (g ⟨t, by omega⟩) (g ⟨t + 1, ht⟩) := by
    intro t ht
    have hstep := hadj ⟨(i.val + t) % r, Nat.mod_lt _ (by omega)⟩
    have hidx : ((i.val + t) % r + 1) % r = (i.val + (t + 1)) % r := by
      rw [Nat.mod_add_mod, Nat.add_assoc]
    simpa [g, hidx] using hstep
  have hg0 : g ⟨0, by omega⟩ = f i := by
    simp [g, Nat.mod_eq_of_lt i.isLt]
  have hgm : g ⟨m + 1 - 1, by omega⟩ = f ⟨(i.val + m) % r, Nat.mod_lt _ (by omega)⟩ := by
    simp [g]
  obtain ⟨p, hp, hplen, hpsupp⟩ := exists_isPath_of_fin (by omega : 1 ≤ m + 1) g hg_inj hg_adj
  refine ⟨p.copy hg0 hgm, (Walk.isPath_copy _ _ _).mpr hp,
    by rw [Walk.length_copy, hplen]; omega, fun v ↦ ?_⟩
  rw [Walk.support_copy, hpsupp]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t.val, Nat.lt_succ_iff.mp t.isLt, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, Nat.lt_succ_of_le ht⟩, rfl⟩

/-- Two distinct indices `i ≠ j` on an injective cycle `f : Fin r → V` (`r ≥ 3`) split `f` into
two internally disjoint arcs `p₁` (length `d = (j + r - i) % r`) from `f i` to `f j` and `p₂`
(length `r - d`) from `f j` to `f i` covering `Set.range f`; moreover, when `2 ≤ d`, the interior
of `p₁` forms a path of length `d - 2` whose support is `Set.range f \ p₂.support`. -/
theorem fin_cycle_two_arcs {V : Type*} {G : SimpleGraph V} {r : ℕ} (hr : 3 ≤ r)
    (f : Fin r → V) (hf : Function.Injective f)
    (hadj : ∀ k : Fin r, G.Adj (f k) (f ⟨(k.val + 1) % r, Nat.mod_lt _ (by omega)⟩))
    {i j : Fin r} (hij : i ≠ j) :
    let d := (j.val + r - i.val) % r
    1 ≤ d ∧ d < r ∧
    ∃ (p₁ : G.Walk (f i) (f j)) (p₂ : G.Walk (f j) (f i)),
      p₁.IsPath ∧ p₁.length = d ∧
      p₂.IsPath ∧ p₂.length = r - d ∧
      (∀ v, v ∈ p₁.support ↔ ∃ t ≤ d, f ⟨(i.val + t) % r, Nat.mod_lt _ (by omega)⟩ = v) ∧
      (∀ v, v ∈ p₂.support ↔ ∃ t ≤ r - d, f ⟨(j.val + t) % r, Nat.mod_lt _ (by omega)⟩ = v) ∧
      (∀ v, v ∈ p₁.support → v ∈ p₂.support → v = f i ∨ v = f j) ∧
      (∀ v, v ∈ Set.range f ↔ v ∈ p₁.support ∨ v ∈ p₂.support) ∧
      (2 ≤ d →
        ∃ q : G.Walk (f ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)
          (f ⟨(i.val + (d - 1)) % r, Nat.mod_lt _ (by omega)⟩),
          q.IsPath ∧ q.length = d - 2 ∧
          ∀ v, v ∈ q.support ↔ v ∈ Set.range f ∧ v ∉ p₂.support) := by
  intro d
  obtain ⟨hd1, hdr, hsum1, hsum2⟩ := cycDist_props hij
  refine ⟨hd1, hdr, ?_⟩
  obtain ⟨p₁', hp₁', hp₁'_len, hp₁'_supp⟩ := fin_cycle_arc_walk hr f hf hadj i hdr
  obtain ⟨p₂', hp₂', hp₂'_len, hp₂'_supp⟩ :=
    fin_cycle_arc_walk hr f hf hadj j (by omega : r - d < r)
  have hend₁ : f ⟨(i.val + d) % r, Nat.mod_lt _ (by omega)⟩ = f j := congrArg f (Fin.ext hsum1)
  have hend₂ : f ⟨(j.val + (r - d)) % r, Nat.mod_lt _ (by omega)⟩ = f i :=
    congrArg f (Fin.ext hsum2)
  let p₁ : G.Walk (f i) (f j) := p₁'.copy rfl hend₁
  let p₂ : G.Walk (f j) (f i) := p₂'.copy rfl hend₂
  have hp₁_supp : ∀ v, v ∈ p₁.support ↔
      ∃ t ≤ d, f ⟨(i.val + t) % r, Nat.mod_lt _ (by omega)⟩ = v := fun v ↦ by
    rw [Walk.support_copy, hp₁'_supp]
  have hp₂_supp : ∀ v, v ∈ p₂.support ↔
      ∃ t ≤ r - d, f ⟨(j.val + t) % r, Nat.mod_lt _ (by omega)⟩ = v := fun v ↦ by
    rw [Walk.support_copy, hp₂'_supp]
  have hp₂_from_i : ∀ v, v ∈ p₂.support ↔
      v = f i ∨ ∃ s, d ≤ s ∧ s < r ∧ f ⟨(i.val + s) % r, Nat.mod_lt _ (by omega)⟩ = v := by
    intro v
    rw [hp₂_supp]
    constructor
    · rintro ⟨t, ht, rfl⟩
      by_cases hteq : t = r - d
      · subst hteq
        exact Or.inl hend₂
      · refine Or.inr ⟨d + t, by omega, by omega, ?_⟩
        congr 1
        refine Fin.ext ?_
        change (i.val + (d + t)) % r = (j.val + t) % r
        rw [← hsum1, Nat.mod_add_mod, Nat.add_assoc]
    · rintro (rfl | ⟨s, hds, hsr, rfl⟩)
      · exact ⟨r - d, le_refl _, hend₂⟩
      · refine ⟨s - d, by omega, ?_⟩
        congr 1
        refine Fin.ext ?_
        change (j.val + (s - d)) % r = (i.val + s) % r
        rw [← hsum1, Nat.mod_add_mod, show i.val + d + (s - d) = i.val + s by omega]
  refine ⟨p₁, p₂, by simpa [p₁] using hp₁', by simpa [p₁] using hp₁'_len,
    by simpa [p₂] using hp₂', by simpa [p₂] using hp₂'_len, hp₁_supp, hp₂_supp, ?_, ?_, ?_⟩
  · intro v hv₁ hv₂
    obtain ⟨t₁, ht₁, rfl⟩ := (hp₁_supp v).mp hv₁
    rcases (hp₂_from_i _).mp hv₂ with hfi | ⟨s, hds, hsr, hsEq⟩
    · exact Or.inl hfi
    · have hval := congrArg Fin.val (hf hsEq)
      have hts : s = t₁ := (add_mod_eq_iff hsr (by omega)).mp hval
      have ht1d : t₁ = d := by omega
      subst ht1d
      exact Or.inr hend₁
  · intro v
    constructor
    · rintro ⟨k, rfl⟩
      by_cases hki : i = k
      · subst hki
        exact Or.inl ((hp₁_supp _).mpr ⟨0, by omega, by simp [Nat.mod_eq_of_lt i.isLt]⟩)
      · obtain ⟨-, hdkr, hksum, -⟩ := cycDist_props hki
        set t := (k.val + r - i.val) % r
        by_cases htd : t ≤ d
        · exact Or.inl ((hp₁_supp _).mpr ⟨t, htd, congrArg f (Fin.ext hksum)⟩)
        · exact Or.inr ((hp₂_from_i _).mpr (Or.inr ⟨t, by omega, hdkr, congrArg f (Fin.ext hksum)⟩))
    · rintro (hv | hv)
      · obtain ⟨t, -, rfl⟩ := (hp₁_supp v).mp hv
        exact ⟨_, rfl⟩
      · obtain ⟨t, -, rfl⟩ := (hp₂_supp v).mp hv
        exact ⟨_, rfl⟩
  · intro hd2
    let i1 : Fin r := ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩
    obtain ⟨q', hq', hq'_len, hq'_supp⟩ :=
      fin_cycle_arc_walk hr f hf hadj i1 (by omega : d - 2 < r)
    have hqend : f ⟨(i1.val + (d - 2)) % r, Nat.mod_lt _ (by omega)⟩ =
        f ⟨(i.val + (d - 1)) % r, Nat.mod_lt _ (by omega)⟩ := by
      congr 1
      apply Fin.ext
      dsimp only [i1]
      rw [Nat.add_mod ((i.val + 1) % r), Nat.mod_mod, ← Nat.add_mod,
        show i.val + 1 + (d - 2) = i.val + (d - 1) by omega]
    let q : G.Walk (f i1) (f ⟨(i.val + (d - 1)) % r, Nat.mod_lt _ (by omega)⟩) :=
      q'.copy rfl hqend
    refine ⟨q, by simpa [q] using hq', by simpa [q] using hq'_len, fun v ↦ ?_⟩
    rw [Walk.support_copy, hq'_supp]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hidx : (i1.val + t) % r = (i.val + (t + 1)) % r := by
        dsimp only [i1]
        rw [Nat.add_mod ((i.val + 1) % r), Nat.mod_mod, ← Nat.add_mod,
          show i.val + 1 + t = i.val + (t + 1) by omega]
      refine ⟨⟨_, rfl⟩, fun hv₂ ↦ ?_⟩
      rcases (hp₂_from_i _).mp hv₂ with hfi | ⟨s, hds, hsr, hsEq⟩
      · have hval : (i.val + (t + 1)) % r = (i.val + 0) % r := by
          rw [← hidx, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
          exact congrArg Fin.val (hf hfi)
        have := (add_mod_eq_iff (by omega) (by omega)).mp hval
        omega
      · have hval : (i.val + s) % r = (i.val + (t + 1)) % r := by
          rw [← hidx]
          exact congrArg Fin.val (hf hsEq)
        have := (add_mod_eq_iff hsr (by omega)).mp hval
        omega
    · rintro ⟨⟨k, rfl⟩, hk₂⟩
      have hki : i ≠ k := fun h ↦ hk₂ (h ▸ (hp₂_from_i _).mpr (Or.inl rfl))
      obtain ⟨hdk1, hdkr, hksum, -⟩ := cycDist_props hki
      set s := (k.val + r - i.val) % r
      have hsd : s < d := by
        by_contra hge
        push Not at hge
        exact hk₂ ((hp₂_from_i _).mpr (Or.inr ⟨s, hge, hdkr, congrArg f (Fin.ext hksum)⟩))
      refine ⟨s - 1, by omega, ?_⟩
      congr 1
      apply Fin.ext
      dsimp only [i1]
      rw [Nat.add_mod ((i.val + 1) % r), Nat.mod_mod, ← Nat.add_mod,
        show i.val + 1 + (s - 1) = i.val + s by omega, hksum]

end Papers.arxiv_2203_13549
