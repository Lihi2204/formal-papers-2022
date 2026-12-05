module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dave Witte Morris,
   "Hamiltonicity after reversing the directed edges at a vertex of a Cartesian product",
   arXiv:2204.02391 (v1), https://arxiv.org/abs/2204.02391v1.
   Original paper copyright (c) 2022 Dave Witte Morris, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2204_02391.TorusDefs

/-!
# Vertex-Push Surgery and Hamilton-Cycle Bijection (`arXiv:2204.02391v1`)

Formalizes Morris's vertex-push surgery on directed tori (`3 ≤ m, n`): swap-translate symmetry
(`torusSwapTranslateIso`, `pushedTorusSwapIso`), Lemma 2.2 (`pushedIffDeleted`,
`HCPushedVertex.tex`, lines 236–384), and the 1-factor splicing bijection (`Remark 2.4(1)`,
lines 404–406, `exists_unique_pair_hamiltonCycleCovers_pushedVertex`). All declarations live in
`namespace Papers.arxiv_2204_02391`.

## Formalization Notes
None.
-/

public section

open Finset Function Digraph

namespace Papers.arxiv_2204_02391

/-! ### Local modular `Fin` distinctness, `R_{2,2}` membership, and pushed-torus neighborhoods -/

section LocalNeighborhood

private lemma fin_neg_one_ne_zero {k : ℕ} [NeZero k] (hk : 3 ≤ k) : (-1 : Fin k) ≠ 0 :=
  fun h ↦ by have hv := congrArg Fin.val h; rw [fin_val_neg_one, Fin.val_zero] at hv; omega
private lemma fin_zero_ne_one {k : ℕ} [NeZero k] (hk : 2 ≤ k) : (0 : Fin k) ≠ 1 :=
  fun h ↦ by have hv := congrArg Fin.val h; simp [Nat.mod_eq_of_lt hk] at hv
private lemma fin_zero_ne_two {k : ℕ} [NeZero k] (hk : 3 ≤ k) : (0 : Fin k) ≠ 2 :=
  fun h ↦ by have hv := congrArg Fin.val h; simp [Nat.mod_eq_of_lt hk] at hv
private lemma fin_one_add_one {k : ℕ} [NeZero k] : (1 : Fin k) + 1 = 2 :=
  Fin.ext (by change (1 % k + 1 % k) % k = 2 % k; rw [← Nat.add_mod])
private lemma fin_neg_one_ne_one {k : ℕ} [NeZero k] (hk : 3 ≤ k) : (-1 : Fin k) ≠ 1 :=
  fun h ↦ fin_zero_ne_two hk (by simpa [fin_one_add_one] using congrArg (· + (1 : Fin k)) h)
private lemma fin_val_lt_two_iff {k : ℕ} [NeZero k] (hk : 2 ≤ k) (x : Fin k) :
    x.val < 2 ↔ x = 0 ∨ x = 1 :=
  ⟨fun hx ↦ (by omega : x.val = 0 ∨ x.val = 1).elim (fun h ↦ .inl (Fin.ext (by simp [h])))
    (fun h ↦ .inr (Fin.ext (by simp [h, Nat.mod_eq_of_lt hk]))),
   by rintro (rfl | rfl) <;> simp [Nat.mod_eq_of_lt hk]⟩
private lemma mem_rectSet_two_two_iff {m n : ℕ} [NeZero m] [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    (p : Fin m × Fin n) :
    p ∈ rectSet m n 2 2 ↔ p = (0, 0) ∨ p = (1, 0) ∨ p = (0, 1) ∨ p = (1, 1) := by
  rcases p with ⟨x, y⟩; rw [mem_rectSet_iff, fin_val_lt_two_iff hm, fin_val_lt_two_iff hn]
  exact ⟨by rintro ⟨rfl | rfl, rfl | rfl⟩ <;> simp,
    by rintro (h | h | h | h) <;> rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩ <;> simp⟩
private lemma neg_one_notMem_rectSet {m n : ℕ} [NeZero m] (hm : 3 ≤ m) (y : Fin n) :
    ((-1 : Fin m), y) ∉ rectSet m n 2 2 := by rw [mem_rectSet_iff, fin_val_neg_one]; omega
private lemma rectSet_points_mem {m n : ℕ} [NeZero m] [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ((0 : Fin m), (0 : Fin n)) ∈ rectSet m n 2 2 ∧ ((1 : Fin m), (0 : Fin n)) ∈ rectSet m n 2 2 ∧
    ((0 : Fin m), (1 : Fin n)) ∈ rectSet m n 2 2 ∧
    ((1 : Fin m), (1 : Fin n)) ∈ rectSet m n 2 2 := by simp [mem_rectSet_two_two_iff hm hn]
private lemma nine_le_card_torus {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    9 ≤ Fintype.card (Fin m × Fin n) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact Nat.mul_le_mul hm hn
private lemma torus_adj_iff_sub {m n : ℕ} [NeZero m] [NeZero n] (u v : Fin m × Fin n) :
    (torus m n).Adj u v ↔ u = v - (1, 0) ∨ u = v - (0, 1) := by
  rw [torus_adj_iff_add]; simp only [eq_comm (a := v), ← eq_sub_iff_add_eq]
private lemma pv_adj_01_l {m n : ℕ} [NeZero m] [NeZero n] (w : Fin m × Fin n) :
    ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).Adj (0, 1) w ↔
      w = (-1, 1) ∨ w = (0, 0) := by
  rw [pushVertex_adj, torus_adj_iff_sub]; simp [Prod.mk_sub_mk, Prod.zero_eq_mk]
private lemma pv_adj_01_r {m n : ℕ} [NeZero m] [NeZero n] (u : Fin m × Fin n) :
    ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).Adj u (0, 1) ↔
      u = (1, 1) ∨ u = (0, 2) := by
  rw [pushVertex_adj, torus_adj_iff_add]; simp [Prod.ext_iff, fin_one_add_one]
private lemma pv_adj_00_l {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (w : Fin m × Fin n) :
    ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).Adj (0, 0) w ↔ w = (1, 0) := by
  rcases eq_or_ne w (0, 1) with rfl | hw
  · rw [pushVertex_adj_right (by simp [show n ≠ 1 by omega]), torus_adj_iff_add]
    simp [Prod.ext_iff, fin_one_add_one, show m ≠ 1 by omega, fin_zero_ne_two hn]
  · rw [pushVertex_adj_of_ne (by simp [show n ≠ 1 by omega]) hw, torus_adj_iff_add]
    simp [Prod.mk_add_mk, or_iff_left hw]
private lemma pv_adj_11_r {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (u : Fin m × Fin n) :
    ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).Adj u (1, 1) ↔ u = (1, 0) := by
  have hm1 : m ≠ 1 := by omega
  rcases eq_or_ne u (0, 1) with rfl | hu
  · rw [pushVertex_adj_left (by simp [hm1]), torus_adj_iff_add]
    simp [Prod.ext_iff, fin_one_add_one, hm1, fin_zero_ne_two hm]
  · rw [pushVertex_adj_of_ne hu (by simp [hm1]), torus_adj_iff_sub]
    simp [Prod.mk_sub_mk, or_iff_right hu]
private lemma pv_adj_m11_l {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (w : Fin m × Fin n) :
    ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).Adj (-1, 1) w ↔ w = (-1, 2) := by
  have hm1 : m ≠ 1 := by omega
  rcases eq_or_ne w (0, 1) with rfl | hw
  · rw [pushVertex_adj_right (by simp [hm1]), torus_adj_iff_add]
    simp [Prod.ext_iff, hm1, fin_neg_one_ne_one hm]
  · rw [pushVertex_adj_of_ne (by simp [hm1]) hw, torus_adj_iff_add]
    simp [Prod.mk_add_mk, fin_one_add_one, or_iff_right hw]
private lemma pv_adj_02_r {m n : ℕ} [NeZero m] [NeZero n] (hn : 3 ≤ n) (u : Fin m × Fin n) :
    ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).Adj u (0, 2) ↔ u = (-1, 2) := by
  have h12 : (1 : Fin n) ≠ 2 := fun h ↦ by
    have hv := congrArg (· - (1 : Fin n)) h; simp [← fin_one_add_one] at hv; omega
  rcases eq_or_ne u (0, 1) with rfl | hu
  · rw [pushVertex_adj_left (by simp [h12.symm]), torus_adj_iff_add]
    simp [Prod.ext_iff, h12, (fin_zero_ne_two hn).symm]
  · rw [pushVertex_adj_of_ne hu (by simp [h12.symm]), torus_adj_iff_sub]
    simp [Prod.mk_sub_mk, ← fin_one_add_one, or_iff_left hu]
private lemma pv_adj_m10_l {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (w : Fin m × Fin n) :
    ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).Adj (-1, 0) w ↔
      w = (0, 0) ∨ w = (-1, 1) := by
  have hu : ((-1 : Fin m), (0 : Fin n)) ≠ (0, 1) := by simp [show m ≠ 1 by omega]
  rcases eq_or_ne w (0, 1) with rfl | hw
  · rw [pushVertex_adj_right hu, torus_adj_iff_add, Prod.ext_iff]
    constructor <;> simp [show m ≠ 1 by omega, show n ≠ 1 by omega]
  · rw [pushVertex_adj_of_ne hu hw, torus_adj_iff_add]; simp [Prod.mk_add_mk]
private lemma puncturedTorus_adj_m10_l {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (u₀ : ↥((rectSet m n 2 2)ᶜ)) (hu₀ : u₀.1 = (-1, 0)) (w : ↥((rectSet m n 2 2)ᶜ)) :
    (puncturedTorus m n 2 2).Adj u₀ w ↔ w.1 = (-1, 1) := by
  rw [puncturedTorus_adj, hu₀, torus_adj_iff_add]
  refine ⟨fun h ↦ h.elim (fun h0 ↦ absurd ((show w.1 = (0, 0) by rw [h0]; ext <;> simp) ▸
    (rectSet_points_mem (by omega) (by omega)).1) w.2) (fun h1 ↦ by rw [h1]; ext <;> simp),
    fun hw ↦ .inr (by rw [hw]; ext <;> simp)⟩

end LocalNeighborhood

/-! ### Swap-translate symmetry isomorphism -/

section SwapTranslate

/-- Composing coordinate swap with translation by `(-1, 1)` gives `(torus m n).Iso (torus n m)`
fixing `(0, 1)` and mapping `(0, 0) ↦ (-1, 1)`. -/
def torusSwapTranslateIso (m n : ℕ) [NeZero m] [NeZero n] : (torus m n).Iso (torus n m) :=
  (torusSwapIso m n).trans (torusTranslateIso ((-1 : Fin n), (1 : Fin m)))
/-- Definitional unfolding of `torusSwapTranslateIso`. -/
lemma torusSwapTranslateIso_def (m n : ℕ) [NeZero m] [NeZero n] :
    torusSwapTranslateIso m n =
      (torusSwapIso m n).trans (torusTranslateIso ((-1 : Fin n), (1 : Fin m))) := (rfl)
/-- Forward evaluation of `torusSwapTranslateIso`. -/
@[simp] theorem torusSwapTranslateIso_apply (m n : ℕ) [NeZero m] [NeZero n] (p : Fin m × Fin n) :
    torusSwapTranslateIso m n p = (p.2 - 1, p.1 + 1) := by
  ext <;> simp [torusSwapTranslateIso, sub_eq_add_neg]
/-- Inverse evaluation of `torusSwapTranslateIso`. -/
@[simp] theorem torusSwapTranslateIso_symm_apply (m n : ℕ) [NeZero m] [NeZero n]
    (q : Fin n × Fin m) : (torusSwapTranslateIso m n).symm q = (q.2 - 1, q.1 + 1) := by
  ext <;> simp [torusSwapTranslateIso]
/-- `torusSwapTranslateIso` fixes `(0, 1)`. -/
theorem torusSwapTranslateIso_zero_one (m n : ℕ) [NeZero m] [NeZero n] :
    torusSwapTranslateIso m n ((0 : Fin m), (1 : Fin n)) = ((0 : Fin n), (1 : Fin m)) := by simp
/-- `torusSwapTranslateIso` maps `(0, 0)` to `(-1, 1)`. -/
theorem torusSwapTranslateIso_zero_zero (m n : ℕ) [NeZero m] [NeZero n] :
    torusSwapTranslateIso m n ((0 : Fin m), (0 : Fin n)) = ((-1 : Fin n), (1 : Fin m)) := by simp
/-- `torusSwapTranslateIso` maps `(-1, 1)` to `(0, 0)`. -/
theorem torusSwapTranslateIso_neg_one_one (m n : ℕ) [NeZero m] [NeZero n] :
    torusSwapTranslateIso m n ((-1 : Fin m), (1 : Fin n)) = ((0 : Fin n), (0 : Fin m)) := by simp
/-- Induced isomorphism between `(torus m n).pushVertex (0, 1)` and `(torus n m).pushVertex (0, 1)`.
-/
def pushedTorusSwapIso (m n : ℕ) [NeZero m] [NeZero n] :
    ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).Iso
      ((torus n m).pushVertex ((0 : Fin n), (1 : Fin m))) where
  toEquiv := (torusSwapTranslateIso m n).toEquiv
  map_rel_iff' {x y} := by
    simpa [torusSwapTranslateIso_zero_one] using ((torusSwapTranslateIso m n).pushVertex
      ((0 : Fin m), (1 : Fin n))).map_rel_iff (a := x) (b := y)
/-- Definitional unfolding of `pushedTorusSwapIso`. -/
lemma pushedTorusSwapIso_def (m n : ℕ) [NeZero m] [NeZero n] :
    (pushedTorusSwapIso m n).toEquiv = (torusSwapTranslateIso m n).toEquiv := (rfl)
/-- Forward evaluation of `pushedTorusSwapIso`. -/
@[simp] theorem pushedTorusSwapIso_apply (m n : ℕ) [NeZero m] [NeZero n] (p : Fin m × Fin n) :
    pushedTorusSwapIso m n p = (p.2 - 1, p.1 + 1) := torusSwapTranslateIso_apply m n p
/-- Inverse evaluation of `pushedTorusSwapIso`. -/
@[simp] theorem pushedTorusSwapIso_symm_apply (m n : ℕ) [NeZero m] [NeZero n]
    (q : Fin n × Fin m) : (pushedTorusSwapIso m n).symm q = (q.2 - 1, q.1 + 1) :=
  torusSwapTranslateIso_symm_apply m n q

end SwapTranslate

/-! ### Cyclic subpath primitives and `pushedIffDeleted` -/

section CycleSubpathSurgery

private lemma isDirectedCycle_map_iso {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {C : List V} (hC : D.IsDirectedCycle C) : E.IsDirectedCycle (C.map φ) :=
  ⟨fun h ↦ hC.ne_nil (List.map_eq_nil_iff.mp h), hC.nodup.map φ.injective,
    by rw [List.isChain_map]; exact hC.isChain.imp fun _ _ h ↦ φ.map_rel_iff.mpr h,
    by rw [List.getLast_map, List.head_map]; exact φ.map_rel_iff.mpr hC.adj_getLast_head⟩
private lemma isCycleSubpath_map {V W : Type*} {C P : List V} (f : V → W)
    (h : IsCycleSubpath C P) : IsCycleSubpath (C.map f) (P.map f) := by
  obtain ⟨_, hrot, S, rfl⟩ := h; exact ⟨(P ++ S).map f, hrot.map f, ⟨S.map f, by simp⟩⟩
private lemma isCycleSubpath_reverse_pair {V : Type*} {C : List V} {u v : V}
    (h : IsCycleSubpath C [u, v]) : IsCycleSubpath C.reverse [v, u] := by
  obtain ⟨_, hrot, S, rfl⟩ := h
  have hrev : ([u, v] ++ S).reverse = S.reverse ++ [v, u] := by simp
  exact ⟨[v, u] ++ S.reverse, hrot.reverse.trans (hrev ▸ List.isRotated_append), ⟨S.reverse, rfl⟩⟩
private lemma isCycleSubpath_singleton_of_mem {V : Type*} {C : List V} {u : V} (hu : u ∈ C) :
    IsCycleSubpath C [u] := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  refine ⟨C.rotate i, List.isRotated_iff_mod.mpr ⟨i, hi.le, rfl⟩, C.drop (i + 1) ++ C.take i,
    by rw [List.rotate_eq_drop_append_take hi.le, List.drop_eq_getElem_cons hi]; rfl⟩
private lemma isCycleSubpath_pair_adj {V : Type*} {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) {u v : V} (h : IsCycleSubpath C [u, v]) : D.Adj u v := by
  simpa [List.isChain_cons_cons] using (h.isDirectedPath hC (List.cons_ne_nil u [v])).isChain
private lemma eq_of_isRotated_of_head_eq {V : Type*} {C₁ C₂ : List V} (hnd : C₁.Nodup)
    (hrot : C₁ ~r C₂) (hne₁ : C₁ ≠ []) (hne₂ : C₂ ≠ [])
    (hhead : C₁.head hne₁ = C₂.head hne₂) : C₁ = C₂ := by
  obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.mp hrot
  rcases Nat.eq_or_lt_of_le hn with rfl | hlt; · exact (List.rotate_length C₁).symm
  have hopt : (C₁.rotate n).head? = some (C₁[n]'hlt) := by
    rw [List.rotate_eq_drop_append_take (le_of_lt hlt), List.drop_eq_getElem_cons hlt]; rfl
  have hidx : (⟨0, List.length_pos_iff.mpr hne₁⟩ : Fin C₁.length) = ⟨n, hlt⟩ :=
    (List.nodup_iff_injective_getElem.mp hnd) ((List.head_eq_getElem_zero hne₁).symm.trans
      (hhead.trans (Option.some.inj ((List.head?_eq_some_head hne₂).symm.trans hopt))))
  obtain rfl : n = 0 := (Fin.mk.inj hidx).symm; simp
private lemma isCycleSubpath_exists_succ {V : Type*} {C : List V} {u : V}
    (h : IsCycleSubpath C [u]) (hlen : 2 ≤ C.length) : ∃ w : V, IsCycleSubpath C [u, w] := by
  obtain ⟨_, hrot, ⟨S, rfl⟩⟩ := h
  have hlen' : 2 ≤ ([u] ++ S).length := hrot.perm.length_eq ▸ hlen
  cases S with | nil => simp at hlen' | cons w S' => exact ⟨w, [u] ++ w :: S', hrot, ⟨S', rfl⟩⟩
private lemma isCycleSubpath_succ_unique {V : Type*} {C : List V} (hnd : C.Nodup)
    {u w₁ w₂ : V} (h₁ : IsCycleSubpath C [u, w₁]) (h₂ : IsCycleSubpath C [u, w₂]) : w₁ = w₂ := by
  obtain ⟨_, hrot₁, ⟨S₁, rfl⟩⟩ := h₁; obtain ⟨_, hrot₂, ⟨S₂, rfl⟩⟩ := h₂
  exact (List.cons.inj (List.cons.inj (eq_of_isRotated_of_head_eq (hrot₁.perm.nodup_iff.mp hnd)
    (hrot₁.symm.trans hrot₂) (by simp) (by simp) rfl)).2).1
private lemma isCycleSubpath_exists_pred {V : Type*} {C : List V} {v : V}
    (h : IsCycleSubpath C [v]) (hlen : 2 ≤ C.length) : ∃ u : V, IsCycleSubpath C [u, v] := by
  obtain ⟨_, hrot, ⟨S, rfl⟩⟩ := h; have hrev : ([v] ++ S).reverse = S.reverse ++ [v] := by simp
  obtain ⟨u, hu⟩ := isCycleSubpath_exists_succ ⟨[v] ++ S.reverse,
    hrot.reverse.trans (hrev ▸ List.isRotated_append), ⟨S.reverse, rfl⟩⟩ (by simpa using hlen)
  exact ⟨u, by simpa using isCycleSubpath_reverse_pair hu⟩
private lemma isCycleSubpath_unique_out {V : Type*} {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) (hlen : 2 ≤ C.length) {u w₀ : V} (hu : u ∈ C)
    (huniq : ∀ w, D.Adj u w → w = w₀) : IsCycleSubpath C [u, w₀] := by
  obtain ⟨w, hw⟩ := isCycleSubpath_exists_succ (isCycleSubpath_singleton_of_mem hu) hlen
  rwa [huniq w (isCycleSubpath_pair_adj hC hw)] at hw
private lemma isCycleSubpath_unique_in {V : Type*} {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) (hlen : 2 ≤ C.length) {u₀ v : V} (hv : v ∈ C)
    (huniq : ∀ u, D.Adj u v → u = u₀) : IsCycleSubpath C [u₀, v] := by
  obtain ⟨u, hu⟩ := isCycleSubpath_exists_pred (isCycleSubpath_singleton_of_mem hv) hlen
  rwa [huniq u (isCycleSubpath_pair_adj hC hu)] at hu
private lemma isCycleSubpath_split_lt {V : Type*} {C L : List V} (hL : IsCycleSubpath C L)
    (hlen : L.length < C.length) : ∃ w S, C ~r L ++ (w :: S) := by
  obtain ⟨_, hrot, ⟨S, rfl⟩⟩ := hL
  have hSne : S ≠ [] := fun hs ↦ by have h1 := hrot.perm.length_eq; simp [hs] at h1; omega
  rcases List.exists_cons_of_ne_nil hSne with ⟨w, S', rfl⟩; exact ⟨w, S', hrot⟩
private lemma isCycleSubpath_append_of_succ {V : Type*} {C L : List V} (hnd : C.Nodup)
    (hL : IsCycleSubpath C L) (hne : L ≠ []) (hlen : L.length < C.length) {w : V}
    (hsucc : IsCycleSubpath C [L.getLast hne, w]) : IsCycleSubpath C (L ++ [w]) := by
  obtain ⟨w', S', hrot₁⟩ := isCycleSubpath_split_lt hL hlen
  have hrot' : L ++ (w' :: S') ~r [L.getLast hne, w'] ++ (S' ++ L.dropLast) := by
    nth_rw 1 [← List.dropLast_append_getLast hne]; simpa [List.append_assoc] using
      (List.isRotated_append : L.dropLast ++ ([L.getLast hne] ++ (w' :: S')) ~r _)
  have hw' := isCycleSubpath_succ_unique hnd ⟨_, hrot₁.trans hrot', ⟨S' ++ L.dropLast, rfl⟩⟩ hsucc
  subst hw'; exact ⟨L ++ (w' :: S'), hrot₁, ⟨S', by simp⟩⟩
private lemma isCycleSubpath_not_close_of_lt {V : Type*} {C : List V} (hnd : C.Nodup)
    {a b : V} {M : List V} (hP : IsCycleSubpath C (a :: M ++ [b]))
    (hlen : (a :: M ++ [b]).length < C.length) : ¬ IsCycleSubpath C [b, a] := by
  intro hclose; obtain ⟨s₀, S', hrot₁⟩ := isCycleSubpath_split_lt hP hlen
  have hrot' : (a :: M ++ [b]) ++ (s₀ :: S') ~r [b, s₀] ++ (S' ++ (a :: M)) := by
    simpa [List.append_assoc] using (List.isRotated_append : (a :: M) ++ ([b] ++ (s₀ :: S')) ~r _)
  have hs₀ := isCycleSubpath_succ_unique hnd ⟨_, hrot₁.trans hrot', ⟨S' ++ (a :: M), rfl⟩⟩ hclose
  exact (List.nodup_append.mp (hrot₁.perm.nodup_iff.mp hnd)).2.2 a (List.mem_cons_self ..) a
    (by simp [hs₀]) rfl
private lemma mem_of_length_eq_card {V : Type*} [Fintype V] {C : List V} (hnd : C.Nodup)
    (hlen : C.length = Fintype.card V) (v : V) : v ∈ C := by
  classical
  exact List.mem_toFinset.mp ((Finset.eq_univ_of_card C.toFinset
    (by rw [List.toFinset_card_of_nodup hnd, hlen])) ▸ Finset.mem_univ v)
private lemma hasHamiltonCycle_of_mem_all {V : Type*} [Fintype V] {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) (hall : ∀ v : V, v ∈ C) : D.HasDirectedHamiltonCycle := by
  classical
  exact hC.hasDirectedHamiltonCycle_of_length_eq_card (by
    rw [← List.toFinset_card_of_nodup hC.nodup,
      show C.toFinset = Finset.univ from by ext x; simp [hall x], Finset.card_univ])
private lemma hasHamiltonCycle_induce_of_cycle {V : Type*} {D : Digraph V} {S : Set V}
    [Fintype S] {C : List V} (hC : D.IsDirectedCycle C) (hsub : ∀ w ∈ C, w ∈ S)
    (hall : ∀ x : S, x.1 ∈ C) : (D.induce S).HasDirectedHamiltonCycle := by
  let C₀ : List S := C.attach.map fun w ↦ ⟨w.1, hsub w.1 w.2⟩
  have hmap : C₀.map Subtype.val = C := by simp [C₀]
  have hne : C₀ ≠ [] := fun h ↦ hC.ne_nil (by simpa [h] using hmap.symm)
  have hch := hC.isChain; rw [← hmap, List.isChain_map] at hch
  refine hasHamiltonCycle_of_mem_all ⟨hne, List.Nodup.of_map Subtype.val (hmap.symm ▸ hC.nodup),
    hch.imp fun _ _ h ↦ induce_adj.mpr h, induce_adj.mpr ?_⟩
    fun x ↦ List.mem_map.mpr ⟨⟨x.1, hall x⟩, List.mem_attach _ _, rfl⟩
  rw [← List.getLast_map (f := Subtype.val) (by rw [hmap]; exact hC.ne_nil),
    ← List.head_map (f := Subtype.val) (by rw [hmap]; exact hC.ne_nil)]
  simpa [hmap] using hC.adj_getLast_head
private lemma mem_pathInterior_spliced {m n : ℕ} [NeZero m] [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    {x : Fin m × Fin n} :
    x ∈ pathInterior [(-1, 0), (0, 0), (1, 0), (1, 1), (0, 1), (-1, 1)] ↔ x ∈ rectSet m n 2 2 := by
  rw [pathInterior_def, mem_rectSet_two_two_iff hm hn]; simp; tauto
private lemma caseA_cycle_to_punctured {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    {C : List (Fin m × Fin n)}
    (hC : ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).IsDirectedCycle C)
    (hlen : C.length = Fintype.card (Fin m × Fin n))
    (hcaseA : IsCycleSubpath C [((0 : Fin m), (1 : Fin n)), ((-1 : Fin m), (1 : Fin n))]) :
    (puncturedTorus m n 2 2).HasDirectedHamiltonCycle := by
  have hall := mem_of_length_eq_card hC.nodup hlen
  have h9 := hlen ▸ nine_le_card_torus hm hn; have h2 : 2 ≤ C.length := by omega
  have app {L : List (Fin m × Fin n)} {w} (hL : IsCycleSubpath C L) (hne : L ≠ [])
      (hs : IsCycleSubpath C [L.getLast hne, w]) (hl : L.length < 9 := by simp) :=
    isCycleSubpath_append_of_succ hC.nodup hL hne (by omega) hs
  have hm11 := isCycleSubpath_unique_out hC h2 (hall _) fun _ h ↦ (pv_adj_m11_l hm _).mp h
  have hm12 := isCycleSubpath_unique_in hC h2 (hall _) fun _ h ↦ (pv_adj_02_r hn _).mp h
  have hnot : ¬ IsCycleSubpath C [(0, 2), (0, 1)] := isCycleSubpath_not_close_of_lt hC.nodup
    (M := [(-1, 1), (-1, 2)]) (app (app hcaseA (by simp) hm11) (by simp) hm12) (by simp; omega)
  have h11 : IsCycleSubpath C [(1, 1), (0, 1)] := by
    obtain ⟨u, hu⟩ := isCycleSubpath_exists_pred (isCycleSubpath_singleton_of_mem (hall _)) h2
    rcases (pv_adj_01_r u).mp (isCycleSubpath_pair_adj hC hu) with rfl | rfl
    exacts [hu, (hnot hu).elim]
  have h10 := isCycleSubpath_unique_in hC h2 (hall _) fun _ h ↦ (pv_adj_11_r hm _).mp h
  have h00 := isCycleSubpath_unique_out hC h2 (hall _) fun _ h ↦ (pv_adj_00_l hm hn _).mp h
  have hm10 : IsCycleSubpath C [(-1, 0), (0, 0)] := by
    obtain ⟨w, hw⟩ := isCycleSubpath_exists_succ (isCycleSubpath_singleton_of_mem (hall _)) h2
    rcases (pv_adj_m10_l hm hn w).mp (isCycleSubpath_pair_adj hC hw) with rfl | rfl
    exacts [hw, (fin_neg_one_ne_zero hm (congrArg Prod.fst
      (isCycleSubpath_succ_unique (List.nodup_reverse.mpr hC.nodup)
        (isCycleSubpath_reverse_pair hw) (isCycleSubpath_reverse_pair hcaseA)))).elim]
  have hR : IsCycleSubpath C [(-1, 0), (0, 0), (1, 0), (1, 1), (0, 1), (-1, 1)] :=
    app (app (app (app hm10 (by simp) h00) (by simp) h10) (by simp) h11) (by simp) hcaseA
  obtain ⟨C', hC', -, hmemC', -⟩ := hC.exists_replace_subpath (R' := [(-1, 0), (-1, 1)]) hR
    (by simp) rfl rfl ⟨⟨by simp, by simp [show n ≠ 1 by omega], List.isChain_cons_cons.mpr
      ⟨(pv_adj_m10_l hm hn _).mpr (.inr rfl), List.isChain_singleton _⟩⟩, rfl, rfl⟩ (by simp)
  rw [← induce_pushVertex_zero_one_eq_puncturedTorus (m := m) (n := n) (by omega)]
  exact hasHamiltonCycle_induce_of_cycle hC' (fun w hw hr ↦ ((hmemC' w).mp hw).elim
    (fun ⟨_, hi⟩ ↦ hi ((mem_pathInterior_spliced (by omega) (by omega)).mpr hr))
    (fun hw' ↦ by rcases (by simpa using hw' : w = (-1, 0) ∨ w = (-1, 1)) with rfl | rfl <;>
      exact neg_one_notMem_rectSet hm _ hr))
    fun ⟨x, hx⟩ ↦ (hmemC' x).mpr
      (.inl ⟨hall x, mt (mem_pathInterior_spliced (by omega) (by omega)).mp hx⟩)
private lemma pushedVertex_to_punctured {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hham : ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).HasDirectedHamiltonCycle) :
    (puncturedTorus m n 2 2).HasDirectedHamiltonCycle := by
  obtain ⟨C, hC, hlen⟩ := exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle.mpr hham
  obtain ⟨w, hw⟩ := isCycleSubpath_exists_succ (isCycleSubpath_singleton_of_mem
    (mem_of_length_eq_card hC.nodup hlen (0, 1))) (by have := nine_le_card_torus hm hn; omega)
  rcases (pv_adj_01_l w).mp (isCycleSubpath_pair_adj hC hw) with rfl | rfl
  · exact caseA_cycle_to_punctured hm hn hC hlen hw
  · exact (hasDirectedHamiltonCycle_puncturedTorus_comm m n 2 2).mpr
      (caseA_cycle_to_punctured hn hm (isDirectedCycle_map_iso (pushedTorusSwapIso m n) hC)
        (by simpa [Fintype.card_prod, Nat.mul_comm] using hlen)
        (by simpa using isCycleSubpath_map (pushedTorusSwapIso m n) hw))
private lemma punctured_to_pushedVertex {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m)
    (hn : 3 ≤ n) (hham : (puncturedTorus m n 2 2).HasDirectedHamiltonCycle) :
    ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).HasDirectedHamiltonCycle := by
  obtain ⟨C₀, hC₀, hlen₀⟩ :=
    exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle.mpr hham
  have hlen5 : 5 ≤ C₀.length := by
    have := card_compl_rectSet (m := m) (n := n) (a := 2) (b := 2) (by omega) (by omega)
    have := Nat.mul_le_mul hm hn; omega
  have hC₀_all := mem_of_length_eq_card hC₀.nodup hlen₀
  let u₀ : ↥((rectSet m n 2 2)ᶜ) := ⟨(-1, 0), neg_one_notMem_rectSet hm 0⟩
  have h_u0_u1 : IsCycleSubpath C₀ [u₀, ⟨(-1, 1), neg_one_notMem_rectSet hm 1⟩] :=
    isCycleSubpath_unique_out hC₀ (by omega) (hC₀_all u₀) fun w hw ↦
      Subtype.ext ((puncturedTorus_adj_m10_l hm hn u₀ rfl w).mp hw)
  rw [← induce_pushVertex_zero_one_eq_puncturedTorus (m := m) (n := n) (by omega)] at hC₀
  let R'' : List (Fin m × Fin n) := [(-1, 0), (0, 0), (1, 0), (1, 1), (0, 1), (-1, 1)]
  have hm10 := fin_neg_one_ne_zero hm; have hm11 := fin_neg_one_ne_one hm
  have hm01 := fin_zero_ne_one (k := m) (by omega)
  have hR''_nd : R''.Nodup := by simp [R'', Prod.ext_iff, hm10, hm10.symm, hm11, hm11.symm,
    hm01, hm01.symm, fin_zero_ne_one (k := n) (by omega)]
  have hR''_ch : R''.IsChain ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).Adj := by
    simp only [R'', List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨(pv_adj_m10_l hm hn _).mpr (.inl rfl), (pv_adj_00_l hm hn _).mpr rfl,
      (pv_adj_11_r hm _).mpr rfl, (pv_adj_01_r _).mpr (.inl rfl), (pv_adj_01_l _).mpr (.inl rfl)⟩
  obtain ⟨C, hC, -, hmemC, -⟩ := hC₀.map_subtypeVal.exists_replace_subpath
    (by simpa [u₀] using isCycleSubpath_map Subtype.val h_u0_u1) (by simp) rfl rfl
    ⟨⟨by simp [R''], hR''_nd, hR''_ch⟩, rfl, rfl⟩ fun w hwint hwmap ↦ by
      obtain ⟨⟨x, hx⟩, _, rfl⟩ := List.mem_map.mp hwmap
      exact hx ((mem_pathInterior_spliced (by omega) (by omega)).mp hwint)
  exact hasHamiltonCycle_of_mem_all hC fun w ↦ (hmemC w).mpr <|
    if hw : w ∈ rectSet m n 2 2 then .inr (pathInterior_subset R''
      ((mem_pathInterior_spliced (by omega) (by omega)).mpr hw))
    else .inl ⟨List.mem_map.mpr ⟨⟨w, hw⟩, hC₀_all ⟨w, hw⟩, rfl⟩, by simp⟩

/-- Pushing at `(0, 1)` in `torus m n` (`3 ≤ m, n`) preserves directed Hamiltonicity iff deleting
`R_{2,2}` preserves directed Hamiltonicity. -/
theorem pushedVertex_hasDirectedHamiltonCycle_iff {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).HasDirectedHamiltonCycle ↔
      (puncturedTorus m n 2 2).HasDirectedHamiltonCycle :=
  ⟨pushedVertex_to_punctured hm hn, punctured_to_pushedVertex hm hn⟩

/-- **Lemma 2.2 (`PushedIffDeleted`)**: For `m, n ≥ 3`, `(torus m n).pushed` is Hamiltonian iff
`puncturedTorus m n 2 2` is Hamiltonian. -/
theorem pushedIffDeleted {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (torus m n).pushed.HasDirectedHamiltonCycle ↔
      (puncturedTorus m n 2 2).HasDirectedHamiltonCycle :=
  have : NeZero m := ⟨by omega⟩; have : NeZero n := ⟨by omega⟩
  (hasDirectedHamiltonCycle_torus_pushed_iff m n ((0 : Fin m), (1 : Fin n))).trans
    (pushedVertex_hasDirectedHamiltonCycle_iff hm hn)

end CycleSubpathSurgery

/-! ### 1-Factor surgery bijection and Remark 2.4(1) classification -/

section OneFactorSurgery
private lemma permCycleCount_eq_one_iff_sameCycle {V : Type*} [Fintype V] [Nonempty V]
    (σ : Equiv.Perm V) : Digraph.permCycleCount σ = 1 ↔ ∀ u v : V, σ.SameCycle u v := by
  classical
  rw [Digraph.permCycleCount_eq_card_image]
  refine ⟨fun hc u v ↦ ?_, fun hall ↦ ?_⟩
  · have heq := Finset.card_le_one.mp hc.le _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
      _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
    exact (Digraph.mem_permCycleList_iff_sameCycle σ u v).mp (List.mem_toFinset.mp (heq ▸
      List.mem_toFinset.mpr ((Digraph.mem_permCycleList_iff_sameCycle σ v v).mpr .rfl)))
  · obtain ⟨x₀⟩ := ‹Nonempty V›
    exact Finset.card_eq_one.mpr ⟨_, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x₀), fun S hS ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS; ext w
        simp [Digraph.mem_permCycleList_iff_sameCycle, hall x w, hall x₀ w]⟩⟩
private lemma isOneFactor_permCongr_iff {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (σ : Equiv.Perm V) :
    E.IsOneFactor (φ.toEquiv.permCongr σ) ↔ D.IsOneFactor σ :=
  ⟨fun h v ↦ φ.map_rel_iff.mp <| by
    have hv := h (φ v); simp only [Equiv.permCongr_apply] at hv
    rwa [show φ.toEquiv.symm (φ v) = v from φ.symm_apply_apply v] at hv,
   fun h w ↦ by
    have hw := φ.map_rel_iff.mpr (h (φ.toEquiv.symm w))
    rwa [show φ (φ.toEquiv.symm w) = w from φ.apply_symm_apply w] at hw⟩
private lemma permCongr_iterate {V W : Type*} (e : V ≃ W) (σ : Equiv.Perm V) (k : ℕ) (w : W) :
    ((e.permCongr σ)^[k]) w = e ((σ^[k]) (e.symm w)) := by
  induction k generalizing w with | zero => simp | succ k ih =>
    simp [Function.iterate_succ_apply', ih]
private lemma permCycleCount_permCongr_eq_one_of {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] (e : V ≃ W) (σ : Equiv.Perm V) (h : Digraph.permCycleCount σ = 1) :
    Digraph.permCycleCount (e.permCongr σ) = 1 := by
  rw [permCycleCount_eq_one_iff_sameCycle] at h ⊢; intro w₁ w₂
  obtain ⟨k, hk⟩ := (h (e.symm w₁) (e.symm w₂)).exists_nat_pow_eq
  exact ⟨(k : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow, permCongr_iterate,
    ← Equiv.Perm.coe_pow, hk, e.apply_symm_apply]⟩
private lemma permCycleCount_permCongr_eq_one_iff {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] (e : V ≃ W) (σ : Equiv.Perm V) :
    Digraph.permCycleCount (e.permCongr σ) = 1 ↔ Digraph.permCycleCount σ = 1 :=
  ⟨fun h ↦ by simpa [← Equiv.permCongr_symm] using permCycleCount_permCongr_eq_one_of e.symm _ h,
    permCycleCount_permCongr_eq_one_of e σ⟩
private lemma permCongr_cancel_symm {A B : Type*} (e : A ≃ B) (σ : Equiv.Perm A) :
    e.symm.permCongr (e.permCongr σ) = σ := by simp [← Equiv.permCongr_symm]
private lemma sameCycle_apply {α : Type*} (σ : Equiv.Perm α) (x : α) : σ.SameCycle x (σ x) :=
  ⟨1, by simp⟩
private lemma oneFactor_forced_edges {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    {σ : Equiv.Perm (Fin m × Fin n)}
    (hσ : ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).IsOneFactor σ) :
    σ (0, 0) = (1, 0) ∧ σ (1, 0) = (1, 1) ∧ σ (-1, 1) = (-1, 2) ∧ σ (-1, 2) = (0, 2) ∧
    (σ (0, 1) = (-1, 1) ∨ σ (0, 1) = (0, 0)) :=
  have hi (x) : ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).Adj (σ.symm x) x := by
    simpa using hσ (σ.symm x)
  ⟨(pv_adj_00_l hm hn _).mp (hσ (0, 0)),
    σ.eq_symm_apply.mp ((pv_adj_11_r hm _).mp (hi (1, 1))).symm,
    (pv_adj_m11_l hm _).mp (hσ (-1, 1)),
    σ.eq_symm_apply.mp ((pv_adj_02_r hn _).mp (hi (0, 2))).symm, (pv_adj_01_l _).mp (hσ (0, 1))⟩
private lemma puncturedOneFactor_m10 {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m)
    (hn : 3 ≤ n) {σ₀ : Equiv.Perm ↥((rectSet m n 2 2)ᶜ)}
    (hσ₀ : (puncturedTorus m n 2 2).IsOneFactor σ₀) :
    σ₀ ⟨((-1 : Fin m), (0 : Fin n)), neg_one_notMem_rectSet hm 0⟩ =
      ⟨((-1 : Fin m), (1 : Fin n)), neg_one_notMem_rectSet hm 1⟩ :=
  Subtype.ext ((puncturedTorus_adj_m10_l hm hn _ rfl _).mp (hσ₀ _))
private lemma ne_rect_of_notMem {m n : ℕ} [NeZero m] [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    {u : Fin m × Fin n} (hu : u ∈ (rectSet m n 2 2)ᶜ) :
    u ≠ (0, 0) ∧ u ≠ (1, 0) ∧ u ≠ (0, 1) ∧ u ≠ (1, 1) :=
  have hp := rectSet_points_mem hm hn
  ⟨fun h ↦ hu (h ▸ hp.1), fun h ↦ hu (h ▸ hp.2.1),
    fun h ↦ hu (h ▸ hp.2.2.1), fun h ↦ hu (h ▸ hp.2.2.2)⟩
private lemma notMem_rectSet_of_ne {m n : ℕ} [NeZero m] [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n)
    {u : Fin m × Fin n} (h00 : u ≠ (0, 0)) (h10 : u ≠ (1, 0)) (h01 : u ≠ (0, 1))
    (h11 : u ≠ (1, 1)) : u ∈ (rectSet m n 2 2)ᶜ := fun h ↦ by
  rcases (mem_rectSet_two_two_iff hm hn u).mp h with rfl | rfl | rfl | rfl <;> contradiction
private lemma splice_aux_ne {m n : ℕ} [NeZero m] (hm : 3 ≤ m) (hn : 3 ≤ n) :
    m ≠ 1 ∧ n ≠ 1 ∧ (-1 : Fin m) ≠ 1 := ⟨by omega, by omega, fin_neg_one_ne_one hm⟩
private lemma permCycleCount_splice_iff {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (σ₀ : Equiv.Perm ↥((rectSet m n 2 2)ᶜ)) (σ : Equiv.Perm (Fin m × Fin n))
    (hm10' : σ₀ ⟨(-1, 0), neg_one_notMem_rectSet hm 0⟩ =
      ⟨(-1, 1), neg_one_notMem_rectSet hm 1⟩)
    (hp : σ (-1, 0) = (0, 0) ∧ σ (0, 0) = (1, 0) ∧ σ (1, 0) = (1, 1) ∧
      σ (1, 1) = (0, 1) ∧ σ (0, 1) = (-1, 1))
    (hcompl : ∀ u : ↥((rectSet m n 2 2)ᶜ), u.1 ≠ (-1, 0) → σ u.1 = (σ₀ u).1) :
    Digraph.permCycleCount σ₀ = 1 ↔ Digraph.permCycleCount σ = 1 := by
  have : Nonempty ↥((rectSet m n 2 2)ᶜ) := ⟨⟨(-1, 0), neg_one_notMem_rectSet hm 0⟩⟩
  let b₀ : Fin m × Fin n := (-1, 0)
  let b₁ : ↥((rectSet m n 2 2)ᶜ) := ⟨(-1, 1), neg_one_notMem_rectSet hm 1⟩
  have hpts := rectSet_points_mem (m := m) (n := n) (by omega) (by omega)
  rw [permCycleCount_eq_one_iff_sameCycle, permCycleCount_eq_one_iff_sameCycle]
  refine ⟨fun hcyc ↦ ?_, fun hcyc ↦ ?_⟩
  · have h00 := hp.1 ▸ sameCycle_apply σ b₀; have h10 := h00.trans (hp.2.1 ▸ sameCycle_apply σ _)
    have h11 := h10.trans (hp.2.2.1 ▸ sameCycle_apply σ _)
    have h01 := h11.trans (hp.2.2.2.1 ▸ sameCycle_apply σ _)
    have hm11 := h01.trans (hp.2.2.2.2 ▸ sameCycle_apply σ _)
    have hiter (k : ℕ) : σ.SameCycle b₀ ((σ₀^[k]) b₁).1 := Nat.rec hm11 (fun k ih ↦ by
      rw [Function.iterate_succ_apply']
      by_cases hx : ((σ₀^[k]) b₁).1 = (-1, 0)
      · rw [show (σ₀^[k]) b₁ = ⟨(-1, 0), neg_one_notMem_rectSet hm 0⟩ from Subtype.ext hx,
          hm10']; exact hm11
      · exact ih.trans ((hcompl _ hx) ▸ sameCycle_apply σ _)) k
    have hall (w : Fin m × Fin n) : σ.SameCycle b₀ w := by
      by_cases hw : w ∈ rectSet m n 2 2
      · rcases (mem_rectSet_two_two_iff (by omega) (by omega) w).mp hw with rfl | rfl | rfl | rfl
        exacts [h00, h10, h01, h11]
      · obtain ⟨k, hk⟩ := (hcyc b₁ ⟨w, hw⟩).exists_nat_pow_eq
        rw [Equiv.Perm.coe_pow] at hk; simpa [hk] using hiter k
    exact fun u v ↦ (hall u).symm.trans (hall v)
  · have hiter (k : ℕ) : ∀ hx : (σ^[k]) b₁.1 ∈ (rectSet m n 2 2)ᶜ,
        σ₀.SameCycle b₁ ⟨(σ^[k]) b₁.1, hx⟩ := Nat.rec (fun _ ↦ .rfl) (fun k ih hx' ↦ by
      simp only [Function.iterate_succ_apply'] at hx' ⊢
      by_cases hx : (σ^[k]) b₁.1 ∈ (rectSet m n 2 2)ᶜ
      · exact (ih hx).trans ((Subtype.ext (hcompl ⟨_, hx⟩ fun h0 ↦ hx'
          (by dsimp only at h0; rw [h0, hp.1]; exact hpts.1)).symm :
            σ₀ ⟨_, hx⟩ = ⟨_, hx'⟩) ▸ sameCycle_apply σ₀ _)
      · rcases (mem_rectSet_two_two_iff (by omega) (by omega) _).mp (not_not.mp hx) with
          h | h | h | h
        exacts [absurd (by rw [h, hp.2.1]; exact hpts.2.1) hx',
          absurd (by rw [h, hp.2.2.1]; exact hpts.2.2.2) hx',
          by rw [show (⟨σ ((σ^[k]) b₁.1), hx'⟩ : ↥((rectSet m n 2 2)ᶜ)) = b₁ from
            Subtype.ext (by dsimp only; rw [h, hp.2.2.2.2])],
          absurd (by rw [h, hp.2.2.2.1]; exact hpts.2.2.1) hx']) k
    have hall (u : ↥((rectSet m n 2 2)ᶜ)) : σ₀.SameCycle b₁ u := by
      obtain ⟨k, hk⟩ := (hcyc b₁.1 u.1).exists_nat_pow_eq; rw [Equiv.Perm.coe_pow] at hk
      exact (Subtype.ext hk : (⟨_, hk.symm ▸ u.2⟩ : ↥((rectSet m n 2 2)ᶜ)) = u) ▸ hiter k _
    exact fun u v ↦ (hall u).symm.trans (hall v)
/-- Splice `R_{2,2}` into a 1-factor `σ₀` of `puncturedTorus m n 2 2` by replacing
`(-1, 0) → (-1, 1)` with `(-1, 0) → (0, 0) → (1, 0) → (1, 1) → (0, 1) → (-1, 1)`. -/
def splicePuncturedPerm {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (σ₀ : Equiv.Perm ↥((rectSet m n 2 2)ᶜ))
    (hσ₀ : (puncturedTorus m n 2 2).IsOneFactor σ₀) : Equiv.Perm (Fin m × Fin n) where
  toFun u :=
    if u = (-1, 0) then (0, 0) else if u = (0, 0) then (1, 0) else if u = (1, 0) then (1, 1)
    else if u = (1, 1) then (0, 1) else if u = (0, 1) then (-1, 1)
    else if hu : u ∈ (rectSet m n 2 2)ᶜ then (σ₀ ⟨u, hu⟩).1 else u
  invFun w :=
    if w = (0, 0) then (-1, 0) else if w = (1, 0) then (0, 0) else if w = (1, 1) then (1, 0)
    else if w = (0, 1) then (1, 1) else if w = (-1, 1) then (0, 1)
    else if hw : w ∈ (rectSet m n 2 2)ᶜ then (σ₀.symm ⟨w, hw⟩).1 else w
  left_inv u := by
    obtain ⟨hm1, hn1, hm11⟩ := splice_aux_ne hm hn
    by_cases h1 : u = (-1, 0); · simp [h1]
    by_cases h2 : u = (0, 0); · simp [h2, hm1]
    by_cases h3 : u = (1, 0); · simp [h3, hm1, hn1, hm11.symm]
    by_cases h4 : u = (1, 1); · simp [h4, hm1, hn1, hm11.symm]
    by_cases h5 : u = (0, 1); · simp [h5, hm1, hn1, hm11]
    have hu := notMem_rectSet_of_ne (by omega) (by omega) h2 h3 h5 h4
    have hr := ne_rect_of_notMem (by omega) (by omega) (σ₀ ⟨u, hu⟩).2
    have hval : (σ₀ ⟨u, hu⟩).1 ≠ (-1, 1) := fun h ↦ h1 <| congrArg Subtype.val <| σ₀.injective <|
      (Subtype.ext h : σ₀ ⟨u, hu⟩ = _).trans (puncturedOneFactor_m10 hm hn hσ₀).symm
    simp [h1, h2, h3, h4, h5, hu, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, hval]
  right_inv w := by
    obtain ⟨hm1, hn1, hm11⟩ := splice_aux_ne hm hn
    by_cases h1 : w = (0, 0); · simp [h1]
    by_cases h2 : w = (1, 0); · simp [h2, hm1]
    by_cases h3 : w = (1, 1); · simp [h3, hm1, hn1, hm11.symm]
    by_cases h4 : w = (0, 1); · simp [h4, hm1, hn1]
    by_cases h5 : w = (-1, 1); · simp [h5, hm1, hn1, hm11]
    have hw := notMem_rectSet_of_ne (by omega) (by omega) h1 h2 h4 h3
    have hr := ne_rect_of_notMem (by omega) (by omega) (σ₀.symm ⟨w, hw⟩).2
    have hval : (σ₀.symm ⟨w, hw⟩).1 ≠ (-1, 0) := fun h ↦ h5 <| congrArg Subtype.val <|
      (σ₀.apply_symm_apply ⟨w, hw⟩).symm.trans <|
        (congrArg σ₀ (Subtype.ext h)).trans (puncturedOneFactor_m10 hm hn hσ₀)
    simp [h1, h2, h3, h4, h5, hw, hval, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2]
/-- Evaluation of `splicePuncturedPerm` along the spliced 5-arc path. -/
theorem splicePuncturedPerm_apply_path {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (σ₀ : Equiv.Perm ↥((rectSet m n 2 2)ᶜ)) (hσ₀ : (puncturedTorus m n 2 2).IsOneFactor σ₀) :
    splicePuncturedPerm hm hn σ₀ hσ₀ (-1, 0) = (0, 0) ∧
    splicePuncturedPerm hm hn σ₀ hσ₀ (0, 0) = (1, 0) ∧
    splicePuncturedPerm hm hn σ₀ hσ₀ (1, 0) = (1, 1) ∧
    splicePuncturedPerm hm hn σ₀ hσ₀ (1, 1) = (0, 1) ∧
    splicePuncturedPerm hm hn σ₀ hσ₀ (0, 1) = (-1, 1) := by
  obtain ⟨hm1, hn1, hm11⟩ := splice_aux_ne hm hn
  exact ⟨by simp [splicePuncturedPerm], by simp [splicePuncturedPerm, hm1],
    by simp [splicePuncturedPerm, hm1, hm11.symm], by simp [splicePuncturedPerm, hn1],
    by simp [splicePuncturedPerm, hm1, hn1]⟩
/-- Evaluation of `splicePuncturedPerm` at `(0, 1)`. -/
@[simp] theorem splicePuncturedPerm_apply_zero_one {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (σ₀ : Equiv.Perm ↥((rectSet m n 2 2)ᶜ))
    (hσ₀ : (puncturedTorus m n 2 2).IsOneFactor σ₀) :
    splicePuncturedPerm hm hn σ₀ hσ₀ (0, 1) = (-1, 1) :=
  (splicePuncturedPerm_apply_path hm hn σ₀ hσ₀).2.2.2.2
/-- Evaluation of `splicePuncturedPerm` on `(rectSet m n 2 2)ᶜ \ {(-1, 0)}`. -/
theorem splicePuncturedPerm_apply_compl {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (σ₀ : Equiv.Perm ↥((rectSet m n 2 2)ᶜ))
    (hσ₀ : (puncturedTorus m n 2 2).IsOneFactor σ₀)
    {u : Fin m × Fin n} (hu : u ∈ (rectSet m n 2 2)ᶜ) (hne : u ≠ (-1, 0)) :
    splicePuncturedPerm hm hn σ₀ hσ₀ u = (σ₀ ⟨u, hu⟩).1 := by
  have hr := ne_rect_of_notMem (by omega) (by omega) hu
  simp only [splicePuncturedPerm, Equiv.coe_fn_mk, hne, ↓reduceIte, hr.1, hr.2.1, hr.2.2.1,
    hr.2.2.2, hu, ↓reduceDIte]
/-- `splicePuncturedPerm` is a directed 1-factor of `(torus m n).pushVertex (0, 1)`. -/
theorem isOneFactor_splicePuncturedPerm {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (σ₀ : Equiv.Perm ↥((rectSet m n 2 2)ᶜ))
    (hσ₀ : (puncturedTorus m n 2 2).IsOneFactor σ₀) :
    ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).IsOneFactor
      (splicePuncturedPerm hm hn σ₀ hσ₀) := fun u ↦ by
  have hp := splicePuncturedPerm_apply_path hm hn σ₀ hσ₀
  by_cases h1 : u = (-1, 0); · rw [h1, hp.1]; exact (pv_adj_m10_l hm hn _).mpr (.inl rfl)
  by_cases h2 : u = (0, 0); · rw [h2, hp.2.1]; exact (pv_adj_00_l hm hn _).mpr rfl
  by_cases h3 : u = (1, 0); · rw [h3, hp.2.2.1]; exact (pv_adj_11_r hm _).mpr rfl
  by_cases h4 : u = (1, 1); · rw [h4, hp.2.2.2.1]; exact (pv_adj_01_r _).mpr (.inl rfl)
  by_cases h5 : u = (0, 1); · rw [h5, hp.2.2.2.2]; exact (pv_adj_01_l _).mpr (.inl rfl)
  have hu := notMem_rectSet_of_ne (by omega) (by omega) h2 h3 h5 h4
  rw [splicePuncturedPerm_apply_compl hm hn σ₀ hσ₀ hu h1, pushVertex_adj_of_ne h5
    (ne_rect_of_notMem (by omega) (by omega) (σ₀ ⟨u, hu⟩).2).2.2.1]
  exact (puncturedTorus_adj m n 2 2 ⟨u, hu⟩ (σ₀ ⟨u, hu⟩)).mp (hσ₀ ⟨u, hu⟩)
/-- `splicePuncturedPerm` preserves single-cycle Hamiltonicity (`permCycleCount = 1`). -/
theorem permCycleCount_splicePuncturedPerm_eq_one {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (σ₀ : Equiv.Perm ↥((rectSet m n 2 2)ᶜ))
    (hσ₀ : (puncturedTorus m n 2 2).IsOneFactor σ₀) (hcyc : Digraph.permCycleCount σ₀ = 1) :
    Digraph.permCycleCount (splicePuncturedPerm hm hn σ₀ hσ₀) = 1 :=
  (permCycleCount_splice_iff hm hn σ₀ _ (puncturedOneFactor_m10 hm hn hσ₀)
    (splicePuncturedPerm_apply_path hm hn σ₀ hσ₀)
    fun u hu ↦ splicePuncturedPerm_apply_compl hm hn σ₀ hσ₀ u.2 hu).mp hcyc
/-- Conjugate construction producing the second directed 1-factor on `(torus m n).pushVertex (0, 1)`
sending `(0, 1) ↦ (0, 0)` from a 1-factor `σ₀` of `puncturedTorus m n 2 2`. -/
def swapSplicePuncturedPerm {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (σ₀ : Equiv.Perm ↥((rectSet m n 2 2)ᶜ))
    (hσ₀ : (puncturedTorus m n 2 2).IsOneFactor σ₀) : Equiv.Perm (Fin m × Fin n) :=
  (pushedTorusSwapIso m n).symm.toEquiv.permCongr
    (splicePuncturedPerm hn hm ((puncturedTorusCommIso m n 2 2).toEquiv.permCongr σ₀)
      ((isOneFactor_permCongr_iff _ σ₀).mpr hσ₀))
/-- `swapSplicePuncturedPerm` maps `(0, 1)` to `(0, 0)`. -/
@[simp] theorem swapSplicePuncturedPerm_apply_zero_one {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (σ₀ : Equiv.Perm ↥((rectSet m n 2 2)ᶜ))
    (hσ₀ : (puncturedTorus m n 2 2).IsOneFactor σ₀) :
    swapSplicePuncturedPerm hm hn σ₀ hσ₀ (0, 1) = (0, 0) := by
  simp only [swapSplicePuncturedPerm, Equiv.permCongr_apply, RelIso.coe_fn_toEquiv,
    show ((pushedTorusSwapIso m n).symm.toEquiv).symm ((0 : Fin m), (1 : Fin n)) = (0, 1) by
      change (pushedTorusSwapIso m n) (0, 1) = _; simp,
    splicePuncturedPerm_apply_zero_one, pushedTorusSwapIso_symm_apply]; ext <;> simp
/-- `swapSplicePuncturedPerm` is a directed 1-factor of `(torus m n).pushVertex (0, 1)`. -/
theorem isOneFactor_swapSplicePuncturedPerm {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (σ₀ : Equiv.Perm ↥((rectSet m n 2 2)ᶜ))
    (hσ₀ : (puncturedTorus m n 2 2).IsOneFactor σ₀) :
    ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).IsOneFactor
      (swapSplicePuncturedPerm hm hn σ₀ hσ₀) :=
  (isOneFactor_permCongr_iff (pushedTorusSwapIso m n).symm _).mpr
    (isOneFactor_splicePuncturedPerm hn hm _ ((isOneFactor_permCongr_iff _ σ₀).mpr hσ₀))
/-- `swapSplicePuncturedPerm` preserves single-cycle Hamiltonicity (`permCycleCount = 1`). -/
theorem permCycleCount_swapSplicePuncturedPerm_eq_one {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (σ₀ : Equiv.Perm ↥((rectSet m n 2 2)ᶜ))
    (hσ₀ : (puncturedTorus m n 2 2).IsOneFactor σ₀) (hcyc : Digraph.permCycleCount σ₀ = 1) :
    Digraph.permCycleCount (swapSplicePuncturedPerm hm hn σ₀ hσ₀) = 1 := by
  have : Nonempty ↥((rectSet m n 2 2)ᶜ) := ⟨⟨(-1, 0), neg_one_notMem_rectSet hm 0⟩⟩
  have : Nonempty ↥((rectSet n m 2 2)ᶜ) := ⟨⟨(-1, 0), neg_one_notMem_rectSet hn 0⟩⟩
  exact (permCycleCount_permCongr_eq_one_iff (pushedTorusSwapIso m n).symm.toEquiv _).mpr
    (permCycleCount_splicePuncturedPerm_eq_one hn hm _ ((isOneFactor_permCongr_iff _ σ₀).mpr hσ₀)
      ((permCycleCount_permCongr_eq_one_iff _ σ₀).mpr hcyc))
private lemma caseA_oneFactor_forced_full {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m)
    (hn : 3 ≤ n) {σ : Equiv.Perm (Fin m × Fin n)}
    (hσ : ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).IsOneFactor σ)
    (hcyc : Digraph.permCycleCount σ = 1) (hcaseA : σ (0, 1) = (-1, 1)) :
    σ (0, 0) = (1, 0) ∧ σ (1, 0) = (1, 1) ∧ σ (1, 1) = (0, 1) ∧ σ (-1, 0) = (0, 0) := by
  obtain ⟨h00, h10, hm11, hm12, _⟩ := oneFactor_forced_edges hm hn hσ
  have hnot_02_01 : σ (0, 2) ≠ (0, 1) := fun h02 ↦ by
    let S : Finset (Fin m × Fin n) := {(0, 1), (-1, 1), (-1, 2), (0, 2)}
    have hinv (k : ℕ) : (σ^[k]) (0, 1) ∈ S := Nat.rec (by simp [S]) (fun k ih ↦ by
      rw [Function.iterate_succ_apply']
      rcases (by simpa [S] using ih) with h | h | h | h <;> rw [h] <;>
        simp [S, hcaseA, hm11, hm12, h02]) k
    have hle := (Finset.card_le_card (fun w _ ↦ by
      obtain ⟨k, hk⟩ := ((permCycleCount_eq_one_iff_sameCycle σ).mp hcyc _ w).exists_nat_pow_eq
      rw [Equiv.Perm.coe_pow] at hk; exact hk ▸ hinv k :
      (Finset.univ : Finset (Fin m × Fin n)) ⊆ S)).trans Finset.card_le_four
    rw [Finset.card_univ] at hle; have := nine_le_card_torus hm hn; omega
  refine ⟨h00, h10, ?_, ?_⟩
  · rcases (pv_adj_01_r (σ.symm (0, 1))).mp (by simpa using hσ (σ.symm (0, 1))) with h | h
    exacts [σ.eq_symm_apply.mp h.symm, absurd (σ.eq_symm_apply.mp h.symm) hnot_02_01]
  · rcases (pv_adj_m10_l hm hn _).mp (hσ (-1, 0)) with h | h
    exacts [h, absurd (congrArg Prod.fst (σ.injective (h.trans hcaseA.symm)))
      (fin_neg_one_ne_zero hm)]
/-- Restrict a Case-A Hamilton 1-factor `σ` of `(torus m n).pushVertex (0, 1)` (satisfying
`σ (0, 1) = (-1, 1)`) back to a directed 1-factor of `puncturedTorus m n 2 2`. -/
def restrictPushedPermCaseA {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (σ : Equiv.Perm (Fin m × Fin n))
    (hσ : ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).IsOneFactor σ)
    (hcyc : Digraph.permCycleCount σ = 1) (hcaseA : σ (0, 1) = (-1, 1)) :
    Equiv.Perm ↥((rectSet m n 2 2)ᶜ) :=
  have ⟨h00, h10, h11, hm10⟩ := caseA_oneFactor_forced_full hm hn hσ hcyc hcaseA
  have hpts := rectSet_points_mem (m := m) (n := n) (by omega) (by omega)
  have h_out (u : Fin m × Fin n) (hu : u ∉ rectSet m n 2 2) (hne : u ≠ (-1, 0)) :
      σ u ∉ rectSet m n 2 2 ∧ σ u ≠ (-1, 1) := by
    have hr := ne_rect_of_notMem (by omega) (by omega) hu
    refine ⟨fun hrect ↦ ?_, fun h ↦ hr.2.2.1 (σ.injective (h.trans hcaseA.symm))⟩
    rcases (mem_rectSet_two_two_iff (by omega) (by omega) _).mp hrect with h | h | h | h
    exacts [hne (σ.injective (h.trans hm10.symm)), hr.1 (σ.injective (h.trans h00.symm)),
      hr.2.2.2 (σ.injective (h.trans h11.symm)), hr.2.1 (σ.injective (h.trans h10.symm))]
  have h_in (w : Fin m × Fin n) (hw : w ∉ rectSet m n 2 2) (hne : w ≠ (-1, 1)) :
      σ.symm w ∉ rectSet m n 2 2 ∧ σ.symm w ≠ (-1, 0) := by
    refine ⟨fun hrect ↦ ?_, fun h ↦ hw (by rw [σ.symm_apply_eq.mp h, hm10]; exact hpts.1)⟩
    rcases (mem_rectSet_two_two_iff (by omega) (by omega) _).mp hrect with h | h | h | h
    exacts [hw (by rw [σ.symm_apply_eq.mp h, h00]; exact hpts.2.1),
      hw (by rw [σ.symm_apply_eq.mp h, h10]; exact hpts.2.2.2),
      hne (by rw [σ.symm_apply_eq.mp h, hcaseA]),
      hw (by rw [σ.symm_apply_eq.mp h, h11]; exact hpts.2.2.1)]
  { toFun := fun u ↦ if h : u.1 = (-1, 0) then ⟨(-1, 1), neg_one_notMem_rectSet hm 1⟩
      else ⟨σ u.1, (h_out u.1 u.2 h).1⟩
    invFun := fun w ↦ if h : w.1 = (-1, 1) then ⟨(-1, 0), neg_one_notMem_rectSet hm 0⟩
      else ⟨σ.symm w.1, (h_in w.1 w.2 h).1⟩
    left_inv := fun ⟨u, hu⟩ ↦ by
      by_cases h : u = (-1, 0) <;> [simp [h]; simp [h, (h_out u hu h).2]]
    right_inv := fun ⟨w, hw⟩ ↦ by
      by_cases h : w = (-1, 1) <;> [simp [h]; simp [h, (h_in w hw h).2]] }
/-- Evaluation of `restrictPushedPermCaseA` at `(-1, 0)`. -/
@[simp] theorem restrictPushedPermCaseA_apply_neg_one_zero {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (σ : Equiv.Perm (Fin m × Fin n))
    (hσ : ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).IsOneFactor σ)
    (hcyc : Digraph.permCycleCount σ = 1) (hcaseA : σ (0, 1) = (-1, 1))
    {u : ↥((rectSet m n 2 2)ᶜ)} (hu : u.1 = (-1, 0)) :
    (restrictPushedPermCaseA hm hn σ hσ hcyc hcaseA u).1 = (-1, 1) := by
  simp [restrictPushedPermCaseA, hu]
/-- Evaluation of `restrictPushedPermCaseA` away from `(-1, 0)`. -/
theorem restrictPushedPermCaseA_apply_ne {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (σ : Equiv.Perm (Fin m × Fin n))
    (hσ : ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).IsOneFactor σ)
    (hcyc : Digraph.permCycleCount σ = 1) (hcaseA : σ (0, 1) = (-1, 1))
    (u : ↥((rectSet m n 2 2)ᶜ)) (hne : u.1 ≠ (-1, 0)) :
    (restrictPushedPermCaseA hm hn σ hσ hcyc hcaseA u).1 = σ u.1 := by
  simp [restrictPushedPermCaseA, hne]
/-- `restrictPushedPermCaseA` is a directed 1-factor of `puncturedTorus m n 2 2`. -/
theorem isOneFactor_restrictPushedPermCaseA {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (σ : Equiv.Perm (Fin m × Fin n))
    (hσ : ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).IsOneFactor σ)
    (hcyc : Digraph.permCycleCount σ = 1) (hcaseA : σ (0, 1) = (-1, 1)) :
    (puncturedTorus m n 2 2).IsOneFactor
      (restrictPushedPermCaseA hm hn σ hσ hcyc hcaseA) := fun u ↦ by
  by_cases hu : u.1 = (-1, 0)
  · rw [puncturedTorus_adj_m10_l hm hn u hu]
    exact restrictPushedPermCaseA_apply_neg_one_zero hm hn σ hσ hcyc hcaseA hu
  · rw [puncturedTorus_adj, restrictPushedPermCaseA_apply_ne hm hn σ hσ hcyc hcaseA u hu]
    refine (pushVertex_adj_of_ne (ne_rect_of_notMem (by omega) (by omega) u.2).2.2.1 ?_).mp
      (hσ u.1)
    rw [← restrictPushedPermCaseA_apply_ne hm hn σ hσ hcyc hcaseA u hu]
    exact (ne_rect_of_notMem (by omega) (by omega)
      (restrictPushedPermCaseA hm hn σ hσ hcyc hcaseA u).2).2.2.1
/-- `restrictPushedPermCaseA` preserves single-cycle Hamiltonicity (`permCycleCount = 1`). -/
theorem permCycleCount_restrictPushedPermCaseA_eq_one {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (σ : Equiv.Perm (Fin m × Fin n))
    (hσ : ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).IsOneFactor σ)
    (hcyc : Digraph.permCycleCount σ = 1) (hcaseA : σ (0, 1) = (-1, 1)) :
    Digraph.permCycleCount (restrictPushedPermCaseA hm hn σ hσ hcyc hcaseA) = 1 :=
  let ⟨h00, h10, h11, hm10⟩ := caseA_oneFactor_forced_full hm hn hσ hcyc hcaseA
  (permCycleCount_splice_iff hm hn _ σ
    (Subtype.ext (restrictPushedPermCaseA_apply_neg_one_zero hm hn σ hσ hcyc hcaseA rfl))
    ⟨hm10, h00, h10, h11, hcaseA⟩
    fun u hu ↦ (restrictPushedPermCaseA_apply_ne hm hn σ hσ hcyc hcaseA u hu).symm).mpr hcyc
/-- Splicing `restrictPushedPermCaseA hm hn σ hσ hcyc hcaseA` recovers `σ` identically. -/
theorem splicePuncturedPerm_restrictPushedPermCaseA_eq {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (σ : Equiv.Perm (Fin m × Fin n))
    (hσ : ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).IsOneFactor σ)
    (hcyc : Digraph.permCycleCount σ = 1) (hcaseA : σ (0, 1) = (-1, 1)) :
    splicePuncturedPerm hm hn (restrictPushedPermCaseA hm hn σ hσ hcyc hcaseA)
      (isOneFactor_restrictPushedPermCaseA hm hn σ hσ hcyc hcaseA) = σ := by
  obtain ⟨h00, h10, h11, hm10⟩ := caseA_oneFactor_forced_full hm hn hσ hcyc hcaseA
  have hp := splicePuncturedPerm_apply_path hm hn _
    (isOneFactor_restrictPushedPermCaseA hm hn σ hσ hcyc hcaseA)
  refine Equiv.ext fun u ↦ ?_
  by_cases h1 : u = (-1, 0); · exact h1 ▸ hp.1.trans hm10.symm
  by_cases h2 : u = (0, 0); · exact h2 ▸ hp.2.1.trans h00.symm
  by_cases h3 : u = (1, 0); · exact h3 ▸ hp.2.2.1.trans h10.symm
  by_cases h4 : u = (1, 1); · exact h4 ▸ hp.2.2.2.1.trans h11.symm
  by_cases h5 : u = (0, 1); · exact h5 ▸ hp.2.2.2.2.trans hcaseA.symm
  have hu := notMem_rectSet_of_ne (by omega) (by omega) h2 h3 h5 h4
  exact (splicePuncturedPerm_apply_compl hm hn _ _ hu h1).trans
    (restrictPushedPermCaseA_apply_ne hm hn σ hσ hcyc hcaseA ⟨u, hu⟩ h1)
private lemma splicePuncturedPerm_ne_swapSplicePuncturedPerm {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (σ₀ : Equiv.Perm ↥((rectSet m n 2 2)ᶜ))
    (hσ₀ : (puncturedTorus m n 2 2).IsOneFactor σ₀) :
    splicePuncturedPerm hm hn σ₀ hσ₀ ≠ swapSplicePuncturedPerm hm hn σ₀ hσ₀ := fun heq ↦ by
  have h01 := congrArg (fun f : Equiv.Perm (Fin m × Fin n) ↦ f (0, 1)) heq
  simp only [splicePuncturedPerm_apply_zero_one, swapSplicePuncturedPerm_apply_zero_one] at h01
  exact fin_zero_ne_one (k := n) (by omega) (congrArg Prod.snd h01).symm
/-- From a Hamilton 1-factor `σ₀` of `puncturedTorus m n 2 2` (`3 ≤ m, n`), build two distinct
Hamilton 1-factors `σ₁, σ₂` of `(torus m n).pushVertex (0, 1)` with `σ₁ (0, 1) = (-1, 1)` and
`σ₂ (0, 1) = (0, 0)`. -/
theorem exists_two_hamiltonOneFactors_pushedVertex_of_punctured {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) {σ₀ : Equiv.Perm ↥((rectSet m n 2 2)ᶜ)}
    (hσ₀ : (puncturedTorus m n 2 2).IsOneFactor σ₀) (hcyc : Digraph.permCycleCount σ₀ = 1) :
    ∃ σ₁ σ₂ : Equiv.Perm (Fin m × Fin n),
      σ₁ ≠ σ₂ ∧ σ₁ ((0 : Fin m), (1 : Fin n)) = ((-1 : Fin m), (1 : Fin n)) ∧
      σ₂ ((0 : Fin m), (1 : Fin n)) = ((0 : Fin m), (0 : Fin n)) ∧
      ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).IsOneFactor σ₁ ∧
      Digraph.permCycleCount σ₁ = 1 ∧
      ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).IsOneFactor σ₂ ∧
      Digraph.permCycleCount σ₂ = 1 :=
  ⟨splicePuncturedPerm hm hn σ₀ hσ₀, swapSplicePuncturedPerm hm hn σ₀ hσ₀,
    splicePuncturedPerm_ne_swapSplicePuncturedPerm hm hn σ₀ hσ₀,
    splicePuncturedPerm_apply_zero_one hm hn σ₀ hσ₀,
    swapSplicePuncturedPerm_apply_zero_one hm hn σ₀ hσ₀,
    isOneFactor_splicePuncturedPerm hm hn σ₀ hσ₀,
    permCycleCount_splicePuncturedPerm_eq_one hm hn σ₀ hσ₀ hcyc,
    isOneFactor_swapSplicePuncturedPerm hm hn σ₀ hσ₀,
    permCycleCount_swapSplicePuncturedPerm_eq_one hm hn σ₀ hσ₀ hcyc⟩
/-- Every Hamilton 1-factor `σ` of `(torus m n).pushVertex (0, 1)` (`3 ≤ m, n`) arises via
`splicePuncturedPerm` (Case A) or `swapSplicePuncturedPerm` (Case B) from a Hamilton 1-factor
`σ₀` of `puncturedTorus m n 2 2`. -/
theorem hamiltonOneFactor_pushedVertex_cases {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) {σ : Equiv.Perm (Fin m × Fin n)}
    (hσ : ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).IsOneFactor σ)
    (hcyc : Digraph.permCycleCount σ = 1) :
    (σ ((0 : Fin m), (1 : Fin n)) = ((-1 : Fin m), (1 : Fin n)) ∧
      ∃ (σ₀ : Equiv.Perm ↥((rectSet m n 2 2)ᶜ))
        (hσ₀ : (puncturedTorus m n 2 2).IsOneFactor σ₀),
        Digraph.permCycleCount σ₀ = 1 ∧ σ = splicePuncturedPerm hm hn σ₀ hσ₀) ∨
    (σ ((0 : Fin m), (1 : Fin n)) = ((0 : Fin m), (0 : Fin n)) ∧
      ∃ (σ₀ : Equiv.Perm ↥((rectSet m n 2 2)ᶜ))
        (hσ₀ : (puncturedTorus m n 2 2).IsOneFactor σ₀),
        Digraph.permCycleCount σ₀ = 1 ∧ σ = swapSplicePuncturedPerm hm hn σ₀ hσ₀) := by
  have : Nonempty ↥((rectSet m n 2 2)ᶜ) := ⟨⟨(-1, 0), neg_one_notMem_rectSet hm 0⟩⟩
  have : Nonempty ↥((rectSet n m 2 2)ᶜ) := ⟨⟨(-1, 0), neg_one_notMem_rectSet hn 0⟩⟩
  rcases (oneFactor_forced_edges hm hn hσ).2.2.2.2 with hA | hB
  · exact .inl ⟨hA, restrictPushedPermCaseA hm hn σ hσ hcyc hA,
      isOneFactor_restrictPushedPermCaseA hm hn σ hσ hcyc hA,
      permCycleCount_restrictPushedPermCaseA_eq_one hm hn σ hσ hcyc hA,
      (splicePuncturedPerm_restrictPushedPermCaseA_eq hm hn σ hσ hcyc hA).symm⟩
  · refine .inr ⟨hB, ?_⟩
    let φ := pushedTorusSwapIso m n; let σ' := φ.toEquiv.permCongr σ
    have hσ' := (isOneFactor_permCongr_iff φ σ).mpr hσ
    have hcyc' := (permCycleCount_permCongr_eq_one_iff φ.toEquiv σ).mpr hcyc
    have hA' : σ' (0, 1) = (-1, 1) := by
      change φ (σ (φ.symm (0, 1))) = _
      rw [show φ.symm (0, 1) = (0, 1) by simp [φ], hB]; simp [φ]
    let τ₀ := restrictPushedPermCaseA hn hm σ' hσ' hcyc' hA'
    let ψ := puncturedTorusCommIso m n 2 2; let σ₀ := ψ.symm.toEquiv.permCongr τ₀
    refine ⟨σ₀, (isOneFactor_permCongr_iff ψ.symm τ₀).mpr
      (isOneFactor_restrictPushedPermCaseA hn hm σ' hσ' hcyc' hA'),
      (permCycleCount_permCongr_eq_one_iff ψ.symm.toEquiv τ₀).mpr
        (permCycleCount_restrictPushedPermCaseA_eq_one hn hm σ' hσ' hcyc' hA'), ?_⟩
    have hcomm : ψ.toEquiv.permCongr σ₀ = τ₀ := permCongr_cancel_symm ψ.symm.toEquiv τ₀
    change σ = φ.symm.toEquiv.permCongr (splicePuncturedPerm hn hm (ψ.toEquiv.permCongr σ₀) _)
    simp only [hcomm]; rw [splicePuncturedPerm_restrictPushedPermCaseA_eq hn hm σ' hσ' hcyc' hA']
    exact (permCongr_cancel_symm φ.toEquiv σ).symm
/-- If `puncturedTorus m n 2 2` (`3 ≤ m, n`) has a unique directed Hamilton 1-factor `σ₀`, then
`(torus m n).pushVertex (0, 1)` has exactly two directed Hamilton 1-factors `σ₁ ≠ σ₂`. -/
theorem exists_unique_pair_hamiltonOneFactors_pushedVertex {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) {σ₀ : Equiv.Perm ↥((rectSet m n 2 2)ᶜ)}
    (hσ₀ : (puncturedTorus m n 2 2).IsOneFactor σ₀) (hcyc : Digraph.permCycleCount σ₀ = 1)
    (huniq : ∀ σ₀' : Equiv.Perm ↥((rectSet m n 2 2)ᶜ),
      (puncturedTorus m n 2 2).IsOneFactor σ₀' → Digraph.permCycleCount σ₀' = 1 → σ₀' = σ₀) :
    ∃ σ₁ σ₂ : Equiv.Perm (Fin m × Fin n),
      σ₁ ≠ σ₂ ∧ ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).IsOneFactor σ₁ ∧
      Digraph.permCycleCount σ₁ = 1 ∧
      ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).IsOneFactor σ₂ ∧
      Digraph.permCycleCount σ₂ = 1 ∧
      ∀ σ : Equiv.Perm (Fin m × Fin n),
        ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).IsOneFactor σ →
        Digraph.permCycleCount σ = 1 → σ = σ₁ ∨ σ = σ₂ := by
  refine ⟨splicePuncturedPerm hm hn σ₀ hσ₀, swapSplicePuncturedPerm hm hn σ₀ hσ₀,
    splicePuncturedPerm_ne_swapSplicePuncturedPerm hm hn σ₀ hσ₀,
    isOneFactor_splicePuncturedPerm hm hn σ₀ hσ₀,
    permCycleCount_splicePuncturedPerm_eq_one hm hn σ₀ hσ₀ hcyc,
    isOneFactor_swapSplicePuncturedPerm hm hn σ₀ hσ₀,
    permCycleCount_swapSplicePuncturedPerm_eq_one hm hn σ₀ hσ₀ hcyc, fun σ hσ hσ_cyc ↦ ?_⟩
  rcases hamiltonOneFactor_pushedVertex_cases hm hn hσ hσ_cyc with
    ⟨_, σ₀', hσ₀', hcyc', rfl⟩ | ⟨_, σ₀', hσ₀', hcyc', rfl⟩ <;> simp [huniq σ₀' hσ₀' hcyc']
/-- If `puncturedTorus m n 2 2` (`3 ≤ m, n`) has a unique Hamiltonian spanning cycle cover, then
`(torus m n).pushVertex (0, 1)` has exactly two Hamiltonian spanning cycle covers `H₁ ≠ H₂`. -/
theorem exists_unique_pair_hamiltonCycleCovers_pushedVertex {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) {H₀ : Digraph ↥((rectSet m n 2 2)ᶜ)}
    (hH₀ : (puncturedTorus m n 2 2).IsVertexDisjointCycleCover H₀)
    (hH₀_ham : H₀.HasDirectedHamiltonCycle)
    (huniq : ∀ H₀' : Digraph ↥((rectSet m n 2 2)ᶜ),
      (puncturedTorus m n 2 2).IsVertexDisjointCycleCover H₀' →
      H₀'.HasDirectedHamiltonCycle → H₀' = H₀) :
    let D := (torus m n).pushVertex ((0 : Fin m), (1 : Fin n))
    ∃ H₁ H₂ : Digraph (Fin m × Fin n),
      H₁ ≠ H₂ ∧ D.IsVertexDisjointCycleCover H₁ ∧ H₁.HasDirectedHamiltonCycle ∧
      D.IsVertexDisjointCycleCover H₂ ∧ H₂.HasDirectedHamiltonCycle ∧
      ∀ H : Digraph (Fin m × Fin n),
        D.IsVertexDisjointCycleCover H → H.HasDirectedHamiltonCycle → H = H₁ ∨ H = H₂ := by
  have : Nonempty ↥((rectSet m n 2 2)ᶜ) := ⟨⟨(-1, 0), neg_one_notMem_rectSet hm 0⟩⟩
  let eP := (puncturedTorus m n 2 2).vertexDisjointCycleCoverEquivOneFactor
  let eD :=
    ((torus m n).pushVertex ((0 : Fin m), (1 : Fin n))).vertexDisjointCycleCoverEquivOneFactor
  obtain ⟨σ₁, σ₂, hne, hσ₁, hcyc₁, hσ₂, hcyc₂, huniqD⟩ :=
    exists_unique_pair_hamiltonOneFactors_pushedVertex hm hn (eP ⟨H₀, hH₀⟩).2
      (hH₀.hasDirectedHamiltonCycle_iff_permCycleCount_eq_one.mp hH₀_ham)
      fun σ₀' hσ₀' hcyc' ↦ by
        let c₀' := eP.symm ⟨σ₀', hσ₀'⟩
        have heq : (eP c₀').1 = σ₀' := congrArg Subtype.val (eP.apply_symm_apply ⟨σ₀', hσ₀'⟩)
        exact heq.symm.trans (congrArg (fun x ↦ (eP x).1) (Subtype.ext (huniq c₀'.1 c₀'.2
          (c₀'.2.hasDirectedHamiltonCycle_iff_permCycleCount_eq_one.mpr (heq.symm ▸ hcyc')))))
  let c₁ := eD.symm ⟨σ₁, hσ₁⟩; let c₂ := eD.symm ⟨σ₂, hσ₂⟩
  refine ⟨c₁.1, c₂.1, fun h ↦ hne (congrArg Subtype.val (eD.symm.injective (Subtype.ext h))),
    c₁.2, c₁.2.hasDirectedHamiltonCycle_iff_permCycleCount_eq_one.mpr
      (congrArg Subtype.val (eD.apply_symm_apply ⟨σ₁, hσ₁⟩) ▸ hcyc₁),
    c₂.2, c₂.2.hasDirectedHamiltonCycle_iff_permCycleCount_eq_one.mpr
      (congrArg Subtype.val (eD.apply_symm_apply ⟨σ₂, hσ₂⟩) ▸ hcyc₂),
    fun H hH hH_ham ↦ ?_⟩
  rcases huniqD (eD ⟨H, hH⟩).1 (eD ⟨H, hH⟩).2
      (hH.hasDirectedHamiltonCycle_iff_permCycleCount_eq_one.mp hH_ham) with h | h <;>
    [left; right] <;> exact congrArg Subtype.val
      ((eD.symm_apply_apply ⟨H, hH⟩).symm.trans (congrArg eD.symm (Subtype.ext h)))

end OneFactorSurgery

end Papers.arxiv_2204_02391
