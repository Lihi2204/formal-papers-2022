module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Xiong, Gui-Xian Tian, Shu-Yu Cui, "More
   on minors of Hermitian (quasi-)Laplacian matrix of the second kind for mixed graphs",
   arXiv:2207.07214, https://arxiv.org/abs/2207.07214. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07214.GeneralizedMatching

/-!
# Matching-Tree Determinant Contributions (Lemmas 3.3 and 3.4, Repaired)

Formalizes the repaired versions of Lemmas 3.3 and 3.4 of `arXiv:2207.07214` for any matching tree
`T` embedded injectively into `X.underlyingGraph` via `ι`, pairing rows `{w // w ≠ v}` against
`{w // w ≠ u}` along `swapRootEquiv u v huv`:

- For `S` (`IsIncidenceS X S`):
  `det S[T \ {v}, E(T)] * star (det S[T \ {u}, E(T)]) = (-1)^(m-1) * (-1)^c * (-omega2)^(a-b)`
  (equivalently `-omega2^(a-b)`), where `a`, `b`, `c` count forward arcs, backward arcs, and
  digons along the unique path in `T` from `u` to `v` of length `m = a + b + c`.
- For `Tmat` (`IsIncidenceT X Tmat`):
  `det T[T \ {v}, E(T)] * star (det T[T \ {u}, E(T)]) = (-1)^(m-1) * omega2^(a-b)`.

## Main declarations

- `swapRootEquiv`, `swapRootEquiv_apply_val`, `swapRootEquiv_symm_apply_val`
- `treePath_getVert_ne_fst`, `treePath_getVert_ne_lst`
- `det_of_swap_supported_on_treeParentEdge`
- `det_mul_star_isIncidenceS_tree` (Lemma 3.3, repaired),
  `det_mul_star_isIncidenceS_tree_simplified`, `det_mul_star_isIncidenceS_tree_general`
- `det_mul_star_isIncidenceT_tree` (Lemma 3.4, repaired),
  `det_mul_star_isIncidenceT_tree_general`

## Source correspondence

- `Hermitian__quasi-_Laplacian_matrix_of_the_second_kind.tex`:
  - Lemma 3.3 (lines 481–495): `det_mul_star_isIncidenceS_tree`.
  - Lemma 3.4 (lines 497–503): `det_mul_star_isIncidenceT_tree`.

## Formalization Notes

See `README.md#formalization-notes`: Lemmas 3.3 and 3.4 in the source paper swap `a` and `b`
between statement and proof and omit the cyclic row-alignment sign `(-1)^(m - 1)` when `m ≥ 2`
(where `m = a + b + c` is the length of the `u`-to-`v` path in `T`).
-/

public section

open Finset SimpleGraph
open scoped BigOperators Matrix

namespace Papers.arxiv_2207_07214

/-! ### 1. Root-Swap Equiv and Prefix Walk Helpers -/

section TreePathHelpers

/-- Canonical bijection `{w : W // w ≠ v} ≃ {w : W // w ≠ u}` mapping `u ↦ v` and fixing all
other vertices pointwise. -/
def swapRootEquiv {W : Type*} [DecidableEq W] (u v : W) (huv : u ≠ v) :
    {w : W // w ≠ v} ≃ {w : W // w ≠ u} where
  toFun w := ⟨if w.1 = u then v else w.1, by
    by_cases h : w.1 = u
    · simp [h, huv.symm]
    · simp [h]⟩
  invFun w := ⟨if w.1 = v then u else w.1, by
    by_cases h : w.1 = v
    · simp [h, huv]
    · simp [h]⟩
  left_inv w := by
    apply Subtype.ext
    dsimp only
    by_cases h : w.1 = u
    · simp [h]
    · simp [h, w.2]
  right_inv w := by
    apply Subtype.ext
    dsimp only
    by_cases h : w.1 = v
    · simp [h]
    · simp [h, w.2]

@[simp] theorem swapRootEquiv_apply_val {W : Type*} [DecidableEq W] {u v : W} (huv : u ≠ v)
    (w : {y : W // y ≠ v}) :
    (swapRootEquiv u v huv w).1 = if w.1 = u then v else w.1 := by
  unfold swapRootEquiv; rfl

@[simp] theorem swapRootEquiv_symm_apply_val {W : Type*} [DecidableEq W] {u v : W} (huv : u ≠ v)
    (w : {y : W // y ≠ u}) :
    ((swapRootEquiv u v huv).symm w).1 = if w.1 = v then u else w.1 := by
  unfold swapRootEquiv; rfl

private lemma treeDepth_eq_treePath_length {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (r w : W) :
    treeDepth hT r w = (treePath hT r w).1.length := by
  classical
  suffices ∀ n : ℕ, ∀ x : W, (treePath hT r x).1.length = n → treeDepth hT r x = n from
    this _ w rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    have hxr : x = r := (Walk.eq_of_length_eq_zero hx).symm
    rw [hxr, treeDepth_eq_dist, SimpleGraph.dist_self]
  | succ k ih =>
    intro x hx
    have hne : x ≠ r := by
      intro hxr
      rw [hxr] at hx
      have hnil : (treePath hT r r).1 = .nil :=
        congrArg Subtype.val (treePath_unique hT r r SimpleGraph.Path.nil).symm
      rw [hnil, Walk.length_nil] at hx
      omega
    have hcat := treePath_eq_concat_parent hT r ⟨x, hne⟩
    have hlen : (treePath hT r (treeParent hT r ⟨x, hne⟩)).1.length = k := by
      have hc := congrArg Walk.length hcat
      rw [hx, Walk.length_concat] at hc
      omega
    have hpar := ih (treeParent hT r ⟨x, hne⟩) hlen
    have hstep := treeDepth_parent_add_one hT r ⟨x, hne⟩
    dsimp only at hstep
    omega

private def walkPrefix {W : Type*} {G : SimpleGraph W} :
    ∀ (k : ℕ) {a b : W} (q : G.Walk a b), G.Walk a (q.getVert k)
  | 0, _, _, q => Walk.nil.copy rfl (Walk.getVert_zero q).symm
  | _ + 1, _, _, .nil => Walk.nil
  | k + 1, _, _, .cons h r =>
    (Walk.cons h (walkPrefix k r)).copy rfl (Walk.getVert_cons r h (Nat.succ_ne_zero k)).symm

private lemma walkPrefix_length {W : Type*} {G : SimpleGraph W}
    (k : ℕ) {a b : W} (q : G.Walk a b) (hk : k ≤ q.length) :
    (walkPrefix k q).length = k := by
  induction k generalizing a q with
  | zero => simp [walkPrefix]
  | succ k ih =>
    cases q with
    | nil => simp at hk
    | cons h r =>
      simp only [walkPrefix, Walk.length_copy, Walk.length_cons]
      rw [ih r (by simpa [Walk.length_cons] using hk)]

private lemma walkPrefix_support {W : Type*} {G : SimpleGraph W}
    (k : ℕ) {a b : W} (q : G.Walk a b) :
    (walkPrefix k q).support = q.support.take (k + 1) := by
  induction k generalizing a q with
  | zero =>
    cases q <;> simp [walkPrefix]
  | succ k ih =>
    cases q with
    | nil => simp [walkPrefix]
    | cons h r =>
      simp only [walkPrefix, Walk.support_copy, Walk.support_cons, List.take_succ_cons]
      congr 1
      exact ih r

private lemma walkPrefix_isPath {W : Type*} {G : SimpleGraph W}
    (k : ℕ) {a b : W} {q : G.Walk a b} (hq : q.IsPath) :
    (walkPrefix k q).IsPath := by
  rw [Walk.isPath_def, walkPrefix_support]
  exact hq.support_nodup.sublist (List.take_sublist _ _)

private lemma treeDepth_treePath_getVert {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (v u : W) {k : ℕ} (hk : k ≤ (treePath hT v u).1.length) :
    treeDepth hT v ((treePath hT v u).1.getVert k) = k := by
  let q := (treePath hT v u).1
  have hpath : (walkPrefix k q).IsPath := walkPrefix_isPath k (treePath hT v u).2
  have huniq := treePath_unique hT v (q.getVert k) ⟨walkPrefix k q, hpath⟩
  rw [treeDepth_eq_treePath_length, ← huniq]
  exact walkPrefix_length k q hk

/-- Every vertex `(treePath hT v u).1.getVert k` at positive step `1 ≤ k` differs from `v`. -/
theorem treePath_getVert_ne_fst {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (v u : W) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ (treePath hT v u).1.length) :
    (treePath hT v u).1.getVert k ≠ v := by
  intro heq
  have hd := treeDepth_treePath_getVert hT v u hk2
  rw [heq] at hd
  have hd0 : treeDepth hT v v = 0 := by rw [treeDepth_eq_dist hT v v, SimpleGraph.dist_self]
  omega

/-- Every vertex `(treePath hT v u).1.getVert k` at index `k < (treePath hT v u).1.length`
differs from `u`. -/
theorem treePath_getVert_ne_lst {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (v u : W) {k : ℕ} (hk : k < (treePath hT v u).1.length) :
    (treePath hT v u).1.getVert k ≠ u := by
  intro heq
  have hd := treeDepth_treePath_getVert hT v u hk.le
  rw [heq] at hd
  have hdu := treeDepth_treePath_getVert hT v u le_rfl
  rw [Walk.getVert_length] at hdu
  omega

private lemma treeParent_treePath_getVert_succ {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (v u : W) {k : ℕ} (hk : k < (treePath hT v u).1.length)
    (hne : (treePath hT v u).1.getVert (k + 1) ≠ v) :
    treeParent hT v ⟨(treePath hT v u).1.getVert (k + 1), hne⟩ =
      (treePath hT v u).1.getVert k := by
  symm
  rw [treeParent_eq_iff_adj_and_dist]
  refine ⟨(treePath hT v u).1.adj_getVert_succ hk, ?_⟩
  rw [← treeDepth_eq_dist hT v _, ← treeDepth_eq_dist hT v _,
    treeDepth_treePath_getVert hT v u hk.le,
    treeDepth_treePath_getVert hT v u hk]

private lemma mem_support_treePath_iff_exists_getVert {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (v u : W) (w : {y : W // y ≠ v}) :
    w.1 ∈ (treePath hT v u).1.support ↔
      ∃ i : Fin (treePath hT v u).1.length, (treePath hT v u).1.getVert (i.1 + 1) = w.1 := by
  constructor
  · intro hw
    obtain ⟨k, hget, hk⟩ := (Walk.mem_support_iff_exists_getVert.mp hw)
    cases k with
    | zero =>
      rw [Walk.getVert_zero] at hget
      exact absurd hget.symm w.2
    | succ k' =>
      exact ⟨⟨k', by omega⟩, hget⟩
  · rintro ⟨i, hi⟩
    rw [← hi]
    exact Walk.getVert_mem_support _ _

end TreePathHelpers

/-! ### 2. Swapped-Root Tree Determinant Identity -/

section SwappedRootDet

private lemma cyclic_perm_sign_fin {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (f : Fin m ↪ α) :
    let eS : Fin m ≃ Set.range f := Equiv.ofInjective f f.injective
    let σ₀ : Equiv.Perm α := Equiv.Perm.ofSubtype (eS.permCongr (finRotate m)⁻¹)
    Equiv.Perm.sign σ₀ = (-1 : ℤˣ) ^ (m - 1) := by
  intro eS σ₀
  rw [Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_inv, sign_finRotate]

/-- **Swapped-root determinant identity on a tree**: if `M` vanishes whenever `x.1` is not incident
to `treeParentEdge hT v w`, then replacing row index `u` by root `v` (via `swapRootEquiv u v huv`)
picks out only the `m`-cycle along the unique `v`-to-`u` path `p`, giving sign `(-1) ^ (m - 1)`
times the product of path entries and remaining diagonal entries. -/
theorem det_of_swap_supported_on_treeParentEdge {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) {u v : W} (huv : u ≠ v)
    (M : Matrix {w : W // w ≠ u} {w : W // w ≠ v} ℂ)
    (hM : ∀ (x : {w : W // w ≠ u}) (w : {w : W // w ≠ v}),
      x.1 ∉ (treeParentEdge hT v w).1 → M x w = 0) :
    let p := (treePath hT v u).1
    (Matrix.of fun x w : {y : W // y ≠ v} ↦ M (swapRootEquiv u v huv x) w).det =
      (-1 : ℂ) ^ (p.length - 1) *
        ((∏ i : Fin p.length,
            M ⟨p.getVert i.1, treePath_getVert_ne_lst hT v u i.2⟩
              ⟨p.getVert (i.1 + 1), treePath_getVert_ne_fst hT v u (Nat.succ_pos i.1) i.2⟩) *
          ∏ w ∈ Finset.univ.filter (fun w : {y : W // y ≠ v} ↦ w.1 ∉ p.support),
            if hwu : w.1 = u then 0 else M ⟨w.1, hwu⟩ w) := by
  classical
  intro p
  have hp_pos : 0 < p.length := by
    by_contra h0
    have hlen : p.length = 0 := by omega
    exact huv.symm (Walk.eq_of_length_eq_zero hlen)
  have hdepth_u : treeDepth hT v u = p.length := by
    have h := treeDepth_treePath_getVert hT v u (le_refl p.length)
    rwa [Walk.getVert_length] at h
  let pathVert : Fin p.length → {w : W // w ≠ v} := fun i ↦
    ⟨p.getVert (i.1 + 1), treePath_getVert_ne_fst hT v u (Nat.succ_pos i.1) i.2⟩
  have hpathVert_inj : Function.Injective pathVert := by
    intro i j hij
    have heq : p.getVert (i.1 + 1) = p.getVert (j.1 + 1) := congrArg Subtype.val hij
    have hinj := (treePath hT v u).2.getVert_injOn (i.2 : i.1 + 1 ≤ p.length)
      (j.2 : j.1 + 1 ≤ p.length) heq
    exact Fin.ext (by omega)
  let fEmb : Fin p.length ↪ {w : W // w ≠ v} := ⟨pathVert, hpathVert_inj⟩
  let eS : Fin p.length ≃ Set.range fEmb := Equiv.ofInjective fEmb fEmb.injective
  let σ₀ : Equiv.Perm {w : W // w ≠ v} := Equiv.Perm.ofSubtype (eS.permCongr (finRotate p.length)⁻¹)
  have hσ₀_sign : Equiv.Perm.sign σ₀ = (-1 : ℤˣ) ^ (p.length - 1) :=
    cyclic_perm_sign_fin fEmb
  have hσ₀_apply_f : ∀ i : Fin p.length, σ₀ (fEmb i) = fEmb ((finRotate p.length)⁻¹ i) := by
    intro i
    change Equiv.Perm.ofSubtype (eS.permCongr (finRotate p.length)⁻¹) (eS i).1 = _
    rw [Equiv.Perm.ofSubtype_apply_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl
  have hσ₀_apply_not : ∀ w : {w : W // w ≠ v}, w ∉ Set.range fEmb → σ₀ w = w := fun w hw ↦
    Equiv.Perm.ofSubtype_apply_of_not_mem _ hw
  have hmem_range_iff : ∀ w : {w : W // w ≠ v}, w ∈ Set.range fEmb ↔ w.1 ∈ p.support := by
    intro w
    rw [mem_support_treePath_iff_exists_getVert hT v u w]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, hi⟩; exact ⟨i, Subtype.ext hi⟩
  have hσ_unique : ∀ σ : Equiv.Perm {w : W // w ≠ v},
      (∏ w : {y : W // y ≠ v}, M (swapRootEquiv u v huv (σ w)) w) ≠ 0 → σ = σ₀ := by
    intro σ hprod
    rw [Finset.prod_ne_zero_iff] at hprod
    let uSub : {w : W // w ≠ v} := ⟨u, huv⟩
    let w₀ : {w : W // w ≠ v} := σ⁻¹ uSub
    have hσw₀ : σ w₀ = uSub := σ.apply_symm_apply uSub
    have hw₀_inc : v ∈ (treeParentEdge hT v w₀).1 := by
      by_contra hnot
      have hswap : (swapRootEquiv u v huv (σ w₀)).1 = v := by simp [hσw₀, uSub]
      refine hprod w₀ (Finset.mem_univ _) (hM _ w₀ ?_)
      rwa [hswap]
    have hw₀_parent : treeParent hT v w₀ = v := by
      rw [treeParentEdge_val, Sym2.mem_iff] at hw₀_inc
      rcases hw₀_inc with hv | hv
      · exact hv.symm
      · exact absurd hv.symm w₀.2
    have hw₀_depth : treeDepth hT v w₀.1 = 1 := by
      have hd := treeDepth_parent_add_one hT v w₀
      rw [hw₀_parent, treeDepth_eq_dist hT v v, SimpleGraph.dist_self, zero_add] at hd
      exact hd.symm
    have hstep : ∀ w : {y : W // y ≠ v}, w ≠ w₀ →
        σ w = w ∨ ((σ w).1 = treeParent hT v w ∧
          treeDepth hT v (σ w).1 + 1 = treeDepth hT v w.1) := by
      intro w hwne
      have hσne : (σ w).1 ≠ u := fun heq ↦ by
        have hσw : σ w = uSub := Subtype.ext heq
        exact hwne (σ.injective (hσw.trans hσw₀.symm))
      have hinc : (σ w).1 ∈ (treeParentEdge hT v w).1 := by
        by_contra hnot
        have hswap : (swapRootEquiv u v huv (σ w)).1 = (σ w).1 := by simp [hσne]
        refine hprod w (Finset.mem_univ _) (hM _ w ?_)
        rwa [hswap]
      rw [treeParentEdge_val, Sym2.mem_iff] at hinc
      rcases hinc with hp_eq | hwv
      · right
        refine ⟨hp_eq, ?_⟩
        rw [hp_eq]
        exact treeDepth_parent_add_one hT v w
      · left; exact Subtype.ext hwv
    let moved : Finset {w : W // w ≠ v} :=
      Finset.univ.filter fun w ↦ w ≠ w₀ ∧ σ w ≠ w
    have hmoved_card : moved.card = p.length - 1 := by
      have hsum_eq : ∑ w : {y : W // y ≠ v}, treeDepth hT v (σ w).1 =
          ∑ w : {y : W // y ≠ v}, treeDepth hT v w.1 :=
        Equiv.sum_comp σ (fun w : {y : W // y ≠ v} ↦ treeDepth hT v w.1)
      have hsplit_lhs : ∑ w : {y : W // y ≠ v}, treeDepth hT v (σ w).1 =
          p.length + ∑ w ∈ Finset.univ.erase w₀, treeDepth hT v (σ w).1 := by
        rw [← Finset.add_sum_erase Finset.univ (fun w ↦ treeDepth hT v (σ w).1)
          (Finset.mem_univ w₀), hσw₀]
        simp [uSub, hdepth_u]
      have hsplit_rhs : ∑ w : {y : W // y ≠ v}, treeDepth hT v w.1 =
          1 + ∑ w ∈ Finset.univ.erase w₀, treeDepth hT v w.1 := by
        rw [← Finset.add_sum_erase Finset.univ (fun w ↦ treeDepth hT v w.1)
          (Finset.mem_univ w₀), hw₀_depth]
      have hdiff_sum :
          ∑ w ∈ Finset.univ.erase w₀, (treeDepth hT v (σ w).1 + if σ w ≠ w then 1 else 0) =
            ∑ w ∈ Finset.univ.erase w₀, treeDepth hT v w.1 := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rcases hstep w (Finset.ne_of_mem_erase hw) with hfix | ⟨_, hde⟩
        · simp [hfix]
        · have hne : σ w ≠ w := fun heq ↦ by rw [heq] at hde; omega
          simp [hne, hde]
      rw [Finset.sum_add_distrib] at hdiff_sum
      have hcount :
          (∑ w ∈ Finset.univ.erase w₀, if σ w ≠ w then 1 else 0) = moved.card := by
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext w
        simp [moved, Finset.mem_erase, and_comm]
      rw [hcount] at hdiff_sum
      omega
    have horbit : ∀ j : ℕ, j ≤ p.length - 1 →
        (σ^[j] uSub).1 = p.getVert (p.length - j) ∧
          ∀ i < j, σ^[i] uSub ≠ w₀ ∧ σ (σ^[i] uSub) ≠ σ^[i] uSub := by
      intro j
      induction j with
      | zero =>
        intro _
        exact ⟨by simp [uSub, Walk.getVert_length], fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
      | succ j ih =>
        intro hj
        obtain ⟨hj_vert, hj_prev⟩ := ih (Nat.le_of_succ_le hj)
        have hdj : treeDepth hT v (σ^[j] uSub).1 = p.length - j := by
          rw [hj_vert]
          exact treeDepth_treePath_getVert hT v u (Nat.sub_le _ _)
        have hj_ne_w₀ : σ^[j] uSub ≠ w₀ := by
          intro heq
          rw [heq, hw₀_depth] at hdj
          omega
        have hj_not_fix : σ (σ^[j] uSub) ≠ σ^[j] uSub := by
          intro hfix
          have h1 : (σ^[j + 1]) (σ w₀) = (σ^[j + 1]) w₀ := by
            calc (σ^[j + 1]) (σ w₀) = σ (σ^[j] (σ w₀)) :=
                  Function.iterate_succ_apply' σ j (σ w₀)
              _ = σ (σ^[j] uSub) := by rw [hσw₀]
              _ = σ^[j] uSub := hfix
              _ = σ^[j] (σ w₀) := by rw [hσw₀]
              _ = (σ^[j + 1]) w₀ := (Function.iterate_succ_apply σ j w₀).symm
          have hfix₀ : σ w₀ = w₀ := (σ.injective.iterate (j + 1)) h1
          rw [hσw₀] at hfix₀
          have hd := congrArg (fun x : {y : W // y ≠ v} ↦ treeDepth hT v x.1) hfix₀
          rw [hw₀_depth] at hd
          change treeDepth hT v u = 1 at hd
          rw [hdepth_u] at hd
          omega
        have hj_step := (hstep _ hj_ne_w₀).resolve_left hj_not_fix
        have hj_par : (σ^[j + 1] uSub).1 = treeParent hT v (σ^[j] uSub) := by
          rw [Function.iterate_succ_apply']
          exact hj_step.1
        have hlt_len : p.length - (j + 1) < p.length := by omega
        have hpar_eq : treeParent hT v (σ^[j] uSub) = p.getVert (p.length - (j + 1)) := by
          have hsub : p.length - (j + 1) + 1 = p.length - j := by omega
          have hne_v : p.getVert (p.length - (j + 1) + 1) ≠ v := by
            rw [hsub, ← hj_vert]
            exact (σ^[j] uSub).2
          have hp1 := treeParent_treePath_getVert_succ hT v u hlt_len hne_v
          have hsubeq : (⟨p.getVert (p.length - (j + 1) + 1), hne_v⟩ : {y : W // y ≠ v}) =
              σ^[j] uSub := Subtype.ext (show p.getVert (p.length - (j + 1) + 1) =
                (σ^[j] uSub).1 by rw [hsub, hj_vert])
          rwa [hsubeq] at hp1
        refine ⟨hj_par.trans hpar_eq, fun i hi ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | rfl
        · exact hj_prev i hilt
        · exact ⟨hj_ne_w₀, hj_not_fix⟩
    obtain ⟨hlast_vert, hprev⟩ := horbit (p.length - 1) le_rfl
    have hlast_eq_f0 : σ^[p.length - 1] uSub = fEmb ⟨0, hp_pos⟩ := by
      apply Subtype.ext
      rw [hlast_vert]
      have : p.length - (p.length - 1) = 0 + 1 := by omega
      rw [this]
      rfl
    have hw₀_eq_f0 : w₀ = fEmb ⟨0, hp_pos⟩ := by
      rw [← hlast_eq_f0]
      by_cases hm1 : p.length = 1
      · have hw_fix : moved = ∅ := Finset.card_eq_zero.mp (by omega)
        have hball : ∀ w : {y : W // y ≠ v}, w ≠ w₀ → σ w = w := fun w hw ↦ by
          by_contra hne
          have hmem : w ∈ moved := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hne⟩
          rw [hw_fix] at hmem
          exact Finset.notMem_empty _ hmem
        have hσw₀_fix : σ w₀ = w₀ := by
          by_contra hne
          have hinj := σ.injective ((hball (σ w₀) hne).trans rfl)
          exact hne hinj
        have hu_eq_w₀ : uSub = w₀ := hσw₀.symm.trans hσw₀_fix
        simp [hm1, hu_eq_w₀]
      · have hm2 : 2 ≤ p.length := by omega
        have hnot_fix : σ (σ^[p.length - 1] uSub) ≠ σ^[p.length - 1] uSub := by
          intro hfix
          have hsuc : (p.length - 1).succ = p.length := by omega
          have h1 : (σ^[p.length]) (σ w₀) = (σ^[p.length]) w₀ := by
            have heq_it : σ^[p.length] uSub = σ (σ^[p.length - 1] uSub) := by
              rw [← Function.iterate_succ_apply' σ (p.length - 1) uSub, hsuc]
            calc (σ^[p.length]) (σ w₀) = σ^[p.length] uSub := by rw [hσw₀]
              _ = σ (σ^[p.length - 1] uSub) := heq_it
              _ = σ^[p.length - 1] uSub := hfix
              _ = σ^[p.length - 1] (σ w₀) := by rw [hσw₀]
              _ = (σ^[p.length]) w₀ := by
                rw [← Function.iterate_succ_apply σ (p.length - 1) w₀, hsuc]
          have hfix₀ : σ w₀ = w₀ := (σ.injective.iterate p.length) h1
          rw [hσw₀] at hfix₀
          have hd := congrArg (fun x : {y : W // y ≠ v} ↦ treeDepth hT v x.1) hfix₀
          rw [hw₀_depth] at hd
          change treeDepth hT v u = 1 at hd
          rw [hdepth_u] at hd
          omega
        by_contra hne_w₀
        have hpar := ((hstep _ (Ne.symm hne_w₀)).resolve_left hnot_fix).1
        have hne_v : p.getVert 1 ≠ v := (fEmb ⟨0, hp_pos⟩).2
        have hpar0 := treeParent_treePath_getVert_succ hT v u hp_pos hne_v
        have heq_f : (⟨p.getVert 1, hne_v⟩ : {y : W // y ≠ v}) = σ^[p.length - 1] uSub :=
          hlast_eq_f0.symm
        rw [heq_f, ← hpar] at hpar0
        rw [Walk.getVert_zero] at hpar0
        exact (σ (σ^[p.length - 1] uSub)).2 hpar0
    have himg_eq_moved :
        Finset.univ.image (fun j : Fin (p.length - 1) ↦ σ^[j.1] uSub) = moved := by
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev j.1 j.2⟩
      · rw [hmoved_card, Finset.card_image_of_injective _ (fun j₁ j₂ heq ↦ ?_), Finset.card_fin]
        have hj₁ : j₁.1 < p.length - 1 := j₁.2
        have hj₂ : j₂.1 < p.length - 1 := j₂.2
        have hv1 := (horbit j₁.1 (Nat.le_of_lt hj₁)).1
        have hv2 := (horbit j₂.1 (Nat.le_of_lt hj₂)).1
        have hget : p.getVert (p.length - j₁.1) = p.getVert (p.length - j₂.1) :=
          hv1.symm.trans ((congrArg Subtype.val heq).trans hv2)
        have hinj := (treePath hT v u).2.getVert_injOn (Nat.sub_le p.length j₁.1)
          (Nat.sub_le p.length j₂.1) hget
        exact Fin.ext (by omega)
    refine Equiv.ext fun w ↦ ?_
    by_cases hw_mem : w ∈ Set.range fEmb
    · obtain ⟨i, rfl⟩ := hw_mem
      rw [hσ₀_apply_f i]
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, hp_pos⟩ := Fin.ext hi0
        rw [hi_eq, ← hw₀_eq_f0, hσw₀]
        apply Subtype.ext
        have hinv0 : (finRotate p.length)⁻¹ ⟨0, hp_pos⟩ = ⟨p.length - 1, by omega⟩ := by
          rw [Equiv.Perm.inv_eq_iff_eq]
          apply Fin.ext
          rw [finRotate_val]
          have hpl : p.length - 1 + 1 = p.length := by omega
          change (0 : ℕ) = (p.length - 1 + 1) % p.length
          rw [hpl, Nat.mod_self]
        have hlast : ((finRotate p.length)⁻¹ ⟨0, hp_pos⟩).1 + 1 = p.length := by
          rw [hinv0]; change p.length - 1 + 1 = p.length; omega
        change u = p.getVert (((finRotate p.length)⁻¹ ⟨0, hp_pos⟩).1 + 1)
        rw [hlast, Walk.getVert_length]
      · have hi2 : i.1 < p.length := i.2
        let j : Fin (p.length - 1) := ⟨p.length - 1 - i.1, by omega⟩
        have hj_val : j.1 = p.length - 1 - i.1 := rfl
        have hfj : fEmb i = σ^[j.1] uSub := by
          apply Subtype.ext
          rw [(horbit j.1 (Nat.le_of_lt j.2)).1]
          have hsub : p.length - j.1 = i.1 + 1 := by omega
          rw [hsub]; rfl
        have hf_step : σ (fEmb i) = σ^[j.1 + 1] uSub := by
          rw [hfj, ← Function.iterate_succ_apply' (⇑σ) j.1 uSub]
        rw [hf_step]
        apply Subtype.ext
        rw [(horbit (j.1 + 1) (by omega)).1]
        have hinv : (finRotate p.length)⁻¹ i = ⟨i.1 - 1, by omega⟩ := by
          rw [Equiv.Perm.inv_eq_iff_eq]
          apply Fin.ext
          rw [finRotate_val]
          have hii : i.1 - 1 + 1 = i.1 := by omega
          change i.1 = (i.1 - 1 + 1) % p.length
          rw [hii, Nat.mod_eq_of_lt hi2]
        have hrot : ((finRotate p.length)⁻¹ i).1 + 1 = i.1 := by
          rw [hinv]; change i.1 - 1 + 1 = i.1; omega
        change p.getVert (p.length - (j.1 + 1)) = p.getVert (((finRotate p.length)⁻¹ i).1 + 1)
        rw [hrot]
        have hsub : p.length - (j.1 + 1) = i.1 := by omega
        rw [hsub]
    · rw [hσ₀_apply_not w hw_mem]
      by_contra hne
      have hne_w₀ : w ≠ w₀ := fun heq ↦ hw_mem (heq ▸ hw₀_eq_f0 ▸ ⟨⟨0, hp_pos⟩, rfl⟩)
      have hmem_moved : w ∈ moved := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_w₀, hne⟩
      rw [← himg_eq_moved, Finset.mem_image] at hmem_moved
      obtain ⟨j, _, rfl⟩ := hmem_moved
      have hmem_p : (σ^[j.1] uSub).1 ∈ p.support := by
        rw [(horbit j.1 (Nat.le_of_lt j.2)).1]
        exact Walk.getVert_mem_support _ _
      exact hw_mem ((hmem_range_iff _).mpr hmem_p)
  rw [Matrix.det_apply, Finset.sum_eq_single σ₀]
  · rw [hσ₀_sign, Units.smul_def, zsmul_eq_mul]
    have hcast : ((((-1 : ℤˣ) ^ (p.length - 1) : ℤˣ) : ℤ) : ℂ) = (-1 : ℂ) ^ (p.length - 1) := by
      push_cast; rfl
    rw [hcast]
    congr 1
    simp only [Matrix.of_apply]
    let S₁ : Finset {w : W // w ≠ v} := Finset.univ.filter (fun w ↦ w.1 ∈ p.support)
    let S₂ : Finset {w : W // w ≠ v} := Finset.univ.filter (fun w ↦ w.1 ∉ p.support)
    have hpart : (∏ w : {y : W // y ≠ v}, M (swapRootEquiv u v huv (σ₀ w)) w) =
        (∏ w ∈ S₁, M (swapRootEquiv u v huv (σ₀ w)) w) *
          (∏ w ∈ S₂, M (swapRootEquiv u v huv (σ₀ w)) w) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun w ↦ w.1 ∈ p.support)]
    rw [hpart]
    congr 1
    · refine Finset.prod_bij (fun i _ ↦ fEmb i) (fun i _ ↦ ?_)
        (fun _ _ _ _ h ↦ fEmb.injective h) (fun w hw ↦ ?_) (fun i _ ↦ ?_) |>.symm
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_range_iff _).mp ⟨i, rfl⟩⟩
      · obtain ⟨i, hi⟩ := (hmem_range_iff w).mpr (Finset.mem_filter.mp hw).2
        exact ⟨i, Finset.mem_univ _, hi⟩
      · rw [hσ₀_apply_f i]
        change M ⟨p.getVert i.1, treePath_getVert_ne_lst hT v u i.2⟩ (fEmb i) =
          M (swapRootEquiv u v huv (fEmb ((finRotate p.length)⁻¹ i))) (fEmb i)
        congr 1
        apply Subtype.ext
        change p.getVert i.1 = (swapRootEquiv u v huv (fEmb ((finRotate p.length)⁻¹ i))).1
        rw [swapRootEquiv_apply_val]
        by_cases hi0 : i.1 = 0
        · have hi_eq : i = ⟨0, hp_pos⟩ := Fin.ext hi0
          have hinv0 : (finRotate p.length)⁻¹ i = ⟨p.length - 1, by omega⟩ := by
            rw [hi_eq, Equiv.Perm.inv_eq_iff_eq]
            apply Fin.ext
            rw [finRotate_val]
            have hpl : p.length - 1 + 1 = p.length := by omega
            change (0 : ℕ) = (p.length - 1 + 1) % p.length
            rw [hpl, Nat.mod_self]
          have hval_u : (fEmb ((finRotate p.length)⁻¹ i)).1 = u := by
            rw [hinv0]
            change p.getVert (p.length - 1 + 1) = u
            have hpl : p.length - 1 + 1 = p.length := by omega
            rw [hpl, Walk.getVert_length]
          rw [ite_eq_left hval_u, hi0, Walk.getVert_zero]
        · have hinv : (finRotate p.length)⁻¹ i = ⟨i.1 - 1, by omega⟩ := by
            rw [Equiv.Perm.inv_eq_iff_eq]
            apply Fin.ext
            rw [finRotate_val]
            have hii : i.1 - 1 + 1 = i.1 := by omega
            change i.1 = (i.1 - 1 + 1) % p.length
            rw [hii, Nat.mod_eq_of_lt i.2]
          have hval : (fEmb ((finRotate p.length)⁻¹ i)).1 = p.getVert i.1 := by
            rw [hinv]
            change p.getVert (i.1 - 1 + 1) = p.getVert i.1
            have hii : i.1 - 1 + 1 = i.1 := by omega
            rw [hii]
          have hne_u : (fEmb ((finRotate p.length)⁻¹ i)).1 ≠ u := by
            rw [hval]
            exact treePath_getVert_ne_lst hT v u i.2
          rw [ite_eq_right hne_u, hval]
    · refine Finset.prod_congr rfl fun w hw ↦ ?_
      have hnot : w ∉ Set.range fEmb := fun hmem ↦
        (Finset.mem_filter.mp hw).2 ((hmem_range_iff w).mp hmem)
      rw [hσ₀_apply_not w hnot]
      have hne_u : w.1 ≠ u := fun heq ↦ hnot ((hmem_range_iff w).mpr (by
        rw [heq]; exact Walk.end_mem_support p))
      rw [dite_eq_right hne_u]
      congr 1
      apply Subtype.ext
      rw [swapRootEquiv_apply_val, ite_eq_right]
      exact hne_u
  · intro σ _ hne
    by_cases hprod : ∏ w : {y : W // y ≠ v}, M (swapRootEquiv u v huv (σ w)) w = 0
    · simp [hprod]
    · exact absurd (hσ_unique σ hprod) hne
  · intro h; exact absurd (Finset.mem_univ _) h

end SwappedRootDet

/-! ### 3. Lemmas 3.3 and 3.4: Repaired Matching-Tree Contributions -/

section Lemmas33And34

private lemma prod_fin_eq_walkProd_rev {V W M : Type*} [CommMonoid M] (X : MixedGraph V)
    {T : SimpleGraph W} (hT : T.IsTree) (ι : T →g X.underlyingGraph) (u v : W) (f : V → V → M) :
    (∏ i : Fin (treePath hT v u).1.length,
        f (ι ((treePath hT v u).1.getVert (i.1 + 1)))
          (ι ((treePath hT v u).1.getVert i.1))) =
      X.underlyingGraph.walkProd f ((treePath hT u v).1.map ι) := by
  let p := (treePath hT v u).1
  have hp_len : p.length = (treePath hT v u).1.length := rfl
  have hpq : p.reverse = (treePath hT u v).1 :=
    congrArg Subtype.val (treePath_unique hT u v ⟨p.reverse, (treePath hT v u).2.reverse⟩)
  rw [← hpq, walkProd_eq_prod_getVert, Walk.length_map, Walk.length_reverse]
  refine Finset.prod_bij (fun i _ ↦ Fin.rev i) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun k _ ↦ ⟨Fin.rev k, Finset.mem_univ _, Fin.rev_rev k⟩) (fun i _ ↦ ?_)
  rw [Walk.getVert_map, Walk.getVert_map, Walk.getVert_reverse, Walk.getVert_reverse]
  have hi : i.1 < p.length := i.2
  have h1 : p.length - (Fin.rev i).1 = i.1 + 1 := by
    rw [Fin.val_rev]; dsimp only [p] at *; omega
  have h2 : p.length - ((Fin.rev i).1 + 1) = i.1 := by
    rw [Fin.val_rev]; dsimp only [p] at *; omega
  rw [h1, h2]

variable {V W α : Type*} [Fintype V] [Fintype W] [DecidableEq W] [Fintype α] [DecidableEq α]

private lemma det_submatrix_pair_align_tree {T : SimpleGraph W} [DecidableRel T.Adj]
    (hT : T.IsTree) {u v : W} (huv : u ≠ v)
    (eV : α ≃ {w : W // w ≠ v}) (eE : α ≃ T.edgeFinset)
    (A : {w : W // w ≠ v} → T.edgeFinset → ℂ)
    (B : {w : W // w ≠ u} → T.edgeFinset → ℂ) :
    (Matrix.of fun i j : α ↦ A (eV i) (eE j)).det *
        star ((Matrix.of fun i j : α ↦ B (swapRootEquiv u v huv (eV i)) (eE j)).det) =
      (Matrix.of fun x w : {y : W // y ≠ v} ↦ A x (treeParentEdge hT v w)).det *
        star ((Matrix.of fun x w : {y : W // y ≠ v} ↦
          B (swapRootEquiv u v huv x) (treeParentEdge hT v w)).det) := by
  let M₁ : Matrix {w : W // w ≠ v} {w : W // w ≠ v} ℂ :=
    Matrix.of fun x w ↦ A x (treeParentEdge hT v w)
  let M₂ : Matrix {w : W // w ≠ v} {w : W // w ≠ v} ℂ :=
    Matrix.of fun x w ↦ B (swapRootEquiv u v huv x) (treeParentEdge hT v w)
  let σ : Equiv.Perm α := eV.trans ((treeParentEdgeEquiv hT v).trans eE.symm)
  have hsub₁ :
      (Matrix.of fun i j : α ↦ A (eV i) (eE j)).submatrix id σ = M₁.submatrix eV eV := by
    ext i j; simp [M₁, σ]
  have hsub₂ :
      (Matrix.of fun i j : α ↦ B (swapRootEquiv u v huv (eV i)) (eE j)).submatrix id σ =
        M₂.submatrix eV eV := by
    ext i j; simp [M₂, σ]
  have hdet₁ : ((Matrix.of fun i j : α ↦ A (eV i) (eE j)).submatrix id σ).det =
      (Equiv.Perm.sign σ : ℂ) * (Matrix.of fun i j : α ↦ A (eV i) (eE j)).det :=
    Matrix.det_permute' σ _
  have hdet₂ :
      ((Matrix.of fun i j : α ↦ B (swapRootEquiv u v huv (eV i)) (eE j)).submatrix id σ).det =
        (Equiv.Perm.sign σ : ℂ) *
          (Matrix.of fun i j : α ↦ B (swapRootEquiv u v huv (eV i)) (eE j)).det :=
    Matrix.det_permute' σ _
  rw [hsub₁, Matrix.det_submatrix_equiv_self] at hdet₁
  rw [hsub₂, Matrix.det_submatrix_equiv_self] at hdet₂
  have hsq : ((Equiv.Perm.sign σ : ℂ)) * ((Equiv.Perm.sign σ : ℂ)) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  have hstar_s : star (Equiv.Perm.sign σ : ℂ) = (Equiv.Perm.sign σ : ℂ) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  calc (Matrix.of fun i j : α ↦ A (eV i) (eE j)).det *
          star ((Matrix.of fun i j : α ↦ B (swapRootEquiv u v huv (eV i)) (eE j)).det)
      = ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign σ : ℂ)) *
          ((Matrix.of fun i j : α ↦ A (eV i) (eE j)).det *
            star ((Matrix.of fun i j : α ↦ B (swapRootEquiv u v huv (eV i)) (eE j)).det)) := by
        rw [hsq, one_mul]
    _ = ((Equiv.Perm.sign σ : ℂ) * (Matrix.of fun i j : α ↦ A (eV i) (eE j)).det) *
          star ((Equiv.Perm.sign σ : ℂ) *
            (Matrix.of fun i j : α ↦ B (swapRootEquiv u v huv (eV i)) (eE j)).det) := by
        rw [star_mul', hstar_s]; ring
    _ = M₁.det * star M₂.det := by rw [← hdet₁, ← hdet₂]

private lemma mul_star_self_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj', hz, Complex.ofReal_one, one_pow]

private lemma det_mul_star_tree_walkProd (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (M : Matrix V X.underlyingGraph.edgeFinset ℂ) (f : V → V → ℂ)
    (hnorm : ∀ v e, v ∈ e.1 → ‖M v e‖ = 1)
    (hzero : ∀ v e, v ∉ e.1 → M v e = 0)
    (hstep : ∀ x y e, e.1 = s(x, y) → X.underlyingGraph.Adj x y → M x e * star (M y e) = f x y)
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree)
    (ι : T →g X.underlyingGraph) (hι : Function.Injective ι)
    {u v : W} (huv : u ≠ v) (eV : α ≃ {w : W // w ≠ v}) (eE : α ≃ T.edgeFinset) :
    (Matrix.of fun i j : α ↦ M (ι (eV i).1) (mapEdgeFinset X ι (eE j))).det *
        star ((Matrix.of fun i j : α ↦
          M (ι (swapRootEquiv u v huv (eV i)).1) (mapEdgeFinset X ι (eE j))).det) =
      (-1 : ℂ) ^ (((treePath hT u v).1.map ι).length - 1) *
        X.underlyingGraph.walkProd f ((treePath hT u v).1.map ι) := by
  classical
  rw [det_submatrix_pair_align_tree hT huv eV eE
    (fun x e ↦ M (ι x.1) (mapEdgeFinset X ι e))
    (fun x e ↦ M (ι x.1) (mapEdgeFinset X ι e))]
  let p := (treePath hT v u).1
  have hsupp_zero : ∀ (x : {w : W // w ≠ u}) (w : {w : W // w ≠ v}),
      x.1 ∉ (treeParentEdge hT v w).1 →
      M (ι x.1) (mapEdgeFinset X ι (treeParentEdge hT v w)) = 0 := fun x w hnot ↦ by
    apply hzero
    intro hmem
    rw [mapEdgeFinset_val, Sym2.mem_map] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    exact hnot (hι hyx ▸ hy)
  have hsupp_zero₁ : ∀ x w : {y : W // y ≠ v},
      x.1 ∉ (treeParentEdge hT v w).1 →
      M (ι x.1) (mapEdgeFinset X ι (treeParentEdge hT v w)) = 0 := fun x w hnot ↦ by
    apply hzero
    intro hmem
    rw [mapEdgeFinset_val, Sym2.mem_map] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    exact hnot (hι hyx ▸ hy)
  have hdet₁ := det_of_supported_on_treeParentEdge hT v
    (Matrix.of fun x w : {y : W // y ≠ v} ↦
      M (ι x.1) (mapEdgeFinset X ι (treeParentEdge hT v w))) hsupp_zero₁
  have hdet₂ := det_of_swap_supported_on_treeParentEdge hT huv
    (Matrix.of fun (x : {y : W // y ≠ u}) (w : {y : W // y ≠ v}) ↦
      M (ι x.1) (mapEdgeFinset X ι (treeParentEdge hT v w))) hsupp_zero
  simp only [Matrix.of_apply] at hdet₁ hdet₂
  rw [hdet₁, hdet₂]
  have hfilter_dite :
      (∏ w ∈ Finset.univ.filter (fun w : {y : W // y ≠ v} ↦ w.1 ∉ p.support),
        if hwu : w.1 = u then 0 else M (ι w.1) (mapEdgeFinset X ι (treeParentEdge hT v w))) =
      ∏ w ∈ Finset.univ.filter (fun w : {y : W // y ≠ v} ↦ w.1 ∉ p.support),
        M (ι w.1) (mapEdgeFinset X ι (treeParentEdge hT v w)) := by
    refine Finset.prod_congr rfl fun w hw ↦ dite_eq_right ?_
    exact fun hwu ↦ (Finset.mem_filter.mp hw).2 (hwu ▸ Walk.end_mem_support p)
  rw [hfilter_dite]
  have hsplit :
      (∏ w : {y : W // y ≠ v}, M (ι w.1) (mapEdgeFinset X ι (treeParentEdge hT v w))) =
        (∏ i : Fin p.length,
          M (ι (p.getVert (i.1 + 1)))
            (mapEdgeFinset X ι
              (treeParentEdge hT v
                ⟨p.getVert (i.1 + 1), treePath_getVert_ne_fst hT v u (Nat.succ_pos i.1) i.2⟩))) *
        (∏ w ∈ Finset.univ.filter (fun w : {y : W // y ≠ v} ↦ w.1 ∉ p.support),
          M (ι w.1) (mapEdgeFinset X ι (treeParentEdge hT v w))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun w : {y : W // y ≠ v} ↦
      w.1 ∈ p.support)]
    congr 1
    refine Finset.prod_bij
      (fun i _ ↦ (⟨p.getVert (i.1 + 1),
        treePath_getVert_ne_fst hT v u (Nat.succ_pos i.1) i.2⟩ : {y : W // y ≠ v}))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Walk.getVert_mem_support _ _⟩)
      (fun i _ j _ h ↦ by
        have heq := congrArg Subtype.val h
        have hinj := (treePath hT v u).2.getVert_injOn (Nat.succ_le_of_lt i.2)
          (Nat.succ_le_of_lt j.2) heq
        exact Fin.ext (by omega))
      (fun w hw ↦ by
        obtain ⟨i, hi⟩ := (mem_support_treePath_iff_exists_getVert hT v u w).mp
          (Finset.mem_filter.mp hw).2
        exact ⟨i, Finset.mem_univ _, Subtype.ext hi⟩)
      (fun _ _ ↦ rfl) |>.symm
  rw [hsplit]
  have hstar_split :
      star ((-1 : ℂ) ^ (p.length - 1) *
        ((∏ i : Fin p.length,
            M (ι (p.getVert i.1))
              (mapEdgeFinset X ι
                (treeParentEdge hT v
                  ⟨p.getVert (i.1 + 1), treePath_getVert_ne_fst hT v u (Nat.succ_pos i.1) i.2⟩))) *
          ∏ w ∈ Finset.univ.filter (fun w : {y : W // y ≠ v} ↦ w.1 ∉ p.support),
            M (ι w.1) (mapEdgeFinset X ι (treeParentEdge hT v w)))) =
      (-1 : ℂ) ^ (p.length - 1) *
        ((∏ i : Fin p.length,
            star (M (ι (p.getVert i.1))
              (mapEdgeFinset X ι
                (treeParentEdge hT v
                  ⟨p.getVert (i.1 + 1),
                    treePath_getVert_ne_fst hT v u (Nat.succ_pos i.1) i.2⟩)))) *
          ∏ w ∈ Finset.univ.filter (fun w : {y : W // y ≠ v} ↦ w.1 ∉ p.support),
            star (M (ι w.1) (mapEdgeFinset X ι (treeParentEdge hT v w)))) := by
    simp [star_mul', star_prod]
  rw [hstar_split]
  have hout :
      (∏ w ∈ Finset.univ.filter (fun w : {y : W // y ≠ v} ↦ w.1 ∉ p.support),
          M (ι w.1) (mapEdgeFinset X ι (treeParentEdge hT v w))) *
        (∏ w ∈ Finset.univ.filter (fun w : {y : W // y ≠ v} ↦ w.1 ∉ p.support),
          star (M (ι w.1) (mapEdgeFinset X ι (treeParentEdge hT v w)))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun w _ ↦ mul_star_self_one (hnorm _ _ ?_)
    rw [mapEdgeFinset_val, treeParentEdge_val]
    exact Sym2.mem_map.mpr ⟨w.1, Sym2.mem_mk_right _ _, rfl⟩
  have hprod_eq :
      ((∏ i : Fin p.length,
          M (ι (p.getVert (i.1 + 1)))
            (mapEdgeFinset X ι
              (treeParentEdge hT v
                ⟨p.getVert (i.1 + 1), treePath_getVert_ne_fst hT v u (Nat.succ_pos i.1) i.2⟩))) *
        ∏ i : Fin p.length,
          star (M (ι (p.getVert i.1))
            (mapEdgeFinset X ι
              (treeParentEdge hT v
                ⟨p.getVert (i.1 + 1),
                  treePath_getVert_ne_fst hT v u (Nat.succ_pos i.1) i.2⟩)))) =
      X.underlyingGraph.walkProd f ((treePath hT u v).1.map ι) := by
    rw [← Finset.prod_mul_distrib]
    have hterm : ∀ i : Fin p.length,
        M (ι (p.getVert (i.1 + 1)))
          (mapEdgeFinset X ι
            (treeParentEdge hT v
              ⟨p.getVert (i.1 + 1), treePath_getVert_ne_fst hT v u (Nat.succ_pos i.1) i.2⟩)) *
        star (M (ι (p.getVert i.1))
          (mapEdgeFinset X ι
            (treeParentEdge hT v
              ⟨p.getVert (i.1 + 1), treePath_getVert_ne_fst hT v u (Nat.succ_pos i.1) i.2⟩))) =
        f (ι (p.getVert (i.1 + 1))) (ι (p.getVert i.1)) := by
      intro i
      apply hstep
      · rw [mapEdgeFinset_val, treeParentEdge_val, treeParent_treePath_getVert_succ hT v u i.2]
        exact Sym2.eq_swap
      · exact ι.map_rel (p.adj_getVert_succ i.2).symm
    simp_rw [hterm]
    exact prod_fin_eq_walkProd_rev X hT ι u v f
  have hlen_q : ((treePath hT u v).1.map ι).length = p.length := by
    rw [Walk.length_map]
    have huniq := treePath_unique hT u v ⟨p.reverse, (treePath hT v u).2.reverse⟩
    have hpq : p.reverse = (treePath hT u v).1 := congrArg Subtype.val huniq
    rw [← hpq, Walk.length_reverse]
  rw [hlen_q, ← hprod_eq]
  let A₁ := ∏ i : Fin p.length,
    M (ι (p.getVert (i.1 + 1)))
      (mapEdgeFinset X ι
        (treeParentEdge hT v
          ⟨p.getVert (i.1 + 1), treePath_getVert_ne_fst hT v u (Nat.succ_pos i.1) i.2⟩))
  let B₁ := ∏ w ∈ Finset.univ.filter (fun w : {y : W // y ≠ v} ↦ w.1 ∉ p.support),
    M (ι w.1) (mapEdgeFinset X ι (treeParentEdge hT v w))
  let A₂ := ∏ i : Fin p.length,
    star (M (ι (p.getVert i.1))
      (mapEdgeFinset X ι
        (treeParentEdge hT v
          ⟨p.getVert (i.1 + 1), treePath_getVert_ne_fst hT v u (Nat.succ_pos i.1) i.2⟩)))
  let B₂ := ∏ w ∈ Finset.univ.filter (fun w : {y : W // y ≠ v} ↦ w.1 ∉ p.support),
    star (M (ι w.1) (mapEdgeFinset X ι (treeParentEdge hT v w)))
  change (A₁ * B₁) * ((-1 : ℂ) ^ (p.length - 1) * (A₂ * B₂)) =
    (-1 : ℂ) ^ (p.length - 1) * (A₁ * A₂)
  calc (A₁ * B₁) * ((-1 : ℂ) ^ (p.length - 1) * (A₂ * B₂))
      = (-1 : ℂ) ^ (p.length - 1) * ((A₁ * A₂) * (B₁ * B₂)) := by ring
    _ = (-1 : ℂ) ^ (p.length - 1) * (A₁ * A₂) := by
        have hB : B₁ * B₂ = 1 := hout
        rw [hB, mul_one]

/-- **Lemma 3.3 (repaired, canonical aligned pair)** (lines 481–495): for any `S` satisfying
`IsIncidenceS X S`, any tree `T` embedded injectively in `X` via `ι`, and vertices `u ≠ v`, the
paired rootless-tree minor product `det S[T \ {v}, E(T)] * star (det S[T \ {u}, E(T)])` aligned by
`swapRootEquiv u v huv` equals `(-1) ^ (m - 1) * (-1) ^ c * (-omega2) ^ (a - b)`, where `a`, `b`,
`c` are the forward-arc, backward-arc, and digon counts on the unique `u`-to-`v` path of length
`m = a + b + c`. -/
theorem det_mul_star_isIncidenceS_tree (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {S : Matrix V X.underlyingGraph.edgeFinset ℂ} (hS : IsIncidenceS X S)
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree)
    (ι : T →g X.underlyingGraph) (hι : Function.Injective ι)
    {u v : W} (huv : u ≠ v) (eV : α ≃ {w : W // w ≠ v}) (eE : α ≃ T.edgeFinset) :
    let q := (treePath hT u v).1.map ι
    (Matrix.of fun i j : α ↦ S (ι (eV i).1) (mapEdgeFinset X ι (eE j))).det *
        star ((Matrix.of fun i j : α ↦
          S (ι (swapRootEquiv u v huv (eV i)).1) (mapEdgeFinset X ι (eE j))).det) =
      (-1 : ℂ) ^ (q.length - 1) * (-1 : ℂ) ^ walkDigonCount X q *
        (-omega2) ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) := by
  intro q
  rw [det_mul_star_tree_walkProd X S (fun x y ↦ -hermitianAdjSecond X x y)
    (fun _ _ hv ↦ hS.norm_eq_one hv) (fun _ _ hv ↦ hS.eq_zero_of_notMem hv)
    (fun _ _ _ he hadj ↦ isIncidenceS_mul_star_other X hS he hadj)
    hT ι hι huv eV eE, walkProd_neg_hermitianAdjSecond_eq X q, mul_assoc]

/-- Simplified algebraic form of `det_mul_star_isIncidenceS_tree`:
`(-1) ^ (m - 1) * (-1) ^ c * (-omega2) ^ (a - b) = -omega2 ^ (a - b)`. -/
theorem det_mul_star_isIncidenceS_tree_simplified (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {S : Matrix V X.underlyingGraph.edgeFinset ℂ} (hS : IsIncidenceS X S)
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree)
    (ι : T →g X.underlyingGraph) (hι : Function.Injective ι)
    {u v : W} (huv : u ≠ v) (eV : α ≃ {w : W // w ≠ v}) (eE : α ≃ T.edgeFinset) :
    let q := (treePath hT u v).1.map ι
    (Matrix.of fun i j : α ↦ S (ι (eV i).1) (mapEdgeFinset X ι (eE j))).det *
        star ((Matrix.of fun i j : α ↦
          S (ι (swapRootEquiv u v huv (eV i)).1) (mapEdgeFinset X ι (eE j))).det) =
      -omega2 ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) := by
  intro q
  rw [det_mul_star_isIncidenceS_tree X hS hT ι hι huv eV eE]
  have hsum := walkForwardCount_add_walkBackwardCount_add_walkDigonCount X q
  have hqpos : 0 < q.length := by
    by_contra h0
    have hl : q.length = 0 := by omega
    exact huv (hι (Walk.eq_of_length_eq_zero hl))
  have hneg1 : (-1 : ℂ) ^ (q.length - 1) = -((-1 : ℂ) ^ q.length) := by
    have hpow : (-1 : ℂ) ^ q.length = (-1 : ℂ) ^ (q.length - 1) * (-1 : ℂ) := by
      conv_lhs => rw [show q.length = (q.length - 1) + 1 by omega, pow_succ]
    rw [hpow]; ring
  have hneg_pow : (-omega2) ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) =
      (-1 : ℂ) ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) *
        omega2 ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) := by
    rw [show (-omega2 : ℂ) = (-1 : ℂ) * omega2 by ring, mul_zpow]
  rw [hneg1, hneg_pow]
  have hpow_even : (-1 : ℂ) ^ ((q.length : ℤ) + (walkDigonCount X q : ℤ) +
      ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ))) = 1 := by
    have hexp : (q.length : ℤ) + (walkDigonCount X q : ℤ) +
        ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) =
        2 * ((walkForwardCount X q : ℤ) + (walkDigonCount X q : ℤ)) := by omega
    rw [hexp, zpow_mul]
    norm_num
  calc -((-1 : ℂ) ^ q.length) * (-1 : ℂ) ^ walkDigonCount X q *
          ((-1 : ℂ) ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) *
            omega2 ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)))
      = -((-1 : ℂ) ^ ((q.length : ℤ) + (walkDigonCount X q : ℤ) +
            ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ))) *
          omega2 ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ))) := by
        rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
        simp only [zpow_natCast]
        ring
    _ = -omega2 ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) := by
        rw [hpow_even, one_mul]

/-- **Lemma 3.3 (repaired, arbitrary row bijections)** (lines 481–495): general form for arbitrary
`eV₁ : α ≃ {w : W // w ≠ v}` and `eV₂ : α ≃ {w : W // w ≠ u}`, introducing the relative
permutation sign `Equiv.Perm.sign (eV₁.trans ((swapRootEquiv u v huv).trans eV₂.symm))`. -/
theorem det_mul_star_isIncidenceS_tree_general (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {S : Matrix V X.underlyingGraph.edgeFinset ℂ} (hS : IsIncidenceS X S)
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree)
    (ι : T →g X.underlyingGraph) (hι : Function.Injective ι)
    {u v : W} (huv : u ≠ v)
    (eV₁ : α ≃ {w : W // w ≠ v}) (eV₂ : α ≃ {w : W // w ≠ u}) (eE : α ≃ T.edgeFinset) :
    let q := (treePath hT u v).1.map ι
    let σ : Equiv.Perm α := eV₁.trans ((swapRootEquiv u v huv).trans eV₂.symm)
    (Matrix.of fun i j : α ↦ S (ι (eV₁ i).1) (mapEdgeFinset X ι (eE j))).det *
        star ((Matrix.of fun i j : α ↦ S (ι (eV₂ i).1) (mapEdgeFinset X ι (eE j))).det) =
      (Equiv.Perm.sign σ : ℂ) *
        ((-1 : ℂ) ^ (q.length - 1) * (-1 : ℂ) ^ walkDigonCount X q *
          (-omega2) ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ))) := by
  intro q σ
  let M₂ : Matrix α α ℂ := Matrix.of fun i j ↦ S (ι (eV₂ i).1) (mapEdgeFinset X ι (eE j))
  have hsub : M₂.submatrix σ id = Matrix.of fun i j : α ↦
      S (ι (swapRootEquiv u v huv (eV₁ i)).1) (mapEdgeFinset X ι (eE j)) := by
    ext i j; simp [M₂, σ]
  have hdet := Matrix.det_permute σ M₂
  rw [hsub] at hdet
  have hsq : ((Equiv.Perm.sign σ : ℂ)) * ((Equiv.Perm.sign σ : ℂ)) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  have hstar_s : star (Equiv.Perm.sign σ : ℂ) = (Equiv.Perm.sign σ : ℂ) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  have hM₂ : star M₂.det = (Equiv.Perm.sign σ : ℂ) * star ((Matrix.of fun i j : α ↦
      S (ι (swapRootEquiv u v huv (eV₁ i)).1) (mapEdgeFinset X ι (eE j))).det) := by
    calc star M₂.det = star (((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign σ : ℂ)) * M₂.det) := by
            rw [hsq, one_mul]
      _ = (Equiv.Perm.sign σ : ℂ) * star ((Equiv.Perm.sign σ : ℂ) * M₂.det) := by
            rw [mul_assoc, star_mul', hstar_s]
      _ = _ := by rw [← hdet]
  change (Matrix.of fun i j : α ↦ S (ι (eV₁ i).1) (mapEdgeFinset X ι (eE j))).det *
      star M₂.det = _
  rw [hM₂, ← mul_assoc, mul_comm _ (Equiv.Perm.sign σ : ℂ), mul_assoc,
    det_mul_star_isIncidenceS_tree X hS hT ι hι huv eV₁ eE]

/-- **Lemma 3.4 (repaired, canonical aligned pair)** (lines 497–503): for any `Tmat` satisfying
`IsIncidenceT X Tmat`, any tree `T` embedded injectively in `X` via `ι`, and vertices `u ≠ v`,
the paired rootless-tree minor product `det T[T \ {v}, E(T)] * star (det T[T \ {u}, E(T)])`
aligned by `swapRootEquiv u v huv` equals `(-1) ^ (m - 1) * omega2 ^ (a - b)`, where `a` and `b`
count forward and backward arcs along the unique `u`-to-`v` path of length `m` in `T`. -/
theorem det_mul_star_isIncidenceT_tree (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {Tmat : Matrix V X.underlyingGraph.edgeFinset ℂ} (hTmat : IsIncidenceT X Tmat)
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree)
    (ι : T →g X.underlyingGraph) (hι : Function.Injective ι)
    {u v : W} (huv : u ≠ v) (eV : α ≃ {w : W // w ≠ v}) (eE : α ≃ T.edgeFinset) :
    let q := (treePath hT u v).1.map ι
    (Matrix.of fun i j : α ↦ Tmat (ι (eV i).1) (mapEdgeFinset X ι (eE j))).det *
        star ((Matrix.of fun i j : α ↦
          Tmat (ι (swapRootEquiv u v huv (eV i)).1) (mapEdgeFinset X ι (eE j))).det) =
      (-1 : ℂ) ^ (q.length - 1) *
        omega2 ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) := by
  intro q
  rw [det_mul_star_tree_walkProd X Tmat (fun x y ↦ hermitianAdjSecond X x y)
    (fun _ _ hv ↦ hTmat.norm_eq_one hv) (fun _ _ hv ↦ hTmat.eq_zero_of_notMem hv)
    (fun _ _ _ he hadj ↦ isIncidenceT_mul_star_other X hTmat he hadj)
    hT ι hι huv eV eE]
  have hwalk : X.underlyingGraph.walkProd (fun x y ↦ hermitianAdjSecond X x y) q =
      omega2 ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) := by
    have hw := walkWeight_omega2_eq X q
    simpa only [MixedGraph.walkWeight_def, hermitianAdjSecond_def] using hw
  rw [hwalk]

/-- **Lemma 3.4 (repaired, arbitrary row bijections)** (lines 497–503): general form for arbitrary
`eV₁ : α ≃ {w : W // w ≠ v}` and `eV₂ : α ≃ {w : W // w ≠ u}`, introducing the relative
permutation sign `Equiv.Perm.sign (eV₁.trans ((swapRootEquiv u v huv).trans eV₂.symm))`. -/
theorem det_mul_star_isIncidenceT_tree_general (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {Tmat : Matrix V X.underlyingGraph.edgeFinset ℂ} (hTmat : IsIncidenceT X Tmat)
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree)
    (ι : T →g X.underlyingGraph) (hι : Function.Injective ι)
    {u v : W} (huv : u ≠ v)
    (eV₁ : α ≃ {w : W // w ≠ v}) (eV₂ : α ≃ {w : W // w ≠ u}) (eE : α ≃ T.edgeFinset) :
    let q := (treePath hT u v).1.map ι
    let σ : Equiv.Perm α := eV₁.trans ((swapRootEquiv u v huv).trans eV₂.symm)
    (Matrix.of fun i j : α ↦ Tmat (ι (eV₁ i).1) (mapEdgeFinset X ι (eE j))).det *
        star ((Matrix.of fun i j : α ↦ Tmat (ι (eV₂ i).1) (mapEdgeFinset X ι (eE j))).det) =
      (Equiv.Perm.sign σ : ℂ) *
        ((-1 : ℂ) ^ (q.length - 1) *
          omega2 ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ))) := by
  intro q σ
  let M₂ : Matrix α α ℂ := Matrix.of fun i j ↦ Tmat (ι (eV₂ i).1) (mapEdgeFinset X ι (eE j))
  have hsub : M₂.submatrix σ id = Matrix.of fun i j : α ↦
      Tmat (ι (swapRootEquiv u v huv (eV₁ i)).1) (mapEdgeFinset X ι (eE j)) := by
    ext i j; simp [M₂, σ]
  have hdet := Matrix.det_permute σ M₂
  rw [hsub] at hdet
  have hsq : ((Equiv.Perm.sign σ : ℂ)) * ((Equiv.Perm.sign σ : ℂ)) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  have hstar_s : star (Equiv.Perm.sign σ : ℂ) = (Equiv.Perm.sign σ : ℂ) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  have hM₂ : star M₂.det = (Equiv.Perm.sign σ : ℂ) * star ((Matrix.of fun i j : α ↦
      Tmat (ι (swapRootEquiv u v huv (eV₁ i)).1) (mapEdgeFinset X ι (eE j))).det) := by
    calc star M₂.det = star (((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign σ : ℂ)) * M₂.det) := by
            rw [hsq, one_mul]
      _ = (Equiv.Perm.sign σ : ℂ) * star ((Equiv.Perm.sign σ : ℂ) * M₂.det) := by
            rw [mul_assoc, star_mul', hstar_s]
      _ = _ := by rw [← hdet]
  change (Matrix.of fun i j : α ↦ Tmat (ι (eV₁ i).1) (mapEdgeFinset X ι (eE j))).det *
      star M₂.det = _
  rw [hM₂, ← mul_assoc, mul_comm _ (Equiv.Perm.sign σ : ℂ), mul_assoc,
    det_mul_star_isIncidenceT_tree X hTmat hT ι hι huv eV₁ eE]

end Lemmas33And34

end Papers.arxiv_2207_07214
