module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ido Goorevitch, Ron Holzman, "Rainbow
   triangles in families of triangles", arXiv:2209.15493, https://arxiv.org/abs/2209.15493.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15493.DistinctUpper
public import Papers.arxiv_2209_15493.ExtremalFamily
public import Mathlib.Combinatorics.Graph.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the Extremal Family (Theorem 2.2)

Formalization of Section 2 (Theorem 2.2) of Goorevitch and Holzman, *Rainbow triangles in families
of triangles* (`arXiv:2209.15493`, `main.tex:171-259`), proving
that when `8 * |𝒯| = n^2`, we have `4 ∣ n` and `𝒯` is isomorphic to the extremal family
`extremalFamily n` (`IsExtremalFamily 𝒯`).

## Main declarations

* `Papers.arxiv_2209_15493.four_dvd_of_eight_mul_eq_sq`: arithmetic divisibility `4 ∣ n` from
  `8 * m = n^2`.
* `Papers.arxiv_2209_15493.equality_analysis`: saturation of equations (1)–(3) and `|A| = |B|`.
* `Papers.arxiv_2209_15493.step1_no_triangle_in_B`: Step 1 — no triangle in `𝒯` lies entirely
  inside `B`.
* `Papers.arxiv_2209_15493.inducedMultigraph`,
  `Papers.arxiv_2209_15493.edgeColor`,
  `Papers.arxiv_2209_15493.IsSimpleEdge`: the `A`-colored multigraph $\mathcal{T}^B$ on `B`.
* `Papers.arxiv_2209_15493.inducedMultigraph_triangleFree`,
  `Papers.arxiv_2209_15493.inducedMultigraph_path_three_ne_color`,
  `Papers.arxiv_2209_15493.inducedMultigraph_simple_of_same_color`,
  `Papers.arxiv_2209_15493.inducedMultigraph_regular`: Properties 1–4 of $\mathcal{T}^B$.
* `Papers.arxiv_2209_15493.isExtremalFamily_of_eight_mul_card_eq`,
  `Papers.arxiv_2209_15493.extremal_uniqueness`,
  `Papers.arxiv_2209_15493.isExtremalFamily_of_card_eq_sq_div_eight`,
  `Papers.arxiv_2209_15493.extremal_uniqueness_of_card_eq_sq_div_eight`: Theorem 2.2.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2209.15493`, Section 2):
* `main.tex:171, 180-185, 208`: `four_dvd_of_eight_mul_eq_sq`, `equality_analysis`.
* `main.tex:187-195` (Step 1): `step1_no_triangle_in_B`.
* `main.tex:206-218` & Figure 3 (`multigraph_extremal.png`): `inducedMultigraph`, `edgeColor`,
  `IsSimpleEdge`, and Properties 1–4.
* `main.tex:220-251` & Figure 4 (`proof_2_2_notations.png`): `step2_case_all_nonsimple`,
  `step2_no_simple_edge`, `isExtremalFamily_of_eight_mul_card_eq`, `extremal_uniqueness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_15493

open Finset

/-! ### Equality analysis -/

/-- If `8 * m = n ^ 2` in `ℕ`, then `4 ∣ n`. -/
theorem four_dvd_of_eight_mul_eq_sq {m n : ℕ} (h : 8 * m = n ^ 2) : 4 ∣ n := by
  have heven : ∀ x y : ℕ, 2 * y = x ^ 2 → 2 ∣ x := fun x y hxy ↦ by
    rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
    · exact Nat.dvd_of_mod_eq_zero h0
    · exfalso
      have hx : x = 2 * (x / 2) + 1 := by omega
      rw [hx] at hxy
      have hlin : 2 * y = 2 * (2 * (x / 2) ^ 2 + 2 * (x / 2)) + 1 := by linarith
      omega
  obtain ⟨k, rfl⟩ := heven n (4 * m) (by omega)
  obtain ⟨r, rfl⟩ := heven k m (by nlinarith)
  exact ⟨r, by ring⟩

/-- Equality saturation: when `8 * |𝒯| = |V|^2`, any maximum independent set `A` of `unionGraph 𝒯`
and its complementary cover `B` satisfy `|A| = |B|`, `2 * |A| = |V|`, and equality in the
incident-edge degree sum at every `b ∈ B`. -/
theorem equality_analysis {V : Type*} [Fintype V] [DecidableEq V] {𝒯 : Finset (Finset V)}
    {A B : Finset V} (h𝒯 : IsTriangleFamily 𝒯) (hfree : IsRainbowTriangleFree 𝒯)
    (hA : (unionGraph 𝒯).IsMaximumIndepSet A) (hAB : Disjoint A B)
    (hcov : ∀ x : V, x ∈ A ∨ x ∈ B) (hcard : 8 * 𝒯.card = (Fintype.card V) ^ 2) :
    A.card = B.card ∧ 2 * A.card = Fintype.card V ∧
      (∀ b ∈ B, (indepSetFor 𝒯 B b).card = A.card) ∧
      (∀ b ∈ B, ∑ e ∈ (edgesInB 𝒯 B).filter (fun e ↦ b ∈ e), betaDeg 𝒯 B e = A.card) := by
  have hsum :
      ∑ b ∈ B, ∑ e ∈ (edgesInB 𝒯 B).filter (fun e ↦ b ∈ e), betaDeg 𝒯 B e = 2 * 𝒯.card :=
    sum_sum_betaDeg_eq h𝒯 hA.isIndepSet hcov
  have hle_b : ∀ b ∈ B,
      ∑ e ∈ (edgesInB 𝒯 B).filter (fun e ↦ b ∈ e), betaDeg 𝒯 B e ≤ A.card :=
    fun b _ ↦ sum_betaDeg_le_card_A h𝒯 hfree hA B b
  have h2 : 2 * 𝒯.card ≤ B.card * A.card := two_mul_card_le_mul h𝒯 hfree hA hcov
  have hVcard : A.card + B.card = Fintype.card V := by
    have hunion : A ∪ B = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      exact hcov x
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hAB]
  have hAB_eq : A.card = B.card := by
    have hZ : ((A.card : ℤ) - B.card) ^ 2 ≤ 0 := by
      have h1 : (8 : ℤ) * 𝒯.card = (A.card + B.card) ^ 2 := by
        exact_mod_cast (hcard.trans (by rw [hVcard]))
      have h2' : (2 : ℤ) * 𝒯.card ≤ B.card * A.card := by exact_mod_cast h2
      nlinarith
    have h0 : ((A.card : ℤ) - B.card) ^ 2 = 0 := le_antisymm hZ (sq_nonneg _)
    have hdiff : (A.card : ℤ) - B.card = 0 := sq_eq_zero_iff.mp h0
    omega
  have h2A : 2 * A.card = Fintype.card V := by omega
  have hmul_eq : 2 * 𝒯.card = B.card * A.card := by nlinarith
  have hsum_eq :
      ∑ b ∈ B, ∑ e ∈ (edgesInB 𝒯 B).filter (fun e ↦ b ∈ e), betaDeg 𝒯 B e =
        ∑ _b ∈ B, A.card := by
    rw [hsum, hmul_eq, Finset.sum_const, smul_eq_mul]
  have hdeg_eq : ∀ b ∈ B,
      ∑ e ∈ (edgesInB 𝒯 B).filter (fun e ↦ b ∈ e), betaDeg 𝒯 B e = A.card :=
    (Finset.sum_eq_sum_iff_of_le (fun b hb ↦ hle_b b hb)).mp hsum_eq
  have hindep_eq : ∀ b ∈ B, (indepSetFor 𝒯 B b).card = A.card := by
    intro b hb
    rw [card_indepSetFor h𝒯 hfree B b]
    exact hdeg_eq b hb
  exact ⟨hAB_eq, h2A, hindep_eq, hdeg_eq⟩

/-! ### Step 1: No triangle lies entirely inside `B` -/

/-- Under degree saturation at every `b ∈ B`, no triangle `t ∈ 𝒯` lies entirely inside `B`. -/
theorem step1_no_triangle_in_B {V : Type*} [Finite V] [DecidableEq V] {𝒯 : Finset (Finset V)}
    {A B : Finset V} (h𝒯 : IsTriangleFamily 𝒯) (hfree : IsRainbowTriangleFree 𝒯)
    (hA : (unionGraph 𝒯).IsMaximumIndepSet A) (hcov : ∀ x : V, x ∈ A ∨ x ∈ B)
    (hsum : ∀ b ∈ B,
      ∑ e ∈ (edgesInB 𝒯 B).filter (fun e ↦ b ∈ e), betaDeg 𝒯 B e = A.card)
    {t : Finset V} (ht : t ∈ 𝒯) : ¬ (t ⊆ B) := by
  intro htB
  obtain ⟨e, he_beta, heB, het⟩ := betaEdge_eq_some_of_mem h𝒯 hA.isIndepSet hcov ht
  induction e using Sym2.ind with | _ u v =>
  rw [mk_mem_triangleEdgeSet_iff] at het
  rcases het with ⟨huv, hut, hvt⟩
  have hsub_uv : ({u, v} : Finset V) ⊆ t :=
    Finset.insert_subset hut (Finset.singleton_subset_iff.mpr hvt)
  have hdiff_pos : 0 < (t \ {u, v}).card := by
    have hcard_diff := Finset.card_sdiff_of_subset hsub_uv
    rw [(isTriangleFamily_iff 𝒯).mp h𝒯 t ht, Finset.card_pair huv] at hcard_diff
    omega
  obtain ⟨b, hb_diff⟩ := Finset.card_pos.mp hdiff_pos
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hb_diff
  rcases hb_diff with ⟨hbt, hbu, hbv⟩
  have hbB : b ∈ B := htB hbt
  have huB : u ∈ B := htB hut
  have hvB : v ∈ B := htB hvt
  have hb_not_e : b ∉ s(u, v) := by simp [Sym2.mem_iff, hbu, hbv]
  have hpick_t : pickedVertex 𝒯 B b t = none :=
    pickedVertex_eq_none_of_not_mem_betaEdge he_beta hb_not_e
  have hno_shared_bu : ∀ t' ∈ 𝒯, t' ≠ t → s(b, u) ∉ triangleEdgeSet t' := by
    intro t' ht' hne hmem
    have hbuB : s(b, u) ∈ edgesInB 𝒯 B :=
      mk_mem_edgesInB_iff.mpr ⟨hbB, huB, hbu, t, ht, hbt, hut⟩
    have hbut : s(b, u) ∈ triangleEdgeSet t :=
      mk_mem_triangleEdgeSet_iff.mpr ⟨hbu, hbt, hut⟩
    have hbeta' := betaEdge_eq_of_shared h𝒯 hfree ht ht' hne hbuB hbut hmem
    have heq : s(b, u) = s(u, v) := Option.some.inj (hbeta'.symm.trans he_beta)
    exact hb_not_e (heq ▸ Sym2.mem_mk_left b u)
  have hno_shared_bv : ∀ t' ∈ 𝒯, t' ≠ t → s(b, v) ∉ triangleEdgeSet t' := by
    intro t' ht' hne hmem
    have hbvB : s(b, v) ∈ edgesInB 𝒯 B :=
      mk_mem_edgesInB_iff.mpr ⟨hbB, hvB, hbv, t, ht, hbt, hvt⟩
    have hbvt : s(b, v) ∈ triangleEdgeSet t :=
      mk_mem_triangleEdgeSet_iff.mpr ⟨hbv, hbt, hvt⟩
    have hbeta' := betaEdge_eq_of_shared h𝒯 hfree ht ht' hne hbvB hbvt hmem
    have heq : s(b, v) = s(u, v) := Option.some.inj (hbeta'.symm.trans he_beta)
    exact hb_not_e (heq ▸ Sym2.mem_mk_left b v)
  have hv_not_mem : v ∉ indepSetFor 𝒯 B b := by
    intro hv_mem
    rw [mem_indepSetFor_iff] at hv_mem
    obtain ⟨t', ht', hpick'⟩ := hv_mem
    have hne : t' ≠ t := by
      rintro rfl
      rw [hpick_t] at hpick'
      cases hpick'
    obtain ⟨_, _, _, _, _, _, hbv_t'⟩ := pickedVertex_spec hpick'
    exact hno_shared_bv t' ht' hne hbv_t'
  have hindep_ins :
      (unionGraph 𝒯).IsIndepSet ((insert v (indepSetFor 𝒯 B b) : Finset V) : Set V) := by
    have hindep := isIndepSet_indepSetFor h𝒯 hfree B b
    have hno_adj : ∀ v' ∈ indepSetFor 𝒯 B b, v ≠ v' → ¬ (unionGraph 𝒯).Adj v v' := by
      intro v' hv' hvne hadj
      rw [mem_indepSetFor_iff] at hv'
      obtain ⟨t', ht', hpick'⟩ := hv'
      have hnt_t' : t' ≠ t := by
        rintro rfl
        rw [hpick_t] at hpick'
        cases hpick'
      obtain ⟨_, _, _, _, hv'_t', hv'b, hbv'_t'⟩ := pickedVertex_spec hpick'
      have hb_t' : b ∈ t' := (mk_mem_triangleEdgeSet_iff.mp hbv'_t').2.1
      rw [unionGraph_adj] at hadj
      obtain ⟨_, t'', ht'', hv_t'', hv'_t''⟩ := hadj
      have hv'u : v' ≠ u := by
        rintro rfl
        exact hno_shared_bu t' ht' hnt_t' hbv'_t'
      have ht_eq : t = {b, u, v} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · exact Finset.insert_subset hbt
            (Finset.insert_subset hut (Finset.singleton_subset_iff.mpr hvt))
        · have hcard3 : ({b, u, v} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair huv]
            simp [hbu, hbv]
          rw [(isTriangleFamily_iff 𝒯).mp h𝒯 t ht, hcard3]
      have hnt_t'' : t'' ≠ t := by
        rintro rfl
        rw [ht_eq] at hv'_t''
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv'_t''
        rcases hv'_t'' with rfl | rfl | rfl
        · exact hv'b rfl
        · exact hv'u rfl
        · exact hvne rfl
      have hnt'_t'' : t'' ≠ t' := by
        rintro rfl
        have hbv_t' : s(b, v) ∈ triangleEdgeSet t'' :=
          mk_mem_triangleEdgeSet_iff.mpr ⟨hbv, hb_t', hv_t''⟩
        exact hno_shared_bv t'' ht'' hnt_t' hbv_t'
      rw [isRainbowTriangleFree_iff, hasRainbowTriangle_def] at hfree
      exact hfree
        ⟨b, v, v', hbv, hv'b.symm, hvne, t, ht, t', ht', t'', ht'',
          hnt_t'.symm, hnt_t''.symm, hnt'_t''.symm, hbt, hvt, hb_t', hv'_t', hv_t'', hv'_t''⟩
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · exact absurd rfl hxy
      · exact hno_adj y hy hxy
    · rcases hy with rfl | hy
      · exact fun h ↦ hno_adj x hx hxy.symm h.symm
      · exact hindep hx hy hxy
  have hle_max := hA.maximum (insert v (indepSetFor 𝒯 B b)) hindep_ins
  rw [Finset.card_insert_of_notMem hv_not_mem, card_indepSetFor h𝒯 hfree B b, hsum b hbB] at hle_max
  omega

/-! ### Step 2: The colored multigraph $\mathcal{T}^B$ and Properties 1–4 -/

private lemma card_inter_A_and_B_of_not_subset {V : Type*} [DecidableEq V]
    {𝒯 : Finset (Finset V)} {A B : Finset V}
    (h𝒯 : IsTriangleFamily 𝒯) (hA : (unionGraph 𝒯).IsIndepSet (A : Set V))
    (hAB : Disjoint A B) (hcov : ∀ x : V, x ∈ A ∨ x ∈ B)
    (hnoB : ∀ t ∈ 𝒯, ¬ (t ⊆ B)) {t : Finset V} (ht : t ∈ 𝒯) :
    (t ∩ A).card = 1 ∧ (t ∩ B).card = 2 := by
  have hcard3 := (isTriangleFamily_iff 𝒯).mp h𝒯 t ht
  have hle1 := (card_inter_le_one_and_two_le_card_sdiff hA ht hcard3).1
  have hne_sub : ∃ a ∈ t, a ∉ B := by
    by_contra! hsub
    exact hnoB t ht hsub
  obtain ⟨a, hat, haB⟩ := hne_sub
  have haA : a ∈ A := (hcov a).resolve_right haB
  have hpos : 0 < (t ∩ A).card := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨hat, haA⟩⟩
  have hA1 : (t ∩ A).card = 1 := by omega
  have hpart : t ∩ B = t \ A := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun ⟨hxt, hxB⟩ ↦ ⟨hxt, fun hxA ↦ Finset.disjoint_left.mp hAB hxA hxB⟩,
      fun ⟨hxt, hxA⟩ ↦ ⟨hxt, (hcov x).resolve_left hxA⟩⟩
  have hsdiff := Finset.card_sdiff_add_card_inter t A
  rw [hcard3, hA1, ← hpart] at hsdiff
  exact ⟨hA1, by omega⟩

/-- The colored multigraph $\mathcal{T}^B$ induced by `𝒯` on `B`, where each triangle `t ∈ 𝒯`
is an edge linking its two vertices in `B`. -/
def inducedMultigraph {V : Type*} (𝒯 : Finset (Finset V)) (A B : Finset V)
    (h𝒯 : IsTriangleFamily 𝒯) (hA : (unionGraph 𝒯).IsIndepSet (A : Set V))
    (hAB : Disjoint A B) (hcov : ∀ x : V, x ∈ A ∨ x ∈ B)
    (hnoB : ∀ t ∈ 𝒯, ¬ (t ⊆ B)) : Graph V (Finset V) where
  vertexSet := (B : Set V)
  IsLink t x y := t ∈ 𝒯 ∧ x ∈ B ∧ y ∈ B ∧ x ≠ y ∧ x ∈ t ∧ y ∈ t
  edgeSet := (𝒯 : Set (Finset V))
  isLink_symm := fun _ _ ↦
    ⟨fun _ _ h ↦ ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1.symm, h.2.2.2.2.2, h.2.2.2.2.1⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    classical
    intro t x y v w h1 h2
    have hB2 := (card_inter_A_and_B_of_not_subset h𝒯 hA hAB hcov hnoB h1.1).2
    have hsub : ({v, w} : Finset V) ⊆ t ∩ B :=
      Finset.insert_subset (Finset.mem_inter.mpr ⟨h2.2.2.2.2.1, h2.2.1⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨h2.2.2.2.2.2, h2.2.2.1⟩))
    have hcard_vw : ({v, w} : Finset V).card = 2 := Finset.card_pair h2.2.2.2.1
    have heq : ({v, w} : Finset V) = t ∩ B :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_vw, hB2])
    have hx_mem : x ∈ ({v, w} : Finset V) := heq ▸ Finset.mem_inter.mpr ⟨h1.2.2.2.2.1, h1.2.1⟩
    simpa [Finset.mem_insert, Finset.mem_singleton] using hx_mem
  edge_mem_iff_exists_isLink := by
    classical
    intro t
    constructor
    · intro ht
      have hB2 := (card_inter_A_and_B_of_not_subset h𝒯 hA hAB hcov hnoB ht).2
      have hlt : 1 < (t ∩ B).card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hlt
      rw [Finset.mem_inter] at hx hy
      exact ⟨x, y, ht, hx.2, hy.2, hxy, hx.1, hy.1⟩
    · rintro ⟨_, _, h⟩
      exact h.1
  left_mem_of_isLink := fun _ _ _ h ↦ h.2.1

@[simp]
theorem vertexSet_inducedMultigraph {V : Type*} {𝒯 : Finset (Finset V)} {A B : Finset V}
    (h𝒯 : IsTriangleFamily 𝒯) (hA : (unionGraph 𝒯).IsIndepSet (A : Set V))
    (hAB : Disjoint A B) (hcov : ∀ x : V, x ∈ A ∨ x ∈ B) (hnoB : ∀ t ∈ 𝒯, ¬ (t ⊆ B)) :
    (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB).vertexSet = (B : Set V) := by
  unfold inducedMultigraph; rfl

@[simp]
theorem edgeSet_inducedMultigraph {V : Type*} {𝒯 : Finset (Finset V)} {A B : Finset V}
    (h𝒯 : IsTriangleFamily 𝒯) (hA : (unionGraph 𝒯).IsIndepSet (A : Set V))
    (hAB : Disjoint A B) (hcov : ∀ x : V, x ∈ A ∨ x ∈ B) (hnoB : ∀ t ∈ 𝒯, ¬ (t ⊆ B)) :
    (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB).edgeSet = (𝒯 : Set (Finset V)) := by
  unfold inducedMultigraph; rfl

@[simp]
theorem isLink_inducedMultigraph {V : Type*} {𝒯 : Finset (Finset V)} {A B : Finset V}
    (h𝒯 : IsTriangleFamily 𝒯) (hA : (unionGraph 𝒯).IsIndepSet (A : Set V))
    (hAB : Disjoint A B) (hcov : ∀ x : V, x ∈ A ∨ x ∈ B) (hnoB : ∀ t ∈ 𝒯, ¬ (t ⊆ B))
    {t : Finset V} {x y : V} :
    (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB).IsLink t x y ↔
      t ∈ 𝒯 ∧ x ∈ B ∧ y ∈ B ∧ x ≠ y ∧ x ∈ t ∧ y ∈ t := by
  unfold inducedMultigraph; rfl

/-- Incidence characterization in `inducedMultigraph`: triangle `t` is incident to `b` iff
`t ∈ 𝒯`, `b ∈ B`, and `b ∈ t`. -/
theorem inc_inducedMultigraph_iff {V : Type*} {𝒯 : Finset (Finset V)} {A B : Finset V}
    (h𝒯 : IsTriangleFamily 𝒯) (hA : (unionGraph 𝒯).IsIndepSet (A : Set V))
    (hAB : Disjoint A B) (hcov : ∀ x : V, x ∈ A ∨ x ∈ B) (hnoB : ∀ t ∈ 𝒯, ¬ (t ⊆ B))
    {t : Finset V} {b : V} :
    (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB).Inc t b ↔ t ∈ 𝒯 ∧ b ∈ B ∧ b ∈ t := by
  classical
  constructor
  · rintro ⟨y, hy⟩
    rw [isLink_inducedMultigraph] at hy
    exact ⟨hy.1, hy.2.1, hy.2.2.2.2.1⟩
  · rintro ⟨ht, hbB, hbt⟩
    have hB2 := (card_inter_A_and_B_of_not_subset h𝒯 hA hAB hcov hnoB ht).2
    have hmem : b ∈ t ∩ B := Finset.mem_inter.mpr ⟨hbt, hbB⟩
    have hpos : 0 < ((t ∩ B).erase b).card := by
      rw [Finset.card_erase_of_mem hmem, hB2]
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_erase, Finset.mem_inter] at hy
    refine ⟨y, (isLink_inducedMultigraph h𝒯 hA hAB hcov hnoB).mpr
      ⟨ht, hbB, hy.2.2, hy.1.symm, hbt, hy.2.1⟩⟩

/-- The `A`-color assigned to a triangle `t`, picking its vertex in `A` (`none` if `t ∩ A = ∅`). -/
noncomputable def edgeColor {V : Type*} (A t : Finset V) : Option V := by
  classical
  exact if h : ∃ a ∈ A, a ∈ t then some (Classical.choose h) else none

/-- If `edgeColor A t = some a`, then `a ∈ A` and `a ∈ t`. -/
theorem edgeColor_mem_of_eq_some {V : Type*} {A t : Finset V} {a : V}
    (h : edgeColor A t = some a) : a ∈ A ∧ a ∈ t := by
  classical
  unfold edgeColor at h
  by_cases hex : ∃ a ∈ A, a ∈ t
  · simp only [hex, ↓reduceDIte, Option.some.injEq] at h
    subst h
    exact Classical.choose_spec hex
  · simp only [hex, ↓reduceDIte] at h
    cases h

/-- When no triangle in `𝒯` lies inside `B`, every `t ∈ 𝒯` receives a color `some a` with
`a ∈ A` and `a ∈ t`. -/
theorem exists_edgeColor_of_mem {V : Type*} {𝒯 : Finset (Finset V)} {A B : Finset V}
    (h𝒯 : IsTriangleFamily 𝒯) (hA : (unionGraph 𝒯).IsIndepSet (A : Set V))
    (hAB : Disjoint A B) (hcov : ∀ x : V, x ∈ A ∨ x ∈ B) (hnoB : ∀ t ∈ 𝒯, ¬ (t ⊆ B))
    {t : Finset V} (ht : t ∈ 𝒯) :
    ∃ a ∈ A, edgeColor A t = some a ∧ a ∈ t := by
  classical
  have hA1 := (card_inter_A_and_B_of_not_subset h𝒯 hA hAB hcov hnoB ht).1
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (t ∩ A).card)
  rw [Finset.mem_inter] at ha
  have hex : ∃ x ∈ A, x ∈ t := ⟨a, ha.2, ha.1⟩
  unfold edgeColor
  simp only [hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  exact ⟨_, hspec.1, rfl, hspec.2⟩

private lemma eq_of_isLink_of_edgeColor_eq {V : Type*} {𝒯 : Finset (Finset V)}
    {A B : Finset V} (h𝒯 : IsTriangleFamily 𝒯) (hA : (unionGraph 𝒯).IsIndepSet (A : Set V))
    (hAB : Disjoint A B) (hcov : ∀ x : V, x ∈ A ∨ x ∈ B) (hnoB : ∀ t ∈ 𝒯, ¬ (t ⊆ B))
    {t₁ t₂ : Finset V} {x y : V}
    (h1 : (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB).IsLink t₁ x y)
    (h2 : (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB).IsLink t₂ x y)
    (hc : edgeColor A t₁ = edgeColor A t₂) : t₁ = t₂ := by
  classical
  rw [isLink_inducedMultigraph] at h1 h2
  obtain ⟨a, haA, hca1, hat1⟩ := exists_edgeColor_of_mem h𝒯 hA hAB hcov hnoB h1.1
  have hca2 : edgeColor A t₂ = some a := hc.symm.trans hca1
  have hat2 := (edgeColor_mem_of_eq_some hca2).2
  have hax : a ≠ x := fun h ↦ Finset.disjoint_left.mp hAB haA (h ▸ h1.2.1)
  have hay : a ≠ y := fun h ↦ Finset.disjoint_left.mp hAB haA (h ▸ h1.2.2.1)
  have hcard3 : ({a, x, y} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h1.2.2.2.1]
    simp [hax, hay]
  have ht1 : ({a, x, y} : Finset V) = t₁ :=
    Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hat1
        (Finset.insert_subset h1.2.2.2.2.1 (Finset.singleton_subset_iff.mpr h1.2.2.2.2.2)))
      (by rw [hcard3, (isTriangleFamily_iff 𝒯).mp h𝒯 t₁ h1.1])
  have ht2 : ({a, x, y} : Finset V) = t₂ :=
    Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hat2
        (Finset.insert_subset h2.2.2.2.2.1 (Finset.singleton_subset_iff.mpr h2.2.2.2.2.2)))
      (by rw [hcard3, (isTriangleFamily_iff 𝒯).mp h𝒯 t₂ h2.1])
  exact ht1.symm.trans ht2

/-- An edge `e ∈ E(G)` in a multigraph `G` is *simple* if it has no distinct parallel edge. -/
def IsSimpleEdge {V E : Type*} (G : Graph V E) (e : E) : Prop :=
  e ∈ G.edgeSet ∧ ∀ e' ∈ G.edgeSet, (∀ x y, G.IsLink e' x y ↔ G.IsLink e x y) → e' = e

theorem isSimpleEdge_def {V E : Type*} (G : Graph V E) (e : E) :
    IsSimpleEdge G e =
      (e ∈ G.edgeSet ∧ ∀ e' ∈ G.edgeSet, (∀ x y, G.IsLink e' x y ↔ G.IsLink e x y) → e' = e) := by
  unfold IsSimpleEdge; rfl

@[simp]
theorem isSimpleEdge_iff {V E : Type*} (G : Graph V E) (e : E) :
    IsSimpleEdge G e ↔
      e ∈ G.edgeSet ∧ ∀ e' ∈ G.edgeSet, (∀ x y, G.IsLink e' x y ↔ G.IsLink e x y) → e' = e :=
  Iff.rfl

/-- When `𝒯` is rainbow-triangle-free and no triangle lies inside `B`, `inducedMultigraph` is
triangle-free. -/
theorem inducedMultigraph_triangleFree {V : Type*} {𝒯 : Finset (Finset V)} {A B : Finset V}
    (h𝒯 : IsTriangleFamily 𝒯) (hfree : IsRainbowTriangleFree 𝒯)
    (hA : (unionGraph 𝒯).IsIndepSet (A : Set V)) (hAB : Disjoint A B)
    (hcov : ∀ x : V, x ∈ A ∨ x ∈ B) (hnoB : ∀ t ∈ 𝒯, ¬ (t ⊆ B)) {x y z : V}
    (hxy : (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB).Adj x y)
    (hxz : (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB).Adj x z)
    (hyz : (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB).Adj y z) : False := by
  classical
  obtain ⟨t₁, hl1⟩ := hxy
  obtain ⟨t₂, hl2⟩ := hxz
  obtain ⟨t₃, hl3⟩ := hyz
  rw [isLink_inducedMultigraph] at hl1 hl2 hl3
  have hcard_xyz : ({x, y, z} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hl3.2.2.2.1]
    simp [hl1.2.2.2.1, hl2.2.2.2.1]
  have hne12 : t₁ ≠ t₂ := by
    rintro rfl
    have hB2 := (card_inter_A_and_B_of_not_subset h𝒯 hA hAB hcov hnoB hl1.1).2
    have hsub : ({x, y, z} : Finset V) ⊆ t₁ ∩ B :=
      Finset.insert_subset (Finset.mem_inter.mpr ⟨hl1.2.2.2.2.1, hl1.2.1⟩)
        (Finset.insert_subset (Finset.mem_inter.mpr ⟨hl1.2.2.2.2.2, hl1.2.2.1⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hl2.2.2.2.2.2, hl2.2.2.1⟩)))
    have hle := Finset.card_le_card hsub
    omega
  have hne13 : t₁ ≠ t₃ := by
    rintro rfl
    have hB2 := (card_inter_A_and_B_of_not_subset h𝒯 hA hAB hcov hnoB hl1.1).2
    have hsub : ({x, y, z} : Finset V) ⊆ t₁ ∩ B :=
      Finset.insert_subset (Finset.mem_inter.mpr ⟨hl1.2.2.2.2.1, hl1.2.1⟩)
        (Finset.insert_subset (Finset.mem_inter.mpr ⟨hl1.2.2.2.2.2, hl1.2.2.1⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hl3.2.2.2.2.2, hl3.2.2.1⟩)))
    have hle := Finset.card_le_card hsub
    omega
  have hne23 : t₂ ≠ t₃ := by
    rintro rfl
    have hB2 := (card_inter_A_and_B_of_not_subset h𝒯 hA hAB hcov hnoB hl2.1).2
    have hsub : ({x, y, z} : Finset V) ⊆ t₂ ∩ B :=
      Finset.insert_subset (Finset.mem_inter.mpr ⟨hl2.2.2.2.2.1, hl2.2.1⟩)
        (Finset.insert_subset (Finset.mem_inter.mpr ⟨hl3.2.2.2.2.1, hl3.2.1⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hl2.2.2.2.2.2, hl2.2.2.1⟩)))
    have hle := Finset.card_le_card hsub
    omega
  rw [isRainbowTriangleFree_iff, hasRainbowTriangle_def] at hfree
  exact hfree
    ⟨x, y, z, hl1.2.2.2.1, hl2.2.2.2.1, hl3.2.2.2.1,
      t₁, hl1.1, t₂, hl2.1, t₃, hl3.1, hne12, hne13, hne23,
      hl1.2.2.2.2.1, hl1.2.2.2.2.2, hl2.2.2.2.2.1, hl2.2.2.2.2.2, hl3.2.2.2.2.1, hl3.2.2.2.2.2⟩

/-- Along a 3-edge path `t₁, t₂, t₃` in `inducedMultigraph`, the end edges `t₁` and `t₃` have
distinct colors. -/
theorem inducedMultigraph_path_three_ne_color {V : Type*} {𝒯 : Finset (Finset V)}
    {A B : Finset V} (h𝒯 : IsTriangleFamily 𝒯) (hfree : IsRainbowTriangleFree 𝒯)
    (hA : (unionGraph 𝒯).IsIndepSet (A : Set V)) (hAB : Disjoint A B)
    (hcov : ∀ x : V, x ∈ A ∨ x ∈ B) (hnoB : ∀ t ∈ 𝒯, ¬ (t ⊆ B))
    {t₁ t₂ t₃ : Finset V} {u v v' w : V}
    (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃)
    (hl1 : (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB).IsLink t₁ u v)
    (hl2 : (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB).IsLink t₂ v v')
    (hl3 : (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB).IsLink t₃ v' w) :
    edgeColor A t₁ ≠ edgeColor A t₃ := by
  intro hcol
  rw [isLink_inducedMultigraph] at hl1 hl2 hl3
  obtain ⟨a, haA, hca1, hat1⟩ := exists_edgeColor_of_mem h𝒯 hA hAB hcov hnoB hl1.1
  have hca3 : edgeColor A t₃ = some a := hcol.symm.trans hca1
  have hat3 := (edgeColor_mem_of_eq_some hca3).2
  have hav : a ≠ v := fun h ↦ Finset.disjoint_left.mp hAB haA (h ▸ hl2.2.1)
  have hav' : a ≠ v' := fun h ↦ Finset.disjoint_left.mp hAB haA (h ▸ hl2.2.2.1)
  rw [isRainbowTriangleFree_iff, hasRainbowTriangle_def] at hfree
  exact hfree
    ⟨a, v, v', hav, hav', hl2.2.2.2.1,
      t₁, hl1.1, t₃, hl3.1, t₂, hl2.1, h13, h12, h23.symm,
      hat1, hl1.2.2.2.2.2, hat3, hl3.2.2.2.2.1, hl2.2.2.2.2.1, hl2.2.2.2.2.2⟩

/-- Two distinct incident edges of the same color in `inducedMultigraph` must both be simple. -/
theorem inducedMultigraph_simple_of_same_color {V : Type*} {𝒯 : Finset (Finset V)}
    {A B : Finset V} (h𝒯 : IsTriangleFamily 𝒯) (hfree : IsRainbowTriangleFree 𝒯)
    (hA : (unionGraph 𝒯).IsIndepSet (A : Set V)) (hAB : Disjoint A B)
    (hcov : ∀ x : V, x ∈ A ∨ x ∈ B) (hnoB : ∀ t ∈ 𝒯, ¬ (t ⊆ B))
    {t₁ t₂ : Finset V} {b : V} (hne : t₁ ≠ t₂)
    (hi1 : (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB).Inc t₁ b)
    (hi2 : (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB).Inc t₂ b)
    (hc : edgeColor A t₁ = edgeColor A t₂) :
    IsSimpleEdge (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB) t₁ ∧
      IsSimpleEdge (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB) t₂ := by
  have hfirst : ∀ {s₁ s₂ : Finset V}, s₁ ≠ s₂ →
      (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB).Inc s₁ b →
      (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB).Inc s₂ b →
      edgeColor A s₁ = edgeColor A s₂ →
      IsSimpleEdge (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB) s₁ := by
    intro s₁ s₂ hsne hsi1 hsi2 hsc
    refine ⟨hsi1.edge_mem, ?_⟩
    intro s₁' hs₁' hpar
    by_contra hs_ne
    obtain ⟨v₁, hl1⟩ := hsi1
    obtain ⟨v₂, hl2⟩ := hsi2
    have hl1' : (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB).IsLink s₁' b v₁ :=
      (hpar b v₁).mpr hl1
    have hv12 : v₁ ≠ v₂ := by
      rintro rfl
      exact hsne (eq_of_isLink_of_edgeColor_eq h𝒯 hA hAB hcov hnoB hl1 hl2 hsc)
    have hs1'_2 : s₁' ≠ s₂ := by
      rintro rfl
      exact hv12 (hl1'.right_unique hl2)
    rw [isLink_inducedMultigraph] at hl1 hl2 hl1'
    obtain ⟨a, haA, hca1, has1⟩ := exists_edgeColor_of_mem h𝒯 hA hAB hcov hnoB hl1.1
    have hca2 : edgeColor A s₂ = some a := hsc.symm.trans hca1
    have has2 := (edgeColor_mem_of_eq_some hca2).2
    have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hAB haA (h ▸ hl1.2.1)
    have hav1 : a ≠ v₁ := fun h ↦ Finset.disjoint_left.mp hAB haA (h ▸ hl1.2.2.1)
    rw [isRainbowTriangleFree_iff, hasRainbowTriangle_def] at hfree
    exact hfree
      ⟨a, b, v₁, hab, hav1, hl1.2.2.2.1,
        s₂, hl2.1, s₁, hl1.1, s₁', hl1'.1, hsne.symm, hs1'_2.symm, Ne.symm hs_ne,
        has2, hl2.2.2.2.2.1, has1, hl1.2.2.2.2.2, hl1'.2.2.2.2.1, hl1'.2.2.2.2.2⟩
  exact ⟨hfirst hne hi1 hi2 hc, hfirst hne.symm hi2 hi1 hc.symm⟩

/-- Under degree saturation, `inducedMultigraph` is `|A|`-regular on `B`. -/
theorem inducedMultigraph_regular {V : Type*} [DecidableEq V] {𝒯 : Finset (Finset V)}
    {A B : Finset V} (h𝒯 : IsTriangleFamily 𝒯) (hA : (unionGraph 𝒯).IsIndepSet (A : Set V))
    (hAB : Disjoint A B) (hcov : ∀ x : V, x ∈ A ∨ x ∈ B) (hnoB : ∀ t ∈ 𝒯, ¬ (t ⊆ B))
    (hsum : ∀ b ∈ B,
      ∑ e ∈ (edgesInB 𝒯 B).filter (fun e ↦ b ∈ e), betaDeg 𝒯 B e = A.card)
    {b : V} (hb : b ∈ B) :
    (𝒯.filter (fun t ↦ b ∈ t)).card = A.card := by
  have hmem_iff : ∀ t ∈ 𝒯, ∀ e : Sym2 V,
      betaEdge 𝒯 B t = some e → (b ∈ t ↔ b ∈ e) := by
    intro t ht e hbeta
    obtain ⟨_, heB, het⟩ := betaEdge_mem_edgesInB hbeta
    induction e using Sym2.ind with | _ u v =>
    rw [mk_mem_edgesInB_iff] at heB
    rw [mk_mem_triangleEdgeSet_iff] at het
    have hB2 := (card_inter_A_and_B_of_not_subset h𝒯 hA hAB hcov hnoB ht).2
    have hsub : ({u, v} : Finset V) ⊆ t ∩ B :=
      Finset.insert_subset (Finset.mem_inter.mpr ⟨het.2.1, heB.1⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨het.2.2, heB.2.1⟩))
    have heq : ({u, v} : Finset V) = t ∩ B :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair het.1, hB2])
    have hb_inter : b ∈ t ↔ b ∈ t ∩ B := by simp [Finset.mem_inter, hb]
    rw [hb_inter, ← heq]
    simp [Sym2.mem_iff]
  let Eb : Finset (Sym2 V) := (edgesInB 𝒯 B).filter (fun e ↦ b ∈ e)
  have hfilt_eq :
      𝒯.filter (fun t ↦ b ∈ t) =
        Eb.biUnion (fun e ↦ 𝒯.filter (fun t ↦ betaEdge 𝒯 B t = some e)) := by
    ext t
    simp only [Eb, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨ht, hbt⟩
      obtain ⟨e, hbeta, heB, _⟩ := betaEdge_eq_some_of_mem h𝒯 hA hcov ht
      exact ⟨e, ⟨heB, (hmem_iff t ht e hbeta).mp hbt⟩, ht, hbeta⟩
    · rintro ⟨e, ⟨_, hbe⟩, ht, hbeta⟩
      exact ⟨ht, (hmem_iff t ht e hbeta).mpr hbe⟩
  have hcard_eq : (𝒯.filter (fun t ↦ b ∈ t)).card = ∑ e ∈ Eb, betaDeg 𝒯 B e := by
    rw [hfilt_eq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [betaDeg_eq_card_filter]
    · intro e₁ _ e₂ _ he₁₂
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      rw [Finset.mem_filter] at ht₁ ht₂
      exact he₁₂ (Option.some.inj (ht₁.2.symm.trans ht₂.2))
  rw [hcard_eq]
  exact hsum b hb

/-! ### Step 2: Case A (all edges non-simple) and Case B (some simple edge) -/

/-- Color-incidence bijection in Case A: when no edge is simple, every vertex `b ∈ B` is incident
to a unique edge of each color `a ∈ A`. -/
private lemma exists_unique_inc_of_color_of_all_nonsimple {V : Type*} [DecidableEq V]
    {𝒯 : Finset (Finset V)} {A B : Finset V} (h𝒯 : IsTriangleFamily 𝒯)
    (hfree : IsRainbowTriangleFree 𝒯) (hA : (unionGraph 𝒯).IsIndepSet (A : Set V))
    (hAB : Disjoint A B) (hcov : ∀ x : V, x ∈ A ∨ x ∈ B) (hnoB : ∀ t ∈ 𝒯, ¬ (t ⊆ B))
    (hreg : ∀ b ∈ B, (𝒯.filter (fun t ↦ b ∈ t)).card = A.card)
    (hnonSimple : ∀ t ∈ 𝒯, ¬ IsSimpleEdge (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB) t)
    {b a : V} (hb : b ∈ B) (ha : a ∈ A) :
    ∃ t ∈ 𝒯, b ∈ t ∧ edgeColor A t = some a := by
  let G := inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB
  let Ib : Finset (Finset V) := 𝒯.filter (fun t ↦ b ∈ t)
  let cols : Finset V := Ib.biUnion (fun t ↦ (edgeColor A t).toFinset)
  have hsub : cols ⊆ A := by
    intro c hc
    rw [Finset.mem_biUnion] at hc
    obtain ⟨t, _, hct⟩ := hc
    rw [Option.mem_toFinset, Option.mem_def] at hct
    exact (edgeColor_mem_of_eq_some hct).1
  have hcard_cols : cols.card = Ib.card := by
    rw [Finset.card_biUnion]
    · calc ∑ t ∈ Ib, (edgeColor A t).toFinset.card
          = ∑ _t ∈ Ib, 1 := by
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            obtain ⟨c, _, hct, _⟩ :=
              exists_edgeColor_of_mem h𝒯 hA hAB hcov hnoB (Finset.mem_filter.mp ht).1
            simp [hct]
        _ = Ib.card := by simp
    · intro t₁ ht₁ t₂ ht₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      rw [Option.mem_toFinset, Option.mem_def] at hc₁ hc₂
      have ht1_mem := (Finset.mem_filter.mp ht₁).1
      have hinc1 : G.Inc t₁ b :=
        (inc_inducedMultigraph_iff h𝒯 hA hAB hcov hnoB).mpr
          ⟨ht1_mem, hb, (Finset.mem_filter.mp ht₁).2⟩
      have hinc2 : G.Inc t₂ b :=
        (inc_inducedMultigraph_iff h𝒯 hA hAB hcov hnoB).mpr
          ⟨(Finset.mem_filter.mp ht₂).1, hb, (Finset.mem_filter.mp ht₂).2⟩
      have hsimp :=
        (inducedMultigraph_simple_of_same_color h𝒯 hfree hA hAB hcov hnoB hne hinc1 hinc2
          (hc₁.trans hc₂.symm)).1
      exact hnonSimple t₁ ht1_mem hsimp
  have hcols_eq : cols = A :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_cols, hreg b hb])
  have ha_cols : a ∈ cols := hcols_eq ▸ ha
  rw [Finset.mem_biUnion] at ha_cols
  obtain ⟨t, htIb, hat⟩ := ha_cols
  rw [Finset.mem_filter] at htIb
  rw [Option.mem_toFinset, Option.mem_def] at hat
  exact ⟨t, htIb.1, htIb.2, hat⟩

/-- If every edge of `inducedMultigraph` is non-simple, then `𝒯` is an extremal family. -/
theorem step2_case_all_nonsimple {V : Type*} [DecidableEq V]
    {𝒯 : Finset (Finset V)} {A B : Finset V} (h𝒯 : IsTriangleFamily 𝒯)
    (hfree : IsRainbowTriangleFree 𝒯) (hA : (unionGraph 𝒯).IsIndepSet (A : Set V))
    (hAB : Disjoint A B) (hcov : ∀ x : V, x ∈ A ∨ x ∈ B) (hABcard : A.card = B.card)
    (hnoB : ∀ t ∈ 𝒯, ¬ (t ⊆ B))
    (hreg : ∀ b ∈ B, (𝒯.filter (fun t ↦ b ∈ t)).card = A.card)
    (hnonSimple : ∀ t ∈ 𝒯, ¬ IsSimpleEdge (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB) t) :
    IsExtremalFamily 𝒯 := by
  let G := inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB
  let M : Finset (Finset V) := 𝒯.image (fun t ↦ t ∩ B)
  have hM2 : ∀ p ∈ M, p.card = 2 ∧ p ⊆ B := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
    exact ⟨(card_inter_A_and_B_of_not_subset h𝒯 hA hAB hcov hnoB ht).2,
      Finset.inter_subset_right⟩
  have hBcov : ∀ b ∈ B, ∃ p ∈ M, b ∈ p := by
    intro b hb
    have hpos : 0 < (𝒯.filter (fun t ↦ b ∈ t)).card := by
      rw [hreg b hb, hABcard]
      exact Finset.card_pos.mpr ⟨b, hb⟩
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at ht
    exact ⟨t ∩ B, Finset.mem_image_of_mem _ ht.1, Finset.mem_inter.mpr ⟨ht.2, hb⟩⟩
  have hMdisj : (M : Set (Finset V)).Pairwise Disjoint := by
    intro p₁ hp₁ p₂ hp₂ hpne
    rcases Finset.mem_image.mp hp₁ with ⟨t₁, ht₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨t₂, ht₂, rfl⟩
    by_contra hnot_disj
    rw [Finset.not_disjoint_iff] at hnot_disj
    obtain ⟨b, hb1, hb2⟩ := hnot_disj
    rw [Finset.mem_inter] at hb1 hb2
    have hinc1 : G.Inc t₁ b :=
      (inc_inducedMultigraph_iff h𝒯 hA hAB hcov hnoB).mpr ⟨ht₁, hb1.2, hb1.1⟩
    have hinc2 : G.Inc t₂ b :=
      (inc_inducedMultigraph_iff h𝒯 hA hAB hcov hnoB).mpr ⟨ht₂, hb2.2, hb2.1⟩
    obtain ⟨u, hlu⟩ := hinc1
    obtain ⟨v', hlv'⟩ := hinc2
    have hlu_link : G.IsLink t₁ u b := hlu.symm
    have hlv'_link : G.IsLink t₂ b v' := hlv'
    have hne12 : t₁ ≠ t₂ := fun h ↦ hpne (congrArg (fun t ↦ t ∩ B) h)
    obtain ⟨a₁, ha₁A, hca₁, _⟩ := exists_edgeColor_of_mem h𝒯 hA hAB hcov hnoB ht₁
    obtain ⟨a₂, ha₂A, hca₂, _⟩ := exists_edgeColor_of_mem h𝒯 hA hAB hcov hnoB ht₂
    have ha12 : a₁ ≠ a₂ := by
      rintro rfl
      have hsimp :=
        (inducedMultigraph_simple_of_same_color h𝒯 hfree hA hAB hcov hnoB hne12
          hlu.inc_left hlv'.inc_left (hca₁.trans hca₂.symm)).1
      exact hnonSimple t₁ ht₁ hsimp
    obtain ⟨t₃, ht₃, hv't₃, hca₃⟩ :=
      exists_unique_inc_of_color_of_all_nonsimple h𝒯 hfree hA hAB hcov hnoB hreg hnonSimple
        (hlv'.right_mem) ha₁A
    have hinc3 : G.Inc t₃ v' :=
      (inc_inducedMultigraph_iff h𝒯 hA hAB hcov hnoB).mpr ⟨ht₃, hlv'.right_mem, hv't₃⟩
    obtain ⟨w, hlw⟩ := hinc3
    have hu_not_v' : u ≠ v' := by
      intro huv'
      subst huv'
      have hB2_1 := (card_inter_A_and_B_of_not_subset h𝒯 hA hAB hcov hnoB ht₁).2
      have hB2_2 := (card_inter_A_and_B_of_not_subset h𝒯 hA hAB hcov hnoB ht₂).2
      rw [isLink_inducedMultigraph] at hlu_link hlv'_link
      have hsub1 : ({u, b} : Finset V) = t₁ ∩ B :=
        Finset.eq_of_subset_of_card_le
          (Finset.insert_subset (Finset.mem_inter.mpr ⟨hlu_link.2.2.2.2.1, hlu_link.2.1⟩)
            (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hb1.1, hb1.2⟩)))
          (by rw [Finset.card_pair hlu_link.2.2.2.1, hB2_1])
      have hsub2 : ({b, u} : Finset V) = t₂ ∩ B :=
        Finset.eq_of_subset_of_card_le
          (Finset.insert_subset (Finset.mem_inter.mpr ⟨hb2.1, hb2.2⟩)
            (Finset.singleton_subset_iff.mpr
              (Finset.mem_inter.mpr ⟨hlv'_link.2.2.2.2.2, hlv'_link.2.2.1⟩)))
          (by rw [Finset.card_pair hlv'_link.2.2.2.1, hB2_2])
      exact hpne (hsub1.symm.trans (by rw [Finset.pair_comm]; exact hsub2))
    have hne13 : t₁ ≠ t₃ := by
      rintro rfl
      rw [isLink_inducedMultigraph] at hlu_link hlw
      have hB2 := (card_inter_A_and_B_of_not_subset h𝒯 hA hAB hcov hnoB ht₁).2
      have hsub : ({u, b} : Finset V) = t₁ ∩ B :=
        Finset.eq_of_subset_of_card_le
          (Finset.insert_subset (Finset.mem_inter.mpr ⟨hlu_link.2.2.2.2.1, hlu_link.2.1⟩)
            (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hb1.1, hb1.2⟩)))
          (by rw [Finset.card_pair hlu_link.2.2.2.1, hB2])
      have hv'mem : v' ∈ ({u, b} : Finset V) := hsub ▸ Finset.mem_inter.mpr ⟨hv't₃, hlw.2.1⟩
      rcases Finset.mem_insert.mp hv'mem with hvu | hvb
      · exact hu_not_v' hvu.symm
      · have hv'ne : b ≠ v' := ((isLink_inducedMultigraph h𝒯 hA hAB hcov hnoB).mp hlv').2.2.2.1
        exact hv'ne (Finset.mem_singleton.mp hvb).symm
    have hne23 : t₂ ≠ t₃ := by
      rintro rfl
      have heq : some a₁ = some a₂ := hca₃.symm.trans hca₂
      exact ha12 (Option.some.inj heq)
    have hcol := inducedMultigraph_path_three_ne_color h𝒯 hfree hA hAB hcov hnoB
      hne12 hne13 hne23 hlu_link hlv'_link hlw
    exact hcol (hca₁.trans hca₃.symm)
  have hmem : ∀ t : Finset V, t ∈ 𝒯 ↔ ∃ a ∈ A, ∃ p ∈ M, ∀ x, x ∈ t ↔ x = a ∨ x ∈ p := by
    intro t
    constructor
    · intro ht
      obtain ⟨a, haA, _, hat⟩ := exists_edgeColor_of_mem h𝒯 hA hAB hcov hnoB ht
      refine ⟨a, haA, t ∩ B, Finset.mem_image_of_mem _ ht, fun x ↦ ?_⟩
      constructor
      · intro hxt
        rcases hcov x with hxA | hxB
        · left
          have hA1 := (card_inter_A_and_B_of_not_subset h𝒯 hA hAB hcov hnoB ht).1
          exact Finset.card_le_one.mp hA1.le x (Finset.mem_inter.mpr ⟨hxt, hxA⟩)
            a (Finset.mem_inter.mpr ⟨hat, haA⟩)
        · right; exact Finset.mem_inter.mpr ⟨hxt, hxB⟩
      · rintro (rfl | hx)
        · exact hat
        · exact (Finset.mem_inter.mp hx).1
    · rintro ⟨a, haA, p, hpM, htx⟩
      obtain ⟨p2, hpB⟩ := hM2 p hpM
      obtain ⟨b, hbp⟩ := Finset.card_pos.mp (by omega : 0 < p.card)
      have hbB : b ∈ B := hpB hbp
      obtain ⟨t₁, ht₁, hbt₁, hca₁⟩ :=
        exists_unique_inc_of_color_of_all_nonsimple h𝒯 hfree hA hAB hcov hnoB hreg hnonSimple
          hbB haA
      have hat₁ := (edgeColor_mem_of_eq_some hca₁).2
      have hp₁_mem : t₁ ∩ B ∈ M := Finset.mem_image_of_mem _ ht₁
      have hb_inter : b ∈ t₁ ∩ B := Finset.mem_inter.mpr ⟨hbt₁, hbB⟩
      have hp_eq : t₁ ∩ B = p := by
        by_contra hne
        exact Finset.disjoint_left.mp (hMdisj hp₁_mem hpM hne) hb_inter hbp
      have ht_eq : t = t₁ := by
        ext x
        rw [htx x, ← hp_eq]
        constructor
        · rintro (rfl | hx)
          · exact hat₁
          · exact (Finset.mem_inter.mp hx).1
        · intro hxt₁
          rcases hcov x with hxA | hxB
          · left
            have hA1 := (card_inter_A_and_B_of_not_subset h𝒯 hA hAB hcov hnoB ht₁).1
            exact Finset.card_le_one.mp hA1.le x (Finset.mem_inter.mpr ⟨hxt₁, hxA⟩)
              a (Finset.mem_inter.mpr ⟨hat₁, haA⟩)
          · right; exact Finset.mem_inter.mpr ⟨hxt₁, hxB⟩
      exact ht_eq ▸ ht₁
  rw [isExtremalFamily_def]
  exact ⟨A, B, M, hAB, hcov, hABcard, hM2, hMdisj, hBcov, hmem⟩

private lemma exists_nonsimple_inc_of_simple_inc {V : Type*} [DecidableEq V]
    {𝒯 : Finset (Finset V)} {A B : Finset V} (h𝒯 : IsTriangleFamily 𝒯)
    (hA : (unionGraph 𝒯).IsIndepSet (A : Set V)) (hAB : Disjoint A B)
    (hcov : ∀ x : V, x ∈ A ∨ x ∈ B) (hABcard : A.card = B.card)
    (hnoB : ∀ t ∈ 𝒯, ¬ (t ⊆ B))
    (hreg : ∀ b ∈ B, (𝒯.filter (fun t ↦ b ∈ t)).card = A.card)
    {e : Finset V} (he_simp : IsSimpleEdge (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB) e)
    {v : V} (hvB : v ∈ B) (Nv : Finset (Finset V))
    (hNv : ∀ t, t ∈ Nv ↔
      t ∈ 𝒯 ∧ v ∈ t ∧ t ≠ e ∧ ¬ IsSimpleEdge (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB) t) :
    0 < Nv.card := by
  classical
  let G := inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB
  let Iv := 𝒯.filter (fun t ↦ v ∈ t)
  by_contra hk0
  have hNv_empty : Nv = ∅ := Finset.card_eq_zero.mp (by omega)
  have hall_simp : ∀ t ∈ Iv, IsSimpleEdge G t := by
    intro t ht
    by_cases hte : t = e
    · exact hte ▸ he_simp
    · by_contra hns
      have ht_mem := (Finset.mem_filter.mp ht).1
      have hvt := (Finset.mem_filter.mp ht).2
      have htNv : t ∈ Nv := (hNv t).mpr ⟨ht_mem, hvt, hte, hns⟩
      rw [hNv_empty] at htNv
      exact Finset.notMem_empty t htNv
  let nbr : Finset V → V := fun t ↦ if h : G.Inc t v then h.other else v
  have hmap : Iv.image nbr ⊆ B.erase v := by
    intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨t, ht, rfl⟩ := hw
    have hinc : G.Inc t v := (inc_inducedMultigraph_iff h𝒯 hA hAB hcov hnoB).mpr
      ⟨(Finset.mem_filter.mp ht).1, hvB, (Finset.mem_filter.mp ht).2⟩
    have hlink' := (isLink_inducedMultigraph h𝒯 hA hAB hcov hnoB).mp hinc.isLink_other
    simp only [nbr, hinc, ↓reduceDIte]
    exact Finset.mem_erase.mpr ⟨hlink'.2.2.2.1.symm, hlink'.2.2.1⟩
  have hinj : Set.InjOn nbr (Iv : Set (Finset V)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hinc1 : G.Inc t₁ v := (inc_inducedMultigraph_iff h𝒯 hA hAB hcov hnoB).mpr
      ⟨(Finset.mem_filter.mp ht₁).1, hvB, (Finset.mem_filter.mp ht₁).2⟩
    have hinc2 : G.Inc t₂ v := (inc_inducedMultigraph_iff h𝒯 hA hAB hcov hnoB).mpr
      ⟨(Finset.mem_filter.mp ht₂).1, hvB, (Finset.mem_filter.mp ht₂).2⟩
    have hlink1 := hinc1.isLink_other
    have hlink2 := hinc2.isLink_other
    have hoth : hinc1.other = hinc2.other := by simpa [nbr, hinc1, hinc2] using heq
    rw [← hoth] at hlink2
    exact (hall_simp t₁ ht₁).2 t₂ (Finset.mem_filter.mp ht₂).1
      (fun x y ↦ hlink2.isLink_iff.trans hlink1.isLink_iff.symm) |>.symm
  have hcard_le := Finset.card_le_card hmap
  rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hvB, hreg v hvB, ← hABcard]
    at hcard_le
  have hB_pos : 0 < B.card := Finset.card_pos.mpr ⟨v, hvB⟩
  omega

private lemma card_simple_add_one_le_side_neighbors {V : Type*}
    {𝒯 : Finset (Finset V)} {A B : Finset V} (h𝒯 : IsTriangleFamily 𝒯)
    (hA : (unionGraph 𝒯).IsIndepSet (A : Set V)) (hAB : Disjoint A B)
    (hcov : ∀ x : V, x ∈ A ∨ x ∈ B) (hnoB : ∀ t ∈ 𝒯, ¬ (t ⊆ B))
    {e : Finset V} {v : V} (hvB : v ∈ B)
    (Sv Nv : Finset (Finset V)) (Uv : Finset V)
    (hSv : ∀ t, t ∈ Sv ↔
      t ∈ 𝒯 ∧ v ∈ t ∧ t ≠ e ∧ IsSimpleEdge (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB) t)
    (hNv : ∀ t, t ∈ Nv ↔
      t ∈ 𝒯 ∧ v ∈ t ∧ t ≠ e ∧ ¬ IsSimpleEdge (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB) t)
    (hUv : ∀ w, w ∈ Uv ↔
      w ∈ B ∧ ∃ t ∈ 𝒯, t ≠ e ∧ (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB).IsLink t v w)
    (hk_pos : 0 < Nv.card) :
    Sv.card + 1 ≤ Uv.card := by
  classical
  let G := inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB
  let nbr : Finset V → V := fun t ↦ if h : G.Inc t v then h.other else v
  have hsub : Sv.image nbr ⊆ Uv := by
    intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨t, ht, rfl⟩ := hw
    obtain ⟨ht_mem, hvt, hne, _⟩ := (hSv t).mp ht
    have hinc : G.Inc t v :=
      (inc_inducedMultigraph_iff h𝒯 hA hAB hcov hnoB).mpr ⟨ht_mem, hvB, hvt⟩
    simp only [nbr, hinc, ↓reduceDIte]
    exact (hUv _).mpr ⟨hinc.isLink_other.right_mem, t, ht_mem, hne, hinc.isLink_other⟩
  have hinj : Set.InjOn nbr (Sv : Set (Finset V)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe] at ht₁ ht₂
    obtain ⟨ht₁_mem, hvt₁, _, hsimp₁⟩ := (hSv t₁).mp ht₁
    obtain ⟨ht₂_mem, hvt₂, _, _⟩ := (hSv t₂).mp ht₂
    have hinc1 : G.Inc t₁ v :=
      (inc_inducedMultigraph_iff h𝒯 hA hAB hcov hnoB).mpr ⟨ht₁_mem, hvB, hvt₁⟩
    have hinc2 : G.Inc t₂ v :=
      (inc_inducedMultigraph_iff h𝒯 hA hAB hcov hnoB).mpr ⟨ht₂_mem, hvB, hvt₂⟩
    have hlink1 := hinc1.isLink_other
    have hlink2 := hinc2.isLink_other
    have hoth : hinc1.other = hinc2.other := by simpa [nbr, hinc1, hinc2] using heq
    rw [← hoth] at hlink2
    exact hsimp₁.2 t₂ ht₂_mem
      (fun x y ↦ hlink2.isLink_iff.trans hlink1.isLink_iff.symm) |>.symm
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp hk_pos
  obtain ⟨ht₀_mem, hvt₀, hne₀, hns₀⟩ := (hNv t₀).mp ht₀
  have hinc0 : G.Inc t₀ v :=
    (inc_inducedMultigraph_iff h𝒯 hA hAB hcov hnoB).mpr ⟨ht₀_mem, hvB, hvt₀⟩
  let w₀ := hinc0.other
  have hw₀_Uv : w₀ ∈ Uv :=
    (hUv w₀).mpr ⟨hinc0.isLink_other.right_mem, t₀, ht₀_mem, hne₀, hinc0.isLink_other⟩
  have hw₀_not : w₀ ∉ Sv.image nbr := by
    intro hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨t, ht, heq⟩ := hmem
    obtain ⟨ht_mem, hvt, _, hsimp⟩ := (hSv t).mp ht
    have hinc : G.Inc t v :=
      (inc_inducedMultigraph_iff h𝒯 hA hAB hcov hnoB).mpr ⟨ht_mem, hvB, hvt⟩
    have hoth : hinc.other = w₀ := by simpa [nbr, hinc] using heq
    have hlink : G.IsLink t v w₀ := hoth ▸ hinc.isLink_other
    have ht_eq : t₀ = t := hsimp.2 t₀ ht₀_mem
      (fun x y ↦ hinc0.isLink_other.isLink_iff.trans hlink.isLink_iff.symm)
    exact hns₀ (ht_eq ▸ hsimp)
  have hcard_ins := Finset.card_le_card (Finset.insert_subset hw₀_Uv hsub)
  rw [Finset.card_insert_of_notMem hw₀_not, Finset.card_image_of_injOn hinj] at hcard_ins
  exact hcard_ins

private lemma card_color_set_of_nonsimple {V : Type*} [DecidableEq V]
    {𝒯 : Finset (Finset V)} {A B : Finset V} (h𝒯 : IsTriangleFamily 𝒯)
    (hfree : IsRainbowTriangleFree 𝒯) (hA : (unionGraph 𝒯).IsIndepSet (A : Set V))
    (hAB : Disjoint A B) (hcov : ∀ x : V, x ∈ A ∨ x ∈ B) (hnoB : ∀ t ∈ 𝒯, ¬ (t ⊆ B))
    {e : Finset V} {v : V} (hvB : v ∈ B) (Nv : Finset (Finset V))
    (hNv : ∀ t, t ∈ Nv ↔
      t ∈ 𝒯 ∧ v ∈ t ∧ t ≠ e ∧ ¬ IsSimpleEdge (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB) t) :
    Nv.biUnion (fun t ↦ (edgeColor A t).toFinset) ⊆ A ∧
      (Nv.biUnion (fun t ↦ (edgeColor A t).toFinset)).card = Nv.card := by
  classical
  refine ⟨?_, ?_⟩
  · intro c hc
    rw [Finset.mem_biUnion] at hc
    obtain ⟨t, _, hct⟩ := hc
    rw [Option.mem_toFinset, Option.mem_def] at hct
    exact (edgeColor_mem_of_eq_some hct).1
  · rw [Finset.card_biUnion]
    · calc ∑ t ∈ Nv, (edgeColor A t).toFinset.card
          = ∑ _t ∈ Nv, 1 := by
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            obtain ⟨c, _, hct, _⟩ := exists_edgeColor_of_mem h𝒯 hA hAB hcov hnoB ((hNv t).mp ht).1
            simp [hct]
        _ = Nv.card := by simp
    · intro t₁ ht₁ t₂ ht₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      rw [Option.mem_toFinset, Option.mem_def] at hc₁ hc₂
      rw [Finset.mem_coe] at ht₁ ht₂
      obtain ⟨ht₁_mem, hvt₁, _, hns₁⟩ := (hNv t₁).mp ht₁
      obtain ⟨ht₂_mem, hvt₂, _, _⟩ := (hNv t₂).mp ht₂
      have hinc1 : (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB).Inc t₁ v :=
        (inc_inducedMultigraph_iff h𝒯 hA hAB hcov hnoB).mpr ⟨ht₁_mem, hvB, hvt₁⟩
      have hinc2 : (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB).Inc t₂ v :=
        (inc_inducedMultigraph_iff h𝒯 hA hAB hcov hnoB).mpr ⟨ht₂_mem, hvB, hvt₂⟩
      exact hns₁ (inducedMultigraph_simple_of_same_color h𝒯 hfree hA hAB hcov hnoB hne
        hinc1 hinc2 (hc₁.trans hc₂.symm)).1

/-- `inducedMultigraph` cannot contain a simple edge under degree saturation. -/
theorem step2_no_simple_edge {V : Type*} [DecidableEq V] {𝒯 : Finset (Finset V)}
    {A B : Finset V} (h𝒯 : IsTriangleFamily 𝒯) (hfree : IsRainbowTriangleFree 𝒯)
    (hA : (unionGraph 𝒯).IsIndepSet (A : Set V)) (hAB : Disjoint A B)
    (hcov : ∀ x : V, x ∈ A ∨ x ∈ B) (hABcard : A.card = B.card)
    (hnoB : ∀ t ∈ 𝒯, ¬ (t ⊆ B))
    (hreg : ∀ b ∈ B, (𝒯.filter (fun t ↦ b ∈ t)).card = A.card)
    {e : Finset V} (he_simp : IsSimpleEdge (inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB) e) :
    False := by
  classical
  let G := inducedMultigraph 𝒯 A B h𝒯 hA hAB hcov hnoB
  obtain ⟨v, v', he_link⟩ := G.exists_isLink_of_mem_edgeSet he_simp.1
  have hvB : v ∈ B := he_link.left_mem
  have hv'B : v' ∈ B := he_link.right_mem
  have he_spec := (isLink_inducedMultigraph h𝒯 hA hAB hcov hnoB).mp he_link
  have hvv' : v ≠ v' := he_spec.2.2.2.1
  let Iv := 𝒯.filter (fun t ↦ v ∈ t)
  let Iv' := 𝒯.filter (fun t ↦ v' ∈ t)
  let Sv := Iv.filter (fun t ↦ t ≠ e ∧ IsSimpleEdge G t)
  let Nv := Iv.filter (fun t ↦ t ≠ e ∧ ¬ IsSimpleEdge G t)
  let Sv' := Iv'.filter (fun t ↦ t ≠ e ∧ IsSimpleEdge G t)
  let Nv' := Iv'.filter (fun t ↦ t ≠ e ∧ ¬ IsSimpleEdge G t)
  have hSv_spec : ∀ t, t ∈ Sv ↔ t ∈ 𝒯 ∧ v ∈ t ∧ t ≠ e ∧ IsSimpleEdge G t := fun t ↦ by
    simp only [Sv, Iv, Finset.mem_filter]; tauto
  have hNv_spec : ∀ t, t ∈ Nv ↔ t ∈ 𝒯 ∧ v ∈ t ∧ t ≠ e ∧ ¬ IsSimpleEdge G t := fun t ↦ by
    simp only [Nv, Iv, Finset.mem_filter]; tauto
  have hSv'_spec : ∀ t, t ∈ Sv' ↔ t ∈ 𝒯 ∧ v' ∈ t ∧ t ≠ e ∧ IsSimpleEdge G t := fun t ↦ by
    simp only [Sv', Iv', Finset.mem_filter]; tauto
  have hNv'_spec : ∀ t, t ∈ Nv' ↔ t ∈ 𝒯 ∧ v' ∈ t ∧ t ≠ e ∧ ¬ IsSimpleEdge G t := fun t ↦ by
    simp only [Nv', Iv', Finset.mem_filter]; tauto
  have he_Iv : e ∈ Iv := Finset.mem_filter.mpr ⟨he_simp.1, he_spec.2.2.2.2.1⟩
  have he_Iv' : e ∈ Iv' := Finset.mem_filter.mpr ⟨he_simp.1, he_spec.2.2.2.2.2⟩
  have hpart_v : Nv.card + Sv.card + 1 = A.card := by
    have hsplit1 : Iv.erase e = Sv ∪ Nv := by
      ext t
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Sv, Nv]
      tauto
    have hdisj : Disjoint Sv Nv := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rw [Finset.mem_filter] at ht1 ht2
      exact ht2.2.2 ht1.2.2
    have hcard_erase := Finset.card_erase_add_one he_Iv
    rw [hsplit1, Finset.card_union_of_disjoint hdisj, hreg v hvB] at hcard_erase
    omega
  have hpart_v' : Nv'.card + Sv'.card + 1 = A.card := by
    have hsplit1 : Iv'.erase e = Sv' ∪ Nv' := by
      ext t
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Sv', Nv']
      tauto
    have hdisj : Disjoint Sv' Nv' := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rw [Finset.mem_filter] at ht1 ht2
      exact ht2.2.2 ht1.2.2
    have hcard_erase := Finset.card_erase_add_one he_Iv'
    rw [hsplit1, Finset.card_union_of_disjoint hdisj, hreg v' hv'B] at hcard_erase
    omega
  have hk_pos : 0 < Nv.card :=
    exists_nonsimple_inc_of_simple_inc h𝒯 hA hAB hcov hABcard hnoB hreg he_simp hvB Nv hNv_spec
  have hk'_pos : 0 < Nv'.card :=
    exists_nonsimple_inc_of_simple_inc h𝒯 hA hAB hcov hABcard hnoB hreg he_simp hv'B
      Nv' hNv'_spec
  let Uv := B.filter (fun w ↦ ∃ t ∈ 𝒯, t ≠ e ∧ G.IsLink t v w)
  let Uv' := B.filter (fun w ↦ ∃ t ∈ 𝒯, t ≠ e ∧ G.IsLink t v' w)
  have hUv_spec : ∀ w, w ∈ Uv ↔ w ∈ B ∧ ∃ t ∈ 𝒯, t ≠ e ∧ G.IsLink t v w := fun w ↦ by
    simp only [Uv, Finset.mem_filter]
  have hUv'_spec : ∀ w, w ∈ Uv' ↔ w ∈ B ∧ ∃ t ∈ 𝒯, t ≠ e ∧ G.IsLink t v' w := fun w ↦ by
    simp only [Uv', Finset.mem_filter]
  have hUv_card : Sv.card + 1 ≤ Uv.card :=
    card_simple_add_one_le_side_neighbors h𝒯 hA hAB hcov hnoB hvB Sv Nv Uv
      hSv_spec hNv_spec hUv_spec hk_pos
  have hUv'_card : Sv'.card + 1 ≤ Uv'.card :=
    card_simple_add_one_le_side_neighbors h𝒯 hA hAB hcov hnoB hv'B Sv' Nv' Uv'
      hSv'_spec hNv'_spec hUv'_spec hk'_pos
  have hdisj_U : Disjoint Uv Uv' := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [Finset.mem_filter] at hw1 hw2
    obtain ⟨t₁, _, _, hl1⟩ := hw1.2
    obtain ⟨t₂, _, _, hl2⟩ := hw2.2
    exact inducedMultigraph_triangleFree h𝒯 hfree hA hAB hcov hnoB
      he_link.adj hl1.adj hl2.adj
  have hv_not_Uv : v ∉ Uv := by
    intro hw
    rw [Finset.mem_filter] at hw
    obtain ⟨t, _, _, hl⟩ := hw.2
    exact ((isLink_inducedMultigraph h𝒯 hA hAB hcov hnoB).mp hl).2.2.2.1 rfl
  have hv'_not_Uv : v' ∉ Uv := by
    intro hw
    rw [Finset.mem_filter] at hw
    obtain ⟨t, ht, hne, hl⟩ := hw.2
    exact hne (he_simp.2 t ht (fun x y ↦ hl.isLink_iff.trans he_link.isLink_iff.symm))
  have hv_not_Uv' : v ∉ Uv' := by
    intro hw
    rw [Finset.mem_filter] at hw
    obtain ⟨t, ht, hne, hl⟩ := hw.2
    exact hne (he_simp.2 t ht (fun x y ↦ hl.symm.isLink_iff.trans he_link.isLink_iff.symm))
  have hv'_not_Uv' : v' ∉ Uv' := by
    intro hw
    rw [Finset.mem_filter] at hw
    obtain ⟨t, _, _, hl⟩ := hw.2
    exact ((isLink_inducedMultigraph h𝒯 hA hAB hcov hnoB).mp hl).2.2.2.1 rfl
  have hl_bound : Sv.card + Sv'.card + 4 ≤ A.card := by
    have hsub : Uv ∪ Uv' ∪ {v, v'} ⊆ B := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (hx | hx) | (rfl | rfl)
      · exact (Finset.mem_filter.mp hx).1
      · exact (Finset.mem_filter.mp hx).1
      · exact hvB
      · exact hv'B
    have hdisj_pair : Disjoint (Uv ∪ Uv') {v, v'} := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_union] at hx1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx1 with hx1 | hx1 <;> rcases hx2 with rfl | rfl
      · exact hv_not_Uv hx1
      · exact hv'_not_Uv hx1
      · exact hv_not_Uv' hx1
      · exact hv'_not_Uv' hx1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_pair, Finset.card_union_of_disjoint hdisj_U,
      Finset.card_pair hvv', ← hABcard] at hle
    omega
  let Cv := Nv.biUnion (fun t ↦ (edgeColor A t).toFinset)
  let Cv' := Nv'.biUnion (fun t ↦ (edgeColor A t).toFinset)
  obtain ⟨hCv_sub, hCv_card⟩ :=
    card_color_set_of_nonsimple h𝒯 hfree hA hAB hcov hnoB hvB Nv hNv_spec
  obtain ⟨hCv'_sub, hCv'_card⟩ :=
    card_color_set_of_nonsimple h𝒯 hfree hA hAB hcov hnoB hv'B Nv' hNv'_spec
  have hdisj_C : Disjoint Cv Cv' := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    rw [Finset.mem_biUnion] at hc1 hc2
    obtain ⟨t₁, ht₁, hc1'⟩ := hc1
    obtain ⟨t₃, ht₃, hc3'⟩ := hc2
    rw [Option.mem_toFinset, Option.mem_def] at hc1' hc3'
    obtain ⟨ht₁_mem, hvt₁, hne₁, _⟩ := (hNv_spec t₁).mp ht₁
    obtain ⟨ht₃_mem, hv't₃, hne₃, _⟩ := (hNv'_spec t₃).mp ht₃
    have hinc1 : G.Inc t₁ v :=
      (inc_inducedMultigraph_iff h𝒯 hA hAB hcov hnoB).mpr ⟨ht₁_mem, hvB, hvt₁⟩
    have hinc3 : G.Inc t₃ v' :=
      (inc_inducedMultigraph_iff h𝒯 hA hAB hcov hnoB).mpr ⟨ht₃_mem, hv'B, hv't₃⟩
    obtain ⟨u, hl1⟩ := hinc1
    obtain ⟨w, hl3⟩ := hinc3
    have h13 : t₁ ≠ t₃ := by
      rintro rfl
      have hl_both : G.IsLink t₁ v v' :=
        (isLink_inducedMultigraph h𝒯 hA hAB hcov hnoB).mpr
          ⟨ht₁_mem, hvB, hv'B, hvv', hvt₁, hv't₃⟩
      exact hne₁ (he_simp.2 t₁ ht₁_mem
        (fun x y ↦ hl_both.isLink_iff.trans he_link.isLink_iff.symm))
    have hcol := inducedMultigraph_path_three_ne_color h𝒯 hfree hA hAB hcov hnoB
      hne₁ h13 hne₃.symm hl1.symm he_link hl3
    exact hcol (hc1'.trans hc3'.symm)
  have hk_bound : Nv.card + Nv'.card ≤ A.card := by
    have hle := Finset.card_le_card (Finset.union_subset hCv_sub hCv'_sub)
    rw [Finset.card_union_of_disjoint hdisj_C, hCv_card, hCv'_card] at hle
    exact hle
  omega

/-! ### Main uniqueness theorems -/

/-- Structural uniqueness: every rainbow-triangle-free family `𝒯` of distinct triangles on `n`
vertices with `8 * |𝒯| = n^2` satisfies `IsExtremalFamily 𝒯`. -/
theorem isExtremalFamily_of_eight_mul_card_eq {V : Type*} [Fintype V] {𝒯 : Finset (Finset V)}
    (h𝒯 : IsTriangleFamily 𝒯) (hfree : IsRainbowTriangleFree 𝒯)
    (hcard : 8 * 𝒯.card = (Fintype.card V) ^ 2) : IsExtremalFamily 𝒯 := by
  classical
  obtain ⟨A, hA⟩ := (unionGraph 𝒯).maximumIndepSet_exists
  let B : Finset V := Finset.univ \ A
  have hAB : Disjoint A B := disjoint_sdiff_self_right
  have hcov : ∀ x : V, x ∈ A ∨ x ∈ B := fun x ↦ by
    by_cases hx : x ∈ A
    · exact Or.inl hx
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
  obtain ⟨hABcard, _, _, hsum⟩ := equality_analysis h𝒯 hfree hA hAB hcov hcard
  have hnoB : ∀ t ∈ 𝒯, ¬ (t ⊆ B) :=
    fun t ht ↦ step1_no_triangle_in_B h𝒯 hfree hA hcov hsum ht
  have hreg : ∀ b ∈ B, (𝒯.filter (fun t ↦ b ∈ t)).card = A.card :=
    fun b hb ↦ inducedMultigraph_regular h𝒯 hA.isIndepSet hAB hcov hnoB hsum hb
  have hnonSimple :
      ∀ t ∈ 𝒯, ¬ IsSimpleEdge (inducedMultigraph 𝒯 A B h𝒯 hA.isIndepSet hAB hcov hnoB) t := by
    intro t _ ht_simp
    exact step2_no_simple_edge h𝒯 hfree hA.isIndepSet hAB hcov hABcard hnoB hreg ht_simp
  exact step2_case_all_nonsimple h𝒯 hfree hA.isIndepSet hAB hcov hABcard hnoB hreg hnonSimple

/-- Isomorphism uniqueness: if `4 ∣ n` and `𝒯` is a rainbow-triangle-free family of `n^2 / 8`
distinct triangles on `n` vertices, then `𝒯` is isomorphic to `extremalFamily n`. -/
theorem extremal_uniqueness {V : Type*} [Fintype V] {𝒯 : Finset (Finset V)}
    (h4 : 4 ∣ Fintype.card V) (h𝒯 : IsTriangleFamily 𝒯) (hfree : IsRainbowTriangleFree 𝒯)
    (hcard : 8 * 𝒯.card = (Fintype.card V) ^ 2) :
    Nonempty (TriangleFamilyIso 𝒯 (extremalFamily (Fintype.card V))) :=
  (isExtremalFamily_iff_nonempty_iso h4).mp
    (isExtremalFamily_of_eight_mul_card_eq h𝒯 hfree hcard)

/-- Real-equality structural uniqueness: if `(𝒯.card : ℝ) = |V|^2 / 8` and `𝒯` is a
rainbow-triangle-free triangle family, then `IsExtremalFamily 𝒯`. -/
theorem isExtremalFamily_of_card_eq_sq_div_eight {V : Type*} [Fintype V]
    {𝒯 : Finset (Finset V)} (h𝒯 : IsTriangleFamily 𝒯) (hfree : IsRainbowTriangleFree 𝒯)
    (hcard : (𝒯.card : ℝ) = (Fintype.card V : ℝ) ^ 2 / 8) : IsExtremalFamily 𝒯 := by
  have hN : 8 * 𝒯.card = (Fintype.card V) ^ 2 := by
    have hR : ((8 * 𝒯.card : ℕ) : ℝ) = (((Fintype.card V) ^ 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hR
  exact isExtremalFamily_of_eight_mul_card_eq h𝒯 hfree hN

/-- Real-equality isomorphism uniqueness: if `(𝒯.card : ℝ) = |V|^2 / 8` and `𝒯` is a
rainbow-triangle-free triangle family, then `𝒯` is isomorphic to `extremalFamily |V|`. -/
theorem extremal_uniqueness_of_card_eq_sq_div_eight {V : Type*} [Fintype V]
    {𝒯 : Finset (Finset V)} (h𝒯 : IsTriangleFamily 𝒯) (hfree : IsRainbowTriangleFree 𝒯)
    (hcard : (𝒯.card : ℝ) = (Fintype.card V : ℝ) ^ 2 / 8) :
    Nonempty (TriangleFamilyIso 𝒯 (extremalFamily (Fintype.card V))) := by
  have hN : 8 * 𝒯.card = (Fintype.card V) ^ 2 := by
    have hR : ((8 * 𝒯.card : ℕ) : ℝ) = (((Fintype.card V) ^ 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hR
  exact extremal_uniqueness (four_dvd_of_eight_mul_eq_sq hN) h𝒯 hfree hN

/-- Non-vacuity check on `Fin 8`: permuting `extremalFamily 8` yields a non-canonical family
satisfying all hypotheses of the uniqueness theorems and isomorphic to `extremalFamily 8`. -/
theorem swapped_extremalFamily_eight_nonempty_iso :
    let σ := Equiv.swap (0 : Fin 8) 4
    let 𝒯 := (extremalFamily 8).image (Finset.map σ.toEmbedding)
    IsTriangleFamily 𝒯 ∧ IsRainbowTriangleFree 𝒯 ∧ 8 * 𝒯.card = (Fintype.card (Fin 8)) ^ 2 ∧
      IsExtremalFamily 𝒯 ∧ Nonempty (TriangleFamilyIso 𝒯 (extremalFamily 8)) := by
  dsimp only
  let σ := Equiv.swap (0 : Fin 8) 4
  let 𝒯 := (extremalFamily 8).image (Finset.map σ.toEmbedding)
  let e : TriangleFamilyIso (extremalFamily 8) 𝒯 :=
    { toEquiv := σ
      map_mem_iff' := fun t ↦ by
        simp only [𝒯, Finset.mem_image]
        exact ⟨fun ht ↦ ⟨t, ht, rfl⟩,
          fun ⟨s, hs, heq⟩ ↦ Finset.map_injective σ.toEmbedding heq ▸ hs⟩ }
  have h𝒯 : IsTriangleFamily 𝒯 := by
    rw [isTriangleFamily_iff]
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
    rw [Finset.card_map]
    exact (isTriangleFamily_iff _).mp (isTriangleFamily_extremalFamily 8) s hs
  have hfree : IsRainbowTriangleFree 𝒯 :=
    e.isRainbowTriangleFree_iff.mp (isRainbowTriangleFree_extremalFamily 8)
  have hcard : 8 * 𝒯.card = (Fintype.card (Fin 8)) ^ 2 := by
    rw [← e.card_eq, Fintype.card_fin]
    exact (card_extremalFamily (by decide : 4 ∣ 8)).1
  have hext : IsExtremalFamily 𝒯 := isExtremalFamily_of_eight_mul_card_eq h𝒯 hfree hcard
  have hiso : Nonempty (TriangleFamilyIso 𝒯 (extremalFamily 8)) := by
    have h := extremal_uniqueness (by decide : 4 ∣ Fintype.card (Fin 8)) h𝒯 hfree hcard
    have htr : ∀ {m : ℕ}, m = 8 →
        Nonempty (TriangleFamilyIso 𝒯 (extremalFamily m)) →
        Nonempty (TriangleFamilyIso 𝒯 (extremalFamily 8)) := by
      rintro m rfl hm
      exact hm
    exact htr (Fintype.card_fin 8) h
  exact ⟨h𝒯, hfree, hcard, hext, hiso⟩

end Papers.arxiv_2209_15493
