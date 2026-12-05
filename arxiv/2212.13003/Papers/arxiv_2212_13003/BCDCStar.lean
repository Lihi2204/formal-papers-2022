module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Ba, Heping Zhang, "The structure
   connectivity of Data Center Networks", arXiv:2212.13003, https://arxiv.org/abs/2212.13003.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13003.BCDCNeighborhood

import Mathlib.Tactic.Linarith

/-!
# $K_{1,t}$-Structure and Substructure Connectivity of $B_n$

This module formalizes Section 4 (Lemmas 4.6--4.7 and Theorem 4.8) of Ba--Zhang
(`arXiv:2212.13003v1`) on the $n$-dimensional BCDC graph $B_n$ (`bcdcGraph n`), establishing exact
formulas for both the $K_{1,t}$-structure connectivity $\kappa(B_n; K_{1,t})$ and the
$K_{1,t}$-substructure connectivity $\kappa^s(B_n; K_{1,t})$ for all $n \ge 4$ and
$2 \le t \le 2n - 3$.

All results in this module are proved under standard Lean axioms.

## Main declarations

* Lemma 4.6 (`substructureConnectivity_bcdcGraph_star_ge`): lower bound on
  $\kappa^s(B_n; K_{1,t})$ for $n \ge 4$ and $2 \le t \le 2n - 3$.
* Lemma 4.7 (`structureConnectivity_bcdcGraph_star_le`): upper bound on $\kappa(B_n; K_{1,t})$
  via explicit star coverings of $N_{B_n}(u_0)$ avoiding the top witness vertex `topEdge n _`.
* Theorem 4.8 (`structureConnectivity_bcdcGraph_star_eq`,
  `substructureConnectivity_bcdcGraph_star_eq`): exact equality for $\kappa(B_n; K_{1,t})$ and
  $\kappa^s(B_n; K_{1,t})$.

## Source correspondence

* `arxiv.tex:486-569` (Section 4):
  * Lemma 4.6 (, `arxiv.tex:486-506`): `substructureConnectivity_bcdcGraph_star_ge`.
  * Lemma 4.7 (, `arxiv.tex:508-557`): `structureConnectivity_bcdcGraph_star_le`.
  * Theorem 4.8 (, `arxiv.tex:559-569`): `structureConnectivity_bcdcGraph_star_eq`,
    `substructureConnectivity_bcdcGraph_star_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_13003

open SimpleGraph

/-! ### 1. Lower-Bound Helpers and Lemma 4.6 -/

private theorem encard_verts_le_one_add_of_isContained_star {n t : ℕ}
    {T : (bcdcGraph n).Subgraph} (h : T.coe ⊑ starGraph (none : Option (Fin t))) :
    T.verts.encard ≤ ((1 + t : ℕ) : ℕ∞) := by
  have hle := encard_verts_le_of_isContained_starGraph h
  have hcard : ENat.card (Option (Fin t)) = ((1 + t : ℕ) : ℕ∞) := by
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_option, Fintype.card_fin, Nat.add_comm]
  exact hle.trans_eq hcard

private theorem walk_adj_of_ne {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (hne : a ≠ b) : ∃ z, G.Adj a z := by
  cases w with
  | nil => exact (hne rfl).elim
  | @cons _ z _ hadj _ => exact ⟨z, hadj⟩

private theorem exists_star_center_of_isContained_starGraph {V W : Type*} {G : SimpleGraph V}
    {r : W} {T : G.Subgraph} (hTc : T.Connected) (hT : T.coe ⊑ starGraph r) :
    ∃ c ∈ T.verts, ∀ x ∈ T.verts, x ≠ c → G.Adj c x := by
  obtain ⟨f⟩ := hT
  obtain ⟨v₀, hv0⟩ := hTc.nonempty
  by_cases hsub : ∃ v₁ : ↥T.verts, v₁ ≠ ⟨v₀, hv0⟩
  · obtain ⟨v₁, hv1⟩ := hsub
    obtain ⟨w⟩ := hTc ⟨v₀, hv0⟩ v₁
    obtain ⟨y, hadj⟩ := walk_adj_of_ne w hv1.symm
    have hadjf := f.toHom.map_adj hadj
    rw [starGraph_adj] at hadjf
    have hc : ∃ c₀ : ↥T.verts, f c₀ = r := by
      rcases hadjf.2 with h0 | hy
      · exact ⟨⟨v₀, hv0⟩, h0⟩
      · exact ⟨y, hy⟩
    obtain ⟨c₀, hc0⟩ := hc
    refine ⟨c₀.1, c₀.2, fun x hx hne ↦ ?_⟩
    have hxne : (⟨x, hx⟩ : ↥T.verts) ≠ c₀ := fun h ↦ hne (congrArg Subtype.val h)
    obtain ⟨wx⟩ := hTc ⟨x, hx⟩ c₀
    obtain ⟨z, hadjz⟩ := walk_adj_of_ne wx hxne
    have hadjzf := f.toHom.map_adj hadjz
    rw [starGraph_adj] at hadjzf
    have hfx_ne : f ⟨x, hx⟩ ≠ r := fun h ↦ hxne (f.injective (h.trans hc0.symm))
    have hfz : f z = r := hadjzf.2.resolve_left hfx_ne
    have hzc : z = c₀ := f.injective (hfz.trans hc0.symm)
    exact T.adj_sub (hzc ▸ hadjz).symm
  · push Not at hsub
    exact ⟨v₀, hv0, fun x hx hne ↦ (hne (congrArg Subtype.val (hsub ⟨x, hx⟩))).elim⟩

private theorem exists_other_endpoint_of_mem {n : ℕ} {v : Fin n → Bool} {e : BCDCVertex n}
    (hv : v ∈ (e : Sym2 (Fin n → Bool))) :
    ∃ x : Fin n → Bool, (e : Sym2 (Fin n → Bool)) = s(v, x) ∧ (crossedCubeGraph n).Adj v x := by
  rcases e with ⟨a, ha⟩
  induction a using Sym2.ind with | _ p q =>
  have hpq : (crossedCubeGraph n).Adj p q := (crossedCubeGraph n).mem_edgeSet.1 ha
  rcases Sym2.mem_iff.1 hv with rfl | rfl
  · exact ⟨q, rfl, hpq⟩
  · exact ⟨p, Sym2.eq_swap, hpq.symm⟩

private theorem bcdcNbrFinset_left_adj_unique {n : ℕ} {v w : Fin n → Bool}
    (hadj : (crossedCubeGraph n).Adj v w) {c : BCDCVertex n}
    (hcu : c ≠ ⟨s(v, w), (crossedCubeGraph n).mem_edgeSet.2 hadj⟩)
    (hcN : c ∉ (bcdcGraph n).neighborSet ⟨s(v, w), (crossedCubeGraph n).mem_edgeSet.2 hadj⟩)
    {e₁ e₂ : BCDCVertex n}
    (he₁ : e₁ ∈ bcdcNbrFinset_left hadj) (he₂ : e₂ ∈ bcdcNbrFinset_left hadj)
    (hc1 : (bcdcGraph n).Adj c e₁) (hc2 : (bcdcGraph n).Adj c e₂) :
    e₁ = e₂ := by
  have hv_not : v ∉ (c : Sym2 (Fin n → Bool)) := by
    intro hv
    apply hcN
    exact bcdcGraph_adj_iff.2 ⟨hcu.symm, v, Sym2.mem_mk_left _ _, hv⟩
  obtain ⟨x₁, hs1, hadj1⟩ := exists_other_endpoint_of_mem ((mem_bcdcNbrFinset_left hadj e₁).1 he₁).1
  obtain ⟨x₂, hs2, hadj2⟩ := exists_other_endpoint_of_mem ((mem_bcdcNbrFinset_left hadj e₂).1 he₂).1
  have hx1_c : x₁ ∈ (c : Sym2 (Fin n → Bool)) := by
    obtain ⟨_, z, hzc, hze⟩ := bcdcGraph_adj_iff.1 hc1
    rw [hs1, Sym2.mem_iff] at hze
    rcases hze with rfl | rfl
    · exact (hv_not hzc).elim
    · exact hzc
  have hx2_c : x₂ ∈ (c : Sym2 (Fin n → Bool)) := by
    obtain ⟨_, z, hzc, hze⟩ := bcdcGraph_adj_iff.1 hc2
    rw [hs2, Sym2.mem_iff] at hze
    rcases hze with rfl | rfl
    · exact (hv_not hzc).elim
    · exact hzc
  by_contra hne
  have hx12 : x₁ ≠ x₂ := fun h ↦ hne (Subtype.ext (by rw [hs1, hs2, h]))
  have hadj12 : (crossedCubeGraph n).Adj x₁ x₂ := by
    rcases c with ⟨ac, hac⟩
    induction ac using Sym2.ind with | _ p q =>
    have hpq : (crossedCubeGraph n).Adj p q := (crossedCubeGraph n).mem_edgeSet.1 hac
    rcases Sym2.mem_iff.1 hx1_c with rfl | rfl <;>
      rcases Sym2.mem_iff.1 hx2_c with rfl | rfl <;>
      first | exact (hx12 rfl).elim | exact hpq | exact hpq.symm
  exact not_adj_of_adj_of_adj_crossedCubeGraph hadj1 hadj12 hadj2

private theorem encard_inter_neighborSet_le_two_of_center_notMem {n : ℕ}
    {u c : BCDCVertex n} {T : (bcdcGraph n).Subgraph} (hcu : c ≠ u)
    (hcN : c ∉ (bcdcGraph n).neighborSet u) (hcT : ∀ x ∈ T.verts, x ≠ c → (bcdcGraph n).Adj c x) :
    (T.verts ∩ (bcdcGraph n).neighborSet u).encard ≤ 2 := by
  rcases u with ⟨eu, heu⟩
  induction eu using Sym2.ind with | _ v w =>
  have hadj : (crossedCubeGraph n).Adj v w := (crossedCubeGraph n).mem_edgeSet.1 heu
  let L := bcdcNbrFinset_left hadj
  let R := bcdcNbrFinset_right hadj
  have hNu : (bcdcGraph n).neighborSet ⟨s(v, w), heu⟩ = (L : Set _) ∪ (R : Set _) := by
    ext e
    rw [mem_neighborSet, ← mem_neighborFinset, ← bcdcNbrFinset_left_union_right hadj,
      Finset.mem_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe]
  have hL : (T.verts ∩ (L : Set (BCDCVertex n))).encard ≤ 1 := by
    rw [Set.encard_le_one_iff_subsingleton]
    rintro e₁ ⟨he1T, he1L⟩ e₂ ⟨he2T, he2L⟩
    have hc1 : e₁ ≠ c := fun h ↦ hcN (by
      rw [hNu, ← h]; exact Or.inl he1L)
    have hc2 : e₂ ≠ c := fun h ↦ hcN (by
      rw [hNu, ← h]; exact Or.inl he2L)
    exact bcdcNbrFinset_left_adj_unique hadj hcu hcN he1L he2L (hcT e₁ he1T hc1) (hcT e₂ he2T hc2)
  have hR : (T.verts ∩ (R : Set (BCDCVertex n))).encard ≤ 1 := by
    rw [Set.encard_le_one_iff_subsingleton]
    rintro e₁ ⟨he1T, he1R⟩ e₂ ⟨he2T, he2R⟩
    have hc1 : e₁ ≠ c := fun h ↦ hcN (by
      rw [hNu, ← h]; exact Or.inr he1R)
    have hc2 : e₂ ≠ c := fun h ↦ hcN (by
      rw [hNu, ← h]; exact Or.inr he2R)
    have hsw : (⟨s(v, w), heu⟩ : BCDCVertex n) =
        ⟨s(w, v), (crossedCubeGraph n).mem_edgeSet.2 hadj.symm⟩ := Subtype.ext Sym2.eq_swap
    dsimp only [R] at he1R he2R
    rw [Finset.mem_coe, bcdcNbrFinset_right_eq_left_symm hadj] at he1R he2R
    exact bcdcNbrFinset_left_adj_unique hadj.symm (hsw ▸ hcu) (hsw ▸ hcN)
      he1R he2R (hcT e₁ he1T hc1) (hcT e₂ he2T hc2)
  have hinter : T.verts ∩ (bcdcGraph n).neighborSet ⟨s(v, w), heu⟩ =
      (T.verts ∩ (L : Set _)) ∪ (T.verts ∩ (R : Set _)) := by
    rw [hNu, Set.inter_union_distrib_left]
  rw [hinter]
  exact (Set.encard_union_le _ _).trans (add_le_add hL hR)

private theorem encard_neighborSet_bcdcGraph {n : ℕ} (hn : 2 ≤ n) (u : BCDCVertex n) :
    ((bcdcGraph n).neighborSet u).encard = ((2 * n - 2 : ℕ) : ℕ∞) := by
  have hcoe : (bcdcGraph n).neighborSet u = ((bcdcGraph n).neighborFinset u : Set _) := by
    ext x; rw [Finset.mem_coe, mem_neighborFinset, mem_neighborSet]
  rw [hcoe, Set.encard_coe_eq_coe_finsetCard, card_neighborFinset_eq_degree,
    degree_bcdcGraph hn u]

/-- Lower bound on the $K_{1,t}$-substructure connectivity of $B_n$ for `4 ≤ n` and
`2 ≤ t ≤ 2 * n - 3`. -/
theorem substructureConnectivity_bcdcGraph_star_ge {n t : ℕ}
    (hn : 4 ≤ n) (ht1 : 2 ≤ t) (ht2 : t ≤ 2 * n - 3) :
    (if 2 ≤ t ∧ t ≤ n - 3 ∧ (n - 1) % (1 + t) = 1
      then (((2 * n - 4) / (1 + t) + 1 : ℕ) : ℕ∞)
      else ((2 * ((n - 1 + t) / (1 + t)) : ℕ) : ℕ∞)) ≤
      (bcdcGraph n).substructureConnectivity (starGraph (none : Option (Fin t))) := by
  classical
  let q : ℕ := (n - 1) / (1 + t)
  let r : ℕ := (n - 1) % (1 + t)
  have hdm : (1 + t) * q + r = n - 1 := Nat.div_add_mod (n - 1) (1 + t)
  have hr_lt : r < 1 + t := Nat.mod_lt (n - 1) (by omega)
  have hmul2 : (1 + t) * (2 * q) = 2 * ((1 + t) * q) := by ring
  split_ifs with hcond
  · have hr1 : r = 1 := hcond.2.2
    have hmul : (1 + t) * (2 * q) = 2 * n - 4 := by omega
    have hdiv : (2 * n - 4) / (1 + t) = 2 * q := by
      rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]
    rw [hdiv]
    refine le_substructureConnectivity_of_vertexConnectivity
      (m := ((1 + t : ℕ) : ℕ∞))
      (fun _ _ hsub ↦ encard_verts_le_one_add_of_isContained_star hsub) fun k hk ↦ ?_
    rw [vertexConnectivity_bcdcGraph (by omega)]
    cases k with
    | top => exact (not_top_lt hk).elim
    | coe c =>
      have hc : c ≤ 2 * q := by
        have hc' : c < 2 * q + 1 := by exact_mod_cast hk
        omega
      have hlt : (1 + t) * c < 2 * n - 2 := by
        calc (1 + t) * c ≤ (1 + t) * (2 * q) := Nat.mul_le_mul_left _ hc
          _ = 2 * n - 4 := hmul
          _ < 2 * n - 2 := by omega
      exact_mod_cast hlt
  · by_cases hle : t ≤ n - 3
    · by_cases hr0 : r = 0
      · have hq_pos : 1 ≤ q := by
          have : 0 < (1 + t) * q := by omega
          exact Nat.pos_of_mul_pos_left this
        have hq_ge : 1 + t ≤ (1 + t) * (2 * q) := by
          have : 2 ≤ 2 * q := by omega
          nlinarith
        have hdiv : (n - 1 + t) / (1 + t) = q := by
          have h1 : n - 1 + t = t + (1 + t) * q := by omega
          rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
        rw [hdiv]
        refine le_substructureConnectivity_of_vertexConnectivity
          (m := ((1 + t : ℕ) : ℕ∞))
          (fun _ _ hsub ↦ encard_verts_le_one_add_of_isContained_star hsub) fun k hk ↦ ?_
        rw [vertexConnectivity_bcdcGraph (by omega)]
        cases k with
        | top => exact (not_top_lt hk).elim
        | coe c =>
          have hc : c ≤ 2 * q - 1 := by
            have hc' : c < 2 * q := by exact_mod_cast hk
            omega
          have hlt : (1 + t) * c < 2 * n - 2 := by
            calc (1 + t) * c ≤ (1 + t) * (2 * q - 1) := Nat.mul_le_mul_left _ hc
              _ = (1 + t) * (2 * q) - (1 + t) := by
                rw [Nat.mul_sub_left_distrib, Nat.mul_one]
              _ < 2 * n - 2 := by omega
          exact_mod_cast hlt
      · have hr2 : 2 ≤ r := by
          have hr_ne1 : r ≠ 1 := fun h ↦ hcond ⟨ht1, hle, h⟩
          omega
        have hdiv : (n - 1 + t) / (1 + t) = q + 1 := by
          have hmul_q1 : (1 + t) * (q + 1) = (1 + t) * q + (1 + t) := by ring
          have h1 : n - 1 + t = (r + t - (1 + t)) + (1 + t) * (q + 1) := by omega
          have h2 : r + t - (1 + t) < 1 + t := by omega
          rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h2, zero_add]
        rw [hdiv, le_substructureConnectivity_iff]
        intro F hF
        obtain ⟨hFcut, hFmem⟩ := (isSubstructureCut_iff _ _ _).1 hF
        by_contra! hlt
        have hFle : F.encard ≤ ((2 * q + 1 : ℕ) : ℕ∞) := by
          have h1 : F.encard < (((2 * q + 1) + 1 : ℕ) : ℕ∞) := by
            simpa [Nat.mul_add, Nat.add_assoc] using hlt
          exact Order.le_of_lt_add_one (by simpa using h1)
        have hverts_lt :
            (subgraphSetVerts F).encard < (bcdcGraph n).extraVertexConnectivity 1 := by
          rw [extraVertexConnectivity_bcdcGraph_one hn]
          have hbound : (subgraphSetVerts F).encard ≤ ((1 + t : ℕ) : ℕ∞) * F.encard :=
            encard_subgraphSetVerts_le_mul fun T hTF ↦
              encard_verts_le_one_add_of_isContained_star (hFmem T hTF).2
          have hmul : ((1 + t : ℕ) : ℕ∞) * F.encard ≤
              ((1 + t : ℕ) : ℕ∞) * ((2 * q + 1 : ℕ) : ℕ∞) :=
            mul_le_mul_right hFle _
          have hstrict : (1 + t) * (2 * q + 1) < 3 * n - 4 := by
            have h1 : (1 + t) * (2 * q + 1) = 2 * ((1 + t) * q) + (1 + t) := by ring
            omega
          exact (hbound.trans hmul).trans_lt (by exact_mod_cast hstrict)
        obtain ⟨u, huC, huN⟩ :=
          exists_neighborSet_subset_of_isSubgraphCut_of_lt_extraVertexConnectivity hFcut hverts_lt
        rcases u with ⟨eu, heu⟩
        induction eu using Sym2.ind with | _ v w =>
        have hadj : (crossedCubeGraph n).Adj v w := (crossedCubeGraph n).mem_edgeSet.1 heu
        let L := bcdcNbrFinset_left hadj
        let R := bcdcNbrFinset_right hadj
        have hLR_no : ∀ e₁ ∈ L, ∀ e₂ ∈ R, ¬ (bcdcGraph n).Adj e₁ e₂ :=
          fun _ h1 _ h2 ↦ bcdcNbrFinset_left_right_not_adj hadj h1 h2
        have hLR_disj := disjoint_bcdcNbrFinset_left_right hadj
        have hNu : (bcdcGraph n).neighborSet ⟨s(v, w), heu⟩ = (L : Set _) ∪ (R : Set _) := by
          ext e
          rw [mem_neighborSet, ← mem_neighborFinset, ← bcdcNbrFinset_left_union_right hadj,
            Finset.mem_union, Set.mem_union, Finset.mem_coe, Finset.mem_coe]
        by_cases hall : ∀ T ∈ F, ∃ c ∈ T.verts,
            (c ∈ L ∨ c ∈ R) ∧ (∀ x ∈ T.verts, x ≠ c → (bcdcGraph n).Adj c x)
        · let FL : Set (bcdcGraph n).Subgraph :=
            {T ∈ F | ∃ c ∈ T.verts, c ∈ L ∧ ∀ x ∈ T.verts, x ≠ c → (bcdcGraph n).Adj c x}
          let FR : Set (bcdcGraph n).Subgraph :=
            {T ∈ F | ∃ c ∈ T.verts, c ∈ R ∧ ∀ x ∈ T.verts, x ≠ c → (bcdcGraph n).Adj c x}
          have hdisjF : Disjoint FL FR := by
            refine Set.disjoint_left.2 fun T hTL hTR ↦ ?_
            obtain ⟨cL, hcLT, hcLL, hLadj⟩ := hTL.2
            obtain ⟨cR, hcRT, hcRR, _⟩ := hTR.2
            have hne : cR ≠ cL := fun h ↦ Finset.disjoint_left.1 hLR_disj hcLL (h ▸ hcRR)
            exact hLR_no cL hcLL cR hcRR (hLadj cR hcRT hne)
          have hcovL : (L : Set (BCDCVertex n)) ⊆ subgraphSetVerts FL := by
            intro x hxL
            have hxN : x ∈ (bcdcGraph n).neighborSet ⟨s(v, w), heu⟩ := by
              rw [hNu]; exact Or.inl hxL
            obtain ⟨T, hTF, hxT⟩ := mem_subgraphSetVerts.1 (huN hxN)
            obtain ⟨c, hcT, hcLR, hadjc⟩ := hall T hTF
            rcases hcLR with hcL | hcR
            · exact mem_subgraphSetVerts.2 ⟨T, ⟨hTF, c, hcT, hcL, hadjc⟩, hxT⟩
            · have hne : x ≠ c := fun h ↦ Finset.disjoint_left.1 hLR_disj hxL (h ▸ hcR)
              exact (hLR_no x hxL c hcR (hadjc x hxT hne).symm).elim
          have hcovR : (R : Set (BCDCVertex n)) ⊆ subgraphSetVerts FR := by
            intro x hxR
            have hxN : x ∈ (bcdcGraph n).neighborSet ⟨s(v, w), heu⟩ := by
              rw [hNu]; exact Or.inr hxR
            obtain ⟨T, hTF, hxT⟩ := mem_subgraphSetVerts.1 (huN hxN)
            obtain ⟨c, hcT, hcLR, hadjc⟩ := hall T hTF
            rcases hcLR with hcL | hcR
            · have hne : x ≠ c := fun h ↦ Finset.disjoint_left.1 hLR_disj hcL (h ▸ hxR)
              exact (hLR_no c hcL x hxR (hadjc x hxT hne)).elim
            · exact mem_subgraphSetVerts.2 ⟨T, ⟨hTF, c, hcT, hcR, hadjc⟩, hxT⟩
          have hLmul : ((n - 1 : ℕ) : ℕ∞) ≤ ((1 + t : ℕ) : ℕ∞) * FL.encard := by
            rw [← bcdcNbrFinset_left_card hadj, ← Set.encard_coe_eq_coe_finsetCard]
            exact encard_le_mul_encard_of_subset_subgraphSetVerts hcovL fun T hT ↦
              (Set.encard_le_encard Set.inter_subset_left).trans
                (encard_verts_le_one_add_of_isContained_star (hFmem T hT.1).2)
          have hRmul : ((n - 1 : ℕ) : ℕ∞) ≤ ((1 + t : ℕ) : ℕ∞) * FR.encard := by
            rw [← bcdcNbrFinset_right_card hadj, ← Set.encard_coe_eq_coe_finsetCard]
            exact encard_le_mul_encard_of_subset_subgraphSetVerts hcovR fun T hT ↦
              (Set.encard_le_encard Set.inter_subset_left).trans
                (encard_verts_le_one_add_of_isContained_star (hFmem T hT.1).2)
          have hsum : FL.encard + FR.encard ≤ ((2 * q + 1 : ℕ) : ℕ∞) := by
            calc FL.encard + FR.encard = (FL ∪ FR).encard := (Set.encard_union_eq hdisjF).symm
              _ ≤ F.encard := Set.encard_le_encard
                (Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1))
              _ ≤ ((2 * q + 1 : ℕ) : ℕ∞) := hFle
          have hsplit_le : FL.encard ≤ (q : ℕ∞) ∨ FR.encard ≤ (q : ℕ∞) := by
            by_contra! hboth
            have hL1 : ((q + 1 : ℕ) : ℕ∞) ≤ FL.encard := Order.add_one_le_of_lt hboth.1
            have hR1 : ((q + 1 : ℕ) : ℕ∞) ≤ FR.encard := Order.add_one_le_of_lt hboth.2
            have hbad : ((2 * q + 2 : ℕ) : ℕ∞) ≤ ((2 * q + 1 : ℕ) : ℕ∞) := by
              calc ((2 * q + 2 : ℕ) : ℕ∞) = ((q + 1 : ℕ) : ℕ∞) + ((q + 1 : ℕ) : ℕ∞) := by
                    norm_cast; ring
                _ ≤ FL.encard + FR.encard := add_le_add hL1 hR1
                _ ≤ ((2 * q + 1 : ℕ) : ℕ∞) := hsum
            have hbad' : 2 * q + 2 ≤ 2 * q + 1 := by exact_mod_cast hbad
            omega
          rcases hsplit_le with hqL | hqR
          · have hbad : ((n - 1 : ℕ) : ℕ∞) ≤ (((1 + t) * q : ℕ) : ℕ∞) := by
              calc ((n - 1 : ℕ) : ℕ∞) ≤ ((1 + t : ℕ) : ℕ∞) * FL.encard := hLmul
                _ ≤ ((1 + t : ℕ) : ℕ∞) * (q : ℕ∞) := mul_le_mul_right hqL _
                _ = (((1 + t) * q : ℕ) : ℕ∞) := by norm_cast
            have hbad' : n - 1 ≤ (1 + t) * q := by exact_mod_cast hbad
            omega
          · have hbad : ((n - 1 : ℕ) : ℕ∞) ≤ (((1 + t) * q : ℕ) : ℕ∞) := by
              calc ((n - 1 : ℕ) : ℕ∞) ≤ ((1 + t : ℕ) : ℕ∞) * FR.encard := hRmul
                _ ≤ ((1 + t : ℕ) : ℕ∞) * (q : ℕ∞) := mul_le_mul_right hqR _
                _ = (((1 + t) * q : ℕ) : ℕ∞) := by norm_cast
            have hbad' : n - 1 ≤ (1 + t) * q := by exact_mod_cast hbad
            omega
        · push Not at hall
          obtain ⟨T₀, hT0F, hno⟩ := hall
          obtain ⟨c, hcT0, hc_adj⟩ :=
            exists_star_center_of_isContained_starGraph (hFmem T₀ hT0F).1 (hFmem T₀ hT0F).2
          have hnotLR : ¬ (c ∈ L ∨ c ∈ R) := fun h ↦
            let ⟨x, hx, hne, hadj⟩ := hno c hcT0 h
            hadj (hc_adj x hx hne)
          have hcN : c ∉ (bcdcGraph n).neighborSet ⟨s(v, w), heu⟩ := by
            rw [hNu]; exact hnotLR
          have hcu : c ≠ ⟨s(v, w), heu⟩ := fun h ↦
            huC (mem_subgraphSetVerts.2 ⟨T₀, hT0F, h ▸ hcT0⟩)
          have hT0_inter :
              (T₀.verts ∩ (bcdcGraph n).neighborSet ⟨s(v, w), heu⟩).encard ≤ 2 :=
            encard_inter_neighborSet_le_two_of_center_notMem hcu hcN hc_adj
          let F' := F \ {T₀}
          have hF'card : F'.encard ≤ ((2 * q : ℕ) : ℕ∞) := by
            have hFin : F = insert T₀ F' := by
              ext T; by_cases hT : T = T₀ <;> simp [F', hT, hT0F]
            have hnot : T₀ ∉ F' := by simp [F']
            rw [hFin, Set.encard_insert_of_notMem hnot] at hFle
            cases hF' : F'.encard with
            | top =>
              rw [hF', top_add, top_le_iff] at hFle
              exact (ENat.natCast_ne_top _ hFle).elim
            | coe m =>
              rw [hF'] at hFle
              have hm : m + 1 ≤ 2 * q + 1 := by exact_mod_cast hFle
              exact_mod_cast (by omega : m ≤ 2 * q)
          have hcov_split : (bcdcGraph n).neighborSet ⟨s(v, w), heu⟩ ⊆
              (T₀.verts ∩ (bcdcGraph n).neighborSet ⟨s(v, w), heu⟩) ∪ subgraphSetVerts F' := by
            intro x hxN
            obtain ⟨T, hTF, hxT⟩ := mem_subgraphSetVerts.1 (huN hxN)
            by_cases hT : T = T₀
            · exact Or.inl ⟨hT ▸ hxT, hxN⟩
            · exact Or.inr (mem_subgraphSetVerts.2 ⟨T, ⟨hTF, hT⟩, hxT⟩)
          have hN_card : ((2 * n - 2 : ℕ) : ℕ∞) ≤
              (2 + (1 + t) * (2 * q) : ℕ∞) := by
            calc ((2 * n - 2 : ℕ) : ℕ∞) =
                  ((bcdcGraph n).neighborSet ⟨s(v, w), heu⟩).encard :=
                (encard_neighborSet_bcdcGraph (by omega) _).symm
              _ ≤ ((T₀.verts ∩ (bcdcGraph n).neighborSet ⟨s(v, w), heu⟩) ∪
                    subgraphSetVerts F').encard := Set.encard_le_encard hcov_split
              _ ≤ (T₀.verts ∩ (bcdcGraph n).neighborSet ⟨s(v, w), heu⟩).encard +
                    (subgraphSetVerts F').encard := Set.encard_union_le _ _
              _ ≤ 2 + ((1 + t : ℕ) : ℕ∞) * F'.encard := add_le_add hT0_inter
                (encard_subgraphSetVerts_le_mul fun T hTF' ↦
                  encard_verts_le_one_add_of_isContained_star (hFmem T hTF'.1).2)
              _ ≤ 2 + ((1 + t : ℕ) : ℕ∞) * ((2 * q : ℕ) : ℕ∞) :=
                add_le_add le_rfl (mul_le_mul_right hF'card _)
              _ = ((2 + (1 + t) * (2 * q) : ℕ) : ℕ∞) := by norm_cast
          have hbad : 2 * n - 2 ≤ 2 + (1 + t) * (2 * q) := by exact_mod_cast hN_card
          omega
    · have hdiv : (n - 1 + t) / (1 + t) = 1 := by
        have h1 : 1 + t ≤ n - 1 + t := by omega
        have h2 : n - 1 + t < 2 * (1 + t) := by omega
        exact Nat.le_antisymm (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2
          (by simpa [Nat.mul_comm] using h2))) ((Nat.le_div_iff_mul_le (by omega)).2 (by omega))
      rw [hdiv]
      by_cases htop : t ≤ 2 * n - 4
      · refine le_substructureConnectivity_of_vertexConnectivity
          (m := ((1 + t : ℕ) : ℕ∞))
          (fun _ _ hsub ↦ encard_verts_le_one_add_of_isContained_star hsub) fun k hk ↦ ?_
        rw [vertexConnectivity_bcdcGraph (by omega)]
        cases k with
        | top => exact (not_top_lt hk).elim
        | coe c =>
          have hc : c ≤ 1 := by
            have hc' : c < 2 * 1 := by exact_mod_cast hk
            omega
          have hlt : (1 + t) * c < 2 * n - 2 := by
            calc (1 + t) * c ≤ (1 + t) * 1 := Nat.mul_le_mul_left _ hc
              _ < 2 * n - 2 := by omega
          exact_mod_cast hlt
      · have ht_eq : t = 2 * n - 3 := by omega
        rw [le_substructureConnectivity_iff]
        intro F hF
        obtain ⟨hFcut, hFmem⟩ := (isSubstructureCut_iff _ _ _).1 hF
        by_contra! hlt
        have hFle : F.encard ≤ 1 :=
          Order.le_of_lt_add_one (lt_of_lt_of_eq hlt (by norm_num))
        have hverts_lt :
            (subgraphSetVerts F).encard < (bcdcGraph n).extraVertexConnectivity 1 := by
          rw [extraVertexConnectivity_bcdcGraph_one hn]
          have hbound : (subgraphSetVerts F).encard ≤ ((1 + t : ℕ) : ℕ∞) * F.encard :=
            encard_subgraphSetVerts_le_mul fun T hTF ↦
              encard_verts_le_one_add_of_isContained_star (hFmem T hTF).2
          have hmul : ((1 + t : ℕ) : ℕ∞) * F.encard ≤ ((1 + t : ℕ) : ℕ∞) * 1 :=
            mul_le_mul_right hFle _
          have hstrict : (1 + t) * 1 < 3 * n - 4 := by omega
          exact (hbound.trans hmul).trans_lt (by exact_mod_cast hstrict)
        obtain ⟨u, _, huN⟩ :=
          exists_neighborSet_subset_of_isSubgraphCut_of_lt_extraVertexConnectivity hFcut hverts_lt
        have hF_ne : F.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, subgraphSetVerts_empty] at huN
          obtain ⟨L, _, hLcard, _, _, hunion, _, _, _⟩ :=
            exists_neighborSet_split_bcdcGraph (by omega) u
          have hLne : L.Nonempty := Finset.card_pos.1 (by omega)
          obtain ⟨e, heL⟩ := hLne
          have heN : e ∈ (bcdcGraph n).neighborSet u := by
            rw [mem_neighborSet, ← mem_neighborFinset, ← hunion]
            exact Finset.mem_union_left _ heL
          exact huN heN
        have hF1 : F.encard = 1 :=
          le_antisymm hFle (Order.one_le_iff_pos.2 (Set.encard_pos.2 hF_ne))
        obtain ⟨T, rfl⟩ := Set.encard_eq_one.1 hF1
        rw [subgraphSetVerts_singleton] at huN
        have hTmem := hFmem T (Set.mem_singleton T)
        have hTcard : T.verts.encard ≤ ((2 * n - 2 : ℕ) : ℕ∞) := by
          have h := encard_verts_le_one_add_of_isContained_star hTmem.2
          rwa [show 1 + t = 2 * n - 2 by omega] at h
        have hTfin : T.verts.Finite := Set.finite_of_encard_le_coe hTcard
        have hNfin : ((bcdcGraph n).neighborSet u).Finite := Set.toFinite _
        have hT_eq : T.verts = (bcdcGraph n).neighborSet u := by
          have hsub : hNfin.toFinset ⊆ hTfin.toFinset := by
            intro x hx; rw [Set.Finite.mem_toFinset] at hx ⊢; exact huN hx
          have hcard_le : hTfin.toFinset.card ≤ hNfin.toFinset.card := by
            have h1 : (hTfin.toFinset.card : ℕ∞) = T.verts.encard := by
              rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
            have h2 : (hNfin.toFinset.card : ℕ∞) = ((bcdcGraph n).neighborSet u).encard := by
              rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
            have hle' : (hTfin.toFinset.card : ℕ∞) ≤ (hNfin.toFinset.card : ℕ∞) := by
              rw [h1, h2, encard_neighborSet_bcdcGraph (by omega) u]; exact hTcard
            exact_mod_cast hle'
          have hfeq := (Finset.eq_of_subset_of_card_le hsub hcard_le).symm
          have hset := congrArg (fun s : Finset (BCDCVertex n) ↦ (s : Set (BCDCVertex n))) hfeq
          rw [Set.Finite.coe_toFinset, Set.Finite.coe_toFinset] at hset
          exact hset
        obtain ⟨L, R, hLcard, hRcard, hdisj, hunion, _, _, hLR⟩ :=
          exists_neighborSet_split_bcdcGraph (by omega) u
        obtain ⟨c, hcT, hc_adj⟩ :=
          exists_star_center_of_isContained_starGraph hTmem.1 hTmem.2
        rw [hT_eq, mem_neighborSet, ← mem_neighborFinset, ← hunion, Finset.mem_union] at hcT
        rcases hcT with hcL | hcR
        · obtain ⟨y, hyR⟩ := Finset.card_pos.1 (by omega : 0 < R.card)
          have hyN : y ∈ (bcdcGraph n).neighborSet u := by
            rw [mem_neighborSet, ← mem_neighborFinset, ← hunion]; exact Finset.mem_union_right _ hyR
          have hne : y ≠ c := fun h ↦ Finset.disjoint_left.1 hdisj hcL (h ▸ hyR)
          exact hLR c hcL y hyR (hc_adj y (hT_eq.symm ▸ hyN) hne)
        · obtain ⟨x, hxL⟩ := Finset.card_pos.1 (by omega : 0 < L.card)
          have hxN : x ∈ (bcdcGraph n).neighborSet u := by
            rw [mem_neighborSet, ← mem_neighborFinset, ← hunion]; exact Finset.mem_union_left _ hxL
          have hne : x ≠ c := fun h ↦ Finset.disjoint_left.1 hdisj hxL (h ▸ hcR)
          exact hLR x hxL c hcR (hc_adj x (hT_eq.symm ▸ hxN) hne).symm

/-! ### 2. Upper-Bound Constructions and Lemma 4.7 -/

private def starSubgraph {V : Type*} (G : SimpleGraph V) {t : ℕ} (c : V) (f : Fin t → V)
    (hf_adj : ∀ j, G.Adj c (f j)) : G.Subgraph where
  verts := insert c (Set.range f)
  Adj x y := (x = c ∧ ∃ j, y = f j) ∨ (y = c ∧ ∃ j, x = f j)
  adj_sub := by
    rintro x y (⟨rfl, j, rfl⟩ | ⟨rfl, j, rfl⟩)
    · exact hf_adj j
    · exact (hf_adj j).symm
  edge_vert := by
    rintro x y (⟨rfl, _, _⟩ | ⟨_, j, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨j, rfl⟩
  symm := ⟨by
    rintro x y (⟨hx, j, hy⟩ | ⟨hy, j, hx⟩)
    · exact Or.inr ⟨hx, j, hy⟩
    · exact Or.inl ⟨hy, j, hx⟩⟩

private noncomputable def starSubgraphIso {V : Type*} (G : SimpleGraph V) {t : ℕ} (c : V)
    (f : Fin t → V) (hf_inj : Function.Injective f) (hf_adj : ∀ j, G.Adj c (f j)) :
    (starSubgraph G c f hf_adj).coe ≃g starGraph (none : Option (Fin t)) := by
  classical
  have hne : ∀ j : Fin t, f j ≠ c := fun j ↦ (hf_adj j).ne.symm
  let φ : starGraph (none : Option (Fin t)) ≃g (starSubgraph G c f hf_adj).coe :=
    { toFun := fun
        | none => ⟨c, Or.inl rfl⟩
        | some j => ⟨f j, Or.inr ⟨j, rfl⟩⟩
      invFun := fun x ↦
        if hx : x.1 = c then none
        else some (Classical.choose (x.2.resolve_left hx))
      left_inv := fun a ↦ by
        cases a with
        | none => simp
        | some j =>
          have hj : f j ≠ c := hne j
          simp only [hj, ↓reduceDIte]
          congr 1
          exact hf_inj (Classical.choose_spec
            ((Or.inr ⟨j, rfl⟩ : f j ∈ insert c (Set.range f)).resolve_left hj))
      right_inv := fun x ↦ by
        by_cases hx : x.1 = c
        · simp only [hx, ↓reduceDIte]
          exact Subtype.ext hx.symm
        · simp only [hx, ↓reduceDIte]
          exact Subtype.ext (Classical.choose_spec (x.2.resolve_left hx))
      map_rel_iff' := by
        intro a b
        cases a with
        | none =>
          cases b with
          | none =>
            simp only [starGraph_adj, ne_eq, not_true_eq_false, false_and]
            rw [Subgraph.coe_adj]
            dsimp only [starSubgraph]
            rw [iff_false]
            rintro (⟨_, j, hj⟩ | ⟨_, j, hj⟩)
            · exact hne j hj.symm
            · exact hne j hj.symm
          | some j =>
            simp only [starGraph_adj, ne_eq, reduceCtorEq, not_false_eq_true, true_or, and_self,
              iff_true]
            rw [Subgraph.coe_adj]
            exact Or.inl ⟨rfl, j, rfl⟩
        | some i =>
          cases b with
          | none =>
            simp only [starGraph_adj, ne_eq, reduceCtorEq, not_false_eq_true, or_true, and_self,
              iff_true]
            rw [Subgraph.coe_adj]
            exact Or.inr ⟨rfl, i, rfl⟩
          | some j =>
            simp only [starGraph_adj, ne_eq, Option.some.injEq, reduceCtorEq, or_self, and_false]
            rw [Subgraph.coe_adj]
            dsimp only [starSubgraph]
            rw [iff_false]
            rintro (⟨h, _, _⟩ | ⟨h, _, _⟩)
            · exact hne i h
            · exact hne j h }
  exact φ.symm

private theorem exists_starSubgraph_extending {n t k : ℕ} (hn : 4 ≤ n) (ht2 : t ≤ 2 * n - 3)
    {c : BCDCVertex n} (hcU : c ≠ baseU n (by omega))
    {g : Fin k → BCDCVertex n} (hk : k ≤ t) (hg_inj : Function.Injective g)
    (hg_adj : ∀ i, (bcdcGraph n).Adj c (g i)) (hg_neU : ∀ i, g i ≠ baseU n (by omega)) :
    ∃ T : (bcdcGraph n).Subgraph,
      Nonempty (T.coe ≃g starGraph (none : Option (Fin t))) ∧
      c ∈ T.verts ∧ (∀ i, g i ∈ T.verts) ∧ baseU n (by omega) ∉ T.verts ∧
      (∀ e ∈ T.verts, e = c ∨ (bcdcGraph n).Adj c e) := by
  classical
  let B : Finset (BCDCVertex n) := insert (baseU n (by omega)) (Finset.univ.image g)
  let S : Finset (BCDCVertex n) := (bcdcGraph n).neighborFinset c \ B
  have hBcard : B.card ≤ 1 + k := by
    have h1 : B.card ≤ (Finset.univ.image g).card + 1 := Finset.card_insert_le _ _
    have h2 : (Finset.univ.image g).card ≤ k := by
      simpa using Finset.card_image_le (s := Finset.univ) (f := g)
    omega
  have hNcard : ((bcdcGraph n).neighborFinset c).card = 2 * n - 2 := by
    rw [card_neighborFinset_eq_degree, degree_bcdcGraph (by omega) c]
  have hScard : t - k ≤ S.card := by
    have hsub : (bcdcGraph n).neighborFinset c ⊆ S ∪ B := fun x hx ↦ by
      by_cases hxB : x ∈ B
      · exact Finset.mem_union_right _ hxB
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hxB⟩)
    have hle : ((bcdcGraph n).neighborFinset c).card ≤ S.card + B.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le S B)
    rw [hNcard] at hle
    omega
  let eS : ↑(S : Set (BCDCVertex n)) ≃ Fin S.card := S.equivFinOfCardEq rfl
  let h : Fin (t - k) → BCDCVertex n := fun j ↦ (eS.symm ⟨j.1, lt_of_lt_of_le j.2 hScard⟩).1
  have hh_mem : ∀ j, h j ∈ S := fun j ↦ (eS.symm _).2
  have hh_inj : Function.Injective h := fun j₁ j₂ heq ↦ by
    have hsub := eS.symm.injective (Subtype.ext heq)
    have hval := congrArg Fin.val hsub
    dsimp at hval
    exact Fin.ext hval
  let f : Fin t → BCDCVertex n := fun i ↦
    if hi : i.1 < k then g ⟨i.1, hi⟩ else h ⟨i.1 - k, by omega⟩
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    by_cases h1 : i₁.1 < k <;> by_cases h2 : i₂.1 < k
    · simp only [f, h1, h2, ↓reduceDIte] at heq
      have hval := congrArg Fin.val (hg_inj heq)
      dsimp at hval
      exact Fin.ext hval
    · simp only [f, h1, h2, ↓reduceDIte] at heq
      have hmemB : g ⟨i₁.1, h1⟩ ∈ B :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hnotB : h ⟨i₂.1 - k, by omega⟩ ∉ B := (Finset.mem_sdiff.1 (hh_mem _)).2
      exact (hnotB (heq ▸ hmemB)).elim
    · simp only [f, h1, h2, ↓reduceDIte] at heq
      have hmemB : g ⟨i₂.1, h2⟩ ∈ B :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hnotB : h ⟨i₁.1 - k, by omega⟩ ∉ B := (Finset.mem_sdiff.1 (hh_mem _)).2
      exact (hnotB (heq.symm ▸ hmemB)).elim
    · simp only [f, h1, h2, ↓reduceDIte] at heq
      have hsub := congrArg Fin.val (hh_inj heq)
      dsimp at hsub
      exact Fin.ext (by omega)
  have hf_adj : ∀ i, (bcdcGraph n).Adj c (f i) := fun i ↦ by
    by_cases hi : i.1 < k
    · simp only [f, hi, ↓reduceDIte]; exact hg_adj _
    · simp only [f, hi, ↓reduceDIte]
      exact (mem_neighborFinset _ _ _).1 (Finset.mem_sdiff.1 (hh_mem _)).1
  have hf_neU : ∀ i, f i ≠ baseU n (by omega) := fun i ↦ by
    by_cases hi : i.1 < k
    · simp only [f, hi, ↓reduceDIte]; exact hg_neU _
    · simp only [f, hi, ↓reduceDIte]
      intro hEq
      have hnotB : h ⟨i.1 - k, by omega⟩ ∉ B := (Finset.mem_sdiff.1 (hh_mem _)).2
      exact hnotB (hEq ▸ Finset.mem_insert_self _ _)
  let T := starSubgraph (bcdcGraph n) c f hf_adj
  refine ⟨T, ⟨starSubgraphIso (bcdcGraph n) c f hf_inj hf_adj⟩, Or.inl rfl, fun i ↦ ?_, ?_, ?_⟩
  · refine Or.inr ⟨⟨i.1, by omega⟩, ?_⟩
    simp only [f, i.2, ↓reduceDIte]
  · rintro (hEq | ⟨i, hEq⟩)
    · exact hcU hEq.symm
    · exact hf_neU i hEq
  · rintro e (rfl | ⟨i, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (hf_adj i)

private theorem exists_boolWeight_le_two_of_eq_or_adj {n : ℕ} {c e : BCDCVertex n}
    (hc : ∀ x ∈ (c : Sym2 (Fin n → Bool)), boolWeight x ≤ 2)
    (he : e = c ∨ (bcdcGraph n).Adj c e) :
    ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2 := by
  rcases he with rfl | hadj
  · rcases e with ⟨a, _⟩
    induction a using Sym2.ind with | _ x y =>
    exact ⟨x, Sym2.mem_mk_left _ _, hc x (Sym2.mem_mk_left _ _)⟩
  · obtain ⟨_, x, hxc, hxe⟩ := bcdcGraph_adj_iff.1 hadj
    exact ⟨x, hxe, hc x hxc⟩

private theorem bcdcLeftVert_weight_le_two {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    ∀ x ∈ (bcdcLeftVert hn i : Sym2 (Fin n → Bool)), boolWeight x ≤ 2 := by
  intro x hx
  rw [bcdcLeftVert_val, Sym2.mem_iff] at hx
  rcases hx with rfl | rfl <;> simp

private theorem bcdcRightVert_weight_le_two {n : ℕ} (hn : 1 ≤ n) (i : Fin (n - 1)) :
    ∀ x ∈ (bcdcRightVert hn i : Sym2 (Fin n → Bool)), boolWeight x ≤ 2 := by
  intro x hx
  rw [bcdcRightVert_val, Sym2.mem_iff] at hx
  rcases hx with rfl | rfl <;> simp

private theorem bcdcBridgeLast_weight_le_two {n : ℕ} (hn : 2 ≤ n) :
    ∀ x ∈ (bcdcBridgeLast hn : Sym2 (Fin n → Bool)), boolWeight x ≤ 2 := by
  intro x hx
  rw [bcdcBridgeLast_val, Sym2.mem_iff] at hx
  rcases hx with rfl | rfl <;> simp

private theorem exists_block_family {n t : ℕ} (hn : 4 ≤ n) (ht1 : 2 ≤ t) (_ht2 : t ≤ n - 3) :
    let q := (n - 1) / (1 + t)
    ∃ F : Set (bcdcGraph n).Subgraph,
      F.encard ≤ ((2 * q : ℕ) : ℕ∞) ∧
      (∀ T ∈ F, Nonempty (T.coe ≃g starGraph (none : Option (Fin t)))) ∧
      baseU n (by omega) ∉ subgraphSetVerts F ∧
      (∀ e ∈ subgraphSetVerts F, ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2) ∧
      (∀ m : Fin (n - 1), m.1 < q * (1 + t) →
        bcdcLeftVert (by omega) m ∈ subgraphSetVerts F ∧
          bcdcRightVert (by omega) m ∈ subgraphSetVerts F) := by
  classical
  have hn1 : 1 ≤ n := by omega
  let q := (n - 1) / (1 + t)
  have hmul_le : q * (1 + t) ≤ n - 1 := Nat.div_mul_le_self (n - 1) (1 + t)
  have hleft : ∀ i : Fin q,
      ∃ T : (bcdcGraph n).Subgraph,
        Nonempty (T.coe ≃g starGraph (none : Option (Fin t))) ∧
        bcdcLeftVert hn1 ⟨i.1 * (1 + t), by nlinarith [i.2, hmul_le]⟩ ∈ T.verts ∧
        (∀ j : Fin t,
          bcdcLeftVert hn1 ⟨i.1 * (1 + t) + (j.1 + 1),
            by nlinarith [i.2, j.2, hmul_le]⟩ ∈ T.verts) ∧
        baseU n hn1 ∉ T.verts ∧
        (∀ e ∈ T.verts, ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2) := by
    intro i
    have hi_bound : i.1 * (1 + t) + (1 + t) ≤ n - 1 := by nlinarith [i.2, hmul_le]
    let c := bcdcLeftVert hn1 ⟨i.1 * (1 + t), by omega⟩
    let g : Fin t → BCDCVertex n :=
      fun j ↦ bcdcLeftVert hn1 ⟨i.1 * (1 + t) + (j.1 + 1), by omega⟩
    have hginj : Function.Injective g := fun j₁ j₂ heq ↦ by
      have h := congrArg Fin.val (bcdcLeftVert_injective hn1 heq)
      dsimp at h
      exact Fin.ext (by omega)
    have hadj : ∀ j : Fin t, (bcdcGraph n).Adj c (g j) := fun j ↦
      bcdcLeftVert_adj hn1 fun h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; omega
    obtain ⟨T, hTiso, hcT, hgT, hnoU, hwt⟩ := exists_starSubgraph_extending hn (by omega)
      (bcdcLeftVert_ne_baseU hn1 _) le_rfl hginj hadj fun j ↦ bcdcLeftVert_ne_baseU hn1 _
    exact ⟨T, hTiso, hcT, hgT, hnoU, fun e he ↦
      exists_boolWeight_le_two_of_eq_or_adj (bcdcLeftVert_weight_le_two hn1 _) (hwt e he)⟩
  have hright : ∀ i : Fin q,
      ∃ T : (bcdcGraph n).Subgraph,
        Nonempty (T.coe ≃g starGraph (none : Option (Fin t))) ∧
        bcdcRightVert hn1 ⟨i.1 * (1 + t), by nlinarith [i.2, hmul_le]⟩ ∈ T.verts ∧
        (∀ j : Fin t,
          bcdcRightVert hn1 ⟨i.1 * (1 + t) + (j.1 + 1),
            by nlinarith [i.2, j.2, hmul_le]⟩ ∈ T.verts) ∧
        baseU n hn1 ∉ T.verts ∧
        (∀ e ∈ T.verts, ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2) := by
    intro i
    have hi_bound : i.1 * (1 + t) + (1 + t) ≤ n - 1 := by nlinarith [i.2, hmul_le]
    let c := bcdcRightVert hn1 ⟨i.1 * (1 + t), by omega⟩
    let g : Fin t → BCDCVertex n :=
      fun j ↦ bcdcRightVert hn1 ⟨i.1 * (1 + t) + (j.1 + 1), by omega⟩
    have hginj : Function.Injective g := fun j₁ j₂ heq ↦ by
      have h := congrArg Fin.val (bcdcRightVert_injective hn1 heq)
      dsimp at h
      exact Fin.ext (by omega)
    have hadj : ∀ j : Fin t, (bcdcGraph n).Adj c (g j) := fun j ↦
      bcdcRightVert_adj hn1 fun h ↦ by
        have hv := congrArg Fin.val h; dsimp at hv; omega
    obtain ⟨T, hTiso, hcT, hgT, hnoU, hwt⟩ := exists_starSubgraph_extending hn (by omega)
      (bcdcRightVert_ne_baseU hn1 _) le_rfl hginj hadj fun j ↦ bcdcRightVert_ne_baseU hn1 _
    exact ⟨T, hTiso, hcT, hgT, hnoU, fun e he ↦
      exists_boolWeight_le_two_of_eq_or_adj (bcdcRightVert_weight_le_two hn1 _) (hwt e he)⟩
  choose SL hSL using hleft
  choose SR hSR using hright
  let F : Set (bcdcGraph n).Subgraph := Set.range SL ∪ Set.range SR
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · have hrange : ∀ f : Fin q → (bcdcGraph n).Subgraph, (Set.range f).encard ≤ (q : ℕ∞) :=
      fun f ↦ by
        calc (Set.range f).encard ≤ (Set.univ : Set (Fin q)).encard := by
              rw [← Set.image_univ]; exact Set.encard_image_le _ _
          _ = (q : ℕ∞) := by simp
    calc F.encard ≤ (Set.range SL).encard + (Set.range SR).encard := Set.encard_union_le _ _
      _ ≤ (q : ℕ∞) + (q : ℕ∞) := add_le_add (hrange SL) (hrange SR)
      _ = ((2 * q : ℕ) : ℕ∞) := by norm_cast; ring
  · rintro T (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (hSL i).1
    · exact (hSR i).1
  · intro hmem
    obtain ⟨T, hTF, huT⟩ := mem_subgraphSetVerts.1 hmem
    rcases hTF with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (hSL i).2.2.2.1 huT
    · exact (hSR i).2.2.2.1 huT
  · intro e he
    obtain ⟨T, hTF, heT⟩ := mem_subgraphSetVerts.1 he
    rcases hTF with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (hSL i).2.2.2.2 e heT
    · exact (hSR i).2.2.2.2 e heT
  · intro m hm
    let i : Fin q := ⟨m.1 / (1 + t), (Nat.div_lt_iff_lt_mul (by omega)).2 hm⟩
    let rem : ℕ := m.1 % (1 + t)
    have hdm_m : (1 + t) * i.1 + rem = m.1 := Nat.div_add_mod m.1 (1 + t)
    have hrem_lt : rem < 1 + t := Nat.mod_lt m.1 (by omega)
    have hmul_i : i.1 * (1 + t) = (1 + t) * i.1 := Nat.mul_comm _ _
    have hi_bound : i.1 * (1 + t) + (1 + t) ≤ n - 1 := by nlinarith [i.2, hmul_le]
    constructor
    · refine mem_subgraphSetVerts.2 ⟨SL i, Or.inl ⟨i, rfl⟩, ?_⟩
      by_cases hrem : rem = 0
      · have hm_eq : m = ⟨i.1 * (1 + t), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hm_eq]; exact (hSL i).2.1
      · have hm_eq : m = ⟨i.1 * (1 + t) + ((rem - 1) + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hm_eq]; exact (hSL i).2.2.1 ⟨rem - 1, by omega⟩
    · refine mem_subgraphSetVerts.2 ⟨SR i, Or.inr ⟨i, rfl⟩, ?_⟩
      by_cases hrem : rem = 0
      · have hm_eq : m = ⟨i.1 * (1 + t), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hm_eq]; exact (hSR i).2.1
      · have hm_eq : m = ⟨i.1 * (1 + t) + ((rem - 1) + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hm_eq]; exact (hSR i).2.2.1 ⟨rem - 1, by omega⟩

/-- Upper bound on the $K_{1,t}$-structure connectivity of $B_n$ for `4 ≤ n` and
`2 ≤ t ≤ 2 * n - 3`. -/
theorem structureConnectivity_bcdcGraph_star_le {n t : ℕ}
    (hn : 4 ≤ n) (ht1 : 2 ≤ t) (ht2 : t ≤ 2 * n - 3) :
    (bcdcGraph n).structureConnectivity (starGraph (none : Option (Fin t))) ≤
      (if 2 ≤ t ∧ t ≤ n - 3 ∧ (n - 1) % (1 + t) = 1
        then (((2 * n - 4) / (1 + t) + 1 : ℕ) : ℕ∞)
        else ((2 * ((n - 1 + t) / (1 + t)) : ℕ) : ℕ∞)) := by
  classical
  have hn1 : 1 ≤ n := by omega
  let q : ℕ := (n - 1) / (1 + t)
  let r : ℕ := (n - 1) % (1 + t)
  have hdm : (1 + t) * q + r = n - 1 := Nat.div_add_mod (n - 1) (1 + t)
  have hr_lt : r < 1 + t := Nat.mod_lt (n - 1) (by omega)
  have hmul2 : (1 + t) * (2 * q) = 2 * ((1 + t) * q) := by ring
  have hmul_q : q * (1 + t) = (1 + t) * q := Nat.mul_comm _ _
  split_ifs with hcond
  · obtain ⟨_, hle, hr1⟩ := hcond
    have hmul : (1 + t) * (2 * q) = 2 * n - 4 := by omega
    have hdiv : (2 * n - 4) / (1 + t) = 2 * q := by
      rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]
    rw [hdiv]
    obtain ⟨FB, hFBcard, hFBiso, hFBnoU, hFBwt, hFBcov⟩ := exists_block_family hn ht1 hle
    let g : Fin 2 → BCDCVertex n := fun
      | ⟨0, _⟩ => bcdcLeftVert hn1 ⟨n - 2, by omega⟩
      | ⟨1, _⟩ => bcdcRightVert hn1 ⟨n - 2, by omega⟩
    have hginj : Function.Injective g := fun a b heq ↦ by
      fin_cases a <;> fin_cases b
      · rfl
      · exact (bcdcLeftVert_ne_bcdcRightVert hn1 _ _ heq).elim
      · exact (bcdcLeftVert_ne_bcdcRightVert hn1 _ _ heq.symm).elim
      · rfl
    have hgadj : ∀ i : Fin 2, (bcdcGraph n).Adj (bcdcBridgeLast (by omega : 2 ≤ n)) (g i) := by
      intro i; fin_cases i
      · exact (bcdcLeftVert_last_adj_bcdcBridgeLast (by omega)).symm
      · exact (bcdcRightVert_last_adj_bcdcBridgeLast (by omega)).symm
    have hgnoU : ∀ i : Fin 2, g i ≠ baseU n hn1 := fun i ↦ by
      fin_cases i
      · exact bcdcLeftVert_ne_baseU hn1 _
      · exact bcdcRightVert_ne_baseU hn1 _
    obtain ⟨S'', hSiso, _, hSleaves, hSnoU, hSwt⟩ := exists_starSubgraph_extending hn ht2
      (bcdcBridgeLast_ne_baseU (by omega : 2 ≤ n)) ht1 hginj hgadj hgnoU
    let F : Set (bcdcGraph n).Subgraph := insert S'' FB
    have hFcard : F.encard ≤ ((2 * q + 1 : ℕ) : ℕ∞) := by
      calc F.encard ≤ FB.encard + 1 := Set.encard_insert_le _ _
        _ ≤ ((2 * q : ℕ) : ℕ∞) + 1 := add_le_add hFBcard le_rfl
        _ = ((2 * q + 1 : ℕ) : ℕ∞) := by norm_cast
    have hFnoU : baseU n hn1 ∉ subgraphSetVerts F := by
      rw [subgraphSetVerts_insert, Set.mem_union]
      rintro (h | h)
      · exact hSnoU h
      · exact hFBnoU h
    have hFwt : ∀ e ∈ subgraphSetVerts F,
        ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2 := by
      intro e he
      rw [subgraphSetVerts_insert, Set.mem_union] at he
      rcases he with h | h
      · exact exists_boolWeight_le_two_of_eq_or_adj (bcdcBridgeLast_weight_le_two (by omega))
          (hSwt e h)
      · exact hFBwt e h
    have hFcov : (bcdcGraph n).neighborSet (baseU n hn1) ⊆ subgraphSetVerts F := by
      intro e he
      rcases (mem_neighborSet_baseU_iff hn1 e).1 he with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · by_cases hm : m.1 < q * (1 + t)
        · exact subgraphSetVerts_mono (Set.subset_insert _ _) (hFBcov m hm).1
        · have hmeq : m = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hmeq]
          exact mem_subgraphSetVerts.2 ⟨S'', Set.mem_insert _ _, hSleaves ⟨0, by decide⟩⟩
      · by_cases hm : m.1 < q * (1 + t)
        · exact subgraphSetVerts_mono (Set.subset_insert _ _) (hFBcov m hm).2
        · have hmeq : m = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hmeq]
          exact mem_subgraphSetVerts.2 ⟨S'', Set.mem_insert _ _, hSleaves ⟨1, by decide⟩⟩
    have htop := topEdge_notMem_of_weight_le_two hn hFwt
    have hcut : (bcdcGraph n).IsStructureCut (starGraph (none : Option (Fin t))) F :=
      (isStructureCut_iff _ _ _).2
        ⟨isSubgraphCut_of_neighborSet_subset_of_compl hFnoU hFcov htop.1 htop.2, by
          rintro T (rfl | h)
          · exact hSiso
          · exact hFBiso T h⟩
    exact (structureConnectivity_le_encard hcut).trans hFcard
  · by_cases hle : t ≤ n - 3
    · by_cases hr0 : r = 0
      · have hdiv : (n - 1 + t) / (1 + t) = q := by
          have h1 : n - 1 + t = t + (1 + t) * q := by omega
          rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
        rw [hdiv]
        obtain ⟨FB, hFBcard, hFBiso, hFBnoU, hFBwt, hFBcov⟩ := exists_block_family hn ht1 hle
        have hFcov : (bcdcGraph n).neighborSet (baseU n hn1) ⊆ subgraphSetVerts FB := by
          intro e he
          rcases (mem_neighborSet_baseU_iff hn1 e).1 he with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · have hmq : m.1 < (n - 1) / (1 + t) * (1 + t) := by
              change m.1 < q * (1 + t); omega
            exact (hFBcov m hmq).1
          · have hmq : m.1 < (n - 1) / (1 + t) * (1 + t) := by
              change m.1 < q * (1 + t); omega
            exact (hFBcov m hmq).2
        have htop := topEdge_notMem_of_weight_le_two hn hFBwt
        have hcut : (bcdcGraph n).IsStructureCut (starGraph (none : Option (Fin t))) FB :=
          (isStructureCut_iff _ _ _).2
            ⟨isSubgraphCut_of_neighborSet_subset_of_compl hFBnoU hFcov htop.1 htop.2, hFBiso⟩
        exact (structureConnectivity_le_encard hcut).trans hFBcard
      · have hr2 : 2 ≤ r := by
          have hr_ne1 : r ≠ 1 := fun h ↦ hcond ⟨ht1, hle, h⟩
          omega
        have hdiv : (n - 1 + t) / (1 + t) = q + 1 := by
          have hmul_q1 : (1 + t) * (q + 1) = (1 + t) * q + (1 + t) := by ring
          have h1 : n - 1 + t = (r + t - (1 + t)) + (1 + t) * (q + 1) := by omega
          have h2 : r + t - (1 + t) < 1 + t := by omega
          rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h2, zero_add]
        rw [hdiv]
        obtain ⟨FB, hFBcard, hFBiso, hFBnoU, hFBwt, hFBcov⟩ := exists_block_family hn ht1 hle
        let gL : Fin (r - 1) → BCDCVertex n :=
          fun j ↦ bcdcLeftVert hn1 ⟨q * (1 + t) + j.1, by omega⟩
        have hgLinj : Function.Injective gL := fun j₁ j₂ heq ↦ by
          have h := congrArg Fin.val (bcdcLeftVert_injective hn1 heq)
          dsimp at h
          exact Fin.ext (by omega)
        have hgLadj : ∀ j : Fin (r - 1),
            (bcdcGraph n).Adj (bcdcLeftVert hn1 ⟨n - 2, by omega⟩) (gL j) := fun j ↦
          bcdcLeftVert_adj hn1 fun h ↦ by
            have hv := congrArg Fin.val h; dsimp at hv; omega
        obtain ⟨S1, hS1iso, hS1c, hS1leaves, hS1noU, hS1wt⟩ := exists_starSubgraph_extending hn ht2
          (bcdcLeftVert_ne_baseU hn1 _) (by omega : r - 1 ≤ t) hgLinj hgLadj
          fun j ↦ bcdcLeftVert_ne_baseU hn1 _
        let gR : Fin (r - 1) → BCDCVertex n :=
          fun j ↦ bcdcRightVert hn1 ⟨q * (1 + t) + j.1, by omega⟩
        have hgRinj : Function.Injective gR := fun j₁ j₂ heq ↦ by
          have h := congrArg Fin.val (bcdcRightVert_injective hn1 heq)
          dsimp at h
          exact Fin.ext (by omega)
        have hgRadj : ∀ j : Fin (r - 1),
            (bcdcGraph n).Adj (bcdcRightVert hn1 ⟨n - 2, by omega⟩) (gR j) := fun j ↦
          bcdcRightVert_adj hn1 fun h ↦ by
            have hv := congrArg Fin.val h; dsimp at hv; omega
        obtain ⟨S2, hS2iso, hS2c, hS2leaves, hS2noU, hS2wt⟩ := exists_starSubgraph_extending hn ht2
          (bcdcRightVert_ne_baseU hn1 _) (by omega : r - 1 ≤ t) hgRinj hgRadj
          fun j ↦ bcdcRightVert_ne_baseU hn1 _
        let F : Set (bcdcGraph n).Subgraph := insert S1 (insert S2 FB)
        have hFcard : F.encard ≤ ((2 * (q + 1) : ℕ) : ℕ∞) := by
          calc F.encard ≤ (insert S2 FB).encard + 1 := Set.encard_insert_le _ _
            _ ≤ (FB.encard + 1) + 1 := add_le_add (Set.encard_insert_le _ _) le_rfl
            _ ≤ (((2 * q : ℕ) : ℕ∞) + 1) + 1 :=
              add_le_add (add_le_add hFBcard le_rfl) le_rfl
            _ = ((2 * (q + 1) : ℕ) : ℕ∞) := by norm_cast
        have hFnoU : baseU n hn1 ∉ subgraphSetVerts F := by
          rw [subgraphSetVerts_insert, subgraphSetVerts_insert, Set.mem_union, Set.mem_union]
          rintro (h | h | h)
          · exact hS1noU h
          · exact hS2noU h
          · exact hFBnoU h
        have hFwt : ∀ e ∈ subgraphSetVerts F,
            ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2 := by
          intro e he
          rw [subgraphSetVerts_insert, subgraphSetVerts_insert, Set.mem_union, Set.mem_union] at he
          rcases he with h | h | h
          · exact exists_boolWeight_le_two_of_eq_or_adj (bcdcLeftVert_weight_le_two hn1 _)
              (hS1wt e h)
          · exact exists_boolWeight_le_two_of_eq_or_adj (bcdcRightVert_weight_le_two hn1 _)
              (hS2wt e h)
          · exact hFBwt e h
        have hFcov : (bcdcGraph n).neighborSet (baseU n hn1) ⊆ subgraphSetVerts F := by
          intro e he
          rcases (mem_neighborSet_baseU_iff hn1 e).1 he with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · by_cases hm : m.1 < q * (1 + t)
            · exact subgraphSetVerts_mono (fun _ h ↦ Or.inr (Or.inr h)) (hFBcov m hm).1
            · by_cases hm2 : m.1 = n - 2
              · have hmeq : m = ⟨n - 2, by omega⟩ := Fin.ext hm2
                rw [hmeq]
                exact mem_subgraphSetVerts.2 ⟨S1, Set.mem_insert _ _, hS1c⟩
              · have hmeq : m = ⟨q * (1 + t) + (m.1 - q * (1 + t)), by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hmeq]
                exact mem_subgraphSetVerts.2
                  ⟨S1, Set.mem_insert _ _, hS1leaves ⟨m.1 - q * (1 + t), by omega⟩⟩
          · by_cases hm : m.1 < q * (1 + t)
            · exact subgraphSetVerts_mono (fun _ h ↦ Or.inr (Or.inr h)) (hFBcov m hm).2
            · by_cases hm2 : m.1 = n - 2
              · have hmeq : m = ⟨n - 2, by omega⟩ := Fin.ext hm2
                rw [hmeq]
                exact mem_subgraphSetVerts.2 ⟨S2, Or.inr (Set.mem_insert _ _), hS2c⟩
              · have hmeq : m = ⟨q * (1 + t) + (m.1 - q * (1 + t)), by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hmeq]
                exact mem_subgraphSetVerts.2
                  ⟨S2, Or.inr (Set.mem_insert _ _), hS2leaves ⟨m.1 - q * (1 + t), by omega⟩⟩
        have htop := topEdge_notMem_of_weight_le_two hn hFwt
        have hcut : (bcdcGraph n).IsStructureCut (starGraph (none : Option (Fin t))) F :=
          (isStructureCut_iff _ _ _).2
            ⟨isSubgraphCut_of_neighborSet_subset_of_compl hFnoU hFcov htop.1 htop.2, by
              rintro T (rfl | rfl | h)
              · exact hS1iso
              · exact hS2iso
              · exact hFBiso T h⟩
        exact (structureConnectivity_le_encard hcut).trans hFcard
    · have hdiv : (n - 1 + t) / (1 + t) = 1 := by
        have h1 : 1 + t ≤ n - 1 + t := by omega
        have h2 : n - 1 + t < 2 * (1 + t) := by omega
        exact Nat.le_antisymm (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2
          (by simpa [Nat.mul_comm] using h2))) ((Nat.le_div_iff_mul_le (by omega)).2 (by omega))
      rw [hdiv]
      let gL : Fin (n - 2) → BCDCVertex n :=
        fun j ↦ bcdcLeftVert hn1 ⟨j.1 + 1, by omega⟩
      have hgLinj : Function.Injective gL := fun j₁ j₂ heq ↦ by
        have h := congrArg Fin.val (bcdcLeftVert_injective hn1 heq)
        dsimp at h
        exact Fin.ext (by omega)
      have hgLadj : ∀ j : Fin (n - 2),
          (bcdcGraph n).Adj (bcdcLeftVert hn1 ⟨0, by omega⟩) (gL j) := fun j ↦
        bcdcLeftVert_adj hn1 fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
      obtain ⟨S1, hS1iso, hS1c, hS1leaves, hS1noU, hS1wt⟩ := exists_starSubgraph_extending hn ht2
        (bcdcLeftVert_ne_baseU hn1 _) (by omega : n - 2 ≤ t) hgLinj hgLadj
        fun j ↦ bcdcLeftVert_ne_baseU hn1 _
      let gR : Fin (n - 2) → BCDCVertex n :=
        fun j ↦ bcdcRightVert hn1 ⟨j.1 + 1, by omega⟩
      have hgRinj : Function.Injective gR := fun j₁ j₂ heq ↦ by
        have h := congrArg Fin.val (bcdcRightVert_injective hn1 heq)
        dsimp at h
        exact Fin.ext (by omega)
      have hgRadj : ∀ j : Fin (n - 2),
          (bcdcGraph n).Adj (bcdcRightVert hn1 ⟨0, by omega⟩) (gR j) := fun j ↦
        bcdcRightVert_adj hn1 fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
      obtain ⟨S2, hS2iso, hS2c, hS2leaves, hS2noU, hS2wt⟩ := exists_starSubgraph_extending hn ht2
        (bcdcRightVert_ne_baseU hn1 _) (by omega : n - 2 ≤ t) hgRinj hgRadj
        fun j ↦ bcdcRightVert_ne_baseU hn1 _
      let F : Set (bcdcGraph n).Subgraph := {S1, S2}
      have hFcard : F.encard ≤ ((2 * 1 : ℕ) : ℕ∞) := by
        calc F.encard ≤ ({S2} : Set (bcdcGraph n).Subgraph).encard + 1 := Set.encard_insert_le _ _
          _ = ((2 * 1 : ℕ) : ℕ∞) := by rw [Set.encard_singleton]; norm_num
      have hFnoU : baseU n hn1 ∉ subgraphSetVerts F := by
        rw [subgraphSetVerts_insert, subgraphSetVerts_singleton, Set.mem_union]
        rintro (h | h)
        · exact hS1noU h
        · exact hS2noU h
      have hFwt : ∀ e ∈ subgraphSetVerts F,
          ∃ x ∈ (e : Sym2 (Fin n → Bool)), boolWeight x ≤ 2 := by
        intro e he
        rw [subgraphSetVerts_insert, subgraphSetVerts_singleton, Set.mem_union] at he
        rcases he with h | h
        · exact exists_boolWeight_le_two_of_eq_or_adj (bcdcLeftVert_weight_le_two hn1 _)
            (hS1wt e h)
        · exact exists_boolWeight_le_two_of_eq_or_adj (bcdcRightVert_weight_le_two hn1 _)
            (hS2wt e h)
      have hFcov : (bcdcGraph n).neighborSet (baseU n hn1) ⊆ subgraphSetVerts F := by
        intro e he
        rcases (mem_neighborSet_baseU_iff hn1 e).1 he with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · by_cases hm : m.1 = 0
          · have hmeq : m = ⟨0, by omega⟩ := Fin.ext hm
            rw [hmeq]
            exact mem_subgraphSetVerts.2 ⟨S1, Set.mem_insert _ _, hS1c⟩
          · have hmeq : m = ⟨(m.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hmeq]
            exact mem_subgraphSetVerts.2
              ⟨S1, Set.mem_insert _ _, hS1leaves ⟨m.1 - 1, by omega⟩⟩
        · by_cases hm : m.1 = 0
          · have hmeq : m = ⟨0, by omega⟩ := Fin.ext hm
            rw [hmeq]
            exact mem_subgraphSetVerts.2 ⟨S2, Or.inr (Set.mem_singleton _), hS2c⟩
          · have hmeq : m = ⟨(m.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hmeq]
            exact mem_subgraphSetVerts.2
              ⟨S2, Or.inr (Set.mem_singleton _), hS2leaves ⟨m.1 - 1, by omega⟩⟩
      have htop := topEdge_notMem_of_weight_le_two hn hFwt
      have hcut : (bcdcGraph n).IsStructureCut (starGraph (none : Option (Fin t))) F :=
        (isStructureCut_iff _ _ _).2
          ⟨isSubgraphCut_of_neighborSet_subset_of_compl hFnoU hFcov htop.1 htop.2, by
            rintro T (rfl | rfl)
            · exact hS1iso
            · exact hS2iso⟩
      exact (structureConnectivity_le_encard hcut).trans hFcard

/-! ### 3. Theorem 4.8: Exact $K_{1,t}$-Structure and Substructure Connectivity -/

/-- Exact $K_{1,t}$-structure connectivity of $B_n$ for `4 ≤ n` and `2 ≤ t ≤ 2 * n - 3`. -/
theorem structureConnectivity_bcdcGraph_star_eq {n t : ℕ}
    (hn : 4 ≤ n) (ht1 : 2 ≤ t) (ht2 : t ≤ 2 * n - 3) :
    (bcdcGraph n).structureConnectivity (starGraph (none : Option (Fin t))) =
      if 2 ≤ t ∧ t ≤ n - 3 ∧ (n - 1) % (1 + t) = 1
        then (((2 * n - 4) / (1 + t) + 1 : ℕ) : ℕ∞)
        else ((2 * ((n - 1 + t) / (1 + t)) : ℕ) : ℕ∞) :=
  le_antisymm (structureConnectivity_bcdcGraph_star_le hn ht1 ht2)
    ((substructureConnectivity_bcdcGraph_star_ge hn ht1 ht2).trans
      (substructureConnectivity_le_structureConnectivity (connected_starGraph _)))

/-- Exact $K_{1,t}$-substructure connectivity of $B_n$ for `4 ≤ n` and `2 ≤ t ≤ 2 * n - 3`. -/
theorem substructureConnectivity_bcdcGraph_star_eq {n t : ℕ}
    (hn : 4 ≤ n) (ht1 : 2 ≤ t) (ht2 : t ≤ 2 * n - 3) :
    (bcdcGraph n).substructureConnectivity (starGraph (none : Option (Fin t))) =
      if 2 ≤ t ∧ t ≤ n - 3 ∧ (n - 1) % (1 + t) = 1
        then (((2 * n - 4) / (1 + t) + 1 : ℕ) : ℕ∞)
        else ((2 * ((n - 1 + t) / (1 + t)) : ℕ) : ℕ∞) :=
  le_antisymm
    ((substructureConnectivity_le_structureConnectivity (connected_starGraph _)).trans
      (structureConnectivity_bcdcGraph_star_le hn ht1 ht2))
    (substructureConnectivity_bcdcGraph_star_ge hn ht1 ht2)

end Papers.arxiv_2212_13003
