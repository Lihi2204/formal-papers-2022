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

public import PaperLib.Combinatorics.SimpleGraph.StructureConnectivity
public import PaperLib.Combinatorics.SimpleGraph.DCell

import Mathlib.Tactic.Linarith

/-!
# Clique-Structure Connectivity of DCell Networks

This module formalizes Section 3 (Lemmas 3.6, 3.7, and Theorem 3.8) of Ba--Zhang
(`arXiv:2212.13003v1`), establishing the exact $K_s$-structure connectivity of the
$m$-dimensional DCell network $D_{m, n}$ for $n \ge 2$ and $3 \le s \le n - 1$:
$$\kappa(D_{m, n}; K_s) = \left\lceil \frac{n - 1}{s} \right\rceil + m.$$

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_13003.structureConnectivity_dcellGraph_clique_ge`: lower bound
  (Lemma 3.6).
* `Papers.arxiv_2212_13003.structureConnectivity_dcellGraph_clique_le`: upper bound
  (Lemma 3.7).
* `Papers.arxiv_2212_13003.structureConnectivity_dcellGraph_clique_eq`: exact formula
  (Theorem 3.8).

## Source correspondence

* `arxiv.tex:296-382` (Section 3):
  * Lemma 3.6 (`arxiv.tex:296-351`): `structureConnectivity_dcellGraph_clique_ge`.
  * Lemma 3.7 (`arxiv.tex:353-373`): `structureConnectivity_dcellGraph_clique_le`.
  * Theorem 3.8 (`arxiv.tex:381-382`): `structureConnectivity_dcellGraph_clique_eq`.

## Formalization Notes

None for Section 3 Lemmas 3.6--3.7 and Theorem 3.8. (For $m = 0$, the remaining graph in
Lemma 3.7 after deleting $\lceil (n - 1)/s \rceil$ cliques of size $s$ in $N(u)$ is the
singleton $\{u\}$, which is still a valid $K_s$-structure cut.)
-/

public section

open SimpleGraph

namespace Papers.arxiv_2212_13003

/-! ### 1. Arithmetic Bounds for the Induction Step -/

private theorem ceil_div_add_lt_dcellOrder {m n s : ℕ} (hs : 3 ≤ s) (hsn : s ≤ n - 1) :
    (n - 1 + (s - 1)) / s + m < dcellOrder m n := by
  have hdiv_lt : (n - 1 + (s - 1)) / s < n - 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have hmul : (n - 1) * 3 ≤ (n - 1) * s := Nat.mul_le_mul_left (n - 1) hs
    omega
  have hadd : m + n ≤ dcellOrder m n := add_le_dcellOrder (by omega)
  omega

private theorem dcellOrder_gt_linear_step {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    n + (n - 1) * (k + 1) < dcellOrder (k + 1) n := by
  induction k with
  | zero =>
    rw [dcellOrder_succ, dcellOrder_zero]
    have h1 : n - 1 ≤ n := Nat.sub_le n 1
    nlinarith
  | succ k ih =>
    rw [dcellOrder_succ]
    have hle : n ≤ dcellOrder (k + 1) n := by
      have := add_le_dcellOrder (m := k + 1) (n := n) (by omega)
      omega
    have h4 : 4 ≤ dcellOrder (k + 1) n := le_trans hn hle
    have hstep : n + (n - 1) * (k + 1 + 1) = n + (n - 1) * (k + 1) + (n - 1) := by
      rw [Nat.mul_succ]; omega
    nlinarith

private theorem mul_pred_ceil_div_add_one_lt_dcellOrder {m n s : ℕ}
    (hs : 3 ≤ s) (hsn : s ≤ n - 1) :
    s * ((n - 1 + (s - 1)) / s + m - 1) + 1 < dcellOrder m n := by
  let c := (n - 1 + (s - 1)) / s
  have hc_pos : 1 ≤ c := Nat.div_pos (by omega) (by omega)
  have hsc : s * c ≤ n - 1 + (s - 1) := Nat.mul_div_le (n - 1 + (s - 1)) s
  cases m with
  | zero =>
    rw [dcellOrder_zero]
    obtain ⟨c', hc'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
    have h2 : s * c = s * c' + s := by rw [hc', Nat.mul_succ]
    change s * (c + 0 - 1) + 1 < n
    have h3 : c + 0 - 1 = c' := by omega
    rw [h3]
    omega
  | succ m' =>
    have hq : c + (m' + 1) - 1 = c + m' := by omega
    rw [hq, Nat.mul_add]
    have hm' : s * m' ≤ (n - 1) * m' := Nat.mul_le_mul_right m' hsn
    have hlin : n + (n - 1) * (m' + 1) < dcellOrder (m' + 1) n :=
      dcellOrder_gt_linear_step (by omega) m'
    have h_eq : (n - 1) * (m' + 1) = (n - 1) * m' + (n - 1) := Nat.mul_succ (n - 1) m'
    omega

/-! ### 2. Structural Lemmas for Cliques in `DCell` Subcells -/

private theorem adj_of_iso_top {V W : Type*} {G : SimpleGraph V} {T : G.Subgraph}
    (e : T.coe ≃g (⊤ : SimpleGraph W)) {u v : V} (hu : u ∈ T.verts) (hv : v ∈ T.verts)
    (huv : u ≠ v) : G.Adj u v := by
  have hne : e ⟨u, hu⟩ ≠ e ⟨v, hv⟩ := fun h => huv (congrArg Subtype.val (e.injective h))
  exact T.adj_sub (e.map_rel_iff.mp ((SimpleGraph.top_adj _ _).mpr hne))

private theorem clique_subset_dcellSubcell {m n s : ℕ} (hs : 3 ≤ s)
    {T : (dcellGraph (m + 1) n).Subgraph} (e : T.coe ≃g (⊤ : SimpleGraph (Fin s))) :
    ∃! i : Fin (dcellOrder m n + 1), T.verts ⊆ dcellSubcell m n i := by
  let u : DCellVertex (m + 1) n := (e.symm ⟨0, by omega⟩).1
  let v : DCellVertex (m + 1) n := (e.symm ⟨1, by omega⟩).1
  let w : DCellVertex (m + 1) n := (e.symm ⟨2, by omega⟩).1
  have hu : u ∈ T.verts := (e.symm ⟨0, by omega⟩).2
  have hv : v ∈ T.verts := (e.symm ⟨1, by omega⟩).2
  have hw : w ∈ T.verts := (e.symm ⟨2, by omega⟩).2
  have huv : u ≠ v := fun h => by
    have hval := congrArg Fin.val (e.symm.injective (Subtype.ext h))
    change 0 = 1 at hval
    omega
  have huw : u ≠ w := fun h => by
    have hval := congrArg Fin.val (e.symm.injective (Subtype.ext h))
    change 0 = 2 at hval
    omega
  have hvw : v ≠ w := fun h => by
    have hval := congrArg Fin.val (e.symm.injective (Subtype.ext h))
    change 1 = 2 at hval
    omega
  have h_not_two : ∀ {a b c : DCellVertex (m + 1) n},
      a ∈ T.verts → b ∈ T.verts → c ∈ T.verts → a ≠ b → c.1 ≠ a.1 → c.1 ≠ b.1 → False := by
    intro a b c ha hb hc hab hca hcb
    have hca_adj : (dcellGraph (m + 1) n).Adj c a :=
      adj_of_iso_top e hc ha (fun h => hca (congrArg Prod.fst h))
    have hcb_adj : (dcellGraph (m + 1) n).Adj c b :=
      adj_of_iso_top e hc hb (fun h => hcb (congrArg Prod.fst h))
    exact hab (((dcellGraph_adj_of_fst_ne_iff hca).mp hca_adj).trans
      ((dcellGraph_adj_of_fst_ne_iff hcb).mp hcb_adj).symm)
  have huv_fst : u.1 = v.1 := by
    by_contra huv1
    by_cases hwu1 : w.1 = u.1
    · exact h_not_two hu hw hv huw (Ne.symm huv1) (hwu1 ▸ Ne.symm huv1)
    · by_cases hwv1 : w.1 = v.1
      · exact h_not_two hv hw hu hvw huv1 (hwv1 ▸ huv1)
      · exact h_not_two hu hv hw huv hwu1 hwv1
  refine ⟨u.1, fun z hz => ?_, fun j hj => ?_⟩
  · rw [mem_dcellSubcell]
    by_contra hzu
    exact h_not_two hu hv hz huv hzu (huv_fst ▸ hzu)
  · exact (mem_dcellSubcell.mp (hj hu)).symm

private def subcellPullSubgraph {m n : ℕ} (i : Fin (dcellOrder m n + 1))
    (T : (dcellGraph (m + 1) n).Subgraph) : (dcellGraph m n).Subgraph where
  verts := {u' : DCellVertex m n | (i, u') ∈ T.verts}
  Adj u' v' := T.Adj (i, u') (i, v')
  adj_sub h := by
    have hadj := T.adj_sub h
    rw [dcellGraph_succ_adj] at hadj
    rcases hadj with ⟨_, h0⟩ | ⟨hlt, _, _⟩ | ⟨hlt, _, _⟩
    · exact h0
    · exact absurd rfl (ne_of_lt hlt)
    · exact absurd rfl (ne_of_lt hlt)
  edge_vert h := T.edge_vert h
  symm := ⟨fun _ _ h => T.symm.symm _ _ h⟩

private def subcellPullIso {m n : ℕ} {i : Fin (dcellOrder m n + 1)}
    {T : (dcellGraph (m + 1) n).Subgraph} (hTi : T.verts ⊆ dcellSubcell m n i) :
    (subcellPullSubgraph i T).coe ≃g T.coe where
  toFun x := ⟨(i, x.1), x.2⟩
  invFun y := ⟨y.1.2, by
    have hy : y.1.1 = i := mem_dcellSubcell.mp (hTi y.2)
    change (i, y.1.2) ∈ T.verts
    have heq : (i, y.1.2) = y.1 := Prod.ext hy.symm rfl
    exact heq ▸ y.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv y := Subtype.ext (Prod.ext (mem_dcellSubcell.mp (hTi y.2)).symm rfl)
  map_rel_iff' := Iff.rfl

private theorem mem_subgraphSetVerts_subcellPull {m n : ℕ} {i : Fin (dcellOrder m n + 1)}
    {F_i : Set (dcellGraph (m + 1) n).Subgraph} {u' : DCellVertex m n} :
    u' ∈ subgraphSetVerts (subcellPullSubgraph i '' F_i) ↔ (i, u') ∈ subgraphSetVerts F_i := by
  simp only [mem_subgraphSetVerts, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, hu'⟩
    exact ⟨T, hT, hu'⟩
  · rintro ⟨T, hT, hu'⟩
    exact ⟨subcellPullSubgraph i T, ⟨T, hT, rfl⟩, hu'⟩

/-! ### 3. Subcell Reachability and Non-Subsingleton Complement -/

private theorem reachable_in_intact_subcell {m n : ℕ} (hn : 2 ≤ n)
    {S : Set (DCellVertex (m + 1) n)} {k : Fin (dcellOrder m n + 1)}
    (hk : Disjoint S (dcellSubcell m n k)) {u v : DCellVertex (m + 1) n}
    (hu : u ∈ dcellSubcell m n k) (hv : v ∈ dcellSubcell m n k)
    (huS : u ∉ S) (hvS : v ∉ S) :
    ((dcellGraph (m + 1) n).induce Sᶜ).Reachable ⟨u, huS⟩ ⟨v, hvS⟩ := by
  obtain ⟨p⟩ := (connected_dcellGraph hn).preconnected u.2 v.2
  let f : dcellGraph m n →g (dcellGraph (m + 1) n).induce Sᶜ :=
    { toFun := fun w =>
        ⟨(k, w), Set.disjoint_right.mp hk (mem_dcellSubcell.mpr rfl)⟩
      map_rel' := by
        intro a b hab
        change (dcellGraph (m + 1) n).Adj (k, a) (k, b)
        rw [dcellGraph_succ_adj]
        exact Or.inl ⟨rfl, hab⟩ }
  have hreach := p.map f
  have hsrc : f u.2 = ⟨u, huS⟩ := Subtype.ext (Prod.ext (mem_dcellSubcell.mp hu).symm rfl)
  have hdst : f v.2 = ⟨v, hvS⟩ := Subtype.ext (Prod.ext (mem_dcellSubcell.mp hv).symm rfl)
  exact ⟨hsrc ▸ hdst ▸ hreach⟩

private theorem reachable_to_base_of_intact {m n : ℕ} (hn : 2 ≤ n)
    {S : Set (DCellVertex (m + 1) n)} {k₀ : Fin (dcellOrder m n + 1)}
    (hk₀ : Disjoint S (dcellSubcell m n k₀))
    {r : DCellVertex (m + 1) n} (hr : r ∈ dcellSubcell m n k₀) (hrS : r ∉ S)
    {k : Fin (dcellOrder m n + 1)} (hk : Disjoint S (dcellSubcell m n k))
    {w : DCellVertex (m + 1) n} (hw : w ∈ dcellSubcell m n k) (hwS : w ∉ S) :
    ((dcellGraph (m + 1) n).induce Sᶜ).Reachable ⟨w, hwS⟩ ⟨r, hrS⟩ := by
  by_cases hkk₀ : k = k₀
  · subst hkk₀
    exact reachable_in_intact_subcell hn hk₀ hw hr hwS hrS
  · obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, _⟩ := existsUnique_crossEdge_dcellGraph hkk₀
    have haC : a ∈ dcellSubcell m n k := mem_dcellSubcell.mpr ha
    have hbC : b ∈ dcellSubcell m n k₀ := mem_dcellSubcell.mpr hb
    have haS : a ∉ S := Set.disjoint_right.mp hk haC
    have hbS : b ∉ S := Set.disjoint_right.mp hk₀ hbC
    have h1 := reachable_in_intact_subcell hn hk hw haC hwS haS
    have h2 : ((dcellGraph (m + 1) n).induce Sᶜ).Reachable ⟨a, haS⟩ ⟨b, hbS⟩ :=
      SimpleGraph.Adj.reachable hab
    have h3 := reachable_in_intact_subcell hn hk₀ hbC hr hbS hrS
    exact (h1.trans h2).trans h3

private theorem not_subsingleton_compl_of_intact {m n : ℕ} (hn : 2 ≤ n)
    {S : Set (DCellVertex (m + 1) n)} {k₀ : Fin (dcellOrder m n + 1)}
    (hk₀ : Disjoint S (dcellSubcell m n k₀)) :
    ¬ Subsingleton ↑(Sᶜ : Set (DCellVertex (m + 1) n)) := by
  intro hsub
  have h1 : (Sᶜ).encard ≤ 1 := by
    rw [← ENat.card_coe_set_eq]
    exact ENat.card_le_one
  have hle : (dcellSubcell m n k₀).encard ≤ (Sᶜ).encard :=
    Set.encard_le_encard hk₀.symm.subset_compl_right
  rw [encard_dcellSubcell] at hle
  have h2 : (2 : ℕ∞) ≤ (dcellOrder m n : ℕ∞) := Nat.cast_le.mpr (dcellOrder_ge_two hn)
  have h21 : (2 : ℕ∞) ≤ 1 := h2.trans (hle.trans h1)
  exact absurd h21 (by decide)

/-! ### 4. Lower Bound on Clique-Structure Connectivity -/

/-- Lower bound on the $K_s$-structure connectivity of $D_{m, n}$:
$\lceil (n - 1) / s \rceil + m \le \kappa(D_{m, n}; K_s)$ for $n \ge 2$ and
$3 \le s \le n - 1$. -/
theorem structureConnectivity_dcellGraph_clique_ge {m n s : ℕ}
    (hn : 2 ≤ n) (hs : 3 ≤ s) (hsn : s ≤ n - 1) :
    (((n - 1 + (s - 1)) / s + m : ℕ) : ℕ∞) ≤
      (dcellGraph m n).structureConnectivity (⊤ : SimpleGraph (Fin s)) := by
  induction m with
  | zero =>
    rw [le_structureConnectivity_iff]
    intro F hF
    have hF_iso := (isStructureCut_iff _ _ _).mp hF
    have hvc : ((n - 1 : ℕ) : ℕ∞) ≤ (subgraphSetVerts F).encard := by
      have h1 := hF_iso.1.isVertexCut.vertexConnectivity_le
      rwa [vertexConnectivity_dcellGraph hn, Nat.zero_add] at h1
    have hverts : (subgraphSetVerts F).encard ≤ (s : ℕ∞) * F.encard :=
      encard_subgraphSetVerts_le_mul fun T hTF => by
        obtain ⟨e⟩ := hF_iso.2 T hTF
        exact (encard_verts_eq_of_iso_top e).le
    have hdiv := natCast_ceil_div_le_of_mul_ge (by omega : 0 < s) (hvc.trans hverts)
    have heq : (n - 1 + s - 1) / s = (n - 1 + (s - 1)) / s + 0 := by
      have hsub : n - 1 + s - 1 = n - 1 + (s - 1) := by omega
      rw [hsub, Nat.add_zero]
    simpa [heq] using hdiv
  | succ m ih =>
    classical
    let q : ℕ := (n - 1 + (s - 1)) / s + m
    have hq_pos : 1 ≤ q := Nat.le_add_right_of_le (Nat.div_pos (by omega) (by omega))
    have h_step : (((n - 1 + (s - 1)) / s + (m + 1) : ℕ) : ℕ∞) = ((q + 1 : ℕ) : ℕ∞) := by
      exact_mod_cast (show (n - 1 + (s - 1)) / s + (m + 1) = q + 1 by omega)
    rw [h_step, le_structureConnectivity_iff]
    intro F hF
    have hF_cut := (isStructureCut_iff _ _ _).mp hF
    by_contra! hlt
    have hF_fin : F.Finite := Set.encard_lt_top_iff.mp (lt_of_lt_of_le hlt le_top)
    have hF_ncard : F.ncard ≤ q := by
      have hlt' : (F.ncard : ℕ∞) < ((q + 1 : ℕ) : ℕ∞) := by
        rwa [Set.Finite.cast_ncard_eq hF_fin]
      exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt')
    let F_sub (i : Fin (dcellOrder m n + 1)) : Set (dcellGraph (m + 1) n).Subgraph :=
      {T ∈ F | T.verts ⊆ dcellSubcell m n i}
    by_cases hfull : ∃ i : Fin (dcellOrder m n + 1), q ≤ (F_sub i).ncard
    · obtain ⟨i, hi⟩ := hfull
      have hsub_F : F_sub i ⊆ F := fun _ h => h.1
      have hFeq : F_sub i = F :=
        Set.eq_of_subset_of_ncard_le hsub_F (le_trans hF_ncard hi) hF_fin
      have hverts_sub : subgraphSetVerts F ⊆ dcellSubcell m n i := by
        intro u hu
        rcases mem_subgraphSetVerts.mp hu with ⟨T, hTF, huT⟩
        exact (hFeq ▸ hTF).2 huT
      have hdisj_ne : ∀ {j : Fin (dcellOrder m n + 1)}, j ≠ i →
          Disjoint (subgraphSetVerts F) (dcellSubcell m n j) := fun hji =>
        Set.disjoint_of_subset_left hverts_sub (dcellSubcell_disjoint hji.symm)
      have horder2 : 2 ≤ dcellOrder m n := dcellOrder_ge_two hn
      let j₀ : Fin (dcellOrder m n + 1) := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hj₀_ne : j₀ ≠ i := by
        intro heq
        have hval := congrArg Fin.val heq
        by_cases h0 : i.1 = 0
        · simp [j₀, h0] at hval
        · simp [j₀, h0] at hval; omega
      let r : DCellVertex (m + 1) n := (j₀, dcellZero m n (by omega))
      have hrC : r ∈ dcellSubcell m n j₀ := mem_dcellSubcell.mpr rfl
      have hrS : r ∉ subgraphSetVerts F :=
        Set.disjoint_right.mp (hdisj_ne hj₀_ne) hrC
      have hpre : ((dcellGraph (m + 1) n).induce (subgraphSetVerts F)ᶜ).Preconnected := by
        have hall : ∀ x : ↑((subgraphSetVerts F)ᶜ : Set (DCellVertex (m + 1) n)),
            ((dcellGraph (m + 1) n).induce (subgraphSetVerts F)ᶜ).Reachable x ⟨r, hrS⟩ := by
          rintro ⟨u, huS⟩
          by_cases hui : u.1 = i
          · have hout_ne : (dcellOutsideNeighbor u).1 ≠ i := by
              rw [← hui]
              exact dcellOutsideNeighbor_fst_ne u
            have hout_disj := hdisj_ne hout_ne
            have houtS : dcellOutsideNeighbor u ∉ subgraphSetVerts F :=
              Set.disjoint_right.mp hout_disj (mem_dcellSubcell.mpr rfl)
            have h1 : ((dcellGraph (m + 1) n).induce (subgraphSetVerts F)ᶜ).Reachable
                ⟨u, huS⟩ ⟨dcellOutsideNeighbor u, houtS⟩ :=
              SimpleGraph.Adj.reachable (dcellOutsideNeighbor_adj u)
            exact h1.trans (reachable_to_base_of_intact hn (hdisj_ne hj₀_ne) hrC hrS
              hout_disj (mem_dcellSubcell.mpr rfl) houtS)
          · exact reachable_to_base_of_intact hn (hdisj_ne hj₀_ne) hrC hrS
              (hdisj_ne hui) (mem_dcellSubcell.mpr rfl) huS
        intro a b
        exact (hall a).trans (hall b).symm
      have hnotsub := not_subsingleton_compl_of_intact hn (hdisj_ne hj₀_ne)
      rcases hF_cut.1.not_preconnected_or_subsingleton with hnp | hsub
      · exact hnp hpre
      · exact hnotsub hsub
    · push Not at hfull
      let subcellOf (T : (dcellGraph (m + 1) n).Subgraph) : Fin (dcellOrder m n + 1) :=
        if h : ∃ i, T.verts ⊆ dcellSubcell m n i then h.choose else 0
      have hsubcell_spec : ∀ T ∈ F,
          T.verts ⊆ dcellSubcell m n (subcellOf T) ∧
          ∀ j, T.verts ⊆ dcellSubcell m n j → subcellOf T = j := by
        intro T hTF
        obtain ⟨e⟩ := hF_cut.2 T hTF
        obtain ⟨i, hi, huniq⟩ := clique_subset_dcellSubcell hs e
        have hch : subcellOf T = i := by
          dsimp only [subcellOf]
          split_ifs with h
          · exact huniq h.choose h.choose_spec
          · exact (h ⟨i, hi⟩).elim
        refine ⟨hch ▸ hi, fun j hj => hch.trans (huniq j hj).symm⟩
      let X : Set (Fin (dcellOrder m n + 1)) := subcellOf '' F
      have hX_lt : X.ncard < dcellOrder m n + 1 := by
        have h1 : X.ncard ≤ F.ncard := Set.ncard_image_le hF_fin
        have h2 : q < dcellOrder m n := ceil_div_add_lt_dcellOrder hs hsn
        omega
      have hk₀_exists : ∃ k₀ : Fin (dcellOrder m n + 1), k₀ ∉ X := by
        by_contra hall
        push Not at hall
        have hXuniv : X = Set.univ := Set.eq_univ_of_forall hall
        rw [hXuniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hX_lt
        exact lt_irrefl _ hX_lt
      obtain ⟨k₀, hk₀X⟩ := hk₀_exists
      have hdisj_of_not_mem : ∀ {k : Fin (dcellOrder m n + 1)}, k ∉ X →
          Disjoint (subgraphSetVerts F) (dcellSubcell m n k) := by
        intro k hkX
        rw [Set.disjoint_left]
        intro u hu huC
        rcases mem_subgraphSetVerts.mp hu with ⟨T, hTF, huT⟩
        have h1 : u.1 = subcellOf T := mem_dcellSubcell.mp ((hsubcell_spec T hTF).1 huT)
        have h2 : u.1 = k := mem_dcellSubcell.mp huC
        exact hkX ⟨T, hTF, h1.symm.trans h2⟩
      have hk₀_disj := hdisj_of_not_mem hk₀X
      let r : DCellVertex (m + 1) n := (k₀, dcellZero m n (by omega))
      have hrC : r ∈ dcellSubcell m n k₀ := mem_dcellSubcell.mpr rfl
      have hrS : r ∉ subgraphSetVerts F := Set.disjoint_right.mp hk₀_disj hrC
      have h_subcell_reach : ∀ {i : Fin (dcellOrder m n + 1)} {u v : DCellVertex (m + 1) n}
          (huC : u ∈ dcellSubcell m n i) (hvC : v ∈ dcellSubcell m n i)
          (huS : u ∉ subgraphSetVerts F) (hvS : v ∉ subgraphSetVerts F),
          ((dcellGraph (m + 1) n).induce (subgraphSetVerts F)ᶜ).Reachable
            ⟨u, huS⟩ ⟨v, hvS⟩ := by
        intro i u v huC hvC huS hvS
        let F_i' : Set (dcellGraph m n).Subgraph := subcellPullSubgraph i '' F_sub i
        have hFi_sub_F : F_sub i ⊆ F := fun _ h => h.1
        have hFi_fin : (F_sub i).Finite := hF_fin.subset hFi_sub_F
        have hFi'_lt : F_i'.encard < (q : ℕ∞) := by
          have h1 : F_i'.encard ≤ (F_sub i).encard := Set.encard_image_le _ _
          have h2 : (F_sub i).encard < (q : ℕ∞) := by
            rw [← Set.Finite.cast_ncard_eq hFi_fin]
            exact Nat.cast_lt.mpr (hfull i)
          exact lt_of_le_of_lt h1 h2
        have hnot_cut : ¬ (dcellGraph m n).IsStructureCut (⊤ : SimpleGraph (Fin s)) F_i' :=
          fun hcut => (lt_of_lt_of_le hFi'_lt ih).not_ge (structureConnectivity_le_encard hcut)
        have h_iso_all : ∀ T' ∈ F_i', Nonempty (T'.coe ≃g (⊤ : SimpleGraph (Fin s))) := by
          rintro T' ⟨T, hTi, rfl⟩
          obtain ⟨e⟩ := hF_cut.2 T hTi.1
          exact ⟨(subcellPullIso hTi.2).trans e⟩
        have hverts_eq : subgraphSetVerts F_i' = {w | (i, w) ∈ subgraphSetVerts F} := by
          ext w
          rw [mem_subgraphSetVerts_subcellPull]
          simp only [Set.mem_ofPred_eq, mem_subgraphSetVerts]
          constructor
          · rintro ⟨T, hTi, hw⟩
            exact ⟨T, hTi.1, hw⟩
          · rintro ⟨T, hTF, hw⟩
            refine ⟨T, ⟨hTF, ?_⟩, hw⟩
            have hTsub := (hsubcell_spec T hTF).1
            have h1 : i = subcellOf T := mem_dcellSubcell.mp (hTsub hw)
            exact h1 ▸ hTsub
        have hFi'_verts_lt : (subgraphSetVerts F_i').encard < (dcellOrder m n : ℕ∞) := by
          have hmul : (subgraphSetVerts F_i').encard ≤ (s : ℕ∞) * F_i'.encard :=
            encard_subgraphSetVerts_le_mul fun T' hT' => by
              obtain ⟨e⟩ := h_iso_all T' hT'
              exact (encard_verts_eq_of_iso_top e).le
          have hFi'_le : F_i'.encard ≤ ((q - 1 : ℕ) : ℕ∞) := by
            have h1 : F_i'.encard ≤ (F_sub i).encard := Set.encard_image_le _ _
            have h2 : (F_sub i).encard ≤ ((q - 1 : ℕ) : ℕ∞) := by
              rw [← Set.Finite.cast_ncard_eq hFi_fin]
              exact Nat.cast_le.mpr (by have := hfull i; omega)
            exact le_trans h1 h2
          have hbound : s * (q - 1) < dcellOrder m n := by
            have hlt_ord := mul_pred_ceil_div_add_one_lt_dcellOrder (m := m) hs hsn
            change s * (q - 1) + 1 < dcellOrder m n at hlt_ord
            omega
          calc (subgraphSetVerts F_i').encard
              ≤ (s : ℕ∞) * F_i'.encard := hmul
            _ ≤ (s : ℕ∞) * ((q - 1 : ℕ) : ℕ∞) := mul_le_mul_right hFi'_le _
            _ < (dcellOrder m n : ℕ∞) := by norm_cast
        have hcompl_ne : (subgraphSetVerts F_i')ᶜ.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
          rw [hemp, Set.encard_univ, enatCard_dcellVertex] at hFi'_verts_lt
          exact lt_irrefl _ hFi'_verts_lt
        have hpre_i : ((dcellGraph m n).induce (subgraphSetVerts F_i')ᶜ).Preconnected := by
          by_contra hnp
          apply hnot_cut
          rw [isStructureCut_iff, isSubgraphCut_iff,
            isVertexCut_iff_not_preconnected_or_subsingleton]
          exact ⟨⟨hcompl_ne, Or.inl hnp⟩, h_iso_all⟩
        have hu2 : u.2 ∈ (subgraphSetVerts F_i')ᶜ := by
          rw [Set.mem_compl_iff, hverts_eq, Set.mem_ofPred_eq]
          have heq : (i, u.2) = u := Prod.ext (mem_dcellSubcell.mp huC).symm rfl
          exact heq.symm ▸ huS
        have hv2 : v.2 ∈ (subgraphSetVerts F_i')ᶜ := by
          rw [Set.mem_compl_iff, hverts_eq, Set.mem_ofPred_eq]
          have heq : (i, v.2) = v := Prod.ext (mem_dcellSubcell.mp hvC).symm rfl
          exact heq.symm ▸ hvS
        obtain ⟨p⟩ := hpre_i ⟨u.2, hu2⟩ ⟨v.2, hv2⟩
        let liftHom : (dcellGraph m n).induce (subgraphSetVerts F_i')ᶜ →g
            (dcellGraph (m + 1) n).induce (subgraphSetVerts F)ᶜ :=
          { toFun := fun x => ⟨(i, x.1), fun hmem =>
              x.2 ((Set.ext_iff.mp hverts_eq x.1).mpr hmem)⟩
            map_rel' := by
              intro a b hab
              change (dcellGraph (m + 1) n).Adj (i, a.1) (i, b.1)
              rw [dcellGraph_succ_adj]
              exact Or.inl ⟨rfl, hab⟩ }
        have hreach := p.map liftHom
        have hsrc : liftHom ⟨u.2, hu2⟩ = ⟨u, huS⟩ :=
          Subtype.ext (Prod.ext (mem_dcellSubcell.mp huC).symm rfl)
        have hdst : liftHom ⟨v.2, hv2⟩ = ⟨v, hvS⟩ :=
          Subtype.ext (Prod.ext (mem_dcellSubcell.mp hvC).symm rfl)
        exact ⟨hsrc ▸ hdst ▸ hreach⟩
      have h_escape : ∀ i : Fin (dcellOrder m n + 1),
          ∃ x ∈ dcellSubcell m n i,
            x ∉ subgraphSetVerts F ∧ (dcellOutsideNeighbor x).1 ∉ X := by
        intro i
        let A : Set (DCellVertex (m + 1) n) := subgraphSetVerts F ∩ dcellSubcell m n i
        let B : Set (DCellVertex (m + 1) n) :=
          {x ∈ dcellSubcell m n i | (dcellOutsideNeighbor x).1 ∈ X}
        have hFi_sub_F : F_sub i ⊆ F := fun _ h => h.1
        have hFi_fin : (F_sub i).Finite := hF_fin.subset hFi_sub_F
        have hA_sub : A ⊆ subgraphSetVerts (F_sub i) := by
          intro x ⟨hxF, hxC⟩
          rcases mem_subgraphSetVerts.mp hxF with ⟨T, hTF, hxT⟩
          refine mem_subgraphSetVerts.mpr ⟨T, ⟨hTF, ?_⟩, hxT⟩
          have h1 := mem_dcellSubcell.mp ((hsubcell_spec T hTF).1 hxT)
          have h2 := mem_dcellSubcell.mp hxC
          exact (h1.symm.trans h2) ▸ (hsubcell_spec T hTF).1
        have hA_le : A.ncard ≤ s * (F_sub i).ncard := by
          have hmul : (subgraphSetVerts (F_sub i)).encard ≤ (s : ℕ∞) * (F_sub i).encard :=
            encard_subgraphSetVerts_le_mul fun T hTi => by
              obtain ⟨e⟩ := hF_cut.2 T hTi.1
              exact (encard_verts_eq_of_iso_top e).le
          have hA_enc : A.encard ≤ ((s * (F_sub i).ncard : ℕ) : ℕ∞) := by
            calc A.encard ≤ (subgraphSetVerts (F_sub i)).encard := Set.encard_le_encard hA_sub
              _ ≤ (s : ℕ∞) * (F_sub i).encard := hmul
              _ = ((s * (F_sub i).ncard : ℕ) : ℕ∞) := by
                  rw [← Set.Finite.cast_ncard_eq hFi_fin]; norm_cast
          rw [← Set.Finite.cast_ncard_eq (Set.toFinite A)] at hA_enc
          exact Nat.cast_le.mp hA_enc
        have hX_diff_sub : X \ {i} ⊆ subcellOf '' (F \ F_sub i) := by
          intro j ⟨⟨T, hTF, hTj⟩, hji⟩
          refine ⟨T, ⟨hTF, fun hTi => ?_⟩, hTj⟩
          exact hji (hTj.symm.trans ((hsubcell_spec T hTF).2 i hTi.2))
        have hB_le : B.ncard ≤ F.ncard - (F_sub i).ncard := by
          have hB_le_X : B.ncard ≤ (X \ {i}).ncard := by
            rw [Set.ncard_eq_toFinset_card' B, Set.ncard_eq_toFinset_card' (X \ {i})]
            refine Finset.card_le_card_of_injOn (fun x => (dcellOutsideNeighbor x).1) ?_ ?_
            · intro x hx
              simp only [Finset.mem_coe, Set.mem_toFinset, Set.mem_sdiff,
                Set.mem_singleton_iff] at hx ⊢
              exact ⟨hx.2, fun hEq =>
                dcellOutsideNeighbor_fst_ne x (hEq.trans (mem_dcellSubcell.mp hx.1).symm)⟩
            · intro x hx y hy hxy
              simp only [Finset.mem_coe, Set.mem_toFinset] at hx hy
              exact dcellOutsideNeighbor_inj_fst_on_subcell
                ((mem_dcellSubcell.mp hx.1).trans (mem_dcellSubcell.mp hy.1).symm) hxy
          have hX_le_diff : (X \ {i}).ncard ≤ (F \ F_sub i).ncard :=
            le_trans (Set.ncard_le_ncard hX_diff_sub (Set.toFinite _))
              (Set.ncard_image_le hF_fin.sdiff)
          have hsum := Set.ncard_sdiff_add_ncard_of_subset hFi_sub_F hF_fin
          omega
        have hAB_lt : (A ∪ B).ncard < (dcellSubcell m n i).ncard := by
          rw [ncard_dcellSubcell]
          have hFi_lt : (F_sub i).ncard < q := hfull i
          have hFi_le_F : (F_sub i).ncard ≤ F.ncard := Set.ncard_le_ncard hFi_sub_F hF_fin
          have hs1 : 1 ≤ s := by omega
          have hbound : s * (F_sub i).ncard + (F.ncard - (F_sub i).ncard) ≤
              s * (q - 1) + 1 := by
            have h_eq : s * (F_sub i).ncard + (F.ncard - (F_sub i).ncard) =
                (s - 1) * (F_sub i).ncard + F.ncard := by
              have h1 : (s - 1 + 1) * (F_sub i).ncard =
                  (s - 1) * (F_sub i).ncard + (F_sub i).ncard := by
                rw [Nat.add_mul, Nat.one_mul]
              rw [Nat.sub_add_cancel hs1] at h1
              omega
            have h_rhs : (s - 1) * (q - 1) + q = s * (q - 1) + 1 := by
              have h1 : (s - 1 + 1) * (q - 1) = (s - 1) * (q - 1) + (q - 1) := by
                rw [Nat.add_mul, Nat.one_mul]
              rw [Nat.sub_add_cancel hs1] at h1
              omega
            have hmul_le : (s - 1) * (F_sub i).ncard ≤ (s - 1) * (q - 1) :=
              Nat.mul_le_mul_left _ (by omega)
            omega
          have hlt_ord := mul_pred_ceil_div_add_one_lt_dcellOrder (m := m) hs hsn
          change s * (q - 1) + 1 < dcellOrder m n at hlt_ord
          calc (A ∪ B).ncard ≤ A.ncard + B.ncard := Set.ncard_union_le A B
            _ ≤ s * (F_sub i).ncard + (F.ncard - (F_sub i).ncard) := Nat.add_le_add hA_le hB_le
            _ ≤ s * (q - 1) + 1 := hbound
            _ < dcellOrder m n := hlt_ord
        have hAB_sub : A ∪ B ⊆ dcellSubcell m n i :=
          Set.union_subset Set.inter_subset_right (fun _ hx => hx.1)
        have hssub : A ∪ B ⊂ dcellSubcell m n i := by
          refine Set.ssubset_iff_subset_ne.mpr ⟨hAB_sub, fun heq => ?_⟩
          rw [heq] at hAB_lt
          exact lt_irrefl _ hAB_lt
        obtain ⟨x, hxC, hxAB⟩ := Set.exists_of_ssubset hssub
        exact ⟨x, hxC, fun hxS => hxAB (Or.inl ⟨hxS, hxC⟩),
          fun hxX => hxAB (Or.inr ⟨hxC, hxX⟩)⟩
      have hpre : ((dcellGraph (m + 1) n).induce (subgraphSetVerts F)ᶜ).Preconnected := by
        have hall : ∀ x : ↑((subgraphSetVerts F)ᶜ : Set (DCellVertex (m + 1) n)),
            ((dcellGraph (m + 1) n).induce (subgraphSetVerts F)ᶜ).Reachable x ⟨r, hrS⟩ := by
          rintro ⟨u, huS⟩
          obtain ⟨x, hxC, hxS, hxX⟩ := h_escape u.1
          have h1 := h_subcell_reach (mem_dcellSubcell.mpr rfl) hxC huS hxS
          have hout_disj := hdisj_of_not_mem hxX
          have houtS : dcellOutsideNeighbor x ∉ subgraphSetVerts F :=
            Set.disjoint_right.mp hout_disj (mem_dcellSubcell.mpr rfl)
          have h2 : ((dcellGraph (m + 1) n).induce (subgraphSetVerts F)ᶜ).Reachable
              ⟨x, hxS⟩ ⟨dcellOutsideNeighbor x, houtS⟩ :=
            SimpleGraph.Adj.reachable (dcellOutsideNeighbor_adj x)
          exact (h1.trans h2).trans (reachable_to_base_of_intact hn hk₀_disj hrC hrS
            hout_disj (mem_dcellSubcell.mpr rfl) houtS)
        intro a b
        exact (hall a).trans (hall b).symm
      have hnotsub := not_subsingleton_compl_of_intact hn hk₀_disj
      rcases hF_cut.1.not_preconnected_or_subsingleton with hnp | hsub
      · exact hnp hpre
      · exact hnotsub hsub

/-! ### 5. Upper Bound Construction -/

private def cliqueSubgraph {V : Type*} {s : ℕ} (G : SimpleGraph V) (f : Fin s → V)
    (hadj : ∀ a b : Fin s, a ≠ b → G.Adj (f a) (f b)) :
    G.Subgraph where
  verts := Set.range f
  Adj u v := u ∈ Set.range f ∧ v ∈ Set.range f ∧ u ≠ v
  adj_sub := by
    rintro u v ⟨⟨a, rfl⟩, ⟨b, rfl⟩, hne⟩
    exact hadj a b (fun h => hne (congrArg f h))
  edge_vert := fun ⟨hu, _, _⟩ => hu
  symm := ⟨fun _ _ ⟨hu, hv, hne⟩ => ⟨hv, hu, hne.symm⟩⟩

private noncomputable def cliqueSubgraphIso {V : Type*} {s : ℕ} (G : SimpleGraph V)
    (f : Fin s → V) (hf : Function.Injective f)
    (hadj : ∀ a b : Fin s, a ≠ b → G.Adj (f a) (f b)) :
    (cliqueSubgraph G f hadj).coe ≃g (⊤ : SimpleGraph (Fin s)) :=
  ({ toEquiv := show Fin s ≃ ↑(cliqueSubgraph G f hadj).verts from Equiv.ofInjective f hf
     map_rel_iff' := by
       intro a b
       change (cliqueSubgraph G f hadj).Adj (Equiv.ofInjective f hf a).1
           (Equiv.ofInjective f hf b).1 ↔ (⊤ : SimpleGraph (Fin s)).Adj a b
       simp only [Equiv.ofInjective_apply, SimpleGraph.top_adj]
       constructor
       · rintro ⟨_, _, hne⟩ hab
         exact hne (congrArg f hab)
       · intro hab
         exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩, fun h => hab (hf h)⟩ } :
    (⊤ : SimpleGraph (Fin s)) ≃g (cliqueSubgraph G f hadj).coe).symm

private def liftSubcellSubgraph {m n : ℕ} (i : Fin (dcellOrder m n + 1))
    (T : (dcellGraph m n).Subgraph) : (dcellGraph (m + 1) n).Subgraph where
  verts := (fun u' : DCellVertex m n => (i, u')) '' T.verts
  Adj u v := u.1 = i ∧ v.1 = i ∧ T.Adj u.2 v.2
  adj_sub := fun ⟨hu, hv, hadj⟩ =>
    dcellGraph_succ_adj.mpr (Or.inl ⟨hu.trans hv.symm, T.adj_sub hadj⟩)
  edge_vert := fun ⟨hu, _, hadj⟩ => ⟨_, T.edge_vert hadj, Prod.ext hu.symm rfl⟩
  symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ => ⟨hv, hu, T.symm.symm _ _ hadj⟩⟩

private def liftSubcellIso {m n : ℕ} (i : Fin (dcellOrder m n + 1))
    (T : (dcellGraph m n).Subgraph) :
    (liftSubcellSubgraph i T).coe ≃g T.coe where
  toFun x := ⟨x.1.2, by
    obtain ⟨u', hu', h⟩ := x.2
    exact (congrArg Prod.snd h) ▸ hu'⟩
  invFun y := ⟨(i, y.1), ⟨y.1, y.2, rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    obtain ⟨u', _, h⟩ := x.2
    exact Prod.ext (show i = x.1.1 from congrArg Prod.fst h) rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := by
    intro a b
    obtain ⟨_, _, ha⟩ := a.2
    obtain ⟨_, _, hb⟩ := b.2
    have ha1 : a.1.1 = i := (congrArg Prod.fst ha).symm
    have hb1 : b.1.1 = i := (congrArg Prod.fst hb).symm
    change T.Adj a.1.2 b.1.2 ↔ a.1.1 = i ∧ b.1.1 = i ∧ T.Adj a.1.2 b.1.2
    exact ⟨fun h => ⟨ha1, hb1, h⟩, fun h => h.2.2⟩

private def replaceBot : (m n : ℕ) → DCellVertex m n → Fin n → DCellVertex m n
  | 0, _, _, k => k
  | m + 1, n, (i, u'), k => (i, replaceBot m n u' k)

private theorem replaceBot_fst_succ {m n : ℕ} (i : Fin (dcellOrder m n + 1))
    (u' : DCellVertex m n) (k : Fin n) :
    (replaceBot (m + 1) n (i, u') k).1 = i := rfl

private theorem replaceBot_zero_coord {m n : ℕ} (i : Fin (dcellOrder m n + 1))
    (u' : DCellVertex m n) (k : Fin n) :
    replaceBot (m + 1) n (i, u') k = (i, replaceBot m n u' k) := rfl

private theorem replaceBot_injective {m n : ℕ} (v : DCellVertex m n) :
    Function.Injective (replaceBot m n v) := by
  induction m with
  | zero => exact fun _ _ h => h
  | succ m ih =>
    rcases v with ⟨i, u'⟩
    intro a b hab
    exact ih u' (congrArg Prod.snd hab)

private theorem replaceBot_adj {m n : ℕ} (v : DCellVertex m n) {a b : Fin n} (hab : a ≠ b) :
    (dcellGraph m n).Adj (replaceBot m n v a) (replaceBot m n v b) := by
  induction m with
  | zero =>
    rw [dcellGraph_zero]
    exact hab
  | succ m ih =>
    rcases v with ⟨i, u'⟩
    rw [replaceBot_zero_coord, replaceBot_zero_coord, dcellGraph_succ_adj]
    exact Or.inl ⟨rfl, ih u'⟩

private theorem dcellOutsideNeighbor_dcellZero {m n : ℕ} (hn : 1 ≤ n) :
    dcellOutsideNeighbor (dcellZero (m + 1) n hn) =
      (⟨1, Nat.succ_lt_succ (dcellOrder_pos hn)⟩, dcellZero m n hn) := by
  have hle : (dcellZero (m + 1) n hn).1.1 ≤ (dcellUid m n (dcellZero (m + 1) n hn).2).1 := by
    simp
  obtain ⟨h1, h2⟩ := dcellOutsideNeighbor_of_le hle
  apply Prod.ext
  · apply Fin.ext
    simpa using h1
  · apply (dcellUid m n).injective
    apply Fin.ext
    simpa using h2

private theorem exists_cliqueFamily_isolating_dcellZero {m n s : ℕ}
    (hn : 2 ≤ n) (hs : 3 ≤ s) (hsn : s ≤ n - 1) :
    ∃ F : Set (dcellGraph m n).Subgraph,
      F.encard ≤ (((n - 1 + (s - 1)) / s + m : ℕ) : ℕ∞) ∧
      (∀ T ∈ F, Nonempty (T.coe ≃g (⊤ : SimpleGraph (Fin s)))) ∧
      dcellZero m n (by omega) ∉ subgraphSetVerts F ∧
      (dcellGraph m n).neighborSet (dcellZero m n (by omega)) ⊆ subgraphSetVerts F := by
  induction m with
  | zero =>
    let q₀ : ℕ := (n - 1 + (s - 1)) / s
    let start (i : Fin q₀) : ℕ := min (i.1 * s + 1) (n - s)
    let f (i : Fin q₀) (r : Fin s) : DCellVertex 0 n := ⟨start i + r.1, by
      have h1 : start i ≤ n - s := min_le_right _ _
      omega⟩
    have hf_inj : ∀ i : Fin q₀, Function.Injective (f i) := by
      intro i a b hab
      have hval := congrArg Fin.val hab
      dsimp only [f] at hval
      exact Fin.ext (by omega)
    have hf_adj : ∀ i : Fin q₀, ∀ a b : Fin s, a ≠ b →
        (dcellGraph 0 n).Adj (f i a) (f i b) := by
      intro i a b hab
      rw [dcellGraph_zero, SimpleGraph.top_adj]
      exact (hf_inj i).ne hab
    let T (i : Fin q₀) : (dcellGraph 0 n).Subgraph :=
      cliqueSubgraph (dcellGraph 0 n) (f i) (hf_adj i)
    refine ⟨Set.range T, ?_, ?_, ?_, ?_⟩
    · have hle : (Set.range T).encard ≤ (Set.univ : Set (Fin q₀)).encard := by
        rw [← Set.image_univ]
        exact Set.encard_image_le T Set.univ
      simpa [q₀] using hle
    · rintro _ ⟨i, rfl⟩
      exact ⟨cliqueSubgraphIso (dcellGraph 0 n) (f i) (hf_inj i) (hf_adj i)⟩
    · rw [mem_subgraphSetVerts]
      rintro ⟨_, ⟨i, rfl⟩, ⟨r, hr⟩⟩
      have h1 : 1 ≤ start i := le_min (by omega) (by omega)
      rw [dcellZero_zero] at hr
      have hval := congrArg Fin.val hr
      dsimp only [f] at hval
      omega
    · intro v hv
      rw [mem_neighborSet, dcellGraph_zero, SimpleGraph.top_adj, dcellZero_zero] at hv
      have hv_pos : 1 ≤ v.1 := by
        have hne : v.1 ≠ 0 := fun h => hv (Fin.ext (by simp [h])).symm
        omega
      let i_nat : ℕ := (v.1 - 1) / s
      have hi_lt : i_nat < q₀ := by
        have hle1 : v.1 - 1 ≤ n - 2 := by omega
        have hdiv_le : (v.1 - 1) / s ≤ (n - 2) / s := Nat.div_le_div_right hle1
        have hq₀_eq : q₀ = (n - 2) / s + 1 := by
          have heq : n - 1 + (s - 1) = n - 2 + s := by omega
          change (n - 1 + (s - 1)) / s = (n - 2) / s + 1
          rw [heq, Nat.add_div_right (n - 2) (by omega)]
        omega
      let i : Fin q₀ := ⟨i_nat, hi_lt⟩
      rw [mem_subgraphSetVerts]
      refine ⟨T i, ⟨i, rfl⟩, ?_⟩
      change v ∈ Set.range (f i)
      by_cases hbranch : i.1 * s + 1 ≤ n - s
      · let r : Fin s := ⟨(v.1 - 1) % s, Nat.mod_lt _ (by omega)⟩
        refine ⟨r, Fin.ext ?_⟩
        dsimp only [f]
        have hstart : start i = i.1 * s + 1 := min_eq_left hbranch
        have hdm := Nat.div_add_mod (v.1 - 1) s
        rw [Nat.mul_comm] at hdm
        rw [hstart]
        dsimp only [i, i_nat, r] at *
        omega
      · have his : n - s < i.1 * s + 1 := not_le.mp hbranch
        have hle_v : n - s ≤ v.1 := by
          have hdm := Nat.div_add_mod (v.1 - 1) s
          rw [Nat.mul_comm] at hdm
          dsimp only [i, i_nat] at his
          omega
        let r : Fin s := ⟨v.1 - (n - s), by omega⟩
        refine ⟨r, Fin.ext ?_⟩
        dsimp only [f]
        have hstart : start i = n - s := min_eq_right (by omega)
        rw [hstart]
        change n - s + (v.1 - (n - s)) = v.1
        omega
  | succ m ih =>
    obtain ⟨F, hF_card, hF_iso, hF_zero, hF_nb⟩ := ih
    let i₁ : Fin (dcellOrder m n + 1) := ⟨1, Nat.succ_lt_succ (dcellOrder_pos (by omega))⟩
    let base : DCellVertex (m + 1) n := (i₁, dcellZero m n (by omega))
    let f (r : Fin s) : DCellVertex (m + 1) n :=
      replaceBot (m + 1) n base (Fin.castLE (by omega : s ≤ n) r)
    have hf_inj : Function.Injective f := by
      intro a b hab
      exact Fin.castLE_injective (by omega : s ≤ n) (replaceBot_injective base hab)
    have hf_adj : ∀ a b : Fin s, a ≠ b → (dcellGraph (m + 1) n).Adj (f a) (f b) := by
      intro a b hab
      exact replaceBot_adj base (fun h => hab (Fin.castLE_injective (by omega : s ≤ n) h))
    let T_new : (dcellGraph (m + 1) n).Subgraph :=
      cliqueSubgraph (dcellGraph (m + 1) n) f hf_adj
    let F_lifted : Set (dcellGraph (m + 1) n).Subgraph := liftSubcellSubgraph 0 '' F
    refine ⟨insert T_new F_lifted, ?_, ?_, ?_, ?_⟩
    · have h1 : (insert T_new F_lifted).encard ≤ F_lifted.encard + 1 :=
        Set.encard_insert_le F_lifted T_new
      have h2 : F_lifted.encard ≤ F.encard := Set.encard_image_le _ _
      have h3 : (((n - 1 + (s - 1)) / s + (m + 1) : ℕ) : ℕ∞) =
          (((n - 1 + (s - 1)) / s + m : ℕ) : ℕ∞) + 1 := by norm_cast
      rw [h3]
      exact h1.trans (add_le_add (h2.trans hF_card) le_rfl)
    · rintro T (rfl | ⟨T₀, hT₀, rfl⟩)
      · exact ⟨cliqueSubgraphIso (dcellGraph (m + 1) n) f hf_inj hf_adj⟩
      · obtain ⟨e⟩ := hF_iso T₀ hT₀
        exact ⟨(liftSubcellIso 0 T₀).trans e⟩
    · rw [mem_subgraphSetVerts]
      rintro ⟨T, (rfl | ⟨T₀, hT₀, rfl⟩), hmem⟩
      · rcases hmem with ⟨r, hr⟩
        rw [dcellZero_succ] at hr
        have hfst := congrArg Prod.fst hr
        have h1 : (f r).1 = i₁ := replaceBot_fst_succ i₁ _ _
        rw [h1] at hfst
        have hval := congrArg Fin.val hfst
        simp [i₁] at hval
      · rcases hmem with ⟨u', hu', hu_eq⟩
        rw [dcellZero_succ] at hu_eq
        have h0 : dcellZero m n (by omega) = u' := congrArg Prod.snd hu_eq.symm
        exact hF_zero (mem_subgraphSetVerts.mpr ⟨T₀, hT₀, h0 ▸ hu'⟩)
    · intro v hv
      rw [mem_neighborSet, dcellZero_succ] at hv
      by_cases hv0 : v.1 = 0
      · have hadj0 : (dcellGraph m n).Adj (dcellZero m n (by omega)) v.2 := by
          rw [dcellGraph_succ_adj] at hv
          rcases hv with ⟨_, h0⟩ | ⟨hlt, _, _⟩ | ⟨hlt, _, _⟩
          · exact h0
          · exact absurd rfl (ne_of_lt (hv0 ▸ hlt))
          · exact absurd rfl (ne_of_lt (hv0 ▸ hlt))
        rcases mem_subgraphSetVerts.mp (hF_nb hadj0) with ⟨T₀, hT₀, hv2⟩
        refine mem_subgraphSetVerts.mpr ⟨liftSubcellSubgraph 0 T₀, Or.inr ⟨T₀, hT₀, rfl⟩, ?_⟩
        exact ⟨v.2, hv2, Prod.ext hv0.symm rfl⟩
      · have hne_fst : ((0, dcellZero m n (by omega)) : DCellVertex (m + 1) n).1 ≠ v.1 :=
          Ne.symm hv0
        have hv_eq := (dcellGraph_adj_of_fst_ne_iff hne_fst).mp hv
        rw [← dcellZero_succ m n (by omega), dcellOutsideNeighbor_dcellZero (by omega)] at hv_eq
        rw [hv_eq]
        refine mem_subgraphSetVerts.mpr ⟨T_new, Or.inl rfl, ?_⟩
        refine ⟨⟨0, by omega⟩, ?_⟩
        dsimp only [f, base]
        rw [replaceBot_zero_coord]
        refine Prod.ext (Fin.ext rfl) ?_
        have hbot : ∀ (k : ℕ) (hk : 1 ≤ n),
            replaceBot k n (dcellZero k n hk) ⟨0, hk⟩ = dcellZero k n hk := by
          intro k hk
          induction k with
          | zero => rw [dcellZero_zero]; rfl
          | succ k ihk => rw [dcellZero_succ, replaceBot_zero_coord, ihk]
        exact hbot m (by omega)

private theorem isVertexCut_of_neighborSet_subset {V : Type*} {G : SimpleGraph V}
    {S : Set V} {u : V} (hu : u ∉ S) (hnb : G.neighborSet u ⊆ S) :
    Sᶜ.Nonempty ∧ G.IsVertexCut S := by
  refine ⟨⟨u, hu⟩, ?_⟩
  rw [isVertexCut_iff_not_preconnected_or_subsingleton]
  by_cases hsub : Subsingleton ↑(Sᶜ : Set V)
  · exact Or.inr hsub
  · left
    intro hpre
    apply hsub
    refine ⟨fun a b => ?_⟩
    suffices h : ∀ x : ↑(Sᶜ : Set V), x = ⟨u, hu⟩ from (h a).trans (h b).symm
    intro x
    obtain ⟨w⟩ := hpre ⟨u, hu⟩ x
    cases w with
    | nil => rfl
    | @cons _ y _ huy _ => exact absurd (hnb huy) y.2

/-- Upper bound on the $K_s$-structure connectivity of $D_{m, n}$:
$\kappa(D_{m, n}; K_s) \le \lceil (n - 1) / s \rceil + m$ for $n \ge 2$ and
$3 \le s \le n - 1$. -/
theorem structureConnectivity_dcellGraph_clique_le {m n s : ℕ}
    (hn : 2 ≤ n) (hs : 3 ≤ s) (hsn : s ≤ n - 1) :
    (dcellGraph m n).structureConnectivity (⊤ : SimpleGraph (Fin s)) ≤
      (((n - 1 + (s - 1)) / s + m : ℕ) : ℕ∞) := by
  obtain ⟨F, hF_card, hF_iso, hF_zero, hF_nb⟩ :=
    exists_cliqueFamily_isolating_dcellZero (m := m) hn hs hsn
  have hcut : (dcellGraph m n).IsStructureCut (⊤ : SimpleGraph (Fin s)) F :=
    (isStructureCut_iff _ _ _).mpr ⟨isSubgraphCut_iff _ _ |>.mpr
      (isVertexCut_of_neighborSet_subset hF_zero hF_nb), hF_iso⟩
  exact (structureConnectivity_le_encard hcut).trans hF_card

/-! ### 6. Exact Clique-Structure Connectivity -/

/-- Exact $K_s$-structure connectivity of the DCell network $D_{m, n}$:
$\kappa(D_{m, n}; K_s) = \lceil (n - 1) / s \rceil + m$ for all $m \ge 0$, $n \ge 2$, and
$3 \le s \le n - 1$. -/
theorem structureConnectivity_dcellGraph_clique_eq {m n s : ℕ}
    (hn : 2 ≤ n) (hs : 3 ≤ s) (hsn : s ≤ n - 1) :
    (dcellGraph m n).structureConnectivity (⊤ : SimpleGraph (Fin s)) =
      (((n - 1 + (s - 1)) / s + m : ℕ) : ℕ∞) :=
  le_antisymm
    (structureConnectivity_dcellGraph_clique_le hn hs hsn)
    (structureConnectivity_dcellGraph_clique_ge hn hs hsn)

end Papers.arxiv_2212_13003
