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
import Mathlib.Tactic.Ring

/-!
# Star-Structure and Star-Substructure Connectivity of DCell

Formalizes Section 3 (star connectivity) of Lina Ba and Heping Zhang,
"The structure connectivity of Data Center Networks" (`arXiv:2212.13003`, `arxiv.tex:192-294`),
establishing Lemma 3.3, Lemma 3.4, and Theorem 3.5:
$$
\kappa(D_{m, n}; K_{1, t}) = \kappa^s(D_{m, n}; K_{1, t}) = \left\lceil \frac{n - 1}{1 + t}
\right\rceil + m
$$
for all $m \ge 0$, $n \ge 2$, and $1 \le t \le m + n - 2$.

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_13003.substructureConnectivity_dcellGraph_star_ge` (Lemma 3.3).
* `Papers.arxiv_2212_13003.structureConnectivity_dcellGraph_star_le` (Lemma 3.4).
* `Papers.arxiv_2212_13003.structureConnectivity_dcellGraph_star_eq` and
  `Papers.arxiv_2212_13003.substructureConnectivity_dcellGraph_star_eq` (Theorem 3.5).
-/

public section

namespace Papers.arxiv_2212_13003

open SimpleGraph Finset

/-! ### 1. Star Subgraph and DCell Neighborhood Helpers -/

private theorem exists_starCenter_of_connected_isContained_starGraph {V W : Type*}
    {G : SimpleGraph V} {r : W} {T : G.Subgraph}
    (hconn : T.Connected) (hsub : T.coe ⊑ starGraph r) :
    ∃ c ∈ T.verts, ∀ v ∈ T.verts, v ≠ c → G.Adj c v := by
  obtain ⟨f⟩ := hsub
  by_cases hsubV : Subsingleton T.verts
  · obtain ⟨c, hc⟩ := hconn.nonempty
    exact ⟨c, hc, fun v hv hne ↦
      absurd (congrArg Subtype.val (hsubV.elim ⟨v, hv⟩ ⟨c, hc⟩)) hne⟩
  · rw [not_subsingleton_iff_nontrivial] at hsubV
    obtain ⟨x, y, hxy⟩ := exists_pair_ne T.verts
    have hcenter : ∃ c : T.verts, f c = r := by
      obtain ⟨p⟩ := hconn x y
      cases p with
      | nil => exact absurd rfl hxy
      | @cons _ z _ hxz _ =>
        have hadj : (starGraph r).Adj (f x) (f z) := f.toHom.map_adj hxz
        rw [starGraph_adj] at hadj
        rcases hadj.2 with hx | hz
        · exact ⟨x, hx⟩
        · exact ⟨z, hz⟩
    obtain ⟨c, hc⟩ := hcenter
    refine ⟨c.1, c.2, fun v hv hne ↦ ?_⟩
    have hvc : (⟨v, hv⟩ : T.verts) ≠ c := fun h ↦ hne (congrArg Subtype.val h)
    have hfv : f ⟨v, hv⟩ ≠ r := fun h ↦ hvc (f.injective (h.trans hc.symm))
    obtain ⟨q⟩ := hconn ⟨v, hv⟩ c
    cases q with
    | nil => exact absurd rfl hvc
    | @cons _ w _ hvw _ =>
      have hadj : (starGraph r).Adj (f ⟨v, hv⟩) (f w) := f.toHom.map_adj hvw
      rw [starGraph_adj] at hadj
      have hfw : f w = r := hadj.2.resolve_left hfv
      have hwc : w = c := f.injective (hfw.trans hc.symm)
      exact (hwc ▸ hvw.adj_sub).symm

private def starSubgraphFromCenter {V : Type*} (G : SimpleGraph V) (c : V) (A : Set V)
    (hA : ∀ v ∈ A, v ≠ c → G.Adj c v) : G.Subgraph where
  verts := insert c A
  Adj x y := (x = c ∧ y ∈ A ∧ y ≠ c) ∨ (y = c ∧ x ∈ A ∧ x ≠ c)
  adj_sub := by
    rintro x y (⟨rfl, hy, hne⟩ | ⟨rfl, hx, hne⟩)
    · exact hA y hy hne
    · exact (hA x hx hne).symm
  edge_vert := by
    rintro x y (⟨rfl, _, _⟩ | ⟨rfl, hx, _⟩)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ hx
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩

private theorem starSubgraphFromCenter_connected {V : Type*} (G : SimpleGraph V) (c : V)
    (A : Set V) (hA : ∀ v ∈ A, v ≠ c → G.Adj c v) :
    (starSubgraphFromCenter G c A hA).Connected := by
  rw [Subgraph.connected_iff]
  refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩, ⟨c, Set.mem_insert c A⟩⟩
  have hreach_c : ∀ z : (starSubgraphFromCenter G c A hA).verts,
      (starSubgraphFromCenter G c A hA).coe.Reachable z ⟨c, Set.mem_insert c A⟩ := by
    rintro ⟨z, hz⟩
    rcases hz with rfl | hzA
    · exact .rfl
    · by_cases hzc : z = c
      · subst hzc; exact .rfl
      · exact SimpleGraph.Adj.reachable (Or.inr ⟨rfl, hzA, hzc⟩)
  exact (hreach_c ⟨x, hx⟩).trans (hreach_c ⟨y, hy⟩).symm

private theorem starSubgraphFromCenter_isContained {V : Type*} {G : SimpleGraph V} {c : V}
    {A : Set V} {hA : ∀ v ∈ A, v ≠ c → G.Adj c v} {t : ℕ}
    (hcard : (A \ {c}).encard ≤ t) :
    (starSubgraphFromCenter G c A hA).coe ⊑ starGraph (none : Option (Fin t)) := by
  classical
  have hfin : (A \ {c}).Finite := Set.finite_of_encard_le_coe hcard
  have hcard_fin : hfin.toFinset.card ≤ t := by
    have h1 : (hfin.toFinset.card : ℕ∞) = (A \ {c}).encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    exact_mod_cast h1.trans_le hcard
  let emb : hfin.toFinset ↪ Fin t :=
    (Finset.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard_fin)
  let f : (starSubgraphFromCenter G c A hA).verts → Option (Fin t) := fun x ↦
    if hx : x.1 = c then none
    else some (emb ⟨x.1, hfin.mem_toFinset.mpr
      ⟨(x.2 : x.1 = c ∨ x.1 ∈ A).resolve_left hx, hx⟩⟩)
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro x y hxy
    rw [starGraph_adj]
    dsimp only [f]
    rcases hxy with ⟨hxc, _, hyc⟩ | ⟨hyc, _, hxc⟩
    · simp [hxc, hyc]
    · simp [hxc, hyc]
  · intro x y heq
    change f x = f y at heq
    dsimp only [f] at heq
    by_cases hx : x.1 = c <;> by_cases hy : y.1 = c
    · exact Subtype.ext (hx.trans hy.symm)
    · simp [hx, hy] at heq
    · simp [hx, hy] at heq
    · simp only [hx, hy, ↓reduceDIte, Option.some.injEq] at heq
      exact Subtype.ext (congrArg (fun z : hfin.toFinset ↦ z.1) (emb.injective heq))

private noncomputable def starSubgraphOfFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V) (L : Finset V)
    (hL : L ⊆ G.neighborFinset c) {t : ℕ} (ht : L.card = t) :
    { T : G.Subgraph //
      T.verts = insert c (L : Set V) ∧
        Nonempty (T.coe ≃g starGraph (none : Option (Fin t))) } := by
  have hnotmem : c ∉ L := fun hc ↦ G.loopless.irrefl c ((G.mem_neighborFinset _ _).mp (hL hc))
  let T : G.Subgraph :=
    { verts := insert c (L : Set V)
      Adj := fun x y ↦ (x = c ∧ y ∈ L) ∨ (y = c ∧ x ∈ L)
      adj_sub := by
        rintro x y (⟨rfl, hy⟩ | ⟨rfl, hx⟩)
        · exact (G.mem_neighborFinset _ _).mp (hL hy)
        · exact ((G.mem_neighborFinset _ _).mp (hL hx)).symm
      edge_vert := by
        rintro x y (⟨rfl, _⟩ | ⟨rfl, hx⟩)
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ hx
      symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩ }
  let eL : L ≃ Fin t := L.equivFinOfCardEq ht
  let toFun : T.verts → Option (Fin t) := fun x ↦
    if hx : x.1 = c then none
    else some (eL ⟨x.1, (x.2 : x.1 = c ∨ x.1 ∈ L).resolve_left hx⟩)
  let invFun : Option (Fin t) → T.verts
    | none => ⟨c, Set.mem_insert _ _⟩
    | some i => ⟨(eL.symm i).1, Set.mem_insert_of_mem _ (eL.symm i).2⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    dsimp only [toFun]
    split_ifs with hx
    · exact Subtype.ext hx.symm
    · simp only [invFun, Equiv.symm_apply_apply]
  have hright : Function.RightInverse invFun toFun := by
    rintro (_ | i)
    · simp [invFun, toFun]
    · have hne : (eL.symm i).1 ≠ c := fun h ↦ hnotmem (h ▸ (eL.symm i).2)
      simp [invFun, toFun, hne]
  let eqv : T.verts ≃ Option (Fin t) := ⟨toFun, invFun, hleft, hright⟩
  refine ⟨T, rfl, ⟨⟨eqv, ?_⟩⟩⟩
  intro a b
  dsimp only [eqv, Equiv.coe_fn_mk]
  change (starGraph (none : Option (Fin t))).Adj (toFun a) (toFun b) ↔
    (a.1 = c ∧ b.1 ∈ L) ∨ (b.1 = c ∧ a.1 ∈ L)
  rw [starGraph_adj]
  dsimp only [toFun]
  split_ifs with ha hb hb
  · refine ⟨fun h ↦ absurd rfl h.1, fun h ↦ False.elim ?_⟩
    rcases h with ⟨_, hbL⟩ | ⟨_, haL⟩
    · exact hnotmem (hb ▸ hbL)
    · exact hnotmem (ha ▸ haL)
  · have hbL : b.1 ∈ L := (b.2 : b.1 = c ∨ b.1 ∈ L).resolve_left hb
    exact ⟨fun _ ↦ Or.inl ⟨ha, hbL⟩, fun _ ↦ ⟨by simp, Or.inl rfl⟩⟩
  · have haL : a.1 ∈ L := (a.2 : a.1 = c ∨ a.1 ∈ L).resolve_left ha
    exact ⟨fun _ ↦ Or.inr ⟨hb, haL⟩, fun _ ↦ ⟨by simp, Or.inr rfl⟩⟩
  · refine ⟨fun h ↦ by simp at h, fun h ↦ ?_⟩
    rcases h with ⟨hac, _⟩ | ⟨hbc, _⟩
    · exact absurd hac ha
    · exact absurd hbc hb

/-! ### 2. Arithmetic and DCell Isolation Helpers -/

private theorem ceilDiv_star_le_half {n t : ℕ} (ht : 1 ≤ t) :
    2 * ((n - 1 + t) / (1 + t)) ≤ n := by
  let q := (n - 1 + t) / (1 + t)
  by_cases hq : q = 0
  · change 2 * q ≤ n
    rw [hq]
    omega
  · have hmul : q * (1 + t) ≤ n - 1 + t := by
      simpa [q, Nat.mul_comm] using Nat.div_mul_le_self (n - 1 + t) (1 + t)
    have h1 : 1 ≤ q := Nat.pos_of_ne_zero hq
    have h2 : 0 ≤ (q - 1) * (t - 1) := Nat.zero_le _
    have h3 : 2 * q + t ≤ q * (1 + t) + 1 := by
      zify [h1, ht]
      nlinarith
    have hn : 1 ≤ n := by
      by_contra hn0
      have hne : n = 0 := by omega
      subst hne
      have hq0 : q = 0 := Nat.div_eq_of_lt (by omega)
      exact hq hq0
    omega

private theorem ceilDiv_star_min_eq {m n t : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t) (htm : t ≤ m + n) :
    (n - 1 + t) / (1 + t) = (n - 1 + min t (m + n - 1)) / (1 + min t (m + n - 1)) := by
  by_cases hle : t ≤ m + n - 1
  · rw [min_eq_left hle]
  · have ht_eq : t = m + n := by omega
    rw [min_eq_right (le_of_not_ge hle), ht_eq]
    have hleft : (n - 1 + (m + n)) / (1 + (m + n)) = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    have hright : (n - 1 + (m + n - 1)) / (1 + (m + n - 1)) = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    rw [hleft, hright]

private theorem add_two_mul_le_dcellOrder {m n : ℕ} (hn : 2 ≤ n) :
    n + 2 * m ≤ dcellOrder m n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [dcellOrder_succ]
    have h2 : 2 ≤ dcellOrder m n := dcellOrder_ge_two hn
    have hmul : 2 * (dcellOrder m n + 1) ≤ dcellOrder m n * (dcellOrder m n + 1) :=
      Nat.mul_le_mul_right _ h2
    omega

private theorem two_mul_star_bound_le_dcellOrder {m n t : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t) :
    2 * ((n - 1 + t) / (1 + t) + m) ≤ dcellOrder m n := by
  have h1 := ceilDiv_star_le_half (n := n) ht1
  have h2 := add_two_mul_le_dcellOrder (m := m) hn
  omega

private theorem quad_le_dcellOrder {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    m ^ 2 + m * n + n ≤ dcellOrder m n := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      rw [dcellOrder_succ, dcellOrder_zero]
      nlinarith
    · have ih' : m ^ 2 + m * n + n ≤ dcellOrder m n := ih (Nat.pos_of_ne_zero hm0)
      have h5 : 5 ≤ dcellOrder m n := by nlinarith [Nat.pos_of_ne_zero hm0]
      rw [dcellOrder_succ]
      nlinarith

private theorem quad_add_le_dcellOrder {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    m ^ 2 + m * n + m + 2 ≤ dcellOrder m n := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      rw [dcellOrder_succ, dcellOrder_zero]
      nlinarith
    · have ih' : m ^ 2 + m * n + m + 2 ≤ dcellOrder m n := ih (Nat.pos_of_ne_zero hm0)
      have h6 : 6 ≤ dcellOrder m n := by nlinarith [Nat.pos_of_ne_zero hm0]
      rw [dcellOrder_succ]
      nlinarith [Nat.pos_of_ne_zero hm0]

private theorem star_bad_bound_lt_dcellOrder {m n t p f : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t)
    (htm : t ≤ m + n) (hp : p ≤ (n - 1 + t) / (1 + t) + m - 1)
    (hf : f ≤ (n - 1 + t) / (1 + t) + m) :
    t * p + f < dcellOrder m n := by
  set q := (n - 1 + t) / (1 + t)
  by_cases hle : t ≤ m + n - 1
  · have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have hqmul : (1 + t) * q ≤ n - 1 + t := by
      simpa [q] using Nat.mul_div_le (n - 1 + t) (1 + t)
    have hp1 : p + 1 ≤ q + m := by omega
    have h1 : t * p + f + t ≤ (1 + t) * q + (1 + t) * m := by
      calc t * p + f + t ≤ t * p + (q + m) + t := by omega
        _ = t * (p + 1) + (q + m) := by ring
        _ ≤ t * (q + m) + (q + m) := by nlinarith
        _ = (1 + t) * q + (1 + t) * m := by ring
    have h2 : (1 + t) * m ≤ (m + n) * m := Nat.mul_le_mul_right m (by omega)
    have h3 : t * p + f ≤ n - 1 + (m + n) * m := by omega
    cases m with
    | zero =>
      rw [dcellOrder_zero]
      omega
    | succ m =>
      have hq_le := quad_le_dcellOrder (m := m + 1) (by omega) hn
      have h4 : (m + 1 + n) * (m + 1) = (m + 1) ^ 2 + (m + 1) * n := by ring
      omega
  · have ht_eq : t = m + n := by omega
    have hq_eq : q = 1 := by
      have : (n - 1 + (m + n)) / (1 + (m + n)) = 1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      simpa [q, ht_eq] using this
    cases m with
    | zero =>
      rw [dcellOrder_zero]
      have hp0 : p = 0 := by omega
      subst hp0
      omega
    | succ m =>
      have hq_le := quad_add_le_dcellOrder (m := m + 1) (by omega) hn
      have hpm : p ≤ m + 1 := by omega
      have hfm : f ≤ m + 2 := by omega
      have hmul : t * p ≤ (m + 1 + n) * (m + 1) := by
        rw [ht_eq]
        exact Nat.mul_le_mul_left _ hpm
      have h4 : (m + 1 + n) * (m + 1) = (m + 1) ^ 2 + (m + 1) * n := by ring
      omega

private theorem exists_fin_ne_two {k : ℕ} (hk : 3 ≤ k) (a₀ a₁ : Fin k) :
    ∃ a₂ : Fin k, a₂ ≠ a₀ ∧ a₂ ≠ a₁ := by
  let x₀ : Fin k := ⟨0, by omega⟩
  let x₁ : Fin k := ⟨1, by omega⟩
  let x₂ : Fin k := ⟨2, by omega⟩
  by_cases h0 : x₀ ≠ a₀ ∧ x₀ ≠ a₁
  · exact ⟨x₀, h0⟩
  · by_cases h1 : x₁ ≠ a₀ ∧ x₁ ≠ a₁
    · exact ⟨x₁, h1⟩
    · refine ⟨x₂, ?_⟩
      constructor <;> intro heq <;> apply_fun Fin.val at heq <;>
        simp only [x₀, x₁, x₂, ne_eq, Fin.ext_iff] at h0 h1 heq <;> omega

private theorem dcell_induce_subcell_sdiff_preconnected_of_card_le_one {m n : ℕ} (hn : 2 ≤ n)
    (hm : 1 ≤ m ∨ m = 0) {S : Set (DCellVertex (m + 1) n)}
    (a : Fin (dcellOrder m n + 1)) (hcard : (S ∩ dcellSubcell m n a).ncard ≤ 1) :
    ((dcellGraph (m + 1) n).induce (dcellSubcell m n a \ S)).Preconnected := by
  let T : Set (DCellVertex m n) := {w | (a, w) ∈ S}
  have heq_set : (fun w : DCellVertex m n ↦ (a, w)) '' T = S ∩ dcellSubcell m n a := by
    ext ⟨j, w⟩
    simp only [Set.mem_image, T, Set.mem_inter_iff, Prod.mk.injEq]
    rw [mem_dcellSubcell]
    constructor
    · rintro ⟨w', hw', rfl, rfl⟩
      exact ⟨hw', rfl⟩
    · rintro ⟨hwS, rfl⟩
      exact ⟨w, hwS, rfl, rfl⟩
  have hT_ncard : T.ncard ≤ 1 := by
    have hinj : Function.Injective (fun w : DCellVertex m n ↦ (a, w)) :=
      fun _ _ h ↦ (Prod.mk.inj h).2
    rwa [← Set.ncard_image_of_injective T hinj, heq_set]
  have hpreT : ((dcellGraph m n).induce Tᶜ).Preconnected := by
    rcases hm with hm1 | rfl
    · have hconn := isVertexConnected_dcellGraph (m := m) (n := n) hn
      have hlt : T.encard < ((m + n - 1 : ℕ) : ℕ∞) := by
        rw [← Set.Finite.cast_ncard_eq (Set.toFinite T)]
        exact_mod_cast lt_of_le_of_lt hT_ncard (by omega)
      exact (SimpleGraph.isVertexConnected_iff.mp hconn).2 hlt
    · rw [dcellGraph_zero]
      intro x y
      by_cases hxy : x = y
      · subst hxy; exact .rfl
      · exact SimpleGraph.Adj.reachable (Subtype.coe_ne_coe.mpr hxy)
  intro ⟨x, hxC, hxS⟩ ⟨y, hyC, hyS⟩
  rw [mem_dcellSubcell] at hxC hyC
  have hx_eq : (a, x.2) = x := Prod.ext hxC.symm rfl
  have hy_eq : (a, y.2) = y := Prod.ext hyC.symm rfl
  have hxT : x.2 ∉ T := fun h ↦ hxS (hx_eq ▸ h)
  have hyT : y.2 ∉ T := fun h ↦ hyS (hy_eq ▸ h)
  obtain ⟨p⟩ := hpreT ⟨x.2, hxT⟩ ⟨y.2, hyT⟩
  let φ : ((dcellGraph m n).induce Tᶜ) →g
      ((dcellGraph (m + 1) n).induce (dcellSubcell m n a \ S)) :=
    { toFun := fun z ↦ ⟨(a, z.1), mem_dcellSubcell.mpr rfl, z.2⟩
      map_rel' := by
        intro u v huv
        change (dcellGraph (m + 1) n).Adj (a, u.1) (a, v.1)
        rw [dcellGraph_succ_adj]
        exact Or.inl ⟨rfl, huv⟩ }
  have hp' := p.map φ
  have hsrc : φ ⟨x.2, hxT⟩ = ⟨x, mem_dcellSubcell.mpr hxC, hxS⟩ :=
    Subtype.ext (Prod.ext hxC.symm rfl)
  have hdst : φ ⟨y.2, hyT⟩ = ⟨y, mem_dcellSubcell.mpr hyC, hyS⟩ :=
    Subtype.ext (Prod.ext hyC.symm rfl)
  exact ⟨hsrc ▸ hdst ▸ hp'⟩

private theorem dcell_induce_compl_preconnected_of_subset_closedNeighbor {m n : ℕ}
    (hm : 1 ≤ m) (hn : 2 ≤ n) {u₀ : DCellVertex m n} {S : Set (DCellVertex m n)}
    (hu₀ : u₀ ∈ S) (hS : S ⊆ insert u₀ ((dcellGraph m n).neighborSet u₀)) :
    ((dcellGraph m n).induce Sᶜ).Preconnected := by
  cases m with
  | zero => omega
  | succ m =>
    let a₀ := u₀.1
    let w₀ := dcellOutsideNeighbor u₀
    have hord : 3 ≤ dcellOrder m n + 1 := by
      have := dcellOrder_ge_two (m := m) hn
      omega
    obtain ⟨a₂, ha₂_0, ha₂_1⟩ := exists_fin_ne_two hord a₀ w₀.1
    have hS_cases : ∀ x ∈ S, x.1 = a₀ ∨ x = w₀ := by
      intro x hxS
      rcases hS hxS with rfl | hadj
      · exact Or.inl rfl
      · by_cases hx0 : x.1 = a₀
        · exact Or.inl hx0
        · exact Or.inr ((dcellGraph_adj_of_fst_ne_iff (Ne.symm hx0)).mp hadj)
    let r : DCellVertex (m + 1) n := (a₂, dcellZero m n (by omega))
    have hrS : r ∉ S := by
      intro hmem
      rcases hS_cases r hmem with h1 | h2
      · exact ha₂_0 h1
      · exact ha₂_1 (congrArg Prod.fst h2)
    have hsub_pre : ∀ a : Fin (dcellOrder m n + 1), a ≠ a₀ →
        ((dcellGraph (m + 1) n).induce (dcellSubcell m n a \ S)).Preconnected := by
      intro a ha
      have hsub : S ∩ dcellSubcell m n a ⊆ {w₀} := by
        rintro x ⟨hxS, hxC⟩
        rw [mem_dcellSubcell] at hxC
        rcases hS_cases x hxS with h1 | rfl
        · exact absurd (hxC.symm.trans h1) ha
        · rfl
      have hcard : (S ∩ dcellSubcell m n a).ncard ≤ 1 := by
        calc (S ∩ dcellSubcell m n a).ncard ≤ ({w₀} : Set _).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = 1 := Set.ncard_singleton w₀
      exact dcell_induce_subcell_sdiff_preconnected_of_card_le_one hn (by omega) a hcard
    have hreach_ne : ∀ {x : DCellVertex (m + 1) n}, x.1 ≠ a₀ → (hxS : x ∉ S) →
        ((dcellGraph (m + 1) n).induce Sᶜ).Reachable ⟨x, hxS⟩ ⟨r, hrS⟩ := by
      intro x hx_ne hxS
      let a := x.1
      have hsub_to_compl : ∀ {b : Fin (dcellOrder m n + 1)} {u v : DCellVertex (m + 1) n}
          (hu : u ∈ dcellSubcell m n b \ S) (hv : v ∈ dcellSubcell m n b \ S),
          ((dcellGraph (m + 1) n).induce (dcellSubcell m n b \ S)).Reachable
            ⟨u, hu⟩ ⟨v, hv⟩ →
          ((dcellGraph (m + 1) n).induce Sᶜ).Reachable ⟨u, hu.2⟩ ⟨v, hv.2⟩ := by
        intro b u v hu hv ⟨p⟩
        let ι : ((dcellGraph (m + 1) n).induce (dcellSubcell m n b \ S)) →g
            ((dcellGraph (m + 1) n).induce Sᶜ) :=
          { toFun := fun z ↦ ⟨z.1, z.2.2⟩
            map_rel' := fun h ↦ h }
        exact ⟨p.map ι⟩
      by_cases ha2 : a = a₂
      · exact hsub_to_compl ⟨mem_dcellSubcell.mpr ha2, hxS⟩ ⟨mem_dcellSubcell.mpr rfl, hrS⟩
          (hsub_pre a₂ ha₂_0 ⟨x, mem_dcellSubcell.mpr ha2, hxS⟩
            ⟨r, mem_dcellSubcell.mpr rfl, hrS⟩)
      · obtain ⟨⟨p₁, p₂⟩, ⟨hp₁, hp₂, hadj⟩, _⟩ := existsUnique_crossEdge_dcellGraph ha2
        have hp₂S : p₂ ∉ S := by
          intro hmem
          rcases hS_cases p₂ hmem with h1 | h2
          · exact ha₂_0 (hp₂.symm.trans h1)
          · exact ha₂_1 (hp₂.symm.trans (congrArg Prod.fst h2))
        have hp₁S : p₁ ∉ S := by
          intro hmem
          rcases hS_cases p₁ hmem with h1 | rfl
          · exact hx_ne (hp₁.symm.trans h1)
          · have hne : w₀.1 ≠ p₂.1 := by rw [hp₁, hp₂]; exact ha2
            have hp₂_eq : p₂ = dcellOutsideNeighbor w₀ :=
              (dcellGraph_adj_of_fst_ne_iff hne).mp hadj
            have hu₀_eq : p₂ = u₀ := hp₂_eq.trans (dcellOutsideNeighbor_dcellOutsideNeighbor u₀)
            exact ha₂_0 (hp₂.symm.trans (congrArg Prod.fst hu₀_eq))
        have h1 : ((dcellGraph (m + 1) n).induce Sᶜ).Reachable ⟨x, hxS⟩ ⟨p₁, hp₁S⟩ :=
          hsub_to_compl ⟨mem_dcellSubcell.mpr rfl, hxS⟩ ⟨mem_dcellSubcell.mpr hp₁, hp₁S⟩
            (hsub_pre a hx_ne ⟨x, mem_dcellSubcell.mpr rfl, hxS⟩
              ⟨p₁, mem_dcellSubcell.mpr hp₁, hp₁S⟩)
        have h2 : ((dcellGraph (m + 1) n).induce Sᶜ).Reachable ⟨p₁, hp₁S⟩ ⟨p₂, hp₂S⟩ :=
          SimpleGraph.Adj.reachable hadj
        have h3 : ((dcellGraph (m + 1) n).induce Sᶜ).Reachable ⟨p₂, hp₂S⟩ ⟨r, hrS⟩ :=
          hsub_to_compl ⟨mem_dcellSubcell.mpr hp₂, hp₂S⟩ ⟨mem_dcellSubcell.mpr rfl, hrS⟩
            (hsub_pre a₂ ha₂_0 ⟨p₂, mem_dcellSubcell.mpr hp₂, hp₂S⟩
              ⟨r, mem_dcellSubcell.mpr rfl, hrS⟩)
        exact (h1.trans h2).trans h3
    have hall : ∀ z : ↥Sᶜ, ((dcellGraph (m + 1) n).induce Sᶜ).Reachable z ⟨r, hrS⟩ := by
      rintro ⟨x, hxS⟩
      by_cases hx0 : x.1 = a₀
      · have hne : x ≠ u₀ := fun h ↦ hxS (h ▸ hu₀)
        have hout_ne : dcellOutsideNeighbor x ≠ w₀ := fun h ↦
          hne (dcellOutsideNeighbor_injective m n h)
        have hout_fst : (dcellOutsideNeighbor x).1 ≠ a₀ := by
          rw [← hx0]
          exact dcellOutsideNeighbor_fst_ne x
        have houtS : dcellOutsideNeighbor x ∉ S := by
          intro hmem
          rcases hS_cases (dcellOutsideNeighbor x) hmem with h1 | h2
          · exact hout_fst h1
          · exact hout_ne h2
        have h1 : ((dcellGraph (m + 1) n).induce Sᶜ).Reachable
            ⟨x, hxS⟩ ⟨dcellOutsideNeighbor x, houtS⟩ :=
          SimpleGraph.Adj.reachable (dcellOutsideNeighbor_adj x)
        exact h1.trans (hreach_ne hout_fst houtS)
      · exact hreach_ne hx0 hxS
    intro a b
    exact (hall a).trans (hall b).symm

/-! ### 3. Star-Substructure Connectivity Lower Bound -/

private theorem star_verts_fst_or_outside {m n : ℕ} {T : (dcellGraph (m + 1) n).Subgraph}
    {c : DCellVertex (m + 1) n}
    (hc : ∀ v ∈ T.verts, v ≠ c → (dcellGraph (m + 1) n).Adj c v)
    {v : DCellVertex (m + 1) n} (hv : v ∈ T.verts) :
    v.1 = c.1 ∨ v = dcellOutsideNeighbor c := by
  by_cases hfst : v.1 = c.1
  · exact Or.inl hfst
  · have hne : v ≠ c := fun h ↦ hfst (congrArg Prod.fst h)
    have hadj : (dcellGraph (m + 1) n).Adj c v := hc v hv hne
    exact Or.inr ((dcellGraph_adj_of_fst_ne_iff (Ne.symm hfst)).mp hadj)

private theorem subcell_induce_sdiff_preconnected_iff {m n : ℕ}
    (a : Fin (dcellOrder m n + 1)) (S : Set (DCellVertex (m + 1) n)) :
    ((dcellGraph (m + 1) n).induce (dcellSubcell m n a \ S)).Preconnected ↔
      ((dcellGraph m n).induce {w : DCellVertex m n | (a, w) ∈ S}ᶜ).Preconnected := by
  let S' : Set (DCellVertex m n) := {w | (a, w) ∈ S}
  let φ : ((dcellGraph m n).induce S'ᶜ) →g
      ((dcellGraph (m + 1) n).induce (dcellSubcell m n a \ S)) :=
    { toFun := fun z ↦ ⟨(a, z.1), mem_dcellSubcell.mpr rfl, z.2⟩
      map_rel' := fun {u v} huv ↦ by
        change (dcellGraph (m + 1) n).Adj (a, u.1) (a, v.1)
        rw [dcellGraph_succ_adj]
        exact Or.inl ⟨rfl, huv⟩ }
  let ψ : ((dcellGraph (m + 1) n).induce (dcellSubcell m n a \ S)) →g
      ((dcellGraph m n).induce S'ᶜ) :=
    { toFun := fun z ↦
        ⟨z.1.2, fun h ↦ by
          have hz : (a, z.1.2) = z.1 := Prod.ext (mem_dcellSubcell.mp z.2.1).symm rfl
          exact z.2.2 (hz ▸ h)⟩
      map_rel' := fun {u v} huv ↦ by
        change (dcellGraph (m + 1) n).Adj u.1 v.1 at huv
        rw [dcellGraph_succ_adj] at huv
        have hu : u.1.1 = a := mem_dcellSubcell.mp u.2.1
        have hv : v.1.1 = a := mem_dcellSubcell.mp v.2.1
        rcases huv with ⟨_, hadj⟩ | ⟨hlt, _, _⟩ | ⟨hlt, _, _⟩
        · exact hadj
        · exact absurd (hu.trans hv.symm) (ne_of_lt hlt)
        · exact absurd (hv.trans hu.symm) (ne_of_lt hlt) }
  constructor
  · intro hpre x y
    obtain ⟨p⟩ := hpre (φ x) (φ y)
    exact ⟨p.map ψ⟩
  · intro hpre x y
    obtain ⟨p⟩ := hpre (ψ x) (ψ y)
    have hsrc : φ (ψ x) = x := Subtype.ext (Prod.ext (mem_dcellSubcell.mp x.2.1).symm rfl)
    have hdst : φ (ψ y) = y := Subtype.ext (Prod.ext (mem_dcellSubcell.mp y.2.1).symm rfl)
    exact ⟨hsrc ▸ hdst ▸ p.map φ⟩

private theorem subcell_preconnected_of_card_hit_lt {m n t : ℕ}
    (hn : 2 ≤ n) (ht1 : 1 ≤ t) (htm : t ≤ m + n)
    (ih : ∀ {t' : ℕ}, 1 ≤ t' → t' ≤ m + n - 1 →
      (((n - 1 + t') / (1 + t') + m : ℕ) : ℕ∞) ≤
        (dcellGraph m n).substructureConnectivity (starGraph (none : Option (Fin t'))))
    (Ffin Fhit : Finset (dcellGraph (m + 1) n).Subgraph)
    (hFsub : ∀ T ∈ Ffin, T.Connected ∧ T.coe ⊑ starGraph (none : Option (Fin t)))
    (a : Fin (dcellOrder m n + 1))
    (hFhit : ∀ T, T ∈ Fhit ↔ T ∈ Ffin ∧ (T.verts ∩ dcellSubcell m n a).Nonempty)
    (hbad : ¬ ((dcellGraph (m + 1) n).induce
      (dcellSubcell m n a \
        subgraphSetVerts (Ffin : Set (dcellGraph (m + 1) n).Subgraph))).Preconnected) :
    (n - 1 + t) / (1 + t) + m ≤ Fhit.card := by
  classical
  set t' := min t (m + n - 1)
  have ht'1 : 1 ≤ t' := by omega
  have ht'm : t' ≤ m + n - 1 := min_le_right _ _
  let restrictStar : (T : (dcellGraph (m + 1) n).Subgraph) →
      (T ∈ Fhit) →
      { T' : (dcellGraph m n).Subgraph //
        T'.verts = {w : DCellVertex m n | (a, w) ∈ T.verts} ∧
          T'.Connected ∧ T'.coe ⊑ starGraph (none : Option (Fin t')) } := fun T hT ↦ by
    have hTmem : T ∈ Ffin := ((hFhit T).mp hT).1
    have hThit : (T.verts ∩ dcellSubcell m n a).Nonempty := ((hFhit T).mp hT).2
    have hTconn : T.Connected := (hFsub T hTmem).1
    have hTsub : T.coe ⊑ starGraph (none : Option (Fin t)) := (hFsub T hTmem).2
    have hex := exists_starCenter_of_connected_isContained_starGraph hTconn hTsub
    let c := hex.choose
    have hcV : c ∈ T.verts := hex.choose_spec.1
    have hcAdj : ∀ v ∈ T.verts, v ≠ c → (dcellGraph (m + 1) n).Adj c v := hex.choose_spec.2
    let A : Set (DCellVertex m n) := {w | (a, w) ∈ T.verts}
    by_cases hca : c.1 = a
    · have hA_adj : ∀ w ∈ A, w ≠ c.2 → (dcellGraph m n).Adj c.2 w := by
        intro w hw hne
        have hpair_ne : (a, w) ≠ c := fun h ↦ hne (congrArg Prod.snd h)
        have hadj := hcAdj (a, w) hw hpair_ne
        rw [dcellGraph_succ_adj] at hadj
        rcases hadj with ⟨_, h⟩ | ⟨hlt, _, _⟩ | ⟨hlt, _, _⟩
        · exact h
        · exact absurd hca (ne_of_lt hlt)
        · exact absurd hca.symm (ne_of_lt hlt)
      refine ⟨starSubgraphFromCenter (dcellGraph m n) c.2 A hA_adj, ?_,
        starSubgraphFromCenter_connected _ _ _ _,
        starSubgraphFromCenter_isContained ?_⟩
      · ext w
        simp only [starSubgraphFromCenter, Set.mem_insert_iff]
        constructor
        · rintro (rfl | hw)
          · change (a, c.2) ∈ T.verts
            have hceq : (a, c.2) = c := Prod.ext hca.symm rfl
            rwa [hceq]
          · exact hw
        · exact Or.inr
      · have hTenc : T.verts.encard ≤ ((t + 1 : ℕ) : ℕ∞) := by
          have hle := encard_verts_le_of_isContained_starGraph hTsub
          rwa [ENat.card_eq_coe_fintype_card, Fintype.card_option, Fintype.card_fin] at hle
        have hTnc : T.verts.ncard ≤ t + 1 := by
          rw [← Set.Finite.cast_ncard_eq (Set.toFinite T.verts)] at hTenc
          exact_mod_cast hTenc
        have hdiff_nc : (T.verts \ {c}).ncard ≤ t := by
          have h1 := Set.ncard_sdiff_singleton_add_one hcV (Set.toFinite T.verts)
          omega
        have hinj : Function.Injective (fun w : DCellVertex m n ↦ (a, w)) :=
          fun _ _ h ↦ (Prod.mk.inj h).2
        have himg_sub : (fun w : DCellVertex m n ↦ (a, w)) '' (A \ {c.2}) ⊆ T.verts \ {c} := by
          rintro _ ⟨w, ⟨hwA, hwne⟩, rfl⟩
          refine ⟨hwA, fun h ↦ hwne (congrArg Prod.snd h)⟩
        have hle_t : (A \ {c.2}).ncard ≤ t := by
          calc (A \ {c.2}).ncard = ((fun w ↦ (a, w)) '' (A \ {c.2})).ncard :=
                (Set.ncard_image_of_injective _ hinj).symm
            _ ≤ (T.verts \ {c}).ncard := Set.ncard_le_ncard himg_sub (Set.toFinite _)
            _ ≤ t := hdiff_nc
        have hsub_nbr : A \ {c.2} ⊆ ((dcellGraph m n).neighborFinset c.2 : Set _) := by
          rintro w ⟨hwA, hwne⟩
          exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (hA_adj w hwA hwne)
        have hle_deg : (A \ {c.2}).ncard ≤ m + n - 1 := by
          calc (A \ {c.2}).ncard ≤ (((dcellGraph m n).neighborFinset c.2 : Set _)).ncard :=
                Set.ncard_le_ncard hsub_nbr (Set.toFinite _)
            _ = (dcellGraph m n).degree c.2 := by
                rw [Set.ncard_coe_finset, SimpleGraph.card_neighborFinset_eq_degree]
            _ = m + n - 1 := degree_dcellGraph (by omega) c.2
        have hle_min : (A \ {c.2}).ncard ≤ t' := le_min hle_t hle_deg
        rw [← Set.Finite.cast_ncard_eq (Set.toFinite (A \ {c.2}))]
        exact_mod_cast hle_min
    · let v₀ := hThit.choose
      have hv₀T : v₀ ∈ T.verts := hThit.choose_spec.1
      have hv₀a : v₀.1 = a := mem_dcellSubcell.mp hThit.choose_spec.2
      have hv₀_eq : v₀ = dcellOutsideNeighbor c :=
        (star_verts_fst_or_outside hcAdj hv₀T).resolve_left (by rw [hv₀a]; exact Ne.symm hca)
      have hA_eq : A = {v₀.2} := by
        ext w
        simp only [A, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · intro hw
          have hpair_eq : (a, w) = dcellOutsideNeighbor c :=
            (star_verts_fst_or_outside hcAdj hw).resolve_left (Ne.symm hca)
          exact congrArg Prod.snd (hpair_eq.trans hv₀_eq.symm)
        · rintro rfl
          have hpair : (a, v₀.2) = v₀ := Prod.ext hv₀a.symm rfl
          rwa [hpair]
      have hA_adj : ∀ w ∈ (∅ : Set (DCellVertex m n)), w ≠ v₀.2 → (dcellGraph m n).Adj v₀.2 w :=
        fun _ hw _ ↦ False.elim hw
      refine ⟨starSubgraphFromCenter (dcellGraph m n) v₀.2 ∅ hA_adj, ?_,
        starSubgraphFromCenter_connected _ _ _ _,
        starSubgraphFromCenter_isContained ?_⟩
      · simpa [starSubgraphFromCenter] using hA_eq.symm
      · simp
  let F' : Set (dcellGraph m n).Subgraph :=
    Set.range (fun x : Fhit ↦ (restrictStar x.1 x.2).1)
  have hV_eq : subgraphSetVerts F' =
      {w : DCellVertex m n |
        (a, w) ∈ subgraphSetVerts (Ffin : Set (dcellGraph (m + 1) n).Subgraph)} := by
    ext w
    simp only [mem_subgraphSetVerts, F', Set.mem_range, Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨_, ⟨⟨T, hT⟩, rfl⟩, hw⟩
      rw [(restrictStar T hT).2.1] at hw
      exact ⟨T, ((hFhit T).mp hT).1, hw⟩
    · rintro ⟨T, hTfin, hw⟩
      have hThit : T ∈ Fhit := (hFhit T).mpr ⟨hTfin, ⟨(a, w), hw, mem_dcellSubcell.mpr rfl⟩⟩
      refine ⟨(restrictStar T hThit).1, ⟨⟨T, hThit⟩, rfl⟩, ?_⟩
      rw [(restrictStar T hThit).2.1]
      exact hw
  have hnot_pre : ¬ ((dcellGraph m n).induce (subgraphSetVerts F')ᶜ).Preconnected := by
    rw [hV_eq]
    exact fun h ↦ hbad ((subcell_induce_sdiff_preconnected_iff a _).mpr h)
  have hne_compl : (subgraphSetVerts F')ᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply hnot_pre
    intro ⟨_, hx⟩
    rw [hemp] at hx
    exact False.elim hx
  have hcut : (dcellGraph m n).IsSubstructureCut (starGraph (none : Option (Fin t'))) F' := by
    rw [isSubstructureCut_iff, isSubgraphCut_iff,
      isVertexCut_iff_not_preconnected_or_subsingleton]
    refine ⟨⟨hne_compl, Or.inl hnot_pre⟩, ?_⟩
    rintro _ ⟨⟨T, hT⟩, rfl⟩
    exact (restrictStar T hT).2.2
  have hih := (le_substructureConnectivity_iff.mp (ih ht'1 ht'm)) F' hcut
  have hF'_le : F'.encard ≤ (Fhit.card : ℕ∞) := by
    have hrange : F' = (fun x : Fhit ↦ (restrictStar x.1 x.2).1) '' Set.univ :=
      (Set.image_univ).symm
    rw [hrange]
    calc ((fun x : Fhit ↦ (restrictStar x.1 x.2).1) '' Set.univ).encard
        ≤ (Set.univ : Set Fhit).encard := Set.encard_image_le _ _
      _ = ENat.card Fhit := Set.encard_univ _
      _ = (Fhit.card : ℕ∞) := by rw [ENat.card_eq_coe_fintype_card, Fintype.card_coe]
  have hceil := ceilDiv_star_min_eq (m := m) (n := n) (t := t) hn ht1 htm
  have hle_enc : (((n - 1 + t) / (1 + t) + m : ℕ) : ℕ∞) ≤ (Fhit.card : ℕ∞) := by
    rw [hceil]
    exact hih.trans hF'_le
  exact_mod_cast hle_enc

private theorem dcell_succ_induce_compl_preconnected_of_star_substructures {m n t : ℕ}
    (hn : 2 ≤ n) (ht1 : 1 ≤ t) (htm : t ≤ m + n)
    (ih : ∀ {t' : ℕ}, 1 ≤ t' → t' ≤ m + n - 1 →
      (((n - 1 + t') / (1 + t') + m : ℕ) : ℕ∞) ≤
        (dcellGraph m n).substructureConnectivity (starGraph (none : Option (Fin t'))))
    (Ffin : Finset (dcellGraph (m + 1) n).Subgraph)
    (hFsub : ∀ T ∈ Ffin, T.Connected ∧ T.coe ⊑ starGraph (none : Option (Fin t)))
    (hFcard : Ffin.card ≤ (n - 1 + t) / (1 + t) + m) :
    ((dcellGraph (m + 1) n).induce
      (subgraphSetVerts (Ffin : Set (dcellGraph (m + 1) n).Subgraph))ᶜ).Preconnected ∧
      ¬ Subsingleton ↑((subgraphSetVerts (Ffin : Set (dcellGraph (m + 1) n).Subgraph))ᶜ :
        Set (DCellVertex (m + 1) n)) := by
  classical
  set q := (n - 1 + t) / (1 + t) + m
  set VF := subgraphSetVerts (Ffin : Set (dcellGraph (m + 1) n).Subgraph)
  let starCenter : (T : (dcellGraph (m + 1) n).Subgraph) → DCellVertex (m + 1) n := fun T ↦
    if h : T ∈ Ffin then
      (exists_starCenter_of_connected_isContained_starGraph (hFsub T h).1 (hFsub T h).2).choose
    else dcellZero (m + 1) n (by omega)
  have hcenter_mem : ∀ {T}, T ∈ Ffin → starCenter T ∈ T.verts := fun {T} hT ↦ by
    simp only [starCenter, hT, ↓reduceDIte]
    exact (exists_starCenter_of_connected_isContained_starGraph
      (hFsub T hT).1 (hFsub T hT).2).choose_spec.1
  have hcenter_adj : ∀ {T}, T ∈ Ffin → ∀ v ∈ T.verts, v ≠ starCenter T →
      (dcellGraph (m + 1) n).Adj (starCenter T) v := fun {T} hT ↦ by
    simp only [starCenter, hT, ↓reduceDIte]
    exact (exists_starCenter_of_connected_isContained_starGraph
      (hFsub T hT).1 (hFsub T hT).2).choose_spec.2
  have hT_cases : ∀ {T}, T ∈ Ffin → ∀ v ∈ T.verts,
      v.1 = (starCenter T).1 ∨ v = dcellOutsideNeighbor (starCenter T) :=
    fun hT _ hv ↦ star_verts_fst_or_outside (hcenter_adj hT) hv
  set S1 : Finset (Fin (dcellOrder m n + 1)) := Ffin.image (fun T ↦ (starCenter T).1)
  let IsBad : Fin (dcellOrder m n + 1) → Prop := fun a ↦
    ¬ ((dcellGraph (m + 1) n).induce (dcellSubcell m n a \ VF)).Preconnected
  have hbad_all_hit : ∀ a, IsBad a →
      ∀ T ∈ Ffin, (T.verts ∩ dcellSubcell m n a).Nonempty := by
    intro a hbad
    let Fhit := Ffin.filter (fun T ↦ (T.verts ∩ dcellSubcell m n a).Nonempty)
    have hge := subcell_preconnected_of_card_hit_lt hn ht1 htm ih Ffin Fhit hFsub a
      (fun T ↦ Finset.mem_filter) hbad
    have hsub : Fhit ⊆ Ffin := Finset.filter_subset _ _
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro T hT
    rw [← heq] at hT
    exact (Finset.mem_filter.mp hT).2
  have houtside_not_mem_of_all_hit : ∀ {a : Fin (dcellOrder m n + 1)},
      (∀ T ∈ Ffin, (T.verts ∩ dcellSubcell m n a).Nonempty) →
      ∀ {u : DCellVertex (m + 1) n}, u.1 = a → u ∉ VF → dcellOutsideNeighbor u ∉ VF := by
    intro a hall u hua huVF hwVF
    rw [mem_subgraphSetVerts] at hwVF
    obtain ⟨T, hTmem, hwT⟩ := hwVF
    rw [Finset.mem_coe] at hTmem
    obtain ⟨v, hvT, hva⟩ := hall T hTmem
    rw [mem_dcellSubcell] at hva
    have hw_fst : (dcellOutsideNeighbor u).1 ≠ a := by
      rw [← hua]
      exact dcellOutsideNeighbor_fst_ne u
    by_cases hca : (starCenter T).1 = a
    · have hw_eq : dcellOutsideNeighbor u = dcellOutsideNeighbor (starCenter T) :=
        (hT_cases hTmem _ hwT).resolve_left (by rw [hca]; exact hw_fst)
      have hu_eq : u = starCenter T := dcellOutsideNeighbor_injective m n hw_eq
      exact huVF (mem_subgraphSetVerts.mpr ⟨T, hTmem, hu_eq ▸ hcenter_mem hTmem⟩)
    · have hv_eq : v = dcellOutsideNeighbor (starCenter T) :=
        (hT_cases hTmem _ hvT).resolve_left (by rw [hva]; exact Ne.symm hca)
      have hw_ne_out : dcellOutsideNeighbor u ≠ dcellOutsideNeighbor (starCenter T) := by
        intro h
        exact hw_fst (by rw [h, ← hv_eq, hva])
      have hw_fst_c : (dcellOutsideNeighbor u).1 = (starCenter T).1 :=
        (hT_cases hTmem _ hwT).resolve_right hw_ne_out
      have hv_out : dcellOutsideNeighbor v = starCenter T := by
        rw [hv_eq, dcellOutsideNeighbor_dcellOutsideNeighbor]
      have hu_eq : u = v := dcellOutsideNeighbor_inj_fst_on_subcell (hua.trans hva.symm)
        (hw_fst_c.trans (congrArg Prod.fst hv_out.symm))
      exact huVF (mem_subgraphSetVerts.mpr ⟨T, hTmem, hu_eq ▸ hvT⟩)
  have hbad_subsingleton : ∀ {a b}, IsBad a → IsBad b → a = b := by
    intro a b ha hb
    by_contra hab
    cases m with
    | zero =>
      apply ha
      rw [subcell_induce_sdiff_preconnected_iff, dcellGraph_zero]
      intro x y
      by_cases hxy : x = y
      · subst hxy; exact .rfl
      · exact SimpleGraph.Adj.reachable (Subtype.coe_ne_coe.mpr hxy)
    | succ m' =>
      have hall_a := hbad_all_hit a ha
      have hall_b := hbad_all_hit b hb
      have hFne : Ffin.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hcard0 : (VF ∩ dcellSubcell (m' + 1) n a).ncard ≤ 1 := by
          have : VF ∩ dcellSubcell (m' + 1) n a = ∅ := by simp [VF, hemp]
          rw [this, Set.ncard_empty]
          exact Nat.zero_le 1
        exact ha (dcell_induce_subcell_sdiff_preconnected_of_card_le_one hn (by omega) a hcard0)
      obtain ⟨⟨p₁, p₂⟩, ⟨hp₁, hp₂, hp_adj⟩, hp_uniq⟩ := existsUnique_crossEdge_dcellGraph hab
      have hT_p1 : ∀ T ∈ Ffin, p₁ ∈ T.verts ∧
          ∀ v ∈ T.verts, v.1 = a → v = p₁ ∨ (dcellGraph (m' + 1 + 1) n).Adj p₁ v := by
        intro T hT
        obtain ⟨va, hvaT, hva⟩ := hall_a T hT
        obtain ⟨vb, hvbT, hvb⟩ := hall_b T hT
        rw [mem_dcellSubcell] at hva hvb
        by_cases hca : (starCenter T).1 = a
        · have hvb_eq : vb = dcellOutsideNeighbor (starCenter T) :=
            (hT_cases hT _ hvbT).resolve_left (by rw [hvb, hca]; exact Ne.symm hab)
          have hpair := hp_uniq (starCenter T, vb)
            ⟨hca, hvb, hvb_eq ▸ dcellOutsideNeighbor_adj (starCenter T)⟩
          have hc_eq : starCenter T = p₁ := congrArg Prod.fst hpair
          refine ⟨hc_eq ▸ hcenter_mem hT, fun v hvT _ ↦ ?_⟩
          by_cases hvp : v = p₁
          · exact Or.inl hvp
          · exact Or.inr (hc_eq ▸ hcenter_adj hT v hvT (hc_eq.symm ▸ hvp))
        · have hva_eq : va = dcellOutsideNeighbor (starCenter T) :=
            (hT_cases hT _ hvaT).resolve_left (by rw [hva]; exact Ne.symm hca)
          have hcb : (starCenter T).1 = b := by
            rcases hT_cases hT _ hvbT with h1 | h2
            · exact (hvb.symm.trans h1).symm
            · exact absurd (hva.symm.trans (by rw [hva_eq, ← h2, hvb])) hab
          have hpair := hp_uniq (va, starCenter T)
            ⟨hva, hcb, (hva_eq ▸ dcellOutsideNeighbor_adj (starCenter T)).symm⟩
          have hva_p1 : va = p₁ := congrArg Prod.fst hpair
          refine ⟨hva_p1 ▸ hvaT, fun v hvT hv1 ↦ Or.inl ?_⟩
          have hv_eq : v = dcellOutsideNeighbor (starCenter T) :=
            (hT_cases hT _ hvT).resolve_left (by rw [hv1]; exact Ne.symm hca)
          exact hv_eq.trans (hva_eq.symm.trans hva_p1)
      apply ha
      rw [subcell_induce_sdiff_preconnected_iff]
      obtain ⟨T₀, hT₀⟩ := hFne
      have hp1_mem : p₁.2 ∈ {w : DCellVertex (m' + 1) n | (a, w) ∈ VF} := by
        change (a, p₁.2) ∈ VF
        have hp1_eq : (a, p₁.2) = p₁ := Prod.ext hp₁.symm rfl
        rw [hp1_eq]
        exact mem_subgraphSetVerts.mpr ⟨T₀, hT₀, (hT_p1 T₀ hT₀).1⟩
      have hsub_nbr : {w : DCellVertex (m' + 1) n | (a, w) ∈ VF} ⊆
          insert p₁.2 ((dcellGraph (m' + 1) n).neighborSet p₁.2) := by
        intro w hw
        rw [Set.mem_ofPred_eq, mem_subgraphSetVerts] at hw
        obtain ⟨T, hT, hwT⟩ := hw
        rw [Finset.mem_coe] at hT
        rcases (hT_p1 T hT).2 (a, w) hwT rfl with heq | hadj
        · exact Or.inl (congrArg Prod.snd heq)
        · rw [dcellGraph_succ_adj] at hadj
          rcases hadj with ⟨_, h⟩ | ⟨hlt, _, _⟩ | ⟨hlt, _, _⟩
          · exact Or.inr h
          · exact absurd hp₁ (ne_of_lt hlt)
          · exact absurd hp₁.symm (ne_of_lt hlt)
      exact dcell_induce_compl_preconnected_of_subset_closedNeighbor
        (by omega) hn hp1_mem hsub_nbr
  -- Find a completely intact subcell `a_clean`
  let touched : Finset (Fin (dcellOrder m n + 1)) :=
    Ffin.biUnion (fun T ↦ {(starCenter T).1, (dcellOutsideNeighbor (starCenter T)).1})
  have htouched_card : touched.card < Fintype.card (Fin (dcellOrder m n + 1)) := by
    have h1 : touched.card ≤ Ffin.card * 2 := by
      calc touched.card ≤ ∑ T ∈ Ffin,
            ({(starCenter T).1, (dcellOutsideNeighbor (starCenter T)).1} :
              Finset (Fin (dcellOrder m n + 1))).card := Finset.card_biUnion_le
        _ ≤ ∑ _T ∈ Ffin, 2 := Finset.sum_le_sum fun T _ ↦ Finset.card_le_two
        _ = Ffin.card * 2 := by simp
    have h2 : 2 * q ≤ dcellOrder m n := two_mul_star_bound_le_dcellOrder hn ht1
    rw [Fintype.card_fin]
    omega
  obtain ⟨a_clean, ha_clean⟩ : ∃ a : Fin (dcellOrder m n + 1), a ∉ touched := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin (dcellOrder m n + 1))) ⊆ touched :=
      fun a _ ↦ hall a
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_univ] at hcard
    omega
  have hclean_disj : ∀ x : DCellVertex (m + 1) n, x.1 = a_clean → x ∉ VF := by
    intro x hxa hxVF
    rw [mem_subgraphSetVerts] at hxVF
    obtain ⟨T, hT, hxT⟩ := hxVF
    rw [Finset.mem_coe] at hT
    apply ha_clean
    rw [Finset.mem_biUnion]
    refine ⟨T, hT, ?_⟩
    rcases hT_cases hT x hxT with h1 | h2
    · simp [hxa.symm.trans h1]
    · simp [hxa.symm.trans (congrArg Prod.fst h2)]
  have hnot_subsing :
      ¬ Subsingleton ↑(VFᶜ : Set (DCellVertex (m + 1) n)) := by
    intro hss
    have : Nontrivial (DCellVertex m n) := nontrivial_dcellVertex hn
    obtain ⟨u₁, u₂, hu12⟩ := exists_pair_ne (DCellVertex m n)
    have heq := hss.elim
      ⟨(a_clean, u₁), hclean_disj (a_clean, u₁) rfl⟩
      ⟨(a_clean, u₂), hclean_disj (a_clean, u₂) rfl⟩
    exact hu12 (congrArg (fun z : ↥VFᶜ ↦ z.1.2) heq)
  refine ⟨?_, hnot_subsing⟩
  let r : DCellVertex (m + 1) n := (a_clean, dcellZero m n (by omega))
  have hrVF : r ∉ VF := hclean_disj r rfl
  have hsub_to_compl : ∀ {b : Fin (dcellOrder m n + 1)} {u v : DCellVertex (m + 1) n}
      (hu : u ∈ dcellSubcell m n b \ VF) (hv : v ∈ dcellSubcell m n b \ VF),
      ((dcellGraph (m + 1) n).induce (dcellSubcell m n b \ VF)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ →
      ((dcellGraph (m + 1) n).induce VFᶜ).Reachable ⟨u, hu.2⟩ ⟨v, hv.2⟩ := by
    intro b u v hu hv ⟨p⟩
    let ι : ((dcellGraph (m + 1) n).induce (dcellSubcell m n b \ VF)) →g
        ((dcellGraph (m + 1) n).induce VFᶜ) :=
      { toFun := fun z ↦ ⟨z.1, z.2.2⟩
        map_rel' := fun h ↦ h }
    exact ⟨p.map ι⟩
  have hclean_pre :
      ((dcellGraph (m + 1) n).induce (dcellSubcell m n a_clean \ VF)).Preconnected := by
    have hcard0 : (VF ∩ dcellSubcell m n a_clean).ncard ≤ 1 := by
      have : VF ∩ dcellSubcell m n a_clean = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun x ⟨hxVF, hxC⟩ ↦ hclean_disj x (mem_dcellSubcell.mp hxC) hxVF
      rw [this, Set.ncard_empty]
      exact Nat.zero_le 1
    exact dcell_induce_subcell_sdiff_preconnected_of_card_le_one hn (by omega) a_clean hcard0
  have hreach_not_S1 : ∀ {x : DCellVertex (m + 1) n},
      x.1 ∉ S1 → ¬ IsBad x.1 → (hx : x ∉ VF) →
      ((dcellGraph (m + 1) n).induce VFᶜ).Reachable ⟨x, hx⟩ ⟨r, hrVF⟩ := by
    intro x hxS1 hxGood hxVF
    have hpre : ((dcellGraph (m + 1) n).induce (dcellSubcell m n x.1 \ VF)).Preconnected :=
      not_not.mp hxGood
    by_cases hxa : x.1 = a_clean
    · exact hsub_to_compl ⟨mem_dcellSubcell.mpr hxa, hxVF⟩ ⟨mem_dcellSubcell.mpr rfl, hrVF⟩
        (hclean_pre ⟨x, mem_dcellSubcell.mpr hxa, hxVF⟩ ⟨r, mem_dcellSubcell.mpr rfl, hrVF⟩)
    · obtain ⟨⟨p₁, p₂⟩, ⟨hp₁, hp₂, hp_adj⟩, _⟩ := existsUnique_crossEdge_dcellGraph hxa
      have hp₂VF : p₂ ∉ VF := hclean_disj p₂ hp₂
      have hp₁VF : p₁ ∉ VF := by
        intro hmem
        rw [mem_subgraphSetVerts] at hmem
        obtain ⟨T, hT, hp1T⟩ := hmem
        rw [Finset.mem_coe] at hT
        have hc_ne : (starCenter T).1 ≠ x.1 := fun h ↦ hxS1 (Finset.mem_image.mpr ⟨T, hT, h⟩)
        have hp1_eq : p₁ = dcellOutsideNeighbor (starCenter T) :=
          (hT_cases hT p₁ hp1T).resolve_left (by rw [hp₁]; exact Ne.symm hc_ne)
        have hne12 : p₁.1 ≠ p₂.1 := by rw [hp₁, hp₂]; exact hxa
        have hp2_eq : p₂ = dcellOutsideNeighbor p₁ :=
          (dcellGraph_adj_of_fst_ne_iff hne12).mp hp_adj
        have hp2_c : p₂ = starCenter T := by
          rw [hp2_eq, hp1_eq, dcellOutsideNeighbor_dcellOutsideNeighbor]
        exact hp₂VF (mem_subgraphSetVerts.mpr ⟨T, hT, hp2_c ▸ hcenter_mem hT⟩)
      have h1 := hsub_to_compl ⟨mem_dcellSubcell.mpr rfl, hxVF⟩ ⟨mem_dcellSubcell.mpr hp₁, hp₁VF⟩
        (hpre ⟨x, mem_dcellSubcell.mpr rfl, hxVF⟩ ⟨p₁, mem_dcellSubcell.mpr hp₁, hp₁VF⟩)
      have h2 : ((dcellGraph (m + 1) n).induce VFᶜ).Reachable ⟨p₁, hp₁VF⟩ ⟨p₂, hp₂VF⟩ :=
        SimpleGraph.Adj.reachable hp_adj
      have h3 := hsub_to_compl ⟨mem_dcellSubcell.mpr hp₂, hp₂VF⟩ ⟨mem_dcellSubcell.mpr rfl, hrVF⟩
        (hclean_pre ⟨p₂, mem_dcellSubcell.mpr hp₂, hp₂VF⟩ ⟨r, mem_dcellSubcell.mpr rfl, hrVF⟩)
      exact (h1.trans h2).trans h3
  have hreach_good : ∀ {x : DCellVertex (m + 1) n},
      ¬ IsBad x.1 → (hx : x ∉ VF) →
      ((dcellGraph (m + 1) n).induce VFᶜ).Reachable ⟨x, hx⟩ ⟨r, hrVF⟩ := by
    intro x hxGood hxVF
    by_cases hxS1 : x.1 ∈ S1
    · set a := x.1
      have hpre : ((dcellGraph (m + 1) n).induce (dcellSubcell m n a \ VF)).Preconnected :=
        not_not.mp hxGood
      set Fa := Ffin.filter (fun T ↦ (starCenter T).1 = a)
      set pa := Fa.card
      have hpa_le : pa ≤ Ffin.card := Finset.card_le_card (Finset.filter_subset _ _)
      by_cases hpa_eq : pa = q
      · have hFa_eq : Fa = Ffin :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
        have hall_c : ∀ T ∈ Ffin, (starCenter T).1 = a := fun T hT ↦ by
          rw [← hFa_eq] at hT
          exact (Finset.mem_filter.mp hT).2
        have hall_hit_a : ∀ T ∈ Ffin, (T.verts ∩ dcellSubcell m n a).Nonempty := fun T hT ↦
          ⟨starCenter T, hcenter_mem hT, mem_dcellSubcell.mpr (hall_c T hT)⟩
        have hwVF : dcellOutsideNeighbor x ∉ VF :=
          houtside_not_mem_of_all_hit hall_hit_a rfl hxVF
        have hw_ne : (dcellOutsideNeighbor x).1 ≠ a := dcellOutsideNeighbor_fst_ne x
        have hw_not_S1 : (dcellOutsideNeighbor x).1 ∉ S1 := by
          intro hmem
          obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.mp hmem
          exact hw_ne (hTeq.symm.trans (hall_c T hT))
        have hw_good : ¬ IsBad (dcellOutsideNeighbor x).1 := by
          obtain ⟨⟨p₁, p₂⟩, ⟨hp₁, hp₂, hp_adj⟩, hp_uniq⟩ :=
            existsUnique_crossEdge_dcellGraph (Ne.symm hw_ne)
          have hsub : VF ∩ dcellSubcell m n (dcellOutsideNeighbor x).1 ⊆ {p₂} := by
            rintro v ⟨hvVF, hvC⟩
            rw [mem_dcellSubcell] at hvC
            rw [mem_subgraphSetVerts] at hvVF
            obtain ⟨T, hT, hvT⟩ := hvVF
            rw [Finset.mem_coe] at hT
            have hca : (starCenter T).1 = a := hall_c T hT
            have hv_out : v = dcellOutsideNeighbor (starCenter T) :=
              (hT_cases hT v hvT).resolve_left (by rw [hvC, hca]; exact hw_ne)
            have hpair := hp_uniq (starCenter T, v)
              ⟨hca, hvC, hv_out ▸ dcellOutsideNeighbor_adj (starCenter T)⟩
            exact congrArg Prod.snd hpair
          have hnc : (VF ∩ dcellSubcell m n (dcellOutsideNeighbor x).1).ncard ≤ 1 := by
            calc (VF ∩ dcellSubcell m n (dcellOutsideNeighbor x).1).ncard
                ≤ ({p₂} : Set _).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
              _ = 1 := Set.ncard_singleton p₂
          exact not_not.mpr
            (dcell_induce_subcell_sdiff_preconnected_of_card_le_one hn (by omega) _ hnc)
        have hstep : ((dcellGraph (m + 1) n).induce VFᶜ).Reachable
            ⟨x, hxVF⟩ ⟨dcellOutsideNeighbor x, hwVF⟩ :=
          SimpleGraph.Adj.reachable (dcellOutsideNeighbor_adj x)
        exact hstep.trans (hreach_not_S1 hw_not_S1 hw_good hwVF)
      · have hpa_lt : pa ≤ q - 1 := by omega
        let A1 : Finset (DCellVertex (m + 1) n) :=
          Fa.biUnion (fun T ↦ (T.verts ∩ dcellSubcell m n a).toFinset)
        let A2 : Finset (DCellVertex (m + 1) n) :=
          Finset.univ.filter (fun u : DCellVertex (m + 1) n ↦
            u.1 = a ∧ (dcellOutsideNeighbor u).1 ∈ S1.erase a)
        have hA1_card : A1.card ≤ (1 + t) * pa := by
          have hT_le : ∀ T ∈ Fa, ((T.verts ∩ dcellSubcell m n a).toFinset).card ≤ 1 + t := by
            intro T hT
            have hTfin : T ∈ Ffin := (Finset.mem_filter.mp hT).1
            have hTenc : T.verts.encard ≤ ((1 + t : ℕ) : ℕ∞) := by
              have hle := encard_verts_le_of_isContained_starGraph (hFsub T hTfin).2
              rw [ENat.card_eq_coe_fintype_card, Fintype.card_option, Fintype.card_fin] at hle
              simpa [add_comm] using hle
            have hsub : (T.verts ∩ dcellSubcell m n a).encard ≤ ((1 + t : ℕ) : ℕ∞) :=
              (Set.encard_le_encard Set.inter_subset_left).trans hTenc
            have hcard_eq : (((T.verts ∩ dcellSubcell m n a).toFinset).card : ℕ∞) =
                (T.verts ∩ dcellSubcell m n a).encard := by
              rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
            exact_mod_cast hcard_eq.trans_le hsub
          calc A1.card ≤ ∑ T ∈ Fa, ((T.verts ∩ dcellSubcell m n a).toFinset).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _T ∈ Fa, (1 + t) := Finset.sum_le_sum hT_le
            _ = pa * (1 + t) := by simp [pa]
            _ = (1 + t) * pa := Nat.mul_comm _ _
        have hA2_card : A2.card ≤ Ffin.card - pa := by
          have hinj : Set.InjOn (fun u : DCellVertex (m + 1) n ↦ (dcellOutsideNeighbor u).1)
              (A2 : Set _) := by
            intro u hu v hv heq
            rw [Finset.mem_coe, Finset.mem_filter] at hu hv
            exact dcellOutsideNeighbor_inj_fst_on_subcell (hu.2.1.trans hv.2.1.symm) heq
          have hmaps : Set.MapsTo (fun u : DCellVertex (m + 1) n ↦ (dcellOutsideNeighbor u).1)
              (A2 : Set _) (S1.erase a : Set _) := by
            intro u hu
            rw [Finset.mem_coe, Finset.mem_filter] at hu
            exact hu.2.2
          have hle1 : A2.card ≤ (S1.erase a).card := Finset.card_le_card_of_injOn _ hmaps hinj
          have hS1_sub : S1.erase a ⊆
              (Ffin.filter (fun T ↦ (starCenter T).1 ≠ a)).image (fun T ↦ (starCenter T).1) := by
            intro b hb
            rw [Finset.mem_erase] at hb
            obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.mp hb.2
            exact Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, hTeq.symm ▸ hb.1⟩, hTeq⟩
          have hle2 : (S1.erase a).card ≤
              (Ffin.filter (fun T ↦ (starCenter T).1 ≠ a)).card :=
            (Finset.card_le_card hS1_sub).trans Finset.card_image_le
          have hpart : pa + (Ffin.filter (fun T ↦ (starCenter T).1 ≠ a)).card = Ffin.card := by
            have hdisj : Disjoint Fa (Ffin.filter (fun T ↦ (starCenter T).1 ≠ a)) := by
              rw [Finset.disjoint_left]
              intro T h1 h2
              exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
            have hunion : Fa ∪ Ffin.filter (fun T ↦ (starCenter T).1 ≠ a) = Ffin := by
              ext T
              simp only [Fa, Finset.mem_union, Finset.mem_filter]
              by_cases h : (starCenter T).1 = a <;> simp [h]
            calc pa + (Ffin.filter (fun T ↦ (starCenter T).1 ≠ a)).card
                = (Fa ∪ Ffin.filter (fun T ↦ (starCenter T).1 ≠ a)).card :=
                  (Finset.card_union_of_disjoint hdisj).symm
              _ = Ffin.card := by rw [hunion]
          omega
        have hbad_lt : (A1 ∪ A2).card < dcellOrder m n := by
          have h1 : (A1 ∪ A2).card ≤ A1.card + A2.card := Finset.card_union_le _ _
          have hmul : (1 + t) * pa = pa + t * pa := by ring
          have h3 := star_bad_bound_lt_dcellOrder (m := m) (n := n) (t := t)
            (p := pa) (f := Ffin.card) hn ht1 htm hpa_lt hFcard
          omega
        let subA : Finset (DCellVertex (m + 1) n) :=
          Finset.univ.filter (fun u : DCellVertex (m + 1) n ↦ u.1 = a)
        have hsubA_card : subA.card = dcellOrder m n := by
          have heq : (subA : Set (DCellVertex (m + 1) n)) = dcellSubcell m n a := by
            ext u
            simp only [subA, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [mem_dcellSubcell]
          rw [← Set.ncard_coe_finset, heq, ncard_dcellSubcell]
        obtain ⟨u, hu_subA, hu_not⟩ : ∃ u ∈ subA, u ∉ A1 ∪ A2 := by
          by_contra hall
          push Not at hall
          have hle := Finset.card_le_card (show subA ⊆ A1 ∪ A2 from hall)
          omega
        have hua : u.1 = a := (Finset.mem_filter.mp hu_subA).2
        have hu_not1 : u ∉ A1 := fun h ↦ hu_not (Finset.mem_union_left _ h)
        have hu_not2 : u ∉ A2 := fun h ↦ hu_not (Finset.mem_union_right _ h)
        have huVF : u ∉ VF := by
          intro hmem
          rw [mem_subgraphSetVerts] at hmem
          obtain ⟨T, hT, huT⟩ := hmem
          rw [Finset.mem_coe] at hT
          by_cases hca : (starCenter T).1 = a
          · apply hu_not1
            rw [Finset.mem_biUnion]
            refine ⟨T, Finset.mem_filter.mpr ⟨hT, hca⟩, ?_⟩
            rw [Set.mem_toFinset]
            exact ⟨huT, mem_dcellSubcell.mpr hua⟩
          · have hu_out : u = dcellOutsideNeighbor (starCenter T) :=
              (hT_cases hT u huT).resolve_left (by rw [hua]; exact Ne.symm hca)
            apply hu_not2
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ u, hua, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
            · rw [hu_out, dcellOutsideNeighbor_dcellOutsideNeighbor]
              exact hca
            · rw [hu_out, dcellOutsideNeighbor_dcellOutsideNeighbor]
              exact Finset.mem_image.mpr ⟨T, hT, rfl⟩
        have hw_not_S1 : (dcellOutsideNeighbor u).1 ∉ S1 := by
          intro hmem
          apply hu_not2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ u, hua, Finset.mem_erase.mpr ⟨?_, hmem⟩⟩
          rw [← hua]
          exact dcellOutsideNeighbor_fst_ne u
        have hwVF : dcellOutsideNeighbor u ∉ VF := by
          intro hmem
          rw [mem_subgraphSetVerts] at hmem
          obtain ⟨T, hT, hwT⟩ := hmem
          rw [Finset.mem_coe] at hT
          have hne_c : (dcellOutsideNeighbor u).1 ≠ (starCenter T).1 := fun h ↦
            hw_not_S1 (h ▸ Finset.mem_image.mpr ⟨T, hT, rfl⟩)
          have hw_eq : dcellOutsideNeighbor u = dcellOutsideNeighbor (starCenter T) :=
            (hT_cases hT _ hwT).resolve_left hne_c
          have hu_eq : u = starCenter T := dcellOutsideNeighbor_injective m n hw_eq
          exact huVF (mem_subgraphSetVerts.mpr ⟨T, hT, hu_eq ▸ hcenter_mem hT⟩)
        have hw_good : ¬ IsBad (dcellOutsideNeighbor u).1 := by
          intro hbad_w
          obtain ⟨T₀, hT₀, hT₀c⟩ := Finset.mem_image.mp hxS1
          obtain ⟨v, hvT₀, hvw⟩ := hbad_all_hit _ hbad_w T₀ hT₀
          rw [mem_dcellSubcell] at hvw
          have hne_c : (dcellOutsideNeighbor u).1 ≠ (starCenter T₀).1 := by
            rw [hT₀c, ← hua]
            exact dcellOutsideNeighbor_fst_ne u
          have hv_out : v = dcellOutsideNeighbor (starCenter T₀) :=
            (hT_cases hT₀ v hvT₀).resolve_left (by rw [hvw]; exact hne_c)
          have hu_eq : u = starCenter T₀ := dcellOutsideNeighbor_inj_fst_on_subcell
            (hua.trans hT₀c.symm) (hvw.symm.trans (congrArg Prod.fst hv_out))
          exact huVF (mem_subgraphSetVerts.mpr ⟨T₀, hT₀, hu_eq ▸ hcenter_mem hT₀⟩)
        have h1 := hsub_to_compl ⟨mem_dcellSubcell.mpr rfl, hxVF⟩ ⟨mem_dcellSubcell.mpr hua, huVF⟩
          (hpre ⟨x, mem_dcellSubcell.mpr rfl, hxVF⟩ ⟨u, mem_dcellSubcell.mpr hua, huVF⟩)
        have h2 : ((dcellGraph (m + 1) n).induce VFᶜ).Reachable
            ⟨u, huVF⟩ ⟨dcellOutsideNeighbor u, hwVF⟩ :=
          SimpleGraph.Adj.reachable (dcellOutsideNeighbor_adj u)
        exact (h1.trans h2).trans (hreach_not_S1 hw_not_S1 hw_good hwVF)
    · exact hreach_not_S1 hxS1 hxGood hxVF
  have hall_reach : ∀ z : ↥VFᶜ, ((dcellGraph (m + 1) n).induce VFᶜ).Reachable z ⟨r, hrVF⟩ := by
    rintro ⟨x, hxVF⟩
    by_cases hbad : IsBad x.1
    · have hwVF : dcellOutsideNeighbor x ∉ VF :=
        houtside_not_mem_of_all_hit (hbad_all_hit x.1 hbad) rfl hxVF
      have hw_good : ¬ IsBad (dcellOutsideNeighbor x).1 := fun hbad_w ↦
        dcellOutsideNeighbor_fst_ne x (hbad_subsingleton hbad_w hbad)
      have hstep : ((dcellGraph (m + 1) n).induce VFᶜ).Reachable
          ⟨x, hxVF⟩ ⟨dcellOutsideNeighbor x, hwVF⟩ :=
        SimpleGraph.Adj.reachable (dcellOutsideNeighbor_adj x)
      exact hstep.trans (hreach_good hw_good hwVF)
    · exact hreach_good hbad hxVF
  intro a b
  exact (hall_reach a).trans (hall_reach b).symm

/-- For all `n ≥ 2` and `1 ≤ t ≤ m + n - 1`, the `K_{1,t}`-substructure connectivity of
`dcellGraph m n` is at least `⌈(n - 1) / (1 + t)⌉ + m`. -/
theorem substructureConnectivity_dcellGraph_star_ge {m n t : ℕ}
    (hn : 2 ≤ n) (ht1 : 1 ≤ t) (htm : t ≤ m + n - 1) :
    (((n - 1 + t) / (1 + t) + m : ℕ) : ℕ∞) ≤
      (dcellGraph m n).substructureConnectivity (starGraph (none : Option (Fin t))) := by
  induction m generalizing t with
  | zero =>
    have hconn : ((n - 1 : ℕ) : ℕ∞) ≤ (dcellGraph 0 n).vertexConnectivity := by
      rw [vertexConnectivity_dcellGraph hn]
      simp
    have hbound : ∀ T : (dcellGraph 0 n).Subgraph,
        T.Connected → T.coe ⊑ starGraph (none : Option (Fin t)) →
        T.verts.encard ≤ ((1 + t : ℕ) : ℕ∞) := by
      intro T _ hsub
      have hle := encard_verts_le_of_isContained_starGraph hsub
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_option, Fintype.card_fin] at hle
      simpa [add_comm] using hle
    have h := natCast_ceil_div_le_substructureConnectivity (a := n - 1) (m := 1 + t)
      (by omega) hconn hbound
    have heq : (n - 1 + (1 + t) - 1) / (1 + t) = (n - 1 + t) / (1 + t) + 0 := by
      congr 1
      omega
    rwa [heq] at h
  | succ m ih =>
    rw [le_substructureConnectivity_iff]
    intro F hF
    by_contra hlt
    push Not at hlt
    set q := (n - 1 + t) / (1 + t) + m
    have hF_le : F.encard ≤ (q : ℕ∞) := by
      have hq1 : ((q + 1 : ℕ) : ℕ∞) = (q : ℕ∞) + 1 := by simp [q]
      have hlt' : F.encard < (q : ℕ∞) + 1 := by
        have : (n - 1 + t) / (1 + t) + (m + 1) = q + 1 := by omega
        rwa [this, hq1] at hlt
      exact Order.le_of_lt_add_one hlt'
    have hFfin : F.Finite := Set.finite_of_encard_le_coe hF_le
    let Ffin : Finset (dcellGraph (m + 1) n).Subgraph := hFfin.toFinset
    have hFfin_coe : (Ffin : Set (dcellGraph (m + 1) n).Subgraph) = F := hFfin.coe_toFinset
    have hFcard : Ffin.card ≤ q := by
      have h1 : (Ffin.card : ℕ∞) = F.encard := by
        rw [← Set.encard_coe_eq_coe_finsetCard, hFfin_coe]
      exact_mod_cast h1.trans_le hF_le
    have hFsub : ∀ T ∈ Ffin, T.Connected ∧ T.coe ⊑ starGraph (none : Option (Fin t)) := by
      intro T hT
      have hT' : T ∈ F := by rwa [← hFfin_coe]
      exact ((isSubstructureCut_iff (dcellGraph (m + 1) n) _ F).mp hF).2 T hT'
    obtain ⟨hpre, hnotss⟩ := dcell_succ_induce_compl_preconnected_of_star_substructures
      hn ht1 (by omega) (fun {t'} h1 h2 ↦ ih h1 h2) Ffin hFsub hFcard
    rw [hFfin_coe] at hpre hnotss
    rcases hF.isSubgraphCut.not_preconnected_or_subsingleton with hnp | hss
    · exact hnp hpre
    · exact hnotss hss

/-! ### 4. Star-Structure Connectivity Upper Bound and Exact Formulas -/

private theorem isVertexCut_of_neighborSet_subset {V : Type*} {G : SimpleGraph V}
    {S : Set V} {u : V} (hu : u ∈ Sᶜ) (hN : G.neighborSet u ⊆ S) : G.IsVertexCut S := by
  rw [isVertexCut_iff_not_preconnected_or_subsingleton]
  by_cases hss : Subsingleton ↑(Sᶜ : Set V)
  · exact Or.inr hss
  · left
    have : Nontrivial ↑(Sᶜ : Set V) := not_subsingleton_iff_nontrivial.mp hss
    intro hpre
    obtain ⟨⟨v, hv⟩, hvu⟩ := exists_ne (⟨u, hu⟩ : ↑(Sᶜ : Set V))
    obtain ⟨p⟩ := hpre ⟨u, hu⟩ ⟨v, hv⟩
    cases p with
    | nil => exact hvu rfl
    | @cons _ w _ huw _ => exact w.2 (hN huw)

private def dcellBaseVertex : (m n : ℕ) → (hn : 1 ≤ n) → Fin n → DCellVertex m n
  | 0, _, _, k => k
  | m + 1, n, hn, k => (0, dcellBaseVertex m n hn k)

private theorem dcellBaseVertex_zero (m n : ℕ) (hn : 1 ≤ n) :
    dcellBaseVertex m n hn ⟨0, hn⟩ = dcellZero m n hn := by
  induction m with
  | zero => rw [dcellZero_zero]; rfl
  | succ m ih => rw [dcellZero_succ]; exact Prod.ext rfl ih

private theorem dcellBaseVertex_injective (m n : ℕ) (hn : 1 ≤ n) :
    Function.Injective (dcellBaseVertex m n hn) := by
  induction m with
  | zero => exact fun _ _ h ↦ h
  | succ m ih => exact fun _ _ h ↦ ih (congrArg Prod.snd h)

private theorem dcellBaseVertex_adj {m n : ℕ} (hn : 1 ≤ n) {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) :
    (dcellGraph m n).Adj (dcellBaseVertex m n hn k₁) (dcellBaseVertex m n hn k₂) := by
  induction m with
  | zero =>
    rw [dcellGraph_zero]
    exact hne
  | succ m ih =>
    rw [dcellGraph_succ_adj]
    exact Or.inl ⟨rfl, ih⟩

private theorem starGraph_connected {W : Type*} (r : W) : (starGraph r).Connected :=
  { preconnected := fun x y ↦ by
      have hreach : ∀ z : W, (starGraph r).Reachable z r := fun z ↦ by
        by_cases hz : z = r
        · subst hz; exact .rfl
        · exact SimpleGraph.Adj.reachable (starGraph_adj.mpr ⟨hz, Or.inr rfl⟩)
      exact (hreach x).trans (hreach y).symm
    nonempty := ⟨r⟩ }

/-- For all `n ≥ 2` and `1 ≤ t ≤ m + n - 2`, the `K_{1,t}`-structure connectivity of
`dcellGraph m n` is at most `⌈(n - 1) / (1 + t)⌉ + m`. -/
theorem structureConnectivity_dcellGraph_star_le {m n t : ℕ}
    (hn : 2 ≤ n) (ht1 : 1 ≤ t) (htm : t ≤ m + n - 2) :
    (dcellGraph m n).structureConnectivity (starGraph (none : Option (Fin t))) ≤
      (((n - 1 + t) / (1 + t) + m : ℕ) : ℕ∞) := by
  classical
  have hn1 : 1 ≤ n := by omega
  let u : DCellVertex m n := dcellZero m n hn1
  let Bidx : Finset (Fin n) := Finset.univ.erase ⟨0, hn1⟩
  have hBidx_card : Bidx.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  let B : Finset (DCellVertex m n) := Bidx.image (dcellBaseVertex m n hn1)
  have hB_card : B.card = n - 1 := by
    rw [Finset.card_image_of_injective _ (dcellBaseVertex_injective m n hn1), hBidx_card]
  have hB_sub : B ⊆ (dcellGraph m n).neighborFinset u := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    have hk_ne : (⟨0, hn1⟩ : Fin n) ≠ k := Ne.symm (Finset.mem_erase.mp hk).1
    rw [SimpleGraph.mem_neighborFinset]
    simpa [u, dcellBaseVertex_zero] using dcellBaseVertex_adj (m := m) hn1 hk_ne
  have hB_clique : ∀ v ∈ B, ∀ w ∈ B, v ≠ w → (dcellGraph m n).Adj v w := by
    intro v hv w hw hne
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hw
    exact dcellBaseVertex_adj hn1 (fun h ↦ hne (congrArg _ h))
  let W : Finset (DCellVertex m n) := (dcellGraph m n).neighborFinset u \ B
  have hW_card : W.card = m := by
    have hadd : W.card + B.card = ((dcellGraph m n).neighborFinset u).card :=
      Finset.card_sdiff_add_card_eq_card hB_sub
    have hdeg : ((dcellGraph m n).neighborFinset u).card = m + n - 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, degree_dcellGraph hn1]
    omega
  let mkStar : ∀ (v : DCellVertex m n), v ∈ (dcellGraph m n).neighborFinset u →
      ∀ (L₀ : Finset (DCellVertex m n)), L₀ ⊆ ((dcellGraph m n).neighborFinset v).erase u →
      L₀.card ≤ t →
      { T : (dcellGraph m n).Subgraph //
        u ∉ T.verts ∧ insert v (L₀ : Set (DCellVertex m n)) ⊆ T.verts ∧
          Nonempty (T.coe ≃g starGraph (none : Option (Fin t))) } := fun v hv L₀ hL₀ hL₀c ↦ by
    have huv : (dcellGraph m n).Adj u v := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
    have hu_nbr_v : u ∈ (dcellGraph m n).neighborFinset v :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr huv.symm
    have hpool_card : (((dcellGraph m n).neighborFinset v).erase u).card = m + n - 2 := by
      rw [Finset.card_erase_of_mem hu_nbr_v, SimpleGraph.card_neighborFinset_eq_degree,
        degree_dcellGraph hn1]
      omega
    have hrem_card : t - L₀.card ≤ ((((dcellGraph m n).neighborFinset v).erase u) \ L₀).card := by
      have hadd := Finset.card_sdiff_add_card_eq_card hL₀
      omega
    have hex := Finset.exists_subset_card_eq hrem_card
    let L₁ := hex.choose
    have hL₁_sub : L₁ ⊆ (((dcellGraph m n).neighborFinset v).erase u) \ L₀ := hex.choose_spec.1
    have hL₁_card : L₁.card = t - L₀.card := hex.choose_spec.2
    have hdisj : Disjoint L₀ L₁ :=
      Finset.disjoint_left.mpr fun x hx0 hx1 ↦ (Finset.mem_sdiff.mp (hL₁_sub hx1)).2 hx0
    let L := L₀ ∪ L₁
    have hL_sub_erase : L ⊆ ((dcellGraph m n).neighborFinset v).erase u :=
      Finset.union_subset hL₀ (hL₁_sub.trans Finset.sdiff_subset)
    have hL_sub_nbr : L ⊆ (dcellGraph m n).neighborFinset v :=
      hL_sub_erase.trans (Finset.erase_subset _ _)
    have hL_card : L.card = t := by
      rw [Finset.card_union_of_disjoint hdisj, hL₁_card]
      omega
    let star := starSubgraphOfFinset (dcellGraph m n) v L hL_sub_nbr hL_card
    refine ⟨star.1, ?_, ?_, star.2.2⟩
    · rw [star.2.1]
      rintro (heq | huL)
      · exact (dcellGraph m n).loopless.irrefl u (heq ▸ huv)
      · exact (Finset.mem_erase.mp (hL_sub_erase huL)).1 rfl
    · rw [star.2.1]
      exact Set.insert_subset_insert (Finset.coe_subset.mpr Finset.subset_union_left)
  set c := (n - 1 + t) / (1 + t)
  let eB : Fin (n - 1) ≃ B := (B.equivFinOfCardEq hB_card).symm
  have hs_lt : ∀ i : Fin c, i.1 * (1 + t) < n - 1 := by
    intro i
    have hmul : c * (1 + t) ≤ n - 1 + t := by
      simpa [c, Nat.mul_comm] using Nat.div_mul_le_self (n - 1 + t) (1 + t)
    have hle : (i.1 + 1) * (1 + t) ≤ c * (1 + t) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.2)
    have hexp : (i.1 + 1) * (1 + t) = i.1 * (1 + t) + 1 + t := by ring
    omega
  let starB : (i : Fin c) →
      { T : (dcellGraph m n).Subgraph //
        u ∉ T.verts ∧
          (∀ j : Fin (n - 1), i.1 * (1 + t) ≤ j.1 → j.1 < i.1 * (1 + t) + 1 + t →
            (eB j).1 ∈ T.verts) ∧
          Nonempty (T.coe ≃g starGraph (none : Option (Fin t))) } := fun i ↦ by
    let s := i.1 * (1 + t)
    let v := (eB ⟨s, hs_lt i⟩).1
    have hvB : v ∈ B := (eB ⟨s, hs_lt i⟩).2
    let idx := Finset.univ.filter (fun j : Fin (n - 1) ↦ s < j.1 ∧ j.1 < s + 1 + t)
    let L₀ : Finset (DCellVertex m n) := idx.image (fun j ↦ (eB j).1)
    have hL₀_sub : L₀ ⊆ ((dcellGraph m n).neighborFinset v).erase u := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hjs : s < j.1 := (Finset.mem_filter.mp hj).2.1
      have hne_j : j ≠ ⟨s, hs_lt i⟩ := fun h ↦ by simp [h] at hjs
      have hne_v : (eB j).1 ≠ v := fun h ↦ hne_j (eB.injective (Subtype.ext h))
      have hne_u : (eB j).1 ≠ u := by
        intro h
        have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp (hB_sub (eB j).2)
        rw [h] at hadj
        exact (dcellGraph m n).loopless.irrefl u hadj
      exact Finset.mem_erase.mpr
        ⟨hne_u, (SimpleGraph.mem_neighborFinset _ _ _).mpr
          (hB_clique v hvB (eB j).1 (eB j).2 (Ne.symm hne_v))⟩
    have hL₀_card : L₀.card ≤ t := by
      have h1 : L₀.card ≤ idx.card := Finset.card_image_le
      have hmaps : Set.MapsTo Fin.val (idx : Set (Fin (n - 1)))
          (Finset.Ioo s (s + 1 + t) : Set ℕ) := by
        intro j hj
        rw [Finset.mem_coe, Finset.mem_filter] at hj
        exact Finset.mem_Ioo.mpr hj.2
      have hinj : Set.InjOn Fin.val (idx : Set (Fin (n - 1))) :=
        fun _ _ _ _ h ↦ Fin.ext h
      have h2 : idx.card ≤ (Finset.Ioo s (s + 1 + t)).card :=
        Finset.card_le_card_of_injOn Fin.val hmaps hinj
      have h3 : (Finset.Ioo s (s + 1 + t)).card = t := by
        rw [Nat.card_Ioo]
        omega
      omega
    let st := mkStar v (hB_sub hvB) L₀ hL₀_sub hL₀_card
    refine ⟨st.1, st.2.1, ?_, st.2.2.2⟩
    intro j hj1 hj2
    by_cases hjeq : j.1 = s
    · have hj_fin : j = ⟨s, hs_lt i⟩ := Fin.ext hjeq
      rw [hj_fin]
      exact st.2.2.1 (Set.mem_insert v _)
    · have hj_idx : j ∈ idx := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega, hj2⟩
      exact st.2.2.1 (Set.mem_insert_of_mem v (Finset.mem_image.mpr ⟨j, hj_idx, rfl⟩))
  let starW : W →
      { T : (dcellGraph m n).Subgraph //
        u ∉ T.verts ∧
          Nonempty (T.coe ≃g starGraph (none : Option (Fin t))) } := fun w ↦ by
    let st := mkStar w.1 (Finset.mem_sdiff.mp w.2).1 ∅ (Finset.empty_subset _) (Nat.zero_le t)
    exact ⟨st.1, st.2.1, st.2.2.2⟩
  let fam : Fin c ⊕ W → (dcellGraph m n).Subgraph :=
    Sum.elim (fun i ↦ (starB i).1) (fun w ↦ (starW w).1)
  let F : Set (dcellGraph m n).Subgraph := Set.range fam
  have hu_not_mem : u ∉ subgraphSetVerts F := by
    rw [mem_subgraphSetVerts]
    rintro ⟨_, ⟨x, rfl⟩, huT⟩
    cases x with
    | inl i => exact (starB i).2.1 huT
    | inr w => exact (starW w).2.1 huT
  have hN_sub : (dcellGraph m n).neighborSet u ⊆ subgraphSetVerts F := by
    intro x hx
    have hx_fin : x ∈ (dcellGraph m n).neighborFinset u :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hx
    rw [mem_subgraphSetVerts]
    by_cases hxB : x ∈ B
    · let j : Fin (n - 1) := eB.symm ⟨x, hxB⟩
      have hi_lt : j.1 / (1 + t) < c := by
        have hmul : j.1 / (1 + t) * (1 + t) ≤ j.1 := by
          simpa [Nat.mul_comm] using Nat.div_mul_le_self j.1 (1 + t)
        have hstep : (j.1 / (1 + t) + 1) * (1 + t) ≤ n - 1 + t := by
          have : (j.1 / (1 + t) + 1) * (1 + t) = j.1 / (1 + t) * (1 + t) + (1 + t) := by ring
          omega
        have hle : j.1 / (1 + t) + 1 ≤ c := (Nat.le_div_iff_mul_le (by omega)).2 hstep
        omega
      let i : Fin c := ⟨j.1 / (1 + t), hi_lt⟩
      have hj1 : i.1 * (1 + t) ≤ j.1 := by
        simpa [i, Nat.mul_comm] using Nat.div_mul_le_self j.1 (1 + t)
      have hj2 : j.1 < i.1 * (1 + t) + 1 + t := by
        have hlt := Nat.lt_div_mul_add (a := j.1) (b := 1 + t) (by omega)
        have : j.1 / (1 + t) * (1 + t) + (1 + t) = i.1 * (1 + t) + 1 + t := by simp [i]; ring
        omega
      refine ⟨(starB i).1, ⟨Sum.inl i, rfl⟩, ?_⟩
      have hxeB : (eB j).1 = x := congrArg Subtype.val (eB.apply_symm_apply ⟨x, hxB⟩)
      exact hxeB ▸ (starB i).2.2.1 j hj1 hj2
    · have hxW : x ∈ W := Finset.mem_sdiff.mpr ⟨hx_fin, hxB⟩
      let st := mkStar x (Finset.mem_sdiff.mp hxW).1 ∅ (Finset.empty_subset _) (Nat.zero_le t)
      refine ⟨(starW ⟨x, hxW⟩).1, ⟨Sum.inr ⟨x, hxW⟩, rfl⟩, ?_⟩
      exact st.2.2.1 (Set.mem_insert x _)
  have hcut : (dcellGraph m n).IsStructureCut (starGraph (none : Option (Fin t))) F := by
    rw [isStructureCut_iff, isSubgraphCut_iff]
    refine ⟨⟨⟨u, hu_not_mem⟩, isVertexCut_of_neighborSet_subset hu_not_mem hN_sub⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    cases x with
    | inl i => exact (starB i).2.2.2
    | inr w => exact (starW w).2.2
  have hF_card : F.encard ≤ ((c + m : ℕ) : ℕ∞) := by
    have hrange : F = fam '' Set.univ := (Set.image_univ).symm
    rw [hrange]
    calc (fam '' Set.univ).encard ≤ (Set.univ : Set (Fin c ⊕ W)).encard := Set.encard_image_le _ _
      _ = ENat.card (Fin c ⊕ W) := Set.encard_univ _
      _ = ((c + m : ℕ) : ℕ∞) := by
          rw [ENat.card_eq_coe_fintype_card, Fintype.card_sum, Fintype.card_fin,
            Fintype.card_coe, hW_card]
  exact (structureConnectivity_le_encard hcut).trans hF_card

/-- For all `n ≥ 2` and `1 ≤ t ≤ m + n - 2`, the `K_{1,t}`-structure connectivity of
`dcellGraph m n` equals `⌈(n - 1) / (1 + t)⌉ + m`. -/
theorem structureConnectivity_dcellGraph_star_eq {m n t : ℕ}
    (hn : 2 ≤ n) (ht1 : 1 ≤ t) (htm : t ≤ m + n - 2) :
    (dcellGraph m n).structureConnectivity (starGraph (none : Option (Fin t))) =
      (((n - 1 + t) / (1 + t) + m : ℕ) : ℕ∞) :=
  le_antisymm (structureConnectivity_dcellGraph_star_le hn ht1 htm)
    ((substructureConnectivity_dcellGraph_star_ge hn ht1 (by omega)).trans
      (substructureConnectivity_le_structureConnectivity (starGraph_connected _)))

/-- For all `n ≥ 2` and `1 ≤ t ≤ m + n - 2`, the `K_{1,t}`-substructure connectivity of
`dcellGraph m n` equals `⌈(n - 1) / (1 + t)⌉ + m`. -/
theorem substructureConnectivity_dcellGraph_star_eq {m n t : ℕ}
    (hn : 2 ≤ n) (ht1 : 1 ≤ t) (htm : t ≤ m + n - 2) :
    (dcellGraph m n).substructureConnectivity (starGraph (none : Option (Fin t))) =
      (((n - 1 + t) / (1 + t) + m : ℕ) : ℕ∞) :=
  le_antisymm
    ((substructureConnectivity_le_structureConnectivity (starGraph_connected _)).trans
      (structureConnectivity_dcellGraph_star_le hn ht1 htm))
    (substructureConnectivity_dcellGraph_star_ge hn ht1 (by omega))

end Papers.arxiv_2212_13003
