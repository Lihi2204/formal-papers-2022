module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rameez Raja, Samir Ahmad Wagay, "Some
   invariants related to threshold and chain graphs", arXiv:2211.12309,
   https://arxiv.org/abs/2211.12309. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12309.Defs
public import PaperLib.Combinatorics.SimpleGraph.ThresholdDimension
public import PaperLib.Combinatorics.SimpleGraph.ThresholdGraph
public import PaperLib.Combinatorics.SimpleGraph.MetricDimensionExtremal
public import PaperLib.Combinatorics.SimpleGraph.TreeMetricDimension

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Threshold Dimension of Threshold Graphs for `arxiv-2211.12309`

Formalization of the threshold-dimension section (§3, `main.tex:371-417`, excluding §3.1) of
Rameez Raja & Samir Ahmad Wagay, *Some invariants related to threshold and chain graphs*
(`arXiv:2211.12309`, 2022-11-22), using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2211_12309.thresholdDim_eq_metricDim_of_card_le_four`: irreducibility
  (`G.thresholdDim = G.metricDim`) of every finite connected graph of order at most `4`.
* `Papers.arxiv_2211_12309.thresholdDim_creationThresholdGraph_one_block`: exact threshold
  dimension `t - 1 + minThresholdCover s` of 1-block threshold graphs `0^s 1^t` (`3 ≤ s`,
  `1 ≤ t`).
* `Papers.arxiv_2211_12309.exm_385_literal_counterexample`,
  `Papers.arxiv_2211_12309.exm_385_repaired`: Case 1 counterexample (`2359 - 11 > 2^{11} - 1`)
  and repaired computation (`k = 12`, `τ = 26`) for `Exm@385`.
* `Papers.arxiv_2211_12309.thresholdDim_creationThresholdGraph_two_blocks`,
  `Papers.arxiv_2211_12309.thm_23_i_literal_counterexample`,
  `Papers.arxiv_2211_12309.thm_23_iii_literal_counterexample`: sharp repaired 2-block threshold
  dimension theorem `sharpTauTwo s₁ t₁ s₂ t₂` and literal counterexamples to unqualified `(i)`
  and `(iii)` of `Thm \ref{23}`.
* `Papers.arxiv_2211_12309.thm_24_refuted`, `Papers.arxiv_2211_12309.thm_24_nonvacuity`:
  Case 2 refutation of `Thm \ref{24}` on `(s = ![1, 1, 1], t = ![3, 1, 1])` (`τ = 4`) and
  non-vacuity witness; `Rem@418-419` is omitted as downstream of refuted `Thm \ref{24}`.

## Source correspondence

* `main.tex`:
  * `§3` (`main.tex:375`): `thresholdDim_eq_metricDim_of_card_le_four`.
  * `§3` (`main.tex:377-384`, `Lem \ref{cc}`): `thresholdDim_creationThresholdGraph_one_block`.
  * `§3` (`main.tex:385-387`, `Exm@385`): `exm_385_literal_counterexample`, `exm_385_repaired`.
  * `§3` (`main.tex:389-404`, `Thm \ref{23}`): `thresholdDim_creationThresholdGraph_two_blocks`,
    `thm_23_i_literal_counterexample`, `thm_23_iii_literal_counterexample`.
  * `§3` (`main.tex:406-413`, `Thm \ref{24}`): `thm_24_refuted`, `thm_24_nonvacuity`.

## Formalization Notes

* `Exm@385` (`main.tex:385-387`, Case 1): claims `2359 - 11 ≤ 2^{11} - 1` (`2348 ≤ 2047`, false)
  and `τ = 25`; the minimal cover is `k = 12`, giving `τ = 26`.
* `Thm \ref{23}` (`main.tex:389-404`, Case 1): clauses `(i)`–`(iii)` lack regime separation and
  minimality of `k₁, k₂`, failing at `(1, 3, 1, 1)` for `(i)` and `(2, 1, 2, 1)` for `(iii)`;
  repaired via `sharpTauTwo`.
* `Thm \ref{24}` (`main.tex:406-413`, Case 2): irreparably false at `s = ![1, 1, 1]`,
  `t = ![3, 1, 1]`, where `τ(G) = 4` while `(i)` and `(ii)` predict `3` and `(iii)`/`(iv)` do not
  trigger. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2211_12309

open SimpleGraph

/-! ### 1. Irreducibility of Connected Graphs of Order `≤ 4` -/

section SmallOrder

private lemma metricDim_le_card_sub_two_of_ne_top {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (hne : G ≠ ⊤) :
    G.metricDim ≤ Fintype.card V - 2 := by
  classical
  have ⟨x, y, hxy, hnadj⟩ : ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra hall
    push Not at hall
    exact hne (by ext a b; exact ⟨fun h ↦ h.ne, fun hab ↦ hall a b hab⟩)
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
  have h1lt : 1 < p.length := hp ▸ hconn.one_lt_dist_of_ne_of_not_adj hxy hnadj
  cases p with
  | nil => simp at h1lt
  | @cons _ w _ hxw p1 =>
    cases p1 with
    | nil => simp at h1lt
    | @cons _ u _ hwu q =>
      have hx_dist1 : G.dist x w = 1 := dist_eq_one_iff_adj.mpr hxw
      have hx_dist_le : G.dist x u ≤ 2 := dist_le (Walk.cons hxw (Walk.cons hwu .nil))
      have htri : G.dist x y ≤ G.dist x u + G.dist u y := hconn.dist_triangle
      have huy_le : G.dist u y ≤ q.length := dist_le q
      have hp_len : G.dist x y = q.length + 2 := by
        simpa [Walk.length_cons, Nat.add_assoc] using hp.symm
      have hx_dist2 : G.dist x u = 2 := by omega
      have hxu : x ≠ u := fun h ↦ by subst h; simp at hx_dist2
      have hwu_ne : w ≠ u := hwu.ne
      have hxw_ne : x ≠ w := hxw.ne
      have hnxu : ¬ G.Adj x u := fun h ↦ by rw [dist_eq_one_iff_adj.mpr h] at hx_dist2; omega
      let S : Finset V := Finset.univ \ {w, u}
      have hxS : x ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxw_ne, hxu]⟩
      have hgen : G.IsMetricGenerator (S : Set V) := by
        rw [hconn.isMetricGenerator_iff_dist]
        intro a b hab
        by_cases ha : a ∈ S
        · exact ⟨a, ha, by simp [(hconn.pos_dist_of_ne hab).ne]⟩
        by_cases hb : b ∈ S
        · exact ⟨b, hb, by simp [(hconn.pos_dist_of_ne hab.symm).ne.symm]⟩
        have haw : a = w ∨ a = u := by simpa [S, or_iff_not_imp_left] using ha
        have hbw : b = w ∨ b = u := by simpa [S, or_iff_not_imp_left] using hb
        refine ⟨x, hxS, ?_⟩
        rcases haw with rfl | rfl <;> rcases hbw with rfl | rfl <;>
          first | exact (hab rfl).elim | omega
      have hsum : S.card + ({w, u} : Finset V).card = Fintype.card V := by
        dsimp only [S]
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
      rw [Finset.card_pair hwu_ne] at hsum
      exact (metricDim_le_of_isMetricGenerator hgen).trans_eq (by omega)

private lemma dist_getVert_eq_of_shortest {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.length = G.dist u v) {i : ℕ} (hi : i ≤ p.length) :
    G.dist u (p.getVert i) = i := by
  have hsub := length_eq_dist_of_subwalk hp (p.isSubwalk_take i)
  rw [Walk.take_length, Nat.min_eq_left hi] at hsub
  exact hsub.symm

private lemma nonempty_iso_pathGraph_of_metricDim_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdim : G.metricDim = 1) :
    Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  classical
  obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_metricDim
  rw [hdim] at hScard
  obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hScard
  have hd_inj : Function.Injective (G.dist s) := fun x y hdxy ↦ by
    by_contra hne
    obtain ⟨w, hw, hdiff⟩ :=
      (hconn.isMetricGenerator_iff_dist (({s} : Finset V) : Set V)).mp hS hne
    rw [Finset.mem_coe, Finset.mem_singleton] at hw; subst hw; exact hdiff hdxy
  have hd_lt : ∀ v : V, G.dist s v < Fintype.card V := fun v ↦ by
    obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist s v
    have hsupp : p.support.length ≤ Fintype.card V :=
      (List.toFinset_card_of_nodup hp_path.support_nodup).symm ▸ Finset.card_le_univ _
    rw [Walk.length_support] at hsupp; omega
  let e : V ≃ Fin (Fintype.card V) := Equiv.ofBijective (fun v ↦ ⟨G.dist s v, hd_lt v⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ hxy ↦ hd_inj (congrArg Fin.val hxy), by simp⟩)
  have hadj_step : ∀ a b : V, G.dist s a + 1 = G.dist s b → G.Adj a b := fun a b hlt ↦ by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist s b
    have hnp : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    have hdw : G.dist s p.penultimate = G.dist s a := by
      have hlen := dist_getVert_eq_of_shortest hp (Nat.sub_le p.length 1)
      change G.dist s p.penultimate = p.length - 1 at hlen; omega
    exact (hd_inj hdw) ▸ p.adj_penultimate hnp
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {u v} ↦ ?_ }⟩
  rw [pathGraph_adj]
  change G.dist s u + 1 = G.dist s v ∨ G.dist s v + 1 = G.dist s u ↔ G.Adj u v
  constructor
  · rintro (h | h)
    · exact hadj_step u v h
    · exact (hadj_step v u h).symm
  · intro hadj
    rcases Adj.diff_dist_adj (G := G) (u := s) hadj with h0 | h1 | h2
    · exact (hadj.ne (hd_inj h0.symm)).elim
    · exact Or.inl h1.symm
    · have hne : G.dist s u ≠ G.dist s v := fun h ↦ hadj.ne (hd_inj h)
      right; omega

/-- Every finite connected graph of order at most `4` is irreducible:
`G.thresholdDim = G.metricDim` (`§3`, `main.tex:375`). -/
theorem thresholdDim_eq_metricDim_of_card_le_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : Fintype.card V ≤ 4) :
    G.thresholdDim = G.metricDim := by
  refine le_antisymm (thresholdDim_le_metricDim G) ?_
  rw [le_thresholdDim_iff]; intro H hGH
  have hHconn : H.Connected :=
    { preconnected := fun x y ↦ (hconn x y).mono hGH, nonempty := hconn.nonempty }
  rcases le_or_gt (Fintype.card V) 1 with h1 | h2
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h1
    simp [metricDim_of_subsingleton]
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp h2
    by_cases htop : G = ⊤
    · subst htop; rw [top_le_iff.mp hGH]
    · have hG_le : G.metricDim ≤ Fintype.card V - 2 :=
        metricDim_le_card_sub_two_of_ne_top hconn h2 htop
      have hH_ge : 1 ≤ H.metricDim := one_le_metricDim_of_nontrivial H
      by_contra hlt
      have hH1 : H.metricDim = 1 := by omega
      obtain ⟨e⟩ := nonempty_iso_pathGraph_of_metricDim_one hHconn hH1
      have hHTree : H.IsTree := e.isTree_iff.mpr (isTree_pathGraph.mpr (by omega))
      exact hlt ((le_antisymm hGH ((isTree_iff_minimal_connected.mp hHTree).2 hconn hGH)) ▸ le_rfl)

end SmallOrder

/-! ### 2. Binary-Signature Pigeonhole Helpers -/

section SignatureHelpers

private lemma natCard_subtype_exists_eq_false {A : Type*} [Fintype A] :
    Nat.card {f : A → Bool // ∃ a : A, f a = false} = 2 ^ Fintype.card A - 1 := by
  classical
  let P : (A → Bool) → Prop := fun f ↦ ∃ a : A, f a = false
  have hsum := Fintype.card_congr (Equiv.sumCompl P)
  let _ : Unique {f : A → Bool // ¬ P f} :=
    { default := ⟨fun _ ↦ true, fun ⟨_, ha⟩ ↦ Bool.false_ne_true ha.symm⟩
      uniq := fun ⟨_, hf⟩ ↦ Subtype.ext <| funext fun a ↦
        Bool.eq_true_of_not_eq_false fun h ↦ hf ⟨a, h⟩ }
  have h1 : Fintype.card {f : A → Bool // ¬ P f} = 1 := Fintype.card_unique
  rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_bool] at hsum
  rw [Nat.card_eq_fintype_card]
  change Fintype.card {f : A → Bool // P f} = 2 ^ Fintype.card A - 1
  omega

private lemma natCard_subtype_exists_inl_eq_false {A B : Type*} [Fintype A] [Fintype B] :
    Nat.card {f : A ⊕ B → Bool // ∃ a : A, f (.inl a) = false} =
      2 ^ (Fintype.card A + Fintype.card B) - 2 ^ Fintype.card B := by
  classical
  let P : (A ⊕ B → Bool) → Prop := fun f ↦ ∃ a : A, f (.inl a) = false
  have hcompl : {f : A ⊕ B → Bool // ¬ P f} ≃ (B → Bool) :=
    { toFun := fun ⟨f, _⟩ b ↦ f (.inr b)
      invFun := fun g ↦ ⟨Sum.elim (fun _ ↦ true) g, fun ⟨_, ha⟩ ↦ Bool.false_ne_true ha.symm⟩
      left_inv := fun ⟨_, hf⟩ ↦ Subtype.ext <| funext fun
        | .inl a => (Bool.eq_true_of_not_eq_false fun h ↦ hf ⟨a, h⟩).symm
        | .inr _ => rfl
      right_inv := fun _ ↦ rfl }
  have hsum := Fintype.card_congr (Equiv.sumCompl P)
  rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_sum, Fintype.card_bool,
    Fintype.card_congr hcompl, Fintype.card_fun, Fintype.card_bool] at hsum
  rw [Nat.card_eq_fintype_card]
  change Fintype.card {f : A ⊕ B → Bool // P f} = _
  omega

private lemma dist_eq_one_or_two_of_isUniversal {V : Type*} {H : SimpleGraph V}
    {u₀ : V} (hu₀ : H.IsUniversal u₀) {x y : V} (hxy : x ≠ y) :
    (H.Adj x y → H.dist x y = 1) ∧ (¬ H.Adj x y → H.dist x y = 2) := by
  have hconn : H.Connected := Connected.of_isUniversal hu₀
  refine ⟨dist_eq_one_iff_adj.mpr, fun hnadj ↦ ?_⟩
  have h1 : 1 < H.dist x y := hconn.one_lt_dist_of_ne_of_not_adj hxy hnadj
  have h2 : H.dist x y ≤ 2 := by
    by_cases hxu : x = u₀
    · subst hxu; exact absurd (hu₀ hxy) hnadj
    · by_cases hyu : y = u₀
      · subst hyu; exact absurd (hu₀ (Ne.symm hxy)).symm hnadj
      · calc H.dist x y ≤ H.dist x u₀ + H.dist u₀ y := hconn.dist_triangle
          _ = 1 + 1 := by
            rw [dist_eq_one_iff_adj.mpr (hu₀ (Ne.symm hxu)).symm,
              dist_eq_one_iff_adj.mpr (hu₀ (Ne.symm hyu))]
  omega

private lemma dist_ne_iff_adj_ne_of_isUniversal {V : Type*} {H : SimpleGraph V}
    {u₀ : V} (hu₀ : H.IsUniversal u₀) {w x y : V} (hwx : w ≠ x) (hwy : w ≠ y) :
    H.dist w x ≠ H.dist w y ↔ (H.Adj w x ↔ ¬ H.Adj w y) := by
  classical
  have hx := dist_eq_one_or_two_of_isUniversal hu₀ hwx
  have hy := dist_eq_one_or_two_of_isUniversal hu₀ hwy
  by_cases h1 : H.Adj w x <;> by_cases h2 : H.Adj w y
  · simp [h1, h2, hx.1 h1, hy.1 h2]
  · simp [h1, h2, hx.1 h1, hy.2 h2]
  · simp [h1, h2, hx.2 h1, hy.1 h2]
  · simp [h1, h2, hx.2 h1, hy.2 h2]

private lemma card_le_two_pow_of_resolves {V : Type*} {H : SimpleGraph V}
    {u₀ : V} (hu₀ : H.IsUniversal u₀) {R T : Finset V} (hdisj : Disjoint R T)
    (hres : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∃ w ∈ R, H.dist w x ≠ H.dist w y) :
    T.card ≤ 2 ^ R.card := by
  classical
  let φ : T → (R → Bool) := fun x w ↦ decide (H.Adj w.1 x.1)
  have hinj : Function.Injective φ := by
    intro x y hxy
    apply Subtype.ext
    by_contra hne
    obtain ⟨w, hwR, hdiff⟩ := hres x.1 x.2 y.1 y.2 hne
    have hwx : w ≠ x.1 := fun h ↦ Finset.disjoint_left.mp hdisj hwR (h ▸ x.2)
    have hwy : w ≠ y.1 := fun h ↦ Finset.disjoint_left.mp hdisj hwR (h ▸ y.2)
    have hadj := (dist_ne_iff_adj_ne_of_isUniversal hu₀ hwx hwy).mp hdiff
    have hcon := congrFun hxy ⟨w, hwR⟩
    simp only [φ, decide_eq_decide] at hcon
    tauto
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective φ hinj

private lemma card_le_two_pow_sub_one_of_resolves_universal {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {u₀ : V} (hu₀ : H.IsUniversal u₀) {R T : Finset V}
    (hdisj : Disjoint R T) {y₀ : V} (hy₀R : y₀ ∉ R) (hy₀T : y₀ ∉ T)
    (hy₀_univ : ∀ w ∈ R, H.Adj w y₀)
    (hres : ∀ x ∈ insert y₀ T, ∀ y ∈ insert y₀ T, x ≠ y →
      ∃ w ∈ R, H.dist w x ≠ H.dist w y) :
    T.card ≤ 2 ^ R.card - 1 := by
  classical
  let φ : T → {f : R → Bool // ∃ w : R, f w = false} := fun x ↦
    ⟨fun w ↦ decide (H.Adj w.1 x.1), by
      have hne : x.1 ≠ y₀ := fun h ↦ hy₀T (h ▸ x.2)
      obtain ⟨w, hwR, hdiff⟩ := hres x.1 (Finset.mem_insert_of_mem x.2) y₀
        (Finset.mem_insert_self y₀ T) hne
      have hwx : w ≠ x.1 := fun h ↦ Finset.disjoint_left.mp hdisj hwR (h ▸ x.2)
      have hwy : w ≠ y₀ := fun h ↦ hy₀R (h ▸ hwR)
      have hadj := (dist_ne_iff_adj_ne_of_isUniversal hu₀ hwx hwy).mp hdiff
      refine ⟨⟨w, hwR⟩, decide_eq_false (fun h ↦ hadj.mp h (hy₀_univ w hwR))⟩⟩
  have hinj : Function.Injective φ := by
    intro x y hxy
    apply Subtype.ext
    by_contra hne
    obtain ⟨w, hwR, hdiff⟩ := hres x.1 (Finset.mem_insert_of_mem x.2) y.1
      (Finset.mem_insert_of_mem y.2) hne
    have hwx : w ≠ x.1 := fun h ↦ Finset.disjoint_left.mp hdisj hwR (h ▸ x.2)
    have hwy : w ≠ y.1 := fun h ↦ Finset.disjoint_left.mp hdisj hwR (h ▸ y.2)
    have hadj := (dist_ne_iff_adj_ne_of_isUniversal hu₀ hwx hwy).mp hdiff
    have hcon := congrFun (congrArg Subtype.val hxy) ⟨w, hwR⟩
    simp only [φ, decide_eq_decide] at hcon
    tauto
  have hle := Fintype.card_le_of_injective φ hinj
  rw [← Nat.card_eq_fintype_card (α := {f : R → Bool // ∃ w : R, f w = false}),
    natCard_subtype_exists_eq_false (A := R), Fintype.card_coe, Fintype.card_coe] at hle
  exact hle

private lemma card_sdiff_inter_univ_ge_sub_one {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {S J : Finset V} (hS : H.IsMetricGenerator (S : Set V))
    (hJ : ∀ u ∈ J, H.IsUniversal u) :
    J.card - 1 ≤ (S ∩ J).card ∧
      ((S ∩ J).card = J.card ∨
        ∃ y₀ ∈ J, y₀ ∉ S ∧ (S ∩ J).card = J.card - 1) := by
  have hle : (J \ S).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hne
    rw [Finset.mem_sdiff] at hx hy
    have htw : H.IsTwin x y := by
      rw [isTwin_iff_forall_adj_of_ne]
      exact ⟨hne, fun w hwx hwy ↦ ⟨fun _ ↦ hJ y hy.1 hwy.symm, fun _ ↦ hJ x hx.1 hwx.symm⟩⟩
    obtain ⟨w, hwS, hmem⟩ := hS.inter_pair_nonempty_of_isTwin htw
    rcases hmem with rfl | rfl
    · exact hx.2 hwS
    · exact hy.2 hwS
  have hsum : (S ∩ J).card + (J \ S).card = J.card := by
    rw [Finset.inter_comm]
    exact Finset.card_inter_add_card_sdiff J S
  refine ⟨by omega, ?_⟩
  by_cases h0 : (J \ S).card = 0
  · left; omega
  · right
    have h1 : (J \ S).card = 1 := by omega
    obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp h1
    have hy₀_mem : y₀ ∈ J \ S := hy₀ ▸ Finset.mem_singleton_self y₀
    rw [Finset.mem_sdiff] at hy₀_mem
    exact ⟨y₀, hy₀_mem.1, hy₀_mem.2, by omega⟩

private lemma two_pow_sub_two_pow_ge_sub {a b : ℕ} (hab : a ≤ b) :
    b - a ≤ 2 ^ b - 2 ^ a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ k ih =>
    have ih' := ih (Nat.le_add_right a k)
    have h1 : 1 ≤ 2 ^ (a + k) := Nat.one_le_two_pow
    have h2 : 2 ^ a ≤ 2 ^ (a + k) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← Nat.add_assoc, pow_succ]
    omega

private lemma exists_inj_of_natCard_le {α β : Type*} [Finite α] [Finite β]
    (h : Nat.card α ≤ Nat.card β) : ∃ f : α → β, Function.Injective f := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  let eA := Fintype.equivFin α
  let eB := Fintype.equivFin β
  refine ⟨fun x ↦ eB.symm ⟨(eA x).1, lt_of_lt_of_le (eA x).isLt h⟩, fun x y hxy ↦ ?_⟩
  have heq : (⟨(eA x).1, lt_of_lt_of_le (eA x).isLt h⟩ : Fin (Fintype.card β)) =
      ⟨(eA y).1, lt_of_lt_of_le (eA y).isLt h⟩ := eB.symm.injective hxy
  exact eA.injective (Fin.ext (Fin.mk.inj heq))

private lemma thresholdDim_le_of_injRule {V A B : Type*} [Fintype V] [Fintype A]
    {G : SimpleGraph V} {fW : B → V} {fT : A → V} {y₀ : V}
    (hfW : Function.Injective fW) (hfT : Function.Injective fT)
    (hdisj : ∀ a b, fT a ≠ fW b) (hy₀W : ∀ b, fW b ≠ y₀) (hy₀T : ∀ a, fT a ≠ y₀)
    (hy₀_univ : G.IsUniversal y₀) (rule : A → B → Bool)
    (hpres : ∀ a b, G.Adj (fT a) (fW b) → rule a b = true)
    (hfalse : ∀ a, ∃ b, rule a b = false) (hinj : Function.Injective rule) :
    G.thresholdDim ≤ Fintype.card V - 1 - Fintype.card A := by
  classical
  let H : SimpleGraph V :=
    { Adj x y := G.Adj x y ∨
        ∃ a b, rule a b = true ∧ ((x = fT a ∧ y = fW b) ∨ (y = fT a ∧ x = fW b))
      symm := ⟨fun _ _ h ↦ h.elim (fun hG ↦ Or.inl hG.symm)
        fun ⟨a, b, hr, h⟩ ↦ Or.inr ⟨a, b, hr, h.symm⟩⟩
      loopless := ⟨fun x h ↦ h.elim (G.loopless.irrefl x) fun ⟨a, b, _, h⟩ ↦
        h.elim (fun p ↦ hdisj a b (p.1.symm.trans p.2))
          fun p ↦ hdisj a b (p.1.symm.trans p.2)⟩ }
  have hGH : G ≤ H := fun _ _ h ↦ Or.inl h
  have hy₀_H : H.IsUniversal y₀ := fun _ hv ↦ hGH (hy₀_univ hv)
  have hadj_TW : ∀ a b, H.Adj (fT a) (fW b) ↔ rule a b = true := fun a b ↦
    ⟨by rintro (h | ⟨a', b', hr, ⟨h1, h2⟩ | ⟨_, h2⟩⟩)
        · exact hpres a b h
        · rw [hfT h1, hfW h2]; exact hr
        · exact absurd h2 (hdisj a b'),
      fun hr ↦ Or.inr ⟨a, b, hr, Or.inl ⟨rfl, rfl⟩⟩⟩
  let T : Finset V := Finset.univ.image fT
  let S : Finset V := (Finset.univ \ T).erase y₀
  have hT_card : T.card = Fintype.card A := by
    rw [Finset.card_image_of_injective _ hfT, Finset.card_univ]
  have hy₀T' : y₀ ∉ T := fun h ↦
    let ⟨a, _, ha⟩ := Finset.mem_image.mp h; hy₀T a ha
  have hScard : S.card = Fintype.card V - 1 - Fintype.card A := by
    dsimp only [S]
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
    rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy₀T'⟩)]
    rw [Finset.card_univ, hT_card] at hsum; omega
  have hfW_mem : ∀ b : B, fW b ∈ S := fun b ↦ Finset.mem_erase.mpr
    ⟨hy₀W b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦
      let ⟨a, _, ha⟩ := Finset.mem_image.mp h; hdisj a b ha⟩⟩
  have hgen : H.IsMetricGenerator (S : Set V) := by
    rw [(Connected.of_isUniversal hy₀_H).isMetricGenerator_iff_dist]
    intro x y hxy
    by_cases hx : x ∈ S
    · exact ⟨x, hx, by simp [((Connected.of_isUniversal hy₀_H).pos_dist_of_ne hxy).ne]⟩
    by_cases hy : y ∈ S
    · exact ⟨y, hy, by simp [((Connected.of_isUniversal hy₀_H).pos_dist_of_ne hxy.symm).ne.symm]⟩
    have hnot : ∀ z : V, z ∉ S → z = y₀ ∨ ∃ a : A, z = fT a := fun z hz ↦ by
      by_cases hzy : z = y₀
      · exact Or.inl hzy
      · have hzT : z ∈ T := by
          by_contra hn
          exact hz (Finset.mem_erase.mpr ⟨hzy, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩⟩)
        rcases Finset.mem_image.mp hzT with ⟨a, _, rfl⟩; exact Or.inr ⟨a, rfl⟩
    rcases hnot x hx with rfl | ⟨ax, rfl⟩ <;> rcases hnot y hy with rfl | ⟨ay, rfl⟩
    · exact absurd rfl hxy
    · obtain ⟨b, hb⟩ := hfalse ay
      refine ⟨fW b, hfW_mem b, ?_⟩
      rw [dist_ne_iff_adj_ne_of_isUniversal hy₀_H (hy₀W b) (hdisj ay b).symm,
        H.adj_comm (fW b) (fT ay), hadj_TW ay b, hb]
      exact iff_of_true (hy₀_H (hy₀W b).symm).symm Bool.false_ne_true
    · obtain ⟨b, hb⟩ := hfalse ax
      refine ⟨fW b, hfW_mem b, ?_⟩
      rw [dist_ne_iff_adj_ne_of_isUniversal hy₀_H (hdisj ax b).symm (hy₀W b),
        H.adj_comm (fW b) (fT ax), hadj_TW ax b, hb]
      exact iff_of_false Bool.false_ne_true (not_not.mpr (hy₀_H (hy₀W b).symm).symm)
    · have ⟨b, hb_ne⟩ : ∃ b : B, rule ax b ≠ rule ay b := by
        by_contra hall; push Not at hall; exact hxy (congrArg fT (hinj (funext hall)))
      refine ⟨fW b, hfW_mem b, ?_⟩
      rw [dist_ne_iff_adj_ne_of_isUniversal hy₀_H (hdisj ax b).symm (hdisj ay b).symm,
        H.adj_comm (fW b) (fT ax), H.adj_comm (fW b) (fT ay), hadj_TW ax b, hadj_TW ay b]
      cases ha : rule ax b <;> cases hb : rule ay b <;> simp_all
  exact (thresholdDim_le_of_le hGH).trans ((metricDim_le_of_isMetricGenerator hgen).trans_eq hScard)

end SignatureHelpers

/-! ### 3. One-Block Threshold Graphs (`Lem \ref{cc}` and `Exm@385`) -/

section OneBlock

private abbrev OneBlockVert (s t : ℕ) : Type := Fin s ⊕ Fin t

private def oneBlockGraph (s t : ℕ) : SimpleGraph (OneBlockVert s t) where
  Adj
    | .inl _, .inl _ => False
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr j₁, .inr j₂ => j₁ ≠ j₂
  symm := ⟨fun x y h ↦ by rcases x with _ | _ <;> rcases y with _ | _ <;> simp_all [ne_comm]⟩
  loopless := ⟨fun x h ↦ by rcases x with _ | _ <;> simp_all⟩

private def blockOneIsoOneBlockGraph (s t : ℕ) :
    blockThresholdGraph ![s] ![t] ≃g oneBlockGraph s t where
  toEquiv :=
    { toFun
        | .inl ⟨i, a⟩ => .inl (a.cast (by rw [Fin.eq_zero i]; rfl))
        | .inr ⟨j, b⟩ => .inr (b.cast (by rw [Fin.eq_zero j]; rfl))
      invFun
        | .inl a => .inl ⟨0, a⟩
        | .inr b => .inr ⟨0, b⟩
      left_inv
        | .inl ⟨i, _⟩ => by obtain rfl : i = 0 := Fin.eq_zero i; rfl
        | .inr ⟨j, _⟩ => by obtain rfl : j = 0 := Fin.eq_zero j; rfl
      right_inv
        | .inl _ => rfl
        | .inr _ => rfl }
  map_rel_iff' {x y} := by
    rcases x with ⟨i₁, a₁⟩ | ⟨j₁, b₁⟩ <;> rcases y with ⟨i₂, a₂⟩ | ⟨j₂, b₂⟩
    · simp [oneBlockGraph]
    · obtain rfl : i₁ = 0 := Fin.eq_zero i₁
      obtain rfl : j₂ = 0 := Fin.eq_zero j₂
      simp [oneBlockGraph]
    · obtain rfl : j₁ = 0 := Fin.eq_zero j₁
      obtain rfl : i₂ = 0 := Fin.eq_zero i₂
      simp [oneBlockGraph]
    · obtain rfl : j₁ = 0 := Fin.eq_zero j₁
      obtain rfl : j₂ = 0 := Fin.eq_zero j₂
      rw [blockThresholdGraph_adj_inr_inr]
      dsimp only [oneBlockGraph]
      refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · exact Sigma.ext rfl (heq_of_eq (Fin.ext (congrArg Fin.val h)))
      · cases h; rfl

private lemma minThresholdCover_nonempty (s : ℕ) :
    {k : ℕ | 2 ≤ k ∧ s ≤ 2 ^ k - 1 + k}.Nonempty := by
  refine ⟨s + 2, by omega, ?_⟩
  have hlt := Nat.lt_two_pow_self (n := s + 2)
  omega

private lemma minThresholdCover_spec (s : ℕ) :
    2 ≤ minThresholdCover s ∧ s ≤ 2 ^ minThresholdCover s - 1 + minThresholdCover s := by
  rw [minThresholdCover_def]
  exact Nat.sInf_mem (minThresholdCover_nonempty s)

private lemma minThresholdCover_le {s k : ℕ} (hk : 2 ≤ k) (hbound : s ≤ 2 ^ k - 1 + k) :
    minThresholdCover s ≤ k := by
  rw [minThresholdCover_def]
  exact Nat.sInf_le ⟨hk, hbound⟩

private lemma minThresholdCover_le_self {s : ℕ} (hs : 3 ≤ s) : minThresholdCover s ≤ s := by
  refine minThresholdCover_le (by omega) ?_
  have hlt := Nat.lt_two_pow_self (n := s)
  omega

private lemma thresholdDim_oneBlockGraph_le {s t : ℕ} (hs : 3 ≤ s) (ht : 1 ≤ t) :
    (oneBlockGraph s t).thresholdDim ≤ t - 1 + minThresholdCover s := by
  classical
  let k := minThresholdCover s
  have hk_spec := minThresholdCover_spec s
  change 2 ≤ k ∧ s ≤ 2 ^ k - 1 + k at hk_spec
  have hk_le_s : k ≤ s := minThresholdCover_le_self hs
  have hcard : Nat.card (Fin (s - k)) ≤
      Nat.card {f : Fin k → Bool // ∃ i : Fin k, f i = false} := by
    rw [natCard_subtype_exists_eq_false (A := Fin k), Nat.card_eq_fintype_card,
      Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨φ, hφ⟩ := exists_inj_of_natCard_le hcard
  let fW : Fin k → OneBlockVert s t := fun i ↦ .inl ⟨i.1, lt_of_lt_of_le i.isLt hk_le_s⟩
  let fT : Fin (s - k) → OneBlockVert s t := fun i ↦ .inl ⟨k + i.1, by omega⟩
  have hfW : Function.Injective fW := fun i j h ↦ Fin.ext (Fin.mk.inj (Sum.inl.inj h))
  have hfT : Function.Injective fT := fun i j h ↦
    Fin.ext (by have := Fin.mk.inj (Sum.inl.inj h); omega)
  let y₀ : OneBlockVert s t := .inr ⟨0, ht⟩
  have hy₀_univ : (oneBlockGraph s t).IsUniversal y₀ := fun w hw ↦ by
    rcases w with a | b
    · trivial
    · exact fun h ↦ hw (congrArg Sum.inr h)
  have hle := thresholdDim_le_of_injRule (G := oneBlockGraph s t) hfW hfT
    (fun a b h ↦ by have := Fin.mk.inj (Sum.inl.inj h); omega)
    (fun _ h ↦ Sum.inl_ne_inr h) (fun _ h ↦ Sum.inl_ne_inr h) hy₀_univ (fun a b ↦ (φ a).1 b)
    (fun _ _ h ↦ False.elim h) (fun a ↦ (φ a).2) (fun a₁ a₂ h ↦ hφ (Subtype.ext h))
  have htot : Fintype.card (OneBlockVert s t) = s + t := by simp
  rw [htot, Fintype.card_fin] at hle
  omega

private lemma le_thresholdDim_oneBlockGraph {s t : ℕ} (hs : 3 ≤ s) (ht : 1 ≤ t) :
    t - 1 + minThresholdCover s ≤ (oneBlockGraph s t).thresholdDim := by
  classical
  rw [le_thresholdDim_iff]; intro H hGH
  obtain ⟨S, hScard, hS⟩ := H.exists_finset_card_eq_metricDim
  let I : Finset (OneBlockVert s t) := Finset.univ.image Sum.inl
  let J : Finset (OneBlockVert s t) := Finset.univ.image Sum.inr
  have hI_card : I.card = s := by simp [I, Finset.card_image_of_injective _ Sum.inl_injective]
  have hJ_card : J.card = t := by simp [J, Finset.card_image_of_injective _ Sum.inr_injective]
  have hJ_univ : ∀ u ∈ J, H.IsUniversal u := by
    rintro u hu w hwu; rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
    refine hGH ?_; rcases w with a | j'
    · trivial
    · exact fun h ↦ hwu (congrArg Sum.inr h)
  have hu₀ : H.IsUniversal (.inr ⟨0, ht⟩) :=
    hJ_univ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hS_split : S.card = (S ∩ I).card + (S ∩ J).card := by
    have hdisj : Disjoint (S ∩ I) (S ∩ J) := Finset.disjoint_left.mpr fun _ hx hy ↦ by
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hx).2 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hy).2 with ⟨_, _, h⟩
      exact Sum.inl_ne_inr h.symm
    rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext x; rcases x with a | b <;> simp [I, J]
  have hres_I : ∀ x : OneBlockVert s t, x ∉ S → ∀ y : OneBlockVert s t, y ∉ S → x ≠ y →
      ∃ w ∈ S ∩ I, H.dist w x ≠ H.dist w y := by
    intro x hx y hy hxy
    obtain ⟨w, hwS, hdiff⟩ :=
      ((Connected.of_isUniversal hu₀).isMetricGenerator_iff_dist (S : Set _)).mp hS hxy
    refine ⟨w, Finset.mem_inter.mpr ⟨hwS, ?_⟩, hdiff⟩
    rcases w with a | b
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
    · have hwJ := hJ_univ _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))
      have hd1 : ∀ z, z ∉ S → H.dist (.inr b) z = 1 := fun z hz ↦
        (dist_eq_one_or_two_of_isUniversal hwJ (fun h ↦ by cases h; exact hz hwS)).1
          (hwJ (fun h ↦ by cases h; exact hz hwS))
      exact absurd ((hd1 x hx).trans (hd1 y hy).symm) hdiff
  have hImS_card : (I \ S).card = s - (S ∩ I).card := by
    have hsum := Finset.card_inter_add_card_sdiff I S
    rw [Finset.inter_comm I S, hI_card] at hsum; omega
  have hdisj_SI : Disjoint (S ∩ I) (I \ S) := Finset.disjoint_left.mpr fun _ hx hy ↦
    (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).1
  obtain ⟨_, hSJ_cases⟩ := card_sdiff_inter_univ_ge_sub_one hS hJ_univ
  rcases hSJ_cases with hSJ_full | ⟨y₀, hy₀J, hy₀S, hSJ_sub⟩
  · have hbound : s - (S ∩ I).card ≤ 2 ^ (S ∩ I).card := by
      rw [← hImS_card]
      exact card_le_two_pow_of_resolves hu₀ hdisj_SI fun x hx y hy hxy ↦
        hres_I x (Finset.mem_sdiff.mp hx).2 y (Finset.mem_sdiff.mp hy).2 hxy
    have hSI_pos : 1 ≤ (S ∩ I).card := by
      by_contra h0; have hz : (S ∩ I).card = 0 := by omega
      rw [hz, pow_zero] at hbound; omega
    have hk_le : minThresholdCover s ≤ (S ∩ I).card + 1 := by
      refine minThresholdCover_le (by omega) ?_
      rw [pow_succ]; have h1 : 1 ≤ 2 ^ (S ∩ I).card := Nat.one_le_two_pow; omega
    rw [← hScard, hS_split, hSJ_full, hJ_card]; omega
  · have hy₀_univ : H.IsUniversal y₀ := hJ_univ y₀ hy₀J
    have hy₀_SI : y₀ ∉ S ∩ I := fun h ↦ hy₀S (Finset.mem_inter.mp h).1
    have hy₀_ImS : y₀ ∉ I \ S := fun h ↦ by
      rcases Finset.mem_image.mp hy₀J with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_sdiff.mp h).1 with ⟨_, _, heq⟩
      exact Sum.inl_ne_inr heq
    have hbound : s - (S ∩ I).card ≤ 2 ^ (S ∩ I).card - 1 := by
      rw [← hImS_card]
      exact card_le_two_pow_sub_one_of_resolves_universal hy₀_univ hdisj_SI hy₀_SI hy₀_ImS
        (fun w hw ↦ (hy₀_univ (fun h ↦ hy₀_SI (h ▸ hw))).symm)
        fun x hx y hy hxy ↦ hres_I x
          ((Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hy₀S) fun h ↦ (Finset.mem_sdiff.mp h).2)
          y ((Finset.mem_insert.mp hy).elim (fun h ↦ h ▸ hy₀S) fun h ↦ (Finset.mem_sdiff.mp h).2)
          hxy
    have hSI_ge2 : 2 ≤ (S ∩ I).card := by
      by_contra hlt
      have hpow : 2 ^ (S ∩ I).card ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hk_le : minThresholdCover s ≤ (S ∩ I).card := minThresholdCover_le hSI_ge2 (by omega)
    rw [← hScard, hS_split, hSJ_sub, hJ_card]; omega

/-- Exact threshold dimension of a 1-block threshold graph `0^s 1^t` (`Lem \ref{cc}`,
`main.tex:377-384`) for `3 ≤ s` and `1 ≤ t`. -/
theorem thresholdDim_creationThresholdGraph_one_block {s t : ℕ} (hs : 3 ≤ s) (ht : 1 ≤ t) :
    (creationThresholdGraph (blockBinaryString ![s] ![t])).thresholdDim =
      t - 1 + minThresholdCover s := by
  have heq : (creationThresholdGraph (blockBinaryString ![s] ![t])).thresholdDim =
      (oneBlockGraph s t).thresholdDim :=
    Iso.thresholdDim_eq
      ((creationThresholdGraphBlockIso ![s] ![t]).trans (blockOneIsoOneBlockGraph s t))
  rw [heq]
  exact le_antisymm (thresholdDim_oneBlockGraph_le hs ht) (le_thresholdDim_oneBlockGraph hs ht)

/-- Case 1 literal counterexample for `Exm@385` (`main.tex:385-387`): the paper's claimed
inequality `2359 - 11 ≤ 2 ^ 11 - 1` fails (`2348 > 2047`), and the threshold dimension of
`0^{2359} 1^{15}` is not `15 - 1 + 11 = 25`. -/
theorem exm_385_literal_counterexample :
    ¬ (2359 - 11 ≤ 2 ^ 11 - 1) ∧
      (creationThresholdGraph (blockBinaryString ![2359] ![15])).thresholdDim ≠ 15 - 1 + 11 := by
  have hspec := minThresholdCover_spec 2359
  have h12 : 12 ≤ minThresholdCover 2359 := by
    by_contra hlt
    have hle11 : minThresholdCover 2359 ≤ 11 := by omega
    have hpow : 2 ^ minThresholdCover 2359 ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) hle11
    omega
  have htd := thresholdDim_creationThresholdGraph_one_block (s := 2359) (t := 15)
    (by decide) (by decide)
  exact ⟨by decide, by rw [htd]; omega⟩

/-- Repaired exact computation for `Exm@385` (`main.tex:385-387`): `minThresholdCover 2359 = 12`
and `τ(0^{2359} 1^{15}) = 26`. -/
theorem exm_385_repaired :
    minThresholdCover 2359 = 12 ∧
      (creationThresholdGraph (blockBinaryString ![2359] ![15])).thresholdDim = 26 := by
  have hle : minThresholdCover 2359 ≤ 12 := minThresholdCover_le (by decide) (by decide)
  have hspec := minThresholdCover_spec 2359
  have hge : 12 ≤ minThresholdCover 2359 := by
    by_contra hlt
    have hle11 : minThresholdCover 2359 ≤ 11 := by omega
    have hpow : 2 ^ minThresholdCover 2359 ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) hle11
    omega
  have hk : minThresholdCover 2359 = 12 := le_antisymm hle hge
  have htd := thresholdDim_creationThresholdGraph_one_block (s := 2359) (t := 15)
    (by decide) (by decide)
  exact ⟨hk, by rw [htd, hk]⟩

end OneBlock

/-! ### 4. Two-Block Threshold Graphs (`Thm \ref{23}`) -/

section TwoBlocks

private abbrev TwoBlockVert (s₁ t₁ s₂ t₂ : ℕ) : Type :=
  (Fin s₁ ⊕ Fin s₂) ⊕ (Fin t₁ ⊕ Fin t₂)

private def twoBlockGraph (s₁ t₁ s₂ t₂ : ℕ) : SimpleGraph (TwoBlockVert s₁ t₁ s₂ t₂) where
  Adj
    | .inl _, .inl _ => False
    | .inl (.inl _), .inr _ => True
    | .inl (.inr _), .inr (.inl _) => False
    | .inl (.inr _), .inr (.inr _) => True
    | .inr _, .inl (.inl _) => True
    | .inr (.inl _), .inl (.inr _) => False
    | .inr (.inr _), .inl (.inr _) => True
    | .inr b₁, .inr b₂ => b₁ ≠ b₂
  symm := ⟨fun x y h ↦ by
    rcases x with (a | a) | (b | b) <;> rcases y with (c | c) | (d | d) <;>
      simp_all [ne_comm]⟩
  loopless := ⟨fun x h ↦ by rcases x with (a | a) | (b | b) <;> simp_all⟩

private def blockTwoIsoTwoBlockGraph (s₁ t₁ s₂ t₂ : ℕ) :
    blockThresholdGraph ![s₁, s₂] ![t₁, t₂] ≃g twoBlockGraph s₁ t₁ s₂ t₂ where
  toEquiv :=
    { toFun
        | .inl ⟨⟨0, _⟩, a⟩ => .inl (.inl a)
        | .inl ⟨⟨1, _⟩, a⟩ => .inl (.inr a)
        | .inr ⟨⟨0, _⟩, b⟩ => .inr (.inl b)
        | .inr ⟨⟨1, _⟩, b⟩ => .inr (.inr b)
      invFun
        | .inl (.inl a) => .inl ⟨0, a⟩
        | .inl (.inr a) => .inl ⟨1, a⟩
        | .inr (.inl b) => .inr ⟨0, b⟩
        | .inr (.inr b) => .inr ⟨1, b⟩
      left_inv
        | .inl ⟨⟨0, _⟩, _⟩ | .inl ⟨⟨1, _⟩, _⟩
        | .inr ⟨⟨0, _⟩, _⟩ | .inr ⟨⟨1, _⟩, _⟩ => rfl
      right_inv
        | .inl (.inl _) | .inl (.inr _) | .inr (.inl _) | .inr (.inr _) => rfl }
  map_rel_iff' {x y} := by
    rcases x with ⟨i₁, a₁⟩ | ⟨j₁, b₁⟩ <;> rcases y with ⟨i₂, a₂⟩ | ⟨j₂, b₂⟩
    · fin_cases i₁ <;> fin_cases i₂ <;> simp [twoBlockGraph]
    · fin_cases i₁ <;> fin_cases j₂ <;> simp [twoBlockGraph]
    · fin_cases j₁ <;> fin_cases i₂ <;> simp [twoBlockGraph]
    · fin_cases j₁ <;> fin_cases j₂
      · rw [blockThresholdGraph_adj_inr_inr]
        dsimp only [twoBlockGraph]
        exact not_congr ⟨fun h ↦ by cases h; rfl, fun h ↦ by cases h; rfl⟩
      · simp [twoBlockGraph]
      · simp [twoBlockGraph]
      · rw [blockThresholdGraph_adj_inr_inr]
        dsimp only [twoBlockGraph]
        exact not_congr ⟨fun h ↦ by cases h; rfl, fun h ↦ by cases h; rfl⟩

private lemma twoBlock_isUniversal_v2 {s₁ t₁ s₂ t₂ : ℕ}
    {H : SimpleGraph (TwoBlockVert s₁ t₁ s₂ t₂)} (hGH : twoBlockGraph s₁ t₁ s₂ t₂ ≤ H)
    (b : Fin t₂) : H.IsUniversal (.inr (.inr b)) := fun w hw ↦ hGH <| by
  rcases w with (a | a) | (b' | b')
  · trivial
  · trivial
  · exact Sum.inr_ne_inl
  · exact fun h ↦ by cases h; exact hw rfl

private lemma twoBlock_lower_pigeonhole {s₁ t₁ s₂ t₂ : ℕ} (ht₂ : 1 ≤ t₂)
    {H : SimpleGraph (TwoBlockVert s₁ t₁ s₂ t₂)} (hGH : twoBlockGraph s₁ t₁ s₂ t₂ ≤ H) :
    ∃ r c : ℕ, c ≤ 1 ∧ H.metricDim = (t₂ - 1) + (r + c) ∧
      s₁ + t₁ + s₂ - r ≤ 2 ^ r - 1 + c := by
  classical
  obtain ⟨S, hScard, hS⟩ := H.exists_finset_card_eq_metricDim
  let V₂ : Finset (TwoBlockVert s₁ t₁ s₂ t₂) :=
    Finset.univ.image (fun b : Fin t₂ ↦ Sum.inr (Sum.inr b))
  have hV₂_card : V₂.card = t₂ := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)),
      Finset.card_univ, Fintype.card_fin]
  have hV₂_univ : ∀ u ∈ V₂, H.IsUniversal u := by
    rintro u hu
    rcases Finset.mem_image.mp hu with ⟨b, _, rfl⟩
    exact twoBlock_isUniversal_v2 hGH b
  have hu₀ : H.IsUniversal (.inr (.inr ⟨0, ht₂⟩)) := twoBlock_isUniversal_v2 hGH ⟨0, ht₂⟩
  let R : Finset (TwoBlockVert s₁ t₁ s₂ t₂) := S \ V₂
  have hS_split : S.card = R.card + (S ∩ V₂).card := by
    dsimp only [R]; rw [add_comm, Finset.card_inter_add_card_sdiff S V₂]
  have htot : Fintype.card (TwoBlockVert s₁ t₁ s₂ t₂) = s₁ + t₁ + s₂ + t₂ := by
    simp [Fintype.card_sum, Fintype.card_fin]; omega
  have hres_R : ∀ x : TwoBlockVert s₁ t₁ s₂ t₂, x ∉ S →
      ∀ y : TwoBlockVert s₁ t₁ s₂ t₂, y ∉ S → x ≠ y →
        ∃ w ∈ R, H.dist w x ≠ H.dist w y := by
    intro x hx y hy hxy
    obtain ⟨w, hwS, hdiff⟩ :=
      ((Connected.of_isUniversal hu₀).isMetricGenerator_iff_dist (S : Set _)).mp hS hxy
    refine ⟨w, Finset.mem_sdiff.mpr ⟨hwS, fun hwV₂ ↦ ?_⟩, hdiff⟩
    have hw_univ := hV₂_univ w hwV₂
    have hd1 : ∀ z, z ∉ S → H.dist w z = 1 := fun z hz ↦
      (dist_eq_one_or_two_of_isUniversal hw_univ (fun h ↦ by subst h; exact hz hwS)).1
        (hw_univ (fun h ↦ by subst h; exact hz hwS))
    exact absurd ((hd1 x hx).trans (hd1 y hy).symm) hdiff
  obtain ⟨_, hSV₂_cases⟩ := card_sdiff_inter_univ_ge_sub_one hS hV₂_univ
  rcases hSV₂_cases with hfull | ⟨y₀, hy₀V₂, hy₀S, hsub⟩
  · refine ⟨R.card, 1, le_rfl, by rw [← hScard, hS_split, hfull, hV₂_card]; omega, ?_⟩
    let T : Finset (TwoBlockVert s₁ t₁ s₂ t₂) := Finset.univ \ S
    have hdisj : Disjoint R T := Finset.disjoint_left.mpr fun _ hR hT ↦
      (Finset.mem_sdiff.mp hT).2 (Finset.mem_sdiff.mp hR).1
    have hT_card : T.card = s₁ + t₁ + s₂ - R.card := by
      have hsum : T.card + S.card = Fintype.card (TwoBlockVert s₁ t₁ s₂ t₂) := by
        dsimp only [T]
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
      rw [hS_split, hfull, hV₂_card, htot] at hsum; omega
    have hbound := card_le_two_pow_of_resolves hu₀ hdisj fun x hx y hy hxy ↦
      hres_R x (Finset.mem_sdiff.mp hx).2 y (Finset.mem_sdiff.mp hy).2 hxy
    have hpow1 : 1 ≤ 2 ^ R.card := Nat.one_le_two_pow; omega
  · refine ⟨R.card, 0, Nat.zero_le 1, by rw [← hScard, hS_split, hsub, hV₂_card]; omega, ?_⟩
    have hy₀_univ : H.IsUniversal y₀ := hV₂_univ y₀ hy₀V₂
    let T : Finset (TwoBlockVert s₁ t₁ s₂ t₂) := (Finset.univ \ S).erase y₀
    have hdisj : Disjoint R T := Finset.disjoint_left.mpr fun _ hR hT ↦
      (Finset.mem_sdiff.mp (Finset.mem_erase.mp hT).2).2 (Finset.mem_sdiff.mp hR).1
    have hy₀R : y₀ ∉ R := fun h ↦ hy₀S (Finset.mem_sdiff.mp h).1
    have hy₀_mem : y₀ ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy₀S⟩
    have hT_card : T.card = s₁ + t₁ + s₂ - R.card := by
      have hsum : (Finset.univ \ S).card + S.card = Fintype.card (TwoBlockVert s₁ t₁ s₂ t₂) := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
      dsimp only [T]; rw [Finset.card_erase_of_mem hy₀_mem]
      rw [hS_split, hsub, hV₂_card, htot] at hsum; omega
    have hbound := card_le_two_pow_sub_one_of_resolves_universal hy₀_univ hdisj hy₀R
      (Finset.notMem_erase y₀ _) (fun _ hw ↦ (hy₀_univ (fun h ↦ hy₀R (h ▸ hw))).symm)
      fun x hx y hy hxy ↦ hres_R x
        ((Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hy₀S)
          fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_erase.mp h).2).2)
        y ((Finset.mem_insert.mp hy).elim (fun h ↦ h ▸ hy₀S)
          fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_erase.mp h).2).2) hxy
    omega

private lemma twoBlock_upper_split {s₁ t₁ s₂ t₂ k₂ m₂ bcut : ℕ}
    (ht₂ : 1 ≤ t₂) (hk₂ : k₂ + m₂ ≤ s₁) (hb : bcut ≤ t₁)
    (hA : bcut + m₂ ≤ 2 ^ s₂ - 1) (hB : s₁ - m₂ - k₂ ≤ 2 ^ (s₂ + k₂) - 2 ^ s₂) :
    (twoBlockGraph s₁ t₁ s₂ t₂).thresholdDim ≤
      (s₁ + t₁ + s₂ + t₂) - 1 - (bcut + m₂ + (s₁ - m₂ - k₂)) := by
  classical
  have hcard1 : Nat.card (Fin bcut ⊕ Fin m₂) ≤
      Nat.card {f : Fin s₂ → Bool // ∃ j : Fin s₂, f j = false} := by
    rw [natCard_subtype_exists_eq_false (A := Fin s₂), Nat.card_eq_fintype_card,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    exact hA
  have hcard2 : Nat.card (Fin (s₁ - m₂ - k₂)) ≤
      Nat.card {f : Fin k₂ ⊕ Fin s₂ → Bool // ∃ i : Fin k₂, f (.inl i) = false} := by
    rw [natCard_subtype_exists_inl_eq_false (A := Fin k₂) (B := Fin s₂), Nat.card_eq_fintype_card,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Nat.add_comm k₂ s₂]
    exact hB
  obtain ⟨φ₁, hφ₁⟩ := exists_inj_of_natCard_le hcard1
  obtain ⟨φ₂, hφ₂⟩ := exists_inj_of_natCard_le hcard2
  let fW : Fin k₂ ⊕ Fin s₂ → TwoBlockVert s₁ t₁ s₂ t₂
    | .inl i => .inl (.inl ⟨i.1, by omega⟩)
    | .inr j => .inl (.inr j)
  let fT : (Fin bcut ⊕ Fin m₂) ⊕ Fin (s₁ - m₂ - k₂) → TwoBlockVert s₁ t₁ s₂ t₂
    | .inl (.inl b) => .inr (.inl ⟨b.1, lt_of_lt_of_le b.isLt hb⟩)
    | .inl (.inr a) => .inl (.inl ⟨k₂ + a.1, by omega⟩)
    | .inr a => .inl (.inl ⟨k₂ + m₂ + a.1, by omega⟩)
  have hfW : Function.Injective fW := by
    rintro (i | j) (i' | j') h
    · exact congrArg Sum.inl (Fin.ext (Fin.mk.inj (Sum.inl.inj (Sum.inl.inj h))))
    · exact absurd (Sum.inl.inj h) Sum.inl_ne_inr
    · exact absurd (Sum.inl.inj h).symm Sum.inl_ne_inr
    · exact congrArg Sum.inr (Sum.inr.inj (Sum.inl.inj h))
  have hfT : Function.Injective fT := by
    rintro ((b | a) | a) ((b' | a') | a') h <;> first
      | exact absurd h Sum.inr_ne_inl | exact absurd h Sum.inl_ne_inr
      | exact congrArg (Sum.inl ∘ Sum.inl)
          (Fin.ext (Fin.mk.inj (Sum.inl.inj (Sum.inr.inj h))))
      | exact congrArg (Sum.inl ∘ Sum.inr)
          (Fin.ext (by have := Fin.mk.inj (Sum.inl.inj (Sum.inl.inj h)); omega))
      | exact congrArg Sum.inr
          (Fin.ext (by have := Fin.mk.inj (Sum.inl.inj (Sum.inl.inj h)); omega))
      | (exfalso; have := Fin.mk.inj (Sum.inl.inj (Sum.inl.inj h)); omega)
  have hdisj : ∀ a b, fT a ≠ fW b := by
    rintro ((b | a) | a) (i | j) h <;> first
      | exact Sum.inr_ne_inl h | exact Sum.inl_ne_inr (Sum.inl.inj h)
      | (have := Fin.mk.inj (Sum.inl.inj (Sum.inl.inj h)); omega)
  let y₀ : TwoBlockVert s₁ t₁ s₂ t₂ := .inr (.inr ⟨0, ht₂⟩)
  have hy₀W : ∀ b, fW b ≠ y₀ := by rintro (i | j) h <;> exact Sum.inl_ne_inr h
  have hy₀T : ∀ a, fT a ≠ y₀ := by
    rintro ((b | a) | a) h <;> first | exact Sum.inl_ne_inr (Sum.inr.inj h) | exact Sum.inl_ne_inr h
  have hy₀_univ : (twoBlockGraph s₁ t₁ s₂ t₂).IsUniversal y₀ :=
    twoBlock_isUniversal_v2 le_rfl ⟨0, ht₂⟩
  let rule : (Fin bcut ⊕ Fin m₂) ⊕ Fin (s₁ - m₂ - k₂) → Fin k₂ ⊕ Fin s₂ → Bool
    | .inl _, .inl _ => true
    | .inl x, .inr j => (φ₁ x).1 j
    | .inr y, w => (φ₂ y).1 w
  have hpres : ∀ a b, (twoBlockGraph s₁ t₁ s₂ t₂).Adj (fT a) (fW b) → rule a b = true := by
    rintro ((b' | a') | a') (i | j) hadj
    · rfl
    all_goals exact False.elim hadj
  have hfalse : ∀ a, ∃ b, rule a b = false := by
    rintro (a | a)
    · obtain ⟨j, hj⟩ := (φ₁ a).2; exact ⟨.inr j, hj⟩
    · obtain ⟨i, hi⟩ := (φ₂ a).2; exact ⟨.inl i, hi⟩
  have hinj : Function.Injective rule := by
    rintro (a₁ | b₁) (a₂ | b₂) hfun
    · congr 1; apply hφ₁; apply Subtype.ext; ext j
      simpa [rule] using congrFun hfun (.inr j)
    · obtain ⟨i, hi⟩ := (φ₂ b₂).2; have hc := congrFun hfun (.inl i); simp [rule, hi] at hc
    · obtain ⟨i, hi⟩ := (φ₂ b₁).2; have hc := congrFun hfun (.inl i); simp [rule, hi] at hc
    · congr 1; apply hφ₂; apply Subtype.ext; ext w; simpa [rule] using congrFun hfun w
  have hle := thresholdDim_le_of_injRule hfW hfT hdisj hy₀W hy₀T hy₀_univ rule hpres hfalse hinj
  have htot : Fintype.card (TwoBlockVert s₁ t₁ s₂ t₂) = s₁ + t₁ + s₂ + t₂ := by
    simp [Fintype.card_sum, Fintype.card_fin]; omega
  rw [htot, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at hle
  exact hle

private lemma twoBlock_branch1_eq {s₁ t₁ s₂ t₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (ht₂ : 1 ≤ t₂) (h1 : s₁ + t₁ ≤ 2 ^ s₂ - 1) :
    (twoBlockGraph s₁ t₁ s₂ t₂).thresholdDim =
      (t₂ - 1) + sInf {k₁ : ℕ | 1 ≤ k₁ ∧ k₁ ≤ s₂ ∧ s₁ + t₁ + s₂ - k₁ ≤ 2 ^ k₁ - 1} := by
  classical
  let C₁ : Set ℕ := {k₁ : ℕ | 1 ≤ k₁ ∧ k₁ ≤ s₂ ∧ s₁ + t₁ + s₂ - k₁ ≤ 2 ^ k₁ - 1}
  have hk₁_spec := Nat.sInf_mem (⟨s₂, hs₂, le_rfl, by omega⟩ : C₁.Nonempty)
  let k₁ := sInf C₁
  change 1 ≤ k₁ ∧ k₁ ≤ s₂ ∧ s₁ + t₁ + s₂ - k₁ ≤ 2 ^ k₁ - 1 at hk₁_spec
  change _ = (t₂ - 1) + k₁
  refine le_antisymm ?_ ?_
  · have hcard : Nat.card ((Fin s₁ ⊕ Fin t₁) ⊕ Fin (s₂ - k₁)) ≤
        Nat.card {f : Fin k₁ → Bool // ∃ w : Fin k₁, f w = false} := by
      rw [natCard_subtype_exists_eq_false (A := Fin k₁), Nat.card_eq_fintype_card,
        Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin]
      have : k₁ ≤ s₂ := hk₁_spec.2.1; have := hk₁_spec.2.2; omega
    obtain ⟨φ, hφ⟩ := exists_inj_of_natCard_le hcard
    let fW : Fin k₁ → TwoBlockVert s₁ t₁ s₂ t₂ :=
      fun i ↦ .inl (.inr ⟨i.1, lt_of_lt_of_le i.isLt hk₁_spec.2.1⟩)
    let fT : (Fin s₁ ⊕ Fin t₁) ⊕ Fin (s₂ - k₁) → TwoBlockVert s₁ t₁ s₂ t₂
      | .inl (.inl a) => .inl (.inl a)
      | .inl (.inr b) => .inr (.inl b)
      | .inr i => .inl (.inr ⟨k₁ + i.1, by omega⟩)
    have hfW : Function.Injective fW :=
      fun _ _ h ↦ Fin.ext (Fin.mk.inj (Sum.inr.inj (Sum.inl.inj h)))
    have hfT : Function.Injective fT := by
      rintro ((a | b) | i) ((a' | b') | i') h <;> first
        | exact absurd h Sum.inl_ne_inr | exact absurd h Sum.inr_ne_inl
        | exact absurd (Sum.inl.inj h) Sum.inl_ne_inr
        | exact absurd (Sum.inl.inj h).symm Sum.inl_ne_inr
        | exact congrArg (Sum.inl ∘ Sum.inl) (Sum.inl.inj (Sum.inl.inj h))
        | exact congrArg (Sum.inl ∘ Sum.inr) (Sum.inl.inj (Sum.inr.inj h))
        | exact congrArg Sum.inr
            (Fin.ext (by have := Fin.mk.inj (Sum.inr.inj (Sum.inl.inj h)); omega))
    have hdisj : ∀ a b, fT a ≠ fW b := by
      rintro ((a | b) | i) w h <;> first
        | exact Sum.inl_ne_inr (Sum.inl.inj h) | exact Sum.inr_ne_inl h
        | (have := Fin.mk.inj (Sum.inr.inj (Sum.inl.inj h)); omega)
    let y₀ : TwoBlockVert s₁ t₁ s₂ t₂ := .inr (.inr ⟨0, ht₂⟩)
    have hy₀W : ∀ b, fW b ≠ y₀ := fun _ h ↦ Sum.inl_ne_inr h
    have hy₀T : ∀ a, fT a ≠ y₀ := by
      rintro ((a | b) | i) h <;> first
        | exact Sum.inl_ne_inr h | exact Sum.inl_ne_inr (Sum.inr.inj h)
    have hy₀_univ := twoBlock_isUniversal_v2 (s₁ := s₁) (t₁ := t₁) (s₂ := s₂) (t₂ := t₂)
      le_rfl ⟨0, ht₂⟩
    have hle := thresholdDim_le_of_injRule hfW hfT hdisj hy₀W hy₀T hy₀_univ (fun a b ↦ (φ a).1 b)
      (fun a _ h ↦ by rcases a with (a | b) | i <;> exact False.elim h)
      (fun a ↦ (φ a).2) (fun _ _ h ↦ hφ (Subtype.ext h))
    have htot : Fintype.card (TwoBlockVert s₁ t₁ s₂ t₂) = s₁ + t₁ + s₂ + t₂ := by
      simp [Fintype.card_sum, Fintype.card_fin]; omega
    rw [htot, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin] at hle
    have : k₁ ≤ s₂ := hk₁_spec.2.1; omega
  · rw [le_thresholdDim_iff]; intro H hGH
    obtain ⟨r, c, hc, hdim, hpig⟩ := twoBlock_lower_pigeonhole ht₂ hGH
    rw [hdim]
    by_cases hrc : s₂ ≤ r + c
    · have : k₁ ≤ s₂ := hk₁_spec.2.1; omega
    · have hc01 : c = 0 ∨ c = 1 := by omega
      have hmem : r + c ∈ C₁ := by
        rcases hc01 with rfl | rfl
        · have hr_pos : 1 ≤ r := by
            by_contra hr0; have hrz : r = 0 := by omega
            rw [hrz, pow_zero] at hpig; omega
          exact ⟨hr_pos, by omega, by omega⟩
        · have hpow : 2 ^ r ≤ 2 ^ (r + 1) - 1 := by
            rw [pow_succ]; have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega
          exact ⟨by omega, by omega, by omega⟩
      have hk_le : k₁ ≤ r + c := Nat.sInf_le hmem; omega

private lemma twoBlock_branch2_eq {s₁ t₁ s₂ t₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (ht₂ : 1 ≤ t₂) (h2 : 2 ^ s₂ - 1 ≤ t₁) :
    (twoBlockGraph s₁ t₁ s₂ t₂).thresholdDim =
      (t₂ - 1) + s₂ + (t₁ - (2 ^ s₂ - 1)) +
        sInf {k₂ : ℕ | 1 ≤ k₂ ∧ s₁ - k₂ ≤ 2 ^ (s₂ + k₂) - 2 ^ s₂} := by
  classical
  let C₂ : Set ℕ := {k₂ : ℕ | 1 ≤ k₂ ∧ s₁ - k₂ ≤ 2 ^ (s₂ + k₂) - 2 ^ s₂}
  have hk₂_spec := Nat.sInf_mem (⟨s₁, hs₁, by simp⟩ : C₂.Nonempty)
  let k₂ := sInf C₂
  change 1 ≤ k₂ ∧ s₁ - k₂ ≤ 2 ^ (s₂ + k₂) - 2 ^ s₂ at hk₂_spec
  have hk₂_le_s₁ : k₂ ≤ s₁ := Nat.sInf_le ⟨hs₁, by simp⟩
  change _ = (t₂ - 1) + s₂ + (t₁ - (2 ^ s₂ - 1)) + k₂
  refine le_antisymm ?_ ?_
  · have hle := twoBlock_upper_split (s₁ := s₁) (t₁ := t₁) (s₂ := s₂) (t₂ := t₂)
      (k₂ := k₂) (m₂ := 0) (bcut := 2 ^ s₂ - 1) ht₂ (by omega) h2 (by omega)
      (by simpa using hk₂_spec.2)
    have heq : s₁ + t₁ + s₂ + t₂ - 1 - (2 ^ s₂ - 1 + 0 + (s₁ - 0 - k₂)) =
        (t₂ - 1) + s₂ + (t₁ - (2 ^ s₂ - 1)) + k₂ := by omega
    exact hle.trans_eq heq
  · rw [le_thresholdDim_iff]; intro H hGH
    obtain ⟨S, hScard, hS⟩ := H.exists_finset_card_eq_metricDim
    let U₁ : Finset (TwoBlockVert s₁ t₁ s₂ t₂) := Finset.univ.image (Sum.inl ∘ Sum.inl)
    let U₂ : Finset (TwoBlockVert s₁ t₁ s₂ t₂) := Finset.univ.image (Sum.inl ∘ Sum.inr)
    let V₁ : Finset (TwoBlockVert s₁ t₁ s₂ t₂) := Finset.univ.image (Sum.inr ∘ Sum.inl)
    let V₂ : Finset (TwoBlockVert s₁ t₁ s₂ t₂) := Finset.univ.image (Sum.inr ∘ Sum.inr)
    have hU₁_card : U₁.card = s₁ := by
      simp [U₁, Finset.card_image_of_injective _ (Sum.inl_injective.comp Sum.inl_injective)]
    have hU₂_card : U₂.card = s₂ := by
      simp [U₂, Finset.card_image_of_injective _ (Sum.inl_injective.comp Sum.inr_injective)]
    have hV₁_card : V₁.card = t₁ := by
      simp [V₁, Finset.card_image_of_injective _ (Sum.inr_injective.comp Sum.inl_injective)]
    have hV₂_card : V₂.card = t₂ := by
      simp [V₂, Finset.card_image_of_injective _ (Sum.inr_injective.comp Sum.inr_injective)]
    have hV₂_univ : ∀ u ∈ V₂, H.IsUniversal u := by
      rintro u hu; rcases Finset.mem_image.mp hu with ⟨b, _, rfl⟩
      exact twoBlock_isUniversal_v2 hGH b
    have hu₀ : H.IsUniversal (.inr (.inr ⟨0, ht₂⟩)) := twoBlock_isUniversal_v2 hGH ⟨0, ht₂⟩
    let k₁' := (S ∩ U₁).card; let k₂' := (S ∩ U₂).card; let l₁' := (S ∩ V₁).card
    have hk₂'_le : k₂' ≤ s₂ := (Finset.card_le_card Finset.inter_subset_right).trans_eq hU₂_card
    have hS_split : S.card = k₁' + k₂' + l₁' + (S ∩ V₂).card := by
      have hpart : S = (S ∩ U₁) ∪ (S ∩ U₂) ∪ (S ∩ V₁) ∪ (S ∩ V₂) := by
        ext x; rcases x with (a | a) | (b | b) <;> simp [U₁, U₂, V₁, V₂]
      have hdj : ∀ {A B : Finset (TwoBlockVert s₁ t₁ s₂ t₂)},
          Disjoint A B → Disjoint (S ∩ A) (S ∩ B) := fun h ↦
        h.mono Finset.inter_subset_right Finset.inter_subset_right
      conv_lhs => rw [hpart]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_left.mpr ⟨hdj (by simp [Finset.disjoint_left, U₁, V₂]),
              hdj (by simp [Finset.disjoint_left, U₂, V₂])⟩,
              hdj (by simp [Finset.disjoint_left, V₁, V₂])⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
            ⟨hdj (by simp [Finset.disjoint_left, U₁, V₁]),
              hdj (by simp [Finset.disjoint_left, U₂, V₁])⟩),
        Finset.card_union_of_disjoint (hdj (by simp [Finset.disjoint_left, U₁, U₂]))]
    let U₁c := U₁ \ S; let V₁c := V₁ \ S
    have hU₁c_card : U₁c.card = s₁ - k₁' := by
      have := Finset.card_inter_add_card_sdiff U₁ S
      rw [Finset.inter_comm, hU₁_card] at this; change k₁' + U₁c.card = s₁ at this; omega
    have hV₁c_card : V₁c.card = t₁ - l₁' := by
      have := Finset.card_inter_add_card_sdiff V₁ S
      rw [Finset.inter_comm, hV₁_card] at this; change l₁' + V₁c.card = t₁ at this; omega
    let P : Finset (TwoBlockVert s₁ t₁ s₂ t₂) := U₁c.filter fun x ↦ ∀ w ∈ S ∩ U₁, H.Adj w x
    let Q : Finset (TwoBlockVert s₁ t₁ s₂ t₂) := U₁c \ P
    have hPQ_sum : P.card + Q.card = s₁ - k₁' := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
        (fun x ↦ ∀ w ∈ S ∩ U₁, H.Adj w x) U₁c)
      change Q.card + P.card = U₁c.card at this; omega
    have hres_U₁₂ : ∀ x : TwoBlockVert s₁ t₁ s₂ t₂, x ∉ S → x ∈ U₁ ∨ x ∈ V₁ ∨ x ∈ V₂ →
        ∀ y : TwoBlockVert s₁ t₁ s₂ t₂, y ∉ S → y ∈ U₁ ∨ y ∈ V₁ ∨ y ∈ V₂ → x ≠ y →
        ∃ w ∈ (S ∩ U₁) ∪ (S ∩ U₂), H.dist w x ≠ H.dist w y := by
      intro x hx hx_loc y hy hy_loc hxy
      obtain ⟨w, hwS, hdiff⟩ :=
        ((Connected.of_isUniversal hu₀).isMetricGenerator_iff_dist (S : Set _)).mp hS hxy
      refine ⟨w, ?_, hdiff⟩
      rcases w with (a | a) | (b | b)
      · exact Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨hwS, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hwS, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
      · have hw_adj : ∀ z : TwoBlockVert s₁ t₁ s₂ t₂, z ∉ S → z ∈ U₁ ∨ z ∈ V₁ ∨ z ∈ V₂ →
            H.Adj (.inr (.inl b)) z := fun z hz hz_loc ↦ hGH <| by
          rcases hz_loc with hzU₁ | hzV₁ | hzV₂
          · rcases Finset.mem_image.mp hzU₁ with ⟨_, _, rfl⟩; trivial
          · rcases Finset.mem_image.mp hzV₁ with ⟨_, _, rfl⟩
            exact fun h ↦ by cases h; exact hz hwS
          · rcases Finset.mem_image.mp hzV₂ with ⟨_, _, rfl⟩; exact Sum.inl_ne_inr
        have hd1 : ∀ z, z ∉ S → z ∈ U₁ ∨ z ∈ V₁ ∨ z ∈ V₂ →
            H.dist (.inr (.inl b)) z = 1 := fun z hz hzl ↦
          (dist_eq_one_or_two_of_isUniversal hu₀
            (fun h ↦ by cases h; exact hz hwS)).1 (hw_adj z hz hzl)
        exact absurd ((hd1 x hx hx_loc).trans (hd1 y hy hy_loc).symm) hdiff
      · have hw_univ := twoBlock_isUniversal_v2 hGH b
        have hd1 : ∀ z, z ∉ S → H.dist (.inr (.inr b)) z = 1 := fun z hz ↦
          (dist_eq_one_or_two_of_isUniversal hw_univ (fun h ↦ by cases h; exact hz hwS)).1
            (hw_univ (fun h ↦ by cases h; exact hz hwS))
        exact absurd ((hd1 x hx).trans (hd1 y hy).symm) hdiff
    have hPV_prop : ∀ x ∈ P ∪ V₁c,
        x ∉ S ∧ (x ∈ U₁ ∨ x ∈ V₁ ∨ x ∈ V₂) ∧ ∀ w ∈ S ∩ U₁, H.Adj w x := by
      rintro x hx; rcases Finset.mem_union.mp hx with hxP | hxV
      · obtain ⟨hxU₁, hP⟩ := Finset.mem_filter.mp hxP
        exact ⟨(Finset.mem_sdiff.mp hxU₁).2, Or.inl (Finset.mem_sdiff.mp hxU₁).1, hP⟩
      · have hxV₁ := Finset.mem_sdiff.mp hxV
        refine ⟨hxV₁.2, Or.inr (Or.inl hxV₁.1), fun w hw ↦ hGH ?_⟩
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hw).2 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hxV₁.1 with ⟨_, _, rfl⟩; trivial
    have hresolve_U₂_on : ∀ T' : Finset (TwoBlockVert s₁ t₁ s₂ t₂),
        (∀ x ∈ T', x ∉ S ∧ (x ∈ U₁ ∨ x ∈ V₁ ∨ x ∈ V₂) ∧ ∀ w ∈ S ∩ U₁, H.Adj w x) →
        ∀ x ∈ T', ∀ y ∈ T', x ≠ y → ∃ w ∈ S ∩ U₂, H.dist w x ≠ H.dist w y := by
      intro T' hT' x hx y hy hxy
      have hxp := hT' x hx; have hyp := hT' y hy
      obtain ⟨w, hwU, hdiff⟩ := hres_U₁₂ x hxp.1 hxp.2.1 y hyp.1 hyp.2.1 hxy
      rcases Finset.mem_union.mp hwU with hw₁ | hw₂
      · have hd1 : ∀ z, z ∉ S → H.Adj w z → H.dist w z = 1 := fun z hz hadj ↦
          (dist_eq_one_or_two_of_isUniversal hu₀
            (fun h ↦ by subst h; exact hz (Finset.mem_inter.mp hw₁).1)).1 hadj
        exact absurd ((hd1 x hxp.1 (hxp.2.2 w hw₁)).trans
          (hd1 y hyp.1 (hyp.2.2 w hw₁)).symm) hdiff
      · exact ⟨w, hw₂, hdiff⟩
    have hdisj_PV₁ : Disjoint P V₁c := Finset.disjoint_left.mpr fun _ hxP hxV ↦ by
      rcases Finset.mem_image.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxP).1).1
        with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hxV).1 with ⟨_, _, h⟩
      exact Sum.inl_ne_inr h.symm
    have hdisj_SU₂_PV : Disjoint (S ∩ U₂) (P ∪ V₁c) := Finset.disjoint_left.mpr fun w hwS hwPV ↦
      (hPV_prop w hwPV).1 (Finset.mem_inter.mp hwS).1
    have hQ_bound : Q.card ≤ 2 ^ (k₁' + k₂') - 2 ^ k₂' := by
      let ψ : Q → {f : ↥(S ∩ U₁) ⊕ ↥(S ∩ U₂) → Bool //
          ∃ w : ↥(S ∩ U₁), f (.inl w) = false} := fun x ↦
        ⟨Sum.elim (fun w ↦ decide (H.Adj w.1 x.1)) (fun w ↦ decide (H.Adj w.1 x.1)), by
          have hxQ := Finset.mem_sdiff.mp x.2
          have hnotP : ¬ ∀ w ∈ S ∩ U₁, H.Adj w x.1 := fun hall ↦
            hxQ.2 (Finset.mem_filter.mpr ⟨hxQ.1, hall⟩)
          push Not at hnotP; obtain ⟨w, hw, hnadj⟩ := hnotP
          exact ⟨⟨w, hw⟩, decide_eq_false hnadj⟩⟩
      have hψ : Function.Injective ψ := by
        intro x₁ x₂ heq; apply Subtype.ext; by_contra hne
        have hx₁_mem := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp x₁.2).1
        have hx₂_mem := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp x₂.2).1
        obtain ⟨w, hwU, hdiff⟩ := hres_U₁₂ x₁.1 hx₁_mem.2 (Or.inl hx₁_mem.1)
          x₂.1 hx₂_mem.2 (Or.inl hx₂_mem.1) hne
        have hwS : w ∈ S := by
          rcases Finset.mem_union.mp hwU with h' | h' <;> exact (Finset.mem_inter.mp h').1
        have hadj := (dist_ne_iff_adj_ne_of_isUniversal hu₀
          (fun h ↦ by rw [← h] at hx₁_mem; exact hx₁_mem.2 hwS)
          (fun h ↦ by rw [← h] at hx₂_mem; exact hx₂_mem.2 hwS)).mp hdiff
        have hcon : H.Adj w x₁.1 ↔ H.Adj w x₂.1 := by
          rcases Finset.mem_union.mp hwU with hw₁ | hw₂
          · simpa [ψ] using congrFun (congrArg Subtype.val heq) (.inl ⟨w, hw₁⟩)
          · simpa [ψ] using congrFun (congrArg Subtype.val heq) (.inr ⟨w, hw₂⟩)
        tauto
      have hle := Fintype.card_le_of_injective ψ hψ
      rw [← Nat.card_eq_fintype_card (α := {f : ↥(S ∩ U₁) ⊕ ↥(S ∩ U₂) → Bool //
          ∃ w : ↥(S ∩ U₁), f (.inl w) = false}),
        natCard_subtype_exists_inl_eq_false (A := ↥(S ∩ U₁)) (B := ↥(S ∩ U₂)),
        Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at hle
      exact hle
    have hPV_bound : ∃ c : ℕ, c ≤ 1 ∧ (S ∩ V₂).card = t₂ - 1 + c ∧
        P.card + (t₁ - l₁') ≤ 2 ^ k₂' - 1 + c := by
      obtain ⟨_, hSV₂_cases⟩ := card_sdiff_inter_univ_ge_sub_one hS hV₂_univ
      rcases hSV₂_cases with hfull | ⟨y₀, hy₀V₂, hy₀S, hsub⟩
      · refine ⟨1, le_rfl, by rw [hfull, hV₂_card]; omega, ?_⟩
        have hbound := card_le_two_pow_of_resolves hu₀ hdisj_SU₂_PV (hresolve_U₂_on _ hPV_prop)
        rw [Finset.card_union_of_disjoint hdisj_PV₁, hV₁c_card] at hbound
        change P.card + (t₁ - l₁') ≤ 2 ^ k₂' at hbound
        have h1 : 1 ≤ 2 ^ k₂' := Nat.one_le_two_pow; omega
      · refine ⟨0, Nat.zero_le 1, by rw [hsub, hV₂_card]; omega, ?_⟩
        have hy₀_univ : H.IsUniversal y₀ := hV₂_univ y₀ hy₀V₂
        have hy₀_SU₂ : y₀ ∉ S ∩ U₂ := fun h ↦ hy₀S (Finset.mem_inter.mp h).1
        have hy₀_PV : y₀ ∉ P ∪ V₁c := by
          rcases Finset.mem_image.mp hy₀V₂ with ⟨b, _, rfl⟩; simp [P, U₁c, V₁c, U₁, V₁]
        have hbound := card_le_two_pow_sub_one_of_resolves_universal hy₀_univ hdisj_SU₂_PV
          hy₀_SU₂ hy₀_PV (fun w hw ↦ (hy₀_univ (fun h ↦ hy₀_SU₂ (h ▸ hw))).symm)
          (hresolve_U₂_on (insert y₀ (P ∪ V₁c)) fun x hx ↦ by
            rcases Finset.mem_insert.mp hx with rfl | hxPV
            · exact ⟨hy₀S, Or.inr (Or.inr hy₀V₂), fun w hw ↦
                (hy₀_univ (fun h ↦ hy₀S (h ▸ (Finset.mem_inter.mp hw).1))).symm⟩
            · exact hPV_prop x hxPV)
        rw [Finset.card_union_of_disjoint hdisj_PV₁, hV₁c_card] at hbound
        change P.card + (t₁ - l₁') ≤ 2 ^ k₂' - 1 at hbound; omega
    obtain ⟨c, hc, hSV₂_eq, hPV_ineq⟩ := hPV_bound
    have h1_pow : 1 ≤ 2 ^ k₂' := Nat.one_le_two_pow
    have hl1 : l₁' ≤ t₁ := (Finset.card_le_card Finset.inter_subset_right).trans_eq hV₁_card
    let a := l₁' + c + (2 ^ k₂' - 1) - t₁
    have hka_pos : 1 ≤ k₁' + a := by
      by_contra h0; have hk0 : k₁' = 0 := by omega
      have ha0 : a = 0 := by omega
      have hQ0 : Q.card = 0 := by
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
        intro x hx; refine Finset.mem_filter.mpr ⟨hx, fun w hw ↦ ?_⟩
        have : 0 < (S ∩ U₁).card := Finset.card_pos.mpr ⟨w, hw⟩; omega
      omega
    have hpow_le : 2 ^ (k₁' + k₂') - 2 ^ k₂' ≤ 2 ^ (s₂ + (k₁' + a)) - 2 ^ s₂ := by
      have h1 : 2 ^ (k₁' + k₂') - 2 ^ k₂' = 2 ^ k₂' * (2 ^ k₁' - 1) := by
        rw [add_comm k₁' k₂', pow_add, Nat.mul_sub_left_distrib, mul_one]
      have h2 : 2 ^ (s₂ + (k₁' + a)) - 2 ^ s₂ = 2 ^ s₂ * (2 ^ (k₁' + a) - 1) := by
        rw [pow_add, Nat.mul_sub_left_distrib, mul_one]
      rw [h1, h2]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk₂'_le)
        (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) 1)
    have hk₂_le : k₂ ≤ k₁' + a := Nat.sInf_le ⟨hka_pos, by omega⟩
    have htwo := two_pow_sub_two_pow_ge_sub hk₂'_le
    have h2s : 1 ≤ 2 ^ s₂ := Nat.one_le_two_pow
    have hpow2 : 2 ^ k₂' ≤ 2 ^ s₂ := Nat.pow_le_pow_right (by decide) hk₂'_le
    rw [← hScard, hS_split, hSV₂_eq]; omega

private lemma twoBlock_branch3_eq {s₁ t₁ s₂ t₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (ht₂ : 1 ≤ t₂)
    (h1 : ¬ (s₁ + t₁ ≤ 2 ^ s₂ - 1)) (h2 : t₁ < 2 ^ s₂ - 1) :
    (twoBlockGraph s₁ t₁ s₂ t₂).thresholdDim =
      (t₂ - 1) + s₂ +
        sInf {k₂ : ℕ | 1 ≤ k₂ ∧ s₁ - (2 ^ s₂ - 1 - t₁) - k₂ ≤ 2 ^ (s₂ + k₂) - 2 ^ s₂} := by
  classical
  let m₂ := 2 ^ s₂ - 1 - t₁
  let C₃ : Set ℕ := {k₂ : ℕ | 1 ≤ k₂ ∧ s₁ - m₂ - k₂ ≤ 2 ^ (s₂ + k₂) - 2 ^ s₂}
  have hm₂_lt : m₂ < s₁ := by omega
  have hk₂_spec := Nat.sInf_mem (⟨s₁ - m₂, by omega, by simp⟩ : C₃.Nonempty)
  let k₂ := sInf C₃
  change 1 ≤ k₂ ∧ s₁ - m₂ - k₂ ≤ 2 ^ (s₂ + k₂) - 2 ^ s₂ at hk₂_spec
  have hk₂_le : k₂ ≤ s₁ - m₂ := Nat.sInf_le ⟨by omega, by simp⟩
  refine le_antisymm ?_ ?_
  · have hle := twoBlock_upper_split (s₁ := s₁) (t₁ := t₁) (s₂ := s₂) (t₂ := t₂)
      (k₂ := k₂) (m₂ := m₂) (bcut := t₁) ht₂ (by omega) le_rfl (by omega) hk₂_spec.2
    have heq : s₁ + t₁ + s₂ + t₂ - 1 - (t₁ + m₂ + (s₁ - m₂ - k₂)) = (t₂ - 1) + s₂ + k₂ := by
      omega
    exact hle.trans_eq heq
  · change (t₂ - 1) + s₂ + k₂ ≤ (twoBlockGraph s₁ t₁ s₂ t₂).thresholdDim
    rw [le_thresholdDim_iff]; intro H hGH
    obtain ⟨r, c, hc, hdim, hpig⟩ := twoBlock_lower_pigeonhole ht₂ hGH
    have hc01 : c = 0 ∨ c = 1 := by omega
    have hgt : s₂ < r + c := by
      by_contra hle; rcases hc01 with rfl | rfl
      · have hpow : 2 ^ r ≤ 2 ^ s₂ := Nat.pow_le_pow_right (by decide) (by omega); omega
      · have hpow : 2 ^ r ≤ 2 ^ (s₂ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have hpow2 : 2 ^ (s₂ - 1) + 2 ^ (s₂ - 1) = 2 ^ s₂ := by
          have hs₂' : s₂ = (s₂ - 1) + 1 := by omega
          conv_rhs => rw [hs₂', pow_succ]
          omega
        have h1_pow : 1 ≤ 2 ^ (s₂ - 1) := Nat.one_le_two_pow; omega
    let q := r + c - s₂
    have hpow_sr : 2 ^ s₂ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow_rq : 2 ^ r ≤ 2 ^ (s₂ + q) := Nat.pow_le_pow_right (by decide) (by omega)
    have hq_mem : q ∈ C₃ := by
      refine ⟨by omega, ?_⟩
      have h2 : 1 ≤ 2 ^ s₂ := Nat.one_le_two_pow
      rcases hc01 with rfl | rfl <;> omega
    have hk_le : k₂ ≤ q := Nat.sInf_le hq_mem
    rw [hdim]; omega

/-- Exact repaired threshold dimension of a connected 2-block threshold graph
`0^{s₁} 1^{t₁} 0^{s₂} 1^{t₂}` (`Thm \ref{23}`, `main.tex:389-404`) for `1 ≤ s₁, t₁, s₂, t₂`. -/
theorem thresholdDim_creationThresholdGraph_two_blocks {s₁ t₁ s₂ t₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (_ht₁ : 1 ≤ t₁) (hs₂ : 1 ≤ s₂) (ht₂ : 1 ≤ t₂) :
    (creationThresholdGraph (blockBinaryString ![s₁, s₂] ![t₁, t₂])).thresholdDim =
      sharpTauTwo s₁ t₁ s₂ t₂ := by
  have heq : (creationThresholdGraph (blockBinaryString ![s₁, s₂] ![t₁, t₂])).thresholdDim =
      (twoBlockGraph s₁ t₁ s₂ t₂).thresholdDim :=
    Iso.thresholdDim_eq
      ((creationThresholdGraphBlockIso ![s₁, s₂] ![t₁, t₂]).trans
        (blockTwoIsoTwoBlockGraph s₁ t₁ s₂ t₂))
  rw [heq, sharpTauTwo_def]
  split_ifs with h1 h2
  · exact twoBlock_branch1_eq hs₁ hs₂ ht₂ h1
  · exact twoBlock_branch2_eq hs₁ hs₂ ht₂ h2
  · exact twoBlock_branch3_eq hs₁ hs₂ ht₂ h1 (lt_of_not_ge h2)

/-- Case 1 literal counterexample to unqualified clause `(i)` of `Thm \ref{23}` (`main.tex:391`):
at `(s₁, t₁, s₂, t₂) = (1, 3, 1, 1)` and `k₁ = 2`, the inequality `1 + 3 + 1 - 2 ≤ 2 ^ 2 - 1`
holds, yet `τ(0^1 1^3 0^1 1^1) = 4 ≠ 2 = (1 - 1) + 2`. -/
theorem thm_23_i_literal_counterexample :
    1 + 3 + 1 - 2 ≤ 2 ^ 2 - 1 ∧
      (creationThresholdGraph (blockBinaryString ![1, 1] ![3, 1])).thresholdDim ≠ (1 - 1) + 2 := by
  have htd := thresholdDim_creationThresholdGraph_two_blocks (s₁ := 1) (t₁ := 3) (s₂ := 1) (t₂ := 1)
    (by decide) (by decide) (by decide) (by decide)
  rw [sharpTauTwo_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : ¬ (1 + 3 ≤ 2 ^ 1 - 1))),
    ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : 2 ^ 1 - 1 ≤ 3) h)] at htd
  have hsInf : sInf {k₂ : ℕ | 1 ≤ k₂ ∧ 1 - k₂ ≤ 2 ^ (1 + k₂) - 2 ^ 1} = 1 :=
    le_antisymm (Nat.sInf_le ⟨le_rfl, by decide⟩)
      (Nat.sInf_mem (s := {k₂ : ℕ | 1 ≤ k₂ ∧ 1 - k₂ ≤ 2 ^ (1 + k₂) - 2 ^ 1})
        ⟨1, le_rfl, by decide⟩).1
  rw [hsInf] at htd
  exact ⟨by decide, by rw [htd]; omega⟩

/-- Case 1 literal counterexample to unqualified clause `(iii)` of `Thm \ref{23}` (`main.tex:393`):
at `(s₁, t₁, s₂, t₂) = (2, 1, 2, 1)` and `k₂ = 1`, the antecedents `1 < 2 ^ 2 - 1` and
`2 - 2 - 1 ≤ 2 ^ 3 - 2 ^ 2` hold, yet `τ(0^2 1^1 0^2 1^1) = 2 ≠ 3 = (1 - 1) + 2 + 1`. -/
theorem thm_23_iii_literal_counterexample :
    (1 < 2 ^ 2 - 1 ∧ 2 - (2 ^ 2 - 1 - 1) - 1 ≤ 2 ^ (2 + 1) - 2 ^ 2) ∧
      (creationThresholdGraph (blockBinaryString ![2, 2] ![1, 1])).thresholdDim ≠
        (1 - 1) + 2 + 1 := by
  have htd := thresholdDim_creationThresholdGraph_two_blocks (s₁ := 2) (t₁ := 1) (s₂ := 2) (t₂ := 1)
    (by decide) (by decide) (by decide) (by decide)
  rw [sharpTauTwo_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : 2 + 1 ≤ 2 ^ 2 - 1) h)] at htd
  let C : Set ℕ := {k₁ : ℕ | 1 ≤ k₁ ∧ k₁ ≤ 2 ∧ 2 + 1 + 2 - k₁ ≤ 2 ^ k₁ - 1}
  have hmem : 2 ∈ C := ⟨by decide, by decide, by decide⟩
  have hk_spec := Nat.sInf_mem ⟨2, hmem⟩
  have h2_le : 2 ≤ sInf C := by
    by_contra hlt
    have hk1 : sInf C = 1 := by have := hk_spec.1; omega
    have hbad := hk_spec.2.2
    rw [hk1] at hbad
    norm_num at hbad
  have hsInf : sInf C = 2 := le_antisymm (Nat.sInf_le hmem) h2_le
  change (creationThresholdGraph (blockBinaryString ![2, 2] ![1, 1])).thresholdDim =
      (1 - 1) + sInf C at htd
  rw [hsInf] at htd
  exact ⟨⟨by decide, by decide⟩, by rw [htd]; omega⟩

end TwoBlocks

/-! ### 5. Three-Block Threshold Graphs (`Thm \ref{24}`, Case 2 Refutation) -/

section ThreeBlocks

private lemma threeBlock_131111_thresholdDim_eq_four :
    (creationThresholdGraph (blockBinaryString ![1, 1, 1] ![3, 1, 1])).thresholdDim = 4 := by
  have hb : blockBinaryString ![1, 1, 1] ![3, 1, 1] =
      [false, true, true, true, false, true, false, true] := by decide
  rw [hb]
  let G : SimpleGraph (Fin 8) :=
    creationThresholdGraph [false, true, true, true, false, true, false, true]
  change G.thresholdDim = 4
  refine le_antisymm ?_ ?_
  · let fW : Fin 4 → Fin 8 := ![1, 2, 4, 6]
    let fT : Fin 3 → Fin 8 := ![0, 3, 5]
    let rule : Fin 3 → Fin 4 → Bool :=
      ![![true, true, false, true], ![true, true, false, false], ![true, true, true, false]]
    have hle := thresholdDim_le_of_injRule (G := G) (fW := fW) (fT := fT) (y₀ := (7 : Fin 8))
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun v hv ↦ by revert v hv; decide) rule (by decide) (by decide) (by decide)
    simpa using hle
  · rw [le_thresholdDim_iff]; intro H hGH
    obtain ⟨S, hScard, hS⟩ := H.exists_finset_card_eq_metricDim
    have hu₀G : G.IsUniversal (7 : Fin 8) := fun v hv ↦ by revert v hv; decide
    have hu₀ : H.IsUniversal (7 : Fin 8) := fun _ hv ↦ hGH (hu₀G hv)
    let K : Finset (Fin 8) := {0, 1, 2, 3, 5, 7}
    have hK_card : K.card = 6 := by decide
    have hK_clique : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y := by decide
    let R : Finset (Fin 8) := S \ K
    let T : Finset (Fin 8) := K \ S
    have hR_le : R.card ≤ 2 := by
      have hsub : R ⊆ Finset.univ \ K := fun _ hw ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hw).2⟩
      exact (Finset.card_le_card hsub).trans_eq (by decide)
    have hres : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∃ w ∈ R, H.dist w x ≠ H.dist w y := by
      intro x hx y hy hxy
      obtain ⟨w, hwS, hdiff⟩ :=
        ((Connected.of_isUniversal hu₀).isMetricGenerator_iff_dist (S : Set _)).mp hS hxy
      refine ⟨w, Finset.mem_sdiff.mpr ⟨hwS, fun hwK ↦ ?_⟩, hdiff⟩
      have hd1 : ∀ z ∈ T, H.dist w z = 1 := fun z hz ↦ dist_eq_one_iff_adj.mpr <| hGH <|
        hK_clique w hwK z (Finset.mem_sdiff.mp hz).1
          (fun h ↦ (Finset.mem_sdiff.mp hz).2 (h ▸ hwS))
      exact hdiff ((hd1 x hx).trans (hd1 y hy).symm)
    have hdisj : Disjoint R T := Finset.disjoint_left.mpr fun _ hwR hwT ↦
      (Finset.mem_sdiff.mp hwT).2 (Finset.mem_sdiff.mp hwR).1
    have hbound := card_le_two_pow_of_resolves hu₀ hdisj hres
    have hS_split : S.card = R.card + (S ∩ K).card := by
      dsimp only [R]; rw [add_comm, Finset.card_inter_add_card_sdiff]
    have hT_split : T.card + (S ∩ K).card = 6 := by
      dsimp only [T]; rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter, hK_card]
    rcases (by omega : R.card = 0 ∨ R.card = 1 ∨ R.card = 2) with h0 | h1 | h2
    · rw [h0, pow_zero] at hbound; omega
    · rw [h1, pow_one] at hbound; omega
    · rw [h2] at hbound; norm_num at hbound; omega

private lemma thm_24_sInf_eq_three {n : ℕ} (h1 : ¬ n - 1 ≤ 2 ^ 1 - 1)
    (h2 : ¬ n - 2 ≤ 2 ^ 2 - 1) (h3 : n - 3 ≤ 2 ^ 3 - 1) :
    sInf {k : ℕ | 1 ≤ k ∧ n - k ≤ 2 ^ k - 1} = 3 := by
  let C : Set ℕ := {k : ℕ | 1 ≤ k ∧ n - k ≤ 2 ^ k - 1}
  change sInf C = 3
  have hmem : 3 ∈ C := ⟨by decide, h3⟩
  have hspec := Nat.sInf_mem ⟨3, hmem⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  by_contra hlt
  have h12 : sInf C = 1 ∨ sInf C = 2 := by have := hspec.1; omega
  rcases h12 with h | h <;> have hb := hspec.2 <;> rw [h] at hb
  · exact h1 hb
  · exact h2 hb

/-- **Case 2 Disproof of `Thm \ref{24}` (`main.tex:406-413`)**: under standard Lean axioms only,
`0^1 1^3 0^1 1^1 0^1 1^1` (`s = ![1, 1, 1]`, `t = ![3, 1, 1]`) has `τ(G) = 4`, refuting both the
universal-`k` conjunctive reading and the minimal-`k` disjunctive reading (both with literal index
`t_{3-i}` in `(i)` and with corrected `t_i`, where `(i)` gives `3` at `k₁ = 3`, `(ii)` gives `3` at
`k₂ = 2`, and `(iii)`/`(iv)` do not trigger). `Rem@418-419` is omitted as downstream. -/
theorem thm_24_refuted :
    (creationThresholdGraph (blockBinaryString ![1, 1, 1] ![3, 1, 1])).thresholdDim = 4 ∧
    (¬ ∀ (s t : Fin 3 → ℕ), (∀ i, 1 ≤ s i ∧ 1 ≤ t i) →
      ∀ k₁ k₂ k₃ : ℕ, 1 ≤ k₁ → 1 ≤ k₂ → 1 ≤ k₃ →
        (s 0 + s 1 + s 2 + t 1 + t 0 - k₁ ≤ 2 ^ k₁ - 1 →
          (creationThresholdGraph (blockBinaryString s t)).thresholdDim = (t 2 - 1) + k₁) ∧
        (2 ^ s 2 - 1 ≤ t 1 ∧ s 0 + t 0 + s 1 - k₂ ≤ 2 ^ (s 2 + k₂) - 2 ^ s 2 →
          (creationThresholdGraph (blockBinaryString s t)).thresholdDim =
            (t 2 - 1) + s 2 + (t 1 - (2 ^ s 2 - 1)) + k₂) ∧
        (t 1 < 2 ^ s 2 - 1 ∧ 2 ^ (s 1 + s 2) - 2 ^ s 2 ≤ t 0 - (2 ^ s 2 - 1 - t 1) ∧
          s 0 + s 1 - k₃ ≤ 2 ^ (s 2 + k₃) - 2 ^ s 2 →
          (creationThresholdGraph (blockBinaryString s t)).thresholdDim =
            (t 2 - 1) + s 2 + (t 0 + t 1 + 1 - 2 ^ (s 1 + s 2)) + k₃) ∧
        (t 0 + t 1 < 2 ^ s 2 - 1 ∧ 2 ^ s 2 - 1 ≤ s 0 + t 0 + s 1 + t 1 ∧
          s 0 + t 0 + s 1 + t 1 - k₃ ≤ 2 ^ (s 2 + k₃) - 2 ^ s 2 →
          (creationThresholdGraph (blockBinaryString s t)).thresholdDim =
            (t 2 - 1) + s 2 + k₃)) ∧
    (¬ ∀ (s t : Fin 3 → ℕ), (∀ i, 1 ≤ s i ∧ 1 ≤ t i) →
      ∀ k₁ k₂ k₃ : ℕ, 1 ≤ k₁ → 1 ≤ k₂ → 1 ≤ k₃ →
        ((∑ i : Fin 3, (s i + t i)) - k₁ ≤ 2 ^ k₁ - 1 →
          (creationThresholdGraph (blockBinaryString s t)).thresholdDim = (t 2 - 1) + k₁) ∧
        (2 ^ s 2 - 1 ≤ t 1 ∧ s 0 + t 0 + s 1 - k₂ ≤ 2 ^ (s 2 + k₂) - 2 ^ s 2 →
          (creationThresholdGraph (blockBinaryString s t)).thresholdDim =
            (t 2 - 1) + s 2 + (t 1 - (2 ^ s 2 - 1)) + k₂) ∧
        (t 1 < 2 ^ s 2 - 1 ∧ 2 ^ (s 1 + s 2) - 2 ^ s 2 ≤ t 0 - (2 ^ s 2 - 1 - t 1) ∧
          s 0 + s 1 - k₃ ≤ 2 ^ (s 2 + k₃) - 2 ^ s 2 →
          (creationThresholdGraph (blockBinaryString s t)).thresholdDim =
            (t 2 - 1) + s 2 + (t 0 + t 1 + 1 - 2 ^ (s 1 + s 2)) + k₃) ∧
        (t 0 + t 1 < 2 ^ s 2 - 1 ∧ 2 ^ s 2 - 1 ≤ s 0 + t 0 + s 1 + t 1 ∧
          s 0 + t 0 + s 1 + t 1 - k₃ ≤ 2 ^ (s 2 + k₃) - 2 ^ s 2 →
          (creationThresholdGraph (blockBinaryString s t)).thresholdDim =
            (t 2 - 1) + s 2 + k₃)) ∧
    (¬ ∀ (s t : Fin 3 → ℕ), (∀ i, 1 ≤ s i ∧ 1 ≤ t i) →
      let k₁ := sInf {k : ℕ | 1 ≤ k ∧ s 0 + s 1 + s 2 + t 1 + t 0 - k ≤ 2 ^ k - 1}
      let k₂ := sInf {k : ℕ | 1 ≤ k ∧ s 0 + t 0 + s 1 - k ≤ 2 ^ (s 2 + k) - 2 ^ s 2}
      let k₃a := sInf {k : ℕ | 1 ≤ k ∧ s 0 + s 1 - k ≤ 2 ^ (s 2 + k) - 2 ^ s 2}
      let k₃b := sInf {k : ℕ | 1 ≤ k ∧ s 0 + t 0 + s 1 + t 1 - k ≤ 2 ^ (s 2 + k) - 2 ^ s 2}
      (s 0 + s 1 + s 2 + t 1 + t 0 - k₁ ≤ 2 ^ k₁ - 1 ∧
        (creationThresholdGraph (blockBinaryString s t)).thresholdDim = (t 2 - 1) + k₁) ∨
      (2 ^ s 2 - 1 ≤ t 1 ∧ s 0 + t 0 + s 1 - k₂ ≤ 2 ^ (s 2 + k₂) - 2 ^ s 2 ∧
        (creationThresholdGraph (blockBinaryString s t)).thresholdDim =
          (t 2 - 1) + s 2 + (t 1 - (2 ^ s 2 - 1)) + k₂) ∨
      (t 1 < 2 ^ s 2 - 1 ∧ 2 ^ (s 1 + s 2) - 2 ^ s 2 ≤ t 0 - (2 ^ s 2 - 1 - t 1) ∧
        s 0 + s 1 - k₃a ≤ 2 ^ (s 2 + k₃a) - 2 ^ s 2 ∧
        (creationThresholdGraph (blockBinaryString s t)).thresholdDim =
          (t 2 - 1) + s 2 + (t 0 + t 1 + 1 - 2 ^ (s 1 + s 2)) + k₃a) ∨
      (t 0 + t 1 < 2 ^ s 2 - 1 ∧ 2 ^ s 2 - 1 ≤ s 0 + t 0 + s 1 + t 1 ∧
        s 0 + t 0 + s 1 + t 1 - k₃b ≤ 2 ^ (s 2 + k₃b) - 2 ^ s 2 ∧
        (creationThresholdGraph (blockBinaryString s t)).thresholdDim =
          (t 2 - 1) + s 2 + k₃b)) ∧
    (¬ ∀ (s t : Fin 3 → ℕ), (∀ i, 1 ≤ s i ∧ 1 ≤ t i) →
      let k₁ := sInf {k : ℕ | 1 ≤ k ∧ (∑ i : Fin 3, (s i + t i)) - k ≤ 2 ^ k - 1}
      let k₂ := sInf {k : ℕ | 1 ≤ k ∧ s 0 + t 0 + s 1 - k ≤ 2 ^ (s 2 + k) - 2 ^ s 2}
      let k₃a := sInf {k : ℕ | 1 ≤ k ∧ s 0 + s 1 - k ≤ 2 ^ (s 2 + k) - 2 ^ s 2}
      let k₃b := sInf {k : ℕ | 1 ≤ k ∧ s 0 + t 0 + s 1 + t 1 - k ≤ 2 ^ (s 2 + k) - 2 ^ s 2}
      ((∑ i : Fin 3, (s i + t i)) - k₁ ≤ 2 ^ k₁ - 1 ∧
        (creationThresholdGraph (blockBinaryString s t)).thresholdDim = (t 2 - 1) + k₁) ∨
      (2 ^ s 2 - 1 ≤ t 1 ∧ s 0 + t 0 + s 1 - k₂ ≤ 2 ^ (s 2 + k₂) - 2 ^ s 2 ∧
        (creationThresholdGraph (blockBinaryString s t)).thresholdDim =
          (t 2 - 1) + s 2 + (t 1 - (2 ^ s 2 - 1)) + k₂) ∨
      (t 1 < 2 ^ s 2 - 1 ∧ 2 ^ (s 1 + s 2) - 2 ^ s 2 ≤ t 0 - (2 ^ s 2 - 1 - t 1) ∧
        s 0 + s 1 - k₃a ≤ 2 ^ (s 2 + k₃a) - 2 ^ s 2 ∧
        (creationThresholdGraph (blockBinaryString s t)).thresholdDim =
          (t 2 - 1) + s 2 + (t 0 + t 1 + 1 - 2 ^ (s 1 + s 2)) + k₃a) ∨
      (t 0 + t 1 < 2 ^ s 2 - 1 ∧ 2 ^ s 2 - 1 ≤ s 0 + t 0 + s 1 + t 1 ∧
        s 0 + t 0 + s 1 + t 1 - k₃b ≤ 2 ^ (s 2 + k₃b) - 2 ^ s 2 ∧
        (creationThresholdGraph (blockBinaryString s t)).thresholdDim =
          (t 2 - 1) + s 2 + k₃b)) := by
  have htd := threeBlock_131111_thresholdDim_eq_four
  have hpos : ∀ i : Fin 3,
      1 ≤ (![1, 1, 1] : Fin 3 → ℕ) i ∧ 1 ≤ (![3, 1, 1] : Fin 3 → ℕ) i :=
    fun i ↦ by fin_cases i <;> decide
  have hk₁_lit := thm_24_sInf_eq_three (n := (![1, 1, 1] : Fin 3 → ℕ) 0 +
      (![1, 1, 1] : Fin 3 → ℕ) 1 + (![1, 1, 1] : Fin 3 → ℕ) 2 +
      (![3, 1, 1] : Fin 3 → ℕ) 1 + (![3, 1, 1] : Fin 3 → ℕ) 0)
    (by decide) (by decide) (by decide)
  have hk₁_corr := thm_24_sInf_eq_three
    (n := ∑ i : Fin 3, ((![1, 1, 1] : Fin 3 → ℕ) i + (![3, 1, 1] : Fin 3 → ℕ) i))
    (by decide) (by decide) (by decide)
  let C₂ : Set ℕ := {k : ℕ | 1 ≤ k ∧
    (![1, 1, 1] : Fin 3 → ℕ) 0 + (![3, 1, 1] : Fin 3 → ℕ) 0 + (![1, 1, 1] : Fin 3 → ℕ) 1 -
      k ≤ 2 ^ ((![1, 1, 1] : Fin 3 → ℕ) 2 + k) - 2 ^ (![1, 1, 1] : Fin 3 → ℕ) 2}
  have hk₂ : sInf C₂ = 2 := by
    have hmem : 2 ∈ C₂ := ⟨by decide, by decide⟩
    have hspec := Nat.sInf_mem ⟨2, hmem⟩
    refine le_antisymm (Nat.sInf_le hmem) ?_
    by_contra hlt
    have h1 : sInf C₂ = 1 := by have := hspec.1; omega
    have hb := hspec.2; rw [h1] at hb; revert hb; decide
  refine ⟨htd, ?_, ?_, ?_, ?_⟩
  · intro hall
    have h := (hall ![1, 1, 1] ![3, 1, 1] hpos 3 2 1 (by decide) (by decide) (by decide)).1
      (by decide)
    rw [htd] at h; revert h; decide
  · intro hall
    have h := (hall ![1, 1, 1] ![3, 1, 1] hpos 3 2 1 (by decide) (by decide) (by decide)).1
      (by decide)
    rw [htd] at h; revert h; decide
  · intro hall
    have h := hall ![1, 1, 1] ![3, 1, 1] hpos; dsimp only at h
    rw [hk₁_lit, hk₂, htd] at h
    rcases h with ⟨_, h1⟩ | ⟨_, _, h2⟩ | ⟨h3, _⟩ | ⟨h4, _⟩
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · exact absurd h3 (by decide)
    · exact absurd h4 (by decide)
  · intro hall
    have h := hall ![1, 1, 1] ![3, 1, 1] hpos; dsimp only at h
    rw [hk₁_corr, hk₂, htd] at h
    rcases h with ⟨_, h1⟩ | ⟨_, _, h2⟩ | ⟨h3, _⟩ | ⟨h4, _⟩
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · exact absurd h3 (by decide)
    · exact absurd h4 (by decide)

/-- Non-vacuity witness for `Thm \ref{24}` (`main.tex:406-413`): `(s = ![1, 1, 1], t = ![3, 1, 1])`
satisfies all standing hypotheses (`1 ≤ s i`, `1 ≤ t i`, `IsThresholdGraph`, `Connected`). -/
theorem thm_24_nonvacuity :
    ∃ s t : Fin 3 → ℕ,
      (∀ i, 1 ≤ s i ∧ 1 ≤ t i) ∧
      (creationThresholdGraph (blockBinaryString s t)).IsThresholdGraph ∧
      (creationThresholdGraph (blockBinaryString s t)).Connected :=
  ⟨![1, 1, 1], ![3, 1, 1],
    fun i ↦ by fin_cases i <;> decide,
    isThresholdGraph_creationThresholdGraph _,
    connected_creationThresholdGraph_blockBinaryString (by decide)
      (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)⟩

end ThreeBlocks

end Papers.arxiv_2211_12309
