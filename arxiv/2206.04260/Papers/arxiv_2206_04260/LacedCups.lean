module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jineon Baek, "On the Erd\H{o}s-Tuza-Valtr
   Conjecture", arXiv:2206.04260, https://arxiv.org/abs/2206.04260. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04260.AlphaStatistic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Interweaved Laced Cups, Inductive Forcing of $(3, n - 1)$-Gons, and Extremal Consequences

This module formalizes the inductive theory of interweaved laced cups in 4-cap, $n$-cup free
configurations, proving that every configuration of size $\binom{n - 1}{2} + 2$ ($n \ge 3$) contains
a 4-cap, an $n$-cup, or a weak $(3, n - 1)$-gon (hence a 4-cap or a weak $n$-gon), together with the
general mutually interweaved laced-cup conjecture and its unconditional cases in Lean with standard
axioms:

1. **Forcing $(3, n - 1)$-gons from shared-endpoint and interweaved laced cups**: Balko–Valtr's
   shared-endpoint lemma (`Configuration.hasStrongABGon_of_shared_endpoint`,
   `Configuration.hasWeakABGon_of_shared_endpoint`), showing that two $(n - 1)$-cups meeting at a
   common endpoint in a 4-cap, $n$-cup free configuration force a strong $(3, n - 1)$-gon, and the
   general interweaved laced-cup lemma (`Configuration.hasWeakABGon_of_areInterweaved_isLaced`),
   forcing a weak $(3, n - 1)$-gon from any pair of interweaved laced $(n - 1)$-cups.
2. **Flanking-cup forcing, extremal endpoints $p_S \le q_S$, and $(\alpha, \beta)$-plane rows**:
   existence of interweaved laced $(n - 1)$-cups from an $(n - 1)$-cup flanked by $(n - 2)$-cups
   (`Configuration.exists_interweaved_laced_of_flanking_cups`), the left/right $(n - 1)$-cup
   endpoint sets $L(S)$ and $R(S)$ (`Configuration.leftEndpoints`, `Configuration.rightEndpoints`),
   extremal endpoints $p_S$ and $q_S$ (`Configuration.pS`, `Configuration.qS`) with mirror symmetry
   and separation $p_S \le q_S$ (`Configuration.pS_le_qS`), the $p_S$/$q_S$ flanking reduction for
   $n \ge 4$ (`Configuration.exists_interweaved_laced_of_pS_qS`), and row sets $R_i(S)$
   (`SlopeLabeling.row`) with nonemptiness (`SlopeLabeling.row_nonempty`).
3. **Inductive existence of interweaved laced cups, main combinatorial theorem, and general
   conjecture**: row-minimum deletion $S' = S \setminus \Delta$, inductive proof that every 4-cap,
   $n$-cup free configuration of size $\binom{n - 1}{2} + 2$ ($n \ge 3$) contains a pair of
   interweaved laced $(n - 1)$-cups (`Configuration.exists_interweaved_laced_of_card_eq`,
   `Configuration.exists_interweaved_laced_of_le_card`), the main combinatorial theorem
   (`Configuration.exists_four_cap_or_n_cup_or_weakABGon`,
   `Configuration.exists_four_cap_or_weakNGon`), and the $k$-fold mutually interweaved laced-cup
   conjecture (`Configuration.HasMutuallyInterweavedLaced`, `InterweavedLacedConjectureAt`,
   `InterweavedLacedConjecture`) together with unconditional proofs for $k = 1$, $k = 2$,
   $k = n - 1$, and $k = n$.

## Main declarations

- `Papers.arxiv_2206_04260.Configuration.hasStrongABGon_of_shared_endpoint`,
  `Papers.arxiv_2206_04260.Configuration.hasWeakABGon_of_shared_endpoint`,
  `Papers.arxiv_2206_04260.Configuration.hasWeakABGon_of_areInterweaved_isLaced`: $(3, n - 1)$-gon
  forcing from shared-endpoint $(n - 1)$-cups and from interweaved laced $(n - 1)$-cups.
- `Papers.arxiv_2206_04260.Configuration.exists_interweaved_laced_of_flanking_cups`: flanking
  $(n - 2)$-cups around an $(n - 1)$-cup force a pair of interweaved laced $(n - 1)$-cups
  ($n \ge 4$).
- `Papers.arxiv_2206_04260.Configuration.leftEndpoints`,
  `Papers.arxiv_2206_04260.Configuration.rightEndpoints`,
  `Papers.arxiv_2206_04260.Configuration.pS`,
  `Papers.arxiv_2206_04260.Configuration.qS`,
  `Papers.arxiv_2206_04260.Configuration.pS_le_qS`,
  `Papers.arxiv_2206_04260.Configuration.exists_interweaved_laced_of_pS_qS`: $(n - 1)$-cup
  endpoint sets, extremal endpoints $p_S \le q_S$, mirror-reflection identities, and flanking-cup
  reduction at $p_S, q_S$.
- `Papers.arxiv_2206_04260.SlopeLabeling.row`,
  `Papers.arxiv_2206_04260.SlopeLabeling.row_pred_eq_rightEndpoints`,
  `Papers.arxiv_2206_04260.SlopeLabeling.row_nonempty`: rows $R_i(S)$ of the $(\alpha, \beta)$
  plane and their nonemptiness.
- `Papers.arxiv_2206_04260.Configuration.exists_interweaved_laced_of_card_eq`,
  `Papers.arxiv_2206_04260.Configuration.exists_interweaved_laced_of_le_card`,
  `Papers.arxiv_2206_04260.Configuration.exists_four_cap_or_n_cup_or_weakABGon`,
  `Papers.arxiv_2206_04260.Configuration.exists_four_cap_or_weakNGon`: inductive existence of
  interweaved laced $(n - 1)$-cups and the main combinatorial theorem.
- `Papers.arxiv_2206_04260.Configuration.HasMutuallyInterweavedLaced`,
  `Papers.arxiv_2206_04260.InterweavedLacedConjectureAt`,
  `Papers.arxiv_2206_04260.InterweavedLacedConjecture`,
  `Papers.arxiv_2206_04260.interweavedLacedConjectureAt_one`,
  `Papers.arxiv_2206_04260.interweavedLacedConjectureAt_two`,
  `Papers.arxiv_2206_04260.interweavedLacedConjectureAt_sub_one`,
  `Papers.arxiv_2206_04260.interweavedLacedConjectureAt_self`: the mutually interweaved laced-cup
  conjecture and its unconditional cases $k \in \{1, 2, n - 1, n\}$.

## Source correspondence

- Section `\label{sec:set}`:
  - `\label{thm:main-thm}`: `Configuration.exists_four_cap_or_n_cup_or_weakABGon`,
    `Configuration.exists_four_cap_or_n_cup_or_weakABGon_of_le_card`,
    `Configuration.exists_four_cap_or_weakNGon`,
    `Configuration.exists_four_cap_or_weakNGon_of_le_card`.
- Section `\label{sec:alpha-beta}` (motivation at size $\binom{n}{2}$, lines 765–790):
  - `Configuration.hasMutuallyInterweavedLaced_sub_one_of_card_eq`,
    `interweavedLacedConjectureAt_sub_one`.
- Section `\label{sec:laced}`:
  - `\label{lem:cupcup}`: `Configuration.hasStrongABGon_of_shared_endpoint`,
    `Configuration.hasWeakABGon_of_shared_endpoint`.
  - `\label{lem:inter-gon}`: `Configuration.hasWeakABGon_of_areInterweaved_isLaced`.
  - `\label{lem:special}`: `Configuration.exists_interweaved_laced_of_flanking_cups`.
  - `\label{def:endpts}`, `\label{lem:david}`:
    `Configuration.leftEndpoints`, `Configuration.rightEndpoints`, `Configuration.pS`,
    `Configuration.qS`, `Configuration.op_leftEndpoints`, `Configuration.op_rightEndpoints`,
    `Configuration.op_pS`, `Configuration.op_qS`, `Configuration.pS_le_qS`,
    `Configuration.exists_interweaved_laced_of_pS_qS`, `exists_counterexample_lem_david_three`.
  - `\label{def:rows}`, `\label{lem:row-nonempty}`: `SlopeLabeling.row`,
    `SlopeLabeling.row_pred_eq_rightEndpoints`, `SlopeLabeling.row_nonempty`.
  - `\label{thm:main-lemma}`: `Configuration.exists_interweaved_laced_of_card_eq`,
    `Configuration.exists_interweaved_laced_of_le_card`.
  - `\label{conj:interweaved}`: `Configuration.HasMutuallyInterweavedLaced`,
    `InterweavedLacedConjectureAt`, `InterweavedLacedConjecture`,
    `Configuration.exists_isLaced_of_le_card`, `interweavedLacedConjectureAt_one`,
    `interweavedLacedConjectureAt_two`, `interweavedLacedConjectureAt_sub_one`,
    `interweavedLacedConjectureAt_self`.

## Formalization Notes

- In Section `\label{sec:laced}` (`arXiv:2206.04260v1`, lines 1000–1014), the
  statement omits the lower bound $n \ge 4$ (carrying over $n \ge 3$ from `\label{def:endpts}`),
  whereas lines 1011–1012 of its proof invoke `\label{lem:special}`, which explicitly requires
  $n \ge 4$. At $n = 3$, any 2-vertex configuration (`|S| = 2 = \binom{3 - 1}{2} + 1`) is 4-cap and
  3-cup free, has $p_S < q_S$ with 1-cups `{p_S}` ending at $p_S$ and `{q_S}` starting at $q_S$, yet
  cannot contain a pair of interweaved cups since interweaving requires at least 3 distinct vertices
  (`exists_counterexample_lem_david_three`). We state
  `Configuration.exists_interweaved_laced_of_pS_qS` with `(hn : 4 ≤ n)`. Because
  `\label{thm:main-lemma}` handles $n = 3$ directly as its base case and invokes `\label{lem:david}`
  only in the inductive step $n \ge 4$, no downstream result is affected.
-/

public section

namespace Papers.arxiv_2206_04260

/-! ### Shared endpoint and ordered-triple helpers -/

section Helpers

variable {V : Type*} [LinearOrder V]

private lemma isCapFromTo_three_of_isOrderedCap3 {S : Configuration V} {x y z : V}
    (h : S.IsOrderedCap3 x y z) : S.IsCapFromTo 3 x z {x, y, z} := by
  obtain ⟨hx, hy, hz, hxy, hyz, _⟩ := Configuration.isOrderedCap3_iff.mp h
  have hxz : x < z := hxy.trans hyz
  have hne : ({x, y, z} : Finset V).Nonempty := ⟨x, by simp⟩
  refine Configuration.isCapFromTo_iff.mpr
    ⟨(S.isACap_three_iff hx hy hz hxy hyz).mpr h, hne,
     (Finset.min'_eq_iff _ hne x).mpr ⟨by simp, fun w hw ↦ ?_⟩,
     (Finset.max'_eq_iff _ hne z).mpr ⟨by simp, fun w hw ↦ ?_⟩⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  · rcases hw with rfl | rfl | rfl; exacts [le_rfl, hxy.le, hxz.le]
  · rcases hw with rfl | rfl | rfl; exacts [hxz.le, hyz.le, le_rfl]

private lemma isCupEndingAt_singleton {S : Configuration V} {x : V} (hx : x ∈ S.verts) :
    S.IsCupEndingAt x {x} :=
  Configuration.isCupEndingAt_iff.mpr
    ⟨S.isCup_singleton hx, Finset.singleton_nonempty x, Finset.max'_singleton x⟩

private lemma isCupStartingAt_singleton {S : Configuration V} {x : V} (hx : x ∈ S.verts) :
    S.IsCupStartingAt x {x} :=
  Configuration.isCupStartingAt_iff.mpr
    ⟨S.isCup_singleton hx, Finset.singleton_nonempty x, Finset.min'_singleton x⟩

private lemma exists_interweaved_laced_of_op {S : Configuration V} {n : ℕ}
    (h : ∃ D₁ D₂ : Finset Vᵒᵈ,
      S.op.AreInterweaved D₁ D₂ ∧ S.op.IsLaced n D₁ ∧ S.op.IsLaced n D₂) :
    ∃ C₁ C₂ : Finset V, S.AreInterweaved C₁ C₂ ∧ S.IsLaced n C₁ ∧ S.IsLaced n C₂ := by
  rcases h with ⟨D₁, D₂, hinter, hl₁, hl₂⟩
  let C₁ := D₂.map OrderDual.ofDual.toEmbedding
  let C₂ := D₁.map OrderDual.ofDual.toEmbedding
  have hD₁ : finsetOp C₂ = D₁ := finsetOp_map_ofDual D₁
  have hD₂ : finsetOp C₁ = D₂ := finsetOp_map_ofDual D₂
  rw [← hD₁, ← hD₂] at hinter; rw [← hD₁] at hl₁; rw [← hD₂] at hl₂
  exact ⟨C₁, C₂, S.areInterweaved_op_iff.mp hinter, S.isLaced_op_iff.mp hl₂,
    S.isLaced_op_iff.mp hl₁⟩

private lemma choose_two_sub_one_eq {n : ℕ} (hn : 3 ≤ n) :
    (n - 1).choose 2 = (n - 2).choose 2 + (n - 2) := by
  have h1 : n - 1 = (n - 2) + 1 := by omega
  rw [h1, Nat.choose_succ_succ (n - 2) 1, Nat.choose_one_right]
  exact Nat.add_comm _ _

end Helpers

/-! ### Shared-endpoint $(n - 1)$-cups and interweaved laced $(n - 1)$-cups force $(3, n - 1)$-gons
-/

section GonForcing

variable {V : Type*} [LinearOrder V]

private lemma hasStrongABGon_of_shared_endpoint_of_eq_one {S : Configuration V} {n : ℕ}
    {x a b : V} {C₁ C₂ : Finset V} (s : S.SlopeLabeling 4)
    (hn : 3 ≤ n) (hcup : S.IsCupFree n)
    (h₁ : S.IsCupEndingAt x C₁) (hc₁ : C₁.card = n - 1) (hend₁ : EndsWithEdge a x C₁)
    (h₂ : S.IsCupStartingAt x C₂) (hc₂ : C₂.card = n - 1) (hstart₂ : StartsWithEdge x b C₂)
    (hs_ab : s a b = 1) : S.HasStrongABGon 3 (n - 1) := by
  obtain ⟨hcup₁, hne₁, hmax₁⟩ := Configuration.isCupEndingAt_iff.mp h₁
  obtain ⟨hcup₂, hne₂, hmin₂⟩ := Configuration.isCupStartingAt_iff.mp h₂
  have hA₂ : S.IsACup (n - 1) C₂ := Configuration.isACup_iff.mpr ⟨hcup₂, hc₂⟩
  obtain ⟨b', hstart₂', hQ⟩ := Configuration.IsCup.erase_min hA₂ (by omega) hne₂
  rw [hmin₂] at hstart₂' hQ
  obtain ⟨_, hb_eq⟩ := hstart₂'.unique hstart₂; subst b'
  let Q := C₂.erase x
  let c := C₂.max' hne₂
  have hQ_ft : S.IsCupFromTo (n - 2) b c Q := hQ
  obtain ⟨ha_mem₁, hx_mem₁, hax, _, _⟩ := endsWithEdge_iff.mp hend₁
  obtain ⟨_, hb_mem₂, hxb, _, _⟩ := startsWithEdge_iff.mp hstart₂
  have ha_S : a ∈ S.verts := hcup₁.subset ha_mem₁
  have hx_S : x ∈ S.verts := hcup₁.subset hx_mem₁
  have hb_S : b ∈ S.verts := hcup₂.subset hb_mem₂
  have hc_S : c ∈ S.verts := hcup₂.subset (C₂.max'_mem hne₂)
  have hxc : x < c := hxb.trans_le hQ_ft.le
  have he_ab : S.IsEdge a b := Configuration.isEdge_iff.mpr ⟨ha_S, hb_S, hax.trans hxb⟩
  have hn_eq : n - 2 + 1 = n - 1 := by omega
  have hD : S.IsCupFromTo (n - 1) a c (insert a Q) :=
    hn_eq ▸ s.insert_left_isCupFromTo_of_eq_one he_ab hs_ab hQ_ft
  rcases S.isOrderedCap3_or_isOrderedCup3 ha_S hx_S hc_S hax hxc with hcap3 | hcup3
  · refine Configuration.hasStrongABGon_iff.mpr ⟨{a, x, c}, insert a Q,
      Configuration.isStrongABGon_iff.mpr ⟨a, c, isCapFromTo_three_of_isOrderedCap3 hcap3, hD, ?_⟩⟩
    ext w; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl, hw⟩
      · exact .inl rfl
      · exact hw.elim (fun hxa ↦ (hax.ne' hxa).elim)
          (fun hwxQ ↦ ((Finset.mem_erase.mp hwxQ).1 rfl).elim)
      · exact .inr rfl
    · rintro (rfl | rfl)
      · exact ⟨.inl rfl, .inl rfl⟩
      · exact ⟨.inr (.inr rfl), .inr hQ_ft.right_mem⟩
  · exfalso
    have hcup_ins : S.IsCup (insert c C₁) :=
      hcup₁.insert_right hc_S hne₁ (hmax₁ ▸ hxc) fun u v huv ↦ by
        obtain ⟨rfl, rfl⟩ := huv.unique hend₁; exact hcup3
    have hcard_ins : (insert c C₁).card = n := by
      rw [card_insert_of_max'_lt hne₁ (hmax₁ ▸ hxc), hc₁]; omega
    exact (Configuration.isCupFree_iff.mp hcup)
      ⟨insert c C₁, Configuration.isACup_iff.mpr ⟨hcup_ins, hcard_ins⟩⟩

/-- Balko–Valtr shared-endpoint lemma (strong form): for $n \ge 3$ and a 4-cap, $n$-cup free
configuration `S`, if the ending point `x` of an $(n - 1)$-cup `C₁` is also the starting point of an
$(n - 1)$-cup `C₂`, then `S` contains a strong $(3, n - 1)$-gon. -/
theorem Configuration.hasStrongABGon_of_shared_endpoint {S : Configuration V} {n : ℕ} {x : V}
    {C₁ C₂ : Finset V} (hn : 3 ≤ n) (hcap : S.IsCapFree 4) (hcup : S.IsCupFree n)
    (h₁ : S.IsCupEndingAt x C₁) (hc₁ : C₁.card = n - 1)
    (h₂ : S.IsCupStartingAt x C₂) (hc₂ : C₂.card = n - 1) :
    S.HasStrongABGon 3 (n - 1) := by
  obtain ⟨hcup₁, hne₁, hmax₁⟩ := isCupEndingAt_iff.mp h₁
  obtain ⟨hcup₂, hne₂, hmin₂⟩ := isCupStartingAt_iff.mp h₂
  have h2₁ : 2 ≤ C₁.card := by omega
  have h2₂ : 2 ≤ C₂.card := by omega
  have hend₁ : EndsWithEdge (penultPt C₁ h2₁) x C₁ := hmax₁ ▸ endsWithEdge_penultPt_max' h2₁
  have hstart₂ : StartsWithEdge x (secondPt C₂ h2₂) C₂ := hmin₂ ▸ startsWithEdge_min'_secondPt h2₂
  let s := S.canonicalSlopeLabelingFour hcap
  obtain ⟨ha₁, _, hax, _, _⟩ := endsWithEdge_iff.mp hend₁
  obtain ⟨_, hb₂, hxb, _, _⟩ := startsWithEdge_iff.mp hstart₂
  have he_ab : S.IsEdge (penultPt C₁ h2₁) (secondPt C₂ h2₂) :=
    isEdge_iff.mpr ⟨hcup₁.subset ha₁, hcup₂.subset hb₂, hax.trans hxb⟩
  rcases s.label_eq_one_or_two he_ab with hs1 | hs2
  · exact hasStrongABGon_of_shared_endpoint_of_eq_one s hn hcup h₁ hc₁ hend₁ h₂ hc₂ hstart₂ hs1
  · apply S.op_hasStrongABGon_iff.mp
    exact hasStrongABGon_of_shared_endpoint_of_eq_one s.op hn (S.op_isCupFree_iff.mpr hcup)
      (S.op_isCupEndingAt_finsetOp_iff.mpr h₂) (by rw [card_finsetOp, hc₂])
      (endsWithEdge_finsetOp_iff.mpr hstart₂)
      (S.op_isCupStartingAt_finsetOp_iff.mpr h₁) (by rw [card_finsetOp, hc₁])
      (startsWithEdge_finsetOp_iff.mpr hend₁) ((s.op_apply_eq_one_iff he_ab).mpr hs2)

/-- Balko–Valtr shared-endpoint lemma: for $n \ge 3$ and a 4-cap, $n$-cup free configuration `S`, if
the ending point `x` of an $(n - 1)$-cup `C₁` is also the starting point of an $(n - 1)$-cup `C₂`,
then `S` contains a weak $(3, n - 1)$-gon. -/
theorem Configuration.hasWeakABGon_of_shared_endpoint {S : Configuration V} {n : ℕ} {x : V}
    {C₁ C₂ : Finset V} (hn : 3 ≤ n) (hcap : S.IsCapFree 4) (hcup : S.IsCupFree n)
    (h₁ : S.IsCupEndingAt x C₁) (hc₁ : C₁.card = n - 1)
    (h₂ : S.IsCupStartingAt x C₂) (hc₂ : C₂.card = n - 1) :
    S.HasWeakABGon 3 (n - 1) :=
  (S.hasStrongABGon_of_shared_endpoint hn hcap hcup h₁ hc₁ h₂ hc₂).hasWeakABGon

private lemma hasWeakABGon_of_areInterweaved_isLaced_of_eq_one {S : Configuration V} {n : ℕ}
    {p q r t : V} {C₁ C₂ : Finset V} (s : S.SlopeLabeling 4)
    (hn : 3 ≤ n) (hcup : S.IsCupFree n)
    (hF₁ : S.IsCupFromTo (n - 1) p r C₁) (hF₂ : S.IsCupFromTo (n - 1) q t C₂)
    (hpq : p < q) (hqr : q < r) (hl₁ : S.IsLaced n C₁) (hs_qr : s q r = 1) :
    S.HasWeakABGon 3 (n - 1) := by
  have hp_S : p ∈ S.verts := hF₁.isACup.subset hF₁.left_mem
  have hr_S : r ∈ S.verts := hF₁.isACup.subset hF₁.right_mem
  have hq_S : q ∈ S.verts := hF₂.isACup.subset hF₂.left_mem
  have he_pq : S.IsEdge p q := Configuration.isEdge_iff.mpr ⟨hp_S, hq_S, hpq⟩
  have he_qr : S.IsEdge q r := Configuration.isEdge_iff.mpr ⟨hq_S, hr_S, hqr⟩
  have hs_pq : s p q = 2 := by
    rcases s.label_eq_one_or_two he_pq with hs1 | hs2
    · exfalso
      have hext := s.insert_left_isCupFromTo_of_eq_one he_pq hs1 hF₂
      have hn_eq : n - 1 + 1 = n := by omega
      exact (Configuration.isCupFree_iff.mp hcup) ⟨insert p C₂, (hn_eq ▸ hext).isACup⟩
    · exact hs2
  rcases S.isOrderedCap3_or_isOrderedCup3 hp_S hq_S hr_S hpq hqr with hcap3 | hcup3
  · exact Configuration.hasWeakABGon_iff.mpr
      ⟨{p, q, r}, C₁, Configuration.isWeakABGon_iff.mpr
        ⟨p, r, isCapFromTo_three_of_isOrderedCap3 hcap3, hF₁⟩⟩
  · exfalso
    obtain ⟨Cp, Cr, hCp, hCr, hsum⟩ := (S.isLaced_iff_fromTo hF₁).mp hl₁
    obtain ⟨_, hne_Cp, hmax_Cp⟩ := Configuration.isCupEndingAt_iff.mp hCp
    obtain ⟨_, hne_Cr, hmin_Cr⟩ := Configuration.isCupStartingAt_iff.mp hCr
    obtain ⟨hD₁_end, hD₁_card⟩ := s.insert_right_isCupEndingAt_of_eq_two he_pq hs_pq hCp
    obtain ⟨hD₂_start, hD₂_card⟩ := s.insert_left_isCupStartingAt_of_eq_one he_qr hs_qr hCr
    have hend_D₁ : EndsWithEdge p q (insert q Cp) :=
      hmax_Cp ▸ endsWithEdge_insert_right hne_Cp (hmax_Cp ▸ hpq)
    have hstart_D₂ : StartsWithEdge q r (insert q Cr) :=
      hmin_Cr ▸ startsWithEdge_insert_left hne_Cr (hmin_Cr ▸ hqr)
    have hcup_union : S.IsCup (insert q Cp ∪ insert q Cr) :=
      Configuration.IsCup.union_of_shared_endpoint hD₁_end hD₂_start fun p' r' he₁ hs₂ ↦ by
        obtain ⟨rfl, _⟩ := he₁.unique hend_D₁; obtain ⟨_, rfl⟩ := hs₂.unique hstart_D₂; exact hcup3
    obtain ⟨_, hne_D₁, hmax_D₁⟩ := Configuration.isCupEndingAt_iff.mp hD₁_end
    obtain ⟨_, hne_D₂, hmin_D₂⟩ := Configuration.isCupStartingAt_iff.mp hD₂_start
    have hcard_union : (insert q Cp ∪ insert q Cr).card = n := by
      rw [card_union_of_max'_eq_min' hne_D₁ hmax_D₁ hne_D₂ hmin_D₂, hD₁_card, hD₂_card]; omega
    exact (Configuration.isCupFree_iff.mp hcup)
      ⟨insert q Cp ∪ insert q Cr, Configuration.isACup_iff.mpr ⟨hcup_union, hcard_union⟩⟩

/-- In any 4-cap, $n$-cup free configuration ($n \ge 3$), a pair of interweaved laced $(n - 1)$-cups
forces a weak $(3, n - 1)$-gon. -/
theorem Configuration.hasWeakABGon_of_areInterweaved_isLaced {S : Configuration V} {n : ℕ}
    {C₁ C₂ : Finset V} (hn : 3 ≤ n) (hcap : S.IsCapFree 4) (hcup : S.IsCupFree n)
    (hinter : S.AreInterweaved C₁ C₂) (hl₁ : S.IsLaced n C₁) (hl₂ : S.IsLaced n C₂) :
    S.HasWeakABGon 3 (n - 1) := by
  obtain ⟨_, _, hne₁, hne₂, hpq, hqr_le, hrt⟩ := areInterweaved_iff.mp hinter
  let p := C₁.min' hne₁; let r := C₁.max' hne₁
  let q := C₂.min' hne₂; let t := C₂.max' hne₂
  have hF₁ : S.IsCupFromTo (n - 1) p r C₁ := isCupFromTo_iff.mpr ⟨hl₁.isACup, hne₁, rfl, rfl⟩
  have hF₂ : S.IsCupFromTo (n - 1) q t C₂ := isCupFromTo_iff.mpr ⟨hl₂.isACup, hne₂, rfl, rfl⟩
  rcases eq_or_lt_of_le hqr_le with hqr_eq | hqr
  · have hF₂' : S.IsCupFromTo (n - 1) r t C₂ := isCupFromTo_iff.mpr ⟨hl₂.isACup, hne₂, hqr_eq, rfl⟩
    exact S.hasWeakABGon_of_shared_endpoint hn hcap hcup
      hF₁.isCupEndingAt hF₁.card_eq hF₂'.isCupStartingAt hF₂'.card_eq
  · let s := S.canonicalSlopeLabelingFour hcap
    have he_qr : S.IsEdge q r :=
      isEdge_iff.mpr ⟨hF₂.isACup.subset hF₂.left_mem, hF₁.isACup.subset hF₁.right_mem, hqr⟩
    rcases s.label_eq_one_or_two he_qr with hs1 | hs2
    · exact hasWeakABGon_of_areInterweaved_isLaced_of_eq_one s hn hcup hF₁ hF₂ hpq hqr hl₁ hs1
    · apply S.op_hasWeakABGon_iff.mp
      exact hasWeakABGon_of_areInterweaved_isLaced_of_eq_one s.op hn
        (S.op_isCupFree_iff.mpr hcup)
        (S.op_isCupFromTo_finsetOp_iff.mpr hF₂) (S.op_isCupFromTo_finsetOp_iff.mpr hF₁)
        (OrderDual.toDual_lt_toDual.mpr hrt) (OrderDual.toDual_lt_toDual.mpr hqr)
        (S.isLaced_op_iff.mpr hl₂) ((s.op_apply_eq_one_iff he_qr).mpr hs2)

end GonForcing

/-! ### Flanking $(n - 2)$-cups around an $(n - 1)$-cup force interweaved laced $(n - 1)$-cups -/

section FlankingCups

variable {V : Type*} [LinearOrder V]

private lemma exists_interweaved_laced_of_flanking_cups_of_eq_one {S : Configuration V} {n : ℕ}
    {x y : V} {C Cx Cy : Finset V} (s : S.SlopeLabeling 4) (hn : 4 ≤ n)
    (hC : S.IsCupFromTo (n - 1) x y C)
    (hCx_a : S.IsACup (n - 2) Cx) (hCx : S.IsCupEndingAt x Cx)
    (hCy_a : S.IsACup (n - 2) Cy) (hCy : S.IsCupStartingAt y Cy)
    (hs_xy : s x y = 1) :
    ∃ C₁ C₂ : Finset V, S.AreInterweaved C₁ C₂ ∧ S.IsLaced n C₁ ∧ S.IsLaced n C₂ := by
  obtain ⟨_, hne_C, hmin_C, hmax_C⟩ := Configuration.isCupFromTo_iff.mp hC
  obtain ⟨_, hne_Cx, hmax_Cx⟩ := Configuration.isCupEndingAt_iff.mp hCx
  obtain ⟨_, hne_Cy, hmin_Cy⟩ := Configuration.isCupStartingAt_iff.mp hCy
  let p₀ := Cx.min' hne_Cx
  let q₀ := Cy.max' hne_Cy
  have hCy_ft : S.IsCupFromTo (n - 2) y q₀ Cy :=
    Configuration.isCupFromTo_iff.mpr ⟨hCy_a, hne_Cy, hmin_Cy, rfl⟩
  have hxy : x < y := hC.lt_of_two_le (by omega)
  have hyq₀ : y < q₀ := hCy_ft.lt_of_two_le (by omega)
  have hx_S : x ∈ S.verts := hC.isACup.subset hC.left_mem
  have hy_S : y ∈ S.verts := hC.isACup.subset hC.right_mem
  have hp₀_S : p₀ ∈ S.verts := hCx_a.subset (Cx.min'_mem hne_Cx)
  have hq₀_S : q₀ ∈ S.verts := hCy_a.subset (Cy.max'_mem hne_Cy)
  have he_xy : S.IsEdge x y := Configuration.isEdge_iff.mpr ⟨hx_S, hy_S, hxy⟩
  obtain ⟨a, hend_ax, hP⟩ := Configuration.IsCup.erase_max hCx_a (by omega) hne_Cx
  rw [hmax_Cx] at hend_ax hP
  let P := Cx.erase x
  have hn3 : n - 2 - 1 = n - 3 := by omega
  have hP_ft : S.IsCupFromTo (n - 3) p₀ a P := hn3 ▸ hP
  obtain ⟨ha_Cx, _, hax, _, _⟩ := endsWithEdge_iff.mp hend_ax
  have ha_S : a ∈ S.verts := hCx_a.subset ha_Cx
  have hp₀a : p₀ ≤ a := hP_ft.le
  obtain ⟨b, hstart_xb, hQy⟩ := Configuration.IsCup.erase_min hC.isACup (by omega) hne_C
  rw [hmin_C] at hstart_xb hQy; rw [hmax_C] at hQy
  let Qy := C.erase x
  have hn12 : n - 1 - 1 = n - 2 := by omega
  have hQy_ft : S.IsCupFromTo (n - 2) b y Qy := hn12 ▸ hQy
  obtain ⟨_, hb_C, hxb, _, _⟩ := startsWithEdge_iff.mp hstart_xb
  have hb_S : b ∈ S.verts := hC.isACup.subset hb_C
  have hby : b < y := hQy_ft.lt_of_two_le (by omega)
  have hn1 : n - 2 + 1 = n - 1 := by omega
  have hn2 : n - 3 + 1 = n - 2 := by omega
  have hxyR : S.IsCupFromTo (n - 1) x q₀ (insert x Cy) :=
    hn1 ▸ s.insert_left_isCupFromTo_of_eq_one he_xy hs_xy hCy_ft
  have hl_xyR : S.IsLaced n (insert x Cy) :=
    (S.isLaced_iff_fromTo hxyR).mpr ⟨Cx, {q₀}, hCx, isCupStartingAt_singleton hq₀_S,
      by rw [hCx_a.card_eq, Finset.card_singleton]; omega⟩
  have hl_C : S.IsLaced n C :=
    (S.isLaced_iff_fromTo hC).mpr ⟨{x}, Cy, isCupEndingAt_singleton hx_S, hCy,
      by rw [Finset.card_singleton, hCy_a.card_eq]; omega⟩
  have he_ab : S.IsEdge a b := Configuration.isEdge_iff.mpr ⟨ha_S, hb_S, hax.trans hxb⟩
  rcases s.label_eq_one_or_two he_ab with hs_ab1 | hs_ab2
  · have haQy : S.IsCupFromTo (n - 1) a y (insert a Qy) :=
      hn1 ▸ s.insert_left_isCupFromTo_of_eq_one he_ab hs_ab1 hQy_ft
    have hl_aQy : S.IsLaced n (insert a Qy) :=
      (S.isLaced_iff_fromTo haQy).mpr ⟨{a}, Cy, isCupEndingAt_singleton ha_S, hCy,
        by rw [Finset.card_singleton, hCy_a.card_eq]; omega⟩
    exact ⟨insert a Qy, insert x Cy,
      (S.areInterweaved_iff_fromTo haQy hxyR).mpr ⟨hax, hxy.le, hyq₀⟩, hl_aQy, hl_xyR⟩
  · have hPb : S.IsCupFromTo (n - 2) p₀ b (insert b P) :=
      hn2 ▸ s.insert_right_isCupFromTo_of_eq_two he_ab hs_ab2 hP_ft
    have he_by : S.IsEdge b y := Configuration.isEdge_iff.mpr ⟨hb_S, hy_S, hby⟩
    rcases s.label_eq_one_or_two he_by with hs_by1 | hs_by2
    · have hbyR : S.IsCupFromTo (n - 1) b q₀ (insert b Cy) :=
        hn1 ▸ s.insert_left_isCupFromTo_of_eq_one he_by hs_by1 hCy_ft
      have hl_byR : S.IsLaced n (insert b Cy) :=
        (S.isLaced_iff_fromTo hbyR).mpr
          ⟨insert b P, {q₀}, hPb.isCupEndingAt, isCupStartingAt_singleton hq₀_S,
            by rw [hPb.card_eq, Finset.card_singleton]; omega⟩
      exact ⟨C, insert b Cy,
        (S.areInterweaved_iff_fromTo hC hbyR).mpr ⟨hxb, hby.le, hyq₀⟩, hl_C, hl_byR⟩
    · have hPby : S.IsCupFromTo (n - 1) p₀ y (insert y (insert b P)) :=
        hn1 ▸ s.insert_right_isCupFromTo_of_eq_two he_by hs_by2 hPb
      have hl_Pby : S.IsLaced n (insert y (insert b P)) :=
        (S.isLaced_iff_fromTo hPby).mpr
          ⟨{p₀}, Cy, isCupEndingAt_singleton hp₀_S, hCy,
            by rw [Finset.card_singleton, hCy_a.card_eq]; omega⟩
      exact ⟨insert y (insert b P), insert x Cy,
        (S.areInterweaved_iff_fromTo hPby hxyR).mpr ⟨hp₀a.trans_lt hax, hxy.le, hyq₀⟩,
        hl_Pby, hl_xyR⟩

/-- In any 4-cap free configuration ($n \ge 4$), if `C` is an $(n - 1)$-cup from `x` to `y`, `Cx`
is an $(n - 2)$-cup ending at `x`, and `Cy` is an $(n - 2)$-cup starting at `y`, then `S` contains a
pair of interweaved laced $(n - 1)$-cups (without even requiring $n$-cup freeness). -/
theorem Configuration.exists_interweaved_laced_of_flanking_cups {S : Configuration V} {n : ℕ}
    {x y : V} {C Cx Cy : Finset V} (hn : 4 ≤ n) (hcap : S.IsCapFree 4)
    (hC : S.IsCupFromTo (n - 1) x y C)
    (hCx_a : S.IsACup (n - 2) Cx) (hCx : S.IsCupEndingAt x Cx)
    (hCy_a : S.IsACup (n - 2) Cy) (hCy : S.IsCupStartingAt y Cy) :
    ∃ C₁ C₂ : Finset V, S.AreInterweaved C₁ C₂ ∧ S.IsLaced n C₁ ∧ S.IsLaced n C₂ := by
  let s := S.canonicalSlopeLabelingFour hcap
  have hxy : x < y := hC.lt_of_two_le (by omega)
  have he_xy : S.IsEdge x y :=
    isEdge_iff.mpr ⟨hC.isACup.subset hC.left_mem, hC.isACup.subset hC.right_mem, hxy⟩
  rcases s.label_eq_one_or_two he_xy with hs1 | hs2
  · exact exists_interweaved_laced_of_flanking_cups_of_eq_one s hn hC hCx_a hCx hCy_a hCy hs1
  · exact exists_interweaved_laced_of_op
      (exists_interweaved_laced_of_flanking_cups_of_eq_one s.op hn
        (S.op_isCupFromTo_finsetOp_iff.mpr hC)
        (S.op_isACup_finsetOp_iff.mpr hCy_a) (S.op_isCupEndingAt_finsetOp_iff.mpr hCy)
        (S.op_isACup_finsetOp_iff.mpr hCx_a) (S.op_isCupStartingAt_finsetOp_iff.mpr hCx)
        ((s.op_apply_eq_one_iff he_xy).mpr hs2))

end FlankingCups

/-! ### Endpoint sets $L(S), R(S)$, extremal points $p_S, q_S$, and rows $R_i(S)$ -/

section EndpointsAndRows

variable {V : Type*} [LinearOrder V]

/-- The set $L(S)$ of left (starting) endpoints of all $(n - 1)$-cups in `S`. -/
noncomputable def Configuration.leftEndpoints (S : Configuration V) (n : ℕ) : Finset V := by
  classical exact S.verts.filter fun p ↦ ∃ C, S.IsACup (n - 1) C ∧ S.IsCupStartingAt p C

/-- The set $R(S)$ of right (ending) endpoints of all $(n - 1)$-cups in `S`. -/
noncomputable def Configuration.rightEndpoints (S : Configuration V) (n : ℕ) : Finset V := by
  classical exact S.verts.filter fun q ↦ ∃ C, S.IsACup (n - 1) C ∧ S.IsCupEndingAt q C

@[grind =]
lemma Configuration.mem_leftEndpoints_iff {S : Configuration V} {n : ℕ} {p : V} :
    p ∈ S.leftEndpoints n ↔ ∃ C, S.IsACup (n - 1) C ∧ S.IsCupStartingAt p C := by
  simp only [leftEndpoints, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun ⟨C, hC, hst⟩ ↦ ⟨?_, C, hC, hst⟩⟩
  obtain ⟨hcup, hne, rfl⟩ := isCupStartingAt_iff.mp hst
  exact hcup.subset (C.min'_mem hne)

@[grind =]
lemma Configuration.mem_rightEndpoints_iff {S : Configuration V} {n : ℕ} {q : V} :
    q ∈ S.rightEndpoints n ↔ ∃ C, S.IsACup (n - 1) C ∧ S.IsCupEndingAt q C := by
  simp only [rightEndpoints, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun ⟨C, hC, hend⟩ ↦ ⟨?_, C, hC, hend⟩⟩
  obtain ⟨hcup, hne, rfl⟩ := isCupEndingAt_iff.mp hend
  exact hcup.subset (C.max'_mem hne)

lemma Configuration.leftEndpoints_subset (S : Configuration V) (n : ℕ) :
    S.leftEndpoints n ⊆ S.verts := fun _ hp ↦ by
  simp only [leftEndpoints, Finset.mem_filter] at hp; exact hp.1

lemma Configuration.rightEndpoints_subset (S : Configuration V) (n : ℕ) :
    S.rightEndpoints n ⊆ S.verts := fun _ hq ↦ by
  simp only [rightEndpoints, Finset.mem_filter] at hq; exact hq.1

lemma Configuration.mem_leftEndpoints_iff_fromTo {S : Configuration V} {n : ℕ} {p : V} :
    p ∈ S.leftEndpoints n ↔ ∃ q C, S.IsCupFromTo (n - 1) p q C := by
  rw [mem_leftEndpoints_iff]
  refine ⟨fun ⟨C, hC, hst⟩ ↦ ?_, fun ⟨q, C, hF⟩ ↦ ⟨C, hF.isACup, hF.isCupStartingAt⟩⟩
  obtain ⟨_, hne, hmin⟩ := isCupStartingAt_iff.mp hst
  exact ⟨C.max' hne, C, isCupFromTo_iff.mpr ⟨hC, hne, hmin, rfl⟩⟩

lemma Configuration.mem_rightEndpoints_iff_fromTo {S : Configuration V} {n : ℕ} {q : V} :
    q ∈ S.rightEndpoints n ↔ ∃ p C, S.IsCupFromTo (n - 1) p q C := by
  rw [mem_rightEndpoints_iff]
  refine ⟨fun ⟨C, hC, hend⟩ ↦ ?_, fun ⟨p, C, hF⟩ ↦ ⟨C, hF.isACup, hF.isCupEndingAt⟩⟩
  obtain ⟨_, hne, hmax⟩ := isCupEndingAt_iff.mp hend
  exact ⟨C.min' hne, C, isCupFromTo_iff.mpr ⟨hC, hne, rfl, hmax⟩⟩

private lemma exists_isACup_sub_one_of_le_card {S : Configuration V} {n : ℕ}
    (hn : 3 ≤ n) (hcap : S.IsCapFree 4) (hcard : (n - 1).choose 2 + 1 ≤ S.card) :
    ∃ C : Finset V, S.IsACup (n - 1) C := by
  have hlt : (4 + (n - 1) - 4).choose (4 - 2) < S.card := by
    have h1 : 4 + (n - 1) - 4 = n - 1 := by omega
    rw [h1]; change (n - 1).choose 2 < S.card; omega
  rcases S.exists_isACap_or_isACup_of_choose_lt_card (by decide) (by omega) hlt with h4 | hcup
  · exact ((Configuration.isCapFree_iff.mp hcap) h4).elim
  · exact hcup

/-- In any 4-cap free configuration `S` ($n \ge 3$) of size at least $\binom{n - 1}{2} + 1$, the
set $L(S)$ of left endpoints of $(n - 1)$-cups is nonempty. -/
theorem Configuration.leftEndpoints_nonempty {S : Configuration V} {n : ℕ}
    (hn : 3 ≤ n) (hcap : S.IsCapFree 4) (hcard : (n - 1).choose 2 + 1 ≤ S.card) :
    (S.leftEndpoints n).Nonempty := by
  obtain ⟨C, hC⟩ := exists_isACup_sub_one_of_le_card hn hcap hcard
  have hne := hC.nonempty
  exact ⟨C.min' hne,
    mem_leftEndpoints_iff.mpr ⟨C, hC, isCupStartingAt_iff.mpr ⟨hC.isCup, hne, rfl⟩⟩⟩

/-- In any 4-cap free configuration `S` ($n \ge 3$) of size at least $\binom{n - 1}{2} + 1$, the
set $R(S)$ of right endpoints of $(n - 1)$-cups is nonempty. -/
theorem Configuration.rightEndpoints_nonempty {S : Configuration V} {n : ℕ}
    (hn : 3 ≤ n) (hcap : S.IsCapFree 4) (hcard : (n - 1).choose 2 + 1 ≤ S.card) :
    (S.rightEndpoints n).Nonempty := by
  obtain ⟨C, hC⟩ := exists_isACup_sub_one_of_le_card hn hcap hcard
  have hne := hC.nonempty
  exact ⟨C.max' hne,
    mem_rightEndpoints_iff.mpr ⟨C, hC, isCupEndingAt_iff.mpr ⟨hC.isCup, hne, rfl⟩⟩⟩

/-- The rightmost point $p_S = \max L(S)$ among all left endpoints of $(n - 1)$-cups in `S`. -/
noncomputable def Configuration.pS (S : Configuration V) {n : ℕ}
    (hn : 3 ≤ n) (hcap : S.IsCapFree 4) (hcard : (n - 1).choose 2 + 1 ≤ S.card) : V :=
  (S.leftEndpoints n).max' (S.leftEndpoints_nonempty hn hcap hcard)

/-- The leftmost point $q_S = \min R(S)$ among all right endpoints of $(n - 1)$-cups in `S`. -/
noncomputable def Configuration.qS (S : Configuration V) {n : ℕ}
    (hn : 3 ≤ n) (hcap : S.IsCapFree 4) (hcard : (n - 1).choose 2 + 1 ≤ S.card) : V :=
  (S.rightEndpoints n).min' (S.rightEndpoints_nonempty hn hcap hcard)

lemma Configuration.pS_def (S : Configuration V) {n : ℕ}
    (hn : 3 ≤ n) (hcap : S.IsCapFree 4) (hcard : (n - 1).choose 2 + 1 ≤ S.card) :
    S.pS hn hcap hcard = (S.leftEndpoints n).max' (S.leftEndpoints_nonempty hn hcap hcard) := by rfl
lemma Configuration.qS_def (S : Configuration V) {n : ℕ}
    (hn : 3 ≤ n) (hcap : S.IsCapFree 4) (hcard : (n - 1).choose 2 + 1 ≤ S.card) :
    S.qS hn hcap hcard =
      (S.rightEndpoints n).min' (S.rightEndpoints_nonempty hn hcap hcard) := by rfl
lemma Configuration.pS_mem_leftEndpoints {S : Configuration V} {n : ℕ}
    (hn : 3 ≤ n) (hcap : S.IsCapFree 4) (hcard : (n - 1).choose 2 + 1 ≤ S.card) :
    S.pS hn hcap hcard ∈ S.leftEndpoints n :=
  (S.leftEndpoints n).max'_mem (S.leftEndpoints_nonempty hn hcap hcard)
lemma Configuration.qS_mem_rightEndpoints {S : Configuration V} {n : ℕ}
    (hn : 3 ≤ n) (hcap : S.IsCapFree 4) (hcard : (n - 1).choose 2 + 1 ≤ S.card) :
    S.qS hn hcap hcard ∈ S.rightEndpoints n :=
  (S.rightEndpoints n).min'_mem (S.rightEndpoints_nonempty hn hcap hcard)
lemma Configuration.pS_mem_verts {S : Configuration V} {n : ℕ}
    (hn : 3 ≤ n) (hcap : S.IsCapFree 4) (hcard : (n - 1).choose 2 + 1 ≤ S.card) :
    S.pS hn hcap hcard ∈ S.verts :=
  S.leftEndpoints_subset n (S.pS_mem_leftEndpoints hn hcap hcard)
lemma Configuration.qS_mem_verts {S : Configuration V} {n : ℕ}
    (hn : 3 ≤ n) (hcap : S.IsCapFree 4) (hcard : (n - 1).choose 2 + 1 ≤ S.card) :
    S.qS hn hcap hcard ∈ S.verts :=
  S.rightEndpoints_subset n (S.qS_mem_rightEndpoints hn hcap hcard)
lemma Configuration.le_pS_of_mem_leftEndpoints {S : Configuration V} {n : ℕ}
    (hn : 3 ≤ n) (hcap : S.IsCapFree 4) (hcard : (n - 1).choose 2 + 1 ≤ S.card)
    {p : V} (hp : p ∈ S.leftEndpoints n) : p ≤ S.pS hn hcap hcard :=
  (S.leftEndpoints n).le_max' p hp
lemma Configuration.qS_le_of_mem_rightEndpoints {S : Configuration V} {n : ℕ}
    (hn : 3 ≤ n) (hcap : S.IsCapFree 4) (hcard : (n - 1).choose 2 + 1 ≤ S.card)
    {q : V} (hq : q ∈ S.rightEndpoints n) : S.qS hn hcap hcard ≤ q :=
  (S.rightEndpoints n).min'_le q hq

/-- Mirror reflection swaps $L(S^\mathrm{op})$ with $R(S)$. -/
@[simp] theorem Configuration.op_leftEndpoints (S : Configuration V) (n : ℕ) :
    S.op.leftEndpoints n = finsetOp (S.rightEndpoints n) := by
  ext u
  rw [← OrderDual.toDual_ofDual u, mem_finsetOp_toDual, mem_leftEndpoints_iff,
    mem_rightEndpoints_iff]
  refine ⟨fun ⟨D, hD_a, hD_st⟩ ↦ ?_, fun ⟨C, hC_a, hC_end⟩ ↦
    ⟨finsetOp C, S.op_isACup_finsetOp_iff.mpr hC_a, S.op_isCupStartingAt_finsetOp_iff.mpr hC_end⟩⟩
  let C := D.map OrderDual.ofDual.toEmbedding
  have hDC : finsetOp C = D := finsetOp_map_ofDual D
  rw [← hDC] at hD_a hD_st
  exact ⟨C, S.op_isACup_finsetOp_iff.mp hD_a, S.op_isCupStartingAt_finsetOp_iff.mp hD_st⟩

/-- Mirror reflection swaps $R(S^\mathrm{op})$ with $L(S)$. -/
@[simp] theorem Configuration.op_rightEndpoints (S : Configuration V) (n : ℕ) :
    S.op.rightEndpoints n = finsetOp (S.leftEndpoints n) := by
  apply finsetOp_inj.mp
  rw [finsetOp_finsetOp, ← op_leftEndpoints, op_op]; rfl

/-- Under mirror reflection, $p_{S^\mathrm{op}} = q_S$. -/
@[simp] theorem Configuration.op_pS (S : Configuration V) {n : ℕ}
    (hn : 3 ≤ n) (hcap : S.IsCapFree 4) (hcard : (n - 1).choose 2 + 1 ≤ S.card)
    (hcap_op : S.op.IsCapFree 4) (hcard_op : (n - 1).choose 2 + 1 ≤ S.op.card) :
    S.op.pS hn hcap_op hcard_op = OrderDual.toDual (S.qS hn hcap hcard) := by
  have h_eq := S.op_leftEndpoints n
  have hmax : (S.op.leftEndpoints n).max' (S.op.leftEndpoints_nonempty hn hcap_op hcard_op) =
      (finsetOp (S.rightEndpoints n)).max'
        (h_eq ▸ S.op.leftEndpoints_nonempty hn hcap_op hcard_op) := by congr 1
  rw [pS_def, hmax, max'_finsetOp]; rfl

/-- Under mirror reflection, $q_{S^\mathrm{op}} = p_S$. -/
@[simp] theorem Configuration.op_qS (S : Configuration V) {n : ℕ}
    (hn : 3 ≤ n) (hcap : S.IsCapFree 4) (hcard : (n - 1).choose 2 + 1 ≤ S.card)
    (hcap_op : S.op.IsCapFree 4) (hcard_op : (n - 1).choose 2 + 1 ≤ S.op.card) :
    S.op.qS hn hcap_op hcard_op = OrderDual.toDual (S.pS hn hcap hcard) := by
  have h_eq := S.op_rightEndpoints n
  have hmin : (S.op.rightEndpoints n).min' (S.op.rightEndpoints_nonempty hn hcap_op hcard_op) =
      (finsetOp (S.leftEndpoints n)).min'
        (h_eq ▸ S.op.rightEndpoints_nonempty hn hcap_op hcard_op) := by congr 1
  rw [qS_def, hmin, min'_finsetOp]; rfl

/-- In any 4-cap, $n$-cup free configuration ($n \ge 3$), every left endpoint of an $(n - 1)$-cup
is less than or equal to every right endpoint of an $(n - 1)$-cup. -/
theorem Configuration.le_of_mem_leftEndpoints_of_mem_rightEndpoints {S : Configuration V} {n : ℕ}
    (hcap : S.IsCapFree 4) (hcup : S.IsCupFree n)
    {p q : V} (hp : p ∈ S.leftEndpoints n) (hq : q ∈ S.rightEndpoints n) : p ≤ q := by
  by_contra hlt; push Not at hlt
  have hp_S : p ∈ S.verts := S.leftEndpoints_subset n hp
  have hq_S : q ∈ S.verts := S.rightEndpoints_subset n hq
  obtain ⟨Cp, hCp_a, hCp_st⟩ := mem_leftEndpoints_iff.mp hp
  obtain ⟨Cq, hCq_a, hCq_end⟩ := mem_rightEndpoints_iff.mp hq
  have hn1 : 1 ≤ n - 1 := hCp_a.pos
  let s := S.canonicalSlopeLabelingFour hcap
  have he_qp : S.IsEdge q p := isEdge_iff.mpr ⟨hq_S, hp_S, hlt⟩
  rcases s.label_eq_one_or_two he_qp with hs1 | hs2
  · obtain ⟨h_ins, hcard_ins⟩ := s.insert_left_isCupStartingAt_of_eq_one he_qp hs1 hCp_st
    rw [hCp_a.card_eq] at hcard_ins
    exact (isCupFree_iff.mp hcup)
      ⟨insert q Cp, isACup_iff.mpr ⟨(isCupStartingAt_iff.mp h_ins).1, by omega⟩⟩
  · obtain ⟨h_ins, hcard_ins⟩ := s.insert_right_isCupEndingAt_of_eq_two he_qp hs2 hCq_end
    rw [hCq_a.card_eq] at hcard_ins
    exact (isCupFree_iff.mp hcup)
      ⟨insert p Cq, isACup_iff.mpr ⟨(isCupEndingAt_iff.mp h_ins).1, by omega⟩⟩

/-- Separation of $L(S)$ and $R(S)$: in any 4-cap, $n$-cup free configuration ($n \ge 3$) of size
at least $\binom{n - 1}{2} + 1$, we have $p_S \le q_S$. -/
theorem Configuration.pS_le_qS {S : Configuration V} {n : ℕ}
    (hn : 3 ≤ n) (hcap : S.IsCapFree 4) (hcup : S.IsCupFree n)
    (hcard : (n - 1).choose 2 + 1 ≤ S.card) :
    S.pS hn hcap hcard ≤ S.qS hn hcap hcard :=
  S.le_of_mem_leftEndpoints_of_mem_rightEndpoints hcap hcup
    (S.pS_mem_leftEndpoints hn hcap hcard) (S.qS_mem_rightEndpoints hn hcap hcard)

/-- For $n \ge 4$, if a 4-cap, $n$-cup free configuration `S` of size at least
$\binom{n - 1}{2} + 1$ admits an $(n - 2)$-cup ending at $p_S$ and an $(n - 2)$-cup starting at
$q_S$, then `S` contains a pair of interweaved laced $(n - 1)$-cups. -/
theorem Configuration.exists_interweaved_laced_of_pS_qS {S : Configuration V} {n : ℕ}
    {Cp Cq : Finset V} (hn : 4 ≤ n) (hcap : S.IsCapFree 4) (hcup : S.IsCupFree n)
    (hcard : (n - 1).choose 2 + 1 ≤ S.card)
    (hCp_a : S.IsACup (n - 2) Cp) (hCp : S.IsCupEndingAt (S.pS (by omega) hcap hcard) Cp)
    (hCq_a : S.IsACup (n - 2) Cq) (hCq : S.IsCupStartingAt (S.qS (by omega) hcap hcard) Cq) :
    ∃ C₁ C₂ : Finset V, S.AreInterweaved C₁ C₂ ∧ S.IsLaced n C₁ ∧ S.IsLaced n C₂ := by
  have hn3 : 3 ≤ n := by omega
  let p := S.pS hn3 hcap hcard
  let q := S.qS hn3 hcap hcard
  obtain ⟨p', Cl, hCl⟩ := mem_rightEndpoints_iff_fromTo.mp (S.qS_mem_rightEndpoints hn3 hcap hcard)
  obtain ⟨q', Cr, hCr⟩ := mem_leftEndpoints_iff_fromTo.mp (S.pS_mem_leftEndpoints hn3 hcap hcard)
  have hp'_le : p' ≤ p := S.le_pS_of_mem_leftEndpoints hn3 hcap hcard
    (mem_leftEndpoints_iff_fromTo.mpr ⟨q, Cl, hCl⟩)
  have hq_le : q ≤ q' := S.qS_le_of_mem_rightEndpoints hn3 hcap hcard
    (mem_rightEndpoints_iff_fromTo.mpr ⟨p, Cr, hCr⟩)
  have hpq : p ≤ q := S.pS_le_qS hn3 hcap hcup hcard
  rcases eq_or_lt_of_le hp'_le with hp'_eq | hp'_lt
  · exact S.exists_interweaved_laced_of_flanking_cups hn hcap (hp'_eq ▸ hCl) hCp_a hCp hCq_a hCq
  · rcases eq_or_lt_of_le hq_le with hq_eq | hq_lt
    · exact S.exists_interweaved_laced_of_flanking_cups hn hcap (hq_eq.symm ▸ hCr)
        hCp_a hCp hCq_a hCq
    · have hl_Cl : S.IsLaced n Cl := (S.isLaced_iff_fromTo hCl).mpr
        ⟨{p'}, Cq, isCupEndingAt_singleton (hCl.isACup.subset hCl.left_mem), hCq,
          by rw [Finset.card_singleton, hCq_a.card_eq]; omega⟩
      have hl_Cr : S.IsLaced n Cr := (S.isLaced_iff_fromTo hCr).mpr
        ⟨Cp, {q'}, hCp, isCupStartingAt_singleton (hCr.isACup.subset hCr.right_mem),
          by rw [hCp_a.card_eq, Finset.card_singleton]; omega⟩
      exact ⟨Cl, Cr, (S.areInterweaved_iff_fromTo hCl hCr).mpr ⟨hp'_lt, hpq, hq_lt⟩, hl_Cl, hl_Cr⟩

/-- Counterexample showing that $n \ge 4$ is required in
`Configuration.exists_interweaved_laced_of_pS_qS`: at $n = 3$, the 2-vertex configuration on
`Fin 2` has size $2 = \binom{3 - 1}{2} + 1$, is 4-cap and 3-cup free, and admits 1-cups ending at
$p_S$ and starting at $q_S$, yet contains no pair of interweaved cups. -/
theorem exists_counterexample_lem_david_three :
    ∃ (S : Configuration (Fin 2)) (hn : 3 ≤ 3) (hcap : S.IsCapFree 4)
      (hcard : (3 - 1).choose 2 + 1 ≤ S.card),
      S.card = (3 - 1).choose 2 + 1 ∧ S.IsCupFree 3 ∧
      (∃ Cp, S.IsACup (3 - 2) Cp ∧ S.IsCupEndingAt (S.pS hn hcap hcard) Cp) ∧
      (∃ Cq, S.IsACup (3 - 2) Cq ∧ S.IsCupStartingAt (S.qS hn hcap hcard) Cq) ∧
      ¬ ∃ C₁ C₂, S.AreInterweaved C₁ C₂ := by
  let S : Configuration (Fin 2) := ⟨Finset.univ, fun _ ↦ False, fun _ hf ↦ hf.elim⟩
  have hn : 3 ≤ 3 := le_rfl
  have hcap : S.IsCapFree 4 := by
    rw [Configuration.isCapFree_iff]; rintro ⟨C, hC⟩
    have hc := Finset.card_le_univ C; rw [Fintype.card_fin, hC.card_eq] at hc; omega
  have hcup : S.IsCupFree 3 := by
    rw [Configuration.isCupFree_iff]; rintro ⟨C, hC⟩
    have hc := Finset.card_le_univ C; rw [Fintype.card_fin, hC.card_eq] at hc; omega
  have hcard_eq : S.card = (3 - 1).choose 2 + 1 := by
    rw [Configuration.card_def, Finset.card_univ, Fintype.card_fin]; decide
  have hcard : (3 - 1).choose 2 + 1 ≤ S.card := hcard_eq.symm.le
  refine ⟨S, hn, hcap, hcard, hcard_eq, hcup,
    ⟨{S.pS hn hcap hcard}, S.isACup_one_singleton (S.pS_mem_verts hn hcap hcard),
      isCupEndingAt_singleton (S.pS_mem_verts hn hcap hcard)⟩,
    ⟨{S.qS hn hcap hcard}, S.isACup_one_singleton (S.qS_mem_verts hn hcap hcard),
      isCupStartingAt_singleton (S.qS_mem_verts hn hcap hcard)⟩, ?_⟩
  rintro ⟨C₁, C₂, hinter⟩
  obtain ⟨_, _, hne₁, hne₂, hlt₁, hle, hlt₂⟩ := Configuration.areInterweaved_iff.mp hinter
  have hlt₃ : C₂.min' hne₂ < C₂.max' hne₂ := hle.trans_lt hlt₂
  have := (C₁.min' hne₁).isLt; have := (C₂.min' hne₂).isLt; have := (C₂.max' hne₂).isLt
  change (C₁.min' hne₁ : ℕ) < (C₂.min' hne₂ : ℕ) at hlt₁
  change (C₂.min' hne₂ : ℕ) < (C₂.max' hne₂ : ℕ) at hlt₃; omega

/-- The $i$-th row $R_i(S) = \{p \in S : \beta(p) = i\}$ of the $(\alpha, \beta)$-plane of `S` from
the bottom. -/
noncomputable def SlopeLabeling.row {S : Configuration V} (s : S.SlopeLabeling 4) (i : ℕ) :
    Finset V :=
  S.verts.filter fun p ↦ s.beta p = i

lemma SlopeLabeling.row_def {S : Configuration V} (s : S.SlopeLabeling 4) (i : ℕ) :
    s.row i = S.verts.filter fun p ↦ s.beta p = i := by rfl

@[simp, grind =]
lemma SlopeLabeling.mem_row_iff {S : Configuration V} {s : S.SlopeLabeling 4} {i : ℕ} {p : V} :
    p ∈ s.row i ↔ p ∈ S.verts ∧ s.beta p = i := Finset.mem_filter

lemma SlopeLabeling.row_subset {S : Configuration V} (s : S.SlopeLabeling 4) (i : ℕ) :
    s.row i ⊆ S.verts := Finset.filter_subset _ _

/-- In any $n$-cup free configuration ($n \ge 2$) with 4-cap free slope labeling `s`, the top row
$R_{n - 1}(S)$ coincides with the right-endpoint set $R(S)$ of $(n - 1)$-cups. -/
theorem SlopeLabeling.row_pred_eq_rightEndpoints {S : Configuration V} (s : S.SlopeLabeling 4)
    {n : ℕ} (hn : 2 ≤ n) (hcup : S.IsCupFree n) :
    s.row (n - 1) = S.rightEndpoints n := by
  ext q; rw [mem_row_iff, Configuration.mem_rightEndpoints_iff]
  constructor
  · rintro ⟨hq, hbeta⟩
    obtain ⟨C, hC_a, hC_end⟩ := s.exists_isACup_beta_endingAt hq
    exact ⟨C, hbeta ▸ hC_a, hC_end⟩
  · rintro ⟨C, hC_a, hC_end⟩
    obtain ⟨hC_cup, hne, rfl⟩ := Configuration.isCupEndingAt_iff.mp hC_end
    have hq_S : C.max' hne ∈ S.verts := hC_cup.subset (C.max'_mem hne)
    have hge := s.card_le_beta_of_isCupEndingAt hC_end; rw [hC_a.card_eq] at hge
    have hle := s.beta_le_sub_one hn hcup (C.max' hne)
    exact ⟨hq_S, by omega⟩

/-- In any 4-cap, $n$-cup free configuration `S` ($n \ge 3$) of size at least
$\binom{n - 1}{2} + 1$, every row $R_i(S)$ ($1 \le i \le n - 1$) is nonempty. -/
theorem SlopeLabeling.row_nonempty {S : Configuration V} (s : S.SlopeLabeling 4) {n i : ℕ}
    (hn : 3 ≤ n) (hcap : S.IsCapFree 4) (hcup : S.IsCupFree n)
    (hcard : (n - 1).choose 2 + 1 ≤ S.card) (hi1 : 1 ≤ i) (hin : i ≤ n - 1) :
    (s.row i).Nonempty := by
  have htop : (s.row (n - 1)).Nonempty := by
    rw [s.row_pred_eq_rightEndpoints (by omega) hcup]
    exact S.rightEndpoints_nonempty hn hcap hcard
  rcases eq_or_lt_of_le hin with rfl | hilt
  · exact htop
  · let rowGe : ℕ → Finset V := fun j ↦ S.verts.filter fun p ↦ j ≤ s.beta p
    have hge_ne : ∀ {j : ℕ}, j ≤ n - 1 → (rowGe j).Nonempty := fun {j} hj ↦ by
      obtain ⟨q, hq⟩ := htop; rw [mem_row_iff] at hq
      exact ⟨q, Finset.mem_filter.mpr ⟨hq.1, by omega⟩⟩
    have hne_i : (rowGe i).Nonempty := hge_ne (by omega)
    have hne_s : (rowGe (i + 1)).Nonempty := hge_ne (by omega)
    let x_i := (rowGe i).min' hne_i
    let x_s := (rowGe (i + 1)).min' hne_s
    obtain ⟨hxs_S, hxs_ge⟩ := Finset.mem_filter.mp ((rowGe (i + 1)).min'_mem hne_s)
    obtain ⟨D, hD_a, hD_end⟩ := s.exists_isACup_beta_endingAt hxs_S
    obtain ⟨C', _, hC'_a, hC'_end, _⟩ :=
      Configuration.IsCup.exists_suffix_of_le (k := i + 1) hD_end (by omega)
        (by rw [hD_a.card_eq]; omega)
    obtain ⟨_, hne_C', hmax_C'⟩ := Configuration.isCupEndingAt_iff.mp hC'_end
    obtain ⟨y, hend_y, hCy⟩ := Configuration.IsCup.erase_max hC'_a (by omega) hne_C'
    rw [hmax_C'] at hend_y hCy
    have hy_lt : y < x_s := (endsWithEdge_iff.mp hend_y).2.2.1
    have hy_S : y ∈ S.verts := hCy.isACup.subset hCy.right_mem
    have hy_ge : i ≤ s.beta y := by
      have hle := s.card_le_beta_of_isCupEndingAt hCy.isCupEndingAt
      rw [hCy.card_eq] at hle; omega
    have hxi_lt_xs : x_i < x_s :=
      ((rowGe i).min'_le y (Finset.mem_filter.mpr ⟨hy_S, hy_ge⟩)).trans_lt hy_lt
    obtain ⟨hxi_S, hxi_ge⟩ := Finset.mem_filter.mp ((rowGe i).min'_mem hne_i)
    change i ≤ s.beta x_i at hxi_ge
    have hxi_lt_beta : ¬ i + 1 ≤ s.beta x_i := fun hge ↦
      lt_irrefl x_s (lt_of_le_of_lt
        ((rowGe (i + 1)).min'_le x_i (Finset.mem_filter.mpr ⟨hxi_S, hge⟩)) hxi_lt_xs)
    exact ⟨x_i, mem_row_iff.mpr ⟨hxi_S, by omega⟩⟩

end EndpointsAndRows

/-! ### Row-minimum deletion $S' = S \setminus \Delta$, inductive proof, and main theorem -/

section MainInductionAndTheorem

universe u

private structure RowMinDeletion {V : Type u} [LinearOrder V] (S : Configuration V)
    (s : S.SlopeLabeling 4) (n : ℕ) where
  rowMin : ℕ → V
  delta : Finset V
  subConfig : Configuration V
  rowMin_mem_row : ∀ ⦃i : ℕ⦄, 1 ≤ i → i ≤ n - 1 → rowMin i ∈ s.row i
  subConfig_verts : subConfig.verts = S.verts \ delta
  subConfig_card : subConfig.card = S.card - (n - 2)
  subConfig_isCapFree : subConfig.IsCapFree 4
  subConfig_isCupFree : subConfig.IsCupFree (n - 1)
  extend_cup : ∀ {p r : V} {C : Finset V},
    subConfig.IsCupFromTo (n - 2) p r C →
    1 ≤ s.beta p ∧ s.beta p ≤ n - 2 ∧
    rowMin (s.beta p) < p ∧
    s.alpha (rowMin (s.beta p)) = 1 ∧
    s.alpha p = 2 ∧
    S.IsCupFromTo (n - 1) (rowMin (s.beta p)) r (insert (rowMin (s.beta p)) C) ∧
    (subConfig.IsLaced (n - 1) C → S.IsLaced n (insert (rowMin (s.beta p)) C))

private lemma buildRowMinDeletion {V : Type u} [LinearOrder V] {S : Configuration V} {n : ℕ}
    (hn : 4 ≤ n) (hcap : S.IsCapFree 4) (hcup : S.IsCupFree n)
    (hcard : (n - 1).choose 2 + 1 ≤ S.card)
    (hqS : ¬ ∃ C, S.IsACup (n - 2) C ∧ S.IsCupStartingAt (S.qS (by omega) hcap hcard) C) :
    Nonempty (RowMinDeletion S (S.canonicalSlopeLabelingFour hcap) n) := by
  have hn3 : 3 ≤ n := by omega
  let q_S := S.qS hn3 hcap hcard
  let s := S.canonicalSlopeLabelingFour hcap
  let x : ℕ → V := fun i ↦ if h : (s.row i).Nonempty then (s.row i).min' h else q_S
  have hx_mem : ∀ ⦃i : ℕ⦄, 1 ≤ i → i ≤ n - 1 → x i ∈ s.row i := fun {i} hi1 hin ↦ by
    have hne := s.row_nonempty hn3 hcap hcup hcard hi1 hin
    dsimp [x]; split_ifs; exact (s.row i).min'_mem hne
  have hx_le : ∀ ⦃i : ℕ⦄ {p : V}, 1 ≤ i → i ≤ n - 1 → p ∈ s.row i → x i ≤ p :=
    fun {i} {p} hi1 hin hp ↦ by
      have hne := s.row_nonempty hn3 hcap hcup hcard hi1 hin
      dsimp [x]; split_ifs; exact (s.row i).min'_le p hp
  let Δ : Finset V := (Finset.Icc 1 (n - 2)).image x
  have hmem_Δ : ∀ {v : V}, v ∈ Δ ↔ ∃ i, (1 ≤ i ∧ i ≤ n - 2) ∧ x i = v := fun {v} ↦ by
    simp only [Δ, Finset.mem_image, Finset.mem_Icc]
  have hΔ_sub : Δ ⊆ S.verts := fun v hv ↦ by
    obtain ⟨i, ⟨hi1, _⟩, rfl⟩ := hmem_Δ.mp hv
    exact (s.mem_row_iff.mp (hx_mem hi1 (by omega))).1
  have hΔ_card : Δ.card = n - 2 := by
    have hinj : Set.InjOn x (Finset.Icc 1 (n - 2) : Set ℕ) := fun i₁ hi₁ i₂ hi₂ heq ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hi₁ hi₂
      have hb₁ := (s.mem_row_iff.mp (hx_mem hi₁.1 (by omega))).2
      have hb₂ := (s.mem_row_iff.mp (hx_mem hi₂.1 (by omega))).2
      rw [heq] at hb₁; exact hb₁.symm.trans hb₂
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
  let S' := S.restrict (S.verts \ Δ)
  have hS'_verts : S'.verts = S.verts \ Δ := S.restrict_verts_of_subset Finset.sdiff_subset
  have hS'_card : S'.card = S.card - (n - 2) := by
    rw [S.restrict_card_of_subset Finset.sdiff_subset, Finset.card_sdiff_of_subset hΔ_sub,
      hΔ_card, S.card_def]
  have hrow_left : ∀ {w : V}, w ∈ S.verts → w ∉ Δ → w < q_S →
      1 ≤ s.beta w ∧ s.beta w ≤ n - 2 ∧ x (s.beta w) < w ∧ s (x (s.beta w)) w = 1 := by
    intro w hw_S hw_not_Δ hw_lt
    have hw_not_top : w ∉ s.row (n - 1) := by
      rw [s.row_pred_eq_rightEndpoints (by omega) hcup]; intro hm
      exact lt_irrefl w (hw_lt.trans_le (S.qS_le_of_mem_rightEndpoints hn3 hcap hcard hm))
    have hk1 : 1 ≤ s.beta w := (s.one_le_alpha w).trans (s.alpha_le_beta w)
    have hk_le_pred : s.beta w ≤ n - 1 := s.beta_le_sub_one (by omega) hcup w
    have hk_ne_pred : s.beta w ≠ n - 1 := fun heq ↦ hw_not_top (s.mem_row_iff.mpr ⟨hw_S, heq⟩)
    have hk2 : s.beta w ≤ n - 2 := by omega
    have hxw_ne : x (s.beta w) ≠ w :=
      fun heq ↦ hw_not_Δ (heq ▸ hmem_Δ.mpr ⟨s.beta w, ⟨hk1, hk2⟩, rfl⟩)
    have hxw_lt : x (s.beta w) < w :=
      lt_of_le_of_ne (hx_le hk1 (by omega) (s.mem_row_iff.mpr ⟨hw_S, rfl⟩)) hxw_ne
    obtain ⟨hxw_S, hxw_beta⟩ := s.mem_row_iff.mp (hx_mem hk1 (by omega))
    exact ⟨hk1, hk2, hxw_lt, s.label_eq_one_of_beta_eq hxw_S hw_S hxw_lt hxw_beta⟩
  have hstar : ∀ {p : V} {C : Finset V},
      S'.IsACup (n - 2) C → S'.IsCupStartingAt p C →
      p < q_S ∧ 1 ≤ s.beta p ∧ s.beta p ≤ n - 2 ∧ x (s.beta p) < p ∧
      s (x (s.beta p)) p = 1 ∧ s.alpha (x (s.beta p)) = 1 ∧ s.alpha p = 2 := by
    intro p C hC'_a hC'_st
    obtain ⟨hC_sub, hC_a⟩ := S.restrict_isACup_iff.mp hC'_a
    obtain ⟨_, hC_st⟩ := S.restrict_isCupStartingAt_iff.mp hC'_st
    obtain ⟨_, hne_C, hmin_C⟩ := Configuration.isCupStartingAt_iff.mp hC_st
    obtain ⟨hp_S, hp_not_Δ⟩ := Finset.mem_sdiff.mp (hC_sub (hmin_C ▸ C.min'_mem hne_C))
    have hp_lt_qS : p < q_S := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with h_eq | hgt
      · have hq_eq : S.qS (by omega) hcap hcard = p := h_eq
        exact hqS ⟨C, hC_a, hq_eq.symm ▸ hC_st⟩
      · have he_qp : S.IsEdge q_S p :=
          Configuration.isEdge_iff.mpr ⟨S.qS_mem_verts hn3 hcap hcard, hp_S, hgt⟩
        rcases s.label_eq_one_or_two he_qp with hs1 | hs2
        · obtain ⟨h_ins, hcard_ins⟩ := s.insert_left_isCupStartingAt_of_eq_one he_qp hs1 hC_st
          rw [hC_a.card_eq] at hcard_ins
          obtain ⟨C₀, _, hC₀_a, hC₀_st, _⟩ :=
            Configuration.IsCup.exists_prefix_of_le (k := n - 2) h_ins (by omega) (by omega)
          exact hqS ⟨C₀, hC₀_a, hC₀_st⟩
        · obtain ⟨D, hD_a, hD_end⟩ :=
            Configuration.mem_rightEndpoints_iff.mp (S.qS_mem_rightEndpoints hn3 hcap hcard)
          obtain ⟨h_ins, hcard_ins⟩ := s.insert_right_isCupEndingAt_of_eq_two he_qp hs2 hD_end
          rw [hD_a.card_eq] at hcard_ins
          exact (Configuration.isCupFree_iff.mp hcup) ⟨insert p D,
            Configuration.isACup_iff.mpr ⟨(Configuration.isCupEndingAt_iff.mp h_ins).1, by omega⟩⟩
    obtain ⟨hi_ge1, hi_le, hxi_lt_p, hs_xip⟩ := hrow_left hp_S hp_not_Δ hp_lt_qS
    let i := s.beta p
    obtain ⟨hxi_S, _⟩ := s.mem_row_iff.mp (hx_mem hi_ge1 (by omega))
    have he_xip : S.IsEdge (x i) p := Configuration.isEdge_iff.mpr ⟨hxi_S, hp_S, hxi_lt_p⟩
    obtain ⟨h_ins_xi, hcard_ins_xi⟩ := s.insert_left_isCupStartingAt_of_eq_one he_xip hs_xip hC_st
    rw [hC_a.card_eq] at hcard_ins_xi
    have hα_xi : s.alpha (x i) = 1 := by
      have h1 := s.one_le_alpha (x i)
      by_contra hne
      obtain ⟨u, he_u, hs_u⟩ := s.exists_isEdge_label_one_of_two_le_alpha (p := x i) (by omega)
      obtain ⟨h_ins_u, hcard_u⟩ := s.insert_left_isCupStartingAt_of_eq_one he_u hs_u h_ins_xi
      exact (Configuration.isCupFree_iff.mp hcup) ⟨insert u (insert (x i) C),
        Configuration.isACup_iff.mpr ⟨(Configuration.isCupStartingAt_iff.mp h_ins_u).1, by omega⟩⟩
    have hα_p : s.alpha p = 2 := by
      have hlt_α := s.alphaCoord_lt_of_isEdge he_xip
      rw [hs_xip, ← s.alpha_def, ← s.alpha_def, hα_xi] at hlt_α
      by_contra hne2
      obtain ⟨D, q, hD_a, hD_end, hend_qp, hs_qp⟩ :=
        s.exists_isACup_alpha_label_one (p := p) (by omega)
      have hcup_DC : S.IsCup (D ∪ C) :=
        s.union_isCup_of_endsWithEdge_eq_one hD_end hend_qp hs_qp hC_st
      obtain ⟨_, hne_D, hmax_D⟩ := Configuration.isCupEndingAt_iff.mp hD_end
      have hcard_DC : n ≤ (D ∪ C).card := by
        rw [card_union_of_max'_eq_min' hne_D hmax_D hne_C hmin_C, hD_a.card_eq, hC_a.card_eq]; omega
      have hlt_n := (Configuration.isACup_iff.mpr ⟨hcup_DC, rfl⟩).lt_of_isCupFree (by omega) hcup
      omega
    exact ⟨hp_lt_qS, hi_ge1, hi_le, hxi_lt_p, hs_xip, hα_xi, hα_p⟩
  have hS'_cup : S'.IsCupFree (n - 1) := by
    rw [Configuration.isCupFree_iff]; rintro ⟨C₀, hC₀_a⟩
    have hne₀ := hC₀_a.nonempty
    let p := C₀.min' hne₀
    have hC₀_st : S'.IsCupStartingAt p C₀ :=
      Configuration.isCupStartingAt_iff.mpr ⟨hC₀_a.isCup, hne₀, rfl⟩
    obtain ⟨C₁, _, hC₁_a, hC₁_st, _⟩ :=
      Configuration.IsCup.exists_prefix_of_le (k := n - 2) hC₀_st (by omega)
        (by rw [hC₀_a.card_eq]; omega)
    obtain ⟨_, hi1, _, hxi_lt, hs_xip, _, _⟩ := hstar hC₁_a hC₁_st
    obtain ⟨hxi_S, _⟩ := s.mem_row_iff.mp (hx_mem hi1 (by omega))
    obtain ⟨_, hC₀_S_a⟩ := S.restrict_isACup_iff.mp hC₀_a
    obtain ⟨_, hC₀_S_st⟩ := S.restrict_isCupStartingAt_iff.mp hC₀_st
    have he_xip : S.IsEdge (x (s.beta p)) p :=
      Configuration.isEdge_iff.mpr ⟨hxi_S, hC₀_S_a.subset (C₀.min'_mem hne₀), hxi_lt⟩
    obtain ⟨h_ins, hcard_ins⟩ := s.insert_left_isCupStartingAt_of_eq_one he_xip hs_xip hC₀_S_st
    rw [hC₀_S_a.card_eq] at hcard_ins
    exact (Configuration.isCupFree_iff.mp hcup) ⟨insert (x (s.beta p)) C₀,
      Configuration.isACup_iff.mpr ⟨(Configuration.isCupStartingAt_iff.mp h_ins).1, by omega⟩⟩
  refine ⟨⟨x, Δ, S', hx_mem, hS'_verts, hS'_card, hcap.restrict (S.verts \ Δ), hS'_cup, ?_⟩⟩
  intro p r C hF'
  obtain ⟨hp_lt_qS, hi1, hi2, hxi_lt, hs_xip, hα_xi, hα_p⟩ := hstar hF'.isACup hF'.isCupStartingAt
  obtain ⟨_, hF_S⟩ := S.restrict_isCupFromTo_iff.mp hF'
  obtain ⟨hxi_S, hxi_beta⟩ := s.mem_row_iff.mp (hx_mem hi1 (by omega))
  have he_xip : S.IsEdge (x (s.beta p)) p :=
    Configuration.isEdge_iff.mpr ⟨hxi_S, hF_S.isACup.subset hF_S.left_mem, hxi_lt⟩
  have hn1 : n - 2 + 1 = n - 1 := by omega
  have hD : S.IsCupFromTo (n - 1) (x (s.beta p)) r (insert (x (s.beta p)) C) :=
    hn1 ▸ s.insert_left_isCupFromTo_of_eq_one he_xip hs_xip hF_S
  refine ⟨hi1, hi2, hxi_lt, hα_xi, hα_p, hD, fun hl' ↦ ?_⟩
  obtain ⟨Cp, Cr, hCp', hCr', hsum⟩ := (S'.isLaced_iff_fromTo hF').mp hl'
  change Cp.card + Cr.card = n - 1 - 1 at hsum
  obtain ⟨hCp_sub, hCp_S⟩ := S.restrict_isCupEndingAt_iff.mp hCp'
  obtain ⟨_, hCr_S⟩ := S.restrict_isCupStartingAt_iff.mp hCr'
  obtain ⟨hCp_cup, hne_Cp, hmax_Cp⟩ := Configuration.isCupEndingAt_iff.mp hCp_S
  let z := Cp.min' hne_Cp
  obtain ⟨hz_S, hz_not_Δ⟩ : z ∈ S.verts ∧ z ∉ Δ :=
    Finset.mem_sdiff.mp (hCp_sub (Cp.min'_mem hne_Cp))
  have hz_lt_qS : z < q_S := (hmax_Cp ▸ Finset.min'_le_max' Cp hne_Cp).trans_lt hp_lt_qS
  obtain ⟨hj1, _, hxj_lt_z, hs_xjz⟩ := hrow_left hz_S hz_not_Δ hz_lt_qS
  obtain ⟨hxj_S, _⟩ := s.mem_row_iff.mp (hx_mem hj1 (by omega))
  have he_xjz : S.IsEdge (x (s.beta z)) z := Configuration.isEdge_iff.mpr ⟨hxj_S, hz_S, hxj_lt_z⟩
  have hCp_ext_cup : S.IsCup (insert (x (s.beta z)) Cp) :=
    s.insert_left_isCup_of_eq_one he_xjz hs_xjz
      (Configuration.isCupStartingAt_iff.mpr ⟨hCp_cup, hne_Cp, rfl⟩)
  have hne_ext : (insert (x (s.beta z)) Cp).Nonempty := Finset.insert_nonempty _ _
  have hCp_ext_end : S.IsCupEndingAt p (insert (x (s.beta z)) Cp) :=
    Configuration.isCupEndingAt_iff.mpr
      ⟨hCp_ext_cup, hne_ext, (max'_insert_of_lt_min' hne_Cp hxj_lt_z hne_ext).trans hmax_Cp⟩
  have hcard_ext_le : Cp.card + 1 ≤ s.beta p := by
    have hle := s.card_le_beta_of_isCupEndingAt hCp_ext_end
    rwa [card_insert_of_lt_min' hne_Cp hxj_lt_z] at hle
  obtain ⟨Cxi, hCxi_a, hCxi_end⟩ := s.exists_isACup_beta_endingAt hxi_S
  refine (S.isLaced_iff_exists_ge_fromTo hn3 hD).mpr ⟨Cxi, Cr, hCxi_end, hCr_S, ?_⟩
  rw [hCxi_a.card_eq, hxi_beta]; omega

private lemma exists_interweaved_laced_step_of_not_startingAt_qS
    {V : Type u} [LinearOrder V] {S : Configuration V} {n : ℕ}
    (hn : 4 ≤ n) (hcap : S.IsCapFree 4) (hcup : S.IsCupFree n)
    (hcard : S.card = (n - 1).choose 2 + 2)
    (hqS : ¬ ∃ C, S.IsACup (n - 2) C ∧
      S.IsCupStartingAt (S.qS (n := n) (by omega) hcap (by omega)) C)
    (ih : ∀ {T : Configuration V}, T.IsCapFree 4 → T.IsCupFree (n - 1) →
      T.card = (n - 2).choose 2 + 2 →
      ∃ C₁ C₂ : Finset V, T.AreInterweaved C₁ C₂ ∧ T.IsLaced (n - 1) C₁ ∧ T.IsLaced (n - 1) C₂) :
    ∃ C₁ C₂ : Finset V, S.AreInterweaved C₁ C₂ ∧ S.IsLaced n C₁ ∧ S.IsLaced n C₂ := by
  have hchoose := choose_two_sub_one_eq (n := n) (by omega)
  let s := S.canonicalSlopeLabelingFour hcap
  obtain ⟨d⟩ := buildRowMinDeletion hn hcap hcup (by omega) hqS
  have hcard' : d.subConfig.card = (n - 2).choose 2 + 2 := by
    rw [d.subConfig_card, hcard, hchoose]; omega
  obtain ⟨C₁, C₂, hinter', hl₁', hl₂'⟩ := ih d.subConfig_isCapFree d.subConfig_isCupFree hcard'
  obtain ⟨_, _, hne₁, hne₂, hp₁p₂, hp₂r₁, hr₁r₂⟩ := Configuration.areInterweaved_iff.mp hinter'
  let p₁ := C₁.min' hne₁; let r₁ := C₁.max' hne₁
  let p₂ := C₂.min' hne₂; let r₂ := C₂.max' hne₂
  have hn2 : n - 1 - 1 = n - 2 := by omega
  have hF₁' : d.subConfig.IsCupFromTo (n - 2) p₁ r₁ C₁ :=
    Configuration.isCupFromTo_iff.mpr ⟨hn2 ▸ hl₁'.isACup, hne₁, rfl, rfl⟩
  have hF₂' : d.subConfig.IsCupFromTo (n - 2) p₂ r₂ C₂ :=
    Configuration.isCupFromTo_iff.mpr ⟨hn2 ▸ hl₂'.isACup, hne₂, rfl, rfl⟩
  obtain ⟨hi₁_1, _, _, hα_xi₁, hα_p₁, hD₁, hl_D₁⟩ := d.extend_cup hF₁'
  obtain ⟨hi₂_1, _, hxi₂_lt, hα_xi₂, hα_p₂, hD₂, hl_D₂⟩ := d.extend_cup hF₂'
  have hp₁_S : p₁ ∈ S.verts :=
    Finset.sdiff_subset (d.subConfig_verts ▸ hF₁'.isACup.subset hF₁'.left_mem)
  have hp₂_S : p₂ ∈ S.verts :=
    Finset.sdiff_subset (d.subConfig_verts ▸ hF₂'.isACup.subset hF₂'.left_mem)
  obtain ⟨hxi₁_S, hxi₁_beta⟩ := s.mem_row_iff.mp (d.rowMin_mem_row hi₁_1 (by omega))
  obtain ⟨hxi₂_S, hxi₂_beta⟩ := s.mem_row_iff.mp (d.rowMin_mem_row hi₂_1 (by omega))
  have hi₁_lt_i₂ : s.beta p₁ < s.beta p₂ :=
    (s.lt_iff_beta_lt_of_alpha_eq hp₁_S hp₂_S (hα_p₁.trans hα_p₂.symm)).mp hp₁p₂
  have hxi₁_lt_xi₂ : d.rowMin (s.beta p₁) < d.rowMin (s.beta p₂) :=
    (s.lt_iff_beta_lt_of_alpha_eq hxi₁_S hxi₂_S (hα_xi₁.trans hα_xi₂.symm)).mpr
      (by rwa [hxi₁_beta, hxi₂_beta])
  exact ⟨insert (d.rowMin (s.beta p₁)) C₁, insert (d.rowMin (s.beta p₂)) C₂,
    (S.areInterweaved_iff_fromTo hD₁ hD₂).mpr ⟨hxi₁_lt_xi₂, (hxi₂_lt.trans_le hp₂r₁).le, hr₁r₂⟩,
    hl_D₁ hl₁', hl_D₂ hl₂'⟩

/-- For any $n \ge 3$, every 4-cap, $n$-cup free configuration `S` of size $\binom{n - 1}{2} + 2$
contains a pair of interweaved laced $(n - 1)$-cups. -/
theorem Configuration.exists_interweaved_laced_of_card_eq {V : Type u} [LinearOrder V]
    {S : Configuration V} {n : ℕ} (hn : 3 ≤ n) (hcap : S.IsCapFree 4) (hcup : S.IsCupFree n)
    (hcard : S.card = (n - 1).choose 2 + 2) :
    ∃ C₁ C₂ : Finset V, S.AreInterweaved C₁ C₂ ∧ S.IsLaced n C₁ ∧ S.IsLaced n C₂ := by
  induction n generalizing V with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hn with h3 | hm4
    · have hm2 : m = 2 := by omega
      subst hm2; exact S.exists_interweaved_laced_three (by rw [hcard]; decide)
    · have hm3 : 3 ≤ m := by omega
      have hcard_ge : (m + 1 - 1).choose 2 + 1 ≤ S.card := by omega
      by_cases hqS : ∃ Cq, S.IsACup (m + 1 - 2) Cq ∧ S.IsCupStartingAt (S.qS hn hcap hcard_ge) Cq
      · by_cases hpS : ∃ Cp, S.IsACup (m + 1 - 2) Cp ∧ S.IsCupEndingAt (S.pS hn hcap hcard_ge) Cp
        · obtain ⟨Cp, hCp_a, hCp⟩ := hpS; obtain ⟨Cq, hCq_a, hCq⟩ := hqS
          exact S.exists_interweaved_laced_of_pS_qS hm4 hcap hcup hcard_ge hCp_a hCp hCq_a hCq
        · have hcap_op : S.op.IsCapFree 4 := S.op_isCapFree_iff.mpr hcap
          have hcup_op : S.op.IsCupFree (m + 1) := S.op_isCupFree_iff.mpr hcup
          have hcard_op : S.op.card = (m + 1 - 1).choose 2 + 2 := S.op_card.trans hcard
          have hcard_op_ge : (m + 1 - 1).choose 2 + 1 ≤ S.op.card := by omega
          have hqS_op : ¬ ∃ D, S.op.IsACup (m + 1 - 2) D ∧
              S.op.IsCupStartingAt (S.op.qS hn hcap_op hcard_op_ge) D := by
            rw [S.op_qS hn hcap hcard_ge hcap_op hcard_op_ge]
            rintro ⟨D, hD_a, hD_st⟩
            let Cp := D.map OrderDual.ofDual.toEmbedding
            have hDC : finsetOp Cp = D := finsetOp_map_ofDual D
            rw [← hDC] at hD_a hD_st
            exact hpS ⟨Cp, S.op_isACup_finsetOp_iff.mp hD_a,
              S.op_isCupStartingAt_finsetOp_iff.mp hD_st⟩
          exact exists_interweaved_laced_of_op
            (exists_interweaved_laced_step_of_not_startingAt_qS hm4 hcap_op hcup_op hcard_op hqS_op
              fun hc1 hc2 hc3 ↦ ih hm3 hc1 hc2 hc3)
      · exact exists_interweaved_laced_step_of_not_startingAt_qS hm4 hcap hcup hcard hqS
          fun hc1 hc2 hc3 ↦ ih hm3 hc1 hc2 hc3

/-- Monotonicity strengthening of `exists_interweaved_laced_of_card_eq`: for $n \ge 3$, every
4-cap, $n$-cup free configuration of size at least $\binom{n - 1}{2} + 2$ contains a pair of
interweaved laced $(n - 1)$-cups. -/
theorem Configuration.exists_interweaved_laced_of_le_card {V : Type u} [LinearOrder V]
    {S : Configuration V} {n : ℕ} (hn : 3 ≤ n) (hcap : S.IsCapFree 4) (hcup : S.IsCupFree n)
    (hcard : (n - 1).choose 2 + 2 ≤ S.card) :
    ∃ C₁ C₂ : Finset V, S.AreInterweaved C₁ C₂ ∧ S.IsLaced n C₁ ∧ S.IsLaced n C₂ := by
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq (S.card_def ▸ hcard)
  obtain ⟨C₁, C₂, hinter, hl₁, hl₂⟩ :=
    (S.restrict S₀).exists_interweaved_laced_of_card_eq hn (hcap.restrict S₀) (hcup.restrict S₀)
      ((S.restrict_card_of_subset hS₀_sub).trans hS₀_card)
  exact ⟨C₁, C₂, (S.restrict_areInterweaved_iff.mp hinter).2.2, hl₁.of_restrict, hl₂.of_restrict⟩

/-- Main combinatorial theorem (monotone size form): for $n \ge 3$, any configuration of size at
least $\binom{n - 1}{2} + 2$ contains either a 4-cap, an $n$-cup, or a weak $(3, n - 1)$-gon. -/
theorem Configuration.exists_four_cap_or_n_cup_or_weakABGon_of_le_card {V : Type*} [LinearOrder V]
    {S : Configuration V} {n : ℕ} (hn : 3 ≤ n) (hcard : (n - 1).choose 2 + 2 ≤ S.card) :
    (∃ C, S.IsACap 4 C) ∨ (∃ C, S.IsACup n C) ∨ S.HasWeakABGon 3 (n - 1) := by
  by_cases hcap : ∃ C, S.IsACap 4 C
  · exact .inl hcap
  · by_cases hcup : ∃ C, S.IsACup n C
    · exact .inr (.inl hcup)
    · have hcap_free : S.IsCapFree 4 := isCapFree_iff.mpr hcap
      have hcup_free : S.IsCupFree n := isCupFree_iff.mpr hcup
      obtain ⟨C₁, C₂, hinter, hl₁, hl₂⟩ :=
        S.exists_interweaved_laced_of_le_card hn hcap_free hcup_free hcard
      exact .inr (.inr
        (S.hasWeakABGon_of_areInterweaved_isLaced hn hcap_free hcup_free hinter hl₁ hl₂))

/-- Main combinatorial theorem: for $n \ge 3$, any configuration of size $\binom{n - 1}{2} + 2$
contains either a 4-cap, an $n$-cup, or a weak $(3, n - 1)$-gon. -/
theorem Configuration.exists_four_cap_or_n_cup_or_weakABGon {V : Type*} [LinearOrder V]
    {S : Configuration V} {n : ℕ} (hn : 3 ≤ n) (hcard : S.card = (n - 1).choose 2 + 2) :
    (∃ C, S.IsACap 4 C) ∨ (∃ C, S.IsACup n C) ∨ S.HasWeakABGon 3 (n - 1) :=
  S.exists_four_cap_or_n_cup_or_weakABGon_of_le_card hn hcard.symm.le

/-- Consequence of the main combinatorial theorem (monotone size form): for $n \ge 3$, any
configuration of size at least $\binom{n - 1}{2} + 2$ contains either a 4-cap or a weak $n$-gon. -/
theorem Configuration.exists_four_cap_or_weakNGon_of_le_card {V : Type*} [LinearOrder V]
    {S : Configuration V} {n : ℕ} (hn : 3 ≤ n) (hcard : (n - 1).choose 2 + 2 ≤ S.card) :
    (∃ C, S.IsACap 4 C) ∨ S.HasWeakNGon n := by
  rcases S.exists_four_cap_or_n_cup_or_weakABGon_of_le_card hn hcard with
    hcap | ⟨C, hcup⟩ | hgon
  · exact .inl hcap
  · exact .inr (hcup.hasWeakNGon (by omega))
  · exact .inr (hgon.hasWeakNGon_of_three_sub_one hn)

/-- Consequence of the main combinatorial theorem: for $n \ge 3$, any configuration of size
$\binom{n - 1}{2} + 2$ contains either a 4-cap or a weak $n$-gon. -/
theorem Configuration.exists_four_cap_or_weakNGon {V : Type*} [LinearOrder V]
    {S : Configuration V} {n : ℕ} (hn : 3 ≤ n) (hcard : S.card = (n - 1).choose 2 + 2) :
    (∃ C, S.IsACap 4 C) ∨ S.HasWeakNGon n :=
  S.exists_four_cap_or_weakNGon_of_le_card hn hcard.symm.le

end MainInductionAndTheorem

/-! ### Mutually interweaved laced $(n - 1)$-cups conjecture and unconditional cases -/

section MutuallyInterweavedConjecture

universe u

/-- `S` contains `k` mutually interweaved laced $(n - 1)$-cups: a `Fin k`-indexed family `C` of
laced $(n - 1)$-cups in `S` such that `S.AreInterweaved (C i) (C j)` holds whenever `i < j`. -/
def Configuration.HasMutuallyInterweavedLaced {V : Type*} [LinearOrder V]
    (S : Configuration V) (n k : ℕ) : Prop :=
  ∃ C : Fin k → Finset V,
    (∀ i, S.IsLaced n (C i)) ∧ (∀ ⦃i j : Fin k⦄, i < j → S.AreInterweaved (C i) (C j))

lemma Configuration.hasMutuallyInterweavedLaced_def {V : Type*} [LinearOrder V]
    (S : Configuration V) (n k : ℕ) :
    S.HasMutuallyInterweavedLaced n k ↔
      ∃ C : Fin k → Finset V,
        (∀ i, S.IsLaced n (C i)) ∧ (∀ ⦃i j : Fin k⦄, i < j → S.AreInterweaved (C i) (C j)) := by
  rfl

@[grind =]
lemma Configuration.hasMutuallyInterweavedLaced_iff {V : Type*} [LinearOrder V]
    {S : Configuration V} {n k : ℕ} :
    S.HasMutuallyInterweavedLaced n k ↔
      ∃ C : Fin k → Finset V,
        (∀ i, S.IsLaced n (C i)) ∧ (∀ ⦃i j : Fin k⦄, i < j → S.AreInterweaved (C i) (C j)) := by
  rfl

/-- Instance $(n, k)$ of Baek's mutually interweaved laced-cup conjecture: every 4-cap, $n$-cup free
configuration of size $\binom{n - 1}{2} + k$ contains `k` mutually interweaved laced $(n - 1)$-cups.
-/
def InterweavedLacedConjectureAt (n k : ℕ) : Prop :=
  ∀ (S : Configuration (Fin ((n - 1).choose 2 + k))),
    S.verts = Finset.univ → S.IsCapFree 4 → S.IsCupFree n → S.HasMutuallyInterweavedLaced n k

lemma interweavedLacedConjectureAt_def (n k : ℕ) :
    InterweavedLacedConjectureAt n k ↔
      ∀ (S : Configuration (Fin ((n - 1).choose 2 + k))),
        S.verts = Finset.univ → S.IsCapFree 4 → S.IsCupFree n →
        S.HasMutuallyInterweavedLaced n k := by rfl

@[grind =]
lemma interweavedLacedConjectureAt_iff {n k : ℕ} :
    InterweavedLacedConjectureAt n k ↔
      ∀ (S : Configuration (Fin ((n - 1).choose 2 + k))),
        S.verts = Finset.univ → S.IsCapFree 4 → S.IsCupFree n →
        S.HasMutuallyInterweavedLaced n k := by rfl

/-- Baek's mutually interweaved laced-cup conjecture (`arXiv:2206.04260`): for all $n \ge 3$ and
$1 \le k \le n$, every 4-cap, $n$-cup free configuration of size $\binom{n - 1}{2} + k$ contains `k`
mutually interweaved laced $(n - 1)$-cups. -/
def InterweavedLacedConjecture : Prop :=
  ∀ n k : ℕ, 3 ≤ n → 1 ≤ k → k ≤ n → InterweavedLacedConjectureAt n k

lemma interweavedLacedConjecture_def :
    InterweavedLacedConjecture ↔
      ∀ n k : ℕ, 3 ≤ n → 1 ≤ k → k ≤ n → InterweavedLacedConjectureAt n k := by rfl

@[grind =]
lemma interweavedLacedConjecture_iff :
    InterweavedLacedConjecture ↔
      ∀ n k : ℕ, 3 ≤ n → 1 ≤ k → k ≤ n → InterweavedLacedConjectureAt n k := by rfl

/-- Unconditional verification of `InterweavedLacedConjectureAt n 2` ($k = 2$) for all $n \ge 3$. -/
theorem interweavedLacedConjectureAt_two {n : ℕ} (hn : 3 ≤ n) :
    InterweavedLacedConjectureAt n 2 := by
  intro S hverts hcap hcup
  have hcard : S.card = (n - 1).choose 2 + 2 := by
    rw [Configuration.card_def, hverts, Finset.card_univ, Fintype.card_fin]
  obtain ⟨C₁, C₂, hinter, hl₁, hl₂⟩ := S.exists_interweaved_laced_of_card_eq hn hcap hcup hcard
  refine Configuration.hasMutuallyInterweavedLaced_iff.mpr
    ⟨fun i ↦ if (i : ℕ) = 0 then C₁ else C₂, fun ⟨iv, hi⟩ ↦ ?_, fun ⟨iv, hi⟩ ⟨jv, hj⟩ hij ↦ ?_⟩
  · match iv with
    | 0 => exact hl₁
    | 1 => exact hl₂
    | k + 2 => omega
  · change iv < jv at hij
    have hi0 : iv = 0 := by omega
    have hj1 : jv = 1 := by omega
    subst hi0; subst hj1; exact hinter

/-- For any $n \ge 3$, every 4-cap, $n$-cup free configuration `S` of size at least
$\binom{n - 1}{2} + 1$ contains at least one laced $(n - 1)$-cup ($k = 1$). -/
theorem Configuration.exists_isLaced_of_le_card {V : Type u} [LinearOrder V]
    {S : Configuration V} {n : ℕ} (hn : 3 ≤ n) (hcap : S.IsCapFree 4) (hcup : S.IsCupFree n)
    (hcard : (n - 1).choose 2 + 1 ≤ S.card) :
    ∃ C : Finset V, S.IsLaced n C := by
  induction n generalizing S with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hn with h3 | hm4
    · have hm2 : m = 2 := by omega
      subst hm2
      have hc2 : (2 + 1 - 1).choose 2 = 1 := by decide
      have h2 : 1 < S.verts.card := by rw [S.card_verts]; omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h2
      have hpair : ∀ {a b : V}, a ∈ S.verts → b ∈ S.verts → a < b → S.IsLaced 3 {a, b} :=
        fun {a b} ha hb hab ↦ (S.isLaced_iff_fromTo
          (isCupFromTo_iff.mpr ⟨S.isACup_two_pair ha hb hab, ⟨a, by simp⟩,
            (startsWithEdge_pair hab).min'_eq _, (endsWithEdge_pair hab).max'_eq _⟩)).mpr
          ⟨{a}, {b}, isCupEndingAt_singleton ha, isCupStartingAt_singleton hb, by simp⟩
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact ⟨{u, v}, hpair hu hv hlt⟩
      · exact ⟨{v, u}, hpair hv hu hgt⟩
    · have hm3 : 3 ≤ m := by omega
      by_cases hqS : ∃ Cq, S.IsACup (m + 1 - 2) Cq ∧ S.IsCupStartingAt (S.qS hn hcap hcard) Cq
      · obtain ⟨Cq, hCq_a, hCq⟩ := hqS
        obtain ⟨p', Cl, hCl⟩ :=
          mem_rightEndpoints_iff_fromTo.mp (S.qS_mem_rightEndpoints hn hcap hcard)
        exact ⟨Cl, (S.isLaced_iff_fromTo hCl).mpr
          ⟨{p'}, Cq, isCupEndingAt_singleton (hCl.isACup.subset hCl.left_mem), hCq,
            by rw [Finset.card_singleton, hCq_a.card_eq]; omega⟩⟩
      · obtain ⟨d⟩ := buildRowMinDeletion hm4 hcap hcup hcard hqS
        have hchoose := choose_two_sub_one_eq (n := m + 1) hn
        have hm1 : m + 1 - 1 = m := by omega
        have hm2 : m + 1 - 2 = m - 1 := by omega
        rw [hm1, hm2] at hchoose
        have hcard' : (m - 1).choose 2 + 1 ≤ d.subConfig.card := by
          rw [d.subConfig_card, hm2]; rw [hm1] at hcard; omega
        obtain ⟨C, hl'⟩ := ih hm3 d.subConfig_isCapFree d.subConfig_isCupFree hcard'
        have hne := hl'.isACup.nonempty
        have hF' : d.subConfig.IsCupFromTo (m + 1 - 2) (C.min' hne) (C.max' hne) C :=
          isCupFromTo_iff.mpr ⟨hm2.symm ▸ hl'.isACup, hne, rfl, rfl⟩
        obtain ⟨_, _, _, _, _, _, hl_ext⟩ := d.extend_cup hF'
        exact ⟨insert (d.rowMin _) C, hl_ext hl'⟩

/-- Unconditional verification of `InterweavedLacedConjectureAt n 1` ($k = 1$) for all $n \ge 3$. -/
theorem interweavedLacedConjectureAt_one {n : ℕ} (hn : 3 ≤ n) :
    InterweavedLacedConjectureAt n 1 := by
  intro S hverts hcap hcup
  have hcard : (n - 1).choose 2 + 1 ≤ S.card := by
    rw [Configuration.card_def, hverts, Finset.card_univ, Fintype.card_fin]
  obtain ⟨C₀, hl₀⟩ := S.exists_isLaced_of_le_card hn hcap hcup hcard
  exact Configuration.hasMutuallyInterweavedLaced_iff.mpr
    ⟨fun _ ↦ C₀, fun _ ↦ hl₀, fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by change i < j at hij; omega⟩

private lemma le_of_alpha_le_of_beta_le {V : Type*} [LinearOrder V] {S : Configuration V}
    (s : S.SlopeLabeling 4) {u v : V} (hu : u ∈ S.verts) (hv : v ∈ S.verts)
    (hα : s.alpha u ≤ s.alpha v) (hβ : s.beta u ≤ s.beta v) : u ≤ v := by
  by_contra hlt; push Not at hlt
  have he : S.IsEdge v u := Configuration.isEdge_iff.mpr ⟨hv, hu, hlt⟩
  have hlt_coord := s.alphaCoord_lt_of_isEdge he
  rcases s.label_eq_one_or_two he with hs1 | hs2
  · rw [hs1, ← s.alpha_def, ← s.alpha_def] at hlt_coord; omega
  · rw [hs2, ← s.beta_def, ← s.beta_def] at hlt_coord; omega

private lemma isCup_of_const_beta {V : Type*} [LinearOrder V] {S : Configuration V}
    (s : S.SlopeLabeling 4) {A : Finset V} {b : ℕ}
    (hne : A.Nonempty) (hsub : A ⊆ S.verts) (hb : ∀ p ∈ A, s.beta p = b) : S.IsCup A := by
  refine Configuration.isCup_iff.mpr ⟨hne, hsub, fun x y z ht ↦ ?_⟩
  obtain ⟨hxA, hyA, hzA, hxy, hyz, _, _⟩ := isConsecutiveTriple_iff.mp ht
  have hx := hsub hxA; have hy := hsub hyA; have hz := hsub hzA
  have hs1 := s.label_eq_one_of_beta_eq hx hy hxy ((hb x hxA).trans (hb y hyA).symm)
  have hs2 := s.label_eq_one_of_beta_eq hy hz hyz ((hb y hyA).trans (hb z hzA).symm)
  exact (Configuration.isOrderedCup3_iff.mp
    (s.isOrderedCup3_of_le hx hy hz hxy hyz (by omega))).2.2.2.2.2

private lemma isCup_of_const_alpha {V : Type*} [LinearOrder V] {S : Configuration V}
    (s : S.SlopeLabeling 4) {B : Finset V} {a : ℕ}
    (hne : B.Nonempty) (hsub : B ⊆ S.verts) (ha : ∀ p ∈ B, s.alpha p = a) : S.IsCup B := by
  refine Configuration.isCup_iff.mpr ⟨hne, hsub, fun x y z ht ↦ ?_⟩
  obtain ⟨hxB, hyB, hzB, hxy, hyz, _, _⟩ := isConsecutiveTriple_iff.mp ht
  have hx := hsub hxB; have hy := hsub hyB; have hz := hsub hzB
  have hs1 := s.label_eq_two_of_alpha_eq hx hy hxy ((ha x hxB).trans (ha y hyB).symm)
  have hs2 := s.label_eq_two_of_alpha_eq hy hz hyz ((ha y hyB).trans (ha z hzB).symm)
  exact (Configuration.isOrderedCup3_iff.mp
    (s.isOrderedCup3_of_le hx hy hz hxy hyz (by omega))).2.2.2.2.2

private lemma card_eq_of_bij_Icc {α : Type*} (F : Finset α) (f : α → ℕ) {lo hi : ℕ}
    (hmaps : ∀ x ∈ F, lo ≤ f x ∧ f x ≤ hi) (hinj : Set.InjOn f (F : Set α))
    (hsurj : ∀ k, lo ≤ k → k ≤ hi → ∃ x ∈ F, f x = k) : F.card = hi + 1 - lo := by
  have himg : F.image f = Finset.Icc lo hi := by
    ext k; simp only [Finset.mem_image, Finset.mem_Icc]
    exact ⟨fun ⟨x, hx, hk⟩ ↦ hk ▸ hmaps x hx, fun ⟨h1, h2⟩ ↦ hsurj k h1 h2⟩
  have hc := congrArg Finset.card himg
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hc; exact hc

private lemma choose_two_eq_add_sub_one {n : ℕ} (hn : 2 ≤ n) :
    n.choose 2 = (n - 1).choose 2 + (n - 1) := by
  have h := choose_two_sub_one_eq (n := n + 1) (by omega)
  have h1 : n + 1 - 1 = n := by omega
  have h2 : n + 1 - 2 = n - 1 := by omega
  rwa [h1, h2] at h

/-- In any 4-cap, $n$-cup free configuration `S` ($n \ge 3$) of the maximum size
$\binom{n}{2} = \binom{n - 1}{2} + (n - 1)$, every point of the $(\alpha, \beta)$-plane is occupied
and `S` contains $n - 1$ mutually interweaved laced $(n - 1)$-cups. -/
theorem Configuration.hasMutuallyInterweavedLaced_sub_one_of_card_eq {V : Type*} [LinearOrder V]
    {S : Configuration V} {n : ℕ} (hn : 3 ≤ n) (hcap : S.IsCapFree 4) (hcup : S.IsCupFree n)
    (hcard : S.card = (n - 1).choose 2 + (n - 1)) :
    S.HasMutuallyInterweavedLaced n (n - 1) := by
  let s := S.canonicalSlopeLabelingFour hcap
  have himg_sub : S.verts.image s.alphaStat ⊆ GridSimplex 4 n := fun _ hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨p, _, rfl⟩
    exact s.alphaStat_mem_gridSimplex (by omega) hcup p
  have himg_eq : S.verts.image s.alphaStat = GridSimplex 4 n :=
    Finset.eq_of_subset_of_card_le himg_sub (by
      rw [Finset.card_image_of_injOn s.injOn_alphaStat, card_gridSimplex (by decide) (by omega),
        ← S.card_def, hcard]
      have h4n : 4 + n - 4 = n := by omega
      have h42 : 4 - 2 = 2 := rfl
      rw [h4n, h42, choose_two_eq_add_sub_one (by omega)])
  have hex_pt : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → b ≤ n - 1 →
      ∃ p ∈ S.verts, s.alpha p = a ∧ s.beta p = b := fun {a b} ha hab hb ↦ by
    let g : Fin (4 - 2) → ℕ := fun j ↦ if (j : ℕ) = 0 then a else b
    have hg_mem : g ∈ GridSimplex 4 n := mem_gridSimplex.mpr
      ⟨fun ⟨jv, hj⟩ ↦ by dsimp [g]; split_ifs <;> omega,
       fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by change i ≤ j at hij; dsimp [g]; split_ifs <;> omega⟩
    rw [← himg_eq, Finset.mem_image] at hg_mem; obtain ⟨p, hp, hpg⟩ := hg_mem
    exact ⟨p, hp, (s.alphaStat_zero p).symm.trans (congrFun hpg ⟨0, by decide⟩),
      (s.alphaStat_one p).symm.trans (congrFun hpg ⟨1, by decide⟩)⟩
  let H : ℕ → Finset V := fun m ↦ S.verts.filter fun p ↦ s.beta p = m
  let Vcol : ℕ → Finset V := fun m ↦ S.verts.filter fun p ↦ s.alpha p = m
  let D : ℕ → Finset V := fun m ↦ S.verts.filter fun p ↦ s.alpha p = 1 ∧ s.beta p ≤ m
  let E : ℕ → Finset V := fun m ↦ S.verts.filter fun p ↦ m ≤ s.alpha p ∧ s.beta p = n - 1
  let C : Fin (n - 1) → Finset V := fun i ↦ H ((i : ℕ) + 1) ∪ Vcol ((i : ℕ) + 1)
  have hH_card : ∀ {m : ℕ}, 1 ≤ m → m ≤ n - 1 → (H m).card = m := fun {m} _ hmn ↦ by
    have hc := card_eq_of_bij_Icc (H m) s.alpha (lo := 1) (hi := m)
      (fun p hp ↦ ⟨s.one_le_alpha p, (Finset.mem_filter.mp hp).2 ▸ s.alpha_le_beta p⟩)
      (fun u hu v hv heq ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hu hv
        exact s.injOn_alpha_prod_beta hu.1 hv.1 (Prod.ext heq (hu.2.trans hv.2.symm)))
      (fun a ha1 ham ↦ let ⟨p, hp, hap, hbp⟩ := hex_pt ha1 ham hmn
        ⟨p, Finset.mem_filter.mpr ⟨hp, hbp⟩, hap⟩)
    omega
  have hV_card : ∀ {m : ℕ}, 1 ≤ m → m ≤ n - 1 → (Vcol m).card = n - m := fun {m} hm1 _ ↦ by
    have hc := card_eq_of_bij_Icc (Vcol m) s.beta (lo := m) (hi := n - 1)
      (fun p hp ↦ ⟨(Finset.mem_filter.mp hp).2 ▸ s.alpha_le_beta p,
        s.beta_le_sub_one (by omega) hcup p⟩)
      (fun u hu v hv heq ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hu hv
        exact s.injOn_alpha_prod_beta hu.1 hv.1 (Prod.ext (hu.2.trans hv.2.symm) heq))
      (fun b hmb hbn ↦ let ⟨p, hp, hap, hbp⟩ := hex_pt hm1 hmb hbn
        ⟨p, Finset.mem_filter.mpr ⟨hp, hap⟩, hbp⟩)
    omega
  have hD_card : ∀ {m : ℕ}, 1 ≤ m → m ≤ n - 1 → (D m).card = m := fun {m} _ hmn ↦ by
    have hc := card_eq_of_bij_Icc (D m) s.beta (lo := 1) (hi := m)
      (fun p hp ↦ ⟨(s.one_le_alpha p).trans (s.alpha_le_beta p), (Finset.mem_filter.mp hp).2.2⟩)
      (fun u hu v hv heq ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hu hv
        exact s.injOn_alpha_prod_beta hu.1 hv.1 (Prod.ext (hu.2.1.trans hv.2.1.symm) heq))
      (fun b hb1 hbm ↦ let ⟨p, hp, hap, hbp⟩ := hex_pt le_rfl hb1 (hbm.trans hmn)
        ⟨p, Finset.mem_filter.mpr ⟨hp, hap, hbp.trans_le hbm⟩, hbp⟩)
    omega
  have hE_card : ∀ {m : ℕ}, 1 ≤ m → m ≤ n - 1 → (E m).card = n - m := fun {m} hm1 _ ↦ by
    have hc := card_eq_of_bij_Icc (E m) s.alpha (lo := m) (hi := n - 1)
      (fun p hp ↦ ⟨(Finset.mem_filter.mp hp).2.1,
        (Finset.mem_filter.mp hp).2.2 ▸ s.alpha_le_beta p⟩)
      (fun u hu v hv heq ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hu hv
        exact s.injOn_alpha_prod_beta hu.1 hv.1 (Prod.ext heq (hu.2.2.trans hv.2.2.symm)))
      (fun a hma han ↦ let ⟨p, hp, hap, hbp⟩ := hex_pt (hm1.trans hma) han le_rfl
        ⟨p, Finset.mem_filter.mpr ⟨hp, hap.symm ▸ hma, hbp⟩, hap⟩)
    omega
  have hC_props : ∀ i : Fin (n - 1),
      ∃ p_i q_i : V, p_i ∈ S.verts ∧ q_i ∈ S.verts ∧
        s.alpha p_i = 1 ∧ s.beta p_i = (i : ℕ) + 1 ∧
        s.alpha q_i = (i : ℕ) + 1 ∧ s.beta q_i = n - 1 ∧
        S.IsCupFromTo (n - 1) p_i q_i (C i) ∧ S.IsLaced n (C i) := fun i ↦ by
    let m := (i : ℕ) + 1
    have hm1 : 1 ≤ m := by omega
    have hmn : m ≤ n - 1 := by have := i.isLt; omega
    obtain ⟨pm, hpm_S, hap_pm, hbp_pm⟩ := hex_pt le_rfl hm1 hmn
    obtain ⟨dm, hdm_S, hap_dm, hbp_dm⟩ := hex_pt hm1 le_rfl hmn
    obtain ⟨qm, hqm_S, hap_qm, hbp_qm⟩ := hex_pt hm1 hmn le_rfl
    have hpm_H : pm ∈ H m := Finset.mem_filter.mpr ⟨hpm_S, hbp_pm⟩
    have hdm_H : dm ∈ H m := Finset.mem_filter.mpr ⟨hdm_S, hbp_dm⟩
    have hdm_V : dm ∈ Vcol m := Finset.mem_filter.mpr ⟨hdm_S, hap_dm⟩
    have hqm_V : qm ∈ Vcol m := Finset.mem_filter.mpr ⟨hqm_S, hap_qm⟩
    have hne_H : (H m).Nonempty := ⟨dm, hdm_H⟩
    have hne_V : (Vcol m).Nonempty := ⟨dm, hdm_V⟩
    have hmin_H : (H m).min' hne_H = pm := (Finset.min'_eq_iff _ hne_H pm).mpr ⟨hpm_H, fun w hw ↦
      let ⟨hw_S, hbp_w⟩ := Finset.mem_filter.mp hw
      le_of_alpha_le_of_beta_le s hpm_S hw_S (hap_pm ▸ s.one_le_alpha w) (by rw [hbp_pm, hbp_w])⟩
    have hmax_H : (H m).max' hne_H = dm := (Finset.max'_eq_iff _ hne_H dm).mpr ⟨hdm_H, fun w hw ↦
      let ⟨hw_S, hbp_w⟩ := Finset.mem_filter.mp hw
      le_of_alpha_le_of_beta_le s hw_S hdm_S
        (by rw [hap_dm, ← hbp_w]; exact s.alpha_le_beta w) (by rw [hbp_w, hbp_dm])⟩
    have hmin_V : (Vcol m).min' hne_V = dm := (Finset.min'_eq_iff _ hne_V dm).mpr ⟨hdm_V, fun w hw ↦
      let ⟨hw_S, hap_w⟩ := Finset.mem_filter.mp hw
      le_of_alpha_le_of_beta_le s hdm_S hw_S
        (by rw [hap_dm, hap_w]) (by rw [hbp_dm, ← hap_w]; exact s.alpha_le_beta w)⟩
    have hmax_V : (Vcol m).max' hne_V = qm := (Finset.max'_eq_iff _ hne_V qm).mpr ⟨hqm_V, fun w hw ↦
      let ⟨hw_S, hap_w⟩ := Finset.mem_filter.mp hw
      le_of_alpha_le_of_beta_le s hw_S hqm_S
        (by rw [hap_w, hap_qm]) (hbp_qm ▸ s.beta_le_sub_one (by omega) hcup w)⟩
    have hH_end : S.IsCupEndingAt dm (H m) := Configuration.isCupEndingAt_iff.mpr
      ⟨isCup_of_const_beta s hne_H (Finset.filter_subset _ _)
        (fun _ hw ↦ (Finset.mem_filter.mp hw).2), hne_H, hmax_H⟩
    have hV_st : S.IsCupStartingAt dm (Vcol m) := Configuration.isCupStartingAt_iff.mpr
      ⟨isCup_of_const_alpha s hne_V (Finset.filter_subset _ _)
        (fun _ hw ↦ (Finset.mem_filter.mp hw).2), hne_V, hmin_V⟩
    have hCm_cup : S.IsCup (C i) :=
      Configuration.IsCup.union_of_shared_endpoint hH_end hV_st fun u v hend hstart ↦ by
        obtain ⟨hu_H, _, hud, _, _⟩ := endsWithEdge_iff.mp hend
        obtain ⟨_, hv_V, hdv, _, _⟩ := startsWithEdge_iff.mp hstart
        obtain ⟨hu_S, hbp_u⟩ := Finset.mem_filter.mp hu_H
        have hv_S : v ∈ S.verts := (Finset.mem_filter.mp hv_V).1
        have hs1 := s.label_eq_one_of_beta_eq hu_S hdm_S hud (hbp_u.trans hbp_dm.symm)
        have hs2_ge := s.one_le (Configuration.isEdge_iff.mpr ⟨hdm_S, hv_S, hdv⟩)
        exact s.isOrderedCup3_of_le hu_S hdm_S hv_S hud hdv (by omega)
    have hne_Ci : (C i).Nonempty := hne_H.mono Finset.subset_union_left
    have hCm_card : (C i).card = n - 1 := by
      dsimp [C]; rw [card_union_of_max'_eq_min' hne_H hmax_H hne_V hmin_V,
        hH_card hm1 hmn, hV_card hm1 hmn]; omega
    have hCm_ft : S.IsCupFromTo (n - 1) pm qm (C i) := Configuration.isCupFromTo_iff.mpr
      ⟨Configuration.isACup_iff.mpr ⟨hCm_cup, hCm_card⟩, hne_Ci,
        (min'_union_of_max'_eq_min' hne_H hmax_H hne_V hmin_V hne_Ci).trans hmin_H,
        (max'_union_of_max'_eq_min' hne_H hmax_H hne_V hmin_V hne_Ci).trans hmax_V⟩
    have hpm_D : pm ∈ D m := Finset.mem_filter.mpr ⟨hpm_S, hap_pm, hbp_pm.le⟩
    have hqm_E : qm ∈ E m := Finset.mem_filter.mpr ⟨hqm_S, hap_qm.symm.le, hbp_qm⟩
    have hne_D : (D m).Nonempty := ⟨pm, hpm_D⟩
    have hne_E : (E m).Nonempty := ⟨qm, hqm_E⟩
    have hD_end : S.IsCupEndingAt pm (D m) := Configuration.isCupEndingAt_iff.mpr
      ⟨isCup_of_const_alpha s hne_D (Finset.filter_subset _ _)
        (fun _ hw ↦ (Finset.mem_filter.mp hw).2.1), hne_D,
        (Finset.max'_eq_iff _ hne_D pm).mpr ⟨hpm_D, fun w hw ↦
          let ⟨hw_S, hap_w, hbp_w⟩ := Finset.mem_filter.mp hw
          le_of_alpha_le_of_beta_le s hw_S hpm_S (by rw [hap_w, hap_pm]) (hbp_pm ▸ hbp_w)⟩⟩
    have hE_st : S.IsCupStartingAt qm (E m) := Configuration.isCupStartingAt_iff.mpr
      ⟨isCup_of_const_beta s hne_E (Finset.filter_subset _ _)
        (fun _ hw ↦ (Finset.mem_filter.mp hw).2.2), hne_E,
        (Finset.min'_eq_iff _ hne_E qm).mpr ⟨hqm_E, fun w hw ↦
          let ⟨hw_S, hap_w, hbp_w⟩ := Finset.mem_filter.mp hw
          le_of_alpha_le_of_beta_le s hqm_S hw_S (hap_qm ▸ hap_w) (by rw [hbp_qm, hbp_w])⟩⟩
    have hl_Ci : S.IsLaced n (C i) := (S.isLaced_iff_exists_ge_fromTo hn hCm_ft).mpr
      ⟨D m, E m, hD_end, hE_st, by rw [hD_card hm1 hmn, hE_card hm1 hmn]; omega⟩
    exact ⟨pm, qm, hpm_S, hqm_S, hap_pm, hbp_pm, hap_qm, hbp_qm, hCm_ft, hl_Ci⟩
  refine Configuration.hasMutuallyInterweavedLaced_iff.mpr
    ⟨C, fun i ↦ (hC_props i).choose_spec.choose_spec.2.2.2.2.2.2.2, fun i j hij ↦ ?_⟩
  obtain ⟨pi, qi, hpi_S, hqi_S, hap_pi, hbp_pi, hap_qi, hbp_qi, hFi, _⟩ := hC_props i
  obtain ⟨pj, qj, hpj_S, hqj_S, hap_pj, hbp_pj, hap_qj, hbp_qj, hFj, _⟩ := hC_props j
  have hij_nat : (i : ℕ) + 1 < (j : ℕ) + 1 := Nat.add_lt_add_right hij 1
  have hp_lt : pi < pj := (s.lt_iff_beta_lt_of_alpha_eq hpi_S hpj_S (hap_pi.trans hap_pj.symm)).mpr
    (by rwa [hbp_pi, hbp_pj])
  have hq_lt : qi < qj := (s.lt_iff_alpha_lt_of_beta_eq hqi_S hqj_S (hbp_qi.trans hbp_qj.symm)).mpr
    (by rwa [hap_qi, hap_qj])
  have hpj_le_qi : pj ≤ qi := le_of_alpha_le_of_beta_le s hpj_S hqi_S
    (by rw [hap_pj, hap_qi]; omega) (by rw [hbp_pj, hbp_qi]; have := j.isLt; omega)
  exact (S.areInterweaved_iff_fromTo hFi hFj).mpr ⟨hp_lt, hpj_le_qi, hq_lt⟩

/-- Unconditional verification of `InterweavedLacedConjectureAt n (n - 1)` ($k = n - 1$, full
$(\alpha, \beta)$-plane of size $\binom{n}{2}$) for all $n \ge 3$. -/
theorem interweavedLacedConjectureAt_sub_one {n : ℕ} (hn : 3 ≤ n) :
    InterweavedLacedConjectureAt n (n - 1) := by
  intro S hverts hcap hcup
  exact S.hasMutuallyInterweavedLaced_sub_one_of_card_eq hn hcap hcup
    (by rw [Configuration.card_def, hverts, Finset.card_univ, Fintype.card_fin])

/-- Unconditional verification of `InterweavedLacedConjectureAt n n` ($k = n$) for all $n \ge 3$,
which holds vacuously since every 4-cap, $n$-cup free configuration has at most
$\binom{n}{2} = \binom{n - 1}{2} + (n - 1)$ vertices. -/
theorem interweavedLacedConjectureAt_self {n : ℕ} (hn : 3 ≤ n) :
    InterweavedLacedConjectureAt n n := by
  intro S hverts hcap hcup; exfalso
  have hcard : S.card = (n - 1).choose 2 + n := by
    rw [Configuration.card_def, hverts, Finset.card_univ, Fintype.card_fin]
  have hle := S.card_le_choose_of_isCapFree_isCupFree (by decide) (by omega) hcap hcup
  have h4n : 4 + n - 4 = n := by omega
  have h42 : 4 - 2 = 2 := rfl
  have hchoose := choose_two_eq_add_sub_one (n := n) (by omega)
  rw [h4n, h42] at hle; omega

end MutuallyInterweavedConjecture

end Papers.arxiv_2206_04260
