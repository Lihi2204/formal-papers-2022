module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Klobučníková, Zbyněk Křivka,
   Alexander Meduna, "Conclusive Tree-Controlled Grammars", arXiv:2208.14728,
   https://arxiv.org/abs/2208.14728, DOI: https://doi.org/10.4204/EPTCS.367.8. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14728.Defs
import CslibFrontier.Computability.PostCorrespondence.Basic
import CslibFrontier.Computability.PostCorrespondence.Rewrite
import CslibFrontier.Foundations.Data.List.Append
import Papers.arxiv_2208_14728.GeffertCancellation
import Papers.arxiv_2208_14728.GeffertPadding

/-!
# Third Geffert Normal Form Theorem (Lemma 2.4)

This module completes the unconditional proof of Lemma 2.4 (`lemma:geffert`) of Dominika
Klobučníková, Zbyněk Křivka, and Alexander Meduna, *"Conclusive Tree-Controlled Grammars"*
(`arXiv:2208.14728`), originally due to V. Geffert (1991), under standard Lean axioms.

## Main results

* `exists_thirdGeffertNormalForm` (Lemma 2.4, `lemma:geffert`): for every type-0 grammar `G`,
  there exists an equivalent type-0 grammar `G'` in the third Geffert normal form
  (`IsThirdGeffertNormalForm G' ∧ G'.language = G.language`).
-/

public section

namespace Papers.arxiv_2208_14728

open Cslib.PostCorrespondence

private theorem exists_snoc {α : Type*} {l : List α} (h : l ≠ []) :
    ∃ l' a, l = l' ++ [a] :=
  ⟨l.dropLast, l.getLast h, (List.dropLast_append_getLast h).symm⟩

private theorem count_markE_le {T : Type*} {G : Type0Grammar T}
    [DecidableEq T] [DecidableEq G.NT]
    {σ : List (Domino (PadSym T G.NT))} (hσ : ∀ d ∈ σ, d ∈ allPadDominoes G) :
    (bottoms σ).count .markE ≤ (tops σ).count .markE := by
  induction σ with
  | nil =>
    rw [tops_nil, bottoms_nil]
  | cons d σ ih =>
    rw [tops_cons, bottoms_cons, List.count_append, List.count_append]
    have h1 := ih (fun d' hd' ↦ hσ d' (List.mem_cons_of_mem d hd'))
    have hd := mem_allPadDominoes_iff.mp (hσ d List.mem_cons_self)
    rcases hd with hcore | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩
    · rcases (isCoreDom_props hcore).2.2.2 with ⟨ht, hb⟩ | ⟨hnt, hnb, -⟩
      · rcases hb with hb | hb <;> (simp [ht, hb]; omega)
      · rw [List.count_eq_zero.mpr hnt, List.count_eq_zero.mpr hnb]; omega
    · simp; omega
    · simp; omega
    · simp; omega
    · simp; omega

private theorem no_out_in_tops {T : Type*} {G : Type0Grammar T}
    {σ : List (Domino (PadSym T G.NT))} (hσ : ∀ d ∈ σ, d ∈ allPadDominoes G) (a : T) :
    PadSym.out a ∉ tops σ := by
  induction σ with
  | nil => simp [tops_nil]
  | cons d σ ih =>
    rw [tops_cons, List.mem_append, not_or]
    refine ⟨?_, ih (fun d' hd' ↦ hσ d' (List.mem_cons_of_mem d hd'))⟩
    rcases mem_allPadDominoes_iff.mp (hσ d List.mem_cons_self) with
      hcore | ⟨b, -, rfl⟩ | ⟨b, -, rfl⟩ | ⟨b, -, rfl⟩ | ⟨b, -, rfl⟩
    · exact ((isCoreDom_props hcore).2.2.1 a).1
    · simp
    · simp
    · simp
    · simp

/-- No nonempty word `w ≠ []` can satisfy the `Rule (iv-b)` equation
`(w.reverse.map .out) ++ tops σ = bottoms σ`. -/
private theorem not_endNil_of_ne_nil {T : Type*} {G : Type0Grammar T}
    {w : List T} (hw : w ≠ [])
    {σ : List (Domino (PadSym T G.NT))} (hσ : ∀ d ∈ σ, d ∈ allPadDominoes G)
    (heq : w.reverse.map .out ++ tops σ = bottoms σ) : False := by
  classical
  have hno_first_single : ∀ d ∈ σ,
      (∀ a : T, d ≠ ⟨[.markH, .markE, .workT a], [.out a]⟩) ∧
      (∀ a : T, d ≠ ⟨[.markH, .markE, .workT a], [.out a, .markH]⟩) := by
    have hE_eq : (tops σ).count .markE = (bottoms σ).count .markE := by
      have hc := congrArg (List.count .markE) heq
      rw [List.count_append] at hc
      have h0 : (w.reverse.map (PadSym.out (N := G.NT))).count .markE = 0 :=
        List.count_eq_zero.mpr (by simp)
      omega
    intro d hd
    obtain ⟨σ₁, σ₂, rfl⟩ := List.append_of_mem hd
    have h1 := count_markE_le (fun x hx ↦ hσ x (by simp [hx])) (σ := σ₁)
    have h2 := count_markE_le (fun x hx ↦ hσ x (by simp [hx])) (σ := σ₂)
    rw [tops_append, tops_cons, bottoms_append, bottoms_cons,
      List.count_append, List.count_append, List.count_append, List.count_append] at hE_eq
    constructor <;> (intro a heqd; subst heqd; simp at hE_eq; omega)
  have hno_last : ∀ d ∈ σ, ∀ a : T, d ≠ ⟨[.workT a], [.out a, .markH]⟩ := by
    have hH_le : ∀ τ : List (Domino (PadSym T G.NT)),
        (∀ d ∈ τ, d ∈ allPadDominoes G) →
        (∀ d ∈ τ, (∀ a : T, d ≠ ⟨[.markH, .markE, .workT a], [.out a]⟩) ∧
          (∀ a : T, d ≠ ⟨[.markH, .markE, .workT a], [.out a, .markH]⟩)) →
        (tops τ).count .markH = 0 := by
      intro τ hτ1 hτ2
      induction τ with
      | nil => simp [tops_nil]
      | cons d τ ih =>
        rw [tops_cons, List.count_append,
          ih (fun x hx ↦ hτ1 x (List.mem_cons_of_mem d hx))
             (fun x hx ↦ hτ2 x (List.mem_cons_of_mem d hx)), Nat.add_zero]
        have hd := mem_allPadDominoes_iff.mp (hτ1 d List.mem_cons_self)
        have hno := hτ2 d List.mem_cons_self
        rcases hd with hcore | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩
        · exact List.count_eq_zero.mpr (isCoreDom_props hcore).2.1.1
        · exact absurd rfl (hno.1 a)
        · simp
        · simp
        · exact absurd rfl (hno.2 a)
    have hH0 : (bottoms σ).count .markH = 0 := by
      have hc := congrArg (List.count .markH) heq
      rw [List.count_append, hH_le σ hσ hno_first_single] at hc
      have h0 : (w.reverse.map (PadSym.out (N := G.NT))).count .markH = 0 :=
        List.count_eq_zero.mpr (by simp)
      omega
    intro d hd a heqd
    subst heqd
    obtain ⟨σ₁, σ₂, rfl⟩ := List.append_of_mem hd
    rw [bottoms_append, bottoms_cons, List.count_append, List.count_append] at hH0
    simp at hH0
  have hlen_noE : ∀ τ : List (Domino (PadSym T G.NT)),
      (∀ d ∈ τ, d ∈ σ) → PadSym.markE ∉ bottoms τ →
      (bottoms τ).length ≤ (tops τ).length := by
    intro τ hτ hnoE
    induction τ with
    | nil =>
      rw [tops_nil, bottoms_nil]
    | cons d τ ih =>
      rw [tops_cons, bottoms_cons, List.length_append, List.length_append]
      rw [bottoms_cons, List.mem_append, not_or] at hnoE
      have h1 := ih (fun x hx ↦ hτ x (List.mem_cons_of_mem d hx)) hnoE.2
      have hd_mem := hτ d List.mem_cons_self
      have hd := mem_allPadDominoes_iff.mp (hσ d hd_mem)
      rcases hd with hcore | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩
      · rcases (isCoreDom_props hcore).2.2.2 with ⟨-, hb⟩ | ⟨-, -, hle⟩
        · rcases hb with hb | hb <;> simp [hb] at hnoE
        · omega
      · exact absurd rfl ((hno_first_single _ hd_mem).1 a)
      · simp; omega
      · exact absurd rfl (hno_last _ hd_mem a)
      · exact absurd rfl ((hno_first_single _ hd_mem).2 a)
  by_cases hE : PadSym.markE ∈ bottoms σ
  · have hmem : ∃ d ∈ σ, PadSym.markE ∈ d.bottom := by
      simpa [bottoms, List.mem_flatMap] using hE
    obtain ⟨σ₁, d, σ₂, rfl, hdE, hσ₁⟩ := List.exists_eq_append_cons_of_exists_mem hmem
    have hnotE_bot1 : PadSym.markE ∉ bottoms σ₁ := by
      intro hm
      obtain ⟨x, hx, hxm⟩ := List.mem_flatMap.mp hm
      exact hσ₁ x hx hxm
    have hnotE_top1 : PadSym.markE ∉ tops σ₁ := by
      intro hm
      obtain ⟨x, hx, hxm⟩ := List.mem_flatMap.mp hm
      have hx_mem : x ∈ σ₁ ++ d :: σ₂ := by simp [hx]
      rcases mem_allPadDominoes_iff.mp (hσ x hx_mem) with
        hcore | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩
      · rcases (isCoreDom_props hcore).2.2.2 with ⟨-, hb⟩ | ⟨hnt, -, -⟩
        · rcases hb with hb | hb <;> exact hσ₁ x hx (by simp [hb])
        · exact hnt hxm
      · exact absurd rfl ((hno_first_single _ hx_mem).1 a)
      · simp at hxm
      · exact absurd rfl (hno_last _ hx_mem a)
      · exact absurd rfl ((hno_first_single _ hx_mem).2 a)
    have hd_mem : d ∈ σ₁ ++ d :: σ₂ := by simp
    obtain ⟨hdtop, r, hr_eq⟩ : ∃ (ht : d.top = [.markE]) (r : List (PadSym T G.NT)),
        d.bottom = .markE :: r := by
      rcases mem_allPadDominoes_iff.mp (hσ d hd_mem) with
        hcore | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩
      · rcases (isCoreDom_props hcore).2.2.2 with ⟨ht, hb⟩ | ⟨-, hnb, -⟩
        · rcases hb with hb | hb
          · exact ⟨ht, [], hb⟩
          · exact ⟨ht, [.blank], hb⟩
        · exact absurd hdE hnb
      · exact absurd rfl ((hno_first_single _ hd_mem).1 a)
      · simp at hdE
      · exact absurd rfl (hno_last _ hd_mem a)
      · exact absurd rfl ((hno_first_single _ hd_mem).2 a)
    have hsplit : (w.reverse.map .out ++ tops σ₁) ++ .markE :: tops σ₂ =
        bottoms σ₁ ++ .markE :: (r ++ bottoms σ₂) := by
      simpa [tops_append, tops_cons, bottoms_append, bottoms_cons, hdtop, hr_eq,
        List.append_assoc] using heq
    have hno_lhs : PadSym.markE ∉ w.reverse.map .out ++ tops σ₁ := by
      simp [hnotE_top1]
    obtain ⟨hpref, -⟩ := (List.append_cons_inj_of_notMem_prefix hno_lhs hnotE_bot1).mp hsplit
    have hlen1 := hlen_noE σ₁ (fun x hx ↦ by simp [hx]) hnotE_bot1
    have hlen_eq := congrArg List.length hpref
    simp only [List.length_append, List.length_map, List.length_reverse] at hlen_eq
    have hwpos : 0 < w.length := List.length_pos_iff.mpr hw
    omega
  · have hlen := hlen_noE σ (fun _ hx ↦ hx) hE
    have hlen_eq := congrArg List.length heq
    simp only [List.length_append, List.length_map, List.length_reverse] at hlen_eq
    have hwpos : 0 < w.length := List.length_pos_iff.mpr hw
    omega

/-- Soundness for the `Rule (iv-a)` equation
`(w.reverse.map .out) ++ tops σ = bottoms σ ++ [.markE, .workNT G.initial]`. -/
private theorem mem_language_of_domino_eq {T : Type*} {G : Type0Grammar T}
    {w : List T} {σ : List (Domino (PadSym T G.NT))}
    (hσ : ∀ d ∈ σ, d ∈ allPadDominoes G)
    (heq : w.reverse.map .out ++ tops σ = bottoms σ ++ [.markE, .workNT G.initial]) :
    w ∈ G.language := by
  classical
  have hE_eq : (tops σ).count .markE = (bottoms σ).count .markE + 1 := by
    have hc := congrArg (List.count .markE) heq
    have h0 : (w.reverse.map (PadSym.out (N := G.NT))).count .markE = 0 :=
      List.count_eq_zero.mpr (by simp)
    rw [List.count_append, List.count_append, h0, List.count_cons_self,
      List.count_cons_of_ne (by simp), List.count_nil] at hc
    omega
  have hex_FS : ∃ d ∈ σ, (∃ a : T, d = ⟨[.markH, .markE, .workT a], [.out a]⟩) ∨
      (∃ a : T, d = ⟨[.markH, .markE, .workT a], [.out a, .markH]⟩) := by
    by_contra hno
    push Not at hno
    have hle : ∀ τ : List (Domino (PadSym T G.NT)),
        (∀ d ∈ τ, d ∈ σ) → (tops τ).count .markE ≤ (bottoms τ).count .markE := by
      intro τ hτ
      induction τ with
      | nil =>
        rw [tops_nil, bottoms_nil]
      | cons d τ ih =>
        rw [tops_cons, bottoms_cons, List.count_append, List.count_append]
        have h1 := ih (fun x hx ↦ hτ x (List.mem_cons_of_mem d hx))
        have hd_mem := hτ d List.mem_cons_self
        rcases mem_allPadDominoes_iff.mp (hσ d hd_mem) with
          hcore | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩
        · rcases (isCoreDom_props hcore).2.2.2 with ⟨ht, hb⟩ | ⟨hnt, hnb, -⟩
          · rcases hb with hb | hb <;> (simp [ht, hb]; omega)
          · rw [List.count_eq_zero.mpr hnt, List.count_eq_zero.mpr hnb]; omega
        · exact absurd rfl ((hno _ hd_mem).1 a)
        · simp; omega
        · simp; omega
        · exact absurd rfl ((hno _ hd_mem).2 a)
    have := hle σ (fun _ hx ↦ hx)
    omega
  obtain ⟨σ_pre, d_FS, σ_post, rfl, hdFS, -⟩ :=
    List.exists_eq_append_cons_of_exists_mem hex_FS
  have hrest_noFS : ∀ d ∈ σ_pre ++ σ_post,
      (∀ a : T, d ≠ ⟨[.markH, .markE, .workT a], [.out a]⟩) ∧
      (∀ a : T, d ≠ ⟨[.markH, .markE, .workT a], [.out a, .markH]⟩) := by
    have hE1 := count_markE_le (fun x hx ↦ hσ x (by simp [hx])) (σ := σ_pre)
    have hE2 := count_markE_le (fun x hx ↦ hσ x (by simp [hx])) (σ := σ_post)
    rw [tops_append, tops_cons, bottoms_append, bottoms_cons,
      List.count_append, List.count_append, List.count_append, List.count_append] at hE_eq
    have hdE : d_FS.top.count .markE = 1 ∧ d_FS.bottom.count .markE = 0 := by
      rcases hdFS with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp
    have hE_pre : (tops σ_pre).count .markE = (bottoms σ_pre).count .markE := by omega
    have hE_post : (tops σ_post).count .markE = (bottoms σ_post).count .markE := by omega
    intro d hd
    have hbal : ∀ τ : List (Domino (PadSym T G.NT)),
        (∀ x ∈ τ, x ∈ allPadDominoes G) →
        (tops τ).count .markE = (bottoms τ).count .markE →
        ∀ x ∈ τ, (∀ a : T, x ≠ ⟨[.markH, .markE, .workT a], [.out a]⟩) ∧
          (∀ a : T, x ≠ ⟨[.markH, .markE, .workT a], [.out a, .markH]⟩) := by
      intro τ hτ hbal x hx
      obtain ⟨τ₁, τ₂, rfl⟩ := List.append_of_mem hx
      have ha1 := count_markE_le (fun y hy ↦ hτ y (by simp [hy])) (σ := τ₁)
      have ha2 := count_markE_le (fun y hy ↦ hτ y (by simp [hy])) (σ := τ₂)
      rw [tops_append, tops_cons, bottoms_append, bottoms_cons,
        List.count_append, List.count_append, List.count_append, List.count_append] at hbal
      constructor <;> (intro a heqx; subst heqx; simp at hbal; omega)
    rcases List.mem_append.mp hd with hd | hd
    · exact hbal σ_pre (fun x hx ↦ hσ x (by simp [hx])) hE_pre d hd
    · exact hbal σ_post (fun x hx ↦ hσ x (by simp [hx])) hE_post d hd
  have hH_top_zero : ∀ τ : List (Domino (PadSym T G.NT)),
      (∀ x ∈ τ, x ∈ allPadDominoes G) →
      (∀ x ∈ τ, (∀ a : T, x ≠ ⟨[.markH, .markE, .workT a], [.out a]⟩) ∧
        (∀ a : T, x ≠ ⟨[.markH, .markE, .workT a], [.out a, .markH]⟩)) →
      PadSym.markH ∉ tops τ := by
    intro τ hτ hno hm
    obtain ⟨x, hx, hxm⟩ := List.mem_flatMap.mp hm
    rcases mem_allPadDominoes_iff.mp (hτ x hx) with
      hcore | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩
    · exact (isCoreDom_props hcore).2.1.1 hxm
    · exact absurd rfl ((hno _ hx).1 a)
    · simp at hxm
    · simp at hxm
    · exact absurd rfl ((hno _ hx).2 a)
  have hH_pre_top : PadSym.markH ∉ tops σ_pre :=
    hH_top_zero σ_pre (fun x hx ↦ hσ x (by simp [hx]))
      (fun x hx ↦ hrest_noFS x (List.mem_append_left _ hx))
  have hH_post_top : PadSym.markH ∉ tops σ_post :=
    hH_top_zero σ_post (fun x hx ↦ hσ x (by simp [hx]))
      (fun x hx ↦ hrest_noFS x (List.mem_append_right _ hx))
  have hH_bot_count : (bottoms (σ_pre ++ d_FS :: σ_post)).count .markH = 1 := by
    have hc := congrArg (List.count .markH) heq
    have h0 : (w.reverse.map (PadSym.out (N := G.NT))).count .markH = 0 :=
      List.count_eq_zero.mpr (by simp)
    have h1 : (tops σ_pre).count .markH = 0 := List.count_eq_zero.mpr hH_pre_top
    have h2 : (tops σ_post).count .markH = 0 := List.count_eq_zero.mpr hH_post_top
    have h3 : d_FS.top.count .markH = 1 := by
      rcases hdFS with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp
    rw [List.count_append, tops_append, tops_cons, List.count_append, List.count_append,
      List.count_append, h0, h1, h2, h3, List.count_cons_of_ne (by simp),
      List.count_cons_of_ne (by simp), List.count_nil] at hc
    omega
  have hH_mem_bot : PadSym.markH ∈ bottoms (σ_pre ++ d_FS :: σ_post) :=
    List.count_pos_iff.mp (by omega)
  have hH_mem_d : ∃ d ∈ σ_pre ++ d_FS :: σ_post, PadSym.markH ∈ d.bottom :=
    List.mem_flatMap.mp hH_mem_bot
  obtain ⟨τ₁, d_H, τ₂, hσ_eq, hdH, hτ₁_noH⟩ := List.exists_eq_append_cons_of_exists_mem hH_mem_d
  have hnoH_bot_τ₁ : PadSym.markH ∉ bottoms τ₁ := by
    intro hm
    obtain ⟨x, hx, hxm⟩ := List.mem_flatMap.mp hm
    exact hτ₁_noH x hx hxm
  obtain ⟨a_H, ha_H_bot⟩ : ∃ a : T, d_H.bottom = [.out a, .markH] := by
    have hdH_mem : d_H ∈ σ_pre ++ d_FS :: σ_post := by rw [hσ_eq]; simp
    rcases mem_allPadDominoes_iff.mp (hσ d_H hdH_mem) with
      hcore | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩
    · exact absurd hdH (isCoreDom_props hcore).2.1.2
    · simp at hdH
    · simp at hdH
    · exact ⟨a, rfl⟩
    · exact ⟨a, rfl⟩
  obtain ⟨a_FS, hdFS_top⟩ : ∃ a : T, d_FS.top = [.markH, .markE, .workT a] := by
    rcases hdFS with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> exact ⟨a, rfl⟩
  have hsplitH : (w.reverse.map .out ++ tops σ_pre) ++ .markH ::
      ([.markE, .workT a_FS] ++ tops σ_post) =
      (bottoms τ₁ ++ [.out a_H]) ++ .markH ::
      (bottoms τ₂ ++ [.markE, .workNT G.initial]) := by
    have h' := heq
    conv_rhs at h' => rw [hσ_eq]
    simpa [tops_append, tops_cons, bottoms_append, bottoms_cons, hdFS_top, ha_H_bot,
      List.append_assoc] using h'
  have hnoH_lhs : PadSym.markH ∉ w.reverse.map .out ++ tops σ_pre := by
    simp [hH_pre_top]
  have hnoH_rhs : PadSym.markH ∉ bottoms τ₁ ++ [.out a_H] := by
    simp [hnoH_bot_τ₁]
  obtain ⟨hprefH, hsufH⟩ := (List.append_cons_inj_of_notMem_prefix hnoH_lhs hnoH_rhs).mp hsplitH
  have htops_pre_nil : tops σ_pre = [] := by
    cases htp : tops σ_pre with
    | nil => rfl
    | cons y ys =>
      have hlast := congrArg List.getLast? hprefH
      rw [htp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y ys),
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil y ys)]
        at hlast
      have hlast' := Option.some.inj hlast
      have hmem : PadSym.out a_H ∈ tops σ_pre := by
        rw [htp, ← hlast']
        exact List.getLast_mem (List.cons_ne_nil y ys)
      exact absurd hmem (no_out_in_tops (fun x hx ↦ hσ x (by simp [hx])) a_H)
  have hσ_pre_nil : σ_pre = [] := by
    cases σ_pre with
    | nil => rfl
    | cons d₀ σ₀ =>
      exfalso
      rw [tops_cons, List.append_eq_nil_iff] at htops_pre_nil
      have hd₀ := mem_allPadDominoes_iff.mp (hσ d₀ (by simp))
      rcases hd₀ with (⟨hpad⟩ | ⟨x, -, rfl⟩) | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ |
          ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩
      · cases hpad with
        | grammar r _ =>
          obtain ⟨A, hA⟩ := r.hasNonterminal
          have hmem : PadSym.workNT A ∈
              List.replicate ((r.rhs.map toWork).reverse.length -
                (r.lhs.map toWork).reverse.length) .blank ++ (r.lhs.map toWork).reverse := by
            simp only [List.mem_append, List.mem_reverse, List.mem_map]
            exact Or.inr ⟨.nonterminal A, hA, by simp⟩
          dsimp only at htops_pre_nil
          rw [htops_pre_nil.1] at hmem
          simp at hmem
        | swapR _ _ => simp at htops_pre_nil
        | swapL _ _ => simp at htops_pre_nil
        | eraseBlankRule => simp at htops_pre_nil
        | genBlank => simp at htops_pre_nil
      · simp [copy] at htops_pre_nil
      · simp at htops_pre_nil
      · simp at htops_pre_nil
      · simp at htops_pre_nil
      · simp at htops_pre_nil
  subst hσ_pre_nil
  simp only [List.nil_append, tops_nil, List.append_nil] at hprefH hσ_eq heq hσ hrest_noFS
  simp only [List.nil_append] at hH_bot_count
  have hτ₂_no_out : ∀ a : T, PadSym.out a ∉ bottoms τ₂ := by
    intro a hm
    have h1 : PadSym.out a ∈ [.markE, .workT a_FS] ++ tops σ_post := by
      rw [hsufH]
      exact List.mem_append_left _ hm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with (h1 | h1) | h1
    · exact absurd h1 (by simp)
    · exact absurd h1 (by simp)
    · exact no_out_in_tops (fun x hx ↦ hσ x (List.mem_cons_of_mem d_FS hx)) a h1
  have hτ₂_core : ∀ d ∈ τ₂, IsCoreDom G d := by
    intro d hd
    have hd_mem : d ∈ d_FS :: σ_post := by rw [hσ_eq]; simp [hd]
    rcases mem_allPadDominoes_iff.mp (hσ d hd_mem) with
      hcore | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩
    · exact hcore
    · exact absurd (List.mem_flatMap.mpr ⟨_, hd, by simp⟩) (hτ₂_no_out a)
    · exact absurd (List.mem_flatMap.mpr ⟨_, hd, by simp⟩) (hτ₂_no_out a)
    · exact absurd (List.mem_flatMap.mpr ⟨_, hd, by simp⟩) (hτ₂_no_out a)
    · exact absurd (List.mem_flatMap.mpr ⟨_, hd, by simp⟩) (hτ₂_no_out a)
  cases τ₁ with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hσ_eq
    obtain ⟨rfl, rfl⟩ := hσ_eq
    have ha_eq : a_FS = a_H := by
      rcases hdFS with ⟨a, ha⟩ | ⟨a, ha⟩
      · rw [ha] at ha_H_bot; simp at ha_H_bot
      · rw [ha] at hdFS_top ha_H_bot
        have h1 : a = a_FS := by simpa using hdFS_top
        have h2 : a = a_H := by simpa using ha_H_bot
        exact h1.symm.trans h2
    subst ha_eq
    have hw_eq : w = [a_FS] := by
      simp only [bottoms_nil, List.nil_append] at hprefH
      have hrev : w.reverse = [a_FS] := by
        cases hwr : w.reverse with
        | nil => simp [hwr] at hprefH
        | cons x xs =>
          cases xs with
          | nil =>
            simp only [hwr, List.map_cons, List.map_nil, List.cons.injEq,
              PadSym.out.injEq] at hprefH
            simp [hprefH]
          | cons y ys => simp [hwr] at hprefH
      simpa using congrArg List.reverse hrev
    subst hw_eq
    have hpad := padRule_of_core_dominoes σ_post.length σ_post [.workT a_FS] rfl hτ₂_core (by simp)
      (by simpa [List.append_assoc] using hsufH)
    have hG := padRule_sound hpad
    rw [Type0Grammar.mem_language_iff]
    simpa using hG
  | cons d₀ τ₁' =>
    simp only [List.cons_append, List.cons.injEq] at hσ_eq
    obtain ⟨rfl, rfl⟩ := hσ_eq
    have hτ₁'_props : ∀ d ∈ τ₁',
        (∃ a : T, d = ⟨[.workT a], [.out a]⟩) ∨ (IsCoreDom G d ∧ d.bottom = []) := by
      intro d hd
      have hd_mem : d ∈ d_FS :: (τ₁' ++ d_H :: τ₂) := by simp [hd]
      have hbot_out : ∀ x ∈ d.bottom, ∃ a : T, x = .out a := by
        intro x hx
        have hm : x ∈ bottoms (d_FS :: τ₁') ++ [.out a_H] :=
          List.mem_append_left _ (by
            rw [bottoms_cons]
            exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨d, hd, hx⟩))
        rw [← hprefH, List.mem_map] at hm
        obtain ⟨a, -, rfl⟩ := hm
        exact ⟨a, rfl⟩
      rcases mem_allPadDominoes_iff.mp (hσ d hd_mem) with
        hcore | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩
      · refine Or.inr ⟨hcore, ?_⟩
        cases hdb : d.bottom with
        | nil => rfl
        | cons x xs =>
          obtain ⟨a, rfl⟩ := hbot_out x (by simp [hdb])
          exact absurd (by simp [hdb]) ((isCoreDom_props hcore).2.2.1 a).2
      · exact absurd rfl ((hrest_noFS _ (by simp [hd])).1 a)
      · exact Or.inl ⟨a, rfl⟩
      · obtain ⟨b, hb⟩ := hbot_out .markH (by simp)
        exact absurd hb (by simp)
      · exact absurd rfl ((hrest_noFS _ (by simp [hd])).2 a)
    have hdFS_eq : d_FS = ⟨[.markH, .markE, .workT a_FS], [.out a_FS]⟩ := by
      rcases hdFS with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · have : a = a_FS := by simpa using hdFS_top
        subst this; rfl
      · exfalso
        exact hτ₁_noH ⟨[.markH, .markE, .workT a], [.out a, .markH]⟩ List.mem_cons_self (by simp)
    have hdH_eq : d_H = ⟨[.workT a_H], [.out a_H, .markH]⟩ := by
      have hdH_mem : d_H ∈ d_FS :: (τ₁' ++ d_H :: τ₂) := by simp
      rcases mem_allPadDominoes_iff.mp (hσ d_H hdH_mem) with
        hcore | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩
      · exact absurd hdH (isCoreDom_props hcore).2.1.2
      · simp at hdH
      · simp at hdH
      · have : a = a_H := by simpa using ha_H_bot
        subst this; rfl
      · exact absurd rfl ((hrest_noFS _ (by simp)).2 a)
    have hτ₁'_sim :
        PadSym.markE ∉ tops τ₁' ∧
        ∀ (u : List T), bottoms τ₁' = u.map .out →
          Relation.ReflTransGen (Rewrites (PadRule G)) (tops τ₁') (u.map .workT) := by
      have hsim : ∀ τ : List (Domino (PadSym T G.NT)),
          (∀ d ∈ τ,
            (∃ a : T, d = ⟨[.workT a], [.out a]⟩) ∨ (IsCoreDom G d ∧ d.bottom = [])) →
          PadSym.markE ∉ tops τ ∧
          ∀ (u : List T), bottoms τ = u.map .out →
            Relation.ReflTransGen (Rewrites (PadRule G)) (tops τ) (u.map .workT) := by
        intro τ hτ
        induction τ with
        | nil =>
          refine ⟨by simp [tops_nil], fun u hu ↦ ?_⟩
          cases u with
          | nil => exact .refl
          | cons a u => simp [bottoms_nil] at hu
        | cons d τ ih =>
          obtain ⟨ihE, ihSim⟩ := ih (fun x hx ↦ hτ x (List.mem_cons_of_mem d hx))
          rcases hτ d List.mem_cons_self with ⟨a, rfl⟩ | ⟨hcore, hbot⟩
          · refine ⟨by simp [tops_cons, ihE], fun u hu ↦ ?_⟩
            cases u with
            | nil => simp [bottoms_cons] at hu
            | cons b u =>
              simp only [bottoms_cons, List.singleton_append, List.map_cons, List.cons.injEq,
                PadSym.out.injEq] at hu
              obtain ⟨rfl, hu'⟩ := hu
              simpa [tops_cons] using reflTransGen_rewrites_append_left (ihSim u hu') [.workT a]
          · have hnoE : PadSym.markE ∉ d.top := by
              rcases (isCoreDom_props hcore).2.2.2 with ⟨-, hb⟩ | ⟨hnt, -, -⟩
              · rcases hb with hb | hb <;> rw [hbot] at hb <;> simp at hb
              · exact hnt
            have herase : Relation.ReflTransGen (Rewrites (PadRule G)) d.top [] := by
              simpa [tops_cons, bottoms_cons, hbot, tops_nil, bottoms_nil] using
                reflTransGen_tops_bottoms (σ := [d]) (fun x hx ↦ by
                  simp only [List.mem_singleton] at hx
                  subst hx
                  exact (isCoreDom_props hcore).1)
            refine ⟨by simp [tops_cons, hnoE, ihE], fun u hu ↦ ?_⟩
            rw [bottoms_cons, hbot, List.nil_append] at hu
            have h1 := reflTransGen_rewrites_append_right herase (tops τ)
            rw [tops_cons]
            exact h1.trans (by simpa using ihSim u hu)
      exact hsim τ₁' hτ₁'_props
    have hbot_split : w.reverse.map .out = [.out a_FS] ++ bottoms τ₁' ++ [.out a_H] := by
      simpa [bottoms_cons, hdFS_eq, List.append_assoc] using hprefH
    obtain ⟨u_mid, hw_rev, hbot_mid⟩ :
        ∃ u_mid : List T, w.reverse = a_FS :: u_mid ++ [a_H] ∧ bottoms τ₁' = u_mid.map .out := by
      have hlen_w : 2 ≤ w.reverse.length := by
        have := congrArg List.length hbot_split
        simp only [List.length_map, List.length_append, List.length_singleton] at this
        omega
      cases hwr : w.reverse with
      | nil => simp [hwr] at hlen_w
      | cons x xs =>
        have hxne : xs ≠ [] := by
          rintro rfl
          simp [hwr] at hlen_w
        obtain ⟨u_mid, y, rfl⟩ := exists_snoc hxne
        rw [hwr, List.map_cons, List.map_append, List.map_singleton] at hbot_split
        simp only [List.cons_append, List.nil_append, List.cons.injEq,
          PadSym.out.injEq] at hbot_split
        obtain ⟨rfl, htail⟩ := hbot_split
        have htail_len := congrArg List.length htail
        simp only [List.length_append, List.length_singleton] at htail_len
        have hinit := congrArg (List.take (bottoms τ₁').length) htail
        rw [List.take_left] at hinit
        have hlen_u : (u_mid.map (PadSym.out (N := G.NT))).length = (bottoms τ₁').length := by
          simp only [List.length_map] at htail_len ⊢
          omega
        have htake_u : (u_mid.map (PadSym.out (N := G.NT)) ++ [PadSym.out y]).take
            (bottoms τ₁').length = u_mid.map .out := by
          rw [← hlen_u, List.take_left]
        rw [htake_u] at hinit
        have hdrop_u := congrArg (List.drop (bottoms τ₁').length) htail
        rw [List.drop_left, ← hlen_u, List.drop_left] at hdrop_u
        simp only [List.cons.injEq, PadSym.out.injEq, and_true] at hdrop_u
        subst hdrop_u
        exact ⟨u_mid, rfl, hinit.symm⟩
    set v := [.workT a_FS] ++ tops τ₁' ++ [.workT a_H]
    have hv_noE : PadSym.markE ∉ v := by simp [v, hτ₁'_sim.1]
    have hcore_eq : (.markE :: v) ++ tops τ₂ = bottoms τ₂ ++ [.markE, .workNT G.initial] := by
      simpa [v, tops_append, tops_cons, hdH_eq, List.append_assoc] using hsufH
    have hpad1 := padRule_of_core_dominoes τ₂.length τ₂ v rfl hτ₂_core hv_noE hcore_eq
    have hpad2 : Relation.ReflTransGen (Rewrites (PadRule G)) (.markE :: v)
        (.markE :: (w.reverse.map .workT)) := by
      have h1 := hτ₁'_sim.2 u_mid hbot_mid
      have h2 := reflTransGen_rewrites_append_right h1 [.workT a_H]
      have h3 := reflTransGen_rewrites_append_left h2 [.markE, .workT a_FS]
      simpa [v, hw_rev, List.append_assoc] using h3
    have hG := padRule_sound (hpad1.trans hpad2)
    have herase : (eraseBlank (.markE :: w.reverse.map (PadSym.workT (N := G.NT)))).reverse =
        w.map .terminal := by
      have h1 : ∀ l : List T, eraseBlank (l.map (PadSym.workT (N := G.NT))) = l.map .terminal := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih => simp [ih]
      rw [eraseBlank_cons_markE, h1 w.reverse, ← List.map_reverse, List.reverse_reverse]
    rw [Type0Grammar.mem_language_iff]
    rw [herase, eraseBlank_cons_markE, eraseBlank_cons_workNT, eraseBlank_nil,
      List.reverse_singleton] at hG
    exact hG

/-- Completeness: every nonempty word `w ∈ G.language` satisfies the `Rule (iv-a)` domino
equation. -/
private theorem exists_domino_eq_of_mem_language {T : Type*} {G : Type0Grammar T}
    {w : List T} (hw : w ∈ G.language) (hne : w ≠ []) :
    ∃ σ : List (Domino (PadSym T G.NT)),
      (∀ d ∈ σ, d ∈ allPadDominoes G) ∧
      w.reverse.map .out ++ tops σ = bottoms σ ++ [.markE, .workNT G.initial] := by
  have hder : G.Derives [.nonterminal G.initial] (w.map .terminal) := by
    rwa [Type0Grammar.mem_language_iff] at hw
  have hpad : Relation.ReflTransGen (Rewrites (PadRule G))
      [.markE, .workNT G.initial] (.markE :: (w.reverse.map .workT)) := by
    have h := padRule_complete (G := G) hder
    have hcomp : toWork (T := T) (N := G.NT) ∘ Symbol.terminal = PadSym.workT :=
      funext fun a ↦ toWork_terminal a
    have hmap : ((w.map (Symbol.terminal (N := G.NT))).map toWork).reverse =
        w.reverse.map .workT := by
      rw [List.map_map, hcomp, ← List.map_reverse]
    rwa [hmap] at h
  have hbuild : ∀ u : List (PadSym T G.NT),
      Relation.ReflTransGen (Rewrites (PadRule G)) [.markE, .workNT G.initial] u →
      (∀ x ∈ u, (∃ A ∈ usedNTs G, x = .workNT A) ∨ (∃ a ∈ usedTerms G, x = .workT a) ∨
        x = .blank ∨ x = .markE) ∧
      ∃ τ : List (Domino (PadSym T G.NT)),
        (∀ d ∈ τ, d ∈ allPadDominoes G) ∧
        u ++ tops τ = bottoms τ ++ [.markE, .workNT G.initial] := by
    intro u hu
    induction hu with
    | refl =>
      refine ⟨?_, [], fun _ h ↦ absurd h List.not_mem_nil, by simp [tops_nil, bottoms_nil]⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl ⟨G.initial, initial_mem_usedNTs G, rfl⟩
    | @tail u v _ hstep ih =>
      obtain ⟨hu_ok, τ, hτ, heq⟩ := ih
      obtain ⟨p, d, q, hd, rfl, rfl⟩ := hstep
      have hcopy_ok : ∀ l : List (PadSym T G.NT),
          (∀ x ∈ l, (∃ A ∈ usedNTs G, x = .workNT A) ∨ (∃ a ∈ usedTerms G, x = .workT a) ∨
            x = .blank ∨ x = .markE) →
          ∀ c ∈ l.map copy, c ∈ allPadDominoes G := by
        intro l hl c hc
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
        rw [mem_allPadDominoes_iff]
        exact Or.inl (.copyWork x (hl x hx) rfl)
      have hdbot_ok : ∀ x ∈ d.bottom,
          (∃ A ∈ usedNTs G, x = .workNT A) ∨ (∃ a ∈ usedTerms G, x = .workT a) ∨
            x = .blank ∨ x = .markE := by
        intro x hx
        cases hd with
        | grammar r hr =>
          simp only [List.mem_reverse, List.mem_map] at hx
          obtain ⟨s, hs, rfl⟩ := hx
          have hs' := mem_used_of_mem_rule G hr (List.mem_append_right _ hs)
          cases s with
          | nonterminal A =>
            exact Or.inl ⟨A, (isUsedSym_nonterminal A).mp hs', toWork_nonterminal A⟩
          | terminal a =>
            exact Or.inr (Or.inl ⟨a, (isUsedSym_terminal a).mp hs', toWork_terminal a⟩)
        | swapR y hy =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · rcases hy with hy | hy
            · exact Or.inl hy
            · exact Or.inr (Or.inl hy)
        | swapL y hy =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · rcases hy with hy | hy
            · exact Or.inl hy
            · exact Or.inr (Or.inl hy)
          · exact Or.inr (Or.inr (Or.inl rfl))
        | eraseBlankRule => simp at hx
        | genBlank =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inr (Or.inr (Or.inl rfl))
      have hv_ok : ∀ x ∈ p ++ d.bottom ++ q,
          (∃ A ∈ usedNTs G, x = .workNT A) ∨ (∃ a ∈ usedTerms G, x = .workT a) ∨
            x = .blank ∨ x = .markE := by
        intro x hx
        simp only [List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · exact hu_ok x (by simp [hx])
        · exact hdbot_ok x hx
        · exact hu_ok x (by simp [hx])
      refine ⟨hv_ok, (p.map copy ++ d :: q.map copy) ++ τ, ?_, ?_⟩
      · intro c hc
        simp only [List.mem_append, List.mem_cons] at hc
        rcases hc with (hc | rfl | hc) | hc
        · exact hcopy_ok p (fun x hx ↦ hu_ok x (by simp [hx])) c hc
        · exact mem_allPadDominoes_iff.mpr (Or.inl (.pad hd))
        · exact hcopy_ok q (fun x hx ↦ hu_ok x (by simp [hx])) c hc
        · exact hτ c hc
      · rw [tops_append, tops_append, tops_cons, tops_map_copy, tops_map_copy,
          bottoms_append, bottoms_append, bottoms_cons, bottoms_map_copy, bottoms_map_copy]
        simpa [List.append_assoc] using congrArg ((p ++ d.bottom ++ q) ++ ·) heq
  obtain ⟨-, τ, hτ, heq⟩ := hbuild _ hpad
  have hw_used : ∀ a ∈ w, a ∈ usedTerms G := fun a ha ↦
    (isUsedSym_terminal a).mp
      (mem_usedTerms_of_derives hder (.terminal a) (List.mem_map.mpr ⟨a, ha, rfl⟩))
  have hrev_ne : w.reverse ≠ [] := by simp [hne]
  cases hwr : w.reverse with
  | nil => exact absurd hwr hrev_ne
  | cons a₁ rest =>
    have ha₁ : a₁ ∈ usedTerms G := hw_used a₁ (by
      have : a₁ ∈ w.reverse := by rw [hwr]; simp
      simpa using this)
    cases rest with
    | nil =>
      let d_S : Domino (PadSym T G.NT) := ⟨[.markH, .markE, .workT a₁], [.out a₁, .markH]⟩
      refine ⟨d_S :: τ, ?_, ?_⟩
      · intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact mem_allPadDominoes_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a₁, ha₁, rfl⟩))))
        · exact hτ d hd
      · rw [hwr] at heq
        simpa [d_S, tops_cons, bottoms_cons, List.append_assoc] using
          congrArg ([.out a₁, .markH] ++ ·) heq
    | cons a₂ rest' =>
      obtain ⟨u_mid, a_last, hrest_eq⟩ := exists_snoc (List.cons_ne_nil a₂ rest')
      have hu_mid : ∀ a ∈ u_mid, a ∈ usedTerms G := fun a ha ↦
        hw_used a (by
          have : a ∈ w.reverse := by rw [hwr, hrest_eq]; simp [ha]
          simpa using this)
      have ha_last : a_last ∈ usedTerms G := hw_used a_last (by
        have : a_last ∈ w.reverse := by rw [hwr, hrest_eq]; simp
        simpa using this)
      let d_F : Domino (PadSym T G.NT) := ⟨[.markH, .markE, .workT a₁], [.out a₁]⟩
      let ds_M : List (Domino (PadSym T G.NT)) :=
        u_mid.map fun a ↦ ⟨[.workT a], [.out a]⟩
      let d_L : Domino (PadSym T G.NT) := ⟨[.workT a_last], [.out a_last, .markH]⟩
      have htops_M : tops ds_M = u_mid.map .workT := by
        have h : ∀ l : List T,
            tops (l.map fun a ↦ (⟨[.workT a], [.out a]⟩ : Domino (PadSym T G.NT))) =
              l.map .workT := by
          intro l
          induction l with
          | nil => rfl
          | cons b bs ih => simp [tops_cons, ih]
        exact h u_mid
      have hbots_M : bottoms ds_M = u_mid.map .out := by
        have h : ∀ l : List T,
            bottoms (l.map fun a ↦ (⟨[.workT a], [.out a]⟩ : Domino (PadSym T G.NT))) =
              l.map .out := by
          intro l
          induction l with
          | nil => rfl
          | cons b bs ih => simp [bottoms_cons, ih]
        exact h u_mid
      refine ⟨(d_F :: ds_M ++ [d_L]) ++ τ, ?_, ?_⟩
      · intro d hd
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with ((rfl | hd) | rfl) | hd
        · exact mem_allPadDominoes_iff.mpr (Or.inr (Or.inl ⟨a₁, ha₁, rfl⟩))
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd
          exact mem_allPadDominoes_iff.mpr (Or.inr (Or.inr (Or.inl ⟨b, hu_mid b hb, rfl⟩)))
        · exact mem_allPadDominoes_iff.mpr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨a_last, ha_last, rfl⟩))))
        · exact hτ d hd
      · rw [hwr, hrest_eq] at heq
        rw [hrest_eq]
        simp only [tops_append, tops_cons, tops_nil, bottoms_append, bottoms_cons, bottoms_nil,
          htops_M, hbots_M, d_F, d_L, List.append_nil, List.map_cons, List.map_append,
          List.append_assoc] at heq ⊢
        simpa [List.append_assoc] using heq

/-- Lemma 2.4 (`lemma:geffert`, Geffert normal form): for every type-0 grammar `G`, there exists
an equivalent type-0 grammar `G'` in the third Geffert normal form (`G'.language = G.language`). -/
theorem exists_thirdGeffertNormalForm {T : Type*} (G : Type0Grammar T) :
    ∃ G' : Type0Grammar T, IsThirdGeffertNormalForm G' ∧ G'.language = G.language := by
  classical
  let elems := padElems G
  let termRules : List (List Bool × T) :=
    (usedTerms G).map fun a ↦ (encodeSym elems (.out a), a)
  let midRules : List (List Bool × List Bool) :=
    (allPadDominoes G).map fun d ↦ (encodeWord elems d.top, encodeWord elems d.bottom)
  let eMain : List Bool × List Bool :=
    ([], encodeWord elems [.markE, .workNT G.initial])
  let endRules : List (List Bool × List Bool) :=
    if [] ∈ G.language then [eMain, ([], [])] else [eMain]
  let G' := mkGeffertGrammar termRules midRules endRules
  refine ⟨G', mkGeffertGrammar_isThirdGeffertNormalForm termRules midRules endRules, ?_⟩
  ext w
  rw [mem_mkGeffertGrammar_language_iff]
  constructor
  · rintro ⟨us, ms, e, he, htw, hm, hbits⟩
    have hterm_eq : (∀ a ∈ w, a ∈ usedTerms G) ∧
        us.flatten = encodeWord elems (w.reverse.map .out) := by
      have haux : ∀ (us : List (List Bool)) (l : List T),
          List.Forall₂ (fun u a ↦ (u, a) ∈ termRules) us l →
          (∀ a ∈ l, a ∈ usedTerms G) ∧ us.flatten = encodeWord elems (l.map .out) := by
        intro us l h
        induction h with
        | nil => exact ⟨by simp, by simp⟩
        | @cons u a us l hua _ ih =>
          simp only [termRules, List.mem_map, Prod.mk.injEq] at hua
          obtain ⟨b, hb, rfl, rfl⟩ := hua
          refine ⟨fun x hx ↦ ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact hb
            · exact ih.1 x hx
          · simp [ih.2]
      obtain ⟨h1, h2⟩ := haux us w.reverse htw
      exact ⟨fun a ha ↦ h1 a (by simpa using ha), h2⟩
    have hms_lift : ∃ σ : List (Domino (PadSym T G.NT)),
        (∀ d ∈ σ, d ∈ allPadDominoes G) ∧
        (ms.map Prod.fst).flatten = encodeWord elems (tops σ) ∧
        (ms.map Prod.snd).flatten = encodeWord elems (bottoms σ) := by
      clear hbits hterm_eq
      induction ms with
      | nil => exact ⟨[], by simp, by simp [tops_nil], by simp [bottoms_nil]⟩
      | cons m ms ih =>
        obtain ⟨σ, hσ, h1, h2⟩ := ih (fun x hx ↦ hm x (List.mem_cons_of_mem m hx))
        have hm0 := hm m List.mem_cons_self
        simp only [midRules, List.mem_map] at hm0
        obtain ⟨d, hd, rfl⟩ := hm0
        exact ⟨d :: σ, fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hd
          · exact hσ x hx,
          by simp [tops_cons, encodeWord_append, h1],
          by simp [bottoms_cons, encodeWord_append, h2]⟩
    obtain ⟨σ, hσ, htop_enc, hbot_enc⟩ := hms_lift
    have hmem_w : ∀ x ∈ w.reverse.map (PadSym.out (N := G.NT)), x ∈ elems := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact out_mem_padElems (hterm_eq.1 a (by simpa using ha))
    have hmem_tops : ∀ x ∈ tops σ, x ∈ elems := by
      intro x hx
      obtain ⟨d, hd, hxd⟩ := List.mem_flatMap.mp hx
      exact (allPadDominoes_mem_padElems G (hσ d hd)).1 x hxd
    have hmem_bots : ∀ x ∈ bottoms σ, x ∈ elems := by
      intro x hx
      obtain ⟨d, hd, hxd⟩ := List.mem_flatMap.mp hx
      exact (allPadDominoes_mem_padElems G (hσ d hd)).2 x hxd
    have hmem_end : ∀ x ∈ ([.markE, .workNT G.initial] : List (PadSym T G.NT)), x ∈ elems := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (markers_mem_padElems G).2.1
      · exact workNT_mem_padElems (initial_mem_usedNTs G)
    rw [hterm_eq.2, htop_enc, hbot_enc] at hbits
    by_cases hε : [] ∈ G.language
    · simp only [endRules, hε, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · have hbits' : encodeWord elems (w.reverse.map .out ++ tops σ) =
            encodeWord elems (bottoms σ ++ [.markE, .workNT G.initial]) := by
          simpa [eMain, encodeWord_append] using hbits
        have hdom := encodeWord_injective elems
          (fun x hx ↦ by
            rcases List.mem_append.mp hx with hx | hx
            · exact hmem_w x hx
            · exact hmem_tops x hx)
          (fun x hx ↦ by
            rcases List.mem_append.mp hx with hx | hx
            · exact hmem_bots x hx
            · exact hmem_end x hx)
          hbits'
        exact mem_language_of_domino_eq hσ hdom
      · by_cases hw0 : w = []
        · subst hw0; exact hε
        · have hbits' : encodeWord elems (w.reverse.map .out ++ tops σ) =
              encodeWord elems (bottoms σ) := by
            simpa [encodeWord_append] using hbits
          have hdom := encodeWord_injective elems
            (fun x hx ↦ by
              rcases List.mem_append.mp hx with hx | hx
              · exact hmem_w x hx
              · exact hmem_tops x hx)
            hmem_bots hbits'
          exact False.elim (not_endNil_of_ne_nil hw0 hσ hdom)
    · simp only [endRules, hε, ↓reduceIte, List.mem_singleton] at he
      subst he
      have hbits' : encodeWord elems (w.reverse.map .out ++ tops σ) =
          encodeWord elems (bottoms σ ++ [.markE, .workNT G.initial]) := by
        simpa [eMain, encodeWord_append] using hbits
      have hdom := encodeWord_injective elems
        (fun x hx ↦ by
          rcases List.mem_append.mp hx with hx | hx
          · exact hmem_w x hx
          · exact hmem_tops x hx)
        (fun x hx ↦ by
          rcases List.mem_append.mp hx with hx | hx
          · exact hmem_bots x hx
          · exact hmem_end x hx)
        hbits'
      exact mem_language_of_domino_eq hσ hdom
  · intro hw
    by_cases hw0 : w = []
    · subst hw0
      refine ⟨[], [], ([], []), ?_, List.Forall₂.nil, by simp, by simp⟩
      simp [endRules, hw]
    · obtain ⟨σ, hσ, hdom⟩ := exists_domino_eq_of_mem_language hw hw0
      have hder : G.Derives [.nonterminal G.initial] (w.map .terminal) := by
        rwa [Type0Grammar.mem_language_iff] at hw
      have hw_used : ∀ a ∈ w, a ∈ usedTerms G := fun a ha ↦
        (isUsedSym_terminal a).mp
          (mem_usedTerms_of_derives hder (.terminal a) (List.mem_map.mpr ⟨a, ha, rfl⟩))
      let us := w.reverse.map fun a ↦ encodeSym elems (.out a)
      let ms := σ.map fun d ↦ (encodeWord elems d.top, encodeWord elems d.bottom)
      refine ⟨us, ms, eMain, ?_, ?_, ?_, ?_⟩
      · by_cases hε : [] ∈ G.language <;> simp [endRules, hε]
      · refine List.forall₂_map_left_iff.mpr (List.forall₂_iff_get.mpr ⟨rfl, fun i hi _ ↦ ?_⟩)
        simp only [termRules, List.mem_map, Prod.mk.injEq]
        refine ⟨w.reverse[i], hw_used _ (by simp), rfl, rfl⟩
      · intro m hm
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
        exact List.mem_map.mpr ⟨d, hσ d hd, rfl⟩
      · have hus : us.flatten = encodeWord elems (w.reverse.map .out) := by
          have h : ∀ l : List T,
              (l.map fun a ↦ encodeSym elems (.out a)).flatten =
                encodeWord elems (l.map .out) := by
            intro l
            induction l with
            | nil => simp
            | cons a l ih => simp [ih]
          exact h w.reverse
        have hms1 : (ms.map Prod.fst).flatten = encodeWord elems (tops σ) := by
          have h : ∀ τ : List (Domino (PadSym T G.NT)),
              ((τ.map fun d ↦ (encodeWord elems d.top, encodeWord elems d.bottom)).map
                Prod.fst).flatten = encodeWord elems (tops τ) := by
            intro τ
            induction τ with
            | nil => simp [tops_nil]
            | cons d τ ih =>
              simp only [List.map_cons, List.flatten_cons, tops_cons, encodeWord_append, ih]
          exact h σ
        have hms2 : (ms.map Prod.snd).flatten = encodeWord elems (bottoms σ) := by
          have h : ∀ τ : List (Domino (PadSym T G.NT)),
              ((τ.map fun d ↦ (encodeWord elems d.top, encodeWord elems d.bottom)).map
                Prod.snd).flatten = encodeWord elems (bottoms τ) := by
            intro τ
            induction τ with
            | nil => simp [bottoms_nil]
            | cons d τ ih =>
              simp only [List.map_cons, List.flatten_cons, bottoms_cons, encodeWord_append, ih]
          exact h σ
        rw [hus, hms1, hms2]
        simpa [eMain, encodeWord_append] using congrArg (encodeWord elems) hdom

end Papers.arxiv_2208_14728
