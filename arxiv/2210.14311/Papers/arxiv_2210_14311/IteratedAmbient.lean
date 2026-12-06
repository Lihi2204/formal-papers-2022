module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Bowen, "Composite Ramsey theorems via
   trees", arXiv:2210.14311, https://arxiv.org/abs/2210.14311, DOI:
   https://doi.org/10.19086/da.165253. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14311.IteratedTree

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Ambient Iterated Composite Ramsey Theorem for `arxiv-2210.14311`

This module proves the ambient preservation theorem `prop_iterated_full_ambient` for the
inductive `IsAmbientCompositeRamsey` invariant under `compositeFamily` (the ambient core of
Proposition 4.5 / Theorem 1.2 point (2)).

## Main declarations

- `Papers.«arxiv-2210.14311».prop_iterated_full_ambient`: preservation of
  `IsAmbientCompositeRamsey` under `compositeFamily` for any evaluation-closed family `ℬ`.

## Source correspondence

- `main.tex` (`arXiv:2210.14311`, lines 478–516):
  - Proposition 4.5 (`prop iterated full`): ambient `IsAmbientCompositeRamsey` preservation step
    used in Theorem 1.2 (`thmMain`).
-/

namespace Papers.arxiv_2210_14311

public section

noncomputable section

private lemma focusing_core {n R : ℕ} (hR : 1 ≤ R)
    (P_ext : Finset (PolyAmbient (n + 1))) (c : PolySpace n → Fin R)
    (stepPair : Finset (PolySpace n) → Finset (PolySpace (n + 1)) × Finset (PolySpace (n + 1)))
    (hPair_sub : ∀ 𝒟, (stepPair 𝒟).1 ⊆ (stepPair 𝒟).2)
    (stepInv : Finset (PolySpace n) → Finset (PolySpace (n + 1)) → PolySpace (n + 1) → Prop)
    (hPick : ∀ (𝒟 : Finset (PolySpace n)) (col_fn : PolySpace (n + 1) → Fin R),
      ∃ S ⊆ (stepPair 𝒟).1, ∃ q ∈ S, ∃ γ : Fin R,
        (∀ p ∈ S, col_fn p = γ) ∧ stepInv 𝒟 S q) :
    ∃ (P W : ℕ → Finset (PolySpace (n + 1))) (d : ℕ → PolySpace n)
      (ev : ℕ → PolySpace (n + 1) → PolySpace n)
      (i j' : ℕ) (_ : i ≤ j') (hj'R : j' < R)
      (q_fin : Fin R → PolySpace (n + 1)) (S_j' : Finset (PolySpace (n + 1)))
      (col : Fin R) (X_out : Set (PolySpace n))
      (evP : PolyAmbient (n + 1) → PolySpace n → PolyAmbient n),
      (P j', W j') = stepPair (iterDenomSet P ev j') ∧
      P j' ⊆ W j' ∧
      S_j' ⊆ P j' ∧
      stepInv (iterDenomSet P ev j') S_j' (q_fin ⟨j', hj'R⟩) ∧
      (∀ u : Fin R, q_fin u ∈ P u.1) ∧
      (i < j' → prefixProd ev q_fin i (j' - 1) ∈ iterDenomSet P ev j') ∧
      (∀ x ∈ W j', evalFrac x.1 (d j').1 = ambientToFrac n (ev j' x).1 ∧
        ambientToFrac n (ev j' x).1 ≠ 1) ∧
      Set.InjOn (ev j') (W j' : Set (PolySpace (n + 1))) ∧
      X_out.Infinite ∧
      (∀ x ∈ X_out, c x = col) ∧
      (let scale : PolySpace n → PolySpace n :=
        fun y ↦ if i < j' then prefixProd ev q_fin i (j' - 1) * y else y
      (∀ x ∈ X_out, ∀ s ∈ S_j', c (x * scale (ev j' s)) = col) ∧
      (∀ p ∈ P_ext, ∀ s ∈ S_j',
        evalFrac p (scale (ev j' s)).1 = ambientToFrac n (evP p (scale (ev j' s))) ∧
        (IsPosPoly p → IsPosPoly (evP p (scale (ev j' s))))) ∧
      (∀ x ∈ X_out, ∀ s ∈ S_j', ∀ p ∈ P_ext,
        ∃ y : PolySpace n, y.1 = x.1 + evP p (scale (ev j' s)) ∧ c y = col)) := by
  classical
  obtain ⟨col₀, P, W, d, ev, w, A, A', hPW, hA'_ps, hA'_col, hA'_sub, hA'_A, hev_eq, hev_inj,
    hw_eq, hA_shift, hA'_mono⟩ := buildFocusingTree_ne_one hR hR P_ext c stepPair
  let A_root : Set (PolySpace n) := A' (R - 1)
  have hA_root_inf : A_root.Infinite := isAddPiecewiseSyndeticSet_infinite hA'_ps
  let a₀ : PolySpace n := hA_root_inf.nonempty.some
  have ha₀ : a₀ ∈ A_root := hA_root_inf.nonempty.some_mem
  have hFocus : ∀ m : ℕ, m ≤ R →
      ∃ (q_sp : ℕ → PolySpace (n + 1)) (γ : ℕ → Fin R)
        (S_sp : ℕ → Finset (PolySpace (n + 1))),
        (∀ r < m, q_sp r ∈ S_sp r ∧ S_sp r ⊆ P r ∧
          stepInv (iterDenomSet P ev r) (S_sp r) (q_sp r) ∧
          ∀ p ∈ S_sp r,
            c (a₀ * prefixProd ev
              (fun u : Fin (r + 1) ↦ if u.1 < r then q_sp u.1 else p) 0 r) = γ r) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨fun _ ↦ polySpaceDefault (n + 1), fun _ ↦ col₀, fun _ ↦ ∅,
        fun _ hr ↦ absurd hr (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨q_sp, γ, S_sp, hsp⟩ := ih (Nat.le_of_succ_le hm)
      have hmR : m < R := hm
      let col_fn : PolySpace (n + 1) → Fin R := fun p ↦
        c (a₀ * prefixProd ev (fun u : Fin (m + 1) ↦ if u.1 < m then q_sp u.1 else p) 0 m)
      obtain ⟨S_m, hSm_sub, q_m, hqm_mem, γ_m, hSm_col, hSm_wit⟩ :=
        hPick (iterDenomSet P ev m) col_fn
      have hPm_eq : P m = (stepPair (iterDenomSet P ev m)).1 := congrArg Prod.fst (hPW m hmR)
      refine ⟨fun r ↦ if r = m then q_m else q_sp r,
        fun r ↦ if r = m then γ_m else γ r,
        fun r ↦ if r = m then S_m else S_sp r, fun r hr ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
      · have hne : r ≠ m := Nat.ne_of_lt hlt
        simp only [hne, ↓reduceIte]
        obtain ⟨hq_mem, hS_sub, hWit, hCol⟩ := hsp r hlt
        refine ⟨hq_mem, hS_sub, hWit, fun p hp ↦ ?_⟩
        have hfn : (fun u : Fin (r + 1) ↦ if u.1 < r then
              (if u.1 = m then q_m else q_sp u.1) else p) =
            (fun u : Fin (r + 1) ↦ if u.1 < r then q_sp u.1 else p) := by
          ext u; split_ifs with hur hum <;> first | exact absurd (by omega) hne | rfl
        rw [hfn]; exact hCol p hp
      · simp only [↓reduceIte, hPm_eq]
        refine ⟨hqm_mem, hSm_sub, hSm_wit, fun p hp ↦ ?_⟩
        have hfn : (fun u : Fin (r + 1) ↦ if u.1 < r then
              (if u.1 = r then q_m else q_sp u.1) else p) =
            (fun u : Fin (r + 1) ↦ if u.1 < r then q_sp u.1 else p) := by
          ext u; split_ifs with hur hurm <;> first | exact absurd hurm (Nat.ne_of_lt hur) | rfl
        rw [hfn]; exact hSm_col p hp
  obtain ⟨q_sp, γ, S_sp, hsp⟩ := hFocus R le_rfl
  let depthCol : Fin (R + 1) → Fin R := fun k ↦
    if hk : k.1 = 0 then col₀ else γ (k.1 - 1)
  have hcard : Fintype.card (Fin R) < Fintype.card (Fin (R + 1)) := by simp
  obtain ⟨k₁, k₂, hne, hk_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt depthCol hcard
  have hk_wlog : ∃ i j : Fin (R + 1), i.1 < j.1 ∧ depthCol i = depthCol j := by
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with h12 | h21
    · exact ⟨k₁, k₂, h12, hk_eq⟩
    · exact ⟨k₂, k₁, h21, hk_eq.symm⟩
  obtain ⟨⟨i, hiR⟩, ⟨j, hjR_lt⟩, hij_lt, hdepth_eq⟩ := hk_wlog
  have hij_lt' : i < j := hij_lt
  have hjR' : j ≤ R := Nat.lt_succ_iff.mp hjR_lt
  let j' : ℕ := j - 1
  have hij : i ≤ j' := by omega
  have hj'R : j' < R := by omega
  have hj_eq : j = j' + 1 := by omega
  let q_fin : Fin R → PolySpace (n + 1) := fun u ↦ q_sp u.1
  have hq_fin_mem : ∀ u : Fin R, q_fin u ∈ P u.1 := fun u ↦ (hsp u.1 u.2).2.1 (hsp u.1 u.2).1
  let col : Fin R := depthCol ⟨i, hiR⟩
  have hcol_j' : γ j' = col := by
    have hdj : depthCol ⟨j, hjR_lt⟩ = γ j' := by
      have hj0 : j ≠ 0 := by omega
      simp only [depthCol, hj0, ↓reduceDIte]; rfl
    exact hdj.symm.trans hdepth_eq.symm
  let D_lt : PolySpace n := prefixProd ev q_fin 0 (i - 1)
  let X_out : Set (PolySpace n) :=
    if 0 < i then (fun a : PolySpace n ↦ a * D_lt) '' A_root else A_root
  have hX_inf : X_out.Infinite := by
    by_cases hi0 : 0 < i
    · simp only [X_out, hi0, ↓reduceIte]
      exact hA_root_inf.image fun a₁ _ a₂ _ h ↦
        mul_right_injective_polySpace D_lt (by simpa only [mul_comm] using h)
    · simp only [X_out, hi0, ↓reduceIte]; exact hA_root_inf
  have hD_col : 0 < i → ∀ b ∈ A' (i - 1), c (b * D_lt) = col := by
    intro hi0 b hb
    have hi1_lt : i - 1 < R := by omega
    let q_ext : Fin ((i - 1) + 1) → PolySpace (n + 1) :=
      fun u ↦ if u.1 < i - 1 then q_sp u.1 else q_sp (i - 1)
    have hq_ext_mem : q_ext ∈ prefixFinset P ((i - 1) + 1) := by
      simp only [mem_prefixFinset_iff]; intro u; dsimp only [q_ext]
      split_ifs with hu; · exact hq_fin_mem ⟨u.1, by omega⟩
      · rw [show u.1 = i - 1 by omega]; exact hq_fin_mem ⟨i - 1, hi1_lt⟩
    have hProd_eq : prefixProd ev q_ext 0 (i - 1) = D_lt := by
      refine prefixProd_eq_of_eq_fn ev (Nat.zero_le _) (by omega) (by omega) fun s _ _ _ hsb ↦ ?_
      dsimp only [q_ext, q_fin]
      rcases lt_or_eq_of_le hsb with hlt | rfl
      · simp only [hlt, ↓reduceIte]
      · simp only [lt_irrefl, ↓reduceIte]
    have hmono := hA'_mono (i - 1) hi1_lt b hb a₀
      (hA'_sub (i - 1) (R - 1) (by omega) (by omega) ha₀) q_ext hq_ext_mem
    have hcol_sp := (hsp (i - 1) hi1_lt).2.2.2 (q_sp (i - 1)) (hsp (i - 1) hi1_lt).1
    have hcol_i : γ (i - 1) = col := by
      have hdi : depthCol ⟨i, hiR⟩ = γ (i - 1) := by
        simp only [depthCol, Nat.ne_of_gt hi0, ↓reduceDIte]
      exact hdi.symm
    rw [hProd_eq] at hmono; rw [hmono, ← hProd_eq, hcol_sp, hcol_i]
  have hX_col : ∀ x ∈ X_out, c x = col := by
    intro x hx
    by_cases hi0 : 0 < i
    · simp only [X_out, hi0, ↓reduceIte, Set.mem_image] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact hD_col hi0 a (hA'_sub (i - 1) (R - 1) (by omega) (by omega) ha)
    · simp only [X_out, hi0, ↓reduceIte] at hx
      have hcol0 : col = col₀ := by simp only [col, depthCol, show i = 0 by omega, ↓reduceDIte]
      exact hcol0 ▸ hA'_col (R - 1) (by omega) hx
  let q_pre : Fin j' → PolySpace (n + 1) := fun u ↦ q_fin ⟨u.1, Nat.lt_trans u.2 hj'R⟩
  have hq_pre_mem : q_pre ∈ prefixFinset P j' := by
    simp only [mem_prefixFinset_iff]
    intro u
    exact hq_fin_mem ⟨u.1, Nat.lt_trans u.2 hj'R⟩
  have hD_lt_pre : 0 < i → prefixProd ev q_pre 0 (i - 1) = D_lt := fun hi0 ↦
    prefixProd_eq_of_eq_fn ev (Nat.zero_le _) (by omega) (by omega) fun s _ _ _ _ ↦ rfl
  have hM_pre : i < j' → prefixProd ev q_pre i (j' - 1) = prefixProd ev q_fin i (j' - 1) :=
    fun hij_lt' ↦ prefixProd_eq_of_eq_fn ev (by omega) (by omega) (by omega) fun s _ _ _ _ ↦ rfl
  let scale : PolySpace n → PolySpace n :=
    fun y ↦ if i < j' then prefixProd ev q_fin i (j' - 1) * y else y
  let evP_raw : PolyAmbient (n + 1) → PolySpace (n + 1) → PolyAmbient n := fun p s ↦
    let t := iterClearedTerm ev j' p s i q_pre
    if i = 0 then w j' t else D_lt.1 * w j' t
  have hevP_raw_eq : ∀ p ∈ P_ext, ∀ s ∈ S_sp j',
      evalFrac p (scale (ev j' s)).1 = ambientToFrac n (evP_raw p s) ∧
      (IsPosPoly p → IsPosPoly (evP_raw p s)) := by
    intro p _ s hs
    have hsP : s ∈ P j' := (hsp j' hj'R).2.1 hs
    have hsW : s ∈ W j' :=
      (hPW j' hj'R ▸ hPair_sub (iterDenomSet P ev j')) hsP
    have hev_s : evalFrac s.1 (d j').1 = ambientToFrac n (ev j' s).1 := (hev_eq j' hj'R s hsW).1
    have hterm_eq := evalFrac_iterClearedTerm ev hev_s p q_pre (a := i)
    have ht_mem : iterClearedTerm ev j' p s i q_pre ∈ iterClearedSet P_ext P W ev j' :=
      mem_iterClearedSet_right ‹p ∈ P_ext› hsP hij hq_pre_mem
    obtain ⟨hw_t, hw_pos_t⟩ := hw_eq j' hj'R _ ht_mem
    have ht_pos : IsPosPoly p → IsPosPoly (iterClearedTerm ev j' p s i q_pre) := fun hpPos ↦
      hpPos.iterClearedTerm ev s i q_pre
    have hscale_c :
        (if i < j' then prefixProd ev q_pre i (j' - 1) * ev j' s else ev j' s) =
          scale (ev j' s) := by
      by_cases hij' : i < j'
      · simp only [hij', scale, ↓reduceIte, hM_pre hij']
      · simp only [hij', scale, ↓reduceIte]
    rw [hscale_c] at hterm_eq
    refine ⟨?_, fun hpPos ↦ ?_⟩
    · by_cases hi0 : i = 0
      · rw [hterm_eq.1 hi0] at hw_t
        simp only [evP_raw, hi0, ↓reduceIte]
        simpa only [hi0] using hw_t
      · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
        simp only [evP_raw, hi0, ↓reduceIte, map_mul, ← hw_t, ← hD_lt_pre hi_pos,
          hterm_eq.2 hi_pos]
    · by_cases hi0 : i = 0
      · simpa only [evP_raw, hi0, ↓reduceIte] using hw_pos_t (ht_pos hpPos)
      · simp only [evP_raw, hi0, ↓reduceIte]
        exact D_lt.2.mul (hw_pos_t (ht_pos hpPos))
  let evP : PolyAmbient (n + 1) → PolySpace n → PolyAmbient n := fun p z ↦
    if hz : ∃ s ∈ S_sp j', scale (ev j' s) = z then evP_raw p hz.choose else 0
  have hj'_sub : P j' ⊆ W j' := by
    have hPair := hPW j' hj'R
    have hsub := hPair_sub (iterDenomSet P ev j')
    rw [← hPair] at hsub
    exact hsub
  refine ⟨P, W, d, ev, i, j', hij, hj'R, q_fin, S_sp j', col, X_out, evP,
    hPW j' hj'R, hj'_sub, (hsp j' hj'R).2.1,
    (hsp j' hj'R).2.2.1, hq_fin_mem, ?_, hev_eq j' hj'R, hev_inj j' hj'R, hX_inf, hX_col,
    ?_, ?_, ?_⟩
  · intro hij'
    rw [mem_iterDenomSet_iff]
    refine ⟨i, hij', fun s ↦ if hs : s < j' then q_pre ⟨s, hs⟩ else polySpaceDefault (n + 1),
      fun s hs ↦ by simpa only [hs, ↓reduceDIte] using (show q_pre ⟨s, hs⟩ ∈ P s from
        hq_fin_mem ⟨s, Nat.lt_trans hs hj'R⟩), ?_⟩
    rw [← hM_pre hij', prefixProd_eq_intervalProd]
    refine intervalProd_congr (by omega) fun s _ hsr ↦ ?_
    have hs : s < j' := by omega
    simp only [hs, ↓reduceDIte]
  · intro x hx s hs
    let q_ext : Fin (j' + 1) → PolySpace (n + 1) :=
      fun u ↦ if u.1 < j' then q_sp u.1 else s
    have hq_ext_mem : q_ext ∈ prefixFinset P (j' + 1) := by
      simp only [mem_prefixFinset_iff]
      intro u
      dsimp only [q_ext]
      split_ifs with hu
      · exact hq_fin_mem ⟨u.1, by omega⟩
      · have huj : u.1 = j' := by omega
        rw [huj]
        exact (hsp j' hj'R).2.1 hs
    have hcol_s := (hsp j' hj'R).2.2.2 s hs
    have hProd_s : prefixProd ev q_ext 0 j' =
        (if 0 < j' then prefixProd ev q_fin 0 (j' - 1) * ev j' s else ev j' s) := by
      by_cases hj'0 : 0 < j'
      · simp only [hj'0, ↓reduceIte]
        have hj'1 : j' = (j' - 1) + 1 := by omega
        conv_lhs => arg 4; rw [hj'1]
        rw [prefixProd_succ_right ev q_ext (Nat.zero_le _) (by omega)]
        congr 1
        · refine prefixProd_eq_of_eq_fn ev (Nat.zero_le _) (by omega) (by omega)
            fun u _ _ _ hub ↦ ?_
          have huj' : u < j' := by omega
          simp only [q_ext, huj', ↓reduceIte, q_fin]
        · have hj'_nlt : ¬ j' < j' := lt_irrefl _
          simp only [q_ext, ← hj'1, hj'_nlt, ↓reduceIte]
      · have hj'eq0 : j' = 0 := by omega
        have hj'1 : 0 < j' + 1 := Nat.succ_pos j'
        simp only [hj'eq0, lt_irrefl, ↓reduceIte]
        rw [prefixProd_self ev q_ext hj'1]
        simp only [q_ext, hj'eq0, lt_irrefl, ↓reduceIte]
    have hx_prod : x * scale (ev j' s) ∈
        (fun a ↦ a * prefixProd ev q_ext 0 j') '' A_root := by
      by_cases hi0 : 0 < i
      · have hj'0 : 0 < j' := lt_of_lt_of_le hi0 hij
        simp only [X_out, hi0, ↓reduceIte, Set.mem_image] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        refine ⟨a, ha, ?_⟩
        rw [mul_assoc]
        by_cases hij' : i < j'
        · simp only [scale, hij', ↓reduceIte, hProd_s, hj'0, ← mul_assoc]
          congr 1
          have hi1 : i - 1 + 1 = i := Nat.sub_add_cancel hi0
          rw [prefixProd_split ev q_fin (Nat.zero_le _) (by omega : i - 1 < j' - 1), hi1,
            ← mul_assoc]
        · have hij_eq : i = j' := le_antisymm hij (by omega)
          subst hij_eq
          simp only [scale, lt_irrefl, ↓reduceIte, hProd_s, hj'0]
          rfl
      · have hi_eq0 : i = 0 := by omega
        subst hi_eq0
        simp only [X_out, lt_irrefl, ↓reduceIte] at hx
        refine ⟨x, hx, ?_⟩
        simp only [hProd_s, scale]
    obtain ⟨a, ha, hxeq⟩ := hx_prod
    have ha_sub : a ∈ A' j' := hA'_sub j' (R - 1) (by omega) (by omega) ha
    have ha₀_sub : a₀ ∈ A' j' := hA'_sub j' (R - 1) (by omega) (by omega) ha₀
    rw [← hxeq, hA'_mono j' hj'R a ha_sub a₀ ha₀_sub q_ext hq_ext_mem, hcol_s, hcol_j']
  · intro p hp s hs
    let z := scale (ev j' s)
    have hz : ∃ s' ∈ S_sp j', scale (ev j' s') = z := ⟨s, hs, rfl⟩
    have hevP_eq : evP p z = evP_raw p s := by
      apply ambientToFrac_injective n
      simp only [evP, hz, ↓reduceDIte]
      rw [← (hevP_raw_eq p hp hz.choose hz.choose_spec.1).1, hz.choose_spec.2,
        ← (hevP_raw_eq p hp s hs).1]
    rw [hevP_eq]
    exact hevP_raw_eq p hp s hs
  · intro x hx s hs p hp
    let z := scale (ev j' s)
    have hz : ∃ s' ∈ S_sp j', scale (ev j' s') = z := ⟨s, hs, rfl⟩
    have hevP_eq : evP p z = evP_raw p s := by
      apply ambientToFrac_injective n
      simp only [evP, hz, ↓reduceDIte]
      rw [← (hevP_raw_eq p hp hz.choose hz.choose_spec.1).1, hz.choose_spec.2,
        ← (hevP_raw_eq p hp s hs).1]
    change ∃ y : PolySpace n, y.1 = x.1 + evP p z ∧ c y = col
    rw [hevP_eq]
    have ht_mem : iterClearedTerm ev j' p s i q_pre ∈ iterClearedSet P_ext P W ev j' :=
      mem_iterClearedSet_right hp ((hsp j' hj'R).2.1 hs) hij hq_pre_mem
    by_cases hi0 : i = 0
    · simp only [X_out, hi0, lt_irrefl, ↓reduceIte] at hx
      have hx_Aj' : x ∈ A j' := hA'_A j' hj'R (hA'_sub j' (R - 1) (by omega) (by omega) hx)
      obtain ⟨b, hb, hbeq⟩ := hA_shift j' hj'R x hx_Aj' _ ht_mem
      refine ⟨b, ?_, ?_⟩
      · simp only [evP_raw, hi0, ↓reduceIte, hbeq]
      · have hcol0 : col = col₀ := by simp only [col, depthCol, hi0, ↓reduceDIte]
        rw [hcol0]
        by_cases hj'0 : j' = 0
        · have hb' : b ∈ {a | c a = col₀} := by simpa only [hj'0, ↓reduceIte] using hb
          exact hb'
        · exact hA'_col (j' - 1) (by omega) (by simpa only [hj'0, ↓reduceIte] using hb)
    · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
      have hj'_ne : j' ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le hi_pos hij)
      simp only [X_out, hi_pos, ↓reduceIte, Set.mem_image] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      have ha_Aj' : a ∈ A j' := hA'_A j' hj'R (hA'_sub j' (R - 1) (by omega) (by omega) ha)
      obtain ⟨b, hb, hbeq⟩ := hA_shift j' hj'R a ha_Aj' _ ht_mem
      have hb_j'1 : b ∈ A' (j' - 1) := by simpa only [hj'_ne, ↓reduceIte] using hb
      refine ⟨b * D_lt, ?_, ?_⟩
      · simp only [evP_raw, hi0, ↓reduceIte, polySpace_coe_mul, hbeq, add_mul, mul_comm D_lt.1]
      · exact hD_col hi_pos b (hA'_sub (i - 1) (j' - 1) (by omega) (by omega) hb_j'1)

/-- Ambient composite Ramsey invariant (`prop iterated full`) is preserved by `compositeFamily`
for any evaluation-closed family `ℬ`. -/
theorem prop_iterated_full_ambient
    {ℬ : ∀ n : ℕ, Set (Finset (PolySpace n))}
    (hℬ : IsAmbientCompositeRamsey ℬ)
    (hℬ_eval : IsEvalClosedFamily ℬ)
    (k : ℕ+) (P₀ : Finset IntZeroPoly) :
    IsAmbientCompositeRamsey (compositeFamily k P₀ ℬ) := by
  classical
  rw [isAmbientCompositeRamsey_iff]
  intro n P R hR c
  let Q_of : Finset (PolySpace n) → Finset (PolyAmbient (n + 2)) := fun 𝒟 ↦
    P₀.image (fun p₀ ↦ embedIntPoly (n + 1) p₀.1 p₀.2) ∪
      (P₀ ×ˢ 𝒟).image (fun pD ↦ divByLowerPos (embedIntPoly (n + 1) pD.1.1 pD.1.2) pD.2)
  let StepFam : Finset (PolySpace n) → Set (Finset (PolySpace (n + 1))) := fun 𝒟 ↦
    {S : Finset (PolySpace (n + 1)) | ∃ (X B : Finset (PolySpace (n + 1)))
      (evQ : PolyAmbient (n + 2) → PolySpace (n + 1) → PolyAmbient (n + 1)),
      X.card = (k : ℕ) ∧ B ∈ ℬ (n + 1) ∧
      (∀ q ∈ Q_of 𝒟, ∀ b ∈ B, evalFrac q b.1 = ambientToFrac (n + 1) (evQ q b)) ∧
      (∀ x ∈ X, ∀ b ∈ B, ∀ q ∈ Q_of 𝒟, IsPosPoly (x.1 + evQ q b)) ∧
      (S : Set (PolySpace (n + 1))) =
        (X : Set _) ∪ {y | ∃ x ∈ X, ∃ b ∈ B, y = x * b} ∪
          {y | ∃ x ∈ X, ∃ b ∈ B, ∃ q ∈ Q_of 𝒟, y.1 = x.1 + evQ q b}}
  have hStepRamsey : ∀ 𝒟, IsFinsetRamseyOn (StepFam 𝒟) := by
    intro 𝒟
    rw [isFinsetRamseyOn_def]
    intro r' hr' c'
    obtain ⟨X_inf, B, col', evQ, hXinf, hB, hXcol, hXBcol, hEvQ, hAddQ⟩ :=
      (isAmbientCompositeRamsey_iff.mp hℬ) (n + 1) (Q_of 𝒟) hr' c'
    obtain ⟨X, hXcard, hXsub⟩ := infinite_exists_finset_card hXinf (k : ℕ)
    have hpos : ∀ x ∈ X, ∀ b ∈ B, ∀ q ∈ Q_of 𝒟, IsPosPoly (x.1 + evQ q b) := fun x hx b hb q hq ↦
      let ⟨y, hyEq, _⟩ := hAddQ x (hXsub hx) b hb q hq; hyEq ▸ y.2
    let S : Finset (PolySpace (n + 1)) := (X ∪ (X ×ˢ B).image fun xb ↦ xb.1 * xb.2) ∪
      (((X ×ˢ B) ×ˢ Q_of 𝒟).attach.image fun u ↦
        have hu := Finset.mem_product.mp u.2; have hxb := Finset.mem_product.mp hu.1
        ⟨u.1.1.1.1 + evQ u.1.2 u.1.1.2, hpos u.1.1.1 hxb.1 u.1.1.2 hxb.2 u.1.2 hu.2⟩)
    have hS_set : (S : Set (PolySpace (n + 1))) = (X : Set _) ∪ {y | ∃ x ∈ X, ∃ b ∈ B, y = x * b} ∪
        {y | ∃ x ∈ X, ∃ b ∈ B, ∃ q ∈ Q_of 𝒟, y.1 = x.1 + evQ q b} := by
      ext z; simp only [Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq]; constructor
      · intro hz; rcases Finset.mem_union.mp hz with hz1 | hz2
        · rcases Finset.mem_union.mp hz1 with hzX | hzXB
          · exact Or.inl (Or.inl hzX)
          · obtain ⟨xb, hxb, rfl⟩ := Finset.mem_image.mp hzXB
            exact Or.inl (Or.inr ⟨xb.1, (Finset.mem_product.mp hxb).1, xb.2,
              (Finset.mem_product.mp hxb).2, rfl⟩)
        · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz2
          have hu := Finset.mem_product.mp u.2; have hxb := Finset.mem_product.mp hu.1
          exact Or.inr ⟨u.1.1.1, hxb.1, u.1.1.2, hxb.2, u.1.2, hu.2, rfl⟩
      · rintro ((hz | ⟨x, hx, b, hb, rfl⟩) | ⟨x, hx, b, hb, q, hq, hzEq⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hz)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(x, b), Finset.mem_product.mpr ⟨hx, hb⟩, rfl⟩))
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨⟨((x, b), q), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx, hb⟩, hq⟩⟩,
              Finset.mem_attach _ _, Subtype.ext hzEq.symm⟩)
    refine ⟨S, ⟨X, B, evQ, hXcard, hB, hEvQ, hpos, hS_set⟩, col', fun z hz ↦ ?_⟩
    have hz_set := hS_set ▸ Finset.mem_coe.mpr hz
    rcases hz_set with (hzX | ⟨x, hx, b, hb, rfl⟩) | ⟨x, hx, b, hb, q, hq, hzEq⟩
    · exact hXcol z (hXsub hzX)
    · exact hXBcol x (hXsub hx) b hb
    · obtain ⟨y, hyEq, hyc⟩ := hAddQ x (hXsub hx) b hb q hq
      exact (Subtype.ext (hzEq.trans hyEq.symm)) ▸ hyc
  let getP : Finset (PolySpace n) → Finset (PolySpace (n + 1)) := fun 𝒟 ↦
    ((hStepRamsey 𝒟).exists_finset_ramsey hR).choose
  let getWB : ∀ {𝒟} (S : Finset (PolySpace (n + 1))), S ∈ StepFam 𝒟 →
      Finset (PolySpace (n + 1)) := fun _ hS ↦
    ((isEvalClosedFamily_iff ℬ).mp hℬ_eval n hS.choose_spec.choose
      hS.choose_spec.choose_spec.choose_spec.2.1).choose
  let stepPair :
      Finset (PolySpace n) → Finset (PolySpace (n + 1)) × Finset (PolySpace (n + 1)) :=
    fun 𝒟 ↦ (getP 𝒟, getP 𝒟 ∪ ((getP 𝒟).powerset.biUnion fun S ↦
      if hS : S ∈ StepFam 𝒟 then getWB S hS else ∅))
  have hPair_sub : ∀ 𝒟, (stepPair 𝒟).1 ⊆ (stepPair 𝒟).2 := fun _ ↦
    Finset.subset_union_left
  let stepInv : Finset (PolySpace n) → Finset (PolySpace (n + 1)) →
      PolySpace (n + 1) → Prop := fun 𝒟 S q ↦
    ∃ (X B W_B : Finset (PolySpace (n + 1)))
      (evQ : PolyAmbient (n + 2) → PolySpace (n + 1) → PolyAmbient (n + 1)),
      X.card = (k : ℕ) ∧ q ∈ X ∧ B ∈ ℬ (n + 1) ∧ B ⊆ W_B ∧ W_B ⊆ (stepPair 𝒟).2 ∧
      (∀ [DecidableEq (PolySpace n)] {d : PolySpace n} {f : PolySpace (n + 1) → PolySpace n},
        (∀ w ∈ W_B, evalFrac w.1 d.1 = ambientToFrac n (f w).1) →
        (∀ w ∈ W_B, ambientToFrac n (f w).1 ≠ 1) →
        Set.InjOn f (W_B : Set (PolySpace (n + 1))) → B.image f ∈ ℬ n) ∧
      (∀ q' ∈ Q_of 𝒟, ∀ b ∈ B, evalFrac q' b.1 = ambientToFrac (n + 1) (evQ q' b)) ∧
      (∀ x ∈ X, ∀ b ∈ B, ∀ q' ∈ Q_of 𝒟, IsPosPoly (x.1 + evQ q' b)) ∧
      (S : Set (PolySpace (n + 1))) = (X : Set _) ∪ {y | ∃ x ∈ X, ∃ b ∈ B, y = x * b} ∪
        {y | ∃ x ∈ X, ∃ b ∈ B, ∃ q' ∈ Q_of 𝒟, y.1 = x.1 + evQ q' b}
  have hPick : ∀ (𝒟 : Finset (PolySpace n)) (col_fn : PolySpace (n + 1) → Fin R),
      ∃ S ⊆ (stepPair 𝒟).1, ∃ q ∈ S, ∃ γ : Fin R,
        (∀ p ∈ S, col_fn p = γ) ∧ stepInv 𝒟 S q := by
    intro 𝒟 col_fn
    obtain ⟨S, hS_fam, hSP, γ, hS_col⟩ :=
      ((hStepRamsey 𝒟).exists_finset_ramsey hR).choose_spec col_fn
    let X := hS_fam.choose; let B := hS_fam.choose_spec.choose
    let evQ := hS_fam.choose_spec.choose_spec.choose
    obtain ⟨hXcard, hB, hEvQ, hpos, hS_eq⟩ := hS_fam.choose_spec.choose_spec.choose_spec
    obtain ⟨q, hqX⟩ := Finset.card_pos.mp (hXcard ▸ k.pos)
    have hqS : q ∈ S := Finset.mem_coe.mp (hS_eq ▸ Set.mem_union_left _ (Set.mem_union_left _ hqX))
    obtain ⟨hBW, hWB⟩ := ((isEvalClosedFamily_iff ℬ).mp hℬ_eval n B hB).choose_spec
    have hW_sub : getWB S hS_fam ⊆ (stepPair 𝒟).2 := by
      refine Finset.Subset.trans ?_ Finset.subset_union_right
      have hbi := Finset.subset_biUnion_of_mem (fun S' ↦
        if hS' : S' ∈ StepFam 𝒟 then getWB S' hS' else ∅) (Finset.mem_powerset.mpr hSP)
      simpa only [hS_fam, ↓reduceDIte] using hbi
    exact ⟨S, hSP, q, hqS, γ, hS_col,
      ⟨X, B, getWB S hS_fam, evQ, hXcard, hqX, hB, hBW, hW_sub, hWB, hEvQ, hpos, hS_eq⟩⟩
  obtain ⟨P_f, W_f, d, ev, i, j', _, _, q_fin, S_j', col, X_out, evP,
    hPW, hj'_sub, hSj'_sub, hWit, _, hM_mem, hev_eq_ne, hev_inj,
    hX_inf, hX_col, hMul_col, hEvP, hAdd_col⟩ :=
    focusing_core hR P c stepPair hPair_sub stepInv hPick
  have hev_eq : ∀ x ∈ W_f j', evalFrac x.1 (d j').1 = ambientToFrac n (ev j' x).1 :=
    fun x hx ↦ (hev_eq_ne x hx).1
  obtain ⟨X_j, B_j, W_B, evQ, hXj_card, _, _, hBW, hWB_sub, hWB_eval, hEvQ, hPosQ, hSj'_eq⟩ := hWit
  have hWf_eq : W_f j' = (stepPair (iterDenomSet P_f ev j')).2 := congrArg Prod.snd hPW
  have hWB_W : W_B ⊆ W_f j' := hWf_eq ▸ hWB_sub
  have hXj_W : X_j ⊆ W_f j' := fun x hx ↦ hj'_sub (hSj'_sub
    (Finset.mem_coe.mp (hSj'_eq ▸ Set.mem_union_left _ (Set.mem_union_left _ hx))))
  let sc := iterScale ev q_fin i j'
  let X'_out : Finset (PolySpace n) := X_j.image fun x ↦ sc (ev j' x)
  let B_out : Finset (PolySpace n) := B_j.image (ev j')
  have hX'_card : X'_out.card = (k : ℕ) := by
    rw [Finset.card_image_of_injOn, hXj_card]
    intro x₁ hx₁ x₂ hx₂ heq
    exact hev_inj (hXj_W hx₁) (hXj_W hx₂) (iterScale_injective ev q_fin i j' heq)
  have hB_out : B_out ∈ ℬ n :=
    hWB_eval (fun w hw ↦ hev_eq w (hWB_W hw)) (fun w hw ↦ (hev_eq_ne w (hWB_W hw)).2)
      (hev_inj.mono (Finset.coe_subset.mpr hWB_W))
  have hAdd_match : ∀ x ∈ X_j, ∀ b ∈ B_j, ∀ p₀ ∈ P₀, ∃ s ∈ S_j',
      (sc (ev j' s)).1 = (sc (ev j' x)).1 + evalIntAmbient p₀.1 (ev j' b) := by
    intro x hx b hb p₀ hp₀
    have hxW : x ∈ W_f j' := hXj_W hx; have hbW : b ∈ W_f j' := hWB_W (hBW hb)
    by_cases hij' : i < j'
    · let M := prefixProd ev q_fin i (j' - 1)
      let q' := divByLowerPos (embedIntPoly (n + 1) p₀.1 p₀.2) M
      have hq' : q' ∈ Q_of (iterDenomSet P_f ev j') := Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(p₀, M), Finset.mem_product.mpr ⟨hp₀, hM_mem hij'⟩, rfl⟩)
      let s : PolySpace (n + 1) := ⟨x.1 + evQ q' b, hPosQ x hx b hb q' hq'⟩
      have hsS : s ∈ S_j' := Finset.mem_coe.mp
        (hSj'_eq ▸ Set.mem_union_right _ ⟨x, hx, b, hb, q', hq', rfl⟩)
      have hud : evalFrac (evQ q' b) (d j').1 =
          ambientToFrac n ((ev j' s).1 - (ev j' x).1) := by
        have h1 := evalFrac_add x.1 (evQ q' b) (d j').1
        change evalFrac s.1 (d j').1 = _ at h1
        rw [hev_eq s (hj'_sub (hSj'_sub hsS)), hev_eq x hxW] at h1
        rw [map_sub, h1]; ring
      have hcancel := divByLowerPos_eval_cancel (evalFrac_embedIntPoly_eq p₀.1 p₀.2 b)
        (hEvQ q' hq' b hb) hud
      rw [evalFrac_evalIntAmbient p₀.1 b (hev_eq b hbW), ← map_mul] at hcancel
      have heq_alg := ambientToFrac_injective n hcancel
      refine ⟨s, hsS, ?_⟩
      dsimp only [sc]
      rw [iterScale_of_lt ev q_fin hij', iterScale_of_lt ev q_fin hij',
        polySpace_coe_mul, polySpace_coe_mul]
      change M.1 * (ev j' s).1 = M.1 * (ev j' x).1 + evalIntAmbient p₀.1 (ev j' b)
      rw [mul_sub] at heq_alg; rw [heq_alg]; abel
    · let q' := embedIntPoly (n + 1) p₀.1 p₀.2
      have hq' : q' ∈ Q_of (iterDenomSet P_f ev j') :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp₀)
      let s : PolySpace (n + 1) := ⟨x.1 + evQ q' b, hPosQ x hx b hb q' hq'⟩
      have hsS : s ∈ S_j' := Finset.mem_coe.mp
        (hSj'_eq ▸ Set.mem_union_right _ ⟨x, hx, b, hb, q', hq', rfl⟩)
      have hevQ_eq : evQ q' b = evalIntAmbient p₀.1 b := ambientToFrac_injective (n + 1)
        ((hEvQ q' hq' b hb).symm.trans (evalFrac_embedIntPoly_eq p₀.1 p₀.2 b))
      have heval_s : ambientToFrac n (ev j' s).1 =
          ambientToFrac n ((ev j' x).1 + evalIntAmbient p₀.1 (ev j' b)) := by
        rw [← hev_eq s (hj'_sub (hSj'_sub hsS))]
        change evalFrac (x.1 + evQ q' b) (d j').1 = _
        rw [evalFrac_add, hev_eq x hxW, hevQ_eq, evalFrac_evalIntAmbient p₀.1 b (hev_eq b hbW),
          ← map_add]
      refine ⟨s, hsS, ?_⟩
      dsimp only [sc]
      rw [iterScale_of_not_lt ev q_fin hij', iterScale_of_not_lt ev q_fin hij']
      exact ambientToFrac_injective n heval_s
  have hpos_out : ∀ x' ∈ X'_out, ∀ b' ∈ B_out, ∀ p₀ ∈ P₀,
      IsPosPoly (x'.1 + evalIntAmbient p₀.1 b') := by
    intro x' hx' b' hb' p₀ hp₀
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
    obtain ⟨s, _, hs_eq⟩ := hAdd_match x hx b hb p₀ hp₀
    exact hs_eq ▸ (sc (ev j' s)).2
  let S_out : Finset (PolySpace n) := composeFinset X'_out B_out P₀ hpos_out
  have hS_out_rep : ∀ s' ∈ S_out, ∃ s ∈ S_j', s' = sc (ev j' s) := by
    intro s' hs'
    have hs'_set := (coe_composeFinset X'_out B_out P₀ hpos_out) ▸ Finset.mem_coe.mpr hs'
    rcases hs'_set with (hs'X | ⟨x', hx', b', hb', rfl⟩) | ⟨x', hx', b', hb', p₀, hp₀, hs'Eq⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs'X
      exact ⟨x, Finset.mem_coe.mp (hSj'_eq ▸ Set.mem_union_left _ (Set.mem_union_left _ hx)), rfl⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
      have hxbS : x * b ∈ S_j' := Finset.mem_coe.mp
        (hSj'_eq ▸ Set.mem_union_left _ (Set.mem_union_right _ ⟨x, hx, b, hb, rfl⟩))
      exact ⟨x * b, hxbS, (iterScale_mul_eq ev q_fin i j' rfl (hev_eq x (hXj_W hx))
        (hev_eq b (hWB_W (hBW hb))) (hev_eq (x * b) (hj'_sub (hSj'_sub hxbS)))).symm⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
      obtain ⟨s, hsS, hs_eq⟩ := hAdd_match x hx b hb p₀ hp₀
      exact ⟨s, hsS, Subtype.ext (hs'Eq.trans hs_eq.symm)⟩
  have hsc_eq : ∀ y, sc y = (if i < j' then prefixProd ev q_fin i (j' - 1) * y else y) := fun y ↦ by
    by_cases hij' : i < j'
    · simp only [sc, iterScale_of_lt ev q_fin hij', hij', ↓reduceIte]
    · simp only [sc, iterScale_of_not_lt ev q_fin hij', hij', ↓reduceIte]
  refine ⟨X_out, S_out, col, evP, hX_inf, (mem_compositeFamily_iff).mpr
      ⟨X'_out, B_out, hX'_card, hB_out, hpos_out, coe_composeFinset X'_out B_out P₀ hpos_out⟩,
    hX_col, ?_, ?_, ?_⟩
  · intro x hx s' hs'; obtain ⟨s, hsS, rfl⟩ := hS_out_rep s' hs'
    rw [hsc_eq]; exact hMul_col x hx s hsS
  · intro p hp s' hs'; obtain ⟨s, hsS, rfl⟩ := hS_out_rep s' hs'
    rw [hsc_eq]; exact (hEvP p hp s hsS).1
  · intro x hx s' hs' p hp; obtain ⟨s, hsS, rfl⟩ := hS_out_rep s' hs'
    rw [hsc_eq]; exact hAdd_col x hx s hsS p hp

end

end

end Papers.arxiv_2210_14311
