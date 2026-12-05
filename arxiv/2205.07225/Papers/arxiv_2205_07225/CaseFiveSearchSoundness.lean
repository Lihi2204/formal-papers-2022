module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Wang, "On an existence problem of
   periodic points in intervals whose images cover themselves", arXiv:2205.07225v1,
   https://arxiv.org/abs/2205.07225. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07225.CaseFiveSoundness

import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue

/-!
# Fixed-Point, Overlap, and Case-Splitting Search Soundness for `CaseFiveChecker`

This module proves soundness of the IVT fixed-point check, whole-interval overlap check, candidate
subinterval generation, bisection/insertion splitting, and recursive search engine `solveNode` in
`CaseFiveChecker` (`arXiv:2205.07225v1`, Section 2, Remark 2.9 / Theorem 1.3), formalized under
standard Lean axioms:

1. **Fixed-point and whole-interval overlap soundness**: `hasPfFixedPt_sound` and
   `hasWholeOverlapWin_sound` convert IVT endpoint sign changes and left/right self-overlapping
   whole-interval rules into periodic points of period at most $2$.
2. **Splitting and constraint generation**: `minimalProperSubs_sound`, `splitBisect_sound`,
   `splitInsert_sound`, and `buildSlotExtras_sound` verify that every splitting step preserves
   `NodeInv`.
3. **Bounded case-splitting search**: `solveNode_sound` proves by induction on `fuel` that
   whenever `solveNode ... = true` under a valid realization of `NodeInv`, a periodic point of
   period at most $k$ exists in $\bigcup_m [a_m, b_m]$.

## Main declarations

- `Papers.arxiv_2205_07225.hasPfFixedPt_sound`,
  `Papers.arxiv_2205_07225.hasWholeOverlapWin_sound`: fixed-point and overlap leaf soundness.
- `Papers.arxiv_2205_07225.solveNode_sound`: soundness of the recursive case-splitting verifier.

## Source correspondence

- `main.tex` (`arXiv:2205.07225v1`):
  - Section 2, Example 2.6 & Remark 2.9 & Section 1, Theorem 1.3: soundness of endpoint
    branching, midpoint bisection/insertion, IVT fixed-point tests, and overlap pruning.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07225

/-! ### 1. Fixed-point and whole-interval overlap soundness -/

private lemma hasPfIntervalFixedPt_nil (am bm : ℕ) (hasGe hasLe : Bool) :
    hasPfIntervalFixedPt am bm [] hasGe hasLe = (hasGe && hasLe) :=
  rfl

private lemma hasPfIntervalFixedPt_cons (am bm p y : ℕ) (rest : List (ℕ × ℕ))
    (hasGe hasLe : Bool) :
    hasPfIntervalFixedPt am bm ((p, y) :: rest) hasGe hasLe =
      (match Nat.ble am p && Nat.ble p bm with
      | true =>
        let hasGe' := hasGe || Nat.ble p y
        let hasLe' := hasLe || Nat.ble y p
        match hasGe' && hasLe' with
        | true => true
        | false => hasPfIntervalFixedPt am bm rest hasGe' hasLe'
      | false => hasPfIntervalFixedPt am bm rest hasGe hasLe) :=
  rfl

private lemma hasPfFixedPt_nil_left (pf : List (ℕ × ℕ)) (bs : List ℕ) :
    hasPfFixedPt pf [] bs = false := by
  cases bs <;> rfl

private lemma hasPfFixedPt_nil_right (pf : List (ℕ × ℕ)) (a : ℕ) (as_ : List ℕ) :
    hasPfFixedPt pf (a :: as_) [] = false :=
  rfl

private lemma hasPfFixedPt_cons (pf : List (ℕ × ℕ)) (am bm : ℕ) (as_ bs : List ℕ) :
    hasPfFixedPt pf (am :: as_) (bm :: bs) =
      (match hasPfIntervalFixedPt am bm pf false false with
      | true => true
      | false => hasPfFixedPt pf as_ bs) :=
  rfl

private lemma hasRuleUpperBound_nil (target bm : ℕ) :
    hasRuleUpperBound target bm [] = false :=
  rfl

private lemma hasRuleUpperBound_cons (target bm ar br cr dr : ℕ) (rest : List WholeRule) :
    hasRuleUpperBound target bm (⟨ar, br, cr, dr⟩ :: rest) =
      (match Nat.ble ar target && Nat.ble target br && Nat.ble dr bm with
      | true => true
      | false => hasRuleUpperBound target bm rest) :=
  rfl

private lemma hasRuleLowerBound_nil (target am : ℕ) :
    hasRuleLowerBound target am [] = false :=
  rfl

private lemma hasRuleLowerBound_cons (target am ar br cr dr : ℕ) (rest : List WholeRule) :
    hasRuleLowerBound target am (⟨ar, br, cr, dr⟩ :: rest) =
      (match Nat.ble ar target && Nat.ble target br && Nat.ble am cr with
      | true => true
      | false => hasRuleLowerBound target am rest) :=
  rfl

private lemma hasWholeOverlapWin_nil (allRules : List WholeRule) :
    hasWholeOverlapWin allRules [] = false :=
  rfl

private lemma hasWholeOverlapWin_cons (allRules : List WholeRule) (am bm cm dm : ℕ)
    (rest : List WholeRule) :
    hasWholeOverlapWin allRules (⟨am, bm, cm, dm⟩ :: rest) =
      (match Nat.ble (am + 1) cm && Nat.ble cm bm && Nat.ble (bm + 1) dm &&
          hasRuleUpperBound dm bm allRules with
      | true => true
      | false =>
        match Nat.ble (cm + 1) am && Nat.ble am dm && Nat.ble (dm + 1) bm &&
            hasRuleLowerBound cm am allRules with
        | true => true
        | false => hasWholeOverlapWin allRules rest) :=
  rfl

private lemma ivt_fixedPt_of_bounds {f : ℝ → ℝ} (hf : Continuous f) {u v p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Set.Icc u v) (hp₂ : p₂ ∈ Set.Icc u v) (hfp₁ : p₁ ≤ f p₁) (hfp₂ : f p₂ ≤ p₂) :
    ∃ x₀ ∈ Set.Icc u v, f x₀ = x₀ := by
  let φ : ℝ → ℝ := fun x ↦ f x - x
  have hφ : ContinuousOn φ (Set.Icc u v) := (hf.sub continuous_id).continuousOn
  rcases le_total p₁ p₂ with h12 | h21
  · obtain ⟨x₀, hx₀, hx0⟩ := intermediate_value_Icc' h12
      (hφ.mono (Set.Icc_subset_Icc hp₁.1 hp₂.2))
      ⟨by change f p₂ - p₂ ≤ 0; linarith, by change 0 ≤ f p₁ - p₁; linarith⟩
    exact ⟨x₀, ⟨hp₁.1.trans hx₀.1, hx₀.2.trans hp₂.2⟩,
      by change f x₀ - x₀ = 0 at hx0; linarith⟩
  · obtain ⟨x₀, hx₀, hx0⟩ := intermediate_value_Icc h21
      (hφ.mono (Set.Icc_subset_Icc hp₂.1 hp₁.2))
      ⟨by change f p₂ - p₂ ≤ 0; linarith, by change 0 ≤ f p₁ - p₁; linarith⟩
    exact ⟨x₀, ⟨hp₂.1.trans hx₀.1, hx₀.2.trans hp₁.2⟩,
      by change f x₀ - x₀ = 0 at hx0; linarith⟩

private lemma hasPfIntervalFixedPt_sound {k : ℕ} (hk : 1 ≤ k)
    {a b c d : Fin k → ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    {aIdx bIdx cIdx dIdx : List ℕ} {wholes : List WholeRule}
    {coord : ℕ → ℝ} {active : List ℕ} {pf pfAll : List (ℕ × ℕ)} {vf : List VfItem}
    {propSubs : List (ℕ × ℕ)}
    (hinv : NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord active pfAll vf propSubs)
    (hpf_sub : ∀ it ∈ pf, it ∈ pfAll)
    {m : Fin k} {am bm : ℕ} (ham : coord am = a m) (hbm : coord bm = b m)
    (ham_mem : am ∈ active) (hbm_mem : bm ∈ active)
    {hasGe hasLe : Bool}
    (hGe : hasGe = true → ∃ p₁ : ℝ, p₁ ∈ Set.Icc (a m) (b m) ∧ p₁ ≤ f p₁)
    (hLe : hasLe = true → ∃ p₂ : ℝ, p₂ ∈ Set.Icc (a m) (b m) ∧ f p₂ ≤ p₂)
    (hcheck : hasPfIntervalFixedPt am bm pf hasGe hasLe = true) :
    ∃ x₀ ∈ ⋃ r, Set.Icc (a r) (b r), ∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x₀ = x₀ := by
  induction pf generalizing hasGe hasLe with
  | nil =>
    rw [hasPfIntervalFixedPt_nil] at hcheck
    simp only [Bool.and_eq_true] at hcheck
    obtain ⟨p₁, hp₁, hfp₁⟩ := hGe hcheck.1
    obtain ⟨p₂, hp₂, hfp₂⟩ := hLe hcheck.2
    obtain ⟨x₀, hx₀, hfx₀⟩ := ivt_fixedPt_of_bounds hf hp₁ hp₂ hfp₁ hfp₂
    exact ⟨x₀, Set.mem_iUnion.mpr ⟨m, hx₀⟩, 1, le_rfl, hk, by simpa using hfx₀⟩
  | cons item rest ih =>
    have hitem := hinv.pf_sound item (hpf_sub item List.mem_cons_self)
    have hrest : ∀ it ∈ rest, it ∈ pfAll := fun it hit ↦ hpf_sub it (List.mem_cons_of_mem item hit)
    rcases item with ⟨p, y⟩
    rw [hasPfIntervalFixedPt_cons] at hcheck
    cases hmem : (Nat.ble am p && Nat.ble p bm)
    · rw [hmem] at hcheck; dsimp only at hcheck
      exact ih hrest hGe hLe hcheck
    · rw [hmem] at hcheck; dsimp only at hcheck
      simp only [Bool.and_eq_true, Nat.ble_eq] at hmem
      have hp_Icc : coord p ∈ Set.Icc (a m) (b m) :=
        ⟨ham ▸ hinv.coord_le ham_mem hitem.1 hmem.1, hbm ▸ hinv.coord_le hitem.1 hbm_mem hmem.2⟩
      have hGe' : (hasGe || Nat.ble p y) = true →
          ∃ p₁ ∈ Set.Icc (a m) (b m), p₁ ≤ f p₁ := fun h ↦ by
        simp only [Bool.or_eq_true, Nat.ble_eq] at h
        rcases h with hg | hpy
        · exact hGe hg
        · exact ⟨coord p, hp_Icc, hitem.2.2 ▸ hinv.coord_le hitem.1 hitem.2.1 hpy⟩
      have hLe' : (hasLe || Nat.ble y p) = true →
          ∃ p₂ ∈ Set.Icc (a m) (b m), f p₂ ≤ p₂ := fun h ↦ by
        simp only [Bool.or_eq_true, Nat.ble_eq] at h
        rcases h with hl | hyp
        · exact hLe hl
        · exact ⟨coord p, hp_Icc, hitem.2.2 ▸ hinv.coord_le hitem.2.1 hitem.1 hyp⟩
      cases hboth : ((hasGe || Nat.ble p y) && (hasLe || Nat.ble y p))
      · rw [hboth] at hcheck; dsimp only at hcheck
        exact ih hrest hGe' hLe' hcheck
      · simp only [Bool.and_eq_true] at hboth
        obtain ⟨p₁, hp₁, hfp₁⟩ := hGe' hboth.1
        obtain ⟨p₂, hp₂, hfp₂⟩ := hLe' hboth.2
        obtain ⟨x₀, hx₀, hfx₀⟩ := ivt_fixedPt_of_bounds hf hp₁ hp₂ hfp₁ hfp₂
        exact ⟨x₀, Set.mem_iUnion.mpr ⟨m, hx₀⟩, 1, le_rfl, hk, by simpa using hfx₀⟩

/-- Soundness of `hasPfFixedPt`: finding `p₁ ≤ f(p₁)` and `f(p₂) ≤ p₂` on an interval yields a
fixed point in `⋃ r, [a r, b r]`. -/
theorem hasPfFixedPt_sound {k : ℕ} (hk : 1 ≤ k)
    {a b c d : Fin k → ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    {aIdx bIdx cIdx dIdx : List ℕ} {wholes : List WholeRule}
    {coord : ℕ → ℝ} {active : List ℕ} {pf : List (ℕ × ℕ)} {vf : List VfItem}
    {propSubs : List (ℕ × ℕ)}
    (hinv : NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord active pf vf propSubs)
    {as_ bs : List ℕ}
    (has_len : as_.length = bs.length)
    (hmem : ∀ j (_hj : j < as_.length),
      ∃ m : Fin k, nthZero as_ j = nthZero aIdx m.1 ∧ nthZero bs j = nthZero bIdx m.1)
    (hcheck : hasPfFixedPt pf as_ bs = true) :
    ∃ x₀ ∈ ⋃ r, Set.Icc (a r) (b r), ∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x₀ = x₀ := by
  induction as_ generalizing bs with
  | nil => rw [hasPfFixedPt_nil_left] at hcheck; simp at hcheck
  | cons am restA ih =>
    cases bs with
    | nil => simp at has_len
    | cons bm restB =>
      rw [hasPfFixedPt_cons] at hcheck
      cases hone : hasPfIntervalFixedPt am bm pf false false
      · rw [hone] at hcheck; dsimp only at hcheck
        refine ih (by simpa using has_len) (fun j hj ↦ ?_) hcheck
        simpa only [nthZero_cons_succ] using hmem (j + 1) (Nat.succ_lt_succ hj)
      · obtain ⟨m, hmA, hmB⟩ := hmem 0 (Nat.zero_lt_succ restA.length)
        rw [nthZero_cons_zero] at hmA hmB
        exact hasPfIntervalFixedPt_sound hk hf hinv (fun _ h ↦ h)
          (hmA ▸ hinv.a_coord m) (hmB ▸ hinv.b_coord m)
          (hmA ▸ hinv.a_mem m) (hmB ▸ hinv.b_mem m)
          (fun h ↦ by simp at h) (fun h ↦ by simp at h) hone

private lemma hasRuleUpperBound_sound {k : ℕ} {a b c d : Fin k → ℝ} {f : ℝ → ℝ}
    {aIdx bIdx cIdx dIdx : List ℕ} {wholes : List WholeRule}
    {coord : ℕ → ℝ} {active : List ℕ} {pf : List (ℕ × ℕ)} {vf : List VfItem}
    {propSubs : List (ℕ × ℕ)}
    (hinv : NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord active pf vf propSubs)
    {target bm : ℕ} (ht : target ∈ active) (hbm : bm ∈ active)
    {rem : List WholeRule} (hrem : ∀ r ∈ rem, r ∈ wholes)
    (hcheck : hasRuleUpperBound target bm rem = true) :
    f (coord target) ≤ coord bm := by
  induction rem with
  | nil => rw [hasRuleUpperBound_nil] at hcheck; simp at hcheck
  | cons item rest ih =>
    have hitem := hinv.wholes_sound item (hrem item List.mem_cons_self)
    have hrest : ∀ r ∈ rest, r ∈ wholes := fun r hr ↦ hrem r (List.mem_cons_of_mem item hr)
    rcases item with ⟨ar, br, cr, dr⟩
    rw [hasRuleUpperBound_cons] at hcheck
    cases hmatch : (Nat.ble ar target && Nat.ble target br && Nat.ble dr bm)
    · rw [hmatch] at hcheck; dsimp only at hcheck; exact ih hrest hcheck
    · simp only [Bool.and_eq_true, Nat.ble_eq] at hmatch
      have hmem_Icc : coord target ∈ Set.Icc (coord ar) (coord br) :=
        ⟨hinv.coord_le hitem.1 ht hmatch.1.1, hinv.coord_le ht hitem.2.1 hmatch.1.2⟩
      have hfx : f (coord target) ∈ Set.Icc (coord cr) (coord dr) :=
        hitem.2.2.2.2.2.2.2 ▸ Set.mem_image_of_mem f hmem_Icc
      exact hfx.2.trans (hinv.coord_le hitem.2.2.2.1 hbm hmatch.2)

private lemma hasRuleLowerBound_sound {k : ℕ} {a b c d : Fin k → ℝ} {f : ℝ → ℝ}
    {aIdx bIdx cIdx dIdx : List ℕ} {wholes : List WholeRule}
    {coord : ℕ → ℝ} {active : List ℕ} {pf : List (ℕ × ℕ)} {vf : List VfItem}
    {propSubs : List (ℕ × ℕ)}
    (hinv : NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord active pf vf propSubs)
    {target am : ℕ} (ht : target ∈ active) (ham : am ∈ active)
    {rem : List WholeRule} (hrem : ∀ r ∈ rem, r ∈ wholes)
    (hcheck : hasRuleLowerBound target am rem = true) :
    coord am ≤ f (coord target) := by
  induction rem with
  | nil => rw [hasRuleLowerBound_nil] at hcheck; simp at hcheck
  | cons item rest ih =>
    have hitem := hinv.wholes_sound item (hrem item List.mem_cons_self)
    have hrest : ∀ r ∈ rest, r ∈ wholes := fun r hr ↦ hrem r (List.mem_cons_of_mem item hr)
    rcases item with ⟨ar, br, cr, dr⟩
    rw [hasRuleLowerBound_cons] at hcheck
    cases hmatch : (Nat.ble ar target && Nat.ble target br && Nat.ble am cr)
    · rw [hmatch] at hcheck; dsimp only at hcheck; exact ih hrest hcheck
    · simp only [Bool.and_eq_true, Nat.ble_eq] at hmatch
      have hmem_Icc : coord target ∈ Set.Icc (coord ar) (coord br) :=
        ⟨hinv.coord_le hitem.1 ht hmatch.1.1, hinv.coord_le ht hitem.2.1 hmatch.1.2⟩
      have hfx : f (coord target) ∈ Set.Icc (coord cr) (coord dr) :=
        hitem.2.2.2.2.2.2.2 ▸ Set.mem_image_of_mem f hmem_Icc
      exact (hinv.coord_le ham hitem.2.2.1 hmatch.2).trans hfx.1

/-- Soundness of `hasWholeOverlapWin`: left/right whole-interval overlap with outer endpoint return
certifies a periodic point of period at most $2$. -/
theorem hasWholeOverlapWin_sound {k : ℕ} (hk : 2 ≤ k)
    {a b c d : Fin k → ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    {aIdx bIdx cIdx dIdx : List ℕ} {wholes : List WholeRule}
    {coord : ℕ → ℝ} {active : List ℕ} {pf : List (ℕ × ℕ)} {vf : List VfItem}
    {propSubs : List (ℕ × ℕ)}
    (hinv : NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord active pf vf propSubs)
    (hend : ∀ r ∈ wholes,
      (f (coord r.a) = coord r.c ∧ f (coord r.b) = coord r.d) ∨
        (f (coord r.a) = coord r.d ∧ f (coord r.b) = coord r.c))
    {rem : List WholeRule} (hrem : ∀ r ∈ rem, r ∈ wholes)
    (hcheck : hasWholeOverlapWin wholes rem = true) :
    ∃ x₀ ∈ ⋃ r, Set.Icc (a r) (b r), ∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x₀ = x₀ := by
  induction rem with
  | nil => rw [hasWholeOverlapWin_nil] at hcheck; simp at hcheck
  | cons item rest ih =>
    have hitem_mem := hrem item List.mem_cons_self
    have hitem := hinv.wholes_sound item hitem_mem
    have hrest : ∀ r ∈ rest, r ∈ wholes := fun r hr ↦ hrem r (List.mem_cons_of_mem item hr)
    rcases item with ⟨am, bm, cm, dm⟩
    rw [hasWholeOverlapWin_cons] at hcheck
    cases hright :
        (Nat.ble (am + 1) cm && Nat.ble cm bm && Nat.ble (bm + 1) dm &&
          hasRuleUpperBound dm bm wholes)
    · rw [hright] at hcheck; dsimp only at hcheck
      cases hleft :
          (Nat.ble (cm + 1) am && Nat.ble am dm && Nat.ble (dm + 1) bm &&
            hasRuleLowerBound cm am wholes)
      · rw [hleft] at hcheck; dsimp only at hcheck; exact ih hrest hcheck
      · simp only [Bool.and_eq_true, Nat.ble_eq] at hleft
        have hca := hinv.mono cm hitem.2.2.1 am hitem.1 hleft.1.1.1
        have had := hinv.coord_le hitem.1 hitem.2.2.2.1 hleft.1.1.2
        have hdb := hinv.mono dm hitem.2.2.2.1 bm hitem.2.1 hleft.1.2
        have hfc := hasRuleLowerBound_sound hinv hitem.2.2.1 hitem.1 (fun _ h ↦ h) hleft.2
        obtain ⟨x₀, hx₀, hfix | hfix⟩ := exists_periodicPt_le_two_of_left_overlap
          hca had hdb hf (hend ⟨am, bm, cm, dm⟩ hitem_mem) hfc
        · rcases hitem.2.2.2.2.2.2.1 with ⟨m, ham, hbm⟩
          exact ⟨x₀, Set.mem_iUnion.mpr ⟨m, ham.trans hx₀.1, hx₀.2.trans hbm⟩,
            1, le_rfl, by omega, by simpa using hfix⟩
        · rcases hitem.2.2.2.2.2.2.1 with ⟨m, ham, hbm⟩
          exact ⟨x₀, Set.mem_iUnion.mpr ⟨m, ham.trans hx₀.1, hx₀.2.trans hbm⟩,
            2, by decide, hk, hfix⟩
    · simp only [Bool.and_eq_true, Nat.ble_eq] at hright
      have hac := hinv.mono am hitem.1 cm hitem.2.2.1 hright.1.1.1
      have hcb := hinv.coord_le hitem.2.2.1 hitem.2.1 hright.1.1.2
      have hbd := hinv.mono bm hitem.2.1 dm hitem.2.2.2.1 hright.1.2
      have hfd := hasRuleUpperBound_sound hinv hitem.2.2.2.1 hitem.2.1 (fun _ h ↦ h) hright.2
      obtain ⟨x₀, hx₀, hfix | hfix⟩ := exists_periodicPt_le_two_of_right_overlap
        hac hcb hbd hf (hend ⟨am, bm, cm, dm⟩ hitem_mem) hfd
      · rcases hitem.2.2.2.2.2.2.1 with ⟨m, ham, hbm⟩
        exact ⟨x₀, Set.mem_iUnion.mpr ⟨m, ham.trans hx₀.1, hx₀.2.trans hbm⟩,
          1, le_rfl, by omega, by simpa using hfix⟩
      · rcases hitem.2.2.2.2.2.2.1 with ⟨m, ham, hbm⟩
        exact ⟨x₀, Set.mem_iUnion.mpr ⟨m, ham.trans hx₀.1, hx₀.2.trans hbm⟩,
          2, by decide, hk, hfix⟩

/-! ### 2. Splitting, midpoint insertion, and candidate subinterval soundness -/

private lemma pairsWith_nil (x am bm : ℕ) (acc : List (ℕ × ℕ)) :
    pairsWith x am bm [] acc = acc :=
  rfl

private lemma pairsWith_cons (x am bm y : ℕ) (ys : List ℕ) (acc : List (ℕ × ℕ)) :
    pairsWith x am bm (y :: ys) acc =
      (match Nat.beq x am && Nat.beq y bm with
      | true => pairsWith x am bm ys acc
      | false => (x, y) :: pairsWith x am bm ys acc) :=
  rfl

private lemma properPairs_nil (am bm : ℕ) (acc : List (ℕ × ℕ)) :
    properPairs am bm [] acc = acc :=
  rfl

private lemma properPairs_cons (am bm x : ℕ) (xs : List ℕ) (acc : List (ℕ × ℕ)) :
    properPairs am bm (x :: xs) acc =
      pairsWith x am bm xs (properPairs am bm xs acc) :=
  rfl

private lemma addPfPts_nil (am bm : ℕ) (acc : List ℕ) : addPfPts am bm [] acc = acc := rfl

private lemma addPfPts_cons (am bm p y : ℕ) (rest : List (ℕ × ℕ)) (acc : List ℕ) :
    addPfPts am bm ((p, y) :: rest) acc =
      (match Nat.ble am p && Nat.ble p bm with
      | true => addPfPts am bm rest (insertSortedUnique p acc)
      | false => addPfPts am bm rest acc) :=
  rfl

private lemma addVfPts_nil (am bm : ℕ) (acc : List ℕ) : addVfPts am bm [] acc = acc := rfl

private lemma addVfPts_cons (am bm p lo hi : ℕ) (gen : Bool)
    (rest : List VfItem) (acc : List ℕ) :
    addVfPts am bm (⟨p, lo, hi, gen⟩ :: rest) acc =
      (match Nat.ble am p && Nat.ble p bm with
      | true => addVfPts am bm rest (insertSortedUnique p acc)
      | false => addVfPts am bm rest acc) :=
  rfl

private lemma minimalProperSubs_nil_left (pf : List (ℕ × ℕ)) (vf : List VfItem)
    (bs : List ℕ) : minimalProperSubs pf vf [] bs = [] :=
  rfl

private lemma minimalProperSubs_nil_right (pf : List (ℕ × ℕ)) (vf : List VfItem)
    (am : ℕ) (as_ : List ℕ) : minimalProperSubs pf vf (am :: as_) [] = [] :=
  rfl

private lemma minimalProperSubs_cons (pf : List (ℕ × ℕ)) (vf : List VfItem)
    (am bm : ℕ) (as_ bs : List ℕ) :
    minimalProperSubs pf vf (am :: as_) (bm :: bs) =
      let pts := addVfPts am bm vf (addPfPts am bm pf [])
      match pts with
      | [] => minimalProperSubs pf vf as_ bs
      | [_] => minimalProperSubs pf vf as_ bs
      | _ => properPairs am bm pts (minimalProperSubs pf vf as_ bs) :=
  rfl

private lemma addPfPts_inv {k : ℕ} {a b c d : Fin k → ℝ} {f : ℝ → ℝ}
    {aIdx bIdx cIdx dIdx : List ℕ} {wholes : List WholeRule}
    {coord : ℕ → ℝ} {active : List ℕ} {pfAll : List (ℕ × ℕ)} {vf : List VfItem}
    {propSubs : List (ℕ × ℕ)}
    (hinv : NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord active pfAll vf propSubs)
    {m : Fin k} (hpf_sub : ∀ it ∈ pfAll, it ∈ pfAll)
    {rem : List (ℕ × ℕ)} (hrem : ∀ it ∈ rem, it ∈ pfAll)
    {acc : List ℕ} (hacc_sort : acc.Pairwise (· < ·))
    (hacc_ok : ∀ p ∈ acc, p ∈ active ∧ a m ≤ coord p ∧ coord p ≤ b m) :
    (addPfPts (nthZero aIdx m.1) (nthZero bIdx m.1) rem acc).Pairwise (· < ·) ∧
      ∀ p ∈ addPfPts (nthZero aIdx m.1) (nthZero bIdx m.1) rem acc,
        p ∈ active ∧ a m ≤ coord p ∧ coord p ≤ b m := by
  let am := nthZero aIdx m.1
  let bm := nthZero bIdx m.1
  induction rem generalizing acc with
  | nil => rw [addPfPts_nil]; exact ⟨hacc_sort, hacc_ok⟩
  | cons item rest ih =>
    have hitem := hinv.pf_sound item (hpf_sub item (hrem item List.mem_cons_self))
    have hrest : ∀ it ∈ rest, it ∈ pfAll := fun it hit ↦ hrem it (List.mem_cons_of_mem item hit)
    rcases item with ⟨p, y⟩
    rw [addPfPts_cons]
    cases hmatch : (Nat.ble am p && Nat.ble p bm)
    · exact ih hrest hacc_sort hacc_ok
    · dsimp only
      simp only [Bool.and_eq_true, Nat.ble_eq] at hmatch
      refine ih hrest (pairwise_lt_insertSortedUnique hacc_sort) fun q hq ↦ ?_
      rw [mem_insertSortedUnique_iff] at hq
      rcases hq with rfl | hq'
      · exact ⟨hitem.1,
          hinv.a_coord m ▸ hinv.coord_le (hinv.a_mem m) hitem.1 hmatch.1,
          hinv.b_coord m ▸ hinv.coord_le hitem.1 (hinv.b_mem m) hmatch.2⟩
      · exact hacc_ok q hq'

private lemma addVfPts_inv {k : ℕ} {a b c d : Fin k → ℝ} {f : ℝ → ℝ}
    {aIdx bIdx cIdx dIdx : List ℕ} {wholes : List WholeRule}
    {coord : ℕ → ℝ} {active : List ℕ} {pf : List (ℕ × ℕ)} {vfAll : List VfItem}
    {propSubs : List (ℕ × ℕ)}
    (hinv : NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord active pf vfAll propSubs)
    {m : Fin k} {rem : List VfItem} (hrem : ∀ it ∈ rem, it ∈ vfAll)
    {acc : List ℕ} (hacc_sort : acc.Pairwise (· < ·))
    (hacc_ok : ∀ p ∈ acc, p ∈ active ∧ a m ≤ coord p ∧ coord p ≤ b m) :
    (addVfPts (nthZero aIdx m.1) (nthZero bIdx m.1) rem acc).Pairwise (· < ·) ∧
      ∀ p ∈ addVfPts (nthZero aIdx m.1) (nthZero bIdx m.1) rem acc,
        p ∈ active ∧ a m ≤ coord p ∧ coord p ≤ b m := by
  let am := nthZero aIdx m.1
  let bm := nthZero bIdx m.1
  induction rem generalizing acc with
  | nil => rw [addVfPts_nil]; exact ⟨hacc_sort, hacc_ok⟩
  | cons item rest ih =>
    have hitem := hinv.vf_sound item (hrem item List.mem_cons_self)
    have hrest : ∀ it ∈ rest, it ∈ vfAll := fun it hit ↦ hrem it (List.mem_cons_of_mem item hit)
    rcases item with ⟨p, lo, hi, gen⟩
    rw [addVfPts_cons]
    cases hmatch : (Nat.ble am p && Nat.ble p bm)
    · exact ih hrest hacc_sort hacc_ok
    · dsimp only
      simp only [Bool.and_eq_true, Nat.ble_eq] at hmatch
      refine ih hrest (pairwise_lt_insertSortedUnique hacc_sort) fun q hq ↦ ?_
      rw [mem_insertSortedUnique_iff] at hq
      rcases hq with rfl | hq'
      · exact ⟨hitem.1,
          hinv.a_coord m ▸ hinv.coord_le (hinv.a_mem m) hitem.1 hmatch.1,
          hinv.b_coord m ▸ hinv.coord_le hitem.1 (hinv.b_mem m) hmatch.2⟩
      · exact hacc_ok q hq'

private lemma pairsWith_inv {k : ℕ} {a b : Fin k → ℝ} {coord : ℕ → ℝ} {active : List ℕ}
    {m : Fin k} {x am bm : ℕ}
    (hx_ok : x ∈ active ∧ a m ≤ coord x ∧ coord x ≤ b m)
    {ys : List ℕ} (hxy : ∀ y ∈ ys, x < y)
    (hys_ok : ∀ y ∈ ys, y ∈ active ∧ a m ≤ coord y ∧ coord y ≤ b m)
    {acc : List (ℕ × ℕ)}
    (hacc : ∀ s ∈ acc, s.1 ∈ active ∧ s.2 ∈ active ∧ s.1 < s.2 ∧
      ∃ r : Fin k, a r ≤ coord s.1 ∧ coord s.2 ≤ b r) :
    ∀ s ∈ pairsWith x am bm ys acc, s.1 ∈ active ∧ s.2 ∈ active ∧ s.1 < s.2 ∧
      ∃ r : Fin k, a r ≤ coord s.1 ∧ coord s.2 ≤ b r := by
  induction ys generalizing acc with
  | nil => rw [pairsWith_nil]; exact hacc
  | cons y ys ih =>
    have hy_ok := hys_ok y List.mem_cons_self
    have hxy_lt := hxy y List.mem_cons_self
    have hrest_lt : ∀ z ∈ ys, x < z := fun z hz ↦ hxy z (List.mem_cons_of_mem y hz)
    have hrest_ok : ∀ z ∈ ys, _ := fun z hz ↦ hys_ok z (List.mem_cons_of_mem y hz)
    rw [pairsWith_cons]
    cases hskip : (Nat.beq x am && Nat.beq y bm)
    · dsimp only
      intro s hs; rcases List.mem_cons.mp hs with rfl | hs'
      · exact ⟨hx_ok.1, hy_ok.1, hxy_lt, m, hx_ok.2.1, hy_ok.2.2⟩
      · exact ih hrest_lt hrest_ok hacc s hs'
    · dsimp only; exact ih hrest_lt hrest_ok hacc

private lemma properPairs_inv {k : ℕ} {a b : Fin k → ℝ} {coord : ℕ → ℝ} {active : List ℕ}
    {m : Fin k} {am bm : ℕ} {pts : List ℕ}
    (hsort : pts.Pairwise (· < ·))
    (hpts : ∀ p ∈ pts, p ∈ active ∧ a m ≤ coord p ∧ coord p ≤ b m)
    {acc : List (ℕ × ℕ)}
    (hacc : ∀ s ∈ acc, s.1 ∈ active ∧ s.2 ∈ active ∧ s.1 < s.2 ∧
      ∃ r : Fin k, a r ≤ coord s.1 ∧ coord s.2 ≤ b r) :
    ∀ s ∈ properPairs am bm pts acc, s.1 ∈ active ∧ s.2 ∈ active ∧ s.1 < s.2 ∧
      ∃ r : Fin k, a r ≤ coord s.1 ∧ coord s.2 ≤ b r := by
  induction pts with
  | nil => rw [properPairs_nil]; exact hacc
  | cons x xs ih =>
    rw [properPairs_cons]
    have hcons := List.pairwise_cons.mp hsort
    have hx_ok := hpts x List.mem_cons_self
    have hxs_ok : ∀ p ∈ xs, _ := fun p hp ↦ hpts p (List.mem_cons_of_mem x hp)
    exact pairsWith_inv hx_ok hcons.1 hxs_ok (ih hcons.2 hxs_ok)

/-- Soundness of `minimalProperSubs`: every generated subinterval pair `(u, v)` belongs to
`active` with `u < v` and lies inside some interval `[a m, b m]`. -/
lemma minimalProperSubs_sound {k : ℕ}
    {a b c d : Fin k → ℝ} {f : ℝ → ℝ}
    {aIdx bIdx cIdx dIdx : List ℕ} {wholes : List WholeRule}
    {coord : ℕ → ℝ} {active : List ℕ} {pf : List (ℕ × ℕ)} {vf : List VfItem}
    {propSubs₀ : List (ℕ × ℕ)}
    (hinv : NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord active pf vf propSubs₀)
    {as_ bs : List ℕ} (has_len : as_.length = bs.length)
    (hmem : ∀ j (_hj : j < as_.length),
      ∃ m : Fin k, nthZero as_ j = nthZero aIdx m.1 ∧ nthZero bs j = nthZero bIdx m.1) :
    ∀ sub ∈ minimalProperSubs pf vf as_ bs,
      sub.1 ∈ active ∧ sub.2 ∈ active ∧ sub.1 < sub.2 ∧
        ∃ m : Fin k, a m ≤ coord sub.1 ∧ coord sub.2 ≤ b m := by
  induction as_ generalizing bs with
  | nil => intro sub hs; rw [minimalProperSubs_nil_left] at hs; cases hs
  | cons am restA ih =>
    cases bs with
    | nil => simp at has_len
    | cons bm restB =>
      rw [minimalProperSubs_cons]
      obtain ⟨m, hmA, hmB⟩ := hmem 0 (Nat.zero_lt_succ restA.length)
      rw [nthZero_cons_zero] at hmA hmB
      have hih : ∀ sub ∈ minimalProperSubs pf vf restA restB,
          sub.1 ∈ active ∧ sub.2 ∈ active ∧ sub.1 < sub.2 ∧
            ∃ r : Fin k, a r ≤ coord sub.1 ∧ coord sub.2 ≤ b r :=
        ih (by simpa using has_len) fun j hj ↦ by
          simpa only [nthZero_cons_succ] using hmem (j + 1) (Nat.succ_lt_succ hj)
      have hpf_pts := addPfPts_inv hinv (m := m) (fun _ h ↦ h) (fun _ h ↦ h)
        List.Pairwise.nil (fun _ h ↦ by cases h)
      have hvf_pts := addVfPts_inv hinv (m := m) (fun _ h ↦ h) hpf_pts.1 hpf_pts.2
      rw [← hmA, ← hmB] at hvf_pts
      dsimp only
      cases hpts : addVfPts am bm vf (addPfPts am bm pf []) with
      | nil => exact hih
      | cons p₁ ps =>
        cases ps with
        | nil => exact hih
        | cons p₂ ps' =>
          rw [hpts] at hvf_pts
          exact properPairs_inv hvf_pts.1 hvf_pts.2 hih

private lemma splitBisect_nil (active : List ℕ) : splitBisect active [] = none := rfl

private lemma splitBisect_cons (active : List ℕ) (p lo hi : ℕ) (gen : Bool)
    (rest : List VfItem) :
    splitBisect active (⟨p, lo, hi, gen⟩ :: rest) =
      withNat (lo + 2) (fun lo2 ↦
        match Nat.ble lo2 hi with
        | true =>
          withNat (lo + 1) fun lo1 ↦
            withNat (hi - 1) fun hi1 ↦
              match filterBetween lo1 hi1 active with
              | [] =>
                match splitBisect active rest with
                | none => none
                | some (bef, it, mid, aft) => some (⟨p, lo, hi, gen⟩ :: bef, it, mid, aft)
              | mids =>
                some ([], ⟨p, lo, hi, gen⟩, nthZero mids (mids.length / 2), rest)
        | false =>
          match splitBisect active rest with
          | none => none
          | some (bef, it, mid, aft) => some (⟨p, lo, hi, gen⟩ :: bef, it, mid, aft)) :=
  rfl

private lemma splitBisect_sound {active : List ℕ} {vf bef aft : List VfItem}
    {it : VfItem} {mid : ℕ}
    (hs : splitBisect active vf = some (bef, it, mid, aft)) :
    it ∈ vf ∧ (∀ x ∈ bef, x ∈ vf) ∧ (∀ x ∈ aft, x ∈ vf) ∧
      mid ∈ active ∧ it.lo < mid ∧ mid < it.hi := by
  induction vf generalizing bef with
  | nil => rw [splitBisect_nil] at hs; simp at hs
  | cons item rest ih =>
    rcases item with ⟨p, lo, hi, gen⟩
    rw [splitBisect_cons, withNat_eq] at hs
    cases hble : Nat.ble (lo + 2) hi
    · rw [hble] at hs; dsimp only at hs
      cases hrec : splitBisect active rest with
      | none => rw [hrec] at hs; simp at hs
      | some res =>
        rcases res with ⟨bef', it', mid', aft'⟩
        rw [hrec] at hs; dsimp only at hs
        rcases Prod.mk.inj (Option.some.inj hs) with ⟨rfl, h1⟩
        rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        obtain ⟨hit, hbef, haft, hmid, hlo, hhi⟩ := ih hrec
        refine ⟨List.mem_cons_of_mem _ hit, fun x hx ↦ ?_,
          fun x hx ↦ List.mem_cons_of_mem _ (haft x hx), hmid, hlo, hhi⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hbef x hx')
    · rw [hble] at hs; dsimp only at hs
      rw [withNat_eq, withNat_eq] at hs
      cases hfilt : filterBetween (lo + 1) (hi - 1) active with
      | nil =>
        rw [hfilt] at hs; dsimp only at hs
        cases hrec : splitBisect active rest with
        | none => rw [hrec] at hs; simp at hs
        | some res =>
          rcases res with ⟨bef', it', mid', aft'⟩
          rw [hrec] at hs; dsimp only at hs
          rcases Prod.mk.inj (Option.some.inj hs) with ⟨rfl, h1⟩
          rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
          rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          obtain ⟨hit, hbef, haft, hmid, hlo, hhi⟩ := ih hrec
          refine ⟨List.mem_cons_of_mem _ hit, fun x hx ↦ ?_,
            fun x hx ↦ List.mem_cons_of_mem _ (haft x hx), hmid, hlo, hhi⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hbef x hx')
      | cons m ms =>
        rw [hfilt] at hs; dsimp only at hs
        rcases Prod.mk.inj (Option.some.inj hs) with ⟨rfl, h1⟩
        rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        have hlt_len : (m :: ms).length / 2 < (m :: ms).length :=
          Nat.div_lt_self (Nat.succ_pos _) (by decide)
        have hmem_filt : nthZero (m :: ms) ((m :: ms).length / 2) ∈
            filterBetween (lo + 1) (hi - 1) active := by
          rw [hfilt]; exact nthZero_mem_of_nonempty hlt_len
        obtain ⟨hm_act, hm_lo, hm_hi⟩ := filterBetween_spec hmem_filt
        have hlo2 : lo + 2 ≤ hi := Nat.le_of_ble_eq_true hble
        dsimp only
        exact ⟨List.mem_cons_self, fun _ hx ↦ False.elim (List.not_mem_nil hx),
          fun x hx ↦ List.mem_cons_of_mem _ hx, hm_act, by omega, by omega⟩

private lemma splitInsert_nil : splitInsert [] = none := rfl

private lemma splitInsert_cons_false (p lo hi : ℕ) (rest : List VfItem) :
    splitInsert (⟨p, lo, hi, false⟩ :: rest) = some ([], (p, lo, hi), rest) :=
  rfl

private lemma splitInsert_cons_true (p lo hi : ℕ) (rest : List VfItem) :
    splitInsert (⟨p, lo, hi, true⟩ :: rest) =
      (match splitInsert rest with
      | none => none
      | some (bef, trip, aft) => some (⟨p, lo, hi, true⟩ :: bef, trip, aft)) :=
  rfl

private lemma splitInsert_sound {vf bef aft : List VfItem} {p lo hi : ℕ}
    (hs : splitInsert vf = some (bef, (p, lo, hi), aft)) :
    ⟨p, lo, hi, false⟩ ∈ vf ∧ (∀ x ∈ bef, x ∈ vf) ∧ (∀ x ∈ aft, x ∈ vf) := by
  induction vf generalizing bef with
  | nil => rw [splitInsert_nil] at hs; simp at hs
  | cons item rest ih =>
    rcases item with ⟨ip, ilo, ihi, igen⟩
    cases igen
    · rw [splitInsert_cons_false] at hs
      rcases Prod.mk.inj (Option.some.inj hs) with ⟨rfl, h1⟩
      rcases Prod.mk.inj h1 with ⟨htrip, rfl⟩
      rcases Prod.mk.inj htrip with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact ⟨List.mem_cons_self, fun _ hx ↦ False.elim (List.not_mem_nil hx),
        fun x hx ↦ List.mem_cons_of_mem _ hx⟩
    · rw [splitInsert_cons_true] at hs
      cases hrec : splitInsert rest with
      | none => rw [hrec] at hs; simp at hs
      | some res =>
        rcases res with ⟨bef', trip', aft'⟩
        rw [hrec] at hs; dsimp only at hs
        rcases Prod.mk.inj (Option.some.inj hs) with ⟨rfl, h1⟩
        rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        obtain ⟨hit, hbef, haft⟩ := ih hrec
        refine ⟨List.mem_cons_of_mem _ hit, fun x hx ↦ ?_,
          fun x hx ↦ List.mem_cons_of_mem _ (haft x hx)⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hbef x hx')

private lemma buildSlotExtras_zero (mid lo hi : ℕ) (aIdx bIdx cIdx dIdx pi ro2 : List ℕ) :
    buildSlotExtras mid lo hi aIdx bIdx cIdx dIdx pi ro2 0 = ([], []) :=
  rfl

private lemma buildSlotExtras_succ (mid lo hi : ℕ) (aIdx bIdx cIdx dIdx pi ro2 : List ℕ)
    (n : ℕ) :
    buildSlotExtras mid lo hi aIdx bIdx cIdx dIdx pi ro2 (n + 1) =
      (match buildSlotExtras mid lo hi aIdx bIdx cIdx dIdx pi ro2 n with
      | (evf, hori) =>
        let am := nthZero aIdx n
        let bm := nthZero bIdx n
        match Nat.ble am lo && Nat.ble hi bm with
        | true =>
          let pim := nthZero pi n
          let item : VfItem := ⟨mid, nthZero cIdx pim, nthZero dIdx pim, true⟩
          let hori' :=
            match memNat n ro2 with
            | true => n :: hori
            | false => hori
          (item :: evf, hori')
        | false => (evf, hori)) :=
  rfl

private lemma buildSlotExtras_sound {k : ℕ}
    {a b c d : Fin k → ℝ} {π : Equiv.Perm (Fin k)} {f : ℝ → ℝ}
    {aIdx bIdx cIdx dIdx pi : List ℕ} {wholes : List WholeRule}
    {coord coord' : ℕ → ℝ} {active newActive : List ℕ} {pf : List (ℕ × ℕ)} {vf : List VfItem}
    {propSubs : List (ℕ × ℕ)}
    (hinv : NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord active pf vf propSubs)
    (hmono' : ∀ x ∈ newActive, ∀ y ∈ newActive, x < y → coord' x < coord' y)
    (hact_sub : ∀ x ∈ active, x ∈ newActive)
    (hcoord_eq : ∀ x ∈ active, coord' x = coord x)
    (hc_lt : ∀ q : Fin k, c q < d q)
    (hreal_im : ∀ m : Fin k, f '' Set.Icc (a m) (b m) = Set.Icc (c (π m)) (d (π m)))
    (hpi_val : ∀ m : Fin k, nthZero pi m.1 = (π m).1)
    {mid lo hi : ℕ} (hmid_mem : mid ∈ newActive) (hlo_mid : lo < mid) (hmid_hi : mid < hi)
    (ro2 : List ℕ) {n : ℕ} (hn : n ≤ k) :
    ∀ it ∈ (buildSlotExtras mid lo hi aIdx bIdx cIdx dIdx pi ro2 n).1,
      it.p ∈ newActive ∧ it.lo ∈ newActive ∧ it.hi ∈ newActive ∧ it.lo ≤ it.hi ∧
        coord' it.lo ≤ f (coord' it.p) ∧ f (coord' it.p) ≤ coord' it.hi := by
  induction n with
  | zero => intro it hit; rw [buildSlotExtras_zero] at hit; cases hit
  | succ n ih =>
    rw [buildSlotExtras_succ]
    cases hrec : buildSlotExtras mid lo hi aIdx bIdx cIdx dIdx pi ro2 n with
    | mk evf hori =>
      dsimp only
      have hih : ∀ it ∈ evf, _ := fun it hit ↦
        ih (Nat.le_of_succ_le hn) it (hrec ▸ hit)
      cases hmatch : (Nat.ble (nthZero aIdx n) lo && Nat.ble hi (nthZero bIdx n))
      · exact hih
      · dsimp only
        intro it hit
        rcases List.mem_cons.mp hit with rfl | hit'
        · simp only [Bool.and_eq_true, Nat.ble_eq] at hmatch
          let mf : Fin k := ⟨n, by omega⟩
          have ham_new : nthZero aIdx mf.1 ∈ newActive := hact_sub _ (hinv.a_mem mf)
          have hbm_new : nthZero bIdx mf.1 ∈ newActive := hact_sub _ (hinv.b_mem mf)
          have hmid_Icc : coord' mid ∈ Set.Icc (a mf) (b mf) := by
            have h1 : coord' (nthZero aIdx mf.1) < coord' mid :=
              hmono' _ ham_new _ hmid_mem (Nat.lt_of_le_of_lt hmatch.1 hlo_mid)
            have h2 : coord' mid < coord' (nthZero bIdx mf.1) :=
              hmono' _ hmid_mem _ hbm_new (Nat.lt_of_lt_of_le hmid_hi hmatch.2)
            rw [hcoord_eq _ (hinv.a_mem mf), hinv.a_coord mf] at h1
            rw [hcoord_eq _ (hinv.b_mem mf), hinv.b_coord mf] at h2
            exact ⟨h1.le, h2.le⟩
          have hfmid : f (coord' mid) ∈ Set.Icc (c (π mf)) (d (π mf)) :=
            hreal_im mf ▸ Set.mem_image_of_mem f hmid_Icc
          have hpim : nthZero pi n = (π mf).1 := hpi_val mf
          have hc_mem : nthZero cIdx (nthZero pi n) ∈ active := by
            rw [hpim]; exact hinv.c_mem (π mf)
          have hd_mem : nthZero dIdx (nthZero pi n) ∈ active := by
            rw [hpim]; exact hinv.d_mem (π mf)
          have hc_coord : coord' (nthZero cIdx (nthZero pi n)) = c (π mf) := by
            rw [hcoord_eq _ hc_mem, hpim]; exact hinv.c_coord (π mf)
          have hd_coord : coord' (nthZero dIdx (nthZero pi n)) = d (π mf) := by
            rw [hcoord_eq _ hd_mem, hpim]; exact hinv.d_coord (π mf)
          have hcd_le : nthZero cIdx (nthZero pi n) ≤ nthZero dIdx (nthZero pi n) := by
            by_contra! hlt
            have hgt := hinv.mono _ hd_mem _ hc_mem hlt
            rw [hpim, hinv.d_coord (π mf), hinv.c_coord (π mf)] at hgt
            exact (hc_lt (π mf)).not_gt hgt
          exact ⟨hmid_mem, hact_sub _ hc_mem, hact_sub _ hd_mem, hcd_le,
            hc_coord.symm ▸ hfmid.1, hd_coord.symm ▸ hfmid.2⟩
        · exact hih it hit'

/-! ### 3. Bounded case-splitting search soundness (`solveNode_sound`) -/

private lemma solveNode_succ (k kSub1 kSub2 : ℕ) (usePair2 : Bool)
    (aIdx bIdx cIdx dIdx pi : List ℕ) (wholeRules : List WholeRule)
    (fuel : ℕ) (ro1 ro2 : List ℕ) (pf : List (ℕ × ℕ)) (vf : List VfItem)
    (active : List ℕ) (propSubs : List (ℕ × ℕ)) :
    solveNode k kSub1 kSub2 usePair2 aIdx bIdx cIdx dIdx pi wholeRules (fuel + 1)
        ro1 ro2 pf vf active propSubs =
      (match hasPfFixedPt pf aIdx bIdx with
      | true => true
      | false =>
        match checkWholeLoop kSub2 usePair2 wholeRules pf vf wholeRules [] with
        | true => true
        | false =>
          match checkPropLoop kSub1 wholeRules pf vf propSubs with
          | true => true
          | false =>
            match ro1 with
            | m :: rest1 =>
              match Nat.ble (m + 1) k with
              | true =>
                withNat (nthZero aIdx m) fun am ↦
                  withNat (nthZero bIdx m) fun bm ↦
                    withNat (nthZero pi m) fun pim ↦
                      withNat (nthZero cIdx pim) fun cm ↦
                        withNat (nthZero dIdx pim) fun dm ↦
                          let pf1 := (am, dm) :: (bm, cm) :: pf
                          let pf2 := (am, cm) :: (bm, dm) :: pf
                          solveNode k kSub1 kSub2 usePair2 aIdx bIdx cIdx dIdx pi wholeRules fuel
                              rest1 ro2 pf1 vf active propSubs &&
                            solveNode k kSub1 kSub2 usePair2 aIdx bIdx cIdx dIdx pi wholeRules fuel
                              rest1 ro2 pf2 vf active propSubs
              | false => false
            | [] =>
              match splitBisect active vf with
              | some (bef, it, mid, aft) =>
                match it with
                | ⟨p, lo, hi, gen⟩ =>
                  solveNode k kSub1 kSub2 usePair2 aIdx bIdx cIdx dIdx pi wholeRules fuel
                      [] ro2 pf (bef ++ ⟨p, lo, mid, gen⟩ :: aft) active propSubs &&
                    solveNode k kSub1 kSub2 usePair2 aIdx bIdx cIdx dIdx pi wholeRules fuel
                      [] ro2 pf (bef ++ ⟨p, mid, hi, gen⟩ :: aft) active propSubs
              | none =>
                match splitInsert vf with
                | some (bef, trip, aft) =>
                  match trip with
                  | (p, lo, hi) =>
                    let vfRest := bef ++ aft
                    let pfLo := (p, lo) :: pf
                    let pfHi := (p, hi) :: pf
                    solveNode k kSub1 kSub2 usePair2 aIdx bIdx cIdx dIdx pi wholeRules fuel
                        [] ro2 pfLo vfRest active propSubs &&
                      solveNode k kSub1 kSub2 usePair2 aIdx bIdx cIdx dIdx pi wholeRules fuel
                        [] ro2 pfHi vfRest active propSubs &&
                      (withNat (lo + 2) fun lo2 ↦
                        withNat (lo + 1) fun lo1 ↦
                          withNat (hi - 1) fun hi1 ↦
                            match Nat.ble lo2 hi && !(anyBetween lo1 hi1 active) with
                            | true =>
                              withNat ((lo + hi) / 2) fun mid ↦
                                withNatList (insertSorted mid active) fun newActive ↦
                                  match buildSlotExtras mid lo hi aIdx bIdx cIdx dIdx pi ro2 k with
                                  | (extraVf, hitOri) =>
                                    let newRo2 := removeList hitOri ro2
                                    let newPf := (p, mid) :: pf
                                    let newVf := vfRest ++ extraVf
                                    solveNode k kSub1 kSub2 usePair2 aIdx bIdx cIdx dIdx pi
                                      wholeRules fuel hitOri newRo2 newPf newVf newActive
                                      (minimalProperSubs newPf newVf aIdx bIdx)
                            | false => false)
                | none =>
                  match ro2 with
                  | m :: rest2 =>
                    match Nat.ble (m + 1) k with
                    | true =>
                      withNat (nthZero aIdx m) fun am ↦
                        withNat (nthZero bIdx m) fun bm ↦
                          withNat (nthZero pi m) fun pim ↦
                            withNat (nthZero cIdx pim) fun cm ↦
                              withNat (nthZero dIdx pim) fun dm ↦
                                let pf1 := (am, dm) :: (bm, cm) :: pf
                                let pf2 := (am, cm) :: (bm, dm) :: pf
                                solveNode k kSub1 kSub2 usePair2 aIdx bIdx cIdx dIdx pi
                                    wholeRules fuel [] rest2 pf1 vf active propSubs &&
                                  solveNode k kSub1 kSub2 usePair2 aIdx bIdx cIdx dIdx pi
                                    wholeRules fuel [] rest2 pf2 vf active propSubs
                    | false => false
                  | [] => false) :=
  rfl

private lemma nodeInv_ori_branch {k : ℕ}
    {a b c d : Fin k → ℝ} {π : Equiv.Perm (Fin k)} {ori : Fin k → Bool} {f : ℝ → ℝ}
    {aIdx bIdx cIdx dIdx pi : List ℕ} {wholes : List WholeRule}
    {coord : ℕ → ℝ} {active : List ℕ} {pf : List (ℕ × ℕ)} {vf : List VfItem}
    {propSubs : List (ℕ × ℕ)}
    (hinv : NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord active pf vf propSubs)
    (hreal : ∀ m : Fin k, f '' Set.Icc (a m) (b m) = Set.Icc (c (π m)) (d (π m)) ∧
      (if ori m then f (a m) = c (π m) ∧ f (b m) = d (π m)
       else f (a m) = d (π m) ∧ f (b m) = c (π m)))
    (hpi_val : ∀ m : Fin k, nthZero pi m.1 = (π m).1)
    {m : ℕ} (hm : m < k) :
    let mf : Fin k := ⟨m, hm⟩
    let am := nthZero aIdx m
    let bm := nthZero bIdx m
    let pim := nthZero pi m
    let cm := nthZero cIdx pim
    let dm := nthZero dIdx pim
    (ori mf = false →
      NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord active
        ((am, dm) :: (bm, cm) :: pf) vf propSubs) ∧
    (ori mf = true →
      NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord active
        ((am, cm) :: (bm, dm) :: pf) vf propSubs) := by
  let mf : Fin k := ⟨m, hm⟩
  have hpim : nthZero pi m = (π mf).1 := hpi_val mf
  have ham_mem : nthZero aIdx m ∈ active := hinv.a_mem mf
  have hbm_mem : nthZero bIdx m ∈ active := hinv.b_mem mf
  have hcm_mem : nthZero cIdx (nthZero pi m) ∈ active := hpim ▸ hinv.c_mem (π mf)
  have hdm_mem : nthZero dIdx (nthZero pi m) ∈ active := hpim ▸ hinv.d_mem (π mf)
  have ha_eq : coord (nthZero aIdx m) = a mf := hinv.a_coord mf
  have hb_eq : coord (nthZero bIdx m) = b mf := hinv.b_coord mf
  have hc_eq : coord (nthZero cIdx (nthZero pi m)) = c (π mf) := hpim ▸ hinv.c_coord (π mf)
  have hd_eq : coord (nthZero dIdx (nthZero pi m)) = d (π mf) := hpim ▸ hinv.d_coord (π mf)
  constructor
  · intro hori
    have hend := (hreal mf).2
    have hori' : ori mf = false := hori
    simp only [hori', Bool.false_eq_true, ↓reduceIte] at hend
    refine ⟨hinv.mono, hinv.a_len, hinv.b_len, hinv.c_len, hinv.d_len,
      hinv.a_mem, hinv.b_mem, hinv.c_mem, hinv.d_mem,
      hinv.a_coord, hinv.b_coord, hinv.c_coord, hinv.d_coord,
      hinv.wholes_sound, fun item hitem ↦ ?_, hinv.vf_sound, hinv.prop_sound⟩
    rcases List.mem_cons.mp hitem with rfl | hitem'
    · exact ⟨ham_mem, hdm_mem, by rw [ha_eq, hd_eq, hend.1]⟩
    · rcases List.mem_cons.mp hitem' with rfl | hitem''
      · exact ⟨hbm_mem, hcm_mem, by rw [hb_eq, hc_eq, hend.2]⟩
      · exact hinv.pf_sound item hitem''
  · intro hori
    have hend := (hreal mf).2
    have hori' : ori mf = true := hori
    simp only [hori', ↓reduceIte] at hend
    refine ⟨hinv.mono, hinv.a_len, hinv.b_len, hinv.c_len, hinv.d_len,
      hinv.a_mem, hinv.b_mem, hinv.c_mem, hinv.d_mem,
      hinv.a_coord, hinv.b_coord, hinv.c_coord, hinv.d_coord,
      hinv.wholes_sound, fun item hitem ↦ ?_, hinv.vf_sound, hinv.prop_sound⟩
    rcases List.mem_cons.mp hitem with rfl | hitem'
    · exact ⟨ham_mem, hcm_mem, by rw [ha_eq, hc_eq, hend.1]⟩
    · rcases List.mem_cons.mp hitem' with rfl | hitem''
      · exact ⟨hbm_mem, hdm_mem, by rw [hb_eq, hd_eq, hend.2]⟩
      · exact hinv.pf_sound item hitem''

private lemma nodeInv_insert_mid {k : ℕ}
    {a b c d : Fin k → ℝ} {π : Equiv.Perm (Fin k)} {f : ℝ → ℝ}
    {aIdx bIdx cIdx dIdx pi : List ℕ} {wholes : List WholeRule}
    {coord : ℕ → ℝ} {active : List ℕ} {pf : List (ℕ × ℕ)} {vf bef aft : List VfItem}
    {propSubs : List (ℕ × ℕ)}
    (hinv : NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord active pf vf propSubs)
    (hc_lt : ∀ q : Fin k, c q < d q)
    (hreal_im : ∀ m : Fin k, f '' Set.Icc (a m) (b m) = Set.Icc (c (π m)) (d (π m)))
    (hpi_val : ∀ m : Fin k, nthZero pi m.1 = (π m).1)
    {p lo hi : ℕ} (hp_mem : p ∈ active) (hlo_mem : lo ∈ active) (hhi_mem : hi ∈ active)
    (hlo_lt : coord lo < f (coord p)) (hhi_lt : f (coord p) < coord hi)
    (hbef : ∀ x ∈ bef, x ∈ vf) (haft : ∀ x ∈ aft, x ∈ vf)
    (hguard : (Nat.ble (lo + 2) hi && !(anyBetween (lo + 1) (hi - 1) active)) = true)
    (ro2 : List ℕ) :
    let mid := (lo + hi) / 2
    let newActive := insertSorted mid active
    let coord' := Function.update coord mid (f (coord p))
    let newPf := (p, mid) :: pf
    let newVf := (bef ++ aft) ++ (buildSlotExtras mid lo hi aIdx bIdx cIdx dIdx pi ro2 k).1
    NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord' newActive newPf newVf
      (minimalProperSubs newPf newVf aIdx bIdx) := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, anyBetween_eq_false_iff] at hguard
  rcases hguard with ⟨hlo2, hno_act⟩
  let mid := (lo + hi) / 2
  have hlo_mid : lo + 1 ≤ mid := by dsimp [mid]; omega
  have hmid_hi : mid ≤ hi - 1 := by dsimp [mid]; omega
  have hmid_not_act : mid ∉ active := fun hmem ↦ hno_act mid hmem ⟨hlo_mid, hmid_hi⟩
  let newActive := insertSorted mid active
  let coord' := Function.update coord mid (f (coord p))
  have hcoord'_act : ∀ x ∈ active, coord' x = coord x := fun x hx ↦ by
    dsimp [coord']; rw [Function.update_of_ne]; intro h; exact hmid_not_act (h ▸ hx)
  have hcoord'_mid : coord' mid = f (coord p) := by
    dsimp [coord']; exact Function.update_self mid (f (coord p)) coord
  have hact_sub : ∀ x ∈ active, x ∈ newActive := fun x hx ↦
    mem_insertSorted_iff.mpr (Or.inr hx)
  have hmid_mem : mid ∈ newActive := mem_insertSorted_iff.mpr (Or.inl rfl)
  have hmono' : ∀ x ∈ newActive, ∀ y ∈ newActive, x < y → coord' x < coord' y := by
    intro x hx y hy hxy
    rw [mem_insertSorted_iff] at hx hy
    rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
    · exact absurd hxy (lt_irrefl _)
    · rw [hcoord'_mid, hcoord'_act y hy']
      have hy_ge : hi ≤ y := by
        by_contra! hlt
        exact hno_act y hy' ⟨by omega, by omega⟩
      exact hhi_lt.trans_le (hinv.coord_le hhi_mem hy' hy_ge)
    · rw [hcoord'_act x hx', hcoord'_mid]
      have hx_le : x ≤ lo := by
        by_contra! hlt
        exact hno_act x hx' ⟨by omega, by omega⟩
      exact (hinv.coord_le hx' hlo_mem hx_le).trans_lt hlo_lt
    · rw [hcoord'_act x hx', hcoord'_act y hy']
      exact hinv.mono x hx' y hy' hxy
  have ha_mem' : ∀ m : Fin k, nthZero aIdx m.1 ∈ newActive := fun m ↦ hact_sub _ (hinv.a_mem m)
  have hb_mem' : ∀ m : Fin k, nthZero bIdx m.1 ∈ newActive := fun m ↦ hact_sub _ (hinv.b_mem m)
  have hc_mem' : ∀ q : Fin k, nthZero cIdx q.1 ∈ newActive := fun q ↦ hact_sub _ (hinv.c_mem q)
  have hd_mem' : ∀ q : Fin k, nthZero dIdx q.1 ∈ newActive := fun q ↦ hact_sub _ (hinv.d_mem q)
  have ha_c' : ∀ m : Fin k, coord' (nthZero aIdx m.1) = a m := fun m ↦ by
    rw [hcoord'_act _ (hinv.a_mem m), hinv.a_coord m]
  have hb_c' : ∀ m : Fin k, coord' (nthZero bIdx m.1) = b m := fun m ↦ by
    rw [hcoord'_act _ (hinv.b_mem m), hinv.b_coord m]
  have hc_c' : ∀ q : Fin k, coord' (nthZero cIdx q.1) = c q := fun q ↦ by
    rw [hcoord'_act _ (hinv.c_mem q), hinv.c_coord q]
  have hd_c' : ∀ q : Fin k, coord' (nthZero dIdx q.1) = d q := fun q ↦ by
    rw [hcoord'_act _ (hinv.d_mem q), hinv.d_coord q]
  have hwh' : ∀ r ∈ wholes, r.a ∈ newActive ∧ r.b ∈ newActive ∧ r.c ∈ newActive ∧
      r.d ∈ newActive ∧ r.a < r.b ∧ r.c < r.d ∧
      (∃ m : Fin k, a m ≤ coord' r.a ∧ coord' r.b ≤ b m) ∧
      f '' Set.Icc (coord' r.a) (coord' r.b) = Set.Icc (coord' r.c) (coord' r.d) := by
    intro r hr
    obtain ⟨ha, hb, hc, hd, hab, hcd, hm, him⟩ := hinv.wholes_sound r hr
    rw [hcoord'_act r.a ha, hcoord'_act r.b hb, hcoord'_act r.c hc, hcoord'_act r.d hd]
    exact ⟨hact_sub _ ha, hact_sub _ hb, hact_sub _ hc, hact_sub _ hd, hab, hcd, hm, him⟩
  have hpf' : ∀ item ∈ ((p, mid) :: pf), item.1 ∈ newActive ∧ item.2 ∈ newActive ∧
      f (coord' item.1) = coord' item.2 := by
    intro item hitem
    rcases List.mem_cons.mp hitem with rfl | hitem'
    · exact ⟨hact_sub p hp_mem, hmid_mem, by rw [hcoord'_act p hp_mem, hcoord'_mid]⟩
    · obtain ⟨h1, h2, h3⟩ := hinv.pf_sound item hitem'
      exact ⟨hact_sub _ h1, hact_sub _ h2,
        by rw [hcoord'_act _ h1, hcoord'_act _ h2, h3]⟩
  have hlo_mid_lt : lo < mid := by omega
  have hmid_hi_lt : mid < hi := by omega
  have hextra := buildSlotExtras_sound hinv hmono' hact_sub hcoord'_act hc_lt hreal_im hpi_val
    hmid_mem hlo_mid_lt hmid_hi_lt ro2 (le_rfl (a := k))
  have hvf' : ∀ it ∈ ((bef ++ aft) ++
      (buildSlotExtras mid lo hi aIdx bIdx cIdx dIdx pi ro2 k).1),
      it.p ∈ newActive ∧ it.lo ∈ newActive ∧ it.hi ∈ newActive ∧ it.lo ≤ it.hi ∧
        coord' it.lo ≤ f (coord' it.p) ∧ f (coord' it.p) ≤ coord' it.hi := by
    intro it hit
    rcases List.mem_append.mp hit with hit_rest | hit_ext
    · have hit_vf : it ∈ vf := by
        rcases List.mem_append.mp hit_rest with h1 | h2
        exacts [hbef it h1, haft it h2]
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv.vf_sound it hit_vf
      refine ⟨hact_sub _ h1, hact_sub _ h2, hact_sub _ h3, h4, ?_, ?_⟩
      · rw [hcoord'_act _ h2, hcoord'_act _ h1]; exact h5
      · rw [hcoord'_act _ h1, hcoord'_act _ h3]; exact h6
    · exact hextra it hit_ext
  have hpre : NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord' newActive ((p, mid) :: pf)
      ((bef ++ aft) ++ (buildSlotExtras mid lo hi aIdx bIdx cIdx dIdx pi ro2 k).1) [] :=
    ⟨hmono', hinv.a_len, hinv.b_len, hinv.c_len, hinv.d_len,
      ha_mem', hb_mem', hc_mem', hd_mem', ha_c', hb_c', hc_c', hd_c',
      hwh', hpf', hvf', fun _ h ↦ by cases h⟩
  have hprop := minimalProperSubs_sound hpre (hinv.a_len.trans hinv.b_len.symm)
    fun j hj ↦ ⟨⟨j, hinv.a_len ▸ hj⟩, rfl, rfl⟩
  exact ⟨hmono', hinv.a_len, hinv.b_len, hinv.c_len, hinv.d_len,
    ha_mem', hb_mem', hc_mem', hd_mem', ha_c', hb_c', hc_c', hd_c',
    hwh', hpf', hvf', hprop⟩

/-- Soundness of `solveNode`: if the bounded case-splitting verifier returns `true` on a valid
realization state `NodeInv`, then $\bigcup_m [a_m, b_m]$ contains a periodic point of period at
most $k$. -/
theorem solveNode_sound {k kSub1 kSub2 : ℕ} (hk : 2 ≤ k)
    (hkSub1 : kSub1 = k - 1) (hkSub2 : kSub2 = k - 2)
    (usePair2 : Bool) (hpair2 : usePair2 = true → 4 ≤ k)
    {a b c d : Fin k → ℝ} {π : Equiv.Perm (Fin k)} {ori : Fin k → Bool} {f : ℝ → ℝ}
    (hf : Continuous f) (hc_lt : ∀ q : Fin k, c q < d q)
    (hreal : ∀ m : Fin k, f '' Set.Icc (a m) (b m) = Set.Icc (c (π m)) (d (π m)) ∧
      (if ori m then f (a m) = c (π m) ∧ f (b m) = d (π m)
       else f (a m) = d (π m) ∧ f (b m) = c (π m)))
    {aIdx bIdx cIdx dIdx pi : List ℕ} {wholes : List WholeRule}
    (hpi_val : ∀ m : Fin k, nthZero pi m.1 = (π m).1)
    {fuel : ℕ} {ro1 ro2 : List ℕ} {coord : ℕ → ℝ} {active : List ℕ}
    {pf : List (ℕ × ℕ)} {vf : List VfItem} {propSubs : List (ℕ × ℕ)}
    (hinv : NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord active pf vf propSubs)
    (hsolve : solveNode k kSub1 kSub2 usePair2 aIdx bIdx cIdx dIdx pi wholes fuel
      ro1 ro2 pf vf active propSubs = true) :
    ∃ x₀ ∈ ⋃ m, Set.Icc (a m) (b m), ∃ l, 1 ≤ l ∧ l ≤ k ∧ f^[l] x₀ = x₀ := by
  induction fuel generalizing ro1 ro2 coord active pf vf propSubs with
  | zero =>
    rw [show solveNode k kSub1 kSub2 usePair2 aIdx bIdx cIdx dIdx pi wholes 0
        ro1 ro2 pf vf active propSubs = false from rfl] at hsolve
    simp at hsolve
  | succ fuel ih =>
    rw [solveNode_succ] at hsolve
    cases hpf : hasPfFixedPt pf aIdx bIdx
    · rw [hpf] at hsolve; dsimp only at hsolve
      cases hwh : checkWholeLoop kSub2 usePair2 wholes pf vf wholes []
      · rw [hwh] at hsolve; dsimp only at hsolve
        cases hpr : checkPropLoop kSub1 wholes pf vf propSubs
        · rw [hpr] at hsolve; dsimp only at hsolve
          cases ro1 with
          | cons m rest1 =>
            dsimp only at hsolve
            cases hm : Nat.ble (m + 1) k
            · rw [hm] at hsolve; simp at hsolve
            · rw [hm] at hsolve; dsimp only at hsolve
              simp only [Nat.ble_eq] at hm
              simp only [withNat_eq, Bool.and_eq_true] at hsolve
              obtain ⟨hinvF, hinvT⟩ := nodeInv_ori_branch hinv hreal hpi_val hm
              cases hori : ori ⟨m, hm⟩
              · exact ih (hinvF hori) hsolve.1
              · exact ih (hinvT hori) hsolve.2
          | nil =>
            dsimp only at hsolve
            cases hsb : splitBisect active vf with
            | some res =>
              rcases res with ⟨bef, it, mid, aft⟩
              rcases it with ⟨p, lo, hi, gen⟩
              rw [hsb] at hsolve; dsimp only at hsolve
              simp only [Bool.and_eq_true] at hsolve
              obtain ⟨hit, hbef, haft, hmid_act, hlo_mid, hmid_hi⟩ := splitBisect_sound hsb
              dsimp only at hlo_mid hmid_hi
              have hvt : p ∈ active ∧ lo ∈ active ∧ hi ∈ active ∧ lo ≤ hi ∧
                  coord lo ≤ f (coord p) ∧ f (coord p) ≤ coord hi :=
                hinv.vf_sound ⟨p, lo, hi, gen⟩ hit
              rcases hvt with ⟨hp_act, hlo_act, hhi_act, _, hlo_f, hf_hi⟩
              have hinv_branch : ∀ lo' hi', lo' ∈ active → hi' ∈ active → lo' ≤ hi' →
                  coord lo' ≤ f (coord p) → f (coord p) ≤ coord hi' →
                  NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord active pf
                    (bef ++ ⟨p, lo', hi', gen⟩ :: aft) propSubs := by
                intro lo' hi' hlo' hhi' hlohi hle1 hle2
                refine ⟨hinv.mono, hinv.a_len, hinv.b_len, hinv.c_len, hinv.d_len,
                  hinv.a_mem, hinv.b_mem, hinv.c_mem, hinv.d_mem,
                  hinv.a_coord, hinv.b_coord, hinv.c_coord, hinv.d_coord,
                  hinv.wholes_sound, hinv.pf_sound, fun item hitem ↦ ?_, hinv.prop_sound⟩
                rcases List.mem_append.mp hitem with h1 | h2
                · exact hinv.vf_sound item (hbef item h1)
                · rcases List.mem_cons.mp h2 with rfl | h3
                  · exact ⟨hp_act, hlo', hhi', hlohi, hle1, hle2⟩
                  · exact hinv.vf_sound item (haft item h3)
              rcases le_total (f (coord p)) (coord mid) with hle | hge
              · exact ih (hinv_branch lo mid hlo_act hmid_act hlo_mid.le hlo_f hle) hsolve.1
              · exact ih (hinv_branch mid hi hmid_act hhi_act hmid_hi.le hge hf_hi) hsolve.2
            | none =>
              rw [hsb] at hsolve; dsimp only at hsolve
              cases hsi : splitInsert vf with
              | some res =>
                rcases res with ⟨bef, trip, aft⟩
                rcases trip with ⟨p, lo, hi⟩
                rw [hsi] at hsolve; dsimp only at hsolve
                simp only [Bool.and_eq_true, withNat_eq] at hsolve
                obtain ⟨hit, hbef, haft⟩ := splitInsert_sound hsi
                have hvt : p ∈ active ∧ lo ∈ active ∧ hi ∈ active ∧ lo ≤ hi ∧
                    coord lo ≤ f (coord p) ∧ f (coord p) ≤ coord hi :=
                  hinv.vf_sound ⟨p, lo, hi, false⟩ hit
                rcases hvt with ⟨hp_act, hlo_act, hhi_act, _, hlo_f, hf_hi⟩
                have hinv_pt : ∀ y, y ∈ active → f (coord p) = coord y →
                    NodeInv a b c d f aIdx bIdx cIdx dIdx wholes coord active ((p, y) :: pf)
                      (bef ++ aft) propSubs := by
                  intro y hy heq
                  refine ⟨hinv.mono, hinv.a_len, hinv.b_len, hinv.c_len, hinv.d_len,
                    hinv.a_mem, hinv.b_mem, hinv.c_mem, hinv.d_mem,
                    hinv.a_coord, hinv.b_coord, hinv.c_coord, hinv.d_coord,
                    hinv.wholes_sound, fun item hitem ↦ ?_, fun item hitem ↦ ?_,
                    hinv.prop_sound⟩
                  · rcases List.mem_cons.mp hitem with rfl | hitem'
                    · exact ⟨hp_act, hy, heq⟩
                    · exact hinv.pf_sound item hitem'
                  · rcases List.mem_append.mp hitem with h1 | h2
                    exacts [hinv.vf_sound item (hbef item h1), hinv.vf_sound item (haft item h2)]
                rcases eq_or_lt_of_le hlo_f with heq_lo | hlt_lo
                · exact ih (hinv_pt lo hlo_act heq_lo.symm) hsolve.1.1
                · rcases eq_or_lt_of_le hf_hi with heq_hi | hlt_hi
                  · exact ih (hinv_pt hi hhi_act heq_hi) hsolve.1.2
                  · cases hguard :
                        (Nat.ble (lo + 2) hi && !(anyBetween (lo + 1) (hi - 1) active))
                    · have h3 := hsolve.2; rw [hguard] at h3; simp at h3
                    · have h3 := hsolve.2; rw [hguard] at h3; dsimp only at h3
                      simp only [withNatList_eq] at h3
                      cases hslot : buildSlotExtras ((lo + hi) / 2) lo hi
                          aIdx bIdx cIdx dIdx pi ro2 k with
                      | mk extraVf hitOri =>
                        rw [hslot] at h3; dsimp only at h3
                        have hinv' := nodeInv_insert_mid hinv hc_lt
                          (fun m ↦ (hreal m).1) hpi_val hp_act hlo_act hhi_act
                          hlt_lo hlt_hi hbef haft hguard ro2
                        dsimp only at hinv'
                        rw [hslot] at hinv'
                        exact ih hinv' h3
              | none =>
                rw [hsi] at hsolve; dsimp only at hsolve
                cases ro2 with
                | nil => simp at hsolve
                | cons m rest2 =>
                  dsimp only at hsolve
                  cases hm : Nat.ble (m + 1) k
                  · rw [hm] at hsolve; simp at hsolve
                  · rw [hm] at hsolve; dsimp only at hsolve
                    simp only [Nat.ble_eq, withNat_eq, Bool.and_eq_true] at hm hsolve
                    obtain ⟨hinvF, hinvT⟩ := nodeInv_ori_branch hinv hreal hpi_val hm
                    cases hori : ori ⟨m, hm⟩
                    · exact ih (hinvF hori) hsolve.1
                    · exact ih (hinvT hori) hsolve.2
        · exact checkPropLoop_sound (by omega) hkSub1 hf hinv (fun _ h ↦ h) hpr
      · exact checkWholeLoop_sound hk hkSub2 usePair2 hpair2 hf hinv
          (fun _ h ↦ h) (fun _ h ↦ by cases h) hwh
    · exact hasPfFixedPt_sound (by omega) hf hinv (hinv.a_len.trans hinv.b_len.symm)
        (fun j hj ↦ ⟨⟨j, hinv.a_len ▸ hj⟩, rfl, rfl⟩) hpf

end Papers.arxiv_2205_07225
