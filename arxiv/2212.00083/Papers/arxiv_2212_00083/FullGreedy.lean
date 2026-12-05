module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miranda Christ, Mihalis Yannakakis, "The
   Smoothed Complexity of Policy Iteration for Markov Decision Processes", arXiv:2212.00083,
   https://arxiv.org/abs/2212.00083. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00083.FullGreedyPhase3

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2 (Part 2c): Unified Embedded Binary-Counter Theorem & `thm:fullconstruction`

Formalizes `MatchesFullEmbedded`, `theorem_full_embedded`, `theorem_fullconstruction`
(`thm:fullconstruction`, `greedy.tex:455-458`), and `corollary_fullconstruction_avgReward`
(`greedy.tex:525-528`).
-/

public section

namespace Papers.arxiv_2212_00083

open PaperLib.Probability.Control

/-! ### Unified Embedded-MDP Binary-Counter Theorem (Sections 3.2, 3.3, and 4) -/

/-- Project an embedded MDP policy onto `FullState n` via `emb` and `actEquiv`. -/
@[expose] def projFullPolicy {n : ℕ} {S' : Type*} {A' : S' → Type*}
    (emb : FullState n → S') (actEquiv : ∀ s, FullAction n s ≃ A' (emb s))
    (π' : AbsorbingMDP.Policy S' A') : AbsorbingMDP.Policy (FullState n) (FullAction n) :=
  fun s ↦ (actEquiv s).symm (π' (emb s))

@[simp] theorem projFullPolicy_apply {n : ℕ} {S' : Type*} {A' : S' → Type*}
    (emb : FullState n → S') (actEquiv : ∀ s, FullAction n s ≃ A' (emb s))
    (π' : AbsorbingMDP.Policy S' A') (s : FullState n) :
    projFullPolicy emb actEquiv π' s = (actEquiv s).symm (π' (emb s)) := rfl

/-- An MDP `M'` on `S'` embeds `fullMDP P hP` at policy `π'` up to a constant value shift `shift`:
main states agree on sinks, non-main states are non-switchable, and every main-state value and
action appeal equals `fullMDP P hP` plus `shift`. -/
@[expose] def MatchesFullEmbedded {n : ℕ} {S' : Type*} {A' : S' → Type*} [Fintype S']
    [DecidableEq S']
    (M' : AbsorbingMDP S' A' ℝ) (emb : FullState n → S')
    (actEquiv : ∀ s, FullAction n s ≃ A' (emb s))
    (π' : AbsorbingMDP.Policy S' A') (P : FullParams n) (hP : FullGoodParams P)
    (shift : ℝ) : Prop :=
  (∀ s, s ∉ (fullMDP P hP).sinks → emb s ∉ M'.sinks) ∧
  (∀ s, s ∈ (fullMDP P hP).sinks → ¬M'.Switchable π' (emb s)) ∧
  (∀ u, (∀ s, u ≠ emb s) → ¬M'.Switchable π' u) ∧
  (∀ s, M'.val π' (emb s) = (fullMDP P hP).val (projFullPolicy emb actEquiv π') s + shift) ∧
  (∀ s a, M'.appeal π' (emb s) (actEquiv s a) =
    (fullMDP P hP).appeal (projFullPolicy emb actEquiv π') s a + shift)

theorem MatchesFullEmbedded.switchable_iff {n : ℕ} {S' : Type*} {A' : S' → Type*}
    [Fintype S'] [DecidableEq S']
    {M' : AbsorbingMDP S' A' ℝ} {emb : FullState n → S'}
    {actEquiv : ∀ s, FullAction n s ≃ A' (emb s)}
    {π' : AbsorbingMDP.Policy S' A'} {P : FullParams n} {hP : FullGoodParams P} {shift : ℝ}
    (h : MatchesFullEmbedded M' emb actEquiv π' P hP shift) (s : FullState n) :
    M'.Switchable π' (emb s) ↔ (fullMDP P hP).Switchable (projFullPolicy emb actEquiv π') s := by
  by_cases hs : s ∈ (fullMDP P hP).sinks
  · constructor
    · intro hsw; exact absurd hsw (h.2.1 s hs)
    · intro hsw; exact absurd hs ((AbsorbingMDP.switchable_iff ..).mp hsw).1
  · rw [AbsorbingMDP.switchable_iff, AbsorbingMDP.switchable_iff]
    constructor
    · rintro ⟨_, a', ha'⟩
      refine ⟨hs, (actEquiv s).symm a', ?_⟩
      have := h.2.2.2.2 s ((actEquiv s).symm a')
      rw [Equiv.apply_symm_apply] at this
      linarith [h.2.2.2.1 s]
    · rintro ⟨_, a, ha⟩
      exact ⟨h.1 s hs, actEquiv s a, by linarith [h.2.2.2.1 s, h.2.2.2.2 s a]⟩

theorem MatchesFullEmbedded.isGreedyStep_imp {n : ℕ} {S' : Type*} {A' : S' → Type*}
    [Fintype S'] [DecidableEq S']
    {M' : AbsorbingMDP S' A' ℝ} {emb : FullState n → S'}
    {actEquiv : ∀ s, FullAction n s ≃ A' (emb s)}
    {π'₁ π'₂ : AbsorbingMDP.Policy S' A'} {P : FullParams n} {hP : FullGoodParams P} {shift : ℝ}
    (h : MatchesFullEmbedded M' emb actEquiv π'₁ P hP shift)
    (hstep : M'.IsGreedyStep π'₁ π'₂) :
    (fullMDP P hP).IsGreedyStep (projFullPolicy emb actEquiv π'₁)
      (projFullPolicy emb actEquiv π'₂) := by
  rw [AbsorbingMDP.isGreedyStep_iff] at hstep ⊢
  intro s; constructor
  · intro hns
    have hns' : ¬M'.Switchable π'₁ (emb s) := (h.switchable_iff s).not.mpr hns
    simp [projFullPolicy, (hstep (emb s)).1 hns']
  · intro hsw a
    have hsw' : M'.Switchable π'₁ (emb s) := (h.switchable_iff s).mpr hsw
    have hle := (hstep (emb s)).2 hsw' (actEquiv s a)
    have h1 := h.2.2.2.2 s a
    have h2 := h.2.2.2.2 s (projFullPolicy emb actEquiv π'₂ s)
    rw [show actEquiv s (projFullPolicy emb actEquiv π'₂ s) = π'₂ (emb s) from
      Equiv.apply_symm_apply _ _] at h2
    linarith

theorem MatchesFullEmbedded.isLocallyOptimal_iff {n : ℕ} {S' : Type*} {A' : S' → Type*}
    [Fintype S'] [DecidableEq S']
    {M' : AbsorbingMDP S' A' ℝ} {emb : FullState n → S'}
    {actEquiv : ∀ s, FullAction n s ≃ A' (emb s)}
    {π' : AbsorbingMDP.Policy S' A'} {P : FullParams n} {hP : FullGoodParams P} {shift : ℝ}
    (h : MatchesFullEmbedded M' emb actEquiv π' P hP shift) :
    M'.IsLocallyOptimal π' ↔ (fullMDP P hP).IsLocallyOptimal (projFullPolicy emb actEquiv π') := by
  rw [AbsorbingMDP.isLocallyOptimal_iff, AbsorbingMDP.isLocallyOptimal_iff]
  constructor
  · intro hopt s; exact (h.switchable_iff s).not.mp (hopt (emb s))
  · intro hopt u
    by_cases hu : ∃ s, u = emb s
    · obtain ⟨s, rfl⟩ := hu; exact (h.switchable_iff s).not.mpr (hopt s)
    · push Not at hu; exact h.2.2.1 u hu

/-- **Unified 4-Phase Binary-Counter Theorem** (Sections 3.2, 3.3, and 4):
any Greedy PI run on an embedded MDP `M'` starting at a policy projecting to `fullAllZeroPolicy n`
whose trajectory policies match `fullMDP P hP` (for possibly policy-dependent `P, hP`) up to a
constant shift `shift` iterates through all `2 ^ n` bit configurations in binary-counter order,
taking at least `2 ^ n - 1` switches (`2 ^ n` iterations) before reaching local optimality. -/
theorem theorem_full_embedded {n : ℕ} {S' : Type*} {A' : S' → Type*}
    [Fintype S'] [DecidableEq S']
    (M' : AbsorbingMDP S' A' ℝ) (emb : FullState n → S')
    (actEquiv : ∀ s, FullAction n s ≃ A' (emb s)) (shift : ℝ)
    (hmatch : ∀ π' : AbsorbingMDP.Policy S' A',
      IsFullTrajectoryPolicy (projFullPolicy emb actEquiv π') →
      ∃ P : FullParams n, ∃ hP : FullGoodParams P,
        MatchesFullEmbedded M' emb actEquiv π' P hP shift)
    (πs : ℕ → AbsorbingMDP.Policy S' A')
    (h0 : projFullPolicy emb actEquiv (πs 0) = fullAllZeroPolicy n)
    (hstep : ∀ t, M'.IsGreedyStep (πs t) (πs (t + 1))) :
    ∃ (T : ℕ) (ts : Fin (2 ^ n) → ℕ),
      StrictMono ts ∧
      ts ⟨0, by positivity⟩ = 0 ∧
      ts ⟨2 ^ n - 1, Nat.sub_lt (by positivity) Nat.one_pos⟩ = T ∧
      2 ^ n - 1 ≤ T ∧
      (∀ m : Fin (2 ^ n), ∃ B : Fin n → Bool,
        FullStrongInvariant B (projFullPolicy emb actEquiv (πs (ts m))) ∧ bitVal B = m.val) ∧
      (∀ t < T, ∃ u, M'.Switchable (πs t) u) ∧
      M'.IsLocallyOptimal (πs T) := by
  let proj : AbsorbingMDP.Policy S' A' → AbsorbingMDP.Policy (FullState n) (FullAction n) :=
    projFullPolicy emb actEquiv
  -- One full binary-counter round from `FullStrongInvariant B (proj (πs t₀))` with `bitVal B < 2^n
  -- - 1`:
  have hround : ∀ (t₀ : ℕ) (B : Fin n → Bool),
      FullStrongInvariant B (proj (πs t₀)) →
      ∀ (hex : ∃ k : Fin n, B k = false),
      ∃ t₁ : ℕ, t₀ < t₁ ∧
        FullStrongInvariant (fullNextBits B (Classical.choose (show ∃ i : Fin n,
          (∀ j : Fin n, j < i → B j = true) ∧ B i = false from by
            have hne : (Finset.univ.filter (fun k : Fin n ↦ B k = false)).Nonempty := by
              obtain ⟨k, hk⟩ := hex
              exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
            let i := (Finset.univ.filter (fun k : Fin n ↦ B k = false)).min' hne
            refine ⟨i, fun j hji ↦ ?_, (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2⟩
            by_contra hBj
            have hBf : B j = false := by cases h : B j <;> simp_all
            exact absurd (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBf⟩))
              (not_le_of_gt hji) ))) (proj (πs t₁)) ∧
        bitVal (fullNextBits B (Classical.choose (show ∃ i : Fin n,
          (∀ j : Fin n, j < i → B j = true) ∧ B i = false from by
            have hne : (Finset.univ.filter (fun k : Fin n ↦ B k = false)).Nonempty := by
              obtain ⟨k, hk⟩ := hex
              exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
            let i := (Finset.univ.filter (fun k : Fin n ↦ B k = false)).min' hne
            refine ⟨i, fun j hji ↦ ?_, (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2⟩
            by_contra hBj
            have hBf : B j = false := by cases h : B j <;> simp_all
            exact absurd (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBf⟩))
              (not_le_of_gt hji) ))) = bitVal B + 1 ∧
        (∀ t, t₀ ≤ t → t < t₁ → ∃ u, M'.Switchable (πs t) u) := by
    intro t₀ B hS hex
    have hex_min : ∃ i : Fin n, (∀ j : Fin n, j < i → B j = true) ∧ B i = false := by
      have hne : (Finset.univ.filter (fun k : Fin n ↦ B k = false)).Nonempty := by
        obtain ⟨k, hk⟩ := hex; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      let i := (Finset.univ.filter (fun k : Fin n ↦ B k = false)).min' hne
      refine ⟨i, fun j hji ↦ ?_, (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2⟩
      by_contra hBj
      have hBf : B j = false := by cases h : B j <;> simp_all
      exact absurd (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBf⟩))
        (not_le_of_gt hji)
    set i : Fin n := Classical.choose hex_min
    have hmin : (∀ j : Fin n, j < i → B j = true) ∧ B i = false := Classical.choose_spec hex_min
    -- Phase 0 (`d` steps, where `d = 0` if `i = 0` else `f(i) - 3`)!
    let d : ℕ := if i.val = 0 then 0 else fullGadgetCount i.val - 3
    have hphase0 : FullWeakInvariant B (proj (πs (t₀ + d))) ∧
        (∀ (k : Fin n) (hk : 0 < k.val), B k = false →
          ∃ hlt : (if i.val = 0 then 0 else fullGadgetCount i.val) < fullGadgetCount k.val + 1,
            fullBAct (proj (πs (t₀ + d))) k hk =
              some ⟨if i.val = 0 then 0 else fullGadgetCount i.val, hlt⟩) ∧
        (∀ t, t₀ ≤ t → t < t₀ + d → ∃ u, M'.Switchable (πs t) u) := by
      by_cases hi0 : i.val = 0
      · simp only [d, hi0, ↓reduceIte, add_zero]
        refine ⟨hS.1, fun k hk hBk ↦ ⟨by positivity, ?_⟩, fun t h1 h2 ↦ by omega⟩
        have h0f : B ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩ = false := by
          rw [show (⟨0, lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩ : Fin n) = i from Fin.ext hi0.symm]
          exact hmin.2
        have := hS.2 k hk hBk; simp only [h0f, Bool.false_eq_true, ↓reduceIte] at this
        exact this
      · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
        have hB0 : B ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ = true := hmin.1 ⟨0, _⟩ hipos
        suffices hind : ∀ r : ℕ, r ≤ fullGadgetCount i.val - 3 →
            FullWeakInvariant B (proj (πs (t₀ + r))) ∧
            (∀ (k : Fin n) (hk : 0 < k.val), B k = false →
              ∃ hlt : 3 + r < fullGadgetCount k.val + 1,
                fullBAct (proj (πs (t₀ + r))) k hk = some ⟨3 + r, hlt⟩) ∧
            (∀ t, t₀ ≤ t → t < t₀ + r → ∃ u, M'.Switchable (πs t) u) by
          have hfin := hind (fullGadgetCount i.val - 3) le_rfl
          have hd_eq : d = fullGadgetCount i.val - 3 := by simp [d, hi0]
          rw [hd_eq]
          refine ⟨hfin.1, fun k hk hBk ↦ ?_, hfin.2.2⟩
          obtain ⟨hlt, hact⟩ := hfin.2.1 k hk hBk
          have h3f : 3 + (fullGadgetCount i.val - 3) = fullGadgetCount i.val := by
            rw [fullGadgetCount_eq]; omega
          simp only [hi0, ↓reduceIte]
          refine ⟨by omega, ?_⟩; rw [hact]; congr 1; exact Fin.ext h3f
        intro r
        induction r with
        | zero =>
          intro _
          refine ⟨by simpa using hS.1, fun k hk hBk ↦ ?_, fun t h1 h2 ↦ by omega⟩
          have h3lt : 3 < fullGadgetCount k.val + 1 := by rw [fullGadgetCount_eq]; omega
          refine ⟨h3lt, ?_⟩
          have := hS.2 k hk hBk
          simp only [hB0, ↓reduceIte] at this
          simpa using this
        | succ r ih =>
          intro hr
          obtain ⟨hWr, hbr, hswr⟩ := ih (by omega)
          obtain ⟨P, hP, hmr⟩ := hmatch (πs (t₀ + r)) (.inl ⟨B, hWr⟩)
          have hstep_r := hmr.isGreedyStep_imp (hstep (t₀ + r))
          have hm_lt : 3 + r < fullGadgetCount i.val := by
            rw [fullGadgetCount_eq] at hr ⊢; omega
          obtain ⟨hWr1, hbr1⟩ := full_phase0_step hP hipos hmin (3 + r) hm_lt hWr hbr hstep_r
          refine ⟨by rwa [show t₀ + (r + 1) = (t₀ + r) + 1 by omega], fun k hk hBk ↦ ?_,
            fun t ht1 ht2 ↦ ?_⟩
          · rw [show t₀ + (r + 1) = (t₀ + r) + 1 by omega]
            obtain ⟨hlt, hact⟩ := hbr1 k hk hBk
            exact ⟨hlt, hact⟩
          · by_cases ht : t < t₀ + r
            · exact hswr t ht1 ht
            · have hteq : t = t₀ + r := by omega
              subst hteq
              exact ⟨emb (.b i), (hmr.switchable_iff (.b i)).mpr
                ((lemma_switchable hP hWr (.b i)).mpr ⟨i, rfl, hmin.2⟩)⟩
    obtain ⟨hW0, hb0_r, hsw0⟩ := hphase0
    -- Phase 1 (`t₀ + d → t₀ + d + 1`)
    obtain ⟨P1, hP1, hm1⟩ := hmatch (πs (t₀ + d)) (.inl ⟨B, hW0⟩)
    have hP2 : FullPhase2State B i (proj (πs (t₀ + d + 1))) :=
      full_phase1_step hP1 hmin hW0 hb0_r (hm1.isGreedyStep_imp (hstep (t₀ + d)))
    have hsw1 : ∃ u, M'.Switchable (πs (t₀ + d)) u :=
      ⟨emb (.b i), (hm1.switchable_iff (.b i)).mpr
        ((lemma_switchable hP1 hW0 (.b i)).mpr ⟨i, rfl, hmin.2⟩)⟩
    -- Phase 2 (`t₀ + d + 1 → t₀ + d + 2`)
    obtain ⟨P2, hP2_g, hm2⟩ := hmatch (πs (t₀ + d + 1)) (.inr (.inl ⟨B, i, hP2⟩))
    have hP3 : FullPhase3State B i (proj (πs (t₀ + d + 2))) :=
      full_phase2_step hP2_g hP2 (hm2.isGreedyStep_imp (hstep (t₀ + d + 1)))
    have hsw2 : ∃ u, M'.Switchable (πs (t₀ + d + 1)) u := by
      refine ⟨emb (.c i.castSucc), (hm2.switchable_iff (.c i.castSucc)).mpr ?_⟩
      -- `c_i` switches in Phase 2 (`fullCAct π' i = true ≠ false = fullCAct π i`)!
      by_contra hnot
      have hfix := ((AbsorbingMDP.isGreedyStep_iff ..).mp
        (hm2.isGreedyStep_imp (hstep (t₀ + d + 1))) (.c i.castSucc)).1 hnot
      have hc_old : fullCAct (proj (πs (t₀ + d + 1))) i = false := by
        rw [(hP2.2.2.1 i).1, hmin.2]
      have hc_new : fullCAct (proj (πs (t₀ + d + 2))) i = true := by
        rw [(hP3.2.2.1 i).1, fullAddBit_self]
      have hsame := fullCAct_congr i hfix
      rw [hc_old, hc_new] at hsame; exact Bool.noConfusion hsame
    -- Phase 3 (`t₀ + d + 2 → t₀ + d + 3`)
    obtain ⟨P3, hP3_g, hm3⟩ := hmatch (πs (t₀ + d + 2)) (.inr (.inr ⟨B, i, hP3⟩))
    have hS1 : FullStrongInvariant (fullNextBits B i) (proj (πs (t₀ + d + 3))) :=
      full_phase3_step hP3_g hP3 (hm3.isGreedyStep_imp (hstep (t₀ + d + 2)))
    have hsw3 : ∃ u, M'.Switchable (πs (t₀ + d + 2)) u := by
      refine ⟨emb (.d i.castSucc), (hm3.switchable_iff (.d i.castSucc)).mpr ?_⟩
      by_contra hnot
      have hfix := ((AbsorbingMDP.isGreedyStep_iff ..).mp
        (hm3.isGreedyStep_imp (hstep (t₀ + d + 2))) (.d i.castSucc)).1 hnot
      have hd_old : fullDAct (proj (πs (t₀ + d + 2))) i = false := by
        rw [(hP3.2.2.1 i).2, hmin.2]
      have hd_new : fullDAct (proj (πs (t₀ + d + 3))) i = true := by
        rw [(hS1.1.1 i).2, fullNextBits_self]
      have hsame := fullDAct_congr i hfix
      rw [hd_old, hd_new] at hsame; exact Bool.noConfusion hsame
    have hbv : bitVal (fullNextBits B i) = bitVal B + 1 :=
      bitVal_succ B (fullNextBits B i) i hmin.1 hmin.2
        (fun j hj ↦ fullNextBits_of_lt B hj) (fullNextBits_self B i)
        (fun j hj ↦ fullNextBits_of_gt B hj)
    refine ⟨t₀ + d + 3, by omega, hS1, hbv, fun t ht1 ht2 ↦ ?_⟩
    rcases (show t < t₀ + d ∨ t = t₀ + d ∨ t = t₀ + d + 1 ∨ t = t₀ + d + 2 by omega) with
      h | rfl | rfl | rfl
    · exact hsw0 t ht1 h
    · exact hsw1
    · exact hsw2
    · exact hsw3
  -- Define `ts_nat : ℕ → ℕ` by recursion on `m` using `hround` so `StrictMono` is immediate!
  have hchain : ∀ m : ℕ, m < 2 ^ n →
      ∃ f : ℕ → ℕ, f 0 = 0 ∧ (∀ k < m, f k < f (k + 1)) ∧
        (∀ k ≤ m, ∃ B : Fin n → Bool, FullStrongInvariant B (proj (πs (f k))) ∧ bitVal B = k) ∧
        (∀ s < f m, ∃ u, M'.Switchable (πs s) u) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ ↦ 0, rfl, fun k hk ↦ by omega, fun k hk ↦ ?_,
        fun s hs ↦ by dsimp only at hs; omega⟩
      have hk0 : k = 0 := by omega
      subst hk0
      refine ⟨fun _ ↦ false, ?_, bitVal_false n⟩
      dsimp only [proj]; rw [h0]; exact fullAllZeroPolicy_strongInvariant n
    | succ m ih =>
      intro hm
      obtain ⟨f, hf0, hfmono, hfinv, hfsw⟩ := ih (by omega)
      obtain ⟨B₀, hS₀, hbv₀⟩ := hfinv m le_rfl
      have hex : ∃ k : Fin n, B₀ k = false := by
        by_contra hall; push Not at hall
        have := (bitVal_eq_max_iff B₀).mpr (fun k ↦ Bool.eq_true_of_not_eq_false (hall k))
        omega
      obtain ⟨t₁, htlt, hS₁, hbv₁, hsw₁⟩ := hround (f m) B₀ hS₀ hex
      refine ⟨fun k ↦ if k ≤ m then f k else t₁, by simp [hf0], fun k hk ↦ ?_, fun k hk ↦ ?_,
        fun s hs ↦ ?_⟩
      · by_cases hkm : k < m
        · have h1 : k ≤ m := by omega
          have h2 : k + 1 ≤ m := by omega
          simp only [h1, h2, ↓reduceIte]; exact hfmono k hkm
        · have hkeq : k = m := by omega
          subst hkeq
          have h1 : ¬(k + 1 ≤ k) := by omega
          simp only [le_rfl, h1, ↓reduceIte]; exact htlt
      · by_cases hkm : k ≤ m
        · simp only [hkm, ↓reduceIte]; exact hfinv k hkm
        · have hkeq : k = m + 1 := by omega
          subst hkeq
          simp only [hkm, ↓reduceIte]; exact ⟨_, hS₁, by omega⟩
      · have h1 : ¬(m + 1 ≤ m) := by omega
        simp only [h1, ↓reduceIte] at hs
        by_cases hsf : s < f m
        · exact hfsw s hsf
        · exact hsw₁ s (by omega) hs
  have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  obtain ⟨f, hf0, hfmono, hfinv, hfsw⟩ := hchain (2 ^ n - 1) (by omega)
  let ts : Fin (2 ^ n) → ℕ := fun m ↦ f m.val
  have hts_mono : StrictMono ts := by
    intro a b hab
    have hrec : ∀ d : ℕ, ∀ x : ℕ, x + d ≤ 2 ^ n - 1 → 0 < d → f x < f (x + d) := by
      intro d; induction d with
      | zero => intro _ _ hd; omega
      | succ d ihd =>
        intro x hx _
        by_cases hd0 : d = 0
        · subst hd0; exact hfmono x (by omega)
        · exact lt_trans (ihd x (by omega) (by omega)) (hfmono (x + d) (by omega))
    have hd : b.val = a.val + (b.val - a.val) := by change a.val < b.val at hab; omega
    change f a.val < f b.val; rw [hd]
    have _hb := b.isLt
    exact hrec (b.val - a.val) a.val (by omega) (by change a.val < b.val at hab; omega)
  have hge : 2 ^ n - 1 ≤ f (2 ^ n - 1) := by
    have hle : ∀ k ≤ 2 ^ n - 1, k ≤ f k := by
      intro k; induction k with
      | zero => intro _; omega
      | succ k ihk =>
        intro hk
        have h1 := ihk (by omega)
        have h2 := hfmono k (by omega)
        omega
    exact hle (2 ^ n - 1) le_rfl
  obtain ⟨B_end, hS_end, hbv_end⟩ := hfinv (2 ^ n - 1) le_rfl
  have hall_true : ∀ k : Fin n, B_end k = true := (bitVal_eq_max_iff B_end).mp hbv_end
  obtain ⟨P_end, hP_end, hm_end⟩ := hmatch (πs (f (2 ^ n - 1))) (.inl ⟨B_end, hS_end.1⟩)
  have hopt_end : M'.IsLocallyOptimal (πs (f (2 ^ n - 1))) := by
    rw [hm_end.isLocallyOptimal_iff, AbsorbingMDP.isLocallyOptimal_iff]
    intro s; rw [lemma_switchable hP_end hS_end.1 s]
    rintro ⟨k, _, hBk⟩; simp [hall_true k] at hBk
  exact ⟨f (2 ^ n - 1), ts, hts_mono, hf0, rfl, hge,
    fun m ↦ hfinv m.val (by have := m.isLt; omega), hfsw, hopt_end⟩

/-! ### Section 3.2 Headline Results (`thm:fullconstruction` & Average-Reward Corollary) -/

/-- **Theorem (`thm:fullconstruction`, `greedy.tex:455-458`)**:
for any `n ≥ 1` and any parameter bundle `P` satisfying `FullGoodParams P` (Propositions 5–9,
including `fullConcreteParams n` via `fullConcreteParams_good`), Greedy PI on `fullMDP P hP`
starting at `fullAllZeroPolicy n` visits all `2 ^ n` binary configurations before reaching the
optimal policy, taking at least `2 ^ n - 1` switches (`2 ^ n` iterations) under total reward. -/
theorem theorem_fullconstruction {n : ℕ} {P : FullParams n} (hP : FullGoodParams P)
    (πs : ℕ → AbsorbingMDP.Policy (FullState n) (FullAction n))
    (h0 : πs 0 = fullAllZeroPolicy n)
    (hstep : ∀ t, (fullMDP P hP).IsGreedyStep (πs t) (πs (t + 1))) :
    ∃ (T : ℕ) (ts : Fin (2 ^ n) → ℕ),
      StrictMono ts ∧
      ts ⟨0, by positivity⟩ = 0 ∧
      ts ⟨2 ^ n - 1, Nat.sub_lt (by positivity) Nat.one_pos⟩ = T ∧
      2 ^ n - 1 ≤ T ∧
      (∀ m : Fin (2 ^ n), ∃ B : Fin n → Bool,
        FullStrongInvariant B (πs (ts m)) ∧ bitVal B = m.val) ∧
      (∀ t < T, ∃ s, (fullMDP P hP).Switchable (πs t) s) ∧
      (fullMDP P hP).IsLocallyOptimal (πs T) :=
  theorem_full_embedded (fullMDP P hP) id (fun _ ↦ Equiv.refl _) 0
    (fun π _ ↦ ⟨P, hP, fun _ h ↦ h,
      fun s hs ↦ by
        rw [AbsorbingMDP.switchable_iff]; rintro ⟨hns, _⟩; exact hns hs,
      fun u hu ↦ absurd rfl (hu u),
      fun _ ↦ (add_zero _).symm, fun _ _ ↦ (add_zero _).symm⟩)
    πs h0 hstep

/-- **Corollary (`greedy.tex:525-528`)**: on `fullMDP P hP`, every proper policy (including all
trajectory policies) has vanishing average-reward gain (`tendsto_avgReward_zero`), so bias-based
average-reward Greedy PI coincides with total-reward Greedy PI and takes at least `2 ^ n`
iterations from `fullAllZeroPolicy n`. -/
theorem corollary_fullconstruction_avgReward {n : ℕ} {P : FullParams n}
    (hP : FullGoodParams P) (πs : ℕ → AbsorbingMDP.Policy (FullState n) (FullAction n))
    (h0 : πs 0 = fullAllZeroPolicy n)
    (hstep : ∀ t, (fullMDP P hP).IsGreedyStep (πs t) (πs (t + 1))) :
    (∀ (π : AbsorbingMDP.Policy (FullState n) (FullAction n)),
      (fullMDP P hP).IsProper π → ∀ s : FullState n,
        Filter.Tendsto
          (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
            Matrix.mulVec ((fullMDP P hP).transitionMatrix π ^ t)
              ((fullMDP P hP).rewardVec π) s)
          Filter.atTop (nhds 0)) ∧
    (∃ (T : ℕ) (ts : Fin (2 ^ n) → ℕ),
      StrictMono ts ∧ 2 ^ n - 1 ≤ T ∧
      (∀ t < T, ∃ s, (fullMDP P hP).Switchable (πs t) s) ∧
      (fullMDP P hP).IsLocallyOptimal (πs T)) := by
  refine ⟨fun π hπ s ↦ hπ.tendsto_avgReward_zero s, ?_⟩
  obtain ⟨T, ts, hmono, _, _, hge, _, hsw, hopt⟩ := theorem_fullconstruction hP πs h0 hstep
  exact ⟨T, ts, hmono, hge, hsw, hopt⟩

end Papers.arxiv_2212_00083
