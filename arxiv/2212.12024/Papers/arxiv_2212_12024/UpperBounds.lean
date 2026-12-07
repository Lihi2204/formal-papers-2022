module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Colcombet, Nathanaël Fijalkow,
   Florian Horn, "Playing Safe, Ten Years Later", arXiv:2212.12024v4,
   https://arxiv.org/abs/2212.12024, DOI: https://doi.org/10.46298/lmcs-20(1:10)2024. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12024.Defs
import Cslib.Foundations.Data.OmegaSequence.Init
import CslibFrontier.Algorithms.Lean.MaxFlow.Dilworth
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.WellFounded
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Discrete

/-!
# Upper Bounds on Memory for Safety Objectives

This module formalizes the folklore positional-determinacy lemma for internal safety conditions
and all four upper-bound lemmas from Sections 3 and 4 of Thomas Colcombet, Nathanaël Fijalkow,
and Florian Horn, *"Playing Safe, Ten Years Later"* (`arXiv:2212.12024v4`, LMCS 20(1:10), 2024).

## Main results

* `positional_winning_of_safetyCondition` (Lemma 1, `lem:memoryless_internal_safety`):
  games with an internal safety condition admit positional winning strategies.
* `upper_bound_trivial` and `mem_le_residuals_encard` (Lemma 2, `lem:upper_bound_trivial`):
  `|Res(W)|` memory states always suffice for a safety objective `W`.
* `exists_chain_coloring_of_posetWidth_le`: infinite Dilworth's theorem for posets of finite
  width `k`, proved by Tychonoff compactness from
  `CslibFrontier.Algorithms.Lean.MaxFlow.Dilworth.exists_chain_coloring_iff`.
* `upper_bound_tight_well_founded` and `mem_le_posetWidth_of_wellFounded`
  (Lemma 4, `lem:upper_bound_tight_well_founded`): if `(Res(W), ⊆)` is well-founded,
  `posetWidth (residuals W)` memory states suffice over all arenas.
* `upper_bound_tight_regular` (Lemma 3, `lem:upper_bound_tight_regular`): specialization to
  regular safety objectives (`(residuals W).Finite`).
* `upper_bound_tight_finite_degree` and `memFD_le_posetWidth`
  (Lemma 5, `lem:upper_bound_tight_finite_degree`): over arenas of finite degree,
  `posetWidth (residuals W)` memory states always suffice without any well-foundedness
  assumption.
-/

public section

namespace Papers.arxiv_2212_12024

open Cslib Cslib.ωSequence Cslib.ωLanguage

universe u v w

/-! ### Lemma 1: Positional Winning Strategies for Internal Safety Conditions -/

private lemma eveWinsSafety_step_eve {A : Type u} {𝒜 : Arena.{u, v} A} {B : Set 𝒜.E} {v : 𝒜.V}
    (hv : 𝒜.isEve v) (hwin : EveWinsSafety 𝒜 B v) :
    ∃ e : 𝒜.E, 𝒜.src e = v ∧ e ∉ B ∧ EveWinsSafety 𝒜 B (𝒜.tgt e) := by
  rw [eveWinsSafety_iff] at hwin
  obtain ⟨σ, hσ⟩ := hwin
  let e₀ : 𝒜.E := σ.next [] v
  have he₀ : 𝒜.src e₀ = v := σ.src_next [] v hv
  let σ' : EveStrategy 𝒜 :=
    { next := fun h u ↦ σ.next (e₀ :: h) u
      src_next := fun h u hu ↦ σ.src_next (e₀ :: h) u hu }
  have hcons : ∀ π, PlayConsistentWith 𝒜 (𝒜.tgt e₀) σ' π →
      PlayConsistentWith 𝒜 v σ (e₀ ::ω π) := by
    intro π hπ
    rw [playConsistentWith_iff]
    refine ⟨𝒜.isPlayFrom_cons he₀ hπ.isPlayFrom, fun k hk ↦ ?_⟩
    cases k with
    | zero =>
      change e₀ = σ.next [] (𝒜.src e₀)
      rw [he₀]
    | succ k =>
      change π k = σ.next (e₀ :: π.take k) (𝒜.src (π k))
      exact hπ.step_eve k hk
  have he₀_safe : e₀ ∉ B := by
    let τ : AdamStrategy 𝒜 :=
      { next := fun _ u ↦ (𝒜.noDeadEnd u).choose
        src_next := fun _ u _ ↦ (𝒜.noDeadEnd u).choose_spec }
    have hplay := outcome_consistentWith 𝒜 (𝒜.tgt e₀) σ' τ
    have h0 := hσ (e₀ ::ω outcome 𝒜 (𝒜.tgt e₀) σ' τ) (hcons _ hplay) 0
    simpa [ωSequence.get_zero_cons] using h0
  refine ⟨e₀, he₀, he₀_safe, eveWinsSafety_iff.2 ⟨σ', fun π hπ i ↦ ?_⟩⟩
  have hi := hσ (e₀ ::ω π) (hcons π hπ) (i + 1)
  simpa [ωSequence.get_succ_cons] using hi

private lemma eveWinsSafety_step_adam {A : Type u} {𝒜 : Arena.{u, v} A} {B : Set 𝒜.E} {v : 𝒜.V}
    (hv : ¬ 𝒜.isEve v) (hwin : EveWinsSafety 𝒜 B v) {e : 𝒜.E} (he : 𝒜.src e = v) :
    e ∉ B ∧ EveWinsSafety 𝒜 B (𝒜.tgt e) := by
  rw [eveWinsSafety_iff] at hwin
  obtain ⟨σ, hσ⟩ := hwin
  let σ' : EveStrategy 𝒜 :=
    { next := fun h u ↦ σ.next (e :: h) u
      src_next := fun h u hu ↦ σ.src_next (e :: h) u hu }
  have hcons : ∀ π, PlayConsistentWith 𝒜 (𝒜.tgt e) σ' π →
      PlayConsistentWith 𝒜 v σ (e ::ω π) := by
    intro π hπ
    rw [playConsistentWith_iff]
    refine ⟨𝒜.isPlayFrom_cons he hπ.isPlayFrom, fun k hk ↦ ?_⟩
    cases k with
    | zero =>
      change 𝒜.isEve (𝒜.src e) at hk
      rw [he] at hk
      exact absurd hk hv
    | succ k =>
      change π k = σ.next (e :: π.take k) (𝒜.src (π k))
      exact hπ.step_eve k hk
  have he_safe : e ∉ B := by
    let τ : AdamStrategy 𝒜 :=
      { next := fun _ u ↦ (𝒜.noDeadEnd u).choose
        src_next := fun _ u _ ↦ (𝒜.noDeadEnd u).choose_spec }
    have hplay := outcome_consistentWith 𝒜 (𝒜.tgt e) σ' τ
    have h0 := hσ (e ::ω outcome 𝒜 (𝒜.tgt e) σ' τ) (hcons _ hplay) 0
    simpa [ωSequence.get_zero_cons] using h0
  refine ⟨he_safe, eveWinsSafety_iff.2 ⟨σ', fun π hπ i ↦ ?_⟩⟩
  have hi := hσ (e ::ω π) (hcons π hπ) (i + 1)
  simpa [ωSequence.get_succ_cons] using hi

/-- Uniform positional winning strategy for an internal safety condition `B ⊆ E`: a single
positional strategy wins from every vertex in Eve's winning region and keeps all plays inside
the winning region. -/
theorem exists_uniform_positional_of_safetyCondition {A : Type u} (𝒜 : Arena.{u, v} A)
    (B : Set 𝒜.E) :
    ∃ σ : PositionalStrategy 𝒜, ∀ v₀ : 𝒜.V, EveWinsSafety 𝒜 B v₀ →
      ∀ π : ωSequence 𝒜.E, PlayConsistentWith 𝒜 v₀ σ.toEveStrategy π →
        ∀ k : ℕ, EveWinsSafety 𝒜 B (𝒜.playVertex v₀ π k) ∧ π k ∉ B := by
  classical
  let pick : 𝒜.V → 𝒜.E := fun v ↦
    if h : 𝒜.isEve v ∧ EveWinsSafety 𝒜 B v then
      (eveWinsSafety_step_eve h.1 h.2).choose
    else
      (𝒜.noDeadEnd v).choose
  have hpick_src : ∀ v, 𝒜.src (pick v) = v := by
    intro v
    dsimp only [pick]
    split_ifs with h
    · exact (eveWinsSafety_step_eve h.1 h.2).choose_spec.1
    · exact (𝒜.noDeadEnd v).choose_spec
  have hpick_pos : ∀ v (hv : 𝒜.isEve v) (hw : EveWinsSafety 𝒜 B v),
      pick v = (eveWinsSafety_step_eve hv hw).choose := by
    intro v hv hw
    dsimp only [pick]
    split_ifs with h
    · rfl
    · exact (h ⟨hv, hw⟩).elim
  let σ : PositionalStrategy 𝒜 :=
    { nextMove := pick
      src_nextMove := fun v _ ↦ hpick_src v }
  refine ⟨σ, fun v₀ hv₀ π hπ ↦ ?_⟩
  have hstay : ∀ k : ℕ, EveWinsSafety 𝒜 B (𝒜.playVertex v₀ π k) ∧ π k ∉ B := by
    intro k
    induction k with
    | zero =>
      rw [Arena.playVertex_zero]
      refine ⟨hv₀, ?_⟩
      have hsrc0 : 𝒜.src (π 0) = v₀ := hπ.isPlayFrom.src_zero
      by_cases heve : 𝒜.isEve v₀
      · have he0 : π 0 = pick v₀ := by
          have h0 := hπ.step_eve 0 (hsrc0.symm ▸ heve)
          simpa [PositionalStrategy.toEveStrategy_next, σ, hsrc0] using h0
        rw [he0, hpick_pos v₀ heve hv₀]
        exact (eveWinsSafety_step_eve heve hv₀).choose_spec.2.1
      · exact (eveWinsSafety_step_adam heve hv₀ hsrc0).1
    | succ k ih =>
      have hv_k : EveWinsSafety 𝒜 B (𝒜.playVertex v₀ π k) := ih.1
      have hsrc_k : 𝒜.src (π k) = 𝒜.playVertex v₀ π k := Arena.src_eq_playVertex hπ.isPlayFrom k
      have hv_succ : EveWinsSafety 𝒜 B (𝒜.playVertex v₀ π (k + 1)) := by
        rw [Arena.playVertex_succ]
        by_cases heve : 𝒜.isEve (𝒜.playVertex v₀ π k)
        · have hek : π k = pick (𝒜.playVertex v₀ π k) := by
            have hk := hπ.step_eve k (hsrc_k.symm ▸ heve)
            simpa [PositionalStrategy.toEveStrategy_next, σ, hsrc_k] using hk
          rw [hek, hpick_pos _ heve hv_k]
          exact (eveWinsSafety_step_eve heve hv_k).choose_spec.2.2
        · exact (eveWinsSafety_step_adam heve hv_k hsrc_k).2
      refine ⟨hv_succ, ?_⟩
      have hsrc_succ : 𝒜.src (π (k + 1)) = 𝒜.playVertex v₀ π (k + 1) :=
        Arena.src_eq_playVertex hπ.isPlayFrom (k + 1)
      by_cases heve : 𝒜.isEve (𝒜.playVertex v₀ π (k + 1))
      · have hek1 : π (k + 1) = pick (𝒜.playVertex v₀ π (k + 1)) := by
          have hk1 := hπ.step_eve (k + 1) (hsrc_succ.symm ▸ heve)
          simpa [PositionalStrategy.toEveStrategy_next, σ, hsrc_succ] using hk1
        rw [hek1, hpick_pos _ heve hv_succ]
        exact (eveWinsSafety_step_eve heve hv_succ).choose_spec.2.1
      · exact (eveWinsSafety_step_adam heve hv_succ hsrc_succ).1
  exact hstay

/-- **Lemma 1 (Folklore)** (`lem:memoryless_internal_safety`, `main.tex:256-259`):
if Eve has a winning strategy in a game with an internal safety condition `B ⊆ E` from an
initial vertex `v₀`, then she has a positional winning strategy from `v₀`. -/
theorem positional_winning_of_safetyCondition {A : Type u} (𝒜 : Arena.{u, v} A)
    (B : Set 𝒜.E) (v₀ : 𝒜.V) (hwin : EveWinsSafety 𝒜 B v₀) :
    ∃ σ : PositionalStrategy 𝒜, ∀ π : ωSequence 𝒜.E,
      PlayConsistentWith 𝒜 v₀ σ.toEveStrategy π → ∀ i : ℕ, π i ∉ B := by
  obtain ⟨σ, hσ⟩ := exists_uniform_positional_of_safetyCondition 𝒜 B
  exact ⟨σ, fun π hπ i ↦ (hσ v₀ hwin π hπ i).2⟩

/-! ### Lemma 2: A First Upper Bound (`|Res(W)|`) -/

/-- The canonical residual memory structure `ℳ = (Res(W), W, μ)` for a non-empty safety
objective `W` (`main.tex:318-320`), redirecting transitions into the empty quotient to `W`. -/
@[expose] noncomputable def residualMemory {A : Type u} (𝒜 : Arena.{u, v} A) {W : ωLanguage A}
    (hW : W ≠ ⊥) : Memory.{u, v, u} 𝒜 where
  State := { L : ωLanguage A // L ∈ residuals W }
  init := ⟨W, self_mem_residuals hW⟩
  update := fun L e ↦
    @dite _ (stepQuotient L.1 (𝒜.color e) ≠ ⊥) (Classical.propDecidable _)
      (fun h ↦ ⟨stepQuotient L.1 (𝒜.color e), stepQuotient_mem_residuals L.2 (𝒜.color e) h⟩)
      (fun _ ↦ ⟨W, self_mem_residuals hW⟩)

private lemma residualMemory_update_val {A : Type u} {𝒜 : Arena.{u, v} A} {W : ωLanguage A}
    (hW : W ≠ ⊥) (L : (residualMemory 𝒜 hW).State) (e : 𝒜.E)
    (hne : stepQuotient L.1 (𝒜.color e) ≠ ⊥) :
    ((residualMemory 𝒜 hW).update L e).1 = stepQuotient L.1 (𝒜.color e) := by
  change (@dite { L : ωLanguage A // L ∈ residuals W }
    (stepQuotient L.1 (𝒜.color e) ≠ ⊥) (Classical.propDecidable _) _ _).1 =
    stepQuotient L.1 (𝒜.color e)
  split_ifs
  rfl

private lemma residualMemory_updateStar_eq {A : Type u} {𝒜 : Arena.{u, v} A} {W : ωLanguage A}
    (hW : W ≠ ⊥) (h : List 𝒜.E)
    (hsafe : ∀ k ≤ h.length, leftQuotient W ((h.map 𝒜.color).take k) ≠ ⊥) :
    ((residualMemory 𝒜 hW).updateStar h).1 = leftQuotient W (h.map 𝒜.color) := by
  induction h using List.reverseRecOn with
  | nil =>
    simp [residualMemory]
  | append_singleton l e ih =>
    have hsafe_l : ∀ k ≤ l.length, leftQuotient W ((l.map 𝒜.color).take k) ≠ ⊥ := by
      intro k hk
      have htake : ((l ++ [e]).map 𝒜.color).take k = (l.map 𝒜.color).take k := by
        rw [List.map_append, List.take_append_of_le_length (by simpa using hk)]
      have h' := hsafe k (by simp; omega)
      rwa [htake] at h'
    have ih' := ih hsafe_l
    have hne_full : stepQuotient (leftQuotient W (l.map 𝒜.color)) (𝒜.color e) ≠ ⊥ := by
      rw [stepQuotient_leftQuotient]
      have hfull := hsafe (l ++ [e]).length le_rfl
      have htake : ((l ++ [e]).map 𝒜.color).take (l ++ [e]).length = (l ++ [e]).map 𝒜.color :=
        List.take_of_length_le (by simp)
      rw [htake, List.map_append] at hfull
      exact hfull
    rw [Memory.updateStar_concat]
    have hne' : stepQuotient ((residualMemory 𝒜 hW).updateStar l).1 (𝒜.color e) ≠ ⊥ :=
      ih'.symm ▸ hne_full
    rw [residualMemory_update_val hW _ e hne', ih', stepQuotient_leftQuotient, List.map_append]
    rfl

/-- **Lemma 2 (First Upper Bound)** (`lem:upper_bound_trivial`, `main.tex:310-315`):
for every safety objective `W`, arena `𝒜`, and initial vertex `v₀`, if Eve has a winning
strategy from `v₀`, then she has a winning strategy using at most `|Res(W)|` memory states. -/
theorem upper_bound_trivial {A : Type u} {W : ωLanguage A} (hW : W.IsSafety)
    (𝒜 : Arena.{u, v} A) (v₀ : 𝒜.V) (hwin : EveWins 𝒜 W v₀) :
    ∃ (ℳ : Memory.{u, v, u} 𝒜) (ν : MemoryStrategy 𝒜 ℳ),
      ν.toEveStrategy.IsWinning W v₀ ∧ ENat.card ℳ.State ≤ (residuals W).encard := by
  have hW_ne : W ≠ ⊥ := by
    intro hbot
    exact not_eveWins_bot 𝒜 v₀ (hbot ▸ hwin)
  let ℳ := residualMemory 𝒜 hW_ne
  let c' : 𝒜.E → ℳ.State → Bool := fun e L ↦
    @ite _ (stepQuotient L.1 (𝒜.color e) = ⊥) (Classical.propDecidable _) false true
  let 𝒜' := 𝒜.prodMemory ℳ Bool c'
  let B : Set 𝒜'.E := { e' | stepQuotient e'.2.1 (𝒜.color e'.1) = ⊥ }
  have hwin_prod : EveWinsSafety 𝒜' B (v₀, ℳ.init) := by
    rw [eveWins_iff] at hwin
    obtain ⟨σ, hσ⟩ := hwin
    rw [isWinning_iff_consistent] at hσ
    let σ' : EveStrategy 𝒜' :=
      { next := fun h vm ↦ (σ.next (h.map Prod.fst) vm.1, vm.2)
        src_next := fun h vm hvm ↦ Prod.ext (σ.src_next (h.map Prod.fst) vm.1 hvm) rfl }
    refine eveWinsSafety_iff.2 ⟨σ', fun π' hπ' i ↦ ?_⟩
    let π : ωSequence 𝒜.E := π'.map Prod.fst
    have hπ_cons : PlayConsistentWith 𝒜 v₀ σ π := by
      rw [playConsistentWith_iff]
      refine ⟨Arena.isPlayFrom_iff.2
        ⟨congrArg Prod.fst hπ'.isPlayFrom.src_zero,
          fun k ↦ congrArg Prod.fst (hπ'.isPlayFrom.src_succ k)⟩, fun k hk ↦ ?_⟩
      have hk' := hπ'.step_eve k hk
      have hmap : (π'.take k).map Prod.fst = π.take k :=
        ωSequence.map_take (a := π') (n := k) Prod.fst
      have hfst : π k = σ.next ((π'.take k).map Prod.fst) (𝒜.src (π k)) := congrArg Prod.fst hk'
      exact hfst.trans (congrArg (fun h ↦ σ.next h (𝒜.src (π k))) hmap)
    have hπ_win : π.map 𝒜.color ∈ W := hσ π hπ_cons
    have hsafe : ∀ k, leftQuotient W ((π.map 𝒜.color).take k) ≠ ⊥ :=
      (mem_iff_forall_leftQuotient_ne_bot hW (π.map 𝒜.color)).1 hπ_win
    have hstate : ∀ k, (π' k).2 = ℳ.updateStar (π.take k) := by
      intro k
      induction k with
      | zero =>
        rw [ωSequence.take_zero, Memory.updateStar_nil]
        exact congrArg Prod.snd hπ'.isPlayFrom.src_zero
      | succ k ih =>
        have hstep : (π' (k + 1)).2 = ℳ.update (π' k).2 (π' k).1 :=
          congrArg Prod.snd (hπ'.isPlayFrom.src_succ k)
        rw [hstep, ih, ← ωSequence.concat_take_get, Memory.updateStar_concat]
        rfl
    have hmem_k : ((π' i).2).1 = leftQuotient W ((π.map 𝒜.color).take i) := by
      rw [hstate i, residualMemory_updateStar_eq hW_ne (π.take i), ωSequence.map_take]
      intro k hk
      rw [ωSequence.length_take] at hk
      rw [ωSequence.map_take (a := π) (n := i), ωSequence.take_take, Nat.min_eq_right hk]
      exact hsafe k
    change stepQuotient ((π' i).2).1 (𝒜.color (π' i).1) ≠ ⊥
    rw [hmem_k]
    have hcol : 𝒜.color (π' i).1 = (π.map 𝒜.color) i := rfl
    rw [hcol, stepQuotient_leftQuotient, ωSequence.concat_take_get]
    exact hsafe (i + 1)
  obtain ⟨σ_pos, hσ_pos⟩ := positional_winning_of_safetyCondition 𝒜' B (v₀, ℳ.init) hwin_prod
  let ν : MemoryStrategy 𝒜 ℳ := prodMemoryPositionalToMemoryStrategy σ_pos
  refine ⟨ℳ, ν, isWinning_iff_consistent.2 fun π hπ ↦ ?_, ?_⟩
  · have hlift := liftPlay_consistentWith_prodMemory hπ
    have havoid := hσ_pos (𝒜.liftPlay ℳ π) hlift
    rw [mem_iff_forall_leftQuotient_ne_bot hW]
    have htrack : ∀ k, leftQuotient W ((π.map 𝒜.color).take k) ≠ ⊥ ∧
        (ℳ.updateStar (π.take k)).1 = leftQuotient W ((π.map 𝒜.color).take k) := by
      intro k
      induction k with
      | zero =>
        rw [ωSequence.take_zero, leftQuotient_nil, ωSequence.take_zero, Memory.updateStar_nil]
        exact ⟨hW_ne, rfl⟩
      | succ k ih =>
        have hbad0 : stepQuotient ((𝒜.liftPlay ℳ π) k).2.1 (𝒜.color ((𝒜.liftPlay ℳ π) k).1) ≠ ⊥ :=
          havoid k
        rw [Arena.liftPlay_apply] at hbad0
        have hbad : stepQuotient (ℳ.updateStar (π.take k)).1 (𝒜.color (π k)) ≠ ⊥ := hbad0
        have hbad' : stepQuotient (leftQuotient W ((π.map 𝒜.color).take k)) (𝒜.color (π k)) ≠ ⊥ :=
          ih.2 ▸ hbad
        have hne : leftQuotient W ((π.map 𝒜.color).take (k + 1)) ≠ ⊥ := by
          rw [← ωSequence.concat_take_get, ← stepQuotient_leftQuotient]
          exact hbad'
        refine ⟨hne, ?_⟩
        rw [← ωSequence.concat_take_get, Memory.updateStar_concat,
          residualMemory_update_val hW_ne _ (π k) hbad, ih.2, stepQuotient_leftQuotient]
        have hcol : 𝒜.color (π k) = (π.map 𝒜.color) k := rfl
        rw [hcol, ωSequence.concat_take_get]
    intro k
    exact (htrack k).1
  · exact le_rfl

/-- Consequence of Lemma 2 (`main.tex:314`): `mem(W) ≤ |Res(W)|`. -/
theorem mem_le_residuals_encard {A : Type u} {W : ωLanguage A} (hW : W.IsSafety) :
    mem.{u, v} W ≤ (residuals W).encard := by
  rw [mem_le_iff]
  intro 𝒜 v₀ hwin
  obtain ⟨ℳ, ν, hν, hcard⟩ := upper_bound_trivial hW 𝒜 v₀ hwin
  exact (gameMem_le_of_memory ℳ ν hν).trans hcard

/-- Consequence of Lemma 2 (`main.tex:314`): `memFD(W) ≤ |Res(W)|`. -/
theorem memFD_le_residuals_encard {A : Type u} {W : ωLanguage A} (hW : W.IsSafety) :
    memFD.{u, v} W ≤ (residuals W).encard :=
  (memFD_le_mem W).trans (mem_le_residuals_encard hW)

/-! ### Infinite Dilworth's Theorem for Finite-Width Posets -/

/-- **Infinite Dilworth's Theorem** (finite width `k`): if every antichain in a subset `s` of a
partial order has cardinality at most `k : ℕ`, then `s` can be partitioned into `k` chains.
Proved from finite Dilworth's theorem
(`CslibFrontier.Algorithms.Lean.MaxFlow.Dilworth.exists_chain_coloring_iff`) via Tychonoff
compactness. -/
theorem exists_chain_coloring_of_posetWidth_le {α : Type*} [PartialOrder α] {s : Set α}
    {k : ℕ} (hk : posetWidth s ≤ k) :
    ∃ f : s → Fin k, ∀ i : Fin k, IsChain (· ≤ ·) (f ⁻¹' {i}) := by
  classical
  by_cases hs : s = ∅
  · subst hs
    exact ⟨fun x ↦ x.2.elim, fun _ x _ ↦ x.2.elim⟩
  have hk_pos : 0 < k := by
    have hne : s.Nonempty := Set.nonempty_iff_ne_empty.2 hs
    have h1 : (1 : ℕ∞) ≤ k := (one_le_posetWidth hne).trans hk
    have : 1 ≤ k := by exact_mod_cast h1
    omega
  let I := { p : s × s // ¬ p.1 ≤ p.2 ∧ ¬ p.2 ≤ p.1 }
  let t : I → Set (s → Fin k) := fun p ↦ { f | f p.1.1 ≠ f p.1.2 }
  have hclosed : ∀ p : I, IsClosed (t p) := by
    intro p
    have hcont : Continuous (fun f : s → Fin k ↦ (f p.1.1, f p.1.2)) :=
      (continuous_apply p.1.1).prodMk (continuous_apply p.1.2)
    have hdiag : IsClosed { q : Fin k × Fin k | q.1 ≠ q.2 } :=
      isClosed_discrete _
    exact hdiag.preimage hcont
  have hnonempty : (⋂ p : I, t p).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint (Set.univ : Set (s → Fin k)) (⋂ p : I, t p) := by
      rw [hempty]
      exact Set.disjoint_empty _
    obtain ⟨u, hu⟩ :=
      (isCompact_univ : IsCompact (Set.univ : Set (s → Fin k))).elim_finite_subfamily_closed
        t hclosed hdisj
    let V : Finset s := u.image (fun p ↦ p.1.1) ∪ u.image (fun p ↦ p.1.2)
    have hanti_V : ∀ A : Finset V, IsAntichain (· ≤ ·) (A : Set V) → A.card ≤ k := by
      intro A hA
      let A' : Finset α := A.map ⟨fun x ↦ x.1.1, fun x y hxy ↦
        Subtype.ext (Subtype.ext hxy)⟩
      have hA'_sub : (A' : Set α) ⊆ s := by
        intro x hx
        simp only [Finset.coe_map, Set.mem_image, A'] at hx
        obtain ⟨y, _, rfl⟩ := hx
        exact y.1.2
      have hA'_anti : IsAntichain (· ≤ ·) (A' : Set α) := by
        intro a ha b hb hab
        simp only [Finset.coe_map, Set.mem_image, A'] at ha hb
        obtain ⟨x, hx, rfl⟩ := ha
        obtain ⟨y, hy, rfl⟩ := hb
        have hxy : x ≠ y := fun h ↦ hab (congrArg (fun z : V ↦ z.1.1) h)
        exact hA hx hy hxy
      have hle := (posetWidth_le_nat_iff.1 hk) A' hA'_sub hA'_anti
      simpa [A'] using hle
    obtain ⟨g, hg⟩ :=
      (Cslib.Algorithms.Lean.MaxFlow.exists_chain_coloring_iff (α := V) (k := k)).2 hanti_V
    let f : s → Fin k := fun x ↦ if hx : x ∈ V then g ⟨x, hx⟩ else ⟨0, hk_pos⟩
    have hf_mem : f ∈ ⋂ p ∈ u, t p := by
      rw [Set.mem_iInter₂]
      intro p hp
      have h1 : p.1.1 ∈ V := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
      have h2 : p.1.2 ∈ V := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
      change f p.1.1 ≠ f p.1.2
      have hf1 : f p.1.1 = g ⟨p.1.1, h1⟩ := by dsimp only [f]; split_ifs; rfl
      have hf2 : f p.1.2 = g ⟨p.1.2, h2⟩ := by dsimp only [f]; split_ifs; rfl
      rw [hf1, hf2]
      intro heq
      have hchain := hg (g ⟨p.1.1, h1⟩)
      have hm1 : (⟨p.1.1, h1⟩ : V) ∈ g ⁻¹' {g ⟨p.1.1, h1⟩} := rfl
      have hm2 : (⟨p.1.2, h2⟩ : V) ∈ g ⁻¹' {g ⟨p.1.1, h1⟩} := by
        change g ⟨p.1.2, h2⟩ = g ⟨p.1.1, h1⟩
        exact heq.symm
      by_cases hne : (⟨p.1.1, h1⟩ : V) = ⟨p.1.2, h2⟩
      · have hpeq : p.1.1 = p.1.2 := congrArg Subtype.val hne
        exact p.2.1 (le_of_eq hpeq)
      · rcases hchain hm1 hm2 hne with hle | hle
        · exact p.2.1 hle
        · exact p.2.2 hle
    exact Set.disjoint_left.1 hu (Set.mem_univ f) hf_mem
  obtain ⟨f, hf⟩ := hnonempty
  refine ⟨f, fun i x hx y hy hne ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have hmem := Set.mem_iInter.1 hf ⟨(x, y), hnot⟩
  change f x ≠ f y at hmem
  exact hmem (hx.trans hy.symm)

/-! ### Well-Foundedness Characterization (`main.tex:282`) -/

/-- A poset `(X, ≤)` is well-founded (`WellFounded (· < ·)`) if and only if every nonempty
chain in `X` has a minimal element (`main.tex:282`). -/
theorem wellFounded_lt_iff_forall_chain_has_min {α : Type*} [PartialOrder α] :
    WellFounded ((· < ·) : α → α → Prop) ↔
      ∀ C : Set α, C.Nonempty → IsChain (· ≤ ·) C → ∃ m ∈ C, ∀ x ∈ C, ¬ x < m := by
  constructor
  · intro hwf C hne _
    exact hwf.has_min C hne
  · intro hchain
    rw [RelEmbedding.wellFounded_iff_isEmpty]
    by_contra hne
    rw [not_isEmpty_iff] at hne
    obtain ⟨f⟩ := hne
    let C : Set α := Set.range f
    have hC_ne : C.Nonempty := ⟨f 0, 0, rfl⟩
    have hC_chain : IsChain (· ≤ ·) C := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
      rcases le_total i j with hij | hji
      · right
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (f.map_rel_iff.2 hlt)
      · left
        rcases eq_or_lt_of_le hji with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (f.map_rel_iff.2 hlt)
    obtain ⟨_, ⟨i, rfl⟩, hmin⟩ := hchain C hC_ne hC_chain
    exact hmin (f (i + 1)) ⟨i + 1, rfl⟩ (f.map_rel_iff.2 (Nat.lt_succ_self i))

/-! ### Lemma 4 (Well-Founded Upper Bound) & Lemma 3 (Regular Upper Bound) -/

/-- **Lemma 4 (Upper bound — well-founded assumption)** (`lem:upper_bound_tight_well_founded`,
`main.tex:438-446`): if `W` is a safety objective and `(Res(W), ⊆)` is well-founded, then for
every arena `𝒜` and initial vertex `v₀` from which Eve wins, she has a winning strategy using
at most `posetWidth (residuals W)` memory states. -/
theorem upper_bound_tight_well_founded {A : Type u} {W : ωLanguage A} (hW : W.IsSafety)
    (hwf : WellFounded ((· < ·) : residuals W → residuals W → Prop))
    (𝒜 : Arena.{u, v} A) (v₀ : 𝒜.V) (hwin : EveWins 𝒜 W v₀) :
    ∃ (ℳ : Memory.{u, v, u} 𝒜) (ν : MemoryStrategy 𝒜 ℳ),
      ν.toEveStrategy.IsWinning W v₀ ∧ ENat.card ℳ.State ≤ posetWidth (residuals W) := by
  classical
  by_cases htop : posetWidth (residuals W) = ⊤
  · obtain ⟨ℳ, ν, hν, _⟩ := upper_bound_trivial hW 𝒜 v₀ hwin
    exact ⟨ℳ, ν, hν, htop ▸ le_top⟩
  obtain ⟨K, hK⟩ := ENat.ne_top_iff_exists.1 htop
  have hW_ne : W ≠ ⊥ := fun hbot ↦ not_eveWins_bot 𝒜 v₀ (hbot ▸ hwin)
  have hK_pos : 0 < K := by
    have h1 : (1 : ℕ∞) ≤ K := hK ▸ one_le_posetWidth ⟨W, self_mem_residuals hW_ne⟩
    have : 1 ≤ K := by exact_mod_cast h1
    omega
  let 𝒲 : 𝒜.V → Set (ωLanguage A) := fun v ↦ { L | L ∈ residuals W ∧ EveWins 𝒜 L v }
  let MinW : 𝒜.V → Set (ωLanguage A) := fun v ↦
    { L | L ∈ 𝒲 v ∧ ∀ L' ∈ 𝒲 v, L' ≤ L → L' = L }
  have hMin_exists : ∀ v, ∀ L ∈ 𝒲 v, ∃ L' ∈ MinW v, L' ≤ L := by
    intro v L hL
    let S : Set (residuals W) := { x | x.1 ∈ 𝒲 v ∧ x.1 ≤ L }
    have hS_ne : S.Nonempty := ⟨⟨L, hL.1⟩, hL, le_rfl⟩
    obtain ⟨m, hm, hmin⟩ := hwf.has_min S hS_ne
    refine ⟨m.1, ⟨hm.1, fun L' hL' hle ↦ ?_⟩, hm.2⟩
    by_contra hne
    have hne' : (⟨L', hL'.1⟩ : residuals W) ≠ m := fun h ↦ hne (congrArg Subtype.val h)
    have hlt : (⟨L', hL'.1⟩ : residuals W) < m := lt_of_le_of_ne hle hne'
    exact hmin ⟨L', hL'.1⟩ ⟨hL', hle.trans hm.2⟩ hlt
  have hMin_anti : ∀ v, IsAntichain (· ≤ ·) (MinW v) := by
    intro v L₁ h₁ L₂ h₂ hne hle
    exact hne (h₂.2 L₁ h₁.1 hle)
  have hMin_card : ∀ v, (MinW v).encard ≤ K := by
    intro v
    have hsub : MinW v ⊆ residuals W := fun L hL ↦ hL.1.1
    exact (encard_le_posetWidth hsub (hMin_anti v)).trans (le_of_eq hK.symm)
  have hMin_surj : ∀ v, (MinW v).Nonempty →
      ∃ f : Fin K → ωLanguage A, (∀ i, f i ∈ MinW v) ∧ (∀ L ∈ MinW v, ∃ i, f i = L) := by
    intro v ⟨L₀, hL₀⟩
    have hfin : (MinW v).Finite := Set.finite_of_encard_le_coe (hMin_card v)
    let fs : Finset (ωLanguage A) := hfin.toFinset
    have hfs_card : fs.card ≤ K := by
      have h1 : (fs.card : ℕ∞) ≤ K := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
        exact hMin_card v
      exact_mod_cast h1
    let e := fs.equivFin
    let f : Fin K → ωLanguage A := fun i ↦
      if hi : i.1 < fs.card then (e.symm ⟨i.1, hi⟩).1 else L₀
    refine ⟨f, fun i ↦ ?_, fun L hL ↦ ?_⟩
    · dsimp only [f]
      split_ifs with hi
      · exact (Set.Finite.mem_toFinset hfin).1 (e.symm ⟨i.1, hi⟩).2
      · exact hL₀
    · have hLfs : L ∈ fs := (Set.Finite.mem_toFinset hfin).2 hL
      let idx := e ⟨L, hLfs⟩
      refine ⟨⟨idx.1, lt_of_lt_of_le idx.2 hfs_card⟩, ?_⟩
      dsimp only [f]
      have hval : (if hi : idx.1 < fs.card then (e.symm ⟨idx.1, hi⟩).1 else L₀) =
          (e.symm idx).1 := by
        split_ifs with hi
        · rfl
        · exact (hi idx.2).elim
      rw [hval]
      have hsymm : e.symm idx = ⟨L, hLfs⟩ := e.symm_apply_apply ⟨L, hLfs⟩
      exact congrArg Subtype.val hsymm
  let fam : 𝒜.V → Fin K → ωLanguage A := fun v ↦
    if h : (MinW v).Nonempty then (hMin_surj v h).choose else fun _ ↦ W
  have hfam_cover : ∀ v, ∀ L ∈ 𝒲 v, ∃ i : Fin K, fam v i ∈ MinW v ∧ fam v i ≤ L := by
    intro v L hL
    obtain ⟨L', hL', hle⟩ := hMin_exists v L hL
    have hne : (MinW v).Nonempty := ⟨L', hL'⟩
    have hfam_eq : fam v = (hMin_surj v hne).choose := by
      dsimp only [fam]
      split_ifs
      rfl
    obtain ⟨i, hi⟩ := (hMin_surj v hne).choose_spec.2 L' hL'
    rw [hfam_eq]
    exact ⟨i, hi ▸ hL', hi ▸ hle⟩
  have hW_win_v₀ : W ∈ 𝒲 v₀ := ⟨self_mem_residuals hW_ne, hwin⟩
  obtain ⟨i₀, hi₀_mem, hi₀_le⟩ := hfam_cover v₀ W hW_win_v₀
  let μ : Fin K → 𝒜.E → Fin K := fun i e ↦
    if h : stepQuotient (fam (𝒜.src e) i) (𝒜.color e) ∈ 𝒲 (𝒜.tgt e) then
      (hfam_cover (𝒜.tgt e) _ h).choose
    else i₀
  let ℳ : Memory.{u, v, u} 𝒜 :=
    { State := ULift.{u} (Fin K)
      init := ULift.up i₀
      update := fun m e ↦ ULift.up (μ m.down e) }
  let ν : MemoryStrategy 𝒜 ℳ :=
    { nextMove := fun v m ↦
        if h : 𝒜.isEve v ∧ fam v m.down ∈ 𝒲 v then
          (eveWins_step_eve h.1 h.2.2).choose
        else
          (𝒜.noDeadEnd v).choose
      src_nextMove := fun v m _ ↦ by
        split_ifs with h
        · exact (eveWins_step_eve h.1 h.2.2).choose_spec.1
        · exact (𝒜.noDeadEnd v).choose_spec }
  have hν_pos : ∀ v m (hv : 𝒜.isEve v) (hw : fam v m.down ∈ 𝒲 v),
      ν.nextMove v m = (eveWins_step_eve hv hw.2).choose := by
    intro v m hv hw
    dsimp only [ν]
    split_ifs with h
    · rfl
    · exact (h ⟨hv, hw⟩).elim
  have hμ_pos : ∀ i e (h : stepQuotient (fam (𝒜.src e) i) (𝒜.color e) ∈ 𝒲 (𝒜.tgt e)),
      μ i e = (hfam_cover (𝒜.tgt e) _ h).choose := by
    intro i e h
    dsimp only [μ]
    split_ifs
    rfl
  refine ⟨ℳ, ν, isWinning_iff_consistent.2 fun π hπ ↦ ?_, ?_⟩
  · rw [mem_iff_forall_leftQuotient_ne_bot hW]
    have hinv : ∀ k : ℕ,
        fam (𝒜.playVertex v₀ π k) (ℳ.updateStar (π.take k)).down ∈ 𝒲 (𝒜.playVertex v₀ π k) ∧
        fam (𝒜.playVertex v₀ π k) (ℳ.updateStar (π.take k)).down ≤
          leftQuotient W ((π.map 𝒜.color).take k) := by
      intro k
      induction k with
      | zero =>
        rw [Arena.playVertex_zero, ωSequence.take_zero, Memory.updateStar_nil,
          ωSequence.take_zero, leftQuotient_nil]
        exact ⟨hi₀_mem.1, hi₀_le⟩
      | succ k ih =>
        set e := π k
        set vk := 𝒜.playVertex v₀ π k
        set ik := (ℳ.updateStar (π.take k)).down
        have hsrc : 𝒜.src e = vk := Arena.src_eq_playVertex hπ.isPlayFrom k
        have hstep_win : stepQuotient (fam vk ik) (𝒜.color e) ∈ 𝒲 (𝒜.tgt e) := by
          by_cases heve : 𝒜.isEve vk
          · have hek : e = ν.nextMove vk (ℳ.updateStar (π.take k)) := by
              have hk := hπ.step_eve k (hsrc.symm ▸ heve)
              rw [MemoryStrategy.toEveStrategy_next, hsrc] at hk
              exact hk
            have hek' : e = (eveWins_step_eve heve ih.1.2).choose := by
              rw [hek, hν_pos vk (ℳ.updateStar (π.take k)) heve ih.1]
            have hspec := (eveWins_step_eve heve ih.1.2).choose_spec
            rw [← hek'] at hspec
            exact ⟨stepQuotient_mem_residuals ih.1.1 (𝒜.color e) hspec.2.1, hspec.2.2⟩
          · have hspec := eveWins_step_adam heve ih.1.2 hsrc
            exact ⟨stepQuotient_mem_residuals ih.1.1 (𝒜.color e) hspec.1, hspec.2⟩
        have hstep_win' : stepQuotient (fam (𝒜.src e) ik) (𝒜.color e) ∈ 𝒲 (𝒜.tgt e) :=
          hsrc.symm ▸ hstep_win
        have hupd : (ℳ.updateStar (π.take (k + 1))).down =
            (hfam_cover (𝒜.tgt e) _ hstep_win').choose := by
          rw [← ωSequence.concat_take_get, Memory.updateStar_concat]
          exact hμ_pos ik e hstep_win'
        have hchosen := (hfam_cover (𝒜.tgt e) _ hstep_win').choose_spec
        rw [Arena.playVertex_succ, hupd]
        refine ⟨hchosen.1.1, ?_⟩
        calc
          fam (𝒜.tgt e) (hfam_cover (𝒜.tgt e) _ hstep_win').choose
              ≤ stepQuotient (fam (𝒜.src e) ik) (𝒜.color e) := hchosen.2
          _ = stepQuotient (fam vk ik) (𝒜.color e) := by rw [hsrc]
          _ ≤ stepQuotient (leftQuotient W ((π.map 𝒜.color).take k)) (𝒜.color e) :=
            stepQuotient_mono ih.2 (𝒜.color e)
          _ = leftQuotient W ((π.map 𝒜.color).take (k + 1)) := by
            rw [stepQuotient_leftQuotient]
            have hcol : 𝒜.color e = (π.map 𝒜.color) k := rfl
            rw [hcol, ωSequence.concat_take_get]
    intro k
    have hk := hinv k
    intro hbot
    have hle : fam (𝒜.playVertex v₀ π k) (ℳ.updateStar (π.take k)).down ≤ ⊥ :=
      hbot ▸ hk.2
    exact ne_bot_of_mem_residuals hk.1.1 (le_bot_iff.1 hle)
  · rw [← hK]
    have hcard : ENat.card (ULift.{u} (Fin K)) = K := by
      rw [ENat.card_congr Equiv.ulift]
      simp
    exact le_of_eq hcard

/-- Consequence of Lemma 4 (`main.tex:445`): when `(Res(W), ⊆)` is well-founded,
`mem(W) ≤ posetWidth (residuals W)`. -/
theorem mem_le_posetWidth_of_wellFounded {A : Type u} {W : ωLanguage A} (hW : W.IsSafety)
    (hwf : WellFounded ((· < ·) : residuals W → residuals W → Prop)) :
    mem.{u, v} W ≤ posetWidth (residuals W) := by
  rw [mem_le_iff]
  intro 𝒜 v₀ hwin
  obtain ⟨ℳ, ν, hν, hcard⟩ := upper_bound_tight_well_founded hW hwf 𝒜 v₀ hwin
  exact (gameMem_le_of_memory ℳ ν hν).trans hcard

/-- **Lemma 3 (Upper bound in the regular case)** (`lem:upper_bound_tight_regular`,
`main.tex:377-383`): if `W` is a regular safety objective (`(residuals W).Finite`), then
`posetWidth (residuals W)` memory states suffice over all arenas. -/
theorem upper_bound_tight_regular {A : Type u} {W : ωLanguage A} (hW : W.IsSafety)
    (hfin : (residuals W).Finite) (𝒜 : Arena.{u, v} A) (v₀ : 𝒜.V) (hwin : EveWins 𝒜 W v₀) :
    ∃ (ℳ : Memory.{u, v, u} 𝒜) (ν : MemoryStrategy 𝒜 ℳ),
      ν.toEveStrategy.IsWinning W v₀ ∧ ENat.card ℳ.State ≤ posetWidth (residuals W) := by
  have : Finite (residuals W) := hfin.to_subtype
  have hwf : WellFounded ((· < ·) : residuals W → residuals W → Prop) :=
    Finite.wellFounded_of_trans_of_irrefl _
  exact upper_bound_tight_well_founded hW hwf 𝒜 v₀ hwin

/-! ### Lemma 5: Finite-Degree Upper Bound -/

private lemma exists_min_of_finset_chain {α : Type*} [PartialOrder α] {C : Set α}
    (hC : IsChain (· ≤ ·) C) {s : Finset α} (hs_ne : s.Nonempty) (hs_sub : (s : Set α) ⊆ C) :
    ∃ m ∈ s, ∀ x ∈ s, m ≤ x := by
  classical
  induction s using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hs_ne).elim
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have ht_sub : (t : Set α) ⊆ C := fun x hx ↦ hs_sub (Finset.mem_insert_of_mem hx)
      obtain ⟨m, hm, hmin⟩ := ih ht ht_sub
      have haC : a ∈ C := hs_sub (Finset.mem_insert_self a t)
      have hmC : m ∈ C := ht_sub hm
      by_cases ham : a = m
      · refine ⟨a, Finset.mem_insert_self a t, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hxt
        · exact le_rfl
        · exact ham ▸ hmin x hxt
      · rcases hC haC hmC ham with hle | hle
        · refine ⟨a, Finset.mem_insert_self a t, fun x hx ↦ ?_⟩
          rcases Finset.mem_insert.1 hx with rfl | hxt
          · exact le_rfl
          · exact hle.trans (hmin x hxt)
        · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx ↦ ?_⟩
          rcases Finset.mem_insert.1 hx with rfl | hxt
          · exact hle
          · exact hmin x hxt
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ le_of_eq (Finset.mem_singleton.1 hx).symm⟩

private lemma exists_good_edge_for_chain {A : Type u} {W : ωLanguage A}
    {𝒜 : Arena.{u, v} A} (hfd : 𝒜.FiniteDegree) {v : 𝒜.V} (hv : 𝒜.isEve v)
    {C : Set (ωLanguage A)} (hC_ne : C.Nonempty) (hC_chain : IsChain (· ≤ ·) C)
    (hC_win : ∀ L ∈ C, L ∈ residuals W ∧ EveWins 𝒜 L v) :
    ∃ e : 𝒜.E, 𝒜.src e = v ∧
      ∀ L ∈ C, stepQuotient L (𝒜.color e) ∈ residuals W ∧
        EveWins 𝒜 (stepQuotient L (𝒜.color e)) (𝒜.tgt e) := by
  classical
  by_contra hnone
  push Not at hnone
  have hbad : ∀ e : 𝒜.E, 𝒜.src e = v →
      ∃ L ∈ C, ¬ (stepQuotient L (𝒜.color e) ∈ residuals W ∧
        EveWins 𝒜 (stepQuotient L (𝒜.color e)) (𝒜.tgt e)) := by
    intro e he
    obtain ⟨L, hLC, hfail⟩ := hnone e he
    exact ⟨L, hLC, fun h ↦ hfail h.1 h.2⟩
  have hfd_v : { e : 𝒜.E | 𝒜.src e = v }.Finite := (Arena.finiteDegree_iff.1 hfd) v
  let outFin : Finset 𝒜.E := hfd_v.toFinset
  have hout_ne : outFin.Nonempty := by
    obtain ⟨e, he⟩ := 𝒜.noDeadEnd v
    exact ⟨e, (Set.Finite.mem_toFinset hfd_v).2 he⟩
  let badL : 𝒜.E → ωLanguage A := fun e ↦
    if he : 𝒜.src e = v then (hbad e he).choose else hC_ne.some
  let badSet : Finset (ωLanguage A) := outFin.image badL
  have hbadSet_ne : badSet.Nonempty := hout_ne.image badL
  have hbadSet_sub : (badSet : Set (ωLanguage A)) ⊆ C := by
    intro L hL
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, badSet] at hL
    obtain ⟨e, he, rfl⟩ := hL
    have hev : 𝒜.src e = v := (Set.Finite.mem_toFinset hfd_v).1 he
    have hbad_eq : badL e = (hbad e hev).choose := by dsimp only [badL]; split_ifs; rfl
    rw [hbad_eq]
    exact (hbad e hev).choose_spec.1
  obtain ⟨Lmin, hLmin_mem, hLmin_le⟩ :=
    exists_min_of_finset_chain hC_chain hbadSet_ne hbadSet_sub
  have hLmin_C : Lmin ∈ C := hbadSet_sub hLmin_mem
  have hLmin_win := hC_win Lmin hLmin_C
  obtain ⟨e, he, hne_step, hwin_step⟩ := eveWins_step_eve hv hLmin_win.2
  have he_out : e ∈ outFin := (Set.Finite.mem_toFinset hfd_v).2 he
  have hbad_mem : badL e ∈ badSet := Finset.mem_image_of_mem badL he_out
  have hle : Lmin ≤ badL e := hLmin_le (badL e) hbad_mem
  have hbad_spec := (hbad e he).choose_spec
  have hbad_eq : badL e = (hbad e he).choose := by dsimp only [badL]; split_ifs; rfl
  rw [hbad_eq] at hle
  have hstep_le : stepQuotient Lmin (𝒜.color e) ≤ stepQuotient (hbad e he).choose (𝒜.color e) :=
    stepQuotient_mono hle (𝒜.color e)
  have hne' : stepQuotient (hbad e he).choose (𝒜.color e) ≠ ⊥ := by
    intro hbot
    exact hne_step (le_bot_iff.1 (hbot ▸ hstep_le))
  have hres' : stepQuotient (hbad e he).choose (𝒜.color e) ∈ residuals W :=
    stepQuotient_mem_residuals (hC_win _ hbad_spec.1).1 (𝒜.color e) hne'
  have hwin' : EveWins 𝒜 (stepQuotient (hbad e he).choose (𝒜.color e)) (𝒜.tgt e) :=
    eveWins_mono hstep_le hwin_step
  exact hbad_spec.2 ⟨hres', hwin'⟩

private lemma exists_coinitial_chain {α : Type*} [PartialOrder α] {K : ℕ}
    (hK : 0 < K) {C : Set α} (_hC_ne : C.Nonempty) (hC_chain : IsChain (· ≤ ·) C)
    {B : Fin K → Set α} (hcover : C ⊆ ⋃ j : Fin K, B j) :
    ∃ j : Fin K, ∀ x ∈ C, ∃ y ∈ B j, y ≤ x := by
  classical
  by_contra hnone
  push Not at hnone
  let witness : Fin K → α := fun j ↦ (hnone j).choose
  let S : Finset α := Finset.univ.image witness
  have hS_ne : S.Nonempty := by
    have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    exact Finset.univ_nonempty.image witness
  have hS_sub : (S : Set α) ⊆ C := by
    intro x hx
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, S] at hx
    obtain ⟨j, rfl⟩ := hx
    exact (hnone j).choose_spec.1
  obtain ⟨m, hm_mem, hm_le⟩ := exists_min_of_finset_chain hC_chain hS_ne hS_sub
  have hmC : m ∈ C := hS_sub hm_mem
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcover hmC)
  have hmj : m ≤ witness j :=
    hm_le (witness j) (Finset.mem_image_of_mem witness (Finset.mem_univ j))
  exact (hnone j).choose_spec.2 m hj hmj

/-- **Lemma 5 (Upper bound — finite degree assumption)** (`lem:upper_bound_tight_finite_degree`,
`main.tex:455-463`): for every safety objective `W`, every finite-degree arena `𝒜`, and every
initial vertex `v₀` from which Eve wins, she has a winning strategy using at most
`posetWidth (residuals W)` memory states. -/
theorem upper_bound_tight_finite_degree {A : Type u} {W : ωLanguage A} (hW : W.IsSafety)
    (𝒜 : Arena.{u, v} A) (hfd : 𝒜.FiniteDegree) (v₀ : 𝒜.V) (hwin : EveWins 𝒜 W v₀) :
    ∃ (ℳ : Memory.{u, v, u} 𝒜) (ν : MemoryStrategy 𝒜 ℳ),
      ν.toEveStrategy.IsWinning W v₀ ∧ ENat.card ℳ.State ≤ posetWidth (residuals W) := by
  classical
  by_cases htop : posetWidth (residuals W) = ⊤
  · obtain ⟨ℳ, ν, hν, _⟩ := upper_bound_trivial hW 𝒜 v₀ hwin
    exact ⟨ℳ, ν, hν, htop ▸ le_top⟩
  obtain ⟨K, hK⟩ := ENat.ne_top_iff_exists.1 htop
  have hW_ne : W ≠ ⊥ := fun hbot ↦ not_eveWins_bot 𝒜 v₀ (hbot ▸ hwin)
  have hK_pos : 0 < K := by
    have h1 : (1 : ℕ∞) ≤ K := hK ▸ one_le_posetWidth ⟨W, self_mem_residuals hW_ne⟩
    have : 1 ≤ K := by exact_mod_cast h1
    omega
  let 𝒲 : 𝒜.V → Set (ωLanguage A) := fun v ↦ { L | L ∈ residuals W ∧ EveWins 𝒜 L v }
  have hdecomp : ∀ v : 𝒜.V, ∃ chains : Fin K → Set (ωLanguage A),
      (∀ i, chains i ⊆ 𝒲 v) ∧ (∀ i, IsChain (· ≤ ·) (chains i)) ∧
        𝒲 v ⊆ ⋃ i : Fin K, chains i := by
    intro v
    have hw : posetWidth (𝒲 v) ≤ K :=
      (posetWidth_mono (fun L (hL : L ∈ 𝒲 v) ↦ hL.1)).trans (le_of_eq hK.symm)
    obtain ⟨f, hf⟩ := exists_chain_coloring_of_posetWidth_le hw
    let chains : Fin K → Set (ωLanguage A) := fun i ↦ Subtype.val '' (f ⁻¹' {i})
    refine ⟨chains, ?_, ?_, ?_⟩
    · rintro i _ ⟨x, _, rfl⟩
      exact x.2
    · intro i a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      exact hf i hx hy (fun h ↦ hab (congrArg Subtype.val h))
    · intro L hL
      exact Set.mem_iUnion.2 ⟨f ⟨L, hL⟩, ⟨⟨L, hL⟩, rfl, rfl⟩⟩
  let ℓ : 𝒜.V → Fin K → Set (ωLanguage A) := fun v ↦ (hdecomp v).choose
  have hℓ_sub : ∀ v i, ∀ L ∈ ℓ v i, L ∈ residuals W ∧ EveWins 𝒜 L v :=
    fun v i L hL ↦ (hdecomp v).choose_spec.1 i hL
  have hℓ_chain : ∀ v i, IsChain (· ≤ ·) (ℓ v i) := fun v ↦ (hdecomp v).choose_spec.2.1
  have hℓ_cover : ∀ v, 𝒲 v ⊆ ⋃ i : Fin K, ℓ v i := fun v ↦ (hdecomp v).choose_spec.2.2
  have hW_in_v₀ : W ∈ 𝒲 v₀ := ⟨self_mem_residuals hW_ne, hwin⟩
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.1 (hℓ_cover v₀ hW_in_v₀)
  let imgChain : 𝒜.V → Fin K → A → Set (ωLanguage A) := fun v i a ↦
    (fun L ↦ stepQuotient L a) '' (ℓ v i)
  have himg_chain : ∀ v i a, IsChain (· ≤ ·) (imgChain v i a) := by
    intro v i a x hx y hy hxy
    obtain ⟨L₁, h₁, rfl⟩ := hx
    obtain ⟨L₂, h₂, rfl⟩ := hy
    have hne : L₁ ≠ L₂ := fun h ↦ hxy (congrArg (fun L ↦ stepQuotient L a) h)
    rcases hℓ_chain v i h₁ h₂ hne with hle | hle
    · exact Or.inl (stepQuotient_mono hle a)
    · exact Or.inr (stepQuotient_mono hle a)
  let μ : Fin K → 𝒜.E → Fin K := fun i e ↦
    if h : (ℓ (𝒜.src e) i).Nonempty ∧ imgChain (𝒜.src e) i (𝒜.color e) ⊆ 𝒲 (𝒜.tgt e) then
      (exists_coinitial_chain hK_pos (h.1.image _) (himg_chain (𝒜.src e) i (𝒜.color e))
        (h.2.trans (hℓ_cover (𝒜.tgt e)))).choose
    else i₀
  let ℳ : Memory.{u, v, u} 𝒜 :=
    { State := ULift.{u} (Fin K)
      init := ULift.up i₀
      update := fun m e ↦ ULift.up (μ m.down e) }
  let ν : MemoryStrategy 𝒜 ℳ :=
    { nextMove := fun v m ↦
        if h : 𝒜.isEve v ∧ (ℓ v m.down).Nonempty then
          (exists_good_edge_for_chain hfd h.1 h.2 (hℓ_chain v m.down) (hℓ_sub v m.down)).choose
        else
          (𝒜.noDeadEnd v).choose
      src_nextMove := fun v m _ ↦ by
        split_ifs with h
        · exact (exists_good_edge_for_chain hfd h.1 h.2 (hℓ_chain v m.down)
            (hℓ_sub v m.down)).choose_spec.1
        · exact (𝒜.noDeadEnd v).choose_spec }
  have hν_pos : ∀ v m (hv : 𝒜.isEve v) (hne : (ℓ v m.down).Nonempty),
      ν.nextMove v m =
        (exists_good_edge_for_chain hfd hv hne (hℓ_chain v m.down) (hℓ_sub v m.down)).choose := by
    intro v m hv hne
    dsimp only [ν]
    split_ifs with h
    · rfl
    · exact (h ⟨hv, hne⟩).elim
  have hμ_pos : ∀ i e
      (h : (ℓ (𝒜.src e) i).Nonempty ∧ imgChain (𝒜.src e) i (𝒜.color e) ⊆ 𝒲 (𝒜.tgt e)),
      μ i e = (exists_coinitial_chain hK_pos (h.1.image _) (himg_chain (𝒜.src e) i (𝒜.color e))
        (h.2.trans (hℓ_cover (𝒜.tgt e)))).choose := by
    intro i e h
    dsimp only [μ]
    split_ifs
    rfl
  refine ⟨ℳ, ν, isWinning_iff_consistent.2 fun π hπ ↦ ?_, ?_⟩
  · rw [mem_iff_forall_leftQuotient_ne_bot hW]
    have hinv : ∀ k : ℕ,
        ∃ L ∈ ℓ (𝒜.playVertex v₀ π k) (ℳ.updateStar (π.take k)).down,
          L ≤ leftQuotient W ((π.map 𝒜.color).take k) := by
      intro k
      induction k with
      | zero =>
        rw [Arena.playVertex_zero, ωSequence.take_zero, Memory.updateStar_nil,
          ωSequence.take_zero, leftQuotient_nil]
        exact ⟨W, hi₀, le_rfl⟩
      | succ k ih =>
        obtain ⟨L, hL_mem, hL_le⟩ := ih
        set e := π k
        set vk := 𝒜.playVertex v₀ π k
        set ik := (ℳ.updateStar (π.take k)).down
        have hsrc : 𝒜.src e = vk := Arena.src_eq_playVertex hπ.isPlayFrom k
        have hne_chain : (ℓ vk ik).Nonempty := ⟨L, hL_mem⟩
        have hgood : imgChain vk ik (𝒜.color e) ⊆ 𝒲 (𝒜.tgt e) := by
          rintro _ ⟨L', hL', rfl⟩
          by_cases heve : 𝒜.isEve vk
          · have hek : e = ν.nextMove vk (ℳ.updateStar (π.take k)) := by
              have hk := hπ.step_eve k (hsrc.symm ▸ heve)
              rw [MemoryStrategy.toEveStrategy_next, hsrc] at hk
              exact hk
            have hek' : e = (exists_good_edge_for_chain hfd heve hne_chain
                (hℓ_chain vk ik) (hℓ_sub vk ik)).choose := by
              rw [hek, hν_pos vk (ℳ.updateStar (π.take k)) heve hne_chain]
            have hspec := (exists_good_edge_for_chain hfd heve hne_chain
              (hℓ_chain vk ik) (hℓ_sub vk ik)).choose_spec.2
            rw [← hek'] at hspec
            exact hspec L' hL'
          · have hL'_win := hℓ_sub vk ik L' hL'
            have hspec := eveWins_step_adam heve hL'_win.2 hsrc
            exact ⟨stepQuotient_mem_residuals hL'_win.1 (𝒜.color e) hspec.1, hspec.2⟩
        have hcond : (ℓ (𝒜.src e) ik).Nonempty ∧
            imgChain (𝒜.src e) ik (𝒜.color e) ⊆ 𝒲 (𝒜.tgt e) :=
          hsrc.symm ▸ ⟨hne_chain, hgood⟩
        have hupd : (ℳ.updateStar (π.take (k + 1))).down =
            (exists_coinitial_chain hK_pos (hcond.1.image _)
              (himg_chain (𝒜.src e) ik (𝒜.color e))
              (hcond.2.trans (hℓ_cover (𝒜.tgt e)))).choose := by
          rw [← ωSequence.concat_take_get, Memory.updateStar_concat]
          exact hμ_pos ik e hcond
        have hcoinit := (exists_coinitial_chain hK_pos (hcond.1.image _)
          (himg_chain (𝒜.src e) ik (𝒜.color e))
          (hcond.2.trans (hℓ_cover (𝒜.tgt e)))).choose_spec
        have hLstep_mem : stepQuotient L (𝒜.color e) ∈ imgChain (𝒜.src e) ik (𝒜.color e) :=
          ⟨L, hsrc.symm ▸ hL_mem, rfl⟩
        obtain ⟨L', hL'_mem, hL'_le⟩ := hcoinit _ hLstep_mem
        rw [Arena.playVertex_succ, hupd]
        refine ⟨L', hL'_mem, ?_⟩
        calc
          L' ≤ stepQuotient L (𝒜.color e) := hL'_le
          _ ≤ stepQuotient (leftQuotient W ((π.map 𝒜.color).take k)) (𝒜.color e) :=
            stepQuotient_mono hL_le (𝒜.color e)
          _ = leftQuotient W ((π.map 𝒜.color).take (k + 1)) := by
            rw [stepQuotient_leftQuotient]
            have hcol : 𝒜.color e = (π.map 𝒜.color) k := rfl
            rw [hcol, ωSequence.concat_take_get]
    intro k
    obtain ⟨L, hL_mem, hL_le⟩ := hinv k
    intro hbot
    exact ne_bot_of_mem_residuals (hℓ_sub _ _ L hL_mem).1 (le_bot_iff.1 (hbot ▸ hL_le))
  · rw [← hK]
    have hcard : ENat.card (ULift.{u} (Fin K)) = K := by
      rw [ENat.card_congr Equiv.ulift]
      simp
    exact le_of_eq hcard

/-- Consequence of Lemma 5 (`main.tex:462`): for every safety objective `W`,
`memFD(W) ≤ posetWidth (residuals W)`. -/
theorem memFD_le_posetWidth {A : Type u} {W : ωLanguage A} (hW : W.IsSafety) :
    memFD.{u, v} W ≤ posetWidth (residuals W) := by
  rw [memFD_le_iff]
  intro 𝒜 hfd v₀ hwin
  obtain ⟨ℳ, ν, hν, hcard⟩ := upper_bound_tight_finite_degree hW 𝒜 hfd v₀ hwin
  exact (gameMem_le_of_memory ℳ ν hν).trans hcard

end Papers.arxiv_2212_12024
