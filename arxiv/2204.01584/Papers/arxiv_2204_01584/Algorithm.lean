module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumukha Udupa, Abhishek N. Kulkarni, Shuo
   Han, Nandi O. Leslie, Charles A. Kamhoua, Jie Fu, "Synthesizing Attack-Aware Control and
   Active Sensing Strategies under Reactive Sensor Attacks", arXiv:2204.01584 (v2),
   https://arxiv.org/abs/2204.01584, DOI: https://doi.org/10.1109/LCSYS.2022.3187313. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01584.Defs

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Qualitative Determinacy, Algorithm 1, and Complexity Analysis

Formalization of Section III (perfect-observation qualitative determinacy, Algorithm 1,
Knaster–Tarski greatest fixed-point characterization, and state-space complexity) of
*Synthesizing Attack-Aware Control and Active Sensing Strategies under Reactive Sensor Attacks*
(`arXiv:2204.01584v2`). Strategy synthesis (Theorem 2) and soundness/completeness (Lemma 2) are
proved in `Papers.«arxiv-2204.01584».AlgCorrectness`.

## Main declarations

- `Papers.«arxiv-2204.01584».StochasticSensorGame.perfOuterGfp_eq_perfP1ASW`,
  `Papers.«arxiv-2204.01584».StochasticSensorGame.compl_perfOuterGfp_eq_perfP2PosWin`:
  qualitative determinacy for the augmented game under two-sided perfect observations.
- `Papers.«arxiv-2204.01584».StochasticSensorGame.allowState`, `beliefClass`, `allowBelief`,
  `prog1`, `prog2`, `progN`, `innerLfp`, `outerIter`, `algOutput`: Algorithm 1 operators and
  fixed points (`\label{alg:posg-reachability}`).
- `Papers.«arxiv-2204.01584».StochasticSensorGame.subset_algOutput_of_subset_innerLfp`:
  Knaster–Tarski greatest fixed-point characterization of `algOutput`.
- `Papers.«arxiv-2204.01584».StochasticSensorGame.card_augState_eq`: exact cardinality formula
  for `AugState G` (Section III, Complexity analysis).

## Source correspondence

Corresponds to `main_lcss_2022_revision.tex` (`arXiv:2204.01584v2`):
- Section III, Step 1: `perfOuterGfp`, `perfOuterGfp_eq_perfP1ASW`,
  `compl_perfOuterGfp_eq_perfP2PosWin`.
- Section III, Algorithm 1 (`\label{alg:posg-reachability}`):
  `allowState`, `beliefClass`, `allowBelief`, `prog1`, `prog2`, `progN`, `innerStep`, `innerIter`,
  `innerLfp`, `initSafeSet`, `outerIter`, `algOutput`.
- Section III, Complexity analysis: `card_augState_eq`.

See `README.md#formalization-notes` for belief-class consistency (`s ∈ B` in `prog1`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2204_01584

/-! ### Finite-Lattice, PMF, and Trajectory Helpers -/

section Helpers

/-- Minimum positive value of `f : α → ℝ≥0∞` on a finite type, capped at `1`. -/
def minPosVal {α : Type*} [Fintype α] (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  by classical exact min 1 (Finset.univ.inf fun x ↦ if f x = 0 then (1 : ℝ≥0∞) else f x)

lemma minPosVal_le_one {α : Type*} [Fintype α] (f : α → ℝ≥0∞) :
    minPosVal f ≤ 1 :=
  min_le_left _ _

lemma minPosVal_pos {α : Type*} [Fintype α] (f : α → ℝ≥0∞) :
    0 < minPosVal f := by
  classical
  refine lt_min zero_lt_one ?_
  refine Finset.inf_induction (s := Finset.univ) (p := fun v : ℝ≥0∞ ↦ 0 < v)
    ENNReal.zero_lt_top (fun _ ha _ hb ↦ lt_min ha hb) fun x _ ↦ ?_
  by_cases hx : f x = 0
  · simp [hx]
  · simp [hx, pos_iff_ne_zero.2 hx]

lemma minPosVal_le_of_ne_zero {α : Type*} [Fintype α] (f : α → ℝ≥0∞)
    {x : α} (hx : f x ≠ 0) :
    minPosVal f ≤ f x := by
  classical
  refine (min_le_right _ _).trans ?_
  simpa [hx] using Finset.inf_le (f := fun y ↦ if f y = 0 then (1 : ℝ≥0∞) else f y)
    (Finset.mem_univ x)

/-- Uniform `PMF` over a nonempty finset `s`. -/
def uniformFinsetPMF {α : Type*} (s : Finset α) (hs : s.Nonempty) : PMF α :=
  by classical
  exact PMF.ofFinset (fun a ↦ if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s
    (by
      have hcard0 : (s.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hs.card_pos.ne'
      have hcardTop : (s.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top s.card
      calc
        ∑ a ∈ s, (if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0)
            = ∑ _a ∈ s, (s.card : ℝ≥0∞)⁻¹ :=
              Finset.sum_congr rfl fun _ ha ↦ ite_eq_left ha
        _ = (s.card : ℝ≥0∞) * (s.card : ℝ≥0∞)⁻¹ := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := ENNReal.mul_inv_cancel hcard0 hcardTop)
    (fun _ ha ↦ ite_eq_right ha)

/-- Support of `uniformFinsetPMF s hs` equals `(s : Set α)`. -/
@[simp]
lemma support_uniformFinsetPMF {α : Type*} (s : Finset α) (hs : s.Nonempty) :
    (uniformFinsetPMF s hs).support = (s : Set α) := by
  classical
  ext a
  simp only [uniformFinsetPMF, PMF.mem_support_ofFinset_iff, Finset.mem_coe, and_iff_left_iff_imp]
  intro ha
  rw [ite_eq_left ha]
  exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top s.card)

lemma pmf_le_map_apply {α β : Type*} (d : PMF α) (f : α → β) (x : α) :
    d x ≤ (d.map f) (f x) := by
  classical
  rw [PMF.map_apply]
  simpa using le_tsum (fun a ↦ if f x = f a then d a else 0) x

private lemma pmf_map_pure {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) :=
  PMF.pure_bind a (PMF.pure ∘ f)

/-- One-step hitting bound for a `PMF`-weighted average when one outcome `y₀` satisfies
`g y₀ ≤ 1 - c` with probability at least `η`. -/
lemma sum_pmf_mul_le_one_sub {α : Type*} [Fintype α]
    (d : PMF α) (g : α → ℝ≥0∞) (hg : ∀ y, g y ≤ 1)
    {y₀ : α} {η c : ℝ≥0∞} (hη : η ≤ d y₀) (hc : c ≤ 1) (hgy₀ : g y₀ ≤ 1 - c) :
    ∑ y : α, d y * g y ≤ 1 - η * c := by
  classical
  have hd_top : d y₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (d.coe_le_one y₀)
  have hsplit := (Finset.add_sum_erase Finset.univ (fun y ↦ d y * g y) (Finset.mem_univ y₀)).symm
  rw [hsplit]
  have h1 : d y₀ * g y₀ ≤ d y₀ * (1 - c) := by gcongr
  have h2 : ∑ y ∈ Finset.univ.erase y₀, d y * g y ≤ ∑ y ∈ Finset.univ.erase y₀, d y :=
    Finset.sum_le_sum fun y _ ↦ mul_le_of_le_one_right bot_le (hg y)
  have h3 : d y₀ * (1 - c) = d y₀ - d y₀ * c := by
    rw [ENNReal.mul_sub (fun _ _ ↦ hd_top), mul_one]
  have h4 : d y₀ * c ≤ d y₀ := mul_le_of_le_one_right bot_le hc
  have hc_top : d y₀ * c ≠ ⊤ := ne_top_of_le_ne_top hd_top h4
  calc
    d y₀ * g y₀ + ∑ y ∈ Finset.univ.erase y₀, d y * g y
        ≤ (d y₀ - d y₀ * c) + ∑ y ∈ Finset.univ.erase y₀, d y := by
          rw [← h3]; exact add_le_add h1 h2
    _ = (d y₀ + ∑ y ∈ Finset.univ.erase y₀, d y) - d y₀ * c := by
          rw [← ENNReal.add_sub_cancel_right hc_top
            (a := (d y₀ - d y₀ * c) + ∑ y ∈ Finset.univ.erase y₀, d y),
            add_right_comm, tsub_add_cancel_of_le h4]
    _ = 1 - d y₀ * c := by
          rw [Finset.add_sum_erase Finset.univ (fun y ↦ d y) (Finset.mem_univ y₀), sum_pmf_eq_one]
    _ ≤ 1 - η * c := tsub_le_tsub_left (by gcongr) 1

private lemma finset_iter_mono_of_subset {α : Type*}
    {f : ℕ → Finset α} {step : Finset α → Finset α}
    (hrec : ∀ k, f (k + 1) = step (f k)) (hsub : ∀ R, R ⊆ step R) :
    Monotone f := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [hrec k]
  exact hsub (f k)

private lemma finset_iter_const_of_eq {α : Type*}
    {f : ℕ → Finset α} {step : Finset α → Finset α}
    (hrec : ∀ k, f (k + 1) = step (f k)) {k : ℕ} (heq : f (k + 1) = f k) :
    ∀ m ≥ k, f m = f k := by
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, hrec, ih (Nat.le_add_right k d), ← hrec, heq]

private lemma finset_iter_fixpoint_of_subset {α : Type*} [Fintype α]
    {f : ℕ → Finset α} {step : Finset α → Finset α}
    (hrec : ∀ k, f (k + 1) = step (f k)) (hsub : ∀ R, R ⊆ step R) :
    step (f (Fintype.card α)) = f (Fintype.card α) := by
  set n := Fintype.card α
  rw [← hrec n]
  by_contra hne
  have hstep_ne : ∀ k ≤ n, f (k + 1) ≠ f k := fun k hk heq ↦
    hne ((finset_iter_const_of_eq hrec heq (n + 1) (hk.trans (Nat.le_succ n))).trans
      (finset_iter_const_of_eq hrec heq n hk).symm)
  have hcard : ∀ k ≤ n + 1, k ≤ (f k).card := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hkn : k ≤ n := Nat.le_of_succ_le_succ hk
      have hlt : (f k).card < (f (k + 1)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨by rw [hrec k]; exact hsub (f k), (hstep_ne k hkn).symm⟩)
      have := ih (hkn.trans (Nat.le_succ n))
      omega
  have hbound : n + 1 ≤ (f (n + 1)).card := hcard (n + 1) le_rfl
  have hmax : (f (n + 1)).card ≤ n := Finset.card_le_univ (f (n + 1))
  omega

private lemma finset_iter_anti_of_mono {α : Type*}
    {f : ℕ → Finset α} {step : Finset α → Finset α}
    (hrec : ∀ j, f (j + 1) = step (f j)) (hmono : Monotone step) (h0 : step (f 0) ⊆ f 0) :
    Antitone f := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  induction j with
  | zero => rw [hrec 0]; exact h0
  | succ j ih =>
    rw [hrec (j + 1), hrec j]
    exact hmono (by rw [← hrec j]; exact ih)

private lemma finset_iter_fixpoint_of_anti {α : Type*} [Fintype α]
    {f : ℕ → Finset α} {step : Finset α → Finset α}
    (hrec : ∀ j, f (j + 1) = step (f j)) (hmono : Monotone step) (h0 : step (f 0) ⊆ f 0) :
    step (f (Fintype.card α)) = f (Fintype.card α) := by
  set n := Fintype.card α
  have hanti : Antitone f := finset_iter_anti_of_mono hrec hmono h0
  rw [← hrec n]
  by_contra hne
  have hstep_ne : ∀ j ≤ n, f (j + 1) ≠ f j := fun j hj heq ↦
    hne ((finset_iter_const_of_eq hrec heq (n + 1) (hj.trans (Nat.le_succ n))).trans
      (finset_iter_const_of_eq hrec heq n hj).symm)
  have hcard : ∀ j ≤ n + 1, (f j).card + j ≤ (f 0).card := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjn : j ≤ n := Nat.le_of_succ_le_succ hj
      have hlt : (f (j + 1)).card < (f j).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨hanti (Nat.le_succ j), hstep_ne j hjn⟩)
      have := ih (hjn.trans (Nat.le_succ n))
      omega
  have hbound : (f (n + 1)).card + (n + 1) ≤ (f 0).card := hcard (n + 1) le_rfl
  have hmax : (f 0).card ≤ n := Finset.card_le_univ (f 0)
  omega

/-- Every element in `f K \ f 0` has an entry step `k < K` with `q ∉ f k` and `q ∈ f (k + 1)`. -/
lemma exists_min_iter {α : Type*} (f : ℕ → Finset α) {q : α} :
    ∀ K : ℕ, q ∈ f K → q ∉ f 0 → ∃ k < K, q ∉ f k ∧ q ∈ f (k + 1)
  | 0, hK, h0 => absurd hK h0
  | K + 1, hK1, h0 => by
      by_cases hK : q ∈ f K
      · obtain ⟨k, hk, h1, h2⟩ := exists_min_iter f K hK h0
        exact ⟨k, hk.trans (Nat.lt_succ_self K), h1, h2⟩
      · exact ⟨K, Nat.lt_succ_self K, hK, hK1⟩

private lemma unique_mono_jump {α : Type*} {f : ℕ → Finset α} (hmono : Monotone f)
    {q : α} {k₁ k₂ : ℕ} (h1 : q ∉ f k₁ ∧ q ∈ f (k₁ + 1)) (h2 : q ∉ f k₂ ∧ q ∈ f (k₂ + 1)) :
    k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd (hmono hlt h1.2) h2.1
  · rfl
  · exact absurd (hmono hgt h2.2) h1.1

private lemma unique_anti_drop {α : Type*} {f : ℕ → Finset α} (hanti : Antitone f)
    {q : α} {m₁ m₂ : ℕ} (h1 : q ∈ f m₁ ∧ q ∉ f (m₁ + 1)) (h2 : q ∈ f m₂ ∧ q ∉ f (m₂ + 1)) :
    m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact absurd (hanti hlt h2.1) h1.2
  · rfl
  · exact absurd (hanti hgt h1.1) h2.2

/-- One-step split of `avoidFrom 0 T`. -/
lemma avoidFrom_zero_eq_inter {Q : Type*} (T : Set Q) :
    avoidFrom 0 T = {τ | τ 0 ∉ T} ∩ avoidFrom 1 T := by
  ext τ
  simp only [avoidFrom_def, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨h 0 le_rfl, fun t _ ↦ h t (Nat.zero_le t)⟩
  · rintro ⟨h0, h1⟩ t _
    cases t with
    | zero => exact h0
    | succ t => exact h1 (t + 1) (Nat.succ_le_succ (Nat.zero_le t))

end Helpers

namespace StochasticSensorGame

section BasicAugHelpers

variable {S A Γ : Type*} (G : StochasticSensorGame S A Γ)

lemma augStepPMFWith_q1 [Fintype S] [DecidableEq S]
    (natPMF : S → Finset S → A → G.SenseAct → PMF (AugState G))
    (π₁ : G.AugP1Strategy) (π₂ : G.AugP2Strategy)
    (n : ℕ) (h : (i : Iic n) → AugState G) {s : S} {B : Finset S}
    (hh : h ⟨n, mem_Iic.2 le_rfl⟩ = .q1 s B) :
    G.augStepPMFWith natPMF π₁ π₂ n h =
      (π₁ n h).map fun act₁ ↦ .qN s (G.postBelief B act₁.1) act₁.1 act₁.2 := by
  change ((match h ⟨n, mem_Iic.2 le_rfl⟩ with
    | .q1 s B => (π₁ n h).map fun act₁ ↦ .qN s (G.postBelief B act₁.1) act₁.1 act₁.2
    | .qN s B' a σ => natPMF s B' a σ
    | .q2 s' B' σ => (π₂ n h).map fun β ↦ .q1 s' (B' ∩ G.obs s' σ.1 β.1)
    | .qF => PMF.pure .qF) : PMF (AugState G)) = _
  rw [hh]

lemma augStepPMFWith_qN [Fintype S] [DecidableEq S]
    (natPMF : S → Finset S → A → G.SenseAct → PMF (AugState G))
    (π₁ : G.AugP1Strategy) (π₂ : G.AugP2Strategy)
    (n : ℕ) (h : (i : Iic n) → AugState G) {s : S} {B' : Finset S} {a : A} {σ : G.SenseAct}
    (hh : h ⟨n, mem_Iic.2 le_rfl⟩ = .qN s B' a σ) :
    G.augStepPMFWith natPMF π₁ π₂ n h = natPMF s B' a σ := by
  change ((match h ⟨n, mem_Iic.2 le_rfl⟩ with
    | .q1 s B => (π₁ n h).map fun act₁ ↦ .qN s (G.postBelief B act₁.1) act₁.1 act₁.2
    | .qN s B' a σ => natPMF s B' a σ
    | .q2 s' B' σ => (π₂ n h).map fun β ↦ .q1 s' (B' ∩ G.obs s' σ.1 β.1)
    | .qF => PMF.pure .qF) : PMF (AugState G)) = _
  rw [hh]

lemma augStepPMFWith_q2 [Fintype S] [DecidableEq S]
    (natPMF : S → Finset S → A → G.SenseAct → PMF (AugState G))
    (π₁ : G.AugP1Strategy) (π₂ : G.AugP2Strategy)
    (n : ℕ) (h : (i : Iic n) → AugState G) {s' : S} {B' : Finset S} {σ : G.SenseAct}
    (hh : h ⟨n, mem_Iic.2 le_rfl⟩ = .q2 s' B' σ) :
    G.augStepPMFWith natPMF π₁ π₂ n h =
      (π₂ n h).map fun β ↦ .q1 s' (B' ∩ G.obs s' σ.1 β.1) := by
  change ((match h ⟨n, mem_Iic.2 le_rfl⟩ with
    | .q1 s B => (π₁ n h).map fun act₁ ↦ .qN s (G.postBelief B act₁.1) act₁.1 act₁.2
    | .qN s B' a σ => natPMF s B' a σ
    | .q2 s' B' σ => (π₂ n h).map fun β ↦ .q1 s' (B' ∩ G.obs s' σ.1 β.1)
    | .qF => PMF.pure .qF) : PMF (AugState G)) = _
  rw [hh]

lemma augStepPMFWith_qF [Fintype S] [DecidableEq S]
    (natPMF : S → Finset S → A → G.SenseAct → PMF (AugState G))
    (π₁ : G.AugP1Strategy) (π₂ : G.AugP2Strategy)
    (n : ℕ) (h : (i : Iic n) → AugState G)
    (hh : h ⟨n, mem_Iic.2 le_rfl⟩ = .qF) :
    G.augStepPMFWith natPMF π₁ π₂ n h = PMF.pure .qF := by
  change ((match h ⟨n, mem_Iic.2 le_rfl⟩ with
    | .q1 s B => (π₁ n h).map fun act₁ ↦ .qN s (G.postBelief B act₁.1) act₁.1 act₁.2
    | .qN s B' a σ => natPMF s B' a σ
    | .q2 s' B' σ => (π₂ n h).map fun β ↦ .q1 s' (B' ∩ G.obs s' σ.1 β.1)
    | .qF => PMF.pure .qF) : PMF (AugState G)) = _
  rw [hh]

lemma augStepPMF_q1 [Fintype S] [DecidableEq S]
    (π₁ : G.AugP1Strategy) (π₂ : G.AugP2Strategy)
    (n : ℕ) (h : (i : Iic n) → AugState G) {s : S} {B : Finset S}
    (hh : h ⟨n, mem_Iic.2 le_rfl⟩ = .q1 s B) :
    G.augStepPMF π₁ π₂ n h =
      (π₁ n h).map fun act₁ ↦ .qN s (G.postBelief B act₁.1) act₁.1 act₁.2 :=
  G.augStepPMFWith_q1 G.naturePMF π₁ π₂ n h hh

lemma augStepPMF_qN [Fintype S] [DecidableEq S]
    (π₁ : G.AugP1Strategy) (π₂ : G.AugP2Strategy)
    (n : ℕ) (h : (i : Iic n) → AugState G) {s : S} {B' : Finset S} {a : A} {σ : G.SenseAct}
    (hh : h ⟨n, mem_Iic.2 le_rfl⟩ = .qN s B' a σ) :
    G.augStepPMF π₁ π₂ n h = G.naturePMF s B' a σ :=
  G.augStepPMFWith_qN G.naturePMF π₁ π₂ n h hh

lemma augStepPMF_q2 [Fintype S] [DecidableEq S]
    (π₁ : G.AugP1Strategy) (π₂ : G.AugP2Strategy)
    (n : ℕ) (h : (i : Iic n) → AugState G) {s' : S} {B' : Finset S} {σ : G.SenseAct}
    (hh : h ⟨n, mem_Iic.2 le_rfl⟩ = .q2 s' B' σ) :
    G.augStepPMF π₁ π₂ n h = (π₂ n h).map fun β ↦ .q1 s' (B' ∩ G.obs s' σ.1 β.1) :=
  G.augStepPMFWith_q2 G.naturePMF π₁ π₂ n h hh

lemma augStepPMF_qF [Fintype S] [DecidableEq S]
    (π₁ : G.AugP1Strategy) (π₂ : G.AugP2Strategy)
    (n : ℕ) (h : (i : Iic n) → AugState G)
    (hh : h ⟨n, mem_Iic.2 le_rfl⟩ = .qF) :
    G.augStepPMF π₁ π₂ n h = PMF.pure .qF :=
  G.augStepPMFWith_qF G.naturePMF π₁ π₂ n h hh

lemma augPlayMeasureWith_eq_traj [Fintype S] [DecidableEq S] [Fintype A]
    (natPMF : S → Finset S → A → G.SenseAct → PMF (AugState G))
    (q : AugState G) (π₁ : G.AugP1Strategy) (π₂ : G.AugP2Strategy) :
    G.augPlayMeasureWith natPMF q π₁ π₂ =
      Kernel.traj (X := fun _ ↦ AugState G)
        (fun n ↦ Kernel.ofPMF (G.augStepPMFWith natPMF π₁ π₂ n)) 0
        ((MeasurableEquiv.piUnique fun _ : Iic 0 ↦ AugState G).symm q) :=
  trajMeasure_dirac_eq_traj (X := fun _ ↦ AugState G) q
    (fun n ↦ Kernel.ofPMF (G.augStepPMFWith natPMF π₁ π₂ n))

lemma augPlayMeasure_eq_traj [Fintype S] [DecidableEq S] [Fintype A]
    (q : AugState G) (π₁ : G.AugP1Strategy) (π₂ : G.AugP2Strategy) :
    G.augPlayMeasure q π₁ π₂ =
      Kernel.traj (X := fun _ ↦ AugState G)
        (fun n ↦ Kernel.ofPMF (G.augStepPMF π₁ π₂ n)) 0
        ((MeasurableEquiv.piUnique fun _ : Iic 0 ↦ AugState G).symm q) :=
  G.augPlayMeasureWith_eq_traj G.naturePMF q π₁ π₂

lemma augPlayMeasureWith_augReachEvent_eq_one_iff [Fintype S] [DecidableEq S]
    [Fintype A]
    (natPMF : S → Finset S → A → G.SenseAct → PMF (AugState G))
    (q : AugState G) (π₁ : G.AugP1Strategy) (π₂ : G.AugP2Strategy) :
    G.augPlayMeasureWith natPMF q π₁ π₂ G.augReachEvent = 1 ↔
      G.augPlayMeasureWith natPMF q π₁ π₂ (avoidFrom 0 {.qF}) = 0 := by
  have hEq : G.augReachEvent = {τ : ℕ → AugState G | ∃ t, τ t ∈ ({.qF} : Set (AugState G))} :=
    rfl
  rw [hEq]
  exact prob_reach_eq_one_iff_avoidFrom_eq_zero (G.augPlayMeasureWith natPMF q π₁ π₂) {.qF}

lemma augPlayMeasure_augReachEvent_eq_one_iff [Fintype S] [DecidableEq S]
    [Fintype A]
    (q : AugState G) (π₁ : G.AugP1Strategy) (π₂ : G.AugP2Strategy) :
    G.augPlayMeasure q π₁ π₂ G.augReachEvent = 1 ↔
      G.augPlayMeasure q π₁ π₂ (avoidFrom 0 {.qF}) = 0 :=
  G.augPlayMeasureWith_augReachEvent_eq_one_iff G.naturePMF q π₁ π₂

lemma naturePMF_apply_q2_eq_zero_of_ne [DecidableEq S]
    (s s' : S) (B' B'' : Finset S) (a : A) (σ σ' : G.SenseAct)
    (hne : B'' ≠ B' ∨ σ' ≠ σ) :
    G.naturePMF s B' a σ (.q2 s' B'' σ') = 0 := by
  have hdef : G.naturePMF s B' a σ =
      ((G.P s a).map fun u ↦ if u ∈ G.goal then .qF else .q2 u B' σ) := rfl
  rw [hdef, PMF.map_apply, tsum_eq_zero_iff]
  intro u
  by_cases hu : u ∈ G.goal
  · simp [hu]
  · have hq : AugState.q2 s' B'' σ' ≠ AugState.q2 u B' σ := by
      intro heq
      rcases hne with hB | hσ
      · exact hB (AugState.q2.inj heq).2.1
      · exact hσ (AugState.q2.inj heq).2.2
    simp [hu, hq]

/-- Minimum positive Nature transition probability in `𝒢`, capped at `1`. -/
def natureMinProb [Fintype S] [DecidableEq S] [Fintype A] : ℝ≥0∞ :=
  minPosVal fun p : AugState G × AugState G ↦
    match p.1 with
    | .qN s B' a σ => G.naturePMF s B' a σ p.2
    | _ => 0

lemma natureMinProb_pos [Fintype S] [DecidableEq S] [Fintype A] :
    0 < G.natureMinProb :=
  minPosVal_pos _

lemma natureMinProb_le_one [Fintype S] [DecidableEq S] [Fintype A] :
    G.natureMinProb ≤ 1 :=
  minPosVal_le_one _

lemma natureMinProb_le [Fintype S] [DecidableEq S] [Fintype A]
    (s : S) (B' : Finset S) (a : A) (σ : G.SenseAct) {q' : AugState G}
    (hq' : G.naturePMF s B' a σ q' ≠ 0) :
    G.natureMinProb ≤ G.naturePMF s B' a σ q' :=
  minPosVal_le_of_ne_zero _ (x := (AugState.qN s B' a σ, q')) hq'

/-- Generic rank-progress almost-sure reachability lemma in `𝒢`: if `R 0 = {q_F} ⊆ ... ⊆ R K` is
invariant at `R K` under `(π₁, π₂)` and every state in `R (k + 1) \ R k` either steps into `R k`
with probability at least `η > 0` or transitions exclusively into `R k`, then `q_F` is reached
almost surely from every `q₀ ∈ R K`. -/
lemma aug_asw_of_rank_progress [Fintype S] [DecidableEq S] [Fintype A]
    (π₁ : G.AugP1Strategy) (π₂ : G.AugP2Strategy)
    (R : ℕ → Finset (AugState G)) (K : ℕ)
    (hR0 : R 0 = {.qF}) (hRmono : Monotone R)
    (hinv : ∀ n : ℕ, ∀ (h : (i : Iic n) → AugState G),
      h ⟨n, mem_Iic.2 le_rfl⟩ ∈ R K → ∀ y, G.augStepPMF π₁ π₂ n h y ≠ 0 → y ∈ R K)
    {η : ℝ≥0∞} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hprog : ∀ k < K, ∀ n : ℕ, ∀ (h : (i : Iic n) → AugState G),
      h ⟨n, mem_Iic.2 le_rfl⟩ ∈ R (k + 1) → h ⟨n, mem_Iic.2 le_rfl⟩ ∉ R k →
      (∃ y₀ ∈ R k, η ≤ G.augStepPMF π₁ π₂ n h y₀) ∨
      (∀ y, G.augStepPMF π₁ π₂ n h y ≠ 0 → y ∈ R k))
    {q₀ : AugState G} (hq₀ : q₀ ∈ R K) :
    G.augPlayMeasure q₀ π₁ π₂ G.augReachEvent = 1 := by
  rw [G.augPlayMeasure_augReachEvent_eq_one_iff, G.augPlayMeasure_eq_traj]
  have hhit : ∀ k ≤ K, ∀ n : ℕ, ∀ (h : (i : Iic n) → AugState G),
      h ⟨n, mem_Iic.2 le_rfl⟩ ∈ R k →
      Kernel.traj (X := fun _ ↦ AugState G)
        (fun m ↦ Kernel.ofPMF (G.augStepPMF π₁ π₂ m)) n h (avoidAfter n k {.qF}) ≤
        1 - η ^ k := by
    intro k
    induction k with
    | zero =>
      intro _ n h hh
      have hF : h ⟨n, mem_Iic.2 le_rfl⟩ ∈ ({.qF} : Set (AugState G)) := by
        simpa [hR0] using hh
      rw [traj_avoidAfter_of_mem _ n 0 h hF]
      exact bot_le
    | succ k ih =>
      intro hkK n h hh
      by_cases hprev : h ⟨n, mem_Iic.2 le_rfl⟩ ∈ R k
      · have hle1 : Kernel.traj (X := fun _ ↦ AugState G)
            (fun m ↦ Kernel.ofPMF (G.augStepPMF π₁ π₂ m)) n h (avoidAfter n (k + 1) {.qF}) ≤
            Kernel.traj (X := fun _ ↦ AugState G)
            (fun m ↦ Kernel.ofPMF (G.augStepPMF π₁ π₂ m)) n h (avoidAfter n k {.qF}) :=
          measure_mono (avoidAfter_antitone n ({AugState.qF} : Set (AugState G)) (Nat.le_succ k))
        have hpow : η ^ (k + 1) ≤ η ^ k := by
          rw [pow_succ]; exact mul_le_of_le_one_right bot_le hη1
        exact hle1.trans ((ih (Nat.le_of_succ_le hkK) n h hprev).trans (tsub_le_tsub_left hpow 1))
      · have hnotF : h ⟨n, mem_Iic.2 le_rfl⟩ ∉ ({.qF} : Set (AugState G)) := fun hF ↦
          hprev (by
            rw [Set.mem_singleton_iff.1 hF]
            exact hRmono (Nat.zero_le k) (hR0.symm ▸ Finset.mem_singleton_self _))
        rw [traj_avoidAfter_succ_of_notMem _ n k h hnotF]
        have hpow_le : η ^ k ≤ 1 := pow_le_one' hη1 k
        have hmul_pow : η * η ^ k = η ^ (k + 1) := by rw [pow_succ, mul_comm]
        rcases hprog k hkK n h hh hprev with ⟨y₀, hy₀R, hηy₀⟩ | hall
        · let g : AugState G → ℝ≥0∞ := fun y ↦
            Kernel.traj (X := fun _ ↦ AugState G)
              (fun m ↦ Kernel.ofPMF (G.augStepPMF π₁ π₂ m)) (n + 1) (extendHom n h y)
              (avoidAfter (n + 1) k {.qF})
          have hgy₀ : g y₀ ≤ 1 - η ^ k := ih (Nat.le_of_succ_le hkK) (n + 1) (extendHom n h y₀)
            (by rw [extendHom_last]; exact hy₀R)
          rw [← hmul_pow]
          exact sum_pmf_mul_le_one_sub (G.augStepPMF π₁ π₂ n h) g
            (fun _ ↦ prob_le_one) hηy₀ hpow_le hgy₀
        · have hpow : η ^ (k + 1) ≤ η ^ k := by
            rw [pow_succ]; exact mul_le_of_le_one_right bot_le hη1
          calc
            ∑ y : AugState G, G.augStepPMF π₁ π₂ n h y *
                Kernel.traj (X := fun _ ↦ AugState G)
                  (fun m ↦ Kernel.ofPMF (G.augStepPMF π₁ π₂ m)) (n + 1) (extendHom n h y)
                  (avoidAfter (n + 1) k {.qF})
                ≤ ∑ y : AugState G, G.augStepPMF π₁ π₂ n h y * (1 - η ^ k) := by
                  refine Finset.sum_le_sum fun y _ ↦ ?_
                  by_cases hy : G.augStepPMF π₁ π₂ n h y = 0
                  · simp [hy]
                  · have hih := ih (Nat.le_of_succ_le hkK) (n + 1) (extendHom n h y)
                      (by rw [extendHom_last]; exact hall y hy)
                    gcongr
            _ = 1 - η ^ k := by rw [← Finset.sum_mul, sum_pmf_eq_one, one_mul]
            _ ≤ 1 - η ^ (k + 1) := tsub_le_tsub_left hpow 1
  refine traj_avoidFrom_eq_zero_of_uniform_hit (G.augStepPMF π₁ π₂) {.qF} (R K : Set _) 0
    (fun n _ h hh y hy ↦ Finset.mem_coe.2 (hinv n h (Finset.mem_coe.1 hh) y hy))
    K (η ^ K) (pos_iff_ne_zero.2 (pow_ne_zero K hη0.ne')) ?_
    ((MeasurableEquiv.piUnique _).symm q₀) (by simpa using hq₀)
  intro n _ h hh
  exact hhit K le_rfl n h (Finset.mem_coe.1 hh)

end BasicAugHelpers

/-! ### Part 1: Perfect-Observation Winning Regions and Qualitative Determinacy -/

section PerfectObservation

variable {S A Γ : Type*} (G : StochasticSensorGame S A Γ)
variable [Fintype S] [DecidableEq S] [Fintype A]

/-- Perfect-observation P1 one-step progress predecessor `PerfProg₁(R)`. -/
def perfProg1 (R : Finset (AugState G)) : Finset (AugState G) :=
  by classical
  exact Finset.univ.filter fun q ↦
    match q with
    | .q1 s B => ∃ act₁ : G.P1Act, AugState.qN s (G.postBelief B act₁.1) act₁.1 act₁.2 ∈ R
    | _ => False

/-- P2 one-step progress predecessor `Prog₂(R)`. -/
def prog2 (R : Finset (AugState G)) : Finset (AugState G) :=
  by classical
  exact Finset.univ.filter fun q ↦
    match q with
    | .q2 s' B' σ => ∀ β : G.P2Act, AugState.q1 s' (B' ∩ G.obs s' σ.1 β.1) ∈ R
    | _ => False

/-- Nature one-step safe-progress predecessor `Prog_N(R, Y)`. -/
def progN (R Y : Finset (AugState G)) : Finset (AugState G) :=
  by classical
  exact Finset.univ.filter fun q ↦
    match q with
    | .qN s B' a σ =>
        (∃ q' ∈ R, G.naturePMF s B' a σ q' ≠ 0) ∧
        (∀ q', G.naturePMF s B' a σ q' ≠ 0 → q' ∈ Y)
    | _ => False

@[simp]
lemma mem_perfProg1_iff (R : Finset (AugState G)) (q : AugState G) :
    q ∈ G.perfProg1 R ↔
      match q with
      | .q1 s B => ∃ act₁ : G.P1Act, AugState.qN s (G.postBelief B act₁.1) act₁.1 act₁.2 ∈ R
      | _ => False := by
  classical simp [perfProg1]

@[simp]
lemma mem_prog2_iff (R : Finset (AugState G)) (q : AugState G) :
    q ∈ G.prog2 R ↔
      match q with
      | .q2 s' B' σ => ∀ β : G.P2Act, AugState.q1 s' (B' ∩ G.obs s' σ.1 β.1) ∈ R
      | _ => False := by
  classical simp [prog2]

@[simp]
lemma mem_progN_iff (R Y : Finset (AugState G)) (q : AugState G) :
    q ∈ G.progN R Y ↔
      match q with
      | .qN s B' a σ =>
          (∃ q' ∈ R, G.naturePMF s B' a σ q' ≠ 0) ∧
          (∀ q', G.naturePMF s B' a σ q' ≠ 0 → q' ∈ Y)
      | _ => False := by
  classical simp [progN]

/-- One inner step of the perfect-observation reachability attractor inside safe set `Y`. -/
def perfInnerStep (Y R : Finset (AugState G)) : Finset (AugState G) :=
  by classical exact R ∪ G.perfProg1 R ∪ G.prog2 R ∪ G.progN R Y

@[simp]
lemma mem_perfInnerStep_iff (Y R : Finset (AugState G)) (q : AugState G) :
    q ∈ G.perfInnerStep Y R ↔
      q ∈ R ∨ q ∈ G.perfProg1 R ∨ q ∈ G.prog2 R ∨ q ∈ G.progN R Y := by
  classical simp [perfInnerStep]

/-- Inner attractor iteration `R_k` for the perfect-observation game starting at `{q_F}`. -/
def perfInnerIter (Y : Finset (AugState G)) : ℕ → Finset (AugState G)
  | 0 => {.qF}
  | k + 1 => G.perfInnerStep Y (perfInnerIter Y k)

/-- Least fixed point of `perfInnerStep Y` above `{q_F}` (stabilized at `|Q ∪ {q_F}|`). -/
def perfInnerLfp (Y : Finset (AugState G)) : Finset (AugState G) :=
  G.perfInnerIter Y (Fintype.card (AugState G))

/-- Outer greatest-fixed-point iteration `Z_j` for the perfect-observation game. -/
def perfOuterIter : ℕ → Finset (AugState G)
  | 0 => Finset.univ
  | j + 1 => G.perfInnerLfp (perfOuterIter j)

/-- Greatest fixed point of `perfInnerLfp` (equals `Win₁^{=1}` under perfect observations). -/
def perfOuterGfp : Finset (AugState G) :=
  G.perfOuterIter (Fintype.card (AugState G))

lemma subset_perfInnerStep (Y R : Finset (AugState G)) :
    R ⊆ G.perfInnerStep Y R := fun _ hq ↦ (G.mem_perfInnerStep_iff Y R _).2 (Or.inl hq)

lemma perfInnerStep_mono {Y₁ Y₂ R₁ R₂ : Finset (AugState G)} (hY : Y₁ ⊆ Y₂) (hR : R₁ ⊆ R₂) :
    G.perfInnerStep Y₁ R₁ ⊆ G.perfInnerStep Y₂ R₂ := by
  intro q hq
  rw [mem_perfInnerStep_iff] at hq ⊢
  rcases hq with hq | hq | hq | hq
  · exact Or.inl (hR hq)
  · refine Or.inr (Or.inl ?_)
    rw [mem_perfProg1_iff] at hq ⊢
    cases q with
    | q1 s B => obtain ⟨act₁, hact⟩ := hq; exact ⟨act₁, hR hact⟩
    | _ => exact hq
  · refine Or.inr (Or.inr (Or.inl ?_))
    rw [mem_prog2_iff] at hq ⊢
    cases q with
    | q2 s' B' σ => exact fun β ↦ hR (hq β)
    | _ => exact hq
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [mem_progN_iff] at hq ⊢
    cases q with
    | qN s B' a σ =>
      obtain ⟨⟨q', hq'R, hpos⟩, hall⟩ := hq
      exact ⟨⟨q', hR hq'R, hpos⟩, fun u hu ↦ hY (hall u hu)⟩
    | _ => exact hq

lemma perfInnerIter_mono_step (Y : Finset (AugState G)) :
    Monotone (G.perfInnerIter Y) :=
  finset_iter_mono_of_subset (fun _ ↦ rfl) (G.subset_perfInnerStep Y)

lemma perfInnerIter_mono_set {Y₁ Y₂ : Finset (AugState G)} (hY : Y₁ ⊆ Y₂) (k : ℕ) :
    G.perfInnerIter Y₁ k ⊆ G.perfInnerIter Y₂ k := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact G.perfInnerStep_mono hY ih

lemma perfInnerLfp_mono : Monotone G.perfInnerLfp :=
  fun _ _ hY ↦ G.perfInnerIter_mono_set hY _

lemma perfInnerStep_perfInnerLfp (Y : Finset (AugState G)) :
    G.perfInnerStep Y (G.perfInnerLfp Y) = G.perfInnerLfp Y :=
  finset_iter_fixpoint_of_subset (fun _ ↦ rfl) (G.subset_perfInnerStep Y)

lemma qF_mem_perfInnerIter (Y : Finset (AugState G)) (k : ℕ) :
    AugState.qF ∈ G.perfInnerIter Y k :=
  G.perfInnerIter_mono_step Y (Nat.zero_le k) (Finset.mem_singleton_self _)

lemma qF_mem_perfInnerLfp (Y : Finset (AugState G)) :
    AugState.qF ∈ G.perfInnerLfp Y :=
  G.qF_mem_perfInnerIter Y _

lemma perfOuterIter_anti : Antitone G.perfOuterIter :=
  finset_iter_anti_of_mono (fun _ ↦ rfl) G.perfInnerLfp_mono (Finset.subset_univ _)

lemma perfInnerLfp_perfOuterGfp :
    G.perfInnerLfp G.perfOuterGfp = G.perfOuterGfp :=
  finset_iter_fixpoint_of_anti (fun _ ↦ rfl) G.perfInnerLfp_mono (Finset.subset_univ _)

lemma qF_mem_perfOuterIter (j : ℕ) : AugState.qF ∈ G.perfOuterIter j := by
  cases j with
  | zero => exact Finset.mem_univ _
  | succ j => exact G.qF_mem_perfInnerLfp _

lemma qF_mem_perfOuterGfp : AugState.qF ∈ G.perfOuterGfp :=
  G.qF_mem_perfOuterIter _

/-- Soundness direction of qualitative determinacy: every state in `perfOuterGfp` is almost-sure
winning for P1 under perfect observations. -/
theorem perfOuterGfp_subset_perfP1ASW [Nonempty A] :
    (G.perfOuterGfp : Set (AugState G)) ⊆ G.perfP1ASW := by
  set Y : Finset (AugState G) := G.perfOuterGfp
  set K : ℕ := Fintype.card (AugState G)
  set R : ℕ → Finset (AugState G) := G.perfInnerIter Y
  have hRK : R K = Y := G.perfInnerLfp_perfOuterGfp
  have hRmono : Monotone R := G.perfInnerIter_mono_step Y
  have hjump1 : ∀ s B k, AugState.q1 s B ∉ R k → AugState.q1 s B ∈ R (k + 1) →
      ∃ act₁ : G.P1Act, AugState.qN s (G.postBelief B act₁.1) act₁.1 act₁.2 ∈ R k := by
    intro s B k hnot hmem
    rcases (G.mem_perfInnerStep_iff Y (R k) _).1 hmem with h1 | h1 | h1 | h1
    · exact absurd h1 hnot
    · exact (G.mem_perfProg1_iff (R k) _).1 h1
    · exact False.elim ((G.mem_prog2_iff (R k) _).1 h1)
    · exact False.elim ((G.mem_progN_iff (R k) Y _).1 h1)
  let pickAct : S → Finset S → G.P1Act :=
    by classical exact fun s B ↦
      if h : ∃ k < K, AugState.q1 s B ∉ R k ∧ AugState.q1 s B ∈ R (k + 1) then
        (hjump1 s B h.choose h.choose_spec.2.1 h.choose_spec.2.2).choose
      else
        (Classical.arbitrary A, Classical.arbitrary G.SenseAct)
  have hpick_spec : ∀ s B k, k < K → AugState.q1 s B ∉ R k → AugState.q1 s B ∈ R (k + 1) →
      AugState.qN s (G.postBelief B (pickAct s B).1) (pickAct s B).1 (pickAct s B).2 ∈ R k := by
    intro s B k hk hnot hmem
    have hex : ∃ j < K, AugState.q1 s B ∉ R j ∧ AugState.q1 s B ∈ R (j + 1) := ⟨k, hk, hnot, hmem⟩
    have heq : hex.choose = k := unique_mono_jump hRmono hex.choose_spec.2 ⟨hnot, hmem⟩
    simp only [pickAct, dite_eq_left hex]
    rw [← heq]
    exact (hjump1 s B hex.choose hex.choose_spec.2.1 hex.choose_spec.2.2).choose_spec
  let π₁ : G.AugP1Strategy := fun n h ↦
    match h ⟨n, mem_Iic.2 le_rfl⟩ with
    | .q1 s B => PMF.pure (pickAct s B)
    | _ => PMF.pure (Classical.arbitrary A, Classical.arbitrary G.SenseAct)
  intro q₀ hq₀
  refine ⟨π₁, fun π₂ ↦ ?_⟩
  change G.augPlayMeasure q₀ π₁ π₂ G.augReachEvent = 1
  refine G.aug_asw_of_rank_progress π₁ π₂ R K rfl hRmono ?_
    G.natureMinProb_pos G.natureMinProb_le_one ?_ (hRK.symm ▸ Finset.mem_coe.1 hq₀)
  · intro n h hh y hy
    rw [hRK] at hh ⊢
    cases hlast : h ⟨n, mem_Iic.2 le_rfl⟩ with
    | qF =>
      rw [G.augStepPMF_qF π₁ π₂ n h hlast] at hy
      have hyF : y = .qF := by
        by_contra hne; exact hy (PMF.pure_apply_of_ne _ _ hne)
      rw [hyF]; exact G.qF_mem_perfOuterGfp
    | q1 s B =>
      rw [G.augStepPMF_q1 π₁ π₂ n h hlast] at hy
      rw [hlast] at hh
      have hnot0 : AugState.q1 s B ∉ R 0 := by simp [R, perfInnerIter]
      obtain ⟨k, hkK, hnotk, hmemk⟩ := exists_min_iter R K (hRK.symm ▸ hh) hnot0
      have hstep_eq : (π₁ n h).map
          (fun act₁ ↦ AugState.qN s (G.postBelief B act₁.1) act₁.1 act₁.2) =
          PMF.pure (.qN s (G.postBelief B (pickAct s B).1) (pickAct s B).1 (pickAct s B).2) := by
        simp [π₁, hlast, pmf_map_pure]
      rw [hstep_eq] at hy
      have hy_eq : y = .qN s (G.postBelief B (pickAct s B).1) (pickAct s B).1 (pickAct s B).2 := by
        by_contra hne; exact hy (PMF.pure_apply_of_ne _ _ hne)
      rw [hy_eq, ← hRK]
      exact hRmono hkK.le (hpick_spec s B k hkK hnotk hmemk)
    | q2 s' B' σ =>
      rw [G.augStepPMF_q2 π₁ π₂ n h hlast] at hy
      rw [hlast] at hh
      have hnot0 : AugState.q2 s' B' σ ∉ R 0 := by simp [R, perfInnerIter]
      obtain ⟨k, hkK, hnotk, hmemk⟩ := exists_min_iter R K (hRK.symm ▸ hh) hnot0
      have hall : ∀ β : G.P2Act, AugState.q1 s' (B' ∩ G.obs s' σ.1 β.1) ∈ R k := by
        rcases (G.mem_perfInnerStep_iff Y (R k) _).1 hmemk with h1 | h1 | h1 | h1
        · exact absurd h1 hnotk
        · exact False.elim ((G.mem_perfProg1_iff (R k) _).1 h1)
        · exact (G.mem_prog2_iff (R k) _).1 h1
        · exact False.elim ((G.mem_progN_iff (R k) Y _).1 h1)
      rw [← PMF.mem_support_iff, PMF.support_map, Set.mem_image] at hy
      obtain ⟨β, _, rfl⟩ := hy
      exact hRK ▸ hRmono hkK.le (hall β)
    | qN s B' a σ =>
      rw [G.augStepPMF_qN π₁ π₂ n h hlast] at hy
      rw [hlast] at hh
      have hnot0 : AugState.qN s B' a σ ∉ R 0 := by simp [R, perfInnerIter]
      obtain ⟨k, _, hnotk, hmemk⟩ := exists_min_iter R K (hRK.symm ▸ hh) hnot0
      rcases (G.mem_perfInnerStep_iff Y (R k) _).1 hmemk with h1 | h1 | h1 | h1
      · exact absurd h1 hnotk
      · exact False.elim ((G.mem_perfProg1_iff (R k) _).1 h1)
      · exact False.elim ((G.mem_prog2_iff (R k) _).1 h1)
      · exact ((G.mem_progN_iff (R k) Y _).1 h1).2 y hy
  · intro k hkK n h hh hprev
    cases hlast : h ⟨n, mem_Iic.2 le_rfl⟩ with
    | qF => exact absurd (G.qF_mem_perfInnerIter Y k) (hlast ▸ hprev)
    | q1 s B =>
      have hd : G.augStepPMF π₁ π₂ n h =
          PMF.pure (.qN s (G.postBelief B (pickAct s B).1) (pickAct s B).1 (pickAct s B).2) := by
        rw [G.augStepPMF_q1 π₁ π₂ n h hlast]
        simp [π₁, hlast, pmf_map_pure]
      rw [hlast] at hh hprev
      left
      refine ⟨.qN s (G.postBelief B (pickAct s B).1) (pickAct s B).1 (pickAct s B).2,
        hpick_spec s B k hkK hprev hh, ?_⟩
      rw [hd, PMF.pure_apply_self]
      exact G.natureMinProb_le_one
    | q2 s' B' σ =>
      have hd := G.augStepPMF_q2 π₁ π₂ n h hlast
      rw [hlast] at hh hprev
      right
      have hall : ∀ β : G.P2Act, AugState.q1 s' (B' ∩ G.obs s' σ.1 β.1) ∈ R k := by
        rcases (G.mem_perfInnerStep_iff Y (R k) _).1 hh with h1 | h1 | h1 | h1
        · exact absurd h1 hprev
        · exact False.elim ((G.mem_perfProg1_iff (R k) _).1 h1)
        · exact (G.mem_prog2_iff (R k) _).1 h1
        · exact False.elim ((G.mem_progN_iff (R k) Y _).1 h1)
      intro y hy
      rw [hd, ← PMF.mem_support_iff, PMF.support_map, Set.mem_image] at hy
      obtain ⟨β, _, rfl⟩ := hy
      exact hall β
    | qN s B' a σ =>
      have hd := G.augStepPMF_qN π₁ π₂ n h hlast
      rw [hlast] at hh hprev
      left
      have hex : ∃ y₀ ∈ R k, G.naturePMF s B' a σ y₀ ≠ 0 := by
        rcases (G.mem_perfInnerStep_iff Y (R k) _).1 hh with h1 | h1 | h1 | h1
        · exact absurd h1 hprev
        · exact False.elim ((G.mem_perfProg1_iff (R k) _).1 h1)
        · exact False.elim ((G.mem_prog2_iff (R k) _).1 h1)
        · exact ((G.mem_progN_iff (R k) Y _).1 h1).1
      obtain ⟨y₀, hy₀R, hpos⟩ := hex
      refine ⟨y₀, hy₀R, ?_⟩
      rw [hd]
      exact G.natureMinProb_le s B' a σ hpos

/-- Completeness direction of qualitative determinacy: every state outside `perfOuterGfp` lies in
P2's positive winning region `perfP2PosWin`. -/
theorem compl_perfOuterGfp_subset_perfP2PosWin :
    (G.perfOuterGfp : Set (AugState G))ᶜ ⊆ G.perfP2PosWin := by
  set M : ℕ := Fintype.card (AugState G)
  set Z : ℕ → Finset (AugState G) := G.perfOuterIter
  have hZanti : Antitone Z := G.perfOuterIter_anti
  have hdrop2 : ∀ s' B' σ m, AugState.q2 s' B' σ ∉ Z (m + 1) →
      ∃ β : G.P2Act, AugState.q1 s' (B' ∩ G.obs s' σ.1 β.1) ∉ Z (m + 1) := by
    intro s' B' σ m hnot
    by_contra hall
    push Not at hall
    have hfix : G.perfInnerStep (Z m) (Z (m + 1)) = Z (m + 1) :=
      G.perfInnerStep_perfInnerLfp (Z m)
    have hmem : AugState.q2 s' B' σ ∈ G.perfInnerStep (Z m) (Z (m + 1)) :=
      (G.mem_perfInnerStep_iff _ _ _).2 (Or.inr (Or.inr (Or.inl ((G.mem_prog2_iff _ _).2 hall))))
    exact hnot (hfix ▸ hmem)
  let pickBeta : S → Finset S → G.SenseAct → G.P2Act :=
    by classical exact fun s' B' σ ↦
      if h : ∃ m < M, AugState.q2 s' B' σ ∈ Z m ∧ AugState.q2 s' B' σ ∉ Z (m + 1) then
        (hdrop2 s' B' σ h.choose h.choose_spec.2.2).choose
      else
        Classical.arbitrary G.P2Act
  have hpickBeta_spec : ∀ s' B' σ m, m < M →
      AugState.q2 s' B' σ ∈ Z m → AugState.q2 s' B' σ ∉ Z (m + 1) →
      AugState.q1 s' (B' ∩ G.obs s' σ.1 (pickBeta s' B' σ).1) ∉ Z (m + 1) := by
    intro s' B' σ m hm hmem hnot
    have hex : ∃ j < M, AugState.q2 s' B' σ ∈ Z j ∧ AugState.q2 s' B' σ ∉ Z (j + 1) :=
      ⟨m, hm, hmem, hnot⟩
    have heq : hex.choose = m := unique_anti_drop hZanti hex.choose_spec.2 ⟨hmem, hnot⟩
    simp only [pickBeta, dite_eq_left hex]
    rw [← heq]
    exact (hdrop2 s' B' σ hex.choose hex.choose_spec.2.2).choose_spec
  let π₂ : G.AugP2Strategy := fun n h ↦
    match h ⟨n, mem_Iic.2 le_rfl⟩ with
    | .q2 s' B' σ => PMF.pure (pickBeta s' B' σ)
    | _ => PMF.pure (Classical.arbitrary G.P2Act)
  intro q₀ hq₀
  refine ⟨π₂, fun π₁ ↦ ?_⟩
  rw [G.augPlayMeasure_eq_traj]
  set pmin : ℝ≥0∞ := G.natureMinProb
  have hge := traj_avoidFrom_ge_of_stratum (G.augStepPMF π₁ π₂) {.qF} 0 M
    (fun m ↦ (Z m : Set (AugState G)))
    (by simp [Z, perfOuterIter])
    (fun _ _ h ↦ Finset.coe_subset.2 (hZanti h))
    (Set.singleton_subset_iff.2 (Finset.mem_coe.2 G.qF_mem_perfOuterGfp))
    pmin G.natureMinProb_le_one
    (by
      intro m hmM n _ h ⟨hm, hnot⟩
      simp only [Finset.mem_coe] at hm hnot
      have hfix : G.perfInnerStep (Z m) (Z (m + 1)) = Z (m + 1) :=
        G.perfInnerStep_perfInnerLfp (Z m)
      cases hlast : h ⟨n, mem_Iic.2 le_rfl⟩ with
      | qF => exact absurd (G.qF_mem_perfOuterIter (m + 1)) (hlast ▸ hnot)
      | q1 s B =>
        left
        intro y hy hyZ
        rw [G.augStepPMF_q1 π₁ π₂ n h hlast, ← PMF.mem_support_iff, PMF.support_map,
          Set.mem_image] at hy
        rw [hlast] at hnot
        obtain ⟨act₁, _, rfl⟩ := hy
        have hmem : AugState.q1 s B ∈ G.perfInnerStep (Z m) (Z (m + 1)) :=
          (G.mem_perfInnerStep_iff _ _ _).2
            (Or.inr (Or.inl ((G.mem_perfProg1_iff _ _).2 ⟨act₁, Finset.mem_coe.1 hyZ⟩)))
        exact hnot (hfix ▸ hmem)
      | q2 s' B' σ =>
        left
        intro y hy
        have hstep_eq : G.augStepPMF π₁ π₂ n h =
            PMF.pure (.q1 s' (B' ∩ G.obs s' σ.1 (pickBeta s' B' σ).1)) := by
          rw [G.augStepPMF_q2 π₁ π₂ n h hlast]
          simp [π₂, hlast, pmf_map_pure]
        rw [hlast] at hm hnot
        rw [hstep_eq] at hy
        have hy_eq : y = .q1 s' (B' ∩ G.obs s' σ.1 (pickBeta s' B' σ).1) := by
          by_contra hne; exact hy (PMF.pure_apply_of_ne _ _ hne)
        rw [hy_eq]
        exact Finset.mem_coe.not.2 (hpickBeta_spec s' B' σ m hmM hm hnot)
      | qN s B' a σ =>
        have hd := G.augStepPMF_qN π₁ π₂ n h hlast
        rw [hlast] at hnot
        by_cases hallY : ∀ q', G.naturePMF s B' a σ q' ≠ 0 → q' ∈ Z m
        · left
          intro y hy hyZ
          rw [hd] at hy
          have hmem : AugState.qN s B' a σ ∈ G.perfInnerStep (Z m) (Z (m + 1)) :=
            (G.mem_perfInnerStep_iff _ _ _).2
              (Or.inr (Or.inr (Or.inr ((G.mem_progN_iff _ _ _).2
                ⟨⟨y, Finset.mem_coe.1 hyZ, hy⟩, hallY⟩))))
          exact hnot (hfix ▸ hmem)
        · right
          push Not at hallY
          obtain ⟨y, hypos, hynot⟩ := hallY
          refine ⟨y, Finset.mem_coe.not.2 hynot, ?_⟩
          rw [hd]
          exact G.natureMinProb_le s B' a σ hypos)
    M le_rfl 0 le_rfl ((MeasurableEquiv.piUnique _).symm q₀) (by simpa [Z, perfOuterGfp] using hq₀)
  exact lt_of_lt_of_le (pos_iff_ne_zero.2 (pow_ne_zero M G.natureMinProb_pos.ne')) hge

lemma disjoint_perfP1ASW_perfP2PosWin :
    Disjoint G.perfP1ASW G.perfP2PosWin := by
  rw [Set.disjoint_left]
  intro q ⟨π₁, h₁⟩ ⟨π₂, h₂⟩
  have h0 : G.augPlayMeasure q π₁ π₂ (avoidFrom 0 {.qF}) = 0 :=
    (G.augPlayMeasure_augReachEvent_eq_one_iff q π₁ π₂).1 (h₁ π₂)
  exact (lt_irrefl (0 : ℝ≥0∞)) (h0 ▸ h₂ π₁)

/-- Qualitative determinacy (P1): `perfOuterGfp` equals `perfP1ASW`. -/
theorem perfOuterGfp_eq_perfP1ASW [Nonempty A] :
    (G.perfOuterGfp : Set (AugState G)) = G.perfP1ASW := by
  refine Set.Subset.antisymm G.perfOuterGfp_subset_perfP1ASW fun q hq ↦ ?_
  by_contra hnot
  exact Set.disjoint_left.1 G.disjoint_perfP1ASW_perfP2PosWin hq
    (G.compl_perfOuterGfp_subset_perfP2PosWin hnot)

/-- Qualitative determinacy (P2): the complement of `perfOuterGfp` equals `perfP2PosWin`. -/
theorem compl_perfOuterGfp_eq_perfP2PosWin [Nonempty A] :
    (G.perfOuterGfp : Set (AugState G))ᶜ = G.perfP2PosWin := by
  refine Set.Subset.antisymm G.compl_perfOuterGfp_subset_perfP2PosWin fun q hq ↦ ?_
  intro hmem
  exact Set.disjoint_left.1 G.disjoint_perfP1ASW_perfP2PosWin
    (G.perfOuterGfp_subset_perfP1ASW hmem) hq

end PerfectObservation

/-! ### Part 2: Algorithm 1 (`\label{alg:posg-reachability}`) and Complexity -/

section Algorithm1

variable {S A Γ : Type*} (G : StochasticSensorGame S A Γ)

/-- Allowed P1 actions at a single augmented state `q` with respect to safe set `Y`:
`Allow(q, Y) = {(a, σ) | Post_𝒢(q, (a, σ)) ⊆ Y}`. -/
def allowState [Fintype S] [DecidableEq S] [Fintype A]
    (Y : Finset (AugState G)) : AugState G → Finset G.P1Act
  | .q1 s B =>
      by classical
      exact Finset.univ.filter fun act₁ : G.P1Act ↦
        AugState.qN s (G.postBelief B act₁.1) act₁.1 act₁.2 ∈ Y
  | _ => ∅

/-- Belief equivalence class `[q]~ = {(s', B) | s' ∈ B}` of consistent P1 states sharing belief
`B`. -/
def beliefClass (B : Finset S) : Finset (AugState G) :=
  by classical exact B.image fun s' ↦ AugState.q1 s' B

/-- Belief-level allowed action set `Allow([q]~, Y) = ⋂_{q' ∈ [q]~} Allow(q', Y)`. -/
def allowBelief [Fintype S] [DecidableEq S] [Fintype A]
    (Y : Finset (AugState G)) (B : Finset S) : Finset G.P1Act :=
  by classical
  exact Finset.univ.filter fun act₁ : G.P1Act ↦ ∀ s' ∈ B, act₁ ∈ G.allowState Y (.q1 s' B)

@[simp]
lemma mem_allowState_q1_iff [Fintype S] [DecidableEq S] [Fintype A]
    (Y : Finset (AugState G)) (s : S) (B : Finset S) (act₁ : G.P1Act) :
    act₁ ∈ G.allowState Y (.q1 s B) ↔
      AugState.qN s (G.postBelief B act₁.1) act₁.1 act₁.2 ∈ Y := by
  classical simp [allowState]

@[simp]
lemma mem_beliefClass_iff (B : Finset S) (q : AugState G) :
    q ∈ G.beliefClass B ↔ ∃ s' ∈ B, AugState.q1 s' B = q := by
  classical simp [beliefClass]

@[simp]
lemma mem_allowBelief_iff [Fintype S] [DecidableEq S] [Fintype A]
    (Y : Finset (AugState G)) (B : Finset S) (act₁ : G.P1Act) :
    act₁ ∈ G.allowBelief Y B ↔ ∀ s' ∈ B, act₁ ∈ G.allowState Y (.q1 s' B) := by
  classical simp [allowBelief]

/-- Set-intersection identity `Allow([q]~, Y) = ⋂_{q' ∈ [q]~} Allow(q', Y)`. -/
lemma allowBelief_eq_biInter [Fintype S] [DecidableEq S] [Fintype A]
    (Y : Finset (AugState G)) (B : Finset S) :
    (G.allowBelief Y B : Set G.P1Act) =
      ⋂ q' ∈ G.beliefClass B, (G.allowState Y q' : Set G.P1Act) := by
  ext act₁
  simp only [Finset.mem_coe, mem_allowBelief_iff, Set.mem_iInter, mem_beliefClass_iff]
  constructor
  · rintro h _ ⟨s', hs', rfl⟩
    exact h s' hs'
  · intro h s' hs'
    exact h (.q1 s' B) ⟨s', hs', rfl⟩

lemma beliefClass_nonempty {B : Finset S} (hB : B.Nonempty) :
    (G.beliefClass B).Nonempty := by
  classical exact hB.image _

/-- Finset intersection identity `Allow([q]~, Y) = ⋂_{q' ∈ [q]~} Allow(q', Y)` for nonempty
beliefs `B`. -/
lemma allowBelief_eq_inf' [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] [DecidableEq Γ]
    (Y : Finset (AugState G)) {B : Finset S} (hB : B.Nonempty) :
    G.allowBelief Y B =
      (G.beliefClass B).inf' (G.beliefClass_nonempty hB) (G.allowState Y) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro q' hq' act₁ hact
    obtain ⟨s', hs', rfl⟩ := (G.mem_beliefClass_iff B q').1 hq'
    exact (G.mem_allowBelief_iff Y B act₁).1 hact s' hs'
  · intro act₁ hact
    rw [mem_allowBelief_iff]
    intro s' hs'
    exact Finset.inf'_le (G.allowState Y) ((G.mem_beliefClass_iff B _).2 ⟨s', hs', rfl⟩) hact

/-- Exact cardinality of the augmented state space `Q ∪ {q_F}`, showing exponential blow-up `2^|S|`
in the original state space `S`. -/
theorem card_augState_eq [Fintype S] [Fintype A] :
    Fintype.card (AugState G) =
      1 + Fintype.card S * 2 ^ Fintype.card S *
        (1 + Fintype.card A * G.senseActs.card + G.senseActs.card) := by
  rw [Fintype.card_congr AugState.toSumEquiv]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_finset, Fintype.card_coe,
    Fintype.card_unique]
  ring

variable [Fintype S] [DecidableEq S] [Fintype A]

/-- Partial-observation P1 progress operator `Prog₁(R, Y)`, restricted to belief-consistent P1
states `s ∈ B`. -/
def prog1 (R Y : Finset (AugState G)) : Finset (AugState G) :=
  by classical
  exact Finset.univ.filter fun q ↦
    match q with
    | .q1 s B =>
        s ∈ B ∧ ∃ act₁ ∈ G.allowBelief Y B,
          AugState.qN s (G.postBelief B act₁.1) act₁.1 act₁.2 ∈ R
    | _ => False

@[simp]
lemma mem_prog1_iff (R Y : Finset (AugState G)) (q : AugState G) :
    q ∈ G.prog1 R Y ↔
      match q with
      | .q1 s B =>
          s ∈ B ∧ ∃ act₁ ∈ G.allowBelief Y B,
            AugState.qN s (G.postBelief B act₁.1) act₁.1 act₁.2 ∈ R
      | _ => False := by
  classical simp [prog1]

/-- One inner-loop attractor step:
`R_{k+1} = R_k ∪ Prog₁(R_k, Y) ∪ Prog₂(R_k) ∪ Prog_N(R_k, Y)`. -/
def innerStep (Y R : Finset (AugState G)) : Finset (AugState G) :=
  by classical exact R ∪ G.prog1 R Y ∪ G.prog2 R ∪ G.progN R Y

@[simp]
lemma mem_innerStep_iff (Y R : Finset (AugState G)) (q : AugState G) :
    q ∈ G.innerStep Y R ↔
      q ∈ R ∨ q ∈ G.prog1 R Y ∨ q ∈ G.prog2 R ∨ q ∈ G.progN R Y := by
  classical simp [innerStep]

/-- Inner-loop sequence `R_k` initialized at `R₀ = {q_F}`. -/
def innerIter (Y : Finset (AugState G)) : ℕ → Finset (AugState G)
  | 0 => {.qF}
  | k + 1 => G.innerStep Y (innerIter Y k)

@[simp]
lemma innerIter_zero (Y : Finset (AugState G)) : G.innerIter Y 0 = {.qF} := rfl

@[simp]
lemma innerIter_succ (Y : Finset (AugState G)) (k : ℕ) :
    G.innerIter Y (k + 1) = G.innerStep Y (G.innerIter Y k) := rfl

/-- Inner fixed point of `innerStep Y` above `{q_F}` given safe set `Y`. -/
def innerLfp (Y : Finset (AugState G)) : Finset (AugState G) :=
  G.innerIter Y (Fintype.card (AugState G))

/-- Initial outer safe set `Y₀ = (Q ∪ {q_F}) \ Win₂^{>0}`. -/
def initSafeSet : Finset (AugState G) :=
  G.perfOuterGfp

/-- Outer-loop sequence `Y_j` initialized at `Y₀ = initSafeSet`. -/
def outerIter : ℕ → Finset (AugState G)
  | 0 => G.initSafeSet
  | j + 1 => G.innerLfp (outerIter j)

/-- Output `Win₁^{=1}` of the nested fixed-point computation (stabilized at `|Q ∪ {q_F}|`). -/
def algOutput : Finset (AugState G) :=
  G.outerIter (Fintype.card (AugState G))

lemma prog1_subset_perfProg1 (R Y : Finset (AugState G)) :
    G.prog1 R Y ⊆ G.perfProg1 R := by
  intro q hq
  rw [mem_prog1_iff] at hq
  rw [mem_perfProg1_iff]
  cases q with
  | q1 s B => obtain ⟨_, act₁, _, hmem⟩ := hq; exact ⟨act₁, hmem⟩
  | _ => exact hq

lemma subset_innerStep (Y R : Finset (AugState G)) :
    R ⊆ G.innerStep Y R := fun _ hq ↦ (G.mem_innerStep_iff Y R _).2 (Or.inl hq)

lemma innerStep_subset_perfInnerStep (Y R : Finset (AugState G)) :
    G.innerStep Y R ⊆ G.perfInnerStep Y R := by
  intro q hq
  rw [mem_innerStep_iff] at hq
  rw [mem_perfInnerStep_iff]
  rcases hq with hq | hq | hq | hq
  · exact Or.inl hq
  · exact Or.inr (Or.inl (G.prog1_subset_perfProg1 R Y hq))
  · exact Or.inr (Or.inr (Or.inl hq))
  · exact Or.inr (Or.inr (Or.inr hq))

lemma innerStep_mono {Y₁ Y₂ R₁ R₂ : Finset (AugState G)} (hY : Y₁ ⊆ Y₂) (hR : R₁ ⊆ R₂) :
    G.innerStep Y₁ R₁ ⊆ G.innerStep Y₂ R₂ := by
  intro q hq
  rw [mem_innerStep_iff] at hq ⊢
  rcases hq with hq | hq | hq | hq
  · exact Or.inl (hR hq)
  · refine Or.inr (Or.inl ?_)
    rw [mem_prog1_iff] at hq ⊢
    cases q with
    | q1 s B =>
      obtain ⟨hsB, act₁, hallow, hmem⟩ := hq
      refine ⟨hsB, act₁, ?_, hR hmem⟩
      rw [mem_allowBelief_iff] at hallow ⊢
      intro s' hs'
      rw [mem_allowState_q1_iff]
      exact hY ((G.mem_allowState_q1_iff Y₁ s' B act₁).1 (hallow s' hs'))
    | _ => exact hq
  · refine Or.inr (Or.inr (Or.inl ?_))
    rw [mem_prog2_iff] at hq ⊢
    cases q with
    | q2 s' B' σ => exact fun β ↦ hR (hq β)
    | _ => exact hq
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [mem_progN_iff] at hq ⊢
    cases q with
    | qN s B' a σ =>
      obtain ⟨⟨q', hq'R, hpos⟩, hall⟩ := hq
      exact ⟨⟨q', hR hq'R, hpos⟩, fun u hu ↦ hY (hall u hu)⟩
    | _ => exact hq

lemma innerIter_mono_step (Y : Finset (AugState G)) :
    Monotone (G.innerIter Y) :=
  finset_iter_mono_of_subset (fun _ ↦ rfl) (G.subset_innerStep Y)

lemma innerIter_mono_set {Y₁ Y₂ : Finset (AugState G)} (hY : Y₁ ⊆ Y₂) (k : ℕ) :
    G.innerIter Y₁ k ⊆ G.innerIter Y₂ k := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact G.innerStep_mono hY ih

lemma innerIter_subset_perfInnerIter (Y : Finset (AugState G)) (k : ℕ) :
    G.innerIter Y k ⊆ G.perfInnerIter Y k := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    exact (G.innerStep_subset_perfInnerStep Y (G.innerIter Y k)).trans
      (G.perfInnerStep_mono Subset.rfl ih)

lemma innerLfp_subset_perfInnerLfp (Y : Finset (AugState G)) :
    G.innerLfp Y ⊆ G.perfInnerLfp Y :=
  G.innerIter_subset_perfInnerIter Y _

lemma innerLfp_mono : Monotone G.innerLfp :=
  fun _ _ hY ↦ G.innerIter_mono_set hY _

lemma innerStep_innerLfp (Y : Finset (AugState G)) :
    G.innerStep Y (G.innerLfp Y) = G.innerLfp Y :=
  finset_iter_fixpoint_of_subset (fun _ ↦ rfl) (G.subset_innerStep Y)

lemma qF_mem_innerIter (Y : Finset (AugState G)) (k : ℕ) :
    AugState.qF ∈ G.innerIter Y k :=
  G.innerIter_mono_step Y (Nat.zero_le k) (Finset.mem_singleton_self _)

lemma qF_mem_innerLfp (Y : Finset (AugState G)) :
    AugState.qF ∈ G.innerLfp Y :=
  G.qF_mem_innerIter Y _

lemma innerLfp_initSafeSet_subset :
    G.innerLfp G.initSafeSet ⊆ G.initSafeSet :=
  (G.innerLfp_subset_perfInnerLfp G.initSafeSet).trans_eq G.perfInnerLfp_perfOuterGfp

lemma outerIter_anti : Antitone G.outerIter :=
  finset_iter_anti_of_mono (fun _ ↦ rfl) G.innerLfp_mono G.innerLfp_initSafeSet_subset

lemma innerLfp_algOutput :
    G.innerLfp G.algOutput = G.algOutput :=
  finset_iter_fixpoint_of_anti (fun _ ↦ rfl) G.innerLfp_mono G.innerLfp_initSafeSet_subset

lemma innerStep_algOutput :
    G.innerStep G.algOutput G.algOutput = G.algOutput := by
  calc
    G.innerStep G.algOutput G.algOutput
        = G.innerStep G.algOutput (G.innerLfp G.algOutput) := by rw [G.innerLfp_algOutput]
    _ = G.innerLfp G.algOutput := G.innerStep_innerLfp G.algOutput
    _ = G.algOutput := G.innerLfp_algOutput

lemma qF_mem_algOutput : AugState.qF ∈ G.algOutput :=
  G.innerLfp_algOutput ▸ G.qF_mem_innerLfp G.algOutput

/-- Knaster–Tarski greatest-fixed-point characterization of `algOutput`: any post-fixed point
`W ⊆ innerLfp W` is contained in `algOutput`. -/
theorem subset_algOutput_of_subset_innerLfp {W : Finset (AugState G)}
    (hW : W ⊆ G.innerLfp W) :
    W ⊆ G.algOutput := by
  have hperf : ∀ j : ℕ, W ⊆ G.perfOuterIter j := by
    intro j
    induction j with
    | zero => exact Finset.subset_univ W
    | succ j ih =>
      exact hW.trans ((G.innerLfp_subset_perfInnerLfp W).trans (G.perfInnerLfp_mono ih))
  have houter : ∀ j : ℕ, W ⊆ G.outerIter j := by
    intro j
    induction j with
    | zero => exact hperf (Fintype.card (AugState G))
    | succ j ih => exact hW.trans (G.innerLfp_mono ih)
  exact houter (Fintype.card (AugState G))

end Algorithm1

end StochasticSensorGame

end Papers.arxiv_2204_01584
