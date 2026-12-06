module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majed Haddad, Piotr Wiecek, Oussama
   Habachi, Samir M. Perlaza, Shahid M. Shah, "FEAT: Fair Coordinated Iterative Water-Filling
   Algorithm", arXiv:2206.10211 (v1), https://arxiv.org/abs/2206.10211. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10211.FeatPhaseBC

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# FEAT Main Loop, Termination, and KKT Carrier Invariants

Formalization of the main loop of Algorithm 1 (`FEAT`: Fair Coordinated Iterative Water-Filling
Algorithm) from `arXiv:2206.10211v1`, together with its outer-iteration termination bound,
spectrum partition invariants, active and inactive water-filling KKT conditions, and
first-iteration normalized-gain guarantee.

## Main declarations

- `Papers.«arxiv-2206.10211».FeatOutcome`: output record of `FEAT` (`carriers`, `unassigned`,
  `alphaLow`, `alphaLast`, `outerSteps`).
- `Papers.«arxiv-2206.10211».featRun`, `Papers.«arxiv-2206.10211».featCarriers`,
  `Papers.«arxiv-2206.10211».featAlphaLow`, `Papers.«arxiv-2206.10211».featAlphaLast`,
  `Papers.«arxiv-2206.10211».featOuterSteps`: main outer loop and output projections.
- `Papers.«arxiv-2206.10211».feat_outerSteps_le`: outer-loop termination in at most $N + K$
  iterations.
- `Papers.«arxiv-2206.10211».feat_carriers_pairwiseDisjoint`,
  `Papers.«arxiv-2206.10211».feat_carriers_disjoint_unassigned`,
  `Papers.«arxiv-2206.10211».feat_carriers_partition`: pairwise disjointness and partition of
  $\mathrm{Fin}\,K$ into assigned carrier sets and `unassigned`.
- `Papers.«arxiv-2206.10211».feat_carriers_active_waterfilling`,
  `Papers.«arxiv-2206.10211».feat_unassigned_carriers_inactive`: active and inactive water-filling
  KKT conditions at termination.
- `Papers.«arxiv-2206.10211».feat_iter1_carrier_quality`: first-round carrier quality guarantee
  when $1 \le N \le K$.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2206.10211v1`):
- Algorithm 1 (`arxiv.tex:308–338`): `FeatOutcome`, `featRun`, `featCarriers`,
  `featAlphaLow`, `featAlphaLast`, `featOuterSteps`.
- Corollary 1 (`arxiv.tex:375–378`): `feat_carriers_pairwiseDisjoint`,
  `feat_carriers_active_waterfilling`, `feat_unassigned_carriers_inactive`.
- Proposition 2 (`arxiv.tex:386–399`): `feat_iter1_carrier_quality`.
- Proposition 3 (`arxiv.tex:490–493`): `feat_outerSteps_le`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2206_10211

section MainLoop

variable {N K : ℕ}

/-- Output of the FEAT spectrum-partitioning algorithm (`Algorithm 1` of `arXiv:2206.10211v1`):
disjoint carrier sets `carriers n`, final remaining unassigned carriers `unassigned`, first-round
guaranteed normalized-gain lower bound `alphaLow`, first-round final bisection midpoint
`alphaLast`, and outer-loop iteration count `outerSteps`. -/
@[ext]
structure FeatOutcome (N K : ℕ) where
  /-- Carrier subset $\mathcal{L}_n \subseteq \mathrm{Fin}\,K$ assigned to user $n$. -/
  carriers : Fin N → Finset (Fin K)
  /-- Remaining unassigned carriers at termination. -/
  unassigned : Finset (Fin K)
  /-- Guaranteed lower-bound threshold $\underline{\alpha}_1$ from the first-round bisection. -/
  alphaLow : ℝ
  /-- Final bisection midpoint $\alpha^*_1$ from the first-round bisection. -/
  alphaLast : ℝ
  /-- Number of outer-loop iterations executed before termination. -/
  outerSteps : ℕ

private noncomputable def featStep (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) (rho : Fin N → Fin K → ℝ)
    (avail : Finset (Fin K)) (L : Fin N → Finset (Fin K))
    (piStar pi0 : List (Fin N)) :
    Finset (Fin K) × (Fin N → Finset (Fin K)) × List (Fin N) × List (Fin N) × ℝ × ℝ :=
  let bis := featBisection K rho avail piStar delta
  let phaseB := featPhaseB g Pbar sigmaSq rho bis.2.2.1 avail L pi0 0
  let piNext := featPhaseC g Pbar sigmaSq beta phaseB.1 phaseB.2.1 phaseB.2.2.1 phaseB.2.2.2
  (phaseB.1, phaseB.2.1, piNext, phaseB.2.2.1, bis.1, bis.2.1)

private noncomputable def featLoop (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) (rho : Fin N → Fin K → ℝ) :
    ℕ → Finset (Fin K) → (Fin N → Finset (Fin K)) → List (Fin N) → List (Fin N) →
      ℝ → ℝ → ℕ → FeatOutcome N K
  | 0, avail, L, _, _, alphaLow1, alphaLast1, steps =>
    ⟨L, avail, alphaLow1, alphaLast1, steps⟩
  | fuel + 1, avail, L, piStar, pi0, alphaLow1, alphaLast1, steps => by
    classical
    exact if h : avail.Nonempty ∧ piStar ≠ [] then
      let st := featStep g Pbar sigmaSq delta beta rho avail L piStar pi0
      let aLow := if steps = 0 then st.2.2.2.2.1 else alphaLow1
      let aLast := if steps = 0 then st.2.2.2.2.2 else alphaLast1
      featLoop g Pbar sigmaSq delta beta rho fuel
        st.1 st.2.1 st.2.2.1 st.2.2.2.1 aLow aLast (steps + 1)
    else
      ⟨L, avail, alphaLow1, alphaLast1, steps⟩

/-- Execute Algorithm 1 (`FEAT`) on channel gains `g`, power budgets `Pbar`, noise variance
`sigmaSq`, bisection tolerance `delta`, and fairness threshold `beta`. -/
noncomputable def featRun (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) : FeatOutcome N K :=
  if hK : 0 < K then
    have : NeZero K := ⟨hK.ne'⟩
    featLoop g Pbar sigmaSq delta beta (normGain g) (N + K + 1)
      Finset.univ (fun _ ↦ ∅) (List.finRange N) (List.finRange N) 0 0 0
  else
    ⟨fun _ ↦ ∅, Finset.univ, 0, 0, 0⟩

/-- Carrier subset $\mathcal{L}_n$ assigned to user $n$ by `FEAT`. -/
noncomputable def featCarriers (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) : Fin N → Finset (Fin K) :=
  (featRun g Pbar sigmaSq delta beta).carriers

/-- Guaranteed first-iteration lower threshold $\underline{\alpha}_1$ of `FEAT`. -/
noncomputable def featAlphaLow (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) : ℝ :=
  (featRun g Pbar sigmaSq delta beta).alphaLow

/-- Final first-iteration bisection midpoint $\alpha^*_1$ of `FEAT`. -/
noncomputable def featAlphaLast (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) : ℝ :=
  (featRun g Pbar sigmaSq delta beta).alphaLast

/-- Number of outer-loop iterations executed by `FEAT`. -/
noncomputable def featOuterSteps (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) : ℕ :=
  (featRun g Pbar sigmaSq delta beta).outerSteps

lemma featCarriers_def (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) :
    featCarriers g Pbar sigmaSq delta beta = (featRun g Pbar sigmaSq delta beta).carriers := by
  unfold featCarriers; rfl

lemma featAlphaLow_def (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) :
    featAlphaLow g Pbar sigmaSq delta beta = (featRun g Pbar sigmaSq delta beta).alphaLow := by
  unfold featAlphaLow; rfl

lemma featAlphaLast_def (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) :
    featAlphaLast g Pbar sigmaSq delta beta = (featRun g Pbar sigmaSq delta beta).alphaLast := by
  unfold featAlphaLast; rfl

lemma featOuterSteps_def (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) :
    featOuterSteps g Pbar sigmaSq delta beta = (featRun g Pbar sigmaSq delta beta).outerSteps := by
  unfold featOuterSteps; rfl

private lemma featStep_core_preserves (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) (rho : Fin N → Fin K → ℝ)
    (avail : Finset (Fin K)) (L : Fin N → Finset (Fin K))
    (piStar pi0 : List (Fin N))
    (hstar_ne : piStar ≠ []) (hnodup_star : piStar.Nodup) (hnodup_pi0 : pi0.Nodup)
    (hsub_star : ∀ u ∈ piStar, u ∈ pi0)
    (hpw : (Set.univ : Set (Fin N)).PairwiseDisjoint L)
    (hdisj : ∀ n, Disjoint (L n) avail)
    (hunion : (⋃ n, (L n : Set (Fin K))) ∪ (avail : Set (Fin K)) = Set.univ) :
    let st := featStep g Pbar sigmaSq delta beta rho avail L piStar pi0
    st.1.card + st.2.2.2.1.length < avail.card + pi0.length ∧
      st.2.2.1.length ≤ st.1.card ∧
      st.2.2.1.Nodup ∧
      st.2.2.2.1.Nodup ∧
      (∀ u ∈ st.2.2.1, u ∈ st.2.2.2.1) ∧
      (st.2.2.1 = [] ↔ (st.1 = ∅ ∨ st.2.2.2.1 = [])) ∧
      (Set.univ : Set (Fin N)).PairwiseDisjoint st.2.1 ∧
      (∀ n, Disjoint (st.2.1 n) st.1) ∧
      (⋃ n, (st.2.1 n : Set (Fin K))) ∪ (st.1 : Set (Fin K)) = Set.univ ∧
      (∀ n, L n ⊆ st.2.1 n) ∧
      0 ≤ st.2.2.2.2.1 ∧ st.2.2.2.2.1 ≤ st.2.2.2.2.2 ∧ st.2.2.2.2.2 ≤ 1 := by
  dsimp only [featStep]
  set bis := featBisection K rho avail piStar delta
  obtain ⟨hbis0, hbis_la, hbis_a1, hbis_perm⟩ :=
    featBisection_perm_and_bounds K rho avail piStar delta
  have hord_ne : bis.2.2.1 ≠ [] := by
    intro hemp
    have hlen := hbis_perm.length_eq
    rw [hemp, List.length_nil] at hlen
    exact hstar_ne (List.eq_nil_of_length_eq_zero hlen.symm)
  have hord_nodup : bis.2.2.1.Nodup := hbis_perm.nodup_iff.mpr hnodup_star
  have hord_sub : ∀ u ∈ bis.2.2.1, u ∈ pi0 := fun u hu ↦
    hsub_star u (hbis_perm.mem_iff.mp hu)
  set phB := featPhaseB g Pbar sigmaSq rho bis.2.2.1 avail L pi0 0
  have hB_card := (featPhaseB_card g Pbar sigmaSq rho bis.2.2.1 avail L pi0 0).1
  change phB.1.card + phB.2.2.2 = avail.card + 0 at hB_card
  obtain ⟨_, hB_sub_L⟩ := featPhaseB_subset g Pbar sigmaSq rho bis.2.2.1 avail L pi0 0
  obtain ⟨hB_pw, hB_disj, hB_union_step⟩ :=
    featPhaseB_disjoint g Pbar sigmaSq rho bis.2.2.1 avail L pi0 0 hpw hdisj
  have hB_union : (⋃ n, (phB.2.1 n : Set (Fin K))) ∪ (phB.1 : Set (Fin K)) = Set.univ :=
    hB_union_step.trans hunion
  have hB_pi0_sub : phB.2.2.1.Sublist pi0 :=
    featPhaseB_pi0_sublist g Pbar sigmaSq rho bis.2.2.1 avail L pi0 0
  have hB_pi0_nodup : phB.2.2.1.Nodup := hnodup_pi0.sublist hB_pi0_sub
  have hB_prog := featPhaseB_progress g Pbar sigmaSq rho bis.2.2.1 avail L pi0 0
    hord_ne hord_sub
  change 1 ≤ (phB.2.2.2 - 0) + (pi0.length - phB.2.2.1.length) at hB_prog
  set piNext := featPhaseC g Pbar sigmaSq beta phB.1 phB.2.1 phB.2.2.1 phB.2.2.2
  have hmetric_lt : phB.1.card + phB.2.2.1.length < avail.card + pi0.length := by
    have hlen_le := hB_pi0_sub.length_le
    omega
  have hnext_props : piNext.length ≤ phB.1.card ∧ piNext.Nodup ∧
      (∀ u ∈ piNext, u ∈ phB.2.2.1) ∧ (piNext = [] ↔ (phB.1 = ∅ ∨ phB.2.2.1 = [])) := by
    by_cases hcont : phB.2.2.1 ≠ [] ∧ 0 < phB.1.card
    · obtain ⟨hne1, hlen1, hnd1, hsub1⟩ :=
        featPhaseC_props g Pbar sigmaSq beta phB.1 phB.2.1 phB.2.2.1 phB.2.2.2
          hcont.1 hcont.2 hB_pi0_nodup
      refine ⟨hlen1, hnd1, hsub1, ?_⟩
      constructor
      · intro hnil; exact absurd hnil hne1
      · rintro (hav0 | hpi0_0)
        · rw [hav0, Finset.card_empty] at hcont; omega
        · exact absurd hpi0_0 hcont.1
    · have hempty : phB.2.2.1 = [] ∨ phB.1.card = 0 := by
        by_cases h1 : phB.2.2.1 = []
        · exact Or.inl h1
        · exact Or.inr (Nat.eq_zero_of_not_pos fun hpos ↦ hcont ⟨h1, hpos⟩)
      have hnil : piNext = [] :=
        featPhaseC_nil_of_empty g Pbar sigmaSq beta phB.1 phB.2.1 phB.2.2.1 phB.2.2.2 hempty
      refine ⟨by simp [hnil], by simp [hnil], by simp [hnil], ?_⟩
      refine ⟨fun _ ↦ ?_, fun _ ↦ hnil⟩
      rcases hempty with h1 | h2
      · exact Or.inr h1
      · exact Or.inl (Finset.card_eq_zero.mp h2)
  exact ⟨hmetric_lt, hnext_props.1, hnext_props.2.1, hB_pi0_nodup, hnext_props.2.2.1,
    hnext_props.2.2.2, hB_pw, hB_disj, hB_union, hB_sub_L, hbis0, hbis_la, hbis_a1⟩

private lemma featLoop_core_invariant (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) (rho : Fin N → Fin K → ℝ) :
    ∀ (fuel : ℕ) (avail : Finset (Fin K)) (L : Fin N → Finset (Fin K))
      (piStar pi0 : List (Fin N)) (alphaLow1 alphaLast1 : ℝ) (steps : ℕ),
      avail.card + pi0.length ≤ fuel →
      piStar.Nodup →
      pi0.Nodup →
      (∀ u ∈ piStar, u ∈ pi0) →
      (piStar = [] ↔ (avail = ∅ ∨ pi0 = [])) →
      (Set.univ : Set (Fin N)).PairwiseDisjoint L →
      (∀ n, Disjoint (L n) avail) →
      (⋃ n, (L n : Set (Fin K))) ∪ (avail : Set (Fin K)) = Set.univ →
      0 ≤ alphaLow1 → alphaLow1 ≤ alphaLast1 → alphaLast1 ≤ 1 →
      let out := featLoop g Pbar sigmaSq delta beta rho fuel
        avail L piStar pi0 alphaLow1 alphaLast1 steps
      out.outerSteps ≤ steps + avail.card + pi0.length ∧
        (Set.univ : Set (Fin N)).PairwiseDisjoint out.carriers ∧
        (∀ n, Disjoint (out.carriers n) out.unassigned) ∧
        (⋃ n, (out.carriers n : Set (Fin K))) ∪ (out.unassigned : Set (Fin K)) = Set.univ ∧
        (∀ n, L n ⊆ out.carriers n) ∧
        0 ≤ out.alphaLow ∧ out.alphaLow ≤ out.alphaLast ∧ out.alphaLast ≤ 1
  | 0, avail, L, _, _, alphaLow1, alphaLast1, steps, _, _, _, _, _,
      hpw, hdisj, hunion, ha0, hala, ha1 => by
    dsimp only [featLoop]
    exact ⟨by omega, hpw, hdisj, hunion, fun _ ↦ Finset.Subset.refl _, ha0, hala, ha1⟩
  | fuel + 1, avail, L, piStar, pi0, alphaLow1, alphaLast1, steps, hfuel,
      hnodup_star, hnodup_pi0, hsub_star, hterm, hpw, hdisj, hunion, ha0, hala, ha1 => by
    classical
    dsimp only
    simp only [featLoop]
    by_cases hcond : avail.Nonempty ∧ piStar ≠ []
    · rw [dite_eq_left hcond]
      set st := featStep g Pbar sigmaSq delta beta rho avail L piStar pi0
      obtain ⟨hmet, _, hnd_star', hnd_pi0', hsub', hterm', hpw', hdisj', hunion',
        hsubL', hb0, hbla, hba1⟩ :=
        featStep_core_preserves g Pbar sigmaSq delta beta rho avail L piStar pi0
          hcond.2 hnodup_star hnodup_pi0 hsub_star hpw hdisj hunion
      change st.1.card + st.2.2.2.1.length < avail.card + pi0.length at hmet
      set aLow := if steps = 0 then st.2.2.2.2.1 else alphaLow1
      set aLast := if steps = 0 then st.2.2.2.2.2 else alphaLast1
      have ha0' : 0 ≤ aLow := by dsimp [aLow]; split_ifs <;> assumption
      have hala' : aLow ≤ aLast := by dsimp [aLow, aLast]; split_ifs <;> assumption
      have ha1' : aLast ≤ 1 := by dsimp [aLast]; split_ifs <;> assumption
      obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6, ih7, ih8⟩ :=
        featLoop_core_invariant g Pbar sigmaSq delta beta rho fuel
          st.1 st.2.1 st.2.2.1 st.2.2.2.1 aLow aLast (steps + 1)
          (by omega) hnd_star' hnd_pi0' hsub' hterm'
          hpw' hdisj' hunion' ha0' hala' ha1'
      exact ⟨by omega, ih2, ih3, ih4, fun n ↦ (hsubL' n).trans (ih5 n), ih6, ih7, ih8⟩
    · rw [dite_eq_right hcond]
      dsimp only
      exact ⟨by omega, hpw, hdisj, hunion, fun _ ↦ Finset.Subset.refl _, ha0, hala, ha1⟩

private lemma featLoop_waterfilling_invariant [NeZero K] {g : Fin N → Fin K → ℝ}
    (hg : ∀ n k, 0 < g n k) (Pbar : Fin N → ℝ) (sigmaSq delta beta : ℝ) :
    ∀ (fuel : ℕ) (avail : Finset (Fin K)) (L : Fin N → Finset (Fin K))
      (piStar pi0 : List (Fin N)) (alphaLow1 alphaLast1 : ℝ) (steps : ℕ),
      avail.card + pi0.length ≤ fuel →
      piStar.Nodup →
      pi0.Nodup →
      (∀ u ∈ piStar, u ∈ pi0) →
      (piStar = [] ↔ (avail = ∅ ∨ pi0 = [])) →
      (Set.univ : Set (Fin N)).PairwiseDisjoint L →
      (∀ n, Disjoint (L n) avail) →
      (⋃ n, (L n : Set (Fin K))) ∪ (avail : Set (Fin K)) = Set.univ →
      (∀ n, ∀ c ∈ L n, ((L n).card : ℝ) / g n c - Pbar n / sigmaSq < ∑ l ∈ L n, 1 / g n l) →
      (∀ n, ∀ c ∈ L n, ∀ k ∈ avail, g n k ≤ g n c) →
      (∀ n, n ∉ pi0 → ∀ k₀ ∈ avail,
        ∑ l ∈ L n, 1 / g n l ≤ ((L n).card : ℝ) / g n k₀ - Pbar n / sigmaSq) →
      let out := featLoop g Pbar sigmaSq delta beta (normGain g) fuel
        avail L piStar pi0 alphaLow1 alphaLast1 steps
      (∀ n, ∀ c ∈ out.carriers n,
        ((out.carriers n).card : ℝ) / g n c - Pbar n / sigmaSq <
          ∑ l ∈ out.carriers n, 1 / g n l) ∧
      (∀ k₀ ∈ out.unassigned, ∀ n,
        ∑ l ∈ out.carriers n, 1 / g n l ≤
          ((out.carriers n).card : ℝ) / g n k₀ - Pbar n / sigmaSq)
  | 0, avail, L, _, _, _, _, _, hfuel, _, _, _, _, _, _, _, hact, _, _ => by
    have hav0 : avail = ∅ := Finset.card_eq_zero.mp (by omega)
    dsimp only [featLoop]
    exact ⟨hact, fun k₀ hk₀ ↦ by simp [hav0] at hk₀⟩
  | fuel + 1, avail, L, piStar, pi0, alphaLow1, alphaLast1, steps, hfuel,
      hnodup_star, hnodup_pi0, hsub_star, hterm, hpw, hdisj, hunion, hact, hmono, hinact => by
    classical
    dsimp only
    simp only [featLoop]
    by_cases hcond : avail.Nonempty ∧ piStar ≠ []
    · rw [dite_eq_left hcond]
      set st := featStep g Pbar sigmaSq delta beta (normGain g) avail L piStar pi0
      obtain ⟨hmet, _, hnd_star', hnd_pi0', hsub', hterm', hpw', hdisj', hunion',
        _, _, _, _⟩ :=
        featStep_core_preserves g Pbar sigmaSq delta beta (normGain g) avail L piStar pi0
          hcond.2 hnodup_star hnodup_pi0 hsub_star hpw hdisj hunion
      change st.1.card + st.2.2.2.1.length < avail.card + pi0.length at hmet
      set bis := featBisection K (normGain g) avail piStar delta
      obtain ⟨_, _, _, hbis_perm⟩ :=
        featBisection_perm_and_bounds K (normGain g) avail piStar delta
      have hord_nodup : bis.2.2.1.Nodup := hbis_perm.nodup_iff.mpr hnodup_star
      have hord_sub : ∀ u ∈ bis.2.2.1, u ∈ pi0 := fun u hu ↦
        hsub_star u (hbis_perm.mem_iff.mp hu)
      set phB := featPhaseB g Pbar sigmaSq (normGain g) bis.2.2.1 avail L pi0 0
      obtain ⟨hB_sub_av, _⟩ :=
        featPhaseB_subset g Pbar sigmaSq (normGain g) bis.2.2.1 avail L pi0 0
      obtain ⟨hB_act, hB_mono⟩ := featPhaseB_active_and_mono hg Pbar sigmaSq
        bis.2.2.1 avail L pi0 0 hdisj hact hmono
      have hB_inact : ∀ n, n ∉ phB.2.2.1 → ∀ k₀ ∈ phB.1,
          ∑ l ∈ phB.2.1 n, 1 / g n l ≤ ((phB.2.1 n).card : ℝ) / g n k₀ - Pbar n / sigmaSq := by
        intro n hn_not k₀ hk₀
        by_cases hn_pi0 : n ∈ pi0
        · exact featPhaseB_inactive hg Pbar sigmaSq bis.2.2.1 avail L pi0 0
            hord_nodup hnodup_pi0 hord_sub hn_pi0 hn_not k₀ hk₀
        · rw [featPhaseB_not_mem_pi0_stable g Pbar sigmaSq (normGain g)
              bis.2.2.1 avail L pi0 0 hn_pi0 hord_nodup hord_sub]
          exact hinact n hn_pi0 k₀ (hB_sub_av hk₀)
      exact featLoop_waterfilling_invariant hg Pbar sigmaSq delta beta fuel
        st.1 st.2.1 st.2.2.1 st.2.2.2.1 _ _ (steps + 1)
        (by omega) hnd_star' hnd_pi0' hsub' hterm'
        hpw' hdisj' hunion' hB_act hB_mono hB_inact
    · rw [dite_eq_right hcond]
      have hterm_cond : avail = ∅ ∨ pi0 = [] := by
        by_cases h1 : piStar = []
        · exact hterm.mp h1
        · have hex : avail.Nonempty ∧ piStar ≠ [] :=
            ⟨Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ h1 (hterm.mpr (Or.inl h0)), h1⟩
          exact absurd hex hcond
      have hinact_all : ∀ k₀ ∈ avail, ∀ n,
          ∑ l ∈ L n, 1 / g n l ≤ ((L n).card : ℝ) / g n k₀ - Pbar n / sigmaSq := by
        intro k₀ hk₀ n
        rcases hterm_cond with hav0 | hpi0_0
        · simp [hav0] at hk₀
        · exact hinact n (by simp [hpi0_0]) k₀ hk₀
      exact ⟨hact, hinact_all⟩

private lemma featLoop_alpha_preserved (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) (rho : Fin N → Fin K → ℝ) :
    ∀ (fuel : ℕ) (avail : Finset (Fin K)) (L : Fin N → Finset (Fin K))
      (piStar pi0 : List (Fin N)) (alphaLow1 alphaLast1 : ℝ) (steps : ℕ),
      1 ≤ steps →
      let out := featLoop g Pbar sigmaSq delta beta rho fuel
        avail L piStar pi0 alphaLow1 alphaLast1 steps
      out.alphaLow = alphaLow1 ∧ out.alphaLast = alphaLast1
  | 0, _, _, _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | fuel + 1, avail, L, piStar, pi0, alphaLow1, alphaLast1, steps, hsteps => by
    classical
    dsimp only
    simp only [featLoop]
    by_cases hcond : avail.Nonempty ∧ piStar ≠ []
    · rw [dite_eq_left hcond]
      have hne0 : steps ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
      exact featLoop_alpha_preserved g Pbar sigmaSq delta beta rho fuel _ _ _ _
        alphaLow1 alphaLast1 (steps + 1) (by omega)
    · rw [dite_eq_right hcond]
      exact ⟨rfl, rfl⟩

private lemma featLoop_iter1 [NeZero K] {g : Fin N → Fin K → ℝ}
    (hg : ∀ n k, 0 < g n k) (Pbar : Fin N → ℝ) (sigmaSq delta beta : ℝ)
    (hN : 1 ≤ N) (hNK : N ≤ K) (hP : ∀ n, 0 < Pbar n) (hsigma : 0 < sigmaSq) :
    let out := featLoop g Pbar sigmaSq delta beta (normGain g) (N + K + 1)
      Finset.univ (fun _ ↦ ∅) (List.finRange N) (List.finRange N) 0 0 0
    let bis := featBisection K (normGain g) Finset.univ (List.finRange N) delta
    out.alphaLow = bis.1 ∧
      out.alphaLast = bis.2.1 ∧
      ∀ i : Fin N, ∃ k ∈ out.carriers i, bis.1 ≤ normGain g i k := by
  classical
  dsimp only
  have hstar_ne : List.finRange N ≠ [] := by
    intro hemp
    have hlen : (List.finRange N).length = N := List.length_finRange
    rw [hemp, List.length_nil] at hlen
    omega
  have hcond1 : (Finset.univ : Finset (Fin K)).Nonempty ∧ List.finRange N ≠ [] :=
    ⟨Finset.univ_nonempty, hstar_ne⟩
  simp only [featLoop]
  rw [dite_eq_left hcond1]
  simp only [↓reduceIte, featStep]
  set bis := featBisection K (normGain g) Finset.univ (List.finRange N) delta
  have hbis := featBisection_invariant K (normGain g) Finset.univ (List.finRange N) delta
    (by simp [hNK]) (fun u _ k _ ↦ (normGain_pos hg u k).le)
  obtain ⟨hbis0, hbis_la, hbis_a1, hbis_perm, hbis_rank⟩ := hbis
  have hord_nodup : bis.2.2.1.Nodup := hbis_perm.nodup_iff.mpr (List.nodup_finRange N)
  have hord_len : bis.2.2.1.length = N := hbis_perm.length_eq.trans List.length_finRange
  set phB := featPhaseB g Pbar sigmaSq (normGain g) bis.2.2.1 Finset.univ
    (fun _ ↦ ∅) (List.finRange N) 0
  obtain ⟨hB_pi0, _, hB_qual⟩ := featPhaseB_iter1_quality g Pbar sigmaSq (normGain g) bis.1
    hP hsigma bis.2.2.1 0 Finset.univ Finset.univ (fun _ ↦ ∅) (List.finRange N) 0
    hord_nodup (Finset.Subset.refl _) (by simp) (by simp [hord_len, hNK])
    (fun i hi ↦ by simpa using hbis_rank i hi) (fun _ _ ↦ rfl)
  obtain ⟨_, _, hnd_star', hnd_pi0', hsub', hterm', hpw', hdisj', hunion',
    _, _, _, _⟩ :=
    featStep_core_preserves g Pbar sigmaSq delta beta (normGain g) Finset.univ
      (fun _ ↦ ∅) (List.finRange N) (List.finRange N)
      hstar_ne (List.nodup_finRange N) (List.nodup_finRange N) (fun _ h ↦ h)
      (fun _ _ _ _ _ ↦ by dsimp [Function.onFun]; exact Finset.disjoint_empty_left _)
      (fun _ ↦ Finset.disjoint_empty_left _)
      (by ext x; simp)
  have hcard_le : phB.1.card + phB.2.2.1.length ≤ N + K := by
    have h1 : phB.1.card ≤ K := by
      calc phB.1.card ≤ Fintype.card (Fin K) := Finset.card_le_univ _
        _ = K := Fintype.card_fin K
    have h2 : phB.2.2.1.length = N := by rw [hB_pi0, List.length_finRange]
    omega
  obtain ⟨_, _, _, _, ih_sub, _, _, _⟩ :=
    featLoop_core_invariant g Pbar sigmaSq delta beta (normGain g) (N + K)
      phB.1 phB.2.1 (featPhaseC g Pbar sigmaSq beta phB.1 phB.2.1 phB.2.2.1 phB.2.2.2)
      phB.2.2.1 bis.1 bis.2.1 1
      hcard_le hnd_star' hnd_pi0' hsub' hterm'
      hpw' hdisj' hunion' hbis0 hbis_la hbis_a1
  obtain ⟨hlow_eq, hlast_eq⟩ := featLoop_alpha_preserved g Pbar sigmaSq delta beta (normGain g)
    (N + K) phB.1 phB.2.1 (featPhaseC g Pbar sigmaSq beta phB.1 phB.2.1 phB.2.2.1 phB.2.2.2)
    phB.2.2.1 bis.1 bis.2.1 1 le_rfl
  refine ⟨hlow_eq, hlast_eq, fun i ↦ ?_⟩
  have hi_mem : i ∈ bis.2.2.1 := hbis_perm.mem_iff.mpr (List.mem_finRange i)
  obtain ⟨k, hk_phB, hk_le⟩ := hB_qual i hi_mem
  exact ⟨k, ih_sub i hk_phB, hk_le⟩

private lemma featRun_core (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) :
    let out := featRun g Pbar sigmaSq delta beta
    out.outerSteps ≤ N + K ∧
      (Set.univ : Set (Fin N)).PairwiseDisjoint out.carriers ∧
      (∀ n, Disjoint (out.carriers n) out.unassigned) ∧
      (⋃ n, (out.carriers n : Set (Fin K))) ∪ (out.unassigned : Set (Fin K)) = Set.univ ∧
      0 ≤ out.alphaLow ∧ out.alphaLow ≤ out.alphaLast ∧ out.alphaLast ≤ 1 := by
  dsimp only
  unfold featRun
  split_ifs with hK
  · dsimp only
    have : NeZero K := ⟨hK.ne'⟩
    have hterm0 : (List.finRange N = []) ↔
        ((Finset.univ : Finset (Fin K)) = ∅ ∨ List.finRange N = []) := by
      refine ⟨fun h ↦ Or.inr h, ?_⟩
      rintro (hav0 | hpi0)
      · exact absurd hav0 Finset.univ_nonempty.ne_empty
      · exact hpi0
    have hunion0 : (⋃ n : Fin N, ((∅ : Finset (Fin K)) : Set (Fin K))) ∪
        ((Finset.univ : Finset (Fin K)) : Set (Fin K)) = Set.univ := by
      ext x; simp
    obtain ⟨h1, h2, h3, h4, _, h5, h6, h7⟩ :=
      featLoop_core_invariant g Pbar sigmaSq delta beta (normGain g) (N + K + 1)
        Finset.univ (fun _ ↦ ∅) (List.finRange N) (List.finRange N) 0 0 0
        (by simp [Finset.card_univ, Fintype.card_fin, List.length_finRange]; omega)
        (List.nodup_finRange N) (List.nodup_finRange N)
        (fun _ h ↦ h) hterm0
        (fun _ _ _ _ _ ↦ by dsimp [Function.onFun]; exact Finset.disjoint_empty_left _)
        (fun _ ↦ Finset.disjoint_empty_left _)
        hunion0 le_rfl le_rfl zero_le_one
    have h1' : (featLoop g Pbar sigmaSq delta beta (normGain g) (N + K + 1)
        Finset.univ (fun _ ↦ ∅) (List.finRange N) (List.finRange N) 0 0 0).outerSteps ≤
        0 + K + N := by
      simpa [Finset.card_univ, Fintype.card_fin, List.length_finRange] using h1
    exact ⟨by omega, h2, h3, h4, h5, h6, h7⟩
  · have hK0 : K = 0 := Nat.eq_zero_of_not_pos hK
    dsimp only
    refine ⟨by omega,
      fun _ _ _ _ _ ↦ by dsimp [Function.onFun]; exact Finset.disjoint_empty_left _,
      fun _ ↦ Finset.disjoint_empty_left _, ?_, le_rfl, le_rfl, zero_le_one⟩
    ext x
    exact Fin.elim0 ⟨x.val, hK0 ▸ x.isLt⟩

/-- Total outer-loop iterations of `FEAT` never exceed $N + K$. -/
theorem feat_outerSteps_le (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) :
    featOuterSteps g Pbar sigmaSq delta beta ≤ N + K :=
  (featRun_core g Pbar sigmaSq delta beta).1

/-- Carrier subsets assigned by `FEAT` to distinct users are pairwise disjoint. -/
theorem feat_carriers_pairwiseDisjoint (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) :
    (Set.univ : Set (Fin N)).PairwiseDisjoint (featCarriers g Pbar sigmaSq delta beta) :=
  (featRun_core g Pbar sigmaSq delta beta).2.1

/-- Each user's assigned carrier set is disjoint from the remaining unassigned carriers. -/
theorem feat_carriers_disjoint_unassigned (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) (n : Fin N) :
    Disjoint (featCarriers g Pbar sigmaSq delta beta n)
      (featRun g Pbar sigmaSq delta beta).unassigned :=
  (featRun_core g Pbar sigmaSq delta beta).2.2.1 n

/-- Assigned carrier sets together with `unassigned` partition `Fin K`. -/
theorem feat_carriers_partition (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) :
    (⋃ n, (featCarriers g Pbar sigmaSq delta beta n : Set (Fin K))) ∪
      ((featRun g Pbar sigmaSq delta beta).unassigned : Set (Fin K)) = Set.univ :=
  (featRun_core g Pbar sigmaSq delta beta).2.2.2.1

theorem featAlphaLow_nonneg (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) :
    0 ≤ featAlphaLow g Pbar sigmaSq delta beta :=
  (featRun_core g Pbar sigmaSq delta beta).2.2.2.2.1

theorem featAlphaLow_le_featAlphaLast (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) :
    featAlphaLow g Pbar sigmaSq delta beta ≤ featAlphaLast g Pbar sigmaSq delta beta :=
  (featRun_core g Pbar sigmaSq delta beta).2.2.2.2.2.1

theorem featAlphaLast_le_one (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) :
    featAlphaLast g Pbar sigmaSq delta beta ≤ 1 :=
  (featRun_core g Pbar sigmaSq delta beta).2.2.2.2.2.2

private lemma featRun_waterfilling {g : Fin N → Fin K → ℝ} (hg : ∀ n k, 0 < g n k)
    (Pbar : Fin N → ℝ) (sigmaSq delta beta : ℝ) :
    let out := featRun g Pbar sigmaSq delta beta
    (∀ n, ∀ c ∈ out.carriers n,
      ((out.carriers n).card : ℝ) / g n c - Pbar n / sigmaSq <
        ∑ l ∈ out.carriers n, 1 / g n l) ∧
    (∀ k₀ ∈ out.unassigned, ∀ n,
      ∑ l ∈ out.carriers n, 1 / g n l ≤
        ((out.carriers n).card : ℝ) / g n k₀ - Pbar n / sigmaSq) := by
  dsimp only
  unfold featRun
  split_ifs with hK
  · have : NeZero K := ⟨hK.ne'⟩
    have hterm0 : (List.finRange N = []) ↔
        ((Finset.univ : Finset (Fin K)) = ∅ ∨ List.finRange N = []) := by
      refine ⟨fun h ↦ Or.inr h, ?_⟩
      rintro (hav0 | hpi0)
      · exact absurd hav0 Finset.univ_nonempty.ne_empty
      · exact hpi0
    have hunion0 : (⋃ n : Fin N, ((∅ : Finset (Fin K)) : Set (Fin K))) ∪
        ((Finset.univ : Finset (Fin K)) : Set (Fin K)) = Set.univ := by
      ext x; simp
    exact featLoop_waterfilling_invariant hg Pbar sigmaSq delta beta (N + K + 1)
      Finset.univ (fun _ ↦ ∅) (List.finRange N) (List.finRange N) 0 0 0
      (by simp [Finset.card_univ, Fintype.card_fin, List.length_finRange]; omega)
      (List.nodup_finRange N) (List.nodup_finRange N)
      (fun _ h ↦ h) hterm0
      (fun _ _ _ _ _ ↦ by dsimp [Function.onFun]; exact Finset.disjoint_empty_left _)
      (fun _ ↦ Finset.disjoint_empty_left _)
      hunion0 (fun _ _ hc ↦ by simp at hc) (fun _ _ hc ↦ by simp at hc)
      (fun _ hn ↦ by simp at hn)
  · have hK0 : K = 0 := Nat.eq_zero_of_not_pos hK
    dsimp only
    exact ⟨fun _ _ hc ↦ by simp at hc, fun k₀ ↦ Fin.elim0 ⟨k₀.val, hK0 ▸ k₀.isLt⟩⟩

/-- Active water-filling KKT condition for every carrier assigned to user `n` by `FEAT`:
because carriers are added in non-increasing order of $g_n^k$, every assigned carrier
$k \in \mathcal{L}_n$ strictly satisfies the marginal water-filling inequality at termination. -/
theorem feat_carriers_active_waterfilling {g : Fin N → Fin K → ℝ} {Pbar : Fin N → ℝ}
    {sigmaSq delta beta : ℝ} (hg : ∀ n k, 0 < g n k) (n : Fin N)
    {k : Fin K} (hk : k ∈ featCarriers g Pbar sigmaSq delta beta n) :
    ((featCarriers g Pbar sigmaSq delta beta n).card : ℝ) / g n k - Pbar n / sigmaSq <
      ∑ l ∈ featCarriers g Pbar sigmaSq delta beta n, 1 / g n l :=
  (featRun_waterfilling hg Pbar sigmaSq delta beta).1 n k hk

/-- Inactive water-filling KKT condition for any carrier $k_0$ left unassigned by `FEAT`:
every user $n$ was removed from $\pi_0$ in Phase B.2 and hence cannot gain marginal utility
by adding $k_0$ to $\mathcal{L}_n$. -/
theorem feat_unassigned_carriers_inactive {g : Fin N → Fin K → ℝ} {Pbar : Fin N → ℝ}
    {sigmaSq delta beta : ℝ} (hg : ∀ n k, 0 < g n k)
    {k₀ : Fin K} (hk₀ : ∀ n, k₀ ∉ featCarriers g Pbar sigmaSq delta beta n) (n : Fin N) :
    ∑ l ∈ featCarriers g Pbar sigmaSq delta beta n, 1 / g n l ≤
      ((featCarriers g Pbar sigmaSq delta beta n).card : ℝ) / g n k₀ - Pbar n / sigmaSq := by
  have hk₀_unass : k₀ ∈ (featRun g Pbar sigmaSq delta beta).unassigned := by
    have huniv : k₀ ∈ (⋃ m, (featCarriers g Pbar sigmaSq delta beta m : Set (Fin K))) ∪
        ((featRun g Pbar sigmaSq delta beta).unassigned : Set (Fin K)) := by
      rw [feat_carriers_partition]
      exact Set.mem_univ k₀
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_coe] at huniv
    rcases huniv with ⟨m, hm⟩ | hun
    · exact absurd hm (hk₀ m)
    · exact hun
  exact (featRun_waterfilling hg Pbar sigmaSq delta beta).2 k₀ hk₀_unass n

/-- First-iteration carrier quality guarantee (`Proposition 2` setup in `arXiv:2206.10211v1`):
when $1 \le N \le K$, $\delta > 0$, $\overline{P}_n > 0$, $\sigma^2 > 0$, and $g_n^k > 0$, every
user $i$ receives a carrier $k \in \mathcal{L}_i$ with normalized gain at least
`featAlphaLow`, and `0 < featAlphaLow` whenever $\delta < \min_{n,k} \rho_n^k$. -/
private lemma featRun_eq_featLoop_of_pos (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) (hK : 0 < K) :
    have : NeZero K := ⟨hK.ne'⟩
    featRun g Pbar sigmaSq delta beta =
      featLoop g Pbar sigmaSq delta beta (normGain g) (N + K + 1)
        Finset.univ (fun _ ↦ ∅) (List.finRange N) (List.finRange N) 0 0 0 := by
  unfold featRun
  exact dite_eq_left hK

/-- First-iteration carrier quality guarantee (`Proposition 2` setup in `arXiv:2206.10211v1`):
when $1 \le N \le K$, $\delta > 0$, $\overline{P}_n > 0$, $\sigma^2 > 0$, and $g_n^k > 0$, every
user $i$ receives a carrier $k \in \mathcal{L}_i$ with normalized gain at least
`featAlphaLow`, and `0 < featAlphaLow` whenever $\delta < \min_{n,k} \rho_n^k$. -/
theorem feat_iter1_carrier_quality {g : Fin N → Fin K → ℝ} {Pbar : Fin N → ℝ}
    {sigmaSq delta beta : ℝ}
    (hg : ∀ n k, 0 < g n k) (hP : ∀ n, 0 < Pbar n) (hsigma : 0 < sigmaSq)
    (hN : 1 ≤ N) (hNK : N ≤ K) (hdelta : 0 < delta) :
    have : NeZero K := ⟨by omega⟩
    (∀ i : Fin N, ∃ k ∈ featCarriers g Pbar sigmaSq delta beta i,
      featAlphaLow g Pbar sigmaSq delta beta ≤ normGain g i k) ∧
    ((∀ n k, delta < normGain g n k) → 0 < featAlphaLow g Pbar sigmaSq delta beta) := by
  have hK : 0 < K := by omega
  have : NeZero K := ⟨hK.ne'⟩
  have hrun := featRun_eq_featLoop_of_pos g Pbar sigmaSq delta beta hK
  obtain ⟨hlow_eq, _, hqual⟩ := featLoop_iter1 hg Pbar sigmaSq delta beta hN hNK hP hsigma
  rw [featCarriers_def, featAlphaLow_def, hrun, hlow_eq]
  refine ⟨hqual, fun hmin ↦ ?_⟩
  have hdelta1 : delta ≤ 1 :=
    (hmin ⟨0, hN⟩ ⟨0, hK⟩).le.trans (normGain_le_one hg ⟨0, hN⟩ ⟨0, hK⟩)
  exact featBisection_lo_pos K (normGain g) Finset.univ (List.finRange N) hdelta hdelta1
    (by simp [hNK]) (fun u _ k _ ↦ (hmin u k).le)

/-- For $1 \le N \le K$, `featAlphaLow` equals the first-round bisection lower threshold. -/
theorem feat_alphaLow_eq_bisection {g : Fin N → Fin K → ℝ} {Pbar : Fin N → ℝ}
    {sigmaSq delta beta : ℝ}
    (hg : ∀ n k, 0 < g n k) (hP : ∀ n, 0 < Pbar n) (hsigma : 0 < sigmaSq)
    (hN : 1 ≤ N) (hNK : N ≤ K) :
    have : NeZero K := ⟨by omega⟩
    featAlphaLow g Pbar sigmaSq delta beta =
      (featBisection K (normGain g) Finset.univ (List.finRange N) delta).1 := by
  have hK : 0 < K := by omega
  have : NeZero K := ⟨hK.ne'⟩
  have hrun := featRun_eq_featLoop_of_pos g Pbar sigmaSq delta beta hK
  obtain ⟨hlow_eq, _, _⟩ := featLoop_iter1 hg Pbar sigmaSq delta beta hN hNK hP hsigma
  rw [featAlphaLow_def, hrun, hlow_eq]

/-- For $1 \le N \le K$, `featAlphaLast` equals the first-round final bisection midpoint. -/
theorem feat_alphaLast_eq_bisection {g : Fin N → Fin K → ℝ} {Pbar : Fin N → ℝ}
    {sigmaSq delta beta : ℝ}
    (hg : ∀ n k, 0 < g n k) (hP : ∀ n, 0 < Pbar n) (hsigma : 0 < sigmaSq)
    (hN : 1 ≤ N) (hNK : N ≤ K) :
    have : NeZero K := ⟨by omega⟩
    featAlphaLast g Pbar sigmaSq delta beta =
      (featBisection K (normGain g) Finset.univ (List.finRange N) delta).2.1 := by
  have hK : 0 < K := by omega
  have : NeZero K := ⟨hK.ne'⟩
  have hrun := featRun_eq_featLoop_of_pos g Pbar sigmaSq delta beta hK
  obtain ⟨_, hlast_eq, _⟩ := featLoop_iter1 hg Pbar sigmaSq delta beta hN hNK hP hsigma
  rw [featAlphaLast_def, hrun, hlast_eq]

private noncomputable def featStepExecOps (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta : ℝ) (rho : Fin N → Fin K → ℝ)
    (avail : Finset (Fin K)) (L : Fin N → Finset (Fin K))
    (piStar pi0 : List (Fin N)) : ℕ :=
  let bis := featBisection K rho avail piStar delta
  let phaseB := featPhaseB g Pbar sigmaSq rho bis.2.2.1 avail L pi0 0
  featPhaseAExecOps K rho avail piStar delta +
    featPhaseBExecOps g Pbar sigmaSq rho bis.2.2.1 avail L pi0 0 +
    featPhaseCExecOps phaseB.1 phaseB.2.1 phaseB.2.2.1

private lemma featStepExecOps_le (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta : ℝ) (rho : Fin N → Fin K → ℝ)
    (avail : Finset (Fin K)) (L : Fin N → Finset (Fin K))
    (piStar pi0 : List (Fin N))
    (hN : 1 ≤ N) (hNK : N ≤ K)
    (hnodup_star : piStar.Nodup) (hnodup_pi0 : pi0.Nodup) :
    featStepExecOps g Pbar sigmaSq delta rho avail L piStar pi0 ≤
      (5 * featBisectionSteps delta + 13) * N * K * (Nat.clog 2 (K + 2) + 1) := by
  unfold featStepExecOps
  set bis := featBisection K rho avail piStar delta
  set phaseB := featPhaseB g Pbar sigmaSq rho bis.2.2.1 avail L pi0 0
  have hstar_len : piStar.length ≤ N := by
    have hcard := List.toFinset_card_of_nodup hnodup_star
    have hle : piStar.toFinset.card ≤ Fintype.card (Fin N) := Finset.card_le_univ _
    rw [hcard, Fintype.card_fin] at hle
    exact hle
  have hpi0_len : pi0.length ≤ N := by
    have hcard := List.toFinset_card_of_nodup hnodup_pi0
    have hle : pi0.toFinset.card ≤ Fintype.card (Fin N) := Finset.card_le_univ _
    rw [hcard, Fintype.card_fin] at hle
    exact hle
  have hbis_perm := (featBisection_perm_and_bounds K rho avail piStar delta).2.2.2
  have hbis_len : bis.2.2.1.length ≤ N := by
    rw [hbis_perm.length_eq]
    exact hstar_len
  have hphB_sub := featPhaseB_pi0_sublist g Pbar sigmaSq rho bis.2.2.1 avail L pi0 0
  have hphB_len : phaseB.2.2.1.length ≤ N := hphB_sub.length_le.trans hpi0_len
  have hK1 : 1 ≤ K := by omega
  have hNK_1 : 1 ≤ N * K := Nat.mul_pos hN hK1
  have hA := featPhaseAExecOps_le K rho avail piStar delta
  have hB := featPhaseBExecOps_le g Pbar sigmaSq rho bis.2.2.1 avail L pi0 0
  have hC := featPhaseCExecOps_le phaseB.1 phaseB.2.1 phaseB.2.2.1
  have hclog_pos : 1 ≤ Nat.clog 2 (K + 2) + 1 := Nat.succ_pos _
  have hclog_mono : Nat.clog 2 (phaseB.2.2.1.length + 2) ≤ Nat.clog 2 (K + 2) :=
    Nat.clog_mono_right 2 (by omega)
  have hA1 : piStar.length * (K * Nat.clog 2 (K + 2)) ≤ N * K * (Nat.clog 2 (K + 2) + 1) := by
    calc piStar.length * (K * Nat.clog 2 (K + 2))
        ≤ N * (K * Nat.clog 2 (K + 2)) := Nat.mul_le_mul_right _ hstar_len
      _ = N * K * Nat.clog 2 (K + 2) := by ring
      _ ≤ N * K * (Nat.clog 2 (K + 2) + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hA2_inner : piStar.length * (2 * K + 1) + K + 1 ≤ 5 * (N * K) := by
    have h1 : piStar.length * (2 * K + 1) ≤ N * (2 * K + K) :=
      Nat.mul_le_mul hstar_len (by omega)
    have h2 : K + 1 ≤ 2 * (N * K) := by nlinarith
    nlinarith
  have hA2 : featBisectionSteps delta * (piStar.length * (2 * K + 1) + K + 1) ≤
      5 * featBisectionSteps delta * (N * K * (Nat.clog 2 (K + 2) + 1)) := by
    calc featBisectionSteps delta * (piStar.length * (2 * K + 1) + K + 1)
        ≤ featBisectionSteps delta * (5 * (N * K)) := Nat.mul_le_mul_left _ hA2_inner
      _ = 5 * featBisectionSteps delta * (N * K) := by ring
      _ ≤ 5 * featBisectionSteps delta * (N * K * (Nat.clog 2 (K + 2) + 1)) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hclog_pos)
  have hB1 : bis.2.2.1.length * (3 * K + N + 1) ≤
      5 * (N * K * (Nat.clog 2 (K + 2) + 1)) := by
    have h1 : bis.2.2.1.length * (3 * K + N + 1) ≤ N * (5 * K) :=
      Nat.mul_le_mul hbis_len (by omega)
    calc bis.2.2.1.length * (3 * K + N + 1)
        ≤ 5 * (N * K) := by nlinarith
      _ ≤ 5 * (N * K * (Nat.clog 2 (K + 2) + 1)) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hclog_pos)
  have hC1 : phaseB.2.2.1.length * (K + 4 + Nat.clog 2 (phaseB.2.2.1.length + 2)) + 1 ≤
      7 * (N * K * (Nat.clog 2 (K + 2) + 1)) := by
    have h1 : phaseB.2.2.1.length * (K + 4 + Nat.clog 2 (phaseB.2.2.1.length + 2)) ≤
        N * (K + 4 + Nat.clog 2 (K + 2)) := Nat.mul_le_mul hphB_len (by omega)
    have h2 : N * (K + 4) + 1 ≤ 6 * (N * K) := by nlinarith
    have h3 : N * Nat.clog 2 (K + 2) ≤ N * K * (Nat.clog 2 (K + 2) + 1) := by
      have hmul3 : Nat.clog 2 (K + 2) ≤ K * (Nat.clog 2 (K + 2) + 1) := by
        calc Nat.clog 2 (K + 2)
            ≤ 1 * (Nat.clog 2 (K + 2) + 1) := by omega
          _ ≤ K * (Nat.clog 2 (K + 2) + 1) := Nat.mul_le_mul_right _ hK1
      calc N * Nat.clog 2 (K + 2)
          ≤ N * (K * (Nat.clog 2 (K + 2) + 1)) := Nat.mul_le_mul_left _ hmul3
        _ = N * K * (Nat.clog 2 (K + 2) + 1) := by ring
    have h4 : 6 * (N * K) ≤ 6 * (N * K * (Nat.clog 2 (K + 2) + 1)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hclog_pos)
    have h5 : N * (K + 4 + Nat.clog 2 (K + 2)) + 1 =
        (N * (K + 4) + 1) + N * Nat.clog 2 (K + 2) := by ring
    omega
  calc featPhaseAExecOps K rho avail piStar delta +
        featPhaseBExecOps g Pbar sigmaSq rho bis.2.2.1 avail L pi0 0 +
        featPhaseCExecOps phaseB.1 phaseB.2.1 phaseB.2.2.1
      ≤ (N * K * (Nat.clog 2 (K + 2) + 1) +
          5 * featBisectionSteps delta * (N * K * (Nat.clog 2 (K + 2) + 1))) +
          5 * (N * K * (Nat.clog 2 (K + 2) + 1)) +
          7 * (N * K * (Nat.clog 2 (K + 2) + 1)) := by omega
    _ = (5 * featBisectionSteps delta + 13) * N * K * (Nat.clog 2 (K + 2) + 1) := by ring

private noncomputable def featLoopExecOps (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) (rho : Fin N → Fin K → ℝ) :
    ℕ → Finset (Fin K) → (Fin N → Finset (Fin K)) → List (Fin N) → List (Fin N) → ℕ
  | 0, _, _, _, _ => 0
  | fuel + 1, avail, L, piStar, pi0 => by
    classical
    exact if avail.Nonempty ∧ piStar ≠ [] then
      let st := featStep g Pbar sigmaSq delta beta rho avail L piStar pi0
      featStepExecOps g Pbar sigmaSq delta rho avail L piStar pi0 +
        featLoopExecOps g Pbar sigmaSq delta beta rho fuel st.1 st.2.1 st.2.2.1 st.2.2.2.1
    else
      0

private lemma featLoopExecOps_le (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) (rho : Fin N → Fin K → ℝ)
    (hN : 1 ≤ N) (hNK : N ≤ K) :
    ∀ (fuel : ℕ) (avail : Finset (Fin K)) (L : Fin N → Finset (Fin K))
      (piStar pi0 : List (Fin N)),
      avail.card + pi0.length ≤ fuel →
      piStar.Nodup →
      pi0.Nodup →
      (∀ u ∈ piStar, u ∈ pi0) →
      (Set.univ : Set (Fin N)).PairwiseDisjoint L →
      (∀ n, Disjoint (L n) avail) →
      (⋃ n, (L n : Set (Fin K))) ∪ (avail : Set (Fin K)) = Set.univ →
      featLoopExecOps g Pbar sigmaSq delta beta rho fuel avail L piStar pi0 ≤
        (avail.card + pi0.length) *
          ((5 * featBisectionSteps delta + 13) * N * K * (Nat.clog 2 (K + 2) + 1))
  | 0, avail, _, _, pi0, hfuel, _, _, _, _, _, _ => by simp [featLoopExecOps]
  | fuel + 1, avail, L, piStar, pi0, hfuel, hnodup_star, hnodup_pi0, hsub_star,
      hpw, hdisj, hunion => by
    classical
    dsimp only [featLoopExecOps]
    split_ifs with hcond
    · set st := featStep g Pbar sigmaSq delta beta rho avail L piStar pi0
      have hstep := featStepExecOps_le g Pbar sigmaSq delta rho avail L piStar pi0
        hN hNK hnodup_star hnodup_pi0
      obtain ⟨hmet, _, hnd_star', hnd_pi0', hsub', _, hpw', hdisj', hunion', _⟩ :=
        featStep_core_preserves g Pbar sigmaSq delta beta rho avail L piStar pi0
          hcond.2 hnodup_star hnodup_pi0 hsub_star hpw hdisj hunion
      change st.1.card + st.2.2.2.1.length < avail.card + pi0.length at hmet
      have hrec := featLoopExecOps_le g Pbar sigmaSq delta beta rho hN hNK fuel
        st.1 st.2.1 st.2.2.1 st.2.2.2.1 (by omega) hnd_star' hnd_pi0' hsub' hpw' hdisj' hunion'
      set C := (5 * featBisectionSteps delta + 13) * N * K * (Nat.clog 2 (K + 2) + 1)
      have hle_mul : (st.1.card + st.2.2.2.1.length) * C + C ≤ (avail.card + pi0.length) * C := by
        have h1 : st.1.card + st.2.2.2.1.length + 1 ≤ avail.card + pi0.length := hmet
        calc (st.1.card + st.2.2.2.1.length) * C + C
            = (st.1.card + st.2.2.2.1.length + 1) * C := by ring
          _ ≤ (avail.card + pi0.length) * C := Nat.mul_le_mul_right C h1
      omega
    · exact Nat.zero_le _

/-- Total executed operation count across all outer iterations and inner phases of `featRun`. -/
noncomputable def featExecOps (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) : ℕ :=
  if hK : 0 < K then
    have : NeZero K := ⟨hK.ne'⟩
    featLoopExecOps g Pbar sigmaSq delta beta (normGain g) (N + K + 1)
      Finset.univ (fun _ ↦ ∅) (List.finRange N) (List.finRange N)
  else
    0

/-- Explicit non-asymptotic $O(N K^2 \log K)$ upper bound on the executed operation count
`featExecOps` of `FEAT` when $1 \le N \le K$. -/
theorem featExecOps_le (g : Fin N → Fin K → ℝ) (Pbar : Fin N → ℝ)
    (sigmaSq delta beta : ℝ) (hN : 1 ≤ N) (hNK : N ≤ K) :
    featExecOps g Pbar sigmaSq delta beta ≤
      2 * (5 * featBisectionSteps delta + 13) * N * K ^ 2 * (Nat.clog 2 (K + 2) + 1) := by
  have hK : 0 < K := by omega
  have : NeZero K := ⟨hK.ne'⟩
  unfold featExecOps
  rw [dite_eq_left hK]
  have hunion0 : (⋃ n : Fin N, ((∅ : Finset (Fin K)) : Set (Fin K))) ∪
      ((Finset.univ : Finset (Fin K)) : Set (Fin K)) = Set.univ := by
    ext x; simp
  have hbound := featLoopExecOps_le g Pbar sigmaSq delta beta (normGain g) hN hNK (N + K + 1)
    Finset.univ (fun _ ↦ ∅) (List.finRange N) (List.finRange N)
    (by simp [Finset.card_univ, Fintype.card_fin, List.length_finRange]; omega)
    (List.nodup_finRange N) (List.nodup_finRange N) (fun _ h ↦ h)
    (fun _ _ _ _ _ ↦ by dsimp [Function.onFun]; exact Finset.disjoint_empty_left _)
    (fun _ ↦ Finset.disjoint_empty_left _)
    hunion0
  simp only [Finset.card_univ, Fintype.card_fin, List.length_finRange] at hbound
  have hNK_le : K + N ≤ 2 * K := by omega
  calc featLoopExecOps g Pbar sigmaSq delta beta (normGain g) (N + K + 1)
        Finset.univ (fun _ ↦ ∅) (List.finRange N) (List.finRange N)
      ≤ (K + N) * ((5 * featBisectionSteps delta + 13) * N * K * (Nat.clog 2 (K + 2) + 1)) :=
        hbound
    _ ≤ (2 * K) * ((5 * featBisectionSteps delta + 13) * N * K * (Nat.clog 2 (K + 2) + 1)) :=
        Nat.mul_le_mul_right _ hNK_le
    _ = 2 * (5 * featBisectionSteps delta + 13) * N * K ^ 2 * (Nat.clog 2 (K + 2) + 1) := by ring

end MainLoop

end Papers.arxiv_2206_10211
