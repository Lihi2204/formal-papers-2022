module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Kitamura, "Semilinear wave
   equations of derivative type with characteristic weights in one space dimension",
   arXiv:2211.12295 (v2), https://arxiv.org/abs/2211.12295v2. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2211_12295.Defs
public import Papers.arxiv_2211_12295.LifespanBound

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Papers.arxiv_2211_12295.BlowupODE
import Papers.arxiv_2211_12295.BlowupPointwise
import Papers.arxiv_2211_12295.ClassicalSupport
import Papers.arxiv_2211_12295.ExistenceClassical

/-!
# Lifespan Upper Bounds and Finite-Time Blowup (`arXiv:2211.12295v2`, Theorem 2.2)

This module unifies the ODE comparison (`BlowupODE`) and double-characteristic pointwise
iteration (`BlowupPointwise`) blowup theorems into the four-regime lifespan upper bound of
**Theorem 2.2** (`thm:upper-bound`, eq. `(2.17)` in `arXiv:2211.12295v2`), gives the unconditional
`C²` classical-solution blowup corollary (via finite speed of propagation in `ClassicalSupport`),
constructs a smooth compactly supported positive-integral initial data pair to verify joint
non-vacuity of the main existence and blowup theorems, and gives a formal counterexample refuting
the literal `-p(1+a)+b` sign typo in Proposition 5.2 (`prop:2`).

## Main declarations

* `Papers.arxiv_2211_12295.lifespanUpperBound`,
  `Papers.arxiv_2211_12295.ExceedsLifespanUpperBound`,
  `Papers.arxiv_2211_12295.exceedsLifespanUpperBound_iff`: unified four-regime lifespan
  upper-bound threshold `(2.17)` and its regime equivalence.
* `Papers.arxiv_2211_12295.blowup_within_upper_bound_continuous`,
  `Papers.arxiv_2211_12295.blowup_within_upper_bound`: **Theorem 2.2** (`thm:upper-bound`)
  showing nonexistence of cone-supported derivative-integral solutions above the upper lifespan.
* `Papers.arxiv_2211_12295.classicalWaveSol_blowup_within_upper_bound`: unconditional
  nonexistence of `C²` classical solutions above the upper lifespan (deriving cone support from
  `ClassicalSupport.integralDerivSol_of_classicalSolution'`).
* `Papers.arxiv_2211_12295.bumpVelocity`, `Papers.arxiv_2211_12295.upper_bound_nonvacuous`,
  `Papers.arxiv_2211_12295.main_theorems_jointly_nonvacuous`,
  `Papers.arxiv_2211_12295.subquadratic_classical_nonvacuous`: concrete `C² × C¹`
  non-vacuity witnesses for Theorems 2.1 and 2.2 (including `1 < p < 2`).
* `Papers.arxiv_2211_12295.prop2_sign_typo_counterexample`: refutation of the literal
  `-p(1+a)+b` denominator printed in Proposition 5.2 (`main.tex:1513`, eq. `(5.6)`).

## Source correspondence

* Shunsuke Kitamura, "Semilinear wave equations of derivative type with characteristic weights
  in one space dimension", `arXiv:2211.12295v2`, Section 2 (Theorem 2.2)
  and Section 5 (Proposition 5.2).

## Formalization notes

* `prop2_sign_typo_counterexample` refutes the literal `-p(1+a)+b` denominator in Proposition 5.2
  (`main.tex:1513`) at `(p, a, b, R) = (2, 0, -3, 1)` against the Theorem 2.1 classical solution.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_12295

open MeasureTheory Set

/-! ### 1. Unified four-regime upper-bound threshold -/

section UpperBoundThreshold

/-- Finite lifespan upper-bound threshold across the four blowup regimes of Theorem 2.2
(`thm:upper-bound`, eq. `(2.17)` in `arXiv:2211.12295v2`). -/
@[expose] def lifespanUpperBound (p a b eps C : ℝ) : ℝ :=
  if a = 0 ∧ -p ≤ b then Real.exp (C * eps ^ (-(p - 1)))
  else if 0 < a ∧ p * (1 + a) + b = 0 then Real.exp (C * eps ^ (-p * (p - 1)))
  else if a < 0 ∧ -p ≤ b then C * eps ^ (-(p - 1) / (-a))
  else C * eps ^ (-p * (p - 1) / (-p * (1 + a) - b))

/-- Definitional expansion of `lifespanUpperBound`. -/
theorem lifespanUpperBound_def (p a b eps C : ℝ) :
    lifespanUpperBound p a b eps C =
      if a = 0 ∧ -p ≤ b then Real.exp (C * eps ^ (-(p - 1)))
      else if 0 < a ∧ p * (1 + a) + b = 0 then Real.exp (C * eps ^ (-p * (p - 1)))
      else if a < 0 ∧ -p ≤ b then C * eps ^ (-(p - 1) / (-a))
      else C * eps ^ (-p * (p - 1) / (-p * (1 + a) - b)) :=
  rfl

/-- Agreement between the upper-bound threshold `(2.17)` and the lower-bound threshold `(2.15)`. -/
theorem lifespanUpperBound_eq_lifespanLowerBound (p a b eps C : ℝ) :
    lifespanUpperBound p a b eps C = lifespanLowerBound p a b eps C :=
  rfl

/-- Positivity of `lifespanUpperBound p a b eps C` when `0 < eps` and `0 < C`. -/
theorem lifespanUpperBound_pos {p a b eps C : ℝ} (heps : 0 < eps) (hC : 0 < C) :
    0 < lifespanUpperBound p a b eps C := by
  unfold lifespanUpperBound
  split_ifs
  · exact Real.exp_pos _
  · exact Real.exp_pos _
  · exact mul_pos hC (Real.rpow_pos_of_pos heps _)
  · exact mul_pos hC (Real.rpow_pos_of_pos heps _)

/-- Condition that `(a, b)` lies outside the global-existence quadrant and `T` reaches or exceeds
the finite blowup threshold `lifespanUpperBound p a b eps C` of Theorem 2.2 (`thm:upper-bound`). -/
@[expose] def ExceedsLifespanUpperBound (p a b eps C T : ℝ) : Prop :=
  ¬ (0 < a ∧ 0 < p * (1 + a) + b) ∧ lifespanUpperBound p a b eps C ≤ T

/-- Definitional expansion of `ExceedsLifespanUpperBound`. -/
theorem exceedsLifespanUpperBound_def (p a b eps C T : ℝ) :
    ExceedsLifespanUpperBound p a b eps C T =
      (¬ (0 < a ∧ 0 < p * (1 + a) + b) ∧ lifespanUpperBound p a b eps C ≤ T) :=
  rfl

/-- Characterization of `ExceedsLifespanUpperBound` across the four mutually exclusive regimes of
eq. `(2.17)` when `1 < p`. -/
@[simp, grind =]
theorem exceedsLifespanUpperBound_iff {p a b eps C T : ℝ} (hp : 1 < p) :
    ExceedsLifespanUpperBound p a b eps C T ↔
      (a = 0 ∧ -p ≤ b ∧ Real.exp (C * eps ^ (-(p - 1))) ≤ T) ∨
        (0 < a ∧ p * (1 + a) + b = 0 ∧ Real.exp (C * eps ^ (-p * (p - 1))) ≤ T) ∨
        (a < 0 ∧ -p ≤ b ∧ C * eps ^ (-(p - 1) / (-a)) ≤ T) ∨
        (p * (1 + a) + b < 0 ∧ b < -p ∧ C * eps ^ (-p * (p - 1) / (-p * (1 + a) - b)) ≤ T) := by
  unfold ExceedsLifespanUpperBound lifespanUpperBound
  constructor
  · rintro ⟨hnot, hT⟩
    by_cases h1 : a = 0 ∧ -p ≤ b
    · rw [ite_eq_left h1] at hT
      exact Or.inl ⟨h1.1, h1.2, hT⟩
    · by_cases h2 : 0 < a ∧ p * (1 + a) + b = 0
      · rw [ite_eq_right h1, ite_eq_left h2] at hT
        exact Or.inr (Or.inl ⟨h2.1, h2.2, hT⟩)
      · by_cases h3 : a < 0 ∧ -p ≤ b
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at hT
          exact Or.inr (Or.inr (Or.inl ⟨h3.1, h3.2, hT⟩))
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at hT
          have hb_lt : b < -p := by
            rcases lt_trichotomy a 0 with ha | rfl | ha
            · exact lt_of_not_ge fun hge ↦ h3 ⟨ha, hge⟩
            · exact lt_of_not_ge fun hge ↦ h1 ⟨rfl, hge⟩
            · have hle0 : p * (1 + a) + b ≤ 0 :=
                le_of_not_gt fun hgt ↦ hnot ⟨ha, hgt⟩
              have hlt0 : p * (1 + a) + b < 0 :=
                lt_of_le_of_ne hle0 fun heq ↦ h2 ⟨ha, heq⟩
              nlinarith
          have hab_lt : p * (1 + a) + b < 0 := by
            rcases le_or_gt a 0 with ha | ha
            · have hpa : p * (1 + a) ≤ p := by nlinarith
              linarith
            · have hle0 : p * (1 + a) + b ≤ 0 :=
                le_of_not_gt fun hgt ↦ hnot ⟨ha, hgt⟩
              exact lt_of_le_of_ne hle0 fun heq ↦ h2 ⟨ha, heq⟩
          exact Or.inr (Or.inr (Or.inr ⟨hab_lt, hb_lt, hT⟩))
  · rintro (⟨rfl, hb, hT⟩ | ⟨ha, hab, hT⟩ | ⟨ha, hb, hT⟩ | ⟨hab, hb, hT⟩)
    · refine ⟨fun h ↦ lt_irrefl _ h.1, ?_⟩
      simpa [hb] using hT
    · refine ⟨fun h ↦ by linarith [h.2], ?_⟩
      have h1 : ¬ (a = 0 ∧ -p ≤ b) := fun h ↦ by linarith [h.1]
      simpa [h1, ha, hab] using hT
    · refine ⟨fun h ↦ by linarith [h.1], ?_⟩
      have h1 : ¬ (a = 0 ∧ -p ≤ b) := fun h ↦ by linarith [h.1]
      have h2 : ¬ (0 < a ∧ p * (1 + a) + b = 0) := fun h ↦ by linarith [h.1]
      simpa [h1, h2, ha, ha.ne, hb] using hT
    · refine ⟨fun h ↦ by linarith [h.2], ?_⟩
      have h1 : ¬ (a = 0 ∧ -p ≤ b) := fun h ↦ by linarith [h.2]
      have h2 : ¬ (0 < a ∧ p * (1 + a) + b = 0) := fun h ↦ by linarith [h.2]
      have h3 : ¬ (a < 0 ∧ -p ≤ b) := fun h ↦ by linarith [h.2]
      simpa [h1, h2, h3] using hT

end UpperBoundThreshold

/-! ### 2. Theorem 2.2: Unified finite-time blowup above the lifespan upper bound -/

section MainUpperBound

private lemma intervalIntegral_eq_integral_of_tsupport_subset {R : ℝ} (hR : 1 ≤ R)
    {g : ℝ → ℝ} (hg_supp : tsupport g ⊆ Set.Icc (-R) R) :
    ∫ x in (-R)..R, g x = ∫ x : ℝ, g x := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  exact Function.notMem_support.mp fun hmem ↦ hx (hg_supp (subset_tsupport g hmem))

/-- **Theorem 2.2 (continuous velocity / `C¹` displacement version)**: for `1 < p`, `1 ≤ R`,
any parameter pair `(a, b)` outside the global-existence quadrant, and any continuous velocity
`g` supported in `[-R, R]` with `0 < ∫ x : ℝ, g x`, there exist constants `eps2 > 0` and
`C > 0` independent of `f`, `eps`, and `T` such that no cone-supported derivative integral
solution exists whenever `0 < eps ≤ eps2`, `0 < T`, and `ExceedsLifespanUpperBound p a b eps C T`
for any `f ∈ C¹(ℝ)` supported in `[-R, R]`. -/
theorem blowup_within_upper_bound_continuous {p a b R : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hab : ¬ (0 < a ∧ 0 < p * (1 + a) + b))
    {g : ℝ → ℝ} (hg : Continuous g) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (hg_pos : 0 < ∫ x : ℝ, g x) :
    ∃ eps2 C : ℝ, 0 < eps2 ∧ 0 < C ∧
      ∀ {eps T : ℝ}, 0 < eps → eps ≤ eps2 → 0 < T →
        ExceedsLifespanUpperBound p a b eps C T →
        ∀ {f : ℝ → ℝ}, ContDiff ℝ 1 f → tsupport f ⊆ Set.Icc (-R) R →
        ∀ {U : ℝ → ℝ → ℝ}, ¬ IsIntegralDerivSol p a b eps R T f g U := by
  have hg_int : 0 < ∫ x in (-R)..R, g x := by
    rwa [intervalIntegral_eq_integral_of_tsupport_subset hR hg_supp]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases le_or_gt (-p) b with hb | hb
    · obtain ⟨eps1, C, heps1, hC, hmain⟩ :=
        blowup_of_a_le_zero_integral_univ (p := p) (a := a) (b := b) (R := R)
          hp hR ha.le hg hg_supp hg_pos
      refine ⟨eps1, C, heps1, hC, fun {eps T} heps heps_le hT hex {f} hf hf_supp {U} ↦ ?_⟩
      rcases (exceedsLifespanUpperBound_iff hp).mp hex with
        ⟨ha0, _⟩ | ⟨ha0, _⟩ | ⟨_, _, hbound⟩ | ⟨_, hb_lt, _⟩
      · exact False.elim (ha.ne ha0)
      · exact False.elim (by linarith)
      · exact hmain heps heps_le hT (by rw [ite_eq_left ha]; exact hbound) hf hf_supp
      · exact False.elim (by linarith)
    · have hab_neg : p * (1 + a) + b < 0 := by nlinarith
      obtain ⟨eps2, C, heps2, hC, hmain⟩ :=
        blowup_of_subcritical_general (p := p) (a := a) (b := b) (R := R)
          hp hR hab_neg.le hg hg_supp hg_int
      refine ⟨eps2, C, heps2, hC, fun {eps T} heps heps_le hT hex {f} hf hf_supp {U} ↦ ?_⟩
      rcases (exceedsLifespanUpperBound_iff hp).mp hex with
        ⟨ha0, _⟩ | ⟨ha0, _⟩ | ⟨_, hge, _⟩ | ⟨_, _, hbound⟩
      · exact False.elim (ha.ne ha0)
      · exact False.elim (by linarith)
      · exact False.elim (by linarith)
      · exact hmain heps heps_le hT (by rw [ite_eq_right hab_neg.ne]; exact hbound) hf hf_supp
  · rcases le_or_gt (-p) b with hb | hb
    · obtain ⟨eps1, C, heps1, hC, hmain⟩ :=
        blowup_of_a_le_zero_integral_univ (p := p) (a := 0) (b := b) (R := R)
          hp hR le_rfl hg hg_supp hg_pos
      refine ⟨eps1, C, heps1, hC, fun {eps T} heps heps_le hT hex {f} hf hf_supp {U} ↦ ?_⟩
      rcases (exceedsLifespanUpperBound_iff hp).mp hex with
        ⟨_, _, hbound⟩ | ⟨ha0, _⟩ | ⟨ha0, _⟩ | ⟨_, hb_lt, _⟩
      · exact hmain heps heps_le hT (by rw [ite_eq_right (lt_irrefl (0 : ℝ))]; exact hbound)
          hf hf_supp
      · exact False.elim (lt_irrefl _ ha0)
      · exact False.elim (lt_irrefl _ ha0)
      · exact False.elim (by linarith)
    · have hab_neg : p * (1 + (0 : ℝ)) + b < 0 := by linarith
      obtain ⟨eps2, C, heps2, hC, hmain⟩ :=
        blowup_of_subcritical_general (p := p) (a := 0) (b := b) (R := R)
          hp hR hab_neg.le hg hg_supp hg_int
      refine ⟨eps2, C, heps2, hC, fun {eps T} heps heps_le hT hex {f} hf hf_supp {U} ↦ ?_⟩
      rcases (exceedsLifespanUpperBound_iff hp).mp hex with
        ⟨_, hge, _⟩ | ⟨ha0, _⟩ | ⟨ha0, _⟩ | ⟨_, _, hbound⟩
      · exact False.elim (by linarith)
      · exact False.elim (lt_irrefl _ ha0)
      · exact False.elim (lt_irrefl _ ha0)
      · exact hmain heps heps_le hT (by rw [ite_eq_right hab_neg.ne]; exact hbound) hf hf_supp
  · have hab_le : p * (1 + a) + b ≤ 0 := le_of_not_gt fun hgt ↦ hab ⟨ha, hgt⟩
    obtain ⟨eps2, C, heps2, hC, hmain⟩ :=
      blowup_of_subcritical_general (p := p) (a := a) (b := b) (R := R)
        hp hR hab_le hg hg_supp hg_int
    refine ⟨eps2, C, heps2, hC, fun {eps T} heps heps_le hT hex {f} hf hf_supp {U} ↦ ?_⟩
    rcases (exceedsLifespanUpperBound_iff hp).mp hex with
      ⟨ha0, _⟩ | ⟨_, hzero, hbound⟩ | ⟨ha0, _⟩ | ⟨hlt, _, hbound⟩
    · exact False.elim (ha.ne' ha0)
    · exact hmain heps heps_le hT (by rw [ite_eq_left hzero]; exact hbound) hf hf_supp
    · exact False.elim (by linarith)
    · exact hmain heps heps_le hT (by rw [ite_eq_right hlt.ne]; exact hbound) hf hf_supp

/-- **Theorem 2.2** (`thm:upper-bound` in `arXiv:2211.12295v2`): for `1 < p`, `1 ≤ R`, any `(a, b)`
outside the global-existence quadrant, and `g ∈ C¹(ℝ)` supported in `[-R, R]` with
`0 < ∫ x : ℝ, g x`, there exist constants `eps2 > 0` and `C > 0` independent of `f`, `eps`, and
`T` such that no cone-supported derivative integral solution `U` exists whenever `0 < eps ≤ eps2`,
`0 < T`, and `T` satisfies eq. `(2.17)` (`ExceedsLifespanUpperBound p a b eps C T`) for any
`f ∈ C²(ℝ)` supported in `[-R, R]`. -/
theorem blowup_within_upper_bound {p a b R : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hab : ¬ (0 < a ∧ 0 < p * (1 + a) + b))
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (hg_pos : 0 < ∫ x : ℝ, g x) :
    ∃ eps2 C : ℝ, 0 < eps2 ∧ 0 < C ∧
      ∀ {eps T : ℝ}, 0 < eps → eps ≤ eps2 → 0 < T →
        ExceedsLifespanUpperBound p a b eps C T →
        ∀ {f : ℝ → ℝ}, ContDiff ℝ 2 f → tsupport f ⊆ Set.Icc (-R) R →
        ∀ {U : ℝ → ℝ → ℝ}, ¬ IsIntegralDerivSol p a b eps R T f g U := by
  obtain ⟨eps2, C, heps2, hC, hmain⟩ :=
    blowup_within_upper_bound_continuous hp hR hab hg.continuous hg_supp hg_pos
  exact ⟨eps2, C, heps2, hC, fun {eps T} heps heps_le hT hex {f} hf hf_supp {U} ↦
    hmain heps heps_le hT hex hf.of_succ hf_supp⟩

/-- Classical-solution blowup corollary of **Theorem 2.2**: under the same hypotheses, no `C²`
classical solution `u` exists on `ℝ × [0, T]` when `T` exceeds the upper lifespan threshold
(since finite speed of propagation `ClassicalSupport.integralDerivSol_of_classicalSolution'`
automatically places `u` and `∂_t u` inside `|x| ≤ t + R`). -/
theorem classicalWaveSol_blowup_within_upper_bound {p a b R : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hab : ¬ (0 < a ∧ 0 < p * (1 + a) + b))
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (hg_pos : 0 < ∫ x : ℝ, g x) :
    ∃ eps2 C : ℝ, 0 < eps2 ∧ 0 < C ∧
      ∀ {eps T : ℝ}, 0 < eps → eps ≤ eps2 → 0 < T →
        ExceedsLifespanUpperBound p a b eps C T →
        ∀ {f : ℝ → ℝ}, ContDiff ℝ 2 f → tsupport f ⊆ Set.Icc (-R) R →
        ∀ {u : ℝ → ℝ → ℝ}, ¬ IsClassicalWaveSol p a b eps T f g u := by
  obtain ⟨eps2, C, heps2, hC, hmain⟩ :=
    blowup_within_upper_bound hp hR hab hg hg_supp hg_pos
  refine ⟨eps2, C, heps2, hC, fun {eps T} heps heps_le hT hex {f} hf hf_supp {u} hu ↦ ?_⟩
  exact hmain heps heps_le hT hex hf hf_supp
    (integralDerivSol_of_classicalSolution' hp hT hf hg hf_supp hg_supp hu)

end MainUpperBound

/-! ### 3. Joint non-vacuity and Proposition 5.2 sign-typo counterexample -/

section NonVacuityAndDiscrepancies

private def bumpVelocityData : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Explicit smooth compactly supported bump velocity centered at `0` (`rIn = 1/2`, `rOut = 1`),
inhabiting the `C¹` positive-integral initial-data hypotheses of Theorems 2.1 and 2.2 for every
`1 ≤ R`. -/
@[expose] def bumpVelocity : ℝ → ℝ :=
  ({ rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num,
     rIn_lt_rOut := by norm_num } : ContDiffBump (0 : ℝ))

/-- `bumpVelocity` is `C¹` on `ℝ`. -/
theorem contDiff_bumpVelocity : ContDiff ℝ 1 bumpVelocity :=
  bumpVelocityData.contDiff

/-- For every `1 ≤ R`, `tsupport bumpVelocity ⊆ [-R, R]`. -/
theorem tsupport_bumpVelocity_subset {R : ℝ} (hR : 1 ≤ R) :
    tsupport bumpVelocity ⊆ Set.Icc (-R) R := by
  change tsupport (bumpVelocityData : ℝ → ℝ) ⊆ Set.Icc (-R) R
  rw [bumpVelocityData.tsupport_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
  exact abs_le.mp (hx.trans hR)

/-- `bumpVelocity` has strictly positive integral over `ℝ`. -/
theorem integral_bumpVelocity_pos : 0 < ∫ x : ℝ, bumpVelocity x :=
  bumpVelocityData.integral_pos

/-- Joint non-vacuity of **Theorem 2.2**: for every `1 < p`, `1 ≤ R`, and `(a, b)` outside the
global-existence quadrant, the hypotheses of `blowup_within_upper_bound` are inhabited by
`(f, g) = (0, bumpVelocity)` and yield positive constants `eps2, C` with concrete `0 < eps ≤ eps2`
and `0 < T` triggering nonexistence. -/
theorem upper_bound_nonvacuous {p a b R : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hab : ¬ (0 < a ∧ 0 < p * (1 + a) + b)) :
    ∃ f g : ℝ → ℝ, ContDiff ℝ 2 f ∧ ContDiff ℝ 1 g ∧
      tsupport f ⊆ Set.Icc (-R) R ∧ tsupport g ⊆ Set.Icc (-R) R ∧
      0 < ∫ x : ℝ, g x ∧
      ∃ eps2 C : ℝ, 0 < eps2 ∧ 0 < C ∧
        ∃ eps T : ℝ, 0 < eps ∧ eps ≤ eps2 ∧ 0 < T ∧
          ExceedsLifespanUpperBound p a b eps C T ∧
          ∀ {U : ℝ → ℝ → ℝ}, ¬ IsIntegralDerivSol p a b eps R T f g U := by
  obtain ⟨eps2, C, heps2, hC, hmain⟩ :=
    blowup_within_upper_bound (p := p) (a := a) (b := b) (R := R)
      hp hR hab contDiff_bumpVelocity (tsupport_bumpVelocity_subset hR) integral_bumpVelocity_pos
  let T0 : ℝ := lifespanUpperBound p a b eps2 C
  have hT0 : 0 < T0 := lifespanUpperBound_pos heps2 hC
  have hex : ExceedsLifespanUpperBound p a b eps2 C T0 := ⟨hab, le_rfl⟩
  exact ⟨0, bumpVelocity, contDiff_const, contDiff_bumpVelocity, by simp,
    tsupport_bumpVelocity_subset hR, integral_bumpVelocity_pos,
    eps2, C, heps2, hC, eps2, T0, heps2, le_rfl, hT0, hex,
    fun {U} ↦ hmain heps2 le_rfl hT0 hex (f := 0) contDiff_const (by simp) (U := U)⟩

/-- Simultaneous non-vacuity of **Theorem 2.1** and **Theorem 2.2** on a concrete subcritical
parameter tuple `(p, a, b, R) = (2, 0, -3, 1)` and smooth data `(f, g) = (0, bumpVelocity)`:
there exist small-data regime parameters admitting a cone-supported `C²` classical solution and
large-time parameters where neither a cone-supported integral solution nor a `C²` classical
solution exists. -/
theorem main_theorems_jointly_nonvacuous :
    ∃ f g : ℝ → ℝ, ContDiff ℝ 2 f ∧ ContDiff ℝ 1 g ∧
      tsupport f ⊆ Set.Icc (-1 : ℝ) 1 ∧ tsupport g ⊆ Set.Icc (-1 : ℝ) 1 ∧
      0 < ∫ x : ℝ, g x ∧
      (∃ eps1 T1 : ℝ, 0 < eps1 ∧ 0 < T1 ∧
        ∃ w : ℝ → ℝ → ℝ, IsClassicalWaveSol 2 0 (-3) eps1 T1 f g w ∧
          ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T1, t + 1 < |x| → w x t = 0) ∧
      (∃ eps2 T2 : ℝ, 0 < eps2 ∧ 0 < T2 ∧
        (∀ U : ℝ → ℝ → ℝ, ¬ IsIntegralDerivSol 2 0 (-3) eps2 1 T2 f g U) ∧
        (∀ w : ℝ → ℝ → ℝ, ¬ IsClassicalWaveSol 2 0 (-3) eps2 T2 f g w)) := by
  obtain ⟨eps1, c, heps1, hc, hex1⟩ :=
    exists_classicalWaveSol_within_lifespan (p := 2) (a := 0) (b := -3) (R := 1)
      (f := 0) (by norm_num) le_rfl contDiff_const contDiff_bumpVelocity
      (by simp) (tsupport_bumpVelocity_subset le_rfl)
  let T1 : ℝ := lifespanLowerBound 2 0 (-3) eps1 c
  have hT1 : 0 < T1 := by
    dsimp only [T1]
    rw [← lifespanUpperBound_eq_lifespanLowerBound]
    exact lifespanUpperBound_pos heps1 hc
  obtain ⟨w, hw, hw_supp⟩ := hex1 heps1 le_rfl hT1 (Or.inr le_rfl)
  have hnot : ¬ ((0 : ℝ) < 0 ∧ 0 < (2 : ℝ) * (1 + 0) + (-3)) := fun h ↦ lt_irrefl _ h.1
  obtain ⟨eps2, C, heps2, hC, hex2⟩ :=
    blowup_within_upper_bound (p := 2) (a := 0) (b := -3) (R := 1)
      (by norm_num) le_rfl hnot contDiff_bumpVelocity
      (tsupport_bumpVelocity_subset le_rfl) integral_bumpVelocity_pos
  obtain ⟨eps2', C', heps2', hC', hex2'⟩ :=
    classicalWaveSol_blowup_within_upper_bound (p := 2) (a := 0) (b := -3) (R := 1)
      (by norm_num) le_rfl hnot contDiff_bumpVelocity
      (tsupport_bumpVelocity_subset le_rfl) integral_bumpVelocity_pos
  let eps2m : ℝ := min eps2 eps2'
  have heps2m : 0 < eps2m := lt_min heps2 heps2'
  let T2 : ℝ := max (lifespanUpperBound 2 0 (-3) eps2m C) (lifespanUpperBound 2 0 (-3) eps2m C')
  have hT2 : 0 < T2 :=
    lt_of_lt_of_le (lifespanUpperBound_pos heps2m hC) (le_max_left _ _)
  exact ⟨0, bumpVelocity, contDiff_const, contDiff_bumpVelocity, by simp,
    tsupport_bumpVelocity_subset le_rfl, integral_bumpVelocity_pos,
    ⟨eps1, T1, heps1, hT1, w, hw, hw_supp⟩,
    ⟨eps2m, T2, heps2m, hT2,
      fun U ↦ hex2 heps2m (min_le_left _ _) hT2 ⟨hnot, le_max_left _ _⟩
        (f := 0) contDiff_const (by simp) (U := U),
      fun w' ↦ hex2' heps2m (min_le_right _ _) hT2 ⟨hnot, le_max_right _ _⟩
        (f := 0) contDiff_const (by simp) (u := w')⟩⟩

/-- Simultaneous non-vacuity of **Theorem 2.1** and **Theorem 2.2** in the subquadratic regime
`(p, a, b, R) = (3 / 2, 0, -3, 1)` (`1 < p < 2`) with smooth data `(f, g) = (0, bumpVelocity)`:
there exist small-data regime parameters admitting a cone-supported `C²` classical solution and
large-time parameters where no `C²` classical solution exists. -/
theorem subquadratic_classical_nonvacuous :
    ∃ f g : ℝ → ℝ, ContDiff ℝ 2 f ∧ ContDiff ℝ 1 g ∧
      tsupport f ⊆ Set.Icc (-1 : ℝ) 1 ∧ tsupport g ⊆ Set.Icc (-1 : ℝ) 1 ∧
      0 < ∫ x : ℝ, g x ∧
      (∃ eps1 T1 : ℝ, 0 < eps1 ∧ 0 < T1 ∧
        ∃ w : ℝ → ℝ → ℝ, IsClassicalWaveSol (3 / 2) 0 (-3) eps1 T1 f g w ∧
          ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T1, t + 1 < |x| → w x t = 0) ∧
      (∃ eps2 T2 : ℝ, 0 < eps2 ∧ 0 < T2 ∧
        ∀ w : ℝ → ℝ → ℝ, ¬ IsClassicalWaveSol (3 / 2) 0 (-3) eps2 T2 f g w) := by
  obtain ⟨eps1, c, heps1, hc, hex1⟩ :=
    exists_classicalWaveSol_within_lifespan (p := 3 / 2) (a := 0) (b := -3) (R := 1)
      (f := 0) (by norm_num) le_rfl contDiff_const contDiff_bumpVelocity
      (by simp only [tsupport_zero, Set.empty_subset]) (tsupport_bumpVelocity_subset le_rfl)
  let T1 : ℝ := lifespanLowerBound (3 / 2) 0 (-3) eps1 c
  have hT1 : 0 < T1 := by
    dsimp only [T1]
    rw [← lifespanUpperBound_eq_lifespanLowerBound]
    exact lifespanUpperBound_pos heps1 hc
  obtain ⟨w, hw, hw_supp⟩ := hex1 heps1 le_rfl hT1 (Or.inr le_rfl)
  have hnot : ¬ ((0 : ℝ) < 0 ∧ 0 < (3 / 2 : ℝ) * (1 + 0) + (-3)) := fun h ↦ lt_irrefl _ h.1
  obtain ⟨eps2, C, heps2, hC, hex2⟩ :=
    classicalWaveSol_blowup_within_upper_bound (p := 3 / 2) (a := 0) (b := -3) (R := 1)
      (by norm_num) le_rfl hnot contDiff_bumpVelocity
      (tsupport_bumpVelocity_subset le_rfl) integral_bumpVelocity_pos
  let T2 : ℝ := lifespanUpperBound (3 / 2) 0 (-3) eps2 C
  have hT2 : 0 < T2 := lifespanUpperBound_pos heps2 hC
  exact ⟨0, bumpVelocity, contDiff_const, contDiff_bumpVelocity,
    by simp only [tsupport_zero, Set.empty_subset],
    tsupport_bumpVelocity_subset le_rfl, integral_bumpVelocity_pos,
    ⟨eps1, T1, heps1, hT1, w, hw, hw_supp⟩,
    ⟨eps2, T2, heps2, hT2, fun w' ↦ hex2 heps2 le_rfl hT2 ⟨hnot, le_rfl⟩
      (f := 0) contDiff_const (by simp only [tsupport_zero, Set.empty_subset]) (u := w')⟩⟩

/-- Counterexample refuting the literal denominator `-p(1+a)+b` printed in Proposition 5.2
(`main.tex:1513`, eq. `(5.6)`) at `(p, a, b, R) = (2, 0, -3, 1)` with `f = 0` and
`g = bumpVelocity`: for any `eps2 > 0` and `C > 0`, there exist `0 < eps ≤ eps2` and `T = 1 > 0`
satisfying the literal printed threshold `C * eps ^ (-p * (p - 1) / (-p * (1 + a) + b)) ≤ T` for
which a cone-supported `C²` classical solution (and integral solution) still exists. -/
theorem prop2_sign_typo_counterexample :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ tsupport g ⊆ Set.Icc (-1 : ℝ) 1 ∧ 0 < ∫ x : ℝ, g x ∧
      ∀ {eps2 C : ℝ}, 0 < eps2 → 0 < C →
        ∃ eps T : ℝ, 0 < eps ∧ eps ≤ eps2 ∧ 0 < T ∧
          C * eps ^ (-(2 : ℝ) * (2 - 1) / (-2 * (1 + 0) + (-3))) ≤ T ∧
          ∃ w : ℝ → ℝ → ℝ,
            IsClassicalWaveSol 2 0 (-3) eps T 0 g w ∧
              (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + 1 < |x| → w x t = 0) ∧
              ∃ U : ℝ → ℝ → ℝ, IsIntegralDerivSol 2 0 (-3) eps 1 T 0 g U := by
  obtain ⟨eps1, c, heps1, hc, hex⟩ :=
    exists_solution_within_lifespan (p := 2) (a := 0) (b := -3) (R := 1)
      (f := 0) (by norm_num) le_rfl contDiff_const contDiff_bumpVelocity
      (by simp) (tsupport_bumpVelocity_subset le_rfl)
  refine ⟨bumpVelocity, contDiff_bumpVelocity, tsupport_bumpVelocity_subset le_rfl,
    integral_bumpVelocity_pos, ?_⟩
  intro eps2 C heps2 hC
  let c1 : ℝ := min c 1
  have hc1 : 0 < c1 := lt_min hc zero_lt_one
  let C1 : ℝ := min (C⁻¹) 1
  have hC1 : 0 < C1 := lt_min (inv_pos.mpr hC) zero_lt_one
  let eps : ℝ := min eps2 (min eps1 (min (c1 ^ (1 / 2 : ℝ)) (C1 ^ (5 / 2 : ℝ))))
  have heps_pos : 0 < eps :=
    lt_min heps2 (lt_min heps1 (lt_min (Real.rpow_pos_of_pos hc1 _) (Real.rpow_pos_of_pos hC1 _)))
  have heps_eps2 : eps ≤ eps2 := min_le_left _ _
  have heps_eps1 : eps ≤ eps1 := (min_le_right _ _).trans (min_le_left _ _)
  have heps_c1 : eps ≤ c1 ^ (1 / 2 : ℝ) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have heps_C1 : eps ≤ C1 ^ (5 / 2 : ℝ) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hwithin : WithinLifespanLowerBound 2 0 (-3) eps c 1 := by
    refine Or.inr ?_
    rw [← lifespanUpperBound_eq_lifespanLowerBound, lifespanUpperBound_def,
      ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    have hpow2 : eps ^ (2 : ℝ) ≤ c1 := by
      calc eps ^ (2 : ℝ) ≤ (c1 ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
            Real.rpow_le_rpow heps_pos.le heps_c1 (by norm_num)
        _ = c1 := by
            rw [← Real.rpow_mul hc1.le]; norm_num
    have hneg2 : (-(2 : ℝ) * (2 - 1) / (-2 * (1 + 0) - (-3))) = -2 := by norm_num
    rw [hneg2, Real.rpow_neg heps_pos.le]
    have heps2_pos : 0 < eps ^ (2 : ℝ) := Real.rpow_pos_of_pos heps_pos 2
    have hle_c : eps ^ (2 : ℝ) ≤ c := hpow2.trans (min_le_left _ _)
    exact ((one_le_div heps2_pos).mpr hle_c).trans_eq (div_eq_mul_inv c _)
  have htypo_le : C * eps ^ (-(2 : ℝ) * (2 - 1) / (-2 * (1 + 0) + (-3))) ≤ 1 := by
    have hexp : -(2 : ℝ) * (2 - 1) / (-2 * (1 + 0) + (-3)) = 2 / 5 := by norm_num
    rw [hexp]
    have hpow5 : eps ^ (2 / 5 : ℝ) ≤ C1 := by
      calc eps ^ (2 / 5 : ℝ) ≤ (C1 ^ (5 / 2 : ℝ)) ^ (2 / 5 : ℝ) :=
            Real.rpow_le_rpow heps_pos.le heps_C1 (by norm_num)
        _ = C1 := by
            rw [← Real.rpow_mul hC1.le]; norm_num
    calc C * eps ^ (2 / 5 : ℝ) ≤ C * C1 := mul_le_mul_of_nonneg_left hpow5 hC.le
      _ ≤ C * C⁻¹ := mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le
      _ = 1 := mul_inv_cancel₀ hC.ne'
  obtain ⟨⟨U, hU⟩, ⟨w, hw, hw_supp⟩⟩ := hex heps_pos heps_eps1 zero_lt_one hwithin
  exact ⟨eps, 1, heps_pos, heps_eps2, zero_lt_one, htypo_le, w, hw, hw_supp, U, hU⟩

end NonVacuityAndDiscrepancies

end Papers.arxiv_2211_12295

end
