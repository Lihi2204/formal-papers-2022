module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bonis, Frédéric Chazal, Bertrand
   Michel, Wojciech Reise, "Topological phase estimation method for reparameterized periodic
   functions", arXiv:2205.14390 (v1), https://arxiv.org/abs/2205.14390. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.IntervalDiagram
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2205_14390.NoiselessEstimation
public import Papers.arxiv_2205_14390.NoisyStability
public import Papers.arxiv_2205_14390.SamplingInterpolation

import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.Grid
import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.GridStability
import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.LocalMinPairing
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Errata Counterexamples and Standing Non-Vacuity Witnesses (`arXiv:2205.14390v1`)

This module formalizes counterexamples to literal statements in `arXiv:2205.14390v1`
(`sn-article.tex`) alongside non-vacuity witnesses for the repaired theorems, proved under
standard Lean axioms:

- **Boundary effect on `[0, 1]` without endpoint maximum (Proposition 2, `prop:N`,
  `sn-article.tex:280–283`)**: `erratum_prop_N_boundary_effect` exhibits `f x = -cos (2πx)` and
  `γ t = 2t` (`N = 2`) where `f` is continuous, `1`-periodic, and non-degenerate, yet
  `diagramGcd (sublevelDiagram 0 1 f) = 2` and `diagramGcd (sublevelDiagram 0 1 (f ∘ γ)) = 3`.
- **Separation of $f_r$ (`sn-article.tex:383`)**: `erratum_familyFr_separation` shows
  `diagramSeparation (circleSublevelDiagram (familyFr 1)) = 1 ≠ min 1 (1 / 2)`.
- **Gaussian covariance normalization and mixed partial (`sn-article.tex:498, 500`)**:
  `erratum_gaussianCov_diag_ne` and `erratum_r11_stdGaussianKernel_formula`.
- **Section 6.1 clustering vanishing and $f_r$ estimator (`sn-article.tex:625, 641`)**:
  `erratum_clustering_persistence_and_vanishing` and `erratum_clustering_familyFr_estimator`.
- **Constant function extremum support (Lemma 10, `lem:diagram_of_a_fct`,
  `sn-article.tex:781`)**: `erratum_diagram_of_const`.
- **Non-unique most persistent slot in realizability (Lemma 11, `lem:diagram_is_realizable`,
  `sn-article.tex:805, 842`)**: `erratum_realizability_nonunique_max_pers`.
- **Appendix C white-noise tail slip and i.i.d. Gaussian lower bound failure (Proposition 14,
  `prop:iid_gaussian_N_stability`, `sn-article.tex:899, 903–904`)**:
  `erratum_gaussian_tail_formula_slip` and `erratum_iid_gaussian_N_stability_false`.
- **Standing non-vacuity witnesses**: `prop_N_stability_nonvacuity` and
  `prop_iid_gaussian_N_stability_nonvacuity`.
-/

public section

namespace Papers.arxiv_2205_14390

open AlgebraicTopology MeasureTheory ProbabilityTheory

/-! ### Private algebraic, trigonometric, and grid-diagram helpers -/

private lemma cos_two_pi_add_one (x : ℝ) :
    Real.cos (2 * Real.pi * (x + 1)) = Real.cos (2 * Real.pi * x) := by
  rw [mul_add, mul_one, Real.cos_add_two_pi]

private lemma strictAntiOn_cos_two_pi_Icc_zero_half :
    StrictAntiOn (fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  dsimp only
  exact Real.strictAntiOn_cos
    ⟨by nlinarith [hx.1, Real.pi_pos], by nlinarith [hx.2, Real.pi_pos]⟩
    ⟨by nlinarith [hy.1, Real.pi_pos], by nlinarith [hy.2, Real.pi_pos]⟩
    (mul_lt_mul_of_pos_left hxy (by positivity))

private lemma strictMonoOn_cos_two_pi_Icc_half_one :
    StrictMonoOn (fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) (Set.Icc (1 / 2) 1) := by
  intro x hx y hy hxy
  dsimp only
  have heq : ∀ z : ℝ, Real.cos (2 * Real.pi * z) = -Real.cos (2 * Real.pi * (z - 1 / 2)) :=
    fun z ↦ by
      rw [show 2 * Real.pi * z = 2 * Real.pi * (z - 1 / 2) + Real.pi by ring, Real.cos_add_pi]
  rw [heq x, heq y, neg_lt_neg_iff]
  exact strictAntiOn_cos_two_pi_Icc_zero_half
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
    (by linarith)

private lemma strictAntiOn_cos_two_pi_Icc_one_three_halves :
    StrictAntiOn (fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) (Set.Icc 1 (3 / 2)) := by
  intro x hx y hy hxy
  dsimp only
  have hx' := cos_two_pi_add_one (x - 1)
  have hy' := cos_two_pi_add_one (y - 1)
  rw [sub_add_cancel] at hx' hy'
  rw [hx', hy']
  exact strictAntiOn_cos_two_pi_Icc_zero_half
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
    (by linarith)

private lemma gridDiagram_max_min_max {a b : ℝ} (hba : b < a) :
    gridDiagram ![a, b, a] = LocallyFiniteDiagram.single (b, a) hba := by
  classical
  refine eq_of_rectCount_eq fun r s hrs ↦ ?_
  rw [rectCount_gridDiagram_alternating (K := 0) (pts := fun _ ↦ (b, a))
    (fun _ ↦ hba) (fun _ _ _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun k ↦ by fin_cases k; rfl) (fun k ↦ by fin_cases k; rfl) rfl hrs,
    LocallyFiniteDiagram.rectCount_single hba hrs, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_one]

private lemma gridDiagram_min_max_min {a b : ℝ} (hab : a < b) :
    gridDiagram ![a, b, a] = 2 • LocallyFiniteDiagram.single (a, b) hab := by
  classical
  let v : Fin 3 → ℝ := ![a, b, a]
  have hsup : Finset.univ.sup' Finset.univ_nonempty v = b :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> dsimp [v] <;> linarith)
      (Finset.le_sup' v (Finset.mem_univ (1 : Fin 3)))
  refine eq_of_rectCount_eq fun r s hrs ↦ ?_
  rw [rectCount_gridDiagram v hrs, gridRectCount_eq, hsup,
    LocallyFiniteDiagram.rectCount_smul_nat, LocallyFiniteDiagram.rectCount_single hab hrs]
  by_cases hsb : s < b
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsb h]
    by_cases har : a ≤ r
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨har, hsb⟩ h, mul_one]
      have hiff : ∀ l : Fin 3, IsLeftEndMeeting v r s l ↔ l = 0 ∨ l = 2 := fun l ↦ by
        rw [isLeftEndMeeting_iff]
        fin_cases l
        · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨fun h ↦ by simp at h, 0, le_rfl,
            fun k hk0 hle ↦ by rw [le_antisymm hle hk0]; exact (har.trans_lt hrs).le, har⟩⟩
        · refine ⟨fun ⟨_, j, hj1, hseg, _⟩ ↦ ?_, fun h ↦ by rcases h with h0 | h2 <;> simp_all⟩
          have hv1 : v 1 ≤ s := hseg 1 le_rfl hj1; dsimp [v] at hv1; linarith
        · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨fun _ ↦ hsb, 2, le_rfl,
            fun k hk2 hle ↦ by rw [le_antisymm hle hk2]; exact (har.trans_lt hrs).le, har⟩⟩
      have e : {l : Fin 3 // IsLeftEndMeeting v r s l} ≃ {l : Fin 3 // l = 0 ∨ l = 2} :=
        Equiv.subtypeEquivRight hiff
      rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 har, mul_zero]
      have hempty : IsEmpty {l : Fin 3 // IsLeftEndMeeting v r s l} := ⟨fun ⟨l, hl⟩ ↦ by
        rw [isLeftEndMeeting_iff] at hl
        rcases hl with ⟨_, j, hlj, hseg, hjr⟩
        rcases (by fin_cases j <;> simp [v] : v j = a ∨ v j = b) with hj | hj
        · exact har (hj ▸ hjr)
        · exact not_le_of_gt hsb (hj ▸ hseg j hlj le_rfl)⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsb,
      ite_eq_right_iff.mpr fun h ↦ absurd h.2 hsb, mul_zero]

private lemma gridDiagram_five_min_max {a b : ℝ} (hab : a < b) :
    gridDiagram ![a, b, a, b, a] = 3 • LocallyFiniteDiagram.single (a, b) hab := by
  classical
  let v : Fin 5 → ℝ := ![a, b, a, b, a]
  have hsup : Finset.univ.sup' Finset.univ_nonempty v = b :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> dsimp [v] <;> linarith)
      (Finset.le_sup' v (Finset.mem_univ (1 : Fin 5)))
  refine eq_of_rectCount_eq fun r s hrs ↦ ?_
  rw [rectCount_gridDiagram v hrs, gridRectCount_eq, hsup,
    LocallyFiniteDiagram.rectCount_smul_nat, LocallyFiniteDiagram.rectCount_single hab hrs]
  by_cases hsb : s < b
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsb h]
    by_cases har : a ≤ r
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨har, hsb⟩ h, mul_one]
      have hiff : ∀ l : Fin 5, IsLeftEndMeeting v r s l ↔ l = 0 ∨ l = 2 ∨ l = 4 := fun l ↦ by
        rw [isLeftEndMeeting_iff]
        fin_cases l
        · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨fun h ↦ by simp at h, 0, le_rfl,
            fun k hk0 hle ↦ by rw [le_antisymm hle hk0]; exact (har.trans_lt hrs).le, har⟩⟩
        · refine ⟨fun ⟨_, j, hj1, hseg, _⟩ ↦ ?_,
            fun h ↦ by rcases h with h0 | h2 | h4 <;> simp_all⟩
          have hv1 : v 1 ≤ s := hseg 1 le_rfl hj1; dsimp [v] at hv1; linarith
        · refine ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ ⟨fun _ ↦ hsb, 2, le_rfl,
            fun k hk2 hle ↦ by rw [le_antisymm hle hk2]; exact (har.trans_lt hrs).le, har⟩⟩
        · refine ⟨fun ⟨_, j, hj3, hseg, _⟩ ↦ ?_,
            fun h ↦ by rcases h with h0 | h2 | h4 <;> simp_all⟩
          have hv3 : v 3 ≤ s := hseg 3 le_rfl hj3; dsimp [v] at hv3; linarith
        · refine ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ ⟨fun _ ↦ hsb, 4, le_rfl,
            fun k hk4 hle ↦ by rw [le_antisymm hle hk4]; exact (har.trans_lt hrs).le, har⟩⟩
      have e : {l : Fin 5 // IsLeftEndMeeting v r s l} ≃
          {l : Fin 5 // l = 0 ∨ l = 2 ∨ l = 4} := Equiv.subtypeEquivRight hiff
      rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 har, mul_zero]
      have hempty : IsEmpty {l : Fin 5 // IsLeftEndMeeting v r s l} := ⟨fun ⟨l, hl⟩ ↦ by
        rw [isLeftEndMeeting_iff] at hl
        rcases hl with ⟨_, j, hlj, hseg, hjr⟩
        rcases (by fin_cases j <;> simp [v] : v j = a ∨ v j = b) with hj | hj
        · exact har (hj ▸ hjr)
        · exact not_le_of_gt hsb (hj ▸ hseg j hlj le_rfl)⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsb,
      ite_eq_right_iff.mpr fun h ↦ absurd h.2 hsb, mul_zero]

private lemma isReparametrization_two_mul : IsReparametrization (fun t : ℝ ↦ 2 * t) 2 := by
  rw [isReparametrization_iff]
  refine ⟨by norm_num, ?_, ?_, by norm_num, by norm_num⟩
  · intro x _ y _ hxy
    dsimp only
    linarith
  · fun_prop

/-! ### Boundary effect on `[0, 1]` without `∀ x, f x ≤ f 0`
(Proposition 2, `prop:N`, `sn-article.tex:280–283`) -/

/-- **Boundary-effect counterexample**: the interval multiplicity-GCD homogeneity
`diagramGcd (sublevelDiagram 0 1 (f ∘ γ)) = N` fails without the global-maximum endpoint
assumption `∀ x, f x ≤ f 0`. For `f x = -cos (2πx)` and `γ t = 2t` (`N = 2`), `f` is
continuous, `1`-periodic, has finitely many local extrema on `[0, 1]`, and is non-degenerate
(`diagramGcd (circleSublevelDiagram f) = 1`), yet `sublevelDiagram 0 1 f = 2 • single (-1, 1)`
with `diagramGcd = 2` and `sublevelDiagram 0 1 (f ∘ γ) = 3 • single (-1, 1)` with
`diagramGcd = 3 ≠ 2`. -/
theorem erratum_prop_N_boundary_effect :
    let f : ℝ → ℝ := fun x ↦ -Real.cos (2 * Real.pi * x)
    let γ : ℝ → ℝ := fun t ↦ 2 * t
    Function.Periodic f 1 ∧ Continuous f ∧ HasFiniteLocalExtremaOn 0 1 f ∧
      IsNonDegeneratePeriodic f ∧ IsReparametrization γ 2 ∧
      sublevelDiagram 0 1 f = 2 • LocallyFiniteDiagram.single (-1, 1) (by norm_num) ∧
      diagramGcd (sublevelDiagram 0 1 f) = 2 ∧
      sublevelDiagram 0 1 (f ∘ γ) = 3 • LocallyFiniteDiagram.single (-1, 1) (by norm_num) ∧
      diagramGcd (sublevelDiagram 0 1 (f ∘ γ)) = 3 ∧
      diagramGcd (sublevelDiagram 0 1 (f ∘ γ)) ≠ 2 ∧
      diagramGcd (sublevelDiagram 0 1 (f ∘ γ)) ≠ 2 * diagramGcd (sublevelDiagram 0 1 f) := by
  intro f γ
  have hf_per : Function.Periodic f 1 := fun x ↦ by
    dsimp [f]
    rw [cos_two_pi_add_one]
  have hf_cont : Continuous f := by fun_prop
  have hf_mono1 : StrictMonoOn f (Set.Icc 0 (1 / 2)) := fun x hx y hy hxy ↦
    neg_lt_neg (strictAntiOn_cos_two_pi_Icc_zero_half hx hy hxy)
  have hf_anti2 : StrictAntiOn f (Set.Icc (1 / 2) 1) := fun x hx y hy hxy ↦
    neg_lt_neg (strictMonoOn_cos_two_pi_Icc_half_one hx hy hxy)
  have hf_mono3 : StrictMonoOn f (Set.Icc 1 (3 / 2)) := fun x hx y hy hxy ↦
    neg_lt_neg (strictAntiOn_cos_two_pi_Icc_one_three_halves hx hy hxy)
  have hf_fin : HasFiniteLocalExtremaOn 0 1 f := by
    let z : Fin 3 → ℝ := ![0, 1 / 2, 1]
    have hz : StrictMono z := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | (dsimp [z]; norm_num)
    rw [hasFiniteLocalExtremaOn_iff]
    refine finite_localExtrema_of_strictMono_partition (rfl : z 0 = 0) (rfl : z (Fin.last 2) = 1)
      hz fun j ↦ ?_
    fin_cases j <;> dsimp [z]
    · exact Or.inl hf_mono1
    · exact Or.inr hf_anti2
  have hf0 : f 0 = -1 := by simp [f]
  have hf_half : f (1 / 2) = 1 := by
    dsimp [f]; rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi, neg_neg]
  have hf1 : f 1 = -1 := by dsimp [f]; rw [mul_one, Real.cos_two_pi]
  have hf_3half : f (3 / 2) = 1 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, hf_per, hf_half]
  have hcircle : circleSublevelDiagram f = LocallyFiniteDiagram.single (-1, 1) (by norm_num) := by
    have hmax : ∀ x, f x ≤ f (1 / 2) := fun x ↦ by
      rw [hf_half]; dsimp [f]; linarith [Real.neg_one_le_cos (2 * Real.pi * x)]
    rw [circleSublevelDiagram_eq_sublevelDiagram_of_forall_le hf_per hf_cont hmax]
    let z : Fin 3 → ℝ := ![1 / 2, 1, 3 / 2]
    have hz_mono : Monotone z := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | (dsimp [z]; norm_num)
    rw [sublevelDiagram_eq_gridDiagram_of_piecewiseMonotone (a := 1 / 2) (b := 1 / 2 + 1)
      (by norm_num) hf_cont.continuousOn rfl (by dsimp [z, Fin.last]; norm_num) hz_mono fun j ↦ by
        fin_cases j <;> dsimp [z]
        · exact Or.inr hf_anti2.antitoneOn
        · exact Or.inl hf_mono3.monotoneOn]
    have hv : (fun i : Fin 3 ↦ f (z i)) = ![1, -1, 1] := by
      funext i; fin_cases i <;> [exact hf_half; exact hf1; exact hf_3half]
    change gridDiagram (fun i : Fin 3 ↦ f (z i)) = _
    rw [hv, gridDiagram_max_min_max]
  have hnd : IsNonDegeneratePeriodic f := by
    rw [isNonDegeneratePeriodic_iff, hcircle, diagramGcd_def]; simp
  have hsub_f : sublevelDiagram 0 1 f = 2 • LocallyFiniteDiagram.single (-1, 1) (by norm_num) := by
    let z : Fin 3 → ℝ := ![0, 1 / 2, 1]
    have hz_mono : Monotone z := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | (dsimp [z]; norm_num)
    rw [sublevelDiagram_eq_gridDiagram_of_piecewiseMonotone zero_le_one hf_cont.continuousOn rfl rfl
      hz_mono fun j ↦ by
        fin_cases j <;> dsimp [z]
        · exact Or.inl hf_mono1.monotoneOn
        · exact Or.inr hf_anti2.antitoneOn]
    have hv : (fun i : Fin 3 ↦ f (z i)) = ![-1, 1, -1] := by
      funext i; fin_cases i <;> [exact hf0; exact hf_half; exact hf1]
    change gridDiagram (fun i : Fin 3 ↦ f (z i)) = _
    rw [hv, gridDiagram_min_max_min]
  have hgcd_f : diagramGcd (sublevelDiagram 0 1 f) = 2 := by
    rw [hsub_f, diagramGcd_smul_nat (by norm_num) (by simp) (by simp), diagramGcd_def]; simp
  have hsub_fg : sublevelDiagram 0 1 (f ∘ γ) =
      3 • LocallyFiniteDiagram.single (-1, 1) (by norm_num) := by
    let z : Fin 5 → ℝ := ![0, 1 / 4, 1 / 2, 3 / 4, 1]
    have hz_mono : Monotone z := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | (dsimp [z]; norm_num)
    have hseg : ∀ j : Fin 4, MonotoneOn (f ∘ γ) (Set.Icc (z j.castSucc) (z j.succ)) ∨
        AntitoneOn (f ∘ γ) (Set.Icc (z j.castSucc) (z j.succ)) := fun j ↦ by
      fin_cases j <;> dsimp [z]
      · exact Or.inl fun x hx y hy hxy ↦ hf_mono1.monotoneOn
          ⟨by linarith [hx.1], by linarith [hx.2]⟩
          ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by dsimp [γ]; linarith)
      · exact Or.inr fun x hx y hy hxy ↦ hf_anti2.antitoneOn
          ⟨by linarith [hx.1], by linarith [hx.2]⟩
          ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by dsimp [γ]; linarith)
      · exact Or.inl fun x hx y hy hxy ↦ hf_mono3.monotoneOn
          ⟨by linarith [hx.1], by linarith [hx.2]⟩
          ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by dsimp [γ]; linarith)
      · refine Or.inr fun x hx y hy hxy ↦ ?_
        have hpx := (hf_per (2 * x - 1)).symm; have hpy := (hf_per (2 * y - 1)).symm
        rw [sub_add_cancel] at hpx hpy
        dsimp [Function.comp_apply, γ]; rw [← hpx, ← hpy]
        exact hf_anti2.antitoneOn ⟨by linarith [hx.1], by linarith [hx.2]⟩
          ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
    rw [sublevelDiagram_eq_gridDiagram_of_piecewiseMonotone zero_le_one
      (hf_cont.comp (by fun_prop : Continuous γ)).continuousOn rfl rfl hz_mono hseg]
    have hv : (fun i : Fin 5 ↦ (f ∘ γ) (z i)) = ![-1, 1, -1, 1, -1] := by
      funext i
      fin_cases i <;> dsimp [z, γ]
      · simpa using hf0
      · rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]; exact hf_half
      · rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]; exact hf1
      · rw [show (2 : ℝ) * (3 / 4) = 3 / 2 by norm_num]; exact hf_3half
      · rw [show (2 : ℝ) * 1 = 1 + 1 by norm_num, hf_per, hf1]
    change gridDiagram (fun i : Fin 5 ↦ (f ∘ γ) (z i)) = _
    rw [hv, gridDiagram_five_min_max]
  have hgcd_fg : diagramGcd (sublevelDiagram 0 1 (f ∘ γ)) = 3 := by
    rw [hsub_fg, diagramGcd_smul_nat (by norm_num) (by simp) (by simp), diagramGcd_def]; simp
  exact ⟨hf_per, hf_cont, hf_fin, hnd, isReparametrization_two_mul, hsub_f, hgcd_f, hsub_fg,
    hgcd_fg, by omega, by omega⟩

/-! ### Exact separation of `familyFr` (`sn-article.tex:383`) -/

/-- **Exact separation counterexample**: for `r = 1`, `familyFr 1` is non-degenerate with
`diagramSeparation (circleSublevelDiagram (familyFr 1)) = 1 ≠ min 1 (1 / 2)`. -/
theorem erratum_familyFr_separation :
    IsNonDegeneratePeriodic (familyFr 1) ∧
      diagramSeparation (circleSublevelDiagram (familyFr 1)) = 1 ∧
      diagramSeparation (circleSublevelDiagram (familyFr 1)) ≠ min (1 : ℝ) (1 / 2) := by
  have hsep := diagramSeparation_circleSublevelDiagram_familyFr (r := 1) zero_lt_one
  rw [min_self] at hsep
  exact ⟨isNonDegeneratePeriodic_familyFr zero_lt_one, hsep, by rw [hsep]; norm_num⟩

/-! ### Gaussian covariance normalization and mixed partial (`sn-article.tex:498, 500`) -/

/-- **Gaussian covariance normalization counterexample**: at `σ = 2, l = 1, t = 0`,
`gaussianCovKernel 2 1 (0 - 0) = 4 ≠ 1 = stdGaussianKernel 1 0 0`. -/
theorem erratum_gaussianCov_diag_ne :
    gaussianCovKernel 2 1 (0 - 0) = 4 ∧
      stdGaussianKernel 1 0 0 = 1 ∧
      gaussianCovKernel 2 1 (0 - 0) ≠ stdGaussianKernel 1 0 0 := by
  have h1 : gaussianCovKernel 2 1 (0 - 0) = 4 := by
    simp [gaussianCovKernel_apply]
    norm_num
  have h2 : stdGaussianKernel 1 0 0 = 1 := stdGaussianKernel_self 1 0
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- **Gaussian mixed partial derivative counterexample**: at `l = 1, s = 1, t = 0`, the exact mixed
partial `r11 (stdGaussianKernel 1) 1 0` vanishes, differing from
`((s - t + 1) / l ^ 2) * exp (-((s - t) ^ 2) / (2 * l ^ 2))`. -/
theorem erratum_r11_stdGaussianKernel_formula :
    r11 (stdGaussianKernel 1) 1 0 = 0 ∧
      ((1 - 0 + 1 : ℝ) / 1 ^ 2) * Real.exp (-((1 - 0) ^ 2) / (2 * 1 ^ 2)) ≠ 0 ∧
      r11 (stdGaussianKernel 1) 1 0 ≠
        ((1 - 0 + 1 : ℝ) / 1 ^ 2) * Real.exp (-((1 - 0) ^ 2) / (2 * 1 ^ 2)) := by
  have hr : r11 (stdGaussianKernel 1) 1 0 = 0 := by
    rw [r11_stdGaussianKernel one_ne_zero]
    norm_num
  have hne : ((1 - 0 + 1 : ℝ) / 1 ^ 2) * Real.exp (-((1 - 0) ^ 2) / (2 * 1 ^ 2)) ≠ 0 := by
    positivity
  exact ⟨hr, hne, by rw [hr]; exact hne.symm⟩

/-! ### Section 6.1 clustering vanishing and `familyFr` estimator (`sn-article.tex:625, 641`) -/

private lemma familyFr_range_sSup_sInf {r : ℝ} (hr : 0 ≤ r) :
    sSup (Set.range (familyFr r)) = 1 + r ∧ sInf (Set.range (familyFr r)) = -1 - r := by
  have hper := familyFr_periodic r
  have hbnd : ∀ x, -1 - r ≤ familyFr r x ∧ familyFr r x ≤ 1 + r := fun x ↦ by
    rw [familyFr_apply]
    split_ifs
    · have h1 := Real.neg_one_le_sin (4 * Real.pi * Int.fract x)
      have h2 := Real.sin_le_one (4 * Real.pi * Int.fract x)
      exact ⟨by linarith, by linarith⟩
    · have h1 := Real.neg_one_le_sin (4 * Real.pi * Int.fract x)
      have h2 := Real.sin_le_one (4 * Real.pi * Int.fract x)
      exact ⟨by nlinarith, by nlinarith⟩
  have h58 : familyFr r (5 / 8) = 1 + r := by
    rw [familyFr_eq_on_Icc r ⟨by norm_num, by norm_num⟩,
      ite_eq_right_iff.mpr fun h ↦ (by norm_num at h : False).elim,
      show 4 * Real.pi * (5 / 8 : ℝ) = Real.pi / 2 + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi_div_two, mul_one]
  have h78 : familyFr r (7 / 8) = -1 - r := by
    rw [familyFr_eq_on_Icc r ⟨by norm_num, by norm_num⟩,
      ite_eq_right_iff.mpr fun h ↦ (by norm_num at h : False).elim,
      show 4 * Real.pi * (7 / 8 : ℝ) = Real.pi / 2 + Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
    ring
  have hbddA : BddAbove (Set.range (familyFr r)) := ⟨1 + r, by rintro _ ⟨x, rfl⟩; exact (hbnd x).2⟩
  have hbddB : BddBelow (Set.range (familyFr r)) := ⟨-1 - r, by rintro _ ⟨x, rfl⟩; exact (hbnd x).1⟩
  refine ⟨le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact (hbnd x).2))
      (h58 ▸ le_csSup hbddA ⟨5 / 8, rfl⟩),
    le_antisymm (h78 ▸ csInf_le hbddB ⟨7 / 8, rfl⟩)
      (le_csInf (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact (hbnd x).1))⟩

/-- **Single-linkage clustering vanishing counterexample**: for `f = familyFr 1`, the maximum
persistence point `(-2, 2)` lies in `(circleSublevelDiagram (familyFr 1)).supp`, has persistence
`4 > (sSup (Set.range (familyFr 1)) - sInf (Set.range (familyFr 1))) / 2 = 2`, yet the
single-linkage clustering estimator already vanishes (`= 1`) at scale `τ = 2 < 4`. -/
theorem erratum_clustering_persistence_and_vanishing :
    (-2, 2) ∈ (circleSublevelDiagram (familyFr 1)).supp ∧
      sSup (Set.range (familyFr 1)) - sInf (Set.range (familyFr 1)) = 4 ∧
      (sSup (Set.range (familyFr 1)) - sInf (Set.range (familyFr 1))) / 2 < (2 : ℝ) - (-2) ∧
      clusteringDiagramGcd (circleSublevelDiagram (familyFr 1)) 2 = 1 := by
  have hcirc := circleSublevelDiagram_familyFr_of_nonneg (r := 1) zero_le_one
  have hmem : (-2, 2) ∈ (circleSublevelDiagram (familyFr 1)).supp := by
    rw [hcirc, LocallyFiniteDiagram.supp_add, LocallyFiniteDiagram.supp_single]
    left
    norm_num
  obtain ⟨hsup, hinf⟩ := familyFr_range_sSup_sInf (r := 1) zero_le_one
  have hosc : sSup (Set.range (familyFr 1)) - sInf (Set.range (familyFr 1)) = 4 := by
    rw [hsup, hinf]
    norm_num
  have hvan : clusteringDiagramGcd (circleSublevelDiagram (familyFr 1)) 2 = 1 :=
    clusteringDiagramGcd_circleSublevelDiagram_eq_one_of_le (familyFr_periodic 1)
      (continuous_familyFr 1) (by rw [hosc]; norm_num)
  exact ⟨hmem, hosc, by rw [hosc]; norm_num, hvan⟩

/-- **Longest-interval clustering counterexample on `familyFr`**:
1. At `r = 1 / 2` and `τ = 2`, we have `r ≤ τ` and `τ ≤ 2 * (1 + r)`, yet
   `clusteringDiagramGcd (circleSublevelDiagram (familyFr (1 / 2))) 2 = 1 ≠ 2`.
2. At `r = 1`, `clusteringDiagramGcd (circleSublevelDiagram (familyFr 1)) τ = 1` for all `τ > 0`,
   hence `longestClusteringScaleEstimator (circleSublevelDiagram (familyFr 1)) = 1` (contrasting
   with the claim that the estimator equals `1` only for `r > 1`). -/
theorem erratum_clustering_familyFr_estimator :
    ((1 / 2 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 2 * (1 + 1 / 2) ∧
      clusteringDiagramGcd (circleSublevelDiagram (familyFr (1 / 2))) 2 = 1 ∧
      clusteringDiagramGcd (circleSublevelDiagram (familyFr (1 / 2))) 2 ≠ 2) ∧
    (∀ τ : ℝ, 0 < τ → clusteringDiagramGcd (circleSublevelDiagram (familyFr 1)) τ = 1) ∧
      longestClusteringScaleEstimator (circleSublevelDiagram (familyFr 1)) = 1 := by
  have hhalf : clusteringDiagramGcd (circleSublevelDiagram (familyFr (1 / 2))) 2 = 1 := by
    rw [circleSublevelDiagram_familyFr_of_nonneg (r := 1 / 2) (by norm_num)]
    refine clusteringDiagramGcd_eq_one_of_forall_inThickenedDiag fun p hp ↦ ?_
    simp only [LocallyFiniteDiagram.supp_add, LocallyFiniteDiagram.supp_single, Set.mem_union,
      Set.mem_singleton_iff] at hp
    rw [inThickenedDiag_iff]; rcases hp with rfl | rfl <;> norm_num
  have h1_all : ∀ τ : ℝ, 0 < τ →
      clusteringDiagramGcd (circleSublevelDiagram (familyFr 1)) τ = 1 := fun τ hτ ↦ by
    rw [circleSublevelDiagram_familyFr_of_nonneg (r := 1) zero_le_one]
    let D := LocallyFiniteDiagram.single (-1 - (1 : ℝ), 1 + 1) (by norm_num) +
      LocallyFiniteDiagram.single (-1, 1) (by norm_num)
    have hp1 : (-1 - (1 : ℝ), 1 + 1) ∈ D.supp := by simp [D]
    have hp2 : (-1, 1) ∈ D.supp := by simp [D]
    have hsupp : D.supp = {(-1 - (1 : ℝ), 1 + 1), (-1, 1)} := by ext p; simp [D, or_comm]
    rcases lt_or_ge τ 1 with hlt1 | hge1
    · have hcl2 : singleLinkageCluster D τ (-1, 1) = {(-1, 1)} := by
        ext q
        simp only [mem_singleLinkageCluster_iff, singleLinkageRel_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨_, _, hpath⟩ ↦ ?_, fun hq ↦ by subst hq; exact ⟨hp2, hp2, .refl⟩⟩
        have heq : ∀ {a b : ℝ × ℝ},
            Relation.ReflTransGen (SingleLinkageStep D τ) a b → a = b := fun hab ↦ by
          induction hab with
          | refl => rfl
          | @tail d c _ hstep ih =>
            subst ih; rw [singleLinkageStep_iff] at hstep
            have ha := hstep.1; have hc := hstep.2.1; rw [hsupp] at ha hc
            have hd := hstep.2.2
            rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
            · rfl
            · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd; norm_num at hd; linarith
            · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd; norm_num at hd; linarith
            · rfl
        exact (heq hpath).symm
      have hp2_diag : IsDiagFreeClusterPoint D τ (-1, 1) := by
        rw [isDiagFreeClusterPoint_iff]
        refine ⟨hp2, fun q hq ↦ ?_⟩
        rw [hcl2, Set.mem_singleton_iff] at hq; subst hq; rw [inThickenedDiag_iff]; linarith
      have hmult2 : clusterMult D τ (-1, 1) = 1 := by
        have hfin := finite_singleLinkageCluster_of_isDiagFreeClusterPoint hp2_diag
        rw [clusterMult_eq_sum_of_finite hfin,
          show hfin.toFinset = {(-1, 1)} from by ext q; simp [hcl2], Finset.sum_singleton]
        simp [D, LocallyFiniteDiagram.add_mult, LocallyFiniteDiagram.single_mult]
      have hdvd : clusteringDiagramGcd D τ ∣ 1 := by
        rw [clusteringDiagramGcd_def, ← hmult2]
        exact natSetGcd_dvd ⟨(-1, 1), hp2_diag, rfl⟩
      exact Nat.dvd_one.mp hdvd
    · have hp2_in : inThickenedDiag τ (-1, 1) := by rw [inThickenedDiag_iff]; linarith
      have hdist_le : dist (-1 - (1 : ℝ), (1 : ℝ) + 1) (-1, 1) ≤ τ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; norm_num; exact hge1
      have hrel12 : SingleLinkageRel D τ (-1 - (1 : ℝ), 1 + 1) (-1, 1) :=
        (singleLinkageRel_iff _ _ _ _).mpr ⟨hp1, hp2, Relation.ReflTransGen.single
          ((singleLinkageStep_iff _ _ _ _).mpr ⟨hp1, hp2, hdist_le⟩)⟩
      have hempty : {p | IsDiagFreeClusterPoint D τ p} = ∅ := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hp; rw [isDiagFreeClusterPoint_iff] at hp; have hps := hp.1; rw [hsupp] at hps
        rcases hps with rfl | rfl
        · exact hp.2 (-1, 1) ((mem_singleLinkageCluster_iff _ _ _ _).mpr hrel12) hp2_in
        · exact hp.2 (-1, 1) (self_mem_singleLinkageCluster hp2) hp2_in
      rw [clusteringDiagramGcd_def, hempty]; simp
  exact ⟨⟨by norm_num, by norm_num, hhalf, by omega⟩, h1_all,
    longestClusteringScaleEstimator_eq_one_of_forall_eq_one h1_all⟩

/-! ### Constant function diagram support (Lemma 10, `lem:diagram_of_a_fct`, `sn-article.tex:781`)
-/

/-- **Constant-function diagram support counterexample**: for a constant function `f ≡ 0`, the
sublevel persistence diagrams on `[0, 1]` and `S¹` are zero (`supp = ∅`), so
`(inf f, sup f) = (0, 0)` does not belong to `supp`. -/
theorem erratum_diagram_of_const :
    let f : ℝ → ℝ := fun _ ↦ 0
    Function.Periodic f 1 ∧ Continuous f ∧
      (sublevelDiagram 0 1 f).supp = ∅ ∧ (circleSublevelDiagram f).supp = ∅ ∧
      (sInf (f '' Set.Icc 0 1), sSup (f '' Set.Icc 0 1)) ∉ (sublevelDiagram 0 1 f).supp ∧
      (sInf (Set.range f), sSup (Set.range f)) ∉ (circleSublevelDiagram f).supp := by
  intro f
  have hsub : sublevelDiagram 0 1 f = 0 := sublevelDiagram_const 0 1 0
  have hcirc : circleSublevelDiagram f = 0 := circleSublevelDiagram_const 0
  have hsupp_sub : (sublevelDiagram 0 1 f).supp = ∅ := by
    rw [hsub, LocallyFiniteDiagram.supp_zero]
  have hsupp_circ : (circleSublevelDiagram f).supp = ∅ := by
    rw [hcirc, LocallyFiniteDiagram.supp_zero]
  exact ⟨fun _ ↦ rfl, continuous_const, hsupp_sub, hsupp_circ,
    by rw [hsupp_sub]; exact Set.notMem_empty _,
    by rw [hsupp_circ]; exact Set.notMem_empty _⟩

/-! ### Non-unique maximum persistence in realizability
(Lemma 11, `lem:diagram_is_realizable`, `sn-article.tex:805, 842`) -/

/-- **Non-unique maximum persistence realizability counterexample**:
`D₀ = 4 • δ_{(-2, 2)} + 2 • δ_{(-1, 1)}` fails the unique-most-persistent-slot condition (its
maximum persistence point `(-2, 2)` has multiplicity `4`), yet `D₀` is realized both by a
continuous `1`-periodic function `f` and by a continuous `(1 / 2)`-periodic function `g`. -/
theorem erratum_realizability_nonunique_max_pers :
    let D₀ : LocallyFiniteDiagram :=
      4 • LocallyFiniteDiagram.single (-2, 2) (by norm_num) +
        2 • LocallyFiniteDiagram.single (-1, 1) (by norm_num)
    D₀.supp.Finite ∧ (-2, 2) ∈ D₀.supp ∧
      (∀ p ∈ D₀.supp, -2 ≤ p.1 ∧ p.2 ≤ 2) ∧ diagramGcd D₀ = 2 ∧
      ¬ (∃ s : D₀.Slot, D₀.point s = (-2, 2) ∧
        ∀ t : D₀.Slot, t ≠ s → (D₀.point t).2 - (D₀.point t).1 < 2 - (-2)) ∧
      (∃ f : ℝ → ℝ, Function.Periodic f 1 ∧ Continuous f ∧ HasFiniteLocalExtremaOn 0 1 f ∧
        sublevelDiagram 0 1 f = D₀ ∧ circleSublevelDiagram f = D₀) ∧
      (∃ g : ℝ → ℝ, Function.Periodic g (1 / 2) ∧ Function.Periodic g 1 ∧ Continuous g ∧
        HasFiniteLocalExtremaOn 0 1 g ∧ circleSublevelDiagram g = D₀) := by
  intro D₀
  have hne : ((-2 : ℝ), (2 : ℝ)) ≠ (-1, 1) := by norm_num
  have hsupp : D₀.supp = {(-2, 2), (-1, 1)} := by
    ext p
    simp [D₀, LocallyFiniteDiagram.supp_add, LocallyFiniteDiagram.supp_smul_nat,
      LocallyFiniteDiagram.supp_single, or_comm]
  have hfin : D₀.supp.Finite := by
    rw [hsupp]
    exact (Set.finite_singleton _).insert _
  have hmem : (-2, 2) ∈ D₀.supp := by rw [hsupp]; left; rfl
  have hbnd : ∀ p ∈ D₀.supp, -2 ≤ p.1 ∧ p.2 ≤ 2 := by
    intro p hp
    rw [hsupp] at hp
    rcases hp with rfl | rfl <;> norm_num
  have hm1 : D₀.mult (-2, 2) = 4 := by
    simp [D₀, LocallyFiniteDiagram.add_mult, LocallyFiniteDiagram.smul_nat_mult,
      LocallyFiniteDiagram.single_mult, hne]
  have hm2 : D₀.mult (-1, 1) = 2 := by
    simp [D₀, LocallyFiniteDiagram.add_mult, LocallyFiniteDiagram.smul_nat_mult,
      LocallyFiniteDiagram.single_mult, hne.symm]
  have hgcd : diagramGcd D₀ = 2 := by
    have himg : D₀.mult '' D₀.supp = {4, 2} := by
      rw [hsupp]
      ext m
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨p, rfl | rfl, rfl⟩
        · exact Or.inl hm1
        · exact Or.inr hm2
      · rintro (rfl | rfl)
        · exact ⟨(-2, 2), Or.inl rfl, hm1⟩
        · exact ⟨(-1, 1), Or.inr rfl, hm2⟩
    rw [diagramGcd_def, himg]
    refine Nat.dvd_antisymm ?_ ?_
    · exact natSetGcd_dvd (by simp)
    · refine dvd_natSetGcd ⟨4, by simp⟩ ((Set.finite_singleton _).insert _) fun m hm ↦ ?_
      rcases hm with rfl | rfl <;> norm_num
  have hnot_uniq : ¬ (∃ s : D₀.Slot, D₀.point s = (-2, 2) ∧
      ∀ t : D₀.Slot, t ≠ s → (D₀.point t).2 - (D₀.point t).1 < 2 - (-2)) := by
    intro h
    have hm_eq := ((exists_unique_most_persistent_slot_iff D₀ (-2) 2).mp h).2.1
    omega
  obtain ⟨f, hf_per, hf_cont, hf_fin, _, _, _, hf_sub, hf_circ⟩ :=
    diagram_is_realizable hfin hmem hbnd
  obtain ⟨g, hg_per_half, hg_per_one, hg_cont, hg_fin, hg_circ, _⟩ :=
    same_diagram_non_identifiability hf_per hf_cont hf_fin
  rw [hf_circ, hgcd] at hg_per_half
  rw [hf_circ] at hg_circ
  norm_num at hg_per_half
  exact ⟨hfin, hmem, hbnd, hgcd, hnot_uniq, ⟨f, hf_per, hf_cont, hf_fin, hf_sub, hf_circ⟩,
    ⟨g, hg_per_half, hg_per_one, hg_cont, hg_fin, hg_circ⟩⟩

/-! ### Gaussian tail formula slip and Appendix C counterexample
(Proposition 14, `prop:iid_gaussian_N_stability`, `sn-article.tex:899, 903–904`) -/

private lemma cdf_gaussianReal_zero_one_le_sharp {x : ℝ} (hx : 0 ≤ x) :
    cdf (gaussianReal 0 1) x ≤ 1 / 2 + (10 / 21) * x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    norm_num
  · have hcont : ContinuousOn (cdf (gaussianReal 0 1)) (Set.Icc 0 x) := fun t _ ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal
        0 one_ne_zero t).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (cdf (gaussianReal 0 1))
      (gaussianPDFReal 0 1) hx_pos hcont
      (fun t _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t)
    have hpdf : gaussianPDFReal 0 1 c ≤ 10 / 21 := by
      rw [gaussianPDFReal_def]
      dsimp only
      have hexp : Real.exp (-(c - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_div, neg_nonpos]; positivity
      have hsqrt_ge : (21 / 10 : ℝ) ≤ √(2 * Real.pi * ((1 : NNReal) : ℝ)) := by
        have hpi := Real.pi_gt_three
        rw [show (21 / 10 : ℝ) = √((21 / 10 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
        exact Real.sqrt_le_sqrt (by norm_num; linarith)
      have hinv : (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ ≤ 10 / 21 := by
        rw [show (10 / 21 : ℝ) = (21 / 10 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ (by norm_num) hsqrt_ge
      calc
        (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ *
            Real.exp (-(c - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)))
          ≤ (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ ≤ 10 / 21 := by simpa using hinv
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, sub_zero] at hc
    have hslope : cdf (gaussianReal 0 1) x - 1 / 2 = gaussianPDFReal 0 1 c * x := by
      rw [hc]; field_simp [hx_pos.ne']
    nlinarith

private lemma cdf_gaussianReal_zero_one_le {x : ℝ} (hx : 0 ≤ x) :
    cdf (gaussianReal 0 1) x ≤ 1 / 2 + x / 2 :=
  (cdf_gaussianReal_zero_one_le_sharp hx).trans (by linarith)

/-- **Gaussian two-sided tail formula counterexample**: `1 - Φ(α / σ)` differs strictly from
`ℙ(|W₀| ≤ α) = 1 - 2 Φ(-α / σ)` whenever `0 < α, 0 < σ`, and `3 * α ≤ σ` (for instance at
`α = 1, σ = 10`). -/
theorem erratum_gaussian_tail_formula_slip :
    (∀ {α σ : ℝ}, 0 < α → 0 < σ → 3 * α ≤ σ →
      1 - 2 * cdf (gaussianReal 0 1) (-(α / σ)) < 1 - cdf (gaussianReal 0 1) (α / σ)) ∧
    1 - 2 * cdf (gaussianReal 0 1) (-((1 : ℝ) / 10)) ≠
      1 - cdf (gaussianReal 0 1) ((1 : ℝ) / 10) := by
  have hgen : ∀ {α σ : ℝ}, 0 < α → 0 < σ → 3 * α ≤ σ →
      1 - 2 * cdf (gaussianReal 0 1) (-(α / σ)) < 1 - cdf (gaussianReal 0 1) (α / σ) := by
    intro α σ hα hσ hle
    have hx : 0 ≤ α / σ := (div_pos hα hσ).le
    have hx_le : α / σ ≤ 1 / 3 := (div_le_iff₀ hσ).mpr (by linarith)
    have hcdf := cdf_gaussianReal_zero_one_le_sharp hx
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    linarith
  exact ⟨hgen, (hgen zero_lt_one (by norm_num) (by norm_num)).ne⟩

private lemma piecewiseLinearInterp_strictMono_or_strictAnti_of_ne {ω : ℝ} (hω : 0 < ω)
    {M : ℕ} (a : Fin (M + 1) → ℝ) (m : Fin M) (hne : a m.castSucc ≠ a m.succ) :
    StrictMonoOn (piecewiseLinearInterp ω a) (Set.Icc ((m.1 : ℝ) / ω) (((m.1 : ℝ) + 1) / ω)) ∨
      StrictAntiOn (piecewiseLinearInterp ω a)
        (Set.Icc ((m.1 : ℝ) / ω) (((m.1 : ℝ) + 1) / ω)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine Or.inl fun x hx y hy hxy ↦ ?_
    rw [piecewiseLinearInterp_eq_on_Icc hω a m hx, piecewiseLinearInterp_eq_on_Icc hω a m hy]
    have hdiff : 0 < a m.succ - a m.castSucc := sub_pos.mpr hlt
    have hmul : (a m.succ - a m.castSucc) * (ω * x) < (a m.succ - a m.castSucc) * (ω * y) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hxy hω) hdiff
    linarith
  · refine Or.inr fun x hx y hy hxy ↦ ?_
    rw [piecewiseLinearInterp_eq_on_Icc hω a m hx, piecewiseLinearInterp_eq_on_Icc hω a m hy]
    have hdiff : 0 < a m.castSucc - a m.succ := sub_pos.mpr hgt
    have hmul : (a m.castSucc - a m.succ) * (ω * x) < (a m.castSucc - a m.succ) * (ω * y) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hxy hω) hdiff
    linarith

private lemma noisyDiagramGcd_piecewiseLinearInterp_eq_one_of_pairwise_sep {ω τ : ℝ} (hω : 0 < ω)
    (hτ : 0 < τ) {M : ℕ} (hM : 1 ≤ M) (a : Fin (M + 1) → ℝ)
    (hsep : ∀ m k : Fin (M + 1), m < k → 2 * τ < |a m - a k|) :
    noisyDiagramGcd (sublevelDiagram 0 ((M : ℝ) / ω) (piecewiseLinearInterp ω a)) τ = 1 := by
  have hsep_ne : ∀ {m k : Fin (M + 1)}, m ≠ k → 2 * τ < |a m - a k| := fun {m k} hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hsep m k hlt
    · simpa [abs_sub_comm] using hsep k m hgt
  let g := piecewiseLinearInterp ω a
  let b : ℝ := (M : ℝ) / ω
  have hb_pos : 0 < b := div_pos (by exact_mod_cast hM) hω
  have hg_cont : ContinuousOn g (Set.Icc 0 b) := continuousOn_piecewiseLinearInterp ω a _
  let z : Fin (M + 1) → ℝ := fun m ↦ (m.1 : ℝ) / ω
  have hz0 : z 0 = 0 := by simp [z]
  have hzM : z (Fin.last M) = b := rfl
  have hz_strict : StrictMono z := fun i j hij ↦
    div_lt_div_of_pos_right (by exact_mod_cast hij) hω
  have hseg : ∀ j : Fin M,
      StrictMonoOn g (Set.Icc (z j.castSucc) (z j.succ)) ∨
        StrictAntiOn g (Set.Icc (z j.castSucc) (z j.succ)) := fun j ↦ by
    have hne_idx : j.castSucc ≠ j.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
    have hne_val : a j.castSucc ≠ a j.succ := fun heq ↦ by
      have hgt := hsep_ne hne_idx
      rw [heq, sub_self, abs_zero] at hgt
      linarith
    simpa [g, z, Nat.cast_add, Nat.cast_one] using
      piecewiseLinearInterp_strictMono_or_strictAnti_of_ne hω a j hne_val
  have hfin : {x | x ∈ Set.Icc 0 b ∧
      (IsLocalMinOn g (Set.Icc 0 b) x ∨ IsLocalMaxOn g (Set.Icc 0 b) x)}.Finite :=
    finite_localExtrema_of_strictMono_partition hz0 hzM hz_strict hseg
  obtain ⟨m₀, _, hm₀_inf⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty a
  obtain ⟨m₁, _, hm₁_sup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty a
  have hm₀₁ : m₀ ≠ m₁ := by
    intro heq
    have h01 : (0 : Fin (M + 1)) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    have ha01 : a 0 ≠ a ⟨1, by omega⟩ := fun h ↦ by
      have hgt := hsep_ne h01; rw [h, sub_self, abs_zero] at hgt; linarith
    have hle0 : a m₀ ≤ a 0 := hm₀_inf ▸ Finset.inf'_le a (Finset.mem_univ 0)
    have hge0 : a 0 ≤ a m₁ := hm₁_sup ▸ Finset.le_sup' a (Finset.mem_univ 0)
    have hle1 : a m₀ ≤ a ⟨1, by omega⟩ := hm₀_inf ▸ Finset.inf'_le a (Finset.mem_univ ⟨1, by omega⟩)
    have hge1 : a ⟨1, by omega⟩ ≤ a m₁ := hm₁_sup ▸ Finset.le_sup' a (Finset.mem_univ ⟨1, by omega⟩)
    rw [heq] at hle0 hle1
    exact ha01 ((le_antisymm hle0 hge0).symm.trans (le_antisymm hle1 hge1))
  have ha_le : ∀ t ∈ Set.Icc 0 b, a m₀ ≤ g t ∧ g t ≤ a m₁ := by
    intro t ht
    have hcell : ∃ m : Fin M, t ∈ Set.Icc (z m.castSucc) (z m.succ) := by
      rcases lt_or_eq_of_le ht.2 with hlt | hEq
      · have hwt0 : 0 ≤ ω * t := mul_nonneg hω.le ht.1
        let m : Fin M := ⟨⌊ω * t⌋₊, (Nat.floor_lt hwt0).mpr ((lt_div_iff₀' hω).mp hlt)⟩
        refine ⟨m, (div_le_iff₀' hω).mpr (Nat.floor_le hwt0), ?_⟩
        dsimp [z, Fin.val_succ]; rw [Nat.cast_add, Nat.cast_one]
        exact (le_div_iff₀' hω).mpr (Nat.lt_floor_add_one (ω * t)).le
      · let m : Fin M := ⟨M - 1, by omega⟩
        have hm1 : ((m.1 + 1 : ℕ) : ℝ) = (M : ℝ) := by
          dsimp [m]; exact_mod_cast (by omega : M - 1 + 1 = M)
        refine ⟨m, ?_, ?_⟩
        · dsimp [z]; rw [hEq]
          exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : M - 1 ≤ M)) hω.le
        · dsimp [z, Fin.val_succ]; rw [hm1, hEq]
    obtain ⟨m, hm⟩ := hcell
    have hg_cs : g (z m.castSucc) = a m.castSucc := piecewiseLinearInterp_node hω a m.castSucc
    have hg_sc : g (z m.succ) = a m.succ := piecewiseLinearInterp_node hω a m.succ
    have hcs_min : a m₀ ≤ a m.castSucc := hm₀_inf ▸ Finset.inf'_le a (Finset.mem_univ _)
    have hsc_min : a m₀ ≤ a m.succ := hm₀_inf ▸ Finset.inf'_le a (Finset.mem_univ _)
    have hcs_max : a m.castSucc ≤ a m₁ := hm₁_sup ▸ Finset.le_sup' a (Finset.mem_univ _)
    have hsc_max : a m.succ ≤ a m₁ := hm₁_sup ▸ Finset.le_sup' a (Finset.mem_univ _)
    have hle_cs_sc : z m.castSucc ≤ z m.succ := (hz_strict Fin.castSucc_lt_succ).le
    rcases hseg m with hinc | hdec
    · exact ⟨hcs_min.trans (hg_cs ▸ hinc.monotoneOn ⟨le_rfl, hle_cs_sc⟩ hm hm.1),
        (hinc.monotoneOn hm ⟨hle_cs_sc, le_rfl⟩ hm.2).trans (hg_sc ▸ hsc_max)⟩
    · exact ⟨hsc_min.trans (hg_sc ▸ hdec.antitoneOn hm ⟨hle_cs_sc, le_rfl⟩ hm.2),
        (hdec.antitoneOn ⟨le_rfl, hle_cs_sc⟩ hm hm.1).trans (hg_cs ▸ hcs_max)⟩
  have hz_mem : ∀ m : Fin (M + 1), z m ∈ Set.Icc 0 b := fun m ↦
    ⟨hz0 ▸ hz_strict.monotone (Fin.zero_le m), hzM ▸ hz_strict.monotone (Fin.le_last m)⟩
  have hg_node : ∀ m : Fin (M + 1), g (z m) = a m := piecewiseLinearInterp_node hω a
  have hne_img : (g '' Set.Icc 0 b).Nonempty := ⟨g 0, ⟨0, ⟨le_rfl, hb_pos.le⟩, rfl⟩⟩
  have hinf_eq : sInf (g '' Set.Icc 0 b) = a m₀ := le_antisymm
    (hg_node m₀ ▸ csInf_le (isCompact_Icc.bddBelow_image hg_cont) ⟨z m₀, hz_mem m₀, rfl⟩)
    (le_csInf hne_img fun _ ⟨t, ht, hgt⟩ ↦ hgt ▸ (ha_le t ht).1)
  have hsup_eq : sSup (g '' Set.Icc 0 b) = a m₁ := le_antisymm
    (csSup_le hne_img fun _ ⟨t, ht, hgt⟩ ↦ hgt ▸ (ha_le t ht).2)
    (hg_node m₁ ▸ le_csSup (isCompact_Icc.bddAbove_image hg_cont) ⟨z m₁, hz_mem m₁, rfl⟩)
  have ham₀₁_le : a m₀ ≤ a m₁ := (ha_le (z m₀) (hz_mem m₀)).2.trans' (hg_node m₀).ge
  have hgap : 2 * τ < a m₁ - a m₀ := by
    have hgt := hsep_ne hm₀₁
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ham₀₁_le)] at hgt
  let p₀ : ℝ × ℝ := (a m₀, a m₁)
  have hp₀_supp : p₀ ∈ (sublevelDiagram 0 b g).supp := by
    have hlt : sInf (g '' Set.Icc 0 b) < sSup (g '' Set.Icc 0 b) := by
      rw [hinf_eq, hsup_eq]; linarith
    simpa [p₀, hinf_eq, hsup_eq] using min_max_mem_supp_sublevelDiagram hb_pos.le hg_cont hlt
  have hp₀_ndiag : ¬ inThickenedDiag τ p₀ := by rw [not_inThickenedDiag_iff]; exact hgap
  have hlocalMin_knot : ∀ c : LocalMinSet 0 b g, ∃ k : Fin (M + 1), c.1 = z k := by
    intro c
    have hc_mem := (mem_localMinSet_iff).mp c.2
    by_contra hnot
    push Not at hnot
    have hc_pos : 0 < c.1 := lt_of_le_of_ne hc_mem.1.1 (fun h ↦ hnot 0 (h.symm.trans hz0.symm))
    have hc_lt : c.1 < b :=
      lt_of_le_of_ne hc_mem.1.2 (fun h ↦ hnot (Fin.last M) (h.trans hzM.symm))
    have hwt0 : 0 ≤ ω * c.1 := mul_nonneg hω.le hc_mem.1.1
    let j : Fin M := ⟨⌊ω * c.1⌋₊, (Nat.floor_lt hwt0).mpr ((lt_div_iff₀' hω).mp hc_lt)⟩
    have hjL : z j.castSucc < c.1 := lt_of_le_of_ne ((div_le_iff₀' hω).mpr (Nat.floor_le hwt0))
      (fun h ↦ hnot j.castSucc h.symm)
    have hjR : c.1 < z j.succ := by
      refine lt_of_le_of_ne ?_ (fun h ↦ hnot j.succ h)
      dsimp [z, Fin.val_succ]; rw [Nat.cast_add, Nat.cast_one]
      exact (le_div_iff₀' hω).mpr (Nat.lt_floor_add_one (ω * c.1)).le
    have hnhds : nhdsWithin c.1 (Set.Icc 0 b) = nhds c.1 :=
      nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hc_pos hc_lt)
    have hmin' : ∀ᶠ y in nhds c.1, g c.1 ≤ g y := by
      simpa [IsLocalMinOn, IsMinFilter, hnhds] using hc_mem.2
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmin'
    let r := min (ε / 2) (min ((c.1 - z j.castSucc) / 2) ((z j.succ - c.1) / 2))
    have hr : 0 < r := lt_min (half_pos hε) (lt_min (by linarith) (by linarith))
    have hr1 : r ≤ ε / 2 := min_le_left _ _
    have hr2 : r ≤ (c.1 - z j.castSucc) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hr3 : r ≤ (z j.succ - c.1) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hcI : c.1 ∈ Set.Icc (z j.castSucc) (z j.succ) := ⟨hjL.le, hjR.le⟩
    have hL : c.1 - r ∈ Set.Icc (z j.castSucc) (z j.succ) := ⟨by linarith, by linarith⟩
    have hR : c.1 + r ∈ Set.Icc (z j.castSucc) (z j.succ) := ⟨by linarith, by linarith⟩
    have hgL : g c.1 ≤ g (c.1 - r) :=
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hgR : g c.1 ≤ g (c.1 + r) :=
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    rcases hseg j with hinc | hdec
    · exact not_lt_of_ge hgL (hinc hL hcI (by linarith))
    · exact not_lt_of_ge hgR (hdec hcI hR (by linarith))
  obtain ⟨e, he⟩ := exists_bijection_localMin_slots hb_pos hg_cont hfin
  let D := sublevelDiagram 0 b g
  let s₀ : {s : D.Slot // dist (D.point s) p₀ ≤ τ} :=
    ⟨⟨p₀, ⟨0, hp₀_supp⟩⟩, by change dist p₀ p₀ ≤ τ; rw [dist_self]; exact hτ.le⟩
  have huniq : ∀ s : {s : D.Slot // dist (D.point s) p₀ ≤ τ}, s = s₀ := by
    have h_m₀ : ∀ s : D.Slot, dist (D.point s) p₀ ≤ τ → (e.symm s).1 = z m₀ := by
      intro s hs
      obtain ⟨k, hk⟩ := hlocalMin_knot (e.symm s)
      have hpt : D.point s = (g (e.symm s).1, deathOfLocalMin 0 b g (e.symm s)) := by
        simpa [e.apply_symm_apply s] using he (e.symm s)
      have hd1 : |g (e.symm s).1 - a m₀| ≤ τ := by
        have h := hs
        rw [hpt, Prod.dist_eq, Real.dist_eq] at h
        exact (le_max_left _ _).trans h
      rw [hk, hg_node k] at hd1
      have hkm : k = m₀ := by
        by_contra hne
        have hgt := hsep_ne hne
        linarith
      rwa [hkm] at hk
    intro s
    apply Subtype.ext
    exact e.symm.injective (Subtype.ext ((h_m₀ s.1 s.2).trans (h_m₀ s₀.1 s₀.2).symm))
  have hball1 : ballMult D p₀ τ = 1 := by
    let eU : {s : D.Slot // dist (D.point s) p₀ ≤ τ} ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ s₀, fun s ↦ (huniq s).symm, fun _ ↦ rfl⟩
    rw [ballMult_def, Nat.card_congr eU, Nat.card_eq_fintype_card, Fintype.card_unit]
  have hdvd : noisyDiagramGcd D τ ∣ 1 := by
    rw [noisyDiagramGcd_def, ← hball1]
    exact natSetGcd_dvd ⟨p₀, ⟨hp₀_supp, hp₀_ndiag⟩, rfl⟩
  exact Nat.dvd_one.mp hdvd

private lemma prob_iidGaussian_sub_abs_le {M : ℕ} {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (c : Fin (M + 1) → ℝ) {m k : Fin (M + 1)} (hmk : m ≠ k) :
    (iidGaussianSampleMeasure M σ).real
        {w : Fin (M + 1) → ℝ | |c m + w m - (c k + w k)| ≤ 2 * τ} ≤
      (2 * τ) / σ := by
  let v : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
  let P := iidGaussianSampleMeasure M σ
  let X : Fin (M + 1) → (Fin (M + 1) → ℝ) → ℝ := fun i w ↦ w i
  have hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 v) P := fun i ↦ by
    refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
    dsimp [P, X]
    rw [iidGaussianSampleMeasure_def]
    exact (measurePreserving_eval (fun _ : Fin (M + 1) ↦ gaussianReal 0 v) i).map_eq
  have hindep_all : iIndepFun X P := by
    simpa [P, iidGaussianSampleMeasure_def, X] using
      iIndepFun_pi (μ := fun _ : Fin (M + 1) ↦ gaussianReal 0 v) (fun _ ↦ aemeasurable_id)
  have hmk_indep : IndepFun (X m) (-(X k)) P :=
    (hindep_all.indepFun hmk).comp measurable_id measurable_neg
  have hmap : P.map (fun w ↦ w m - w k) = gaussianReal 0 (v + v) := by
    have hfun : (fun w : Fin (M + 1) → ℝ ↦ w m - w k) = X m + -(X k) := by
      ext w; simp [X, sub_eq_add_neg]
    rw [hfun,
      gaussianReal_add_gaussianReal_of_indepFun hmk_indep (hlaw m) (gaussianReal_neg (hlaw k)),
      neg_zero, add_zero]
  let a : ℝ := c k - c m - 2 * τ
  let b : ℝ := c k - c m + 2 * τ
  have hset : {w : Fin (M + 1) → ℝ | |c m + w m - (c k + w k)| ≤ 2 * τ} =
      (fun w ↦ w m - w k) ⁻¹' Set.Icc a b := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, abs_le, a, b]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmeas_sub : Measurable (fun w : Fin (M + 1) → ℝ ↦ w m - w k) :=
    (measurable_pi_apply m).sub (measurable_pi_apply k)
  have hvv : v + v ≠ 0 := fun h0 ↦ by
    have hreal : (σ ^ 2 + σ ^ 2 : ℝ) = 0 := congrArg NNReal.toReal h0
    nlinarith
  have hreal_eq : P.real {w : Fin (M + 1) → ℝ | |c m + w m - (c k + w k)| ≤ 2 * τ} =
      ∫ x in Set.Icc a b, gaussianPDFReal 0 (v + v) x := by
    rw [hset, Measure.real_def, ← Measure.map_apply hmeas_sub measurableSet_Icc, hmap,
      gaussianReal_apply_eq_integral 0 hvv, ENNReal.toReal_ofReal
        (setIntegral_nonneg measurableSet_Icc fun x _ ↦ gaussianPDFReal_nonneg _ _ _)]
  have hpdf_le : ∀ x : ℝ, gaussianPDFReal 0 (v + v) x ≤ 1 / (2 * σ) := fun x ↦ by
    rw [gaussianPDFReal_def]
    dsimp only
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * ((v + v : NNReal) : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_div, neg_nonpos]; positivity
    have hsqrt_ge : 2 * σ ≤ √(2 * Real.pi * ((v + v : NNReal) : ℝ)) := by
      have hpi := Real.pi_gt_three
      rw [show 2 * σ = √((2 * σ) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
      refine Real.sqrt_le_sqrt ?_
      have hvv_r : ((v + v : NNReal) : ℝ) = σ ^ 2 + σ ^ 2 := rfl
      rw [hvv_r]
      nlinarith [sq_nonneg σ]
    have hinv : (√(2 * Real.pi * ((v + v : NNReal) : ℝ)))⁻¹ ≤ 1 / (2 * σ) := by
      rw [one_div]; exact inv_anti₀ (by linarith) hsqrt_ge
    calc
      (√(2 * Real.pi * ((v + v : NNReal) : ℝ)))⁻¹ *
          Real.exp (-(x - 0) ^ 2 / (2 * ((v + v : NNReal) : ℝ)))
        ≤ (√(2 * Real.pi * ((v + v : NNReal) : ℝ)))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ ≤ 1 / (2 * σ) := by simpa using hinv
  have hint_le : (∫ x in Set.Icc a b, gaussianPDFReal 0 (v + v) x) ≤
      ∫ _ in Set.Icc a b, (1 / (2 * σ) : ℝ) :=
    setIntegral_mono_on (integrable_gaussianPDFReal 0 (v + v)).integrableOn
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      measurableSet_Icc fun x _ ↦ hpdf_le x
  have hconst_int : (∫ _ in Set.Icc a b, (1 / (2 * σ) : ℝ)) = (4 * τ) * (1 / (2 * σ)) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal
      (by dsimp [a, b]; linarith)]
    dsimp [a, b]; ring
  rw [hreal_eq]
  refine hint_le.trans_eq ?_
  rw [hconst_int]; field_simp [hσ.ne']; ring

private lemma iteratedDeriv_cos_mul_left (a : ℝ) :
    ∀ (k : ℕ) (x : ℝ),
      iteratedDeriv k (fun t ↦ Real.cos (a * t)) x = a ^ k * iteratedDeriv k Real.cos (a * x)
  | 0, x => by simp
  | k + 1, x => by
    rw [iteratedDeriv_succ]
    have hfun : (iteratedDeriv k fun t ↦ Real.cos (a * t)) =
        fun t ↦ a ^ k * iteratedDeriv k Real.cos (a * t) :=
      funext fun t ↦ iteratedDeriv_cos_mul_left a k t
    rw [hfun]
    have hd : HasDerivAt (fun t ↦ a ^ k * iteratedDeriv k Real.cos (a * t))
        (a ^ k * (deriv (iteratedDeriv k Real.cos) (a * x) * a)) x := by
      have h1 : HasDerivAt (fun t ↦ a * t) a x := by simpa using (hasDerivAt_id' x).const_mul a
      exact ((Real.differentiable_iteratedDeriv_cos k (a * x)).hasDerivAt.comp x h1).const_mul _
    rw [hd.deriv, ← iteratedDeriv_succ]
    ring

private lemma samplingConst_two_mul_cos_two_pi_le :
    samplingConst (fun x : ℝ ↦ 2 * Real.cos (2 * Real.pi * x)) (fun t : ℝ ↦ 2 * t) ≤ 4608 := by
  let f : ℝ → ℝ := fun x ↦ 2 * Real.cos (2 * Real.pi * x)
  let γ : ℝ → ℝ := fun t ↦ 2 * t
  have hf_deriv_le : ∀ (k : ℕ) (x : ℝ), |iteratedDeriv k f x| ≤ 2 * (8 : ℝ) ^ k := fun k x ↦ by
    have hf_eq : f = fun t ↦ 2 * Real.cos (2 * Real.pi * t) := rfl
    rw [hf_eq, iteratedDeriv_const_mul_field, iteratedDeriv_cos_mul_left]
    have hpi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
    have hpi_nn : 0 ≤ 2 * Real.pi := by positivity
    have hpow : (2 * Real.pi) ^ k ≤ 8 ^ k := pow_le_pow_left₀ hpi_nn hpi k
    have hcos := Real.abs_iteratedDeriv_cos_le_one k (2 * Real.pi * x)
    calc
      |2 * ((2 * Real.pi) ^ k * iteratedDeriv k Real.cos (2 * Real.pi * x))|
        = 2 * (2 * Real.pi) ^ k * |iteratedDeriv k Real.cos (2 * Real.pi * x)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_pow, abs_of_nonneg hpi_nn]
          ring
      _ ≤ 2 * (2 * Real.pi) ^ k * 1 := mul_le_mul_of_nonneg_left hcos (by positivity)
      _ ≤ 2 * 8 ^ k := by nlinarith
  have hsup_f : ∀ k : ℕ, supNormDeriv k f ≤ 2 * (8 : ℝ) ^ k := fun k ↦ by
    rw [supNormDeriv_def]
    exact csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _)
      (by rintro _ ⟨x, _, rfl⟩; exact hf_deriv_le k x)
  have hγ1_eq : iteratedDeriv 1 γ = fun _ ↦ (2 : ℝ) := by
    ext t; rw [iteratedDeriv_one]; simp [γ]
  have hγ2_eq : iteratedDeriv 2 γ = fun _ ↦ (0 : ℝ) := by
    ext t; rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, hγ1_eq]; simp
  have hγ3_eq : iteratedDeriv 3 γ = fun _ ↦ (0 : ℝ) := by
    ext t; rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hγ2_eq]; simp
  have hsup_γ1 : supNormDerivIcc 1 γ ≤ 2 := by
    rw [supNormDerivIcc_def]
    refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨t, _, rfl⟩; rw [hγ1_eq]; norm_num
  have hsup_γ2 : supNormDerivIcc 2 γ = 0 := by
    refine le_antisymm ?_ (supNormDerivIcc_nonneg 2 γ)
    rw [supNormDerivIcc_def]
    refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨t, _, rfl⟩; rw [hγ2_eq]; norm_num
  have hsup_γ3 : supNormDerivIcc 3 γ = 0 := by
    refine le_antisymm ?_ (supNormDerivIcc_nonneg 3 γ)
    rw [supNormDerivIcc_def]
    refine csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) ?_
    rintro _ ⟨t, _, rfl⟩; rw [hγ3_eq]; norm_num
  have hγ1_nn := supNormDerivIcc_nonneg 1 γ
  have hp2 : supNormDeriv 2 f * supNormDerivIcc 1 γ ^ 2 ≤ (2 * (8 : ℝ) ^ 2) * 2 ^ 2 :=
    mul_le_mul (hsup_f 2) (pow_le_pow_left₀ hγ1_nn hsup_γ1 2) (sq_nonneg _) (by norm_num)
  have hp3 : supNormDeriv 3 f * supNormDerivIcc 1 γ ^ 3 ≤ (2 * (8 : ℝ) ^ 3) * 2 ^ 3 :=
    mul_le_mul (hsup_f 3) (pow_le_pow_left₀ hγ1_nn hsup_γ1 3) (pow_nonneg hγ1_nn 3) (by norm_num)
  rw [samplingConst_def, hsup_γ2, hsup_γ3]
  norm_num at hp2 hp3 ⊢
  linarith

private lemma two_mul_cos_two_pi_circleSublevelDiagram :
    circleSublevelDiagram (fun x : ℝ ↦ 2 * Real.cos (2 * Real.pi * x)) =
      LocallyFiniteDiagram.single (-2, 2) (by norm_num) := by
  let f : ℝ → ℝ := fun x ↦ 2 * Real.cos (2 * Real.pi * x)
  have hf_per : Function.Periodic f 1 := fun x ↦ by dsimp [f]; rw [cos_two_pi_add_one]
  have hf_cont : Continuous f := by fun_prop
  have hf0_max : ∀ x, f x ≤ f 0 := fun x ↦ by
    dsimp [f]; rw [mul_zero, Real.cos_zero, mul_one]; linarith [Real.cos_le_one (2 * Real.pi * x)]
  rw [circleSublevelDiagram_eq_sublevelDiagram_zero_one hf_per hf_cont fun x _ ↦ hf0_max x]
  let z : Fin 3 → ℝ := ![0, 1 / 2, 1]
  have hz_mono : Monotone z := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | (dsimp [z]; norm_num)
  have hseg : ∀ j : Fin 2, MonotoneOn f (Set.Icc (z j.castSucc) (z j.succ)) ∨
      AntitoneOn f (Set.Icc (z j.castSucc) (z j.succ)) := fun j ↦ by
    fin_cases j <;> dsimp [z]
    · exact Or.inr fun x hx y hy hxy ↦ mul_le_mul_of_nonneg_left
        (strictAntiOn_cos_two_pi_Icc_zero_half.antitoneOn hx hy hxy) (by norm_num : (0 : ℝ) ≤ 2)
    · exact Or.inl fun x hx y hy hxy ↦ mul_le_mul_of_nonneg_left
        (strictMonoOn_cos_two_pi_Icc_half_one.monotoneOn hx hy hxy) (by norm_num : (0 : ℝ) ≤ 2)
  rw [sublevelDiagram_eq_gridDiagram_of_piecewiseMonotone zero_le_one hf_cont.continuousOn rfl rfl
    hz_mono hseg]
  have hv : (fun i : Fin 3 ↦ f (z i)) = ![2, -2, 2] := by
    funext i
    fin_cases i <;> dsimp [z, f]
    · norm_num
    · rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]; norm_num
    · rw [mul_one, Real.cos_two_pi]; norm_num
  change gridDiagram (fun i : Fin 3 ↦ f (z i)) = _
  rw [hv, gridDiagram_max_min_max]

private lemma diagramSeparation_single (b d : ℝ) (hbd : b < d) :
    diagramSeparation (LocallyFiniteDiagram.single (b, d) hbd) = (d - b) / 2 := by
  let D := LocallyFiniteDiagram.single (b, d) hbd
  have hp_supp : (b, d) ∈ D.supp := by simp [D]
  have hsupp : D.supp = {(b, d)} := LocallyFiniteDiagram.supp_single (b, d) hbd
  have hdiag : dist (b, d) (diagonalProj (b, d)) = (d - b) / 2 := by
    rw [dist_diagonalProj, abs_of_pos (sub_pos.mpr hbd)]
  refine le_antisymm ((le_dist_diagonalProj_of_mem_supp hp_supp).trans_eq hdiag) ?_
  rw [le_diagramSeparation_iff ⟨(b, d), hp_supp⟩]
  refine ⟨fun p hp q hq hpq ↦ ?_, fun p hp ↦ ?_⟩
  · rw [hsupp] at hp hq
    rw [hp, hq] at hpq
    exact absurd rfl hpq
  · rw [hsupp] at hp
    rw [hp, hdiag]

private lemma two_mul_cos_periodic :
    Function.Periodic (fun x : ℝ ↦ 2 * Real.cos (2 * Real.pi * x)) 1 :=
  fun x ↦ by dsimp only; rw [cos_two_pi_add_one]

private lemma two_mul_cos_contDiff3 :
    ContDiff ℝ (3 : ℕ∞) (fun x : ℝ ↦ 2 * Real.cos (2 * Real.pi * x)) :=
  contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

private lemma two_mul_cos_le_zero (x : ℝ) :
    2 * Real.cos (2 * Real.pi * x) ≤ 2 * Real.cos (2 * Real.pi * 0) := by
  rw [mul_zero, Real.cos_zero, mul_one]
  linarith [Real.cos_le_one (2 * Real.pi * x)]

private lemma two_mul_cos_diagramGcd :
    diagramGcd (circleSublevelDiagram (fun x : ℝ ↦ 2 * Real.cos (2 * Real.pi * x))) = 1 := by
  rw [two_mul_cos_two_pi_circleSublevelDiagram, diagramGcd_def]
  simp

private lemma two_mul_cos_comp_diagram :
    sublevelDiagram 0 1
        ((fun x : ℝ ↦ 2 * Real.cos (2 * Real.pi * x)) ∘ fun t : ℝ ↦ 2 * t) =
      2 • LocallyFiniteDiagram.single (-2, 2) (by norm_num) := by
  rw [sublevelDiagram_comp_reparam two_mul_cos_periodic two_mul_cos_contDiff3.continuous
    two_mul_cos_le_zero isReparametrization_two_mul, two_mul_cos_two_pi_circleSublevelDiagram]

private lemma two_mul_cos_comp_sep :
    diagramSeparation
        (sublevelDiagram 0 1
          ((fun x : ℝ ↦ 2 * Real.cos (2 * Real.pi * x)) ∘ fun t : ℝ ↦ 2 * t)) = 2 := by
  rw [two_mul_cos_comp_diagram, diagramSeparation_smul_nat (by norm_num),
    diagramSeparation_single (-2) 2 (by norm_num)]
  norm_num

private lemma sampleCount_200 : sampleCount (200 : ℝ) = 200 := by
  rw [sampleCount_def]
  exact Nat.floor_natCast 200

private lemma sampleCount_200_div : (sampleCount (200 : ℝ) : ℝ) / 200 = 1 := by
  rw [sampleCount_200]
  norm_num

private lemma alpha_200_pos :
    0 < (1 / 4 : ℝ) / 2 -
      samplingConst (fun x : ℝ ↦ 2 * Real.cos (2 * Real.pi * x)) (fun t : ℝ ↦ 2 * t) /
        200 ^ 2 := by
  linarith [samplingConst_two_mul_cos_two_pi_le]

/-- **Sampled i.i.d. Gaussian recovery bound counterexample**: for `f x = 2 * cos (2πx)`,
`γ t = 2t`, `N = 2`, `ω = 200`, `τ = 1 / 4`, and `σ = 2 ^ 250`, every hypothesis of the repaired
guarantee `iid_gaussian_N_stability_repaired` (and `iid_gaussian_N_stability_repaired_Icc`) holds,
yet both `(1 - Φ(α / σ)) ^ (M + 1)` and `(1 - Φ(α / σ)) ^ M` bounds fail strictly: the true
recovery probability is strictly smaller than `(1 - Φ(α / σ)) ^ (M + 1)` and strictly smaller than
`(1 - Φ(α / σ)) ^ M`. -/
theorem erratum_iid_gaussian_N_stability_false :
    let f : ℝ → ℝ := fun x ↦ 2 * Real.cos (2 * Real.pi * x)
    let γ : ℝ → ℝ := fun t ↦ 2 * t
    let N : ℕ := 2
    let ω : ℝ := 200
    let τ : ℝ := 1 / 4
    let σ : ℝ := 2 ^ 250
    let α : ℝ := τ / 2 - samplingConst f γ / ω ^ 2
    Function.Periodic f 1 ∧ ContDiff ℝ (3 : ℕ∞) f ∧ (∀ x, f x ≤ f 0) ∧
      diagramGcd (circleSublevelDiagram f) = 1 ∧
      IsReparametrization γ N ∧ ContDiff ℝ (3 : ℕ∞) γ ∧
      0 < ω ∧
      sublevelDiagram 0 1 (f ∘ γ) = sublevelDiagram 0 ((sampleCount ω : ℝ) / ω) (f ∘ γ) ∧
      0 < σ ∧ 0 < τ ∧ 2 ≤ diagramSeparation (sublevelDiagram 0 1 (f ∘ γ)) ∧
      τ < (2 : ℝ) / 3 ∧ 0 < α ∧
      (iidGaussianSampleMeasure (sampleCount ω) σ).real
          {w : Fin (sampleCount ω + 1) → ℝ |
            noisyDiagramGcd
              (sublevelDiagram 0 ((sampleCount ω : ℝ) / ω)
                (piecewiseLinearInterp ω (fun m ↦ sampleOp ω (f ∘ γ) m + w m))) τ = N} <
        (1 - cdf (gaussianReal 0 1) (α / σ)) ^ (sampleCount ω + 1) ∧
      (iidGaussianSampleMeasure (sampleCount ω) σ).real
          {w : Fin (sampleCount ω + 1) → ℝ |
            noisyDiagramGcd
              (sublevelDiagram 0 ((sampleCount ω : ℝ) / ω)
                (piecewiseLinearInterp ω (fun m ↦ sampleOp ω (f ∘ γ) m + w m))) τ = N} <
        (1 - cdf (gaussianReal 0 1) (α / σ)) ^ sampleCount ω := by
  intro f γ N ω τ σ α
  have hM_eq := sampleCount_200
  have hdiv_eq := sampleCount_200_div
  have hdiag_eq : sublevelDiagram 0 1 (f ∘ γ) =
      sublevelDiagram 0 ((sampleCount ω : ℝ) / ω) (f ∘ γ) := by
    change _ = sublevelDiagram 0 ((sampleCount 200 : ℝ) / 200) (f ∘ γ)
    rw [hdiv_eq]
  have hα_pos : 0 < α := alpha_200_pos
  have hα_le : α ≤ 1 / 8 := by
    have hdiv_nn : 0 ≤ samplingConst f γ / 200 ^ 2 :=
      div_nonneg (samplingConst_nonneg f γ) (by norm_num)
    dsimp [α, τ, ω]
    linarith
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  have hασ_pos : 0 < α / σ := div_pos hα_pos hσ_pos
  have hασ_le : α / σ ≤ 1 / (2 ^ 253 : ℝ) := by
    calc
      α / σ ≤ (1 / 8) / (2 ^ 250 : ℝ) := div_le_div_of_nonneg_right hα_le hσ_pos.le
      _ = 1 / (2 ^ 253 : ℝ) := by norm_num
  let M : ℕ := sampleCount ω
  let c : Fin (M + 1) → ℝ := fun m ↦ sampleOp ω (f ∘ γ) m
  let badPairs : Finset (Fin (M + 1) × Fin (M + 1)) :=
    Finset.univ.filter fun p ↦ p.1 < p.2
  let bad : Set (Fin (M + 1) → ℝ) :=
    ⋃ p ∈ badPairs, {w | |c p.1 + w p.1 - (c p.2 + w p.2)| ≤ 2 * τ}
  have hsub_bad :
      {w : Fin (M + 1) → ℝ |
        noisyDiagramGcd
          (sublevelDiagram 0 ((M : ℝ) / ω)
            (piecewiseLinearInterp ω (fun m ↦ c m + w m))) τ = N} ⊆ bad := by
    intro w hw
    change noisyDiagramGcd _ τ = N at hw
    by_contra hw_not
    have hsep_w : ∀ m k : Fin (M + 1), m < k → 2 * τ < |(c m + w m) - (c k + w k)| := by
      intro m k hmk
      by_contra hle
      push Not at hle
      refine hw_not (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (m, k), hmk⟩) ?_)
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hle
    have h1 := noisyDiagramGcd_piecewiseLinearInterp_eq_one_of_pairwise_sep
      (by dsimp [ω]; norm_num : 0 < ω) (by dsimp [τ]; norm_num : 0 < τ)
      (by dsimp [M, ω]; rw [hM_eq]; norm_num) (fun m ↦ c m + w m) hsep_w
    rw [h1] at hw
    norm_num [N] at hw
  have hcard_bad : badPairs.card ≤ 2 ^ 16 := by
    calc
      badPairs.card ≤ (Finset.univ : Finset (Fin (M + 1) × Fin (M + 1))).card :=
        Finset.card_filter_le _ _
      _ = (M + 1) * (M + 1) := by simp
      _ ≤ 2 ^ 16 := by dsimp [M, ω]; rw [hM_eq]; norm_num
  have hprob_pair : ∀ p ∈ badPairs,
      (iidGaussianSampleMeasure M σ).real {w | |c p.1 + w p.1 - (c p.2 + w p.2)| ≤ 2 * τ} ≤
        1 / (2 ^ 251 : ℝ) := fun p hp ↦ by
    have hbd := prob_iidGaussian_sub_abs_le hσ_pos (by dsimp [τ]; norm_num : 0 < τ) c
      (Finset.mem_filter.mp hp).2.ne
    refine hbd.trans_eq ?_
    dsimp [τ, σ]
    norm_num
  have hprob_bad : (iidGaussianSampleMeasure M σ).real bad ≤ 1 / (2 ^ 235 : ℝ) := by
    calc
      (iidGaussianSampleMeasure M σ).real bad
        ≤ ∑ p ∈ badPairs, (iidGaussianSampleMeasure M σ).real
            {w | |c p.1 + w p.1 - (c p.2 + w p.2)| ≤ 2 * τ} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ badPairs, (1 / (2 ^ 251 : ℝ)) := Finset.sum_le_sum hprob_pair
      _ = (badPairs.card : ℝ) * (1 / (2 ^ 251 : ℝ)) := by simp
      _ ≤ (2 ^ 16 : ℝ) * (1 / (2 ^ 251 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_bad) (by positivity)
      _ = 1 / (2 ^ 235 : ℝ) := by norm_num
  have hprob_ev :
      (iidGaussianSampleMeasure M σ).real
          {w : Fin (M + 1) → ℝ |
            noisyDiagramGcd
              (sublevelDiagram 0 ((M : ℝ) / ω)
                (piecewiseLinearInterp ω (fun m ↦ c m + w m))) τ = N} ≤
        1 / (2 ^ 235 : ℝ) :=
    (measureReal_mono hsub_bad (measure_ne_top _ _)).trans hprob_bad
  let p : ℝ := 1 - cdf (gaussianReal 0 1) (α / σ)
  have hp_pos : 0 < p := by
    dsimp [p]; linarith [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (α / σ)]
  have hp_lt_one : p < 1 := by
    dsimp [p]; linarith [TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (α / σ)]
  have hp_ge : (1 / 2 : ℝ) * (1 - 1 / (2 ^ 253 : ℝ)) ≤ p := by
    have hcdf := cdf_gaussianReal_zero_one_le hασ_pos.le
    dsimp [p]; linarith
  have hbern : (1 / 2 : ℝ) ≤ (1 - 1 / (2 ^ 253 : ℝ)) ^ 201 := by
    have h := one_add_mul_le_pow (a := -(1 / (2 ^ 253 : ℝ))) (by norm_num) 201
    norm_num at h ⊢
  have hrhs_ge : (1 / (2 ^ 202 : ℝ)) ≤ p ^ (M + 1) := by
    have hM1 : M + 1 = 201 := by dsimp [M, ω]; rw [hM_eq]
    rw [hM1]
    calc
      (1 / (2 ^ 202 : ℝ)) = (1 / 2 : ℝ) ^ 201 * (1 / 2 : ℝ) := by norm_num
      _ ≤ (1 / 2 : ℝ) ^ 201 * (1 - 1 / (2 ^ 253 : ℝ)) ^ 201 :=
          mul_le_mul_of_nonneg_left hbern (by positivity)
      _ = ((1 / 2 : ℝ) * (1 - 1 / (2 ^ 253 : ℝ))) ^ 201 := by rw [mul_pow]
      _ ≤ p ^ 201 := pow_le_pow_left₀ (by norm_num) hp_ge 201
  have hstrict1 :
      (iidGaussianSampleMeasure M σ).real
          {w : Fin (M + 1) → ℝ |
            noisyDiagramGcd
              (sublevelDiagram 0 ((M : ℝ) / ω)
                (piecewiseLinearInterp ω (fun m ↦ c m + w m))) τ = N} <
        p ^ (M + 1) :=
    lt_of_le_of_lt hprob_ev (lt_of_lt_of_le (by norm_num) hrhs_ge)
  have hstrict2 :
      (iidGaussianSampleMeasure M σ).real
          {w : Fin (M + 1) → ℝ |
            noisyDiagramGcd
              (sublevelDiagram 0 ((M : ℝ) / ω)
                (piecewiseLinearInterp ω (fun m ↦ c m + w m))) τ = N} <
        p ^ M :=
    lt_of_lt_of_le hstrict1 (pow_le_pow_of_le_one hp_pos.le hp_lt_one.le (Nat.le_succ M))
  exact ⟨two_mul_cos_periodic, two_mul_cos_contDiff3, two_mul_cos_le_zero,
    two_mul_cos_diagramGcd, isReparametrization_two_mul, contDiff_const.mul contDiff_id,
    by dsimp [ω]; norm_num, hdiag_eq, hσ_pos, by dsimp [τ]; norm_num,
    two_mul_cos_comp_sep.ge, by dsimp [τ]; norm_num, hα_pos, hstrict1, hstrict2⟩

/-! ### Standing Non-Vacuity Witnesses -/

/-- **Standing non-vacuity witness for `noisyDiagramGcd_sublevelDiagram_noisySignal_eq_nat` and
`ballMult_sublevelDiagram_noisySignal_eq_of_periodic`**: all hypotheses and conclusions hold jointly
on `f x = 2 * cos (2πx)`, `γ t = 2t`, `N = 2`, `W t = (1 / 10) * sin (2πt)`, `δ = 2`, `ε = 1 / 10`,
and `τ = 1 / 2`. -/
theorem prop_N_stability_nonvacuity :
    let f : ℝ → ℝ := fun x ↦ 2 * Real.cos (2 * Real.pi * x)
    let γ : ℝ → ℝ := fun t ↦ 2 * t
    let N : ℕ := 2
    let W : ℝ → ℝ := fun t ↦ (1 / 10) * Real.sin (2 * Real.pi * t)
    let δ : ℝ := 2
    let ε : ℝ := 1 / 10
    let τ : ℝ := 1 / 2
    Function.Periodic f 1 ∧ Continuous f ∧ (∀ x, f x ≤ f 0) ∧
      diagramGcd (circleSublevelDiagram f) = 1 ∧ IsReparametrization γ N ∧
      ContinuousOn W (Set.Icc 0 1) ∧ 0 ≤ ε ∧ (∀ t ∈ Set.Icc 0 1, |W t| ≤ ε) ∧
      δ ≤ diagramSeparation (circleSublevelDiagram f) ∧ 0 < τ ∧ 2 * ε ≤ τ ∧ τ ≤ δ / 3 ∧
      (-2, 2) ∈ (circleSublevelDiagram f).supp ∧ dist (-2, 2) (-2, 2) ≤ ε ∧
      noisyDiagramGcd (sublevelDiagram 0 1 (noisySignal f γ W)) τ = N ∧
      ballMult (sublevelDiagram 0 1 (noisySignal f γ W)) (-2, 2) τ =
        N * (circleSublevelDiagram f).mult (-2, 2) := by
  intro f γ N W δ ε τ
  have hcirc := two_mul_cos_two_pi_circleSublevelDiagram
  have hW_cont : ContinuousOn W (Set.Icc 0 1) := by fun_prop
  have hW_bd : ∀ t ∈ Set.Icc 0 1, |W t| ≤ ε := fun t _ ↦ by
    dsimp [W, ε]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    nlinarith [Real.abs_sin_le_one (2 * Real.pi * t)]
  have hδ : δ ≤ diagramSeparation (circleSublevelDiagram f) := by
    rw [hcirc, diagramSeparation_single (-2) 2 (by norm_num)]
    dsimp [δ]; norm_num
  have hp : (-2, 2) ∈ (circleSublevelDiagram f).supp := by rw [hcirc]; simp
  have hgcd := noisyDiagramGcd_sublevelDiagram_noisySignal_eq_nat (δ := δ) (ε := ε) (τ := τ)
    two_mul_cos_periodic two_mul_cos_contDiff3.continuous two_mul_cos_le_zero
    two_mul_cos_diagramGcd isReparametrization_two_mul hW_cont (by dsimp [ε]; norm_num) hW_bd hδ
    (by dsimp [τ]; norm_num) (by dsimp [ε, τ]; norm_num) (by dsimp [τ, δ]; norm_num)
  have hball := ballMult_sublevelDiagram_noisySignal_eq_of_periodic (δ := δ) (ε := ε) (τ := τ)
    two_mul_cos_periodic two_mul_cos_contDiff3.continuous two_mul_cos_le_zero
    isReparametrization_two_mul hW_cont (by dsimp [ε]; norm_num) hW_bd hδ
    (by dsimp [τ]; norm_num) (by dsimp [ε, τ]; norm_num) (by dsimp [τ, δ]; norm_num) hp
    (by rw [dist_self]; dsimp [ε]; norm_num)
  exact ⟨two_mul_cos_periodic, two_mul_cos_contDiff3.continuous, two_mul_cos_le_zero,
    two_mul_cos_diagramGcd, isReparametrization_two_mul, hW_cont, by dsimp [ε]; norm_num, hW_bd,
    hδ, by dsimp [τ]; norm_num, by dsimp [ε, τ]; norm_num, by dsimp [τ, δ]; norm_num, hp,
    by rw [dist_self]; dsimp [ε]; norm_num, hgcd, hball⟩

/-- **Standing non-vacuity witness for `iid_gaussian_N_stability_repaired` and
`iid_gaussian_N_stability_repaired_Icc`**: all hypotheses and conclusions hold jointly on
`f x = 2 * cos (2πx)`, `γ t = 2t`, `N = 2`, `ω = 200`, `σ = 1`, `δ = 2`, and `τ = 1 / 4`, with
strictly positive lower bound `(1 - 2 Φ(-α / σ)) ^ 201 > 0`. -/
theorem prop_iid_gaussian_N_stability_nonvacuity :
    let f : ℝ → ℝ := fun x ↦ 2 * Real.cos (2 * Real.pi * x)
    let γ : ℝ → ℝ := fun t ↦ 2 * t
    let N : ℕ := 2
    let ω : ℝ := 200
    let σ : ℝ := 1
    let δ : ℝ := 2
    let τ : ℝ := 1 / 4
    let α : ℝ := τ / 2 - samplingConst f γ / ω ^ 2
    Function.Periodic f 1 ∧ ContDiff ℝ (3 : ℕ∞) f ∧ (∀ x, f x ≤ f 0) ∧
      diagramGcd (circleSublevelDiagram f) = 1 ∧
      IsReparametrization γ N ∧ ContDiff ℝ (3 : ℕ∞) γ ∧ 0 < ω ∧
      sublevelDiagram 0 1 (f ∘ γ) = sublevelDiagram 0 ((sampleCount ω : ℝ) / ω) (f ∘ γ) ∧
      (∀ t ∈ Set.Ioo ((sampleCount ω : ℝ) / ω) 1, ¬ IsLocalMinOn (f ∘ γ) (Set.Icc 0 1) t) ∧
      0 < σ ∧ 0 < τ ∧ δ ≤ diagramSeparation (sublevelDiagram 0 1 (f ∘ γ)) ∧
      τ < δ / 3 ∧ 0 < α ∧
      0 < (1 - 2 * cdf (gaussianReal 0 1) (-(α / σ))) ^ (sampleCount ω + 1) ∧
      (1 - 2 * cdf (gaussianReal 0 1) (-(α / σ))) ^ (sampleCount ω + 1) ≤
        (iidGaussianSampleMeasure (sampleCount ω) σ).real
          {w : Fin (sampleCount ω + 1) → ℝ |
            noisyDiagramGcd
              (sublevelDiagram 0 ((sampleCount ω : ℝ) / ω)
                (piecewiseLinearInterp ω (fun m ↦ sampleOp ω (f ∘ γ) m + w m))) τ = N} ∧
      (1 - 2 * cdf (gaussianReal 0 1) (-(α / σ))) ^ (sampleCount ω + 1) ≤
        (iidGaussianSampleMeasure (sampleCount ω) σ).real
          {w : Fin (sampleCount ω + 1) → ℝ |
            noisyDiagramGcd
              (sublevelDiagram 0 1
                (piecewiseLinearInterp ω (fun m ↦ sampleOp ω (f ∘ γ) m + w m))) τ = N} := by
  intro f γ N ω σ δ τ α
  have hf_per := two_mul_cos_periodic
  have hf_c3 := two_mul_cos_contDiff3
  have hγ_c3 : ContDiff ℝ (3 : ℕ∞) γ := contDiff_const.mul contDiff_id
  have hdiv_eq := sampleCount_200_div
  have hdiag_eq : sublevelDiagram 0 1 (f ∘ γ) =
      sublevelDiagram 0 ((sampleCount ω : ℝ) / ω) (f ∘ γ) := by
    change _ = sublevelDiagram 0 ((sampleCount 200 : ℝ) / 200) (f ∘ γ)
    rw [hdiv_eq]
  have hno : ∀ t ∈ Set.Ioo ((sampleCount ω : ℝ) / ω) 1,
      ¬ IsLocalMinOn (f ∘ γ) (Set.Icc 0 1) t := fun t ht ↦ by
    change t ∈ Set.Ioo ((sampleCount 200 : ℝ) / 200) 1 at ht
    rw [hdiv_eq] at ht
    exact absurd ht (by simp)
  have hδ : δ ≤ diagramSeparation (sublevelDiagram 0 1 (f ∘ γ)) := two_mul_cos_comp_sep.ge
  have hα_pos : 0 < α := alpha_200_pos
  have hbase_pos : 0 < 1 - 2 * cdf (gaussianReal 0 1) (-(α / σ)) := by
    have hlt := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
      (show -(α / σ) < 0 from neg_neg_of_pos (div_pos hα_pos (by dsimp [σ]; norm_num)))
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at hlt
    linarith
  have hpow_pos : 0 < (1 - 2 * cdf (gaussianReal 0 1) (-(α / σ))) ^ (sampleCount ω + 1) :=
    pow_pos hbase_pos _
  have hgcd_N : diagramGcd (sublevelDiagram 0 1 (f ∘ γ)) = N := by
    rw [two_mul_cos_comp_diagram, diagramGcd_smul_nat (by norm_num) (by simp) (by simp),
      diagramGcd_def]
    simp [N]
  have hsub : {w : Fin (sampleCount ω + 1) → ℝ | ∀ m, |w m| ≤ α} ⊆
      {w : Fin (sampleCount ω + 1) → ℝ |
        noisyDiagramGcd
          (sublevelDiagram 0 ((sampleCount ω : ℝ) / ω)
            (piecewiseLinearInterp ω (fun m ↦ sampleOp ω (f ∘ γ) m + w m))) τ = N} := by
    intro w hw
    have hpert : ∀ t ∈ Set.Icc 0 ((sampleCount ω : ℝ) / ω),
        |(f ∘ γ) t - piecewiseLinearInterp ω (fun m ↦ sampleOp ω (f ∘ γ) m + w m) t| ≤ τ / 2 := by
      intro t ht
      rw [abs_sub_comm]
      have hbd := abs_piecewiseLinearInterp_noisySample_sub_le hf_per hf_c3 hγ_c3
        (by dsimp [ω]; norm_num) hw ht
      have hsum : α + samplingConst f γ / ω ^ 2 = τ / 2 := by dsimp [α]; ring
      rwa [hsum] at hbd
    have hm : IsBottleneckMatched (sublevelDiagram 0 1 (f ∘ γ))
        (sublevelDiagram 0 ((sampleCount ω : ℝ) / ω)
          (piecewiseLinearInterp ω (fun m ↦ sampleOp ω (f ∘ γ) m + w m))) (τ / 2) := by
      rw [hdiag_eq]
      have hb_nn : 0 ≤ (sampleCount ω : ℝ) / ω := by
        change 0 ≤ (sampleCount 200 : ℝ) / 200
        rw [hdiv_eq]
        norm_num
      exact isBottleneckMatched_sublevelDiagram hb_nn
        (hf_c3.continuous.comp hγ_c3.continuous).continuousOn
        (continuousOn_piecewiseLinearInterp ω _ _) (by dsimp [τ]; norm_num) hpert
    exact (noisyDiagramGcd_eq_diagramGcd_of_isBottleneckMatched (δ := δ) (ε := τ / 2) (τ := τ)
      hδ (by dsimp [τ]; norm_num) (by dsimp [τ]; norm_num) (by dsimp [τ, δ]; norm_num)
      hm).trans hgcd_N
  have hrep1 :
      (1 - 2 * cdf (gaussianReal 0 1) (-(α / σ))) ^ (sampleCount ω + 1) ≤
        (iidGaussianSampleMeasure (sampleCount ω) σ).real
          {w : Fin (sampleCount ω + 1) → ℝ |
            noisyDiagramGcd
              (sublevelDiagram 0 ((sampleCount ω : ℝ) / ω)
                (piecewiseLinearInterp ω (fun m ↦ sampleOp ω (f ∘ γ) m + w m))) τ = N} := by
    calc
      (1 - 2 * cdf (gaussianReal 0 1) (-(α / σ))) ^ (sampleCount ω + 1)
        = (iidGaussianSampleMeasure (sampleCount ω) σ).real
            {w : Fin (sampleCount ω + 1) → ℝ | ∀ m, |w m| ≤ α} :=
          (iidGaussianSampleMeasure_abs_le_eq (sampleCount ω)
            (by dsimp [σ]; norm_num) hα_pos.le).symm
      _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
  have hrep2 :
      (1 - 2 * cdf (gaussianReal 0 1) (-(α / σ))) ^ (sampleCount ω + 1) ≤
        (iidGaussianSampleMeasure (sampleCount ω) σ).real
          {w : Fin (sampleCount ω + 1) → ℝ |
            noisyDiagramGcd
              (sublevelDiagram 0 1
                (piecewiseLinearInterp ω (fun m ↦ sampleOp ω (f ∘ γ) m + w m))) τ = N} := by
    have hdiag_1 : ∀ g : ℝ → ℝ,
        sublevelDiagram 0 1 g = sublevelDiagram 0 ((sampleCount ω : ℝ) / ω) g := fun g ↦
      congrArg (fun b ↦ sublevelDiagram 0 b g) hdiv_eq.symm
    simpa only [hdiag_1] using hrep1
  exact ⟨hf_per, hf_c3, two_mul_cos_le_zero, two_mul_cos_diagramGcd, isReparametrization_two_mul,
    hγ_c3, by dsimp [ω]; norm_num, hdiag_eq, hno, by dsimp [σ]; norm_num,
    by dsimp [τ]; norm_num, hδ, by dsimp [τ, δ]; norm_num, hα_pos, hpow_pos, hrep1, hrep2⟩

end Papers.arxiv_2205_14390
