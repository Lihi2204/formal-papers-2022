module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul W. Vos, "Generalized Estimators,
   Slope, Efficiency, and Fisher Information Bounds", arXiv:2208.03630,
   https://arxiv.org/abs/2208.03630. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03630.FisherInformationBounds
public import Papers.arxiv_2208_03630.GeneralizedEstimators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Log-Likelihood-Ratio Class $\mathcal{G}_{\mathrm{lrt}}$

Formalization of Section 6 of Paul W. Vos, *Generalized Estimators, Slope, Efficiency, and Fisher
Information Bounds*:

1. **Supremum Normalization and $\mathcal{G}_{\mathrm{lrt}}$**: supremum normalization
   `lrtNormalize`, membership predicate `IsGenLrtEstimator` ($G' \in \mathcal{G}$ with $G(\cdot, y)$
   differentiable on $\Theta$ and bounded, measurable supremum
   $K(y) = \sup_{\theta \in \Theta} G(\theta, y)$), nonpositivity and vanishing supremum
   (`lrtNormalize_nonpos`, `iSup_lrtNormalize_eq_zero`), parameter derivative invariance
   (`deriv_lrtNormalize`), normalization stability (`IsGenLrtEstimator.lrtNormalize`), and
   reparameterization invariance (`lrtNormalize_reparam`, `genLrt_reparam_equiv`,
   `genLrt_reparam_equiv_of_isGenLrtEstimator`).
2. **Extended Squared Slope and Log-Likelihood Ratio Statistic**: extended squared slope
   `lrtLambda`, the log-likelihood ratio statistic
   $\widehat{S}(\theta) = 2(\ell(\theta, y) - \sup_{\theta \in \Theta} \ell(\theta, y))$
   (`lrtStat`, `lrtStat_nonpos`, `iSup_lrtStat_eq_zero`, `deriv_lrtStat`,
   `IsGenLrtEstimator.lrtStat`, `lrtStat_reparam`), upper bound
   $\Lambda(G)(\theta) \le I_P(\theta)$ (`lrtLambda_le_fisherInfo`), and $\Lambda$-optimality
   $\Lambda(\widehat{S})(\theta) = I_P(\theta)$ (`lrtLambda_lrtStat_eq_fisherInfo`).
3. **Reflection Symmetry, Normal Location Coincidence, and Non-Vacuity**: mirror-image tail
   symmetry (`symmetric_score_abs_eq`, `symmetric_score_tail_measure_eq`,
   `gaussianLocation_symmetric_score_tail`), coincidence of standardized score and LRT confidence
   intervals on normal location models (`normal_scoreCI_eq_lrtCI`,
   `normal_genConfidenceInterval_eq_lrtStat_set`), and concrete non-vacuity instantiations of
   `IsGenLrtEstimator` on the unit-variance Gaussian location family
   (`gaussianLocation_logLik_isGenLrtEstimator`, `gaussianLocation_lrtStat_isGenLrtEstimator`).
-/

public section

namespace Papers.arxiv_2208_03630

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

section LogLikelihoodRatioClass

/-! ### Section 6: Log-Likelihood-Ratio Class $\mathcal{G}_{\mathrm{lrt}}$ -/

/-- Supremum normalization $G(\theta, y) - \sup_{s \in \Theta} G(s, y)$. -/
noncomputable def lrtNormalize {𝒴 : Type*}
    (Θ : Set ℝ) (G : ℝ → 𝒴 → ℝ) (θ : ℝ) (y : 𝒴) : ℝ :=
  G θ y - ⨆ s : Θ, G s.1 y

/-- Definitional unfolding of `lrtNormalize`. -/
lemma lrtNormalize_def {𝒴 : Type*} (Θ : Set ℝ) (G : ℝ → 𝒴 → ℝ) :
    lrtNormalize Θ G = fun θ y ↦ G θ y - ⨆ s : Θ, G s.1 y := by rfl

/-- Pointwise evaluation of `lrtNormalize`. -/
@[simp, grind =] theorem lrtNormalize_apply {𝒴 : Type*}
    (Θ : Set ℝ) (G : ℝ → 𝒴 → ℝ) (θ : ℝ) (y : 𝒴) :
    lrtNormalize Θ G θ y = G θ y - ⨆ s : Θ, G s.1 y := by rfl

/-- Membership predicate for functions $G : \mathbb{R} \to \mathcal{Y} \to \mathbb{R}$ generating
the log-likelihood-ratio class $\mathcal{G}_{\mathrm{lrt}}$: $G' \in \mathcal{G}$,
$G(\cdot, y)$ is differentiable on $\Theta$ for every $y$, and
$K(y) = \sup_{\theta \in \Theta} G(\theta, y)$ is bounded above and measurable. -/
def IsGenLrtEstimator {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : ℝ → Measure 𝒴) (Θ : Set ℝ) (score : ℝ → 𝒴 → ℝ) (G : ℝ → 𝒴 → ℝ) : Prop :=
  IsGenEstimator P Θ score (fun θ y ↦ deriv (fun s ↦ G s y) θ) ∧
    (∀ y, DifferentiableOn ℝ (fun θ ↦ G θ y) Θ) ∧
    (∀ y, BddAbove (Set.range fun s : Θ ↦ G s.1 y)) ∧
    Measurable (fun y ↦ ⨆ s : Θ, G s.1 y)

/-- Definitional unfolding of `IsGenLrtEstimator`. -/
lemma isGenLrtEstimator_def {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : ℝ → Measure 𝒴) (Θ : Set ℝ) (score : ℝ → 𝒴 → ℝ) (G : ℝ → 𝒴 → ℝ) :
    IsGenLrtEstimator P Θ score G =
      (IsGenEstimator P Θ score (fun θ y ↦ deriv (fun s ↦ G s y) θ) ∧
        (∀ y, DifferentiableOn ℝ (fun θ ↦ G θ y) Θ) ∧
        (∀ y, BddAbove (Set.range fun s : Θ ↦ G s.1 y)) ∧
        Measurable (fun y ↦ ⨆ s : Θ, G s.1 y)) := by rfl

/-- Characterization of `IsGenLrtEstimator`. -/
@[simp, grind =] theorem isGenLrtEstimator_iff {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : ℝ → Measure 𝒴) (Θ : Set ℝ) (score : ℝ → 𝒴 → ℝ) (G : ℝ → 𝒴 → ℝ) :
    IsGenLrtEstimator P Θ score G ↔
      IsGenEstimator P Θ score (fun θ y ↦ deriv (fun s ↦ G s y) θ) ∧
        (∀ y, DifferentiableOn ℝ (fun θ ↦ G θ y) Θ) ∧
        (∀ y, BddAbove (Set.range fun s : Θ ↦ G s.1 y)) ∧
        Measurable (fun y ↦ ⨆ s : Θ, G s.1 y) := Iff.rfl

/-- Derivative-membership projection for `IsGenLrtEstimator`. -/
theorem IsGenLrtEstimator.deriv_isGenEstimator {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {score G : ℝ → 𝒴 → ℝ} (hG : IsGenLrtEstimator P Θ score G) :
    IsGenEstimator P Θ score (fun θ y ↦ deriv (fun s ↦ G s y) θ) := hG.1

/-- Differentiability projection for `IsGenLrtEstimator`. -/
theorem IsGenLrtEstimator.differentiableOn {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {score G : ℝ → 𝒴 → ℝ}
    (hG : IsGenLrtEstimator P Θ score G) (y : 𝒴) :
    DifferentiableOn ℝ (fun θ ↦ G θ y) Θ := hG.2.1 y

/-- Boundedness-above projection for `IsGenLrtEstimator`. -/
theorem IsGenLrtEstimator.bddAbove {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {score G : ℝ → 𝒴 → ℝ}
    (hG : IsGenLrtEstimator P Θ score G) (y : 𝒴) :
    BddAbove (Set.range fun s : Θ ↦ G s.1 y) := hG.2.2.1 y

/-- Measurability-of-supremum projection for `IsGenLrtEstimator`. -/
theorem IsGenLrtEstimator.measurable_iSup {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {score G : ℝ → 𝒴 → ℝ} (hG : IsGenLrtEstimator P Θ score G) :
    Measurable (fun y ↦ ⨆ s : Θ, G s.1 y) := hG.2.2.2

/-- Nonpositivity of `lrtNormalize Θ G θ y` on $\Theta$ when $G(\cdot, y)$ is bounded above. -/
theorem lrtNormalize_nonpos {𝒴 : Type*} {Θ : Set ℝ} {G : ℝ → 𝒴 → ℝ}
    {θ : ℝ} (hθ : θ ∈ Θ) {y : 𝒴} (hbdd : BddAbove (Set.range fun s : Θ ↦ G s.1 y)) :
    lrtNormalize Θ G θ y ≤ 0 := by
  rw [lrtNormalize_apply]; exact sub_nonpos.mpr (le_ciSup hbdd ⟨θ, hθ⟩)

private lemma ciSup_sub_ciSup_eq_zero {ι : Type*} [Nonempty ι] {f : ι → ℝ}
    (hbdd : BddAbove (Set.range f)) : (⨆ i : ι, (f i - ⨆ j : ι, f j)) = 0 := by
  set c := ⨆ j : ι, f j
  have hbdd_sub : BddAbove (Set.range fun i : ι ↦ f i - c) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact sub_nonpos.mpr (le_ciSup hbdd i)⟩
  refine le_antisymm (ciSup_le fun i ↦ sub_nonpos.mpr (le_ciSup hbdd i)) ?_
  by_contra! hlt
  obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup (show c + (⨆ j : ι, (f j - c)) < c by linarith)
  have hle : f i - c ≤ ⨆ j : ι, (f j - c) := le_ciSup hbdd_sub i
  linarith

/-- Vanishing supremum identity $\sup_{\theta \in \Theta} (G(\theta, y) - K(y)) = 0$. -/
theorem iSup_lrtNormalize_eq_zero {𝒴 : Type*} {Θ : Set ℝ} (hΘ : Θ.Nonempty)
    {G : ℝ → 𝒴 → ℝ} {y : 𝒴} (hbdd : BddAbove (Set.range fun s : Θ ↦ G s.1 y)) :
    (⨆ s : Θ, lrtNormalize Θ G s.1 y) = 0 := by
  have : Nonempty Θ := hΘ.to_subtype
  simp_rw [lrtNormalize_apply]; exact ciSup_sub_ciSup_eq_zero hbdd

/-- Parameter derivative invariance under supremum normalization:
$\partial_\theta (G(\theta, y) - K(y)) = \partial_\theta G(\theta, y)$, provided $\Theta$ is
nonempty and $G(\cdot, y)$ is bounded above on $\Theta$ (so $K(y) = \sup_{s \in \Theta} G(s, y)$
is finite, as required for $\mathcal{G}_{\mathrm{lrt}}$ in Section 6). -/
theorem deriv_lrtNormalize {𝒴 : Type*} {Θ : Set ℝ} (hΘ : Θ.Nonempty) (G : ℝ → 𝒴 → ℝ)
    (θ : ℝ) {y : 𝒴} (hbdd : BddAbove (Set.range fun s : Θ ↦ G s.1 y)) :
    deriv (fun s ↦ lrtNormalize Θ G s y) θ = deriv (fun s ↦ G s y) θ := by
  have : Nonempty Θ := hΘ.to_subtype
  have hne : (Set.range fun s : Θ ↦ G s.1 y).Nonempty := Set.range_nonempty _
  obtain ⟨K, hK⟩ := Real.exists_isLUB hne hbdd
  have hsup : (⨆ s : Θ, G s.1 y) = K := hK.csSup_eq hne
  simp_rw [lrtNormalize_apply, hsup]
  exact deriv_sub_const K

/-- Normalization maps any generator `G` of `IsGenLrtEstimator` into a normalized member of
`IsGenLrtEstimator`. -/
theorem IsGenLrtEstimator.lrtNormalize {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} (hΘ : Θ.Nonempty) {score G : ℝ → 𝒴 → ℝ}
    (hG : IsGenLrtEstimator P Θ score G) :
    IsGenLrtEstimator P Θ score (lrtNormalize Θ G) := by
  refine ⟨?_, fun y ↦ ?_,
    fun y ↦ ⟨0, by rintro _ ⟨s, rfl⟩; exact lrtNormalize_nonpos s.2 (hG.bddAbove y)⟩, ?_⟩
  · simpa only [deriv_lrtNormalize hΘ G _ (hG.bddAbove _)] using hG.deriv_isGenEstimator
  · simpa only [lrtNormalize_apply] using (hG.differentiableOn y).sub_const _
  · simp_rw [iSup_lrtNormalize_eq_zero hΘ (hG.bddAbove _)]; exact measurable_const

/-- Reparameterization invariance of `lrtNormalize` under any bijection $\tau : \Xi \to \Theta$
at $\xi \in \Xi$ when $G_\Theta(\cdot, y)$ is bounded above on $\Theta$. -/
theorem lrtNormalize_reparam {𝒴 : Type*} {Ξ Θ : Set ℝ} {τ : ℝ → ℝ}
    (hbij : Set.BijOn τ Ξ Θ) (GΘ : ℝ → 𝒴 → ℝ) {ξ : ℝ} (hξ : ξ ∈ Ξ) {y : 𝒴}
    (hbdd : BddAbove (Set.range fun t : Θ ↦ GΘ t.1 y)) :
    lrtNormalize Ξ (fun s y' ↦ GΘ (τ s) y') ξ y = lrtNormalize Θ GΘ (τ ξ) y := by
  rw [lrtNormalize_apply, lrtNormalize_apply]; congr 1
  let e : Ξ ≃ Θ := hbij.equiv τ
  have hrange : (Set.range fun s : Ξ ↦ GΘ (τ s.1) y) = Set.range fun t : Θ ↦ GΘ t.1 y := by
    rw [show (fun s : Ξ ↦ GΘ (τ s.1) y) = (fun t : Θ ↦ GΘ t.1 y) ∘ e from rfl,
      Set.range_comp, e.range_eq_univ, Set.image_univ]
  have hne : (Set.range fun t : Θ ↦ GΘ t.1 y).Nonempty :=
    ⟨GΘ (τ ξ) y, ⟨⟨τ ξ, hbij.mapsTo hξ⟩, rfl⟩⟩
  obtain ⟨K, hK⟩ := Real.exists_isLUB hne hbdd
  have hsup_Θ : (⨆ t : Θ, GΘ t.1 y) = K := hK.csSup_eq hne
  have hsup_Ξ : (⨆ s : Ξ, GΘ (τ s.1) y) = K := by
    change sSup (Set.range fun s : Ξ ↦ GΘ (τ s.1) y) = K
    rw [hrange]; exact hK.csSup_eq hne
  rw [hsup_Ξ, hsup_Θ]

/-- Orientation-preserving reparameterization equivalence $G'_\Xi \sim G'_\Theta$ for derivatives
of log-likelihood-ratio estimators: under $\theta = \tau(\xi)$ with $\tau'(\xi) > 0$,
$\partial_\xi G_\Theta(\tau(\xi), y) = \tau'(\xi) \partial_\theta G_\Theta(\tau(\xi), y)$. -/
theorem genLrt_reparam_equiv {𝒴 : Type*} {Ξ : Set ℝ} {τ : ℝ → ℝ}
    (hτ_diff : ∀ ξ ∈ Ξ, DifferentiableAt ℝ τ ξ)
    (hτ_cont : ContinuousOn (deriv τ) Ξ)
    (hτ_pos : ∀ ξ ∈ Ξ, 0 < deriv τ ξ)
    (GΘ : ℝ → 𝒴 → ℝ)
    (hG_diff : ∀ ξ ∈ Ξ, ∀ y, DifferentiableAt ℝ (fun θ ↦ GΘ θ y) (τ ξ)) :
    GenEquiv Ξ
      (fun ξ y ↦ deriv (fun s ↦ GΘ (τ s) y) ξ)
      (fun ξ y ↦ deriv (fun θ ↦ GΘ θ y) (τ ξ)) := by
  rw [genEquiv_iff]
  refine ⟨deriv τ, hτ_cont, hτ_pos, fun ξ hξ y ↦ ?_⟩
  have hc := ((hG_diff ξ hξ y).hasDerivAt.comp ξ (hτ_diff ξ hξ).hasDerivAt).deriv
  change deriv ((fun θ ↦ GΘ θ y) ∘ τ) ξ = _
  rw [hc, mul_comm]

/-- Orientation-preserving reparameterization equivalence $G'_\Xi \sim G'_\Theta$ for any
member $G_\Theta \in \mathcal{G}_{\mathrm{lrt}}$ on an open parameter set $\Theta$. -/
theorem genLrt_reparam_equiv_of_isGenLrtEstimator {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Ξ Θ : Set ℝ} {score GΘ : ℝ → 𝒴 → ℝ} {τ : ℝ → ℝ}
    (hG : IsGenLrtEstimator P Θ score GΘ) (hΘ : IsOpen Θ) (hmaps : Set.MapsTo τ Ξ Θ)
    (hτ_diff : ∀ ξ ∈ Ξ, DifferentiableAt ℝ τ ξ)
    (hτ_cont : ContinuousOn (deriv τ) Ξ)
    (hτ_pos : ∀ ξ ∈ Ξ, 0 < deriv τ ξ) :
    GenEquiv Ξ
      (fun ξ y ↦ deriv (fun s ↦ GΘ (τ s) y) ξ)
      (fun ξ y ↦ deriv (fun θ ↦ GΘ θ y) (τ ξ)) :=
  genLrt_reparam_equiv hτ_diff hτ_cont hτ_pos GΘ fun _ hξ y ↦
    (hG.differentiableOn y).differentiableAt (hΘ.mem_nhds (hmaps hξ))

/-- Extended squared slope $\Lambda(G)(\theta) := \Lambda(G')(\theta)$ on
$\mathcal{G}_{\mathrm{lrt}}$. -/
noncomputable def lrtLambda {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : ℝ → Measure 𝒴) (G : ℝ → 𝒴 → ℝ) (θ : ℝ) : ℝ :=
  InformationTheory.genEstimatorLambda P (fun s y ↦ deriv (fun z ↦ G z y) s) θ

/-- Definitional unfolding of `lrtLambda`. -/
lemma lrtLambda_def {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : ℝ → Measure 𝒴) (G : ℝ → 𝒴 → ℝ) (θ : ℝ) : lrtLambda P G θ =
      InformationTheory.genEstimatorLambda P (fun s y ↦ deriv (fun z ↦ G z y) s) θ := by rfl

/-- Pointwise evaluation of `lrtLambda`. -/
@[simp, grind =]
theorem lrtLambda_apply {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : ℝ → Measure 𝒴) (G : ℝ → 𝒴 → ℝ) (θ : ℝ) : lrtLambda P G θ =
      InformationTheory.genEstimatorLambda P (fun s y ↦ deriv (fun z ↦ G z y) s) θ := by rfl

/-- Invariance of `lrtLambda` under supremum normalization on a nonempty parameter set $\Theta$
where $G(\cdot, y)$ is bounded above for every $y$. -/
theorem lrtLambda_lrtNormalize {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : ℝ → Measure 𝒴) {Θ : Set ℝ} (hΘ : Θ.Nonempty) (G : ℝ → 𝒴 → ℝ)
    (hbdd : ∀ y, BddAbove (Set.range fun s : Θ ↦ G s.1 y)) (θ : ℝ) :
    lrtLambda P (lrtNormalize Θ G) θ = lrtLambda P G θ := by
  rw [lrtLambda_apply, lrtLambda_apply]
  have hfun : (fun s y ↦ deriv (fun z ↦ lrtNormalize Θ G z y) s) =
      fun s y ↦ deriv (fun z ↦ G z y) s := by
    ext s y; exact deriv_lrtNormalize hΘ G s (hbdd y)
  rw [hfun]

/-- Log-likelihood ratio generalized estimator $\widehat{S}(\theta) = 2(\ell(\theta, y) -
\sup_{\theta \in \Theta} \ell(\theta, y))$. -/
noncomputable def lrtStat {𝒴 : Type*} (ℓ : ℝ → 𝒴 → ℝ) (Θ : Set ℝ) (θ : ℝ) (y : 𝒴) : ℝ :=
  2 * (ℓ θ y - ⨆ s : Θ, ℓ s.1 y)

/-- Definitional unfolding of `lrtStat`. -/
lemma lrtStat_def {𝒴 : Type*} (ℓ : ℝ → 𝒴 → ℝ) (Θ : Set ℝ) :
    lrtStat ℓ Θ = fun θ y ↦ 2 * (ℓ θ y - ⨆ s : Θ, ℓ s.1 y) := by rfl

/-- Pointwise evaluation of `lrtStat`. -/
@[simp, grind =]
theorem lrtStat_apply {𝒴 : Type*} (ℓ : ℝ → 𝒴 → ℝ) (Θ : Set ℝ) (θ : ℝ) (y : 𝒴) :
    lrtStat ℓ Θ θ y = 2 * (ℓ θ y - ⨆ s : Θ, ℓ s.1 y) := by rfl

/-- Relation between `lrtStat` and `lrtNormalize`: $\widehat{S} = 2 (\ell - K)$. -/
theorem lrtStat_eq_two_mul_lrtNormalize {𝒴 : Type*}
    (ℓ : ℝ → 𝒴 → ℝ) (Θ : Set ℝ) (θ : ℝ) (y : 𝒴) :
    lrtStat ℓ Θ θ y = 2 * lrtNormalize Θ ℓ θ y := by
  rw [lrtStat_apply, lrtNormalize_apply]

/-- Nonpositivity of $\widehat{S}(\theta, y)$ on $\Theta$. -/
theorem lrtStat_nonpos {𝒴 : Type*} {ℓ : ℝ → 𝒴 → ℝ} {Θ : Set ℝ}
    {θ : ℝ} (hθ : θ ∈ Θ) {y : 𝒴} (hbdd : BddAbove (Set.range fun s : Θ ↦ ℓ s.1 y)) :
    lrtStat ℓ Θ θ y ≤ 0 := by
  rw [lrtStat_eq_two_mul_lrtNormalize]
  exact mul_nonpos_of_nonneg_of_nonpos zero_le_two (lrtNormalize_nonpos hθ hbdd)

/-- Vanishing supremum $\sup_{\theta \in \Theta} \widehat{S}(\theta, y) = 0$. -/
theorem iSup_lrtStat_eq_zero {𝒴 : Type*} {ℓ : ℝ → 𝒴 → ℝ} {Θ : Set ℝ} (hΘ : Θ.Nonempty)
    {y : 𝒴} (hbdd : BddAbove (Set.range fun s : Θ ↦ ℓ s.1 y)) :
    (⨆ s : Θ, lrtStat ℓ Θ s.1 y) = 0 := by
  have : Nonempty Θ := hΘ.to_subtype
  have hbdd2 : BddAbove (Set.range fun s : Θ ↦ 2 * ℓ s.1 y) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨2 * M, by rintro _ ⟨s, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ⟨s, rfl⟩) zero_le_two⟩
  have hsup2 : (⨆ s : Θ, 2 * ℓ s.1 y) = 2 * ⨆ s : Θ, ℓ s.1 y := by
    refine le_antisymm (ciSup_le fun s ↦ mul_le_mul_of_nonneg_left (le_ciSup hbdd s) zero_le_two) ?_
    by_cases h0 : (⨆ s : Θ, ℓ s.1 y) ≤ (⨆ s : Θ, 2 * ℓ s.1 y) / 2
    · linarith
    · push Not at h0; obtain ⟨s, hs⟩ := exists_lt_of_lt_ciSup h0
      have hle : 2 * ℓ s.1 y ≤ ⨆ t : Θ, 2 * ℓ t.1 y := le_ciSup hbdd2 s
      linarith
  rw [show (fun s : Θ ↦ lrtStat ℓ Θ s.1 y) =
      fun s : Θ ↦ 2 * ℓ s.1 y - ⨆ t : Θ, 2 * ℓ t.1 y from by ext s; rw [lrtStat_apply, hsup2]; ring]
  exact ciSup_sub_ciSup_eq_zero hbdd2

/-- Parameter derivative of the log-likelihood ratio statistic:
$\partial_\theta \widehat{S}(\theta, y) = 2 \partial_\theta \ell(\theta, y)$, provided $\Theta$ is
nonempty and $\ell(\cdot, y)$ is bounded above on $\Theta$. -/
theorem deriv_lrtStat {𝒴 : Type*} (ℓ : ℝ → 𝒴 → ℝ) {Θ : Set ℝ} (hΘ : Θ.Nonempty) (θ : ℝ)
    {y : 𝒴} (hbdd : BddAbove (Set.range fun s : Θ ↦ ℓ s.1 y)) :
    deriv (fun s ↦ lrtStat ℓ Θ s y) θ = 2 * deriv (fun s ↦ ℓ s y) θ := by
  simp_rw [lrtStat_eq_two_mul_lrtNormalize, deriv_const_mul_field, deriv_lrtNormalize hΘ ℓ θ hbdd]

private lemma isGenEstimator_const_mul {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} (hΘ : IsOpen Θ) {score g : ℝ → 𝒴 → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hg : IsGenEstimator P Θ score g) :
    IsGenEstimator P Θ score (fun θ y ↦ c * g θ y) := by
  rw [isGenEstimator_iff]
  refine ⟨fun θ hθ ↦ (hg.measurable hθ).const_mul c, ?_, ?_, fun y ↦ ?_, ?_, ?_⟩
  · intro θ hθ
    rw [integral_const_mul, hg.integral_eq_zero hθ, mul_zero]
  · intro θ hθ
    exact (hg.memLp hθ).const_mul c
  · exact (hg.differentiableOn y).const_mul c
  · intro θ hθ
    have hderiv : ∀ y : 𝒴, deriv (fun s ↦ c * g s y) θ = c * deriv (fun s ↦ g s y) θ := fun y ↦
      (((hg.differentiableOn y).differentiableAt (hΘ.mem_nhds hθ)).hasDerivAt.const_mul c).deriv
    simp_rw [hderiv, integral_const_mul]
    rw [← mul_neg, hg.fundamental_eq hθ]
    simp_rw [mul_assoc, integral_const_mul]
  · intro θ hθ
    simp_rw [mul_assoc, integral_const_mul]
    exact mul_nonneg hc (hg.integral_mul_score_nonneg hθ)

/-- Formation of the log-likelihood ratio statistic `lrtStat G Θ` maps any generator `G` of
`IsGenLrtEstimator` on a nonempty open parameter set $\Theta$ into `IsGenLrtEstimator`. -/
theorem IsGenLrtEstimator.lrtStat {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} (hΘ_open : IsOpen Θ) (hΘ_ne : Θ.Nonempty)
    {score G : ℝ → 𝒴 → ℝ} (hG : IsGenLrtEstimator P Θ score G) :
    IsGenLrtEstimator P Θ score (lrtStat G Θ) := by
  have hnorm := hG.lrtNormalize hΘ_ne
  have hscaled := isGenEstimator_const_mul hΘ_open zero_le_two hG.deriv_isGenEstimator
  rw [isGenLrtEstimator_iff]
  refine ⟨?_, fun y ↦ ?_,
    fun y ↦ ⟨0, by rintro _ ⟨s, rfl⟩; exact lrtStat_nonpos s.2 (hG.bddAbove y)⟩, ?_⟩
  · simp_rw [deriv_lrtStat G hΘ_ne _ (hG.bddAbove _)]
    exact hscaled
  · simp_rw [lrtStat_eq_two_mul_lrtNormalize]
    exact (hnorm.differentiableOn y).const_mul 2
  · simp_rw [iSup_lrtStat_eq_zero hΘ_ne (hG.bddAbove _)]
    exact measurable_const

/-- Reparameterization invariance of `lrtStat` under any bijection $\tau : \Xi \to \Theta$ at
$\xi \in \Xi$ when $\ell_\Theta(\cdot, y)$ is bounded above on $\Theta$. -/
theorem lrtStat_reparam {𝒴 : Type*} {Ξ Θ : Set ℝ} {τ : ℝ → ℝ}
    (hbij : Set.BijOn τ Ξ Θ) (ℓΘ : ℝ → 𝒴 → ℝ) {ξ : ℝ} (hξ : ξ ∈ Ξ) {y : 𝒴}
    (hbdd : BddAbove (Set.range fun t : Θ ↦ ℓΘ t.1 y)) :
    lrtStat (fun s y' ↦ ℓΘ (τ s) y') Ξ ξ y = lrtStat ℓΘ Θ (τ ξ) y := by
  rw [lrtStat_eq_two_mul_lrtNormalize, lrtStat_eq_two_mul_lrtNormalize,
    lrtNormalize_reparam hbij ℓΘ hξ hbdd]

/-- Fisher information upper bound $\Lambda(G)(\theta) \le I_P(\theta)$ for all
$G \in \mathcal{G}_{\mathrm{lrt}}$. -/
theorem lrtLambda_le_fisherInfo {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {score G : ℝ → 𝒴 → ℝ} {θ : ℝ}
    (hG : IsGenLrtEstimator P Θ score G) (hθ : θ ∈ Θ)
    {u : Lp ℝ 2 (P θ)} (hP : InformationTheory.HasScoreAt P θ u)
    (hscore_ae : (score θ : 𝒴 → ℝ) =ᵐ[P θ] u) :
    lrtLambda P G θ ≤ (InformationTheory.fisherInfo P θ).toReal :=
  genEstimatorLambda_le_fisherInfo hG.deriv_isGenEstimator hθ hP hscore_ae

/-- $\Lambda$-optimality of the log-likelihood-ratio statistic $\widehat{S}$ (Section 6):
for a differentiable log-likelihood $\ell(\cdot, y)$ bounded above on an open parameter set
$\Theta$ (so $K(y) = \sup_{s \in \Theta} \ell(s, y)$ is finite, as required for
$\mathcal{G}_{\mathrm{lrt}}$), $\Lambda(\widehat{S})(\theta) = I_P(\theta)$. -/
theorem lrtLambda_lrtStat_eq_fisherInfo {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} (hΘ : IsOpen Θ) {θ : ℝ} (hθ : θ ∈ Θ)
    {u : Lp ℝ 2 (P θ)} (hP : InformationTheory.HasScoreAt P θ u)
    (hI : 0 < (InformationTheory.fisherInfo P θ).toReal)
    {ℓ score : ℝ → 𝒴 → ℝ}
    (hℓ : ∀ s ∈ Θ, ∀ y, HasDerivAt (fun z ↦ ℓ z y) (score s y) s)
    (hbdd : ∀ y, BddAbove (Set.range fun s : Θ ↦ ℓ s.1 y))
    (hscore_diff : ∀ y, DifferentiableAt ℝ (fun s ↦ score s y) θ)
    (hscore_ae : (score θ : 𝒴 → ℝ) =ᵐ[P θ] u)
    (hscore'_eq : ∫ y, deriv (fun s ↦ score s y) θ ∂(P θ) = -variance u (P θ)) :
    lrtLambda P (lrtStat ℓ Θ) θ = (InformationTheory.fisherInfo P θ).toReal := by
  have hS_deriv_eq : ∀ s ∈ Θ, ∀ y, deriv (fun z ↦ lrtStat ℓ Θ z y) s = 2 * score s y :=
    fun s hs y ↦ by rw [deriv_lrtStat ℓ ⟨θ, hθ⟩ s (hbdd y), (hℓ s hs y).deriv]
  have hS'_at : ∀ y,
      deriv (fun s ↦ deriv (fun z ↦ lrtStat ℓ Θ z y) s) θ =
        2 * deriv (fun s ↦ score s y) θ := fun y ↦ by
    have hev : (fun s ↦ deriv (fun z ↦ lrtStat ℓ Θ z y) s) =ᶠ[𝓝 θ] fun s ↦ 2 * score s y :=
      eventually_of_mem (hΘ.mem_nhds hθ) fun s hs ↦ hS_deriv_eq s hs y
    rw [hev.deriv_eq]
    exact ((hscore_diff y).hasDerivAt.const_mul 2).deriv
  have hlam_eq : lrtLambda P (lrtStat ℓ Θ) θ =
      InformationTheory.genEstimatorLambda P score θ := by
    rw [lrtLambda_apply, InformationTheory.genEstimatorLambda_def,
      InformationTheory.genEstimatorLambda_def]
    simp_rw [hS'_at]
    rw [show (fun y ↦ deriv (fun z ↦ lrtStat ℓ Θ z y) θ) = fun y ↦ 2 * score θ y from
        funext (hS_deriv_eq θ hθ),
      integral_const_mul, mul_pow, variance_const_mul,
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ^ 2 ≠ 0)]
  rw [hlam_eq]
  exact hP.genEstimatorLambda_eq_fisherInfo_of_score hI hscore_ae hscore'_eq

/-- Mirror-image symmetry of standardized score departures under a reflection
$\sigma : \mathcal{Y} \to \mathcal{Y}$ with $\mathrm{score}(\theta, \sigma(y)) =
-\mathrm{score}(\theta, y)$ and positive score variance:
$|\hat{s}(\theta, \sigma(y))| = |\hat{s}(\theta, y)|$. -/
theorem symmetric_score_abs_eq {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : ℝ → Measure 𝒴) (θ : ℝ) (score : ℝ → 𝒴 → ℝ) {σ : 𝒴 → 𝒴}
    (hvar : 0 < variance (score θ) (P θ))
    (hsymm : ∀ y, score θ (σ y) = -score θ y) (y : 𝒴) :
    stdGenEstimator P score θ (σ y) = -stdGenEstimator P score θ y ∧
      |stdGenEstimator P score θ (σ y)| = |stdGenEstimator P score θ y| := by
  have hsd : √(variance (score θ) (P θ)) ≠ 0 := (Real.sqrt_pos.mpr hvar).ne'
  have hstd : stdGenEstimator P score θ (σ y) = -stdGenEstimator P score θ y := by
    rw [stdGenEstimator_apply, stdGenEstimator_apply, hsymm y, div_eq_iff hsd, neg_mul,
      div_mul_cancel₀ _ hsd]
  exact ⟨hstd, by rw [hstd, abs_neg]⟩

/-- Symmetric tail-measure identity under a measure-preserving reflection $\sigma$:
$P_\theta(\{y : t \le \hat{s}(\theta, y)\}) = P_\theta(\{y : \hat{s}(\theta, y) \le -t\})$. -/
theorem symmetric_score_tail_measure_eq {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {θ : ℝ} {score : ℝ → 𝒴 → ℝ} {σ : 𝒴 → 𝒴}
    (hmp : MeasurePreserving σ (P θ) (P θ)) (hmeas : Measurable (score θ))
    (hvar : 0 < variance (score θ) (P θ))
    (hsymm : ∀ y, score θ (σ y) = -score θ y) (t : ℝ) :
    P θ {y | t ≤ stdGenEstimator P score θ y} = P θ {y | stdGenEstimator P score θ y ≤ -t} := by
  have hset : σ ⁻¹' {y | t ≤ stdGenEstimator P score θ y} =
      {y | stdGenEstimator P score θ y ≤ -t} := by
    ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq,
      (symmetric_score_abs_eq P θ score hvar hsymm y).1]
    constructor <;> intro h <;> linarith
  have hm_set : MeasurableSet {y | t ≤ stdGenEstimator P score θ y} := by
    rw [stdGenEstimator_def]; exact measurableSet_le measurable_const (hmeas.div_const _)
  rw [← hset, hmp.measure_preimage hm_set.nullMeasurableSet]

/-- Concrete non-vacuity instantiation of `symmetric_score_tail_measure_eq` on the unit-variance
Gaussian location family `gaussianReal θ 1` with score $y - \theta$ and reflection
$\sigma(y) = 2\theta - y$. -/
theorem gaussianLocation_symmetric_score_tail (θ t : ℝ) :
    ProbabilityTheory.gaussianReal θ 1
      {y | t ≤ stdGenEstimator (fun θ ↦ ProbabilityTheory.gaussianReal θ 1)
        (fun θ y ↦ y - θ) θ y} =
    ProbabilityTheory.gaussianReal θ 1
      {y | stdGenEstimator (fun θ ↦ ProbabilityTheory.gaussianReal θ 1)
        (fun θ y ↦ y - θ) θ y ≤ -t} := by
  have hmp : MeasurePreserving (fun y : ℝ ↦ 2 * θ - y)
      (ProbabilityTheory.gaussianReal θ 1) (ProbabilityTheory.gaussianReal θ 1) :=
    ⟨measurable_const.sub measurable_id, by
      rw [ProbabilityTheory.gaussianReal_map_const_sub (2 * θ), two_mul, add_sub_cancel_right]⟩
  have hvar : 0 < variance (fun y : ℝ ↦ y - θ) (ProbabilityTheory.gaussianReal θ 1) := by
    rw [variance_sub_const measurable_id'.aestronglyMeasurable, variance_fun_id_gaussianReal]
    norm_num
  exact symmetric_score_tail_measure_eq
    (P := fun θ ↦ ProbabilityTheory.gaussianReal θ 1) (score := fun θ y ↦ y - θ)
    (σ := fun y ↦ 2 * θ - y) hmp (measurable_id.sub_const θ) hvar (fun y ↦ by ring) t

/-- Coincidence of standardized score confidence intervals and log-likelihood-ratio confidence
intervals for normal location models ($n \ge 1$, $\sigma > 0$, $k > 0$). -/
theorem normal_scoreCI_eq_lrtCI {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ) (xbar : ℝ)
    {k : ℝ} (hk : 0 < k) :
    {θ : ℝ | -k < (√(n : ℝ) / σ) * (xbar - θ) ∧ (√(n : ℝ) / σ) * (xbar - θ) < k} =
      {θ : ℝ | -((n : ℝ) / σ ^ 2) * (xbar - θ) ^ 2 > -k ^ 2} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hscale_pos : 0 < √(n : ℝ) / σ := div_pos (Real.sqrt_pos.mpr hn_pos) hσ
  ext θ; simp only [Set.mem_ofPred_eq, gt_iff_lt, ← abs_lt]
  have hsq : ((√(n : ℝ) / σ) * (xbar - θ)) ^ 2 = ((n : ℝ) / σ ^ 2) * (xbar - θ) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hn_pos.le]
  have habs_iff : |(√(n : ℝ) / σ) * (xbar - θ)| < k ↔
      ((√(n : ℝ) / σ) * (xbar - θ)) ^ 2 < k ^ 2 := by
    rw [abs_mul, abs_of_pos hscale_pos]
    have hnn : 0 ≤ (√(n : ℝ) / σ) * |xbar - θ| := mul_nonneg hscale_pos.le (abs_nonneg _)
    have hsq_eq : ((√(n : ℝ) / σ) * |xbar - θ|) ^ 2 = ((√(n : ℝ) / σ) * (xbar - θ)) ^ 2 := by
      rw [mul_pow, sq_abs, ← mul_pow]
    rw [← hsq_eq]
    refine ⟨fun h ↦ pow_lt_pow_left₀ h hnn two_ne_zero, fun h ↦ ?_⟩
    by_contra! hle; exact h.not_ge (pow_le_pow_left₀ hk.le hle 2)
  rw [habs_iff, hsq]; constructor <;> intro h <;> linarith

/-- Instantiation of `genConfidenceInterval` and `lrtStat` on the normal location sufficient
statistic model $N(\theta, \sigma^2 / n)$ ($k > 0$). -/
theorem normal_genConfidenceInterval_eq_lrtStat_set {n : ℕ} (hn : 1 ≤ n)
    {σ : ℝ} (hσ : 0 < σ) (xbar : ℝ) {k : ℝ} (hk : 0 < k) :
    let v : ℝ≥0 := ⟨σ ^ 2 / n, div_nonneg (sq_nonneg σ) (Nat.cast_nonneg n)⟩
    let P : ℝ → Measure ℝ := fun θ ↦ gaussianReal θ v
    let score : ℝ → ℝ → ℝ := fun θ x ↦ (x - θ) / (v : ℝ)
    let ℓ : ℝ → ℝ → ℝ := fun θ x ↦ -(x - θ) ^ 2 / (2 * (v : ℝ))
    genConfidenceInterval P score Set.univ k xbar =
      {θ : ℝ | lrtStat ℓ Set.univ θ xbar > -k ^ 2} := by
  intro v P score ℓ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv_pos : (0 : ℝ) < v := div_pos (sq_pos_of_pos hσ) hn_pos
  have hstd : ∀ θ : ℝ, stdGenEstimator P score θ xbar = (√(n : ℝ) / σ) * (xbar - θ) := by
    intro θ
    have hvar : variance (score θ) (P θ) = (v : ℝ)⁻¹ := by
      have hfun : score θ = fun x : ℝ ↦ (v : ℝ)⁻¹ * (x - θ) := by ext x; dsimp [score]; ring
      rw [hfun, variance_const_mul, variance_sub_const measurable_id'.aestronglyMeasurable]
      change (v : ℝ)⁻¹ ^ 2 * variance (fun x : ℝ ↦ x) (gaussianReal θ v) = (v : ℝ)⁻¹
      rw [variance_fun_id_gaussianReal]; field_simp [hv_pos.ne']
    rw [stdGenEstimator_apply, hvar, Real.sqrt_inv, div_inv_eq_mul,
      show √(v : ℝ) = σ / √(n : ℝ) by
        change √(σ ^ 2 / (n : ℝ)) = σ / √(n : ℝ)
        rw [Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ.le]]
    dsimp [score]; rw [show (v : ℝ) = σ ^ 2 / n from rfl]
    have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp [hσ.ne', hsn]; rw [Real.sq_sqrt hn_pos.le]
  have hlrt : ∀ θ : ℝ, lrtStat ℓ Set.univ θ xbar = -((n : ℝ) / σ ^ 2) * (xbar - θ) ^ 2 := by
    intro θ
    have hbdd_ell : BddAbove (Set.range fun s : Set.univ ↦ ℓ s.1 xbar) :=
      ⟨0, by rintro _ ⟨s, rfl⟩; dsimp [ℓ]; rw [neg_div, neg_nonpos]; positivity⟩
    have hsup : (⨆ s : Set.univ, ℓ s.1 xbar) = 0 := by
      refine le_antisymm (ciSup_le fun s ↦ by dsimp [ℓ]; rw [neg_div, neg_nonpos]; positivity) ?_
      have hle : ℓ xbar xbar ≤ ⨆ s : Set.univ, ℓ s.1 xbar :=
        le_ciSup hbdd_ell ⟨xbar, Set.mem_univ xbar⟩
      have hx0 : ℓ xbar xbar = 0 := by simp [ℓ]
      linarith
    rw [lrtStat_apply, hsup, sub_zero]
    dsimp [ℓ]; rw [show (v : ℝ) = σ ^ 2 / n from rfl]; field_simp [hσ.ne', hn_pos.ne']
  have hci : genConfidenceInterval P score Set.univ k xbar =
      {θ : ℝ | -k < (√(n : ℝ) / σ) * (xbar - θ) ∧ (√(n : ℝ) / σ) * (xbar - θ) < k} := by
    ext θ; rw [mem_genConfidenceInterval_iff, hstd θ]; simp
  have hlrt_set : {θ : ℝ | lrtStat ℓ Set.univ θ xbar > -k ^ 2} =
      {θ : ℝ | -((n : ℝ) / σ ^ 2) * (xbar - θ) ^ 2 > -k ^ 2} := by
    ext θ; simp only [Set.mem_ofPred_eq, hlrt θ]
  rw [hci, hlrt_set]
  exact normal_scoreCI_eq_lrtCI hn hσ xbar hk

/-- Concrete non-vacuity instantiation of `IsGenLrtEstimator` on the unit-variance Gaussian
location family `gaussianReal θ 1` with log-likelihood $G(\theta, y) = -(y - \theta)^2 / 2$ and
score $y - \theta$. -/
theorem gaussianLocation_logLik_isGenLrtEstimator :
    IsGenLrtEstimator (fun θ ↦ ProbabilityTheory.gaussianReal θ 1) Set.univ
      (fun θ y ↦ y - θ) (fun θ y ↦ -(y - θ) ^ 2 / 2) := by
  have hderiv : ∀ θ y : ℝ, deriv (fun s ↦ -(y - s) ^ 2 / 2) θ = y - θ := by
    intro θ y
    have hsub : HasDerivAt (fun s : ℝ ↦ y - s) (-1) θ :=
      ((hasDerivAt_const θ y).sub (hasDerivAt_id θ)).congr_deriv (zero_sub 1)
    have hsq : HasDerivAt (fun s : ℝ ↦ (y - s) ^ 2) (2 * (y - θ) ^ (2 - 1) * (-1)) θ :=
      hsub.pow 2
    exact (hsq.neg.div_const 2).congr_deriv (by ring) |>.deriv
  have hbdd : ∀ y : ℝ,
      BddAbove (Set.range fun s : (Set.univ : Set ℝ) ↦ -(y - s.1) ^ 2 / 2) :=
    fun y ↦ ⟨0, by rintro _ ⟨s, rfl⟩; dsimp only; linarith [sq_nonneg (y - s.1)]⟩
  have hsup : ∀ y : ℝ, (⨆ s : (Set.univ : Set ℝ), -(y - s.1) ^ 2 / 2) = 0 := by
    intro y
    refine le_antisymm (ciSup_le fun s ↦ by linarith [sq_nonneg (y - s.1)]) ?_
    have hle : -(y - y) ^ 2 / 2 ≤ ⨆ s : (Set.univ : Set ℝ), -(y - s.1) ^ 2 / 2 :=
      le_ciSup (hbdd y) ⟨y, Set.mem_univ y⟩
    have hy0 : -(y - y) ^ 2 / 2 = (0 : ℝ) := by ring
    linarith
  rw [isGenLrtEstimator_iff]
  refine ⟨?_,
    fun y ↦ ((((differentiableOn_const y).sub differentiableOn_id).pow 2).neg).div_const 2,
    hbdd, ?_⟩
  · have hfun : (fun θ y : ℝ ↦ deriv (fun s ↦ -(y - s) ^ 2 / 2) θ) = fun θ y : ℝ ↦ y - θ := by
      ext θ y; exact hderiv θ y
    rw [hfun]
    exact gaussianLocation_isGenEstimator
  · simp_rw [hsup]
    exact measurable_const

/-- Concrete non-vacuity instantiation of `IsGenLrtEstimator` on the unit-variance Gaussian
location family `gaussianReal θ 1` for the log-likelihood-ratio statistic `lrtStat`. -/
theorem gaussianLocation_lrtStat_isGenLrtEstimator :
    IsGenLrtEstimator (fun θ ↦ ProbabilityTheory.gaussianReal θ 1) Set.univ
      (fun θ y ↦ y - θ) (lrtStat (fun θ y ↦ -(y - θ) ^ 2 / 2) Set.univ) :=
  gaussianLocation_logLik_isGenLrtEstimator.lrtStat isOpen_univ ⟨0, Set.mem_univ 0⟩

end LogLikelihoodRatioClass

end Papers.arxiv_2208_03630
