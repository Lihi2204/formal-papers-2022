module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Caggio, Filippo Dell'Oro, "Gevrey
   regularity for the Euler-Bernoulli beam equation with localized structural damping",
   arXiv:2212.07110 (arXiv:2212.07110v1), https://arxiv.org/abs/2212.07110. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.GevreyClassExt
public import PaperLib.Analysis.Semigroups.GevreyTaylor
public import Papers.arxiv_2212_07110.ResolventEstimate

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Main Gevrey Regularity, Differentiability, and Stability Results (`arXiv:2212.07110v1`, §4–§5)

Under standard Lean axioms, this module formalizes Section 4 and the abstract Taylor Gevrey step
of Section 5 of Caggio and Dell'Oro (`arXiv:2212.07110v1`):

1. **Definition 4.1**: unfolding characterizations of `IsGevreyAfter δ t₀` and `IsGevrey δ` on
   the Euler-Bernoulli beam contraction semigroup `(beamSemigroup hℓ₀ hℓ)`.
2. **Remark 4.2**: continuity of `t ↦ ‖S^{(n)}(t)‖` on `(t₀, ∞)` for infinitely differentiable
   and Gevrey semigroups.
3. **Lemma 5.1**: specialization of S. W. Taylor's imaginary-axis resolvent
   `limsup` criterion to `(beamSemigroup hℓ₀ hℓ)` and `beamOperator`.
4. **Theorem 4.4**: `(beamSemigroup hℓ₀ hℓ)` is of Gevrey class `δ` on `(0, ∞)`
   for every `δ > 24`.
5. **Corollary 4.5**: immediate differentiability, immediate norm-continuity, spectrum-determined
   growth condition `growthBound = complexSpectralBound`, and uniform exponential stability
   `‖S(t)‖ ≤ M e^{-ε t}`.
6. **Non-degenerate intended-domain witness (`(ℓ₀, ℓ) = (1, 2)`)**: explicit nonzero state
   `z₀ : BeamState 1 2` and generator domain state `u₀ ∈ (beamOperator 1 2).domain` jointly
   verifying Theorem 4.4 (`δ = 25`) and Corollary 4.5.

## Main declarations

* `Papers.arxiv_2212_07110.isGevreyAfter_beamSemigroup_iff`,
  `Papers.arxiv_2212_07110.isGevrey_beamSemigroup_iff`: Definition 4.1.
* `Papers.arxiv_2212_07110.continuousOn_norm_iteratedDeriv_beamSemigroup`: Remark 4.2.
* `Papers.arxiv_2212_07110.beamSemigroup_isGevrey_of_limsup`: §5 Lemma 5.1.
* `Papers.arxiv_2212_07110.beamSemigroup_isGevrey`,
  `Papers.arxiv_2212_07110.beamSemigroup_isGevreyAfter`,
  `Papers.arxiv_2212_07110.beamSemigroup_isGevrey_complex`: Theorem 4.4.
* `Papers.arxiv_2212_07110.beamSemigroup_isImmediatelyDifferentiable`,
  `Papers.arxiv_2212_07110.beamSemigroup_growthBound_eq_complexSpectralBound`,
  `Papers.arxiv_2212_07110.beamSemigroup_isUniformlyExponentiallyStable`,
  `Papers.arxiv_2212_07110.beamSemigroup_exponential_decay_exists`,
  `Papers.arxiv_2212_07110.beamSemigroup_regularity_and_stability`: Corollary 4.5.
* `Papers.arxiv_2212_07110.unitHalfBeam_nondegenerate_witness`: concrete non-vacuity witness for
  `(ℓ₀, ℓ) = (1, 2)`.

## Source correspondence

* `main.tex` (`arXiv:2212.07110v1`, §4–§5):
  * §4 Definition 4.1 (L573–584): `isGevreyAfter_beamSemigroup_iff`, `isGevrey_beamSemigroup_iff`.
  * §4 Remark 4.2 (L586–590): `continuousOn_norm_iteratedDeriv_of_contDiffOn`,
    `continuousOn_norm_iteratedDeriv_beamSemigroup`.
  * §5 Lemma 5.1 (`\label{absgev}`, L643–651): `beamSemigroup_isGevrey_of_limsup`.
  * §4 Theorem 4.4 (`\label{MAINTH}`, L603–607): `beamSemigroup_isGevrey`,
    `beamSemigroup_isGevreyAfter`, `beamSemigroup_isGevrey_complex`.
  * §4 Corollary 4.5 (L609–630): `beamSemigroup_isImmediatelyDifferentiable`,
    `beamSemigroup_isImmediatelyNormContinuous`,
    `beamSemigroup_growthBound_eq_complexSpectralBound`,
    `beamSemigroup_isUniformlyExponentiallyStable`, `beamSemigroup_growthBound_lt_zero`,
    `beamSemigroup_exponential_decay_exists`, `beamSemigroup_regularity_and_stability`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_07110

open Filter MeasureTheory Set Sobolev TauCeti TauCeti.Semigroups TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Definition 4.1 and Remark 4.2 (Gevrey Class and Derivative-Norm Continuity) -/

/-- **Section 4, Definition 4.1 (`IsGevreyAfter`)**: characterization of Gevrey regularity of order
`δ` for `t > t₀` on the beam semigroup `(beamSemigroup hℓ₀ hℓ)`. -/
theorem isGevreyAfter_beamSemigroup_iff {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (δ : ℝ) (t₀ : ℝ≥0) :
    (beamSemigroup hℓ₀ hℓ).IsGevreyAfter δ t₀ ↔
      1 < δ ∧
        ContDiffOn ℝ ∞ (beamSemigroup hℓ₀ hℓ).realOperator (Set.Ioi (t₀ : ℝ)) ∧
        ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi (t₀ : ℝ) → ∀ θ : ℝ, 0 < θ →
          ∃ C : ℝ, 0 < C ∧ ∀ t ∈ K, ∀ n : ℕ,
            ‖iteratedDeriv n (beamSemigroup hℓ₀ hℓ).realOperator t‖ ≤
              C * θ ^ n * (n.factorial : ℝ) ^ δ :=
  (beamSemigroup hℓ₀ hℓ).isGevreyAfter_iff δ t₀

/-- **Section 4, Definition 4.1 (`IsGevrey`)**: characterization of Gevrey regularity of order `δ`
on `(0, ∞)` for the beam semigroup `(beamSemigroup hℓ₀ hℓ)`. -/
theorem isGevrey_beamSemigroup_iff {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (δ : ℝ) :
    (beamSemigroup hℓ₀ hℓ).IsGevrey δ ↔
      1 < δ ∧
        ContDiffOn ℝ ∞ (beamSemigroup hℓ₀ hℓ).realOperator (Set.Ioi 0) ∧
        ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi 0 → ∀ θ : ℝ, 0 < θ →
          ∃ C : ℝ, 0 < C ∧ ∀ t ∈ K, ∀ n : ℕ,
            ‖iteratedDeriv n (beamSemigroup hℓ₀ hℓ).realOperator t‖ ≤
              C * θ ^ n * (n.factorial : ℝ) ^ δ :=
  (beamSemigroup hℓ₀ hℓ).isGevrey_iff δ

/-- **Section 4, Remark 4.2 (general `t₀` form)**: if `S` is `C^∞` in operator norm on
`(t₀, ∞)`, then `t ↦ ‖S^{(n)}(t)‖` is continuous on `(t₀, ∞)` for every `n : ℕ`. -/
theorem continuousOn_norm_iteratedDeriv_of_contDiffOn {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    {t₀ : ℝ≥0} (hcd : ContDiffOn ℝ ∞ (beamSemigroup hℓ₀ hℓ).realOperator (Set.Ioi (t₀ : ℝ)))
    (n : ℕ) :
    ContinuousOn (fun t : ℝ ↦ ‖iteratedDeriv n (beamSemigroup hℓ₀ hℓ).realOperator t‖)
      (Set.Ioi (t₀ : ℝ)) := by
  have hwithin : ContinuousOn
      (iteratedDerivWithin n (beamSemigroup hℓ₀ hℓ).realOperator (Set.Ioi (t₀ : ℝ)))
      (Set.Ioi (t₀ : ℝ)) :=
    hcd.continuousOn_iteratedDerivWithin (by simp) isOpen_Ioi.uniqueDiffOn
  exact continuous_norm.comp_continuousOn
    (hwithin.congr fun t ht ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioi ht).symm)

/-! ### 2. Lemma 5.1 and Theorem 4.4 -/

/-- **Section 5, Lemma 5.1 (`\label{absgev}`, Taylor's criterion for `beamSemigroup`)**: if
`σ(𝒜) ∩ i ℝ = ∅` and `limsup_{|λ| → ∞} |λ|^μ ‖(i λ - 𝒜)⁻¹‖ < ∞` for some `μ ∈ (0, 1)`, then
`(beamSemigroup hℓ₀ hℓ)` is of Gevrey class `δ` on `(0, ∞)` for every `δ > 1 / μ`. -/
theorem beamSemigroup_isGevrey_of_limsup {ℓ₀ ℓ μ δ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (hspec : Disjoint (beamOperator ℓ₀ ℓ hℓ₀ hℓ).spectrum
      (Set.range fun lam : ℝ ↦ (lam : ℂ) * Complex.I))
    (hlim : Filter.limsup (fun lam : ℝ ↦ ENNReal.ofReal
      (|lam| ^ μ * ‖(beamOperator ℓ₀ ℓ hℓ₀ hℓ).resolvent ((lam : ℂ) * Complex.I)‖))
      (Filter.cocompact ℝ) < ⊤)
    (hδ : 1 / μ < δ) :
    (beamSemigroup hℓ₀ hℓ).IsGevrey δ := by
  have hspec_pt : ∀ b : ℝ,
      (b : ℂ) * Complex.I ∉
        ((beamSemigroup hℓ₀ hℓ).complexGenerator
          (beamSemigroup_isComplexLinear hℓ₀ hℓ)).spectrum := by
    intro b hb
    rw [complexGenerator_beamSemigroup] at hb
    exact Set.disjoint_iff.mp hspec ⟨hb, b, rfl⟩
  have hlim_gen : Filter.limsup (fun b : ℝ ↦ ENNReal.ofReal (|b| ^ μ *
      ‖LinearPMap.resolvent
          ((beamSemigroup hℓ₀ hℓ).complexGenerator (beamSemigroup_isComplexLinear hℓ₀ hℓ))
          ((b : ℂ) * Complex.I)‖))
      (Filter.cocompact ℝ) < ⊤ := by
    simpa only [complexGenerator_beamSemigroup] using hlim
  exact (beamSemigroup hℓ₀ hℓ).isGevrey_of_limsup_resolvent_imag
    (beamSemigroup_isComplexLinear hℓ₀ hℓ) hμ₀ hμ₁ hspec_pt hlim_gen hδ

/-- **Section 4, Theorem 4.4**: for every `0 < ℓ₀ < ℓ` and every `δ > 24`, the
contraction `C₀`-semigroup `(beamSemigroup hℓ₀ hℓ)` associated to the locally structurally damped
Euler-Bernoulli beam equation is of Gevrey class `δ` for `t > 0`. -/
theorem beamSemigroup_isGevrey {ℓ₀ ℓ δ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (hδ : 24 < δ) :
    (beamSemigroup hℓ₀ hℓ).IsGevrey δ :=
  beamSemigroup_isGevrey_of_limsup hℓ₀ hℓ (by norm_num : (0 : ℝ) < 1 / 24)
    (by norm_num : (1 / 24 : ℝ) < 1) (disjoint_spectrum_imagAxis_beamOperator hℓ₀ hℓ)
    (beamOperator_resolvent_limsup_lt_top hℓ₀ hℓ)
    (by simpa only [one_div, inv_inv] using hδ)

/-- Gevrey regularity of `(beamSemigroup hℓ₀ hℓ)` for `t > t₀` and every `t₀ : ℝ≥0`, `δ > 24`. -/
theorem beamSemigroup_isGevreyAfter {ℓ₀ ℓ δ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (hδ : 24 < δ)
    (t₀ : ℝ≥0) : (beamSemigroup hℓ₀ hℓ).IsGevreyAfter δ t₀ :=
  (beamSemigroup_isGevrey hℓ₀ hℓ hδ).isGevreyAfter t₀

/-- Complex-linear Gevrey bound (`ℂ`-linear operator norm) for `(beamSemigroup hℓ₀ hℓ)` and
`δ > 24`. -/
theorem beamSemigroup_isGevrey_complex {ℓ₀ ℓ δ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (hδ : 24 < δ) :
    ContDiffOn ℝ ∞
        (fun t : ℝ ↦
          (beamSemigroup hℓ₀ hℓ).complexLinearOperator
            (beamSemigroup_isComplexLinear hℓ₀ hℓ) t.toNNReal)
        (Set.Ioi 0) ∧
      ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi 0 → ∀ θ : ℝ, 0 < θ →
        ∃ C : ℝ, 0 < C ∧ ∀ t ∈ K, ∀ n : ℕ,
          ‖iteratedDeriv n
              (fun s : ℝ ↦
                (beamSemigroup hℓ₀ hℓ).complexLinearOperator
                  (beamSemigroup_isComplexLinear hℓ₀ hℓ) s.toNNReal) t‖ ≤
            C * θ ^ n * (n.factorial : ℝ) ^ δ :=
  ((beamSemigroup hℓ₀ hℓ).isGevrey_iff_complexLinearOperator
    (beamSemigroup_isComplexLinear hℓ₀ hℓ) δ).mp (beamSemigroup_isGevrey hℓ₀ hℓ hδ) |>.2

/-! ### 3. Corollary 4.5 (Differentiability, Spectrum-Determined Growth, Exponential Stability) -/

/-- **Corollary 4.5 (Part 1)**: `(beamSemigroup hℓ₀ hℓ)` is immediately differentiable on
`(0, ∞)`. -/
theorem beamSemigroup_isImmediatelyDifferentiable {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    (beamSemigroup hℓ₀ hℓ).IsImmediatelyDifferentiable :=
  (beamSemigroup_isGevrey hℓ₀ hℓ (by norm_num : (24 : ℝ) < 25)).isImmediatelyDifferentiable

/-- **Corollary 4.5 (Part 1b)**: `(beamSemigroup hℓ₀ hℓ)` is immediately norm-continuous on
`(0, ∞)`. -/
theorem beamSemigroup_isImmediatelyNormContinuous {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    (beamSemigroup hℓ₀ hℓ).IsImmediatelyNormContinuous :=
  (beamSemigroup_isImmediatelyDifferentiable hℓ₀ hℓ).isImmediatelyNormContinuous

/-- **Section 4, Remark 4.2**: for every `t₀ : ℝ≥0` and `n : ℕ`, the operator-norm derivative
`t ↦ ‖S^{(n)}(t)‖` is continuous on `(t₀, ∞)`. -/
theorem continuousOn_norm_iteratedDeriv_beamSemigroup {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    (t₀ : ℝ≥0) (n : ℕ) :
    ContinuousOn (fun t : ℝ ↦ ‖iteratedDeriv n (beamSemigroup hℓ₀ hℓ).realOperator t‖)
      (Set.Ioi (t₀ : ℝ)) :=
  ((beamSemigroup_isImmediatelyDifferentiable hℓ₀ hℓ).continuousOn_norm_iteratedDeriv n).mono
    (Set.Ioi_subset_Ioi t₀.coe_nonneg)

/-- **Corollary 4.5 (Part 2)**: `(beamSemigroup hℓ₀ hℓ)` satisfies the spectrum-determined growth
condition `ω_* = σ_*` (`growthBound = complexSpectralBound`). -/
theorem beamSemigroup_growthBound_eq_complexSpectralBound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    (beamSemigroup hℓ₀ hℓ).growthBound =
      complexSpectralBound (beamOperator ℓ₀ ℓ hℓ₀ hℓ) := by
  have hgev := beamSemigroup_isGevrey hℓ₀ hℓ (by norm_num : (24 : ℝ) < 25)
  have h := hgev.growthBound_eq_complexSpectralBound (beamSemigroup_isComplexLinear hℓ₀ hℓ)
  simpa only [complexGenerator_beamSemigroup] using h

/-- **Corollary 4.5 (Part 3)**: `(beamSemigroup hℓ₀ hℓ)` is uniformly exponentially stable. -/
theorem beamSemigroup_isUniformlyExponentiallyStable {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    (beamSemigroup hℓ₀ hℓ).IsUniformlyExponentiallyStable := by
  have hgev := beamSemigroup_isGevrey hℓ₀ hℓ (by norm_num : (24 : ℝ) < 25)
  refine hgev.isUniformlyExponentiallyStable_of_spectrum_subset_leftHalfPlane
    (beamSemigroup_isComplexLinear hℓ₀ hℓ) fun z hz ↦ ?_
  rw [complexGenerator_beamSemigroup] at hz
  exact spectrum_beamOperator_subset_leftHalfPlane hℓ₀ hℓ z hz

/-- Negative growth bound `ω_* < 0` for `(beamSemigroup hℓ₀ hℓ)`. -/
theorem beamSemigroup_growthBound_lt_zero {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    (beamSemigroup hℓ₀ hℓ).growthBound < 0 :=
  ((beamSemigroup hℓ₀ hℓ).isUniformlyExponentiallyStable_iff_growthBound_lt_zero).mp
    (beamSemigroup_isUniformlyExponentiallyStable hℓ₀ hℓ)

/-- **Corollary 4.5 (explicit exponential decay rate)**: there exist `ε > 0` and `M ≥ 1` such that
`‖S(t)‖_{L(ℋ)} ≤ M e^{-ε t}` for all `t ≥ 0`. -/
theorem beamSemigroup_exponential_decay_exists {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ, 0 ≤ t →
      ‖(beamSemigroup hℓ₀ hℓ).realOperator t‖ ≤ M * Real.exp (-ε * t) := by
  obtain ⟨ε, hε, M, hb⟩ :=
    ((beamSemigroup hℓ₀ hℓ).isUniformlyExponentiallyStable_iff).mp
      (beamSemigroup_isUniformlyExponentiallyStable hℓ₀ hℓ)
  exact ⟨ε, hε, M, hb.one_le, fun t ht ↦ hb.bound t ht⟩

/-- **Corollary 4.5 (bundled statement)**: the beam `C₀`-semigroup `(beamSemigroup hℓ₀ hℓ)` is
immediately differentiable, satisfies the spectrum-determined growth condition
`growthBound = complexSpectralBound`, and is uniformly exponentially stable. -/
theorem beamSemigroup_regularity_and_stability {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    (beamSemigroup hℓ₀ hℓ).IsImmediatelyDifferentiable ∧
      (beamSemigroup hℓ₀ hℓ).growthBound =
        complexSpectralBound (beamOperator ℓ₀ ℓ hℓ₀ hℓ) ∧
      (beamSemigroup hℓ₀ hℓ).IsUniformlyExponentiallyStable :=
  ⟨beamSemigroup_isImmediatelyDifferentiable hℓ₀ hℓ,
    beamSemigroup_growthBound_eq_complexSpectralBound hℓ₀ hℓ,
    beamSemigroup_isUniformlyExponentiallyStable hℓ₀ hℓ⟩

/-! ### 4. Non-Degenerate Intended-Domain Witness (`(ℓ₀, ℓ) = (1, 2)`) -/

/-- Explicit non-degenerate state-space and generator-domain witness on `(ℓ₀, ℓ) = (1, 2)`
satisfying Theorem 4.4 (`δ = 25`), Corollary 4.5, and nontriviality of `BeamState` and `beamDomain`.
-/
theorem unitHalfBeam_nondegenerate_witness :
    ∃ z₀ : BeamState 1 2 zero_lt_one one_lt_two,
      ∃ u₀ : (beamOperator 1 2 zero_lt_one one_lt_two).domain,
        z₀ ≠ 0 ∧
        (u₀ : BeamState 1 2 zero_lt_one one_lt_two) ≠ 0 ∧
        beamOperator 1 2 zero_lt_one one_lt_two u₀ = z₀ ∧
        (beamSemigroup zero_lt_one one_lt_two).IsGevrey 25 ∧
        (beamSemigroup zero_lt_one one_lt_two).IsImmediatelyDifferentiable ∧
        (beamSemigroup zero_lt_one one_lt_two).growthBound =
          complexSpectralBound (beamOperator 1 2 zero_lt_one one_lt_two) ∧
        (beamSemigroup zero_lt_one one_lt_two).IsUniformlyExponentiallyStable := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (intervalOpens 0 1)) := ⟨by simp⟩
  let V₀ : Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens 0 1)) :=
    Lp.const 2 ((volume : Measure ℝ).restrict (intervalOpens 0 1)) (1 : ℂ)
  let z₀ : BeamState 1 2 zero_lt_one one_lt_two := ⟨0, V₀, 0, 0, by simp, by simp⟩
  have hV₀_norm : ‖V₀‖ = 1 := by
    dsimp only [V₀]
    rw [Lp.norm_const' (p := 2) (μ := (volume : Measure ℝ).restrict (intervalOpens 0 1 : Set ℝ))
        (c := (1 : ℂ)) (by norm_num) (by norm_num),
      norm_one, one_mul, Measure.real_def, Measure.restrict_apply_univ, coe_intervalOpens,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one, ENNReal.toReal_ofNat,
      Real.one_rpow]
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ by
    have hv := congrArg BeamState.vVel h
    dsimp only [z₀] at hv
    rw [BeamState.zero_vVel] at hv
    have hnorm := congrArg norm hv
    rw [hV₀_norm, norm_zero] at hnorm
    exact one_ne_zero hnorm
  let u₀ : (beamOperator 1 2 zero_lt_one one_lt_two).domain :=
    ⟨beamOperatorInv 1 2 zero_lt_one one_lt_two z₀,
      beamOperatorInv_mem_domain zero_lt_one one_lt_two z₀⟩
  have hu₀_eq : beamOperator 1 2 zero_lt_one one_lt_two u₀ = z₀ :=
    beamOperator_beamOperatorInv zero_lt_one one_lt_two z₀
  have hu₀_ne : (u₀ : BeamState 1 2 zero_lt_one one_lt_two) ≠ 0 := fun hu ↦ by
    have hu_sub : u₀ = 0 := Subtype.ext hu
    have hA0 : beamOperator 1 2 zero_lt_one one_lt_two u₀ = 0 := by
      rw [hu_sub]; exact (beamOperator 1 2 zero_lt_one one_lt_two).map_zero
    rw [hu₀_eq] at hA0
    exact hz₀_ne hA0
  exact ⟨z₀, u₀, hz₀_ne, hu₀_ne, hu₀_eq,
    beamSemigroup_isGevrey zero_lt_one one_lt_two (by norm_num : (24 : ℝ) < 25),
    beamSemigroup_isImmediatelyDifferentiable zero_lt_one one_lt_two,
    beamSemigroup_growthBound_eq_complexSpectralBound zero_lt_one one_lt_two,
    beamSemigroup_isUniformlyExponentiallyStable zero_lt_one one_lt_two⟩

end Papers.arxiv_2212_07110

end
