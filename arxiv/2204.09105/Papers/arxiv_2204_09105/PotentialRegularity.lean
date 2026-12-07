module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eustasio del Barrio, Alberto Gonzalez-Sanz,
Jean-Michel Loubes, Jonathan Niles-Weed, "An improved central limit theorem and fast convergence
rates for entropic transportation costs", arXiv:2204.09105 (v2), https://arxiv.org/abs/2204.09105
(SIAM Journal on Mathematics of Data Science, 2023, DOI: 10.1137/22m149260x). Original paper
copyright (c) 2022-2023 Eustasio del Barrio, Alberto Gonzalez-Sanz, Jean-Michel Loubes, Jonathan
Niles-Weed, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied. See
README.md.
-/

public import Papers.arxiv_2204_09105.EmpiricalPotentials

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Compact-Support Optimal Potentials and Gibbs Monomial Regularity

Formalization of Section 4.1 (`\eqref{eq:expected0}`, `\|\cdot\|_{\mathcal{C}^s(\Omega)}`,
, the subsequent Remark, ,
, and `\eqref{boundH}`, `sinkhornFINAL.tex:488–594`) of
`arXiv:2204.09105v2`.

## Main declarations

- `Papers.arxiv_2204_09105.holderSmoothNorm`: uniform $\mathcal{C}^s(\Omega)$ norm.
- `Papers.arxiv_2204_09105.IsZeroMeanOptimalPotentialPair`,
  `Papers.arxiv_2204_09105.zeroMeanPotentialLeft`,
  `Papers.arxiv_2204_09105.zeroMeanPotentialRight`,
  `Papers.arxiv_2204_09105.zeroMeanPotentialPair_spec`,
  `Papers.arxiv_2204_09105.continuous_partialDeriv_zeroMeanPotential_oneSample`,
  `Papers.arxiv_2204_09105.continuous_partialDeriv_zeroMeanPotential_twoSample`:
  zero-mean right normalization `\eqref{eq:expected0}` and sample-space continuity.
- `Papers.arxiv_2204_09105.compact_potential_regularity` and
  `Papers.arxiv_2204_09105.empirical_compact_potential_regularity` (Remark `L533–535`):
  oscillation, $D_\Omega$-Lipschitz continuity, and $(1 + D_\Omega^{|\alpha|})$ derivative bounds.
- `Papers.arxiv_2204_09105.zeroMean_potential_sup_le` and
  `Papers.arxiv_2204_09105.zeroMean_sum_sup_le` (`\eqref{boundH}`).
- `Papers.arxiv_2204_09105.multiIndexMonomial`,
  `Papers.arxiv_2204_09105.gibbsMonomial_smoothNormOn_le`,
  `Papers.arxiv_2204_09105.gibbsMonomial_smoothNormOn_le_of_le`.

## Source correspondence

- `\eqref{eq:expected0}`, `\|\cdot\|_{\mathcal{C}^s(\Omega)}`, , and the
  Remark (`sinkhornFINAL.tex:491–535`): `IsZeroMeanOptimalPotentialPair`, `holderSmoothNorm`,
  `compact_potential_regularity`, `empirical_compact_potential_regularity`.
-  (`sinkhornFINAL.tex:538–554`): `multiIndexMonomial`,
  `gibbsMonomial_smoothNormOn_le_of_le`, `gibbsMonomial_smoothNormOn_le`.
-  and `\eqref{boundH}` (`sinkhornFINAL.tex:557–594`):
  `zeroMean_potential_sup_le`, `zeroMean_sum_sup_le`.

## Formalization Notes

- In  (`sinkhornFINAL.tex:538–540`), the prefactor cannot be chosen
  independent of $\beta$ across unbounded $|\beta|$ (disproved in `Counterexamples.lean`); it holds
  with $c_{d, s}$ for $|\beta| \le s$ (`gibbsMonomial_smoothNormOn_le_of_le`, the exact range used
  in ) and with $c_{d, s, \beta}$ for general $\beta$
  (`gibbsMonomial_smoothNormOn_le`), under the standing Section 4 assumption $0 \in \Omega$ and
  normalization `\eqref{eq:expected0}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09105

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-- Uniform $\mathcal{C}^s(\Omega)$ norm $\|f\|_{\mathcal{C}^s(\Omega)} =
\sum_{i=0}^s \sum_{|\alpha|=i} \sup_{x \in \Omega} |D^\alpha f(x)|$ (`sinkhornFINAL.tex:500`). -/
@[expose] def holderSmoothNorm {d : ℕ} (s : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Analysis.smoothNormOn s Ω f

theorem holderSmoothNorm_def {d : ℕ} (s : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    holderSmoothNorm s Ω f = Analysis.smoothNormOn s Ω f := rfl

/-- Zero-mean right normalization `\eqref{eq:expected0}` (`sinkhornFINAL.tex:492–494`) for
unit-temperature optimal potentials: $(f, g)$ satisfies `\eqref{optimalli}` and $\int g\,dQ = 0$. -/
@[expose] def IsZeroMeanOptimalPotentialPair {d : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsOptimalPotentialPair 1 P Q f g ∧ ∫ y, g y ∂Q = 0

@[simp]
theorem isZeroMeanOptimalPotentialPair_iff {d : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsZeroMeanOptimalPotentialPair P Q f g ↔
      IsOptimalPotentialPair 1 P Q f g ∧ ∫ y, g y ∂Q = 0 := Iff.rfl

/-- Canonical left zero-mean-normalized optimal potential $f^*$ satisfying `\eqref{eq:expected0}`
(`sinkhornFINAL.tex:492–494`). -/
@[expose] def zeroMeanPotentialLeft {d : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  normalizedPotentialLeft 1 P Q x + ∫ y, normalizedPotentialRight 1 P Q y ∂Q

/-- Canonical right zero-mean-normalized optimal potential $g^*$ satisfying `\eqref{eq:expected0}`
(`sinkhornFINAL.tex:492–494`). -/
@[expose] def zeroMeanPotentialRight {d : ℕ}
    (P Q : Measure (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  normalizedPotentialRight 1 P Q y - ∫ z, normalizedPotentialRight 1 P Q z ∂Q

/-- Existence, smoothness, and uniqueness of `(zeroMeanPotentialLeft, zeroMeanPotentialRight)` for
$\sigma^2$-subgaussian (including compactly supported) marginals (`sinkhornFINAL.tex:489–494`). -/
theorem zeroMeanPotentialPair_spec {d : ℕ} [NeZero d] {σ₁ σ₂ : ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ₁ P) (hQ : IsEuclideanSubgaussian σ₂ Q) :
    ContDiff ℝ (⊤ : ℕ∞) (zeroMeanPotentialLeft P Q) ∧
    ContDiff ℝ (⊤ : ℕ∞) (zeroMeanPotentialRight P Q) ∧
    IsZeroMeanOptimalPotentialPair P Q
      (zeroMeanPotentialLeft P Q) (zeroMeanPotentialRight P Q) ∧
    (∀ x y, zeroMeanPotentialLeft P Q x + zeroMeanPotentialRight P Q y =
      normalizedPotentialLeft 1 P Q x + normalizedPotentialRight 1 P Q y) ∧
    ∀ f' g', IsZeroMeanOptimalPotentialPair P Q f' g' →
      f' = zeroMeanPotentialLeft P Q ∧ g' = zeroMeanPotentialRight P Q := by
  obtain ⟨hf_c, hg_c, hfg⟩ := normalizedPotentialPair_spec one_ne_zero hP hQ
  rw [isNormalizedOptimalPotentialPair_iff] at hfg
  let c : ℝ := ∫ y, normalizedPotentialRight 1 P Q y ∂Q
  have hfc : ContDiff ℝ (⊤ : ℕ∞) (zeroMeanPotentialLeft P Q) := hf_c.add contDiff_const
  have hgc : ContDiff ℝ (⊤ : ℕ∞) (zeroMeanPotentialRight P Q) := hg_c.sub contDiff_const
  have hsum_eq : ∀ x y, zeroMeanPotentialLeft P Q x + zeroMeanPotentialRight P Q y =
      normalizedPotentialLeft 1 P Q x + normalizedPotentialRight 1 P Q y := by
    intro x y; unfold zeroMeanPotentialLeft zeroMeanPotentialRight; ring
  have hpair : IsOptimalPotentialPair 1 P Q
      (zeroMeanPotentialLeft P Q) (zeroMeanPotentialRight P Q) := by
    rw [isOptimalPotentialPair_iff]
    refine ⟨hfc.continuous.measurable, hgc.continuous.measurable,
      hfg.1.2.2.1.add (integrable_const c), hfg.1.2.2.2.1.sub (integrable_const c),
      fun x ↦ ?_, fun y ↦ ?_⟩
    · simp_rw [hsum_eq]; exact hfg.1.2.2.2.2.1 x
    · simp_rw [hsum_eq]; exact hfg.1.2.2.2.2.2 y
  have hmean0 : ∫ y, zeroMeanPotentialRight P Q y ∂Q = 0 := by
    change ∫ y, (normalizedPotentialRight 1 P Q y - c) ∂Q = 0
    rw [integral_sub hfg.1.2.2.2.1 (integrable_const c), integral_const]
    have h1 : Q.real univ = 1 := by simp
    rw [smul_eq_mul, h1, one_mul]; dsimp only [c]; ring
  have hzm : IsZeroMeanOptimalPotentialPair P Q
      (zeroMeanPotentialLeft P Q) (zeroMeanPotentialRight P Q) := ⟨hpair, hmean0⟩
  refine ⟨hfc, hgc, hzm, hsum_eq, fun f' g' ⟨hp', hm'⟩ ↦ ?_⟩
  obtain ⟨K, hfK, hgK⟩ := eq_add_const_of_isOptimalPotentialPair one_ne_zero hpair hp'
  have hzm_int : Integrable (zeroMeanPotentialRight P Q) Q :=
    hfg.1.2.2.2.1.sub (integrable_const c)
  have hg_eq : (fun y ↦ zeroMeanPotentialRight P Q y - K) = g' := funext fun y ↦ (hgK y).symm
  have hint_g' : ∫ y, g' y ∂Q = ∫ y, zeroMeanPotentialRight P Q y ∂Q - K := by
    rw [← hg_eq, integral_sub hzm_int (integrable_const K), integral_const]
    have h1 : Q.real univ = 1 := by simp
    rw [smul_eq_mul, h1, one_mul]
  have hK0 : K = 0 := by linarith
  exact ⟨funext fun x ↦ by rw [hfK x, hK0, add_zero],
    funext fun y ↦ by rw [hgK y, hK0, sub_zero]⟩

private lemma euclidPartialDeriv_add_const {d : ℕ} {α : Fin d → ℕ} (h0 : ∑ i, α i ≠ 0) (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (x : EuclideanSpace ℝ (Fin d)) :
    Analysis.euclideanPartialDeriv α (fun z ↦ u z + c) x =
      Analysis.euclideanPartialDeriv α u x := by
  rw [Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def]
  change iteratedFDeriv ℝ (∑ i, α i) (u + fun _ ↦ c) x _ = _
  rw [iteratedFDeriv_add_apply (hu.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
      (contDiffAt_const (c := c)),
    congr_fun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) h0 c) x]
  simp

/-- Joint continuity of `(w, x) ↦ D^α (zeroMeanPotentialLeft P_w Q) x` and `Right` on
`(κ → ℝ^d) × ℝ^d`. -/
theorem continuous_partialDeriv_zeroMeanPotential_oneSample {d : ℕ} [NeZero d]
    {κ : Type*} [Fintype κ] [Nonempty κ] {σ : ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (hQ : IsEuclideanSubgaussian σ Q) (α : Fin d → ℕ) :
    Continuous (fun p : (κ → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      Analysis.euclideanPartialDeriv α
        (zeroMeanPotentialLeft (TauCeti.Probability.empiricalMeasureOfFintype p.1) Q) p.2) ∧
    Continuous (fun p : (κ → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      Analysis.euclideanPartialDeriv α
        (zeroMeanPotentialRight (TauCeti.Probability.empiricalMeasureOfFintype p.1) Q) p.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨hc1, hc2⟩ := continuous_partialDeriv_empiricalPotential_oneSample
    (κ := κ) one_ne_zero hQ α
  have hshift_c : Continuous (fun w : κ → E ↦
      ∫ y, normalizedPotentialRight 1
        (TauCeti.Probability.empiricalMeasureOfFintype w) Q y ∂Q) := by
    have heq_s : (fun w : κ → E ↦
        ∫ y, normalizedPotentialRight 1
          (TauCeti.Probability.empiricalMeasureOfFintype w) Q y ∂Q) =
        fun w ↦ (2⁻¹ : ℝ) * entropicCost 1 (TauCeti.Probability.empiricalMeasureOfFintype w) Q := by
      ext w
      obtain ⟨-, -, hfg⟩ := normalizedPotentialPair_spec one_ne_zero
        (isEuclideanSubgaussian_empiricalMeasureOfFintype w) hQ
      rw [isNormalizedOptimalPotentialPair_iff] at hfg
      rw [hfg.2.2, entropicCost_def]; ring
    rw [heq_s]
    exact continuous_const.mul (continuous_entropicCost_empirical_oneSample one_ne_zero hQ)
  by_cases h0 : ∑ i, α i = 0
  · have hα0 : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero <| by
      have := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    subst hα0
    simp only [Analysis.euclideanPartialDeriv_zero] at hc1 hc2 ⊢
    exact ⟨hc1.add (hshift_c.comp continuous_fst), hc2.sub (hshift_c.comp continuous_fst)⟩
  · have heq1 : (fun p : (κ → E) × E ↦
        Analysis.euclideanPartialDeriv α
          (zeroMeanPotentialLeft (TauCeti.Probability.empiricalMeasureOfFintype p.1) Q) p.2) =
        fun p ↦ Analysis.euclideanPartialDeriv α
          (normalizedPotentialLeft 1
            (TauCeti.Probability.empiricalMeasureOfFintype p.1) Q) p.2 := by
      ext p
      have hu_c := (normalizedPotentialPair_spec one_ne_zero
        (isEuclideanSubgaussian_empiricalMeasureOfFintype p.1) hQ).1
      unfold zeroMeanPotentialLeft
      exact euclidPartialDeriv_add_const h0 _ hu_c p.2
    have heq2 : (fun p : (κ → E) × E ↦
        Analysis.euclideanPartialDeriv α
          (zeroMeanPotentialRight (TauCeti.Probability.empiricalMeasureOfFintype p.1) Q) p.2) =
        fun p ↦ Analysis.euclideanPartialDeriv α
          (normalizedPotentialRight 1 (TauCeti.Probability.empiricalMeasureOfFintype p.1) Q)
            p.2 := by
      ext p
      have hv_c := (normalizedPotentialPair_spec one_ne_zero
        (isEuclideanSubgaussian_empiricalMeasureOfFintype p.1) hQ).2.1
      have hfn : zeroMeanPotentialRight (TauCeti.Probability.empiricalMeasureOfFintype p.1) Q =
          fun y ↦ normalizedPotentialRight 1
            (TauCeti.Probability.empiricalMeasureOfFintype p.1) Q y +
            (- ∫ z, normalizedPotentialRight 1
              (TauCeti.Probability.empiricalMeasureOfFintype p.1) Q z ∂Q) :=
        funext fun _ ↦ by unfold zeroMeanPotentialRight; exact sub_eq_add_neg _ _
      rw [hfn]; exact euclidPartialDeriv_add_const h0 _ hv_c p.2
    rw [heq1, heq2]; exact ⟨hc1, hc2⟩

/-- Joint continuity of `((w, v), x) ↦ D^α (zeroMeanPotentialLeft P_w Q_v) x` and `Right` on
`((κ → ℝ^d) × (ι → ℝ^d)) × ℝ^d`. -/
theorem continuous_partialDeriv_zeroMeanPotential_twoSample {d : ℕ} [NeZero d]
    {κ ι : Type*} [Fintype κ] [Nonempty κ] [Fintype ι] [Nonempty ι] (α : Fin d → ℕ) :
    Continuous (fun p : ((κ → EuclideanSpace ℝ (Fin d)) × (ι → EuclideanSpace ℝ (Fin d))) ×
        EuclideanSpace ℝ (Fin d) ↦
      Analysis.euclideanPartialDeriv α
        (zeroMeanPotentialLeft
          (TauCeti.Probability.empiricalMeasureOfFintype p.1.1)
          (TauCeti.Probability.empiricalMeasureOfFintype p.1.2)) p.2) ∧
    Continuous (fun p : ((κ → EuclideanSpace ℝ (Fin d)) × (ι → EuclideanSpace ℝ (Fin d))) ×
        EuclideanSpace ℝ (Fin d) ↦
      Analysis.euclideanPartialDeriv α
        (zeroMeanPotentialRight
          (TauCeti.Probability.empiricalMeasureOfFintype p.1.1)
          (TauCeti.Probability.empiricalMeasureOfFintype p.1.2)) p.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨hc1, hc2⟩ := continuous_partialDeriv_empiricalPotential_twoSample
    (κ := κ) (ι := ι) one_ne_zero α
  have hshift_c : Continuous (fun uv : (κ → E) × (ι → E) ↦
      ∫ y, normalizedPotentialRight 1
        (TauCeti.Probability.empiricalMeasureOfFintype uv.1)
        (TauCeti.Probability.empiricalMeasureOfFintype uv.2) y
        ∂(TauCeti.Probability.empiricalMeasureOfFintype uv.2 : Measure E)) := by
    have heq_s : (fun uv : (κ → E) × (ι → E) ↦
        ∫ y, normalizedPotentialRight 1
          (TauCeti.Probability.empiricalMeasureOfFintype uv.1)
          (TauCeti.Probability.empiricalMeasureOfFintype uv.2) y
          ∂(TauCeti.Probability.empiricalMeasureOfFintype uv.2 : Measure E)) =
        fun uv ↦ (2⁻¹ : ℝ) * entropicCost (d := d) 1
          (TauCeti.Probability.empiricalMeasureOfFintype uv.1)
          (TauCeti.Probability.empiricalMeasureOfFintype uv.2) := by
      ext uv
      obtain ⟨-, -, hfg⟩ := normalizedPotentialPair_spec one_ne_zero
        (isEuclideanSubgaussian_empiricalMeasureOfFintype uv.1)
        (isEuclideanSubgaussian_empiricalMeasureOfFintype uv.2)
      rw [isNormalizedOptimalPotentialPair_iff] at hfg
      rw [hfg.2.2, entropicCost_def]; ring
    rw [heq_s]
    exact continuous_const.mul (continuous_entropicCost_empirical_twoSample one_ne_zero)
  by_cases h0 : ∑ i, α i = 0
  · have hα0 : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero <| by
      have := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    subst hα0
    simp only [Analysis.euclideanPartialDeriv_zero] at hc1 hc2 ⊢
    exact ⟨hc1.add (hshift_c.comp continuous_fst), hc2.sub (hshift_c.comp continuous_fst)⟩
  · have heq1 : (fun p : ((κ → E) × (ι → E)) × E ↦
        Analysis.euclideanPartialDeriv α
          (zeroMeanPotentialLeft
            (TauCeti.Probability.empiricalMeasureOfFintype p.1.1)
            (TauCeti.Probability.empiricalMeasureOfFintype p.1.2)) p.2) =
        fun p ↦ Analysis.euclideanPartialDeriv α
          (normalizedPotentialLeft 1
            (TauCeti.Probability.empiricalMeasureOfFintype p.1.1)
            (TauCeti.Probability.empiricalMeasureOfFintype p.1.2)) p.2 := by
      ext p
      have hu_c := (normalizedPotentialPair_spec one_ne_zero
        (isEuclideanSubgaussian_empiricalMeasureOfFintype p.1.1)
        (isEuclideanSubgaussian_empiricalMeasureOfFintype p.1.2)).1
      unfold zeroMeanPotentialLeft
      exact euclidPartialDeriv_add_const h0 _ hu_c p.2
    have heq2 : (fun p : ((κ → E) × (ι → E)) × E ↦
        Analysis.euclideanPartialDeriv α
          (zeroMeanPotentialRight
            (TauCeti.Probability.empiricalMeasureOfFintype p.1.1)
            (TauCeti.Probability.empiricalMeasureOfFintype p.1.2)) p.2) =
        fun p ↦ Analysis.euclideanPartialDeriv α
          (normalizedPotentialRight 1
            (TauCeti.Probability.empiricalMeasureOfFintype p.1.1)
            (TauCeti.Probability.empiricalMeasureOfFintype p.1.2)) p.2 := by
      ext p
      have hv_c := (normalizedPotentialPair_spec one_ne_zero
        (isEuclideanSubgaussian_empiricalMeasureOfFintype p.1.1)
        (isEuclideanSubgaussian_empiricalMeasureOfFintype p.1.2)).2.1
      have hfn : zeroMeanPotentialRight
            (TauCeti.Probability.empiricalMeasureOfFintype p.1.1)
            (TauCeti.Probability.empiricalMeasureOfFintype p.1.2) =
          fun y ↦ normalizedPotentialRight 1
            (TauCeti.Probability.empiricalMeasureOfFintype p.1.1)
            (TauCeti.Probability.empiricalMeasureOfFintype p.1.2) y +
            (- ∫ z, normalizedPotentialRight 1
              (TauCeti.Probability.empiricalMeasureOfFintype p.1.1)
              (TauCeti.Probability.empiricalMeasureOfFintype p.1.2) z
              ∂(TauCeti.Probability.empiricalMeasureOfFintype p.1.2 : Measure E)) :=
        funext fun y : E ↦ by unfold zeroMeanPotentialRight; exact sub_eq_add_neg _ _
      rw [hfn]; exact euclidPartialDeriv_add_const h0 _ hv_c p.2
    rw [heq1, heq2]; exact ⟨hc1, hc2⟩

/-- Every probability measure concentrated on a compact set $\Omega \subset \mathbb{R}^d$ is
quadratic-subgaussian. -/
theorem isEuclideanSubgaussian_of_compact_support {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] (hPΩ : P Ωᶜ = 0) :
    ∃ σ : ℝ, IsEuclideanSubgaussian σ P := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.1 hΩ.isBounded
  let R' := max 0 R
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le (n := d)
  let σ := (R' + 1) / Real.sqrt (Real.log 2)
  refine ⟨σ, isEuclideanSubgaussian_of_norm_ae_le (by dsimp only [σ]; positivity)
    (le_max_left 0 R) ?_ ?_⟩
  · have haeΩ : ∀ᵐ x ∂P, x ∈ Ω := by rwa [ae_iff]
    exact haeΩ.mono fun x hx ↦
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx : ‖x‖ ≤ R).trans
        (le_max_right 0 R)
  · dsimp only [σ]
    rw [div_pow, Real.sq_sqrt hlog2.le]
    have hR'_nn : 0 ≤ R' := le_max_left 0 R
    calc R' ^ 2 ≤ (R' + 1) ^ 2 := by nlinarith
      _ ≤ 2 * (d : ℝ) * (R' + 1) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by linarith)
      _ = 2 * (d : ℝ) * ((R' + 1) ^ 2 / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']

/-- **Lemma 4.1** (, `sinkhornFINAL.tex:503–510`): for compact
$\Omega \subset \mathbb{R}^d$ and $P, Q \in \mathcal{P}(\Omega)$, any optimal potential pair
$(f^*, g^*)$ satisfies:
(i) $\min_{y \in \Omega}\{\frac{1}{2}\|x - y\|^2 - g^*(y)\} \le f^*(x) \le
\max_{y \in \Omega}\{\frac{1}{2}\|x - y\|^2 - g^*(y)\}$ (and symmetrically for $g^*$),
(ii) $D_\Omega$-Lipschitz continuity on $\mathrm{conv}(\Omega)$ (hence on $\Omega$), and
(iii) $C^\infty$ smoothness with $|D^\alpha f^*(x)|, |D^\alpha g^*(x)| \le C_{d, \alpha}
(1 + D_\Omega^{|\alpha|})$ on $\mathrm{conv}(\Omega)$ for all $|\alpha| \ge 1$. -/
theorem compact_potential_regularity {d : ℕ} [NeZero d] (α : Fin d → ℕ) :
    ∃ C_dα : ℝ, 0 < C_dα ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsCompact Ω →
      ∀ {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
        [IsProbabilityMeasure Q], P Ωᶜ = 0 → Q Ωᶜ = 0 →
      ∀ {f g : EuclideanSpace ℝ (Fin d) → ℝ}, IsOptimalPotentialPair 1 P Q f g →
        Ω.Nonempty ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧
        (∀ x, (∃ y_min ∈ Ω, ‖x - y_min‖ ^ 2 / 2 - g y_min ≤ f x ∧
            ∀ y ∈ Ω, ‖x - y_min‖ ^ 2 / 2 - g y_min ≤ ‖x - y‖ ^ 2 / 2 - g y) ∧
          (∃ y_max ∈ Ω, f x ≤ ‖x - y_max‖ ^ 2 / 2 - g y_max ∧
            ∀ y ∈ Ω, ‖x - y‖ ^ 2 / 2 - g y ≤ ‖x - y_max‖ ^ 2 / 2 - g y_max)) ∧
        (∀ y, (∃ x_min ∈ Ω, ‖x_min - y‖ ^ 2 / 2 - f x_min ≤ g y ∧
            ∀ x ∈ Ω, ‖x_min - y‖ ^ 2 / 2 - f x_min ≤ ‖x - y‖ ^ 2 / 2 - f x) ∧
          (∃ x_max ∈ Ω, g y ≤ ‖x_max - y‖ ^ 2 / 2 - f x_max ∧
            ∀ x ∈ Ω, ‖x - y‖ ^ 2 / 2 - f x ≤ ‖x_max - y‖ ^ 2 / 2 - f x_max)) ∧
        (∀ x ∈ convexHull ℝ Ω, ∀ x' ∈ convexHull ℝ Ω,
          |f x - f x'| ≤ Metric.diam Ω * ‖x - x'‖ ∧
          |g x - g x'| ≤ Metric.diam Ω * ‖x - x'‖) ∧
        (1 ≤ ∑ i, α i → ∀ x ∈ convexHull ℝ Ω,
          |Analysis.euclideanPartialDeriv α f x| ≤ C_dα * (1 + Metric.diam Ω ^ (∑ i, α i)) ∧
          |Analysis.euclideanPartialDeriv α g x| ≤ C_dα * (1 + Metric.diam Ω ^ (∑ i, α i))) := by
  let k := ∑ i, α i
  obtain ⟨C_k, hC_pos, hosc⟩ :=
    IsNormalizedSchroedingerPair.oscillation_and_deriv_bounds_of_compact (d := d) k
  refine ⟨C_k * (2 : ℝ) ^ k, by positivity,
    fun {Ω} hΩ {P Q} _ _ hPΩ hQΩ {f g} hfg ↦ ?_⟩
  have hΩ_ne : Ω.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    subst hemp; simp at hPΩ
  obtain ⟨σP, hP_sub⟩ := isEuclideanSubgaussian_of_compact_support hΩ hPΩ
  obtain ⟨σQ, hQ_sub⟩ := isEuclideanSubgaussian_of_compact_support hΩ hQΩ
  obtain ⟨hf0_c, hg0_c, hfg0⟩ := normalizedPotentialPair_spec one_ne_zero hP_sub hQ_sub
  obtain ⟨K, hfK, hgK⟩ := eq_add_const_of_isOptimalPotentialPair one_ne_zero
    ((isNormalizedOptimalPotentialPair_iff_integral_eq one_ne_zero).1 hfg0).1 hfg
  have hf_eq : f = fun x ↦ normalizedPotentialLeft 1 P Q x + K := funext hfK
  have hg_eq : g = fun y ↦ normalizedPotentialRight 1 P Q y - K := funext hgK
  have hf_c : ContDiff ℝ (⊤ : ℕ∞) f := by rw [hf_eq]; exact hf0_c.add contDiff_const
  have hg_c : ContDiff ℝ (⊤ : ℕ∞) g := by rw [hg_eq]; exact hg0_c.sub contDiff_const
  obtain ⟨-, -, hlip0, -, hder0⟩ := hosc hΩ hΩ_ne hPΩ hQΩ
    ((isNormalizedOptimalPotentialPair_iff _ _ _ _ _).1 hfg0)
  have hQ_ae : ∀ᵐ y ∂Q, y ∈ Ω := by rwa [ae_iff]
  have hP_ae : ∀ᵐ x ∂P, x ∈ Ω := by rwa [ae_iff]
  rw [isOptimalPotentialPair_iff] at hfg
  refine ⟨hΩ_ne, hf_c, hg_c, fun x ↦ ?_, fun y ↦ ?_, fun x hx x' hx' ↦ ?_, fun hk x hx ↦ ?_⟩
  · have hcont_y : ContinuousOn (fun y ↦ ‖x - y‖ ^ 2 / 2 - g y) Ω :=
      (((continuous_const.sub continuous_id).norm.pow 2).div_const 2 |>.sub
        hg_c.continuous).continuousOn
    obtain ⟨y_min, hy_min, hmin⟩ := hΩ.exists_isMinOn hΩ_ne hcont_y
    obtain ⟨y_max, hy_max, hmax⟩ := hΩ.exists_isMaxOn hΩ_ne hcont_y
    have hrow := hfg.2.2.2.2.1 x
    simp only [NNReal.coe_one, div_one] at hrow
    have h1_le : (1 : ℝ) ≤ Real.exp (f x - (‖x - y_min‖ ^ 2 / 2 - g y_min)) := by
      calc (1 : ℝ) = ∫ y, Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) ∂Q := hrow.2.symm
        _ ≤ ∫ _, Real.exp (f x - (‖x - y_min‖ ^ 2 / 2 - g y_min)) ∂Q :=
            integral_mono_ae hrow.1 (integrable_const _) (hQ_ae.mono fun y hy ↦
              Real.exp_le_exp.2 (by have := isMinOn_iff.1 hmin y hy; linarith))
        _ = Real.exp (f x - (‖x - y_min‖ ^ 2 / 2 - g y_min)) := by simp
    have hle_1 : Real.exp (f x - (‖x - y_max‖ ^ 2 / 2 - g y_max)) ≤ 1 := by
      calc Real.exp (f x - (‖x - y_max‖ ^ 2 / 2 - g y_max))
        _ = ∫ _, Real.exp (f x - (‖x - y_max‖ ^ 2 / 2 - g y_max)) ∂Q := by simp
        _ ≤ ∫ y, Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) ∂Q :=
            integral_mono_ae (integrable_const _) hrow.1 (hQ_ae.mono fun y hy ↦
              Real.exp_le_exp.2 (by have := isMaxOn_iff.1 hmax y hy; linarith))
        _ = 1 := hrow.2
    exact ⟨⟨y_min, hy_min, by linarith [Real.exp_le_exp.1 (Real.exp_zero.symm ▸ h1_le)],
        isMinOn_iff.1 hmin⟩,
      ⟨y_max, hy_max, by linarith [Real.exp_le_exp.1 (Real.exp_zero ▸ hle_1)],
        isMaxOn_iff.1 hmax⟩⟩
  · have hcont_x : ContinuousOn (fun x ↦ ‖x - y‖ ^ 2 / 2 - f x) Ω :=
      (((continuous_id.sub continuous_const).norm.pow 2).div_const 2 |>.sub
        hf_c.continuous).continuousOn
    obtain ⟨x_min, hx_min, hmin⟩ := hΩ.exists_isMinOn hΩ_ne hcont_x
    obtain ⟨x_max, hx_max, hmax⟩ := hΩ.exists_isMaxOn hΩ_ne hcont_x
    have hcol := hfg.2.2.2.2.2 y
    simp only [NNReal.coe_one, div_one] at hcol
    have h1_le : (1 : ℝ) ≤ Real.exp (g y - (‖x_min - y‖ ^ 2 / 2 - f x_min)) := by
      calc (1 : ℝ) = ∫ x, Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) ∂P := hcol.2.symm
        _ ≤ ∫ _, Real.exp (g y - (‖x_min - y‖ ^ 2 / 2 - f x_min)) ∂P :=
            integral_mono_ae hcol.1 (integrable_const _) (hP_ae.mono fun x hx ↦
              Real.exp_le_exp.2 (by have := isMinOn_iff.1 hmin x hx; linarith))
        _ = Real.exp (g y - (‖x_min - y‖ ^ 2 / 2 - f x_min)) := by simp
    have hle_1 : Real.exp (g y - (‖x_max - y‖ ^ 2 / 2 - f x_max)) ≤ 1 := by
      calc Real.exp (g y - (‖x_max - y‖ ^ 2 / 2 - f x_max))
        _ = ∫ _, Real.exp (g y - (‖x_max - y‖ ^ 2 / 2 - f x_max)) ∂P := by simp
        _ ≤ ∫ x, Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) ∂P :=
            integral_mono_ae (integrable_const _) hcol.1 (hP_ae.mono fun x hx ↦
              Real.exp_le_exp.2 (by have := isMaxOn_iff.1 hmax x hx; linarith))
        _ = 1 := hcol.2
    exact ⟨⟨x_min, hx_min, by linarith [Real.exp_le_exp.1 (Real.exp_zero.symm ▸ h1_le)],
        isMinOn_iff.1 hmin⟩,
      ⟨x_max, hx_max, by linarith [Real.exp_le_exp.1 (Real.exp_zero ▸ hle_1)],
        isMaxOn_iff.1 hmax⟩⟩
  · rw [hfK x, hfK x', hgK x, hgK x']
    simpa [add_sub_add_right_eq_sub, sub_sub_sub_cancel_right] using hlip0 x hx x' hx'
  · have hne : k ≠ 0 := by omega
    have hf_d : Analysis.euclideanPartialDeriv α f x =
        Analysis.euclideanPartialDeriv α (normalizedPotentialLeft 1 P Q) x := by
      rw [hf_eq]; exact euclidPartialDeriv_add_const hne K hf0_c x
    have hg_d : Analysis.euclideanPartialDeriv α g x =
        Analysis.euclideanPartialDeriv α (normalizedPotentialRight 1 P Q) x := by
      have hg_eq' : g = fun z ↦ normalizedPotentialRight 1 P Q z + (-K) :=
        funext fun z ↦ by rw [hgK z]; ring
      rw [hg_eq']; exact euclidPartialDeriv_add_const hne (-K) hg0_c x
    rw [hf_d, hg_d]
    obtain ⟨hb1, hb2⟩ := hder0 hk α hk le_rfl x hx
    have hD_nn : 0 ≤ Metric.diam Ω := Metric.diam_nonneg
    have hpow2 : (1 + Metric.diam Ω) ^ k ≤ (2 : ℝ) ^ k * (1 + Metric.diam Ω ^ k) := by
      by_cases h1 : Metric.diam Ω ≤ 1
      · exact (pow_le_pow_left₀ (by positivity) (by linarith) k).trans
          (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hD_nn k]))
      · push Not at h1
        exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + Metric.diam Ω ≤
            2 * Metric.diam Ω) k).trans
          ((mul_pow 2 (Metric.diam Ω) k).le.trans
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
    have hmul : C_k * (1 + Metric.diam Ω) ^ k ≤
        C_k * (2 : ℝ) ^ k * (1 + Metric.diam Ω ^ k) :=
      (mul_le_mul_of_nonneg_left hpow2 hC_pos.le).trans_eq (by ring)
    exact ⟨hb1.trans hmul, hb2.trans hmul⟩

/-- **Remark after Lemma 4.1** (`sinkhornFINAL.tex:533–535`): when $P, Q \in \mathcal{P}(\Omega)$ on
compact $\Omega \subset \mathbb{R}^d$, almost surely every empirical measure $P_n$ and $Q_m$ is also
supported on $\Omega$, so Lemma 4.1 applies uniformly to all empirical optimal potentials. -/
theorem empirical_compact_potential_regularity {d : ℕ} [NeZero d] (α : Fin d → ℕ) :
    ∃ C_dα : ℝ, 0 < C_dα ∧
      ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
        {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsCompact Ω →
      ∀ {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
        [IsProbabilityMeasure Q], P Ωᶜ = 0 → Q Ωᶜ = 0 →
      ∀ {X Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)},
      (∀ i, Measurable (X i)) → (∀ i, HasLaw (X i) P μ) →
      (∀ j, Measurable (Y j)) → (∀ j, HasLaw (Y j) Q μ) →
      ∀ᵐ ω ∂μ, ∀ n m : ℕ,
        let Pn := (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure _);
        let Qm := (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure _);
        Pn Ωᶜ = 0 ∧ Qm Ωᶜ = 0 ∧
        ∀ {f g : EuclideanSpace ℝ (Fin d) → ℝ}, IsOptimalPotentialPair 1 Pn Qm f g →
          (∀ x ∈ convexHull ℝ Ω, ∀ x' ∈ convexHull ℝ Ω,
            |f x - f x'| ≤ Metric.diam Ω * ‖x - x'‖ ∧
            |g x - g x'| ≤ Metric.diam Ω * ‖x - x'‖) ∧
          (1 ≤ ∑ i, α i → ∀ x ∈ convexHull ℝ Ω,
            |Analysis.euclideanPartialDeriv α f x| ≤ C_dα * (1 + Metric.diam Ω ^ (∑ i, α i)) ∧
            |Analysis.euclideanPartialDeriv α g x| ≤ C_dα * (1 + Metric.diam Ω ^ (∑ i, α i))) := by
  obtain ⟨C_dα, hC_pos, hreg⟩ := compact_potential_regularity (d := d) α
  refine ⟨C_dα, hC_pos, fun {Ω₀} _ {μ} _ {Ω} hΩ {P Q} _ _ hPΩ hQΩ {X Y}
    hX_m hX_law hY_m hY_law ↦ ?_⟩
  have hm_c : MeasurableSet Ωᶜ := hΩ.isClosed.measurableSet.compl
  have hX_ae : ∀ᵐ ω ∂μ, ∀ i : ℕ, X i ω ∈ Ω := by
    rw [ae_all_iff]; intro i; rw [ae_iff]
    change μ (X i ⁻¹' Ωᶜ) = 0
    rw [← Measure.map_apply (hX_m i) hm_c, (hX_law i).map_eq]; exact hPΩ
  have hY_ae : ∀ᵐ ω ∂μ, ∀ j : ℕ, Y j ω ∈ Ω := by
    rw [ae_all_iff]; intro j; rw [ae_iff]
    change μ (Y j ⁻¹' Ωᶜ) = 0
    rw [← Measure.map_apply (hY_m j) hm_c, (hY_law j).map_eq]; exact hQΩ
  filter_upwards [hX_ae, hY_ae] with ω hXω hYω n m
  have hPnΩ : (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure _) Ωᶜ = 0 := by
    rw [TauCeti.Probability.empiricalMeasure_apply hm_c]
    have hs0 : (∑ i ∈ Finset.range (n + 1),
        Ωᶜ.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (X i ω)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (by simp [hXω i]) _
    rw [hs0, mul_zero]
  have hQmΩ : (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure _) Ωᶜ = 0 := by
    rw [TauCeti.Probability.empiricalMeasure_apply hm_c]
    have hs0 : (∑ j ∈ Finset.range (m + 1),
        Ωᶜ.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (Y j ω)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (by simp [hYω j]) _
    rw [hs0, mul_zero]
  refine ⟨hPnΩ, hQmΩ, fun {f g} hfg ↦ ?_⟩
  obtain ⟨-, -, -, -, -, hlip, hder⟩ := hreg hΩ hPnΩ hQmΩ hfg
  exact ⟨hlip, hder⟩

/-- **Lemma 4.3** (, `sinkhornFINAL.tex:557–560`): under the
zero-mean normalization `\eqref{eq:expected0}`, optimal potentials $(f^*, g^*)$ for any probability
measures $P, Q \in \mathcal{P}(\Omega)$ on compact $\Omega \subset \mathbb{R}^d$ satisfy
$|f^*(x)| \le \frac{1}{2} D_\Omega^2$ and $|g^*(y)| \le \frac{1}{2} D_\Omega^2$ on
$\mathrm{conv}(\Omega)$ (hence on $\Omega$). -/
theorem zeroMean_potential_sup_le {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPΩ : P Ωᶜ = 0) (hQΩ : Q Ωᶜ = 0)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hfg : IsZeroMeanOptimalPotentialPair P Q f g) :
    (∀ x ∈ convexHull ℝ Ω, |f x| ≤ Metric.diam Ω ^ 2 / 2) ∧
    (∀ y ∈ convexHull ℝ Ω, |g y| ≤ Metric.diam Ω ^ 2 / 2) := by
  obtain ⟨_, _, hreg⟩ := compact_potential_regularity (d := d) 0
  obtain ⟨_, _, _, hf_osc, hg_osc, -, -⟩ := hreg hΩ hPΩ hQΩ hfg.1
  rcases hfg with ⟨hopt, hmean_g⟩
  rw [isOptimalPotentialPair_iff] at hopt
  have hsum_nn : 0 ≤ ∫ x, f x ∂P := by
    have hcost := (hopt.entropicTransportCost_toReal_eq one_ne_zero).2
    rw [hmean_g, add_zero] at hcost
    rw [← hcost]; exact ENNReal.toReal_nonneg
  have hP_ae : ∀ᵐ x ∂P, x ∈ Ω := by rwa [ae_iff]
  have hQ_ae : ∀ᵐ y ∂Q, y ∈ Ω := by rwa [ae_iff]
  have hdiam_c : ∀ u ∈ convexHull ℝ Ω, ∀ v ∈ convexHull ℝ Ω, ‖u - v‖ ≤ Metric.diam Ω := by
    have h1 : ∀ u ∈ convexHull ℝ Ω, ∀ y ∈ Ω, ‖u - y‖ ≤ Metric.diam Ω := fun u hu y hy ↦ by
      have hsub : Ω ⊆ Metric.closedBall y (Metric.diam Ω) := fun z hz ↦
        Metric.mem_closedBall.2 (Metric.dist_le_diam_of_mem hΩ.isBounded hz hy)
      simpa [Metric.mem_closedBall, dist_eq_norm] using
        convexHull_min hsub (convex_closedBall y (Metric.diam Ω)) hu
    intro u hu v hv
    have hsub2 : Ω ⊆ Metric.closedBall u (Metric.diam Ω) := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h1 u hu y hy
    have hv_b := convexHull_min hsub2 (convex_closedBall u (Metric.diam Ω)) hv
    rwa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hv_b
  have hg_upper : ∀ y ∈ convexHull ℝ Ω, g y ≤ Metric.diam Ω ^ 2 / 2 := fun y hy ↦ by
    have hsq_int : Integrable (fun x ↦ ‖x - y‖ ^ 2 / 2) P :=
      (integrable_const (Metric.diam Ω ^ 2 / 2)).mono'
        ((((continuous_id.sub continuous_const).norm.pow 2).div_const 2).aestronglyMeasurable)
        (hP_ae.mono fun x hx ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hdiam_c x (subset_convexHull ℝ Ω hx) y hy) 2)
            zero_le_two)
    let μ_y : ℝ := ∫ x, (f x + g y - ‖x - y‖ ^ 2 / 2) ∂P
    have hfg_int_x : Integrable (fun x ↦ f x + g y) P := hopt.2.2.1.add (integrable_const (g y))
    have hlin_int : Integrable (fun x ↦ f x + g y - ‖x - y‖ ^ 2 / 2) P := hfg_int_x.sub hsq_int
    have hcol := hopt.2.2.2.2.2 y
    simp only [NNReal.coe_one, div_one] at hcol
    have h1_le : (1 : ℝ) ≤ Real.exp (-μ_y) := by
      have hpt : ∀ x, 1 + ((f x + g y - ‖x - y‖ ^ 2 / 2) - μ_y) ≤
          Real.exp (-μ_y) * Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) := fun x ↦ by
        rw [← Real.exp_add, show -μ_y + (f x + g y - ‖x - y‖ ^ 2 / 2) =
          (f x + g y - ‖x - y‖ ^ 2 / 2) - μ_y by ring]
        linarith [Real.add_one_le_exp ((f x + g y - ‖x - y‖ ^ 2 / 2) - μ_y)]
      have hlhs : ∫ x, (1 + ((f x + g y - ‖x - y‖ ^ 2 / 2) - μ_y)) ∂P = 1 := by
        have hsub_int : Integrable (fun x ↦ (f x + g y - ‖x - y‖ ^ 2 / 2) - μ_y) P :=
          hlin_int.sub (integrable_const μ_y)
        rw [integral_add (integrable_const 1) hsub_int,
          integral_sub hlin_int (integrable_const μ_y), integral_const, integral_const]
        have h1 : P.real univ = 1 := by simp
        rw [smul_eq_mul, smul_eq_mul, h1, one_mul, one_mul]; dsimp only [μ_y]; ring
      calc (1 : ℝ) = ∫ x, (1 + ((f x + g y - ‖x - y‖ ^ 2 / 2) - μ_y)) ∂P := hlhs.symm
        _ ≤ ∫ x, Real.exp (-μ_y) * Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) ∂P :=
            integral_mono ((integrable_const 1).add (hlin_int.sub (integrable_const μ_y)))
              (hcol.1.const_mul _) hpt
        _ = Real.exp (-μ_y) := by rw [integral_const_mul, hcol.2, mul_one]
    have hμ_le0 : μ_y ≤ 0 := by linarith [Real.exp_le_exp.1 (Real.exp_zero.symm ▸ h1_le)]
    have hμ_exp : μ_y = ∫ x, f x ∂P + g y - ∫ x, ‖x - y‖ ^ 2 / 2 ∂P := by
      dsimp only [μ_y]
      rw [integral_sub hfg_int_x hsq_int, integral_add hopt.2.2.1 (integrable_const (g y)),
        integral_const]
      have h1 : P.real univ = 1 := by simp
      rw [smul_eq_mul, h1, one_mul]
    have hsq_le : ∫ x, ‖x - y‖ ^ 2 / 2 ∂P ≤ Metric.diam Ω ^ 2 / 2 :=
      (integral_mono_ae hsq_int (integrable_const _) (hP_ae.mono fun x hx ↦
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hdiam_c x (subset_convexHull ℝ Ω hx) y hy) 2)
          zero_le_two)).trans_eq (by simp)
    linarith
  have hf_upper : ∀ x ∈ convexHull ℝ Ω, f x ≤ Metric.diam Ω ^ 2 / 2 := fun x hx ↦ by
    have hsq_int : Integrable (fun y ↦ ‖x - y‖ ^ 2 / 2) Q :=
      (integrable_const (Metric.diam Ω ^ 2 / 2)).mono'
        ((((continuous_const.sub continuous_id).norm.pow 2).div_const 2).aestronglyMeasurable)
        (hQ_ae.mono fun y hy ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hdiam_c x hx y (subset_convexHull ℝ Ω hy)) 2)
            zero_le_two)
    let ν_x : ℝ := ∫ y, (f x + g y - ‖x - y‖ ^ 2 / 2) ∂Q
    have hfg_int_y : Integrable (fun y ↦ f x + g y) Q := (integrable_const (f x)).add hopt.2.2.2.1
    have hlin_int : Integrable (fun y ↦ f x + g y - ‖x - y‖ ^ 2 / 2) Q := hfg_int_y.sub hsq_int
    have hrow := hopt.2.2.2.2.1 x
    simp only [NNReal.coe_one, div_one] at hrow
    have h1_le : (1 : ℝ) ≤ Real.exp (-ν_x) := by
      have hpt : ∀ y, 1 + ((f x + g y - ‖x - y‖ ^ 2 / 2) - ν_x) ≤
          Real.exp (-ν_x) * Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) := fun y ↦ by
        rw [← Real.exp_add, show -ν_x + (f x + g y - ‖x - y‖ ^ 2 / 2) =
          (f x + g y - ‖x - y‖ ^ 2 / 2) - ν_x by ring]
        linarith [Real.add_one_le_exp ((f x + g y - ‖x - y‖ ^ 2 / 2) - ν_x)]
      have hlhs : ∫ y, (1 + ((f x + g y - ‖x - y‖ ^ 2 / 2) - ν_x)) ∂Q = 1 := by
        have hsub_int : Integrable (fun y ↦ (f x + g y - ‖x - y‖ ^ 2 / 2) - ν_x) Q :=
          hlin_int.sub (integrable_const ν_x)
        rw [integral_add (integrable_const 1) hsub_int,
          integral_sub hlin_int (integrable_const ν_x), integral_const, integral_const]
        have h1 : Q.real univ = 1 := by simp
        rw [smul_eq_mul, smul_eq_mul, h1, one_mul, one_mul]; dsimp only [ν_x]; ring
      calc (1 : ℝ) = ∫ y, (1 + ((f x + g y - ‖x - y‖ ^ 2 / 2) - ν_x)) ∂Q := hlhs.symm
        _ ≤ ∫ y, Real.exp (-ν_x) * Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2) ∂Q :=
            integral_mono ((integrable_const 1).add (hlin_int.sub (integrable_const ν_x)))
              (hrow.1.const_mul _) hpt
        _ = Real.exp (-ν_x) := by rw [integral_const_mul, hrow.2, mul_one]
    have hν_le0 : ν_x ≤ 0 := by linarith [Real.exp_le_exp.1 (Real.exp_zero.symm ▸ h1_le)]
    have hν_exp : ν_x = f x + ∫ y, g y ∂Q - ∫ y, ‖x - y‖ ^ 2 / 2 ∂Q := by
      dsimp only [ν_x]
      rw [integral_sub hfg_int_y hsq_int, integral_add (integrable_const (f x)) hopt.2.2.2.1,
        integral_const]
      have h1 : Q.real univ = 1 := by simp
      rw [smul_eq_mul, h1, one_mul]
    have hsq_le : ∫ y, ‖x - y‖ ^ 2 / 2 ∂Q ≤ Metric.diam Ω ^ 2 / 2 :=
      (integral_mono_ae hsq_int (integrable_const _) (hQ_ae.mono fun y hy ↦
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hdiam_c x hx y (subset_convexHull ℝ Ω hy)) 2)
          zero_le_two)).trans_eq (by simp)
    linarith
  refine ⟨fun x hx ↦ abs_le.2 ⟨?_, hf_upper x hx⟩, fun y hy ↦ abs_le.2 ⟨?_, hg_upper y hy⟩⟩
  · obtain ⟨⟨y_min, hy_min, hmin_le, -⟩, -⟩ := hf_osc x
    have hg_le := hg_upper y_min (subset_convexHull ℝ Ω hy_min)
    linarith [sq_nonneg ‖x - y_min‖]
  · obtain ⟨⟨x_min, hx_min, hmin_le, -⟩, -⟩ := hg_osc y
    have hf_le := hf_upper x_min (subset_convexHull ℝ Ω hx_min)
    linarith [sq_nonneg ‖x_min - y‖]

/-- Uniform sum bound `\eqref{boundH}` (`sinkhornFINAL.tex:591–594`): under `\eqref{eq:expected0}`,
$|f^*(x) + g^*(y)| \le D_\Omega^2$ for all $x, y \in \mathrm{conv}(\Omega)$. -/
theorem zeroMean_sum_sup_le {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsCompact Ω)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPΩ : P Ωᶜ = 0) (hQΩ : Q Ωᶜ = 0)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hfg : IsZeroMeanOptimalPotentialPair P Q f g)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ convexHull ℝ Ω) (hy : y ∈ convexHull ℝ Ω) :
    |f x + g y| ≤ Metric.diam Ω ^ 2 := by
  obtain ⟨hf_b, hg_b⟩ := zeroMean_potential_sup_le hΩ hPΩ hQΩ hfg
  linarith [abs_add_le (f x) (g y), hf_b x hx, hg_b y hy]

/-- Euclidean multi-index monomial $x^\beta = \prod_{i=1}^d x_i^{\beta_i}$
(`sinkhornFINAL.tex:521`). -/
@[expose] def multiIndexMonomial {d : ℕ} (β : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i : Fin d, (x i) ^ (β i)

theorem multiIndexMonomial_def {d : ℕ} (β : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    multiIndexMonomial β x = ∏ i : Fin d, (x i) ^ (β i) := rfl

/-- Canonical representation of `multiIndexMonomial β` as a product over `multiIndexTuple β`. -/
theorem multiIndexMonomial_eq_prod_tuple {d : ℕ} (β : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    multiIndexMonomial β x = ∏ r : Fin (∑ i, β i), x (Analysis.multiIndexTuple β r) := by
  let e := (Fintype.equivFinOfCardEq
    (by simp : Fintype.card (Σ i : Fin d, Fin (β i)) = ∑ i, β i)).symm
  have h1 : (∏ r : Fin (∑ i, β i), x (Analysis.multiIndexTuple β r)) =
      ∏ p : (Σ i : Fin d, Fin (β i)), x p.1 :=
    Fintype.prod_equiv e _ _ fun _ ↦ rfl
  rw [h1, multiIndexMonomial_def, ← Finset.univ_sigma_univ, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

private lemma norm_iteratedFDeriv_prod_proj_le {d : ℕ} :
    ∀ (B : ℕ) (idx : Fin B → Fin d) (k : ℕ) {R : ℝ}, 0 ≤ R →
      ∀ {x : EuclideanSpace ℝ (Fin d)}, ‖x‖ ≤ R →
      let F : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ∏ r : Fin B, z (idx r);
      ContDiff ℝ (⊤ : ℕ∞) F ∧
      (B < k → ‖iteratedFDeriv ℝ k F x‖ = 0) ∧
      (k ≤ B → ‖iteratedFDeriv ℝ k F x‖ ≤ (B.factorial : ℝ) * R ^ (B - k))
  | 0, _, k, _, _, x, _ => by
    refine ⟨?_, fun hk ↦ ?_, fun hk ↦ ?_⟩
    · simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact contDiff_const
    · simp only [Finset.univ_eq_empty, Finset.prod_empty]
      rw [congr_fun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.ne_of_gt hk) (1 : ℝ)) x,
        Pi.zero_apply, norm_zero]
    · have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0; simp
  | B + 1, idx, k, R, hR, x, hx => by
    let E := EuclideanSpace ℝ (Fin d)
    let e₀ : E := EuclideanSpace.single (idx 0) 1
    let L₀ : E →L[ℝ] ℝ := innerSL ℝ e₀
    let G : E → ℝ := fun z ↦ ∏ r : Fin B, z (idx r.succ)
    obtain ⟨hG_c, hG_gt, hG_le⟩ := norm_iteratedFDeriv_prod_proj_le B (fun r ↦ idx r.succ) k hR hx
    have hL₀_apply : ∀ z : E, L₀ z = z (idx 0) := fun z ↦ by
      dsimp only [L₀, e₀]
      rw [innerSL_apply_apply, PiLp.inner_apply, Finset.sum_eq_single (idx 0)]
      · simp [EuclideanSpace.single]
      · intro j _ hj; simp [EuclideanSpace.single, hj]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hF_eq : (fun z : E ↦ ∏ r : Fin (B + 1), z (idx r)) = fun z ↦ L₀ z * G z := by
      ext z; rw [hL₀_apply]; exact Fin.prod_univ_succ fun r ↦ z (idx r)
    have hL₀_norm : ‖L₀‖ ≤ 1 :=
      L₀.opNorm_le_bound zero_le_one fun v ↦ by
        rw [Real.norm_eq_abs, hL₀_apply, one_mul]; exact PiLp.norm_apply_le v (idx 0)
    have hL₀_0 : ‖iteratedFDeriv ℝ 0 L₀ x‖ ≤ R := by
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hL₀_apply]
      exact (PiLp.norm_apply_le x (idx 0)).trans hx
    have hL₀_1 : ‖iteratedFDeriv ℝ 1 L₀ x‖ ≤ 1 := by
      rw [norm_iteratedFDeriv_one, L₀.fderiv]; exact hL₀_norm
    have hL₀_ge2 : ∀ m : ℕ, 2 ≤ m → ‖iteratedFDeriv ℝ m L₀ x‖ = 0 := fun m hm ↦ by
      obtain ⟨q, rfl⟩ : ∃ q, m = q + 2 := ⟨m - 2, by omega⟩
      rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (L₀ : E → ℝ) = fun _ ↦ L₀ from
        funext fun _ ↦ L₀.fderiv, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero q),
        Pi.zero_apply, norm_zero]
    have hleib := norm_iteratedFDeriv_mul_le L₀.contDiff hG_c x (n := k)
      (WithTop.coe_le_coe.2 le_top)
    rw [← hF_eq] at hleib
    refine ⟨by rw [hF_eq]; exact L₀.contDiff.mul hG_c, fun hlt ↦ ?_, fun hle ↦ ?_⟩
    · refine le_antisymm (hleib.trans (Finset.sum_eq_zero fun i _ ↦ ?_).le) (norm_nonneg _)
      rcases i with _ | _ | i
      · rw [Nat.sub_zero, hG_gt (by omega), mul_zero]
      · obtain ⟨_, hG_gt1, _⟩ := norm_iteratedFDeriv_prod_proj_le B (fun r ↦ idx r.succ)
          (k - 1) hR hx
        rw [hG_gt1 (by omega), mul_zero]
      · rw [hL₀_ge2 (i + 2) (by omega), mul_zero, zero_mul]
    · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [hF_eq, norm_iteratedFDeriv_zero, Nat.sub_zero]
        have hG0 := hG_le (Nat.zero_le B)
        rw [norm_iteratedFDeriv_zero, Nat.sub_zero] at hG0
        have hL0 : ‖L₀ x‖ ≤ R := by simpa [norm_iteratedFDeriv_zero] using hL₀_0
        have hfac : (B.factorial : ℝ) ≤ ((B + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (Nat.le_succ B)
        calc ‖L₀ x * G x‖
          _ = ‖L₀ x‖ * ‖G x‖ := norm_mul _ _
          _ ≤ R * ((B.factorial : ℝ) * R ^ B) := mul_le_mul hL0 hG0 (norm_nonneg _) hR
          _ = (B.factorial : ℝ) * R ^ (B + 1) := by rw [pow_succ]; ring
          _ ≤ ((B + 1).factorial : ℝ) * R ^ (B + 1) :=
              mul_le_mul_of_nonneg_right hfac (pow_nonneg hR _)
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        obtain ⟨_, _, hG_le_m⟩ := norm_iteratedFDeriv_prod_proj_le B (fun r ↦ idx r.succ) m hR hx
        have hsum_split : (∑ i ∈ Finset.range (m + 2),
            ((m + 1).choose i : ℝ) * ‖iteratedFDeriv ℝ i L₀ x‖ *
              ‖iteratedFDeriv ℝ (m + 1 - i) G x‖) =
            ‖iteratedFDeriv ℝ 0 L₀ x‖ * ‖iteratedFDeriv ℝ (m + 1) G x‖ +
              ((m + 1 : ℕ) : ℝ) * ‖iteratedFDeriv ℝ 1 L₀ x‖ * ‖iteratedFDeriv ℝ m G x‖ := by
          rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ' _ m]
          have htail0 : (∑ j ∈ Finset.range m,
              ((m + 1).choose (j + 2) : ℝ) * ‖iteratedFDeriv ℝ (j + 2) L₀ x‖ *
                ‖iteratedFDeriv ℝ (m + 1 - (j + 2)) G x‖) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by rw [hL₀_ge2 (j + 2) (by omega), mul_zero, zero_mul]
          rw [htail0, zero_add]
          simp
          ring
        refine hleib.trans (hsum_split.le.trans ?_)
        have ht1 : ((m + 1 : ℕ) : ℝ) * ‖iteratedFDeriv ℝ 1 L₀ x‖ * ‖iteratedFDeriv ℝ m G x‖ ≤
            ((m + 1 : ℕ) : ℝ) * ((B.factorial : ℝ) * R ^ (B - m)) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul hL₀_1 (hG_le_m (by omega)) (norm_nonneg _) zero_le_one).trans_eq
              (one_mul _)) (Nat.cast_nonneg _)
        have hsub_eq : B + 1 - (m + 1) = B - m := Nat.succ_sub_succ B m
        rw [hsub_eq]
        rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hle) with rfl | hmB
        · rw [hG_gt (Nat.lt_succ_self m), mul_zero, zero_add]
          simpa [Nat.sub_self, pow_zero, mul_one, Nat.factorial_succ] using ht1
        · have ht0 : ‖iteratedFDeriv ℝ 0 L₀ x‖ * ‖iteratedFDeriv ℝ (m + 1) G x‖ ≤
              (B.factorial : ℝ) * R ^ (B - m) := by
            calc ‖iteratedFDeriv ℝ 0 L₀ x‖ * ‖iteratedFDeriv ℝ (m + 1) G x‖
              _ ≤ R * ((B.factorial : ℝ) * R ^ (B - (m + 1))) :=
                  mul_le_mul hL₀_0 (hG_le hmB) (norm_nonneg _) hR
              _ = (B.factorial : ℝ) * (R * R ^ (B - (m + 1))) := by ring
              _ = (B.factorial : ℝ) * R ^ (B - m) := by
                  rw [← pow_succ', show B - (m + 1) + 1 = B - m by omega]
          have hm1_le : 1 + ((m + 1 : ℕ) : ℝ) ≤ ((B + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 1 + (m + 1) ≤ B + 1)
          calc ‖iteratedFDeriv ℝ 0 L₀ x‖ * ‖iteratedFDeriv ℝ (m + 1) G x‖ +
                ((m + 1 : ℕ) : ℝ) * ‖iteratedFDeriv ℝ 1 L₀ x‖ * ‖iteratedFDeriv ℝ m G x‖
            _ ≤ (1 + ((m + 1 : ℕ) : ℝ)) * ((B.factorial : ℝ) * R ^ (B - m)) := by linarith
            _ ≤ ((B + 1 : ℕ) : ℝ) * ((B.factorial : ℝ) * R ^ (B - m)) :=
                mul_le_mul_of_nonneg_right hm1_le (by positivity)
            _ = ((B + 1).factorial : ℝ) * R ^ (B - m) := by
                rw [Nat.factorial_succ]; push_cast; ring

private lemma norm_iteratedFDeriv_multiIndexMonomial_le {d : ℕ} (β : Fin d → ℕ) (k : ℕ)
    {R : ℝ} (hR : 0 ≤ R) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    ContDiff ℝ (⊤ : ℕ∞) (multiIndexMonomial β) ∧
    (∑ i, β i < k → ‖iteratedFDeriv ℝ k (multiIndexMonomial β) x‖ = 0) ∧
    (k ≤ ∑ i, β i → ‖iteratedFDeriv ℝ k (multiIndexMonomial β) x‖ ≤
      ((∑ i, β i).factorial : ℝ) * R ^ ((∑ i, β i) - k)) := by
  have heq : multiIndexMonomial β = fun z ↦ ∏ r : Fin (∑ i, β i),
      z (Analysis.multiIndexTuple β r) :=
    funext (multiIndexMonomial_eq_prod_tuple β)
  rw [heq]
  exact norm_iteratedFDeriv_prod_proj_le (∑ i, β i) (Analysis.multiIndexTuple β) k hR hx

/-- **Lemma 4.2** (, `sinkhornFINAL.tex:538–540`) for general multi-index
$\beta$: under the standing Section 4 hypotheses ($0 \in \Omega$, compact $\Omega \subset
\mathbb{R}^d$, $P, Q \in \mathcal{P}(\Omega)$, and `\eqref{eq:expected0}`), for every $y \in
\mathrm{conv}(\Omega)$,
$\|x \mapsto x^\beta e^{f^*(x) + g^*(y) - \|x - y\|^2 / 2}\|_{\mathcal{C}^s(\Omega)}
\le c_{d, s, \beta} e^{D_\Omega^2} (1 + D_\Omega^{s + |\beta|})$. -/
theorem gibbsMonomial_smoothNormOn_le {d : ℕ} [NeZero d] (s : ℕ) (β : Fin d → ℕ) :
    ∃ c_dsβ : ℝ, 0 < c_dsβ ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsCompact Ω → (0 : EuclideanSpace ℝ (Fin d)) ∈ Ω →
      ∀ {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
        [IsProbabilityMeasure Q], P Ωᶜ = 0 → Q Ωᶜ = 0 →
      ∀ {f g : EuclideanSpace ℝ (Fin d) → ℝ}, IsZeroMeanOptimalPotentialPair P Q f g →
      ∀ y ∈ convexHull ℝ Ω,
        holderSmoothNorm s Ω
          (fun x ↦ multiIndexMonomial β x * Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2)) ≤
          c_dsβ * Real.exp (Metric.diam Ω ^ 2) *
            (1 + Metric.diam Ω ^ (s + ∑ i, β i)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let B := ∑ i, β i
  choose C_ord hC_ord_pos hosc_ord using fun j : ℕ ↦
    IsNormalizedSchroedingerPair.oscillation_and_deriv_bounds_of_compact (d := d) j
  let C_max : ℝ := 1 + ∑ j ∈ Finset.Icc 1 s, C_ord j
  have hC_max_pos : 1 ≤ C_max :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ (hC_ord_pos j).le)
  let M_ψ : ℝ := (d : ℝ) ^ s * C_max + 2
  have hM_ψ_ge1 : 1 ≤ M_ψ := by
    dsimp only [M_ψ]
    linarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg d) s) (zero_le_one.trans hC_max_pos)]
  let M_exp : ℝ := (s.factorial : ℝ) * M_ψ ^ s
  let M_mon : ℝ := (B.factorial : ℝ) + 1
  let N_tot : ℝ := ∑ k ∈ Finset.range (s + 1),
    (((Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
      (fun α : Fin d → ℕ ↦ ∑ i, α i = k)).card : ℝ)
  let K_term : ℝ := (2 : ℝ) ^ s * M_mon * M_exp * (2 : ℝ) ^ (s + B)
  refine ⟨(1 + N_tot) * K_term + 1, by
    have : 0 ≤ N_tot := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have : 0 < M_exp := by dsimp only [M_exp]; positivity
    have : 0 < M_mon := by dsimp only [M_mon]; positivity
    have : 0 < K_term := by dsimp only [K_term]; positivity
    positivity, fun {Ω} hΩ h0Ω {P Q} _ _ hPΩ hQΩ {f g} hfg y hy ↦ ?_⟩
  let D := Metric.diam Ω
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  have h1D_pos : 0 < 1 + D := by linarith
  have hΩ_ne : Ω.Nonempty := ⟨0, h0Ω⟩
  obtain ⟨σP, hP_sub⟩ := isEuclideanSubgaussian_of_compact_support hΩ hPΩ
  obtain ⟨σQ, hQ_sub⟩ := isEuclideanSubgaussian_of_compact_support hΩ hQΩ
  obtain ⟨hf0_c, hg0_c, hfg0⟩ := normalizedPotentialPair_spec one_ne_zero hP_sub hQ_sub
  obtain ⟨K, hfK, hgK⟩ := eq_add_const_of_isOptimalPotentialPair one_ne_zero
    ((isNormalizedOptimalPotentialPair_iff_integral_eq one_ne_zero).1 hfg0).1 hfg.1
  have hf_eq : f = fun x ↦ normalizedPotentialLeft 1 P Q x + K := funext hfK
  have hf_c : ContDiff ℝ (⊤ : ℕ∞) f := by rw [hf_eq]; exact hf0_c.add contDiff_const
  have hdiam_c : ∀ u ∈ convexHull ℝ Ω, ∀ v ∈ convexHull ℝ Ω, ‖u - v‖ ≤ D := by
    have h1 : ∀ u ∈ convexHull ℝ Ω, ∀ z ∈ Ω, ‖u - z‖ ≤ D := fun u hu z hz ↦ by
      have hsub : Ω ⊆ Metric.closedBall z D := fun w hw ↦
        Metric.mem_closedBall.2 (Metric.dist_le_diam_of_mem hΩ.isBounded hw hz)
      simpa [Metric.mem_closedBall, dist_eq_norm] using
        convexHull_min hsub (convex_closedBall z D) hu
    intro u hu v hv
    have hsub2 : Ω ⊆ Metric.closedBall u D := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h1 u hu z hz
    have hv_b := convexHull_min hsub2 (convex_closedBall u D) hv
    rwa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hv_b
  have hx_norm : ∀ x ∈ Ω, ‖x‖ ≤ D := fun x hx ↦ by
    simpa using hdiam_c x (subset_convexHull ℝ Ω hx) 0 (subset_convexHull ℝ Ω h0Ω)
  let ψ : E → ℝ := fun x ↦ f x + g y - ‖x - y‖ ^ 2 / 2
  have hψ_c : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    (hf_c.add contDiff_const).sub
      (((contDiff_norm_sq ℝ).div_const 2).comp (contDiff_id.sub contDiff_const))
  have hψ_exp_le : ∀ x ∈ Ω, Real.exp (ψ x) ≤ Real.exp (D ^ 2) := fun x hx ↦
    Real.exp_le_exp.2 <| by
      have hsum := zeroMean_sum_sup_le hΩ hPΩ hQΩ hfg (subset_convexHull ℝ Ω hx) hy
      dsimp only [ψ, D]; linarith [(abs_le.1 hsum).2, sq_nonneg ‖x - y‖]
  have hψ_der : ∀ x ∈ Ω, ∀ j : ℕ, 1 ≤ j → j ≤ s →
      ‖iteratedFDeriv ℝ j ψ x‖ ≤ (M_ψ * (1 + D)) ^ j := fun x hx j hj1 hjs ↦ by
    obtain ⟨-, -, -, -, hder_j⟩ := hosc_ord j hΩ hΩ_ne hPΩ hQΩ
      ((isNormalizedOptimalPotentialPair_iff _ _ _ _ _).1 hfg0)
    have hCj_pos : 0 < C_ord j := hC_ord_pos j
    have hf_j : ‖iteratedFDeriv ℝ j f x‖ ≤ (d : ℝ) ^ j * (C_ord j * (1 + D) ^ j) := by
      refine Analysis.norm_iteratedFDeriv_le_mul_sup_euclideanPartialDeriv
        (mul_nonneg hCj_pos.le (pow_nonneg h1D_pos.le j))
        (hf_c.of_le (WithTop.coe_le_coe.2 le_top)) fun γ hγ ↦ ?_
      have hf_γ : Analysis.euclideanPartialDeriv γ f x =
          Analysis.euclideanPartialDeriv γ (normalizedPotentialLeft 1 P Q) x := by
        rw [hf_eq]; exact euclidPartialDeriv_add_const (by omega) K hf0_c x
      rw [hf_γ]
      exact (hder_j hj1 γ (by omega) (by omega) x (subset_convexHull ℝ Ω hx)).1
    let q_y : E → ℝ := fun z ↦ ‖z - y‖ ^ 2 / 2
    have hq_c : ContDiff ℝ (⊤ : ℕ∞) q_y :=
      ((contDiff_norm_sq ℝ).div_const 2).comp (contDiff_id.sub contDiff_const)
    have hq_j : ‖iteratedFDeriv ℝ j q_y x‖ ≤ (1 + D) ^ j := by
      have hxy : ‖x - y‖ ≤ D := hdiam_c x (subset_convexHull ℝ Ω hx) y hy
      let q₀ : E → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
      have hfderiv_q₀ : fderiv ℝ q₀ = fun z : E ↦ innerSL ℝ z := by
        ext z v
        have hq0_eq : q₀ = fun w : E ↦ (2⁻¹ : ℝ) * ‖w‖ ^ 2 := by ext w; dsimp only [q₀]; ring
        have hd : HasFDerivAt q₀ ((2⁻¹ : ℝ) • (2 • innerSL ℝ z)) z := by
          rw [hq0_eq]; exact (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (2⁻¹ : ℝ)
        rw [hd.fderiv]; simp
      have hfderiv2_q₀ : fderiv ℝ (fderiv ℝ q₀) = fun _ : E ↦ innerSL ℝ (E := E) := by
        ext z v w; rw [hfderiv_q₀, (innerSL ℝ (E := E)).hasFDerivAt.fderiv]
      have hsh : iteratedFDeriv ℝ j q_y x = iteratedFDeriv ℝ j q₀ (x - y) :=
        iteratedFDeriv_comp_sub (f := q₀) j y x
      rw [hsh]
      refine ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg h1D_pos.le j) fun w ↦ ?_
      match j with
      | 0 => omega
      | 1 =>
        rw [iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := 0) (f := q₀) (x := x - y) w,
          iteratedFDeriv_zero_apply, hfderiv_q₀]
        simp only [Fin.last, innerSL_apply_apply, Real.norm_eq_abs, Fin.prod_univ_one, pow_one]
        exact (abs_real_inner_le_norm (x - y) (w 0)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      | 2 =>
        have hval : iteratedFDeriv ℝ 2 q₀ (x - y) w = ⟪w 0, w 1⟫ := by
          rw [iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := 1) (f := q₀) (x := x - y) w,
            iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := 0) (f := fderiv ℝ q₀) (x := x - y)
              (Fin.init w),
            iteratedFDeriv_zero_apply, hfderiv2_q₀]
          simp only [Fin.init, Fin.last]; rfl
        rw [hval, Real.norm_eq_abs, Fin.prod_univ_two]
        exact (abs_real_inner_le_norm (w 0) (w 1)).trans (le_mul_of_one_le_left
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (one_le_pow₀ (by linarith)))
      | m + 3 =>
        have hconst : iteratedFDeriv ℝ (m + 1) (fderiv ℝ (fderiv ℝ q₀)) (x - y) = 0 := by
          rw [hfderiv2_q₀]
          exact congr_fun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.succ_ne_zero m)
            (innerSL ℝ (E := E))) (x - y)
        have hval : iteratedFDeriv ℝ (m + 3) q₀ (x - y) w = 0 := by
          rw [iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := m + 2) (f := q₀) (x := x - y) w,
            iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (n := m + 1) (f := fderiv ℝ q₀) (x := x - y)
              (Fin.init w), hconst]; rfl
        rw [hval, norm_zero]
        exact mul_nonneg (pow_nonneg h1D_pos.le _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    have hψ_j_eq : iteratedFDeriv ℝ j ψ x =
        iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j q_y x := by
      have hfg_eq : iteratedFDeriv ℝ j (fun z ↦ f z + g y) x = iteratedFDeriv ℝ j f x := by
        change iteratedFDeriv ℝ j (f + fun _ ↦ g y) x = _
        ext w
        rw [iteratedFDeriv_add_apply (hf_c.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
            (contDiffAt_const (c := g y)),
          congr_fun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (by omega) (g y)) x]
        simp
      change iteratedFDeriv ℝ j ((fun z ↦ f z + g y) - q_y) x = _
      ext w
      rw [iteratedFDeriv_sub_apply
          ((hf_c.add contDiff_const).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
          (hq_c.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
        hfg_eq, sub_apply]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le (n := d)
    have hdj : (d : ℝ) ^ j ≤ (d : ℝ) ^ s := pow_le_pow_right₀ hd1 hjs
    have hCj : C_ord j ≤ C_max := by
      dsimp only [C_max]
      have hmem : j ∈ Finset.Icc 1 s := Finset.mem_Icc.2 ⟨hj1, hjs⟩
      linarith [Finset.single_le_sum (fun m _ ↦ (hC_ord_pos m).le) hmem]
    have hsum_le : ‖iteratedFDeriv ℝ j ψ x‖ ≤ M_ψ * (1 + D) ^ j := by
      rw [hψ_j_eq]
      refine (norm_sub_le _ _).trans ?_
      have hf_j' : ‖iteratedFDeriv ℝ j f x‖ ≤ (d : ℝ) ^ s * C_max * (1 + D) ^ j :=
        hf_j.trans ((mul_le_mul hdj (mul_le_mul_of_nonneg_right hCj (pow_nonneg h1D_pos.le j))
          (mul_nonneg hCj_pos.le (pow_nonneg h1D_pos.le j)) (by positivity)).trans_eq (by ring))
      dsimp only [M_ψ]
      linarith [pow_nonneg h1D_pos.le j]
    rw [mul_pow]
    exact hsum_le.trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ hM_ψ_ge1 (by omega)) (pow_nonneg h1D_pos.le j))
  -- Faà di Bruno on `Real.exp ∘ ψ`
  have hexp_der : ∀ x ∈ Ω, ∀ m : ℕ, m ≤ s →
      ‖iteratedFDeriv ℝ m (fun z ↦ Real.exp (ψ z)) x‖ ≤
        M_exp * Real.exp (D ^ 2) * (1 + D) ^ m := fun x hx m hms ↦ by
    have hexp_m : ∀ r : ℕ, ‖iteratedFDeriv ℝ r Real.exp (ψ x)‖ ≤ Real.exp (D ^ 2) := fun r ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate]
      have hit : deriv^[r] Real.exp = Real.exp := by
        induction r with
        | zero => rfl | succ r ih => rw [Function.iterate_succ_apply', ih, Real.deriv_exp]
      rw [hit, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hψ_exp_le x hx
    have hcomp := norm_iteratedFDeriv_comp_le Real.contDiff_exp hψ_c
      (WithTop.coe_le_coe.2 le_top) (x := x) (n := m)
      (fun r _ ↦ hexp_m r) (fun j hj1 hjm ↦ hψ_der x hx j hj1 (hjm.trans hms))
    change ‖iteratedFDeriv ℝ m (Real.exp ∘ ψ) x‖ ≤ _
    refine hcomp.trans ?_
    rw [mul_pow]
    have hm_fac : (m.factorial : ℝ) ≤ s.factorial := by exact_mod_cast Nat.factorial_le hms
    have hM_pow : M_ψ ^ m ≤ M_ψ ^ s := pow_le_pow_right₀ hM_ψ_ge1 hms
    calc (m.factorial : ℝ) * Real.exp (D ^ 2) * (M_ψ ^ m * (1 + D) ^ m)
      _ = ((m.factorial : ℝ) * M_ψ ^ m) * Real.exp (D ^ 2) * (1 + D) ^ m := by ring
      _ ≤ ((s.factorial : ℝ) * M_ψ ^ s) * Real.exp (D ^ 2) * (1 + D) ^ m :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul hm_fac hM_pow (by positivity) (by positivity))
              (Real.exp_nonneg _)) (pow_nonneg h1D_pos.le m)
      _ = M_exp * Real.exp (D ^ 2) * (1 + D) ^ m := rfl
  -- Leibniz rule on `(multiIndexMonomial β) * (Real.exp ∘ ψ)`
  have hmon_c : ContDiff ℝ (⊤ : ℕ∞) (multiIndexMonomial β) :=
    (norm_iteratedFDeriv_multiIndexMonomial_le β 0 zero_le_one (x := 0) (by simp)).1
  have hpt_α : ∀ (k : ℕ), k ≤ s → ∀ (α : Fin d → ℕ), ∑ i, α i = k → ∀ x ∈ Ω,
      |Analysis.euclideanPartialDeriv α (fun z ↦ multiIndexMonomial β z * Real.exp (ψ z)) x| ≤
        K_term * Real.exp (D ^ 2) * (1 + D ^ (s + B)) := fun k hks α hαk x hx ↦ by
    have h1 := Analysis.abs_euclideanPartialDeriv_le_norm_iteratedFDeriv α
      (fun z ↦ multiIndexMonomial β z * Real.exp (ψ z)) x
    rw [hαk] at h1
    have hleib := norm_iteratedFDeriv_mul_le hmon_c (Real.contDiff_exp.comp hψ_c) x
      (n := k) (WithTop.coe_le_coe.2 le_top)
    have hterm_i : ∀ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (multiIndexMonomial β) x‖ *
          ‖iteratedFDeriv ℝ (k - i) (fun z ↦ Real.exp (ψ z)) x‖ ≤
          (k.choose i : ℝ) * (M_mon * M_exp * Real.exp (D ^ 2) * (1 + D) ^ (s + B)) :=
      fun i hi ↦ by
        have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        obtain ⟨-, hgt, hle⟩ := norm_iteratedFDeriv_multiIndexMonomial_le β i hD_nn (hx_norm x hx)
        by_cases hiB : B < i
        · rw [hgt hiB, mul_zero, zero_mul]
          have hm_pos : 0 < M_mon := by dsimp only [M_mon]; positivity
          have he_pos : 0 < M_exp := by dsimp only [M_exp]; positivity
          exact mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (mul_nonneg (mul_nonneg hm_pos.le he_pos.le) (Real.exp_nonneg _))
              (pow_nonneg h1D_pos.le _))
        · push Not at hiB
          have hm1 : ‖iteratedFDeriv ℝ i (multiIndexMonomial β) x‖ ≤ M_mon * (1 + D) ^ (B - i) := by
            refine (hle hiB).trans ?_
            have hM_le : (B.factorial : ℝ) ≤ M_mon := by dsimp only [M_mon]; linarith
            exact mul_le_mul hM_le
              (pow_le_pow_left₀ hD_nn (by linarith : D ≤ 1 + D) (B - i))
              (pow_nonneg hD_nn _) (by dsimp only [M_mon]; positivity)
          have hm2 := hexp_der x hx (k - i) (by omega)
          have hdeg : (1 + D) ^ (B - i) * (1 + D) ^ (k - i) ≤ (1 + D) ^ (s + B) := by
            rw [← pow_add]
            exact pow_le_pow_right₀ (by linarith) (by omega)
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hm_pos : 0 < M_mon := by dsimp only [M_mon]; positivity
          calc ‖iteratedFDeriv ℝ i (multiIndexMonomial β) x‖ *
                ‖iteratedFDeriv ℝ (k - i) (fun z ↦ Real.exp (ψ z)) x‖
            _ ≤ (M_mon * (1 + D) ^ (B - i)) * (M_exp * Real.exp (D ^ 2) * (1 + D) ^ (k - i)) :=
                mul_le_mul hm1 hm2 (norm_nonneg _)
                  (mul_nonneg hm_pos.le (pow_nonneg h1D_pos.le _))
            _ = (M_mon * M_exp * Real.exp (D ^ 2)) * ((1 + D) ^ (B - i) * (1 + D) ^ (k - i)) := by
                ring
            _ ≤ M_mon * M_exp * Real.exp (D ^ 2) * (1 + D) ^ (s + B) :=
                mul_le_mul_of_nonneg_left hdeg
                  (by dsimp only [M_mon, M_exp]; positivity)
    have hsum_choose : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) ≤ (2 : ℝ) ^ s := by
      have hsum_nat : (∑ i ∈ Finset.range (k + 1), k.choose i) = 2 ^ k := Nat.sum_range_choose k
      have h1' : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
        exact_mod_cast hsum_nat
      rw [h1']
      exact pow_le_pow_right₀ one_le_two hks
    have hpow2 : (1 + D) ^ (s + B) ≤ (2 : ℝ) ^ (s + B) * (1 + D ^ (s + B)) := by
      by_cases h1d : D ≤ 1
      · exact (pow_le_pow_left₀ (by positivity) (by linarith) (s + B)).trans
          (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hD_nn (s + B)]))
      · push Not at h1d
        exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + D ≤ 2 * D) (s + B)).trans
          ((mul_pow 2 D (s + B)).le.trans
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
    calc |Analysis.euclideanPartialDeriv α (fun z ↦ multiIndexMonomial β z * Real.exp (ψ z)) x|
      _ ≤ ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (multiIndexMonomial β) x‖ *
              ‖iteratedFDeriv ℝ (k - i) (fun z ↦ Real.exp (ψ z)) x‖ := h1.trans hleib
      _ ≤ ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * (M_mon * M_exp * Real.exp (D ^ 2) * (1 + D) ^ (s + B)) :=
          Finset.sum_le_sum hterm_i
      _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) *
            (M_mon * M_exp * Real.exp (D ^ 2) * (1 + D) ^ (s + B)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ s * (M_mon * M_exp * Real.exp (D ^ 2) *
            ((2 : ℝ) ^ (s + B) * (1 + D ^ (s + B)))) :=
          mul_le_mul hsum_choose
            (mul_le_mul_of_nonneg_left hpow2 (by dsimp only [M_mon, M_exp]; positivity))
            (by dsimp only [M_mon, M_exp]; positivity) (by positivity)
      _ = K_term * Real.exp (D ^ 2) * (1 + D ^ (s + B)) := by dsimp only [K_term]; ring
  rw [holderSmoothNorm_def, Analysis.smoothNormOn_def]
  have hsum_le : (∑ k ∈ Finset.range (s + 1),
      ∑ α ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
        (fun α : Fin d → ℕ ↦ ∑ i, α i = k),
        sSup ((fun x ↦ |Analysis.euclideanPartialDeriv α
          (fun z ↦ multiIndexMonomial β z * Real.exp (ψ z)) x|) '' Ω)) ≤
      N_tot * (K_term * Real.exp (D ^ 2) * (1 + D ^ (s + B))) := by
    let Bd := K_term * Real.exp (D ^ 2) * (1 + D ^ (s + B))
    calc _ ≤ ∑ k ∈ Finset.range (s + 1),
          ∑ _ ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
            (fun α : Fin d → ℕ ↦ ∑ i, α i = k), Bd :=
        Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun α hα ↦
          csSup_le (hΩ_ne.image _) (by
            rintro _ ⟨x, hx, rfl⟩
            dsimp only
            exact hpt_α k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) α
              (Finset.mem_filter.1 hα).2 x hx)
      _ = N_tot * Bd := by
        dsimp only [N_tot]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [nsmul_eq_mul]
  have hBd_nn : 0 ≤ K_term * Real.exp (D ^ 2) * (1 + D ^ (s + B)) := by
    dsimp only [K_term, M_mon, M_exp]; positivity
  have hN_nn : 0 ≤ N_tot := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  calc _ ≤ N_tot * (K_term * Real.exp (D ^ 2) * (1 + D ^ (s + B))) := hsum_le
    _ ≤ ((1 + N_tot) * K_term + 1) * Real.exp (D ^ 2) * (1 + D ^ (s + B)) := by
        have : N_tot * K_term ≤ (1 + N_tot) * K_term + 1 := by
          have : 0 ≤ K_term := by dsimp only [K_term, M_mon, M_exp]; positivity
          nlinarith
        exact (by ring_nf : N_tot * (K_term * Real.exp (D ^ 2) * (1 + D ^ (s + B))) =
          (N_tot * K_term) * (Real.exp (D ^ 2) * (1 + D ^ (s + B)))).le.trans <|
          (mul_le_mul_of_nonneg_right this
            (mul_nonneg (Real.exp_nonneg _) (by positivity))).trans_eq (by ring)

/-- **Lemma 4.2** (, `sinkhornFINAL.tex:538–540`) with $\beta$-uniform
constant $c_{d, s}$ across $|\beta| \le s$ (the exact regime invoked in ,
`sinkhornFINAL.tex:733–740`). -/
theorem gibbsMonomial_smoothNormOn_le_of_le {d : ℕ} [NeZero d] (s : ℕ) :
    ∃ c_ds : ℝ, 0 < c_ds ∧
      ∀ {β : Fin d → ℕ}, ∑ i, β i ≤ s →
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin d))}, IsCompact Ω → (0 : EuclideanSpace ℝ (Fin d)) ∈ Ω →
      ∀ {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
        [IsProbabilityMeasure Q], P Ωᶜ = 0 → Q Ωᶜ = 0 →
      ∀ {f g : EuclideanSpace ℝ (Fin d) → ℝ}, IsZeroMeanOptimalPotentialPair P Q f g →
      ∀ y ∈ convexHull ℝ Ω,
        holderSmoothNorm s Ω
          (fun x ↦ multiIndexMonomial β x * Real.exp (f x + g y - ‖x - y‖ ^ 2 / 2)) ≤
          c_ds * Real.exp (Metric.diam Ω ^ 2) *
            (1 + Metric.diam Ω ^ (s + ∑ i, β i)) := by
  choose c_fn hc_pos hc_bd using fun β : Fin d → ℕ ↦ gibbsMonomial_smoothNormOn_le (d := d) s β
  let S_idx := Fintype.piFinset fun _ : Fin d ↦ Finset.range (s + 1)
  refine ⟨1 + ∑ β ∈ S_idx, c_fn β,
    by linarith [Finset.sum_nonneg fun β (_ : β ∈ S_idx) ↦ (hc_pos β).le],
    fun {β} hβs {Ω} hΩ h0Ω {P Q} _ _ hPΩ hQΩ {f g} hfg y hy ↦ ?_⟩
  have hβ_mem : β ∈ S_idx := Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 <| by
    have := Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hc_le : c_fn β ≤ 1 + ∑ γ ∈ S_idx, c_fn γ := by
    linarith [Finset.single_le_sum (fun γ _ ↦ (hc_pos γ).le) hβ_mem]
  exact (hc_bd β hΩ h0Ω hPΩ hQΩ hfg y hy).trans <|
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc_le (Real.exp_nonneg _))
      (add_nonneg zero_le_one (pow_nonneg Metric.diam_nonneg _))

end Papers.arxiv_2204_09105
