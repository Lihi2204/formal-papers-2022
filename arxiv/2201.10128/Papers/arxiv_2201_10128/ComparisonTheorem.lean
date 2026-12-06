module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Madrid, Barry Simon, Daniel R. Wells,
   "Comparison of Ising Models Under Change of Apriori Measure", arXiv:2201.10128 (v1),
   https://arxiv.org/abs/2201.10128. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2201_10128.GinibreWells

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact

/-!
# Ising Domination and the Wells Comparison Theorem

This module formalizes Corollary 2.6 and Section 3 of José Madrid, Barry Simon, and Daniel R. Wells,
*Comparison of Ising Models Under Change of Apriori Measure* (`arXiv:2201.10128v1`),
establishing GKS positivity and Ising domination from Wells domination, measure scaling, symmetric
Bernoulli measures, Wells' monotone sign-change integral inequality, the Wells Comparison Theorem
characterizing the upper and lower Bernoulli domination thresholds $T_+(\mu)$ and $T_-(\mu)$,
and the three-point spin-$1$ family example.

## Main declarations

- `spinMonomial`, `ferromagneticNegH`, `IsingDominates`: ferromagnetic Ising spin monomials,
  Hamiltonians, and Ising domination of apriori measures.
- `integral_gibbs_le_of_wellsDominates_pi`, `spinMonomial_gibbs_nonneg`,
  `integral_spinMonomial_gibbs_le_of_wellsDominatesReal`, `isingDominates_of_wellsDominatesReal`:
  GKS first inequality and Corollary 2.6.
- `scaleMeasure`, `bernoulliMeasure`, `wellsDominatesReal_scaleMeasure_iff`: measure dilation
  $\mu^{(s)}$ and symmetric two-point Bernoulli measures $b_S$.
- `integral_mul_ge_of_sign_change_mono`: Lemma 3.2 on integrals of sign-changing functions against
  monotone functions.
- `wellsUpperThreshold`, `wellsLowerThreshold`, `IsCanonicalLowerBound`,
  `wells_comparison_theorem`, `isCanonicalLowerBound_of_forall_odd_moment_nonneg`: Wells
  Comparison Theorem (Theorem 3.1) and the canonical lower bound criterion.
- `threePointMeasure`, `wellsLowerThreshold_threePointMeasure`,
  `not_isCanonicalLowerBound_threePointMeasure_two_thirds`: Example 3.3 for three-point measures.

## Source correspondence

- `main.tex`, Section 1 (`(1.1)`–`(1.4)`),
  Section 2 (Corollary `2.6`, `(2.6)`, `(2.11)`), and Section 3 (`(3.1)`–`(3.15)`):
  - Corollary `2.6`: `spinMonomial`, `ferromagneticNegH`, `IsingDominates`,
    `integral_gibbs_le_of_wellsDominates_pi`, `spinMonomial_gibbs_nonneg`,
    `integral_spinMonomial_gibbs_le_of_wellsDominatesReal`, `isingDominates_of_wellsDominatesReal`.
  - `(3.1)`: `scaleMeasure`, `bernoulliMeasure`.
  - Lemma `3.2` (`(3.4)`): `integral_mul_ge_of_sign_change_mono`.
  - Theorem `3.1` (`(3.2)`, `(3.3)`, `(3.12)`): `wellsUpperThreshold`,
    `wellsLowerThreshold`, `IsCanonicalLowerBound`, `wellsUpperThreshold_pos`,
    `wellsDominatesReal_bernoulliMeasure_right_iff`, `wellsLowerThreshold_pos`,
    `wellsDominatesReal_bernoulliMeasure_left_iff`, `wellsLowerThreshold_sq_le_second_moment`,
    `wells_comparison_theorem`.
  - Example `3.3` (`(3.13)`–`(3.15)`): `threePointMeasure`,
    `wellsLowerThreshold_threePointMeasure`,
    `not_isCanonicalLowerBound_threePointMeasure_two_thirds`.

## Formalization Notes

- In Example `3.3` (`arXiv:2201.10128v1`, eq. `(3.15)`), the formula
  $T_-(\lambda) = \sqrt{1/2}$ is stated for $\lambda \ge 1/2$ across $0 \le \lambda \le 1$, whereas
  at the endpoint $\lambda = 1$ the measure reduces to the two-point Bernoulli measure $b_1$
  with $T_-(1) = 1 \ne \sqrt{1/2}$ (see `wellsLowerThreshold_threePointMeasure_one`).
-/

public section

noncomputable section

namespace Papers.arxiv_2201_10128

open MeasureTheory Finset Filter Topology
open scoped BigOperators ENNReal

/-! ### Ising domination and Corollary 2.6 -/

section IsingDomination

/-- General product-space form of Corollary 2.6: if `ν i` Wells dominates `μ i` with respect to
`ℱ i` for every `i`, `negH` belongs to the generated Ginibre cone on the product space and is
bounded, then Gibbs expectations of every `F` in the cone are monotone. -/
theorem integral_gibbs_le_of_wellsDominates_pi {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, MeasurableSpace (Y i)] {μ ν : ∀ i, Measure (Y i)}
    {ℱ : ∀ i, Set (Y i → ℝ)} (hW : ∀ i, WellsDominates (μ i) (ν i) (ℱ i))
    {negH : (∀ i, Y i) → ℝ} (hH : negH ∈ ginibreCone (piLiftFamily ℱ))
    {M : ℝ} (hM : ∀ x, |negH x| ≤ M)
    {F : (∀ i, Y i) → ℝ} (hF : F ∈ ginibreCone (piLiftFamily ℱ)) :
    ∫ x, F x ∂(gibbsMeasure (Measure.pi μ) negH) ≤
      ∫ x, F x ∂(gibbsMeasure (Measure.pi ν) negH) := by
  have hW_cone := wellsDominates_ginibreCone (wellsDominates_pi hW)
  have hH_idem : negH ∈ ginibreCone (ginibreCone (piLiftFamily ℱ)) := by
    rw [ginibreCone_idem]; exact hH
  exact integral_le_of_wellsDominates (wellsDominates_gibbsMeasure hW_cone hH_idem hM) hF

/-- Spin monomial $\sigma^A = \prod_{j \in A} \sigma_j$ on configurations `σ : ι → ℝ`. -/
def spinMonomial {ι : Type*} (A : Finset ι) (σ : ι → ℝ) : ℝ :=
  ∏ j ∈ A, σ j

/-- Definitional unfolding of `spinMonomial`. -/
theorem spinMonomial_def {ι : Type*} (A : Finset ι) (σ : ι → ℝ) :
    spinMonomial A σ = ∏ j ∈ A, σ j := by rfl

/-- Ferromagnetic Ising negative Hamiltonian
$-H(\sigma) = \sum_{A \subseteq \Lambda} J(A) \sigma^A$. -/
def ferromagneticNegH {ι : Type*} [Fintype ι]
    (J : Finset ι → ℝ) (σ : ι → ℝ) : ℝ :=
  ∑ A : Finset ι, J A * spinMonomial A σ

/-- Definitional unfolding of `ferromagneticNegH`. -/
theorem ferromagneticNegH_def {ι : Type*} [Fintype ι]
    (J : Finset ι → ℝ) (σ : ι → ℝ) :
    ferromagneticNegH J σ = ∑ A : Finset ι, J A * spinMonomial A σ := by rfl

/-- Probability measure `ν` on `ℝ` Ising dominates `μ` if for every finite lattice `ι`, every
non-negative coupling `J : Finset ι → ℝ`, and every subset `B : Finset ι`, the Gibbs expectation of
`spinMonomial B` under `μ` is at most that under `ν`. -/
def IsingDominates (μ ν : Measure ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (J : Finset ι → ℝ),
    (∀ A, 0 ≤ J A) → ∀ B : Finset ι,
      ∫ σ, spinMonomial B σ
        ∂(gibbsMeasure (Measure.pi fun _ : ι ↦ μ) (ferromagneticNegH J)) ≤
      ∫ σ, spinMonomial B σ
        ∂(gibbsMeasure (Measure.pi fun _ : ι ↦ ν) (ferromagneticNegH J))

/-- Definitional unfolding of `IsingDominates`. -/
theorem isingDominates_def {μ ν : Measure ℝ} :
    IsingDominates μ ν ↔
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (J : Finset ι → ℝ),
        (∀ A, 0 ≤ J A) → ∀ B : Finset ι,
          ∫ σ, spinMonomial B σ
            ∂(gibbsMeasure (Measure.pi fun _ : ι ↦ μ) (ferromagneticNegH J)) ≤
          ∫ σ, spinMonomial B σ
            ∂(gibbsMeasure (Measure.pi fun _ : ι ↦ ν) (ferromagneticNegH J)) := by rfl

private lemma spinMonomial_mem_cone {ι : Type*} (B : Finset ι) :
    spinMonomial B ∈ ginibreCone (piLiftFamily (fun _ : ι ↦ ({id} : Set (ℝ → ℝ)))) := by
  unfold spinMonomial
  have hpi : (fun σ : ι → ℝ ↦ ∏ j ∈ B, σ j) = ∏ j ∈ B, fun σ : ι → ℝ ↦ σ j := by ext σ; simp
  rw [hpi]
  exact prod_mem_ginibreCone B fun j _ ↦
    subset_ginibreCone _ (by rw [piLiftFamily_def]; exact ⟨j, id, Set.mem_singleton id, rfl⟩)

private lemma ferromagneticNegH_mem_cone {ι : Type*} [Fintype ι]
    {J : Finset ι → ℝ} (hJ : ∀ A, 0 ≤ J A) :
    ferromagneticNegH J ∈ ginibreCone (piLiftFamily (fun _ : ι ↦ ({id} : Set (ℝ → ℝ)))) := by
  unfold ferromagneticNegH
  have hpi : (fun σ : ι → ℝ ↦ ∑ A : Finset ι, J A * spinMonomial A σ) =
      ∑ A : Finset ι, J A • spinMonomial A := by ext σ; simp
  rw [hpi]
  exact sum_mem_ginibreCone Finset.univ fun A _ ↦
    smul_mem_ginibreCone (hJ A) (spinMonomial_mem_cone A)

private lemma ae_abs_ferromagneticNegH_le {ι : Type*} [Fintype ι]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ} (hμR : μ (Set.Icc (-R) R)ᶜ = 0)
    (J : Finset ι → ℝ) :
    ∃ M : ℝ, ∀ᵐ σ ∂(Measure.pi fun _ : ι ↦ μ), |ferromagneticNegH J σ| ≤ M := by
  classical
  let R₀ := max R 0
  refine ⟨∑ A : Finset ι, |J A| * R₀ ^ A.card, ?_⟩
  have hcoord : ∀ j : ι, ∀ᵐ σ ∂(Measure.pi fun _ : ι ↦ μ), |σ j| ≤ R₀ := fun j ↦ by
    filter_upwards [(measurePreserving_eval (fun _ : ι ↦ μ) j).quasiMeasurePreserving.ae
      (ae_iff.mpr hμR)] with σ hσ
    rcases Set.mem_Icc.mp hσ with ⟨hlo, hhi⟩
    exact abs_le.mpr ⟨by linarith [le_max_left R 0], le_trans hhi (le_max_left R 0)⟩
  filter_upwards [ae_all_iff.mpr hcoord] with σ hσ
  dsimp [ferromagneticNegH, spinMonomial]
  calc |∑ A : Finset ι, J A * ∏ j ∈ A, σ j|
      ≤ ∑ A : Finset ι, |J A * ∏ j ∈ A, σ j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ A : Finset ι, |J A| * ∏ j ∈ A, |σ j| :=
      Finset.sum_congr rfl fun A _ ↦ by rw [abs_mul, Finset.abs_prod]
    _ ≤ ∑ A : Finset ι, |J A| * R₀ ^ A.card := by
      refine Finset.sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hprod_le : ∏ j ∈ A, |σ j| ≤ ∏ _j ∈ A, R₀ := by
        refine Finset.induction_on A (by simp) fun a s ha ih ↦ ?_
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hσ a) ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
          (le_trans (abs_nonneg _) (hσ a))
      calc (∏ j ∈ A, |σ j|) ≤ ∏ _j ∈ A, R₀ := hprod_le
        _ = R₀ ^ A.card := Finset.prod_const R₀

/-- GKS first inequality for ferromagnetic Ising models with Ginibre apriori measure: every
spin monomial has non-negative Gibbs expectation. -/
theorem spinMonomial_gibbs_nonneg {ι : Type*} [Fintype ι]
    {μ : Measure ℝ} (hG : IsGinibreSystem μ {id})
    {R : ℝ} (hμR : μ (Set.Icc (-R) R)ᶜ = 0)
    (J : Finset ι → ℝ) (hJ : ∀ A, 0 ≤ J A) (B : Finset ι) :
    0 ≤ ∫ σ, spinMonomial B σ
      ∂(gibbsMeasure (Measure.pi fun _ : ι ↦ μ) (ferromagneticNegH J)) := by
  have := hG.isProbabilityMeasure
  have hW_cone := wellsDominates_ginibreCone
    (wellsDominates_pi fun _ : ι ↦ isGinibreSystem_iff_wellsDominates_self.mp hG)
  rcases ae_abs_ferromagneticNegH_le hμR J with ⟨M, hM⟩
  have hH_idem : ferromagneticNegH J ∈
      ginibreCone (ginibreCone (piLiftFamily (fun _ : ι ↦ ({id} : Set (ℝ → ℝ))))) := by
    rw [ginibreCone_idem]; exact ferromagneticNegH_mem_cone hJ
  exact integral_nonneg_of_isGinibreSystem
    (isGinibreSystem_iff_wellsDominates_self.mpr
      (wellsDominates_gibbsMeasure_ae hW_cone hH_idem hM hM))
    (spinMonomial_mem_cone B)

/-- Universe-polymorphic form of Corollary 2.6: Wells domination on `ℝ` for compactly supported
measures implies monotonicity of ferromagnetic Ising Gibbs expectations for every spin monomial. -/
theorem integral_spinMonomial_gibbs_le_of_wellsDominatesReal {ι : Type*} [Fintype ι]
    {μ ν : Measure ℝ} (hW : WellsDominatesReal μ ν)
    {R : ℝ} (hμR : μ (Set.Icc (-R) R)ᶜ = 0) (hνR : ν (Set.Icc (-R) R)ᶜ = 0)
    (J : Finset ι → ℝ) (hJ : ∀ A, 0 ≤ J A) (B : Finset ι) :
    ∫ σ, spinMonomial B σ ∂(gibbsMeasure (Measure.pi fun _ : ι ↦ μ) (ferromagneticNegH J)) ≤
      ∫ σ, spinMonomial B σ ∂(gibbsMeasure (Measure.pi fun _ : ι ↦ ν) (ferromagneticNegH J)) := by
  rw [wellsDominatesReal_def] at hW
  have := hW.isProbabilityMeasure_left
  have := hW.isProbabilityMeasure_right
  have hW_cone := wellsDominates_ginibreCone (wellsDominates_pi fun _ : ι ↦ hW)
  rcases ae_abs_ferromagneticNegH_le hμR J with ⟨Mμ, hMμ⟩
  rcases ae_abs_ferromagneticNegH_le hνR J with ⟨Mν, hMν⟩
  have hH_idem : ferromagneticNegH J ∈
      ginibreCone (ginibreCone (piLiftFamily (fun _ : ι ↦ ({id} : Set (ℝ → ℝ))))) := by
    rw [ginibreCone_idem]; exact ferromagneticNegH_mem_cone hJ
  exact integral_le_of_wellsDominates
    (wellsDominates_gibbsMeasure_ae hW_cone hH_idem
      (hMμ.mono fun _ h ↦ le_trans h (le_max_left Mμ Mν))
      (hMν.mono fun _ h ↦ le_trans h (le_max_right Mμ Mν)))
    (spinMonomial_mem_cone B)

/-- Corollary 2.6: If `ν` Wells dominates `μ` on `ℝ` and both measures are supported on `[-R, R]`,
then `ν` Ising dominates `μ`. -/
theorem isingDominates_of_wellsDominatesReal {μ ν : Measure ℝ}
    (hW : WellsDominatesReal μ ν)
    {R : ℝ} (hμR : μ (Set.Icc (-R) R)ᶜ = 0) (hνR : ν (Set.Icc (-R) R)ᶜ = 0) :
    IsingDominates μ ν :=
  fun _ _ _ J hJ B ↦ integral_spinMonomial_gibbs_le_of_wellsDominatesReal hW hμR hνR J hJ B

end IsingDomination

/-! ### Measure scaling and symmetric Bernoulli measures -/

section ScalingAndBernoulli

/-- Rescaled measure $\mu^{(s)}[A] = \mu[s^{-1} A]$ defined as the pushforward of `μ` under
`x ↦ s * x`. -/
def scaleMeasure (μ : Measure ℝ) (s : ℝ) : Measure ℝ :=
  Measure.map (fun x : ℝ ↦ s * x) μ

/-- Definitional unfolding of `scaleMeasure`. -/
theorem scaleMeasure_def (μ : Measure ℝ) (s : ℝ) :
    scaleMeasure μ s = Measure.map (fun x : ℝ ↦ s * x) μ := by
  rfl

/-- Evaluation of `scaleMeasure μ s` on a measurable set `A`. -/
theorem scaleMeasure_apply (μ : Measure ℝ) (s : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    scaleMeasure μ s A = μ ((fun x : ℝ ↦ s * x) ⁻¹' A) :=
  Measure.map_apply (measurable_const_mul s) hA

/-- Scaling by `1` leaves any measure unchanged. -/
@[simp]
theorem scaleMeasure_one (μ : Measure ℝ) : scaleMeasure μ 1 = μ := by
  simp [scaleMeasure]

/-- Composition of measure scalings: `(μ^{(s)})^{(t)} = μ^{(t * s)}`. -/
theorem scaleMeasure_mul (μ : Measure ℝ) (s t : ℝ) :
    scaleMeasure (scaleMeasure μ s) t = scaleMeasure μ (t * s) := by
  rw [scaleMeasure, scaleMeasure,
    Measure.map_map (measurable_const_mul t) (measurable_const_mul s)]
  congr 1; ext x; dsimp; ring

/-- Scaling a probability measure produces a probability measure. -/
instance isProbabilityMeasure_scaleMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    IsProbabilityMeasure (scaleMeasure μ s) :=
  ⟨by rw [scaleMeasure_def, Measure.map_apply (measurable_const_mul s) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Scaling preserves evenness of a measure on `ℝ`. -/
theorem isEvenMeasure_scaleMeasure {μ : Measure ℝ} (hμ : IsEvenMeasure μ) (s : ℝ) :
    IsEvenMeasure (scaleMeasure μ s) := by
  rw [isEvenMeasure_def] at hμ
  rw [isEvenMeasure_def, scaleMeasure_def, Measure.map_map measurable_neg (measurable_const_mul s)]
  have hcomm : ((Neg.neg : ℝ → ℝ) ∘ fun x : ℝ ↦ s * x) = (fun x : ℝ ↦ s * x) ∘ Neg.neg := by
    ext x; simp
  rw [hcomm, ← Measure.map_map (measurable_const_mul s) measurable_neg, hμ]

/-- Integration against `scaleMeasure μ s`. -/
theorem integral_scaleMeasure (μ : Measure ℝ) (s : ℝ) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (scaleMeasure μ s)) :
    ∫ x, f x ∂(scaleMeasure μ s) = ∫ x, f (s * x) ∂μ :=
  integral_map (measurable_const_mul s).aemeasurable hf

/-- Compact support `[-R, R]` transfers to `[-(s * R), s * R]` under scaling by `s ≥ 0`. -/
theorem scaleMeasure_support_subset {μ : Measure ℝ} {R s : ℝ} (hs : 0 ≤ s)
    (hμR : μ (Set.Icc (-R) R)ᶜ = 0) :
    scaleMeasure μ s (Set.Icc (-(s * R)) (s * R))ᶜ = 0 := by
  rw [scaleMeasure_apply _ _ (measurableSet_Icc.compl)]
  refine measure_mono_null (fun x hx ↦ ?_) hμR
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx ⊢
  rcases hx with hlt | hgt
  · left; nlinarith
  · right; nlinarith

/-- Scaling preserves finiteness of all polynomial moments on `{id}`. -/
theorem hasFiniteMoments_scaleMeasure {μ : Measure ℝ} (hμ : HasFiniteMoments μ {id}) (s : ℝ) :
    HasFiniteMoments (scaleMeasure μ s) {id} := by
  rw [hasFiniteMoments_def]
  rintro f hf
  rw [Set.mem_singleton_iff.mp hf]
  refine ⟨aestronglyMeasurable_id, fun m ↦ ?_⟩
  rw [scaleMeasure_def]
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |id x| ^ m)
      (Measure.map (fun x : ℝ ↦ s * x) μ) :=
    (aestronglyMeasurable_id.norm.pow m)
  rw [integrable_map_measure hmeas (measurable_const_mul s).aemeasurable]
  have hpt : (fun x : ℝ ↦ |id (s * x)| ^ m) = fun x : ℝ ↦ |s| ^ m * |x| ^ m := by
    ext x; dsimp [id]; rw [abs_mul, mul_pow]
  simp_rw [Function.comp_def, hpt]
  exact (hμ.integrable_abs_pow (Set.mem_singleton id) m).const_mul (|s| ^ m)

/-- Wells domination on `ℝ` is invariant under positive rescaling of both measures. -/
theorem wellsDominatesReal_scaleMeasure_iff {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoments μ {id}) (hν : HasFiniteMoments ν {id})
    {s : ℝ} (hs : 0 < s) :
    WellsDominatesReal (scaleMeasure μ s) (scaleMeasure ν s) ↔ WellsDominatesReal μ ν := by
  rw [wellsDominatesReal_iff_integral_pow_nonneg
      (hasFiniteMoments_scaleMeasure hμ s) (hasFiniteMoments_scaleMeasure hν s),
    wellsDominatesReal_iff_integral_pow_nonneg hμ hν]
  have hmp : MeasurePreserving
      (Prod.map (fun x : ℝ ↦ s * x) (fun y : ℝ ↦ s * y))
      (μ.prod ν) ((scaleMeasure μ s).prod (scaleMeasure ν s)) :=
    ⟨(measurable_const_mul s).prodMap (measurable_const_mul s),
      (Measure.map_prod_map μ ν (measurable_const_mul s) (measurable_const_mul s)).symm⟩
  have hemb : MeasurableEmbedding (Prod.map (fun x : ℝ ↦ s * x) (fun y : ℝ ↦ s * y)) :=
    ((Homeomorph.mulLeft₀ s hs.ne').prodCongr (Homeomorph.mulLeft₀ s hs.ne')).measurableEmbedding
  refine forall₂_congr fun n m ↦ ?_
  rw [← hmp.integral_comp hemb (fun p : ℝ × ℝ ↦ (p.2 + p.1) ^ n * (p.2 - p.1) ^ m)]
  have hpt : ∀ p : ℝ × ℝ,
      ((s * p.2 + s * p.1) ^ n * (s * p.2 - s * p.1) ^ m) =
        s ^ (n + m) * ((p.2 + p.1) ^ n * (p.2 - p.1) ^ m) := fun p ↦ by
    have h1 : s * p.2 + s * p.1 = s * (p.2 + p.1) := by ring
    have h2 : s * p.2 - s * p.1 = s * (p.2 - p.1) := by ring
    rw [h1, h2, mul_pow, mul_pow, pow_add]; ring
  simp_rw [Prod.map, hpt, integral_const_mul]
  exact mul_nonneg_iff_of_pos_left (pow_pos hs (n + m))

/-- Symmetric Bernoulli probability measure $b_S = \frac{1}{2}(\delta_S + \delta_{-S})$ supported
on `{-S, S}`. -/
def bernoulliMeasure (S : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac S + (1 / 2 : ℝ≥0∞) • Measure.dirac (-S)

/-- Definitional unfolding of `bernoulliMeasure`. -/
theorem bernoulliMeasure_def (S : ℝ) :
    bernoulliMeasure S =
      (1 / 2 : ℝ≥0∞) • Measure.dirac S + (1 / 2 : ℝ≥0∞) • Measure.dirac (-S) := by
  rfl

/-- `bernoulliMeasure S` is a probability measure for every `S : ℝ`. -/
instance isProbabilityMeasure_bernoulliMeasure (S : ℝ) :
    IsProbabilityMeasure (bernoulliMeasure S) := by
  refine ⟨?_⟩
  rw [bernoulliMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _)]
  simp [ENNReal.inv_two_add_inv_two]

/-- `bernoulliMeasure S` is even for every `S : ℝ`. -/
theorem isEvenMeasure_bernoulliMeasure (S : ℝ) : IsEvenMeasure (bernoulliMeasure S) := by
  rw [isEvenMeasure_def, bernoulliMeasure_def, Measure.map_add _ _ measurable_neg,
    Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' measurable_neg S, Measure.map_dirac' measurable_neg (-S), neg_neg, add_comm]
  all_goals exact measurable_neg.aemeasurable

/-- `bernoulliMeasure S` is supported on `[-S, S]` when `0 ≤ S`. -/
theorem bernoulliMeasure_support_subset {S : ℝ} (hS : 0 ≤ S) :
    bernoulliMeasure S (Set.Icc (-S) S)ᶜ = 0 := by
  rw [bernoulliMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ measurableSet_Icc.compl,
    Measure.dirac_apply' _ measurableSet_Icc.compl]
  have h1 : S ∈ Set.Icc (-S) S := ⟨by linarith, le_rfl⟩
  have h2 : -S ∈ Set.Icc (-S) S := ⟨le_rfl, by linarith⟩
  simp [h1, h2]

/-- `bernoulliMeasure S` has finite moments of all orders. -/
theorem hasFiniteMoments_bernoulliMeasure (S : ℝ) :
    HasFiniteMoments (bernoulliMeasure S) {id} := by
  rw [hasFiniteMoments_def]; rintro f hf
  rw [Set.mem_singleton_iff.mp hf]
  refine ⟨aestronglyMeasurable_id, fun m ↦ ?_⟩
  rw [bernoulliMeasure_def]
  have h1 : Integrable (fun x : ℝ ↦ |x| ^ m) ((1 / 2 : ℝ≥0∞) • Measure.dirac S) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have h2 : Integrable (fun x : ℝ ↦ |x| ^ m) ((1 / 2 : ℝ≥0∞) • Measure.dirac (-S)) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  exact h1.add_measure h2

/-- Expectation of any real-valued function under `bernoulliMeasure S`. -/
@[simp]
theorem integral_bernoulliMeasure (S : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(bernoulliMeasure S) = (1 / 2 : ℝ) * (f S + f (-S)) := by
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac S) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (-S)) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [bernoulliMeasure_def, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- `bernoulliMeasure S` equals the rescaled unit Bernoulli measure `(b_1)^{(S)}`. -/
theorem bernoulliMeasure_eq_scaleMeasure (S : ℝ) :
    bernoulliMeasure S = scaleMeasure (bernoulliMeasure 1) S := by
  rw [scaleMeasure_def, bernoulliMeasure_def, bernoulliMeasure_def,
    Measure.map_add _ _ (measurable_const_mul S),
    Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' (measurable_const_mul S) 1,
    Measure.map_dirac' (measurable_const_mul S) (-1)]
  · simp
  all_goals exact (measurable_const_mul S).aemeasurable

end ScalingAndBernoulli

/-! ### Lemma 3.2 and the Wells Comparison Theorem (Theorem 3.1) -/

section WellsComparison

/-- Lemma 3.2: If `g` is monotone increasing on a measurable set `I`, `c ∈ I`, and `f ≤ 0` on
`I ∩ (-∞, c]` while `f ≥ 0` on `I ∩ [c, ∞)`, then `∫_I f g dμ ≥ g(c) ∫_I f dμ`. -/
theorem integral_mul_ge_of_sign_change_mono {μ : Measure ℝ} {I : Set ℝ} (hI : MeasurableSet I)
    {c : ℝ} (hc : c ∈ I) {f g : ℝ → ℝ} (hg : MonotoneOn g I)
    (hf_le : ∀ x ∈ I, x ≤ c → f x ≤ 0) (hf_ge : ∀ x ∈ I, c ≤ x → 0 ≤ f x)
    (hf_int : IntegrableOn f I μ) (hfg_int : IntegrableOn (fun x ↦ f x * g x) I μ) :
    g c * ∫ x in I, f x ∂μ ≤ ∫ x in I, f x * g x ∂μ := by
  have hnonneg : ∀ x ∈ I, 0 ≤ f x * (g x - g c) := by
    intro x hx
    rcases le_total x c with hxc | hcx
    · exact mul_nonneg_of_nonpos_of_nonpos (hf_le x hx hxc) (sub_nonpos.mpr (hg hx hc hxc))
    · exact mul_nonneg (hf_ge x hx hcx) (sub_nonneg.mpr (hg hc hx hcx))
  have hpos : 0 ≤ ∫ x in I, f x * (g x - g c) ∂μ := by
    refine setIntegral_nonneg_of_ae_restrict ?_
    filter_upwards [ae_restrict_mem hI] with x hx
    exact hnonneg x hx
  have hlin : ∫ x in I, f x * (g x - g c) ∂μ =
      (∫ x in I, f x * g x ∂μ) - g c * ∫ x in I, f x ∂μ := by
    have heq : (fun x ↦ f x * (g x - g c)) = fun x ↦ f x * g x - g c * f x := by
      ext x; ring
    rw [heq, integral_sub hfg_int (hf_int.const_mul (g c)), integral_const_mul]
  linarith

/-- Upper Wells threshold $T_+(\mu) = \sup \{s \mid s \in \mathrm{supp}(\mu)\}$. -/
def wellsUpperThreshold (μ : Measure ℝ) : ℝ :=
  sSup μ.support

/-- Definitional unfolding of `wellsUpperThreshold`. -/
theorem wellsUpperThreshold_def (μ : Measure ℝ) :
    wellsUpperThreshold μ = sSup μ.support := by rfl

/-- Lower Wells threshold
$T_-(\mu) = \sup \{S \ge 0 \mid \forall k \in \mathbb{N},\;
\int (x^2 - S^2)^{2k+1}\,d\mu(x) \ge 0\}$. -/
def wellsLowerThreshold (μ : Measure ℝ) : ℝ :=
  sSup {S : ℝ | 0 ≤ S ∧ ∀ k : ℕ, 0 ≤ ∫ x, (x ^ 2 - S ^ 2) ^ (2 * k + 1) ∂μ}

/-- Definitional unfolding of `wellsLowerThreshold`. -/
theorem wellsLowerThreshold_def (μ : Measure ℝ) :
    wellsLowerThreshold μ =
      sSup {S : ℝ | 0 ≤ S ∧ ∀ k : ℕ, 0 ≤ ∫ x, (x ^ 2 - S ^ 2) ^ (2 * k + 1) ∂μ} := by rfl

/-- A real probability measure `μ` has a canonical Wells lower bound if
$T_-(\mu)^2 = \int x^2 \, d\mu(x)$. -/
def IsCanonicalLowerBound (μ : Measure ℝ) : Prop :=
  (wellsLowerThreshold μ) ^ 2 = ∫ x, x ^ 2 ∂μ

/-- Definitional unfolding of `IsCanonicalLowerBound`. -/
theorem isCanonicalLowerBound_def (μ : Measure ℝ) :
    IsCanonicalLowerBound μ ↔ (wellsLowerThreshold μ) ^ 2 = ∫ x, x ^ 2 ∂μ := by rfl

private lemma hasFiniteMoments_of_compact_support {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {R : ℝ} (hμR : μ (Set.Icc (-R) R)ᶜ = 0) :
    HasFiniteMoments μ {id} := by
  rw [hasFiniteMoments_def]; rintro f hf
  rw [Set.mem_singleton_iff.mp hf]
  let R₀ := max R 0
  refine ⟨aestronglyMeasurable_id, fun m ↦ ?_⟩
  refine (integrable_const (R₀ ^ m)).mono' (aestronglyMeasurable_id.norm.pow m) ?_
  filter_upwards [ae_iff.mpr hμR] with x hx
  rcases Set.mem_Icc.mp hx with ⟨hlo, hhi⟩
  have habs : |x| ≤ R₀ := abs_le.mpr ⟨by linarith [le_max_left R 0], le_trans hhi (le_max_left R 0)⟩
  simp only [id_eq, Real.norm_eq_abs, abs_pow, abs_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) habs m

private lemma pow_mem_ginibreCone (k : ℕ) :
    (fun x : ℝ ↦ x ^ k) ∈ ginibreCone ({id} : Set (ℝ → ℝ)) := by
  induction k with
  | zero => exact one_mem_ginibreCone ({id} : Set (ℝ → ℝ))
  | succ k ih =>
    have heq : (fun x : ℝ ↦ x ^ (k + 1)) = (fun x : ℝ ↦ x ^ k) * id := by
      ext x; simp [pow_succ]
    rw [heq]
    exact mul_mem_ginibreCone ih (subset_ginibreCone _ (Set.mem_singleton id))

private lemma exists_pos_measure_Ici_of_ne_dirac_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_even : IsEvenMeasure μ) (hne0 : μ ≠ Measure.dirac 0) :
    ∃ a : ℝ, 0 < a ∧ 0 < μ (Set.Ici a) := by
  have hcompl_pos : 0 < μ ({(0 : ℝ)}ᶜ) := by
    by_contra h0
    have hzero : μ ({(0 : ℝ)}ᶜ) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hdirac : μ = Measure.dirac 0 := by
      ext s hs
      by_cases h0s : (0 : ℝ) ∈ s
      · have huniv : s ∪ {(0 : ℝ)}ᶜ = Set.univ := by
          ext x; by_cases hx : x = 0 <;> simp [hx, h0s]
        have h1 : μ s = 1 := by
          have hle := measure_union_le (μ := μ) s ({(0 : ℝ)}ᶜ)
          rw [huniv, measure_univ, hzero, add_zero] at hle
          exact le_antisymm prob_le_one hle
        rw [h1, Measure.dirac_apply_of_mem h0s]
      · have hsub : s ⊆ {(0 : ℝ)}ᶜ := fun x hx h0x ↦ h0s (h0x ▸ hx)
        rw [measure_mono_null hsub hzero, Measure.dirac_apply' _ hs,
          Set.indicator_of_notMem h0s]
    exact hne0 hdirac
  have hunion : ({(0 : ℝ)}ᶜ : Set ℝ) =
      (⋃ n : ℕ, Set.Ici (1 / ((n : ℝ) + 1))) ∪ (⋃ n : ℕ, Set.Iic (-(1 / ((n : ℝ) + 1)))) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
      Set.mem_Ici, Set.mem_Iic]
    constructor
    · intro hx
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · right
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hlt)
        exact ⟨n, by linarith⟩
      · exact False.elim (hx rfl)
      · left
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hgt
        exact ⟨n, le_of_lt hn⟩
    · rintro (⟨n, hn⟩ | ⟨n, hn⟩) rfl
      · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
  have hpos_union : 0 < μ (⋃ n : ℕ, Set.Ici (1 / ((n : ℝ) + 1))) ∨
      0 < μ (⋃ n : ℕ, Set.Iic (-(1 / ((n : ℝ) + 1)))) := by
    by_contra hboth
    push Not at hboth
    have h1 : μ (⋃ n : ℕ, Set.Ici (1 / ((n : ℝ) + 1))) = 0 := nonpos_iff_eq_zero.mp hboth.1
    have h2 : μ (⋃ n : ℕ, Set.Iic (-(1 / ((n : ℝ) + 1)))) = 0 := nonpos_iff_eq_zero.mp hboth.2
    have hle := measure_union_le (μ := μ) (⋃ n : ℕ, Set.Ici (1 / ((n : ℝ) + 1)))
      (⋃ n : ℕ, Set.Iic (-(1 / ((n : ℝ) + 1))))
    rw [← hunion, h1, h2, add_zero] at hle
    exact (not_lt_of_ge hle) hcompl_pos
  have hpos_pos : 0 < μ (⋃ n : ℕ, Set.Ici (1 / ((n : ℝ) + 1))) := by
    rcases hpos_union with h1 | h2
    · exact h1
    · have hmap : μ (⋃ n : ℕ, Set.Iic (-(1 / ((n : ℝ) + 1)))) =
          μ (⋃ n : ℕ, Set.Ici (1 / ((n : ℝ) + 1))) := by
        conv_lhs => rw [← isEvenMeasure_def.mp hμ_even]
        rw [Measure.map_apply measurable_neg (MeasurableSet.iUnion fun _ ↦ measurableSet_Iic)]
        congr 1; ext x; simp
      rwa [hmap] at h2
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (fun h0 ↦ (ne_of_gt hpos_pos) h0)
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

/-- If `μ` has compact support on `ℝ` and is not `δ_0`, then `0 < wellsUpperThreshold μ` and
`μ` is supported on `[-wellsUpperThreshold μ, wellsUpperThreshold μ]`. -/
theorem wellsUpperThreshold_pos_and_support {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_even : IsEvenMeasure μ) {R : ℝ} (hμR : μ (Set.Icc (-R) R)ᶜ = 0)
    (hne0 : μ ≠ Measure.dirac 0) :
    0 < wellsUpperThreshold μ ∧
      μ (Set.Icc (-(wellsUpperThreshold μ)) (wellsUpperThreshold μ))ᶜ = 0 := by
  have hsupp_sub : μ.support ⊆ Set.Icc (-R) R :=
    μ.support_subset_of_isClosed isClosed_Icc hμR
  have hsupp_ne : μ.support.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h0 : μ Set.univ = 0 := by
      have hc := μ.measure_compl_support_of_innerRegular
      rwa [hempty, Set.compl_empty] at hc
    exact one_ne_zero (measure_univ (μ := μ) ▸ h0)
  have hsupp_bdd : BddAbove μ.support := ⟨R, fun x hx ↦ (hsupp_sub hx).2⟩
  have hsupp_comp : IsCompact μ.support :=
    isCompact_Icc.of_isClosed_subset μ.isClosed_support hsupp_sub
  have hT_mem : wellsUpperThreshold μ ∈ μ.support := hsupp_comp.sSup_mem hsupp_ne
  obtain ⟨a, ha_pos, ha_meas⟩ := exists_pos_measure_Ici_of_ne_dirac_zero hμ_even hne0
  have ha_inter : (μ.support ∩ Set.Ici a).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : Set.Ici a ⊆ μ.supportᶜ := fun x hx hxs ↦
      Set.notMem_empty x (hempty ▸ ⟨hxs, hx⟩)
    exact (ne_of_gt ha_meas) (measure_mono_null hsub μ.measure_compl_support_of_innerRegular)
  rcases ha_inter with ⟨s₀, hs₀_supp, hs₀_ge⟩
  have hT_pos : 0 < wellsUpperThreshold μ :=
    lt_of_lt_of_le (lt_of_lt_of_le ha_pos hs₀_ge) (le_csSup hsupp_bdd hs₀_supp)
  have hneg_supp : ∀ x ∈ μ.support, -x ∈ μ.support := by
    intro x hx
    rw [Measure.mem_support_iff, Filter.frequently_iff] at hx ⊢
    intro U hU
    simp only [Filter.smallSets, Filter.mem_lift'_sets Set.monotone_powerset] at hU
    rcases hU with ⟨W, hW, hWU⟩
    rcases mem_nhds_iff.mp hW with ⟨G, hGW, hGopen, hxG⟩
    have hV : Neg.neg ⁻¹' G ∈ 𝓝 x :=
      (hGopen.preimage continuous_neg).mem_nhds (by simpa using hxG)
    have hV_small : Set.powerset (Neg.neg ⁻¹' G) ∈ (𝓝 x).smallSets := by
      simp only [Filter.smallSets, Filter.mem_lift'_sets Set.monotone_powerset]
      exact ⟨Neg.neg ⁻¹' G, hV, Set.Subset.rfl⟩
    rcases hx hV_small with ⟨u, hu_sub, hu_pos⟩
    have hmap : μ (Neg.neg ⁻¹' G) = μ G := by
      conv_rhs => rw [← isEvenMeasure_def.mp hμ_even]
      exact (Measure.map_apply measurable_neg hGopen.measurableSet).symm
    refine ⟨G, hWU hGW, lt_of_lt_of_le hu_pos ?_⟩
    rw [← hmap]
    exact measure_mono hu_sub
  have hsupp_neg_mem : -(wellsUpperThreshold μ) ∈ μ.support :=
    hneg_supp (wellsUpperThreshold μ) hT_mem
  have hsupp_bdd_below : BddBelow μ.support := ⟨-R, fun x hx ↦ (hsupp_sub hx).1⟩
  have hinf_eq : sInf μ.support = -wellsUpperThreshold μ := by
    refine le_antisymm (csInf_le hsupp_bdd_below hsupp_neg_mem) ?_
    refine le_csInf hsupp_ne fun x hx ↦ ?_
    have hle : -x ≤ wellsUpperThreshold μ := le_csSup hsupp_bdd (hneg_supp x hx)
    linarith
  have hsupp_in_Icc : μ.support ⊆ Set.Icc (-(wellsUpperThreshold μ)) (wellsUpperThreshold μ) :=
    fun x hx ↦ ⟨hinf_eq ▸ csInf_le hsupp_bdd_below hx, le_csSup hsupp_bdd hx⟩
  have hcompl_sub : (Set.Icc (-(wellsUpperThreshold μ)) (wellsUpperThreshold μ))ᶜ ⊆ μ.supportᶜ :=
    fun x hx hmem ↦ hx (hsupp_in_Icc hmem)
  exact ⟨hT_pos, measure_mono_null hcompl_sub μ.measure_compl_support_of_innerRegular⟩

/-- Characterization of upper Bernoulli Wells domination (Theorem 3.1, first half): for `S ≥ 0`,
`μ ◁ b_S` if and only if `S ≥ T_+(μ)`. -/
theorem wellsDominatesReal_bernoulliMeasure_right_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_even : IsEvenMeasure μ) {R : ℝ} (hμR : μ (Set.Icc (-R) R)ᶜ = 0)
    (hne0 : μ ≠ Measure.dirac 0) {S : ℝ} (hS : 0 ≤ S) :
    WellsDominatesReal μ (bernoulliMeasure S) ↔ wellsUpperThreshold μ ≤ S := by
  have hmomμ := hasFiniteMoments_of_compact_support hμR
  have hmomS := hasFiniteMoments_bernoulliMeasure S
  obtain ⟨hT_pos, hT_supp⟩ := wellsUpperThreshold_pos_and_support hμ_even hμR hne0
  constructor
  · intro hW
    by_contra hlt
    push Not at hlt
    have hsupp_sub : μ.support ⊆ Set.Icc (-R) R :=
      μ.support_subset_of_isClosed isClosed_Icc hμR
    have hsupp_bdd : BddAbove μ.support := ⟨R, fun x hx ↦ (hsupp_sub hx).2⟩
    have hsupp_ne : μ.support.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have huniv : μ Set.univ = 0 := by
        have hc := μ.measure_compl_support_of_innerRegular
        rwa [hempty, Set.compl_empty] at hc
      exact one_ne_zero (measure_univ (μ := μ) ▸ huniv)
    obtain ⟨s₀, hs₀_mem, hs₀_gt⟩ := exists_lt_of_lt_csSup hsupp_ne hlt
    obtain ⟨r, hSr, hrs₀⟩ := exists_between hs₀_gt
    have hr_pos : 0 < r := lt_of_le_of_lt hS hSr
    have hIoi_pos : 0 < μ (Set.Ioi r) := by
      rw [Measure.mem_support_iff, Filter.frequently_iff] at hs₀_mem
      have hsmall : Set.powerset (Set.Ioi r) ∈ (𝓝 s₀).smallSets := by
        simp only [Filter.smallSets, Filter.mem_lift'_sets Set.monotone_powerset]
        exact ⟨Set.Ioi r, Ioi_mem_nhds hrs₀, Set.Subset.rfl⟩
      rcases hs₀_mem hsmall with ⟨u, hu_sub, hu_pos⟩
      exact lt_of_lt_of_le hu_pos (measure_mono hu_sub)
    have hc_pos : 0 < μ.real (Set.Ioi r) :=
      ENNReal.toReal_pos (ne_of_gt hIoi_pos) (measure_ne_top μ _)
    have hbound : ∀ N : ℕ, μ.real (Set.Ioi r) * r ^ (2 * N) ≤ S ^ (2 * N) := by
      intro N
      have hmom_le := integral_le_of_wellsDominates_cone
        (wellsDominatesReal_def.mp hW) (pow_mem_ginibreCone (2 * N))
      have hS_mom : ∫ x, x ^ (2 * N) ∂(bernoulliMeasure S) = S ^ (2 * N) := by
        rw [integral_bernoulliMeasure]
        have hev : (-S) ^ (2 * N) = S ^ (2 * N) := Even.neg_pow ⟨N, two_mul N⟩ S
        rw [hev]; ring
      rw [hS_mom] at hmom_le
      have hlow : μ.real (Set.Ioi r) * r ^ (2 * N) ≤ ∫ x, x ^ (2 * N) ∂μ := by
        have hint : Integrable (fun x : ℝ ↦ x ^ (2 * N)) μ :=
          hmomμ.integrable_pow (Set.mem_singleton id) (2 * N)
        calc μ.real (Set.Ioi r) * r ^ (2 * N)
            = ∫ _ in Set.Ioi r, r ^ (2 * N) ∂μ := by
              rw [setIntegral_const, smul_eq_mul]
          _ ≤ ∫ x in Set.Ioi r, x ^ (2 * N) ∂μ := by
              refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
                hint.integrableOn measurableSet_Ioi fun x hx ↦ ?_
              exact pow_le_pow_left₀ (le_of_lt hr_pos) (le_of_lt hx) (2 * N)
          _ ≤ ∫ x, x ^ (2 * N) ∂μ :=
              setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ ↦
                Even.pow_nonneg ⟨N, two_mul N⟩ _)
      exact hlow.trans hmom_le
    have h2N_atTop : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
    have htend : Tendsto (fun N : ℕ ↦ (S / r) ^ (2 * N)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hS (le_of_lt hr_pos))
        ((div_lt_one hr_pos).mpr hSr)).comp h2N_atTop
    obtain ⟨N, hN⟩ := (tendsto_order.mp htend).2 (μ.real (Set.Ioi r)) hc_pos |>.exists
    have hcontra := hbound N
    rw [div_pow, div_lt_iff₀ (pow_pos hr_pos (2 * N))] at hN
    linarith
  · intro hTS
    have hμS_sub :
        (Set.Icc (-S) S)ᶜ ⊆ (Set.Icc (-(wellsUpperThreshold μ)) (wellsUpperThreshold μ))ᶜ :=
      fun x hx hmem ↦ hx ⟨by linarith [hmem.1], le_trans hmem.2 hTS⟩
    have hμS : μ (Set.Icc (-S) S)ᶜ = 0 := measure_mono_null hμS_sub hT_supp
    rw [wellsDominatesReal_even_iff hμ_even (isEvenMeasure_bernoulliMeasure S) hmomμ hmomS]
    intro n m hn hm _
    have hnm_even : Even (n + m) := hn.add_odd hm
    let G : ℝ × ℝ → ℝ := fun p ↦ (p.2 + p.1) ^ n * (p.2 - p.1) ^ m
    have hG_int : Integrable G (μ.prod (bernoulliMeasure S)) := by
      have hcont : Continuous G :=
        ((continuous_snd.add continuous_fst).pow n).mul ((continuous_snd.sub continuous_fst).pow m)
      refine (integrable_const ((|S| + max R 0) ^ n * (|S| + max R 0) ^ m)).mono'
        hcont.aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_iff.mpr hμR),
        Measure.quasiMeasurePreserving_snd.ae (ae_iff.mpr (bernoulliMeasure_support_subset hS))]
        with p hp1 hp2
      rcases Set.mem_Icc.mp hp1 with ⟨h1l, h1u⟩
      rcases Set.mem_Icc.mp hp2 with ⟨h2l, h2u⟩
      have ha : |p.2| ≤ |S| :=
        abs_le.mpr ⟨by linarith [le_abs_self S], le_trans h2u (le_abs_self S)⟩
      have hb : |p.1| ≤ max R 0 :=
        abs_le.mpr ⟨by linarith [le_max_left R 0], le_trans h1u (le_max_left R 0)⟩
      simp only [G, Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul
        (pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans (add_le_add ha hb)) n)
        (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ha hb)) m)
        (pow_nonneg (abs_nonneg _) m) (pow_nonneg (by positivity) n)
    rw [integral_prod G hG_int]
    simp_rw [integral_bernoulliMeasure S (fun y ↦ G (_, y)), G]
    rw [integral_const_mul]
    refine mul_nonneg (by norm_num) ?_
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_iff.mpr hμS] with x hx
    rcases Set.mem_Icc.mp hx with ⟨hxl, hxu⟩
    have h1 : 0 ≤ (S + x) ^ n * (S - x) ^ m :=
      mul_nonneg (pow_nonneg (by linarith) n) (pow_nonneg (by linarith) m)
    have h2 : (-S + x) ^ n * (-S - x) ^ m = (S - x) ^ n * (S + x) ^ m := by
      have ha : -S + x = (-1 : ℝ) * (S - x) := by ring
      have hb : -S - x = (-1 : ℝ) * (S + x) := by ring
      rw [ha, hb, mul_pow, mul_pow]
      calc (-1 : ℝ) ^ n * (S - x) ^ n * ((-1 : ℝ) ^ m * (S + x) ^ m)
          = (-1 : ℝ) ^ (n + m) * ((S - x) ^ n * (S + x) ^ m) := by rw [pow_add]; ring
        _ = (S - x) ^ n * (S + x) ^ m := by rw [hnm_even.neg_one_pow, one_mul]
    rw [h2]
    exact add_nonneg h1 (mul_nonneg (pow_nonneg (by linarith) n) (pow_nonneg (by linarith) m))

private lemma monotoneOn_add_sub_even_pow {S : ℝ} (hS : 0 ≤ S) (d : ℕ) :
    MonotoneOn (fun y : ℝ ↦ (y + S) ^ (2 * d) + (y - S) ^ (2 * d)) (Set.Ici 0) := by
  have hexp : ∀ y : ℝ, (y + S) ^ (2 * d) + (y - S) ^ (2 * d) =
      ∑ r ∈ Finset.range (2 * d + 1),
        ((Nat.choose (2 * d) r : ℝ) * S ^ (2 * d - r) * (1 + (-1 : ℝ) ^ (2 * d - r))) * y ^ r := by
    intro y
    rw [add_pow, sub_eq_add_neg, add_pow, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [neg_pow]
    ring
  intro y₁ hy₁ y₂ hy₂ hle
  dsimp only
  rw [hexp y₁, hexp y₂]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hc : 0 ≤ (Nat.choose (2 * d) r : ℝ) * S ^ (2 * d - r) * (1 + (-1 : ℝ) ^ (2 * d - r)) := by
    have h1 : (-1 : ℝ) ≤ (-1 : ℝ) ^ (2 * d - r) := by
      rcases Nat.even_or_odd (2 * d - r) with hev | hodd
      · rw [hev.neg_one_pow]; norm_num
      · rw [hodd.neg_one_pow]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hS _)) (by linarith)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy₁ hle r) hc

/-- Characterization of lower Bernoulli Wells domination (equation `(3.5)`): for an even compactly
supported probability measure `μ` and `S ≥ 0`, `b_S ◁ μ` iff `∫ (x^2 - S^2)^{2k+1} dμ ≥ 0` for all
`k : ℕ`. -/
theorem wellsDominatesReal_bernoulliMeasure_left_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_even : IsEvenMeasure μ) {R : ℝ} (hμR : μ (Set.Icc (-R) R)ᶜ = 0)
    {S : ℝ} (hS : 0 ≤ S) :
    WellsDominatesReal (bernoulliMeasure S) μ ↔
      ∀ k : ℕ, 0 ≤ ∫ x, (x ^ 2 - S ^ 2) ^ (2 * k + 1) ∂μ := by
  have hmomμ := hasFiniteMoments_of_compact_support hμR
  have hmomS := hasFiniteMoments_bernoulliMeasure S
  have hint_poly : ∀ (P : ℝ → ℝ), Continuous P → Integrable P μ := fun P hP ↦ by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      hP.continuousOn
    refine (integrable_const (max C 0)).mono' hP.aestronglyMeasurable ?_
    filter_upwards [ae_iff.mpr hμR] with x hx
    exact (hC x hx).trans (le_max_left C 0)
  rw [wellsDominatesReal_even_iff (isEvenMeasure_bernoulliMeasure S) hμ_even hmomS hmomμ]
  constructor
  · intro hW k
    have hk := hW (2 * k + 1) (2 * k + 1) ⟨k, rfl⟩ ⟨k, rfl⟩ le_rfl
    let G : ℝ × ℝ → ℝ := fun p ↦ (p.2 + p.1) ^ (2 * k + 1) * (p.2 - p.1) ^ (2 * k + 1)
    have hG_int : Integrable G ((bernoulliMeasure S).prod μ) := by
      have hcont : Continuous G :=
        ((continuous_snd.add continuous_fst).pow _).mul
          ((continuous_snd.sub continuous_fst).pow _)
      obtain ⟨C, hC⟩ :=
        ((isCompact_Icc (a := -S) (b := S)).prod
          (isCompact_Icc (a := -R) (b := R))).exists_bound_of_continuousOn hcont.continuousOn
      refine (integrable_const (max C 0)).mono' hcont.aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
          (ae_iff.mpr (bernoulliMeasure_support_subset hS)),
        Measure.quasiMeasurePreserving_snd.ae (ae_iff.mpr hμR)] with p hp1 hp2
      exact (hC p ⟨hp1, hp2⟩).trans (le_max_left C 0)
    rw [integral_prod_symm G hG_int] at hk
    simp_rw [G, integral_bernoulliMeasure S] at hk
    rw [integral_const_mul] at hk
    have hpt : (fun y : ℝ ↦ (y + S) ^ (2 * k + 1) * (y - S) ^ (2 * k + 1) +
        (y + -S) ^ (2 * k + 1) * (y - -S) ^ (2 * k + 1)) =
        fun y : ℝ ↦ 2 * (y ^ 2 - S ^ 2) ^ (2 * k + 1) := by
      ext y
      have h1 : (y + S) * (y - S) = y ^ 2 - S ^ 2 := by ring
      have h2 : (y + -S) * (y - -S) = y ^ 2 - S ^ 2 := by ring
      rw [← mul_pow, ← mul_pow, h1, h2]; ring
    simp_rw [hpt, integral_const_mul] at hk
    linarith
  · intro hall n m hn hm hnm
    rcases hn with ⟨k, rfl⟩
    have hd_even : Even (m - (2 * k + 1)) := by
      rcases hm with ⟨j, rfl⟩
      exact ⟨j - k, by omega⟩
    rcases hd_even with ⟨d, hd⟩
    have hm_eq : m = (2 * k + 1) + 2 * d := by omega
    let G : ℝ × ℝ → ℝ := fun p ↦ (p.2 + p.1) ^ (2 * k + 1) * (p.2 - p.1) ^ m
    have hG_int : Integrable G ((bernoulliMeasure S).prod μ) := by
      have hcont : Continuous G :=
        ((continuous_snd.add continuous_fst).pow _).mul
          ((continuous_snd.sub continuous_fst).pow _)
      obtain ⟨C, hC⟩ :=
        ((isCompact_Icc (a := -S) (b := S)).prod
          (isCompact_Icc (a := -R) (b := R))).exists_bound_of_continuousOn hcont.continuousOn
      refine (integrable_const (max C 0)).mono' hcont.aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
          (ae_iff.mpr (bernoulliMeasure_support_subset hS)),
        Measure.quasiMeasurePreserving_snd.ae (ae_iff.mpr hμR)] with p hp1 hp2
      exact (hC p ⟨hp1, hp2⟩).trans (le_max_left C 0)
    rw [integral_prod_symm G hG_int]
    simp_rw [G, integral_bernoulliMeasure S]
    rw [integral_const_mul]
    refine mul_nonneg (by norm_num) ?_
    have hpt : (fun y : ℝ ↦ (y + S) ^ (2 * k + 1) * (y - S) ^ m +
        (y + -S) ^ (2 * k + 1) * (y - -S) ^ m) =
        fun y : ℝ ↦ (y ^ 2 - S ^ 2) ^ (2 * k + 1) *
          ((y + S) ^ (2 * d) + (y - S) ^ (2 * d)) := by
      ext y
      have h1 : (y + S) ^ (2 * k + 1) * (y - S) ^ m =
          (y ^ 2 - S ^ 2) ^ (2 * k + 1) * (y - S) ^ (2 * d) := by
        rw [hm_eq, pow_add (y - S) (2 * k + 1) (2 * d)]
        calc (y + S) ^ (2 * k + 1) * ((y - S) ^ (2 * k + 1) * (y - S) ^ (2 * d))
            = ((y + S) * (y - S)) ^ (2 * k + 1) * (y - S) ^ (2 * d) := by rw [mul_pow]; ring
          _ = (y ^ 2 - S ^ 2) ^ (2 * k + 1) * (y - S) ^ (2 * d) := by
              rw [show (y + S) * (y - S) = y ^ 2 - S ^ 2 by ring]
      have h2 : (y + -S) ^ (2 * k + 1) * (y - -S) ^ m =
          (y ^ 2 - S ^ 2) ^ (2 * k + 1) * (y + S) ^ (2 * d) := by
        rw [hm_eq, pow_add (y - -S) (2 * k + 1) (2 * d)]
        calc (y + -S) ^ (2 * k + 1) * ((y - -S) ^ (2 * k + 1) * (y - -S) ^ (2 * d))
            = ((y + -S) * (y - -S)) ^ (2 * k + 1) * (y - -S) ^ (2 * d) := by rw [mul_pow]; ring
          _ = (y ^ 2 - S ^ 2) ^ (2 * k + 1) * (y + S) ^ (2 * d) := by
              rw [show (y + -S) * (y - -S) = y ^ 2 - S ^ 2 by ring,
                show y - -S = y + S by ring]
      rw [h1, h2]; ring
    simp_rw [hpt]
    let f : ℝ → ℝ := fun y ↦ (y ^ 2 - S ^ 2) ^ (2 * k + 1)
    let g : ℝ → ℝ := fun y ↦ (y + S) ^ (2 * d) + (y - S) ^ (2 * d)
    have hf_even : ∀ y : ℝ, f (-y) = f y := fun y ↦ by simp [f]
    have hg_even : ∀ y : ℝ, g (-y) = g y := fun y ↦ by
      dsimp [g]
      have h1 : -y + S = (-1 : ℝ) * (y - S) := by ring
      have h2 : -y - S = (-1 : ℝ) * (y + S) := by ring
      rw [h1, h2, mul_pow, mul_pow, Even.neg_pow ⟨d, two_mul d⟩]; ring
    let μ_half : Measure ℝ := μ.restrict (Set.Ioi 0) + (1 / 2 : ℝ≥0∞) • μ.restrict {0}
    have h_half_eq : ∀ h : ℝ → ℝ, (∀ y, h (-y) = h y) → Integrable h μ →
        ∫ y, h y ∂μ = 2 * ∫ y, h y ∂μ_half := by
      intro h hh_even hh_int
      have h_split1 : ∫ y, h y ∂μ =
          (∫ y in Set.Ioi 0, h y ∂μ) + ∫ y in (Set.Ioi 0)ᶜ, h y ∂μ :=
        (integral_add_compl measurableSet_Ioi hh_int).symm
      have hcompl_eq : (Set.Ioi (0 : ℝ))ᶜ = {0} ∪ Set.Iio 0 := by
        ext y; simp only [Set.mem_compl_iff, Set.mem_Ioi, not_lt, Set.mem_union,
          Set.mem_singleton_iff, Set.mem_Iio]; exact le_iff_eq_or_lt
      have hdisj : Disjoint ({(0 : ℝ)}) (Set.Iio 0) :=
        Set.disjoint_singleton_left.mpr (lt_irrefl 0)
      have h_split2 : ∫ y in (Set.Ioi 0)ᶜ, h y ∂μ =
          (∫ y in {0}, h y ∂μ) + ∫ y in Set.Iio 0, h y ∂μ := by
        rw [hcompl_eq]
        exact setIntegral_union hdisj measurableSet_Iio hh_int.integrableOn hh_int.integrableOn
      have h_neg_int : ∫ y in Set.Iio 0, h y ∂μ = ∫ y in Set.Ioi 0, h y ∂μ := by
        have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) μ μ :=
          ⟨measurable_neg, isEvenMeasure_def.mp hμ_even⟩
        have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi 0 = Set.Iio 0 := by ext y; simp
        rw [← hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding h (Set.Ioi 0),
          hpre]
        exact setIntegral_congr_fun measurableSet_Iio fun y _ ↦ (hh_even y).symm
      have h_mu_half : ∫ y, h y ∂μ_half =
          (∫ y in Set.Ioi 0, h y ∂μ) + (1 / 2 : ℝ) * ∫ y in {0}, h y ∂μ := by
        rw [integral_add_measure hh_int.integrableOn
            (hh_int.integrableOn.smul_measure (by norm_num)),
          integral_smul_measure]
        simp
      linarith
    have hf_cont : Continuous f := ((continuous_id.pow 2).sub continuous_const).pow _
    have hg_cont : Continuous g :=
      ((continuous_id.add continuous_const).pow _).add ((continuous_id.sub continuous_const).pow _)
    have hfg_cont : Continuous (fun y ↦ f y * g y) := hf_cont.mul hg_cont
    rw [h_half_eq (fun y ↦ f y * g y) (fun y ↦ by simp [hf_even y, hg_even y])
      (hint_poly _ hfg_cont)]
    refine mul_nonneg (by norm_num) ?_
    have hsupp_half : ∀ᵐ y ∂μ_half, y ∈ Set.Ici (0 : ℝ) := by
      have hnull : μ_half (Set.Ici (0 : ℝ))ᶜ = 0 := by
        rw [add_apply, smul_apply,
          Measure.restrict_apply measurableSet_Ici.compl,
          Measure.restrict_apply measurableSet_Ici.compl]
        have h1 : (Set.Ici (0 : ℝ))ᶜ ∩ Set.Ioi 0 = ∅ := by
          ext y; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ici, not_le,
            Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_and]; intro hlt hgt; linarith
        have h2 : (Set.Ici (0 : ℝ))ᶜ ∩ {0} = ∅ := by
          ext y; simp
        rw [h1, h2]; simp
      exact ae_iff.mpr hnull
    have hrest_eq : ∀ h : ℝ → ℝ, ∫ y, h y ∂μ_half = ∫ y in Set.Ici 0, h y ∂μ_half := fun h ↦ by
      conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hsupp_half]
    rw [hrest_eq (fun y ↦ f y * g y)]
    have hf_int_half : IntegrableOn f (Set.Ici 0) μ_half := by
      have h1 : IntegrableOn f (Set.Ici 0) (μ.restrict (Set.Ioi 0)) :=
        (hint_poly f hf_cont).integrableOn.mono_measure Measure.restrict_le_self
      have h2 : IntegrableOn f (Set.Ici 0) ((1 / 2 : ℝ≥0∞) • μ.restrict {0}) := by
        rw [IntegrableOn, Measure.restrict_smul]
        exact ((hint_poly f hf_cont).integrableOn.mono_measure
          Measure.restrict_le_self).smul_measure (by norm_num)
      exact h1.add_measure h2
    have hfg_int_half : IntegrableOn (fun y ↦ f y * g y) (Set.Ici 0) μ_half := by
      have h1 : IntegrableOn (fun y ↦ f y * g y) (Set.Ici 0) (μ.restrict (Set.Ioi 0)) :=
        (hint_poly _ hfg_cont).integrableOn.mono_measure Measure.restrict_le_self
      have h2 : IntegrableOn (fun y ↦ f y * g y) (Set.Ici 0)
          ((1 / 2 : ℝ≥0∞) • μ.restrict {0}) := by
        rw [IntegrableOn, Measure.restrict_smul]
        exact ((hint_poly _ hfg_cont).integrableOn.mono_measure
          Measure.restrict_le_self).smul_measure (by norm_num)
      exact h1.add_measure h2
    have hlem32 := integral_mul_ge_of_sign_change_mono measurableSet_Ici (c := S) hS
      (monotoneOn_add_sub_even_pow hS d)
      (fun y hy hyS ↦ by
        have hbase : y ^ 2 - S ^ 2 ≤ 0 := by nlinarith [Set.mem_Ici.mp hy]
        have hneg : (y ^ 2 - S ^ 2) ^ (2 * k + 1) =
            -(-(y ^ 2 - S ^ 2)) ^ (2 * k + 1) := by
          rw [Odd.neg_pow ⟨k, rfl⟩, neg_neg]
        linarith [pow_nonneg (neg_nonneg.mpr hbase) (2 * k + 1)])
      (fun y hy hSy ↦ pow_nonneg (by nlinarith [Set.mem_Ici.mp hy]) (2 * k + 1))
      hf_int_half hfg_int_half
    have hf_half_nonneg : 0 ≤ ∫ y in Set.Ici 0, f y ∂μ_half := by
      rw [← hrest_eq f]
      have h_all := hall k
      rw [h_half_eq f hf_even (hint_poly f hf_cont)] at h_all
      linarith
    have hgS_nonneg : 0 ≤ g S := by
      dsimp [g]
      exact add_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
    exact (mul_nonneg hgS_nonneg hf_half_nonneg).trans hlem32

private lemma wellsLowerThreshold_set_bddAbove {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {R : ℝ} (hμR : μ (Set.Icc (-R) R)ᶜ = 0) :
    BddAbove {S : ℝ | 0 ≤ S ∧ ∀ k : ℕ, 0 ≤ ∫ x, (x ^ 2 - S ^ 2) ^ (2 * k + 1) ∂μ} := by
  have hmomμ := hasFiniteMoments_of_compact_support hμR
  refine ⟨max 1 (∫ x, x ^ 2 ∂μ), ?_⟩
  rintro S ⟨hS0, hSk⟩
  have h0 := hSk 0
  simp only [mul_zero, zero_add, pow_one] at h0
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ := hmomμ.integrable_pow (Set.mem_singleton id) 2
  rw [integral_sub h2 (integrable_const (S ^ 2)),
    integral_const, probReal_univ, one_smul] at h0
  by_cases hS1 : S ≤ 1
  · exact hS1.trans (le_max_left _ _)
  · push Not at hS1
    have hS_le_sq : S ≤ S ^ 2 := by nlinarith
    linarith [le_max_right (1 : ℝ) (∫ x, x ^ 2 ∂μ)]

/-- Positivity of the lower Wells threshold $T_-(\mu) > 0$ for any non-trivial even compactly
supported probability measure `μ` (Theorem 3.1, equations `(3.9)`–`(3.11)`). -/
theorem wellsLowerThreshold_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_even : IsEvenMeasure μ) {R : ℝ} (hμR : μ (Set.Icc (-R) R)ᶜ = 0)
    (hne0 : μ ≠ Measure.dirac 0) :
    0 < wellsLowerThreshold μ := by
  obtain ⟨a, ha_pos, ha_meas⟩ := exists_pos_measure_Ici_of_ne_dirac_zero hμ_even hne0
  let c : ℝ := μ.real (Set.Ici a)
  have hc_pos : 0 < c := ENNReal.toReal_pos (ne_of_gt ha_meas) (measure_ne_top μ _)
  let δ : ℝ := min (1 / 2) (c / (1 + c))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hc_pos (by linarith))
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let b : ℝ := a * Real.sqrt δ
  have hb_pos : 0 < b := mul_pos ha_pos (Real.sqrt_pos.mpr hδ_pos)
  have hb_lt_a : b < a := by
    have hsqrt_lt : Real.sqrt δ < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
    calc a * Real.sqrt δ < a * 1 := mul_lt_mul_of_pos_left hsqrt_lt ha_pos
      _ = a := mul_one a
  have hb_sq : b ^ 2 = a ^ 2 * δ := by
    dsimp [b]; rw [mul_pow, Real.sq_sqrt (le_of_lt hδ_pos)]
  have hab_pos : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hratio_le : b ^ 2 / (a ^ 2 - b ^ 2) ≤ min 1 (2 * c) := by
    have hratio_eq : b ^ 2 / (a ^ 2 - b ^ 2) = δ / (1 - δ) := by
      rw [hb_sq]
      have ha_ne : a ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos ha_pos)
      have h1d_ne : 1 - δ ≠ 0 := by linarith
      field_simp [ha_ne, h1d_ne]
    rw [hratio_eq]
    have h1m : 1 / 2 ≤ 1 - δ := by linarith [min_le_left (1 / 2) (c / (1 + c))]
    refine le_min ?_ ?_
    · rw [div_le_one (by linarith)]; linarith [min_le_left (1 / 2) (c / (1 + c))]
    · calc δ / (1 - δ) ≤ δ / (1 / 2) :=
            div_le_div_of_nonneg_left (le_of_lt hδ_pos) (by norm_num) h1m
        _ = 2 * δ := by ring
        _ ≤ 2 * (c / (1 + c)) := by linarith [min_le_right (1 / 2) (c / (1 + c))]
        _ ≤ 2 * c := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            rw [div_le_iff₀ (by linarith)]
            nlinarith
  have hmem : b ∈ {S : ℝ | 0 ≤ S ∧ ∀ k : ℕ, 0 ≤ ∫ x, (x ^ 2 - S ^ 2) ^ (2 * k + 1) ∂μ} := by
    refine ⟨le_of_lt hb_pos, fun k ↦ ?_⟩
    let f : ℝ → ℝ := fun x ↦ (x ^ 2 - b ^ 2) ^ (2 * k + 1)
    have hf_int : Integrable f μ := by
      have hcont : Continuous f := ((continuous_id.pow 2).sub continuous_const).pow _
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
        hcont.continuousOn
      refine (integrable_const (max C 0)).mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_iff.mpr hμR] with x hx
      exact (hC x hx).trans (le_max_left C 0)
    let S₁ : Set ℝ := {x : ℝ | |x| < b}
    let S₂ : Set ℝ := {x : ℝ | b ≤ |x| ∧ |x| < a}
    let S₃ : Set ℝ := {x : ℝ | a ≤ |x|}
    have hS₁_meas : MeasurableSet S₁ := measurableSet_lt measurable_norm measurable_const
    have hS₂_meas : MeasurableSet S₂ :=
      (measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const)
    have hS₃_meas : MeasurableSet S₃ := measurableSet_le measurable_const measurable_norm
    have h_part : ∫ x, f x ∂μ =
        (∫ x in S₁, f x ∂μ) + (∫ x in S₂, f x ∂μ) + ∫ x in S₃, f x ∂μ := by
      have huniv : S₁ ∪ S₂ ∪ S₃ = Set.univ := by
        ext x; simp only [S₁, S₂, S₃, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        by_cases h1 : |x| < b
        · left; left; exact h1
        · by_cases h2 : |x| < a
          · left; right; exact ⟨not_lt.mp h1, h2⟩
          · right; exact not_lt.mp h2
      have hdisj12 : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt_of_ge h2.1 h1
      have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := Set.disjoint_left.mpr fun x h12 h3 ↦ by
        rcases h12 with h1 | h2
        · have hx1 : |x| < b := h1
          have hx3 : a ≤ |x| := h3
          linarith [hb_lt_a]
        · exact not_lt_of_ge h3 h2.2
      rw [← setIntegral_univ, ← huniv,
        setIntegral_union hdisj123 hS₃_meas (hf_int.integrableOn) (hf_int.integrableOn),
        setIntegral_union hdisj12 hS₂_meas (hf_int.integrableOn) (hf_int.integrableOn)]
    have hI₁ : -(b ^ 2) ^ (2 * k + 1) ≤ ∫ x in S₁, f x ∂μ := by
      calc -(b ^ 2) ^ (2 * k + 1)
          = 1 * (-(b ^ 2) ^ (2 * k + 1)) := by ring
        _ ≤ μ.real S₁ * (-(b ^ 2) ^ (2 * k + 1)) := by
            have hle1 : μ.real S₁ ≤ 1 :=
              ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ))
            nlinarith [pow_nonneg (sq_nonneg b) (2 * k + 1)]
        _ = ∫ _ in S₁, -(b ^ 2) ^ (2 * k + 1) ∂μ := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ x in S₁, f x ∂μ := by
            refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
              hf_int.integrableOn hS₁_meas fun x hx ↦ ?_
            have hxb : |x| < b := hx
            have hx2 : x ^ 2 ≤ b ^ 2 := by nlinarith [abs_lt.mp hxb, sq_nonneg x]
            have hbase : -(b ^ 2) ≤ x ^ 2 - b ^ 2 := by linarith [sq_nonneg x]
            calc -(b ^ 2) ^ (2 * k + 1) = (-(b ^ 2)) ^ (2 * k + 1) := by
                  rw [Odd.neg_pow ⟨k, rfl⟩]
              _ ≤ (x ^ 2 - b ^ 2) ^ (2 * k + 1) :=
                  Odd.strictMono_pow ⟨k, rfl⟩ |>.monotone hbase
    have hI₂ : 0 ≤ ∫ x in S₂, f x ∂μ := by
      refine setIntegral_nonneg hS₂_meas fun x hx ↦ ?_
      have hx2 : b ^ 2 ≤ x ^ 2 := by
        rcases le_abs.mp hx.1 with h | h <;> nlinarith
      exact pow_nonneg (by linarith) (2 * k + 1)
    have hS₃_meas_val : μ.real S₃ = 2 * c := by
      have hS₃_eq : S₃ = Set.Ici a ∪ Set.Iic (-a) := by
        ext x; simp only [S₃, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic, le_abs]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (by linarith)
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (by linarith)
      have hdisj : Disjoint (Set.Ici a) (Set.Iic (-a)) :=
        Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [Set.mem_Ici.mp h1, Set.mem_Iic.mp h2]
      have hneg_eq : μ (Set.Iic (-a)) = μ (Set.Ici a) := by
        conv_lhs => rw [← isEvenMeasure_def.mp hμ_even]
        rw [Measure.map_apply measurable_neg measurableSet_Iic]
        congr 1; ext x; simp
      rw [hS₃_eq, measureReal_union hdisj measurableSet_Iic]
      simp only [Measure.real, hneg_eq]
      dsimp [c, Measure.real]; ring
    have hI₃ : 2 * c * (a ^ 2 - b ^ 2) ^ (2 * k + 1) ≤ ∫ x in S₃, f x ∂μ := by
      calc 2 * c * (a ^ 2 - b ^ 2) ^ (2 * k + 1)
          = μ.real S₃ * (a ^ 2 - b ^ 2) ^ (2 * k + 1) := by rw [hS₃_meas_val]
        _ = ∫ _ in S₃, (a ^ 2 - b ^ 2) ^ (2 * k + 1) ∂μ := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ x in S₃, f x ∂μ := by
            refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
              hf_int.integrableOn hS₃_meas fun x hx ↦ ?_
            have hxa : a ≤ |x| := hx
            have hx2 : a ^ 2 ≤ x ^ 2 := by
              rcases le_abs.mp hxa with h | h <;> nlinarith
            exact Odd.strictMono_pow ⟨k, rfl⟩ |>.monotone (by linarith)
    have hfin : 0 ≤ -(b ^ 2) ^ (2 * k + 1) + 2 * c * (a ^ 2 - b ^ 2) ^ (2 * k + 1) := by
      have hpow_le : (b ^ 2 / (a ^ 2 - b ^ 2)) ^ (2 * k + 1) ≤ 2 * c := by
        calc (b ^ 2 / (a ^ 2 - b ^ 2)) ^ (2 * k + 1)
            ≤ (b ^ 2 / (a ^ 2 - b ^ 2)) ^ 1 :=
              pow_le_pow_of_le_one (div_nonneg (sq_nonneg b) (le_of_lt hab_pos))
                (hratio_le.trans (min_le_left _ _)) (by omega)
          _ = b ^ 2 / (a ^ 2 - b ^ 2) := pow_one _
          _ ≤ 2 * c := hratio_le.trans (min_le_right _ _)
      rw [div_pow, div_le_iff₀ (pow_pos hab_pos (2 * k + 1))] at hpow_le
      linarith
    linarith
  exact lt_of_lt_of_le hb_pos (le_csSup (wellsLowerThreshold_set_bddAbove hμR) hmem)

/-- Characterization of lower Bernoulli Wells domination (Theorem 3.1, second half): for `S ≥ 0`,
`b_S ◁ μ` if and only if `S ≤ T_-(μ)`, which holds if and only if
`∫ (x^2 - S^2)^n dμ ≥ 0` for all `n : ℕ`. -/
theorem wellsDominatesReal_bernoulliMeasure_left_iff_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_even : IsEvenMeasure μ) {R : ℝ} (hμR : μ (Set.Icc (-R) R)ᶜ = 0)
    (hne0 : μ ≠ Measure.dirac 0) {S : ℝ} (hS : 0 ≤ S) :
    WellsDominatesReal (bernoulliMeasure S) μ ↔ S ≤ wellsLowerThreshold μ := by
  let E : Set ℝ := {T : ℝ | 0 ≤ T ∧ ∀ k : ℕ, 0 ≤ ∫ x, (x ^ 2 - T ^ 2) ^ (2 * k + 1) ∂μ}
  have hbdd : BddAbove E := wellsLowerThreshold_set_bddAbove hμR
  have hT_pos : 0 < wellsLowerThreshold μ := wellsLowerThreshold_pos hμ_even hμR hne0
  have hT_mem : wellsLowerThreshold μ ∈ E := by
    refine ⟨le_of_lt hT_pos, fun k ↦ ?_⟩
    let F : ℝ → ℝ := fun T ↦ ∫ x, (x ^ 2 - T ^ 2) ^ (2 * k + 1) ∂μ
    have hF_cont : Continuous F := by
      have hexp : ∀ T : ℝ, F T = ∑ r ∈ Finset.range (2 * k + 2),
          (Nat.choose (2 * k + 1) r : ℝ) * (-1 : ℝ) ^ (2 * k + 1 - r) *
            (∫ x, x ^ (2 * r) ∂μ) * T ^ (2 * (2 * k + 1 - r)) := by
        intro T
        have hpoly : (fun x : ℝ ↦ (x ^ 2 - T ^ 2) ^ (2 * k + 1)) =
            fun x : ℝ ↦ ∑ r ∈ Finset.range (2 * k + 2),
              ((Nat.choose (2 * k + 1) r : ℝ) * (-1 : ℝ) ^ (2 * k + 1 - r) *
                T ^ (2 * (2 * k + 1 - r))) * x ^ (2 * r) := by
          ext x
          rw [sub_eq_add_neg, add_pow]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [neg_pow, ← pow_mul, ← pow_mul]
          ring
        dsimp [F]
        simp_rw [hpoly]
        have hint_r : ∀ r : ℕ,
            Integrable (fun x : ℝ ↦
              ((Nat.choose (2 * k + 1) r : ℝ) * (-1 : ℝ) ^ (2 * k + 1 - r) *
                T ^ (2 * (2 * k + 1 - r))) * x ^ (2 * r)) μ := fun r ↦
          ((hasFiniteMoments_of_compact_support hμR).integrable_pow
            (Set.mem_singleton id) _).const_mul _
        have hsum_int : ∀ s : Finset ℕ,
            (∫ x, ∑ r ∈ s,
              ((Nat.choose (2 * k + 1) r : ℝ) * (-1 : ℝ) ^ (2 * k + 1 - r) *
                T ^ (2 * (2 * k + 1 - r))) * x ^ (2 * r) ∂μ) =
            ∑ r ∈ s, ∫ x,
              ((Nat.choose (2 * k + 1) r : ℝ) * (-1 : ℝ) ^ (2 * k + 1 - r) *
                T ^ (2 * (2 * k + 1 - r))) * x ^ (2 * r) ∂μ := by
          intro s
          refine Finset.induction_on s (by simp) fun a s' ha ih ↦ ?_
          simp only [Finset.sum_insert ha]
          have hsum_integrable : Integrable (fun x : ℝ ↦ ∑ r ∈ s',
              ((Nat.choose (2 * k + 1) r : ℝ) * (-1 : ℝ) ^ (2 * k + 1 - r) *
                T ^ (2 * (2 * k + 1 - r))) * x ^ (2 * r)) μ := by
            refine Finset.induction_on s' (integrable_zero _ _ _) fun b t hb iht ↦ ?_
            simp only [Finset.sum_insert hb]
            exact (hint_r b).add iht
          rw [integral_add (hint_r a) hsum_integrable, ih]
        rw [hsum_int]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [integral_const_mul]; ring
      have heq : F = fun T : ℝ ↦ ∑ r ∈ Finset.range (2 * k + 2),
          (Nat.choose (2 * k + 1) r : ℝ) * (-1 : ℝ) ^ (2 * k + 1 - r) *
            (∫ x, x ^ (2 * r) ∂μ) * T ^ (2 * (2 * k + 1 - r)) := funext hexp
      rw [heq]
      refine Finset.induction_on (Finset.range (2 * k + 2)) continuous_const fun a s ha ih ↦ ?_
      simp only [Finset.sum_insert ha]
      exact (continuous_const.mul (continuous_pow (2 * (2 * k + 1 - a)))).add ih
    by_contra hneg
    push Not at hneg
    have hopen : IsOpen {T : ℝ | F T < 0} := isOpen_lt hF_cont continuous_const
    rcases Metric.isOpen_iff.mp hopen (wellsLowerThreshold μ) hneg with ⟨ε, hε_pos, hball⟩
    have hE_ne : E.Nonempty := by
      refine ⟨0, le_rfl, fun j ↦ ?_⟩
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, ← pow_mul]
      exact integral_nonneg fun x ↦ Even.pow_nonneg ⟨j * 2 + 1, by ring⟩ x
    have hlt_sup : wellsLowerThreshold μ - min (ε / 2) (wellsLowerThreshold μ / 2) <
        wellsLowerThreshold μ := by
      have hm_pos : 0 < min (ε / 2) (wellsLowerThreshold μ / 2) :=
        lt_min (by linarith) (by linarith)
      linarith
    obtain ⟨T₀, hT₀_mem, hT₀_gt⟩ := exists_lt_of_lt_csSup hE_ne hlt_sup
    have hdist : dist T₀ (wellsLowerThreshold μ) < ε := by
      rw [Real.dist_eq, abs_lt]
      have hle : T₀ ≤ wellsLowerThreshold μ := le_csSup hbdd hT₀_mem
      have hm1 : min (ε / 2) (wellsLowerThreshold μ / 2) ≤ ε / 2 := min_le_left _ _
      constructor <;> linarith
    have hlt0 : F T₀ < 0 := hball hdist
    exact (not_lt_of_ge (hT₀_mem.2 k)) hlt0
  rw [wellsDominatesReal_bernoulliMeasure_left_iff hμ_even hμR hS]
  constructor
  · intro hall
    exact le_csSup hbdd ⟨hS, hall⟩
  · intro hST k
    have hbase : ∀ x : ℝ, (x ^ 2 - (wellsLowerThreshold μ) ^ 2) ≤ (x ^ 2 - S ^ 2) := fun x ↦ by
      nlinarith
    calc 0 ≤ ∫ x, (x ^ 2 - (wellsLowerThreshold μ) ^ 2) ^ (2 * k + 1) ∂μ := hT_mem.2 k
      _ ≤ ∫ x, (x ^ 2 - S ^ 2) ^ (2 * k + 1) ∂μ := by
          have hint : ∀ T : ℝ, Integrable (fun x : ℝ ↦ (x ^ 2 - T ^ 2) ^ (2 * k + 1)) μ :=
            fun T ↦ by
            have hcont : Continuous (fun x : ℝ ↦ (x ^ 2 - T ^ 2) ^ (2 * k + 1)) :=
              ((continuous_id.pow 2).sub continuous_const).pow _
            obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
              hcont.continuousOn
            refine (integrable_const (max C 0)).mono' hcont.aestronglyMeasurable ?_
            filter_upwards [ae_iff.mpr hμR] with x hx
            exact (hC x hx).trans (le_max_left C 0)
          exact integral_mono (hint _) (hint _) fun x ↦
            Odd.strictMono_pow ⟨k, rfl⟩ |>.monotone (hbase x)

/-- Upper bound `T_-(μ)^2 ≤ ∫ x^2 dμ` (equation `(3.12)`). -/
theorem wellsLowerThreshold_sq_le_second_moment {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_even : IsEvenMeasure μ) {R : ℝ} (hμR : μ (Set.Icc (-R) R)ᶜ = 0)
    (hne0 : μ ≠ Measure.dirac 0) :
    (wellsLowerThreshold μ) ^ 2 ≤ ∫ x, x ^ 2 ∂μ := by
  have hT_pos := wellsLowerThreshold_pos hμ_even hμR hne0
  have hW := (wellsDominatesReal_bernoulliMeasure_left_iff_le hμ_even hμR hne0
    (le_of_lt hT_pos)).mpr le_rfl
  have h0 := ((wellsDominatesReal_bernoulliMeasure_left_iff hμ_even hμR (le_of_lt hT_pos)).mp hW) 0
  simp only [mul_zero, zero_add, pow_one] at h0
  have hmomμ := hasFiniteMoments_of_compact_support hμR
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ := hmomμ.integrable_pow (Set.mem_singleton id) 2
  rw [integral_sub h2 (integrable_const ((wellsLowerThreshold μ) ^ 2)),
    integral_const, probReal_univ, one_smul] at h0
  linarith

/-- Criterion for canonical lower bound: if `0 < ∫ x^2 dμ` and `∫ (x^2 - ∫ y^2 dμ)^{2m+1} dμ ≥ 0`
for all `m : ℕ`, then `IsCanonicalLowerBound μ`. -/
theorem isCanonicalLowerBound_of_forall_odd_moment_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_even : IsEvenMeasure μ) {R : ℝ} (hμR : μ (Set.Icc (-R) R)ᶜ = 0)
    (hne0 : μ ≠ Measure.dirac 0) (hm2_pos : 0 < ∫ x, x ^ 2 ∂μ)
    (hodd : ∀ m : ℕ, 0 ≤ ∫ x, (x ^ 2 - ∫ y, y ^ 2 ∂μ) ^ (2 * m + 1) ∂μ) :
    IsCanonicalLowerBound μ := by
  let S₀ : ℝ := Real.sqrt (∫ y, y ^ 2 ∂μ)
  have hS₀_nonneg : 0 ≤ S₀ := Real.sqrt_nonneg _
  have hS₀_sq : S₀ ^ 2 = ∫ y, y ^ 2 ∂μ := Real.sq_sqrt (le_of_lt hm2_pos)
  have hS₀_le : S₀ ≤ wellsLowerThreshold μ :=
    le_csSup (wellsLowerThreshold_set_bddAbove hμR)
      ⟨hS₀_nonneg, fun m ↦ by simpa [hS₀_sq] using hodd m⟩
  have hle_sq : ∫ y, y ^ 2 ∂μ ≤ (wellsLowerThreshold μ) ^ 2 := by
    rw [← hS₀_sq]; nlinarith
  exact le_antisymm (wellsLowerThreshold_sq_le_second_moment hμ_even hμR hne0) hle_sq

/-- Theorem 3.1 (Wells Comparison Theorem): for any even probability measure `μ` on `ℝ` with
compact support that is not a point mass at `0`, `0 < T_-(μ)`, `0 < T_+(μ)`, and for all `S ≥ 0`,
`μ ◁ b_S ↔ T_+(μ) ≤ S` and `b_S ◁ μ ↔ S ≤ T_-(μ) ↔ ∀ n : ℕ, 0 ≤ ∫ (x^2 - S^2)^n dμ`. -/
theorem wells_comparison_theorem {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_even : IsEvenMeasure μ) {R : ℝ} (hμR : μ (Set.Icc (-R) R)ᶜ = 0)
    (hne0 : μ ≠ Measure.dirac 0) :
    0 < wellsLowerThreshold μ ∧
    0 < wellsUpperThreshold μ ∧
    (∀ {S : ℝ}, 0 ≤ S → (WellsDominatesReal μ (bernoulliMeasure S) ↔ wellsUpperThreshold μ ≤ S)) ∧
    (∀ {S : ℝ}, 0 ≤ S → (WellsDominatesReal (bernoulliMeasure S) μ ↔ S ≤ wellsLowerThreshold μ)) ∧
    (∀ {S : ℝ}, 0 ≤ S →
      (S ≤ wellsLowerThreshold μ ↔ ∀ n : ℕ, 0 ≤ ∫ x, (x ^ 2 - S ^ 2) ^ n ∂μ)) := by
  refine ⟨wellsLowerThreshold_pos hμ_even hμR hne0,
    (wellsUpperThreshold_pos_and_support hμ_even hμR hne0).1,
    fun hS ↦ wellsDominatesReal_bernoulliMeasure_right_iff hμ_even hμR hne0 hS,
    fun hS ↦ wellsDominatesReal_bernoulliMeasure_left_iff_le hμ_even hμR hne0 hS,
    fun {S} hS ↦ ?_⟩
  rw [← wellsDominatesReal_bernoulliMeasure_left_iff_le hμ_even hμR hne0 hS,
    wellsDominatesReal_bernoulliMeasure_left_iff hμ_even hμR hS]
  refine ⟨fun hall n ↦ ?_, fun hall k ↦ hall (2 * k + 1)⟩
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine integral_nonneg fun x ↦ ?_
    rw [← two_mul]
    exact Even.pow_nonneg ⟨k, two_mul k⟩ _
  · exact hall k

end WellsComparison

/-! ### Example 3.3: Three-point spin-1 family -/

section ThreePointExample

/-- Symmetric three-point probability measure
$d\mu_\lambda = \frac{\lambda}{2}(\delta_1 + \delta_{-1}) + (1 - \lambda)\delta_0$ on
`{-1, 0, 1}`. -/
def threePointMeasure (lam : ℝ) : Measure ℝ :=
  ENNReal.ofReal (lam / 2) • Measure.dirac 1 +
    ENNReal.ofReal (lam / 2) • Measure.dirac (-1) +
    ENNReal.ofReal (1 - lam) • Measure.dirac 0

/-- Definitional unfolding of `threePointMeasure`. -/
theorem threePointMeasure_def (lam : ℝ) :
    threePointMeasure lam =
      ENNReal.ofReal (lam / 2) • Measure.dirac 1 +
        ENNReal.ofReal (lam / 2) • Measure.dirac (-1) +
        ENNReal.ofReal (1 - lam) • Measure.dirac 0 := by rfl

/-- Expectation under `threePointMeasure lam` for `0 ≤ lam ≤ 1`. -/
theorem integral_threePointMeasure {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂(threePointMeasure lam) = (lam / 2) * (f 1 + f (-1)) + (1 - lam) * f 0 := by
  have hi1 : Integrable f (ENNReal.ofReal (lam / 2) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable f (ENNReal.ofReal (lam / 2) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi3 : Integrable f (ENNReal.ofReal (1 - lam) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [threePointMeasure, integral_add_measure (hi1.add_measure hi2) hi3,
    integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  simp only [smul_eq_mul]; ring

/-- `threePointMeasure lam` is a probability measure for `0 ≤ lam ≤ 1`. -/
theorem isProbabilityMeasure_threePointMeasure {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    IsProbabilityMeasure (threePointMeasure lam) := by
  refine ⟨?_⟩
  rw [threePointMeasure, add_apply, add_apply,
    smul_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _),
    Measure.dirac_apply_of_mem (Set.mem_univ _),
    Measure.dirac_apply_of_mem (Set.mem_univ _)]
  simp only [smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  have hsum : lam / 2 + lam / 2 + (1 - lam) = 1 := by ring
  rw [hsum, ENNReal.ofReal_one]

/-- `threePointMeasure lam` is even for every `lam : ℝ`. -/
theorem isEvenMeasure_threePointMeasure (lam : ℝ) :
    IsEvenMeasure (threePointMeasure lam) := by
  rw [isEvenMeasure_def, threePointMeasure,
    Measure.map_add _ _ measurable_neg,
    Measure.map_add _ _ measurable_neg,
    Measure.map_smul, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' measurable_neg 1,
    Measure.map_dirac' measurable_neg (-1),
    Measure.map_dirac' measurable_neg 0, neg_neg, neg_zero]
  · ac_rfl
  all_goals exact measurable_neg.aemeasurable

/-- `threePointMeasure lam` is supported on `[-1, 1]`. -/
theorem threePointMeasure_support_subset (lam : ℝ) :
    threePointMeasure lam (Set.Icc (-1) 1)ᶜ = 0 := by
  rw [threePointMeasure, add_apply, add_apply,
    smul_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ measurableSet_Icc.compl,
    Measure.dirac_apply' _ measurableSet_Icc.compl,
    Measure.dirac_apply' _ measurableSet_Icc.compl]
  simp

/-- `threePointMeasure lam ≠ δ_0` whenever `0 < lam`. -/
theorem threePointMeasure_ne_dirac_zero {lam : ℝ} (hpos : 0 < lam) :
    threePointMeasure lam ≠ Measure.dirac 0 := by
  intro heq
  have h1 := congr_arg (fun m : Measure ℝ ↦ m {1}) heq
  simp [threePointMeasure, MeasurableSet.singleton] at h1
  linarith [h1.1]

/-- Second moment of `threePointMeasure lam` is `lam`. -/
theorem integral_sq_threePointMeasure {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ∫ x, x ^ 2 ∂(threePointMeasure lam) = lam := by
  rw [integral_threePointMeasure h0 h1]; norm_num

/-- Example 3.3: For `0 < lam < 1`, the lower Wells threshold of `threePointMeasure lam` is
`√lam` when `lam ≤ 1/2` and `√(1/2)` when `1/2 ≤ lam < 1`. -/
theorem wellsLowerThreshold_threePointMeasure {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    wellsLowerThreshold (threePointMeasure lam) =
      if lam ≤ 1 / 2 then Real.sqrt lam else Real.sqrt (1 / 2) := by
  have hprob : IsProbabilityMeasure (threePointMeasure lam) :=
    isProbabilityMeasure_threePointMeasure (le_of_lt h0) (le_of_lt h1)
  have hev := isEvenMeasure_threePointMeasure lam
  have hsupp := threePointMeasure_support_subset lam
  have hne0 := threePointMeasure_ne_dirac_zero h0
  have hbdd := wellsLowerThreshold_set_bddAbove hsupp
  have hT_pos := wellsLowerThreshold_pos hev hsupp hne0
  have hmoment : ∀ (S : ℝ) (m : ℕ),
      ∫ x, (x ^ 2 - S ^ 2) ^ (2 * m + 1) ∂(threePointMeasure lam) =
        lam * (1 - S ^ 2) ^ (2 * m + 1) - (1 - lam) * (S ^ 2) ^ (2 * m + 1) := by
    intro S m
    rw [integral_threePointMeasure (le_of_lt h0) (le_of_lt h1)]
    have h0pow : (0 ^ 2 - S ^ 2) ^ (2 * m + 1) = -(S ^ 2) ^ (2 * m + 1) := by
      have : (0 : ℝ) ^ 2 - S ^ 2 = -(S ^ 2) := by ring
      rw [this, Odd.neg_pow ⟨m, rfl⟩]
    rw [h0pow]; ring
  split_ifs with hhalf
  · have hS_mem : Real.sqrt lam ∈
        {S : ℝ | 0 ≤ S ∧ ∀ k : ℕ,
          0 ≤ ∫ x, (x ^ 2 - S ^ 2) ^ (2 * k + 1) ∂(threePointMeasure lam)} := by
      refine ⟨Real.sqrt_nonneg _, fun m ↦ ?_⟩
      rw [hmoment, Real.sq_sqrt (le_of_lt h0)]
      have hfac : lam * (1 - lam) ^ (2 * m + 1) - (1 - lam) * lam ^ (2 * m + 1) =
          lam * (1 - lam) * ((1 - lam) ^ (2 * m) - lam ^ (2 * m)) := by ring
      rw [hfac]
      refine mul_nonneg (mul_nonneg (le_of_lt h0) (by linarith)) ?_
      have hpow : lam ^ (2 * m) ≤ (1 - lam) ^ (2 * m) :=
        pow_le_pow_left₀ (le_of_lt h0) (by linarith) (2 * m)
      linarith
    have hle1 : Real.sqrt lam ≤ wellsLowerThreshold (threePointMeasure lam) := le_csSup hbdd hS_mem
    have hsq := wellsLowerThreshold_sq_le_second_moment hev hsupp hne0
    rw [integral_sq_threePointMeasure (le_of_lt h0) (le_of_lt h1)] at hsq
    have hle2 : wellsLowerThreshold (threePointMeasure lam) ≤ Real.sqrt lam :=
      Real.le_sqrt_of_sq_le hsq
    exact le_antisymm hle2 hle1
  · push Not at hhalf
    have hS_mem : Real.sqrt (1 / 2) ∈
        {S : ℝ | 0 ≤ S ∧ ∀ k : ℕ,
          0 ≤ ∫ x, (x ^ 2 - S ^ 2) ^ (2 * k + 1) ∂(threePointMeasure lam)} := by
      refine ⟨Real.sqrt_nonneg _, fun m ↦ ?_⟩
      rw [hmoment, Real.sq_sqrt (by norm_num)]
      have hfac : lam * (1 - 1 / 2 : ℝ) ^ (2 * m + 1) - (1 - lam) * (1 / 2 : ℝ) ^ (2 * m + 1) =
          (2 * lam - 1) * (1 / 2 : ℝ) ^ (2 * m + 1) := by ring
      rw [hfac]
      exact mul_nonneg (by linarith) (by positivity)
    have hle1 : Real.sqrt (1 / 2) ≤ wellsLowerThreshold (threePointMeasure lam) :=
      le_csSup hbdd hS_mem
    have hle2 : wellsLowerThreshold (threePointMeasure lam) ≤ Real.sqrt (1 / 2) := by
      by_contra hgt
      push Not at hgt
      set T := wellsLowerThreshold (threePointMeasure lam)
      have hT2_gt : 1 / 2 < T ^ 2 := by
        have hsq_half : (Real.sqrt (1 / 2)) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
        nlinarith [Real.sqrt_nonneg (1 / 2)]
      have hW := (wellsDominatesReal_bernoulliMeasure_left_iff_le hev hsupp hne0
        (le_of_lt hT_pos)).mpr le_rfl
      have hall := ((wellsDominatesReal_bernoulliMeasure_left_iff hev hsupp
        (le_of_lt hT_pos)).mp hW)
      have hT2_le_lam : T ^ 2 ≤ lam := by
        have hsq := wellsLowerThreshold_sq_le_second_moment hev hsupp hne0
        rwa [integral_sq_threePointMeasure (le_of_lt h0) (le_of_lt h1)] at hsq
      have hT2_lt_one : T ^ 2 < 1 := lt_of_le_of_lt hT2_le_lam h1
      have hratio_lt : (1 - T ^ 2) / T ^ 2 < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      have h2m_atTop : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
      have htend : Tendsto (fun m : ℕ ↦ ((1 - T ^ 2) / T ^ 2) ^ (2 * m + 1)) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one
          (div_nonneg (by linarith) (by linarith)) hratio_lt).comp h2m_atTop
      have hc_pos : 0 < (1 - lam) / lam := div_pos (by linarith) h0
      obtain ⟨m, hm⟩ := (tendsto_order.mp htend).2 ((1 - lam) / lam) hc_pos |>.exists
      have hm_nonneg := hall m
      rw [hmoment] at hm_nonneg
      rw [div_pow, div_lt_div_iff₀ (pow_pos (by linarith) (2 * m + 1)) h0] at hm
      linarith
    exact le_antisymm hle2 hle1

/-- Endpoint check for Example 3.3: at `lam = 1`, `threePointMeasure 1 = bernoulliMeasure 1`,
so `wellsLowerThreshold (threePointMeasure 1) = 1` rather than `√(1/2)`. -/
theorem wellsLowerThreshold_threePointMeasure_one :
    wellsLowerThreshold (threePointMeasure 1) = 1 := by
  have heq : threePointMeasure 1 = bernoulliMeasure 1 := by
    rw [threePointMeasure, bernoulliMeasure_def]
    have hhalf : ENNReal.ofReal ((1 : ℝ) / 2) = 1 / 2 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [hhalf]
    norm_num
  rw [heq]
  have hprob : IsProbabilityMeasure (bernoulliMeasure 1) := isProbabilityMeasure_bernoulliMeasure 1
  have hev := isEvenMeasure_bernoulliMeasure 1
  have hsupp := bernoulliMeasure_support_subset zero_le_one
  have hne0 : bernoulliMeasure 1 ≠ Measure.dirac 0 := by
    intro h
    have h1 := congr_arg (fun m : Measure ℝ ↦ m {1}) h
    simp [bernoulliMeasure_def] at h1
  have hle1 : (1 : ℝ) ≤ wellsLowerThreshold (bernoulliMeasure 1) :=
    (wellsDominatesReal_bernoulliMeasure_left_iff_le hev hsupp hne0 zero_le_one).mp
      (wellsDominatesReal_def.mpr (isGinibreSystem_iff_wellsDominates_self.mp
        (isGinibreSystem_of_even hev fun m ↦
          (hasFiniteMoments_bernoulliMeasure 1).integrable_abs_pow (Set.mem_singleton id) m)))
  have hsq := wellsLowerThreshold_sq_le_second_moment hev hsupp hne0
  rw [integral_bernoulliMeasure] at hsq
  norm_num at hsq
  have habs := abs_le.mp hsq
  linarith

/-- Normalized spin `1` (`lam = 2/3`) fails to have a canonical lower bound:
`T_-(μ_{2/3})^2 = 1/2 < 2/3 = ∫ x^2 dμ_{2/3}`. -/
theorem not_isCanonicalLowerBound_threePointMeasure_two_thirds :
    ¬ IsCanonicalLowerBound (threePointMeasure (2 / 3)) := by
  rw [isCanonicalLowerBound_def,
    wellsLowerThreshold_threePointMeasure (by norm_num) (by norm_num),
    integral_sq_threePointMeasure (by norm_num) (by norm_num)]
  norm_num [Real.sq_sqrt]

/-- For `0 < lam ≤ 1/2`, `threePointMeasure lam` has a canonical lower bound. -/
theorem isCanonicalLowerBound_threePointMeasure_of_le_half {lam : ℝ}
    (h0 : 0 < lam) (hhalf : lam ≤ 1 / 2) :
    IsCanonicalLowerBound (threePointMeasure lam) := by
  rw [isCanonicalLowerBound_def,
    wellsLowerThreshold_threePointMeasure h0 (by linarith), ite_eq_left hhalf,
    Real.sq_sqrt (le_of_lt h0), integral_sq_threePointMeasure (le_of_lt h0) (by linarith)]

end ThreePointExample

end Papers.arxiv_2201_10128
