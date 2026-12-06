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

public import Mathlib.Order.Filter.Cofinite
public import Papers.arxiv_2201_10128.ComparisonTheorem

import Mathlib.Topology.Order.Basic

/-!
# Bounds on Transition Temperatures

This module formalizes Section 4 of José Madrid, Barry Simon, and Daniel R. Wells,
*Comparison of Ising Models Under Change of Apriori Measure* (`arXiv:2201.10128v1`),
establishing finite-volume and infinite-volume correlation scaling under measure dilation
$\nu^{(s)}$, comparison of two-point correlation functions under Wells domination, and lower and
upper bounds on ferromagnetic transition temperatures $T_c(\mu)$ in terms of the Wells thresholds
$T_-(\mu)$ and $T_+(\mu)$.

## Main declarations

- `pairFerromagneticNegH`, `pairGibbsMeasure`, `pairGibbsSpinMonomial`, `pairGibbsTwoPoint`:
  finite-volume pair-interaction ferromagnetic Ising Hamiltonians, Gibbs measures, and correlation
  functions on $\mathbb{Z}^d$.
- `pairGibbsSpinMonomial_scaleMeasure` and
  `pairGibbsSpinMonomial_ge_of_wellsDominatesReal_scaleMeasure`: exact rescaling identity `(4.2)`
  and correlation comparison `(4.3)`.
- `twoPointFreeBC`, `highTempDecaySet`, `criticalTemp`: infinite-volume free-boundary-condition
  two-point correlation function and transition temperature $T_c(\mu)$ defined via `(4.1)`.
- `criticalTemp_ge_of_wellsDominatesReal_scaleMeasure`,
  `criticalTemp_ge_wellsLowerThreshold_sq_mul`,
  `criticalTemp_ge_second_moment_mul`,
  `criticalTemp_le_wellsUpperThreshold_sq_mul`: Proposition 4.1 (`(4.4)`–`(4.6)`) and the upper
  transition-temperature bound from $T_+(\mu)$.

## Source correspondence

- `main.tex`, Section 4 (eqs. `(4.1)`–`(4.6)`):
  - `(4.1)`: `twoPointFreeBC`, `highTempDecaySet`, `criticalTemp`.
  - `(4.2)`: `pairGibbsSpinMonomial_scaleMeasure`.
  - `(4.3)`: `pairGibbsSpinMonomial_ge_of_wellsDominatesReal_scaleMeasure`,
    `twoPointFreeBC_ge_of_wellsDominatesReal_scaleMeasure`.
  - Proposition `4.1` (`(4.4)`, `(4.5)`, `(4.6)`):
    `criticalTemp_ge_of_wellsDominatesReal_scaleMeasure`,
    `criticalTemp_ge_wellsLowerThreshold_sq_mul`,
    `criticalTemp_ge_second_moment_mul`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_10128

open MeasureTheory Finset Filter Topology
open scoped BigOperators ENNReal

/-! ### Finite-volume pair-interaction Gibbs states and scaling -/

section PairInteractions

variable {d : ℕ}

/-- Pair-interaction ferromagnetic negative Hamiltonian
$-H_{J,T}(\sigma) = \frac{1}{2T} \sum_{i, j \in \Lambda} J(i - j) \sigma_i \sigma_j$ on a finite
subset $\Lambda \subset \mathbb{Z}^d$. -/
def pairFerromagneticNegH (J : (Fin d → ℤ) → ℝ) (T : ℝ) (Λ : Finset (Fin d → ℤ))
    (σ : Λ → ℝ) : ℝ :=
  (1 / (2 * T)) * ∑ i : Λ, ∑ j : Λ, J (i.1 - j.1) * σ i * σ j

/-- Definitional unfolding of `pairFerromagneticNegH`. -/
theorem pairFerromagneticNegH_def (J : (Fin d → ℤ) → ℝ) (T : ℝ) (Λ : Finset (Fin d → ℤ))
    (σ : Λ → ℝ) :
    pairFerromagneticNegH J T Λ σ =
      (1 / (2 * T)) * ∑ i : Λ, ∑ j : Λ, J (i.1 - j.1) * σ i * σ j := by rfl

/-- Finite-volume pair-interaction Gibbs measure at temperature `T` with apriori measure `μ`. -/
def pairGibbsMeasure (J : (Fin d → ℤ) → ℝ) (T : ℝ) (μ : Measure ℝ)
    (Λ : Finset (Fin d → ℤ)) : Measure (Λ → ℝ) :=
  gibbsMeasure (Measure.pi fun _ : Λ ↦ μ) (pairFerromagneticNegH J T Λ)

/-- Definitional unfolding of `pairGibbsMeasure`. -/
theorem pairGibbsMeasure_def (J : (Fin d → ℤ) → ℝ) (T : ℝ) (μ : Measure ℝ)
    (Λ : Finset (Fin d → ℤ)) :
    pairGibbsMeasure J T μ Λ =
      gibbsMeasure (Measure.pi fun _ : Λ ↦ μ) (pairFerromagneticNegH J T Λ) := by rfl

/-- Finite-volume Gibbs expectation of $\sigma^A$ for $A \subseteq \Lambda$. -/
def pairGibbsSpinMonomial (J : (Fin d → ℤ) → ℝ) (T : ℝ) (μ : Measure ℝ)
    (Λ : Finset (Fin d → ℤ)) (A : Finset Λ) : ℝ :=
  ∫ σ, spinMonomial A σ ∂(pairGibbsMeasure J T μ Λ)

/-- Definitional unfolding of `pairGibbsSpinMonomial`. -/
theorem pairGibbsSpinMonomial_def (J : (Fin d → ℤ) → ℝ) (T : ℝ) (μ : Measure ℝ)
    (Λ : Finset (Fin d → ℤ)) (A : Finset Λ) :
    pairGibbsSpinMonomial J T μ Λ A =
      ∫ σ, spinMonomial A σ ∂(pairGibbsMeasure J T μ Λ) := by rfl

/-- Finite-volume free-boundary-condition two-point correlation $\langle \sigma_0 \sigma_j \rangle$
on $\Lambda$ (defined to be `0` if `0 ∉ Λ` or `j ∉ Λ`). -/
def pairGibbsTwoPoint (J : (Fin d → ℤ) → ℝ) (T : ℝ) (μ : Measure ℝ)
    (Λ : Finset (Fin d → ℤ)) (j : Fin d → ℤ) : ℝ :=
  if h : 0 ∈ Λ ∧ j ∈ Λ then
    ∫ σ, σ ⟨0, h.1⟩ * σ ⟨j, h.2⟩ ∂(pairGibbsMeasure J T μ Λ)
  else 0

/-- Definitional unfolding of `pairGibbsTwoPoint`. -/
theorem pairGibbsTwoPoint_def (J : (Fin d → ℤ) → ℝ) (T : ℝ) (μ : Measure ℝ)
    (Λ : Finset (Fin d → ℤ)) (j : Fin d → ℤ) :
    pairGibbsTwoPoint J T μ Λ j =
      if h : 0 ∈ Λ ∧ j ∈ Λ then
        ∫ σ, σ ⟨0, h.1⟩ * σ ⟨j, h.2⟩ ∂(pairGibbsMeasure J T μ Λ)
      else 0 := by rfl

private lemma pairFerromagneticNegH_mem_cone {J : (Fin d → ℤ) → ℝ} (hJ : ∀ x, 0 ≤ J x)
    {T : ℝ} (hT : 0 < T) (Λ : Finset (Fin d → ℤ)) :
    pairFerromagneticNegH J T Λ ∈
      ginibreCone (piLiftFamily (fun _ : Λ ↦ ({id} : Set (ℝ → ℝ)))) := by
  unfold pairFerromagneticNegH
  have hpi : (fun σ : Λ → ℝ ↦ (1 / (2 * T)) * ∑ i : Λ, ∑ j : Λ, J (i.1 - j.1) * σ i * σ j) =
      (1 / (2 * T)) • ∑ i : Λ, ∑ j : Λ,
        J (i.1 - j.1) • ((fun σ : Λ → ℝ ↦ σ i) * (fun σ : Λ → ℝ ↦ σ j)) := by
    ext σ; simp [mul_assoc]
  rw [hpi]
  refine smul_mem_ginibreCone (by positivity) (sum_mem_ginibreCone Finset.univ fun i _ ↦ ?_)
  refine sum_mem_ginibreCone Finset.univ fun j _ ↦ smul_mem_ginibreCone (hJ _) ?_
  exact mul_mem_ginibreCone
    (subset_ginibreCone _ (by rw [piLiftFamily_def]; exact ⟨i, id, Set.mem_singleton id, rfl⟩))
    (subset_ginibreCone _ (by rw [piLiftFamily_def]; exact ⟨j, id, Set.mem_singleton id, rfl⟩))

private lemma twoPoint_prod_mem_cone (Λ : Finset (Fin d → ℤ)) (u v : Λ) :
    (fun σ : Λ → ℝ ↦ σ u * σ v) ∈
      ginibreCone (piLiftFamily (fun _ : Λ ↦ ({id} : Set (ℝ → ℝ)))) := by
  have hpi : (fun σ : Λ → ℝ ↦ σ u * σ v) = (fun σ : Λ → ℝ ↦ σ u) * (fun σ : Λ → ℝ ↦ σ v) := rfl
  rw [hpi]
  exact mul_mem_ginibreCone
    (subset_ginibreCone _ (by rw [piLiftFamily_def]; exact ⟨u, id, Set.mem_singleton id, rfl⟩))
    (subset_ginibreCone _ (by rw [piLiftFamily_def]; exact ⟨v, id, Set.mem_singleton id, rfl⟩))

private lemma ae_abs_pairFerromagneticNegH_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {R : ℝ} (hμR : μ (Set.Icc (-R) R)ᶜ = 0) (J : (Fin d → ℤ) → ℝ) (T : ℝ)
    (Λ : Finset (Fin d → ℤ)) :
    ∃ M : ℝ, ∀ᵐ σ ∂(Measure.pi fun _ : Λ ↦ μ), |pairFerromagneticNegH J T Λ σ| ≤ M := by
  let R₀ := max R 0
  refine ⟨|1 / (2 * T)| * ∑ i : Λ, ∑ j : Λ, |J (i.1 - j.1)| * R₀ * R₀, ?_⟩
  have hcoord : ∀ i : Λ, ∀ᵐ σ ∂(Measure.pi fun _ : Λ ↦ μ), |σ i| ≤ R₀ := fun i ↦ by
    filter_upwards [(measurePreserving_eval (fun _ : Λ ↦ μ) i).quasiMeasurePreserving.ae
      (ae_iff.mpr hμR)] with σ hσ
    rcases Set.mem_Icc.mp hσ with ⟨hlo, hhi⟩
    exact abs_le.mpr ⟨by linarith [le_max_left R 0], le_trans hhi (le_max_left R 0)⟩
  filter_upwards [ae_all_iff.mpr hcoord] with σ hσ
  dsimp [pairFerromagneticNegH]
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |∑ i : Λ, ∑ j : Λ, J (i.1 - j.1) * σ i * σ j|
      ≤ ∑ i : Λ, |∑ j : Λ, J (i.1 - j.1) * σ i * σ j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Λ, ∑ j : Λ, |J (i.1 - j.1) * σ i * σ j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Λ, ∑ j : Λ, |J (i.1 - j.1)| * R₀ * R₀ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hσ i) (abs_nonneg _)) (hσ j)
          (abs_nonneg _) (mul_nonneg (abs_nonneg _) (le_max_right R 0))

private lemma continuous_pairFerromagneticNegH (J : (Fin d → ℤ) → ℝ) (T : ℝ)
    (Λ : Finset (Fin d → ℤ)) :
    Continuous (pairFerromagneticNegH J T Λ) := by
  unfold pairFerromagneticNegH
  have hsum : ∀ (S₁ S₂ : Finset Λ),
      Continuous (fun σ : Λ → ℝ ↦ ∑ i ∈ S₁, ∑ j ∈ S₂, J (i.1 - j.1) * σ i * σ j) := by
    intro S₁ S₂
    refine Finset.induction_on S₁ continuous_const fun i s hi ih ↦ ?_
    simp only [Finset.sum_insert hi]
    refine Continuous.add ?_ ih
    refine Finset.induction_on S₂ continuous_const fun j t hj iht ↦ ?_
    simp only [Finset.sum_insert hj]
    exact ((continuous_const.mul (continuous_apply i)).mul (continuous_apply j)).add iht
  exact continuous_const.mul (hsum Finset.univ Finset.univ)

private lemma gibbsMeasure_map_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure α) [IsProbabilityMeasure ρ] {φ : α → β} (hφ : AEMeasurable φ ρ)
    (H : β → ℝ) (hH_meas : AEStronglyMeasurable H (Measure.map φ ρ))
    {M : ℝ} (hM : ∀ᵐ x ∂(Measure.map φ ρ), H x ≤ M)
    (F : β → ℝ) (hF_meas : AEStronglyMeasurable F (Measure.map φ ρ)) :
    ∫ y, F y ∂(gibbsMeasure (Measure.map φ ρ) H) =
      ∫ x, F (φ x) ∂(gibbsMeasure ρ (fun x ↦ H (φ x))) := by
  have hH_comp_meas : AEStronglyMeasurable (fun x ↦ H (φ x)) ρ := hH_meas.comp_aemeasurable hφ
  have hF_comp_meas : AEStronglyMeasurable (fun x ↦ F (φ x)) ρ := hF_meas.comp_aemeasurable hφ
  have hM_comp : ∀ᵐ x ∂ρ, H (φ x) ≤ M := ae_of_ae_map hφ hM
  have hexp_meas : AEStronglyMeasurable (fun y ↦ Real.exp (H y)) (Measure.map φ ρ) :=
    Real.continuous_exp.comp_aestronglyMeasurable hH_meas
  have hnum : ∫ y, Real.exp (H y) * F y ∂(Measure.map φ ρ) =
      ∫ x, Real.exp (H (φ x)) * F (φ x) ∂ρ :=
    integral_map hφ (hexp_meas.mul hF_meas)
  have hden : ∫ y, Real.exp (H y) ∂(Measure.map φ ρ) =
      ∫ x, Real.exp (H (φ x)) ∂ρ :=
    integral_map hφ hexp_meas
  rw [integral_gibbsMeasure_ae hH_meas hM F,
    integral_gibbsMeasure_ae hH_comp_meas hM_comp (fun x ↦ F (φ x)),
    hnum, hden]

private lemma pairFerromagneticNegH_scale (J : (Fin d → ℤ) → ℝ) {T s : ℝ} (hs : s ≠ 0)
    (Λ : Finset (Fin d → ℤ)) (τ : Λ → ℝ) :
    pairFerromagneticNegH J T Λ (fun i ↦ s * τ i) =
      pairFerromagneticNegH J (T / s ^ 2) Λ τ := by
  have hsum : (∑ i : Λ, ∑ j : Λ, J (i.1 - j.1) * (s * τ i) * (s * τ j)) =
      s ^ 2 * ∑ i : Λ, ∑ j : Λ, J (i.1 - j.1) * τ i * τ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  calc pairFerromagneticNegH J T Λ (fun i ↦ s * τ i)
      = (1 / (2 * T)) * ∑ i : Λ, ∑ j : Λ, J (i.1 - j.1) * (s * τ i) * (s * τ j) := rfl
    _ = (1 / (2 * T)) * (s ^ 2 * ∑ i : Λ, ∑ j : Λ, J (i.1 - j.1) * τ i * τ j) := by rw [hsum]
    _ = (1 / (2 * (T / s ^ 2))) * ∑ i : Λ, ∑ j : Λ, J (i.1 - j.1) * τ i * τ j := by
        field_simp [hs]
    _ = pairFerromagneticNegH J (T / s ^ 2) Λ τ := rfl

/-- Exact finite-volume scaling identity `(4.2)`: for $s > 0$ and $T > 0$,
$\langle \sigma^A \rangle_{T, \nu^{(s)}, \Lambda} =
s^{|A|} \langle \sigma^A \rangle_{T/s^2, \nu, \Lambda}$. -/
theorem pairGibbsSpinMonomial_scaleMeasure (J : (Fin d → ℤ) → ℝ) {T s : ℝ} (hs : 0 < s)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {R : ℝ} (hνR : ν (Set.Icc (-R) R)ᶜ = 0)
    (Λ : Finset (Fin d → ℤ)) (A : Finset Λ) :
    pairGibbsSpinMonomial J T (scaleMeasure ν s) Λ A =
      s ^ A.card * pairGibbsSpinMonomial J (T / s ^ 2) ν Λ A := by
  let φ : (Λ → ℝ) → (Λ → ℝ) := fun τ i ↦ s * τ i
  have hφ_meas : Measurable φ := measurable_pi_iff.mpr fun i ↦
    (measurable_const_mul s).comp (measurable_pi_apply i)
  have hpi : (Measure.pi fun _ : Λ ↦ scaleMeasure ν s) =
      Measure.map φ (Measure.pi fun _ : Λ ↦ ν) := by
    simpa [φ, scaleMeasure_def] using
      (Measure.pi_map_pi (fun _ : Λ ↦ (measurable_const_mul s).aemeasurable)).symm
  have hH_cont : Continuous (pairFerromagneticNegH J T Λ) := continuous_pairFerromagneticNegH J T Λ
  have hF_cont : Continuous (spinMonomial A) := by
    have hdef : spinMonomial A = fun σ : Λ → ℝ ↦ ∏ i ∈ A, σ i := funext fun σ ↦ spinMonomial_def A σ
    rw [hdef]
    refine Finset.induction_on A continuous_const fun i s' hi ih ↦ ?_
    simp only [Finset.prod_insert hi]
    exact (continuous_apply i).mul ih
  obtain ⟨M, hM⟩ := ae_abs_pairFerromagneticNegH_le
    (scaleMeasure_support_subset (le_of_lt hs) hνR) J T Λ
  have hM_le : ∀ᵐ σ ∂(Measure.pi fun _ : Λ ↦ scaleMeasure ν s),
      pairFerromagneticNegH J T Λ σ ≤ M :=
    hM.mono fun _ h ↦ le_trans (le_abs_self _) h
  rw [pairGibbsSpinMonomial, pairGibbsMeasure, hpi]
  rw [gibbsMeasure_map_integral (Measure.pi fun _ : Λ ↦ ν) hφ_meas.aemeasurable
    (pairFerromagneticNegH J T Λ) hH_cont.aestronglyMeasurable (hpi ▸ hM_le)
    (spinMonomial A) hF_cont.aestronglyMeasurable]
  have hH_eq : (fun τ : Λ → ℝ ↦ pairFerromagneticNegH J T Λ (φ τ)) =
      pairFerromagneticNegH J (T / s ^ 2) Λ := by
    ext τ; exact pairFerromagneticNegH_scale J hs.ne' Λ τ
  have hF_eq : (fun τ : Λ → ℝ ↦ spinMonomial A (φ τ)) =
      fun τ : Λ → ℝ ↦ s ^ A.card * spinMonomial A τ := by
    ext τ
    simp only [spinMonomial_def, φ]
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [hH_eq, hF_eq, integral_const_mul]
  rfl

/-- Exact finite-volume scaling identity `(4.2)` for the two-point correlation function. -/
theorem pairGibbsTwoPoint_scaleMeasure (J : (Fin d → ℤ) → ℝ) {T s : ℝ} (hs : 0 < s)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {R : ℝ} (hνR : ν (Set.Icc (-R) R)ᶜ = 0)
    (Λ : Finset (Fin d → ℤ)) (j : Fin d → ℤ) :
    pairGibbsTwoPoint J T (scaleMeasure ν s) Λ j =
      s ^ 2 * pairGibbsTwoPoint J (T / s ^ 2) ν Λ j := by
  dsimp [pairGibbsTwoPoint]
  split_ifs with h
  · let φ : (Λ → ℝ) → (Λ → ℝ) := fun τ i ↦ s * τ i
    have hφ_meas : Measurable φ := measurable_pi_iff.mpr fun i ↦
      (measurable_const_mul s).comp (measurable_pi_apply i)
    have hpi : (Measure.pi fun _ : Λ ↦ scaleMeasure ν s) =
        Measure.map φ (Measure.pi fun _ : Λ ↦ ν) := by
      simpa [φ, scaleMeasure_def] using
        (Measure.pi_map_pi (fun _ : Λ ↦ (measurable_const_mul s).aemeasurable)).symm
    have hH_cont : Continuous (pairFerromagneticNegH J T Λ) :=
      continuous_pairFerromagneticNegH J T Λ
    let F : (Λ → ℝ) → ℝ := fun σ ↦ σ ⟨0, h.1⟩ * σ ⟨j, h.2⟩
    have hF_cont : Continuous F := (continuous_apply _).mul (continuous_apply _)
    obtain ⟨M, hM⟩ := ae_abs_pairFerromagneticNegH_le
      (scaleMeasure_support_subset (le_of_lt hs) hνR) J T Λ
    have hM_le : ∀ᵐ σ ∂(Measure.pi fun _ : Λ ↦ scaleMeasure ν s),
        pairFerromagneticNegH J T Λ σ ≤ M :=
      hM.mono fun _ h ↦ le_trans (le_abs_self _) h
    rw [pairGibbsMeasure, hpi]
    rw [gibbsMeasure_map_integral (Measure.pi fun _ : Λ ↦ ν) hφ_meas.aemeasurable
      (pairFerromagneticNegH J T Λ) hH_cont.aestronglyMeasurable (hpi ▸ hM_le)
      F hF_cont.aestronglyMeasurable]
    have hH_eq : (fun τ : Λ → ℝ ↦ pairFerromagneticNegH J T Λ (φ τ)) =
        pairFerromagneticNegH J (T / s ^ 2) Λ := by
      ext τ; exact pairFerromagneticNegH_scale J hs.ne' Λ τ
    have hF_eq : (fun τ : Λ → ℝ ↦ F (φ τ)) =
        fun τ : Λ → ℝ ↦ s ^ 2 * F τ := by
      ext τ; dsimp [F, φ]; ring
    rw [hH_eq, hF_eq, integral_const_mul]
    rfl
  · ring

/-- Finite-volume correlation comparison `(4.3)`: if $\nu^{(s)} \triangleleft \mu$ with $s > 0$,
then for every ferromagnetic pair interaction $J \ge 0$, temperature $T > 0$, finite set
$\Lambda \subset \mathbb{Z}^d$, and $A \subseteq \Lambda$, $s^{|A|} \langle \sigma^A
\rangle_{T/s^2, \nu, \Lambda} \le \langle \sigma^A \rangle_{T, \mu, \Lambda}$. -/
theorem pairGibbsSpinMonomial_ge_of_wellsDominatesReal_scaleMeasure
    {J : (Fin d → ℤ) → ℝ} (hJ : ∀ x, 0 ≤ J x) {T s : ℝ} (hT : 0 < T) (hs : 0 < s)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Rμ Rν : ℝ} (hμR : μ (Set.Icc (-Rμ) Rμ)ᶜ = 0) (hνR : ν (Set.Icc (-Rν) Rν)ᶜ = 0)
    (hW : WellsDominatesReal (scaleMeasure ν s) μ)
    (Λ : Finset (Fin d → ℤ)) (A : Finset Λ) :
    s ^ A.card * pairGibbsSpinMonomial J (T / s ^ 2) ν Λ A ≤
      pairGibbsSpinMonomial J T μ Λ A := by
  rw [← pairGibbsSpinMonomial_scaleMeasure J hs hνR Λ A]
  have hW_cone := wellsDominates_ginibreCone
    (wellsDominates_pi fun _ : Λ ↦ wellsDominatesReal_def.mp hW)
  rcases ae_abs_pairFerromagneticNegH_le
    (scaleMeasure_support_subset (le_of_lt hs) hνR) J T Λ with ⟨Mν, hMν⟩
  rcases ae_abs_pairFerromagneticNegH_le hμR J T Λ with ⟨Mμ, hMμ⟩
  have hH_idem : pairFerromagneticNegH J T Λ ∈
      ginibreCone (ginibreCone (piLiftFamily (fun _ : Λ ↦ ({id} : Set (ℝ → ℝ))))) := by
    rw [ginibreCone_idem]; exact pairFerromagneticNegH_mem_cone hJ hT Λ
  have hF_cone : spinMonomial A ∈
      ginibreCone (piLiftFamily (fun _ : Λ ↦ ({id} : Set (ℝ → ℝ)))) := by
    have hdef : spinMonomial A = fun σ : Λ → ℝ ↦ ∏ i ∈ A, σ i := funext fun σ ↦ spinMonomial_def A σ
    rw [hdef]
    have hpi : (fun σ : Λ → ℝ ↦ ∏ i ∈ A, σ i) = ∏ i ∈ A, fun σ : Λ → ℝ ↦ σ i := by ext σ; simp
    rw [hpi]
    exact prod_mem_ginibreCone A fun i _ ↦
      subset_ginibreCone _ (by rw [piLiftFamily_def]; exact ⟨i, id, Set.mem_singleton id, rfl⟩)
  exact integral_le_of_wellsDominates
    (wellsDominates_gibbsMeasure_ae hW_cone hH_idem
      (hMν.mono fun _ h ↦ le_trans h (le_max_left Mν Mμ))
      (hMμ.mono fun _ h ↦ le_trans h (le_max_right Mν Mμ)))
    hF_cone

/-- Finite-volume two-point comparison `(4.3)` under $\nu^{(s)} \triangleleft \mu$. -/
theorem pairGibbsTwoPoint_ge_of_wellsDominatesReal_scaleMeasure
    {J : (Fin d → ℤ) → ℝ} (hJ : ∀ x, 0 ≤ J x) {T s : ℝ} (hT : 0 < T) (hs : 0 < s)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Rμ Rν : ℝ} (hμR : μ (Set.Icc (-Rμ) Rμ)ᶜ = 0) (hνR : ν (Set.Icc (-Rν) Rν)ᶜ = 0)
    (hW : WellsDominatesReal (scaleMeasure ν s) μ)
    (Λ : Finset (Fin d → ℤ)) (j : Fin d → ℤ) :
    s ^ 2 * pairGibbsTwoPoint J (T / s ^ 2) ν Λ j ≤
      pairGibbsTwoPoint J T μ Λ j := by
  rw [← pairGibbsTwoPoint_scaleMeasure J hs hνR Λ j]
  dsimp [pairGibbsTwoPoint]
  split_ifs with h
  · have hW_cone := wellsDominates_ginibreCone
      (wellsDominates_pi fun _ : Λ ↦ wellsDominatesReal_def.mp hW)
    rcases ae_abs_pairFerromagneticNegH_le
      (scaleMeasure_support_subset (le_of_lt hs) hνR) J T Λ with ⟨Mν, hMν⟩
    rcases ae_abs_pairFerromagneticNegH_le hμR J T Λ with ⟨Mμ, hMμ⟩
    have hH_idem : pairFerromagneticNegH J T Λ ∈
        ginibreCone (ginibreCone (piLiftFamily (fun _ : Λ ↦ ({id} : Set (ℝ → ℝ))))) := by
      rw [ginibreCone_idem]; exact pairFerromagneticNegH_mem_cone hJ hT Λ
    exact integral_le_of_wellsDominates
      (wellsDominates_gibbsMeasure_ae hW_cone hH_idem
        (hMν.mono fun _ h ↦ le_trans h (le_max_left Mν Mμ))
        (hMμ.mono fun _ h ↦ le_trans h (le_max_right Mν Mμ)))
      (twoPoint_prod_mem_cone Λ ⟨0, h.1⟩ ⟨j, h.2⟩)
  · exact le_rfl

/-- Non-negativity of finite-volume two-point correlations (GKS-I). -/
theorem pairGibbsTwoPoint_nonneg {J : (Fin d → ℤ) → ℝ} (hJ : ∀ x, 0 ≤ J x) {T : ℝ} (hT : 0 < T)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ_even : IsEvenMeasure μ)
    {R : ℝ} (hμR : μ (Set.Icc (-R) R)ᶜ = 0)
    (Λ : Finset (Fin d → ℤ)) (j : Fin d → ℤ) :
    0 ≤ pairGibbsTwoPoint J T μ Λ j := by
  have hb0_wells : WellsDominatesReal (scaleMeasure (bernoulliMeasure 0) 1) μ := by
    rw [scaleMeasure_one, wellsDominatesReal_bernoulliMeasure_left_iff hμ_even hμR le_rfl]
    intro k
    refine integral_nonneg fun x ↦ ?_
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, ← pow_mul]
    exact Even.pow_nonneg ⟨2 * k + 1, by ring⟩ x
  have hb0_val : pairGibbsTwoPoint J (T / 1 ^ 2) (bernoulliMeasure 0) Λ j = 0 := by
    dsimp [pairGibbsTwoPoint]
    split_ifs with h
    · have hH_cont : Continuous (pairFerromagneticNegH J (T / 1 ^ 2) Λ) :=
        continuous_pairFerromagneticNegH J (T / 1 ^ 2) Λ
      obtain ⟨M, hM⟩ := ae_abs_pairFerromagneticNegH_le
        (bernoulliMeasure_support_subset le_rfl) J (T / 1 ^ 2) Λ
      have hM_le : ∀ᵐ σ ∂(Measure.pi fun _ : Λ ↦ bernoulliMeasure 0),
          pairFerromagneticNegH J (T / 1 ^ 2) Λ σ ≤ M :=
        hM.mono fun _ hx ↦ le_trans (le_abs_self _) hx
      rw [pairGibbsMeasure, integral_gibbsMeasure_ae hH_cont.aestronglyMeasurable hM_le]
      have hae0 : ∀ᵐ σ ∂(Measure.pi fun _ : Λ ↦ bernoulliMeasure 0),
          Real.exp (pairFerromagneticNegH J (T / 1 ^ 2) Λ σ) * (σ ⟨0, h.1⟩ * σ ⟨j, h.2⟩) = 0 := by
        have heval := (measurePreserving_eval (fun _ : Λ ↦ bernoulliMeasure 0)
          ⟨0, h.1⟩).quasiMeasurePreserving.ae (ae_iff.mpr (bernoulliMeasure_support_subset le_rfl))
        filter_upwards [heval] with σ hσ
        rcases Set.mem_Icc.mp hσ with ⟨hlo, hhi⟩
        have h0 : σ ⟨0, h.1⟩ = 0 := le_antisymm (by linarith) (by linarith)
        simp [h0]
      rw [integral_eq_zero_of_ae hae0, mul_zero]
    · rfl
  have hcomp := pairGibbsTwoPoint_ge_of_wellsDominatesReal_scaleMeasure
    hJ hT zero_lt_one hμR (bernoulliMeasure_support_subset le_rfl) hb0_wells Λ j
  rw [hb0_val, mul_zero] at hcomp
  exact hcomp

/-- Uniform upper bound `pairGibbsTwoPoint J T μ Λ j ≤ (max R 0) ^ 2` for measures supported on
`[-R, R]`. -/
theorem pairGibbsTwoPoint_le_sq (J : (Fin d → ℤ) → ℝ) (T : ℝ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {R : ℝ} (hμR : μ (Set.Icc (-R) R)ᶜ = 0)
    (Λ : Finset (Fin d → ℤ)) (j : Fin d → ℤ) :
    pairGibbsTwoPoint J T μ Λ j ≤ (max R 0) ^ 2 := by
  dsimp [pairGibbsTwoPoint]
  split_ifs with h
  · let R₀ := max R 0
    have hH_cont : Continuous (pairFerromagneticNegH J T Λ) :=
      continuous_pairFerromagneticNegH J T Λ
    let F : (Λ → ℝ) → ℝ := fun σ ↦ σ ⟨0, h.1⟩ * σ ⟨j, h.2⟩
    have hF_cont : Continuous F := (continuous_apply _).mul (continuous_apply _)
    obtain ⟨M, hM⟩ := ae_abs_pairFerromagneticNegH_le hμR J T Λ
    have hM_le : ∀ᵐ σ ∂(Measure.pi fun _ : Λ ↦ μ), pairFerromagneticNegH J T Λ σ ≤ M :=
      hM.mono fun _ hx ↦ le_trans (le_abs_self _) hx
    have hC : ∀ᵐ σ ∂(Measure.pi fun _ : Λ ↦ μ), |F σ| ≤ R₀ ^ 2 := by
      have hcoord : ∀ i : Λ, ∀ᵐ σ ∂(Measure.pi fun _ : Λ ↦ μ), |σ i| ≤ R₀ := fun i ↦ by
        filter_upwards [(measurePreserving_eval (fun _ : Λ ↦ μ) i).quasiMeasurePreserving.ae
          (ae_iff.mpr hμR)] with σ hσ
        rcases Set.mem_Icc.mp hσ with ⟨hlo, hhi⟩
        exact abs_le.mpr ⟨by linarith [le_max_left R 0], le_trans hhi (le_max_left R 0)⟩
      filter_upwards [hcoord ⟨0, h.1⟩, hcoord ⟨j, h.2⟩] with σ h1 h2
      dsimp [F]; rw [abs_mul, sq]
      exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right R 0)
    have hexp_meas : AEStronglyMeasurable
        (fun σ : Λ → ℝ ↦ Real.exp (pairFerromagneticNegH J T Λ σ))
        (Measure.pi fun _ : Λ ↦ μ) :=
      Real.continuous_exp.comp_aestronglyMeasurable hH_cont.aestronglyMeasurable
    have hexp_int : Integrable
        (fun σ : Λ → ℝ ↦ Real.exp (pairFerromagneticNegH J T Λ σ))
        (Measure.pi fun _ : Λ ↦ μ) := by
      refine (integrable_const (Real.exp M)).mono' hexp_meas ?_
      filter_upwards [hM_le] with σ hσ
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr hσ
    have hexpF_int : Integrable
        (fun σ : Λ → ℝ ↦ Real.exp (pairFerromagneticNegH J T Λ σ) * F σ)
        (Measure.pi fun _ : Λ ↦ μ) := by
      refine (integrable_const (Real.exp M * R₀ ^ 2)).mono'
        (hexp_meas.mul hF_cont.aestronglyMeasurable) ?_
      filter_upwards [hM_le, hC] with σ hσ hFσ
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (Real.exp_le_exp.mpr hσ) hFσ (abs_nonneg _) (Real.exp_nonneg _)
    rw [pairGibbsMeasure, integral_gibbsMeasure_ae hH_cont.aestronglyMeasurable hM_le F]
    have hnum_le :
        (∫ σ, Real.exp (pairFerromagneticNegH J T Λ σ) * F σ ∂(Measure.pi fun _ : Λ ↦ μ)) ≤
          (∫ σ, Real.exp (pairFerromagneticNegH J T Λ σ) ∂(Measure.pi fun _ : Λ ↦ μ)) *
            R₀ ^ 2 := by
      rw [← integral_mul_const]
      refine integral_mono_ae hexpF_int (hexp_int.mul_const _) ?_
      filter_upwards [hC] with σ hFσ
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hFσ) (Real.exp_nonneg _)
    have hZ_nonneg : 0 ≤ ∫ σ, Real.exp (pairFerromagneticNegH J T Λ σ)
        ∂(Measure.pi fun _ : Λ ↦ μ) :=
      integral_nonneg fun _ ↦ Real.exp_nonneg _
    calc (∫ σ, Real.exp (pairFerromagneticNegH J T Λ σ) ∂(Measure.pi fun _ : Λ ↦ μ))⁻¹ *
          (∫ σ, Real.exp (pairFerromagneticNegH J T Λ σ) * F σ ∂(Measure.pi fun _ : Λ ↦ μ))
        ≤ (∫ σ, Real.exp (pairFerromagneticNegH J T Λ σ) ∂(Measure.pi fun _ : Λ ↦ μ))⁻¹ *
            ((∫ σ, Real.exp (pairFerromagneticNegH J T Λ σ) ∂(Measure.pi fun _ : Λ ↦ μ)) *
              R₀ ^ 2) :=
          mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr hZ_nonneg)
      _ ≤ R₀ ^ 2 := by
          rw [← mul_assoc]
          exact mul_le_of_le_one_left (sq_nonneg _) (inv_mul_le_one)
  · exact sq_nonneg _

end PairInteractions

/-! ### Infinite-volume two-point correlations and Proposition 4.1 -/

section TransitionTemperatures

variable {d : ℕ}

/-- Infinite-volume free-boundary-condition two-point correlation
$\langle \sigma_0 \sigma_j \rangle_{T,\mu} =
\sup_{\Lambda \Subset \mathbb{Z}^d} \langle \sigma_0 \sigma_j \rangle_{T,\mu,\Lambda}$. -/
def twoPointFreeBC (J : (Fin d → ℤ) → ℝ) (T : ℝ) (μ : Measure ℝ) (j : Fin d → ℤ) : ℝ :=
  ⨆ Λ : Finset (Fin d → ℤ), pairGibbsTwoPoint J T μ Λ j

/-- Definitional unfolding of `twoPointFreeBC`. -/
theorem twoPointFreeBC_def (J : (Fin d → ℤ) → ℝ) (T : ℝ) (μ : Measure ℝ) (j : Fin d → ℤ) :
    twoPointFreeBC J T μ j = ⨆ Λ : Finset (Fin d → ℤ), pairGibbsTwoPoint J T μ Λ j := by
  rfl

/-- Non-negativity of the infinite-volume free-BC two-point correlation function. -/
theorem twoPointFreeBC_nonneg {J : (Fin d → ℤ) → ℝ} (hJ : ∀ x, 0 ≤ J x) {T : ℝ} (hT : 0 < T)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ_even : IsEvenMeasure μ)
    {R : ℝ} (hμR : μ (Set.Icc (-R) R)ᶜ = 0) (j : Fin d → ℤ) :
    0 ≤ twoPointFreeBC J T μ j := by
  have hbdd : BddAbove (Set.range fun Λ : Finset (Fin d → ℤ) ↦ pairGibbsTwoPoint J T μ Λ j) :=
    ⟨(max R 0) ^ 2, by rintro _ ⟨Λ, rfl⟩; exact pairGibbsTwoPoint_le_sq J T hμR Λ j⟩
  exact (pairGibbsTwoPoint_nonneg hJ hT hμ_even hμR ∅ j).trans (le_ciSup hbdd ∅)

/-- Infinite-volume two-point comparison `(4.3)` under $\nu^{(s)} \triangleleft \mu$:
$s^2 \langle \sigma_0 \sigma_j \rangle_{T/s^2, \nu} \le
\langle \sigma_0 \sigma_j \rangle_{T, \mu}$. -/
theorem twoPointFreeBC_ge_of_wellsDominatesReal_scaleMeasure
    {J : (Fin d → ℤ) → ℝ} (hJ : ∀ x, 0 ≤ J x) {T s : ℝ} (hT : 0 < T) (hs : 0 < s)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Rμ Rν : ℝ} (hμR : μ (Set.Icc (-Rμ) Rμ)ᶜ = 0) (hνR : ν (Set.Icc (-Rν) Rν)ᶜ = 0)
    (hW : WellsDominatesReal (scaleMeasure ν s) μ) (j : Fin d → ℤ) :
    s ^ 2 * twoPointFreeBC J (T / s ^ 2) ν j ≤ twoPointFreeBC J T μ j := by
  have hbdd_μ : BddAbove (Set.range fun Λ : Finset (Fin d → ℤ) ↦ pairGibbsTwoPoint J T μ Λ j) :=
    ⟨(max Rμ 0) ^ 2, by rintro _ ⟨Λ, rfl⟩; exact pairGibbsTwoPoint_le_sq J T hμR Λ j⟩
  have hbdd_ν :
      BddAbove (Set.range fun Λ : Finset (Fin d → ℤ) ↦ pairGibbsTwoPoint J (T / s ^ 2) ν Λ j) :=
    ⟨(max Rν 0) ^ 2, by rintro _ ⟨Λ, rfl⟩; exact pairGibbsTwoPoint_le_sq J (T / s ^ 2) hνR Λ j⟩
  rw [twoPointFreeBC, Real.mul_iSup_of_nonneg (sq_nonneg s)]
  refine ciSup_le fun Λ ↦ ?_
  exact (pairGibbsTwoPoint_ge_of_wellsDominatesReal_scaleMeasure hJ hT hs hμR hνR hW Λ j).trans
    (le_ciSup hbdd_μ Λ)

/-- Set of positive temperatures $T > 0$ at which the infinite-volume free-BC two-point
correlation decays as $|j| \to \infty$ (`(4.1)`). -/
def highTempDecaySet (J : (Fin d → ℤ) → ℝ) (μ : Measure ℝ) : Set ℝ :=
  {T : ℝ | 0 < T ∧ Tendsto (twoPointFreeBC J T μ) cofinite (nhds 0)}

/-- Definitional unfolding of `highTempDecaySet`. -/
theorem highTempDecaySet_def (J : (Fin d → ℤ) → ℝ) (μ : Measure ℝ) :
    highTempDecaySet J μ =
      {T : ℝ | 0 < T ∧ Tendsto (twoPointFreeBC J T μ) cofinite (nhds 0)} := by
  rfl

/-- Transition temperature $T_c(\mu)$ defined via `(4.1)` as the infimum of positive temperatures
at which $\lim_{j \to \infty} \langle \sigma_0 \sigma_j \rangle_{T,\mu} = 0$. -/
def criticalTemp (J : (Fin d → ℤ) → ℝ) (μ : Measure ℝ) : ℝ :=
  sInf (highTempDecaySet J μ)

/-- Definitional unfolding of `criticalTemp`. -/
theorem criticalTemp_def (J : (Fin d → ℤ) → ℝ) (μ : Measure ℝ) :
    criticalTemp J μ = sInf (highTempDecaySet J μ) := by
  rfl

/-- `criticalTemp J μ` is always non-negative. -/
theorem criticalTemp_nonneg (J : (Fin d → ℤ) → ℝ) (μ : Measure ℝ) :
    0 ≤ criticalTemp J μ :=
  Real.sInf_nonneg fun _ hT ↦ le_of_lt hT.1

/-- Proposition 4.1 (`(4.4)`): if $\nu^{(s)} \triangleleft \mu$ for two compactly supported
even probability measures $\mu, \nu$ with $s > 0$, then $T_c(\mu) \ge s^2 T_c(\nu)$. -/
theorem criticalTemp_ge_of_wellsDominatesReal_scaleMeasure
    {J : (Fin d → ℤ) → ℝ} (hJ : ∀ x, 0 ≤ J x) {s : ℝ} (hs : 0 < s)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν_even : IsEvenMeasure ν)
    {Rμ Rν : ℝ} (hμR : μ (Set.Icc (-Rμ) Rμ)ᶜ = 0) (hνR : ν (Set.Icc (-Rν) Rν)ᶜ = 0)
    (hW : WellsDominatesReal (scaleMeasure ν s) μ)
    (hdecay : (highTempDecaySet J μ).Nonempty) :
    (highTempDecaySet J ν).Nonempty ∧ s ^ 2 * criticalTemp J ν ≤ criticalTemp J μ := by
  have hmem : ∀ T ∈ highTempDecaySet J μ, T / s ^ 2 ∈ highTempDecaySet J ν := by
    rintro T ⟨hT_pos, hT_lim⟩
    have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs
    refine ⟨div_pos hT_pos hs2_pos, ?_⟩
    have hlow : ∀ j : Fin d → ℤ, 0 ≤ twoPointFreeBC J (T / s ^ 2) ν j := fun j ↦
      twoPointFreeBC_nonneg hJ (div_pos hT_pos hs2_pos) hν_even hνR j
    have hhigh : ∀ j : Fin d → ℤ,
        twoPointFreeBC J (T / s ^ 2) ν j ≤ (s ^ 2)⁻¹ * twoPointFreeBC J T μ j := fun j ↦ by
      have hcomp := twoPointFreeBC_ge_of_wellsDominatesReal_scaleMeasure hJ hT_pos hs hμR hνR hW j
      rw [inv_mul_eq_div, le_div_iff₀' hs2_pos]
      exact hcomp
    have hlim_rhs : Tendsto (fun j : Fin d → ℤ ↦ (s ^ 2)⁻¹ * twoPointFreeBC J T μ j)
        cofinite (nhds 0) := by
      simpa using hT_lim.const_mul ((s ^ 2)⁻¹)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs hlow hhigh
  rcases hdecay with ⟨T₀, hT₀⟩
  refine ⟨⟨T₀ / s ^ 2, hmem T₀ hT₀⟩, ?_⟩
  have hbdd_ν : BddBelow (highTempDecaySet J ν) := ⟨0, fun _ hT ↦ le_of_lt hT.1⟩
  have hle_all : ∀ T ∈ highTempDecaySet J μ, s ^ 2 * criticalTemp J ν ≤ T := by
    intro T hT
    have hle : criticalTemp J ν ≤ T / s ^ 2 := csInf_le hbdd_ν (hmem T hT)
    rw [le_div_iff₀' (sq_pos_of_pos hs)] at hle
    exact hle
  exact le_csInf ⟨T₀, hT₀⟩ hle_all

/-- Proposition 4.1 (`(4.5)`): for any compactly supported even probability measure
$\mu \ne \delta_0$, $T_c(\mu) \ge T_-(\mu)^2 T_c(b_1)$. -/
theorem criticalTemp_ge_wellsLowerThreshold_sq_mul
    {J : (Fin d → ℤ) → ℝ} (hJ : ∀ x, 0 ≤ J x)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ_even : IsEvenMeasure μ)
    {R : ℝ} (hμR : μ (Set.Icc (-R) R)ᶜ = 0) (hne0 : μ ≠ Measure.dirac 0)
    (hdecay : (highTempDecaySet J μ).Nonempty) :
    (highTempDecaySet J (bernoulliMeasure 1)).Nonempty ∧
      (wellsLowerThreshold μ) ^ 2 * criticalTemp J (bernoulliMeasure 1) ≤ criticalTemp J μ := by
  have hcomp := wells_comparison_theorem hμ_even hμR hne0
  have hT_pos : 0 < wellsLowerThreshold μ := hcomp.1
  have hW : WellsDominatesReal (scaleMeasure (bernoulliMeasure 1) (wellsLowerThreshold μ)) μ := by
    rw [← bernoulliMeasure_eq_scaleMeasure]
    exact (hcomp.2.2.2.1 (le_of_lt hT_pos)).mpr le_rfl
  exact criticalTemp_ge_of_wellsDominatesReal_scaleMeasure hJ hT_pos
    (isEvenMeasure_bernoulliMeasure 1) hμR (bernoulliMeasure_support_subset zero_le_one) hW hdecay

/-- Proposition 4.1 (`(4.6)`): if $T_-$ is canonical for $\mu$, then
$T_c(\mu) \ge \langle x^2 \rangle_\mu T_c(b_1)$. -/
theorem criticalTemp_ge_second_moment_mul
    {J : (Fin d → ℤ) → ℝ} (hJ : ∀ x, 0 ≤ J x)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ_even : IsEvenMeasure μ)
    {R : ℝ} (hμR : μ (Set.Icc (-R) R)ᶜ = 0) (hne0 : μ ≠ Measure.dirac 0)
    (hcan : IsCanonicalLowerBound μ)
    (hdecay : (highTempDecaySet J μ).Nonempty) :
    (∫ x, x ^ 2 ∂μ) * criticalTemp J (bernoulliMeasure 1) ≤ criticalTemp J μ := by
  rw [← (isCanonicalLowerBound_def μ).mp hcan]
  exact (criticalTemp_ge_wellsLowerThreshold_sq_mul hJ hμ_even hμR hne0 hdecay).2

/-- Upper bound on $T_c(\mu)$ from the upper Wells threshold $T_+(\mu)$:
$T_c(\mu) \le T_+(\mu)^2 T_c(b_1)$. -/
theorem criticalTemp_le_wellsUpperThreshold_sq_mul
    {J : (Fin d → ℤ) → ℝ} (hJ : ∀ x, 0 ≤ J x)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ_even : IsEvenMeasure μ)
    {R : ℝ} (hμR : μ (Set.Icc (-R) R)ᶜ = 0) (hne0 : μ ≠ Measure.dirac 0)
    (hdecay : (highTempDecaySet J (bernoulliMeasure 1)).Nonempty) :
    (highTempDecaySet J μ).Nonempty ∧
      criticalTemp J μ ≤ (wellsUpperThreshold μ) ^ 2 * criticalTemp J (bernoulliMeasure 1) := by
  have hcomp := wells_comparison_theorem hμ_even hμR hne0
  have hT_pos : 0 < wellsUpperThreshold μ := hcomp.2.1
  have hW : WellsDominatesReal (scaleMeasure μ (wellsUpperThreshold μ)⁻¹) (bernoulliMeasure 1) := by
    have hW1 : WellsDominatesReal μ (bernoulliMeasure (wellsUpperThreshold μ)) :=
      (hcomp.2.2.1 (le_of_lt hT_pos)).mpr le_rfl
    have hscale := (wellsDominatesReal_scaleMeasure_iff
      (by
        rw [hasFiniteMoments_def]; rintro f hf; rw [Set.mem_singleton_iff.mp hf]
        let R₀ := max R 0
        refine ⟨aestronglyMeasurable_id, fun m ↦
          (integrable_const (R₀ ^ m)).mono' (aestronglyMeasurable_id.norm.pow m) ?_⟩
        filter_upwards [ae_iff.mpr hμR] with x hx
        rcases Set.mem_Icc.mp hx with ⟨hlo, hhi⟩
        have habs : |x| ≤ R₀ :=
          abs_le.mpr ⟨by linarith [le_max_left R 0], le_trans hhi (le_max_left R 0)⟩
        simp only [id_eq, Real.norm_eq_abs, abs_pow, abs_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs m)
      (hasFiniteMoments_bernoulliMeasure (wellsUpperThreshold μ))
      (inv_pos.mpr hT_pos)).mpr hW1
    have hb_eq : scaleMeasure (bernoulliMeasure (wellsUpperThreshold μ)) (wellsUpperThreshold μ)⁻¹ =
        bernoulliMeasure 1 := by
      rw [bernoulliMeasure_eq_scaleMeasure, scaleMeasure_mul,
        inv_mul_cancel₀ hT_pos.ne', scaleMeasure_one]
    rwa [hb_eq] at hscale
  have hres := criticalTemp_ge_of_wellsDominatesReal_scaleMeasure hJ (inv_pos.mpr hT_pos)
    hμ_even (bernoulliMeasure_support_subset zero_le_one) hμR hW hdecay
  refine ⟨hres.1, ?_⟩
  have hle := hres.2
  rw [inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos hT_pos)] at hle
  exact hle

end TransitionTemperatures

end Papers.arxiv_2201_10128
