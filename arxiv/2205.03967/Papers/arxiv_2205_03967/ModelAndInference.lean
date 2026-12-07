module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Flint, Nick Golding, Peter Vesk, Yan
   Wang, Aihua Xia, "The saturated pairwise interaction Gibbs point process as a joint species
   distribution model", arXiv:2205.03967 (v2), https://arxiv.org/abs/2205.03967, DOI:
   https://doi.org/10.1111/rssc.12596. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.ExponentialFamily.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Sym.Sym2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2205_03967.Potentials

/-!
# Gibbs Model Density, Pairwise Reduction, Exponential Family, and Papangelou Intensity

Formalizes the saturated pairwise interaction Gibbs point process density (`eq:ModelJanossy`, §2.3),
the unordered-pair $N = \infty$ pairwise interaction limit (`eq:PairwiseInteractionFunctions`,
§2.4), the non-interacting Poisson and multivariate Geyer special cases (§2.5), the concatenated
exponential-family representation and logistic regression link for Baddeley et al. (2014) inference
(`eq:ExponentialFamilyJanossy`, `eq:ExponentialFamilyPapangelou`, §3.1), the explicit Papangelou
conditional intensity formula (`eq:ModelPapangelou`, Supplementary §1), and the average
inhomogeneous cross $L$-function (`eq:AverageLFunction`, §6.3) from `arXiv:2205.03967v2`.

## Main declarations

- `Papers.«arxiv-2205.03967».IsSymmetricMatrix`, `HasBoundedCovariates`,
  `covariateLogIntensity`, `modelLogWeight`, `modelDensity`, `papangelouIntensity`: §2.3 Gibbs
  density $j(\omega)$ (`eq:ModelJanossy`) and Papangelou conditional intensity $\pi(z, \omega)$.
- `Papers.«arxiv-2205.03967».distinctPairs`, `markedPairwiseInteractionFun`,
  `unmarkedPairwiseInteractionFun`, `modelDensity_product_eq`,
  `modelDensity_product_max_marked_eq_of_nonneg`, `modelDensity_product_min_marked_eq_of_nonpos`,
  `exists_counterexample_product_max_rewrite`, `modelDensity_marked_unsaturated_eq_pairwise`,
  `modelDensity_unmarked_unsaturated_eq_pairwise`: product expansion of $j(\omega)$, sign-dependent
  $\max_\eta / \min_\eta$ pull-out identities and negative-interaction counterexample, and exact
  $N = \infty$ (unsaturated $|\omega| \le N$) reduction over unordered distinct pairs
  `distinctPairs ω` (`eq:PairwiseInteractionFunctions`, §2.4).
- `Papers.«arxiv-2205.03967».modelDensity_of_zero_interactions`,
  `papangelouIntensity_of_zero_interactions`, `modelDensity_multivariateGeyer`: non-interacting
  inhomogeneous Poisson and multivariate Geyer specializations (§2.5.1–§2.5.2).
- `Papers.«arxiv-2205.03967».expFamilyDim`, `statT0`, `statS`, `statShort`, `statMed`,
  `expFamilyTheta`, `expFamilyStat`, `expFamilyDeltaStat`, `modelDensity_eq_exponentialFamily`,
  `modelDensity_eq_expFamilyIntegrand`, `papangelouIntensity_eq_exponentialFamily`,
  `logisticLink_papangelouIntensity`, `log_odds_papangelouIntensity`: concatenated
  exponential-family representation via `ProbabilityTheory.expFamilyIntegrand` and
  (`subsec:logistic`, `eq:ExponentialFamilyJanossy`, `eq:ExponentialFamilyPapangelou`).
- `Papers.«arxiv-2205.03967».modelLogWeight_insert_sub`, `papangelouIntensity_explicit`: explicit
  Papangelou conditional intensity formula (`eq:ModelPapangelou`, Supplementary §1).
- `Papers.«arxiv-2205.03967».averageLFunction`, `averageLFunction_eq`,
  `averageLFunction_id_eq_zero`: average cross inhomogeneous $L$-function (`eq:AverageLFunction`,
  §6.3).

## Source correspondence

- `main.tex`:
  - §2.3, `\label{eq:ModelJanossy}` (lines 345–371): `IsSymmetricMatrix`, `HasBoundedCovariates`,
    `covariateLogIntensity`, `modelLogWeight`, `modelDensity`, `papangelouIntensity`.
  - §2.4, `\label{eq:PairwiseInteractionFunctions}` (lines 409–443): `distinctPairs`,
    `markedPairwiseInteractionFun`, `unmarkedPairwiseInteractionFun`, `combinedLogPotential`,
    `modelDensity_product_eq`, `modelDensity_product_max_marked_eq_of_nonneg`,
    `modelDensity_product_min_marked_eq_of_nonpos`, `exists_counterexample_product_max_rewrite`,
    `modelDensity_marked_unsaturated_eq_pairwise`, `modelDensity_unmarked_unsaturated_eq_pairwise`.
  - §2.5.1–§2.5.2 (lines 444–474): `modelDensity_of_zero_interactions`,
    `papangelouIntensity_of_zero_interactions`, `modelDensity_multivariateGeyer`.
  - §3.1, `\label{subsec:logistic}`, `\label{eq:ExponentialFamilyJanossy}`,
    `\label{eq:ExponentialFamilyPapangelou}` (lines 478–526): `expFamilyDim`, `statT0`, `statS`,
    `statShort`, `statMed`, `expFamilyTheta`, `expFamilyStat`, `expFamilyDeltaStat`,
    `modelDensity_eq_exponentialFamily`, `modelDensity_eq_expFamilyIntegrand`,
    `papangelouIntensity_eq_exponentialFamily`, `logisticLink_papangelouIntensity`,
    `log_odds_papangelouIntensity`.
  - §6.3, `\label{subsec:BCI}`, `\label{eq:AverageLFunction}` (lines 1107–1180):
    `averageLFunction`, `averageLFunction_eq`, `averageLFunction_id_eq_zero`.
- `supplementary_material.tex`:
  - §1, `\label{eq:ModelPapangelou}` (lines 57–93): `modelLogWeight_insert_sub`,
    `papangelouIntensity_explicit`.

## Formalization notes

- In `main.tex` §2.4 (lines 415–421), the unnumbered display pulls $\max_\eta$ outside
  $\exp(\alpha_{i_1, i_2} \sum \varphi)$ and $\exp(\gamma_{i_1, i_2} \sum \psi)$; this is valid for
  $\alpha_{i_1, i_2}, \gamma_{i_1, i_2} \ge 0$ (`modelDensity_product_max_marked_eq_of_nonneg`) but
  requires $\min_\eta$ when interaction coefficients are negative
  (`modelDensity_product_min_marked_eq_of_nonpos`, refuted at $\alpha = -1$ by
  `exists_counterexample_product_max_rewrite`). Also `main.tex` line 491 writes $n$ for the
  covariate count $K$ in $\theta_1$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2205_03967

open Finset MeasureTheory ProbabilityTheory Real

/-! ### §2.3 Model assumptions, Gibbs density, and Papangelou conditional intensity -/

/-- A square matrix $M : \mathrm{Fin}\ p \to \mathrm{Fin}\ p \to \mathbb{R}$ is symmetric if
$M_{i_1, i_2} = M_{i_2, i_1}$ for all $i_1, i_2$ (`main.tex` §2.3, items 6–7). -/
def IsSymmetricMatrix {p : ℕ} (M : Fin p → Fin p → ℝ) : Prop :=
  ∀ i₁ i₂ : Fin p, M i₁ i₂ = M i₂ i₁

@[simp]
theorem isSymmetricMatrix_iff {p : ℕ} (M : Fin p → Fin p → ℝ) :
    IsSymmetricMatrix M ↔ ∀ i₁ i₂ : Fin p, M i₁ i₂ = M i₂ i₁ := Iff.rfl

/-- Environmental covariates $X_1, \dots, X_K$ are bounded on the observation region
$W \subseteq \mathbb{R}^2$ (`main.tex` §2.3, item 2). -/
def HasBoundedCovariates {K : ℕ} (W : Set Plane) (X : Fin K → Plane → ℝ) : Prop :=
  ∀ k : Fin K, ∃ B : ℝ, ∀ x ∈ W, |X k x| ≤ B

@[simp]
theorem hasBoundedCovariates_iff {K : ℕ} (W : Set Plane) (X : Fin K → Plane → ℝ) :
    HasBoundedCovariates W X ↔ ∀ k : Fin K, ∃ B : ℝ, ∀ x ∈ W, |X k x| ≤ B := Iff.rfl

/-- Linear environmental log-intensity $\beta_{i, 0} + \sum_{k=1}^K \beta_{i, k} X_k(x)$ for
species $i$ at location $x \in \mathbb{R}^2$. -/
def covariateLogIntensity {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (x : Plane) (i : Fin p) : ℝ :=
  β₀ i + ∑ k : Fin K, β i k * X k x

theorem covariateLogIntensity_def {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (x : Plane) (i : Fin p) :
    covariateLogIntensity β₀ X β x i = β₀ i + ∑ k : Fin K, β i k * X k x := (rfl)

/-- Exponent of the Gibbs density (`main.tex` eq. (1), `\label{eq:ModelJanossy}`):
$$\sum_{(x, i, m) \in \omega} \Bigl(\beta_{i, 0} + \sum_{k=1}^K \beta_{i, k} X_k(x)\Bigr)
  + \sum_{i_2=1}^p \sum_{z \in \omega} \alpha_{i_1, i_2} u(z, (\omega \setminus \{z\})_{i_2})
  + \sum_{i_2=1}^p \sum_{z \in \omega} \gamma_{i_1, i_2} v(z, (\omega \setminus \{z\})_{i_2}).$$ -/
noncomputable def modelLogWeight {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (ω : Finset (Individual p)) : ℝ :=
  by
    classical
    exact (∑ z ∈ ω, covariateLogIntensity β₀ X β (indLoc z) (indSpecies z)) +
      (∑ i₂ : Fin p, ∑ z ∈ ω,
        α (indSpecies z) i₂ * u i₂ z (speciesSubconfig (ω.erase z) i₂)) +
      (∑ i₂ : Fin p, ∑ z ∈ ω,
        γ (indSpecies z) i₂ * v i₂ z (speciesSubconfig (ω.erase z) i₂))

theorem modelLogWeight_def {p K : ℕ} [DecidableEq (Individual p)] (β₀ : Fin p → ℝ)
    (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ) (α γ : Fin p → Fin p → ℝ)
    (ω : Finset (Individual p)) :
    modelLogWeight β₀ X β u v α γ ω =
      (∑ z ∈ ω, covariateLogIntensity β₀ X β (indLoc z) (indSpecies z)) +
      (∑ i₂ : Fin p, ∑ z ∈ ω,
        α (indSpecies z) i₂ * u i₂ z (speciesSubconfig (ω.erase z) i₂)) +
      (∑ i₂ : Fin p, ∑ z ∈ ω,
        γ (indSpecies z) i₂ * v i₂ z (speciesSubconfig (ω.erase z) i₂)) := by
  unfold modelLogWeight
  convert rfl

@[simp]
theorem modelLogWeight_empty {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) :
    modelLogWeight β₀ X β u v α γ ∅ = 0 := by
  classical
  simp [modelLogWeight_def]

/-- Density $j(\omega)$ of the saturated pairwise interaction Gibbs point process with respect to
a unit-rate Poisson point process (`main.tex` eq. (1), `\label{eq:ModelJanossy}`). -/
noncomputable def modelDensity {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (C : ℝ) (ω : Finset (Individual p)) : ℝ :=
  C * Real.exp (modelLogWeight β₀ X β u v α γ ω)

theorem modelDensity_def {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (C : ℝ) (ω : Finset (Individual p)) :
    modelDensity β₀ X β u v α γ C ω = C * Real.exp (modelLogWeight β₀ X β u v α γ ω) := (rfl)

@[simp]
theorem modelDensity_empty {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (C : ℝ) :
    modelDensity β₀ X β u v α γ C ∅ = C := by
  simp [modelDensity]

theorem modelDensity_pos {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) {C : ℝ} (hC : 0 < C) (ω : Finset (Individual p)) :
    0 < modelDensity β₀ X β u v α γ C ω := by
  rw [modelDensity_def]
  exact mul_pos hC (Real.exp_pos _)

theorem modelDensity_ne_zero {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) {C : ℝ} (hC : C ≠ 0) (ω : Finset (Individual p)) :
    modelDensity β₀ X β u v α γ C ω ≠ 0 := by
  rw [modelDensity_def]
  exact mul_ne_zero hC (Real.exp_ne_zero _)

/-- Papangelou conditional intensity $\pi((x, i, m), \omega) := j(\omega \cup \{(x, i, m)\}) /
j(\omega)$ (`main.tex` §2.3, line 369; `supplementary_material.tex` §1, line 59). -/
noncomputable def papangelouIntensity {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (C : ℝ) (z : Individual p) (ω : Finset (Individual p)) : ℝ :=
  by
    classical
    exact modelDensity β₀ X β u v α γ C (insert z ω) / modelDensity β₀ X β u v α γ C ω

theorem papangelouIntensity_def {p K : ℕ} [DecidableEq (Individual p)] (β₀ : Fin p → ℝ)
    (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ) (α γ : Fin p → Fin p → ℝ) (C : ℝ)
    (z : Individual p) (ω : Finset (Individual p)) :
    papangelouIntensity β₀ X β u v α γ C z ω =
      modelDensity β₀ X β u v α γ C (insert z ω) / modelDensity β₀ X β u v α γ C ω := by
  unfold papangelouIntensity
  convert rfl

theorem papangelouIntensity_eq_exp_sub {p K : ℕ} [DecidableEq (Individual p)] (β₀ : Fin p → ℝ)
    (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ) (α γ : Fin p → Fin p → ℝ)
    {C : ℝ} (hC : C ≠ 0) (z : Individual p) (ω : Finset (Individual p)) :
    papangelouIntensity β₀ X β u v α γ C z ω =
      Real.exp (modelLogWeight β₀ X β u v α γ (insert z ω) -
        modelLogWeight β₀ X β u v α γ ω) := by
  rw [papangelouIntensity_def, modelDensity_def, modelDensity_def,
    mul_div_mul_left _ _ hC, ← Real.exp_sub]

theorem papangelouIntensity_pos {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) {C : ℝ} (hC : C ≠ 0) (z : Individual p)
    (ω : Finset (Individual p)) :
    0 < papangelouIntensity β₀ X β u v α γ C z ω := by
  classical
  rw [papangelouIntensity_eq_exp_sub β₀ X β u v α γ hC]
  exact Real.exp_pos _

/-! ### §2.4 Product expansion and $N = \infty$ pairwise interaction representation -/

/-- Product-of-exponentials representation of the Gibbs density $j(\omega)$ (`main.tex` §2.4,
lines 415–421). -/
theorem modelDensity_product_eq {p K : ℕ} [DecidableEq (Individual p)] (β₀ : Fin p → ℝ)
    (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ) (α γ : Fin p → Fin p → ℝ)
    (C : ℝ) (ω : Finset (Individual p)) :
    modelDensity β₀ X β u v α γ C ω =
      C *
      (∏ z ∈ ω, Real.exp (covariateLogIntensity β₀ X β (indLoc z) (indSpecies z))) *
      (∏ i₂ : Fin p, ∏ z ∈ ω,
        Real.exp (α (indSpecies z) i₂ * u i₂ z (speciesSubconfig (ω.erase z) i₂))) *
      (∏ i₂ : Fin p, ∏ z ∈ ω,
        Real.exp (γ (indSpecies z) i₂ * v i₂ z (speciesSubconfig (ω.erase z) i₂))) := by
  rw [modelDensity_def, modelLogWeight_def, Real.exp_add, Real.exp_add]
  simp only [Real.exp_sum]
  ring

private theorem exp_mul_saturatedSum_eq_max'_of_nonneg {α : Type*} {a : ℝ} (ha : 0 ≤ a)
    (f : α → ℝ) (ω : Finset α) (N : ℕ∞) :
    Real.exp (a * saturatedSum f ω N) =
      (by
        classical
        exact ((saturatedSubconfigs ω N).image (fun η ↦ ∏ w ∈ η, Real.exp (a * f w))).max'
          ((saturatedSubconfigs_nonempty ω N).image _)) := by
  classical
  apply le_antisymm
  · obtain ⟨η, hη, hcard, hsum⟩ := exists_subset_saturatedSum_eq f ω N
    rw [← hsum, mul_sum, Real.exp_sum]
    refine le_max' _ _ ?_
    exact mem_image.mpr ⟨η, mem_saturatedSubconfigs.mpr ⟨hη, hcard⟩, rfl⟩
  · rw [max'_le_iff]
    intro y hy
    rw [mem_image] at hy
    rcases hy with ⟨η, hη, rfl⟩
    rw [mem_saturatedSubconfigs] at hη
    rw [← Real.exp_sum, ← mul_sum]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sum_le_saturatedSum f hη.1 hη.2) ha)

private theorem exp_mul_saturatedSum_eq_min'_of_nonpos {α : Type*} {a : ℝ} (ha : a ≤ 0)
    (f : α → ℝ) (ω : Finset α) (N : ℕ∞) :
    Real.exp (a * saturatedSum f ω N) =
      (by
        classical
        exact ((saturatedSubconfigs ω N).image (fun η ↦ ∏ w ∈ η, Real.exp (a * f w))).min'
          ((saturatedSubconfigs_nonempty ω N).image _)) := by
  classical
  apply le_antisymm
  · rw [le_min'_iff]
    intro y hy
    rw [mem_image] at hy
    rcases hy with ⟨η, hη, rfl⟩
    rw [mem_saturatedSubconfigs] at hη
    rw [← Real.exp_sum, ← mul_sum]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (sum_le_saturatedSum f hη.1 hη.2) ha)
  · obtain ⟨η, hη, hcard, hsum⟩ := exists_subset_saturatedSum_eq f ω N
    rw [← hsum, mul_sum, Real.exp_sum]
    refine min'_le _ _ ?_
    exact mem_image.mpr ⟨η, mem_saturatedSubconfigs.mpr ⟨hη, hcard⟩, rfl⟩

/-- Repaired §2.4 `max_η ∏ exp` display (`main.tex` lines 415–421) in the marked case: the
$\max_{\eta \in S((\omega \setminus \{z\})_{i_2}, N)}$ pull-out holds when every interaction weight
is non-negative ($\alpha_{i_1, i_2} \ge 0, \gamma_{i_1, i_2} \ge 0$). -/
theorem modelDensity_product_max_marked_eq_of_nonneg {p K : ℕ} [DecidableEq (Individual p)]
    (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (φ ψ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞) {α γ : Fin p → Fin p → ℝ}
    (hα : ∀ i₁ i₂, 0 ≤ α i₁ i₂) (hγ : ∀ i₁ i₂, 0 ≤ γ i₁ i₂) (C : ℝ)
    (ω : Finset (Individual p)) :
    modelDensity β₀ X β (markedU φ N) (markedV ψ N) α γ C ω =
      C *
      (∏ z ∈ ω, Real.exp (covariateLogIntensity β₀ X β (indLoc z) (indSpecies z))) *
      (∏ i₂ : Fin p, ∏ z ∈ ω,
        ((saturatedSubconfigs (speciesSubconfig (ω.erase z) i₂) N).image
          (fun η ↦ ∏ w ∈ η, Real.exp (α (indSpecies z) i₂ *
            φ (indSpecies z) i₂
              (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w))))).max'
          ((saturatedSubconfigs_nonempty _ N).image _)) *
      (∏ i₂ : Fin p, ∏ z ∈ ω,
        ((saturatedSubconfigs (speciesSubconfig (ω.erase z) i₂) N).image
          (fun η ↦ ∏ w ∈ η, Real.exp (γ (indSpecies z) i₂ *
            ψ (indSpecies z) i₂
              (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w))))).max'
          ((saturatedSubconfigs_nonempty _ N).image _)) := by
  classical
  rw [modelDensity_product_eq]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) ?_
  · refine prod_congr rfl fun i₂ _ ↦ prod_congr rfl fun z _ ↦ ?_
    rw [markedU_def]
    convert exp_mul_saturatedSum_eq_max'_of_nonneg (hα (indSpecies z) i₂) _ _ N
  · refine prod_congr rfl fun i₂ _ ↦ prod_congr rfl fun z _ ↦ ?_
    rw [markedV_def]
    convert exp_mul_saturatedSum_eq_max'_of_nonneg (hγ (indSpecies z) i₂) _ _ N

/-- Dual of `modelDensity_product_max_marked_eq_of_nonneg` for non-positive interaction weights
($\alpha_{i_1, i_2} \le 0, \gamma_{i_1, i_2} \le 0$): pulling out of $\exp$ requires
$\min_{\eta \in S((\omega \setminus \{z\})_{i_2}, N)}$ rather than $\max_\eta$. -/
theorem modelDensity_product_min_marked_eq_of_nonpos {p K : ℕ} [DecidableEq (Individual p)]
    (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (φ ψ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞) {α γ : Fin p → Fin p → ℝ}
    (hα : ∀ i₁ i₂, α i₁ i₂ ≤ 0) (hγ : ∀ i₁ i₂, γ i₁ i₂ ≤ 0) (C : ℝ)
    (ω : Finset (Individual p)) :
    modelDensity β₀ X β (markedU φ N) (markedV ψ N) α γ C ω =
      C *
      (∏ z ∈ ω, Real.exp (covariateLogIntensity β₀ X β (indLoc z) (indSpecies z))) *
      (∏ i₂ : Fin p, ∏ z ∈ ω,
        ((saturatedSubconfigs (speciesSubconfig (ω.erase z) i₂) N).image
          (fun η ↦ ∏ w ∈ η, Real.exp (α (indSpecies z) i₂ *
            φ (indSpecies z) i₂
              (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w))))).min'
          ((saturatedSubconfigs_nonempty _ N).image _)) *
      (∏ i₂ : Fin p, ∏ z ∈ ω,
        ((saturatedSubconfigs (speciesSubconfig (ω.erase z) i₂) N).image
          (fun η ↦ ∏ w ∈ η, Real.exp (γ (indSpecies z) i₂ *
            ψ (indSpecies z) i₂
              (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w))))).min'
          ((saturatedSubconfigs_nonempty _ N).image _)) := by
  classical
  rw [modelDensity_product_eq]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl ?_) ?_
  · refine prod_congr rfl fun i₂ _ ↦ prod_congr rfl fun z _ ↦ ?_
    rw [markedU_def]
    convert exp_mul_saturatedSum_eq_min'_of_nonpos (hα (indSpecies z) i₂) _ _ N
  · refine prod_congr rfl fun i₂ _ ↦ prod_congr rfl fun z _ ↦ ?_
    rw [markedV_def]
    convert exp_mul_saturatedSum_eq_min'_of_nonpos (hγ (indSpecies z) i₂) _ _ N

/-- Counterexample showing that the literal $\max_\eta \prod_{w \in \eta} \exp(\alpha \varphi)$
product identity in `main.tex` §2.4 (lines 415–421) is strictly greater than $j(\omega)$ when
$\alpha < 0$ ($p = 1, N = 1, \alpha = -1, \gamma = 0, \varphi = \mathbf{1}_{[0, 1]}$, two
distinct-location unit-mark individuals at distance $1/2$: $j(\omega) = e^{-2} < 1$). -/
theorem exists_counterexample_product_max_rewrite :
    let β₀ : Fin 1 → ℝ := fun _ ↦ 0
    let X : Fin 0 → Plane → ℝ := Fin.elim0
    let β : Fin 1 → Fin 0 → ℝ := fun _ ↦ Fin.elim0
    let φ : Fin 1 → Fin 1 → ℝ → ℝ := fun _ _ ↦ stepPotential 1
    let ψ : Fin 1 → Fin 1 → ℝ → ℝ := fun _ _ ↦ geyerPotential 2 3
    let α : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ -1
    let γ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let W : Set Plane := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1}
    ∃ ω : Finset (Individual 1),
      IsAdmissibleConfig W ω ∧
      (∀ z ∈ ω, 0 < indMark z) ∧
      (∀ z₁ ∈ ω, ∀ z₂ ∈ ω, indLoc z₁ = indLoc z₂ → z₁ = z₂) ∧
      modelDensity β₀ X β (markedU φ 1) (markedV ψ 1) α γ 1 ω <
        1 *
        (∏ z ∈ ω, Real.exp (covariateLogIntensity β₀ X β (indLoc z) (indSpecies z))) *
        (∏ i₂ : Fin 1, ∏ z ∈ ω,
          ((saturatedSubconfigs (speciesSubconfig (ω.erase z) i₂) 1).image
            (fun η ↦ ∏ w ∈ η, Real.exp (α (indSpecies z) i₂ *
              φ (indSpecies z) i₂
                (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w))))).max'
            ((saturatedSubconfigs_nonempty _ 1).image _)) *
        (∏ i₂ : Fin 1, ∏ z ∈ ω,
          ((saturatedSubconfigs (speciesSubconfig (ω.erase z) i₂) 1).image
            (fun η ↦ ∏ w ∈ η, Real.exp (γ (indSpecies z) i₂ *
              ψ (indSpecies z) i₂
                (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w))))).max'
            ((saturatedSubconfigs_nonempty _ 1).image _)) := by
  classical
  intro β₀ X β φ ψ α γ W
  let z₁ : Individual 1 := ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0], 0, 1)
  let z₂ : Individual 1 := ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 0], 0, 1)
  have hz₁₂ : z₁ ≠ z₂ := by
    intro h
    have h0 : indLoc z₁ 0 = indLoc z₂ 0 := congrArg (fun z : Individual 1 ↦ indLoc z 0) h
    rw [indLoc_mk, indLoc_mk] at h0
    change (0 : ℝ) = 1 / 2 at h0
    norm_num at h0
  let ω : Finset (Individual 1) := {z₁, z₂}
  have hdist : ‖indLoc z₁ - indLoc z₂‖ = 1 / 2 := by
    have hsq : ‖indLoc z₁ - indLoc z₂‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      change (indLoc z₁ 0 - indLoc z₂ 0) ^ 2 + (indLoc z₁ 1 - indLoc z₂ 1) ^ 2 = (1 / 2) ^ 2
      rw [indLoc_mk, indLoc_mk]
      change ((0 : ℝ) - 1 / 2) ^ 2 + ((0 : ℝ) - 0) ^ 2 = (1 / 2) ^ 2
      norm_num
    have h0 : 0 ≤ ‖indLoc z₁ - indLoc z₂‖ := norm_nonneg _
    nlinarith
  have hm_dist : 2 * ‖indLoc z₁ - indLoc z₂‖ / (indMark z₁ + indMark z₂) = 1 / 2 := by
    rw [hdist, indMark_mk, indMark_mk]
    norm_num
  have hφ12 : φ 0 0 (2 * ‖indLoc z₁ - indLoc z₂‖ / (indMark z₁ + indMark z₂)) = 1 := by
    rw [hm_dist]; dsimp [φ]; exact stepPotential_of_mem (by norm_num)
  have hφ21 : φ 0 0 (2 * ‖indLoc z₂ - indLoc z₁‖ / (indMark z₂ + indMark z₁)) = 1 := by
    rw [norm_sub_rev, add_comm]; exact hφ12
  refine ⟨ω, ?_, ?_, ?_, ?_⟩
  · rw [isAdmissibleConfig_iff]
    intro z hz
    rcases mem_insert.mp hz with rfl | hz2
    · rw [indLoc_mk]
      change ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0]) 0 ∈ Set.Icc (-1 : ℝ) 1 ∧
        ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0]) 1 ∈ Set.Icc (-1 : ℝ) 1
      change (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧ (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1
      norm_num
    · rw [mem_singleton.mp hz2, indLoc_mk]
      change (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧ (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1
      norm_num
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz2
    · rw [indMark_mk]; exact one_pos
    · rw [mem_singleton.mp hz2, indMark_mk]; exact one_pos
  · intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | ha2 <;> rcases mem_insert.mp hb with rfl | hb2
    · rfl
    · rw [mem_singleton.mp hb2] at hab
      have h0 : indLoc z₁ 0 = indLoc z₂ 0 := congrArg (fun v : Plane ↦ v 0) hab
      rw [indLoc_mk, indLoc_mk] at h0
      change (0 : ℝ) = 1 / 2 at h0
      norm_num at h0
    · rw [mem_singleton.mp ha2] at hab
      have h0 : indLoc z₂ 0 = indLoc z₁ 0 := congrArg (fun v : Plane ↦ v 0) hab
      rw [indLoc_mk, indLoc_mk] at h0
      change (1 / 2 : ℝ) = 0 at h0
      norm_num at h0
    · rw [mem_singleton.mp ha2, mem_singleton.mp hb2]
  · have hsp : ∀ s : Finset (Individual 1), speciesSubconfig s 0 = s := fun s ↦ by
      rw [speciesSubconfig_def, filter_eq_self]
      intro w _; exact Subsingleton.elim _ _
    have hcov0 : ∀ z : Individual 1,
        covariateLogIntensity β₀ X β (indLoc z) (indSpecies z) = 0 := fun z ↦ by
      simp [covariateLogIntensity_def, β₀]
    have hmod : modelDensity β₀ X β (markedU φ 1) (markedV ψ 1) α γ 1 ω = Real.exp (-2) := by
      rw [modelDensity_def, modelLogWeight_def, one_mul]
      simp only [hcov0, sum_const_zero, zero_add, Fin.sum_univ_one]
      have hγ0 : ∑ z ∈ ω, γ (indSpecies z) 0 *
          markedV ψ 1 0 z (speciesSubconfig (ω.erase z) 0) = 0 :=
        sum_eq_zero fun z _ ↦ by simp [γ]
      rw [hγ0, add_zero, sum_pair hz₁₂]
      have her1 : ω.erase z₁ = {z₂} := by
        dsimp [ω]
        rw [erase_insert (mem_singleton.not.mpr hz₁₂)]
      have her2 : ω.erase z₂ = {z₁} := by
        ext w
        simp only [ω, mem_erase, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl⟩
          · rfl
          · exact False.elim (hne rfl)
        · rintro rfl
          exact ⟨hz₁₂, Or.inl rfl⟩
      have hu1 : markedU φ 1 0 z₁ (speciesSubconfig (ω.erase z₁) 0) = 1 := by
        rw [hsp, her1, markedU_def, saturatedSum_eq_sum_of_card_le]
        · rw [sum_singleton, show indSpecies z₁ = 0 from Subsingleton.elim _ _]; exact hφ12
        · intro w _; dsimp [φ]; rw [stepPotential_def]; split_ifs <;> norm_num
        · decide
      have hu2 : markedU φ 1 0 z₂ (speciesSubconfig (ω.erase z₂) 0) = 1 := by
        rw [hsp, her2, markedU_def, saturatedSum_eq_sum_of_card_le]
        · rw [sum_singleton, show indSpecies z₂ = 0 from Subsingleton.elim _ _]; exact hφ21
        · intro w _; dsimp [φ]; rw [stepPotential_def]; split_ifs <;> norm_num
        · decide
      rw [hu1, hu2]
      simp [α]
      norm_num
    have hrhs_ge : (1 : ℝ) ≤
        1 *
        (∏ z ∈ ω, Real.exp (covariateLogIntensity β₀ X β (indLoc z) (indSpecies z))) *
        (∏ i₂ : Fin 1, ∏ z ∈ ω,
          ((saturatedSubconfigs (speciesSubconfig (ω.erase z) i₂) 1).image
            (fun η ↦ ∏ w ∈ η, Real.exp (α (indSpecies z) i₂ *
              φ (indSpecies z) i₂
                (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w))))).max'
            ((saturatedSubconfigs_nonempty _ 1).image _)) *
        (∏ i₂ : Fin 1, ∏ z ∈ ω,
          ((saturatedSubconfigs (speciesSubconfig (ω.erase z) i₂) 1).image
            (fun η ↦ ∏ w ∈ η, Real.exp (γ (indSpecies z) i₂ *
              ψ (indSpecies z) i₂
                (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w))))).max'
            ((saturatedSubconfigs_nonempty _ 1).image _)) := by
      simp only [hcov0, Real.exp_zero, prod_const_one, one_mul, Fin.prod_univ_one]
      have h1_ge : ∀ z ∈ ω, (1 : ℝ) ≤
          ((saturatedSubconfigs (speciesSubconfig (ω.erase z) 0) 1).image
            (fun η ↦ ∏ w ∈ η, Real.exp (α (indSpecies z) 0 *
              φ (indSpecies z) 0
                (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w))))).max'
            ((saturatedSubconfigs_nonempty _ 1).image _) := fun z _ ↦ by
        have h1mem : (1 : ℝ) ∈
            (saturatedSubconfigs (speciesSubconfig (ω.erase z) 0) 1).image
              (fun η ↦ ∏ w ∈ η, Real.exp (α (indSpecies z) 0 *
                φ (indSpecies z) 0
                  (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w)))) :=
          mem_image.mpr ⟨∅, empty_mem_saturatedSubconfigs _ _, prod_empty⟩
        exact le_max' _ _ h1mem
      have h2_ge : ∀ z ∈ ω, (1 : ℝ) ≤
          ((saturatedSubconfigs (speciesSubconfig (ω.erase z) 0) 1).image
            (fun η ↦ ∏ w ∈ η, Real.exp (γ (indSpecies z) 0 *
              ψ (indSpecies z) 0
                (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w))))).max'
            ((saturatedSubconfigs_nonempty _ 1).image _) := fun z _ ↦ by
        have h1mem : (1 : ℝ) ∈
            (saturatedSubconfigs (speciesSubconfig (ω.erase z) 0) 1).image
              (fun η ↦ ∏ w ∈ η, Real.exp (γ (indSpecies z) 0 *
                ψ (indSpecies z) 0
                  (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w)))) :=
          mem_image.mpr ⟨∅, empty_mem_saturatedSubconfigs _ _, prod_empty⟩
        exact le_max' _ _ h1mem
      have hp1 : (1 : ℝ) ≤ ∏ z ∈ ω,
          ((saturatedSubconfigs (speciesSubconfig (ω.erase z) 0) 1).image
            (fun η ↦ ∏ w ∈ η, Real.exp (α (indSpecies z) 0 *
              φ (indSpecies z) 0
                (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w))))).max'
            ((saturatedSubconfigs_nonempty _ 1).image _) :=
        Finset.prod_induction _ (fun x ↦ (1 : ℝ) ≤ x) (fun _ _ ha hb ↦ by nlinarith)
          le_rfl h1_ge
      have hp2 : (1 : ℝ) ≤ ∏ z ∈ ω,
          ((saturatedSubconfigs (speciesSubconfig (ω.erase z) 0) 1).image
            (fun η ↦ ∏ w ∈ η, Real.exp (γ (indSpecies z) 0 *
              ψ (indSpecies z) 0
                (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w))))).max'
            ((saturatedSubconfigs_nonempty _ 1).image _) :=
        Finset.prod_induction _ (fun x ↦ (1 : ℝ) ≤ x) (fun _ _ ha hb ↦ by nlinarith)
          le_rfl h2_ge
      nlinarith
    rw [hmod]
    have hexp_lt : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact lt_of_lt_of_le hexp_lt hrhs_ge


/-- The set of unordered distinct pairs $\{\{a, b\} : a, b \in \omega, a \ne b\}$ in a finite
configuration $\omega$, represented as a `Finset (Sym2 α)`. -/
noncomputable def distinctPairs {α : Type*} (ω : Finset α) : Finset (Sym2 α) :=
  by
    classical
    exact ω.offDiag.image (fun p ↦ s(p.1, p.2))

theorem distinctPairs_def {α : Type*} [DecidableEq α] (ω : Finset α) :
    distinctPairs ω = ω.offDiag.image (fun p ↦ s(p.1, p.2)) := by
  unfold distinctPairs
  convert rfl

@[simp]
theorem mem_distinctPairs {α : Type*} {ω : Finset α} {e : Sym2 α} :
    e ∈ distinctPairs ω ↔ ∃ a ∈ ω, ∃ b ∈ ω, a ≠ b ∧ e = s(a, b) := by
  classical
  rw [distinctPairs_def, mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    rw [mem_offDiag] at hab
    exact ⟨a, hab.1, b, hab.2.1, hab.2.2, rfl⟩
  · rintro ⟨a, ha, b, hb, hne, rfl⟩
    exact ⟨(a, b), mem_offDiag.mpr ⟨ha, hb, hne⟩, rfl⟩

@[simp]
theorem distinctPairs_empty (α : Type*) : distinctPairs (∅ : Finset α) = ∅ := by
  classical
  simp [distinctPairs_def]

private theorem sum_offDiag_eq_sum_erase {α : Type*} [DecidableEq α]
    (ω : Finset α) (f : α → α → ℝ) :
    (∑ z₁ ∈ ω, ∑ z₂ ∈ ω.erase z₁, f z₁ z₂) = ∑ q ∈ ω.offDiag, f q.1 q.2 := by
  have h1 : ∀ z₁ ∈ ω, (∑ z₂ ∈ ω.erase z₁, f z₁ z₂) =
      ∑ z₂ ∈ ω, if z₁ = z₂ then 0 else f z₁ z₂ := by
    intro z₁ hz₁
    rw [← sum_erase_add ω (fun z₂ ↦ if z₁ = z₂ then 0 else f z₁ z₂) hz₁]
    simp only [↓reduceIte, add_zero]
    refine sum_congr rfl (fun z₂ hz₂ ↦ ?_)
    have hne : z₁ ≠ z₂ := (ne_of_mem_erase hz₂).symm
    simp [hne]
  have hoff : ω.offDiag = (ω ×ˢ ω).filter (fun q ↦ q.1 ≠ q.2) := by
    ext ⟨a, b⟩
    simp [and_assoc]
  rw [sum_congr rfl h1, ← sum_product', hoff, sum_filter]
  refine sum_congr rfl (fun ⟨z₁, z₂⟩ _ ↦ ?_)
  by_cases h : z₁ = z₂ <;> simp [h]

private theorem sum_offDiag_eq_two_mul_sum_distinctPairs {α : Type*}
    (ω : Finset α) (f : α → α → ℝ) (hf : ∀ a b, f a b = f b a) :
    (∑ p ∈ ω.offDiag, f p.1 p.2) =
      2 * ∑ e ∈ distinctPairs ω, Sym2.lift ⟨f, fun a b ↦ hf a b⟩ e := by
  classical
  have hmaps : ∀ p ∈ ω.offDiag, (fun q : α × α ↦ s(q.1, q.2)) p ∈ distinctPairs ω := by
    intro p hp
    rw [distinctPairs_def]
    exact mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to hmaps (fun p : α × α ↦ f p.1 p.2), mul_sum]
  refine sum_congr rfl (fun e he ↦ ?_)
  rw [mem_distinctPairs] at he
  rcases he with ⟨a, ha, b, hb, hab, rfl⟩
  have hfib : (ω.offDiag.filter (fun p : α × α ↦ s(p.1, p.2) = s(a, b))) = {(a, b), (b, a)} := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
    constructor
    · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨ha, hb, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨⟨hb, ha, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
  have hne : (a, b) ≠ (b, a) := fun h ↦ hab (Prod.mk.inj h).1
  rw [hfib, sum_pair hne, Sym2.lift_mk, hf b a, two_mul]

/-- Pairwise interaction function in the marked unsaturated ($N = \infty$) limit
(`main.tex` eq. (6), `\label{eq:PairwiseInteractionFunctions}`):
$$\exp\Biggl[2\alpha_{i_1, i_2}\varphi_{R^{\mathrm{S}}_{i_1, i_2}}
  \biggl(\frac{2\|x_1 - x_2\|}{m_1 + m_2}\biggr) +
  2\gamma_{i_1, i_2}\psi_{R^{\mathrm{M}}_{i_1, i_2} \leftrightarrow R^{\mathrm{L}}_{i_1, i_2}}
  \biggl(\frac{2\|x_1 - x_2\|}{m_1 + m_2}\biggr)\Biggr].$$ -/
noncomputable def markedPairwiseInteractionFun {p : ℕ} (α γ : Fin p → Fin p → ℝ)
    (φ ψ : Fin p → Fin p → ℝ → ℝ) (z₁ z₂ : Individual p) : ℝ :=
  Real.exp
    (2 * α (indSpecies z₁) (indSpecies z₂) *
      φ (indSpecies z₁) (indSpecies z₂)
        (2 * ‖indLoc z₁ - indLoc z₂‖ / (indMark z₁ + indMark z₂)) +
    2 * γ (indSpecies z₁) (indSpecies z₂) *
      ψ (indSpecies z₁) (indSpecies z₂)
        (2 * ‖indLoc z₁ - indLoc z₂‖ / (indMark z₁ + indMark z₂)))

theorem markedPairwiseInteractionFun_symm {p : ℕ} {α γ : Fin p → Fin p → ℝ}
    {φ ψ : Fin p → Fin p → ℝ → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    (hφ : ∀ i₁ i₂ r, φ i₁ i₂ r = φ i₂ i₁ r) (hψ : ∀ i₁ i₂ r, ψ i₁ i₂ r = ψ i₂ i₁ r) :
    ∀ z₁ z₂,
      markedPairwiseInteractionFun α γ φ ψ z₁ z₂ =
        markedPairwiseInteractionFun α γ φ ψ z₂ z₁ := by
  intro z₁ z₂
  unfold markedPairwiseInteractionFun
  rw [hα (indSpecies z₁) (indSpecies z₂), hγ (indSpecies z₁) (indSpecies z₂),
    hφ (indSpecies z₁) (indSpecies z₂), hψ (indSpecies z₁) (indSpecies z₂),
    norm_sub_rev (indLoc z₁) (indLoc z₂), add_comm (indMark z₁) (indMark z₂)]

/-- Pairwise interaction function in the unmarked unsaturated ($N = \infty$) limit
(`main.tex` eq. (6), `\label{eq:PairwiseInteractionFunctions}`). -/
noncomputable def unmarkedPairwiseInteractionFun {p : ℕ} (α γ : Fin p → Fin p → ℝ)
    (φ ψ : Fin p → Fin p → ℝ → ℝ) (z₁ z₂ : Individual p) : ℝ :=
  Real.exp
    (2 * α (indSpecies z₁) (indSpecies z₂) *
      φ (indSpecies z₁) (indSpecies z₂) ‖indLoc z₁ - indLoc z₂‖ +
    2 * γ (indSpecies z₁) (indSpecies z₂) *
      ψ (indSpecies z₁) (indSpecies z₂) ‖indLoc z₁ - indLoc z₂‖)

theorem unmarkedPairwiseInteractionFun_symm {p : ℕ} {α γ : Fin p → Fin p → ℝ}
    {φ ψ : Fin p → Fin p → ℝ → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    (hφ : ∀ i₁ i₂ r, φ i₁ i₂ r = φ i₂ i₁ r) (hψ : ∀ i₁ i₂ r, ψ i₁ i₂ r = ψ i₂ i₁ r) :
    ∀ z₁ z₂,
      unmarkedPairwiseInteractionFun α γ φ ψ z₁ z₂ =
        unmarkedPairwiseInteractionFun α γ φ ψ z₂ z₁ := by
  intro z₁ z₂
  unfold unmarkedPairwiseInteractionFun
  rw [hα (indSpecies z₁) (indSpecies z₂), hγ (indSpecies z₁) (indSpecies z₂),
    hφ (indSpecies z₁) (indSpecies z₂), hψ (indSpecies z₁) (indSpecies z₂),
    norm_sub_rev (indLoc z₁) (indLoc z₂)]

/-- Combined log-potential $2 \alpha \varphi(r) + 2 \gamma \psi(r)$ plotted in Figure 1
(`fig:sum_potentials`, `main.tex` lines 428–439). -/
def combinedLogPotential (α γ : ℝ) (φ ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * α * φ r + 2 * γ * ψ r

@[simp]
theorem combinedLogPotential_def (α γ : ℝ) (φ ψ : ℝ → ℝ) (r : ℝ) :
    combinedLogPotential α γ φ ψ r = 2 * α * φ r + 2 * γ * ψ r := (rfl)

/-- In the unsaturated regime $|\omega| \le N$ (and in particular for $N = \infty$, i.e.
`N = ⊤`), the marked saturated Gibbs density $j(\omega)$ equals the pairwise interaction Gibbs
density over unordered distinct pairs `distinctPairs ω` with interaction function
`markedPairwiseInteractionFun` (`main.tex` §2.4, eq. (6),
`\label{eq:PairwiseInteractionFunctions}`). -/
theorem modelDensity_marked_unsaturated_eq_pairwise {p K : ℕ}
    (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (φ ψ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞) (α γ : Fin p → Fin p → ℝ) (C : ℝ)
    (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    (hφ_symm : ∀ i₁ i₂ r, φ i₁ i₂ r = φ i₂ i₁ r)
    (hψ_symm : ∀ i₁ i₂ r, ψ i₁ i₂ r = ψ i₂ i₁ r)
    (hφ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ φ i₁ i₂ r)
    (hψ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ ψ i₁ i₂ r)
    (ω : Finset (Individual p)) (hN : (ω.card : ℕ∞) ≤ N)
    (hmark : ∀ z ∈ ω, 0 < indMark z) :
    modelDensity β₀ X β (markedU φ N) (markedV ψ N) α γ C ω =
      C *
      (∏ z ∈ ω, Real.exp (covariateLogIntensity β₀ X β (indLoc z) (indSpecies z))) *
      (∏ e ∈ distinctPairs ω,
        Sym2.lift ⟨markedPairwiseInteractionFun α γ φ ψ,
          markedPairwiseInteractionFun_symm hα hγ hφ_symm hψ_symm⟩ e) := by
  classical
  have harg_nonneg : ∀ z₁ ∈ ω, ∀ z₂ ∈ ω,
      0 ≤ 2 * ‖indLoc z₁ - indLoc z₂‖ / (indMark z₁ + indMark z₂) := by
    intro z₁ hz₁ z₂ hz₂
    have hden : 0 < indMark z₁ + indMark z₂ := add_pos (hmark z₁ hz₁) (hmark z₂ hz₂)
    exact div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hden.le
  have hsub_card : ∀ i₂ z, ((speciesSubconfig (ω.erase z) i₂).card : ℕ∞) ≤ N := fun i₂ z ↦
    (Nat.cast_le.mpr ((card_le_card (speciesSubconfig_subset _ _)).trans card_erase_le)).trans hN
  have hu : ∀ i₂ : Fin p, ∀ z ∈ ω,
      markedU φ N i₂ z (speciesSubconfig (ω.erase z) i₂) =
        ∑ w ∈ speciesSubconfig (ω.erase z) i₂,
          φ (indSpecies z) i₂ (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w)) := by
    intro i₂ z hz
    rw [markedU_def]
    apply saturatedSum_eq_sum_of_card_le
    · intro w hw
      have hwω : w ∈ ω := mem_of_mem_erase (speciesSubconfig_subset _ _ hw)
      exact hφ_nonneg _ _ _ (harg_nonneg z hz w hwω)
    · exact hsub_card i₂ z
  have hv : ∀ i₂ : Fin p, ∀ z ∈ ω,
      markedV ψ N i₂ z (speciesSubconfig (ω.erase z) i₂) =
        ∑ w ∈ speciesSubconfig (ω.erase z) i₂,
          ψ (indSpecies z) i₂ (2 * ‖indLoc z - indLoc w‖ / (indMark z + indMark w)) := by
    intro i₂ z hz
    rw [markedV_def]
    apply saturatedSum_eq_sum_of_card_le
    · intro w hw
      have hwω : w ∈ ω := mem_of_mem_erase (speciesSubconfig_subset _ _ hw)
      exact hψ_nonneg _ _ _ (harg_nonneg z hz w hwω)
    · exact hsub_card i₂ z
  let halfLog : Individual p → Individual p → ℝ := fun z₁ z₂ ↦
    α (indSpecies z₁) (indSpecies z₂) *
      φ (indSpecies z₁) (indSpecies z₂) (2 * ‖indLoc z₁ - indLoc z₂‖ / (indMark z₁ + indMark z₂)) +
    γ (indSpecies z₁) (indSpecies z₂) *
      ψ (indSpecies z₁) (indSpecies z₂) (2 * ‖indLoc z₁ - indLoc z₂‖ / (indMark z₁ + indMark z₂))
  have hhalf_symm : ∀ z₁ z₂, halfLog z₁ z₂ = halfLog z₂ z₁ := by
    intro z₁ z₂
    dsimp [halfLog]
    rw [hα (indSpecies z₁) (indSpecies z₂), hγ (indSpecies z₁) (indSpecies z₂),
      hφ_symm (indSpecies z₁) (indSpecies z₂), hψ_symm (indSpecies z₁) (indSpecies z₂),
      norm_sub_rev (indLoc z₁) (indLoc z₂), add_comm (indMark z₁) (indMark z₂)]
  have hsum_uv :
      (∑ i₂ : Fin p, ∑ z ∈ ω,
        α (indSpecies z) i₂ * markedU φ N i₂ z (speciesSubconfig (ω.erase z) i₂)) +
      (∑ i₂ : Fin p, ∑ z ∈ ω,
        γ (indSpecies z) i₂ * markedV ψ N i₂ z (speciesSubconfig (ω.erase z) i₂)) =
      ∑ q ∈ ω.offDiag, halfLog q.1 q.2 := by
    have hsum_u :
        (∑ i₂ : Fin p, ∑ z ∈ ω,
          α (indSpecies z) i₂ * markedU φ N i₂ z (speciesSubconfig (ω.erase z) i₂)) =
        ∑ z₁ ∈ ω, ∑ z₂ ∈ ω.erase z₁,
          α (indSpecies z₁) (indSpecies z₂) *
            φ (indSpecies z₁) (indSpecies z₂)
              (2 * ‖indLoc z₁ - indLoc z₂‖ / (indMark z₁ + indMark z₂)) := by
      rw [sum_comm]
      refine sum_congr rfl (fun z₁ hz₁ ↦ ?_)
      have h1 :
          (∑ i₂ : Fin p, α (indSpecies z₁) i₂ *
            markedU φ N i₂ z₁ (speciesSubconfig (ω.erase z₁) i₂)) =
          ∑ i₂ : Fin p, ∑ z₂ ∈ speciesSubconfig (ω.erase z₁) i₂,
            α (indSpecies z₁) (indSpecies z₂) *
              φ (indSpecies z₁) (indSpecies z₂)
                (2 * ‖indLoc z₁ - indLoc z₂‖ / (indMark z₁ + indMark z₂)) := by
        refine sum_congr rfl (fun i₂ _ ↦ ?_)
        rw [hu i₂ z₁ hz₁, mul_sum]
        refine sum_congr rfl (fun z₂ hz₂ ↦ ?_)
        rw [(mem_speciesSubconfig.mp hz₂).2]
      rw [h1, sum_speciesSubconfig]
    have hsum_v :
        (∑ i₂ : Fin p, ∑ z ∈ ω,
          γ (indSpecies z) i₂ * markedV ψ N i₂ z (speciesSubconfig (ω.erase z) i₂)) =
        ∑ z₁ ∈ ω, ∑ z₂ ∈ ω.erase z₁,
          γ (indSpecies z₁) (indSpecies z₂) *
            ψ (indSpecies z₁) (indSpecies z₂)
              (2 * ‖indLoc z₁ - indLoc z₂‖ / (indMark z₁ + indMark z₂)) := by
      rw [sum_comm]
      refine sum_congr rfl (fun z₁ hz₁ ↦ ?_)
      have h1 :
          (∑ i₂ : Fin p, γ (indSpecies z₁) i₂ *
            markedV ψ N i₂ z₁ (speciesSubconfig (ω.erase z₁) i₂)) =
          ∑ i₂ : Fin p, ∑ z₂ ∈ speciesSubconfig (ω.erase z₁) i₂,
            γ (indSpecies z₁) (indSpecies z₂) *
              ψ (indSpecies z₁) (indSpecies z₂)
                (2 * ‖indLoc z₁ - indLoc z₂‖ / (indMark z₁ + indMark z₂)) := by
        refine sum_congr rfl (fun i₂ _ ↦ ?_)
        rw [hv i₂ z₁ hz₁, mul_sum]
        refine sum_congr rfl (fun z₂ hz₂ ↦ ?_)
        rw [(mem_speciesSubconfig.mp hz₂).2]
      rw [h1, sum_speciesSubconfig]
    rw [hsum_u, hsum_v, ← sum_add_distrib]
    simp_rw [← sum_add_distrib]
    rw [sum_offDiag_eq_sum_erase]
  have hlift_exp :
      (∏ e ∈ distinctPairs ω,
        Sym2.lift ⟨markedPairwiseInteractionFun α γ φ ψ,
          markedPairwiseInteractionFun_symm hα hγ hφ_symm hψ_symm⟩ e) =
      Real.exp (2 * ∑ e ∈ distinctPairs ω, Sym2.lift ⟨halfLog, fun a b ↦ hhalf_symm a b⟩ e) := by
    have hpt : ∀ e : Sym2 (Individual p),
        Sym2.lift ⟨markedPairwiseInteractionFun α γ φ ψ,
          markedPairwiseInteractionFun_symm hα hγ hφ_symm hψ_symm⟩ e =
        Real.exp (2 * Sym2.lift ⟨halfLog, fun a b ↦ hhalf_symm a b⟩ e) := by
      intro e
      induction e using Sym2.ind with
      | _ z₁ z₂ =>
        rw [Sym2.lift_mk, Sym2.lift_mk]
        dsimp [markedPairwiseInteractionFun, halfLog]
        ring_nf
    simp_rw [hpt, ← Real.exp_sum, ← mul_sum]
  rw [modelDensity_def, modelLogWeight_def, add_assoc, hsum_uv,
    sum_offDiag_eq_two_mul_sum_distinctPairs ω halfLog hhalf_symm,
    Real.exp_add, Real.exp_sum, ← hlift_exp, mul_assoc]

/-- Unmarked counterpart of `modelDensity_marked_unsaturated_eq_pairwise`: when $|\omega| \le N$
(in particular for $N = \infty$, i.e. `N = ⊤`), the unmarked Gibbs density $j(\omega)$ equals the
pairwise interaction Gibbs density over unordered distinct pairs `distinctPairs ω` with
interaction function `unmarkedPairwiseInteractionFun` (`main.tex` §2.4, eq. (6)). -/
theorem modelDensity_unmarked_unsaturated_eq_pairwise {p K : ℕ}
    (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (φ ψ : Fin p → Fin p → ℝ → ℝ) (N : ℕ∞) (α γ : Fin p → Fin p → ℝ) (C : ℝ)
    (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    (hφ_symm : ∀ i₁ i₂ r, φ i₁ i₂ r = φ i₂ i₁ r)
    (hψ_symm : ∀ i₁ i₂ r, ψ i₁ i₂ r = ψ i₂ i₁ r)
    (hφ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ φ i₁ i₂ r)
    (hψ_nonneg : ∀ i₁ i₂ r, 0 ≤ r → 0 ≤ ψ i₁ i₂ r)
    (ω : Finset (Individual p)) (hN : (ω.card : ℕ∞) ≤ N) :
    modelDensity β₀ X β (unmarkedU φ N) (unmarkedV ψ N) α γ C ω =
      C *
      (∏ z ∈ ω, Real.exp (covariateLogIntensity β₀ X β (indLoc z) (indSpecies z))) *
      (∏ e ∈ distinctPairs ω,
        Sym2.lift ⟨unmarkedPairwiseInteractionFun α γ φ ψ,
          unmarkedPairwiseInteractionFun_symm hα hγ hφ_symm hψ_symm⟩ e) := by
  classical
  have hsub_card : ∀ i₂ z, ((speciesSubconfig (ω.erase z) i₂).card : ℕ∞) ≤ N := fun i₂ z ↦
    (Nat.cast_le.mpr ((card_le_card (speciesSubconfig_subset _ _)).trans card_erase_le)).trans hN
  have hu : ∀ i₂ : Fin p, ∀ z ∈ ω,
      unmarkedU φ N i₂ z (speciesSubconfig (ω.erase z) i₂) =
        ∑ w ∈ speciesSubconfig (ω.erase z) i₂,
          φ (indSpecies z) i₂ ‖indLoc z - indLoc w‖ := by
    intro i₂ z _
    rw [unmarkedU_def]
    apply saturatedSum_eq_sum_of_card_le
    · intro w _
      exact hφ_nonneg _ _ _ (norm_nonneg _)
    · exact hsub_card i₂ z
  have hv : ∀ i₂ : Fin p, ∀ z ∈ ω,
      unmarkedV ψ N i₂ z (speciesSubconfig (ω.erase z) i₂) =
        ∑ w ∈ speciesSubconfig (ω.erase z) i₂,
          ψ (indSpecies z) i₂ ‖indLoc z - indLoc w‖ := by
    intro i₂ z _
    rw [unmarkedV_def]
    apply saturatedSum_eq_sum_of_card_le
    · intro w _
      exact hψ_nonneg _ _ _ (norm_nonneg _)
    · exact hsub_card i₂ z
  let halfLog : Individual p → Individual p → ℝ := fun z₁ z₂ ↦
    α (indSpecies z₁) (indSpecies z₂) * φ (indSpecies z₁) (indSpecies z₂) ‖indLoc z₁ - indLoc z₂‖ +
    γ (indSpecies z₁) (indSpecies z₂) * ψ (indSpecies z₁) (indSpecies z₂) ‖indLoc z₁ - indLoc z₂‖
  have hhalf_symm : ∀ z₁ z₂, halfLog z₁ z₂ = halfLog z₂ z₁ := by
    intro z₁ z₂
    dsimp [halfLog]
    rw [hα (indSpecies z₁) (indSpecies z₂), hγ (indSpecies z₁) (indSpecies z₂),
      hφ_symm (indSpecies z₁) (indSpecies z₂), hψ_symm (indSpecies z₁) (indSpecies z₂),
      norm_sub_rev (indLoc z₁) (indLoc z₂)]
  have hsum_uv :
      (∑ i₂ : Fin p, ∑ z ∈ ω,
        α (indSpecies z) i₂ * unmarkedU φ N i₂ z (speciesSubconfig (ω.erase z) i₂)) +
      (∑ i₂ : Fin p, ∑ z ∈ ω,
        γ (indSpecies z) i₂ * unmarkedV ψ N i₂ z (speciesSubconfig (ω.erase z) i₂)) =
      ∑ q ∈ ω.offDiag, halfLog q.1 q.2 := by
    have hsum_u :
        (∑ i₂ : Fin p, ∑ z ∈ ω,
          α (indSpecies z) i₂ * unmarkedU φ N i₂ z (speciesSubconfig (ω.erase z) i₂)) =
        ∑ z₁ ∈ ω, ∑ z₂ ∈ ω.erase z₁,
          α (indSpecies z₁) (indSpecies z₂) *
            φ (indSpecies z₁) (indSpecies z₂) ‖indLoc z₁ - indLoc z₂‖ := by
      rw [sum_comm]
      refine sum_congr rfl (fun z₁ hz₁ ↦ ?_)
      have h1 :
          (∑ i₂ : Fin p, α (indSpecies z₁) i₂ *
            unmarkedU φ N i₂ z₁ (speciesSubconfig (ω.erase z₁) i₂)) =
          ∑ i₂ : Fin p, ∑ z₂ ∈ speciesSubconfig (ω.erase z₁) i₂,
            α (indSpecies z₁) (indSpecies z₂) *
              φ (indSpecies z₁) (indSpecies z₂) ‖indLoc z₁ - indLoc z₂‖ := by
        refine sum_congr rfl (fun i₂ _ ↦ ?_)
        rw [hu i₂ z₁ hz₁, mul_sum]
        refine sum_congr rfl (fun z₂ hz₂ ↦ ?_)
        rw [(mem_speciesSubconfig.mp hz₂).2]
      rw [h1, sum_speciesSubconfig]
    have hsum_v :
        (∑ i₂ : Fin p, ∑ z ∈ ω,
          γ (indSpecies z) i₂ * unmarkedV ψ N i₂ z (speciesSubconfig (ω.erase z) i₂)) =
        ∑ z₁ ∈ ω, ∑ z₂ ∈ ω.erase z₁,
          γ (indSpecies z₁) (indSpecies z₂) *
            ψ (indSpecies z₁) (indSpecies z₂) ‖indLoc z₁ - indLoc z₂‖ := by
      rw [sum_comm]
      refine sum_congr rfl (fun z₁ hz₁ ↦ ?_)
      have h1 :
          (∑ i₂ : Fin p, γ (indSpecies z₁) i₂ *
            unmarkedV ψ N i₂ z₁ (speciesSubconfig (ω.erase z₁) i₂)) =
          ∑ i₂ : Fin p, ∑ z₂ ∈ speciesSubconfig (ω.erase z₁) i₂,
            γ (indSpecies z₁) (indSpecies z₂) *
              ψ (indSpecies z₁) (indSpecies z₂) ‖indLoc z₁ - indLoc z₂‖ := by
        refine sum_congr rfl (fun i₂ _ ↦ ?_)
        rw [hv i₂ z₁ hz₁, mul_sum]
        refine sum_congr rfl (fun z₂ hz₂ ↦ ?_)
        rw [(mem_speciesSubconfig.mp hz₂).2]
      rw [h1, sum_speciesSubconfig]
    rw [hsum_u, hsum_v, ← sum_add_distrib]
    simp_rw [← sum_add_distrib]
    rw [sum_offDiag_eq_sum_erase]
  have hlift_exp :
      (∏ e ∈ distinctPairs ω,
        Sym2.lift ⟨unmarkedPairwiseInteractionFun α γ φ ψ,
          unmarkedPairwiseInteractionFun_symm hα hγ hφ_symm hψ_symm⟩ e) =
      Real.exp (2 * ∑ e ∈ distinctPairs ω, Sym2.lift ⟨halfLog, fun a b ↦ hhalf_symm a b⟩ e) := by
    have hpt : ∀ e : Sym2 (Individual p),
        Sym2.lift ⟨unmarkedPairwiseInteractionFun α γ φ ψ,
          unmarkedPairwiseInteractionFun_symm hα hγ hφ_symm hψ_symm⟩ e =
        Real.exp (2 * Sym2.lift ⟨halfLog, fun a b ↦ hhalf_symm a b⟩ e) := by
      intro e
      induction e using Sym2.ind with
      | _ z₁ z₂ =>
        rw [Sym2.lift_mk, Sym2.lift_mk]
        dsimp [unmarkedPairwiseInteractionFun, halfLog]
        ring_nf
    simp_rw [hpt, ← Real.exp_sum, ← mul_sum]
  rw [modelDensity_def, modelLogWeight_def, add_assoc, hsum_uv,
    sum_offDiag_eq_two_mul_sum_distinctPairs ω halfLog hhalf_symm,
    Real.exp_add, Real.exp_sum, ← hlift_exp, mul_assoc]

/-! ### §2.5 Special cases of interest: non-interacting model and multivariate Geyer model -/

/-- In the non-interacting case $\alpha_{i_1, i_2} = \gamma_{i_1, i_2} = 0$, the Gibbs density
simplifies to the inhomogeneous Poisson product density (`main.tex` §2.5.1, lines 448–453):
$$j(\omega) = C \prod_{(x, i, m) \in \omega}
  \exp\Biggl[\beta_{i, 0} + \sum_{k=1}^K \beta_{i, k} X_k(x)\Biggr].$$ -/
theorem modelDensity_of_zero_interactions {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    {α γ : Fin p → Fin p → ℝ} (hα : ∀ i₁ i₂, α i₁ i₂ = 0) (hγ : ∀ i₁ i₂, γ i₁ i₂ = 0)
    (C : ℝ) (ω : Finset (Individual p)) :
    modelDensity β₀ X β u v α γ C ω =
      C * ∏ z ∈ ω, Real.exp
        (β₀ (indSpecies z) + ∑ k : Fin K, β (indSpecies z) k * X k (indLoc z)) := by
  classical
  rw [modelDensity_def, modelLogWeight_def]
  simp [hα, hγ, covariateLogIntensity_def, Real.exp_sum]

/-- In the non-interacting case $\alpha_{i_1, i_2} = \gamma_{i_1, i_2} = 0$, the Papangelou
conditional intensity at $z = (x, i, m) \notin \omega$ equals the inhomogeneous Poisson intensity
$\exp(\beta_{i, 0} + \sum_{k=1}^K \beta_{i, k} X_k(x))$ (`main.tex` §2.5.1, lines 454–459). -/
theorem papangelouIntensity_of_zero_interactions {p K : ℕ} (β₀ : Fin p → ℝ)
    (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ) {α γ : Fin p → Fin p → ℝ}
    {C : ℝ} (hC : C ≠ 0) (hα : ∀ i₁ i₂, α i₁ i₂ = 0) (hγ : ∀ i₁ i₂, γ i₁ i₂ = 0)
    {z : Individual p} {ω : Finset (Individual p)} (hz : z ∉ ω) :
    papangelouIntensity β₀ X β u v α γ C z ω =
      Real.exp (β₀ (indSpecies z) + ∑ k : Fin K, β (indSpecies z) k * X k (indLoc z)) := by
  classical
  rw [papangelouIntensity_def,
    modelDensity_of_zero_interactions β₀ X β u v hα hγ,
    modelDensity_of_zero_interactions β₀ X β u v hα hγ, prod_insert hz,
    ← mul_assoc, mul_comm C, mul_assoc, mul_div_cancel_right₀ _
      (mul_ne_zero hC (prod_ne_zero_iff.mpr (fun _ _ ↦ Real.exp_ne_zero _)))]

/-- In the multivariate Geyer model ($\beta_{i, k} = 0$, $\gamma_{i_1, i_2} = 0$, step short-range
potential $\varphi_{R^{\mathrm{S}}_{i_1, i_2}} = \mathbf{1}_{[0, R^{\mathrm{S}}_{i_1, i_2}]}$ in the
unmarked case), the Gibbs density simplifies to the truncated neighbour-count formula of
Rajala, Murrell, and Olhede (`main.tex` §2.5.2, lines 463–473). -/
theorem modelDensity_multivariateGeyer {p K : ℕ} [DecidableEq (Individual p)]
    (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ) (R_S : Fin p → Fin p → ℝ)
    (ψ : Fin p → Fin p → ℝ → ℝ) (N : ℕ) (α : Fin p → Fin p → ℝ) (C : ℝ)
    (ω : Finset (Individual p)) :
    modelDensity β₀ X (fun _ _ ↦ 0)
      (unmarkedU (fun i₁ j ↦ stepPotential (R_S i₁ j)) (N : ℕ∞))
      (unmarkedV ψ (N : ℕ∞)) α (fun _ _ ↦ 0) C ω =
      C * Real.exp
        ((∑ i : Fin p, ((speciesSubconfig ω i).card : ℝ) * β₀ i) +
        (∑ i₂ : Fin p, ∑ z ∈ ω, α (indSpecies z) i₂ *
          ((min N
            ((speciesSubconfig (ω.erase z) i₂).filter
              (fun w ↦ ‖indLoc z - indLoc w‖ ≤ R_S (indSpecies z) i₂)).card : ℕ) : ℝ))) := by
  rw [modelDensity_def, modelLogWeight_def]
  simp only [covariateLogIntensity_def, zero_mul, sum_const_zero, add_zero]
  congr 2
  congr 1
  · rw [← sum_speciesSubconfig ω (fun z ↦ β₀ (indSpecies z))]
    refine sum_congr rfl (fun i _ ↦ ?_)
    have hconst : ∀ z ∈ speciesSubconfig ω i, β₀ (indSpecies z) = β₀ i := by
      intro z hz
      rw [(mem_speciesSubconfig.mp hz).2]
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
  · refine sum_congr rfl (fun i₂ _ ↦ sum_congr rfl (fun z _ ↦ ?_))
    rw [unmarkedU_stepPotential_eq_min]

/-! ### §3.1 Exponential-family representation for Baddeley et al. (2014) logistic regression -/

/-- Total dimension $p + pK + p^2 + p^2$ of the concatenated exponential-family parameter vector
$\theta = (\theta_0^\top, \theta_1^\top, \theta_2^\top, \theta_3^\top)^\top$ (`main.tex` §3.1,
lines 491–500). -/
abbrev expFamilyDim (p K : ℕ) : ℕ := p + p * K + p * p + p * p

/-- Sufficient statistic component $t_{0, i}(\omega) := |\omega_i|$ counting individuals of species
$i$ (`main.tex` §3.1, line 495). -/
def statT0 {p : ℕ} (ω : Finset (Individual p)) (i : Fin p) : ℝ :=
  ((speciesSubconfig ω i).card : ℝ)

theorem statT0_def {p : ℕ} (ω : Finset (Individual p)) (i : Fin p) :
    statT0 ω i = ((speciesSubconfig ω i).card : ℝ) := (rfl)

/-- Sufficient statistic component $s_{i, k}(\omega) := \sum_{(x, i, m) \in \omega_i} X_k(x)$ for
species $i$ and environmental covariate $k$ (`main.tex` §3.1, line 502). -/
def statS {p K : ℕ} (X : Fin K → Plane → ℝ) (ω : Finset (Individual p))
    (i : Fin p) (k : Fin K) : ℝ :=
  ∑ z ∈ speciesSubconfig ω i, X k (indLoc z)

theorem statS_def {p K : ℕ} (X : Fin K → Plane → ℝ) (ω : Finset (Individual p))
    (i : Fin p) (k : Fin K) :
    statS X ω i k = ∑ z ∈ speciesSubconfig ω i, X k (indLoc z) := (rfl)

/-- Sufficient statistic component $s_{i, j}(\omega) := \sum_{z \in \omega_i}
u(z, (\omega \setminus \{z\})_j)$ for short-range interaction between species $i$ and $j$
(`main.tex` §3.1, line 503). -/
noncomputable def statShort {p : ℕ} (u : Fin p → Individual p → Finset (Individual p) → ℝ)
    (ω : Finset (Individual p)) (i j : Fin p) : ℝ :=
  by
    classical
    exact ∑ z ∈ speciesSubconfig ω i, u j z (speciesSubconfig (ω.erase z) j)

theorem statShort_def {p : ℕ} [DecidableEq (Individual p)]
    (u : Fin p → Individual p → Finset (Individual p) → ℝ)
    (ω : Finset (Individual p)) (i j : Fin p) :
    statShort u ω i j = ∑ z ∈ speciesSubconfig ω i, u j z (speciesSubconfig (ω.erase z) j) := by
  unfold statShort
  convert rfl

/-- Sufficient statistic component $\widetilde{s}_{i, j}(\omega) := \sum_{z \in \omega_i}
v(z, (\omega \setminus \{z\})_j)$ for medium-range interaction between species $i$ and $j$
(`main.tex` §3.1, line 507). -/
noncomputable def statMed {p : ℕ} (v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (ω : Finset (Individual p)) (i j : Fin p) : ℝ :=
  by
    classical
    exact ∑ z ∈ speciesSubconfig ω i, v j z (speciesSubconfig (ω.erase z) j)

theorem statMed_def {p : ℕ} [DecidableEq (Individual p)]
    (v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (ω : Finset (Individual p)) (i j : Fin p) :
    statMed v ω i j = ∑ z ∈ speciesSubconfig ω i, v j z (speciesSubconfig (ω.erase z) j) := by
  unfold statMed
  convert rfl

/-- Concatenated natural parameter vector
$\theta := (\theta_0^\top, \theta_1^\top, \theta_2^\top, \theta_3^\top)^\top \in
\mathbb{R}^{p + pK + p^2 + p^2}$ (`main.tex` §3.1, line 491). -/
def expFamilyTheta {p K : ℕ} (β₀ : Fin p → ℝ) (β : Fin p → Fin K → ℝ)
    (α γ : Fin p → Fin p → ℝ) : Fin (expFamilyDim p K) → ℝ :=
  Fin.append
    (Fin.append
      (Fin.append β₀ (fun idx ↦ let q := finProdFinEquiv.symm idx; β q.1 q.2))
      (fun idx ↦ let q := finProdFinEquiv.symm idx; α q.1 q.2))
    (fun idx ↦ let q := finProdFinEquiv.symm idx; γ q.1 q.2)

/-- Concatenated sufficient statistic vector
$t(\omega) := (t_0(\omega)^\top, t_1(\omega)^\top, t_2(\omega)^\top, t_3(\omega)^\top)^\top \in
\mathbb{R}^{p + pK + p^2 + p^2}$ (`main.tex` §3.1, lines 494–508). -/
noncomputable def expFamilyStat {p K : ℕ} (X : Fin K → Plane → ℝ)
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (ω : Finset (Individual p)) : Fin (expFamilyDim p K) → ℝ :=
  Fin.append
    (Fin.append
      (Fin.append (statT0 ω) (fun idx ↦ let q := finProdFinEquiv.symm idx; statS X ω q.1 q.2))
      (fun idx ↦ let q := finProdFinEquiv.symm idx; statShort u ω q.1 q.2))
    (fun idx ↦ let q := finProdFinEquiv.symm idx; statMed v ω q.1 q.2)

/-- Marginal difference sufficient statistic vector
$t((x, i, m), \omega) := t(\omega \cup \{(x, i, m)\}) - t(\omega)$ (`main.tex` §3.1, line 515). -/
noncomputable def expFamilyDeltaStat {p K : ℕ} (X : Fin K → Plane → ℝ)
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ) (z : Individual p)
    (ω : Finset (Individual p)) : Fin (expFamilyDim p K) → ℝ :=
  by
    classical
    exact expFamilyStat X u v (insert z ω) - expFamilyStat X u v ω

theorem expFamilyDeltaStat_def {p K : ℕ} [DecidableEq (Individual p)] (X : Fin K → Plane → ℝ)
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ) (z : Individual p)
    (ω : Finset (Individual p)) :
    expFamilyDeltaStat X u v z ω = expFamilyStat X u v (insert z ω) - expFamilyStat X u v ω := by
  unfold expFamilyDeltaStat
  convert rfl

private theorem dotProduct_append {m n : ℕ} (a₁ b₁ : Fin m → ℝ) (a₂ b₂ : Fin n → ℝ) :
    Fin.append a₁ a₂ ⬝ᵥ Fin.append b₁ b₂ = a₁ ⬝ᵥ b₁ + a₂ ⬝ᵥ b₂ := by
  simp only [dotProduct]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  congr 1
  · refine sum_congr rfl (fun i _ ↦ ?_)
    rw [finSumFinEquiv_apply_left, Fin.append_left, Fin.append_left]
  · refine sum_congr rfl (fun j _ ↦ ?_)
    rw [finSumFinEquiv_apply_right, Fin.append_right, Fin.append_right]

private theorem dotProduct_finProd {m n : ℕ} (A B : Fin m → Fin n → ℝ) :
    (fun idx : Fin (m * n) ↦ let q := finProdFinEquiv.symm idx; A q.1 q.2) ⬝ᵥ
      (fun idx : Fin (m * n) ↦ let q := finProdFinEquiv.symm idx; B q.1 q.2) =
    ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := by
  simp only [dotProduct]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine sum_congr rfl (fun i _ ↦ sum_congr rfl (fun j _ ↦ ?_))
  simp

theorem expFamilyTheta_dotProduct_expFamilyStat {p K : ℕ} (β₀ : Fin p → ℝ)
    (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ) (α γ : Fin p → Fin p → ℝ)
    (ω : Finset (Individual p)) :
    expFamilyTheta β₀ β α γ ⬝ᵥ expFamilyStat X u v ω =
      modelLogWeight β₀ X β u v α γ ω := by
  classical
  unfold expFamilyTheta expFamilyStat
  rw [dotProduct_append, dotProduct_append, dotProduct_append,
    dotProduct_finProd, dotProduct_finProd, dotProduct_finProd]
  simp only [dotProduct]
  rw [modelLogWeight_def]
  have h01 :
      (∑ i : Fin p, β₀ i * statT0 ω i) +
      (∑ i : Fin p, ∑ k : Fin K, β i k * statS X ω i k) =
      ∑ z ∈ ω, covariateLogIntensity β₀ X β (indLoc z) (indSpecies z) := by
    rw [← sum_speciesSubconfig ω (fun z ↦ covariateLogIntensity β₀ X β (indLoc z) (indSpecies z)),
      ← sum_add_distrib]
    refine sum_congr rfl (fun i _ ↦ ?_)
    simp only [statT0_def, statS_def, covariateLogIntensity_def, sum_add_distrib]
    have hβ₀ : (∑ z ∈ speciesSubconfig ω i, β₀ (indSpecies z)) =
        β₀ i * ((speciesSubconfig ω i).card : ℝ) := by
      have hc : ∀ z ∈ speciesSubconfig ω i, β₀ (indSpecies z) = β₀ i :=
        fun z hz ↦ by rw [(mem_speciesSubconfig.mp hz).2]
      rw [sum_congr rfl hc, sum_const, nsmul_eq_mul, mul_comm]
    have hβk :
        (∑ k : Fin K, β i k * ∑ z ∈ speciesSubconfig ω i, X k (indLoc z)) =
        ∑ z ∈ speciesSubconfig ω i, ∑ k : Fin K, β (indSpecies z) k * X k (indLoc z) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl (fun z hz ↦ sum_congr rfl (fun k _ ↦ ?_))
      rw [(mem_speciesSubconfig.mp hz).2]
    rw [hβ₀, hβk]
  have hu :
      (∑ i : Fin p, ∑ j : Fin p, α i j * statShort u ω i j) =
      ∑ j : Fin p, ∑ z ∈ ω, α (indSpecies z) j * u j z (speciesSubconfig (ω.erase z) j) := by
    rw [sum_comm]
    refine sum_congr rfl (fun j _ ↦ ?_)
    rw [← sum_speciesSubconfig ω
      (fun z ↦ α (indSpecies z) j * u j z (speciesSubconfig (ω.erase z) j))]
    refine sum_congr rfl (fun i _ ↦ ?_)
    rw [statShort_def, mul_sum]
    refine sum_congr rfl (fun z hz ↦ ?_)
    rw [(mem_speciesSubconfig.mp hz).2]
  have hv :
      (∑ i : Fin p, ∑ j : Fin p, γ i j * statMed v ω i j) =
      ∑ j : Fin p, ∑ z ∈ ω, γ (indSpecies z) j * v j z (speciesSubconfig (ω.erase z) j) := by
    rw [sum_comm]
    refine sum_congr rfl (fun j _ ↦ ?_)
    rw [← sum_speciesSubconfig ω
      (fun z ↦ γ (indSpecies z) j * v j z (speciesSubconfig (ω.erase z) j))]
    refine sum_congr rfl (fun i _ ↦ ?_)
    rw [statMed_def, mul_sum]
    refine sum_congr rfl (fun z hz ↦ ?_)
    rw [(mem_speciesSubconfig.mp hz).2]
  rw [h01, hu, hv]

/-- Exponential-family representation of the Gibbs density
$j(\omega) = C \exp(\theta^\top t(\omega))$ (`main.tex` §3.1, eq. (7),
`\label{eq:ExponentialFamilyJanossy}`). -/
theorem modelDensity_eq_exponentialFamily {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (C : ℝ) (ω : Finset (Individual p)) :
    modelDensity β₀ X β u v α γ C ω =
      C * Real.exp (expFamilyTheta β₀ β α γ ⬝ᵥ expFamilyStat X u v ω) := by
  rw [modelDensity_def, expFamilyTheta_dotProduct_expFamilyStat]

/-- Direct identification of `modelDensity` with `ProbabilityTheory.expFamilyIntegrand` on the
canonical parameter and sufficient-statistic vectors (`main.tex` §3.1, eq. (7)). -/
theorem modelDensity_eq_expFamilyIntegrand {p K : ℕ} (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ)
    (β : Fin p → Fin K → ℝ) (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    (α γ : Fin p → Fin p → ℝ) (C : ℝ) (ω : Finset (Individual p)) :
    modelDensity β₀ X β u v α γ C ω =
      expFamilyIntegrand (fun _ ↦ C) (expFamilyStat X u v) (expFamilyTheta β₀ β α γ) ω := by
  rw [modelDensity_eq_exponentialFamily, expFamilyIntegrand_apply]
  rfl

/-- Exponential-family representation of the Papangelou conditional intensity
$\pi((x, i, m), \omega) = \exp(\theta^\top t((x, i, m), \omega))$ (`main.tex` §3.1, eq. (8),
`\label{eq:ExponentialFamilyPapangelou}`). -/
theorem papangelouIntensity_eq_exponentialFamily {p K : ℕ} (β₀ : Fin p → ℝ)
    (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ) (α γ : Fin p → Fin p → ℝ)
    {C : ℝ} (hC : C ≠ 0) (z : Individual p) (ω : Finset (Individual p)) :
    papangelouIntensity β₀ X β u v α γ C z ω =
      Real.exp (expFamilyTheta β₀ β α γ ⬝ᵥ expFamilyDeltaStat X u v z ω) := by
  classical
  rw [papangelouIntensity_eq_exp_sub β₀ X β u v α γ hC, expFamilyDeltaStat_def,
    dotProduct_sub, expFamilyTheta_dotProduct_expFamilyStat,
    expFamilyTheta_dotProduct_expFamilyStat]

/-- Baddeley et al. (2014) logistic regression link for Step 3 of `main.tex` §3.1 (line 525):
for dummy intensity $\rho > 0$ and normalizing constant $C \ne 0$, the conditional presence
probability $\frac{\pi(z, \omega \setminus \{z\})}{\pi(z, \omega \setminus \{z\}) + \rho}$ equals
the logistic function $\bigl(1 + \exp(-(\theta^\top t(z, \omega \setminus \{z\}) -
\log \rho))\bigr)^{-1}$. -/
theorem logisticLink_papangelouIntensity {p K : ℕ} [DecidableEq (Individual p)]
    (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ) (α γ : Fin p → Fin p → ℝ)
    {C : ℝ} (hC : C ≠ 0) (z : Individual p) (ω : Finset (Individual p))
    {ρ : ℝ} (hρ : 0 < ρ) :
    let lam := papangelouIntensity β₀ X β u v α γ C z (ω.erase z)
    lam / (lam + ρ) =
      (1 + Real.exp (-(expFamilyTheta β₀ β α γ ⬝ᵥ expFamilyDeltaStat X u v z (ω.erase z) -
        Real.log ρ)))⁻¹ := by
  intro lam
  have hlam : lam =
      Real.exp (expFamilyTheta β₀ β α γ ⬝ᵥ expFamilyDeltaStat X u v z (ω.erase z)) :=
    papangelouIntensity_eq_exponentialFamily β₀ X β u v α γ hC z (ω.erase z)
  have hlam_pos : 0 < lam := hlam ▸ Real.exp_pos _
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  have hsum_pos : 0 < lam + ρ := add_pos hlam_pos hρ
  have hexp :
      Real.exp (-(expFamilyTheta β₀ β α γ ⬝ᵥ expFamilyDeltaStat X u v z (ω.erase z) -
        Real.log ρ)) = ρ / lam := by
    rw [neg_sub, Real.exp_sub, Real.exp_log hρ, ← hlam]
  rw [hexp]
  field_simp [hlam_ne, hsum_pos.ne']

/-- Log-odds identity corresponding to `logisticLink_papangelouIntensity`:
$\log(p / (1 - p)) = \theta^\top t(z, \omega \setminus \{z\}) - \log \rho$. -/
theorem log_odds_papangelouIntensity {p K : ℕ} [DecidableEq (Individual p)]
    (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ) (α γ : Fin p → Fin p → ℝ)
    {C : ℝ} (hC : C ≠ 0) (z : Individual p) (ω : Finset (Individual p))
    {ρ : ℝ} (hρ : 0 < ρ) :
    let lam := papangelouIntensity β₀ X β u v α γ C z (ω.erase z)
    let prob := lam / (lam + ρ)
    Real.log (prob / (1 - prob)) =
      expFamilyTheta β₀ β α γ ⬝ᵥ expFamilyDeltaStat X u v z (ω.erase z) - Real.log ρ := by
  intro lam prob
  have hlam : lam =
      Real.exp (expFamilyTheta β₀ β α γ ⬝ᵥ expFamilyDeltaStat X u v z (ω.erase z)) :=
    papangelouIntensity_eq_exponentialFamily β₀ X β u v α γ hC z (ω.erase z)
  have hlam_pos : 0 < lam := hlam ▸ Real.exp_pos _
  have hsum_pos : 0 < lam + ρ := add_pos hlam_pos hρ
  have hratio : prob / (1 - prob) = lam / ρ := by
    dsimp [prob]
    field_simp [hsum_pos.ne', hρ.ne']
    ring
  rw [hratio, hlam, Real.log_div (Real.exp_ne_zero _) hρ.ne', Real.log_exp]

/-! ### Supplementary §1: Explicit computation of the Papangelou conditional intensity -/

/-- Explicit difference of the model log-weight under point insertion
$z_0 = (x, i, m) \notin \omega$ when $\alpha$ and $\gamma$ are symmetric
(`supplementary_material.tex` §1, eq. (1), `\label{eq:ModelPapangelou}`). -/
theorem modelLogWeight_insert_sub {p K : ℕ} [DecidableEq (Individual p)]
    (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    {α γ : Fin p → Fin p → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    {z₀ : Individual p} {ω : Finset (Individual p)} (hz₀ : z₀ ∉ ω) :
    modelLogWeight β₀ X β u v α γ (insert z₀ ω) - modelLogWeight β₀ X β u v α γ ω =
      β₀ (indSpecies z₀) +
      (∑ k : Fin K, β (indSpecies z₀) k * X k (indLoc z₀)) +
      (∑ i₂ : Fin p, α (indSpecies z₀) i₂ * u i₂ z₀ (speciesSubconfig ω i₂)) +
      (∑ z ∈ ω, α (indSpecies z₀) (indSpecies z) *
        (u (indSpecies z₀) z (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
          u (indSpecies z₀) z (speciesSubconfig (ω.erase z) (indSpecies z₀)))) +
      (∑ i₂ : Fin p, γ (indSpecies z₀) i₂ * v i₂ z₀ (speciesSubconfig ω i₂)) +
      (∑ z ∈ ω, γ (indSpecies z₀) (indSpecies z) *
        (v (indSpecies z₀) z (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
          v (indSpecies z₀) z (speciesSubconfig (ω.erase z) (indSpecies z₀)))) := by
  rw [modelLogWeight_def, modelLogWeight_def, sum_insert hz₀]
  have hinter (M : Fin p → Fin p → ℝ) (hM : IsSymmetricMatrix M)
      (w : Fin p → Individual p → Finset (Individual p) → ℝ) :
      (∑ i₂ : Fin p, ∑ z ∈ insert z₀ ω,
        M (indSpecies z) i₂ * w i₂ z (speciesSubconfig ((insert z₀ ω).erase z) i₂)) -
      (∑ i₂ : Fin p, ∑ z ∈ ω,
        M (indSpecies z) i₂ * w i₂ z (speciesSubconfig (ω.erase z) i₂)) =
      (∑ i₂ : Fin p, M (indSpecies z₀) i₂ * w i₂ z₀ (speciesSubconfig ω i₂)) +
      (∑ z ∈ ω, M (indSpecies z₀) (indSpecies z) *
        (w (indSpecies z₀) z (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
          w (indSpecies z₀) z (speciesSubconfig (ω.erase z) (indSpecies z₀)))) := by
    rw [← sum_sub_distrib]
    have hsplit : ∀ i₂ : Fin p,
        (∑ z ∈ insert z₀ ω,
          M (indSpecies z) i₂ * w i₂ z (speciesSubconfig ((insert z₀ ω).erase z) i₂)) -
        (∑ z ∈ ω, M (indSpecies z) i₂ * w i₂ z (speciesSubconfig (ω.erase z) i₂)) =
        M (indSpecies z₀) i₂ * w i₂ z₀ (speciesSubconfig ω i₂) +
        ∑ z ∈ ω, M (indSpecies z) i₂ *
          (w i₂ z (speciesSubconfig (insert z₀ (ω.erase z)) i₂) -
            w i₂ z (speciesSubconfig (ω.erase z) i₂)) := by
      intro i₂
      rw [sum_insert hz₀, erase_insert hz₀, add_sub_assoc, ← sum_sub_distrib]
      congr 1
      refine sum_congr rfl (fun z hz ↦ ?_)
      have hne : z ≠ z₀ := fun h ↦ hz₀ (h ▸ hz)
      have herase : (insert z₀ ω).erase z = insert z₀ (ω.erase z) := by
        ext x
        simp only [mem_erase, mem_insert]
        rcases eq_or_ne x z₀ with rfl | hx
        · simp [hne.symm]
        · simp [hx]
      rw [herase, ← mul_sub]
    simp_rw [hsplit]
    rw [sum_add_distrib]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl (fun z _ ↦ ?_)
    rw [sum_eq_single (indSpecies z₀)]
    · rw [hM (indSpecies z) (indSpecies z₀)]
    · intro i₂ _ hi₂
      rw [speciesSubconfig_insert_of_ne _ _ (Ne.symm hi₂), sub_self, mul_zero]
    · intro h
      exact False.elim (h (mem_univ _))
  have hu := hinter α hα u
  have hv := hinter γ hγ v
  simp only [covariateLogIntensity_def] at *
  linarith

/-- Explicit formula for the Papangelou conditional intensity $\pi((x, i, m), \omega)$ for
$(x, i, m) \notin \omega$ (`supplementary_material.tex` §1, eq. (1),
`\label{eq:ModelPapangelou}`). -/
theorem papangelouIntensity_explicit {p K : ℕ} [DecidableEq (Individual p)]
    (β₀ : Fin p → ℝ) (X : Fin K → Plane → ℝ) (β : Fin p → Fin K → ℝ)
    (u v : Fin p → Individual p → Finset (Individual p) → ℝ)
    {α γ : Fin p → Fin p → ℝ} (hα : IsSymmetricMatrix α) (hγ : IsSymmetricMatrix γ)
    {C : ℝ} (hC : C ≠ 0) {z₀ : Individual p} {ω : Finset (Individual p)} (hz₀ : z₀ ∉ ω) :
    papangelouIntensity β₀ X β u v α γ C z₀ ω =
      Real.exp
        (β₀ (indSpecies z₀) +
        (∑ k : Fin K, β (indSpecies z₀) k * X k (indLoc z₀)) +
        (∑ i₂ : Fin p, α (indSpecies z₀) i₂ * u i₂ z₀ (speciesSubconfig ω i₂)) +
        (∑ z ∈ ω, α (indSpecies z₀) (indSpecies z) *
          (u (indSpecies z₀) z (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
            u (indSpecies z₀) z (speciesSubconfig (ω.erase z) (indSpecies z₀)))) +
        (∑ i₂ : Fin p, γ (indSpecies z₀) i₂ * v i₂ z₀ (speciesSubconfig ω i₂)) +
        (∑ z ∈ ω, γ (indSpecies z₀) (indSpecies z) *
          (v (indSpecies z₀) z (speciesSubconfig (insert z₀ (ω.erase z)) (indSpecies z₀)) -
            v (indSpecies z₀) z (speciesSubconfig (ω.erase z) (indSpecies z₀))))) := by
  rw [papangelouIntensity_eq_exp_sub β₀ X β u v α γ hC,
    modelLogWeight_insert_sub β₀ X β u v hα hγ hz₀]

/-! ### §6.3 Average cross inhomogeneous $L$-function (`eq:AverageLFunction`) -/

/-- Average inhomogeneous cross $L$-function over $[0, R]$ (`main.tex` §6.3, eq. (9),
`\label{eq:AverageLFunction}`):
$$\overline{L_{i, j}} := \biggl[\frac{1}{R}\int_0^R (L_{i, j}(r) - r)\,\mathrm{d}r\biggr] \bigg/
  \biggl[\frac{1}{R}\int_0^R r\,\mathrm{d}r\biggr].$$ -/
noncomputable def averageLFunction (L : ℝ → ℝ) (R : ℝ) : ℝ :=
  ((1 / R) * ∫ r in (0 : ℝ)..R, (L r - r)) / ((1 / R) * ∫ r in (0 : ℝ)..R, r)

theorem averageLFunction_def (L : ℝ → ℝ) (R : ℝ) :
    averageLFunction L R =
      ((1 / R) * ∫ r in (0 : ℝ)..R, (L r - r)) / ((1 / R) * ∫ r in (0 : ℝ)..R, r) := (rfl)

/-- Identity (9) of `main.tex` (`\label{eq:AverageLFunction}`): for $R > 0$ and interval-integrable
$L$,
$$\overline{L_{i, j}} = \frac{2}{R^2} \int_0^R L_{i, j}(r)\,\mathrm{d}r - 1.$$ -/
theorem averageLFunction_eq (L : ℝ → ℝ) {R : ℝ} (hR : 0 < R)
    (hL : IntervalIntegrable L volume 0 R) :
    averageLFunction L R = (2 / R ^ 2) * (∫ r in (0 : ℝ)..R, L r) - 1 := by
  have hR0 : R ≠ 0 := hR.ne'
  have h1R : (1 / R) ≠ 0 := one_div_ne_zero hR0
  have hid : IntervalIntegrable (fun r : ℝ ↦ r) volume 0 R :=
    continuous_id.intervalIntegrable 0 R
  unfold averageLFunction
  rw [mul_div_mul_left _ _ h1R,
    intervalIntegral.integral_sub hL hid,
    integral_id]
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR0
  field_simp [hR2]
  ring

/-- Under the conditional Poisson or conditional independence null hypothesis where $L(r) = r$ on
$[0, R]$, the average $L$-function $\overline{L}$ equals zero (`main.tex` §6.3, lines 1124 and
1155). -/
theorem averageLFunction_id_eq_zero {R : ℝ} (hR : 0 < R) :
    averageLFunction (fun r ↦ r) R = 0 := by
  have hid : IntervalIntegrable (fun r : ℝ ↦ r) volume 0 R :=
    continuous_id.intervalIntegrable 0 R
  rw [averageLFunction_eq (fun r ↦ r) hR hid, integral_id]
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
  field_simp [hR2]
  ring

end Papers.arxiv_2205_03967
