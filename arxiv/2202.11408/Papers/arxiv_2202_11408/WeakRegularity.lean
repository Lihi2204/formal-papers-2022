module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Siemianowski, "Brezis--Kato Type
   Regularity Results for Higher Order Elliptic Operators", arXiv:2202.11408 (arXiv:2202.11408v1),
   https://arxiv.org/abs/2202.11408. Original paper copyright (c) 2022 Jakub Siemianowski,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_11408.StrongRegularity
public import Papers.arxiv_2202_11408.WeakReductions

/-!
# Brezis–Kato Regularity for Very Weak, Divergence-Form, and Polyharmonic Solutions

This module completes Section 3 of Jakub Siemianowski, *Brezis--Kato Type Regularity Results for
Higher Order Elliptic Operators* (`arXiv:2202.11408v1`), assembling the regularity theorems for
very weak solutions, divergence-form weak solutions, and polyharmonic weak solutions from the
strong-solution Brezis–Kato theory (`StrongRegularity`) and the distributional reductions
(`WeakReductions`):

* `Papers.arxiv_2202_11408.thm2_brezis_kato_veryWeak` and
  `Papers.arxiv_2202_11408.thm2_polynomial_growth_veryWeak`: Brezis–Kato `L^q_loc` regularity
  and `W^{2m, q}_loc ∩ C^{2m-1, h}_loc` regularity for very weak solutions `u ∈ L^p_loc(Ω)` with
  `p > N / (N - 2m)`.
* `Papers.arxiv_2202_11408.thm3_brezis_kato_divForm` and
  `Papers.arxiv_2202_11408.thm3_polynomial_growth_divForm`: Brezis–Kato `L^q_loc` regularity
  and `W^{2m, q}_loc ∩ C^{2m-1, h}_loc` regularity for divergence-form weak solutions
  `u ∈ W^{m, p}_loc(Ω)` with `p > N / (N - m)`.
* `Papers.arxiv_2202_11408.cor_polyharmonic_brezis_kato` and
  `Papers.arxiv_2202_11408.cor_polyharmonic_polynomial_growth`: specialization to `W^{m, 2}_loc`
  weak solutions of the polyharmonic equation `(-Δ)^m u = g(x, u)` for `N > 2m`.
* `Papers.arxiv_2202_11408.exists_nondegenerate_polyharmonic_witness`: concrete fourth-order
  (`m = 2`, `N = 5`) biharmonic witness on the unit ball jointly inhabiting the hypotheses of
  Corollary 3.4 and Theorem 3.3.

## Main declarations

* `Papers.arxiv_2202_11408.thm2_brezis_kato_veryWeak`
* `Papers.arxiv_2202_11408.thm2_polynomial_growth_veryWeak`
* `Papers.arxiv_2202_11408.thm3_brezis_kato_divForm`
* `Papers.arxiv_2202_11408.thm3_polynomial_growth_divForm`
* `Papers.arxiv_2202_11408.cor_polyharmonic_brezis_kato`
* `Papers.arxiv_2202_11408.cor_polyharmonic_polynomial_growth`
* `Papers.arxiv_2202_11408.exists_nondegenerate_polyharmonic_witness`

## Source correspondence

Corresponds to `main.tex` Section 3: Theorem 3.2 (`\label{thm:2}`,
`\eqref{eq:24}`, `\eqref{polynomial:2}`), Theorem 3.3 (`\label{thm:3}`, `\eqref{polynomial:3}`),
and Corollary 3.4 (lines 903–922).

## Formalization notes

See `README.md#formalization-notes` and `Papers.arxiv_2202_11408.Defs` regarding the
principal-part summation index `|\alpha| = |\beta| = m` in `IsDivFormElliptic`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_11408

open HigherOrderElliptic MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Topology

section VeryWeakRegularity

/-- Brezis–Kato local `L^q` integrability for very weak solutions: if `m ≥ 1`, `N > 2m`, `L` is
strongly elliptic on `Ω` with enhanced coefficient smoothness `HasSmoothCoeffAssumptions Ω m a`,
`g` is Carathéodory on `Ω`, and `u ∈ L^p_loc(Ω)` (`p > N / (N - 2m)`) is a very weak solution of
`Lu = g(x, u)` satisfying `HasBrezisKatoPotentialBound Ω m g u`, then `u ∈ L^q_loc(Ω)` for every
`1 ≤ q < ∞`. -/
theorem thm2_brezis_kato_veryWeak
    {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (hell : IsStronglyElliptic Ω m a)
    (hsmooth : HasSmoothCoeffAssumptions Ω m a)
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ} (hg : IsCaratheodoryOn Ω g)
    {p : ℝ} (hp : (N : ℝ) / ((N : ℝ) - 2 * (m : ℝ)) < p)
    {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu : MemComplexLpLoc Ω (ENNReal.ofReal p) u)
    (hvw : IsVeryWeakSolution Ω m a (fun x ↦ g x (u x)) u)
    (hpot : HasBrezisKatoPotentialBound Ω m g u) :
    ∀ q : ℝ, 1 ≤ q → MemComplexLpLoc Ω (ENNReal.ofReal q) u := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hN2m_pos : (0 : ℝ) < (N : ℝ) - 2 * (m : ℝ) := by
    have : (2 * m : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  have hdiv_gt_one : 1 < (N : ℝ) / ((N : ℝ) - 2 * (m : ℝ)) := by
    rw [one_lt_div hN2m_pos]
    linarith
  have hp1 : 1 < p := hdiv_gt_one.trans hp
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  let r : ℝ := (N : ℝ) * p / ((N : ℝ) + 2 * (m : ℝ) * p)
  have hr_den_pos : 0 < (N : ℝ) + 2 * (m : ℝ) * p := by positivity
  have hr1 : 1 < r := by
    dsimp only [r]
    rw [one_lt_div hr_den_pos]
    rw [div_lt_iff₀ hN2m_pos] at hp
    linarith
  have hg_r : MemComplexLpLoc Ω (ENNReal.ofReal r) (fun x ↦ g x (u x)) :=
    prop2_memComplexLpLoc_comp hm hN hg hp.le hu hpot
  have hu_wkp : MemComplexWkpRealLoc Ω r (2 * m) u :=
    lem_weak_memComplexWkpRealLoc hm (by omega) hell hsmooth hr1 hp1 hu hg_r hvw
  have hg_l1 : MemComplexLpLoc Ω 1 (fun x ↦ g x (u x)) := by
    have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.2 hr1.le
    exact hg_r.mono_exponent h1_le
  have hsol : IsStrongSolution Ω r m a g u :=
    isStrongSolution_of_isVeryWeakSolution hsmooth hu_wkp hg_l1 hvw
  have hcoeff : HasStandingCoeffAssumptions Ω m a :=
    (hasSmoothCoeffAssumptions_iff Ω m a |>.1 hsmooth).1
  exact thm1_brezis_kato_strong hm hN hr1 hell hcoeff hsol hpot

/-- Higher-order Sobolev and Hölder regularity for very weak solutions under polynomial growth:
if `m ≥ 1`, `N > 2m`, `L` is strongly elliptic on `Ω` with `HasSmoothCoeffAssumptions Ω m a`,
`g` is Carathéodory on `Ω` satisfying `HasPolynomialGrowth Ω g ((N + 2mp) / N)`, and
`u ∈ L^p_loc(Ω)` (`p > N / (N - 2m)`) is a very weak solution of `Lu = g(x, u)`, then
`u ∈ W^{2m, q}_loc(Ω)` for all `1 ≤ q < ∞` and `u ∈ C^{2m - 1, h}_loc(Ω)` for all `0 < h < 1`. -/
theorem thm2_polynomial_growth_veryWeak
    {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (hell : IsStronglyElliptic Ω m a)
    (hsmooth : HasSmoothCoeffAssumptions Ω m a)
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ} (hg : IsCaratheodoryOn Ω g)
    {p : ℝ} (hp : (N : ℝ) / ((N : ℝ) - 2 * (m : ℝ)) < p)
    {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu : MemComplexLpLoc Ω (ENNReal.ofReal p) u)
    (hvw : IsVeryWeakSolution Ω m a (fun x ↦ g x (u x)) u)
    (hpoly : HasPolynomialGrowth Ω g (((N : ℝ) + 2 * (m : ℝ) * p) / (N : ℝ))) :
    (∀ q : ℝ, 1 ≤ q → MemComplexWkpRealLoc Ω q (2 * m) u) ∧
      (∀ h : ℝ, ∀ hh0 : 0 < h, h < 1 →
        MemComplexCkHolderLoc Ω (2 * m - 1) ⟨h, hh0.le⟩ u) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hN2m_pos : (0 : ℝ) < (N : ℝ) - 2 * (m : ℝ) := by
    have : (2 * m : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  have hp_pos : 0 < p := (div_pos hN_pos hN2m_pos).trans hp
  have hr_nonneg : 0 ≤ ((N : ℝ) + 2 * (m : ℝ) * p) / (N : ℝ) := by positivity
  have hg_meas : AEStronglyMeasurable (fun x ↦ g x (u x)) (volume.restrict (Ω : Set _)) :=
    hg.aestronglyMeasurable_comp (MemComplexLpLoc.aestronglyMeasurable_restrict hu)
  have hpot : HasBrezisKatoPotentialBound Ω m g u :=
    polynomialGrowth_veryWeak_implies_brezisKatoPotential hm hN hg_meas hp hu hpoly
  have hu_all : ∀ q : ℝ, 1 ≤ q → MemComplexLpLoc Ω (ENNReal.ofReal q) u :=
    thm2_brezis_kato_veryWeak hm hN hell hsmooth hg hp hu hvw hpot
  have hg_all : ∀ q : ℝ, 1 ≤ q → MemComplexLpLoc Ω (ENNReal.ofReal q) (fun x ↦ g x (u x)) :=
    memComplexLpLoc_comp_of_polynomialGrowth hg_meas hu_all hr_nonneg hpoly
  have hwkp_all : ∀ q : ℝ, 1 ≤ q → MemComplexWkpRealLoc Ω q (2 * m) u := by
    intro q hq1
    let q' : ℝ := max q 2
    have hq'_gt_one : 1 < q' := lt_of_lt_of_le one_lt_two (le_max_right q 2)
    have hq'_wkp : MemComplexWkpRealLoc Ω q' (2 * m) u :=
      lem_weak_memComplexWkpRealLoc hm (by omega) hell hsmooth hq'_gt_one one_lt_two
        (hu_all 2 one_le_two) (hg_all q' hq'_gt_one.le) hvw
    exact hq'_wkp.mono_exponent hq1 (le_max_left q 2)
  refine ⟨hwkp_all, fun h hh0 hh1 ↦ ?_⟩
  have h2m : 2 * m - 1 + 1 = 2 * m := by omega
  exact MemComplexWkpRealLoc.memComplexCkHolderLoc_of_forall (k := 2 * m - 1) (by omega)
    (by rw [h2m]; exact hwkp_all) h hh0 hh1

end VeryWeakRegularity

section DivergenceAndPolyharmonicRegularity

/-- Brezis–Kato local `L^q` integrability for divergence-form weak solutions: if `m ≥ 1`,
`N > 2m`, `L` is an elliptic divergence-form operator with `HasDivFormCoeffAssumptions Ω m a`,
`g` is Carathéodory on `Ω`, and `u ∈ W^{m, p}_loc(Ω)` (`p > N / (N - m)`) is a weak solution of
`Lu = g(x, u)` satisfying `HasBrezisKatoPotentialBound Ω m g u`, then `u ∈ L^q_loc(Ω)` for every
`1 ≤ q < ∞`. -/
theorem thm3_brezis_kato_divForm
    {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {a : MultiIndex N → MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (hell : IsDivFormElliptic Ω m a)
    (ha : HasDivFormCoeffAssumptions Ω m a)
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ} (hg : IsCaratheodoryOn Ω g)
    {p : ℝ} (hp : (N : ℝ) / ((N : ℝ) - (m : ℝ)) < p)
    {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu : MemComplexWkpRealLoc Ω p m u)
    (hdiv : IsDivFormWeakSolution Ω m a (fun x ↦ g x (u x)) u)
    (hpot : HasBrezisKatoPotentialBound Ω m g u) :
    ∀ q : ℝ, 1 ≤ q → MemComplexLpLoc Ω (ENNReal.ofReal q) u := by
  by_cases hmp : (N : ℝ) ≤ (m : ℝ) * p
  · exact fun q hq1 ↦ hu.memComplexLpLoc_of_supercritical (by omega) hmp hq1
  · push Not at hmp
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
    have hNm_pos : (0 : ℝ) < (N : ℝ) - (m : ℝ) := by
      have : (2 * m : ℝ) < (N : ℝ) := by exact_mod_cast hN
      linarith
    have hN2m_pos : (0 : ℝ) < (N : ℝ) - 2 * (m : ℝ) := by
      have : (2 * m : ℝ) < (N : ℝ) := by exact_mod_cast hN
      linarith
    have hden_pos : 0 < (N : ℝ) - (m : ℝ) * p := sub_pos.2 hmp
    have hp_gt_one : 1 < p := by
      have h1 : 1 < (N : ℝ) / ((N : ℝ) - (m : ℝ)) := (one_lt_div hNm_pos).2 (by linarith)
      exact h1.trans hp
    let pStar : ℝ := (N : ℝ) * p / ((N : ℝ) - (m : ℝ) * p)
    have hpStar_gt : (N : ℝ) / ((N : ℝ) - 2 * (m : ℝ)) < pStar := by
      dsimp only [pStar]
      rw [div_lt_div_iff₀ hN2m_pos hden_pos]
      rw [div_lt_iff₀ hNm_pos] at hp
      nlinarith
    have hpStar_ge_one : 1 ≤ pStar := by
      have h1 : 1 < (N : ℝ) / ((N : ℝ) - 2 * (m : ℝ)) :=
        (one_lt_div hN2m_pos).2 (by linarith)
      exact (h1.trans hpStar_gt).le
    have hu_pStar : MemComplexLpLoc Ω (ENNReal.ofReal pStar) u :=
      hu.memComplexLpLoc_of_subcritical (by omega) hmp hpStar_ge_one le_rfl
    exact thm2_brezis_kato_veryWeak hm hN
      (isStronglyElliptic_nondivCoeffsOfDivForm hell)
      (hasSmoothCoeffAssumptions_nondivCoeffsOfDivForm ha)
      hg hpStar_gt hu_pStar
      (isVeryWeakSolution_nondivCoeffsOfDivForm ha hdiv) hpot

/-- Higher-order Sobolev and Hölder regularity for divergence-form weak solutions under polynomial
growth: if `m ≥ 1`, `N > 2m`, `L` is an elliptic divergence-form operator with
`HasDivFormCoeffAssumptions Ω m a`, `g` is Carathéodory on `Ω`, `u ∈ W^{m, p}_loc(Ω)`
(`p > N / (N - m)`) is a weak solution of `Lu = g(x, u)`, and `g` has polynomial growth of
exponent `(N + mp) / (N - mp)` when `p < N / m` (or arbitrary `r > 0` when `p ≥ N / m`), then
`u ∈ W^{2m, q}_loc(Ω)` for all `1 ≤ q < ∞` and `u ∈ C^{2m - 1, h}_loc(Ω)` for all `0 < h < 1`. -/
theorem thm3_polynomial_growth_divForm
    {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {a : MultiIndex N → MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (hell : IsDivFormElliptic Ω m a)
    (ha : HasDivFormCoeffAssumptions Ω m a)
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ} (hg : IsCaratheodoryOn Ω g)
    {p : ℝ} (hp : (N : ℝ) / ((N : ℝ) - (m : ℝ)) < p)
    {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu : MemComplexWkpRealLoc Ω p m u)
    (hdiv : IsDivFormWeakSolution Ω m a (fun x ↦ g x (u x)) u)
    (hpoly : if p < (N : ℝ) / (m : ℝ) then
        HasPolynomialGrowth Ω g (((N : ℝ) + (m : ℝ) * p) / ((N : ℝ) - (m : ℝ) * p))
      else
        ∃ r : ℝ, 0 < r ∧ HasPolynomialGrowth Ω g r) :
    (∀ q : ℝ, 1 ≤ q → MemComplexWkpRealLoc Ω q (2 * m) u) ∧
      (∀ h : ℝ, ∀ hh0 : 0 < h, h < 1 →
        MemComplexCkHolderLoc Ω (2 * m - 1) ⟨h, hh0.le⟩ u) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hg_meas : AEStronglyMeasurable (fun x ↦ g x (u x)) (volume.restrict (Ω : Set _)) :=
    hg.aestronglyMeasurable_comp (MemComplexLpLoc.aestronglyMeasurable_restrict hu.memComplexLpLoc)
  have ⟨hu_all, r₀, hr₀_nonneg, hpoly_r₀⟩ :
      (∀ q : ℝ, 1 ≤ q → MemComplexLpLoc Ω (ENNReal.ofReal q) u) ∧
        ∃ r₀ : ℝ, 0 ≤ r₀ ∧ HasPolynomialGrowth Ω g r₀ := by
    by_cases hpNm : p < (N : ℝ) / (m : ℝ)
    · simp only [hpNm, ↓reduceIte] at hpoly
      have hmp : (m : ℝ) * p < (N : ℝ) := by
        rw [lt_div_iff₀ hm_pos] at hpNm
        linarith
      have hNm_pos : (0 : ℝ) < (N : ℝ) - (m : ℝ) := by
        have : (2 * m : ℝ) < (N : ℝ) := by exact_mod_cast hN
        linarith
      have hp_pos : 0 < p := (div_pos hN_pos hNm_pos).trans hp
      have hden_pos : 0 < (N : ℝ) - (m : ℝ) * p := sub_pos.2 hmp
      let pStar : ℝ := (N : ℝ) * p / ((N : ℝ) - (m : ℝ) * p)
      have hpStar_ge_one : 1 ≤ pStar := by
        dsimp only [pStar]
        rw [le_div_iff₀ hden_pos, one_mul]
        rw [div_lt_iff₀ hNm_pos] at hp
        nlinarith
      have hu_pStar : MemComplexLpLoc Ω (ENNReal.ofReal pStar) u :=
        hu.memComplexLpLoc_of_subcritical (by omega) hmp hpStar_ge_one le_rfl
      have hpot : HasBrezisKatoPotentialBound Ω m g u :=
        polynomialGrowth_divForm_implies_brezisKatoPotential hm hN hg_meas hp hmp hu_pStar hpoly
      refine ⟨thm3_brezis_kato_divForm hm hN hell ha hg hp hu hdiv hpot,
        ((N : ℝ) + (m : ℝ) * p) / ((N : ℝ) - (m : ℝ) * p), by positivity, hpoly⟩
    · simp only [hpNm, ↓reduceIte] at hpoly
      push Not at hpNm
      have hmp : (N : ℝ) ≤ (m : ℝ) * p := by
        rw [div_le_iff₀ hm_pos] at hpNm
        linarith
      rcases hpoly with ⟨r₀, hr₀, hpr₀⟩
      exact ⟨fun q hq1 ↦ hu.memComplexLpLoc_of_supercritical (by omega) hmp hq1,
        r₀, hr₀.le, hpr₀⟩
  have hg_all : ∀ q : ℝ, 1 ≤ q → MemComplexLpLoc Ω (ENNReal.ofReal q) (fun x ↦ g x (u x)) :=
    memComplexLpLoc_comp_of_polynomialGrowth hg_meas hu_all hr₀_nonneg hpoly_r₀
  have hvw := isVeryWeakSolution_nondivCoeffsOfDivForm ha hdiv
  have hsmooth := hasSmoothCoeffAssumptions_nondivCoeffsOfDivForm ha
  have hell_nd := isStronglyElliptic_nondivCoeffsOfDivForm hell
  have hwkp_all : ∀ q : ℝ, 1 ≤ q → MemComplexWkpRealLoc Ω q (2 * m) u := by
    intro q hq1
    let q' : ℝ := max q 2
    have hq'_gt_one : 1 < q' := lt_of_lt_of_le one_lt_two (le_max_right q 2)
    have hq'_wkp : MemComplexWkpRealLoc Ω q' (2 * m) u :=
      lem_weak_memComplexWkpRealLoc hm (by omega) hell_nd hsmooth hq'_gt_one one_lt_two
        (hu_all 2 one_le_two) (hg_all q' hq'_gt_one.le) hvw
    exact hq'_wkp.mono_exponent hq1 (le_max_left q 2)
  refine ⟨hwkp_all, fun h hh0 hh1 ↦ ?_⟩
  have h2m : 2 * m - 1 + 1 = 2 * m := by omega
  exact MemComplexWkpRealLoc.memComplexCkHolderLoc_of_forall (k := 2 * m - 1) (by omega)
    (by rw [h2m]; exact hwkp_all) h hh0 hh1

private lemma memComplexLpLoc_one_of_polyharmonic_pot
    {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ} (hg : IsCaratheodoryOn Ω g)
    {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu₂ : MemComplexWkpRealLoc Ω 2 m u)
    (hpot : HasBrezisKatoPotentialBound Ω m g u) :
    MemComplexLpLoc Ω 1 (fun x ↦ g x (u x)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have h2mN : 2 * (m : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hmp : (m : ℝ) * 2 < (N : ℝ) := by linarith
  have hN2m_pos : (0 : ℝ) < (N : ℝ) - 2 * (m : ℝ) := by linarith
  let s : ℝ := (N : ℝ) * 2 / ((N : ℝ) - (m : ℝ) * 2)
  have hs_ge : (N : ℝ) / ((N : ℝ) - 2 * (m : ℝ)) ≤ s := by
    dsimp only [s]
    rw [div_le_div_iff₀ hN2m_pos (by linarith)]
    nlinarith
  have hs1 : 1 ≤ s := by
    have h1 : 1 < (N : ℝ) / ((N : ℝ) - 2 * (m : ℝ)) := (one_lt_div hN2m_pos).2 (by linarith)
    exact (h1.trans_le hs_ge).le
  have hu_s : MemComplexLpLoc Ω (ENNReal.ofReal s) u :=
    hu₂.memComplexLpLoc_of_subcritical (by omega) hmp hs1 le_rfl
  have hg_r := prop2_memComplexLpLoc_comp hm hN hg hs_ge hu_s hpot
  have hr1 : 1 ≤ (N : ℝ) * s / ((N : ℝ) + 2 * (m : ℝ) * s) := by
    have hs_pos : 0 < s := zero_lt_one.trans_le hs1
    rw [le_div_iff₀ (by positivity), one_mul]
    rw [div_le_iff₀ hN2m_pos] at hs_ge
    nlinarith
  exact hg_r.mono_exponent (ENNReal.one_le_ofReal.2 hr1)

/-- Brezis–Kato local `L^q` integrability for polyharmonic weak solutions: if `m ≥ 1`, `N > 2m`,
`g` is Carathéodory on `Ω`, and `u ∈ W^{m, 2}_loc(Ω)` is a weak solution of `(-Δ)^m u = g(x, u)`
satisfying `HasBrezisKatoPotentialBound Ω m g u`, then `u ∈ L^q_loc(Ω)` for every `1 ≤ q < ∞`. -/
theorem cor_polyharmonic_brezis_kato
    {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ} (hg : IsCaratheodoryOn Ω g)
    {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hsol : IsPolyharmonicWeakSolution Ω m g u)
    (hpot : HasBrezisKatoPotentialBound Ω m g u) :
    ∀ q : ℝ, 1 ≤ q → MemComplexLpLoc Ω (ENNReal.ofReal q) u := by
  have hu₂_real : MemComplexWkpRealLoc Ω 2 m u := by
    rcases (isPolyharmonicWeakSolution_def Ω m g u).1 hsol with ⟨hu₂_wkp, _, _⟩
    rw [memComplexWkpRealLoc_def]
    have h12 : (1 : ℝ) ≤ 2 := by norm_num
    have : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨ENNReal.one_le_ofReal.2 h12⟩
    exact ⟨h12, hu₂_wkp.mono_exponent (by norm_num)⟩
  have hg_l1 : MemComplexLpLoc Ω 1 (fun x ↦ g x (u x)) :=
    memComplexLpLoc_one_of_polyharmonic_pot hm hN hg hu₂_real hpot
  obtain ⟨hu₂, hdiv⟩ := isDivFormWeakSolution_polyharmonic hg_l1 hsol
  have hNm_pos : (0 : ℝ) < (N : ℝ) - (m : ℝ) := by
    have : (2 * m : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  have hp : (N : ℝ) / ((N : ℝ) - (m : ℝ)) < 2 := by
    rw [div_lt_iff₀ hNm_pos]
    have : (2 * m : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  exact thm3_brezis_kato_divForm hm hN isDivFormElliptic_polyharmonicDivCoeffs
    hasDivFormCoeffAssumptions_polyharmonicDivCoeffs hg hp hu₂ hdiv hpot

/-- Higher-order Sobolev and Hölder regularity for polyharmonic weak solutions under critical
Sobolev polynomial growth: if `m ≥ 1`, `N > 2m`, `g` is Carathéodory on `Ω` satisfying
`HasPolynomialGrowth Ω g ((N + 2m) / (N - 2m))`, and `u ∈ W^{m, 2}_loc(Ω)` is a weak solution of
`(-Δ)^m u = g(x, u)`, then `u ∈ W^{2m, q}_loc(Ω)` for all `1 ≤ q < ∞` and
`u ∈ C^{2m - 1, h}_loc(Ω)` for all `0 < h < 1`. -/
theorem cor_polyharmonic_polynomial_growth
    {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ} (hg : IsCaratheodoryOn Ω g)
    {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hsol : IsPolyharmonicWeakSolution Ω m g u)
    (hpoly : HasPolynomialGrowth Ω g (((N : ℝ) + 2 * (m : ℝ)) / ((N : ℝ) - 2 * (m : ℝ)))) :
    (∀ q : ℝ, 1 ≤ q → MemComplexWkpRealLoc Ω q (2 * m) u) ∧
      (∀ h : ℝ, ∀ hh0 : 0 < h, h < 1 →
        MemComplexCkHolderLoc Ω (2 * m - 1) ⟨h, hh0.le⟩ u) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have h2mN : (2 * (m : ℝ)) < (N : ℝ) := by exact_mod_cast hN
  have hNm_pos : (0 : ℝ) < (N : ℝ) - (m : ℝ) := by linarith
  have hp : (N : ℝ) / ((N : ℝ) - (m : ℝ)) < 2 := by
    rw [div_lt_iff₀ hNm_pos]
    linarith
  have h2lt : (2 : ℝ) < (N : ℝ) / (m : ℝ) := by
    rw [lt_div_iff₀ hm_pos]
    linarith
  have hexp_eq : (((N : ℝ) + (m : ℝ) * 2) / ((N : ℝ) - (m : ℝ) * 2)) =
      (((N : ℝ) + 2 * (m : ℝ)) / ((N : ℝ) - 2 * (m : ℝ))) := by ring
  have hu₂_real : MemComplexWkpRealLoc Ω 2 m u := by
    rcases (isPolyharmonicWeakSolution_def Ω m g u).1 hsol with ⟨hu₂_wkp, _, _⟩
    rw [memComplexWkpRealLoc_def]
    have h12 : (1 : ℝ) ≤ 2 := by norm_num
    have : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨ENNReal.one_le_ofReal.2 h12⟩
    exact ⟨h12, hu₂_wkp.mono_exponent (by norm_num)⟩
  have hmp : (m : ℝ) * 2 < (N : ℝ) := by linarith
  have hN2m_pos : (0 : ℝ) < (N : ℝ) - (m : ℝ) * 2 := by linarith
  let s : ℝ := (N : ℝ) * 2 / ((N : ℝ) - (m : ℝ) * 2)
  have hs1 : 1 ≤ s := by
    dsimp only [s]
    rw [le_div_iff₀ hN2m_pos, one_mul]
    linarith
  have hu_s : MemComplexLpLoc Ω (ENNReal.ofReal s) u :=
    hu₂_real.memComplexLpLoc_of_subcritical (by omega) hmp hs1 le_rfl
  have hg_meas : AEStronglyMeasurable (fun x ↦ g x (u x)) (volume.restrict (Ω : Set _)) :=
    hg.aestronglyMeasurable_comp
      (MemComplexLpLoc.aestronglyMeasurable_restrict hu₂_real.memComplexLpLoc)
  have hpot : HasBrezisKatoPotentialBound Ω m g u :=
    polynomialGrowth_divForm_implies_brezisKatoPotential hm hN hg_meas hp hmp hu_s
      (hexp_eq.symm ▸ hpoly)
  have hg_l1 : MemComplexLpLoc Ω 1 (fun x ↦ g x (u x)) :=
    memComplexLpLoc_one_of_polyharmonic_pot hm hN hg hu₂_real hpot
  obtain ⟨hu₂, hdiv⟩ := isDivFormWeakSolution_polyharmonic hg_l1 hsol
  exact thm3_polynomial_growth_divForm hm hN isDivFormElliptic_polyharmonicDivCoeffs
    hasDivFormCoeffAssumptions_polyharmonicDivCoeffs hg hp hu₂ hdiv
    (by simp only [h2lt, ↓reduceIte, hexp_eq]; exact hpoly)

/-- Non-degenerate fourth-order (`m = 2`, `N = 5`) biharmonic witness on the open unit ball in
`ℝ^5`: the non-constant complex affine harmonic function `u(x) = x₀ + i` and the Carathéodory
nonlinearity `g(x, s) = s - (x₀ + i)` jointly satisfy all hypotheses of
`cor_polyharmonic_brezis_kato` and `cor_polyharmonic_polynomial_growth`. -/
theorem exists_nondegenerate_polyharmonic_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 5)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ (g : EuclideanSpace ℝ (Fin 5) → ℂ → ℂ) (u : EuclideanSpace ℝ (Fin 5) → ℂ),
      (∃ x ∈ Ω, ∃ y ∈ Ω, u x ≠ u y) ∧
      (∃ x ∈ Ω, g x 0 ≠ 0) ∧
      IsCaratheodoryOn Ω g ∧
      IsPolyharmonicWeakSolution Ω 2 g u ∧
      HasBrezisKatoPotentialBound Ω 2 g u ∧
      HasPolynomialGrowth Ω g (((5 : ℝ) + 2 * (2 : ℝ)) / ((5 : ℝ) - 2 * (2 : ℝ))) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 5)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let u : EuclideanSpace ℝ (Fin 5) → ℂ := fun x ↦ (x 0 : ℂ) + Complex.I
  let g : EuclideanSpace ℝ (Fin 5) → ℂ → ℂ := fun x s ↦ s - u x
  have hu_cd : ContDiff ℝ (∞ : ℕ∞ω) u :=
    ((Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 5))).contDiff).add contDiff_const
  refine ⟨g, u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, Metric.mem_ball_self zero_lt_one, EuclideanSpace.single 0 (1 / 2 : ℝ), ?_, ?_⟩
    · change EuclideanSpace.single 0 (1 / 2 : ℝ) ∈ Metric.ball 0 1
      rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg] <;> norm_num
    · intro heq; have hre := congrArg Complex.re heq; simp [u] at hre
  · refine ⟨0, Metric.mem_ball_self zero_lt_one, ?_⟩
    intro heq
    have him := congrArg Complex.im heq
    simp [g, u] at him
  · rw [isCaratheodoryOn_iff]
    exact ⟨fun s ↦ (continuous_const.sub hu_cd.continuous).aestronglyMeasurable,
      fun x _ ↦ continuous_id.sub continuous_const⟩
  · rw [isPolyharmonicWeakSolution_def]
    obtain ⟨hu_wkp, _, _⟩ := exists_mem_complexCkHolderLoc_and_memComplexWkpLoc_ne_zero
      (N := 4) (Ω := Ω) (p := 2) 1 (γ := (1 / 2 : ℝ≥0)) (by norm_num) (by norm_num)
    refine ⟨hu_wkp, fun k hk φ ↦ ?_, fun k hk _ ↦ by omega⟩
    have hk1 : k = 1 := by omega
    subst hk1
    have hweak0 : weakIteratedLaplacian 1 hu_wkp =ᵐ[volume.restrict (Ω : Set _)] 0 := by
      have hall : ∀ α : {α // α ∈ multiIndicesEq 5 1},
          localWeakMultiDeriv (2 • α.1)
            (by
              have hdeg : MultiIndex.degree α.1 = 1 := mem_multiIndicesEq.1 α.2
              rw [MultiIndex.degree_def] at hdeg
              simp [MultiIndex.degree_def, ← Finset.mul_sum, hdeg])
            hu_wkp =ᵐ[volume.restrict (Ω : Set _)] 0 := by
        intro α
        have hdeg : MultiIndex.degree α.1 = 1 := mem_multiIndicesEq.1 α.2
        have hdeg2 : MultiIndex.degree (2 • α.1) ≤ 2 := by
          rw [MultiIndex.degree_def] at hdeg ⊢
          simp [← Finset.mul_sum, hdeg]
        have hcompat := localWeakMultiDeriv_contDiff_compat (2 • α.1) hdeg2 hu_wkp
          ((hu_cd.of_le (by simp)).contDiffOn) Filter.EventuallyEq.rfl
        refine hcompat.trans (Filter.Eventually.of_forall fun x ↦ ?_)
        obtain ⟨i, hi⟩ : ∃ i : Fin 5, 0 < α.1 i := by
          by_contra! hall0
          have : MultiIndex.degree α.1 = 0 := by
            rw [MultiIndex.degree_def]
            exact Finset.sum_eq_zero fun j _ ↦ Nat.le_zero.1 (hall0 j)
          omega
        let β : MultiIndex 5 := 2 • α.1 - Pi.single i 2
        have h2α : (2 • α.1 : MultiIndex 5) = (β + Pi.single i 1) + Pi.single i 1 := by
          ext j; by_cases hji : j = i
          · subst hji; simp [β, Pi.smul_apply]; omega
          · simp [β, hji, Pi.smul_apply]
        have h1 : coordMultiDeriv (Pi.single i 1) u = fun _ ↦ if i = 0 then (1 : ℂ) else 0 := by
          funext z; rw [coordMultiDeriv_single_one]
          have hfd : HasFDerivAt u
              (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 5))) z :=
            (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 5))).hasFDerivAt.add_const
              Complex.I
          rw [hfd.fderiv]; by_cases hi0 : i = 0 <;> simp [hi0, EuclideanSpace.proj]
        have h2 : coordMultiDeriv (Pi.single i 1)
            (fun _ : EuclideanSpace ℝ (Fin 5) ↦ if i = 0 then (1 : ℂ) else 0) = 0 :=
          funext fun _ ↦ by simp [coordMultiDeriv_single_one]
        rw [h2α, coordMultiDeriv_add_index (β + Pi.single i 1) (Pi.single i 1)
            ((hu_cd.contDiffAt).of_le (by simp)), h1,
          coordMultiDeriv_add_index β (Pi.single i 1) contDiff_const.contDiffAt, h2]
        simp [coordMultiDeriv_def]
      have hattach : ∀ᵐ x ∂volume.restrict (Ω : Set _),
          ∀ α : {α // α ∈ multiIndicesEq 5 1},
            localWeakMultiDeriv (2 • α.1)
              (by
                have hdeg : MultiIndex.degree α.1 = 1 := mem_multiIndicesEq.1 α.2
                rw [MultiIndex.degree_def] at hdeg
                simp [MultiIndex.degree_def, ← Finset.mul_sum, hdeg])
              hu_wkp x = 0 :=
        ae_all_iff.2 hall
      filter_upwards [hattach] with x hx
      rw [weakIteratedLaplacian_def]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [hx α, mul_zero]
    have hsupp : ∀ x, x ∉ (Ω : Set _) → iteratedLaplacian 1 (φ : _ → ℂ) x = 0 := by
      intro x hxΩ
      have hx_tsupp : x ∉ tsupport (φ : _ → ℂ) := fun h ↦ hxΩ (φ.tsupport_subset h)
      rw [iteratedLaplacian_succ, iteratedLaplacian_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hzero_nhds : (φ : _ → ℂ) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.1 hx_tsupp
      rw [coordMultiDeriv_congr_of_eventuallyEq (Pi.single i 2) hzero_nhds]
      simp [coordMultiDeriv_def]
    have hint_lhs :
        (∫ x, weakIteratedLaplacian 1 hu_wkp x * iteratedLaplacian 1 (φ : _ → ℂ) x) =
        ∫ x in (Ω : Set _),
          weakIteratedLaplacian 1 hu_wkp x * iteratedLaplacian 1 (φ : _ → ℂ) x := by
      rw [← integral_indicator Ω.isOpen.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ (Ω : Set _)
      · simp [hx]
      · simp [hx, hsupp x hx]
    rw [hint_lhs]
    have hzero_int :
        (∫ x in (Ω : Set _),
          weakIteratedLaplacian 1 hu_wkp x * iteratedLaplacian 1 (φ : _ → ℂ) x) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hweak0] with x hx
      simp [hx]
    rw [hzero_int]
    simp [g]
  · rw [hasBrezisKatoPotentialBound_def]
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun U hU ↦ ?_,
      Filter.Eventually.of_forall fun x ↦ ?_⟩
    · have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 5)))) :=
        ⟨by rw [Measure.restrict_apply_univ]
            exact (measure_mono subset_closure).trans_lt hU.1.measure_lt_top⟩
      exact memLp_const (1 : ℂ)
    · have hpos : 0 ≤ 1 + ‖u x‖ := by positivity
      simpa [g] using hpos
  · rw [hasPolynomialGrowth_def]
    let r : ℝ := ((5 : ℝ) + 2 * (2 : ℝ)) / ((5 : ℝ) - 2 * (2 : ℝ))
    have hr1 : 1 ≤ r := by norm_num [r]
    refine ⟨3, by norm_num, fun x hx s ↦ ?_⟩
    have hx_norm : ‖x‖ < 1 := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hx
    have hx0_norm : ‖(x 0 : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real]
      exact (PiLp.norm_apply_le x 0).trans hx_norm.le
    have hu_norm : ‖u x‖ ≤ 2 := by
      calc ‖(x 0 : ℂ) + Complex.I‖
          ≤ ‖(x 0 : ℂ)‖ + ‖Complex.I‖ := norm_add_le _ _
        _ ≤ 1 + 1 := add_le_add hx0_norm (by simp)
        _ = 2 := by norm_num
    have hg_norm : ‖g x s‖ ≤ ‖s‖ + 2 :=
      (norm_sub_le s (u x)).trans (add_le_add_right hu_norm ‖s‖)
    change ‖g x s‖ ≤ 3 * (1 + ‖s‖ ^ r)
    by_cases hs1 : ‖s‖ ≤ 1
    · have hrpow_nn : 0 ≤ ‖s‖ ^ r := Real.rpow_nonneg (norm_nonneg s) r
      linarith
    · push Not at hs1
      have hpow : ‖s‖ ≤ ‖s‖ ^ r := by simpa using Real.rpow_le_rpow_of_exponent_le hs1.le hr1
      linarith

end DivergenceAndPolyharmonicRegularity

end Papers.arxiv_2202_11408
