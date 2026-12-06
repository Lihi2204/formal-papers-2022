module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ibrahim Ekren, Xin Zhang,
   "A PDE approach for regret bounds under partial monitoring", arXiv:2209.01256,
   https://arxiv.org/abs/2209.01256. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01256.GaussianHeatExtrema
public import Papers.arxiv_2209_01256.UpperBound

/-!
# Backward Heat Potential Upper Bound (Example 4.1)

Formalization of Example 4.1 of Bayraktar, Ekren, and Zhang, *A PDE approach for
regret bounds under partial monitoring* (`arXiv:2209.01256v1`, `arXiv:2209.01256`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_01256.heatMaxPotential_hasDerivativeGrowth`: derivative blowup condition
  (Eq. (4.4)) for the backward heat potential $\phi_\sigma$.
- `Papers.arxiv_2209_01256.heatMaxPotential_isSimplePDESupersolution`: verification that the
  standard backward heat potential $\phi_1$ satisfies `IsSimplePDESupersolution`.
- `Papers.arxiv_2209_01256.example_upperBound_sqrt_two_log`: asymptotic $\sqrt{2 T \log K}$
  regret upper bound for initial belief $m_0 = \delta_0$ (Example 4.1).

## Source correspondence

- `BEZ_verification_sep1.tex` (`arXiv:2209.01256v1`):
  - Sec. 4, Example 4.1 (L719–743): `heatMaxPotential_hasDerivativeGrowth`,
    `heatMaxPotential_isSimplePDESupersolution`, `example_upperBound_sqrt_two_log`.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology NNReal ENNReal InnerProductSpace BigOperators

namespace Papers.arxiv_2209_01256

private abbrev E (K : ℕ) : Type := EuclideanSpace ℝ (Fin K)
private abbrev Meas (K : ℕ) : Type := Measure (EuclideanSpace ℝ (Fin K))

/-! ### Backward Heat Potential Upper Bound (Example 4.1) -/

section HeatExampleUpperBound

/-- For every `0 < K` and `0 < σ`, the backward heat potential `heatMaxPotential σ` satisfies
`HasDerivativeGrowth (heatMaxPotential σ) C`. -/
theorem heatMaxPotential_hasDerivativeGrowth {K : ℕ} (hK : 0 < K) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > 0, HasDerivativeGrowth (heatMaxPotential (K := K) σ) C := by
  obtain ⟨C, hC0, hbounds⟩ := exists_heatMaxPotential_deriv_bounds hK hσ
  refine ⟨C, hC0, hC0, ?_, ?_, hbounds⟩
  · exact (continuousOn_heatMaxPotential hK hσ).mono
      (Set.prod_mono (Set.Icc_subset_Iic_self) Set.Subset.rfl)
  · refine ⟨1, one_pos, ?_⟩
    exact ((contDiffOn_heatMaxPotential hK hσ).of_le (by simp)).mono
      (Set.prod_mono (Set.Ioo_subset_Iio_self) Set.Subset.rfl)

/-- Example 4.1: for `0 < K`, the standard backward heat potential
$\phi_1(t, x) = \mathrm{heatMaxPotential}\ 1\ t\ x$ satisfies `IsSimplePDESupersolution`. -/
theorem heatMaxPotential_isSimplePDESupersolution {K : ℕ} (hK : 0 < K) :
    IsSimplePDESupersolution (heatMaxPotential (K := K) 1) := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact (contDiff_heatMaxPotential hK one_pos ht.2).of_le (by simp)
  · intro t ht x
    exact (hasDerivAt_heatMaxPotential hK one_pos ht.2 x).differentiableAt
  · intro t ht x
    rw [(hasDerivAt_heatMaxPotential hK one_pos ht.2 x).deriv, ← trace_hessianMatrix_eq_laplacian]
    have htr_le : ∀ (i : Fin K) (a : AdvDist K),
        Matrix.trace (hessianMatrix (heatMaxPotential 1) t x * stepSecondMoment i a) ≤
          (hessianMatrix (heatMaxPotential 1) t x).trace := by
      intro i a
      rw [trace_mul_stepSecondMoment]
      have hquad_le : ∀ j : Finset (Fin K),
          dotProduct (subsetVec K j).ofLp
            ((hessianMatrix (heatMaxPotential 1) t x).mulVec (subsetVec K j).ofLp) ≤
            (hessianMatrix (heatMaxPotential 1) t x).trace := by
        intro j
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hK) with hK1 | hK2
        · subst hK1
          have hzero := hessianMatrix_mulVec_onesVec_eq_zero
            ((contDiff_heatMaxPotential hK one_pos ht.2).of_le (by simp))
            (fun y c ↦ by simpa [onesVec_def] using heatMaxPotential_add_smul_ones hK one_pos t c y)
            x
          have h00 : hessianMatrix (heatMaxPotential 1) t x 0 0 = 0 := by
            have := congrArg (fun v : E 1 ↦ v 0) hzero
            simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, onesVec_apply] using this
          simp only [Matrix.trace, Matrix.diag, dotProduct, Matrix.mulVec, Fin.sum_univ_one]
          rw [h00]
          simp
        · simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, subsetVec_apply, Matrix.trace,
            Matrix.diag]
          have hdiag_split : (∑ p : Fin K, ∑ q : Fin K,
              (if p ∈ j then (1 : ℝ) else 0) *
                (hessianMatrix (heatMaxPotential 1) t x p q * if q ∈ j then 1 else 0)) =
              (∑ p ∈ j, hessianMatrix (heatMaxPotential 1) t x p p) +
                ∑ p ∈ j, ∑ q ∈ j.erase p, hessianMatrix (heatMaxPotential 1) t x p q := by
            have h1 : ∀ p : Fin K, (∑ q : Fin K,
                (if p ∈ j then (1 : ℝ) else 0) *
                  (hessianMatrix (heatMaxPotential 1) t x p q * if q ∈ j then 1 else 0)) =
                if p ∈ j then ∑ q ∈ j, hessianMatrix (heatMaxPotential 1) t x p q else 0 := by
              intro p
              by_cases hp : p ∈ j
              · simp only [hp, ↓reduceIte, one_mul, mul_ite, mul_one, mul_zero,
                  ← Finset.sum_filter]
                congr 1; ext q; simp
              · simp [hp]
            simp_rw [h1, ← Finset.sum_filter]
            have hfil : Finset.univ.filter (fun p : Fin K ↦ p ∈ j) = j := by ext p; simp
            rw [hfil, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            rw [← Finset.add_sum_erase j (fun q ↦ hessianMatrix (heatMaxPotential 1) t x p q) hp]
          rw [hdiag_split]
          have hoff_nonpos : ∑ p ∈ j, ∑ q ∈ j.erase p,
              hessianMatrix (heatMaxPotential 1) t x p q ≤ 0 := by
            refine Finset.sum_nonpos fun p _ ↦ Finset.sum_nonpos fun q hq ↦ ?_
            have hpq : p ≠ q := (Finset.ne_of_mem_erase hq).symm
            exact (heatMaxPotential_hessian_off_diag_neg hK2 one_pos ht.2 x hpq).le
          have hdiag_le : ∑ p ∈ j, hessianMatrix (heatMaxPotential 1) t x p p ≤
              ∑ p : Fin K, hessianMatrix (heatMaxPotential 1) t x p p := by
            refine Finset.sum_le_univ_sum_of_nonneg fun p ↦ ?_
            exact (heatMaxPotential_hessian_diag_pos hK2 one_pos ht.2 x p).le
          linarith
      calc ∑ j : Finset (Fin K), a.1 j *
              (if i ∈ j then
                dotProduct (subsetVec K (Finset.univ \ j)).ofLp
                  ((hessianMatrix (heatMaxPotential 1) t x).mulVec
                    (subsetVec K (Finset.univ \ j)).ofLp)
              else
                dotProduct (subsetVec K j).ofLp
                  ((hessianMatrix (heatMaxPotential 1) t x).mulVec (subsetVec K j).ofLp))
          ≤ ∑ j : Finset (Fin K), a.1 j * (hessianMatrix (heatMaxPotential 1) t x).trace := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (a.2.1 j)
            split_ifs
            · exact hquad_le (Finset.univ \ j)
            · exact hquad_le j
        _ = (hessianMatrix (heatMaxPotential 1) t x).trace := by
            rw [← Finset.sum_mul, a.2.2, one_mul]
    have hci : (⨆ p : Fin K × AdvDist K,
        Matrix.trace (hessianMatrix (heatMaxPotential 1) t x * stepSecondMoment p.1 p.2)) ≤
        (hessianMatrix (heatMaxPotential 1) t x).trace :=
      ciSup_le fun ⟨i, a⟩ ↦ htr_le i a
    linarith
  · intro x
    rw [heatMaxPotential_one hK, maxCoord_def]
    simp [hK]
  · intro t _ x c
    simpa [onesVec_def] using heatMaxPotential_add_smul_ones hK one_pos t c x
  · intro t ht x i
    rw [spatialGrad_apply, basisVec_def]
    exact heatMaxPotential_fderiv_single_nonneg hK one_pos ht.2 x i

/-- Example 4.1: when the initial belief is $m_0 = \delta_0$, the asymptotic
normalized minimax regret satisfies
$\limsup_{T \to \infty} T^{-1/2} v_T(\delta_0) \le \sqrt{2 \log K}$. -/
theorem example_upperBound_sqrt_two_log {K : ℕ} (hK : 0 < K) :
    (∀ ε > 0, ∀ᶠ T : ℕ in atTop,
      (Real.sqrt T)⁻¹ * valueFun T (diracProba (0 : EuclideanSpace ℝ (Fin K))) ≤
        Real.sqrt (2 * Real.log K) + ε) ∧
    Filter.limsup (fun T : ℕ ↦
      (Real.sqrt T)⁻¹ * valueFun T (diracProba (0 : EuclideanSpace ℝ (Fin K)))) atTop ≤
      Real.sqrt (2 * Real.log K) := by
  have hsup := heatMaxPotential_isSimplePDESupersolution hK
  obtain ⟨C, _, hgrowth⟩ := heatMaxPotential_hasDerivativeGrowth hK one_pos
  have hm₀ : Integrable (fun x : E K ↦ ‖x‖) (diracProba (0 : E K) : Meas K) :=
    integrable_dirac (by simp)
  have hscale_dirac : ∀ T : ℕ,
      (∫ x, heatMaxPotential 1 0 x ∂(scaleMeasure (diracProba (0 : E K)) ((Real.sqrt T)⁻¹) :
        Meas K)) = heatMaxPotential 1 0 (0 : E K) := fun T ↦ by
    rw [integral_scaleMeasure _ _
      (contDiff_heatMaxPotential hK one_pos zero_lt_one).continuous.aestronglyMeasurable]
    simp [diracProba]
  have hev : ∀ ε > 0, ∀ᶠ T : ℕ in atTop,
      (Real.sqrt T)⁻¹ * valueFun T (diracProba (0 : E K)) ≤ Real.sqrt (2 * Real.log K) + ε := by
    intro ε hε
    filter_upwards [tendsto_upperBound_of_simpleSupersolution hK hsup hgrowth hm₀ ε hε] with T hT
    rw [hscale_dirac] at hT
    linarith [heatMaxPotential_one_zero_zero_le_sqrt_two_log hK]
  refine ⟨hev, ?_⟩
  have hnonneg : ∀ T : ℕ, 0 ≤ (Real.sqrt T)⁻¹ * valueFun T (diracProba (0 : E K)) := by
    intro T
    refine mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg T)) ?_
    refine le_csInf ⟨_, ⟨fun _ ↦ ⟨fun _ ↦ diracForecaster ⟨0, hK⟩, measurable_const⟩, rfl⟩⟩ ?_
    rintro _ ⟨β, rfl⟩
    let α₀ : AdvStrategy K T := fun _ ↦ ⟨fun _ ↦ diracAdv ∅, measurable_const⟩
    have hreg0 : regret T (diracProba (0 : E K)) α₀ β = 0 := by
      rw [regret_eq_sum_pathWeight T (diracProba (0 : E K)) (integrable_dirac (by simp))]
      refine Finset.sum_eq_zero fun ω _ ↦ ?_
      by_cases hω : pathWeight (diracProba (0 : E K)) α₀ β ω = 0
      · simp [hω]
      · have hall_empty : ∀ s : Fin T, (ω s).2 = ∅ := by
          intro s
          by_contra hs
          have hprod0 : pathWeight (diracProba (0 : E K)) α₀ β ω = 0 := by
            rw [pathWeight_def]
            refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
            simp [α₀, diracAdv_apply, hs]
          exact hω hprod0
        have hshift0 : pathShift ω = 0 := by
          change ∑ s : Fin T, stepVec (ω s).1 (ω s).2 = 0
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          rw [hall_empty s, stepVec_of_not_mem (Finset.notMem_empty _), subsetVec_empty]
        simp [hshift0, diracProba]
    exact hreg0 ▸ le_csSup (bddAbove_regret T (diracProba (0 : E K))
      (integrable_dirac (by simp)) β) ⟨α₀, rfl⟩
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun T : ℕ ↦ (Real.sqrt T)⁻¹ * valueFun T (diracProba (0 : E K))) :=
    ⟨0, fun a ha ↦ by
      obtain ⟨T, hT⟩ := (Filter.eventually_map.mp ha).exists; linarith [hnonneg T, hT]⟩
  exact le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le hcobdd (hev ε hε)

end HeatExampleUpperBound

end Papers.arxiv_2209_01256
