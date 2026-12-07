module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Chopin, Mathieu Gerber,
   "Higher-order stochastic integration through cubic stratification", arXiv:2210.01554 (v2),
   https://arxiv.org/abs/2210.01554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01554.Estimators

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Moments.SubGaussian
import TauCeti.Probability.Moments.Variance

/-!
# Variance, RMSE, Almost-Sure, and Sub-Gaussian Bounds for Stratified Estimators

Unbiasedness, variance/RMSE/almost-sure/sub-Gaussian bounds, parity identities, random-weight
representations, and polynomial exactness for Chopin & Gerber (2022), *Higher-order stochastic
integration through cubic stratification* (`arXiv:2210.01554v2`), under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff Topology Nat Pointwise NNReal

namespace Papers.arxiv_2210_01554

/-! ### Unbiasedness and Structural Identities (`paper.tex:528-566`, `816-828`) -/
section UnbiasedAndStructure

private lemma integral_stratAvg_cell {s k : ℕ} (hk : 0 < k) {f : (Fin s → ℝ) → ℝ}
    (hf : IntegrableOn f (QMC.unitCube s)) (g : (Fin s → ℝ) → (Fin s → ℝ) → ℝ)
    (hg_int : ∀ c ∈ gridFinset s 0 k, Integrable (g c) (cellUniformMeasure s k))
    (hg_eq : ∀ c ∈ gridFinset s 0 k,
      (∫ u, g c u ∂cellUniformMeasure s k) = (k : ℝ) ^ s * ∫ x in cubeCell k c, f x) :
    (∫ η, ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k, g c.1 (η c) ∂stratMeasure s 0 k) =
      cubeIntegral f := by
  rw [integral_stratAvg hk g hg_int, Finset.sum_congr rfl hg_eq, ← Finset.mul_sum,
    inv_mul_cancel_left₀ (pow_ne_zero s (Nat.cast_ne_zero.mpr hk.ne')),
    sum_setIntegral_cubeCell_eq_cubeIntegral hk hf]

/-- Unbiasedness of `haberI`: $\mathbb{E}[\widehat{\mathcal{I}}_{1,k}(f)] = \mathcal{I}(f)$
(`paper.tex:532`). -/
theorem integral_haberI {s k : ℕ} (hk : 0 < k) {f : (Fin s → ℝ) → ℝ}
    (hf : IntegrableOn f (QMC.unitCube s)) :
    (∫ η, haberI k f η ∂stratMeasure s 0 k) = cubeIntegral f := by
  rw [funext (haberI_apply k f)]
  exact integral_stratAvg_cell hk hf (fun c u ↦ f (c + u))
    (fun _ hc ↦ integrable_add_cellUniformMeasure hk hc hf)
    fun c hc ↦ integral_add_cellUniformMeasure hk c
      (hf.mono_set (cubeCell_subset_unitCube hk hc)).aestronglyMeasurable

/-- Unbiasedness of `haberII`: $\mathbb{E}[\widehat{\mathcal{I}}_{2,k}(f)] = \mathcal{I}(f)$
(`paper.tex:555`). -/
theorem integral_haberII {s k : ℕ} (hk : 0 < k) {f : (Fin s → ℝ) → ℝ}
    (hf : IntegrableOn f (QMC.unitCube s)) :
    (∫ η, haberII k f η ∂stratMeasure s 0 k) = cubeIntegral f := by
  rw [funext (haberII_apply k f)]
  exact integral_stratAvg_cell hk hf (symCell f)
    (fun _ hc ↦ integrable_symCell_cellUniformMeasure hk hc hf)
    fun _ hc ↦ integral_symCell_cellUniformMeasure hk hc hf

private lemma integrable_centredMonomialSum {s r k : ℕ} (hk : 0 < k) (L : Finset ℕ) (m : ℕ)
    (f : (Fin s → ℝ) → ℝ) (c : Fin s → ℝ) :
    Integrable (fun u ↦ ∑ l ∈ L, ∑ α ∈ Finset.piAntidiag Finset.univ (m * l),
      (numDerivCube r k f c α / (MultiIndex.factorial α : ℝ)) *
        (MultiIndex.monomial u α - ∏ j : Fin s, momentD k (α j)))
      (cellUniformMeasure s k) :=
  have := isProbabilityMeasure_cellUniformMeasure (s := s) hk
  (integrable_and_integral_sum_finset _ _ _ fun _ _ ↦ (integrable_and_integral_sum_finset _ _ _
    fun α _ ↦ ((integrable_monomial_cellUniformMeasure hk α).sub
      (integrable_const _)).const_mul _).1).1

private lemma integral_est_of_res {s k : ℕ} (hk : 0 < k) (I : StratSample s 0 k → ℝ)
    (res : (Fin s → ℝ) → (Fin s → ℝ) → ℝ) (μ0 : ℝ)
    (hsub : ∀ η, I η - μ0 = ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k, res c.1 (η c))
    (hres_int : ∀ c ∈ gridFinset s 0 k, Integrable (res c) (cellUniformMeasure s k))
    (hres_mean : ∀ c ∈ gridFinset s 0 k, (∫ u, res c u ∂cellUniformMeasure s k) = 0) :
    (∫ η, I η ∂stratMeasure s 0 k) = μ0 := by
  have : IsProbabilityMeasure (stratMeasure s 0 k) := isProbabilityMeasure_stratMeasure hk
  have hint : Integrable (fun η ↦ I η - μ0) (stratMeasure s 0 k) := by
    rw [funext hsub]; exact (integrable_and_integral_sum_finset _ _ _ fun c _ ↦
      integrable_eval_stratMeasure hk c (hres_int c.1 c.2)).1.const_mul _
  have hmean : (∫ η, (I η - μ0) ∂stratMeasure s 0 k) = 0 := by
    rw [funext hsub, integral_stratAvg hk res hres_int,
      Finset.sum_eq_zero fun c hc ↦ hres_mean c hc, mul_zero]
  have hI : Integrable I (stratMeasure s 0 k) :=
    (hint.add (integrable_const μ0)).congr (Eventually.of_forall fun _ ↦ sub_add_cancel _ _)
  rw [integral_sub hI (integrable_const μ0), integral_const, probReal_univ, smul_eq_mul,
    one_mul] at hmean
  exact sub_eq_zero.mp hmean

/-- Unbiasedness of `estMain`: $\mathbb{E}[\widehat{\mathcal{I}}_{r,k}(f)] = \mathcal{I}(f)$
(`thm:main`, `paper.tex:793-802`). -/
theorem integral_estMain {s r k : ℕ} (hk : 0 < k) {f : (Fin s → ℝ) → ℝ}
    (hf : IntegrableOn f (QMC.unitCube s)) :
    (∫ η, estMain r k f η ∂stratMeasure s 0 k) = cubeIntegral f :=
  have := isProbabilityMeasure_cellUniformMeasure (s := s) hk
  integral_est_of_res hk (estMain r k f) (mainCellResidual r k f) (cubeIntegral f)
    (estMain_sub_cubeIntegral_eq_sum hk hf) (fun c hc ↦ by
      rw [funext (mainCellResidual_apply r k f c), funext (mainBarCell_apply r k f c)]
      exact ((integrable_symCell_cellUniformMeasure hk hc hf).sub
        (integrable_centredMonomialSum hk _ 2 f c)).sub (integrable_const _))
    fun _ hc ↦ integral_mainCellResidual_eq_zero hk hc hf

/-- Unbiasedness of `estTilde`: $\mathbb{E}[\widetilde{\mathcal{I}}_{r,k}(f)] = \mathcal{I}(f)$
(`thm:main`, `paper.tex:870-876`). -/
theorem integral_estTilde {s r k : ℕ} (hk : 0 < k) {f : (Fin s → ℝ) → ℝ}
    (hf : IntegrableOn f (QMC.unitCube s)) :
    (∫ η, estTilde r k f η ∂stratMeasure s 0 k) = cubeIntegral f :=
  have := isProbabilityMeasure_cellUniformMeasure (s := s) hk
  integral_est_of_res hk (estTilde r k f) (tildeCellResidual r k f) (cubeIntegral f)
    (estTilde_sub_cubeIntegral_eq_sum hk hf) (fun c hc ↦ by
      rw [funext (tildeCellResidual_apply r k f c), funext (tildeBarCell_apply r k f c)]
      exact ((integrable_add_cellUniformMeasure hk hc hf).sub
        (by simpa [one_mul] using
          integrable_centredMonomialSum hk (Finset.Icc 1 (r - 1)) 1 f c)).sub
          (integrable_const _))
    fun _ hc ↦ integral_tildeCellResidual_eq_zero hk hc hf

/-- Parameterized antithetic estimator with supplied cell derivative oracle `D`. -/
def estMainWith {s : ℕ} (r k : ℕ) (D : (Fin s → ℝ) → MultiIndex s → ℝ)
    (f : (Fin s → ℝ) → ℝ) (η : StratSample s 0 k) : ℝ :=
  ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k, (symCell f c.1 (η c) - ∑ l ∈ Finset.Icc 1
    ((r - 1) / 2), ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (2 * l),
      (D c.1 α / (MultiIndex.factorial α : ℝ)) *
        (MultiIndex.monomial (η c) α - ∏ j : Fin s, momentD k (α j)))

@[simp, grind =] theorem estMainWith_apply {s : ℕ} (r k : ℕ)
    (D : (Fin s → ℝ) → MultiIndex s → ℝ) (f : (Fin s → ℝ) → ℝ) (η : StratSample s 0 k) :
    estMainWith r k D f η = ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k, (symCell f c.1 (η c) -
      ∑ l ∈ Finset.Icc 1 ((r - 1) / 2), ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s))
        (2 * l), (D c.1 α / (MultiIndex.factorial α : ℝ)) *
          (MultiIndex.monomial (η c) α - ∏ j : Fin s, momentD k (α j))) := by rw [estMainWith]

theorem estMain_eq_estMainWith {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ) (η : StratSample s 0 k) :
    estMain r k f η = estMainWith r k (numDerivCube r k f) f η := by
  simp [estMain_apply, estMainWith_apply]

theorem estMainWith_even_eq_pred {s q k : ℕ} (hq : 1 ≤ q)
    (D : (Fin s → ℝ) → MultiIndex s → ℝ) (f : (Fin s → ℝ) → ℝ) (η : StratSample s 0 k) :
    estMainWith (2 * q) k D f η = estMainWith (2 * q - 1) k D f η := by
  have hdiv : (2 * q - 1) / 2 = (2 * q - 1 - 1) / 2 := by omega
  simp only [estMainWith_apply, hdiv]

/-- Parity identity $\widehat{\mathcal{I}}_{2q,k}(f) = \widehat{\mathcal{I}}_{2q-1,k}(f)$
(`paper.tex:817`) when numerical derivatives of order $< 2q$ agree with exact derivatives (e.g.,
polynomials of degree $< 2q$). -/
theorem estMain_even_eq_pred_of_crNorm_eq_zero {s q k : ℕ} (hq : 1 ≤ q) (hk : 2 * q ≤ k)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiffOn ℝ (2 * q) f (QMC.unitCube s))
    (hnorm1 : crNorm (2 * q - 1) f = 0) (hnorm2 : crNorm (2 * q) f = 0)
    (η : StratSample s 0 k) :
    estMain (2 * q) k f η = estMain (2 * q - 1) k f η := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · rw [estMain_two_eq_haberII, estMain_one_eq_haberII]
  · have hdiv : (2 * q - 1) / 2 = (2 * q - 1 - 1) / 2 := by omega
    simp only [estMain_apply]; rw [hdiv]; congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_; congr 1
    refine Finset.sum_congr rfl fun l hl ↦ Finset.sum_congr rfl fun (α : MultiIndex s) hα ↦ ?_
    have hlt1 : α.degree < 2 * q - 1 := by
      have h1 : l ≤ (2 * q - 1 - 1) / 2 := (Finset.mem_Icc.mp hl).2
      have h2 : ∑ i : Fin s, α i = 2 * l := (Finset.mem_piAntidiag.mp hα).1
      rw [MultiIndex.degree_def]; omega
    rw [numDerivCube_eq_partialDerivCube_of_crNorm_eq_zero (by omega : 2 ≤ 2 * q) hk c.2
      (by omega : α.degree < 2 * q) hf hnorm2,
      numDerivCube_eq_partialDerivCube_of_crNorm_eq_zero (by omega : 2 ≤ 2 * q - 1)
      (by omega : 2 * q - 1 ≤ k) c.2 hlt1
      (hf.of_le (by exact_mod_cast (by omega : 2 * q - 1 ≤ 2 * q))) hnorm1]

/-- $f$-independent random weight $W_{r,c'}(\eta)$ for the second term of `estMain`
(`paper.tex:825-828`). -/
def mainRandomWeight {s : ℕ} (r k : ℕ) (c' : Fin s → ℝ) (η : StratSample s 0 k) : ℝ :=
  -((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k, ∑ l ∈ Finset.Icc 1 ((r - 1) / 2),
    ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (2 * l),
      (((k : ℝ) ^ MultiIndex.degree α / (MultiIndex.factorial α : ℝ)) *
        (MultiIndex.monomial (η c) α - ∏ j : Fin s, momentD k (α j))) *
        ∑ q : Fin (numDerivNodeCount r α),
          if (numDerivStencil r k c.1 α q).2 = c' then (numDerivStencil r k c.1 α q).1 else 0

/-- Linear decomposition $\widehat{\mathcal{I}}_{r,k}(f) = \widehat{\mathcal{I}}_{2,k}(f) +
\sum_{c' \in \mathfrak{C}_k} W_{r,c'}(\eta) f(c')$ (`paper.tex:824-828`). -/
theorem estMain_eq_haberII_add_sum_weight {s r k : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    (f : (Fin s → ℝ) → ℝ) (η : StratSample s 0 k) :
    estMain r k f η =
      haberII k f η + ∑ c' : gridFinset s 0 k, mainRandomWeight r k c'.1 η * f c'.1 := by
  have hcol : ∀ (c : gridFinset s 0 k) (l : ℕ), l ∈ Finset.Icc 1 ((r - 1) / 2) →
      ∀ (α : MultiIndex s), α ∈ Finset.piAntidiag Finset.univ (2 * l) →
      numDerivCube r k f c.1 α = ((k : ℝ) ^ α.degree) * ∑ c' : gridFinset s 0 k,
        (∑ q : Fin (numDerivNodeCount r α), if (numDerivStencil r k c.1 α q).2 = c'.1
          then (numDerivStencil r k c.1 α q).1 else 0) * f c'.1 := fun c l hl α hα ↦ by
    have hdeg : α.degree < r := by
      have h1 := (Finset.mem_Icc.mp hl).2
      have h2 : ∑ i : Fin s, α i = 2 * l := (Finset.mem_piAntidiag.mp hα).1
      rw [MultiIndex.degree_def]; omega
    rw [numDerivCube_def]; congr 1
    have hq : ∀ q : Fin (numDerivNodeCount r α),
        (numDerivStencil r k c.1 α q).1 * f (numDerivStencil r k c.1 α q).2 =
        ∑ c' : gridFinset s 0 k, (if (numDerivStencil r k c.1 α q).2 = c'.1
          then (numDerivStencil r k c.1 α q).1 else 0) * f c'.1 := fun q ↦ by
      let tgt : gridFinset s 0 k := ⟨_, numDerivStencil_snd_mem_gridFinset hr hrk c.2 hdeg q⟩
      rw [Finset.sum_eq_single tgt (fun c' _ hne ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h.symm) hne, zero_mul])
        (fun hn ↦ absurd (Finset.mem_univ tgt) hn), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simp_rw [hq]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c' _ ↦ by rw [← Finset.sum_mul]
  let T (c : gridFinset s 0 k) (l : ℕ) (α : MultiIndex s) (c' : gridFinset s 0 k) : ℝ :=
    (((k : ℝ) ^ α.degree / (MultiIndex.factorial α : ℝ)) *
      (MultiIndex.monomial (η c) α - ∏ j : Fin s, momentD k (α j))) *
      ((∑ q : Fin (numDerivNodeCount r α),
        if (numDerivStencil r k c.1 α q).2 = c'.1 then (numDerivStencil r k c.1 α q).1 else 0) *
        f c'.1)
  rw [estMain_apply, haberII_apply]
  have hsplit : ∀ a : gridFinset s 0 k,
      symCell f a.1 (η a) - ∑ l ∈ Finset.Icc 1 ((r - 1) / 2),
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (2 * l),
          (numDerivCube r k f a.1 α / (MultiIndex.factorial α : ℝ)) *
            (MultiIndex.monomial (η a) α - ∏ j : Fin s, momentD k (α j)) =
      symCell f a.1 (η a) + -∑ l ∈ Finset.Icc 1 ((r - 1) / 2),
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (2 * l),
          (numDerivCube r k f a.1 α / (MultiIndex.factorial α : ℝ)) *
            (MultiIndex.monomial (η a) α - ∏ j : Fin s, momentD k (α j)) :=
    fun _ ↦ sub_eq_add_neg _ _
  simp_rw [hsplit, Finset.sum_add_distrib, mul_add]; congr 1
  simp only [mainRandomWeight]
  have hrew : ∀ c' : gridFinset s 0 k,
      (-((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k, ∑ l ∈ Finset.Icc 1 ((r - 1) / 2),
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (2 * l),
          (((k : ℝ) ^ MultiIndex.degree α / (MultiIndex.factorial α : ℝ)) *
            (MultiIndex.monomial (η c) α - ∏ j : Fin s, momentD k (α j))) *
            ∑ q : Fin (numDerivNodeCount r α), if (numDerivStencil r k c.1 α q).2 = c'.1
              then (numDerivStencil r k c.1 α q).1 else 0) * f c'.1 =
      -((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k, ∑ l ∈ Finset.Icc 1 ((r - 1) / 2),
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (2 * l), T c l α c' :=
    fun c' ↦ by
      rw [mul_assoc, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ ↦ by dsimp only [T]; ring
  simp_rw [hrew]; rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_neg_distrib, mul_neg, neg_mul]
  congr 2; refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hterm : (∑ l ∈ Finset.Icc 1 ((r - 1) / 2),
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (2 * l),
        (numDerivCube r k f c.1 α / (MultiIndex.factorial α : ℝ)) *
          (MultiIndex.monomial (η c) α - ∏ j : Fin s, momentD k (α j))) =
      ∑ l ∈ Finset.Icc 1 ((r - 1) / 2), ∑ c' : gridFinset s 0 k,
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin s)) (2 * l), T c l α c' := by
    refine Finset.sum_congr rfl fun l hl ↦ (Finset.sum_congr rfl fun α hα ↦ ?_).trans
      Finset.sum_comm
    rw [hcol c l hl α hα, div_eq_mul_inv, mul_assoc, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c' _ ↦ by dsimp only [T]; ring
  exact hterm.trans Finset.sum_comm

end UnbiasedAndStructure

/-! ### Dimension-Zero Helpers and Master Residual Engine -/
section ResidualEngine

private lemma piAntidiag_dim_zero_eq_empty {n : ℕ} (hn : 0 < n) :
    Finset.piAntidiag (Finset.univ : Finset (Fin 0)) n = ∅ := by
  ext α; simp only [Finset.mem_piAntidiag, Finset.notMem_empty, iff_false, not_and]
  intro hsum; rw [Finset.sum_eq_zero (fun i _ ↦ Fin.elim0 i)] at hsum; omega

private lemma crNorm_eq_zero_of_dim_zero {r : ℕ} (hr : 1 ≤ r) (f : (Fin 0 → ℝ) → ℝ) :
    crNorm r f = 0 := by rw [crNorm_def, piAntidiag_dim_zero_eq_empty hr, Finset.fold_empty]

private lemma cubeIntegral_eq_dim_zero (f : (Fin 0 → ℝ) → ℝ) : cubeIntegral f = f 0 := by
  have hvol : volume (QMC.unitCube 0) = 1 := by
    rw [QMC.unitCube_def, MeasureTheory.volume_pi_pi]; simp
  rw [cubeIntegral_def,
    show f = fun _ : Fin 0 → ℝ ↦ f 0 from funext fun x ↦ congrArg f (Subsingleton.elim x 0),
    setIntegral_const, Measure.real, hvol]; simp

private lemma stratAvg_dim_zero {k : ℕ} (hk : 0 < k) (f : (Fin 0 → ℝ) → ℝ)
    (g : (Fin 0 → ℝ) → (Fin 0 → ℝ) → ℝ)
    (hg : ∀ c : gridFinset 0 0 k, ∀ u, g c.1 u = f 0) (η : StratSample 0 0 k) :
    ((k : ℝ) ^ 0)⁻¹ * ∑ c : gridFinset 0 0 k, g c.1 (η c) = cubeIntegral f := by
  have hcard : Fintype.card (gridFinset 0 0 k) = 1 := by
    rw [Fintype.card_coe, card_gridFinset hk, pow_zero]
  simp_rw [hg, Finset.sum_const, Finset.card_univ, hcard, one_smul, pow_zero, inv_one, one_mul,
    cubeIntegral_eq_dim_zero]

private lemma haberI_eq_cubeIntegral_of_dim_zero {k : ℕ} (hk : 0 < k) (f : (Fin 0 → ℝ) → ℝ)
    (η : StratSample 0 0 k) : haberI k f η = cubeIntegral f := by
  rw [haberI_apply]
  exact stratAvg_dim_zero hk f (fun c u ↦ f (c + u))
    (fun c u ↦ congrArg f (Subsingleton.elim (c.1 + u) 0)) η

private lemma haberII_eq_cubeIntegral_of_dim_zero {k : ℕ} (hk : 0 < k) (f : (Fin 0 → ℝ) → ℝ)
    (η : StratSample 0 0 k) : haberII k f η = cubeIntegral f := by
  rw [haberII_apply]; refine stratAvg_dim_zero hk f (symCell f) (fun c u ↦ ?_) η
  rw [symCell_apply, Subsingleton.elim (c.1 + u) 0, Subsingleton.elim (c.1 - u) 0]; ring

private lemma estMain_eq_cubeIntegral_of_dim_zero {r k : ℕ} (hk : 0 < k) (f : (Fin 0 → ℝ) → ℝ)
    (η : StratSample 0 0 k) : estMain r k f η = cubeIntegral f := by
  rw [estMain_apply]
  refine stratAvg_dim_zero hk f (fun c u ↦ symCell f c u - ∑ l ∈ Finset.Icc 1 ((r - 1) / 2),
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 0)) (2 * l),
        (numDerivCube r k f c α / (MultiIndex.factorial α : ℝ)) *
          (MultiIndex.monomial u α - ∏ j : Fin 0, momentD k (α j))) (fun c u ↦ ?_) η
  rw [Finset.sum_eq_zero fun l hl ↦ by
    have := (Finset.mem_Icc.mp hl).1
    rw [piAntidiag_dim_zero_eq_empty (by omega), Finset.sum_empty], sub_zero, symCell_apply,
    Subsingleton.elim (c.1 + u) 0, Subsingleton.elim (c.1 - u) 0]; ring

private lemma estTilde_eq_cubeIntegral_of_dim_zero {r k : ℕ} (hk : 0 < k) (f : (Fin 0 → ℝ) → ℝ)
    (η : StratSample 0 0 k) : estTilde r k f η = cubeIntegral f := by
  rw [estTilde_apply]
  refine stratAvg_dim_zero hk f (fun c u ↦ f (c + u) - ∑ l ∈ Finset.Icc 1 (r - 1),
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 0)) l,
        (numDerivCube r k f c α / (MultiIndex.factorial α : ℝ)) *
          (MultiIndex.monomial u α - ∏ j : Fin 0, momentD k (α j))) (fun c u ↦ ?_) η
  rw [Finset.sum_eq_zero fun l hl ↦ by
    have := (Finset.mem_Icc.mp hl).1
    rw [piAntidiag_dim_zero_eq_empty (by omega), Finset.sum_empty], sub_zero,
    congrArg f (Subsingleton.elim _ 0)]

private lemma symCellTaylorPoly_eq_dim_zero (r : ℕ) (f : (Fin 0 → ℝ) → ℝ) (c u : Fin 0 → ℝ) :
    symCellTaylorPoly r f c u = f c := by
  rw [symCellTaylorPoly_apply]
  have h0 : ∀ l ∈ Finset.range ((r - 1) / 2 + 1),
      (∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 0)) (2 * l),
        (partialDerivCube α f c / (MultiIndex.factorial α : ℝ)) * MultiIndex.monomial u α) =
        if l = 0 then f c else 0 := fun l _ ↦ by
    by_cases hl : l = 0
    · subst hl; simp only [ite_true, Nat.mul_zero, Finset.piAntidiag_zero, Finset.sum_singleton,
        partialDerivCube_zero, MultiIndex.factorial_zero, Nat.cast_one, div_one,
        MultiIndex.monomial_zero_right, mul_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl, piAntidiag_dim_zero_eq_empty (by omega),
        Finset.sum_empty]
  rw [Finset.sum_congr rfl h0, Finset.sum_ite_eq']
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

private lemma rpow_sampleSize {k s r : ℕ} (hk : 0 < k) (hs : 0 < s) (m : ℕ) (hm : 0 < m)
    (p : ℝ) : ((k : ℝ) ^ s) ^ (-p) * ((k : ℝ) ^ r)⁻¹ =
      (m : ℝ) ^ (p + (r : ℝ) / (s : ℝ)) *
        ((m * k ^ s : ℕ) : ℝ) ^ (-p - (r : ℝ) / (s : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs_ne : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'
  have hcast : ((m * k ^ s : ℕ) : ℝ) = (m : ℝ) * (k : ℝ) ^ (s : ℝ) := by
    push_cast; rw [Real.rpow_natCast]
  rw [hcast, Real.mul_rpow hm_pos.le (Real.rpow_nonneg hk_pos.le _), ← mul_assoc,
    ← Real.rpow_add hm_pos, show p + (r : ℝ) / (s : ℝ) + (-p - (r : ℝ) / (s : ℝ)) = 0 by ring,
    Real.rpow_zero, one_mul, ← Real.rpow_mul hk_pos.le,
    show (s : ℝ) * (-p - (r : ℝ) / (s : ℝ)) = -((s : ℝ) * p) - (r : ℝ) by field_simp,
    Real.rpow_sub hk_pos, div_eq_mul_inv, Real.rpow_natCast]
  congr 1; rw [← Real.rpow_natCast (k : ℝ) s, ← Real.rpow_mul hk_pos.le]; congr 1; ring

private lemma stratResidual_est_bounds {s k : ℕ} (hk : 0 < k) (I : StratSample s 0 k → ℝ)
    (μ0 : ℝ) (h : (Fin s → ℝ) → (Fin s → ℝ) → ℝ)
    (hfun : (fun η ↦ I η - μ0) =
      fun η ↦ ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k, h c.1 (η c))
    (hcont : ∀ c ∈ gridFinset s 0 k, ContinuousOn (h c) (localCube s k))
    (hmean : ∀ c ∈ gridFinset s 0 k, (∫ u, h c u ∂cellUniformMeasure s k) = 0)
    {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ c ∈ gridFinset s 0 k, ∀ u ∈ localCube s k, |h c u| ≤ M) :
    (∀ᵐ η ∂stratMeasure s 0 k, |I η - μ0| ≤ M) ∧
    variance I (stratMeasure s 0 k) ≤ ((k : ℝ) ^ s)⁻¹ * M ^ 2 ∧
    (∫ η, (I η - μ0) ^ 2 ∂stratMeasure s 0 k) ^ ((1 : ℝ) / 2) ≤
      ((k : ℝ) ^ s) ^ (-(1 : ℝ) / 2) * M ∧
    ∀ δ ∈ Ioo (0 : ℝ) 1, 1 - δ ≤ (stratMeasure s 0 k).real
      {η | |I η - μ0| ≤
        ((k : ℝ) ^ s) ^ (-(1 : ℝ) / 2) * M * Real.sqrt (2 * Real.log (2 / δ))} := by
  classical
  have : IsProbabilityMeasure (stratMeasure s 0 k) := isProbabilityMeasure_stratMeasure hk
  have : IsProbabilityMeasure (cellUniformMeasure s k) :=
    isProbabilityMeasure_cellUniformMeasure hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hks_pos : (0 : ℝ) < (k : ℝ) ^ s := pow_pos hk_pos s
  let hc' (c u : Fin s → ℝ) : ℝ := if u ∈ localCube s k then h c u else 0
  have hmeas_c' : ∀ c ∈ gridFinset s 0 k, Measurable (hc' c) := fun c hc ↦ by
    rw [show hc' c = (localCube s k).piecewise (h c) 0 from
      funext fun u ↦ by simp only [hc', Set.piecewise, Pi.zero_apply]]
    exact (hcont c hc).measurable_piecewise continuous_zero.continuousOn
      (measurableSet_localCube s k)
  have hc'_bdd : ∀ c ∈ gridFinset s 0 k, ∀ u, |hc' c u| ≤ M := fun c hc u ↦ by
    dsimp only [hc']; split_ifs with hu; exacts [hbdd c hc u hu, by simpa using hM]
  have hc'_int : ∀ c ∈ gridFinset s 0 k, Integrable (hc' c) (cellUniformMeasure s k) :=
    fun c hc ↦ Integrable.of_bound (hmeas_c' c hc).aestronglyMeasurable M
      (Eventually.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact hc'_bdd c hc u)
  let X' (c : gridFinset s 0 k) (η : StratSample s 0 k) : ℝ := hc' c.1 (η c)
  let E : StratSample s 0 k → ℝ := fun η ↦ ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k, h c.1 (η c)
  let E' : StratSample s 0 k → ℝ := fun η ↦ ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k, X' c η
  have hE_ae : E' =ᵐ[stratMeasure s 0 k] E := by
    filter_upwards [ae_forall_mem_localCube_stratMeasure (m := 0) hk] with η hη
    dsimp only [E', E, X']; congr 1; exact Finset.sum_congr rfl fun c _ ↦ by
      dsimp only [hc']; exact ite_eq_left_iff.mpr fun hn ↦ absurd (hη c) hn
  have hX'_meas : ∀ c, Measurable (X' c) :=
    fun c ↦ (hmeas_c' c.1 c.2).comp (measurable_pi_apply c)
  have hX'_memLp : ∀ c, MemLp (X' c) 2 (stratMeasure s 0 k) := fun c ↦
    MemLp.of_bound (hX'_meas c).aestronglyMeasurable M
      (Eventually.of_forall fun η ↦ by rw [Real.norm_eq_abs]; exact hc'_bdd c.1 c.2 (η c))
  have hX'_mean : ∀ c, (∫ η, X' c η ∂stratMeasure s 0 k) = 0 := fun c ↦ by
    rw [integral_eval_stratMeasure hk c (hmeas_c' c.1 c.2).aestronglyMeasurable]
    refine (integral_congr_ae ?_).trans (hmean c.1 c.2)
    filter_upwards [ae_mem_localCube_cellUniformMeasure hk] with u hu
    dsimp only [hc']; exact ite_eq_left_iff.mpr fun hn ↦ absurd hu hn
  have hX'_indep : iIndepFun X' (stratMeasure s 0 k) :=
    (iIndepFun_stratSample s 0 k hk).comp (fun c u ↦ hc' c.1 u) (fun c ↦ hmeas_c' c.1 c.2)
  have hae_E : ∀ᵐ η ∂stratMeasure s 0 k, |E η| ≤ M := by
    filter_upwards [ae_forall_mem_localCube_stratMeasure (m := 0) hk] with η hη
    dsimp only [E]; rw [abs_mul, abs_of_pos (inv_pos.mpr hks_pos)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun c _ ↦ hbdd c.1 c.2 (η c) (hη c)).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_gridFinset hk,
          Nat.mul_zero, Nat.add_zero, nsmul_eq_mul, Nat.cast_pow])))
      (inv_nonneg.mpr hks_pos.le)).trans_eq (by rw [← mul_assoc, inv_mul_cancel₀ hks_pos.ne',
        one_mul])
  have hE'_sum := integrable_and_integral_sum_finset (stratMeasure s 0 k) Finset.univ X'
    fun c _ ↦ integrable_eval_stratMeasure hk c (hc'_int c.1 c.2)
  have hE_int : Integrable E (stratMeasure s 0 k) := (hE'_sum.1.const_mul _).congr hE_ae
  have hE_mean : (∫ η, E η ∂stratMeasure s 0 k) = 0 := by
    refine (integral_congr_ae hE_ae.symm).trans ?_; dsimp only [E']
    rw [integral_const_mul, hE'_sum.2, Finset.sum_eq_zero fun c _ ↦ hX'_mean c, mul_zero]
  have hvar_E : variance E (stratMeasure s 0 k) ≤ ((k : ℝ) ^ s)⁻¹ * M ^ 2 := by
    refine (variance_congr hE_ae.symm).trans_le ?_
    rw [show E' = fun η ↦ ∑ c, ((k : ℝ) ^ s)⁻¹ * X' c η from
        funext fun η ↦ by dsimp only [E']; rw [Finset.mul_sum],
      TauCeti.Probability.variance_weighted_coordinate_sum
        (fun _ : gridFinset s 0 k ↦ ((k : ℝ) ^ s)⁻¹) hX'_memLp
        (fun _ _ hij ↦ hX'_indep.indepFun hij)]
    have hvar_c : ∀ c, variance (X' c) (stratMeasure s 0 k) ≤ M ^ 2 := fun c ↦
      (variance_le_expectation_sq (hX'_meas c).aestronglyMeasurable).trans
        ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (integrable_const (M ^ 2)) (Eventually.of_forall fun η ↦ by
            rw [Pi.pow_apply, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hc'_bdd c.1 c.2 (η c)) 2)).trans_eq (by simp))
    refine (Finset.sum_le_sum fun c _ ↦
      mul_le_mul_of_nonneg_left (hvar_c c) (sq_nonneg _)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_gridFinset hk,
      Nat.mul_zero, Nat.add_zero, nsmul_eq_mul, Nat.cast_pow]; field_simp [hks_pos.ne']
  have hrmse : (∫ η, (E η) ^ 2 ∂stratMeasure s 0 k) ^ ((1 : ℝ) / 2) ≤
      ((k : ℝ) ^ s) ^ (-(1 : ℝ) / 2) * M := by
    have hL2 : (∫ η, (E η) ^ 2 ∂stratMeasure s 0 k) = variance E (stratMeasure s 0 k) := by
      rw [variance_eq_sub (MemLp.of_bound hE_int.aestronglyMeasurable M
        (by filter_upwards [hae_E] with η hη; rwa [Real.norm_eq_abs])),
        hE_mean, zero_pow two_ne_zero, sub_zero]; rfl
    have hle : variance E (stratMeasure s 0 k) ≤ (((k : ℝ) ^ s) ^ (-(1 : ℝ) / 2) * M) ^ 2 :=
      hvar_E.trans_eq (by
        rw [mul_pow, ← Real.rpow_natCast (((k : ℝ) ^ s) ^ _), ← Real.rpow_mul hks_pos.le,
          show (-(1 : ℝ) / 2) * (2 : ℕ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one])
    have hrhs : 0 ≤ ((k : ℝ) ^ s) ^ (-(1 : ℝ) / 2) * M := by positivity
    rw [hL2]; exact (Real.rpow_le_rpow (variance_nonneg _ _) hle (by positivity)).trans_eq (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hrhs,
        show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Real.rpow_one])
  have hvar_I : variance I (stratMeasure s 0 k) = variance E (stratMeasure s 0 k) := by
    rw [← variance_sub_const ((hE_int.aestronglyMeasurable.congr
      (EventuallyEq.of_eq hfun.symm)).add_const μ0 |>.congr
        (EventuallyEq.of_eq (funext fun η ↦ sub_add_cancel _ _))) μ0, hfun]
  have hfun' : ∀ η, I η - μ0 = E η := congrFun hfun
  refine ⟨by simpa only [hfun'] using hae_E, hvar_I ▸ hvar_E,
    by simpa only [hfun'] using hrmse, fun δ hδ ↦ ?_⟩
  simp only [hfun']
  set thresh : ℝ := ((k : ℝ) ^ s) ^ (-(1 : ℝ) / 2) * M * Real.sqrt (2 * Real.log (2 / δ))
  have hlog : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((one_le_div hδ.1).mpr (by linarith [hδ.2]))
  have hthresh : 0 ≤ thresh := by dsimp only [thresh]; positivity
  by_cases hM0 : M = 0
  · subst hM0; simp only [thresh, mul_zero, zero_mul, abs_nonpos_iff] at hae_E ⊢
    have hset_ae : ({η | E η = 0} : Set (StratSample s 0 k)) =ᵐ[stratMeasure s 0 k] Set.univ :=
      by filter_upwards [hae_E] with η hη; simp [hη]
    rw [MeasureTheory.measureReal_congr hset_ae, probReal_univ]; linarith [hδ.1]
  · have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    let Mnn : ℝ≥0 := ⟨M, hM⟩
    have hsubG : ∀ c, HasSubgaussianMGF (X' c) (Mnn ^ 2) (stratMeasure s 0 k) := fun c ↦ by
      have hparam : (‖M - (-M)‖₊ / 2) ^ 2 = Mnn ^ 2 := by
        apply Subtype.ext; change (((‖M - (-M)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = ((Mnn ^ 2 : ℝ≥0) : ℝ)
        rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
          Real.norm_of_nonneg (by linarith), NNReal.coe_pow]
        change ((M - -M) / 2) ^ 2 = M ^ 2; ring
      simpa [← hparam] using ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
        (hX'_meas c).aemeasurable
        (Eventually.of_forall fun η ↦ abs_le.mp (hc'_bdd c.1 c.2 (η c))) (hX'_mean c)
    have hE'_meas : Measurable E' := (Finset.measurable_sum _ fun c _ ↦ hX'_meas c).const_mul _
    have htail : (stratMeasure s 0 k).real {η | thresh ≤ |E' η|} ≤ δ := by
      rw [show {η | thresh ≤ |E' η|} =
          {η | thresh ≤ |∑ c : gridFinset s 0 k, ((k : ℝ) ^ s)⁻¹ * X' c η|} from
          Set.ext fun η ↦ by dsimp only [E']; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
            Finset.mul_sum]]
      refine (hX'_indep.measureReal_abs_sum_mul_ge_le_of_iIndepFun_const hsubG
        (fun _ ↦ ((k : ℝ) ^ s)⁻¹) hthresh).trans_eq ?_
      have hden : 2 * (((Mnn ^ 2 : ℝ≥0) : ℝ) * ∑ _c : gridFinset s 0 k, (((k : ℝ) ^ s)⁻¹) ^ 2) =
          2 * ((k : ℝ) ^ s)⁻¹ * M ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_gridFinset hk,
          Nat.mul_zero, Nat.add_zero, nsmul_eq_mul, Nat.cast_pow, NNReal.coe_pow]
        change 2 * (M ^ 2 * _) = _; field_simp [hks_pos.ne']
      have harg : -thresh ^ 2 / (2 * ((k : ℝ) ^ s)⁻¹ * M ^ 2) = -Real.log (2 / δ) := by
        have hk2 : (((k : ℝ) ^ s) ^ (-(1 : ℝ) / 2)) ^ 2 = ((k : ℝ) ^ s)⁻¹ := by
          rw [← Real.rpow_natCast (((k : ℝ) ^ s) ^ _), ← Real.rpow_mul hks_pos.le,
            show (-(1 : ℝ) / 2) * (2 : ℕ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
        dsimp only [thresh]; rw [mul_pow, mul_pow, hk2, Real.sq_sqrt (by positivity)]
        field_simp [hks_pos.ne', hM_pos.ne']
      rw [hden, harg, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ.1), inv_div]; ring
    have hprob_E' : 1 - δ ≤ (stratMeasure s 0 k).real {η | |E' η| ≤ thresh} := by
      have hmeas_le : MeasurableSet {η | |E' η| ≤ thresh} :=
        measurableSet_le (Measurable.comp continuous_abs.measurable hE'_meas) measurable_const
      have hcomp : {η | |E' η| ≤ thresh}ᶜ ⊆ {η | thresh ≤ |E' η|} := fun _ hη ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hη ⊢; exact hη.le
      have hadd := probReal_compl_eq_one_sub hmeas_le (μ := stratMeasure s 0 k)
      linarith [measureReal_mono hcomp (measure_ne_top (stratMeasure s 0 k) _), htail]
    exact hprob_E'.trans_eq (MeasureTheory.measureReal_congr
      (by filter_upwards [hE_ae] with η hη; simp [hη]))

private abbrev ResBoundsPred {s : ℕ} (r k : ℕ) (I : StratSample s 0 k → ℝ) (C : ℝ)
    (f : (Fin s → ℝ) → ℝ) : Prop :=
  (∀ᵐ η ∂stratMeasure s 0 k, |I η - cubeIntegral f| ≤ C * crNorm r f * ((k : ℝ) ^ r)⁻¹) ∧
  variance I (stratMeasure s 0 k) ≤ ((k : ℝ) ^ s)⁻¹ * (C * crNorm r f * ((k : ℝ) ^ r)⁻¹) ^ 2 ∧
  (∫ η, (I η - cubeIntegral f) ^ 2 ∂stratMeasure s 0 k) ^ ((1 : ℝ) / 2) ≤
    ((k : ℝ) ^ s) ^ (-(1 : ℝ) / 2) * (C * crNorm r f * ((k : ℝ) ^ r)⁻¹) ∧
  ∀ δ ∈ Ioo (0 : ℝ) 1, 1 - δ ≤ (stratMeasure s 0 k).real
    {η | |I η - cubeIntegral f| ≤ ((k : ℝ) ^ s) ^ (-(1 : ℝ) / 2) *
      (C * crNorm r f * ((k : ℝ) ^ r)⁻¹) * Real.sqrt (2 * Real.log (2 / δ))}

private lemma res_bundle_bounds {s r k : ℕ} (hk : 0 < k) (I : StratSample s 0 k → ℝ)
    (res : (Fin s → ℝ) → (Fin s → ℝ) → ℝ) (C : ℝ) (hC : 0 ≤ C) (f : (Fin s → ℝ) → ℝ)
    (hsub : ∀ η, I η - cubeIntegral f = ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k, res c.1 (η c))
    (hcont : ∀ c ∈ gridFinset s 0 k, ContinuousOn (res c) (localCube s k))
    (hmean : ∀ c ∈ gridFinset s 0 k, (∫ u, res c u ∂cellUniformMeasure s k) = 0)
    (hbdd : ∀ c ∈ gridFinset s 0 k, ∀ u ∈ localCube s k,
      |res c u| ≤ C * crNorm r f * ((k : ℝ) ^ r)⁻¹) :
    ResBoundsPred r k I C f :=
  stratResidual_est_bounds hk I (cubeIntegral f) res (funext hsub) hcont hmean
    (mul_nonneg (mul_nonneg hC (crNorm_nonneg r f)) (by positivity)) hbdd

private lemma scaled_bounds_of_res {s r k m : ℕ} (hr : 1 ≤ r) (hk : 0 < k) (hm : 0 < m)
    (I : StratSample s 0 k → ℝ) (C : ℝ) (f : (Fin s → ℝ) → ℝ)
    (h0 : s = 0 → ∀ η, I η = cubeIntegral f) (hres : ResBoundsPred r k I C f) :
    ((∫ η, (I η - cubeIntegral f) ^ 2 ∂stratMeasure s 0 k) ^ ((1 : ℝ) / 2) ≤
      (m : ℝ) ^ ((1 : ℝ) / 2 + (r : ℝ) / (s : ℝ)) * C * crNorm r f *
        ((m * k ^ s : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ))) ∧
    (∀ᵐ η ∂stratMeasure s 0 k, |I η - cubeIntegral f| ≤
      (m : ℝ) ^ ((r : ℝ) / (s : ℝ)) * C * crNorm r f *
        ((m * k ^ s : ℕ) : ℝ) ^ (-(r : ℝ) / (s : ℝ))) ∧
    ∀ {δ : ℝ}, δ ∈ Ioo (0 : ℝ) 1 → 1 - δ ≤ (stratMeasure s 0 k).real
      {η | |I η - cubeIntegral f| ≤ ((m * k ^ s : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ))
        * ((m : ℝ) ^ ((1 : ℝ) / 2 + (r : ℝ) / (s : ℝ)) * C) * crNorm r f *
        Real.sqrt (2 * Real.log (2 / δ))} := by
  have : IsProbabilityMeasure (stratMeasure s 0 k) := isProbabilityMeasure_stratMeasure hk
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hI := h0 rfl; have hN := crNorm_eq_zero_of_dim_zero hr f
    refine ⟨?_, Eventually.of_forall fun η ↦ ?_, fun {δ} hδ ↦ ?_⟩
    · have hzero : ∀ η, (I η - cubeIntegral f) ^ 2 = 0 := fun η ↦ by
        rw [hI η, sub_self, zero_pow two_ne_zero]
      simp_rw [hzero, integral_zero]; rw [Real.zero_rpow (by positivity), hN, mul_zero, zero_mul]
    · rw [hI η, sub_self, abs_zero, hN, mul_zero, zero_mul]
    · have huniv : {η : StratSample 0 0 k | |I η - cubeIntegral f| ≤
          ((m * k ^ 0 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / ((0 : ℕ) : ℝ)) *
            ((m : ℝ) ^ ((1 : ℝ) / 2 + (r : ℝ) / ((0 : ℕ) : ℝ)) * C) * crNorm r f *
            Real.sqrt (2 * Real.log (2 / δ))} = Set.univ := by
        ext η; rw [Set.mem_ofPred_eq, hI η, sub_self, abs_zero, hN, mul_zero, zero_mul]
        exact ⟨fun _ ↦ trivial, fun _ ↦ le_rfl⟩
      rw [huniv, probReal_univ]; linarith [hδ.1]
  · refine ⟨(hres.2.2.1).trans_eq ?_, ?_, fun {δ} hδ ↦ (hres.2.2.2 δ hδ).trans_eq ?_⟩
    · have hp := rpow_sampleSize hk hs m hm ((1 : ℝ) / 2) (r := r)
      rw [show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring] at hp
      calc _ = C * crNorm r f * (((k : ℝ) ^ s) ^ (-(1 : ℝ) / 2) * ((k : ℝ) ^ r)⁻¹) := by ring
        _ = _ := by rw [hp]; push_cast; ring
    · filter_upwards [hres.1] with η hη
      have hp := rpow_sampleSize hk hs m hm 0 (r := r)
      simp only [neg_zero, Real.rpow_zero, one_mul, zero_add, zero_sub] at hp
      refine hη.trans_eq ?_; rw [hp]; push_cast; ring
    · have hp := rpow_sampleSize hk hs m hm ((1 : ℝ) / 2) (r := r)
      rw [show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring] at hp
      have heq : ((k : ℝ) ^ s) ^ (-(1 : ℝ) / 2) * (C * crNorm r f * ((k : ℝ) ^ r)⁻¹) *
          Real.sqrt (2 * Real.log (2 / δ)) =
          ((m * k ^ s : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ)) *
            ((m : ℝ) ^ ((1 : ℝ) / 2 + (r : ℝ) / (s : ℝ)) * C) * crNorm r f *
            Real.sqrt (2 * Real.log (2 / δ)) := by
        calc _ = C * crNorm r f * (((k : ℝ) ^ s) ^ (-(1 : ℝ) / 2) * ((k : ℝ) ^ r)⁻¹) *
              Real.sqrt (2 * Real.log (2 / δ)) := by ring
          _ = _ := by rw [hp]; push_cast; ring
      simp only [heq]

end ResidualEngine

/-! ### Bounds for Haber's Estimators (`paper.tex:528-566`) -/
section HaberBounds

private lemma haberI_bounds_aux {s k : ℕ} (hk : 0 < k) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 1 f (QMC.unitCube s)) :
    ResBoundsPred 1 k (haberI k f) (tildeConst s 1) f :=
  have hf_int := hf.continuousOn.integrableOn_compact isCompact_unitCube
  res_bundle_bounds hk (haberI k f) (tildeCellResidual 1 k f) (tildeConst s 1)
    (tildeConst_nonneg s 1) f
    (fun η ↦ by rw [← estTilde_one_eq_haberI]; exact estTilde_sub_cubeIntegral_eq_sum hk hf_int η)
    (fun _ hc ↦ continuousOn_tildeCellResidual hk hc hf.continuousOn)
    (fun _ hc ↦ integral_tildeCellResidual_eq_zero hk hc hf_int)
    fun _ hc _ hu ↦ abs_tildeCellResidual_le (r := 1) le_rfl hk hf hc hu

private lemma haberII_bounds_aux {s k : ℕ} (hk : 2 ≤ k) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 2 f (QMC.unitCube s)) :
    ResBoundsPred 2 k (haberII k f) (mainConst s 2) f :=
  have hk_pos : 0 < k := by omega
  have hf_int := hf.continuousOn.integrableOn_compact isCompact_unitCube
  res_bundle_bounds hk_pos (haberII k f) (mainCellResidual 2 k f) (mainConst s 2)
    (mainConst_nonneg s 2) f (fun η ↦ by
      rw [← estMain_two_eq_haberII]; exact estMain_sub_cubeIntegral_eq_sum hk_pos hf_int η)
    (fun _ hc ↦ continuousOn_mainCellResidual hk_pos hc hf.continuousOn)
    (fun _ hc ↦ integral_mainCellResidual_eq_zero hk_pos hc hf_int)
    fun _ hc _ hu ↦ abs_mainCellResidual_le (r := 2) (by decide) hk hf hc hu

/-- Variance bound for Haber's first estimator `haberI`:
$\mathrm{Var}(\widehat{\mathcal{I}}_{1,k}(f)) \le C_1^2 \|f\|_1^2 k^{-(s + 2)}$
(`paper.tex:533-537`). -/
theorem variance_haberI_le {s k : ℕ} (hk : 0 < k) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 1 f (QMC.unitCube s)) :
    variance (haberI k f) (stratMeasure s 0 k) ≤
      ((k : ℝ) ^ s)⁻¹ *
        (2 * ((2 : ℝ)⁻¹ * taylorFactorialSum s 1 * crNorm 1 f * (k : ℝ)⁻¹)) ^ 2 := by
  refine (haberI_bounds_aux hk hf).2.1.trans_eq ?_; rw [tildeConst_one]; simp only [pow_one]; ring

/-- Optimal $O(n^{-1/2 - 1/s})$ RMSE bound for Haber's first estimator `haberI`
(`paper.tex:533-537`). -/
theorem rmse_haberI_le {s k : ℕ} (hk : 0 < k) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 1 f (QMC.unitCube s)) :
    (∫ η, (haberI k f η - cubeIntegral f) ^ 2 ∂stratMeasure s 0 k) ^ ((1 : ℝ) / 2) ≤
      tildeConst s 1 * crNorm 1 f * ((k ^ s : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 - (1 : ℝ) / (s : ℝ)) := by
  simpa using (scaled_bounds_of_res le_rfl hk one_pos (haberI k f) (tildeConst s 1) f
    (fun h0 ↦ by subst h0; exact haberI_eq_cubeIntegral_of_dim_zero hk f)
    (haberI_bounds_aux hk hf)).1

/-- Variance bound for Haber's second (antithetic) estimator `haberII` (`paper.tex:551-565`). -/
theorem variance_haberII_le {s k : ℕ} (hk : 2 ≤ k) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 2 f (QMC.unitCube s)) :
    variance (haberII k f) (stratMeasure s 0 k) ≤
      ((k : ℝ) ^ s)⁻¹ * (mainConst s 2 * crNorm 2 f * ((k : ℝ) ^ 2)⁻¹) ^ 2 :=
  (haberII_bounds_aux hk hf).2.1

/-- Optimal $O(n^{-1/2 - 2/s})$ RMSE bound for Haber's second estimator `haberII`
(`paper.tex:551-565`). -/
theorem rmse_haberII_le {s k : ℕ} (hk : 2 ≤ k) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 2 f (QMC.unitCube s)) :
    (∫ η, (haberII k f η - cubeIntegral f) ^ 2 ∂stratMeasure s 0 k) ^ ((1 : ℝ) / 2) ≤
      (2 : ℝ) ^ ((1 : ℝ) / 2 + (2 : ℝ) / (s : ℝ)) * mainConst s 2 * crNorm 2 f *
        ((2 * k ^ s : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 - (2 : ℝ) / (s : ℝ)) :=
  (scaled_bounds_of_res (by decide) (by omega) two_pos (haberII k f) (mainConst s 2) f
    (fun h0 ↦ by subst h0; exact haberII_eq_cubeIntegral_of_dim_zero (by omega) f)
    (haberII_bounds_aux hk hf)).1

end HaberBounds

/-! ### Oracle Taylor Control-Variate Estimator (`paper.tex:606-633`) -/
section OracleEstimator

/-- Oracle control variate $V_{r,k}(f) := -k^{-s} \sum_{c \in \mathfrak{C}_k}
(p_{c,r-1}(U_c) - \mathbb{E}[p_{c,r-1}(U_c)])$ (`paper.tex:616-618`). -/
def oracleControlVariate {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ) (η : StratSample s 0 k) : ℝ :=
  -((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k,
    (symCellTaylorPoly r f c.1 (η c) -
      ∫ u, symCellTaylorPoly r f c.1 u ∂cellUniformMeasure s k)

@[simp, grind =] theorem oracleControlVariate_apply {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ)
    (η : StratSample s 0 k) :
    oracleControlVariate r k f η = -((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k,
      (symCellTaylorPoly r f c.1 (η c) -
        ∫ u, symCellTaylorPoly r f c.1 u ∂cellUniformMeasure s k) := by
  rw [oracleControlVariate]

/-- Oracle Taylor control-variate estimator
$\mathcal{I}^*_{r,k}(f) := \widehat{\mathcal{I}}_{2,k}(f) + V_{r,k}(f)$ (`paper.tex:621`). -/
def estOracle {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ) (η : StratSample s 0 k) : ℝ :=
  haberII k f η + oracleControlVariate r k f η

@[simp, grind =] theorem estOracle_apply {s : ℕ} (r k : ℕ) (f : (Fin s → ℝ) → ℝ)
    (η : StratSample s 0 k) : estOracle r k f η = haberII k f η + oracleControlVariate r k f η :=
  by rw [estOracle]

/-- Parity identity $\mathcal{I}^*_{2q,k}(f) = \mathcal{I}^*_{2q-1,k}(f)$ (`paper.tex:817`). -/
theorem estOracle_even_eq_pred {s q k : ℕ} (hq : 1 ≤ q) (f : (Fin s → ℝ) → ℝ)
    (η : StratSample s 0 k) : estOracle (2 * q) k f η = estOracle (2 * q - 1) k f η := by
  have hdiv : (2 * q - 1) / 2 = (2 * q - 1 - 1) / 2 := by omega
  simp only [estOracle_apply, oracleControlVariate_apply, symCellTaylorPoly_apply, hdiv]

/-- Zero-mean property $\mathbb{E}[V_{r,k}(f)] = 0$ of `oracleControlVariate` (`paper.tex:630`).
-/
theorem integral_oracleControlVariate {s r k : ℕ} (hk : 0 < k) (f : (Fin s → ℝ) → ℝ) :
    (∫ η, oracleControlVariate r k f η ∂stratMeasure s 0 k) = 0 := by
  have := isProbabilityMeasure_cellUniformMeasure (s := s) hk
  let g (c u : Fin s → ℝ) : ℝ :=
    symCellTaylorPoly r f c u - ∫ v, symCellTaylorPoly r f c v ∂cellUniformMeasure s k
  rw [show oracleControlVariate r k f = fun η ↦ -(((k : ℝ) ^ s)⁻¹ *
      ∑ c : gridFinset s 0 k, g c.1 (η c)) from
      funext fun η ↦ by simp [oracleControlVariate_apply, g, neg_mul],
    integral_neg, integral_stratAvg hk g (fun c _ ↦
      (integrable_symCellTaylorPoly_cellUniformMeasure r k hk f c).sub (integrable_const _)),
    Finset.sum_eq_zero fun c _ ↦ by
      dsimp only [g]
      rw [integral_sub (integrable_symCellTaylorPoly_cellUniformMeasure r k hk f c)
        (integrable_const _)]; simp,
    mul_zero, neg_zero]

/-- Unbiasedness $\mathbb{E}[\mathcal{I}^*_{r,k}(f)] = \mathcal{I}(f)$ (`paper.tex:630`). -/
theorem integral_estOracle {s r k : ℕ} (hk : 0 < k) {f : (Fin s → ℝ) → ℝ}
    (hf : IntegrableOn f (QMC.unitCube s)) :
    (∫ η, estOracle r k f η ∂stratMeasure s 0 k) = cubeIntegral f := by
  have := isProbabilityMeasure_cellUniformMeasure (s := s) hk
  have hh_int : Integrable (haberII k f) (stratMeasure s 0 k) := by
    rw [funext (haberII_apply k f)]
    exact (integrable_and_integral_sum_finset _ _ _ fun c _ ↦ integrable_eval_stratMeasure hk c
      (integrable_symCell_cellUniformMeasure hk c.2 hf)).1.const_mul _
  have hv_int : Integrable (oracleControlVariate r k f) (stratMeasure s 0 k) := by
    rw [funext (oracleControlVariate_apply r k f)]
    exact (integrable_and_integral_sum_finset _ _ _ fun c _ ↦ integrable_eval_stratMeasure hk c
      ((integrable_symCellTaylorPoly_cellUniformMeasure r k hk f c.1).sub
        (integrable_const _))).1.const_mul _
  rw [funext (estOracle_apply r k f), integral_add hh_int hv_int, integral_haberII hk hf,
    integral_oracleControlVariate hk f, add_zero]

private lemma oracleResidual_bounds {s r k : ℕ} (hr : 1 ≤ r) (hk : 0 < k)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiffOn ℝ r f (QMC.unitCube s)) :
    ResBoundsPred r k (estOracle r k f) (2 * ((2 : ℝ)⁻¹ ^ r * taylorFactorialSum s r)) f := by
  have := isProbabilityMeasure_cellUniformMeasure (s := s) hk
  have hk_ne : (k : ℝ) ^ s ≠ 0 := pow_ne_zero s (Nat.cast_ne_zero.mpr hk.ne')
  have hf_int : IntegrableOn f (QMC.unitCube s) :=
    hf.continuousOn.integrableOn_compact isCompact_unitCube
  let rem (c u : Fin s → ℝ) : ℝ := symCell f c u - symCellTaylorPoly r f c u
  let h (c u : Fin s → ℝ) : ℝ := rem c u - ∫ v, rem c v ∂cellUniformMeasure s k
  refine res_bundle_bounds hk (estOracle r k f) h
    (2 * ((2 : ℝ)⁻¹ ^ r * taylorFactorialSum s r))
    (by positivity [taylorFactorialSum_nonneg s r]) f (fun η ↦ ?_) (fun c hc ↦ ?_) (fun c hc ↦ ?_)
    fun c hc u hu ↦ ?_
  · rw [← sum_setIntegral_cubeCell_eq_cubeIntegral hk hf_int,
      ← Finset.sum_coe_sort (gridFinset s 0 k)]
    have hcell : ∀ c : gridFinset s 0 k, ∫ x in cubeCell k c.1, f x =
        ((k : ℝ) ^ s)⁻¹ * ∫ v, symCell f c.1 v ∂cellUniformMeasure s k := fun c ↦ by
      rw [integral_symCell_cellUniformMeasure hk c.2 hf_int, inv_mul_cancel_left₀ hk_ne]
    simp_rw [hcell, ← Finset.mul_sum, estOracle_apply, haberII_apply, oracleControlVariate_apply,
      neg_mul, ← sub_eq_add_neg, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_; dsimp only [h, rem]
    rw [integral_sub (integrable_symCell_cellUniformMeasure hk c.2 hf_int)
      (integrable_symCellTaylorPoly_cellUniformMeasure r k hk f c.1)]; ring
  · have hsym : ContinuousOn (symCell f c) (localCube s k) := by
      rw [funext (symCell_apply f c)]
      exact ((hf.continuousOn.comp (continuous_const.add continuous_id).continuousOn
        fun _ hu ↦ add_mem_unitCube_of_mem_localCube hk hc hu).add
        (hf.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
          fun _ hu ↦ sub_mem_unitCube_of_mem_localCube hk hc hu)).div_const 2
    have hp : Continuous (symCellTaylorPoly r f c) := by
      rw [funext (symCellTaylorPoly_apply r f c)]
      exact continuous_sum_finset _ _ fun _ _ ↦ continuous_sum_finset _ _ fun α _ ↦
        continuous_const.mul (MultiIndex.contDiff_monomial (𝕜 := ℝ) (n := (0 : ℕ)) α).continuous
    exact (hsym.sub hp.continuousOn).sub continuousOn_const
  · have hr_int : Integrable (rem c) (cellUniformMeasure s k) :=
      (integrable_symCell_cellUniformMeasure hk hc hf_int).sub
        (integrable_symCellTaylorPoly_cellUniformMeasure r k hk f c)
    dsimp only [h]; rw [integral_sub hr_int (integrable_const _)]; simp
  · set B : ℝ := (2 : ℝ)⁻¹ ^ r * taylorFactorialSum s r * crNorm r f * ((k : ℝ) ^ r)⁻¹
    have hrem_bdd : ∀ v ∈ localCube s k, |rem c v| ≤ B := fun v hv ↦ by
      have h2 : ‖v‖ ^ r ≤ (2 : ℝ)⁻¹ ^ r * ((k : ℝ) ^ r)⁻¹ :=
        (pow_le_pow_left₀ (norm_nonneg v) (norm_le_of_mem_localCube hk hv) r).trans_eq
          (by rw [mul_inv, mul_pow, inv_pow (k : ℝ) r])
      exact (abs_symCell_sub_symCellTaylorPoly_le hr hk hf hc hv).trans
        ((mul_le_mul_of_nonneg_left h2 (mul_nonneg (taylorFactorialSum_nonneg s r)
          (crNorm_nonneg r f))).trans_eq (by dsimp only [B]; ring))
    have hint_le : |∫ v, rem c v ∂cellUniformMeasure s k| ≤ B :=
      abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦
        abs_nonneg _) (integrable_const B) (by
          filter_upwards [ae_mem_localCube_cellUniformMeasure hk] with v hv
          exact hrem_bdd v hv)).trans_eq (by simp))
    have hM2 : 2 * ((2 : ℝ)⁻¹ ^ r * taylorFactorialSum s r) * crNorm r f * ((k : ℝ) ^ r)⁻¹ =
        2 * B := by dsimp only [B]; ring
    linarith [abs_sub (rem c u) (∫ v, rem c v ∂cellUniformMeasure s k), hrem_bdd u hu, hint_le]

/-- Variance bound for the oracle estimator $\mathcal{I}^*_{r,k}(f)$ (`paper.tex:624-628`). -/
theorem variance_estOracle_le {s r k : ℕ} (hr : 1 ≤ r) (hk : 0 < k) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiffOn ℝ r f (QMC.unitCube s)) :
    variance (estOracle r k f) (stratMeasure s 0 k) ≤
      ((k : ℝ) ^ s)⁻¹ *
        (2 * ((2 : ℝ)⁻¹ ^ r * taylorFactorialSum s r) * crNorm r f * ((k : ℝ) ^ r)⁻¹) ^ 2 :=
  (oracleResidual_bounds hr hk hf).2.1

/-- Sharp RMSE bound for the oracle estimator $\mathcal{I}^*_{r,k}(f)$ with sample size
$n = 2 k^s$ (`paper.tex:626-631`). -/
theorem rmse_estOracle_le {s r k : ℕ} (hr : 1 ≤ r) (hk : 0 < k) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiffOn ℝ r f (QMC.unitCube s)) :
    (∫ η, (estOracle r k f η - cubeIntegral f) ^ 2 ∂stratMeasure s 0 k) ^ ((1 : ℝ) / 2) ≤
      (2 : ℝ) ^ ((1 : ℝ) / 2 + (r : ℝ) / (s : ℝ)) *
        (2 * ((2 : ℝ)⁻¹ ^ r * taylorFactorialSum s r)) *
        crNorm r f * ((2 * k ^ s : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ)) :=
  (scaled_bounds_of_res hr hk two_pos (estOracle r k f)
    (2 * ((2 : ℝ)⁻¹ ^ r * taylorFactorialSum s r)) f (fun h0 η ↦ by
      subst h0; have := isProbabilityMeasure_cellUniformMeasure (s := 0) hk
      rw [estOracle_apply, oracleControlVariate_apply]; simp_rw [symCellTaylorPoly_eq_dim_zero]
      have hc : ∀ c : Fin 0 → ℝ, (∫ _u : Fin 0 → ℝ, f c ∂cellUniformMeasure 0 k) = f c :=
        fun c ↦ by simp
      simp_rw [hc, sub_self, Finset.sum_const_zero, mul_zero, add_zero,
        haberII_eq_cubeIntegral_of_dim_zero hk])
    (oracleResidual_bounds hr hk hf)).1

/-- Almost-sure polynomial exactness of the oracle estimator when $\|f\|_r = 0$
(`paper.tex:631-633`). -/
theorem ae_estOracle_eq_cubeIntegral_of_crNorm_eq_zero {s r k : ℕ} (hr : 1 ≤ r) (hk : 0 < k)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiffOn ℝ r f (QMC.unitCube s)) (hnorm : crNorm r f = 0) :
    ∀ᵐ η ∂stratMeasure s 0 k, estOracle r k f η = cubeIntegral f := by
  filter_upwards [(oracleResidual_bounds hr hk hf).1] with η hη
  rw [hnorm, mul_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] at hη; exact hη

end OracleEstimator

/-! ### Theorem 1 (`thm:main`) and Polynomial Exactness (`paper.tex:947-1002`) -/
section TheoremMain

private lemma main_bounds_aux {s r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiffOn ℝ r f (QMC.unitCube s)) :
    ResBoundsPred r k (estMain r k f) (mainConst s r) f :=
  have hf_int := hf.continuousOn.integrableOn_compact isCompact_unitCube
  res_bundle_bounds (by omega) (estMain r k f) (mainCellResidual r k f) (mainConst s r)
    (mainConst_nonneg s r) f (estMain_sub_cubeIntegral_eq_sum (by omega) hf_int)
    (fun _ hc ↦ continuousOn_mainCellResidual (by omega) hc hf.continuousOn)
    (fun _ hc ↦ integral_mainCellResidual_eq_zero (by omega) hc hf_int)
    fun _ hc _ hu ↦ abs_mainCellResidual_le hr hrk hf hc hu

private lemma tilde_bounds_aux {s r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiffOn ℝ r f (QMC.unitCube s)) :
    ResBoundsPred r k (estTilde r k f) (tildeConst s r) f :=
  have hf_int := hf.continuousOn.integrableOn_compact isCompact_unitCube
  res_bundle_bounds (by omega) (estTilde r k f) (tildeCellResidual r k f) (tildeConst s r)
    (tildeConst_nonneg s r) f (estTilde_sub_cubeIntegral_eq_sum (by omega) hf_int)
    (fun _ hc ↦ continuousOn_tildeCellResidual (by omega) hc hf.continuousOn)
    (fun _ hc ↦ integral_tildeCellResidual_eq_zero (by omega) hc hf_int)
    fun _ hc _ hu ↦ abs_tildeCellResidual_le hr hrk hf hc hu

private lemma thm_main_from {s r m : ℕ} (hm : 1 ≤ m) (C0 : ℝ) (hC0 : 0 ≤ C0)
    (I : ∀ k : ℕ, ((Fin s → ℝ) → ℝ) → StratSample s 0 k → ℝ)
    (hmean : ∀ {k} {f}, 0 < k → IntegrableOn f (QMC.unitCube s) →
      (∫ η, I k f η ∂stratMeasure s 0 k) = cubeIntegral f)
    (hres : ∀ {k} {f}, r ≤ k → ContDiffOn ℝ r f (QMC.unitCube s) → ResBoundsPred r k (I k f) C0 f)
    (h0 : ∀ {k} {f : (Fin s → ℝ) → ℝ}, 0 < k → s = 0 → ∀ η, I k f η = cubeIntegral f)
    (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {k : ℕ} {f : (Fin s → ℝ) → ℝ}, r ≤ k → ContDiffOn ℝ r f (QMC.unitCube s) →
        let n : ℕ := m * k ^ s
        (∫ η, I k f η ∂stratMeasure s 0 k) = cubeIntegral f ∧
        (∫ η, (I k f η - cubeIntegral f) ^ 2 ∂stratMeasure s 0 k) ^ ((1 : ℝ) / 2) ≤
          C * crNorm r f * (n : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ)) ∧
        (∀ᵐ η ∂stratMeasure s 0 k, |I k f η - cubeIntegral f| ≤
          C * crNorm r f * (n : ℝ) ^ (-(r : ℝ) / (s : ℝ))) ∧
        ∀ δ ∈ Ioo (0 : ℝ) 1, 1 - δ ≤ (stratMeasure s 0 k).real
          {η | |I k f η - cubeIntegral f| ≤ (n : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ)) *
            C * crNorm r f * Real.sqrt (2 * Real.log (2 / δ))} := by
  refine ⟨(m : ℝ) ^ ((1 : ℝ) / 2 + (r : ℝ) / (s : ℝ)) * C0,
    mul_nonneg (by positivity) hC0, fun {k f} hrk hf ↦ ?_⟩
  have hb := scaled_bounds_of_res hr (by omega) (by omega : 0 < m) (I k f) C0 f
    (fun hs0 ↦ h0 (by omega) hs0) (hres hrk hf)
  refine ⟨hmean (by omega) (hf.continuousOn.integrableOn_compact isCompact_unitCube),
    hb.1, ?_, fun δ hδ ↦ hb.2.2 hδ⟩
  filter_upwards [hb.2.1] with η hη; refine hη.trans ?_
  have hpow : (m : ℝ) ^ ((r : ℝ) / (s : ℝ)) ≤ (m : ℝ) ^ ((1 : ℝ) / 2 + (r : ℝ) / (s : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by linarith)
  have htail : 0 ≤ C0 * crNorm r f * ((m * k ^ s : ℕ) : ℝ) ^ (-(r : ℝ) / (s : ℝ)) :=
    mul_nonneg (mul_nonneg hC0 (crNorm_nonneg r f)) (by positivity)
  simpa [mul_assoc] using mul_le_mul_of_nonneg_right hpow htail

/-- Sharp variance bound for `estMain` (`thm:main`, `paper.tex:952-954`). -/
theorem variance_estMain_le {s r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiffOn ℝ r f (QMC.unitCube s)) :
    variance (estMain r k f) (stratMeasure s 0 k) ≤
      ((k : ℝ) ^ s)⁻¹ * (mainConst s r * crNorm r f * ((k : ℝ) ^ r)⁻¹) ^ 2 :=
  (main_bounds_aux hr hrk hf).2.1

/-- Sharp RMSE bound for `estMain` with exact sample-size factor
$3^{1/2 + r/s} \widehat{C}_{s,r}$ and $n = 3 k^s$ (`thm:main` (2), `paper.tex:952-954`). -/
theorem rmse_estMain_le {s r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiffOn ℝ r f (QMC.unitCube s)) :
    (∫ η, (estMain r k f η - cubeIntegral f) ^ 2 ∂stratMeasure s 0 k) ^ ((1 : ℝ) / 2) ≤
      (3 : ℝ) ^ ((1 : ℝ) / 2 + (r : ℝ) / (s : ℝ)) * mainConst s r * crNorm r f *
        ((3 * k ^ s : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ)) :=
  (scaled_bounds_of_res hr (by omega) (by decide) (estMain r k f) (mainConst s r) f
    (fun h0 ↦ by subst h0; exact estMain_eq_cubeIntegral_of_dim_zero (by omega) f)
    (main_bounds_aux hr hrk hf)).1

/-- Sharp almost-sure bound for `estMain` with exact factor $3^{r/s} \widehat{C}_{s,r}$
(`thm:main` (3), `paper.tex:955-956`). -/
theorem ae_abs_estMain_sub_cubeIntegral_le {s r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiffOn ℝ r f (QMC.unitCube s)) :
    ∀ᵐ η ∂stratMeasure s 0 k, |estMain r k f η - cubeIntegral f| ≤
      (3 : ℝ) ^ ((r : ℝ) / (s : ℝ)) * mainConst s r * crNorm r f *
        ((3 * k ^ s : ℕ) : ℝ) ^ (-(r : ℝ) / (s : ℝ)) :=
  (scaled_bounds_of_res hr (by omega) (by decide) (estMain r k f) (mainConst s r) f
    (fun h0 ↦ by subst h0; exact estMain_eq_cubeIntegral_of_dim_zero (by omega) f)
    (main_bounds_aux hr hrk hf)).2.1

/-- Sharp sub-Gaussian Hoeffding tail bound for `estMain`
(`thm:main` (4), `paper.tex:957-962`). -/
theorem prob_abs_estMain_sub_cubeIntegral_le {s r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiffOn ℝ r f (QMC.unitCube s)) {δ : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    1 - δ ≤ (stratMeasure s 0 k).real
      {η | |estMain r k f η - cubeIntegral f| ≤
        ((3 * k ^ s : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ)) *
          ((3 : ℝ) ^ ((1 : ℝ) / 2 + (r : ℝ) / (s : ℝ)) * mainConst s r) * crNorm r f *
          Real.sqrt (2 * Real.log (2 / δ))} :=
  (scaled_bounds_of_res hr (by omega) (by decide) (estMain r k f) (mainConst s r) f
    (fun h0 ↦ by subst h0; exact estMain_eq_cubeIntegral_of_dim_zero (by omega) f)
    (main_bounds_aux hr hrk hf)).2.2 hδ

/-- Sharp variance bound for `estTilde` (`thm:main`, `paper.tex:964-966`). -/
theorem variance_estTilde_le {s r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiffOn ℝ r f (QMC.unitCube s)) :
    variance (estTilde r k f) (stratMeasure s 0 k) ≤
      ((k : ℝ) ^ s)⁻¹ * (tildeConst s r * crNorm r f * ((k : ℝ) ^ r)⁻¹) ^ 2 :=
  (tilde_bounds_aux hr hrk hf).2.1

/-- Sharp RMSE bound for `estTilde` with exact sample-size factor
$2^{1/2 + r/s} \widetilde{C}_{s,r}$ and $n = 2 k^s$ (`thm:main`, `paper.tex:964-966`). -/
theorem rmse_estTilde_le {s r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiffOn ℝ r f (QMC.unitCube s)) :
    (∫ η, (estTilde r k f η - cubeIntegral f) ^ 2 ∂stratMeasure s 0 k) ^ ((1 : ℝ) / 2) ≤
      (2 : ℝ) ^ ((1 : ℝ) / 2 + (r : ℝ) / (s : ℝ)) * tildeConst s r * crNorm r f *
        ((2 * k ^ s : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ)) :=
  (scaled_bounds_of_res hr (by omega) (by decide) (estTilde r k f) (tildeConst s r) f
    (fun h0 ↦ by subst h0; exact estTilde_eq_cubeIntegral_of_dim_zero (by omega) f)
    (tilde_bounds_aux hr hrk hf)).1

/-- Sharp almost-sure bound for `estTilde` with exact factor $2^{r/s} \widetilde{C}_{s,r}$
(`thm:main`, `paper.tex:964-966`). -/
theorem ae_abs_estTilde_sub_cubeIntegral_le {s r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiffOn ℝ r f (QMC.unitCube s)) :
    ∀ᵐ η ∂stratMeasure s 0 k, |estTilde r k f η - cubeIntegral f| ≤
      (2 : ℝ) ^ ((r : ℝ) / (s : ℝ)) * tildeConst s r * crNorm r f *
        ((2 * k ^ s : ℕ) : ℝ) ^ (-(r : ℝ) / (s : ℝ)) :=
  (scaled_bounds_of_res hr (by omega) (by decide) (estTilde r k f) (tildeConst s r) f
    (fun h0 ↦ by subst h0; exact estTilde_eq_cubeIntegral_of_dim_zero (by omega) f)
    (tilde_bounds_aux hr hrk hf)).2.1

/-- Sharp sub-Gaussian Hoeffding tail bound for `estTilde` (`thm:main`, `paper.tex:964-966`). -/
theorem prob_abs_estTilde_sub_cubeIntegral_le {s r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiffOn ℝ r f (QMC.unitCube s)) {δ : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    1 - δ ≤ (stratMeasure s 0 k).real
      {η | |estTilde r k f η - cubeIntegral f| ≤
        ((2 * k ^ s : ℕ) : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ)) *
          ((2 : ℝ) ^ ((1 : ℝ) / 2 + (r : ℝ) / (s : ℝ)) * tildeConst s r) * crNorm r f *
          Real.sqrt (2 * Real.log (2 / δ))} :=
  (scaled_bounds_of_res hr (by omega) (by decide) (estTilde r k f) (tildeConst s r) f
    (fun h0 ↦ by subst h0; exact estTilde_eq_cubeIntegral_of_dim_zero (by omega) f)
    (tilde_bounds_aux hr hrk hf)).2.2 hδ

/-- **Theorem 1 (`thm:main`) for `estMain`** (`paper.tex:947-962`): unbiasedness,
$O(n^{-1/2 - r/s})$ RMSE bound, $O(n^{-r/s})$ almost-sure bound, and sub-Gaussian Hoeffding tail
bound with $n = 3 k^s$ and a constant $C$ depending only on $s$ and $r$. -/
theorem thm_main_estMain {s r : ℕ} (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {k : ℕ} {f : (Fin s → ℝ) → ℝ}, r ≤ k → ContDiffOn ℝ r f (QMC.unitCube s) →
        let n : ℕ := 3 * k ^ s
        (∫ η, estMain r k f η ∂stratMeasure s 0 k) = cubeIntegral f ∧
        (∫ η, (estMain r k f η - cubeIntegral f) ^ 2 ∂stratMeasure s 0 k) ^ ((1 : ℝ) / 2) ≤
          C * crNorm r f * (n : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ)) ∧
        (∀ᵐ η ∂stratMeasure s 0 k, |estMain r k f η - cubeIntegral f| ≤
          C * crNorm r f * (n : ℝ) ^ (-(r : ℝ) / (s : ℝ))) ∧
        ∀ δ ∈ Ioo (0 : ℝ) 1, 1 - δ ≤ (stratMeasure s 0 k).real
          {η | |estMain r k f η - cubeIntegral f| ≤ (n : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ)) *
            C * crNorm r f * Real.sqrt (2 * Real.log (2 / δ))} :=
  thm_main_from (m := 3) (by decide) (mainConst s r) (mainConst_nonneg s r)
    (fun k f ↦ estMain r k f) (fun hk hf ↦ integral_estMain hk hf)
    (fun hrk hf ↦ main_bounds_aux hr hrk hf)
    (fun hk h0 η ↦ by subst h0; exact estMain_eq_cubeIntegral_of_dim_zero hk _ η) hr

/-- **Theorem 1 (`thm:main`) for `estTilde`** (`paper.tex:964-966`): unbiasedness,
$O(n^{-1/2 - r/s})$ RMSE bound, $O(n^{-r/s})$ almost-sure bound, and sub-Gaussian Hoeffding tail
bound with $n = 2 k^s$ and a constant $C$ depending only on $s$ and $r$. -/
theorem thm_main_estTilde {s r : ℕ} (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {k : ℕ} {f : (Fin s → ℝ) → ℝ}, r ≤ k → ContDiffOn ℝ r f (QMC.unitCube s) →
        let n : ℕ := 2 * k ^ s
        (∫ η, estTilde r k f η ∂stratMeasure s 0 k) = cubeIntegral f ∧
        (∫ η, (estTilde r k f η - cubeIntegral f) ^ 2 ∂stratMeasure s 0 k) ^ ((1 : ℝ) / 2) ≤
          C * crNorm r f * (n : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ)) ∧
        (∀ᵐ η ∂stratMeasure s 0 k, |estTilde r k f η - cubeIntegral f| ≤
          C * crNorm r f * (n : ℝ) ^ (-(r : ℝ) / (s : ℝ))) ∧
        ∀ δ ∈ Ioo (0 : ℝ) 1, 1 - δ ≤ (stratMeasure s 0 k).real
          {η | |estTilde r k f η - cubeIntegral f| ≤
            (n : ℝ) ^ (-(1 : ℝ) / 2 - (r : ℝ) / (s : ℝ)) * C * crNorm r f *
            Real.sqrt (2 * Real.log (2 / δ))} :=
  thm_main_from (m := 2) (by decide) (tildeConst s r) (tildeConst_nonneg s r)
    (fun k f ↦ estTilde r k f) (fun hk hf ↦ integral_estTilde hk hf)
    (fun hrk hf ↦ tilde_bounds_aux hr hrk hf)
    (fun hk h0 η ↦ by subst h0; exact estTilde_eq_cubeIntegral_of_dim_zero hk _ η) hr

/-- Almost-sure polynomial exactness of $\widehat{\mathcal{I}}_{r,k}(f)$ when $\|f\|_r = 0$
(`paper.tex:995-1001`). -/
theorem ae_estMain_eq_cubeIntegral_of_crNorm_eq_zero {s r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiffOn ℝ r f (QMC.unitCube s)) (hnorm : crNorm r f = 0) :
    ∀ᵐ η ∂stratMeasure s 0 k, estMain r k f η = cubeIntegral f := by
  filter_upwards [(main_bounds_aux hr hrk hf).1] with η hη
  rw [hnorm, mul_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] at hη; exact hη

/-- Almost-sure polynomial exactness of $\widetilde{\mathcal{I}}_{r,k}(f)$ when $\|f\|_r = 0$
(`paper.tex:995-1001`). -/
theorem ae_estTilde_eq_cubeIntegral_of_crNorm_eq_zero {s r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiffOn ℝ r f (QMC.unitCube s)) (hnorm : crNorm r f = 0) :
    ∀ᵐ η ∂stratMeasure s 0 k, estTilde r k f η = cubeIntegral f := by
  filter_upwards [(tilde_bounds_aux hr hrk hf).1] with η hη
  rw [hnorm, mul_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] at hη; exact hη

end TheoremMain
end Papers.arxiv_2210_01554
