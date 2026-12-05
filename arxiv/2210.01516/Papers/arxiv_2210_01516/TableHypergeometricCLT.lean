module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Łazęcka, Bartosz Kołodziejek,
   Jan Mielniczuk, "Analysis of Conditional Randomisation and Permutation schemes with
   application to conditional independence testing", arXiv:2210.01516 (v2),
   https://arxiv.org/abs/2210.01516. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2210_01516.ConditionalWeakLimit
public import Papers.arxiv_2210_01516.SimplexCovariance
public import Papers.arxiv_2210_01516.TableHypergeometricMeasure
public import TauCeti.MeasureTheory.Function.TendstoInDistribution

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_2210_01516.MultivariateHypergeometricCLT
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.MultivariateHypergeometric.Basic

/-!
# Contingency-Table Hypergeometric Central Limit Theorem

This module proves, under standard Lean axioms, the contingency-table hypergeometric central
limit theorem (Lemma 4 / `\label{conv_ghyper}` of `arXiv:2210.01516v2`), showing that the
centered and `√(∑ x, a r x)`-scaled contingency table distributed as
`tableHypergeomMeasure (a r) (b r)` converges in distribution to
`multivariateGaussian 0 (tableHypergeomCov α β)` whenever `∑ x, a r x = ∑ y, b r y → ∞`,
`a r / ∑ x, a r x → α`, and `b r / ∑ x, a r x → β`.

The proof proceeds by induction on the number of rows `Fin (d + 2)` via row-0 peeling
(`TableHypergeometricMeasure`), the multivariate hypergeometric CLT
(`MultivariateHypergeometricCLT`), the discrete-fiber conditional weak-limit criterion
(`ConditionalWeakLimit`), and the rectangular matrix Slutsky theorem (`MatrixSlutsky`), and
further covers the general `posSimplex` case including degenerate tables with at most one row or
column.

## Main declarations

* `Papers.arxiv_2210_01516.tendstoInDistribution_tableHypergeom`: contingency-table hypergeometric
  central limit theorem on arbitrary finite index types `𝒳 × 𝒴` with `α ∈ openSimplex 𝒳` and
  `β ∈ openSimplex 𝒴`.
* `Papers.arxiv_2210_01516.tendstoInDistribution_tableHypergeom_of_mem_posSimplex`: variant for
  `α ∈ posSimplex 𝒳` and `β ∈ posSimplex 𝒴` when `2 ≤ Fintype.card 𝒳` and
  `2 ≤ Fintype.card 𝒴`.
* `Papers.arxiv_2210_01516.tendstoInDistribution_tableHypergeom_of_card_le_one`: degenerate
  contingency-table limit `Measure.dirac 0` when `Fintype.card 𝒳 ≤ 1 ∨ Fintype.card 𝒴 ≤ 1`.
* `Papers.arxiv_2210_01516.tendstoInDistribution_tableHypergeom_of_mem_posSimplex_uncond`:
  unconditional `posSimplex` contingency-table CLT covering all finite index types `𝒳` and `𝒴`.
* `Papers.arxiv_2210_01516.tendsto_probabilityMeasure_map_tableHypergeom`:
  `ProbabilityMeasure (EuclideanSpace ℝ (𝒳 × 𝒴))` weak-convergence formulation.
* `Papers.arxiv_2210_01516.tendstoInDistribution_of_hasLaw_tableHypergeom` (and its
  `posSimplex` and unconditional variants): `HasLaw` formulations for random tables
  distributed as `tableHypergeomMeasure (a r) (b r)`.

## Source correspondence

* Section 3 & Appendix Lemma 4 (`\label{conv_ghyper}`, `Resampling_CMI_revised.tex`,
  `arXiv:2210.01516v2`, lines 305–332, 749–820):
  `tendstoInDistribution_tableHypergeom`,
  `tendstoInDistribution_tableHypergeom_of_mem_posSimplex`,
  `tendstoInDistribution_tableHypergeom_of_card_le_one`,
  `tendstoInDistribution_tableHypergeom_of_mem_posSimplex_uncond`,
  `tendsto_probabilityMeasure_map_tableHypergeom`,
  `tendstoInDistribution_of_hasLaw_tableHypergeom`,
  `tendstoInDistribution_of_hasLaw_tableHypergeom_of_mem_posSimplex`,
  `tendstoInDistribution_of_hasLaw_tableHypergeom_of_mem_posSimplex_uncond`.
-/

public section

noncomputable section

open Complex Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open TauCeti.Probability
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2210_01516

/-! ### 1. Gaussian Covariance and Product Measure Helpers -/

private theorem posSemidef_smul_multinomialCenteredCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ℝ} {β : ι → ℝ} (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ openSimplex ι) :
    ((α * (1 - α)) • multinomialCenteredCov β).PosSemidef := by
  have hc : 0 ≤ α * (1 - α) := mul_nonneg hα.1.le (sub_nonneg.mpr hα.2.le)
  have hβ' := mem_openSimplex_iff.mp hβ
  exact (posSemidef_multinomialCenteredCov (fun i ↦ (hβ'.1 i).1.le) hβ'.2).smul hc

private theorem posSemidef_fromBlocks_diag {ι κ : Type*} [Finite ι] [Finite κ]
    {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ}
    (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype κ := Fintype.ofFinite κ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at h₁ h₂ ⊢
  refine ⟨?_, fun x ↦ ?_⟩
  · simp only [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, h₁.1.eq, h₂.1.eq,
      Matrix.conjTranspose_zero]
  · simp only [star_trivial] at h₁ h₂ ⊢
    have hsum : x ⬝ᵥ (Matrix.fromBlocks S₁ 0 0 S₂ *ᵥ x) =
        (x ∘ Sum.inl) ⬝ᵥ (S₁ *ᵥ (x ∘ Sum.inl)) + (x ∘ Sum.inr) ⬝ᵥ (S₂ *ᵥ (x ∘ Sum.inr)) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.mul_sum]
    rw [hsum]
    exact add_nonneg (h₁.2 _) (h₂.2 _)

private theorem map_sumEquivProd_symm_prod_multivariateGaussian {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ} (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    ((multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₂)).map
        (EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm =
      multivariateGaussian 0 (Matrix.fromBlocks S₁ 0 0 S₂) := by
  have hB : (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := posSemidef_fromBlocks_diag h₁ h₂
  apply Measure.ext_of_charFun
  ext u
  rw [charFun_multivariateGaussian hB u]
  rw [MeasureTheory.charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  set u₁ : EuclideanSpace ℝ ι := (EuclideanSpace.sumEquivProd u).1
  set u₂ : EuclideanSpace ℝ κ := (EuclideanSpace.sumEquivProd u).2
  have hinner (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :
      ⟪(EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm p, u⟫ =
        ⟪p.1, u₁⟫ + ⟪p.2, u₂⟫ := by
    simp only [PiLp.inner_apply, Fintype.sum_sum_type]
    rfl
  have hfactor (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :
      Complex.exp ((⟪(EuclideanSpace.sumEquivProd (ι := ι) (κ := κ)).symm p, u⟫ : ℝ) *
          Complex.I) =
        Complex.exp ((⟪p.1, u₁⟫ : ℝ) * Complex.I) *
          Complex.exp ((⟪p.2, u₂⟫ : ℝ) * Complex.I) := by
    rw [hinner, Complex.ofReal_add, add_mul, Complex.exp_add]
  simp_rw [hfactor]
  rw [integral_prod_mul (f := fun x ↦ Complex.exp ((⟪x, u₁⟫ : ℝ) * Complex.I))
    (g := fun y ↦ Complex.exp ((⟪y, u₂⟫ : ℝ) * Complex.I))]
  have hcf₁ : ∫ x, Complex.exp ((⟪x, u₁⟫ : ℝ) * Complex.I) ∂multivariateGaussian 0 S₁ =
      charFun (multivariateGaussian 0 S₁) u₁ :=
    (MeasureTheory.charFun_apply u₁).symm
  have hcf₂ : ∫ y, Complex.exp ((⟪y, u₂⟫ : ℝ) * Complex.I) ∂multivariateGaussian 0 S₂ =
      charFun (multivariateGaussian 0 S₂) u₂ :=
    (MeasureTheory.charFun_apply u₂).symm
  rw [hcf₁, hcf₂, charFun_multivariateGaussian h₁ u₁, charFun_multivariateGaussian h₂ u₂,
    ← Complex.exp_add]
  congr 1
  have hq : u.ofLp ⬝ᵥ (Matrix.fromBlocks S₁ 0 0 S₂ *ᵥ u.ofLp) =
      u₁.ofLp ⬝ᵥ (S₁ *ᵥ u₁.ofLp) + u₂.ofLp ⬝ᵥ (S₂ *ᵥ u₂.ofLp) := by
    have hinl (i : ι) : u₁.ofLp i = u.ofLp (Sum.inl i) := rfl
    have hinr (j : κ) : u₂.ofLp j = u.ofLp (Sum.inr j) := rfl
    simp [hinl, hinr, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.mul_sum]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, hq]
  push_cast
  ring

/-! ### 2. `Fin 2 × 𝒴` Base Case -/

private theorem tendstoInDistribution_tableHypergeom_fin2
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {a : ℕ → Fin 2 → ℕ} {b : ℕ → 𝒴 → ℕ} {α : Fin 2 → ℝ} {β : 𝒴 → ℝ}
    (hab : ∀ r, ∑ i : Fin 2, a r i = ∑ y : 𝒴, b r y)
    (hm_top : Tendsto (fun r ↦ ((∑ i, a r i : ℕ) : ℝ)) atTop atTop)
    (hα_mem : α ∈ openSimplex (Fin 2)) (hβ_mem : β ∈ openSimplex 𝒴)
    (hα : ∀ i, Tendsto (fun r ↦ (a r i : ℝ) / ((∑ x, a r x : ℕ) : ℝ)) atTop (𝓝 (α i)))
    (hβ : ∀ y, Tendsto (fun r ↦ (b r y : ℝ) / ((∑ x, a r x : ℕ) : ℝ)) atTop (𝓝 (β y))) :
    let _ : ∀ r, IsProbabilityMeasure (tableHypergeomMeasure (a r) (b r)) :=
      fun r ↦ isProbabilityMeasure_tableHypergeomMeasure (a r) (b r) (hab r)
    TendstoInDistribution
      (fun r (k : Fin 2 × 𝒴 → ℕ) ↦ WithLp.toLp 2 fun p : Fin 2 × 𝒴 ↦
        ((k p : ℝ) - (a r p.1 : ℝ) * (b r p.2 : ℝ) / ((∑ x, a r x : ℕ) : ℝ)) /
          Real.sqrt ((∑ x, a r x : ℕ) : ℝ))
      atTop
      (fun x : EuclideanSpace ℝ (Fin 2 × 𝒴) ↦ x)
      (fun r ↦ tableHypergeomMeasure (a r) (b r))
      (multivariateGaussian 0 (tableHypergeomCov α β)) := by
  let _ : ∀ r, IsProbabilityMeasure (tableHypergeomMeasure (a r) (b r)) :=
    fun r ↦ isProbabilityMeasure_tableHypergeomMeasure (a r) (b r) (hab r)
  set N : ℕ → ℕ := fun r ↦ ∑ i : Fin 2, a r i
  have ha0_le : ∀ r, a r 0 ≤ ∑ y : 𝒴, b r y := fun r ↦ by
    rw [← hab r, Fin.sum_univ_two]
    omega
  have hLaw0 : ∀ r, HasLaw (fun k : Fin 2 × 𝒴 → ℕ ↦ fun y ↦ k (0, y))
      (multivariateHypergeometricMeasure (b r) (a r 0)) (tableHypergeomMeasure (a r) (b r)) :=
    fun r ↦
      { aemeasurable := (measurable_pi_iff.mpr fun y ↦ measurable_pi_apply (0, y)).aemeasurable
        map_eq := map_row0_tableHypergeomMeasure (a r) (b r) (hab r) }
  have hα' := mem_openSimplex_iff.mp hα_mem
  have hα1 : α 1 = 1 - α 0 := by
    have hsum : α 0 + α 1 = 1 := by simpa [Fin.sum_univ_two] using hα'.2
    linarith
  have hmult := tendstoInDistribution_of_hasLaw_multivariateHypergeometric hLaw0 ha0_le
    (by simpa [← hab] using hm_top) (hα'.1 0) hβ_mem
    (by simpa [← hab] using hα 0) (fun y ↦ by simpa [← hab] using hβ y)
  set A₂ : Matrix (Fin 2 × 𝒴) 𝒴 ℝ :=
    Matrix.of fun p y' ↦ if p.2 = y' then (if p.1 = 0 then (1 : ℝ) else -1) else 0
  have hA₂_cont : Continuous fun x : EuclideanSpace ℝ 𝒴 ↦ A₂.toEuclideanLin x :=
    A₂.toEuclideanLin.continuous_of_finiteDimensional
  have hcomp := hmult.continuous_comp hA₂_cont
  have hS₂ : ((α 0 * (1 - α 0)) • multinomialCenteredCov β).PosSemidef :=
    posSemidef_smul_multinomialCenteredCov (hα'.1 0) hβ_mem
  have hcov : (α 0 * (1 - α 0)) • (A₂ * multinomialCenteredCov β * A₂.transpose) =
      tableHypergeomCov α β := by
    ext ⟨i₁, y₁⟩ ⟨i₂, y₂⟩
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, A₂,
      Matrix.of_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, multinomialCenteredCov_apply, tableHypergeomCov_apply]
    fin_cases i₁ <;> fin_cases i₂ <;> simp [hα1] <;> ring
  have hmap_lim : (multivariateGaussian 0 ((α 0 * (1 - α 0)) • multinomialCenteredCov β)).map
      (fun x : EuclideanSpace ℝ 𝒴 ↦ A₂.toEuclideanLin x) =
      multivariateGaussian 0 (tableHypergeomCov α β) := by
    simpa [hcov] using map_affine_multivariateGaussian 0 hS₂ A₂ 0
  have hZ_meas : ∀ r, AEMeasurable (fun k : Fin 2 × 𝒴 → ℕ ↦ WithLp.toLp 2 fun p : Fin 2 × 𝒴 ↦
      ((k p : ℝ) - (a r p.1 : ℝ) * (b r p.2 : ℝ) / ((N r : ℕ) : ℝ)) / Real.sqrt (N r : ℝ))
      (tableHypergeomMeasure (a r) (b r)) := fun r ↦
    ((PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ by fun_prop)).aemeasurable
  have hae : ∀ᶠ r in atTop,
      (fun k : Fin 2 × 𝒴 → ℕ ↦ A₂.toEuclideanLin (WithLp.toLp 2 fun y ↦
        ((k (0, y) : ℝ) - ((a r 0 : ℝ) / ((∑ y', b r y' : ℕ) : ℝ)) * (b r y : ℝ)) /
          Real.sqrt ((∑ y', b r y' : ℕ) : ℝ))) =ᵐ[tableHypergeomMeasure (a r) (b r)]
      (fun k : Fin 2 × 𝒴 → ℕ ↦ WithLp.toLp 2 fun p : Fin 2 × 𝒴 ↦
        ((k p : ℝ) - (a r p.1 : ℝ) * (b r p.2 : ℝ) / ((N r : ℕ) : ℝ)) / Real.sqrt (N r : ℝ)) := by
    filter_upwards [hm_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with r hr
    have hNr_ne : (N r : ℝ) ≠ 0 := by linarith
    have ha_sum : (N r : ℝ) = (a r 0 : ℝ) + (a r 1 : ℝ) := by
      dsimp [N]
      exact_mod_cast Fin.sum_univ_two (a r)
    filter_upwards [ae_tableHypergeomMeasure (a r) (b r)] with k hk
    ext ⟨i, y⟩
    have hky : (k (0, y) : ℝ) + (k (1, y) : ℝ) = (b r y : ℝ) := by
      exact_mod_cast (Fin.sum_univ_two fun x ↦ k (x, y)).symm.trans (hk.2 y)
    rw [Matrix.toLpLin_apply 2 2]
    simp only [Matrix.mulVec, dotProduct, A₂, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← hab r]
    fin_cases i
    · change 1 * (((k (0, y) : ℝ) - ((a r 0 : ℝ) / (N r : ℝ)) * (b r y : ℝ)) /
          Real.sqrt (N r : ℝ)) =
        ((k (0, y) : ℝ) - (a r 0 : ℝ) * (b r y : ℝ) / (N r : ℝ)) / Real.sqrt (N r : ℝ)
      ring
    · change -1 * (((k (0, y) : ℝ) - ((a r 0 : ℝ) / (N r : ℝ)) * (b r y : ℝ)) /
          Real.sqrt (N r : ℝ)) =
        ((k (1, y) : ℝ) - (a r 1 : ℝ) * (b r y : ℝ) / (N r : ℝ)) / Real.sqrt (N r : ℝ)
      have hk1 : (k (1, y) : ℝ) = (b r y : ℝ) - (k (0, y) : ℝ) := by linarith
      have ha1 : (a r 1 : ℝ) = (N r : ℝ) - (a r 0 : ℝ) := by linarith
      rw [hk1, ha1]
      field_simp [hNr_ne]
      ring
  have hcongr := hcomp.congr' hZ_meas hae Filter.EventuallyEq.rfl
  exact
    { forall_aemeasurable := hZ_meas
      aemeasurable_limit := aemeasurable_id
      tendsto := (hcongr.tendsto.congr fun _ ↦ Subtype.ext rfl).mono_right
        (le_of_eq (congrArg 𝓝 (Subtype.ext (by
          dsimp only
          rw [show (fun x ↦ A₂.toEuclideanLin x) ∘ (fun x ↦ x) =
            (fun x ↦ A₂.toEuclideanLin x) from rfl, Measure.map_id', hmap_lim])))) }

/-! ### 3. Inductive-Step Matrix Algebra -/

private def stepTableMatrix {d : ℕ} {𝒴 : Type*} [DecidableEq 𝒴]
    (s : ℝ) (v : Fin (d + 2) → ℝ) :
    Matrix (Fin (d + 3) × 𝒴) ((Fin (d + 2) × 𝒴) ⊕ 𝒴) ℝ :=
  Matrix.of fun p c ↦
    Fin.cases
      (Sum.elim (fun _ ↦ 0) (fun y' ↦ if p.2 = y' then 1 else 0) c)
      (fun j ↦ Sum.elim
        (fun q ↦ if j = q.1 ∧ p.2 = q.2 then s else 0)
        (fun y' ↦ if p.2 = y' then -v j else 0)
        c)
      p.1

private theorem stepTableMatrix_toEuclideanLin_eq {d : ℕ} {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {a : Fin (d + 3) → ℕ} {b : 𝒴 → ℕ} {k : Fin (d + 3) × 𝒴 → ℕ}
    (hN_pos : 0 < ∑ i, a i) (hN'_pos : 0 < ∑ j : Fin (d + 2), a j.succ)
    (hk0 : ∀ y, k (0, y) ≤ b y) :
    let N : ℝ := ((∑ i, a i : ℕ) : ℝ)
    let N' : ℝ := ((∑ j : Fin (d + 2), a j.succ : ℕ) : ℝ)
    let x : EuclideanSpace ℝ (Fin (d + 2) × 𝒴) := WithLp.toLp 2 fun q ↦
      ((k (q.1.succ, q.2) : ℝ) -
        (a q.1.succ : ℝ) * ((b q.2 - k (0, q.2) : ℕ) : ℝ) / N') / Real.sqrt N'
    let yVec : EuclideanSpace ℝ 𝒴 := WithLp.toLp 2 fun y ↦
      ((k (0, y) : ℝ) - (a 0 : ℝ) * (b y : ℝ) / N) / Real.sqrt N
    (stepTableMatrix (Real.sqrt (N' / N)) (fun j ↦ (a j.succ : ℝ) / N')).toEuclideanLin
        ((EuclideanSpace.sumEquivProd (ι := Fin (d + 2) × 𝒴) (κ := 𝒴)).symm (x, yVec)) =
      WithLp.toLp 2 fun p : Fin (d + 3) × 𝒴 ↦
        ((k p : ℝ) - (a p.1 : ℝ) * (b p.2 : ℝ) / N) / Real.sqrt N := by
  intro N N' x yVec
  have hN_rpos : 0 < N := Nat.cast_pos.mpr hN_pos
  have hN'_rpos : 0 < N' := Nat.cast_pos.mpr hN'_pos
  have hN_sum : N = (a 0 : ℝ) + N' := by
    dsimp [N, N']
    exact_mod_cast Fin.sum_univ_succ a
  rw [Matrix.toLpLin_apply 2 2]
  ext ⟨i, y₀⟩
  have hinl (q : Fin (d + 2) × 𝒴) :
      ((EuclideanSpace.sumEquivProd (ι := Fin (d + 2) × 𝒴) (κ := 𝒴)).symm (x, yVec)).ofLp
        (Sum.inl q) = x.ofLp q := rfl
  have hinr (y : 𝒴) :
      ((EuclideanSpace.sumEquivProd (ι := Fin (d + 2) × 𝒴) (κ := 𝒴)).symm (x, yVec)).ofLp
        (Sum.inr y) = yVec.ofLp y := rfl
  refine Fin.cases ?_ ?_ i
  · simp [stepTableMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, yVec]
  · intro j
    have heq_pair (q : Fin (d + 2) × 𝒴) : (j = q.1 ∧ y₀ = q.2) ↔ (j, y₀) = q := by
      rw [Prod.ext_iff]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hinl, hinr, stepTableMatrix,
      Matrix.of_apply, Fin.cases_succ, Sum.elim_inl, Sum.elim_inr, heq_pair,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    change Real.sqrt (N' / N) * x.ofLp (j, y₀) + -((a j.succ : ℝ) / N') * yVec.ofLp y₀ =
      ((k (j.succ, y₀) : ℝ) - (a j.succ : ℝ) * (b y₀ : ℝ) / N) / Real.sqrt N
    have hsub : ((b y₀ - k (0, y₀) : ℕ) : ℝ) = (b y₀ : ℝ) - (k (0, y₀) : ℝ) :=
      Nat.cast_sub (hk0 y₀)
    simp only [x, yVec, hsub]
    rw [Real.sqrt_div hN'_rpos.le]
    have hsqN' : Real.sqrt N' ≠ 0 := (Real.sqrt_pos.mpr hN'_rpos).ne'
    have hsqN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_rpos).ne'
    field_simp [hsqN', hsqN, hN'_rpos.ne', hN_rpos.ne']
    rw [hN_sum]
    ring

private theorem stepTableMatrix_cov_eq {d : ℕ} {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {α : Fin (d + 3) → ℝ} {β : 𝒴 → ℝ} (hα : α ∈ openSimplex (Fin (d + 3))) :
    let αTail : Fin (d + 2) → ℝ := fun j ↦ α j.succ / (1 - α 0)
    let A₀ := stepTableMatrix (𝒴 := 𝒴) (Real.sqrt (1 - α 0)) αTail
    let S₁ := tableHypergeomCov αTail β
    let S₂ := (α 0 * (1 - α 0)) • multinomialCenteredCov β
    A₀ * Matrix.fromBlocks S₁ 0 0 S₂ * A₀.transpose = tableHypergeomCov α β := by
  intro αTail A₀ S₁ S₂
  have h1mα0_pos : 0 < 1 - α 0 := sub_pos.mpr ((mem_openSimplex_iff.mp hα).1 0).2
  have h1mα0_ne : 1 - α 0 ≠ 0 := h1mα0_pos.ne'
  have hsq : Real.sqrt (1 - α 0) * Real.sqrt (1 - α 0) = 1 - α 0 :=
    Real.mul_self_sqrt h1mα0_pos.le
  have heq_pair (j : Fin (d + 2)) (y : 𝒴) (q : Fin (d + 2) × 𝒴) :
      (j = q.1 ∧ y = q.2) ↔ (j, y) = q := by rw [Prod.ext_iff]
  ext ⟨i₁, y₁⟩ ⟨i₂, y₂⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, add_zero, zero_add,
    Finset.sum_const_zero, tableHypergeomCov_apply]
  refine Fin.cases ?_ (fun j₁ ↦ ?_) i₁ <;> refine Fin.cases ?_ (fun j₂ ↦ ?_) i₂
  · simp [A₀, stepTableMatrix, S₂, multinomialCenteredCov_apply]
    ring
  · simp only [A₀, stepTableMatrix, S₂, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add, one_mul,
      ite_mul, mul_ite, mul_zero, ite_self, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Matrix.smul_apply, smul_eq_mul, multinomialCenteredCov_apply,
      (Fin.succ_ne_zero j₂).symm, zero_sub, αTail]
    field_simp [h1mα0_ne]
  · simp only [A₀, stepTableMatrix, S₂, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
      Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add, mul_one,
      ite_mul, mul_ite, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Matrix.smul_apply, smul_eq_mul, multinomialCenteredCov_apply,
      Fin.succ_ne_zero, zero_sub, αTail]
    field_simp [h1mα0_ne]
  · simp only [A₀, stepTableMatrix, S₁, S₂, Matrix.of_apply, Fin.cases_succ,
      Sum.elim_inl, Sum.elim_inr, heq_pair, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
      multinomialCenteredCov_apply, tableHypergeomCov_apply, Fin.succ_inj, αTail]
    have hmul : Real.sqrt (1 - α 0) *
        (α j₁.succ / (1 - α 0) * ((if j₁ = j₂ then 1 else 0) - α j₂.succ / (1 - α 0)) *
          β y₁ * ((if y₁ = y₂ then 1 else 0) - β y₂)) *
        Real.sqrt (1 - α 0) =
        (Real.sqrt (1 - α 0) * Real.sqrt (1 - α 0)) *
          (α j₁.succ / (1 - α 0) * ((if j₁ = j₂ then 1 else 0) - α j₂.succ / (1 - α 0)) *
            β y₁ * ((if y₁ = y₂ then 1 else 0) - β y₂)) := by ring
    rw [hmul, hsq]
    split_ifs <;> (field_simp [h1mα0_ne]; ring)

/-! ### 4. Induction on `Fin (d + 2) × 𝒴` -/

private theorem tendstoInDistribution_tableHypergeom_fin_succ_of_pos {d : ℕ} {𝒴 : Type*}
    [Fintype 𝒴] [DecidableEq 𝒴]
    (ih : ∀ {a : ℕ → Fin (d + 2) → ℕ} {b : ℕ → 𝒴 → ℕ} {α : Fin (d + 2) → ℝ} {β : 𝒴 → ℝ}
      (hab_ih : ∀ r, ∑ i : Fin (d + 2), a r i = ∑ y : 𝒴, b r y),
      Tendsto (fun r ↦ ((∑ i, a r i : ℕ) : ℝ)) atTop atTop →
      α ∈ openSimplex (Fin (d + 2)) → β ∈ openSimplex 𝒴 →
      (∀ i, Tendsto (fun r ↦ (a r i : ℝ) / ((∑ x, a r x : ℕ) : ℝ)) atTop (𝓝 (α i))) →
      (∀ y, Tendsto (fun r ↦ (b r y : ℝ) / ((∑ x, a r x : ℕ) : ℝ)) atTop (𝓝 (β y))) →
      let _ : ∀ r, IsProbabilityMeasure (tableHypergeomMeasure (a r) (b r)) :=
        fun r ↦ isProbabilityMeasure_tableHypergeomMeasure (a r) (b r) (hab_ih r)
      TendstoInDistribution
        (fun r (k : Fin (d + 2) × 𝒴 → ℕ) ↦ WithLp.toLp 2 fun p : Fin (d + 2) × 𝒴 ↦
          ((k p : ℝ) - (a r p.1 : ℝ) * (b r p.2 : ℝ) / ((∑ x, a r x : ℕ) : ℝ)) /
            Real.sqrt ((∑ x, a r x : ℕ) : ℝ))
        atTop (fun x : EuclideanSpace ℝ (Fin (d + 2) × 𝒴) ↦ x)
        (fun r ↦ tableHypergeomMeasure (a r) (b r))
        (multivariateGaussian 0 (tableHypergeomCov α β)))
    {a : ℕ → Fin (d + 3) → ℕ} {b : ℕ → 𝒴 → ℕ} {α : Fin (d + 3) → ℝ} {β : 𝒴 → ℝ}
    (hab : ∀ r, ∑ i : Fin (d + 3), a r i = ∑ y : 𝒴, b r y)
    (hN_pos : ∀ r, 0 < ∑ i, a r i) (hN'_pos : ∀ r, 0 < ∑ j : Fin (d + 2), a r j.succ)
    (hm_top : Tendsto (fun r ↦ ((∑ i, a r i : ℕ) : ℝ)) atTop atTop)
    (hα_mem : α ∈ openSimplex (Fin (d + 3))) (hβ_mem : β ∈ openSimplex 𝒴)
    (hα : ∀ i, Tendsto (fun r ↦ (a r i : ℝ) / ((∑ x, a r x : ℕ) : ℝ)) atTop (𝓝 (α i)))
    (hβ : ∀ y, Tendsto (fun r ↦ (b r y : ℝ) / ((∑ x, a r x : ℕ) : ℝ)) atTop (𝓝 (β y))) :
    let _ : ∀ r, IsProbabilityMeasure (tableHypergeomMeasure (a r) (b r)) :=
      fun r ↦ isProbabilityMeasure_tableHypergeomMeasure (a r) (b r) (hab r)
    TendstoInDistribution
      (fun r (k : Fin (d + 3) × 𝒴 → ℕ) ↦ WithLp.toLp 2 fun p : Fin (d + 3) × 𝒴 ↦
        ((k p : ℝ) - (a r p.1 : ℝ) * (b r p.2 : ℝ) / ((∑ x, a r x : ℕ) : ℝ)) /
          Real.sqrt ((∑ x, a r x : ℕ) : ℝ))
      atTop
      (fun x : EuclideanSpace ℝ (Fin (d + 3) × 𝒴) ↦ x)
      (fun r ↦ tableHypergeomMeasure (a r) (b r))
      (multivariateGaussian 0 (tableHypergeomCov α β)) := by
  let _ : ∀ r, IsProbabilityMeasure (tableHypergeomMeasure (a r) (b r)) :=
    fun r ↦ isProbabilityMeasure_tableHypergeomMeasure (a r) (b r) (hab r)
  set N : ℕ → ℕ := fun r ↦ ∑ i : Fin (d + 3), a r i
  set aTail : ℕ → Fin (d + 2) → ℕ := fun r j ↦ a r j.succ
  set N' : ℕ → ℕ := fun r ↦ ∑ j : Fin (d + 2), aTail r j
  set P : ℕ → Measure (Fin (d + 3) × 𝒴 → ℕ) := fun r ↦ tableHypergeomMeasure (a r) (b r)
  have hN_split (r : ℕ) : N r = a r 0 + N' r := Fin.sum_univ_succ (a r)
  have ha0_le (r : ℕ) : a r 0 ≤ ∑ y : 𝒴, b r y := by
    rw [← hab r]; change a r 0 ≤ N r; rw [hN_split r]; exact Nat.le_add_right _ _
  have hα' := mem_openSimplex_iff.mp hα_mem
  have h1mα0_pos : 0 < 1 - α 0 := sub_pos.mpr (hα'.1 0).2
  set αTail : Fin (d + 2) → ℝ := fun j ↦ α j.succ / (1 - α 0)
  have hαTail_mem : αTail ∈ openSimplex (Fin (d + 2)) := by
    rw [openSimplex_eq_posSimplex (by simp), mem_posSimplex_iff]
    refine ⟨fun j ↦ div_pos (hα'.1 j.succ).1 h1mα0_pos, ?_⟩
    rw [← Finset.sum_div]
    have hsum : ∑ j : Fin (d + 2), α j.succ = 1 - α 0 := by
      have h := hα'.2; rw [Fin.sum_univ_succ] at h; linarith
    rw [hsum, div_self h1mα0_pos.ne']
  have hN'_ratio : Tendsto (fun r ↦ (N' r : ℝ) / (N r : ℝ)) atTop (𝓝 (1 - α 0)) := by
    have hsub : (fun r ↦ (N' r : ℝ) / (N r : ℝ)) = fun r ↦ 1 - (a r 0 : ℝ) / (N r : ℝ) := by
      ext r
      have hNr : (N r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hN_pos r)).ne'
      have hsp : (N r : ℝ) = (a r 0 : ℝ) + (N' r : ℝ) := by exact_mod_cast hN_split r
      field_simp [hNr]; linarith
    rw [hsub]
    exact tendsto_const_nhds.sub (hα 0)
  have hN'_top : Tendsto (fun r ↦ (N' r : ℝ)) atTop atTop := by
    have heq : (fun r ↦ (N' r : ℝ)) = fun r ↦ ((N' r : ℝ) / (N r : ℝ)) * (N r : ℝ) := by
      ext r
      have hNr : (N r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hN_pos r)).ne'
      field_simp [hNr]
    rw [heq]
    exact Filter.Tendsto.pos_mul_atTop h1mα0_pos hN'_ratio hm_top
  have hαTail_lim (j : Fin (d + 2)) :
      Tendsto (fun r ↦ (aTail r j : ℝ) / (N' r : ℝ)) atTop (𝓝 (αTail j)) := by
    have heq : (fun r ↦ (aTail r j : ℝ) / (N' r : ℝ)) =
        fun r ↦ ((a r j.succ : ℝ) / (N r : ℝ)) / ((N' r : ℝ) / (N r : ℝ)) := by
      ext r
      have hNr : (N r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hN_pos r)).ne'
      dsimp only [aTail]
      field_simp [hNr]
    rw [heq]
    exact (hα j.succ).div hN'_ratio h1mα0_pos.ne'
  set S₁ : Matrix (Fin (d + 2) × 𝒴) (Fin (d + 2) × 𝒴) ℝ := tableHypergeomCov αTail β
  set S₂ : Matrix 𝒴 𝒴 ℝ := (α 0 * (1 - α 0)) • multinomialCenteredCov β
  have hS₁ : S₁.PosSemidef := posSemidef_tableHypergeomCov
    (openSimplex_subset_posSimplex _ hαTail_mem) (openSimplex_subset_posSimplex _ hβ_mem)
  have hS₂ : S₂.PosSemidef := posSemidef_smul_multinomialCenteredCov (hα'.1 0) hβ_mem
  set P' : Measure (EuclideanSpace ℝ (Fin (d + 2) × 𝒴) × EuclideanSpace ℝ 𝒴) :=
    (multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₂)
  set yVal : ℕ → (𝒴 → ℕ) → EuclideanSpace ℝ 𝒴 := fun r k₀ ↦
    WithLp.toLp 2 fun y ↦ ((k₀ y : ℝ) - (a r 0 : ℝ) * (b r y : ℝ) / (N r : ℝ)) /
      Real.sqrt (N r : ℝ)
  set Y_seq : (r : ℕ) → (Fin (d + 3) × 𝒴 → ℕ) → EuclideanSpace ℝ 𝒴 :=
    fun r k ↦ yVal r (fun y ↦ k (0, y))
  set X_seq : (r : ℕ) → (Fin (d + 3) × 𝒴 → ℕ) → EuclideanSpace ℝ (Fin (d + 2) × 𝒴) :=
    fun r k ↦ WithLp.toLp 2 fun q ↦
      ((k (q.1.succ, q.2) : ℝ) -
        (aTail r q.1 : ℝ) * ((b r q.2 - k (0, q.2) : ℕ) : ℝ) / (N' r : ℝ)) /
          Real.sqrt (N' r : ℝ)
  have hyVal_inj (r : ℕ) : Function.Injective (yVal r) := by
    intro k₁ k₂ hk
    ext y
    have hy := congrArg (fun x : EuclideanSpace ℝ 𝒴 ↦ x y) hk
    simp only [yVal] at hy
    have hsq : Real.sqrt (N r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hN_pos r))).ne'
    have hy' : (k₁ y : ℝ) = (k₂ y : ℝ) := by
      have := (div_left_inj₀ hsq).mp hy
      linarith
    exact Nat.cast_injective hy'
  set S : ℕ → Set (EuclideanSpace ℝ 𝒴) :=
    fun r ↦ yVal r '' {k₀ : 𝒴 → ℕ | ∑ y, k₀ y = a r 0 ∧ ∀ y, k₀ y ≤ b r y}
  have hS_count (r : ℕ) : (S r).Countable := (Set.to_countable _).image (yVal r)
  have hS_supp (r : ℕ) : ∀ᵐ k ∂(P r), Y_seq r k ∈ S r := by
    filter_upwards [ae_tableHypergeomMeasure (a r) (b r)] with k hk
    refine ⟨fun y ↦ k (0, y), ⟨hk.1 0, fun y ↦ ?_⟩, rfl⟩
    exact (Finset.single_le_sum (f := fun i : Fin (d + 3) ↦ k (i, y))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)).trans_eq (hk.2 y)
  have hY_conv : TendstoInDistribution Y_seq atTop Prod.snd P P' := by
    have hLaw0 : ∀ r, HasLaw (fun k : Fin (d + 3) × 𝒴 → ℕ ↦ fun y ↦ k (0, y))
        (multivariateHypergeometricMeasure (b r) (a r 0)) (P r) := fun r ↦
      { aemeasurable := (measurable_pi_iff.mpr fun y ↦ measurable_pi_apply (0, y)).aemeasurable
        map_eq := map_row0_tableHypergeomMeasure (a r) (b r) (hab r) }
    have hmult := tendstoInDistribution_of_hasLaw_multivariateHypergeometric hLaw0 ha0_le
      (by simpa [← hab] using hm_top) (hα'.1 0) hβ_mem
      (by simpa [← hab] using hα 0) (fun y ↦ by simpa [← hab] using hβ y)
    have hY_eq (r : ℕ) : Y_seq r = fun k ↦ WithLp.toLp 2 fun y ↦
        ((k (0, y) : ℝ) - ((a r 0 : ℝ) / ((∑ y', b r y' : ℕ) : ℝ)) * (b r y : ℝ)) /
          Real.sqrt ((∑ y', b r y' : ℕ) : ℝ) := by
      ext k y
      simp only [Y_seq, yVal, ← hab r]
      ring
    exact
      { forall_aemeasurable := fun r ↦ by
          rw [hY_eq r]; exact hmult.forall_aemeasurable r
        aemeasurable_limit := measurable_snd.aemeasurable
        tendsto := by
          refine (hmult.tendsto.congr fun r ↦ Subtype.ext ?_).mono_right
            (le_of_eq (congrArg 𝓝 (Subtype.ext ?_)))
          · rw [hY_eq r]
          · simp only [P', Measure.map_snd_prod, measure_univ, one_smul, Measure.map_id']; rfl }
  have hXY_indep : IndepFun (Prod.fst : EuclideanSpace ℝ (Fin (d + 2) × 𝒴) ×
      EuclideanSpace ℝ 𝒴 → EuclideanSpace ℝ (Fin (d + 2) × 𝒴)) Prod.snd P' :=
    ProbabilityTheory.indepFun_prod measurable_id measurable_id
  have hcond : ∀ᵐ y ∂(P'.map Prod.snd), ∀ (ys : ℕ → EuclideanSpace ℝ 𝒴),
      (∀ r, ys r ∈ S r) → (∀ hpos : ∀ r, (P r) (Y_seq r ⁻¹' {ys r}) ≠ 0,
      Tendsto ys atTop (𝓝 y) →
      Tendsto (fun r : ℕ ↦
        (let _ : IsProbabilityMeasure ((P r)[|Y_seq r ← ys r]) :=
          ProbabilityTheory.cond_isProbabilityMeasure (hpos r)
        (((P r)[|Y_seq r ← ys r]).map (X_seq r)).toProbabilityMeasure))
        atTop (𝓝 (P'.map Prod.fst).toProbabilityMeasure)) := by
    refine Filter.Eventually.of_forall fun y ys hys hpos hys_lim ↦ ?_
    choose k₀ hk₀_prop hk₀_eq using hys
    have hpre (r : ℕ) :
        Y_seq r ⁻¹' {ys r} = {k : Fin (d + 3) × 𝒴 → ℕ | (fun y ↦ k (0, y)) = k₀ r} := by
      ext k
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Y_seq, ← hk₀_eq r]
      exact (hyVal_inj r).eq_iff
    have hpos' (r : ℕ) : (P r) {k | (fun y ↦ k (0, y)) = k₀ r} ≠ 0 := by
      rw [← hpre r]; exact hpos r
    set bTail : ℕ → 𝒴 → ℕ := fun r y ↦ b r y - k₀ r y
    have hab_cond (r : ℕ) : ∑ j : Fin (d + 2), aTail r j = ∑ y : 𝒴, bTail r y := by
      have h1 : a r 0 + N' r = ∑ y : 𝒴, b r y := (hN_split r).symm.trans (hab r)
      have h2 : ∑ y : 𝒴, (k₀ r y + bTail r y) = ∑ y : 𝒴, b r y :=
        Finset.sum_congr rfl fun y _ ↦ Nat.add_sub_of_le ((hk₀_prop r).2 y)
      rw [Finset.sum_add_distrib, (hk₀_prop r).1] at h2
      change N' r = ∑ y : 𝒴, bTail r y
      omega
    have hbTail_lim (y' : 𝒴) :
        Tendsto (fun r ↦ (bTail r y' : ℝ) / (N' r : ℝ)) atTop (𝓝 (β y')) := by
      have hrewrite : (fun r ↦ (bTail r y' : ℝ) / (N' r : ℝ)) =
          fun r ↦ (b r y' : ℝ) / (N r : ℝ) -
            (ys r y') / (Real.sqrt (N r : ℝ) * ((N' r : ℝ) / (N r : ℝ))) := by
        ext r
        have hNr_pos : (0 : ℝ) < N r := Nat.cast_pos.mpr (hN_pos r)
        have hN'r_pos : (0 : ℝ) < N' r := Nat.cast_pos.mpr (hN'_pos r)
        have hsqN_ne : Real.sqrt (N r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNr_pos).ne'
        have hN_sp : (N r : ℝ) = (a r 0 : ℝ) + (N' r : ℝ) := by exact_mod_cast hN_split r
        have hk₀_sub : (bTail r y' : ℝ) = (b r y' : ℝ) - (k₀ r y' : ℝ) :=
          Nat.cast_sub ((hk₀_prop r).2 y')
        have hysy : ys r y' =
            ((k₀ r y' : ℝ) - (a r 0 : ℝ) * (b r y' : ℝ) / (N r : ℝ)) / Real.sqrt (N r : ℝ) := by
          rw [← hk₀_eq r]
        rw [hk₀_sub, hysy]
        field_simp [hNr_pos.ne', hN'r_pos.ne', hsqN_ne]
        rw [Real.sq_sqrt hNr_pos.le, hN_sp]
        ring
      rw [hrewrite]
      have hysy_lim : Tendsto (fun r ↦ ys r y') atTop (𝓝 (y y')) :=
        ((PiLp.continuous_apply 2 (fun _ : 𝒴 ↦ ℝ) y').tendsto y).comp hys_lim
      have hdenom : Tendsto (fun r ↦ Real.sqrt (N r : ℝ) * ((N' r : ℝ) / (N r : ℝ)))
          atTop atTop :=
        Filter.Tendsto.atTop_mul_pos h1mα0_pos
          (Real.tendsto_sqrt_atTop.comp hm_top) hN'_ratio
      have herr : Tendsto (fun r ↦ (ys r y') /
          (Real.sqrt (N r : ℝ) * ((N' r : ℝ) / (N r : ℝ)))) atTop (𝓝 0) :=
        hysy_lim.div_atTop hdenom
      simpa [N] using (hβ y').sub herr
    let _ : ∀ r, IsProbabilityMeasure (tableHypergeomMeasure (aTail r) (bTail r)) :=
      fun r ↦ isProbabilityMeasure_tableHypergeomMeasure (aTail r) (bTail r) (hab_cond r)
    have hIH := ih hab_cond hN'_top hαTail_mem hβ_mem hαTail_lim hbTail_lim
    set ZTail : ℕ → (Fin (d + 2) × 𝒴 → ℕ) → EuclideanSpace ℝ (Fin (d + 2) × 𝒴) :=
      fun r l ↦ WithLp.toLp 2 fun q ↦
        ((l q : ℝ) - (aTail r q.1 : ℝ) * (bTail r q.2 : ℝ) / (N' r : ℝ)) /
          Real.sqrt (N' r : ℝ)
    have hmap_eq (r : ℕ) : ((P r)[|Y_seq r ← ys r]).map (X_seq r) =
        (tableHypergeomMeasure (aTail r) (bTail r)).map (ZTail r) := by
      rw [hpre r]
      have hae_k : X_seq r =ᵐ[(P r)[|{k | (fun y ↦ k (0, y)) = k₀ r}]]
          fun k ↦ ZTail r (fun q ↦ k (q.1.succ, q.2)) := by
        have hmem : ∀ᵐ k ∂(P r)[|{k | (fun y ↦ k (0, y)) = k₀ r}],
            k ∈ {k : Fin (d + 3) × 𝒴 → ℕ | (fun y ↦ k (0, y)) = k₀ r} :=
          ProbabilityTheory.ae_cond_mem (by measurability)
        filter_upwards [hmem] with k hk
        change (fun y ↦ k (0, y)) = k₀ r at hk
        ext q
        have hq : k (0, q.2) = k₀ r q.2 := congrFun hk q.2
        simp [X_seq, ZTail, bTail, hq]
      have hZTail_meas : Measurable (ZTail r) :=
        (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun _ ↦ by fun_prop)
      have htail_meas :
          Measurable (fun (k : Fin (d + 3) × 𝒴 → ℕ) (q : Fin (d + 2) × 𝒴) ↦
            k (q.1.succ, q.2)) :=
        measurable_pi_iff.mpr fun q ↦ measurable_pi_apply (q.1.succ, q.2)
      rw [Measure.map_congr hae_k,
        show (fun (k : Fin (d + 3) × 𝒴 → ℕ) ↦ ZTail r fun q ↦ k (q.1.succ, q.2)) =
          ZTail r ∘ (fun k q ↦ k (q.1.succ, q.2)) from rfl,
        ← Measure.map_map hZTail_meas htail_meas,
        map_tail_cond_tableHypergeomMeasure (a r) (b r) (hab r) (k₀ r) (hpos' r)]
      rfl
    refine (hIH.tendsto.congr fun r ↦ Subtype.ext (hmap_eq r).symm).mono_right
      (le_of_eq (congrArg 𝓝
        (Subtype.ext (by simp [P', Measure.map_fst_prod, Measure.map_id', S₁]))))
  have hJoint := tendstoInDistribution_prod_of_discrete_cond
    (fun r ↦ (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ by fun_prop))
    (fun r ↦ (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ by fun_prop))
    measurable_fst measurable_snd hS_count hS_supp hXY_indep hY_conv hcond
  set A : ℕ → Matrix (Fin (d + 3) × 𝒴) ((Fin (d + 2) × 𝒴) ⊕ 𝒴) ℝ := fun r ↦
    stepTableMatrix (Real.sqrt ((N' r : ℝ) / (N r : ℝ))) (fun j ↦ (aTail r j : ℝ) / (N' r : ℝ))
  set A₀ : Matrix (Fin (d + 3) × 𝒴) ((Fin (d + 2) × 𝒴) ⊕ 𝒴) ℝ :=
    stepTableMatrix (Real.sqrt (1 - α 0)) αTail
  have hA_lim (p : Fin (d + 3) × 𝒴) (c : (Fin (d + 2) × 𝒴) ⊕ 𝒴) :
      Tendsto (fun r ↦ A r p c) atTop (𝓝 (A₀ p c)) := by
    rcases p with ⟨i, y₀⟩
    refine Fin.cases ?_ ?_ i
    · cases c <;> simp [A, A₀, stepTableMatrix]
    · intro j
      cases c with
      | inl q =>
        by_cases hjq : j = q.1 ∧ y₀ = q.2
        · simp only [A, A₀, stepTableMatrix, Matrix.of_apply, Fin.cases_succ, Sum.elim_inl,
            hjq, and_self, ↓reduceIte]
          exact (Real.continuous_sqrt.tendsto _).comp hN'_ratio
        · simp [A, A₀, stepTableMatrix, hjq]
      | inr y' =>
        by_cases hy : y₀ = y'
        · simpa [A, A₀, stepTableMatrix, hy] using (hαTail_lim j).neg
        · simp [A, A₀, stepTableMatrix, hy]
  have hSlutsky := hJoint.matrix_toEuclideanLin_of_tendsto_measure_entrywise
    (A := fun r (_ : Fin (d + 3) × 𝒴 → ℕ) ↦ A r) (A₀ := A₀)
    (fun _ ↦ aemeasurable_const)
    (fun p c ε hε ↦ by
      have hev : ∀ᶠ r in atTop, |A r p c - A₀ p c| < ε := by
        simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp (hA_lim p c)) ε hε
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with r hr
      have hemp : {k : Fin (d + 3) × 𝒴 → ℕ | ε ≤ |A r p c - A₀ p c|} = ∅ := by
        ext k; simp [not_le.mpr hr]
      simp [hemp])
  have hZ_meas : ∀ r, AEMeasurable (fun k : Fin (d + 3) × 𝒴 → ℕ ↦
      WithLp.toLp 2 fun p : Fin (d + 3) × 𝒴 ↦
        ((k p : ℝ) - (a r p.1 : ℝ) * (b r p.2 : ℝ) / (N r : ℝ)) / Real.sqrt (N r : ℝ)) (P r) :=
    fun r ↦ ((PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ by fun_prop)).aemeasurable
  have hae_Z : ∀ r, (fun k : Fin (d + 3) × 𝒴 → ℕ ↦ (A r).toEuclideanLin
      ((EuclideanSpace.sumEquivProd (ι := Fin (d + 2) × 𝒴) (κ := 𝒴)).symm
        (X_seq r k, Y_seq r k))) =ᵐ[P r]
      (fun k : Fin (d + 3) × 𝒴 → ℕ ↦ WithLp.toLp 2 fun p : Fin (d + 3) × 𝒴 ↦
        ((k p : ℝ) - (a r p.1 : ℝ) * (b r p.2 : ℝ) / (N r : ℝ)) / Real.sqrt (N r : ℝ)) :=
    fun r ↦ by
      filter_upwards [ae_tableHypergeomMeasure (a r) (b r)] with k hk
      have hk0 : ∀ y : 𝒴, k (0, y) ≤ b r y := fun y ↦
        (Finset.single_le_sum (f := fun i : Fin (d + 3) ↦ k (i, y))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)).trans_eq (hk.2 y)
      exact stepTableMatrix_toEuclideanLin_eq (hN_pos r) (hN'_pos r) hk0
  have hcongr :=
    hSlutsky.congr' hZ_meas (Filter.Eventually.of_forall hae_Z) Filter.EventuallyEq.rfl
  have hlim_map : P'.map (fun p ↦ A₀.toEuclideanLin
      ((EuclideanSpace.sumEquivProd (ι := Fin (d + 2) × 𝒴) (κ := 𝒴)).symm (p.1, p.2))) =
      multivariateGaussian 0 (tableHypergeomCov α β) := by
    have hcomp_map : P'.map (fun p ↦ A₀.toEuclideanLin
        ((EuclideanSpace.sumEquivProd (ι := Fin (d + 2) × 𝒴) (κ := 𝒴)).symm p)) =
        (P'.map (EuclideanSpace.sumEquivProd (ι := Fin (d + 2) × 𝒴) (κ := 𝒴)).symm).map
          (fun x ↦ A₀.toEuclideanLin x + 0) := by
      rw [Measure.map_map (by fun_prop : Measurable fun x ↦ A₀.toEuclideanLin x + 0)
        (EuclideanSpace.sumEquivProd (ι := Fin (d + 2) × 𝒴) (κ := 𝒴)).symm.continuous.measurable]
      congr 1; ext p; simp
    rw [hcomp_map, map_sumEquivProd_symm_prod_multivariateGaussian hS₁ hS₂,
      map_affine_multivariateGaussian 0 (posSemidef_fromBlocks_diag hS₁ hS₂) A₀ 0,
      map_zero, add_zero]
    exact congrArg (multivariateGaussian 0) (stepTableMatrix_cov_eq hα_mem)
  exact
    { forall_aemeasurable := hZ_meas
      aemeasurable_limit := aemeasurable_id
      tendsto := by
        refine (hcongr.tendsto.congr fun _ ↦ Subtype.ext rfl).mono_right
          (le_of_eq (congrArg 𝓝 (Subtype.ext ?_)))
        change Measure.map (fun p ↦ A₀.toEuclideanLin
            ((EuclideanSpace.sumEquivProd (ι := Fin (d + 2) × 𝒴) (κ := 𝒴)).symm
              (p.1, p.2))) P' =
          Measure.map (fun x : EuclideanSpace ℝ (Fin (d + 3) × 𝒴) ↦ x)
            (multivariateGaussian 0 (tableHypergeomCov α β))
        rw [Measure.map_id', hlim_map] }

private theorem tendstoInDistribution_tableHypergeom_fin_add_two :
    ∀ (d : ℕ) {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
      {a : ℕ → Fin (d + 2) → ℕ} {b : ℕ → 𝒴 → ℕ} {α : Fin (d + 2) → ℝ} {β : 𝒴 → ℝ}
      (hab : ∀ r, ∑ i : Fin (d + 2), a r i = ∑ y : 𝒴, b r y),
      Tendsto (fun r ↦ ((∑ i, a r i : ℕ) : ℝ)) atTop atTop →
      α ∈ openSimplex (Fin (d + 2)) → β ∈ openSimplex 𝒴 →
      (∀ i, Tendsto (fun r ↦ (a r i : ℝ) / ((∑ x, a r x : ℕ) : ℝ)) atTop (𝓝 (α i))) →
      (∀ y, Tendsto (fun r ↦ (b r y : ℝ) / ((∑ x, a r x : ℕ) : ℝ)) atTop (𝓝 (β y))) →
      let _ : ∀ r, IsProbabilityMeasure (tableHypergeomMeasure (a r) (b r)) :=
        fun r ↦ isProbabilityMeasure_tableHypergeomMeasure (a r) (b r) (hab r)
      TendstoInDistribution
        (fun r (k : Fin (d + 2) × 𝒴 → ℕ) ↦ WithLp.toLp 2 fun p : Fin (d + 2) × 𝒴 ↦
          ((k p : ℝ) - (a r p.1 : ℝ) * (b r p.2 : ℝ) / ((∑ x, a r x : ℕ) : ℝ)) /
            Real.sqrt ((∑ x, a r x : ℕ) : ℝ))
        atTop
        (fun x : EuclideanSpace ℝ (Fin (d + 2) × 𝒴) ↦ x)
        (fun r ↦ tableHypergeomMeasure (a r) (b r))
        (multivariateGaussian 0 (tableHypergeomCov α β)) := by
  intro d
  induction d with
  | zero =>
    intro 𝒴 _ _ a b α β hab hm_top hα_mem hβ_mem hα hβ
    exact tendstoInDistribution_tableHypergeom_fin2 hab hm_top hα_mem hβ_mem hα hβ
  | succ d ih =>
    intro 𝒴 _ _ a b α β hab hm_top hα_mem hβ_mem hα hβ
    let _ : ∀ r, IsProbabilityMeasure (tableHypergeomMeasure (a r) (b r)) :=
      fun r ↦ isProbabilityMeasure_tableHypergeomMeasure (a r) (b r) (hab r)
    have hev : ∀ᶠ r in atTop,
        0 < ∑ i, a r i ∧ 0 < ∑ j : Fin (d + 2), a r j.succ := by
      have hα0_lt : α 0 < 1 := ((mem_openSimplex_iff.mp hα_mem).1 0).2
      filter_upwards [hm_top.eventually (Filter.eventually_ge_atTop (1 : ℝ)),
        (hα 0).eventually (Iio_mem_nhds hα0_lt)] with r hrN hrα0
      have hNr : 0 < ∑ i, a r i := by
        have : (1 : ℝ) ≤ ((∑ i, a r i : ℕ) : ℝ) := hrN
        exact_mod_cast (by linarith : (0 : ℝ) < ((∑ i, a r i : ℕ) : ℝ))
      have hNr_pos : (0 : ℝ) < ((∑ i, a r i : ℕ) : ℝ) := Nat.cast_pos.mpr hNr
      have ha0_lt : a r 0 < ∑ i, a r i := by
        exact_mod_cast (div_lt_one hNr_pos).mp hrα0
      have hsp : ∑ i, a r i = a r 0 + ∑ j : Fin (d + 2), a r j.succ := Fin.sum_univ_succ (a r)
      exact ⟨hNr, by omega⟩
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hev
    have hR₀' (k : ℕ) := hR₀ (k + R₀) (Nat.le_add_left R₀ k)
    have hshift := tendstoInDistribution_tableHypergeom_fin_succ_of_pos
      (ih := @ih 𝒴 _ _)
      (a := fun k ↦ a (k + R₀)) (b := fun k ↦ b (k + R₀))
      (fun k ↦ hab (k + R₀)) (fun k ↦ (hR₀' k).1) (fun k ↦ (hR₀' k).2)
      ((Filter.tendsto_add_atTop_iff_nat R₀).mpr hm_top) hα_mem hβ_mem
      (fun i ↦ (Filter.tendsto_add_atTop_iff_nat R₀).mpr (hα i))
      (fun y ↦ (Filter.tendsto_add_atTop_iff_nat R₀).mpr (hβ y))
    exact
      { forall_aemeasurable := fun r ↦
          ((PiLp.continuous_toLp 2 _).measurable.comp
            (measurable_pi_iff.mpr fun _ ↦ by fun_prop)).aemeasurable
        aemeasurable_limit := aemeasurable_id
        tendsto := (Filter.tendsto_add_atTop_iff_nat R₀).mp hshift.tendsto }

/-! ### 5. General Contingency-Table Hypergeometric CLT and Variants -/

private theorem two_le_card_of_mem_openSimplex {ι : Type*} [Fintype ι] {β : ι → ℝ}
    (hβ : β ∈ openSimplex ι) : 2 ≤ Fintype.card ι := by
  by_contra hlt
  have hle1 : Fintype.card ι ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    have hsum : ∑ i : ι, β i = 0 := by simp
    linarith [(mem_openSimplex_iff.mp hβ).2]
  · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp h1
    have huniv : (Finset.univ : Finset ι) = {i₀} := by
      ext i; simp [hi₀ i]
    have hsum : ∑ i : ι, β i = β i₀ := by rw [huniv, Finset.sum_singleton]
    linarith [((mem_openSimplex_iff.mp hβ).1 i₀).2, (mem_openSimplex_iff.mp hβ).2]

/-- Centered and $\sqrt{\sum_x a_x}$-scaled contingency-table residual
`((k (x, y) : ℝ) - a x * b y / ∑ x', a x') / √(∑ x', a x')`. -/
def tableHypergeomResidual {𝒳 𝒴 : Type*} [Fintype 𝒳] (a : 𝒳 → ℕ) (b : 𝒴 → ℕ)
    (k : 𝒳 × 𝒴 → ℕ) : EuclideanSpace ℝ (𝒳 × 𝒴) :=
  WithLp.toLp 2 fun p : 𝒳 × 𝒴 ↦
    ((k p : ℝ) - (a p.1 : ℝ) * (b p.2 : ℝ) / ((∑ x, a x : ℕ) : ℝ)) /
      Real.sqrt ((∑ x, a x : ℕ) : ℝ)

/-- Definitional unfolding of `tableHypergeomResidual`. -/
theorem tableHypergeomResidual_def {𝒳 𝒴 : Type*} [Fintype 𝒳] (a : 𝒳 → ℕ) (b : 𝒴 → ℕ)
    (k : 𝒳 × 𝒴 → ℕ) :
    tableHypergeomResidual a b k =
      WithLp.toLp 2 fun p : 𝒳 × 𝒴 ↦
        ((k p : ℝ) - (a p.1 : ℝ) * (b p.2 : ℝ) / ((∑ x, a x : ℕ) : ℝ)) /
          Real.sqrt ((∑ x, a x : ℕ) : ℝ) := by rfl

/-- Coordinate evaluation of `tableHypergeomResidual`. -/
@[simp, grind =]
theorem tableHypergeomResidual_apply {𝒳 𝒴 : Type*} [Fintype 𝒳] (a : 𝒳 → ℕ) (b : 𝒴 → ℕ)
    (k : 𝒳 × 𝒴 → ℕ) (p : 𝒳 × 𝒴) :
    tableHypergeomResidual a b k p =
      ((k p : ℝ) - (a p.1 : ℝ) * (b p.2 : ℝ) / ((∑ x, a x : ℕ) : ℝ)) /
        Real.sqrt ((∑ x, a x : ℕ) : ℝ) := by rfl

/-- **Contingency-table hypergeometric central limit theorem** (`arXiv:2210.01516v2`, Lemma 4):
if `∑ x, a r x = ∑ y, b r y → ∞`, `a r x / ∑ x', a r x' → α x`, and
`b r y / ∑ x', a r x' → β y` with `α ∈ openSimplex 𝒳` and `β ∈ openSimplex 𝒴`, then the centered
and `√(∑ x', a r x')`-scaled contingency tables distributed as `tableHypergeomMeasure (a r) (b r)`
converge in distribution to `multivariateGaussian 0 (tableHypergeomCov α β)`. -/
theorem tendstoInDistribution_tableHypergeom
    {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    {a : ℕ → 𝒳 → ℕ} {b : ℕ → 𝒴 → ℕ} {α : 𝒳 → ℝ} {β : 𝒴 → ℝ}
    (hab : ∀ r, ∑ x, a r x = ∑ y, b r y)
    (hm_top : Tendsto (fun r ↦ ((∑ x, a r x : ℕ) : ℝ)) atTop atTop)
    (hα_mem : α ∈ openSimplex 𝒳)
    (hβ_mem : β ∈ openSimplex 𝒴)
    (hα : ∀ x, Tendsto (fun r ↦ (a r x : ℝ) / ((∑ x', a r x' : ℕ) : ℝ)) atTop (𝓝 (α x)))
    (hβ : ∀ y, Tendsto (fun r ↦ (b r y : ℝ) / ((∑ x', a r x' : ℕ) : ℝ)) atTop (𝓝 (β y))) :
    let _ : ∀ r, IsProbabilityMeasure (tableHypergeomMeasure (a r) (b r)) :=
      fun r ↦ isProbabilityMeasure_tableHypergeomMeasure (a r) (b r) (hab r)
    TendstoInDistribution (fun r ↦ tableHypergeomResidual (a r) (b r)) atTop
      (fun x : EuclideanSpace ℝ (𝒳 × 𝒴) ↦ x) (fun r ↦ tableHypergeomMeasure (a r) (b r))
      (multivariateGaussian 0 (tableHypergeomCov α β)) := by
  let _ : ∀ r, IsProbabilityMeasure (tableHypergeomMeasure (a r) (b r)) :=
    fun r ↦ isProbabilityMeasure_tableHypergeomMeasure (a r) (b r) (hab r)
  have hcard : 2 ≤ Fintype.card 𝒳 := two_le_card_of_mem_openSimplex hα_mem
  set d := Fintype.card 𝒳 - 2
  have hd : Fintype.card 𝒳 = d + 2 := by omega
  let e : 𝒳 ≃ Fin (d + 2) := (Fintype.equivFin 𝒳).trans (finCongr hd)
  set a' : ℕ → Fin (d + 2) → ℕ := fun r j ↦ a r (e.symm j)
  set α' : Fin (d + 2) → ℝ := fun j ↦ α (e.symm j)
  have hsum_a (r : ℕ) : ∑ j : Fin (d + 2), a' r j = ∑ x : 𝒳, a r x :=
    Equiv.sum_comp e.symm (a r)
  have hα'_mem : α' ∈ openSimplex (Fin (d + 2)) :=
    mem_openSimplex_iff.mpr
      ⟨fun j ↦ (mem_openSimplex_iff.mp hα_mem).1 (e.symm j),
        (Equiv.sum_comp e.symm α).trans (mem_openSimplex_iff.mp hα_mem).2⟩
  let _ : ∀ r, IsProbabilityMeasure (tableHypergeomMeasure (a' r) (b r)) :=
    fun r ↦ isProbabilityMeasure_tableHypergeomMeasure (a' r) (b r) ((hsum_a r).trans (hab r))
  have hfin := tendstoInDistribution_tableHypergeom_fin_add_two d
    (a := a') (b := b) (α := α') (β := β)
    (fun r ↦ (hsum_a r).trans (hab r))
    (by simpa only [hsum_a] using hm_top)
    hα'_mem hβ_mem
    (fun j ↦ by simpa only [a', α', hsum_a] using hα (e.symm j))
    (fun y ↦ by simpa only [hsum_a] using hβ y)
  set reidx : EuclideanSpace ℝ (Fin (d + 2) × 𝒴) → EuclideanSpace ℝ (𝒳 × 𝒴) :=
    fun x ↦ WithLp.toLp 2 fun p ↦ x (e p.1, p.2)
  have hreidx_cont : Continuous reidx :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦
      PiLp.continuous_apply 2 (fun _ : Fin (d + 2) × 𝒴 ↦ ℝ) (e p.1, p.2))
  have hcomp := hfin.continuous_comp hreidx_cont
  have hS' : (tableHypergeomCov α' β).PosSemidef :=
    posSemidef_tableHypergeomCov
      (openSimplex_subset_posSimplex _ hα'_mem) (openSimplex_subset_posSimplex _ hβ_mem)
  have hlim_map : (multivariateGaussian 0 (tableHypergeomCov α' β)).map reidx =
      multivariateGaussian 0 (tableHypergeomCov α β) := by
    rw [map_comp_multivariateGaussian 0 hS' (fun p : 𝒳 × 𝒴 ↦ (e p.1, p.2))]
    congr 1
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp [Matrix.submatrix_apply, tableHypergeomCov_apply, α', e.injective.eq_iff]
  set Z : ℕ → (𝒳 × 𝒴 → ℕ) → EuclideanSpace ℝ (𝒳 × 𝒴) :=
    fun r ↦ tableHypergeomResidual (a r) (b r)
  set Z' : ℕ → (Fin (d + 2) × 𝒴 → ℕ) → EuclideanSpace ℝ (Fin (d + 2) × 𝒴) :=
    fun r l ↦ WithLp.toLp 2 fun q : Fin (d + 2) × 𝒴 ↦
      ((l q : ℝ) - (a' r q.1 : ℝ) * (b r q.2 : ℝ) / ((∑ j, a' r j : ℕ) : ℝ)) /
        Real.sqrt ((∑ j, a' r j : ℕ) : ℝ)
  have hZ'_meas (r : ℕ) : Measurable (Z' r) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun _ ↦ by fun_prop)
  have hZ_meas (r : ℕ) : Measurable (Z r) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun _ ↦ by fun_prop)
  have hmap_eq (r : ℕ) : (tableHypergeomMeasure (a r) (b r)).map (Z r) =
      (tableHypergeomMeasure (a' r) (b r)).map (reidx ∘ Z' r) := by
    have he_meas : Measurable (fun (k : 𝒳 × 𝒴 → ℕ) (q : Fin (d + 2) × 𝒴) ↦
        k (e.symm q.1, (Equiv.refl 𝒴).symm q.2)) :=
      measurable_pi_iff.mpr fun q ↦ measurable_pi_apply (e.symm q.1, q.2)
    have hcomp_meas := map_comp_equiv_tableHypergeomMeasure e (Equiv.refl 𝒴) (a r) (b r)
    rw [show a r ∘ ⇑e.symm = a' r from rfl,
      show b r ∘ ⇑(Equiv.refl 𝒴).symm = b r from rfl] at hcomp_meas
    rw [← hcomp_meas, Measure.map_map (hreidx_cont.measurable.comp (hZ'_meas r)) he_meas]
    congr 1
    ext k ⟨x, y⟩
    simp [Z, Z', reidx, a', hsum_a]
  exact
    { forall_aemeasurable := fun r ↦ (hZ_meas r).aemeasurable
      aemeasurable_limit := aemeasurable_id
      tendsto := by
        refine (hcomp.tendsto.congr fun r ↦ Subtype.ext ?_).mono_right
          (le_of_eq (congrArg 𝓝 (Subtype.ext ?_)))
        · exact (hmap_eq r).symm
        · dsimp only
          rw [show reidx ∘ (fun x ↦ x) = reidx from rfl, Measure.map_id', hlim_map] }

/-- **Contingency-table hypergeometric central limit theorem** stated with `α ∈ posSimplex 𝒳`
and `β ∈ posSimplex 𝒴` when `2 ≤ Fintype.card 𝒳` and `2 ≤ Fintype.card 𝒴`. -/
theorem tendstoInDistribution_tableHypergeom_of_mem_posSimplex
    {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    (hcardX : 2 ≤ Fintype.card 𝒳) (hcardY : 2 ≤ Fintype.card 𝒴)
    {a : ℕ → 𝒳 → ℕ} {b : ℕ → 𝒴 → ℕ} {α : 𝒳 → ℝ} {β : 𝒴 → ℝ}
    (hab : ∀ r, ∑ x, a r x = ∑ y, b r y)
    (hm_top : Tendsto (fun r ↦ ((∑ x, a r x : ℕ) : ℝ)) atTop atTop)
    (hα_mem : α ∈ posSimplex 𝒳) (hβ_mem : β ∈ posSimplex 𝒴)
    (hα : ∀ x, Tendsto (fun r ↦ (a r x : ℝ) / ((∑ x', a r x' : ℕ) : ℝ)) atTop (𝓝 (α x)))
    (hβ : ∀ y, Tendsto (fun r ↦ (b r y : ℝ) / ((∑ x', a r x' : ℕ) : ℝ)) atTop (𝓝 (β y))) :
    let _ : ∀ r, IsProbabilityMeasure (tableHypergeomMeasure (a r) (b r)) :=
      fun r ↦ isProbabilityMeasure_tableHypergeomMeasure (a r) (b r) (hab r)
    TendstoInDistribution (fun r ↦ tableHypergeomResidual (a r) (b r)) atTop
      (fun x : EuclideanSpace ℝ (𝒳 × 𝒴) ↦ x) (fun r ↦ tableHypergeomMeasure (a r) (b r))
      (multivariateGaussian 0 (tableHypergeomCov α β)) :=
  tendstoInDistribution_tableHypergeom hab hm_top
    ((openSimplex_eq_posSimplex hcardX).symm ▸ hα_mem)
    ((openSimplex_eq_posSimplex hcardY).symm ▸ hβ_mem) hα hβ

/-- Degenerate contingency-table hypergeometric limit when `Fintype.card 𝒳 ≤ 1` or
`Fintype.card 𝒴 ≤ 1`: the centered residual vanishes almost surely eventually and
`tableHypergeomCov α β = 0`, so the limit is `multivariateGaussian 0 (tableHypergeomCov α β)`,
which equals `Measure.dirac 0`. -/
theorem tendstoInDistribution_tableHypergeom_of_card_le_one
    {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    (hdeg : Fintype.card 𝒳 ≤ 1 ∨ Fintype.card 𝒴 ≤ 1)
    {a : ℕ → 𝒳 → ℕ} {b : ℕ → 𝒴 → ℕ} {α : 𝒳 → ℝ} {β : 𝒴 → ℝ}
    (hab : ∀ r, ∑ x, a r x = ∑ y, b r y)
    (hm_top : Tendsto (fun r ↦ ((∑ x, a r x : ℕ) : ℝ)) atTop atTop)
    (hα_mem : α ∈ posSimplex 𝒳) (hβ_mem : β ∈ posSimplex 𝒴) :
    let _ : ∀ r, IsProbabilityMeasure (tableHypergeomMeasure (a r) (b r)) :=
      fun r ↦ isProbabilityMeasure_tableHypergeomMeasure (a r) (b r) (hab r)
    TendstoInDistribution (fun r ↦ tableHypergeomResidual (a r) (b r)) atTop
      (fun x : EuclideanSpace ℝ (𝒳 × 𝒴) ↦ x) (fun r ↦ tableHypergeomMeasure (a r) (b r))
      (multivariateGaussian 0 (tableHypergeomCov α β)) := by
  let _ : ∀ r, IsProbabilityMeasure (tableHypergeomMeasure (a r) (b r)) :=
    fun r ↦ isProbabilityMeasure_tableHypergeomMeasure (a r) (b r) (hab r)
  have hneX : Nonempty 𝒳 := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h0 : ∑ x : 𝒳, α x = 0 := by simp
    linarith [(mem_posSimplex_iff.mp hα_mem).2]
  have hneY : Nonempty 𝒴 := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h0 : ∑ y : 𝒴, β y = 0 := by simp
    linarith [(mem_posSimplex_iff.mp hβ_mem).2]
  set Z : ℕ → (𝒳 × 𝒴 → ℕ) → EuclideanSpace ℝ (𝒳 × 𝒴) :=
    fun r ↦ tableHypergeomResidual (a r) (b r)
  have hZ_meas (r : ℕ) : AEMeasurable (Z r) (tableHypergeomMeasure (a r) (b r)) :=
    ((PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ by fun_prop)).aemeasurable
  have hcov0 : tableHypergeomCov α β = 0 := by
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp only [tableHypergeomCov_apply, Matrix.zero_apply]
    rcases hdeg with hX | hY
    · have hcardX1 : Fintype.card 𝒳 = 1 := le_antisymm hX Fintype.card_pos
      obtain ⟨x₀, hx₀⟩ := Fintype.card_eq_one_iff.mp hcardX1
      have hαx₀ : α x₀ = 1 := by
        have hsum : ∑ x : 𝒳, α x = α x₀ := by
          rw [show (Finset.univ : Finset 𝒳) = {x₀} from Finset.eq_singleton_iff_unique_mem.mpr
            ⟨Finset.mem_univ _, fun x _ ↦ hx₀ x⟩, Finset.sum_singleton]
        linarith [(mem_posSimplex_iff.mp hα_mem).2]
      rw [hx₀ x₁, hx₀ x₂, hαx₀]
      simp
    · have hcardY1 : Fintype.card 𝒴 = 1 := le_antisymm hY Fintype.card_pos
      obtain ⟨y₀, hy₀⟩ := Fintype.card_eq_one_iff.mp hcardY1
      have hβy₀ : β y₀ = 1 := by
        have hsum : ∑ y : 𝒴, β y = β y₀ := by
          rw [show (Finset.univ : Finset 𝒴) = {y₀} from Finset.eq_singleton_iff_unique_mem.mpr
            ⟨Finset.mem_univ _, fun y _ ↦ hy₀ y⟩, Finset.sum_singleton]
        linarith [(mem_posSimplex_iff.mp hβ_mem).2]
      rw [hy₀ y₁, hy₀ y₂, hβy₀]
      simp
  have hae0 : ∀ᶠ r in atTop,
      (fun _ : 𝒳 × 𝒴 → ℕ ↦ (0 : EuclideanSpace ℝ (𝒳 × 𝒴))) =ᵐ[tableHypergeomMeasure (a r) (b r)]
        Z r := by
    filter_upwards [hm_top.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with r hr
    have hNr_ne : ((∑ x, a r x : ℕ) : ℝ) ≠ 0 := by linarith
    filter_upwards [ae_tableHypergeomMeasure (a r) (b r)] with k hk
    ext ⟨x, y⟩
    simp only [Z, tableHypergeomResidual_apply, PiLp.zero_apply]
    symm
    rcases hdeg with hX | hY
    · have hcardX1 : Fintype.card 𝒳 = 1 := le_antisymm hX Fintype.card_pos
      obtain ⟨x₀, hx₀⟩ := Fintype.card_eq_one_iff.mp hcardX1
      have huniv : (Finset.univ : Finset 𝒳) = {x₀} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun x' _ ↦ hx₀ x'⟩
      have ha_eq : (∑ x' : 𝒳, a r x') = a r x₀ := by rw [huniv, Finset.sum_singleton]
      have hk_eq : k (x₀, y) = b r y := by
        have h := hk.2 y
        rwa [huniv, Finset.sum_singleton] at h
      rw [hx₀ x, ha_eq, hk_eq]
      have ha0_ne : (a r x₀ : ℝ) ≠ 0 := by simpa [ha_eq] using hNr_ne
      field_simp [ha0_ne]
      ring
    · have hcardY1 : Fintype.card 𝒴 = 1 := le_antisymm hY Fintype.card_pos
      obtain ⟨y₀, hy₀⟩ := Fintype.card_eq_one_iff.mp hcardY1
      have huniv : (Finset.univ : Finset 𝒴) = {y₀} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun y' _ ↦ hy₀ y'⟩
      have hb_eq : b r y₀ = ∑ x' : 𝒳, a r x' := by
        have h := (hab r).symm
        rwa [huniv, Finset.sum_singleton] at h
      have hk_eq : k (x, y₀) = a r x := by
        have h := hk.1 x
        rwa [huniv, Finset.sum_singleton] at h
      rw [hy₀ y, hb_eq, hk_eq]
      field_simp [hNr_ne]
      ring
  have hconst : TendstoInDistribution
      (fun _ (_ : 𝒳 × 𝒴 → ℕ) ↦ (0 : EuclideanSpace ℝ (𝒳 × 𝒴))) atTop
      (fun x : EuclideanSpace ℝ (𝒳 × 𝒴) ↦ x)
      (fun r ↦ tableHypergeomMeasure (a r) (b r))
      (Measure.dirac (0 : EuclideanSpace ℝ (𝒳 × 𝒴))) :=
    { forall_aemeasurable := fun _ ↦ aemeasurable_const
      aemeasurable_limit := aemeasurable_id
      tendsto := by
        refine (tendsto_const_nhds
          (x := (Measure.dirac (0 : EuclideanSpace ℝ (𝒳 × 𝒴))).toProbabilityMeasure)).congr'
          (Filter.Eventually.of_forall fun r ↦ Subtype.ext ?_) |>.mono_right
          (le_of_eq (congrArg 𝓝 (Subtype.ext ?_)))
        · change Measure.dirac 0 = (tableHypergeomMeasure (a r) (b r)).map fun _ ↦ 0
          rw [Measure.map_const, measure_univ, one_smul]
        · change Measure.dirac 0 = (Measure.dirac 0).map fun x ↦ x
          exact Measure.map_id'.symm }
  have hres := hconst.congr' hZ_meas hae0 Filter.EventuallyEq.rfl
  exact
    { forall_aemeasurable := hres.forall_aemeasurable
      aemeasurable_limit := aemeasurable_id
      tendsto := hres.tendsto.mono_right (le_of_eq (congrArg 𝓝 (Subtype.ext (by
        change (Measure.dirac 0).map (fun x ↦ x) =
          (multivariateGaussian 0 (tableHypergeomCov α β)).map (fun x ↦ x)
        rw [Measure.map_id', Measure.map_id', hcov0, multivariateGaussian_zero_right])))) }

/-- Unconditional **contingency-table hypergeometric central limit theorem** for `α ∈ posSimplex 𝒳`
and `β ∈ posSimplex 𝒴` on arbitrary finite index types `𝒳` and `𝒴`, unifying the nondegenerate
(`2 ≤ Fintype.card`) and degenerate (`Fintype.card ≤ 1`) regimes. -/
theorem tendstoInDistribution_tableHypergeom_of_mem_posSimplex_uncond
    {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    {a : ℕ → 𝒳 → ℕ} {b : ℕ → 𝒴 → ℕ} {α : 𝒳 → ℝ} {β : 𝒴 → ℝ}
    (hab : ∀ r, ∑ x, a r x = ∑ y, b r y)
    (hm_top : Tendsto (fun r ↦ ((∑ x, a r x : ℕ) : ℝ)) atTop atTop)
    (hα_mem : α ∈ posSimplex 𝒳) (hβ_mem : β ∈ posSimplex 𝒴)
    (hα : ∀ x, Tendsto (fun r ↦ (a r x : ℝ) / ((∑ x', a r x' : ℕ) : ℝ)) atTop (𝓝 (α x)))
    (hβ : ∀ y, Tendsto (fun r ↦ (b r y : ℝ) / ((∑ x', a r x' : ℕ) : ℝ)) atTop (𝓝 (β y))) :
    let _ : ∀ r, IsProbabilityMeasure (tableHypergeomMeasure (a r) (b r)) :=
      fun r ↦ isProbabilityMeasure_tableHypergeomMeasure (a r) (b r) (hab r)
    TendstoInDistribution (fun r ↦ tableHypergeomResidual (a r) (b r)) atTop
      (fun x : EuclideanSpace ℝ (𝒳 × 𝒴) ↦ x) (fun r ↦ tableHypergeomMeasure (a r) (b r))
      (multivariateGaussian 0 (tableHypergeomCov α β)) := by
  by_cases hcard : 2 ≤ Fintype.card 𝒳 ∧ 2 ≤ Fintype.card 𝒴
  · exact tendstoInDistribution_tableHypergeom_of_mem_posSimplex
      hcard.1 hcard.2 hab hm_top hα_mem hβ_mem hα hβ
  · have hdeg : Fintype.card 𝒳 ≤ 1 ∨ Fintype.card 𝒴 ≤ 1 := by omega
    exact tendstoInDistribution_tableHypergeom_of_card_le_one hdeg hab hm_top hα_mem hβ_mem

/-- `ProbabilityMeasure (EuclideanSpace ℝ (𝒳 × 𝒴))` weak-convergence formulation of the
contingency-table hypergeometric central limit theorem. -/
theorem tendsto_probabilityMeasure_map_tableHypergeom
    {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    {a : ℕ → 𝒳 → ℕ} {b : ℕ → 𝒴 → ℕ} {α : 𝒳 → ℝ} {β : 𝒴 → ℝ}
    (hab : ∀ r, ∑ x, a r x = ∑ y, b r y)
    (hm_top : Tendsto (fun r ↦ ((∑ x, a r x : ℕ) : ℝ)) atTop atTop)
    (hα_mem : α ∈ openSimplex 𝒳) (hβ_mem : β ∈ openSimplex 𝒴)
    (hα : ∀ x, Tendsto (fun r ↦ (a r x : ℝ) / ((∑ x', a r x' : ℕ) : ℝ)) atTop (𝓝 (α x)))
    (hβ : ∀ y, Tendsto (fun r ↦ (b r y : ℝ) / ((∑ x', a r x' : ℕ) : ℝ)) atTop (𝓝 (β y))) :
    let _ : ∀ r, IsProbabilityMeasure (tableHypergeomMeasure (a r) (b r)) :=
      fun r ↦ isProbabilityMeasure_tableHypergeomMeasure (a r) (b r) (hab r)
    let _ : ∀ r, IsProbabilityMeasure
        ((tableHypergeomMeasure (a r) (b r)).map
          (fun k : 𝒳 × 𝒴 → ℕ ↦ WithLp.toLp 2 fun p : 𝒳 × 𝒴 ↦
            ((k p : ℝ) - (a r p.1 : ℝ) * (b r p.2 : ℝ) / ((∑ x, a r x : ℕ) : ℝ)) /
              Real.sqrt ((∑ x, a r x : ℕ) : ℝ))) :=
      fun r ↦ (Measure.isProbabilityMeasure_map_iff
        ((PiLp.continuous_toLp 2 _).measurable.comp
          (measurable_pi_iff.mpr fun _ ↦ by fun_prop)).aemeasurable).mpr
        (isProbabilityMeasure_tableHypergeomMeasure (a r) (b r) (hab r))
    Tendsto
      (fun r ↦ ((tableHypergeomMeasure (a r) (b r)).map
        (fun k : 𝒳 × 𝒴 → ℕ ↦ WithLp.toLp 2 fun p : 𝒳 × 𝒴 ↦
          ((k p : ℝ) - (a r p.1 : ℝ) * (b r p.2 : ℝ) / ((∑ x, a r x : ℕ) : ℝ)) /
            Real.sqrt ((∑ x, a r x : ℕ) : ℝ))).toProbabilityMeasure)
      atTop
      (𝓝 (multivariateGaussian 0 (tableHypergeomCov α β)).toProbabilityMeasure) := by
  let _ : ∀ r, IsProbabilityMeasure (tableHypergeomMeasure (a r) (b r)) :=
    fun r ↦ isProbabilityMeasure_tableHypergeomMeasure (a r) (b r) (hab r)
  have h := (tendstoInDistribution_tableHypergeom hab hm_top hα_mem hβ_mem hα hβ).tendsto
  refine (h.congr fun _ ↦ Subtype.ext rfl).mono_right
    (le_of_eq (congrArg 𝓝 (Subtype.ext ?_)))
  exact Measure.map_id'

/-- `HasLaw` formulation of the contingency-table hypergeometric central limit theorem for random
tables `X r` distributed as `tableHypergeomMeasure (a r) (b r)` with `α ∈ openSimplex 𝒳` and
`β ∈ openSimplex 𝒴`. -/
theorem tendstoInDistribution_of_hasLaw_tableHypergeom
    {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    {Ω : ℕ → Type*} {mΩ : ∀ r, MeasurableSpace (Ω r)}
    {P : (r : ℕ) → Measure (Ω r)} [∀ r, IsProbabilityMeasure (P r)]
    {X : (r : ℕ) → Ω r → 𝒳 × 𝒴 → ℕ}
    {a : ℕ → 𝒳 → ℕ} {b : ℕ → 𝒴 → ℕ} {α : 𝒳 → ℝ} {β : 𝒴 → ℝ}
    (hX : ∀ r, HasLaw (X r) (tableHypergeomMeasure (a r) (b r)) (P r))
    (hab : ∀ r, ∑ x, a r x = ∑ y, b r y)
    (hm_top : Tendsto (fun r ↦ ((∑ x, a r x : ℕ) : ℝ)) atTop atTop)
    (hα_mem : α ∈ openSimplex 𝒳) (hβ_mem : β ∈ openSimplex 𝒴)
    (hα : ∀ x, Tendsto (fun r ↦ (a r x : ℝ) / ((∑ x', a r x' : ℕ) : ℝ)) atTop (𝓝 (α x)))
    (hβ : ∀ y, Tendsto (fun r ↦ (b r y : ℝ) / ((∑ x', a r x' : ℕ) : ℝ)) atTop (𝓝 (β y))) :
    TendstoInDistribution
      (fun r ω ↦ WithLp.toLp 2 fun p : 𝒳 × 𝒴 ↦
        ((X r ω p : ℝ) - (a r p.1 : ℝ) * (b r p.2 : ℝ) / ((∑ x, a r x : ℕ) : ℝ)) /
          Real.sqrt ((∑ x, a r x : ℕ) : ℝ))
      atTop
      (fun x : EuclideanSpace ℝ (𝒳 × 𝒴) ↦ x)
      P
      (multivariateGaussian 0 (tableHypergeomCov α β)) := by
  let _ : ∀ r, IsProbabilityMeasure (tableHypergeomMeasure (a r) (b r)) :=
    fun r ↦ isProbabilityMeasure_tableHypergeomMeasure (a r) (b r) (hab r)
  set Z : ℕ → (𝒳 × 𝒴 → ℕ) → EuclideanSpace ℝ (𝒳 × 𝒴) :=
    fun r k ↦ WithLp.toLp 2 fun p : 𝒳 × 𝒴 ↦
      ((k p : ℝ) - (a r p.1 : ℝ) * (b r p.2 : ℝ) / ((∑ x, a r x : ℕ) : ℝ)) /
        Real.sqrt ((∑ x, a r x : ℕ) : ℝ)
  have hZ_meas (r : ℕ) : Measurable (Z r) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun _ ↦ by fun_prop)
  have hbase := tendstoInDistribution_tableHypergeom hab hm_top hα_mem hβ_mem hα hβ
  exact
    { forall_aemeasurable := fun r ↦ (hZ_meas r).comp_aemeasurable (hX r).aemeasurable
      aemeasurable_limit := aemeasurable_id
      tendsto := by
        refine (hbase.tendsto.congr fun r ↦ Subtype.ext ?_).mono_right
          (le_of_eq (congrArg 𝓝 (Subtype.ext rfl)))
        change (tableHypergeomMeasure (a r) (b r)).map (Z r) = (P r).map (fun ω ↦ Z r (X r ω))
        rw [← (hX r).map_eq,
          AEMeasurable.map_map_of_aemeasurable (hZ_meas r).aemeasurable (hX r).aemeasurable]
        rfl }

/-- `HasLaw` formulation of the contingency-table hypergeometric central limit theorem stated with
`α ∈ posSimplex 𝒳` and `β ∈ posSimplex 𝒴` when `2 ≤ Fintype.card 𝒳` and
`2 ≤ Fintype.card 𝒴`. -/
theorem tendstoInDistribution_of_hasLaw_tableHypergeom_of_mem_posSimplex
    {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    (hcardX : 2 ≤ Fintype.card 𝒳) (hcardY : 2 ≤ Fintype.card 𝒴)
    {Ω : ℕ → Type*} {mΩ : ∀ r, MeasurableSpace (Ω r)}
    {P : (r : ℕ) → Measure (Ω r)} [∀ r, IsProbabilityMeasure (P r)]
    {X : (r : ℕ) → Ω r → 𝒳 × 𝒴 → ℕ}
    {a : ℕ → 𝒳 → ℕ} {b : ℕ → 𝒴 → ℕ} {α : 𝒳 → ℝ} {β : 𝒴 → ℝ}
    (hX : ∀ r, HasLaw (X r) (tableHypergeomMeasure (a r) (b r)) (P r))
    (hab : ∀ r, ∑ x, a r x = ∑ y, b r y)
    (hm_top : Tendsto (fun r ↦ ((∑ x, a r x : ℕ) : ℝ)) atTop atTop)
    (hα_mem : α ∈ posSimplex 𝒳) (hβ_mem : β ∈ posSimplex 𝒴)
    (hα : ∀ x, Tendsto (fun r ↦ (a r x : ℝ) / ((∑ x', a r x' : ℕ) : ℝ)) atTop (𝓝 (α x)))
    (hβ : ∀ y, Tendsto (fun r ↦ (b r y : ℝ) / ((∑ x', a r x' : ℕ) : ℝ)) atTop (𝓝 (β y))) :
    TendstoInDistribution
      (fun r ω ↦ WithLp.toLp 2 fun p : 𝒳 × 𝒴 ↦
        ((X r ω p : ℝ) - (a r p.1 : ℝ) * (b r p.2 : ℝ) / ((∑ x, a r x : ℕ) : ℝ)) /
          Real.sqrt ((∑ x, a r x : ℕ) : ℝ))
      atTop
      (fun x : EuclideanSpace ℝ (𝒳 × 𝒴) ↦ x)
      P
      (multivariateGaussian 0 (tableHypergeomCov α β)) :=
  tendstoInDistribution_of_hasLaw_tableHypergeom hX hab hm_top
    ((openSimplex_eq_posSimplex hcardX).symm ▸ hα_mem)
    ((openSimplex_eq_posSimplex hcardY).symm ▸ hβ_mem) hα hβ

/-- Unconditional `HasLaw` formulation of the contingency-table hypergeometric central limit theorem
for `α ∈ posSimplex 𝒳` and `β ∈ posSimplex 𝒴` on arbitrary finite index types `𝒳` and `𝒴`. -/
theorem tendstoInDistribution_of_hasLaw_tableHypergeom_of_mem_posSimplex_uncond
    {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    {Ω : ℕ → Type*} {mΩ : ∀ r, MeasurableSpace (Ω r)}
    {P : (r : ℕ) → Measure (Ω r)} [∀ r, IsProbabilityMeasure (P r)]
    {X : (r : ℕ) → Ω r → 𝒳 × 𝒴 → ℕ}
    {a : ℕ → 𝒳 → ℕ} {b : ℕ → 𝒴 → ℕ} {α : 𝒳 → ℝ} {β : 𝒴 → ℝ}
    (hX : ∀ r, HasLaw (X r) (tableHypergeomMeasure (a r) (b r)) (P r))
    (hab : ∀ r, ∑ x, a r x = ∑ y, b r y)
    (hm_top : Tendsto (fun r ↦ ((∑ x, a r x : ℕ) : ℝ)) atTop atTop)
    (hα_mem : α ∈ posSimplex 𝒳) (hβ_mem : β ∈ posSimplex 𝒴)
    (hα : ∀ x, Tendsto (fun r ↦ (a r x : ℝ) / ((∑ x', a r x' : ℕ) : ℝ)) atTop (𝓝 (α x)))
    (hβ : ∀ y, Tendsto (fun r ↦ (b r y : ℝ) / ((∑ x', a r x' : ℕ) : ℝ)) atTop (𝓝 (β y))) :
    TendstoInDistribution
      (fun r ω ↦ WithLp.toLp 2 fun p : 𝒳 × 𝒴 ↦
        ((X r ω p : ℝ) - (a r p.1 : ℝ) * (b r p.2 : ℝ) / ((∑ x, a r x : ℕ) : ℝ)) /
          Real.sqrt ((∑ x, a r x : ℕ) : ℝ))
      atTop
      (fun x : EuclideanSpace ℝ (𝒳 × 𝒴) ↦ x)
      P
      (multivariateGaussian 0 (tableHypergeomCov α β)) := by
  let _ : ∀ r, IsProbabilityMeasure (tableHypergeomMeasure (a r) (b r)) :=
    fun r ↦ isProbabilityMeasure_tableHypergeomMeasure (a r) (b r) (hab r)
  set Z : ℕ → (𝒳 × 𝒴 → ℕ) → EuclideanSpace ℝ (𝒳 × 𝒴) :=
    fun r k ↦ WithLp.toLp 2 fun p : 𝒳 × 𝒴 ↦
      ((k p : ℝ) - (a r p.1 : ℝ) * (b r p.2 : ℝ) / ((∑ x, a r x : ℕ) : ℝ)) /
        Real.sqrt ((∑ x, a r x : ℕ) : ℝ)
  have hZ_meas (r : ℕ) : Measurable (Z r) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun _ ↦ by fun_prop)
  have hbase :=
    tendstoInDistribution_tableHypergeom_of_mem_posSimplex_uncond hab hm_top hα_mem hβ_mem hα hβ
  exact
    { forall_aemeasurable := fun r ↦ (hZ_meas r).comp_aemeasurable (hX r).aemeasurable
      aemeasurable_limit := aemeasurable_id
      tendsto := by
        refine (hbase.tendsto.congr fun r ↦ Subtype.ext ?_).mono_right
          (le_of_eq (congrArg 𝓝 (Subtype.ext rfl)))
        change (tableHypergeomMeasure (a r) (b r)).map (Z r) = (P r).map (fun ω ↦ Z r (X r ω))
        rw [← (hX r).map_eq,
          AEMeasurable.map_map_of_aemeasurable (hZ_meas r).aemeasurable (hX r).aemeasurable]
        rfl }

end Papers.arxiv_2210_01516
