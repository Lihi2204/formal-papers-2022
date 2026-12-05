module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Xie, Yongpeng Wu, Jianping An,
   Junyuan Gao, Wenjun Zhang, Chengwen Xing, Kai-Kit Wong, Chengshan Xiao, "Massive Unsourced
   Random Access: Exploiting Angular Domain Sparsity", arXiv:2202.08096 (v1),
   https://arxiv.org/abs/2202.08096. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GraphicalModel.BeliefPropagation
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Bayesian MRF and Bernoulli–Laplace GAMP Denoiser

Formalization of the Bayesian Markov random field (MRF) prior, factor-graph model, MRF
sum-product updates, Gaussian–Laplace square completion, truncated Gaussian moments, exact
Bernoulli–Laplace posterior probability measure, scalar GAMP updates, complex reconstruction,
and active support thresholding for massive unsourced random access in angular domain channels.

## Main declarations

- `upaGridGraph`, `spin`, `isingNodePotential`, `isingPairPotential`, `pairwiseWeight_ising_eq`,
  `isingJointWeight_eq`: 4-neighbor UPA grid graph and Ising prior weight identity.
- `obsFactor`, `condPriorMeasure`, `condPriorFactor`, `jointPosteriorWeight`,
  `jointPosteriorWeight_eq`, `jointPosteriorWeight_mul_eq`,
  `table1_obsLikelihood_ratio_ne_map_eq15`: Gaussian observation and conditional prior factors,
  joint posterior factorization, and observation-exponent discrepancy witness.
- `rHatMinus`, `rHatPlus`, `ixMinus`, `ixPlus`, `varpi`, `laplace_mul_gaussian_eq_neg`,
  `laplace_mul_gaussian_eq_pos`, `integral_laplacePDFReal_mul_gaussianPDFReal`, `varpi_mem_Ioo`:
  Gaussian–Laplace square completion and MRF input probability.
- `MRFDir`, `activeDirs`, `card_activeDirs_eq_degree`, `kappaUpdateOn`, `kappaUpdate`,
  `rhoUpdateOn`, `rhoUpdate`, `kappaUpdateOn_eq_sumProductRatio`, `kappaUpdateOn_mem_Ioo`,
  `rhoUpdateOn_mem_Ioo`: boundary-aware and interior MRF sum-product updates.
- `integral_Iic_zero_mul_gaussianPDFReal`, `integral_Ioi_zero_mul_gaussianPDFReal`,
  `integral_Iic_zero_sq_mul_gaussianPDFReal`, `integral_Ioi_zero_sq_mul_gaussianPDFReal`:
  truncated Gaussian first and second moments.
- `normConstIx`, `varpi_eq_div_normConstIx_half`, `bernoulliLaplacePosterior`,
  `isProbabilityMeasure_bernoulliLaplacePosterior`, `postMean`, `postSecondMoment`, `postVar`,
  `integral_id_bernoulliLaplacePosterior`, `integral_sq_bernoulliLaplacePosterior`,
  `variance_id_bernoulliLaplacePosterior`, `postVar_nonneg`: exact Bernoulli–Laplace
  posterior probability measure and closed-form moments.
- `GampStepOutput`, `gampScalarStep`, `gampMuS_eq`, `gampSHat_eq`, `gampScalarStep_pos`,
  `reconstructComplexMatrix`, `activeSupport`, `twoByTwo_bayesianMRF_witness`: GAMP linear
  updates, positivity, complex reconstruction, support thresholding, and 2×2 witness.

## Source correspondence

From `arXiv:2202.08096v1` (`text.tex`):
- Section IV.B, eq. (14) (`\eqref{Ising}`): `upaGridGraph`, `isingNodePotential`,
  `isingPairPotential`, `isingJointWeight_eq`.
- Section IV.B, Table 1 and eq. (15) (`\eqref{map}`): `obsFactor`,
  `condPriorMeasure`, `condPriorFactor`, `jointPosteriorWeight`, `jointPosteriorWeight_eq`,
  `jointPosteriorWeight_mul_eq`.
- Section IV.C and Appendix B, eqs. (17)–(19) (`\eqref{pi}`), eq. (55) (`\eqref{pii}`), and
  eqs. (58)–(60) (`\eqref{Ip}`, `\eqref{Im}`, `\eqref{Ir}`): `rHatMinus`, `rHatPlus`, `ixMinus`,
  `ixPlus`, `varpi`, `laplace_mul_gaussian_eq_neg`, `laplace_mul_gaussian_eq_pos`,
  `integral_laplacePDFReal_mul_gaussianPDFReal_*`, `varpi_mem_Ioo`.
- Section IV.C and Appendix B, eqs. (20)–(21), (23)–(24) (`\eqref{MRFmp}`, `\eqref{kappa}`,
  `\eqref{rho}`), and eqs. (61)–(71): `MRFDir`, `activeDirs`, `kappaUpdateOn`, `kappaUpdate`,
  `rhoUpdateOn`, `rhoUpdate`, `*_mem_Ioo`, `activeDirs_corner_zero_zero`,
  `activeDirs_edge_one_zero`.
- Section IV.C and Appendix B, eqs. (26)–(29) (`\eqref{marg}`, `\eqref{xhat}`, `\eqref{xvar}`,
  `\eqref{Ix}`) and eqs. (72)–(73) (`\eqref{57}`, `\eqref{58}`): truncated moment lemmas,
  `normConstIx`, `varpi_eq_div_normConstIx_half`, `bernoulliLaplacePosterior`, `postMean`,
  `postSecondMoment`, `postVar`.
- Algorithm 1 lines 4–11 and eqs. (30)–(31) (`\eqref{L}`): `gampScalarStep`, `gampMuS_eq`,
  `gampSHat_eq`, `gampScalarStep_pos`, `reconstructComplexMatrix`, `activeSupport`.

## Formalization Notes

1. **Erratum #3** (`arXiv:2202.08096v1`, Section IV.B, eq. (15), `\eqref{map}`): writes the
   observation likelihood factor as $\exp(-\|\mathbf{Y} - \mathbf{Z}\|_2^2 / \sigma^2)$,
   omitting the factor $1/2$ in the exponent relative to Table 1 (`f_{lm} = \mathcal{N}(y_{lm};
   z_{lm}, \sigma^2)`) and the EM noise-variance derivation in eqs. (34), (36)–(38); the product
   of the Table 1 observation factors is proportional to $\exp(-\|\mathbf{Y} - \mathbf{Z}\|_F^2 /
   (2\sigma^2))$ (`jointPosteriorWeight_eq` and `table1_obsLikelihood_ratio_ne_map_eq15`).
2. **Appendix B intermediate-display notes** (`arXiv:2202.08096v1`): the intermediate
   square-completion display (56) for $x < 0$ writes $[x^2 - (\widehat{r} + \lambda\mu^r)]^2$
   instead of $[x - (\widehat{r} + \lambda\mu^r)]^2$, and the intermediate moment display (72)
   (`\eqref{57}`) omits the factor $\rho$ in its first two lines before restoring it in the final
   line and `\eqref{xhat}`.
-/

@[expose] public section

namespace Papers.arxiv_2202_08096

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology Matrix.Norms.Frobenius

/-! ### 1. UPA Grid Graph, Ising MRF Prior, and Table 1 Posterior Factorization -/

section GridAndIsing

/-- 4-neighbor uniform planar array (UPA) grid graph on `Fin M_v × Fin M_h`: two antenna grid
positions are adjacent if and only if their Manhattan distance equals `1`. -/
def upaGridGraph (M_v M_h : ℕ) : SimpleGraph (Fin M_v × Fin M_h) where
  Adj u v := |(u.1 : ℤ) - (v.1 : ℤ)| + |(u.2 : ℤ) - (v.2 : ℤ)| = 1
  symm := ⟨fun u v h ↦ by
    rw [abs_sub_comm (u.1 : ℤ) (v.1 : ℤ), abs_sub_comm (u.2 : ℤ) (v.2 : ℤ)] at h
    exact h⟩
  loopless := ⟨fun u h ↦ by simp at h⟩

/-- Definitional equality for `upaGridGraph`. -/
lemma upaGridGraph_def (M_v M_h : ℕ) (u v : Fin M_v × Fin M_h) :
    (upaGridGraph M_v M_h).Adj u v =
      (|(u.1 : ℤ) - (v.1 : ℤ)| + |(u.2 : ℤ) - (v.2 : ℤ)| = 1) := rfl

/-- Adjacency characterization for `upaGridGraph`. -/
@[simp, grind =]
lemma upaGridGraph_adj (M_v M_h : ℕ) (u v : Fin M_v × Fin M_h) :
    (upaGridGraph M_v M_h).Adj u v ↔
      |(u.1 : ℤ) - (v.1 : ℤ)| + |(u.2 : ℤ) - (v.2 : ℤ)| = 1 := Iff.rfl

/-- Decidable adjacency instance for `upaGridGraph`. -/
instance instDecidableRelUpaGridGraphAdj (M_v M_h : ℕ) :
    DecidableRel (upaGridGraph M_v M_h).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (|(u.1 : ℤ) - (v.1 : ℤ)| + |(u.2 : ℤ) - (v.2 : ℤ)| = 1))

/-- Ising spin encoding mapping `true` to `+1` and `false` to `-1`. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

/-- Spin value of `true` is `1`. -/
@[simp] lemma spin_true : spin true = 1 := rfl

/-- Spin value of `false` is `-1`. -/
@[simp] lemma spin_false : spin false = -1 := rfl

/-- Every Ising spin squares to `1`. -/
@[simp] lemma spin_sq (b : Bool) : spin b ^ 2 = 1 := by cases b <;> norm_num

/-- Node potential `exp (-α * spin a)` of the Ising support prior. -/
noncomputable def isingNodePotential (α : ℝ) (a : Bool) : ℝ := Real.exp (-α * spin a)

/-- Definitional equality for `isingNodePotential`. -/
lemma isingNodePotential_def (α : ℝ) (a : Bool) :
    isingNodePotential α a = Real.exp (-α * spin a) := rfl

/-- Node potentials of the Ising prior are strictly positive. -/
lemma isingNodePotential_pos (α : ℝ) (a : Bool) : 0 < isingNodePotential α a := Real.exp_pos _

/-- Symmetric pairwise edge potential `exp (β * spin a * spin b)` of the Ising support prior. -/
noncomputable def isingPairPotential {V : Type*} (β : ℝ) (_ _ : V) (a b : Bool) : ℝ :=
  Real.exp (β * spin a * spin b)

/-- Definitional equality for `isingPairPotential`. -/
lemma isingPairPotential_def {V : Type*} (β : ℝ) (u v : V) (a b : Bool) :
    isingPairPotential β u v a b = Real.exp (β * spin a * spin b) := rfl

/-- Pairwise potentials of the Ising prior are strictly positive. -/
lemma isingPairPotential_pos {V : Type*} (β : ℝ) (u v : V) (a b : Bool) :
    0 < isingPairPotential β u v a b := Real.exp_pos _

/-- The Ising pairwise potential satisfies `IsSymmPairPotential`. -/
lemma isSymmPairPotential_isingPairPotential {V : Type*} (β : ℝ) :
    IsSymmPairPotential (isingPairPotential (V := V) β) := fun _ _ a b ↦ by
  simp only [isingPairPotential]; ring_nf

private lemma sum_neighborFinset_eq_two_mul_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → V → ℝ) (hg : ∀ u v, g u v = g v u) :
    ∑ m : V, ∑ k ∈ G.neighborFinset m, g m k =
      2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨g, hg⟩ e := by
  classical
  let S : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2
  have hS : ∑ m : V, ∑ k ∈ G.neighborFinset m, g m k = ∑ p ∈ S, g p.1 p.2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext k; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl
  have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := G.edgeFinset)
    (g := fun p : V × V ↦ s(p.1, p.2))
    (fun p hp ↦ G.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2) (fun p ↦ g p.1 p.2)
  rw [hS, ← hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    have hset : S.filter (fun p : V × V ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext p
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Sym2.eq_iff, Prod.ext_iff]
      exact ⟨by rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> tauto,
        by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [⟨hadj, Or.inl ⟨rfl, rfl⟩⟩,
          ⟨hadj.symm, Or.inr ⟨rfl, rfl⟩⟩]⟩
    rw [hset, Finset.sum_pair (fun h ↦ G.ne_of_adj hadj (congrArg Prod.fst h)), Sym2.lift_mk,
      hg v u]
    ring

/-- General Ising graphical weight identity on any finite simple graph `G`. -/
theorem pairwiseWeight_ising_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α β : ℝ) (b : V → Bool) :
    pairwiseWeight G (fun _ ↦ isingNodePotential α) (isingPairPotential β)
        (isSymmPairPotential_isingPairPotential β) b =
      Real.exp (∑ m : V,
        ((1 / 2 : ℝ) * ∑ k ∈ G.neighborFinset m, β * spin (b k) - α) * spin (b m)) := by
  classical
  let g : V → V → ℝ := fun u v ↦ β * spin (b u) * spin (b v)
  have hg : ∀ u v, g u v = g v u := fun u v ↦ by dsimp only [g]; ring
  rw [pairwiseWeight_def]
  have hnode : (∏ v : V, isingNodePotential α (b v)) = Real.exp (∑ v : V, -α * spin (b v)) := by
    simp only [isingNodePotential, Real.exp_sum]
  have hedge : (∏ e ∈ G.edgeFinset,
      edgePotential (isingPairPotential β) (isSymmPairPotential_isingPairPotential β) b e) =
      Real.exp (∑ e ∈ G.edgeFinset, Sym2.lift ⟨g, hg⟩ e) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v =>
      simp only [edgePotential_mk, isingPairPotential, Sym2.lift_mk, g]
  rw [hnode, hedge, ← Real.exp_add]
  congr 1
  have hsum := sum_neighborFinset_eq_two_mul_edgeFinset G g hg
  have hsplit : ∑ m : V,
      ((1 / 2 : ℝ) * ∑ k ∈ G.neighborFinset m, β * spin (b k) - α) * spin (b m) =
      (1 / 2 : ℝ) * (∑ m : V, ∑ k ∈ G.neighborFinset m, g m k) + ∑ m : V, -α * spin (b m) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [g]; ring
    · exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsplit, hsum]; ring

/-- UPA 2D grid specialization of the Ising prior weight identity. -/
theorem isingJointWeight_eq (M_v M_h : ℕ) (α β : ℝ) (b : Fin M_v × Fin M_h → Bool) :
    pairwiseWeight (upaGridGraph M_v M_h) (fun _ ↦ isingNodePotential α)
        (isingPairPotential β) (isSymmPairPotential_isingPairPotential β) b =
      Real.exp (∑ m : Fin M_v × Fin M_h,
        ((1 / 2 : ℝ) * ∑ k ∈ (upaGridGraph M_v M_h).neighborFinset m, β * spin (b k) - α) *
          spin (b m)) :=
  pairwiseWeight_ising_eq (upaGridGraph M_v M_h) α β b

/-- Gaussian observation factor `f_{lm}(y, z) = N(y; z, σ²)`. -/
noncomputable def obsFactor (σ y z : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(y - z) ^ 2 / (2 * σ ^ 2))

/-- Definitional equality for `obsFactor`. -/
lemma obsFactor_def (σ y z : ℝ) :
    obsFactor σ y z =
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(y - z) ^ 2 / (2 * σ ^ 2)) := rfl

/-- `obsFactor σ y z` equals `gaussianPDFReal z ⟨σ ^ 2, sq_nonneg σ⟩ y`. -/
lemma obsFactor_eq_gaussianPDFReal (σ y z : ℝ) :
    obsFactor σ y z = gaussianPDFReal z ⟨σ ^ 2, sq_nonneg σ⟩ y := rfl

/-- Positivity of `obsFactor` for nonzero noise standard deviation `σ ≠ 0`. -/
lemma obsFactor_pos {σ : ℝ} (hσ : σ ≠ 0) (y z : ℝ) : 0 < obsFactor σ y z := by
  rw [obsFactor]; positivity

/-- Conditional prior law `p(x | b)` given binary support indicator `b`: Laplace with rate
`lam` when `b = true`, and Dirac mass at `0` when `b = false`. -/
noncomputable def condPriorMeasure (lam : ℝ) (b : Bool) : Measure ℝ :=
  if b then TauCeti.Probability.laplaceMeasure 0 lam⁻¹ else Measure.dirac 0

/-- Active branch of `condPriorMeasure`. -/
@[simp] lemma condPriorMeasure_true (lam : ℝ) :
    condPriorMeasure lam true = TauCeti.Probability.laplaceMeasure 0 lam⁻¹ := rfl

/-- Inactive branch of `condPriorMeasure`. -/
@[simp] lemma condPriorMeasure_false (lam : ℝ) :
    condPriorMeasure lam false = Measure.dirac 0 := rfl

/-- For `0 < lam`, `condPriorMeasure lam b` is a probability measure for both `b : Bool`. -/
lemma isProbabilityMeasure_condPriorMeasure {lam : ℝ} (hlam : 0 < lam) (b : Bool) :
    IsProbabilityMeasure (condPriorMeasure lam b) := by
  cases b
  · rw [condPriorMeasure_false]; infer_instance
  · exact TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (inv_pos.mpr hlam) 0

/-- Conditional prior factor `g_{jm}` on `(x, b) : ℝ × Bool`. -/
noncomputable def condPriorFactor (lam : ℝ) (p : ℝ × Bool) : ℝ :=
  if p.2 then TauCeti.Probability.laplacePDFReal 0 lam⁻¹ p.1 else if p.1 = 0 then 1 else 0

/-- Active branch of `condPriorFactor`. -/
@[simp] lemma condPriorFactor_true (lam x : ℝ) :
    condPriorFactor lam (x, true) = TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x := rfl

/-- Inactive branch of `condPriorFactor` at `x = 0`. -/
@[simp] lemma condPriorFactor_false_zero (lam : ℝ) :
    condPriorFactor lam (0, false) = 1 := by simp [condPriorFactor]

/-- Inactive branch of `condPriorFactor` away from `0`. -/
lemma condPriorFactor_false_ne (lam : ℝ) {x : ℝ} (hx : x ≠ 0) :
    condPriorFactor lam (x, false) = 0 := by simp [condPriorFactor, hx]

/-- Integration against `condPriorMeasure lam b` evaluates via `condPriorFactor`. -/
theorem integral_condPriorMeasure (lam : ℝ) (b : Bool) (h : ℝ → ℝ) :
    ∫ x, h x ∂condPriorMeasure lam b =
      if b then ∫ x, condPriorFactor lam (x, true) * h x else h 0 := by
  cases b
  · simp [condPriorMeasure_false]
  · simp [condPriorMeasure_true, condPriorFactor_true,
      TauCeti.Probability.integral_laplaceMeasure_eq]

/-- Joint unnormalized posterior weight built from the Gaussian observation factors `f_{lm}`,
conditional prior factors `g_{jm}`, and UPA grid Ising weights. -/
noncomputable def jointPosteriorWeight {M_v M_h N K : ℕ} (σ lam : ℝ) (α β : Fin K → ℝ)
    (Y Z : Matrix (Fin (2 * N)) (Fin M_v × Fin M_h) ℝ)
    (B : Fin K → Fin M_v × Fin M_h → Bool)
    (X : Matrix (Bool × Fin K) (Fin M_v × Fin M_h) ℝ) : ℝ :=
  (∏ l : Fin (2 * N), ∏ m : Fin M_v × Fin M_h, obsFactor σ (Y l m) (Z l m)) *
    (∏ j : Bool × Fin K, ∏ m : Fin M_v × Fin M_h, condPriorFactor lam (X j m, B j.2 m)) *
    (∏ j' : Fin K, pairwiseWeight (upaGridGraph M_v M_h) (fun _ ↦ isingNodePotential (α j'))
      (isingPairPotential (β j')) (isSymmPairPotential_isingPairPotential (β j')) (B j'))

/-- Exact joint posterior factorization proportional to `exp (-‖Y - Z‖_F^2 / (2 * σ^2))`
matching the Gaussian observation factors `N(y; z, σ^2)` and the Ising MRF prior. -/
theorem jointPosteriorWeight_eq {M_v M_h N K : ℕ} (σ lam : ℝ)
    (α β : Fin K → ℝ) (Y Z : Matrix (Fin (2 * N)) (Fin M_v × Fin M_h) ℝ)
    (B : Fin K → Fin M_v × Fin M_h → Bool)
    (X : Matrix (Bool × Fin K) (Fin M_v × Fin M_h) ℝ) :
    jointPosteriorWeight σ lam α β Y Z B X =
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ ^ (2 * N * (M_v * M_h)) *
        Real.exp (-‖Y - Z‖ ^ 2 / (2 * σ ^ 2)) *
        (∏ j : Bool × Fin K, ∏ m : Fin M_v × Fin M_h, condPriorFactor lam (X j m, B j.2 m)) *
        (∏ j' : Fin K, Real.exp (∑ m : Fin M_v × Fin M_h,
          ((1 / 2 : ℝ) * ∑ k ∈ (upaGridGraph M_v M_h).neighborFinset m,
            β j' * spin (B j' k) - α j') * spin (B j' m))) := by
  have hnorm : ‖Y - Z‖ ^ 2 =
      ∑ l : Fin (2 * N), ∑ m : Fin M_v × Fin M_h, (Y l m - Z l m) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
    · simp [Matrix.sub_apply, sq_abs]
    · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _
  have hobs :
      (∏ l : Fin (2 * N), ∏ m : Fin M_v × Fin M_h, obsFactor σ (Y l m) (Z l m)) =
        (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ ^ (2 * N * (M_v * M_h)) *
          Real.exp (-‖Y - Z‖ ^ 2 / (2 * σ ^ 2)) := by
    simp only [obsFactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_prod, ← Real.exp_sum, ← pow_mul]
    congr 1
    · rw [mul_comm (M_v * M_h)]
    · rw [hnorm]
      simp_rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  have hising :
      (∏ j' : Fin K, pairwiseWeight (upaGridGraph M_v M_h) (fun _ ↦ isingNodePotential (α j'))
        (isingPairPotential (β j')) (isSymmPairPotential_isingPairPotential (β j')) (B j')) =
        ∏ j' : Fin K, Real.exp (∑ m : Fin M_v × Fin M_h,
          ((1 / 2 : ℝ) * ∑ k ∈ (upaGridGraph M_v M_h).neighborFinset m,
            β j' * spin (B j' k) - α j') * spin (B j' m)) :=
    Finset.prod_congr rfl fun j' _ ↦ isingJointWeight_eq M_v M_h (α j') (β j') (B j')
  rw [jointPosteriorWeight, hobs, hising]

/-- Specialization of `jointPosteriorWeight_eq` to the linear observation model `Z = A * X`. -/
theorem jointPosteriorWeight_mul_eq {M_v M_h N K : ℕ} (σ lam : ℝ) (α β : Fin K → ℝ)
    (Y : Matrix (Fin (2 * N)) (Fin M_v × Fin M_h) ℝ)
    (A : Matrix (Fin (2 * N)) (Bool × Fin K) ℝ) (B : Fin K → Fin M_v × Fin M_h → Bool)
    (X : Matrix (Bool × Fin K) (Fin M_v × Fin M_h) ℝ) :
    jointPosteriorWeight σ lam α β Y (A * X) B X =
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ ^ (2 * N * (M_v * M_h)) *
        Real.exp (-‖Y - A * X‖ ^ 2 / (2 * σ ^ 2)) *
        (∏ j : Bool × Fin K, ∏ m : Fin M_v × Fin M_h, condPriorFactor lam (X j m, B j.2 m)) *
        (∏ j' : Fin K, Real.exp (∑ m : Fin M_v × Fin M_h,
          ((1 / 2 : ℝ) * ∑ k ∈ (upaGridGraph M_v M_h).neighborFinset m,
            β j' * spin (B j' k) - α j') * spin (B j' m))) :=
  jointPosteriorWeight_eq σ lam α β Y (A * X) B X

/-- Counterexample witnessing the factor-of-`1/2` discrepancy in the observation likelihood
exponent of eq. (15) (`\eqref{map}`): for `N = 1`, `M_v = 1`, `M_h = 1`, `σ ≠ 0`, `‖Y₁ - Z‖ = 1`,
and `‖Y₀ - Z‖ = 0`, the Gaussian observation likelihood ratio equals `exp (-1 / (2 * σ^2))`,
distinct from `exp (-1 / σ^2)`. -/
theorem table1_obsLikelihood_ratio_ne_map_eq15 {σ : ℝ} (hσ : σ ≠ 0) :
    let Z : Matrix (Fin 2) (Fin 1 × Fin 1) ℝ := 0
    let Y₀ : Matrix (Fin 2) (Fin 1 × Fin 1) ℝ := 0
    let Y₁ : Matrix (Fin 2) (Fin 1 × Fin 1) ℝ := Matrix.of fun l _ ↦ if l = 0 then 1 else 0
    (∏ l : Fin 2, ∏ m : Fin 1 × Fin 1, obsFactor σ (Y₁ l m) (Z l m)) /
        (∏ l : Fin 2, ∏ m : Fin 1 × Fin 1, obsFactor σ (Y₀ l m) (Z l m)) =
      Real.exp (-1 / (2 * σ ^ 2)) ∧
      Real.exp (-1 / (2 * σ ^ 2)) ≠ Real.exp (-1 / σ ^ 2) := by
  intro Z Y₀ Y₁
  have hc : (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ ≠ 0 := by positivity
  have hY₀ :
      (∏ l : Fin 2, ∏ m : Fin 1 × Fin 1, obsFactor σ (Y₀ l m) (Z l m)) =
        (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ ^ 2 := by
    simp [Y₀, Z, obsFactor, pow_two]
  have hY₁ :
      (∏ l : Fin 2, ∏ m : Fin 1 × Fin 1, obsFactor σ (Y₁ l m) (Z l m)) =
        (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ ^ 2 * Real.exp (-1 / (2 * σ ^ 2)) := by
    simp [Y₁, Z, obsFactor, Fin.prod_univ_two]; ring
  refine ⟨?_, fun heq ↦ ?_⟩
  · rw [hY₁, hY₀, mul_div_cancel_left₀ _ (pow_ne_zero 2 hc)]
  · have harg := congrArg (· * σ ^ 2) (Real.exp_injective heq)
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    field_simp [hσ2] at harg
    linarith

end GridAndIsing

/-! ### 2. Gaussian–Laplace Square Completion and Input Support `\varpi` -/

section SquareCompletion

/-- Negative-branch shifted mean `r̂⁻ = r + λ μ_r`. -/
def rHatMinus (r μ_r lam : ℝ) : ℝ := r + lam * μ_r

/-- Positive-branch shifted mean `r̂⁺ = r - λ μ_r`. -/
def rHatPlus (r μ_r lam : ℝ) : ℝ := r - lam * μ_r

/-- Negative-half integral `I_x⁻` of `(λ/2) * exp (-λ|x|) * N(x; r, μ_r)` over `(-∞, 0]`. -/
noncomputable def ixMinus (r μ_r lam : ℝ) : ℝ :=
  (lam / 2) * Real.exp ((lam ^ 2 * μ_r) / 2 + lam * r) *
    cdf (gaussianReal 0 1) (-rHatMinus r μ_r lam / Real.sqrt μ_r)

/-- Positive-half integral `I_x⁺` of `(λ/2) * exp (-λ|x|) * N(x; r, μ_r)` over `(0, ∞)`. -/
noncomputable def ixPlus (r μ_r lam : ℝ) : ℝ :=
  (lam / 2) * Real.exp ((lam ^ 2 * μ_r) / 2 - lam * r) *
    cdf (gaussianReal 0 1) (rHatPlus r μ_r lam / Real.sqrt μ_r)

/-- MRF input support probability `ϖ` from the Gaussian–Laplace message `g_{jm} → b_{j'm}`. -/
noncomputable def varpi (r μ_r lam : ℝ) : ℝ :=
  (ixMinus r μ_r lam + ixPlus r μ_r lam) /
    (gaussianPDFReal 0 μ_r.toNNReal r + ixMinus r μ_r lam + ixPlus r μ_r lam)

/-- Square-completion identity for the negative branch `x ≤ 0`. -/
theorem laplace_mul_gaussian_eq_neg (r lam x : ℝ) (μ : ℝ≥0) :
    (lam / 2 * Real.exp (lam * x)) * gaussianPDFReal r μ x =
      (lam / 2 * Real.exp (lam ^ 2 * (μ : ℝ) / 2 + lam * r)) *
        gaussianPDFReal (rHatMinus r (μ : ℝ) lam) μ x := by
  by_cases hμ : μ = 0
  · subst hμ; simp
  have hμ_pos : (μ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hμ
  simp only [gaussianPDFReal, rHatMinus]
  have hexp : lam * x + -(x - r) ^ 2 / (2 * (μ : ℝ)) =
      (lam ^ 2 * (μ : ℝ) / 2 + lam * r) + -(x - (r + lam * (μ : ℝ))) ^ 2 / (2 * (μ : ℝ)) := by
    field_simp; ring
  calc (lam / 2 * Real.exp (lam * x)) *
        ((Real.sqrt (2 * Real.pi * (μ : ℝ)))⁻¹ * Real.exp (-(x - r) ^ 2 / (2 * (μ : ℝ))))
      = (lam / 2 * (Real.sqrt (2 * Real.pi * (μ : ℝ)))⁻¹) *
          Real.exp (lam * x + -(x - r) ^ 2 / (2 * (μ : ℝ))) := by rw [Real.exp_add]; ring
    _ = _ := by rw [hexp, Real.exp_add]; ring

/-- Square-completion identity for the positive branch `0 ≤ x`. -/
theorem laplace_mul_gaussian_eq_pos (r lam x : ℝ) (μ : ℝ≥0) :
    (lam / 2 * Real.exp (-lam * x)) * gaussianPDFReal r μ x =
      (lam / 2 * Real.exp (lam ^ 2 * (μ : ℝ) / 2 - lam * r)) *
        gaussianPDFReal (rHatPlus r (μ : ℝ) lam) μ x := by
  by_cases hμ : μ = 0
  · subst hμ; simp
  have hμ_pos : (μ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hμ
  simp only [gaussianPDFReal, rHatPlus]
  have hexp : -lam * x + -(x - r) ^ 2 / (2 * (μ : ℝ)) =
      (lam ^ 2 * (μ : ℝ) / 2 - lam * r) + -(x - (r - lam * (μ : ℝ))) ^ 2 / (2 * (μ : ℝ)) := by
    field_simp; ring
  calc (lam / 2 * Real.exp (-lam * x)) *
        ((Real.sqrt (2 * Real.pi * (μ : ℝ)))⁻¹ * Real.exp (-(x - r) ^ 2 / (2 * (μ : ℝ))))
      = (lam / 2 * (Real.sqrt (2 * Real.pi * (μ : ℝ)))⁻¹) *
          Real.exp (-lam * x + -(x - r) ^ 2 / (2 * (μ : ℝ))) := by rw [Real.exp_add]; ring
    _ = _ := by rw [hexp, Real.exp_add]; ring

private lemma laplacePDFReal_eq_exp_of_nonpos {lam x : ℝ} (hlam : 0 < lam) (hx : x ≤ 0) :
    TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x = lam / 2 * Real.exp (lam * x) := by
  rw [TauCeti.Probability.laplacePDFReal_of_pos (inv_pos.mpr hlam), sub_zero, abs_of_nonpos hx]
  have h2 : (2 * lam⁻¹)⁻¹ = lam / 2 := by field_simp
  have hexp : - -x / lam⁻¹ = lam * x := by field_simp
  rw [h2, hexp]

private lemma laplacePDFReal_eq_exp_of_nonneg {lam x : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x) :
    TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x = lam / 2 * Real.exp (-lam * x) := by
  rw [TauCeti.Probability.laplacePDFReal_of_pos (inv_pos.mpr hlam), sub_zero, abs_of_nonneg hx]
  have h2 : (2 * lam⁻¹)⁻¹ = lam / 2 := by field_simp
  have hexp : -x / lam⁻¹ = -lam * x := by field_simp
  rw [h2, hexp]

/-- On `(-∞, 0]`, the Laplace–Gaussian product equals the square-completed Gaussian multiple. -/
lemma laplacePDFReal_mul_gaussianPDFReal_of_nonpos {lam x : ℝ} (hlam : 0 < lam) (hx : x ≤ 0)
    (r : ℝ) (μ : ℝ≥0) :
    TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * gaussianPDFReal r μ x =
      (lam / 2 * Real.exp (lam ^ 2 * (μ : ℝ) / 2 + lam * r)) *
        gaussianPDFReal (rHatMinus r (μ : ℝ) lam) μ x := by
  rw [laplacePDFReal_eq_exp_of_nonpos hlam hx]; exact laplace_mul_gaussian_eq_neg r lam x μ

/-- On `[0, ∞)`, the Laplace–Gaussian product equals the square-completed Gaussian multiple. -/
lemma laplacePDFReal_mul_gaussianPDFReal_of_nonneg {lam x : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x)
    (r : ℝ) (μ : ℝ≥0) :
    TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * gaussianPDFReal r μ x =
      (lam / 2 * Real.exp (lam ^ 2 * (μ : ℝ) / 2 - lam * r)) *
        gaussianPDFReal (rHatPlus r (μ : ℝ) lam) μ x := by
  rw [laplacePDFReal_eq_exp_of_nonneg hlam hx]; exact laplace_mul_gaussian_eq_pos r lam x μ

private lemma laplacePDFReal_norm_le {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    ‖TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x‖ ≤ lam / 2 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (TauCeti.Probability.laplacePDFReal_nonneg 0 lam⁻¹ x),
    TauCeti.Probability.laplacePDFReal_of_pos (inv_pos.mpr hlam)]
  have h2 : (2 * lam⁻¹)⁻¹ = lam / 2 := by field_simp
  rw [h2]
  calc (lam / 2) * Real.exp (-|x - 0| / lam⁻¹)
      ≤ (lam / 2) * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (inv_nonneg.mpr hlam.le)))
        (by positivity)
    _ = lam / 2 := mul_one _

/-- Integrability of the Laplace–Gaussian density product over `ℝ`. -/
lemma integrable_laplacePDFReal_mul_gaussianPDFReal (r lam : ℝ) (μ : ℝ≥0) :
    Integrable (fun x ↦ TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * gaussianPDFReal r μ x) := by
  by_cases hlam : 0 < lam
  · exact (integrable_gaussianPDFReal r μ).bdd_mul
      (TauCeti.Probability.measurable_laplacePDFReal 0 lam⁻¹).aestronglyMeasurable
      (ae_of_all _ (laplacePDFReal_norm_le hlam))
  · have hzero : (fun x ↦ TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * gaussianPDFReal r μ x) =
        0 := by
      ext x; simp [TauCeti.Probability.laplacePDFReal_of_nonpos (inv_nonpos.mpr (not_lt.mp hlam))]
    rw [hzero]; exact integrable_zero ℝ ℝ volume

private lemma integral_Iic_zero_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x in Set.Iic 0, gaussianPDFReal m v x =
      cdf (gaussianReal 0 1) (-m / Real.sqrt (v : ℝ)) := by
  rw [TauCeti.Probability.integral_Iic_gaussianPDFReal m hv 0,
    ← TauCeti.Probability.cdf_gaussianReal_eq m hv 0,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one m hv 0, zero_sub]

private lemma integral_Ioi_zero_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x in Set.Ioi 0, gaussianPDFReal m v x =
      cdf (gaussianReal 0 1) (m / Real.sqrt (v : ℝ)) := by
  rw [TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf m hv 0, sub_zero]

/-- Exact evaluation of the Laplace–Gaussian product integral on `(-∞, 0]` as `ixMinus`. -/
theorem integral_laplacePDFReal_mul_gaussianPDFReal_Iic {μ_r lam : ℝ} (hμ : 0 < μ_r)
    (hlam : 0 < lam) (r : ℝ) :
    ∫ x in Set.Iic 0,
        TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * gaussianPDFReal r μ_r.toNNReal x =
      ixMinus r μ_r lam := by
  have hv : μ_r.toNNReal ≠ 0 := by simpa [Real.toNNReal_eq_zero] using hμ
  have hcoe : (μ_r.toNNReal : ℝ) = μ_r := Real.coe_toNNReal μ_r hμ.le
  rw [setIntegral_congr_fun measurableSet_Iic
      (fun x hx ↦ laplacePDFReal_mul_gaussianPDFReal_of_nonpos hlam hx r μ_r.toNNReal),
    integral_const_mul, integral_Iic_zero_gaussianPDFReal _ hv, hcoe, ixMinus]

/-- Exact evaluation of the Laplace–Gaussian product integral on `(0, ∞)` as `ixPlus`. -/
theorem integral_laplacePDFReal_mul_gaussianPDFReal_Ioi {μ_r lam : ℝ} (hμ : 0 < μ_r)
    (hlam : 0 < lam) (r : ℝ) :
    ∫ x in Set.Ioi 0,
        TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * gaussianPDFReal r μ_r.toNNReal x =
      ixPlus r μ_r lam := by
  have hv : μ_r.toNNReal ≠ 0 := by simpa [Real.toNNReal_eq_zero] using hμ
  have hcoe : (μ_r.toNNReal : ℝ) = μ_r := Real.coe_toNNReal μ_r hμ.le
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun x (hx : 0 < x) ↦ laplacePDFReal_mul_gaussianPDFReal_of_nonneg hlam hx.le r μ_r.toNNReal),
    integral_const_mul, integral_Ioi_zero_gaussianPDFReal _ hv, hcoe, ixPlus]

/-- Full-line integral of `laplacePDFReal 0 lam⁻¹ * gaussianPDFReal r μ_r` equals
`ixMinus r μ_r lam + ixPlus r μ_r lam`. -/
theorem integral_laplacePDFReal_mul_gaussianPDFReal {μ_r lam : ℝ} (hμ : 0 < μ_r)
    (hlam : 0 < lam) (r : ℝ) :
    ∫ x, TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * gaussianPDFReal r μ_r.toNNReal x =
      ixMinus r μ_r lam + ixPlus r μ_r lam := by
  have hint := integrable_laplacePDFReal_mul_gaussianPDFReal r lam μ_r.toNNReal
  rw [← integral_add_compl (s := Set.Iic 0) measurableSet_Iic hint, Set.compl_Iic,
    integral_laplacePDFReal_mul_gaussianPDFReal_Iic hμ hlam r,
    integral_laplacePDFReal_mul_gaussianPDFReal_Ioi hμ hlam r]

/-- Strict positivity of `ixMinus` for rate `lam > 0`. -/
lemma ixMinus_pos (r : ℝ) {μ_r lam : ℝ} (hlam : 0 < lam) : 0 < ixMinus r μ_r lam := by
  have hcdf : 0 < cdf (gaussianReal 0 1) (-rHatMinus r μ_r lam / Real.sqrt μ_r) :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
  rw [ixMinus]; positivity

/-- Strict positivity of `ixPlus` for rate `lam > 0`. -/
lemma ixPlus_pos (r : ℝ) {μ_r lam : ℝ} (hlam : 0 < lam) : 0 < ixPlus r μ_r lam := by
  have hcdf : 0 < cdf (gaussianReal 0 1) (rHatPlus r μ_r lam / Real.sqrt μ_r) :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
  rw [ixPlus]; positivity

/-- The MRF input support probability `ϖ` lies strictly in `(0, 1)` whenever `0 < μ_r` and
`0 < lam`. -/
theorem varpi_mem_Ioo (r : ℝ) {μ_r lam : ℝ} (hμ : 0 < μ_r) (hlam : 0 < lam) :
    varpi r μ_r lam ∈ Set.Ioo 0 1 := by
  have hv : μ_r.toNNReal ≠ 0 := by simpa [Real.toNNReal_eq_zero] using hμ
  have h0 : 0 < gaussianPDFReal 0 μ_r.toNNReal r := gaussianPDFReal_pos 0 μ_r.toNNReal r hv
  have hnum : 0 < ixMinus r μ_r lam + ixPlus r μ_r lam :=
    add_pos (ixMinus_pos r hlam) (ixPlus_pos r hlam)
  have hden : 0 < gaussianPDFReal 0 μ_r.toNNReal r + ixMinus r μ_r lam + ixPlus r μ_r lam := by
    linarith
  rw [varpi, Set.mem_Ioo]
  exact ⟨div_pos hnum hden, (div_lt_one hden).mpr (by linarith)⟩

end SquareCompletion

/-! ### 3. MRF Sum-Product Message Updates -/

section MRFUpdates

/-- The four cardinal neighbor directions in the 2D UPA grid MRF. -/
inductive MRFDir : Type
  | left | right | top | bottom
  deriving DecidableEq, Repr

/-- Opposite direction map on `MRFDir` (`left ↔ right`, `top ↔ bottom`). -/
def MRFDir.opp : MRFDir → MRFDir
  | .left => .right
  | .right => .left
  | .top => .bottom
  | .bottom => .top

/-- `MRFDir.opp` is an involution. -/
@[simp] lemma MRFDir.opp_opp (d : MRFDir) : d.opp.opp = d := by cases d <;> rfl

/-- Finite type instance for `MRFDir`. -/
instance instFintypeMRFDir : Fintype MRFDir where
  elems := {.left, .right, .top, .bottom}
  complete d := by cases d <;> simp

/-- Active cardinal neighbor directions at vertex `v` in the `M_v × M_h` UPA grid. -/
def activeDirs (M_v M_h : ℕ) (v : Fin M_v × Fin M_h) : Finset MRFDir :=
  (if 0 < v.2.1 then {.left} else ∅) ∪
    (if v.2.1 + 1 < M_h then {.right} else ∅) ∪
    (if 0 < v.1.1 then {.top} else ∅) ∪
    (if v.1.1 + 1 < M_v then {.bottom} else ∅)

/-- Membership characterization for `activeDirs`. -/
lemma mem_activeDirs_iff (M_v M_h : ℕ) (v : Fin M_v × Fin M_h) (d : MRFDir) :
    d ∈ activeDirs M_v M_h v ↔ match d with
      | .left => 0 < v.2.1
      | .right => v.2.1 + 1 < M_h
      | .top => 0 < v.1.1
      | .bottom => v.1.1 + 1 < M_v := by
  cases d <;> by_cases hl : 0 < v.2.1 <;> by_cases hr : v.2.1 + 1 < M_h <;>
    by_cases ht : 0 < v.1.1 <;> by_cases hb : v.1.1 + 1 < M_v <;>
    simp [activeDirs, hl, hr, ht, hb]

/-- Cardinality of `activeDirs M_v M_h v` matches the degree of `v` in `upaGridGraph M_v M_h`. -/
theorem card_activeDirs_eq_degree (M_v M_h : ℕ) (v : Fin M_v × Fin M_h) :
    (activeDirs M_v M_h v).card = (upaGridGraph M_v M_h).degree v := by
  classical
  let toNbr : ∀ d ∈ activeDirs M_v M_h v, Fin M_v × Fin M_h := fun d hd ↦
    match d with
    | .left => (v.1, ⟨v.2.1 - 1, by
        have h := (mem_activeDirs_iff M_v M_h v .left).mp hd; omega⟩)
    | .right => (v.1, ⟨v.2.1 + 1, (mem_activeDirs_iff M_v M_h v .right).mp hd⟩)
    | .top => (⟨v.1.1 - 1, by
        have h := (mem_activeDirs_iff M_v M_h v .top).mp hd; omega⟩, v.2)
    | .bottom => (⟨v.1.1 + 1, (mem_activeDirs_iff M_v M_h v .bottom).mp hd⟩, v.2)
  have hmem : ∀ d (hd : d ∈ activeDirs M_v M_h v),
      toNbr d hd ∈ (upaGridGraph M_v M_h).neighborFinset v := by
    intro d hd
    rw [SimpleGraph.mem_neighborFinset, upaGridGraph_adj]
    cases d
    · have h := (mem_activeDirs_iff M_v M_h v .left).mp hd
      dsimp [toNbr]; rw [sub_self, abs_zero, zero_add, Int.ofNat_sub h, Nat.cast_one,
        sub_sub_cancel, abs_one]
    · dsimp [toNbr]; rw [sub_self, abs_zero, zero_add, sub_add_cancel_left, abs_neg, abs_one]
    · have h := (mem_activeDirs_iff M_v M_h v .top).mp hd
      dsimp [toNbr]; rw [sub_self, abs_zero, add_zero, Int.ofNat_sub h, Nat.cast_one,
        sub_sub_cancel, abs_one]
    · dsimp [toNbr]; rw [sub_self, abs_zero, add_zero, sub_add_cancel_left, abs_neg, abs_one]
  have hinj : ∀ d₁ (hd₁ : d₁ ∈ activeDirs M_v M_h v) d₂ (hd₂ : d₂ ∈ activeDirs M_v M_h v),
      toNbr d₁ hd₁ = toNbr d₂ hd₂ → d₁ = d₂ := by
    intro d₁ hd₁ d₂ hd₂ h
    cases d₁ <;> cases d₂ <;> simp only [toNbr, Prod.mk.injEq, Fin.ext_iff] at h
    all_goals first | rfl | (simp only [mem_activeDirs_iff] at hd₁ hd₂; omega)
  have hsurj : ∀ u ∈ (upaGridGraph M_v M_h).neighborFinset v,
      ∃ d, ∃ (hd : d ∈ activeDirs M_v M_h v), toNbr d hd = u := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset, upaGridGraph_adj] at hu
    have hsplit : ((v.1 : ℤ) - u.1 = 1 ∧ u.2 = v.2) ∨ ((u.1 : ℤ) - v.1 = 1 ∧ u.2 = v.2) ∨
        (u.1 = v.1 ∧ (v.2 : ℤ) - u.2 = 1) ∨ (u.1 = v.1 ∧ (u.2 : ℤ) - v.2 = 1) := by
      rcases eq_or_ne v.1 u.1 with h1 | h1
      · have h1z : (v.1 : ℤ) = (u.1 : ℤ) := congrArg (fun x : Fin M_v ↦ (x.1 : ℤ)) h1
        rw [h1z, sub_self, abs_zero, zero_add] at hu
        rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hu with h2 | h2
        · right; right; left; exact ⟨h1.symm, h2⟩
        · right; right; right; exact ⟨h1.symm, by linarith⟩
      · have h1pos : 1 ≤ |(v.1 : ℤ) - u.1| := Int.one_le_abs
          (sub_ne_zero.mpr fun h ↦ h1 (Fin.ext (by exact_mod_cast h)))
        have h2nn : 0 ≤ |(v.2 : ℤ) - u.2| := abs_nonneg _
        have h2z : |(v.2 : ℤ) - u.2| = 0 := by omega
        have h2 : u.2 = v.2 :=
          Fin.ext (by exact_mod_cast (sub_eq_zero.mp (abs_eq_zero.mp h2z)).symm)
        rw [h2z, add_zero] at hu
        rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hu with h | h
        · left; exact ⟨h, h2⟩
        · right; left; exact ⟨by linarith, h2⟩
    rcases hsplit with ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h1, h⟩ | ⟨h1, h⟩
    · exact ⟨.top, (mem_activeDirs_iff M_v M_h v .top).mpr (by omega),
        Prod.ext (Fin.ext (by dsimp [toNbr]; omega)) h2.symm⟩
    · exact ⟨.bottom, (mem_activeDirs_iff M_v M_h v .bottom).mpr (by omega),
        Prod.ext (Fin.ext (by dsimp [toNbr]; omega)) h2.symm⟩
    · exact ⟨.left, (mem_activeDirs_iff M_v M_h v .left).mpr (by omega),
        Prod.ext h1.symm (Fin.ext (by dsimp [toNbr]; omega))⟩
    · exact ⟨.right, (mem_activeDirs_iff M_v M_h v .right).mpr (by omega),
        Prod.ext h1.symm (Fin.ext (by dsimp [toNbr]; omega))⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_bij toNbr hmem hinj hsurj

/-- Boundary-aware MRF sum-product forward message `κ_{j'm}^d`. -/
noncomputable def kappaUpdateOn (dirs : Finset MRFDir) (wRe wIm : ℝ)
    (κNbr : MRFDir → ℝ) (α β : ℝ) : ℝ :=
  (wRe * wIm * (∏ k ∈ dirs, κNbr k) * Real.exp (-α + β) +
      (1 - wRe) * (1 - wIm) * (∏ k ∈ dirs, (1 - κNbr k)) * Real.exp (α - β)) /
    ((Real.exp β + Real.exp (-β)) *
      (wRe * wIm * (∏ k ∈ dirs, κNbr k) * Real.exp (-α) +
        (1 - wRe) * (1 - wIm) * (∏ k ∈ dirs, (1 - κNbr k)) * Real.exp α))

/-- Interior MRF sum-product forward message `κ_{j'm}^d` using `D_d = D \ {d.opp}`. -/
noncomputable def kappaUpdate (d : MRFDir) (wRe wIm : ℝ)
    (κNbr : MRFDir → ℝ) (α β : ℝ) : ℝ :=
  kappaUpdateOn (Finset.univ.erase d.opp) wRe wIm κNbr α β

/-- Boundary-aware MRF backward message `ρ_{jm}` from `b_{j'm}` to `g_{jm}` over `dirs`. -/
noncomputable def rhoUpdateOn (dirs : Finset MRFDir) (wOther : ℝ)
    (κNode : MRFDir → ℝ) (α : ℝ) : ℝ :=
  (wOther * (∏ d ∈ dirs, κNode d) * Real.exp (-α)) /
    (wOther * (∏ d ∈ dirs, κNode d) * Real.exp (-α) +
      (1 - wOther) * (∏ d ∈ dirs, (1 - κNode d)) * Real.exp α)

/-- Interior MRF backward message `ρ_{jm}` over all four cardinal directions. -/
noncomputable def rhoUpdate (wOther : ℝ) (κNode : MRFDir → ℝ) (α : ℝ) : ℝ :=
  rhoUpdateOn Finset.univ wOther κNode α

/-- Equivalence of `kappaUpdateOn` with the normalized sum-product step over the binary Ising
pairwise potential `isingPairPotential β`. -/
theorem kappaUpdateOn_eq_sumProductRatio {V : Type*} (u v : V) (dirs : Finset MRFDir)
    (wRe wIm : ℝ) (κNbr : MRFDir → ℝ) (α β : ℝ) :
    let posMsg := wRe * wIm * (∏ k ∈ dirs, κNbr k) * isingNodePotential α true
    let negMsg := (1 - wRe) * (1 - wIm) * (∏ k ∈ dirs, (1 - κNbr k)) * isingNodePotential α false
    let msg := fun b : Bool ↦
      isingPairPotential β u v true b * posMsg + isingPairPotential β u v false b * negMsg
    kappaUpdateOn dirs wRe wIm κNbr α β = msg true / (msg true + msg false) := by
  intro posMsg negMsg msg
  have h1 : msg true =
      wRe * wIm * (∏ k ∈ dirs, κNbr k) * Real.exp (-α + β) +
        (1 - wRe) * (1 - wIm) * (∏ k ∈ dirs, (1 - κNbr k)) * Real.exp (α - β) := by
    simp only [msg, posMsg, negMsg, isingPairPotential, isingNodePotential, spin_true, spin_false,
      mul_one, mul_neg, neg_neg]
    rw [show Real.exp β * ((wRe * wIm * ∏ k ∈ dirs, κNbr k) * Real.exp (-α)) =
          (wRe * wIm * ∏ k ∈ dirs, κNbr k) * (Real.exp (-α) * Real.exp β) by ring,
      show Real.exp (-β) * (((1 - wRe) * (1 - wIm) * ∏ k ∈ dirs, (1 - κNbr k)) * Real.exp α) =
          ((1 - wRe) * (1 - wIm) * ∏ k ∈ dirs, (1 - κNbr k)) * (Real.exp α * Real.exp (-β)) by
        ring, ← Real.exp_add, ← Real.exp_add, ← sub_eq_add_neg]
  have hsum : msg true + msg false = (Real.exp β + Real.exp (-β)) *
      (wRe * wIm * (∏ k ∈ dirs, κNbr k) * Real.exp (-α) +
        (1 - wRe) * (1 - wIm) * (∏ k ∈ dirs, (1 - κNbr k)) * Real.exp α) := by
    simp only [msg, posMsg, negMsg, isingPairPotential, isingNodePotential, spin_true, spin_false,
      mul_one, mul_neg, neg_neg]
    ring
  rw [kappaUpdateOn, hsum, h1]

/-- Whenever inputs lie in `(0, 1)`, `kappaUpdateOn` lies strictly in `(0, 1)`. -/
theorem kappaUpdateOn_mem_Ioo (dirs : Finset MRFDir) {wRe wIm : ℝ}
    (hwRe : wRe ∈ Set.Ioo 0 1) (hwIm : wIm ∈ Set.Ioo 0 1) {κNbr : MRFDir → ℝ}
    (hκ : ∀ k ∈ dirs, κNbr k ∈ Set.Ioo 0 1) (α β : ℝ) :
    kappaUpdateOn dirs wRe wIm κNbr α β ∈ Set.Ioo 0 1 := by
  let A : ℝ := wRe * wIm * (∏ k ∈ dirs, κNbr k) * Real.exp (-α)
  let B : ℝ := (1 - wRe) * (1 - wIm) * (∏ k ∈ dirs, (1 - κNbr k)) * Real.exp α
  have hA : 0 < A := mul_pos (mul_pos (mul_pos hwRe.1 hwIm.1)
    (Finset.prod_pos fun k hk ↦ (hκ k hk).1)) (Real.exp_pos _)
  have hB : 0 < B := mul_pos (mul_pos (mul_pos (sub_pos.mpr hwRe.2) (sub_pos.mpr hwIm.2))
    (Finset.prod_pos fun k hk ↦ sub_pos.mpr (hκ k hk).2)) (Real.exp_pos _)
  have hnum :
      wRe * wIm * (∏ k ∈ dirs, κNbr k) * Real.exp (-α + β) +
        (1 - wRe) * (1 - wIm) * (∏ k ∈ dirs, (1 - κNbr k)) * Real.exp (α - β) =
        A * Real.exp β + B * Real.exp (-β) := by
    simp only [A, B, Real.exp_add, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]; ring
  rw [kappaUpdateOn, hnum, Set.mem_Ioo]
  change (A * Real.exp β + B * Real.exp (-β)) / ((Real.exp β + Real.exp (-β)) * (A + B)) ∈
    Set.Ioo (0 : ℝ) 1
  have hden_pos : 0 < (Real.exp β + Real.exp (-β)) * (A + B) :=
    mul_pos (add_pos (Real.exp_pos _) (Real.exp_pos _)) (add_pos hA hB)
  have hnum_pos : 0 < A * Real.exp β + B * Real.exp (-β) :=
    add_pos (mul_pos hA (Real.exp_pos _)) (mul_pos hB (Real.exp_pos _))
  have hrem : 0 < A * Real.exp (-β) + B * Real.exp β :=
    add_pos (mul_pos hA (Real.exp_pos _)) (mul_pos hB (Real.exp_pos _))
  exact ⟨div_pos hnum_pos hden_pos, (div_lt_one hden_pos).mpr (by linarith)⟩

/-- Whenever inputs lie in `(0, 1)`, interior `kappaUpdate` lies strictly in `(0, 1)`. -/
theorem kappaUpdate_mem_Ioo (d : MRFDir) {wRe wIm : ℝ} (hwRe : wRe ∈ Set.Ioo 0 1)
    (hwIm : wIm ∈ Set.Ioo 0 1) {κNbr : MRFDir → ℝ}
    (hκ : ∀ k ∈ Finset.univ.erase d.opp, κNbr k ∈ Set.Ioo 0 1) (α β : ℝ) :
    kappaUpdate d wRe wIm κNbr α β ∈ Set.Ioo 0 1 :=
  kappaUpdateOn_mem_Ioo (Finset.univ.erase d.opp) hwRe hwIm hκ α β

/-- Whenever inputs lie in `(0, 1)`, `rhoUpdateOn` lies strictly in `(0, 1)`. -/
theorem rhoUpdateOn_mem_Ioo (dirs : Finset MRFDir) {wOther : ℝ} (hw : wOther ∈ Set.Ioo 0 1)
    {κNode : MRFDir → ℝ} (hκ : ∀ d ∈ dirs, κNode d ∈ Set.Ioo 0 1) (α : ℝ) :
    rhoUpdateOn dirs wOther κNode α ∈ Set.Ioo 0 1 := by
  let A : ℝ := wOther * (∏ d ∈ dirs, κNode d) * Real.exp (-α)
  let B : ℝ := (1 - wOther) * (∏ d ∈ dirs, (1 - κNode d)) * Real.exp α
  have hA : 0 < A :=
    mul_pos (mul_pos hw.1 (Finset.prod_pos fun d hd ↦ (hκ d hd).1)) (Real.exp_pos _)
  have hB : 0 < B :=
    mul_pos (mul_pos (sub_pos.mpr hw.2) (Finset.prod_pos fun d hd ↦ sub_pos.mpr (hκ d hd).2))
      (Real.exp_pos _)
  rw [rhoUpdateOn]
  change A / (A + B) ∈ Set.Ioo 0 1
  exact ⟨div_pos hA (add_pos hA hB), (div_lt_one (add_pos hA hB)).mpr (by linarith)⟩

/-- Whenever inputs lie in `(0, 1)`, interior `rhoUpdate` lies strictly in `(0, 1)`. -/
theorem rhoUpdate_mem_Ioo {wOther : ℝ} (hw : wOther ∈ Set.Ioo 0 1) {κNode : MRFDir → ℝ}
    (hκ : ∀ d : MRFDir, κNode d ∈ Set.Ioo 0 1) (α : ℝ) :
    rhoUpdate wOther κNode α ∈ Set.Ioo 0 1 :=
  rhoUpdateOn_mem_Ioo Finset.univ hw (fun d _ ↦ hκ d) α

/-- Corner node `(0, 0)` active directions and neighbor exclusion sets for `M_v ≥ 3`, `M_h ≥ 3`. -/
theorem activeDirs_corner_zero_zero {M_v M_h : ℕ} (hMv : 3 ≤ M_v) (hMh : 3 ≤ M_h) :
    activeDirs M_v M_h (⟨0, by omega⟩, ⟨0, by omega⟩) = {.right, .bottom} ∧
      (activeDirs M_v M_h (⟨0, by omega⟩, ⟨1, by omega⟩)).erase MRFDir.right.opp =
        {.right, .bottom} ∧
      (activeDirs M_v M_h (⟨1, by omega⟩, ⟨0, by omega⟩)).erase MRFDir.bottom.opp =
        {.right, .bottom} := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext d; cases d <;> simp [Finset.mem_erase, mem_activeDirs_iff, MRFDir.opp] <;> omega

/-- Edge node `(1, 0)` active directions and neighbor exclusion sets for `M_v ≥ 4`, `M_h ≥ 2`. -/
theorem activeDirs_edge_one_zero {M_v M_h : ℕ} (hMv : 4 ≤ M_v) (hMh : 2 ≤ M_h) :
    activeDirs M_v M_h (⟨1, by omega⟩, ⟨0, by omega⟩) = {.top, .right, .bottom} ∧
      (activeDirs M_v M_h (⟨0, by omega⟩, ⟨0, by omega⟩)).erase MRFDir.top.opp = {.right} ∧
      (activeDirs M_v M_h (⟨2, by omega⟩, ⟨0, by omega⟩)).erase MRFDir.bottom.opp =
        {.right, .bottom} := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext d; cases d <;> simp [Finset.mem_erase, mem_activeDirs_iff, MRFDir.opp] <;> omega

end MRFUpdates

/-! ### 4. Truncated Gaussian Moments and Exact Bernoulli–Laplace Posterior -/

section TruncatedMoments

private lemma tendsto_gaussianPDFReal_atTop (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (gaussianPDFReal m v) atTop (𝓝 0) := by
  have hvpos : 0 < 2 * (v : ℝ) := by positivity
  have hsub : Tendsto (fun x : ℝ ↦ x - m) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-m) tendsto_id
  have hsq : Tendsto (fun x : ℝ ↦ -(x - m) ^ 2 / (2 * (v : ℝ))) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub)).atBot_div_const hvpos
  simpa only [mul_zero, Function.comp_apply, gaussianPDFReal_def, neg_div] using
    (Real.tendsto_exp_atBot.comp hsq).const_mul (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹

private lemma tendsto_gaussianPDFReal_atBot (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (gaussianPDFReal m v) atBot (𝓝 0) := by
  have hvpos : 0 < 2 * (v : ℝ) := by positivity
  have hsub : Tendsto (fun x : ℝ ↦ -(x - m)) atBot atTop :=
    tendsto_neg_atBot_atTop.comp (tendsto_atBot_add_const_right atBot (-m) tendsto_id)
  have hpow : Tendsto (fun x : ℝ ↦ -(x - m) ^ 2) atBot atBot := by
    simpa only [Function.comp_def, neg_sq] using
      tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub)
  have hsq : Tendsto (fun x : ℝ ↦ -(x - m) ^ 2 / (2 * (v : ℝ))) atBot atBot :=
    hpow.atBot_div_const hvpos
  simpa only [mul_zero, Function.comp_apply, gaussianPDFReal_def, neg_div] using
    (Real.tendsto_exp_atBot.comp hsq).const_mul (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹

private lemma tendsto_mul_gaussianPDFReal_atTop (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (fun x : ℝ ↦ x * gaussianPDFReal m v x) atTop (𝓝 0) := by
  have hsqrt : 0 < Real.sqrt (v : ℝ) :=
    Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have harg : Tendsto (fun x : ℝ ↦ (x - m) / Real.sqrt (v : ℝ)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-m) tendsto_id).atTop_div_const hsqrt
  have h1 : Tendsto (fun x : ℝ ↦ (x - m) * gaussianPDFReal m v x) atTop (𝓝 0) :=
    ((TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
      atTop_le_cocompact).comp harg).congr fun x ↦ by
        simp only [Function.comp_apply,
          TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one m v x]; field_simp
  have h2 : Tendsto (fun x : ℝ ↦ m * gaussianPDFReal m v x) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_gaussianPDFReal_atTop m hv).const_mul m
  simpa only [add_zero] using (h1.add h2).congr fun x ↦ by ring

private lemma tendsto_mul_gaussianPDFReal_atBot (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (fun x : ℝ ↦ x * gaussianPDFReal m v x) atBot (𝓝 0) := by
  have hsqrt : 0 < Real.sqrt (v : ℝ) :=
    Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have harg : Tendsto (fun x : ℝ ↦ (x - m) / Real.sqrt (v : ℝ)) atBot atBot :=
    (tendsto_atBot_add_const_right atBot (-m) tendsto_id).atBot_div_const hsqrt
  have h1 : Tendsto (fun x : ℝ ↦ (x - m) * gaussianPDFReal m v x) atBot (𝓝 0) :=
    ((TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
      atBot_le_cocompact).comp harg).congr fun x ↦ by
        simp only [Function.comp_apply,
          TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one m v x]; field_simp
  have h2 : Tendsto (fun x : ℝ ↦ m * gaussianPDFReal m v x) atBot (𝓝 0) := by
    simpa [mul_zero] using (tendsto_gaussianPDFReal_atBot m hv).const_mul m
  simpa only [add_zero] using (h1.add h2).congr fun x ↦ by ring

private lemma integrable_mul_gaussianPDFReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x * gaussianPDFReal m v x) := by
  by_cases hv : v = 0
  · subst hv; simp
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal m v) :=
    (integrable_norm_iff (by fun_prop)).mp
      (by simpa [Real.norm_eq_abs] using TauCeti.Probability.integrable_abs_gaussianReal m v)
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv] at hid
  exact hid.congr (ae_of_all _ fun x ↦ by simp [smul_eq_mul, mul_comm])

private lemma integrable_sq_mul_gaussianPDFReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x ^ 2 * gaussianPDFReal m v x) := by
  by_cases hv : v = 0
  · subst hv; simp
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal m v) :=
    (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv] at hsq
  exact hsq.congr (ae_of_all _ fun x ↦ by simp [smul_eq_mul, mul_comm])

private lemma hasDerivAt_neg_var_mul_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (fun t ↦ -(v : ℝ) * gaussianPDFReal m v t)
      ((x - m) * gaussianPDFReal m v x) x := by
  have h := (TauCeti.Probability.hasDerivAt_gaussianPDFReal m v x).const_mul (-(v : ℝ))
  have hv0 : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  convert h using 1; field_simp

private lemma hasDerivAt_neg_var_mul_add_mul_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (x : ℝ) :
    HasDerivAt (fun t ↦ -(v : ℝ) * (t + m) * gaussianPDFReal m v t)
      ((x ^ 2 - (m ^ 2 + (v : ℝ))) * gaussianPDFReal m v x) x := by
  have h1 : HasDerivAt (fun t ↦ -(v : ℝ) * (t + m)) (-(v : ℝ)) x := by
    simpa using ((hasDerivAt_id x).add_const m).const_mul (-(v : ℝ))
  have h := h1.mul (TauCeti.Probability.hasDerivAt_gaussianPDFReal m v x)
  have hv0 : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  convert h using 1; field_simp; ring

private lemma integral_Iic_zero_sub_mul_gaussianPDFReal (m c : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {g F : ℝ → ℝ} (hint : Integrable (fun x ↦ g x * gaussianPDFReal m v x))
    (hF : ∀ x, HasDerivAt F ((g x - c) * gaussianPDFReal m v x) x)
    (hlim : Tendsto F atBot (𝓝 0)) :
    ∫ x in Set.Iic 0, g x * gaussianPDFReal m v x =
      F 0 + c * cdf (gaussianReal 0 1) (-m / Real.sqrt (v : ℝ)) := by
  have hint_g := hint.integrableOn (s := Set.Iic 0)
  have hint_c := ((integrable_gaussianPDFReal m v).const_mul c).integrableOn (s := Set.Iic 0)
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ ↦ hF x)
    ((hint_g.sub hint_c).congr_fun (fun x _ ↦ by dsimp only [Pi.sub_apply]; ring)
      measurableSet_Iic) hlim
  have hsplit : ∫ x in Set.Iic 0, (g x - c) * gaussianPDFReal m v x =
      (∫ x in Set.Iic 0, g x * gaussianPDFReal m v x) -
        c * ∫ x in Set.Iic 0, gaussianPDFReal m v x := by
    rw [← integral_const_mul, ← integral_sub hint_g hint_c]
    exact setIntegral_congr_fun measurableSet_Iic fun x _ ↦ by ring
  rw [hsplit, integral_Iic_zero_gaussianPDFReal m hv, sub_zero] at hftc
  linarith

private lemma integral_Ioi_zero_sub_mul_gaussianPDFReal (m c : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {g F : ℝ → ℝ} (hint : Integrable (fun x ↦ g x * gaussianPDFReal m v x))
    (hF : ∀ x, HasDerivAt F ((g x - c) * gaussianPDFReal m v x) x)
    (hlim : Tendsto F atTop (𝓝 0)) :
    ∫ x in Set.Ioi 0, g x * gaussianPDFReal m v x =
      -F 0 + c * cdf (gaussianReal 0 1) (m / Real.sqrt (v : ℝ)) := by
  have hint_g := hint.integrableOn (s := Set.Ioi 0)
  have hint_c := ((integrable_gaussianPDFReal m v).const_mul c).integrableOn (s := Set.Ioi 0)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hF x)
    ((hint_g.sub hint_c).congr_fun (fun x _ ↦ by dsimp only [Pi.sub_apply]; ring)
      measurableSet_Ioi) hlim
  have hsplit : ∫ x in Set.Ioi 0, (g x - c) * gaussianPDFReal m v x =
      (∫ x in Set.Ioi 0, g x * gaussianPDFReal m v x) -
        c * ∫ x in Set.Ioi 0, gaussianPDFReal m v x := by
    rw [← integral_const_mul, ← integral_sub hint_g hint_c]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
  rw [hsplit, integral_Ioi_zero_gaussianPDFReal m hv, zero_sub] at hftc
  linarith

/-- Truncated Gaussian first moment on `(-∞, 0]`. -/
theorem integral_Iic_zero_mul_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x in Set.Iic 0, x * gaussianPDFReal m v x =
      m * cdf (gaussianReal 0 1) (-m / Real.sqrt (v : ℝ)) -
        (v : ℝ) * gaussianPDFReal m v 0 := by
  rw [integral_Iic_zero_sub_mul_gaussianPDFReal m m hv (integrable_mul_gaussianPDFReal m v)
    (hasDerivAt_neg_var_mul_gaussianPDFReal m hv)
    (by simpa [mul_zero] using (tendsto_gaussianPDFReal_atBot m hv).const_mul (-(v : ℝ)))]
  ring

/-- Truncated Gaussian first moment on `(0, ∞)`. -/
theorem integral_Ioi_zero_mul_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x in Set.Ioi 0, x * gaussianPDFReal m v x =
      m * cdf (gaussianReal 0 1) (m / Real.sqrt (v : ℝ)) +
        (v : ℝ) * gaussianPDFReal m v 0 := by
  rw [integral_Ioi_zero_sub_mul_gaussianPDFReal m m hv (integrable_mul_gaussianPDFReal m v)
    (hasDerivAt_neg_var_mul_gaussianPDFReal m hv)
    (by simpa [mul_zero] using (tendsto_gaussianPDFReal_atTop m hv).const_mul (-(v : ℝ)))]
  ring

/-- Truncated Gaussian second moment on `(-∞, 0]`. -/
theorem integral_Iic_zero_sq_mul_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x in Set.Iic 0, x ^ 2 * gaussianPDFReal m v x =
      (m ^ 2 + (v : ℝ)) * cdf (gaussianReal 0 1) (-m / Real.sqrt (v : ℝ)) -
        m * (v : ℝ) * gaussianPDFReal m v 0 := by
  have hlim : Tendsto (fun t ↦ -(v : ℝ) * (t + m) * gaussianPDFReal m v t) atBot (𝓝 0) := by
    have h1 := (tendsto_mul_gaussianPDFReal_atBot m hv).const_mul (-(v : ℝ))
    have h2 := (tendsto_gaussianPDFReal_atBot m hv).const_mul (-(v : ℝ) * m)
    simpa [mul_zero] using (h1.add h2).congr fun t ↦ by ring
  rw [integral_Iic_zero_sub_mul_gaussianPDFReal m (m ^ 2 + (v : ℝ)) hv
    (integrable_sq_mul_gaussianPDFReal m v) (hasDerivAt_neg_var_mul_add_mul_gaussianPDFReal m hv)
    hlim]
  ring

/-- Truncated Gaussian second moment on `(0, ∞)`. -/
theorem integral_Ioi_zero_sq_mul_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x in Set.Ioi 0, x ^ 2 * gaussianPDFReal m v x =
      (m ^ 2 + (v : ℝ)) * cdf (gaussianReal 0 1) (m / Real.sqrt (v : ℝ)) +
        m * (v : ℝ) * gaussianPDFReal m v 0 := by
  have hlim : Tendsto (fun t ↦ -(v : ℝ) * (t + m) * gaussianPDFReal m v t) atTop (𝓝 0) := by
    have h1 := (tendsto_mul_gaussianPDFReal_atTop m hv).const_mul (-(v : ℝ))
    have h2 := (tendsto_gaussianPDFReal_atTop m hv).const_mul (-(v : ℝ) * m)
    simpa [mul_zero] using (h1.add h2).congr fun t ↦ by ring
  rw [integral_Ioi_zero_sub_mul_gaussianPDFReal m (m ^ 2 + (v : ℝ)) hv
    (integrable_sq_mul_gaussianPDFReal m v) (hasDerivAt_neg_var_mul_add_mul_gaussianPDFReal m hv)
    hlim]
  ring

end TruncatedMoments

section BernoulliLaplacePosterior

/-- Posterior normalization constant `I_x = (1 - ρ) N(0; r, μ_r) + ρ (I_x⁻ + I_x⁺)`. -/
noncomputable def normConstIx (r μ_r ρ lam : ℝ) : ℝ :=
  (1 - ρ) * gaussianPDFReal r μ_r.toNNReal 0 + ρ * (ixMinus r μ_r lam + ixPlus r μ_r lam)

/-- Strict positivity of `normConstIx` for `0 < μ_r`, `0 < lam`, and `ρ ∈ (0, 1)`. -/
lemma normConstIx_pos (r : ℝ) {μ_r ρ lam : ℝ} (hμ : 0 < μ_r) (hlam : 0 < lam)
    (hρ : ρ ∈ Set.Ioo 0 1) : 0 < normConstIx r μ_r ρ lam := by
  have hv : μ_r.toNNReal ≠ 0 := by simpa [Real.toNNReal_eq_zero] using hμ
  have hg := gaussianPDFReal_pos r μ_r.toNNReal 0 hv
  exact add_pos (mul_pos (sub_pos.mpr hρ.2) hg)
    (mul_pos hρ.1 (add_pos (ixMinus_pos r hlam) (ixPlus_pos r hlam)))

private lemma gaussianPDFReal_zero_eq (r : ℝ) (μ : ℝ≥0) :
    gaussianPDFReal r μ 0 = gaussianPDFReal 0 μ r := by
  simp only [gaussianPDFReal, zero_sub, sub_zero, neg_sq]

/-- Connection between `varpi` and `normConstIx` evaluated at prior activity `ρ = 1 / 2`. -/
theorem varpi_eq_div_normConstIx_half (r μ_r lam : ℝ) :
    varpi r μ_r lam =
      (ixMinus r μ_r lam + ixPlus r μ_r lam) / (2 * normConstIx r μ_r (1 / 2) lam) := by
  rw [varpi, normConstIx, gaussianPDFReal_zero_eq]
  ring_nf

/-- Normalized marginal posterior probability measure combining the Dirac spike at `0` and the
Gaussian–Laplace continuous component. -/
noncomputable def bernoulliLaplacePosterior (r μ_r ρ lam : ℝ) : Measure ℝ :=
  let Ix := normConstIx r μ_r ρ lam
  ENNReal.ofReal ((1 - ρ) * gaussianPDFReal r μ_r.toNNReal 0 / Ix) • Measure.dirac 0 +
    volume.withDensity (fun x ↦
      ENNReal.ofReal (ρ * TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x *
        gaussianPDFReal r μ_r.toNNReal x / Ix))

/-- Closed-form marginal posterior mean `x̂`. -/
noncomputable def postMean (r μ_r ρ lam : ℝ) : ℝ :=
  let rM := rHatMinus r μ_r lam
  let rP := rHatPlus r μ_r lam
  let Ix := normConstIx r μ_r ρ lam
  ρ * (ixMinus r μ_r lam / Ix) *
      (rM - μ_r * gaussianPDFReal rM μ_r.toNNReal 0 /
        cdf (gaussianReal 0 1) (-rM / Real.sqrt μ_r)) +
    ρ * (ixPlus r μ_r lam / Ix) *
      (rP + μ_r * gaussianPDFReal rP μ_r.toNNReal 0 /
        cdf (gaussianReal 0 1) (rP / Real.sqrt μ_r))

/-- Closed-form marginal posterior second moment. -/
noncomputable def postSecondMoment (r μ_r ρ lam : ℝ) : ℝ :=
  let rM := rHatMinus r μ_r lam
  let rP := rHatPlus r μ_r lam
  let Ix := normConstIx r μ_r ρ lam
  ρ * (ixMinus r μ_r lam / Ix) *
      (rM ^ 2 + μ_r - rM * μ_r * gaussianPDFReal rM μ_r.toNNReal 0 /
        cdf (gaussianReal 0 1) (-rM / Real.sqrt μ_r)) +
    ρ * (ixPlus r μ_r lam / Ix) *
      (rP ^ 2 + μ_r + rP * μ_r * gaussianPDFReal rP μ_r.toNNReal 0 /
        cdf (gaussianReal 0 1) (rP / Real.sqrt μ_r))

/-- Closed-form marginal posterior variance `μ^x`. -/
noncomputable def postVar (r μ_r ρ lam : ℝ) : ℝ :=
  postSecondMoment r μ_r ρ lam - postMean r μ_r ρ lam ^ 2

private lemma density_cont_nonneg (r : ℝ) {μ_r ρ lam : ℝ} (hμ : 0 < μ_r) (hlam : 0 < lam)
    (hρ : ρ ∈ Set.Ioo 0 1) (x : ℝ) :
    0 ≤ ρ * TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x *
      gaussianPDFReal r μ_r.toNNReal x / normConstIx r μ_r ρ lam := by
  have hIx := normConstIx_pos r hμ hlam hρ
  have hl := TauCeti.Probability.laplacePDFReal_nonneg 0 lam⁻¹ x
  have hg := gaussianPDFReal_nonneg r μ_r.toNNReal x
  have hρ0 := hρ.1.le
  positivity

private lemma measurable_density_cont (r μ_r ρ lam : ℝ) :
    Measurable (fun x ↦ ρ * TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x *
      gaussianPDFReal r μ_r.toNNReal x / normConstIx r μ_r ρ lam) :=
  ((measurable_const.mul (TauCeti.Probability.measurable_laplacePDFReal 0 lam⁻¹)).mul
    (measurable_gaussianPDFReal r μ_r.toNNReal)).div_const _

private lemma integrable_bdd_mul_laplace {f : ℝ → ℝ} (hf : Integrable f) (lam : ℝ) :
    Integrable (fun x : ℝ ↦ f x * TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x) := by
  by_cases hlam : 0 < lam
  · exact (hf.bdd_mul (TauCeti.Probability.measurable_laplacePDFReal 0 lam⁻¹).aestronglyMeasurable
      (ae_of_all _ (laplacePDFReal_norm_le hlam))).congr (ae_of_all _ fun x ↦ mul_comm _ _)
  · have hzero : (fun x : ℝ ↦ f x * TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x) = 0 := by
      ext x; simp [TauCeti.Probability.laplacePDFReal_of_nonpos (inv_nonpos.mpr (not_lt.mp hlam))]
    rw [hzero]; exact integrable_zero ℝ ℝ volume

private lemma integrable_mul_laplace_mul_gaussian (r lam : ℝ) (μ : ℝ≥0) :
    Integrable (fun x : ℝ ↦
      x * (TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * gaussianPDFReal r μ x)) :=
  (integrable_bdd_mul_laplace (integrable_mul_gaussianPDFReal r μ) lam).congr
    (ae_of_all _ fun x ↦ by ring)

private lemma integrable_sq_mul_laplace_mul_gaussian (r lam : ℝ) (μ : ℝ≥0) :
    Integrable (fun x : ℝ ↦
      x ^ 2 * (TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * gaussianPDFReal r μ x)) :=
  (integrable_bdd_mul_laplace (integrable_sq_mul_gaussianPDFReal r μ) lam).congr
    (ae_of_all _ fun x ↦ by ring)

/-- For `0 < μ_r`, `0 < lam`, and `ρ ∈ (0, 1)`, `bernoulliLaplacePosterior r μ_r ρ lam` is a
genuine probability measure on `ℝ`. -/
theorem isProbabilityMeasure_bernoulliLaplacePosterior (r : ℝ) {μ_r ρ lam : ℝ} (hμ : 0 < μ_r)
    (hlam : 0 < lam) (hρ : ρ ∈ Set.Ioo 0 1) :
    IsProbabilityMeasure (bernoulliLaplacePosterior r μ_r ρ lam) := by
  constructor
  have hIx := normConstIx_pos r hμ hlam hρ
  have hnn := density_cont_nonneg r hμ hlam hρ
  have hint : Integrable (fun x ↦ ρ * TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x *
      gaussianPDFReal r μ_r.toNNReal x / normConstIx r μ_r ρ lam) :=
    ((integrable_laplacePDFReal_mul_gaussianPDFReal r lam μ_r.toNNReal).const_mul
      (ρ / normConstIx r μ_r ρ lam)).congr (ae_of_all _ fun x ↦ by ring)
  have hint_eq : ∫ x, ρ * TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x *
      gaussianPDFReal r μ_r.toNNReal x / normConstIx r μ_r ρ lam =
      ρ * (ixMinus r μ_r lam + ixPlus r μ_r lam) / normConstIx r μ_r ρ lam := by
    have hrw : (fun x ↦ ρ * TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x *
        gaussianPDFReal r μ_r.toNNReal x / normConstIx r μ_r ρ lam) =
        fun x ↦ (ρ / normConstIx r μ_r ρ lam) *
          (TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * gaussianPDFReal r μ_r.toNNReal x) := by
      ext x; ring
    rw [hrw, integral_const_mul, integral_laplacePDFReal_mul_gaussianPDFReal hμ hlam r]; ring
  have hcont_univ :
      (volume.withDensity (fun x ↦
          ENNReal.ofReal (ρ * TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x *
            gaussianPDFReal r μ_r.toNNReal x / normConstIx r μ_r ρ lam))) Set.univ =
        ENNReal.ofReal (ρ * (ixMinus r μ_r lam + ixPlus r μ_r lam) / normConstIx r μ_r ρ lam) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn), hint_eq]
  rw [bernoulliLaplacePosterior]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, hcont_univ]
  have hw0 : 0 ≤ (1 - ρ) * gaussianPDFReal r μ_r.toNNReal 0 / normConstIx r μ_r ρ lam :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hρ.2.le) (gaussianPDFReal_nonneg _ _ _)) hIx.le
  have hw1 : 0 ≤ ρ * (ixMinus r μ_r lam + ixPlus r μ_r lam) / normConstIx r μ_r ρ lam :=
    div_nonneg (mul_nonneg hρ.1.le (add_pos (ixMinus_pos r hlam) (ixPlus_pos r hlam)).le) hIx.le
  rw [← ENNReal.ofReal_add hw0 hw1, ← add_div, ← normConstIx, div_self hIx.ne', ENNReal.ofReal_one]

private lemma integral_bernoulliLaplacePosterior_of_zero {g : ℝ → ℝ} (hg0 : g 0 = 0)
    (r : ℝ) {μ_r ρ lam : ℝ} (hμ : 0 < μ_r) (hlam : 0 < lam) (hρ : ρ ∈ Set.Ioo 0 1)
    (hint : Integrable (fun x : ℝ ↦
      g x * (TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * gaussianPDFReal r μ_r.toNNReal x))) :
    ∫ x, g x ∂bernoulliLaplacePosterior r μ_r ρ lam =
      (ρ / normConstIx r μ_r ρ lam) *
        ((∫ x in Set.Iic 0, g x * (TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x *
            gaussianPDFReal r μ_r.toNNReal x)) +
          (∫ x in Set.Ioi 0, g x * (TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x *
            gaussianPDFReal r μ_r.toNNReal x))) := by
  have hmeas : AEMeasurable (fun x : ℝ ↦ ρ * TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x *
      gaussianPDFReal r μ_r.toNNReal x / normConstIx r μ_r ρ lam) volume :=
    (measurable_density_cont r μ_r ρ lam).aemeasurable
  have hnn := ae_of_all volume (density_cont_nonneg r hμ hlam hρ)
  have hint_dirac : Integrable g
      (ENNReal.ofReal ((1 - ρ) * gaussianPDFReal r μ_r.toNNReal 0 / normConstIx r μ_r ρ lam) •
        Measure.dirac 0) :=
    (integrable_dirac (by simp : ‖g 0‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top
  have hint_cont : Integrable g
      (volume.withDensity (fun x ↦ ENNReal.ofReal
        (ρ * TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x *
          gaussianPDFReal r μ_r.toNNReal x / normConstIx r μ_r ρ lam))) := by
    rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hmeas hnn]
    exact (hint.const_mul (ρ / normConstIx r μ_r ρ lam)).congr
      (ae_of_all _ fun x ↦ by simp only [smul_eq_mul]; ring)
  rw [bernoulliLaplacePosterior, integral_add_measure hint_dirac hint_cont,
    integral_smul_measure, integral_dirac, smul_eq_mul, hg0, mul_zero, zero_add,
    TauCeti.Probability.integral_withDensity_ofReal hmeas hnn]
  have hrw : (fun x : ℝ ↦ (ρ * TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x *
        gaussianPDFReal r μ_r.toNNReal x / normConstIx r μ_r ρ lam) • g x) =
      fun x : ℝ ↦ (ρ / normConstIx r μ_r ρ lam) *
        (g x * (TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x *
          gaussianPDFReal r μ_r.toNNReal x)) := by
    ext x; simp only [smul_eq_mul]; ring
  rw [hrw, integral_const_mul, ← integral_add_compl (s := Set.Iic 0) measurableSet_Iic hint,
    Set.compl_Iic]

private lemma memLp_id_bernoulliLaplacePosterior (r : ℝ) {μ_r ρ lam : ℝ} (hμ : 0 < μ_r)
    (hlam : 0 < lam) (hρ : ρ ∈ Set.Ioo 0 1) :
    MemLp (id : ℝ → ℝ) 2 (bernoulliLaplacePosterior r μ_r ρ lam) := by
  have := isProbabilityMeasure_bernoulliLaplacePosterior r hμ hlam hρ
  have hmeas : AEMeasurable (fun x : ℝ ↦ ρ * TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x *
      gaussianPDFReal r μ_r.toNNReal x / normConstIx r μ_r ρ lam) volume :=
    (measurable_density_cont r μ_r ρ lam).aemeasurable
  have hnn := ae_of_all volume (density_cont_nonneg r hμ hlam hρ)
  have hint_sq_cont : Integrable (fun x : ℝ ↦ x ^ 2)
      (volume.withDensity (fun x ↦ ENNReal.ofReal
        (ρ * TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x *
          gaussianPDFReal r μ_r.toNNReal x / normConstIx r μ_r ρ lam))) := by
    rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hmeas hnn]
    exact ((integrable_sq_mul_laplace_mul_gaussian r lam μ_r.toNNReal).const_mul
      (ρ / normConstIx r μ_r ρ lam)).congr (ae_of_all _ fun x ↦ by simp only [smul_eq_mul]; ring)
  have hint_sq_dirac : Integrable (fun x : ℝ ↦ x ^ 2)
      (ENNReal.ofReal ((1 - ρ) * gaussianPDFReal r μ_r.toNNReal 0 / normConstIx r μ_r ρ lam) •
        Measure.dirac 0) :=
    (integrable_dirac (f := fun x : ℝ ↦ x ^ 2) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) (bernoulliLaplacePosterior r μ_r ρ lam) := by
    rw [bernoulliLaplacePosterior]; exact hint_sq_dirac.add_measure hint_sq_cont
  exact (memLp_two_iff_integrable_sq (by fun_prop)).mpr (by simpa using hint_sq)

private lemma integral_bernoulliLaplacePosterior_split (r : ℝ) {μ_r ρ lam : ℝ} (hμ : 0 < μ_r)
    (hlam : 0 < lam) (hρ : ρ ∈ Set.Ioo 0 1) {g : ℝ → ℝ} (hg0 : g 0 = 0)
    (hint : Integrable (fun x : ℝ ↦
      g x * (TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * gaussianPDFReal r μ_r.toNNReal x)))
    {aM aP bM bP : ℝ}
    (hIic : ∫ x in Set.Iic 0, g x * gaussianPDFReal (rHatMinus r μ_r lam) μ_r.toNNReal x =
      aM * cdf (gaussianReal 0 1) (-rHatMinus r μ_r lam / Real.sqrt μ_r) -
        bM * gaussianPDFReal (rHatMinus r μ_r lam) μ_r.toNNReal 0)
    (hIoi : ∫ x in Set.Ioi 0, g x * gaussianPDFReal (rHatPlus r μ_r lam) μ_r.toNNReal x =
      aP * cdf (gaussianReal 0 1) (rHatPlus r μ_r lam / Real.sqrt μ_r) +
        bP * gaussianPDFReal (rHatPlus r μ_r lam) μ_r.toNNReal 0) :
    ∫ x, g x ∂bernoulliLaplacePosterior r μ_r ρ lam =
      ρ * (ixMinus r μ_r lam / normConstIx r μ_r ρ lam) *
          (aM - bM * gaussianPDFReal (rHatMinus r μ_r lam) μ_r.toNNReal 0 /
            cdf (gaussianReal 0 1) (-rHatMinus r μ_r lam / Real.sqrt μ_r)) +
        ρ * (ixPlus r μ_r lam / normConstIx r μ_r ρ lam) *
          (aP + bP * gaussianPDFReal (rHatPlus r μ_r lam) μ_r.toNNReal 0 /
            cdf (gaussianReal 0 1) (rHatPlus r μ_r lam / Real.sqrt μ_r)) := by
  have hcoe : (μ_r.toNNReal : ℝ) = μ_r := Real.coe_toNNReal μ_r hμ.le
  rw [integral_bernoulliLaplacePosterior_of_zero hg0 r hμ hlam hρ hint]
  let CM := lam / 2 * Real.exp (lam ^ 2 * μ_r / 2 + lam * r)
  let CP := lam / 2 * Real.exp (lam ^ 2 * μ_r / 2 - lam * r)
  have hM : ∫ x in Set.Iic 0,
      g x * (TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * gaussianPDFReal r μ_r.toNNReal x) =
      CM * (aM * cdf (gaussianReal 0 1) (-rHatMinus r μ_r lam / Real.sqrt μ_r) -
        bM * gaussianPDFReal (rHatMinus r μ_r lam) μ_r.toNNReal 0) := by
    rw [setIntegral_congr_fun measurableSet_Iic
        (g := fun x ↦ CM * (g x * gaussianPDFReal (rHatMinus r μ_r lam) μ_r.toNNReal x))
        (fun x hx ↦ by
          rw [laplacePDFReal_mul_gaussianPDFReal_of_nonpos hlam hx r μ_r.toNNReal, hcoe]
          dsimp only [CM]; ring),
      integral_const_mul, hIic]
  have hP : ∫ x in Set.Ioi 0,
      g x * (TauCeti.Probability.laplacePDFReal 0 lam⁻¹ x * gaussianPDFReal r μ_r.toNNReal x) =
      CP * (aP * cdf (gaussianReal 0 1) (rHatPlus r μ_r lam / Real.sqrt μ_r) +
        bP * gaussianPDFReal (rHatPlus r μ_r lam) μ_r.toNNReal 0) := by
    rw [setIntegral_congr_fun measurableSet_Ioi
        (g := fun x ↦ CP * (g x * gaussianPDFReal (rHatPlus r μ_r lam) μ_r.toNNReal x))
        (fun x (hx : 0 < x) ↦ by
          rw [laplacePDFReal_mul_gaussianPDFReal_of_nonneg hlam hx.le r μ_r.toNNReal, hcoe]
          dsimp only [CP]; ring),
      integral_const_mul, hIoi]
  have hPhiM : cdf (gaussianReal 0 1) (-rHatMinus r μ_r lam / Real.sqrt μ_r) ≠ 0 :=
    (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).ne'
  have hPhiP : cdf (gaussianReal 0 1) (rHatPlus r μ_r lam / Real.sqrt μ_r) ≠ 0 :=
    (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).ne'
  have hIxM :
      ixMinus r μ_r lam = CM * cdf (gaussianReal 0 1) (-rHatMinus r μ_r lam / Real.sqrt μ_r) := by
    simp [ixMinus, CM, mul_assoc]
  have hIxP :
      ixPlus r μ_r lam = CP * cdf (gaussianReal 0 1) (rHatPlus r μ_r lam / Real.sqrt μ_r) := by
    simp [ixPlus, CP, mul_assoc]
  rw [hM, hP, hIxM, hIxP]
  simp only [neg_div] at hPhiM ⊢
  field_simp [hPhiM, hPhiP]

/-- Exact posterior mean formula: `∫ x, x ∂(bernoulliLaplacePosterior r μ_r ρ lam) = postMean`. -/
theorem integral_id_bernoulliLaplacePosterior (r : ℝ) {μ_r ρ lam : ℝ} (hμ : 0 < μ_r)
    (hlam : 0 < lam) (hρ : ρ ∈ Set.Ioo 0 1) :
    ∫ x, x ∂bernoulliLaplacePosterior r μ_r ρ lam = postMean r μ_r ρ lam := by
  have hv : μ_r.toNNReal ≠ 0 := by simpa [Real.toNNReal_eq_zero] using hμ
  have hcoe : (μ_r.toNNReal : ℝ) = μ_r := Real.coe_toNNReal μ_r hμ.le
  rw [postMean]
  refine integral_bernoulliLaplacePosterior_split r hμ hlam hρ rfl
    (integrable_mul_laplace_mul_gaussian r lam μ_r.toNNReal) ?_ ?_
  · rw [integral_Iic_zero_mul_gaussianPDFReal _ hv, hcoe]
  · rw [integral_Ioi_zero_mul_gaussianPDFReal _ hv, hcoe]

/-- Exact posterior second-moment formula:
`∫ x, x ^ 2 ∂(bernoulliLaplacePosterior r μ_r ρ lam) = postSecondMoment r μ_r ρ lam`. -/
theorem integral_sq_bernoulliLaplacePosterior (r : ℝ) {μ_r ρ lam : ℝ} (hμ : 0 < μ_r)
    (hlam : 0 < lam) (hρ : ρ ∈ Set.Ioo 0 1) :
    ∫ x, x ^ 2 ∂bernoulliLaplacePosterior r μ_r ρ lam = postSecondMoment r μ_r ρ lam := by
  have hv : μ_r.toNNReal ≠ 0 := by simpa [Real.toNNReal_eq_zero] using hμ
  have hcoe : (μ_r.toNNReal : ℝ) = μ_r := Real.coe_toNNReal μ_r hμ.le
  rw [postSecondMoment]
  refine integral_bernoulliLaplacePosterior_split r hμ hlam hρ (by norm_num)
    (integrable_sq_mul_laplace_mul_gaussian r lam μ_r.toNNReal) ?_ ?_
  · rw [integral_Iic_zero_sq_mul_gaussianPDFReal _ hv, hcoe]
  · rw [integral_Ioi_zero_sq_mul_gaussianPDFReal _ hv, hcoe]

/-- Exact variance of `bernoulliLaplacePosterior r μ_r ρ lam` equals `postVar r μ_r ρ lam`. -/
theorem variance_id_bernoulliLaplacePosterior (r : ℝ) {μ_r ρ lam : ℝ} (hμ : 0 < μ_r)
    (hlam : 0 < lam) (hρ : ρ ∈ Set.Ioo 0 1) :
    variance id (bernoulliLaplacePosterior r μ_r ρ lam) = postVar r μ_r ρ lam := by
  have := isProbabilityMeasure_bernoulliLaplacePosterior r hμ hlam hρ
  have hmem := memLp_id_bernoulliLaplacePosterior r hμ hlam hρ
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply, id_eq]
  rw [integral_sq_bernoulliLaplacePosterior r hμ hlam hρ,
    integral_id_bernoulliLaplacePosterior r hμ hlam hρ, postVar]

/-- Nonnegativity of `postVar` for `0 < μ_r`, `0 < lam`, and `ρ ∈ (0, 1)`. -/
theorem postVar_nonneg (r : ℝ) {μ_r ρ lam : ℝ} (hμ : 0 < μ_r) (hlam : 0 < lam)
    (hρ : ρ ∈ Set.Ioo 0 1) : 0 ≤ postVar r μ_r ρ lam := by
  rw [← variance_id_bernoulliLaplacePosterior r hμ hlam hρ]
  exact variance_nonneg id _

end BernoulliLaplacePosterior

/-! ### 5. Algorithm 1 Scalar GAMP Step, Complex Reconstruction, and Active Support -/

section GampAlgorithm

/-- Output state of one linear GAMP measurement-and-input update. -/
@[ext]
structure GampStepOutput (L K M : Type*) where
  /-- Output linear-transform variance `μ^p`. -/
  muP : Matrix L M ℝ
  /-- Output linear-transform mean `p̂` with Onsager correction. -/
  pHat : Matrix L M ℝ
  /-- Marginal posterior output variance `μ^z`. -/
  muZ : Matrix L M ℝ
  /-- Marginal posterior output mean `ẑ`. -/
  zHat : Matrix L M ℝ
  /-- Inverse residual variance `μ^s`. -/
  muS : Matrix L M ℝ
  /-- Scaled output residual `ŝ`. -/
  sHat : Matrix L M ℝ
  /-- Input Gaussian message variance `μ^r`. -/
  muR : Matrix K M ℝ
  /-- Input Gaussian message mean `r̂`. -/
  rHat : Matrix K M ℝ

/-- Single scalar GAMP linear measurement-and-input update over finite observation rows `L`,
signal rows `K`, and antenna columns `M`. -/
noncomputable def gampScalarStep {L K M : Type*} [Fintype L] [Fintype K]
    (Y : Matrix L M ℝ) (A : Matrix L K ℝ) (xHat muX : Matrix K M ℝ)
    (sPrev : Matrix L M ℝ) (σSq : ℝ) : GampStepOutput L K M :=
  let muP : Matrix L M ℝ := fun n m ↦ ∑ j : K, (A n j) ^ 2 * muX j m
  let pHat : Matrix L M ℝ := fun n m ↦ ∑ j : K, A n j * xHat j m - muP n m * sPrev n m
  let muZ : Matrix L M ℝ := fun n m ↦ muP n m * σSq / (muP n m + σSq)
  let zHat : Matrix L M ℝ := fun n m ↦ (muP n m * Y n m + σSq * pHat n m) / (muP n m + σSq)
  let muS : Matrix L M ℝ := fun n m ↦ (muP n m - muZ n m) / (muP n m) ^ 2
  let sHat : Matrix L M ℝ := fun n m ↦ (zHat n m - pHat n m) / muP n m
  let muR : Matrix K M ℝ := fun j m ↦ (∑ n : L, (A n j) ^ 2 * muS n m)⁻¹
  let rHat : Matrix K M ℝ := fun j m ↦ xHat j m + muR j m * ∑ n : L, A n j * sHat n m
  { muP, pHat, muZ, zHat, muS, sHat, muR, rHat }

/-- Simplified closed form `μ^s_{nm} = (μ^p_{nm} + σ^2)⁻¹`. -/
theorem gampMuS_eq {L K M : Type*} [Fintype L] [Fintype K]
    (Y : Matrix L M ℝ) (A : Matrix L K ℝ) (xHat muX : Matrix K M ℝ)
    (sPrev : Matrix L M ℝ) (σSq : ℝ) (n : L) (m : M)
    (hmuP : (gampScalarStep Y A xHat muX sPrev σSq).muP n m ≠ 0)
    (hden : (gampScalarStep Y A xHat muX sPrev σSq).muP n m + σSq ≠ 0) :
    (gampScalarStep Y A xHat muX sPrev σSq).muS n m =
      ((gampScalarStep Y A xHat muX sPrev σSq).muP n m + σSq)⁻¹ := by
  dsimp only [gampScalarStep] at hmuP hden ⊢
  field_simp [hmuP, hden]; ring

/-- Simplified closed form `ŝ_{nm} = (y_{nm} - p̂_{nm}) / (μ^p_{nm} + σ^2)`. -/
theorem gampSHat_eq {L K M : Type*} [Fintype L] [Fintype K]
    (Y : Matrix L M ℝ) (A : Matrix L K ℝ) (xHat muX : Matrix K M ℝ)
    (sPrev : Matrix L M ℝ) (σSq : ℝ) (n : L) (m : M)
    (hmuP : (gampScalarStep Y A xHat muX sPrev σSq).muP n m ≠ 0)
    (hden : (gampScalarStep Y A xHat muX sPrev σSq).muP n m + σSq ≠ 0) :
    (gampScalarStep Y A xHat muX sPrev σSq).sHat n m =
      (Y n m - (gampScalarStep Y A xHat muX sPrev σSq).pHat n m) /
        ((gampScalarStep Y A xHat muX sPrev σSq).muP n m + σSq) := by
  dsimp only [gampScalarStep] at hmuP hden ⊢
  field_simp [hmuP, hden]; ring

/-- Positivity of the scalar GAMP variance updates `muP`, `muZ`, `muS`, and `muR` when `σSq > 0`,
`muX > 0`, and every row and column of `A` has a nonzero entry. -/
theorem gampScalarStep_pos {L K M : Type*} [Fintype L] [Fintype K]
    (Y : Matrix L M ℝ) (A : Matrix L K ℝ) (xHat muX : Matrix K M ℝ)
    (sPrev : Matrix L M ℝ) {σSq : ℝ} (hσ : 0 < σSq)
    (hmuX : ∀ j m, 0 < muX j m)
    (hrow : ∀ n : L, ∃ j : K, A n j ≠ 0) (hcol : ∀ j : K, ∃ n : L, A n j ≠ 0) :
    let out := gampScalarStep Y A xHat muX sPrev σSq
    (∀ n m, 0 < out.muP n m) ∧ (∀ n m, 0 < out.muZ n m) ∧
      (∀ n m, 0 < out.muS n m) ∧ (∀ j m, 0 < out.muR j m) := by
  intro out
  have hP : ∀ n m, 0 < out.muP n m := fun n m ↦ by
    obtain ⟨j, hj⟩ := hrow n
    refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (sq_nonneg _) (hmuX k m).le)
      ⟨j, Finset.mem_univ j, mul_pos (sq_pos_of_ne_zero hj) (hmuX j m)⟩
  have hZ : ∀ n m, 0 < out.muZ n m := fun n m ↦
    div_pos (mul_pos (hP n m) hσ) (add_pos (hP n m) hσ)
  have hS : ∀ n m, 0 < out.muS n m := fun n m ↦ by
    rw [gampMuS_eq Y A xHat muX sPrev σSq n m (hP n m).ne' (add_pos (hP n m) hσ).ne']
    exact inv_pos.mpr (add_pos (hP n m) hσ)
  have hR : ∀ j m, 0 < out.muR j m := fun j m ↦ by
    obtain ⟨n, hn⟩ := hcol j
    refine inv_pos.mpr (Finset.sum_pos' (fun i _ ↦ mul_nonneg (sq_nonneg _) (hS i m).le)
      ⟨n, Finset.mem_univ n, mul_pos (sq_pos_of_ne_zero hn) (hS n m)⟩)
  exact ⟨hP, hZ, hS, hR⟩

/-- Complex angular-domain channel matrix reconstructed from its real/imaginary halves. -/
def reconstructComplexMatrix {K : ℕ} {V : Type*} (X : Matrix (Bool × Fin K) V ℝ) :
    Matrix (Fin K) V ℂ :=
  fun j m ↦ ⟨X (false, j) m, X (true, j) m⟩

/-- Entrywise squared norm of `reconstructComplexMatrix` is the sum of squared real and
imaginary parts. -/
lemma normSq_reconstructComplexMatrix {K : ℕ} {V : Type*} (X : Matrix (Bool × Fin K) V ℝ)
    (j : Fin K) (m : V) :
    ‖reconstructComplexMatrix X j m‖ ^ 2 = (X (false, j) m) ^ 2 + (X (true, j) m) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [reconstructComplexMatrix, sq]

/-- Hard-decision active codeword support set `𝒳 = { i : ‖x_{i,:}‖^2 > υ }`. -/
noncomputable def activeSupport {K : ℕ} {V : Type*} [Fintype V] (XHat : Matrix (Fin K) V ℂ)
    (υ : ℝ) : Finset (Fin K) :=
  Finset.univ.filter fun i ↦ υ < ∑ m : V, ‖XHat i m‖ ^ 2

/-- Membership characterization for `activeSupport`. -/
@[simp]
lemma mem_activeSupport_iff {K : ℕ} {V : Type*} [Fintype V] (XHat : Matrix (Fin K) V ℂ)
    (υ : ℝ) (i : Fin K) :
    i ∈ activeSupport XHat υ ↔ υ < ∑ m : V, ‖XHat i m‖ ^ 2 := by
  simp [activeSupport]

/-- Non-degenerate 2×2 witness on `upaGridGraph 2 2` verifying:
- genuine 4-neighbor grid adjacency `(0, 0) ~ (0, 1)`, `(0, 0) ~ (1, 0)` and non-adjacency
  `(0, 0) ≁ (1, 1)`;
- `varpi ∈ (0, 1)`, MRF corner update `kappaUpdateOn`, `rhoUpdateOn ∈ (0, 1)`;
- `0 < normConstIx`, `IsProbabilityMeasure (bernoulliLaplacePosterior ...)`, `0 ≤ postVar`;
- nontrivial active support subset `{0} ⊂ Finset.univ` on reconstructed `Fin 2 × Fin 2` channels.
-/
theorem twoByTwo_bayesianMRF_witness :
    let G := upaGridGraph 2 2
    let r : ℝ := 1
    let μ_r : ℝ := 1
    let lam : ℝ := 1
    let α : ℝ := 2 / 5
    let β : ℝ := 2 / 5
    let w := varpi r μ_r lam
    let κ0 : MRFDir → ℝ := fun _ ↦ 1 / 2
    let κCornerR := kappaUpdateOn {.right, .bottom} w w κ0 α β
    let ρ := rhoUpdateOn (activeDirs 2 2 (0, 0)) w (fun _ ↦ κCornerR) α
    let X : Matrix (Bool × Fin 2) (Fin 2 × Fin 2) ℝ :=
      Matrix.of fun j m ↦ if j.2 = 0 then (if m = (0, 0) then 1 else 0) else 0
    G.Adj (0, 0) (0, 1) ∧ G.Adj (0, 0) (1, 0) ∧ ¬ G.Adj (0, 0) (1, 1) ∧
      w ∈ Set.Ioo 0 1 ∧
      κCornerR ∈ Set.Ioo 0 1 ∧
      ρ ∈ Set.Ioo 0 1 ∧
      0 < normConstIx r μ_r ρ lam ∧
      IsProbabilityMeasure (bernoulliLaplacePosterior r μ_r ρ lam) ∧
      0 ≤ postVar r μ_r ρ lam ∧
      activeSupport (reconstructComplexMatrix X) (1 / 2) = {0} := by
  intro G r μ_r lam α β w κ0 κCornerR ρ X
  have hμ : 0 < μ_r := by dsimp [μ_r]; norm_num
  have hlam : 0 < lam := by dsimp [lam]; norm_num
  have hw : w ∈ Set.Ioo 0 1 := varpi_mem_Ioo r hμ hlam
  have hκ0 : ∀ k ∈ ({.right, .bottom} : Finset MRFDir), κ0 k ∈ Set.Ioo 0 1 := fun _ _ ↦ by
    norm_num [κ0]
  have hκ : κCornerR ∈ Set.Ioo 0 1 := kappaUpdateOn_mem_Ioo _ hw hw hκ0 α β
  have hρ : ρ ∈ Set.Ioo 0 1 := rhoUpdateOn_mem_Ioo _ hw (fun _ _ ↦ hκ) α
  have hIx : 0 < normConstIx r μ_r ρ lam := normConstIx_pos r hμ hlam hρ
  have hprob := isProbabilityMeasure_bernoulliLaplacePosterior r hμ hlam hρ
  have hvar : 0 ≤ postVar r μ_r ρ lam := postVar_nonneg r hμ hlam hρ
  have hsupp : activeSupport (reconstructComplexMatrix X) (1 / 2) = {0} := by
    ext i
    fin_cases i
    · rw [mem_activeSupport_iff, Finset.mem_singleton]
      refine iff_of_true ?_ rfl
      simp [X, normSq_reconstructComplexMatrix, Fintype.sum_prod_type, Fin.sum_univ_two]
      norm_num
    · rw [mem_activeSupport_iff, Finset.mem_singleton]
      refine iff_of_false (not_lt.mpr ?_) (by decide)
      simp [X, normSq_reconstructComplexMatrix]
  refine ⟨by decide, by decide, by decide, hw, hκ, hρ, hIx, hprob, hvar, hsupp⟩

end GampAlgorithm

end Papers.arxiv_2202_08096
