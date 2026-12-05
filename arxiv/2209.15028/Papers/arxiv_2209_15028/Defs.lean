module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ibrahim Ekren, Xin Zhang,
   "A smooth variational principle on Wasserstein space", arXiv:2209.15028,
   https://arxiv.org/abs/2209.15028, DOI: https://doi.org/10.1090/proc/16466. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.LionsDerivative
public import PaperLib.MeasureTheory.OptimalTransport.SphericalSlicedWasserstein
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Barycenter
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
import TauCeti.Probability.Distributions.Gaussian.Sum
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Definitions for the Smooth Variational Principle on Wasserstein Space

This module defines the canonical quadratic Wasserstein space $\mathcal{P}_2(\mathbb{R}^k)$,
the half-squared 2-Wasserstein distance, directional projections along unit vectors on
$\mathcal{S}^{k-1}$, the sliced Wasserstein distance $SW_2$, Gaussian convolution regularization
$\mu^\sigma = \mu * \mathcal{N}_\sigma$, the regularized sliced Wasserstein distance
$SW_2^\sigma$, the parabolic gauge function $\rho_\sigma$, and Lions $L$-differentiability on
$\mathcal{P}_2(\mathbb{R}^k)$.

## Main declarations

- `Papers.arxiv_2209_15028.P2`: quadratic Wasserstein space $\mathcal{P}_2(\mathbb{R}^k)$ on
  `EuclideanSpace ℝ (Fin k)`.
- `Papers.arxiv_2209_15028.wassersteinSq`: half-squared 2-Wasserstein distance
  $W_2(\mu, \nu)^2 = \inf_{\pi \in \Pi(\mu, \nu)} \int \frac{1}{2} \|x - y\|^2 \, d\pi(x, y)$.
- `Papers.arxiv_2209_15028.projMap`, `Papers.arxiv_2209_15028.projMeasure`,
  `Papers.arxiv_2209_15028.sphereMeasure`: linear directional projections
  $P_\theta(x) = x^\top \theta$, projected measures $\mu_\theta = P_\theta \# \mu$, and the
  uniform spherical measure on $\mathcal{S}^{k-1}$.
- `Papers.arxiv_2209_15028.slicedWassersteinSq`,
  `Papers.arxiv_2209_15028.slicedWassersteinDist`: sliced 2-Wasserstein distance $SW_2$.
- `Papers.arxiv_2209_15028.gaussianLaw`, `Papers.arxiv_2209_15028.gaussianConv`,
  `Papers.arxiv_2209_15028.regSlicedWassersteinSq`,
  `Papers.arxiv_2209_15028.regSlicedWassersteinDist`: Gaussian convolution regularization and
  regularized sliced Wasserstein distance $SW_2^\sigma$.
- `Papers.arxiv_2209_15028.gaugeFunc`: parabolic gauge function
  $\rho_\sigma((s, \mu), (t, \nu)) = |t - s|^2 + SW_2^\sigma(\mu, \nu)^2$.
- `Papers.arxiv_2209_15028.IsLDifferentiableAt`,
  `Papers.arxiv_2209_15028.IsLDifferentiable`: $L$-differentiability at a measure and on
  $\mathcal{P}_2(\mathbb{R}^k)$.

## Source correspondence

- `main.tex` (`arXiv:2209.15028`, Section 1.1 & Section 2):
  - : `wassersteinSq`, `wassersteinSq_eq_sInf_coupling`.
  - Section 1.1 Definition 1.1: `IsLDifferentiableAt`, `IsLDifferentiable`.
  - Section 2 sliced Wasserstein & Gaussian regularization: `projMap`, `projMeasure`,
    `sphereMeasure`, `slicedWassersteinSq`, `slicedWassersteinDist`, `gaussianLaw`,
    `gaussianConv`, `toMeasure_projMeasure_gaussianConv`, `regSlicedWassersteinSq`,
    `regSlicedWassersteinDist`, `gaugeFunc`.
  - : `sphereConstant`, `integral_inner_sq_sphereMeasure`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2209_15028

/-! ### Quadratic Wasserstein space and half-squared Wasserstein cost -/

/-- The quadratic Wasserstein space $\mathcal{P}_2(\mathbb{R}^k)$ of Borel probability measures on
$\mathbb{R}^k$ with finite second moment, realized on `TauCeti.WassersteinSpace 2`. -/
abbrev P2 (k : ℕ) :=
  TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin k))

/-- The underlying Borel measure on $\mathbb{R}^k$ of a point in $\mathcal{P}_2(\mathbb{R}^k)$. -/
abbrev toMeasure {k : ℕ} (μ : P2 k) : Measure (EuclideanSpace ℝ (Fin k)) :=
  ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) : Measure (EuclideanSpace ℝ (Fin k)))

/-- Definitional equation for `toMeasure`. -/
theorem toMeasure_def {k : ℕ} (μ : P2 k) :
    toMeasure μ =
      ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k))) : Measure (EuclideanSpace ℝ (Fin k))) :=
  rfl

instance instIsProbabilityMeasure_toMeasure {k : ℕ} (μ : P2 k) :
    IsProbabilityMeasure (toMeasure μ) :=
  (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin k))).2

private lemma memLp_id_of_hasFiniteMoment {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {ν : Measure E} [IsFiniteMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    MemLp (fun x : E ↦ x) 2 ν := by
  rw [TauCeti.hasFiniteMoment_def] at hν
  obtain ⟨x₀, hx₀⟩ := hν
  have hm_sub : AEStronglyMeasurable (fun x : E ↦ x - x₀) ν :=
    (continuous_id.sub continuous_const).aestronglyMeasurable
  have h0 : MemLp (fun x : E ↦ x - x₀) 2 ν := by
    refine (memLp_congr_eNorm hm_sub
      (measurable_edist_right.comp_aemeasurable measurable_id.aemeasurable).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)).2 hx₀
    simp only [Function.comp_apply, id_eq, edist_dist, dist_eq_norm', eNorm_eq_self,
      ofReal_norm]
  have hsum : MemLp (fun x : E ↦ (x - x₀) + x₀) 2 ν := h0.add (memLp_const x₀)
  simpa only [sub_add_cancel] using hsum

/-- Every measure in $\mathcal{P}_2(\mathbb{R}^k)$ has square-integrable Euclidean norm. -/
theorem integrable_norm_sq_toMeasure {k : ℕ} (μ : P2 k) :
    Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦ ‖x‖ ^ 2) (toMeasure μ) := by
  have hmem := memLp_id_of_hasFiniteMoment μ.hasFiniteMoment
  simpa using hmem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

/-- The half-squared 2-Wasserstein distance $W_2(\mu, \nu)^2 = \frac{1}{2} d_{W_2}(\mu, \nu)^2$
matching the $\frac{1}{2} |x - y|^2$ cost normalization. -/
def wassersteinSq {k : ℕ} (μ ν : P2 k) : ℝ :=
  (1 / 2 : ℝ) * dist μ ν ^ 2

/-- Definitional equation for `wassersteinSq`. -/
theorem wassersteinSq_def {k : ℕ} (μ ν : P2 k) :
    wassersteinSq μ ν = (1 / 2 : ℝ) * dist μ ν ^ 2 := by
  unfold wassersteinSq; rfl

/-- `wassersteinSq` is always nonnegative. -/
theorem wassersteinSq_nonneg {k : ℕ} (μ ν : P2 k) : 0 ≤ wassersteinSq μ ν := by
  rw [wassersteinSq_def]
  positivity

/-- `wassersteinSq` is symmetric. -/
theorem wassersteinSq_comm {k : ℕ} (μ ν : P2 k) :
    wassersteinSq μ ν = wassersteinSq ν μ := by
  rw [wassersteinSq_def, wassersteinSq_def, dist_comm]

/-- `wassersteinSq` vanishes if and only if $\mu = \nu$. -/
@[simp, grind =]
theorem wassersteinSq_eq_zero_iff {k : ℕ} {μ ν : P2 k} :
    wassersteinSq μ ν = 0 ↔ μ = ν := by
  rw [wassersteinSq_def]
  constructor
  · intro h
    have hd : dist μ ν = 0 := by nlinarith [sq_nonneg (dist μ ν)]
    exact dist_eq_zero.mp hd
  · rintro rfl
    simp

/-- `wassersteinSq` equals the infimum of $\int \frac{1}{2} \|x - y\|^2 \, d\pi(x, y)$ over all
couplings $\pi \in \Pi(\mu, \nu)$. -/
theorem wassersteinSq_eq_sInf_coupling {k : ℕ} (μ ν : P2 k) :
    wassersteinSq μ ν =
      sInf {c : ℝ | ∃ π : Measure (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)),
        TauCeti.IsCoupling π (toMeasure μ) (toMeasure ν) ∧
          c = ∫ z, (1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2 ∂π} := by
  have hle : ∀ c ∈ {c : ℝ | ∃ π, TauCeti.IsCoupling π (toMeasure μ) (toMeasure ν) ∧
      c = ∫ z, (1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2 ∂π}, wassersteinSq μ ν ≤ c := by
    rintro c ⟨π, hπ, rfl⟩
    rw [wassersteinSq_def, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (TauCeti.WassersteinSpace.dist_sq_le_integral hπ) (by norm_num)
  have hne : {c : ℝ | ∃ π, TauCeti.IsCoupling π (toMeasure μ) (toMeasure ν) ∧
      c = ∫ z, (1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2 ∂π}.Nonempty :=
    ⟨_, (toMeasure μ).prod (toMeasure ν), TauCeti.isCoupling_prod _ _, rfl⟩
  refine le_antisymm (le_csInf hne hle) ?_
  obtain ⟨π, hπ⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow (toMeasure μ) (toMeasure ν) 2
  have hπ' : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) π
      (toMeasure μ) (toMeasure ν) := by simpa using hπ
  have hmem : (∫ z, (1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2 ∂π) ∈
      {c : ℝ | ∃ π, TauCeti.IsCoupling π (toMeasure μ) (toMeasure ν) ∧
        c = ∫ z, (1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2 ∂π} := ⟨π, hπ'.1, rfl⟩
  have hbdd : BddBelow {c : ℝ | ∃ π, TauCeti.IsCoupling π (toMeasure μ) (toMeasure ν) ∧
      c = ∫ z, (1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2 ∂π} :=
    ⟨0, fun _ hc ↦ (wassersteinSq_nonneg μ ν).trans (hle _ hc)⟩
  calc sInf {c : ℝ | ∃ π, TauCeti.IsCoupling π (toMeasure μ) (toMeasure ν) ∧
          c = ∫ z, (1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2 ∂π}
      ≤ ∫ z, (1 / 2 : ℝ) * ‖z.1 - z.2‖ ^ 2 ∂π := csInf_le hbdd hmem
    _ = (1 / 2 : ℝ) * ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π := integral_const_mul _ _
    _ = wassersteinSq μ ν := by
        rw [wassersteinSq_def, TauCeti.WassersteinSpace.dist_sq_eq_integral hπ']

/-! ### Directional projections, uniform spherical measure, and sliced Wasserstein distance -/

/-- Orthogonal projection onto direction $\theta \in \mathbb{R}^k$:
$P_\theta(x) = \langle x, \theta \rangle$. -/
def projMap {k : ℕ} (θ : EuclideanSpace ℝ (Fin k)) (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ⟪x, θ⟫

/-- Definitional equation for `projMap`. -/
theorem projMap_def {k : ℕ} (θ x : EuclideanSpace ℝ (Fin k)) :
    projMap θ x = ⟪x, θ⟫ := by
  unfold projMap; rfl

/-- `projMap θ` is measurable. -/
@[fun_prop]
theorem measurable_projMap {k : ℕ} (θ : EuclideanSpace ℝ (Fin k)) :
    Measurable (projMap θ) := by
  unfold projMap
  fun_prop

/-- `projMap θ` is `1`-Lipschitz whenever $\|\theta\| \le 1$. -/
theorem lipschitzWith_projMap {k : ℕ} {θ : EuclideanSpace ℝ (Fin k)} (hθ : ‖θ‖ ≤ 1) :
    LipschitzWith 1 (projMap θ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [projMap_def, projMap_def, Real.dist_eq, ← inner_sub_left, NNReal.coe_one, one_mul,
    dist_eq_norm]
  exact (abs_real_inner_le_norm (x - y) θ).trans
    (mul_le_of_le_one_right (norm_nonneg _) hθ)

/-- Pushforward measure $\mu_\theta = P_\theta \# \mu$ on $\mathbb{R}$ as an element of
$\mathcal{P}_2(\mathbb{R})$. -/
def projMeasure {k : ℕ} (θ : EuclideanSpace ℝ (Fin k)) (μ : P2 k) :
    TauCeti.WassersteinSpace 2 ℝ :=
  let _ : IsProbabilityMeasure ((toMeasure μ).map (projMap θ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_projMap θ).aemeasurable).2 inferInstance
  TauCeti.WassersteinSpace.mk ((toMeasure μ).map (projMap θ)).toProbabilityMeasure
    (by
      rw [Measure.coe_toProbabilityMeasure]
      have hid : MemLp (fun x : EuclideanSpace ℝ (Fin k) ↦ x) 2 (toMeasure μ) :=
        memLp_id_of_hasFiniteMoment μ.hasFiniteMoment
      have hmem : MemLp (projMap θ) 2 (toMeasure μ) := by
        refine (hid.norm.const_mul ‖θ‖).mono' (measurable_projMap θ).aestronglyMeasurable
          (.of_forall fun x ↦ ?_)
        rw [projMap_def, Real.norm_eq_abs, mul_comm]
        exact abs_real_inner_le_norm x θ
      rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist (measurable_projMap θ).aemeasurable 0]
      exact (memLp_congr_eNorm (measurable_projMap θ).aestronglyMeasurable
        (measurable_edist_left.comp_aemeasurable
          (measurable_projMap θ).aemeasurable).aestronglyMeasurable
        (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).1 hmem)

/-- Underlying measure of `projMeasure θ μ` is `(toMeasure μ).map (projMap θ)`. -/
@[simp, grind =]
theorem toMeasure_projMeasure {k : ℕ} (θ : EuclideanSpace ℝ (Fin k)) (μ : P2 k) :
    ((projMeasure θ μ : ProbabilityMeasure ℝ) : Measure ℝ) = (toMeasure μ).map (projMap θ) := by
  unfold projMeasure
  rw [TauCeti.WassersteinSpace.coe_mk, Measure.coe_toProbabilityMeasure]

/-- The uniform probability measure on the unit sphere $\mathcal{S}^{k-1} \subset \mathbb{R}^k$. -/
def sphereMeasure (k : ℕ) : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :=
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k))

/-- Definitional equation for `sphereMeasure`. -/
theorem sphereMeasure_def (k : ℕ) :
    sphereMeasure k = TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k)) := by
  unfold sphereMeasure; rfl

instance instIsFiniteMeasure_sphereMeasure (k : ℕ) : IsFiniteMeasure (sphereMeasure k) := by
  rw [sphereMeasure_def]
  infer_instance

instance instIsProbabilityMeasure_sphereMeasure (k : ℕ) [NeZero k] :
    IsProbabilityMeasure (sphereMeasure k) := by
  rw [sphereMeasure_def]
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) := by
    have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne k))
    infer_instance
  infer_instance

/-- Isotropic spherical constant $\kappa = 1/k$ for $k \ge 1$ (and $1$ for $k = 0$) satisfying
$\int_{\mathcal{S}^{k-1}} |\theta^\top x|^2 \, d\theta = \kappa |x|^2$. -/
def sphereConstant (k : ℕ) : ℝ :=
  if k = 0 then 1 else (k : ℝ)⁻¹

/-- `sphereConstant k` lies in $(0, 1]$. -/
theorem sphereConstant_pos (k : ℕ) : 0 < sphereConstant k := by
  unfold sphereConstant
  split_ifs with hk
  · exact zero_lt_one
  · positivity

theorem sphereConstant_le_one (k : ℕ) : sphereConstant k ≤ 1 := by
  unfold sphereConstant
  split_ifs with hk
  · exact le_rfl
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)

/-- Isotropic second-moment identity on $\mathcal{S}^{k-1}$:
$\int_{\mathcal{S}^{k-1}} |\theta^\top x|^2 \, d\theta = \kappa |x|^2$. -/
theorem integral_inner_sq_sphereMeasure {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      projMap (θ : EuclideanSpace ℝ (Fin k)) x ^ 2 ∂sphereMeasure k =
      sphereConstant k * ‖x‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    simp [projMap_def]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk2
    · have : NeZero 1 := ⟨one_ne_zero⟩
      have hterm : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
          projMap (θ : EuclideanSpace ℝ (Fin 1)) x ^ 2 = ‖x‖ ^ 2 := fun θ ↦ by
        have hθ : ‖(θ : EuclideanSpace ℝ (Fin 1))‖ = 1 := by simp
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs,
          Real.norm_eq_abs, abs_abs] at hθ
        have hx0 : ‖x‖ = |x.ofLp 0| := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs,
            Real.norm_eq_abs, abs_abs]
        rw [projMap_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one,
          hx0, star_trivial, mul_pow, ← sq_abs ((θ : EuclideanSpace ℝ (Fin 1)).ofLp 0),
          ← sq_abs (x.ofLp 0), hθ, one_pow, one_mul]
      simp_rw [hterm]
      rw [integral_const, probReal_univ, one_smul]
      simp [sphereConstant]
    · have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
      have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := hfin.symm ▸ hk2
      have hsp := MeasureTheory.integral_abs_inner_rpow_uniformSphereMeasure
        (E := EuclideanSpace ℝ (Fin k)) hd (p := 2) (by norm_num) x
      rw [hfin, MeasureTheory.sphericalMomentConst_two_exponent hk2] at hsp
      have hk0 : k ≠ 0 := hk.ne'
      simp_rw [sphereMeasure_def, projMap_def, real_inner_comm, Real.rpow_two, sq_abs] at hsp ⊢
      have hk_eq : sphereConstant k = 1 / (k : ℝ) := by simp [sphereConstant, hk0]
      rw [hk_eq]
      exact hsp

/-- Polarization identity for spherical second moments on $\mathcal{S}^{k-1}$:
$\int_{\mathcal{S}^{k-1}} \langle \theta, u \rangle \langle \theta, v \rangle \, d\theta =
\kappa \langle u, v \rangle$. -/
theorem integral_inner_mul_inner_sphereMeasure {k : ℕ}
    (u v : EuclideanSpace ℝ (Fin k)) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      ⟪(θ : EuclideanSpace ℝ (Fin k)), u⟫ * ⟪(θ : EuclideanSpace ℝ (Fin k)), v⟫
      ∂sphereMeasure k =
      sphereConstant k * ⟪u, v⟫ := by
  have hint (w : EuclideanSpace ℝ (Fin k)) :
      Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
        projMap (θ : EuclideanSpace ℝ (Fin k)) w ^ 2) (sphereMeasure k) := by
    refine Integrable.of_bound
      ((continuous_inner.comp (continuous_const.prodMk continuous_subtype_val)).pow 2
        |>.aestronglyMeasurable) (‖w‖ ^ 2) (.of_forall fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), projMap_def]
    have hθ : ‖(θ : EuclideanSpace ℝ (Fin k))‖ = 1 := by simp
    have habs : |⟪w, (θ : EuclideanSpace ℝ (Fin k))⟫| ≤ ‖w‖ := by
      simpa [hθ] using abs_real_inner_le_norm w (θ : EuclideanSpace ℝ (Fin k))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hpol_id (θ : EuclideanSpace ℝ (Fin k)) :
      ⟪θ, u⟫ * ⟪θ, v⟫ =
        (1 / 4 : ℝ) * (projMap θ (u + v) ^ 2 - projMap θ (u - v) ^ 2) := by
    rw [projMap_def, projMap_def, inner_add_left, inner_sub_left, real_inner_comm u θ,
      real_inner_comm v θ]
    ring
  have hpol_norm : ⟪u, v⟫ = (1 / 4 : ℝ) * (‖u + v‖ ^ 2 - ‖u - v‖ ^ 2) := by
    rw [norm_add_sq_real, norm_sub_sq_real]
    ring
  simp_rw [hpol_id]
  rw [integral_const_mul, integral_sub (hint (u + v)) (hint (u - v)),
    integral_inner_sq_sphereMeasure, integral_inner_sq_sphereMeasure, hpol_norm]
  ring

/-- Matrix outer-product identity:
$\int_{\mathcal{S}^{k-1}} \theta_i \theta_j \, d\theta = \kappa \delta_{ij}$. -/
theorem integral_sphere_mul_eq_sphereConstant_mul_one {k : ℕ} (i j : Fin k) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      (θ : EuclideanSpace ℝ (Fin k)).ofLp i *
        (θ : EuclideanSpace ℝ (Fin k)).ofLp j ∂sphereMeasure k =
      sphereConstant k * (1 : Matrix (Fin k) (Fin k) ℝ) i j := by
  let ei : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i (1 : ℝ)
  let ej : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single j (1 : ℝ)
  have h1 : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      (θ : EuclideanSpace ℝ (Fin k)).ofLp i * (θ : EuclideanSpace ℝ (Fin k)).ofLp j =
        ⟪(θ : EuclideanSpace ℝ (Fin k)), ei⟫ * ⟪(θ : EuclideanSpace ℝ (Fin k)), ej⟫ := by
    intro θ
    simp [ei, ej, EuclideanSpace.inner_single_right]
  have h2 : ⟪ei, ej⟫ = (1 : Matrix (Fin k) (Fin k) ℝ) i j := by
    dsimp only [ei, ej]
    rw [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul,
      EuclideanSpace.single, WithLp.ofLp_toLp, Matrix.one_apply]
    simp [PiLp.single_apply]
  simp_rw [h1]
  rw [integral_inner_mul_inner_sphereMeasure, h2]

/-- Operator outer-product identity:
$\int_{\mathcal{S}^{k-1}} \theta \theta^\top \, d\theta = \kappa \, \mathrm{id}$. -/
theorem integral_smulRight_innerSL_sphereMeasure (k : ℕ) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      ContinuousLinearMap.smulRight
        (innerSL ℝ (θ : EuclideanSpace ℝ (Fin k))) (θ : EuclideanSpace ℝ (Fin k))
      ∂sphereMeasure k =
      sphereConstant k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) := by
  have hint : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
      ContinuousLinearMap.smulRight
        (innerSL ℝ (θ : EuclideanSpace ℝ (Fin k))) (θ : EuclideanSpace ℝ (Fin k)))
      (sphereMeasure k) := by
    have hcont : Continuous fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
        ContinuousLinearMap.smulRight
          (innerSL ℝ (θ : EuclideanSpace ℝ (Fin k))) (θ : EuclideanSpace ℝ (Fin k)) := by
      rw [continuous_clm_apply]
      intro v
      simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      exact (Continuous.inner (𝕜 := ℝ) continuous_subtype_val
        (continuous_const (y := v))).smul continuous_subtype_val
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (.of_forall fun θ ↦ ?_)
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have hθ : ‖(θ : EuclideanSpace ℝ (Fin k))‖ = 1 := by simp
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul,
      Real.norm_eq_abs, hθ, mul_one, one_mul]
    simpa [hθ] using abs_real_inner_le_norm (θ : EuclideanSpace ℝ (Fin k)) v
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℝ fun u ↦ ?_
  have hv_int : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
      ⟪(θ : EuclideanSpace ℝ (Fin k)), v⟫ • (θ : EuclideanSpace ℝ (Fin k)))
      (sphereMeasure k) := by
    have hcont : Continuous fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
        ⟪(θ : EuclideanSpace ℝ (Fin k)), v⟫ • (θ : EuclideanSpace ℝ (Fin k)) :=
      (Continuous.inner (𝕜 := ℝ) continuous_subtype_val
        (continuous_const (y := v))).smul continuous_subtype_val
    refine Integrable.of_bound hcont.aestronglyMeasurable ‖v‖ (.of_forall fun θ ↦ ?_)
    have hθ : ‖(θ : EuclideanSpace ℝ (Fin k))‖ = 1 := by simp
    rw [norm_smul, Real.norm_eq_abs, hθ, mul_one]
    simpa [hθ] using abs_real_inner_le_norm (θ : EuclideanSpace ℝ (Fin k)) v
  have happ : (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
      ContinuousLinearMap.smulRight
        (innerSL ℝ (θ : EuclideanSpace ℝ (Fin k))) (θ : EuclideanSpace ℝ (Fin k))
      ∂sphereMeasure k) v =
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        ⟪(θ : EuclideanSpace ℝ (Fin k)), v⟫ • (θ : EuclideanSpace ℝ (Fin k))
        ∂sphereMeasure k := by
    simpa [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply] using
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin k)) v).integral_comp_comm hint).symm
  rw [happ, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
    ← innerSL_apply_apply, ← (innerSL ℝ u).integral_comp_comm hv_int]
  have heq : (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
      (innerSL ℝ u) (⟪(θ : EuclideanSpace ℝ (Fin k)), v⟫ • (θ : EuclideanSpace ℝ (Fin k)))) =
      fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
        ⟪(θ : EuclideanSpace ℝ (Fin k)), u⟫ * ⟪(θ : EuclideanSpace ℝ (Fin k)), v⟫ := by
    ext θ
    rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm u _, mul_comm]
  rw [heq, integral_inner_mul_inner_sphereMeasure, real_inner_smul_right]

/-- Squared sliced 2-Wasserstein distance $SW_2(\mu, \nu)^2 = \int_{\mathcal{S}^{k-1}}
W_2(\mu_\theta, \nu_\theta)^2 \, d\theta$ with the paper's $\frac{1}{2}$ normalization. -/
def slicedWassersteinSq {k : ℕ} (μ ν : P2 k) : ℝ :=
  ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
    (1 / 2 : ℝ) * dist (projMeasure θ μ) (projMeasure θ ν) ^ 2 ∂sphereMeasure k

/-- Definitional equation for `slicedWassersteinSq`. -/
theorem slicedWassersteinSq_def {k : ℕ} (μ ν : P2 k) :
    slicedWassersteinSq μ ν =
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1,
        (1 / 2 : ℝ) * dist (projMeasure θ μ) (projMeasure θ ν) ^ 2 ∂sphereMeasure k := by
  unfold slicedWassersteinSq; rfl

/-- Sliced 2-Wasserstein distance $SW_2(\mu, \nu) = \sqrt{SW_2(\mu, \nu)^2}$. -/
def slicedWassersteinDist {k : ℕ} (μ ν : P2 k) : ℝ :=
  Real.sqrt (slicedWassersteinSq μ ν)

/-- Definitional equation for `slicedWassersteinDist`. -/
theorem slicedWassersteinDist_def {k : ℕ} (μ ν : P2 k) :
    slicedWassersteinDist μ ν = Real.sqrt (slicedWassersteinSq μ ν) := by
  unfold slicedWassersteinDist; rfl

/-- `slicedWassersteinSq` is nonnegative. -/
theorem slicedWassersteinSq_nonneg {k : ℕ} (μ ν : P2 k) : 0 ≤ slicedWassersteinSq μ ν := by
  rw [slicedWassersteinSq_def]
  exact integral_nonneg fun _ ↦ by positivity

/-- `slicedWassersteinDist` is nonnegative. -/
theorem slicedWassersteinDist_nonneg {k : ℕ} (μ ν : P2 k) : 0 ≤ slicedWassersteinDist μ ν :=
  Real.sqrt_nonneg _

/-- `slicedWassersteinDist μ ν ^ 2 = slicedWassersteinSq μ ν`. -/
@[simp]
theorem slicedWassersteinDist_sq {k : ℕ} (μ ν : P2 k) :
    slicedWassersteinDist μ ν ^ 2 = slicedWassersteinSq μ ν :=
  Real.sq_sqrt (slicedWassersteinSq_nonneg μ ν)

/-! ### Gaussian regularization and regularized sliced Wasserstein distance -/

/-- Centered isotropic Gaussian distribution $\mathcal{N}_\sigma \in \mathcal{P}_2(\mathbb{R}^k)$
with covariance $\sigma^2 I_k$ (and $\delta_0$ for $\sigma \le 0$). -/
def gaussianLaw (k : ℕ) (σ : ℝ) : P2 k :=
  if 0 < σ then
    TauCeti.Probability.gaussianWassersteinLaw (0 : EuclideanSpace ℝ (Fin k)) ((σ ^ 2) • 1)
  else
    TauCeti.WassersteinSpace.mk (diracProba 0)
      (by
        rw [diracProba, ProbabilityMeasure.coe_mk, TauCeti.hasFiniteMoment_def]
        exact ⟨0, by simp⟩)

/-- Underlying measure of `gaussianLaw k σ` for $\sigma > 0$ is
`ProbabilityTheory.multivariateGaussian 0 ((σ ^ 2) • 1)`. -/
theorem toMeasure_gaussianLaw_of_pos {k : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    toMeasure (gaussianLaw k σ) =
      ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) ((σ ^ 2) • 1) := by
  rw [toMeasure_def, gaussianLaw]
  split_ifs
  exact TauCeti.Probability.gaussianWassersteinLaw_coe _ _

/-- Underlying measure of `gaussianLaw k 0` is `Measure.dirac 0`. -/
@[simp]
theorem toMeasure_gaussianLaw_zero (k : ℕ) :
    toMeasure (gaussianLaw k 0) = Measure.dirac 0 := by
  rw [toMeasure_def, gaussianLaw]
  split_ifs with h
  · exact (lt_irrefl 0 h).elim
  · rw [TauCeti.WassersteinSpace.coe_mk, diracProba, ProbabilityMeasure.coe_mk]

/-- Gaussian convolution $\mu^\sigma = \mu * \mathcal{N}_\sigma \in \mathcal{P}_2(\mathbb{R}^k)$. -/
def gaussianConv {k : ℕ} (σ : ℝ) (μ : P2 k) : P2 k :=
  let _ : IsProbabilityMeasure (toMeasure μ ∗ toMeasure (gaussianLaw k σ)) := by
    rw [Measure.conv]
    infer_instance
  TauCeti.WassersteinSpace.mk (toMeasure μ ∗ toMeasure (gaussianLaw k σ)).toProbabilityMeasure
    (by
      rw [Measure.coe_toProbabilityMeasure, TauCeti.hasFiniteMoment_def]
      refine ⟨0, ?_⟩
      have hμ := memLp_id_of_hasFiniteMoment μ.hasFiniteMoment
      have hG := memLp_id_of_hasFiniteMoment (gaussianLaw k σ).hasFiniteMoment
      have hprod : MemLp (fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
          z.1 + z.2) 2 ((toMeasure μ).prod (toMeasure (gaussianLaw k σ))) :=
        (hμ.comp_fst (toMeasure (gaussianLaw k σ))).add (hG.comp_snd (toMeasure μ))
      have hadd : AEMeasurable (fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
          z.1 + z.2) ((toMeasure μ).prod (toMeasure (gaussianLaw k σ))) :=
        measurable_add.aemeasurable
      have hmap_mem : MemLp (fun x : EuclideanSpace ℝ (Fin k) ↦ x) 2
          (((toMeasure μ).prod (toMeasure (gaussianLaw k σ))).map fun z ↦ z.1 + z.2) :=
        (memLp_map_measure_iff aestronglyMeasurable_id hadd).2 hprod
      rw [Measure.conv]
      refine (memLp_congr_eNorm
        (measurable_edist_right.comp_aemeasurable measurable_id.aemeasurable).aestronglyMeasurable
        aestronglyMeasurable_id (.of_forall fun x ↦ ?_)).2 hmap_mem
      simp [eDist_eq_eNorm_sub])

/-- Underlying measure of `gaussianConv σ μ` is `toMeasure μ ∗ toMeasure (gaussianLaw k σ)`. -/
@[simp, grind =]
theorem toMeasure_gaussianConv {k : ℕ} (σ : ℝ) (μ : P2 k) :
    toMeasure (gaussianConv σ μ) = toMeasure μ ∗ toMeasure (gaussianLaw k σ) := by
  unfold toMeasure gaussianConv
  rw [TauCeti.WassersteinSpace.coe_mk, Measure.coe_toProbabilityMeasure]

/-- At $\sigma = 0$, Gaussian convolution is the identity: `gaussianConv 0 μ = μ`. -/
@[simp]
theorem gaussianConv_zero {k : ℕ} (μ : P2 k) : gaussianConv 0 μ = μ := by
  ext1
  apply ProbabilityMeasure.toMeasure_injective
  change toMeasure (gaussianConv 0 μ) = toMeasure μ
  rw [toMeasure_gaussianConv, toMeasure_gaussianLaw_zero, Measure.conv_dirac_zero]

/-- Projection commutes with Gaussian convolution: for $\theta \in \mathcal{S}^{k-1}$ and
$\sigma > 0$, $(\mu^\sigma)_\theta = \mu_\theta * \mathcal{N}(0, \sigma^2)$. -/
theorem toMeasure_projMeasure_gaussianConv {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1) (μ : P2 k) :
    ((projMeasure (θ : EuclideanSpace ℝ (Fin k)) (gaussianConv σ μ) :
      ProbabilityMeasure ℝ) : Measure ℝ) =
      ((projMeasure (θ : EuclideanSpace ℝ (Fin k)) μ : ProbabilityMeasure ℝ) : Measure ℝ) ∗
        ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2)) := by
  rw [toMeasure_projMeasure, toMeasure_projMeasure, toMeasure_gaussianConv,
    toMeasure_gaussianLaw_of_pos hσ]
  have hlin : (projMap (θ : EuclideanSpace ℝ (Fin k))) =
      fun x ↦ ⟪(θ : EuclideanSpace ℝ (Fin k)), x⟫ := by
    ext x
    rw [projMap_def, real_inner_comm]
  have hmap_conv : ((toMeasure μ) ∗
      ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) ((σ ^ 2) • 1)).map
      (projMap (θ : EuclideanSpace ℝ (Fin k))) =
      ((toMeasure μ).map (projMap (θ : EuclideanSpace ℝ (Fin k)))) ∗
      ((ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) ((σ ^ 2) • 1)).map
        (projMap (θ : EuclideanSpace ℝ (Fin k)))) := by
    rw [Measure.conv, Measure.conv,
      Measure.map_map (measurable_projMap _) measurable_add]
    have hprod_map : (((toMeasure μ).prod
        (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) ((σ ^ 2) • 1))).map
        (Prod.map (projMap (θ : EuclideanSpace ℝ (Fin k)))
          (projMap (θ : EuclideanSpace ℝ (Fin k))))) =
        ((toMeasure μ).map (projMap (θ : EuclideanSpace ℝ (Fin k)))).prod
        ((ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) ((σ ^ 2) • 1)).map
          (projMap (θ : EuclideanSpace ℝ (Fin k)))) :=
      (Measure.map_prod_map _ _ (measurable_projMap _) (measurable_projMap _)).symm
    rw [← hprod_map, Measure.map_map measurable_add
      ((measurable_projMap _).prodMap (measurable_projMap _))]
    congr 1
    ext ⟨x, y⟩
    simp [projMap_def, inner_add_left]
  rw [hmap_conv]
  congr 1
  have hpsd : ((σ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  rw [hlin, TauCeti.Probability.map_inner_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin k)) (θ : EuclideanSpace ℝ (Fin k))]
  · have hθ : ‖(θ : EuclideanSpace ℝ (Fin k))‖ = 1 := by simp
    simp [inner_smul_right, hθ]
  · exact hpsd

/-- Squared Gaussian-regularized sliced Wasserstein distance
$SW_2^\sigma(\mu, \nu)^2 = SW_2(\mu^\sigma, \nu^\sigma)^2$. -/
def regSlicedWassersteinSq {k : ℕ} (σ : ℝ) (μ ν : P2 k) : ℝ :=
  slicedWassersteinSq (gaussianConv σ μ) (gaussianConv σ ν)

/-- Definitional equation for `regSlicedWassersteinSq`. -/
theorem regSlicedWassersteinSq_def {k : ℕ} (σ : ℝ) (μ ν : P2 k) :
    regSlicedWassersteinSq σ μ ν =
      slicedWassersteinSq (gaussianConv σ μ) (gaussianConv σ ν) := by
  unfold regSlicedWassersteinSq; rfl

/-- Gaussian-regularized sliced Wasserstein distance
$SW_2^\sigma(\mu, \nu) = SW_2(\mu^\sigma, \nu^\sigma)$. -/
def regSlicedWassersteinDist {k : ℕ} (σ : ℝ) (μ ν : P2 k) : ℝ :=
  slicedWassersteinDist (gaussianConv σ μ) (gaussianConv σ ν)

/-- Definitional equation for `regSlicedWassersteinDist`. -/
theorem regSlicedWassersteinDist_def {k : ℕ} (σ : ℝ) (μ ν : P2 k) :
    regSlicedWassersteinDist σ μ ν =
      slicedWassersteinDist (gaussianConv σ μ) (gaussianConv σ ν) := by
  unfold regSlicedWassersteinDist; rfl

/-- `regSlicedWassersteinDist` is nonnegative. -/
theorem regSlicedWassersteinDist_nonneg {k : ℕ} (σ : ℝ) (μ ν : P2 k) :
    0 ≤ regSlicedWassersteinDist σ μ ν :=
  slicedWassersteinDist_nonneg _ _

/-- `regSlicedWassersteinDist σ μ ν ^ 2 = regSlicedWassersteinSq σ μ ν`. -/
@[simp]
theorem regSlicedWassersteinDist_sq {k : ℕ} (σ : ℝ) (μ ν : P2 k) :
    regSlicedWassersteinDist σ μ ν ^ 2 = regSlicedWassersteinSq σ μ ν :=
  slicedWassersteinDist_sq _ _

/-- Parabolic gauge function $\rho_\sigma((s, \mu), (t, \nu)) = |t - s|^2 + SW_2^\sigma(\mu, \nu)^2$
on $[0, T] \times \mathcal{P}_2(\mathbb{R}^k)$. -/
def gaugeFunc {k : ℕ} {T : ℝ} (σ : ℝ) (p q : Set.Icc (0 : ℝ) T × P2 k) : ℝ :=
  |(q.1 : ℝ) - (p.1 : ℝ)| ^ 2 + regSlicedWassersteinSq σ p.2 q.2

/-- Definitional equation for `gaugeFunc`. -/
theorem gaugeFunc_def {k : ℕ} {T : ℝ} (σ : ℝ) (p q : Set.Icc (0 : ℝ) T × P2 k) :
    gaugeFunc σ p q =
      |(q.1 : ℝ) - (p.1 : ℝ)| ^ 2 + regSlicedWassersteinSq σ p.2 q.2 := by
  unfold gaugeFunc; rfl

/-- `gaugeFunc` is always nonnegative. -/
theorem gaugeFunc_nonneg {k : ℕ} {T : ℝ} (σ : ℝ) (p q : Set.Icc (0 : ℝ) T × P2 k) :
    0 ≤ gaugeFunc σ p q := by
  rw [gaugeFunc_def]
  exact add_nonneg (sq_nonneg _) (slicedWassersteinSq_nonneg _ _)

/-! ### Lions $L$-differentiability on $\mathcal{P}_2(\mathbb{R}^k)$ -/

universe u

/-- A function $u : \mathcal{P}_2(\mathbb{R}^k) \to \mathbb{R}$ is $L$-differentiable at $\mu$
with derivative $h : \mathbb{R}^k \to \mathbb{R}^k$ if for every probability space
$(\Omega, \mathcal{F}, \mathbb{P})$ in universe `u` and every
$X \in L^2(\Omega, \mathbb{P}; \mathbb{R}^k)$ with law $\mu$,
`MeasureTheory.HasLionsDerivAt P u X h` holds. -/
def IsLDifferentiableAt {k : ℕ} (u : P2 k → ℝ) (μ : P2 k)
    (h : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Lp (EuclideanSpace ℝ (Fin k)) 2 P),
    MeasureTheory.lawToWassersteinSpace X = μ →
      MeasureTheory.HasLionsDerivAt P u X h

/-- A function $u : \mathcal{P}_2(\mathbb{R}^k) \to \mathbb{R}$ is $L$-differentiable with
jointly continuous derivative
$D_\mu u : \mathcal{P}_2(\mathbb{R}^k) \times \mathbb{R}^k \to \mathbb{R}^k$
if `D_μ u` is jointly continuous and `IsLDifferentiableAt u μ (D_μ u μ)` holds at every $\mu$. -/
def IsLDifferentiable {k : ℕ} (u : P2 k → ℝ)
    (Du : P2 k → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) : Prop :=
  Continuous (Function.uncurry Du) ∧ ∀ μ : P2 k, IsLDifferentiableAt.{u} u μ (Du μ)

/-- Characterization of `IsLDifferentiableAt`. -/
@[simp]
theorem isLDifferentiableAt_iff {k : ℕ} {u : P2 k → ℝ} {μ : P2 k}
    {h : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} :
    IsLDifferentiableAt.{u} u μ h ↔
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Lp (EuclideanSpace ℝ (Fin k)) 2 P),
        MeasureTheory.lawToWassersteinSpace X = μ →
          MeasureTheory.HasLionsDerivAt P u X h := by
  unfold IsLDifferentiableAt; rfl

/-- Characterization of `IsLDifferentiable`. -/
@[simp]
theorem isLDifferentiable_iff {k : ℕ} {u : P2 k → ℝ}
    {Du : P2 k → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} :
    IsLDifferentiable.{u} u Du ↔
      Continuous (Function.uncurry Du) ∧ ∀ μ : P2 k, IsLDifferentiableAt.{u} u μ (Du μ) := by
  unfold IsLDifferentiable; rfl

end Papers.arxiv_2209_15028
