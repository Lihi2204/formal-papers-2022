module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cuevas, Javier Álvarez-Vizoso,
   Carlos Beltrán, Ignacio Santamaría, Vít Tuček, and Gunnar Peters, "Constellations on the Sphere
   with Efficient Encoding-Decoding for Noncoherent Communications", arXiv:2209.04172 (v1),
   https://arxiv.org/abs/2209.04172. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Grassmannian.ChordalMetric
public import PaperLib.Topology.Grassmannian.Homogeneous
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic

/-!
# Definitions for the Grass-Lattice Constellation and Measure-Preserving Map

Foundational definitions for the Grass-Lattice constellation and measure-preserving Grassmannian
mappings from Sections 2–4 of Cuevas, Álvarez-Vizoso, Beltrán, Santamaría, Tuček, and Peters,
*"Constellations on the Sphere with Efficient Encoding-Decoding for Noncoherent Communications"*
(`arXiv:2209.04172v1`), formalized under standard Lean axioms.

## Main declarations

* `HypercubePoint`, `hypercubeOpen`, `hypercubeMeasure`: the open unit hypercube
  $\mathcal{I} = (0,1)^{2(T-1)}$ and its Lebesgue probability measure.
* `gaussianHalfCdf`, `gaussianHalfInv`, `vartheta1`, `vartheta1Inv`: the $\mathcal{N}(0,1/2)$
  cumulative distribution function $F$, its inverse $F^{-1}$, and the inverse-transform map
  $\vartheta_1 : \mathcal{I} \to \mathbb{C}^{T-1}$.
* `radialKernel`, `fRadial`, `vartheta2`, `radialSqForward`, `radialSqInverse`, `vartheta2Inv`:
  the smooth singularity-free radial scaling function $f_{T-1}$ and the Gaussian-to-unit-ball
  diffeomorphism $\vartheta_2 : \mathbb{C}^{T-1} \to \mathbb{B}_{\mathbb{C}^{T-1}}(0,1)$.
* `matOpNorm`, `opUnitBall`, `thetaMatrix`, `thetaMatrixInv`, `blockTopBottom`,
  `grassmannianHaarMeasure`, `ballToGrassmannian`, `vartheta3`: the matrix Cayley-type map
  $\Theta$, its inverse $\Theta^{-1}$, the unique $U(T)$-invariant Haar probability measure on
  $\mathbb{G}(M, \mathbb{C}^T)$, and the unit-ball-to-Grassmannian embedding $\vartheta_3$.
* `codewordVec`, `vartheta`: the full Grass-Lattice encoding vector
  $\mathbf{x}(\mathbf{a}, \mathbf{b})$ and measure-preserving map
  $\vartheta = \vartheta_3 \circ \vartheta_2 \circ \vartheta_1$.
* `simoReceivedSignal`, `mlMetric`, `IsMLCodeword`, `latticePoint`, `latticeSet`,
  `grassLatticeGrid`, `grassLatticeCodebook`, `grassLatticeCodebookVecs`, `spectralEfficiency`,
  `hopfMap`, `decodeUnitBall`, `nearestLatticePoint`, `decodeSIMO`, `leadingLeftSingularVec`,
  `decodeMIMO`: SIMO channel model, ML detector, Grass-Lattice codebook, Hopf map, and single-
  and multi-antenna decoders.

## Source correspondence

* Section 2: `simoReceivedSignal`, `mlMetric`, `IsMLCodeword`.
* Section 3.2–3.3: `HypercubePoint`, `hypercubeOpen`,
  `gaussianHalfCdf`, `gaussianHalfInv`, `vartheta1`, `fRadial`, `vartheta2`.
* Section 3.4:
  `thetaMatrix`, `thetaMatrixInv`, `ballToGrassmannian`, `grassmannianHaarMeasure`,
  `grassmannianVolumeMeasure`, `vartheta3`.
* Section 3.5 & Section 4: `vartheta`, `latticePoint`,
  `grassLatticeCodebook`, `spectralEfficiency`, `hopfMap`, `decodeSIMO`, `decodeMIMO`.

## Formalization Notes

None in definitions; see `Papers.arxiv_2209_04172.MappingTheta3` and
`README.md#formalization-notes` for the domain
vs. target matrix discrepancy in Lemma 3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Module Filter Matrix NormedSpace
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2209_04172

/-! ### 1. Hypercube, Euclidean Coordinates, and Unit Balls -/

/-- Coordinates $(\mathbf{a}, \mathbf{b}) \in \mathbb{R}^{T-1} \times \mathbb{R}^{T-1}$ representing
a point in the $2(T-1)$-dimensional real parameter space of the Grass-Lattice constellation. -/
abbrev HypercubePoint (T : ℕ) : Type :=
  (Fin (T - 1) → ℝ) × (Fin (T - 1) → ℝ)

/-- The open unit hypercube $\mathcal{I} = (0,1)^{2(T-1)}$. -/
def hypercubeOpen (T : ℕ) : Set (HypercubePoint T) :=
  {p | (∀ k, p.1 k ∈ Ioo (0 : ℝ) 1) ∧ (∀ k, p.2 k ∈ Ioo (0 : ℝ) 1)}

/-- Membership characterization for `hypercubeOpen`. -/
@[simp, grind =]
theorem mem_hypercubeOpen_iff {T : ℕ} (p : HypercubePoint T) :
    p ∈ hypercubeOpen T ↔ (∀ k, p.1 k ∈ Ioo (0 : ℝ) 1) ∧ (∀ k, p.2 k ∈ Ioo (0 : ℝ) 1) := by
  rfl

/-- Lebesgue measure restricted to the open unit hypercube $\mathcal{I} = (0,1)^{2(T-1)}$. -/
def hypercubeMeasure (T : ℕ) : Measure (HypercubePoint T) :=
  volume.restrict (hypercubeOpen T)

/-- Definitional equation for `hypercubeMeasure`. -/
theorem hypercubeMeasure_def (T : ℕ) :
    hypercubeMeasure T = volume.restrict (hypercubeOpen T) := by
  rfl

/-- Real-linear topological isomorphism identifying $\mathbb{R}^d \times \mathbb{R}^d$ with
$\mathbb{C}^d$ via $(\mathbf{a}, \mathbf{b}) \mapsto \mathbf{a} + j \mathbf{b}$. -/
@[expose] def splitComplexEquiv (d : ℕ) : ContinuousLinearEquiv (RingHom.id ℝ)
    ((Fin d → ℝ) × (Fin d → ℝ)) (Fin d → ℂ) where
  toFun p k := ⟨p.1 k, p.2 k⟩
  invFun z := (fun k => (z k).re, fun k => (z k).im)
  left_inv p := by ext k <;> rfl
  right_inv z := by ext k; rfl
  map_add' p q := by ext k; simp [Complex.ext_iff]
  map_smul' c p := by ext k; simp [Complex.ext_iff]
  continuous_toFun := by
    have hcont : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        fun k => (p.1 k : ℂ) + (p.2 k : ℂ) * Complex.I) := by fun_prop
    refine hcont.congr fun p => funext fun k => ?_
    exact Complex.ext_iff.2 ⟨by simp, by simp⟩
  continuous_invFun := Continuous.prodMk
    (continuous_pi fun k => Complex.continuous_re.comp (continuous_apply k))
    (continuous_pi fun k => Complex.continuous_im.comp (continuous_apply k))

/-- Evaluation of `splitComplexEquiv`. -/
@[simp, grind =]
theorem splitComplexEquiv_apply {d : ℕ} (p : (Fin d → ℝ) × (Fin d → ℝ)) (k : Fin d) :
    splitComplexEquiv d p k = ⟨p.1 k, p.2 k⟩ := by
  rfl

/-- Inverse evaluation of `splitComplexEquiv`. -/
@[simp, grind =]
theorem splitComplexEquiv_symm_apply {d : ℕ} (z : Fin d → ℂ) :
    (splitComplexEquiv d).symm z = (fun k => (z k).re, fun k => (z k).im) := by
  rfl

/-- View `z : Fin d → ℂ` as an element of `EuclideanSpace ℂ (Fin d)` equipped with the
Euclidean $\ell^2$ norm. -/
abbrev euclidVec (d : ℕ) (z : Fin d → ℂ) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 z

/-- Smooth squared Euclidean norm $\|\mathbf{z}\|_2^2 = \sum_{k=0}^{d-1} |z_k|^2$ on
`Fin d → ℂ`. -/
@[expose] def euclidNormSq (d : ℕ) (z : Fin d → ℂ) : ℝ :=
  ∑ k : Fin d, ‖z k‖ ^ 2

/-- Definitional formula for `euclidNormSq`. -/
theorem euclidNormSq_def (d : ℕ) (z : Fin d → ℂ) :
    euclidNormSq d z = ∑ k : Fin d, ‖z k‖ ^ 2 := by
  rfl

/-- The squared $\ell^2$ norm of `euclidVec d z` equals `euclidNormSq d z`. -/
theorem norm_sq_euclidVec {d : ℕ} (z : Fin d → ℂ) :
    ‖euclidVec d z‖ ^ 2 = euclidNormSq d z := by
  rw [EuclideanSpace.norm_sq_eq, euclidNormSq_def]

/-- Nonnegativity of `euclidNormSq`. -/
theorem euclidNormSq_nonneg {d : ℕ} (z : Fin d → ℂ) : 0 ≤ euclidNormSq d z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The open Euclidean unit ball $\mathbb{B}_{\mathbb{C}^d}(0, 1) = \{\mathbf{w} \in \mathbb{C}^d :
\|\mathbf{w}\|_2 < 1\}$. -/
@[expose] def complexUnitBall (d : ℕ) : Set (Fin d → ℂ) :=
  {w | ‖euclidVec d w‖ < 1}

/-- Membership characterization for `complexUnitBall`. -/
@[simp, grind =]
theorem mem_complexUnitBall_iff {d : ℕ} (w : Fin d → ℂ) :
    w ∈ complexUnitBall d ↔ ‖euclidVec d w‖ < 1 := by
  rfl

/-- Squared-norm membership characterization for `complexUnitBall`. -/
theorem mem_complexUnitBall_iff_normSq {d : ℕ} (w : Fin d → ℂ) :
    w ∈ complexUnitBall d ↔ euclidNormSq d w < 1 := by
  rw [mem_complexUnitBall_iff, ← norm_sq_euclidVec]
  exact ⟨fun h => by nlinarith [norm_nonneg (euclidVec d w)],
    fun h => lt_of_pow_lt_pow_left₀ 2 zero_le_one (by simpa using h)⟩

/-- The uniform probability measure on the open Euclidean unit ball
$\mathbb{B}_{\mathbb{C}^d}(0, 1)$. -/
def unitBallMeasure (d : ℕ) : Measure (Fin d → ℂ) :=
  (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℂ (Fin d)) 1).map
    (WithLp.linearEquiv 2 ℂ (Fin d → ℂ))

/-- Definitional equation for `unitBallMeasure`. -/
theorem unitBallMeasure_def (d : ℕ) :
    unitBallMeasure d =
      (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℂ (Fin d)) 1).map
        (WithLp.linearEquiv 2 ℂ (Fin d → ℂ)) := by
  rfl

/-! ### 2. Gaussian CDF $F$ and Mapping $\vartheta_1$ -/

/-- The cumulative distribution function $F(t) = \frac{1}{\sqrt{\pi}} \int_{-\infty}^t e^{-s^2}\,ds$
of a real Gaussian random variable $\mathcal{N}(0, 1/2)$. -/
@[expose] def gaussianHalfCdf (t : ℝ) : ℝ :=
  (1 / √Real.pi) * ∫ s in Iic t, Real.exp (-s ^ 2)

/-- Definitional formula for `gaussianHalfCdf`. -/
theorem gaussianHalfCdf_def (t : ℝ) :
    gaussianHalfCdf t = (1 / √Real.pi) * ∫ s in Iic t, Real.exp (-s ^ 2) := by
  rfl

/-- The quantile function $F^{-1}(u)$ of a real Gaussian random variable $\mathcal{N}(0, 1/2)$. -/
@[expose] def gaussianHalfInv (u : ℝ) : ℝ :=
  (gaussianReal 0 (1 / 2)).quantile u

/-- Definitional formula for `gaussianHalfInv`. -/
theorem gaussianHalfInv_def (u : ℝ) :
    gaussianHalfInv u = (gaussianReal 0 (1 / 2)).quantile u := by
  rfl

/-- Mapping $\vartheta_1 : \mathcal{I} \to \mathbb{C}^{T-1}$ defined componentwise by
$z_k = F^{-1}(a_k) + j F^{-1}(b_k)$. -/
@[expose] def vartheta1 (T : ℕ) (p : HypercubePoint T) : Fin (T - 1) → ℂ :=
  fun k => ⟨gaussianHalfInv (p.1 k), gaussianHalfInv (p.2 k)⟩

/-- Componentwise evaluation of `vartheta1`. -/
@[simp, grind =]
theorem vartheta1_apply {T : ℕ} (p : HypercubePoint T) (k : Fin (T - 1)) :
    vartheta1 T p k = ⟨gaussianHalfInv (p.1 k), gaussianHalfInv (p.2 k)⟩ := by
  rfl

/-- Inverse mapping $\vartheta_1^{-1} : \mathbb{C}^{T-1} \to \mathcal{I}$ given by
$a_k = F(\Re(z_k))$ and $b_k = F(\Im(z_k))$. -/
@[expose] def vartheta1Inv (T : ℕ) (z : Fin (T - 1) → ℂ) : HypercubePoint T :=
  (fun k => gaussianHalfCdf (z k).re, fun k => gaussianHalfCdf (z k).im)

/-- Componentwise evaluation of `vartheta1Inv`. -/
@[simp, grind =]
theorem vartheta1Inv_apply {T : ℕ} (z : Fin (T - 1) → ℂ) :
    vartheta1Inv T z = (fun k => gaussianHalfCdf (z k).re, fun k => gaussianHalfCdf (z k).im) := by
  rfl

/-! ### 3. Smooth Radial Scaling $f_{T-1}$ and Mapping $\vartheta_2$ -/

/-- Smooth strictly positive integral kernel
$H_d(v) = \frac{1}{(d-1)!} \int_0^1 \sigma^{d-1} e^{-\sigma v}\,d\sigma$
such that $v^d H_d(v) = P(d, v)$ for all $v \ge 0$ and $d \ge 1$. -/
@[expose] def radialKernel (d : ℕ) (v : ℝ) : ℝ :=
  ((Nat.factorial (d - 1) : ℝ)⁻¹) * ∫ σ in (0 : ℝ)..1, σ ^ (d - 1) * Real.exp (-σ * v)

/-- Definitional formula for `radialKernel`. -/
theorem radialKernel_def (d : ℕ) (v : ℝ) :
    radialKernel d v =
      ((Nat.factorial (d - 1) : ℝ)⁻¹) *
        ∫ σ in (0 : ℝ)..1, σ ^ (d - 1) * Real.exp (-σ * v) := by
  rfl

/-- Smooth singularity-free extension of $f_d(t) = H_d(t^2)^{1/(2d)}$ to all $t \in \mathbb{R}$,
agreeing with
$\frac{1}{t}\left(\frac{2d}{\Gamma(d+1)} \int_0^t s^{2d-1} e^{-s^2}\,ds\right)^{1/(2d)}$
for all $t > 0$ and $d \ge 1$. -/
def fRadial (d : ℕ) (t : ℝ) : ℝ :=
  (radialKernel d (t ^ 2)) ^ (1 / (2 * (d : ℝ)))

/-- Definitional formula for `fRadial`. -/
theorem fRadial_def (d : ℕ) (t : ℝ) :
    fRadial d t = (radialKernel d (t ^ 2)) ^ (1 / (2 * (d : ℝ))) := by
  rfl

/-- Mapping $\vartheta_2(\mathbf{z}) = \mathbf{z} f_{T-1}(\|\mathbf{z}\|_2)$ from $\mathbb{C}^{T-1}$
to the open unit ball $\mathbb{B}_{\mathbb{C}^{T-1}}(0, 1)$, expressed smoothly via
$\|\mathbf{z}\|_2^2 = \sum_k |z_k|^2$. -/
@[expose] def vartheta2 (T : ℕ) (z : Fin (T - 1) → ℂ) : Fin (T - 1) → ℂ :=
  (radialKernel (T - 1) (euclidNormSq (T - 1) z)) ^ (1 / (2 * ((T - 1 : ℕ) : ℝ))) • z

/-- Definitional formula for `vartheta2`. -/
theorem vartheta2_def (T : ℕ) (z : Fin (T - 1) → ℂ) :
    vartheta2 T z =
      (radialKernel (T - 1) (euclidNormSq (T - 1) z)) ^ (1 / (2 * ((T - 1 : ℕ) : ℝ))) • z := by
  rfl

/-- Evaluation of `vartheta2` at `0`. -/
@[simp]
theorem vartheta2_zero (T : ℕ) : vartheta2 T 0 = 0 := by
  simp [vartheta2]

/-- Evaluation of `vartheta2` in terms of `fRadial` and the Euclidean norm. -/
theorem vartheta2_eq_fRadial_smul (T : ℕ) (z : Fin (T - 1) → ℂ) :
    vartheta2 T z = fRadial (T - 1) ‖euclidVec (T - 1) z‖ • z := by
  rw [vartheta2_def, fRadial_def, norm_sq_euclidVec]

/-- Smooth strictly increasing squared-norm map $g_d(u) = u \cdot H_d(u)^{1/d} = P(d, u)^{1/d}$
sending $[0, \infty)$ onto $[0, 1)$ for $d \ge 1$. -/
def radialSqForward (d : ℕ) (u : ℝ) : ℝ :=
  u * (radialKernel d u) ^ (1 / (d : ℝ))

/-- Definitional formula for `radialSqForward`. -/
theorem radialSqForward_def (d : ℕ) (u : ℝ) :
    radialSqForward d u = u * (radialKernel d u) ^ (1 / (d : ℝ)) := by
  rfl

/-- Inverse of `radialSqForward d` on $[0, 1)$, defined via `sInf`. -/
def radialSqInverse (d : ℕ) (y : ℝ) : ℝ :=
  sInf {u : ℝ | 0 ≤ u ∧ y ≤ radialSqForward d u}

/-- Definitional formula for `radialSqInverse`. -/
theorem radialSqInverse_def (d : ℕ) (y : ℝ) :
    radialSqInverse d y = sInf {u : ℝ | 0 ≤ u ∧ y ≤ radialSqForward d u} := by
  rfl

/-- Inverse mapping $\vartheta_2^{-1} : \mathbb{B}_{\mathbb{C}^{T-1}}(0, 1) \to
\mathbb{C}^{T-1}$ solving $s f_{T-1}(s) = \|\mathbf{w}\|_2$ and returning
$\mathbf{z} = s \mathbf{w} / \|\mathbf{w}\|_2$ smoothly across $\mathbf{w} = 0$. -/
@[expose] def vartheta2Inv (T : ℕ) (w : Fin (T - 1) → ℂ) : Fin (T - 1) → ℂ :=
  (radialKernel (T - 1) (radialSqInverse (T - 1) (euclidNormSq (T - 1) w))) ^
    (-(1 / (2 * ((T - 1 : ℕ) : ℝ)))) • w

/-- Definitional formula for `vartheta2Inv`. -/
theorem vartheta2Inv_def (T : ℕ) (w : Fin (T - 1) → ℂ) :
    vartheta2Inv T w =
      (radialKernel (T - 1) (radialSqInverse (T - 1) (euclidNormSq (T - 1) w))) ^
        (-(1 / (2 * ((T - 1 : ℕ) : ℝ)))) • w := by
  rfl

/-! ### 4. Matrix Maps $\Theta$, $\Theta^{-1}$, Grassmannian Haar Measure, and $\vartheta_3$ -/

/-- Real power $\mathbf{P}^s = \exp(s \log \mathbf{P})$ of a complex square matrix via the
continuous functional calculus. -/
@[expose] def matRpow {M : ℕ} (P : Matrix (Fin M) (Fin M) ℂ) (s : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  let : NormedAlgebra ℝ (Matrix (Fin M) (Fin M) ℂ) := Matrix.l2OpNormedAlgebraReal
  CFC.rpow P s

/-- For a positive definite matrix $\mathbf{P}$, `matRpow P s` equals $\exp(s \log \mathbf{P})$. -/
theorem matRpow_eq_exp_smul_cfc_log {M : ℕ} {P : Matrix (Fin M) (Fin M) ℂ} (hP : P.PosDef)
    (s : ℝ) :
    matRpow P s = NormedSpace.exp (s • cfc Real.log P) := by
  let : NormedAlgebra ℝ (Matrix (Fin M) (Fin M) ℂ) := Matrix.l2OpNormedAlgebraReal
  exact hP.rpow_eq_exp_smul_cfc_log s

/-- For a positive definite matrix $\mathbf{P}$, `matRpow P s` is positive definite. -/
theorem posDef_matRpow {M : ℕ} {P : Matrix (Fin M) (Fin M) ℂ} (hP : P.PosDef) (s : ℝ) :
    (matRpow P s).PosDef := by
  rw [matRpow_eq_exp_smul_cfc_log hP]
  have hlog0 : (cfc Real.log P).IsHermitian := by
    let : NormedAlgebra ℝ (Matrix (Fin M) (Fin M) ℂ) := Matrix.l2OpNormedAlgebraReal
    exact Matrix.isHermitian_iff_isSelfAdjoint.2 (cfc_predicate Real.log P)
  have hlog : (s • cfc Real.log P).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, hlog0.apply]
  exact hlog.posDef_exp

/-- For a positive definite matrix $\mathbf{P}$, `matRpow P s` is Hermitian. -/
theorem isHermitian_matRpow {M : ℕ} {P : Matrix (Fin M) (Fin M) ℂ} (hP : P.PosDef) (s : ℝ) :
    (matRpow P s).IsHermitian :=
  (posDef_matRpow hP s).isHermitian

/-- Exponent addition law `matRpow P s * matRpow P t = matRpow P (s + t)` for positive definite
matrices. -/
theorem matRpow_mul_matRpow {M : ℕ} {P : Matrix (Fin M) (Fin M) ℂ} (hP : P.PosDef) (s t : ℝ) :
    matRpow P s * matRpow P t = matRpow P (s + t) := by
  let : NormedAlgebra ℝ (Matrix (Fin M) (Fin M) ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix (Fin M) (Fin M) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin M) (Fin M) ℂ)
  rw [matRpow_eq_exp_smul_cfc_log hP, matRpow_eq_exp_smul_cfc_log hP,
    matRpow_eq_exp_smul_cfc_log hP, ← NormedSpace.exp_add_of_commute
      (Commute.smul_right (Commute.smul_left (Commute.refl _) _) _), ← add_smul]

/-- Zero exponent `matRpow P 0 = 1` for positive definite matrices. -/
@[simp]
theorem matRpow_zero {M : ℕ} {P : Matrix (Fin M) (Fin M) ℂ} (hP : P.PosDef) :
    matRpow P 0 = 1 := by
  rw [matRpow_eq_exp_smul_cfc_log hP, zero_smul, NormedSpace.exp_zero]

/-- Unit exponent `matRpow P 1 = P` for positive definite matrices. -/
@[simp]
theorem matRpow_one {M : ℕ} {P : Matrix (Fin M) (Fin M) ℂ} (hP : P.PosDef) :
    matRpow P 1 = P := by
  rw [matRpow_eq_exp_smul_cfc_log hP, one_smul, hP.exp_cfc_log]

/-- The Euclidean operator norm $\|\mathbf{A}\|_{\mathrm{op}}$ of a complex $m \times n$ matrix. -/
@[expose] def matOpNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ‖(Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin m) (n := Fin n)).trans
    LinearMap.toContinuousLinearMap A‖

/-- Definitional formula for `matOpNorm`. -/
theorem matOpNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    matOpNorm A =
      ‖(Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin m) (n := Fin n)).trans
        LinearMap.toContinuousLinearMap A‖ := by
  rfl

/-- Under `Matrix.Norms.L2Operator`, `matOpNorm A` coincides definitionally with `‖A‖`. -/
theorem matOpNorm_eq_norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    matOpNorm A = ‖A‖ := by
  rfl

/-- The open operator-norm unit ball $\{\mathbf{W} \in \mathbb{C}^{q \times M} :
\|\mathbf{W}\|_{\mathrm{op}} < 1\}$. -/
@[expose] def opUnitBall (q M : ℕ) : Set (Matrix (Fin q) (Fin M) ℂ) :=
  {W | matOpNorm W < 1}

/-- Membership characterization for `opUnitBall`. -/
@[simp, grind =]
theorem mem_opUnitBall_iff {q M : ℕ} (W : Matrix (Fin q) (Fin M) ℂ) :
    W ∈ opUnitBall q M ↔ matOpNorm W < 1 := by
  rfl

/-- Matrix mapping $\Theta(\mathbf{A}) = \mathbf{A} (\mathbf{I}_M + \mathbf{A}^{\mathrm{H}}
\mathbf{A})^{-1/2}$ from $\mathbb{C}^{q \times M}$ to the open operator-norm unit ball. -/
@[expose] def thetaMatrix {q M : ℕ} (A : Matrix (Fin q) (Fin M) ℂ) : Matrix (Fin q) (Fin M) ℂ :=
  A * matRpow ((1 : Matrix (Fin M) (Fin M) ℂ) + Aᴴ * A) (-(1 / 2 : ℝ))

/-- Definitional formula for `thetaMatrix`. -/
theorem thetaMatrix_def {q M : ℕ} (A : Matrix (Fin q) (Fin M) ℂ) :
    thetaMatrix A = A * matRpow ((1 : Matrix (Fin M) (Fin M) ℂ) + Aᴴ * A) (-(1 / 2 : ℝ)) := by
  rfl

/-- Inverse matrix mapping $\Theta^{-1}(\mathbf{W}) = \mathbf{W}
(\mathbf{I}_M - \mathbf{W}^{\mathrm{H}} \mathbf{W})^{-1/2}$ on the open operator-norm unit
ball. -/
@[expose] def thetaMatrixInv {q M : ℕ} (W : Matrix (Fin q) (Fin M) ℂ) : Matrix (Fin q) (Fin M) ℂ :=
  W * matRpow ((1 : Matrix (Fin M) (Fin M) ℂ) - Wᴴ * W) (-(1 / 2 : ℝ))

/-- Definitional formula for `thetaMatrixInv`. -/
theorem thetaMatrixInv_def {q M : ℕ} (W : Matrix (Fin q) (Fin M) ℂ) :
    thetaMatrixInv W = W * matRpow ((1 : Matrix (Fin M) (Fin M) ℂ) - Wᴴ * W) (-(1 / 2 : ℝ)) := by
  rfl

/-- Vertical block concatenation $\begin{bmatrix} \mathbf{A} \\ \mathbf{B} \end{bmatrix} \in
\mathbb{C}^{T \times M}$ for $M \le T$, where $\mathbf{A} \in \mathbb{C}^{M \times M}$ and
$\mathbf{B} \in \mathbb{C}^{(T-M) \times M}$. -/
def blockTopBottom {M T : ℕ} (hMT : M ≤ T) (A : Matrix (Fin M) (Fin M) ℂ)
    (B : Matrix (Fin (T - M)) (Fin M) ℂ) : Matrix (Fin T) (Fin M) ℂ :=
  fun i j => if hi : i.1 < M then A ⟨i.1, hi⟩ j else B ⟨i.1 - M, by omega⟩ j

/-- Top-block entry evaluation of `blockTopBottom`. -/
@[simp]
theorem blockTopBottom_top {M T : ℕ} (hMT : M ≤ T) (A : Matrix (Fin M) (Fin M) ℂ)
    (B : Matrix (Fin (T - M)) (Fin M) ℂ) (i : Fin M) (j : Fin M) :
    blockTopBottom hMT A B ⟨i.1, lt_of_lt_of_le i.2 hMT⟩ j = A i j := by
  simp [blockTopBottom, i.2]

/-- Bottom-block entry evaluation of `blockTopBottom`. -/
@[simp]
theorem blockTopBottom_bottom {M T : ℕ} (hMT : M ≤ T) (A : Matrix (Fin M) (Fin M) ℂ)
    (B : Matrix (Fin (T - M)) (Fin M) ℂ) (i : Fin (T - M)) (j : Fin M) :
    blockTopBottom hMT A B ⟨M + i.1, by omega⟩ j = B i j := by
  have hnot : ¬ (M + i.1 < M) := by omega
  simp [blockTopBottom, hnot]

/-- Canonical Borel $\sigma$-algebra on `TauCeti.finiteGrassmannian ℂ M T`. -/
scoped instance instMeasurableSpaceFiniteGrassmannian {M T : ℕ} :
    MeasurableSpace (TauCeti.finiteGrassmannian ℂ M T) :=
  borel (TauCeti.finiteGrassmannian ℂ M T)

/-- Canonical Borel space instance on `TauCeti.finiteGrassmannian ℂ M T`. -/
scoped instance instBorelSpaceFiniteGrassmannian {M T : ℕ} :
    BorelSpace (TauCeti.finiteGrassmannian ℂ M T) :=
  ⟨rfl⟩

/-- The unique $U(T)$-invariant Haar probability measure on the complex Grassmannian
$\mathbb{G}(M, \mathbb{C}^T)$ (for $M \le T$), obtained by pushing forward the normalized Haar
probability measure on $U(T)$ along the transitive action on the base coordinate plane. -/
def grassmannianHaarMeasure (M T : ℕ) (hMT : M ≤ T) :
    Measure (TauCeti.finiteGrassmannian ℂ M T) :=
  (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin T) ℂ))).map
    (fun U : Matrix.unitaryGroup (Fin T) ℂ => U • TauCeti.finiteGrassmannian.basePlane ℂ hMT)

/-- Definitional equation for `grassmannianHaarMeasure`. -/
theorem grassmannianHaarMeasure_def (M T : ℕ) (hMT : M ≤ T) :
    grassmannianHaarMeasure M T hMT =
      (Measure.haarMeasure
        (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin T) ℂ))).map
        (fun U : Matrix.unitaryGroup (Fin T) ℂ =>
          U • TauCeti.finiteGrassmannian.basePlane ℂ hMT) := by
  rfl

/-- Entrywise complex Lebesgue measure $d\mathbf{A} = \prod_{i,j} d\Re(A_{ij})\,d\Im(A_{ij})$
on $\mathbb{C}^{q \times M}$. -/
def matrixLebesgueMeasure (q M : ℕ) : Measure (Matrix (Fin q) (Fin M) ℂ) :=
  Measure.pi (fun _ : Fin q => Measure.pi (fun _ : Fin M => (volume : Measure ℂ)))

/-- Definitional equation for `matrixLebesgueMeasure`. -/
theorem matrixLebesgueMeasure_def (q M : ℕ) :
    matrixLebesgueMeasure q M =
      Measure.pi (fun _ : Fin q => Measure.pi (fun _ : Fin M => (volume : Measure ℂ))) := by
  rfl

/-- For any matrix $\mathbf{A} \in \mathbb{C}^{q \times M}$, the Gram-shifted matrix
$\mathbf{I}_M + \mathbf{A}^{\mathrm{H}} \mathbf{A}$ is positive definite. -/
theorem posDef_one_add_conjTranspose_mul_self {q M : ℕ} (A : Matrix (Fin q) (Fin M) ℂ) :
    ((1 : Matrix (Fin M) (Fin M) ℂ) + Aᴴ * A).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · simp [Matrix.IsHermitian]
  · have hxpos : 0 < ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin M))‖ := by
      simpa using hx
    have hdot1 : star x ⬝ᵥ ((1 : Matrix (Fin M) (Fin M) ℂ) *ᵥ x) =
        ((‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin M))‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq, dotProduct, Pi.star_apply,
        RCLike.star_def, RCLike.conj_mul, Complex.ofReal_sum, Complex.ofReal_pow]
      rfl
    have hdot2 : star x ⬝ᵥ ((Aᴴ * A) *ᵥ x) =
        ((‖(WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ (Fin q))‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star]
      simp only [EuclideanSpace.norm_sq_eq, dotProduct, Pi.star_apply, RCLike.star_def,
        RCLike.conj_mul, Complex.ofReal_sum, Complex.ofReal_pow]
      rfl
    rw [Matrix.add_mulVec, dotProduct_add, hdot1, hdot2, ← Complex.ofReal_add,
      Complex.zero_lt_real]
    positivity

/-- For $\mathbf{W} \in \mathbb{C}^{q \times M}$ in the open operator-norm unit ball
$\|\mathbf{W}\|_{\mathrm{op}} < 1$, $\mathbf{I}_M - \mathbf{W}^{\mathrm{H}} \mathbf{W}$ is
positive definite. -/
theorem posDef_one_sub_conjTranspose_mul_self {q M : ℕ} {W : Matrix (Fin q) (Fin M) ℂ}
    (hW : W ∈ opUnitBall q M) :
    ((1 : Matrix (Fin M) (Fin M) ℂ) - Wᴴ * W).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · simp [Matrix.IsHermitian]
  · have hnorm : ‖(WithLp.toLp 2 (W *ᵥ x) : EuclideanSpace ℂ (Fin q))‖ ≤
        matOpNorm W * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin M))‖ := by
      simpa [matOpNorm] using
        ((Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin q) (n := Fin M)).trans
          LinearMap.toContinuousLinearMap W).le_opNorm (WithLp.toLp 2 x)
    have hxpos : 0 < ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin M))‖ := by
      simpa using hx
    have hWx_lt : ‖(WithLp.toLp 2 (W *ᵥ x) : EuclideanSpace ℂ (Fin q))‖ ^ 2 <
        ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin M))‖ ^ 2 := by
      have h1 : matOpNorm W * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin M))‖ <
          ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin M))‖ :=
        mul_lt_of_lt_one_left hxpos (mem_opUnitBall_iff W |>.1 hW)
      exact pow_lt_pow_left₀ (lt_of_le_of_lt hnorm h1) (norm_nonneg _) two_ne_zero
    have hdot1 : star x ⬝ᵥ ((1 : Matrix (Fin M) (Fin M) ℂ) *ᵥ x) =
        ((‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin M))‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq, dotProduct, Pi.star_apply,
        RCLike.star_def, RCLike.conj_mul, Complex.ofReal_sum, Complex.ofReal_pow]
      rfl
    have hdot2 : star x ⬝ᵥ ((Wᴴ * W) *ᵥ x) =
        ((‖(WithLp.toLp 2 (W *ᵥ x) : EuclideanSpace ℂ (Fin q))‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star]
      simp only [EuclideanSpace.norm_sq_eq, dotProduct, Pi.star_apply, RCLike.star_def,
        RCLike.conj_mul, Complex.ofReal_sum, Complex.ofReal_pow]
      rfl
    rw [Matrix.sub_mulVec, dotProduct_sub, hdot1, hdot2, ← Complex.ofReal_sub,
      Complex.zero_lt_real]
    linarith

/-- Helper proof that `blockTopBottom hMT (matRpow (1 - Wᴴ * W) (1/2)) W` has orthonormal
columns whenever `W ∈ opUnitBall (T - M) M`. -/
theorem blockTopBottom_sqrt_conjTranspose_mul_self {M T : ℕ} (hMT : M ≤ T)
    {W : Matrix (Fin (T - M)) (Fin M) ℂ} (hW : W ∈ opUnitBall (T - M) M) :
    let S : Matrix (Fin M) (Fin M) ℂ :=
      matRpow ((1 : Matrix (Fin M) (Fin M) ℂ) - Wᴴ * W) (1 / 2 : ℝ)
    (blockTopBottom hMT S W)ᴴ * (blockTopBottom hMT S W) = 1 := by
  intro S
  have hpos : ((1 : Matrix (Fin M) (Fin M) ℂ) - Wᴴ * W).PosDef :=
    posDef_one_sub_conjTranspose_mul_self hW
  have hSherm : S.IsHermitian := isHermitian_matRpow hpos (1 / 2 : ℝ)
  have hSsq : S * S = (1 : Matrix (Fin M) (Fin M) ℂ) - Wᴴ * W := by
    have hhalf : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
    have hSS : S * S =
        matRpow ((1 : Matrix (Fin M) (Fin M) ℂ) - Wᴴ * W) (1 / 2) *
          matRpow ((1 : Matrix (Fin M) (Fin M) ℂ) - Wᴴ * W) (1 / 2) := rfl
    rw [hSS, matRpow_mul_matRpow hpos (1 / 2) (1 / 2), hhalf, matRpow_one hpos]
  ext j k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hsplit : ∀ f : Fin T → ℂ,
      (∑ i : Fin T, f i) =
        (∑ i₁ : Fin M, f ⟨i₁.1, lt_of_lt_of_le i₁.2 hMT⟩) +
          (∑ i₂ : Fin (T - M), f ⟨M + i₂.1, by omega⟩) := by
    intro f
    let e : Fin M ⊕ Fin (T - M) ≃ Fin T :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hMT))
    rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i₁ _ => ?_
      have hi₁ : e (Sum.inl i₁) = ⟨i₁.1, lt_of_lt_of_le i₁.2 hMT⟩ := by ext; rfl
      rw [hi₁]
    · refine Finset.sum_congr rfl fun i₂ _ => ?_
      have hi₂ : e (Sum.inr i₂) = ⟨M + i₂.1, by omega⟩ := by ext; rfl
      rw [hi₂]
  rw [hsplit]
  simp only [blockTopBottom_top, blockTopBottom_bottom]
  have h1 : (∑ i₁ : Fin M, star (S i₁ j) * S i₁ k) = (Sᴴ * S) j k := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h2 : (∑ i₂ : Fin (T - M), star (W i₂ j) * W i₂ k) = (Wᴴ * W) j k := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [h1, h2, hSherm.eq, hSsq]
  simp

/-- Embedding sending a matrix $\mathbf{W} \in \mathbb{C}^{(T-M) \times M}$ with
$\|\mathbf{W}\|_{\mathrm{op}} < 1$ to the $M$-dimensional column span
$\left[\begin{smallmatrix} (\mathbf{I}_M - \mathbf{W}^{\mathrm{H}}\mathbf{W})^{1/2} \\
\mathbf{W} \end{smallmatrix}\right] \in \mathbb{G}(M, \mathbb{C}^T)$ (extended by `basePlane`
outside the open operator-norm unit ball). -/
def ballToGrassmannian (M T : ℕ) (hMT : M ≤ T)
    (W : Matrix (Fin (T - M)) (Fin M) ℂ) : TauCeti.finiteGrassmannian ℂ M T := by
  classical
  exact if hW : W ∈ opUnitBall (T - M) M then
    TauCeti.finiteGrassmannian.ofOrthonormalCols
      (blockTopBottom hMT (matRpow ((1 : Matrix (Fin M) (Fin M) ℂ) - Wᴴ * W) (1 / 2 : ℝ)) W)
      (blockTopBottom_sqrt_conjTranspose_mul_self hMT hW)
  else
    TauCeti.finiteGrassmannian.basePlane ℂ hMT

/-- Evaluation of `ballToGrassmannian` on the open operator-norm unit ball. -/
theorem ballToGrassmannian_of_mem {M T : ℕ} (hMT : M ≤ T)
    {W : Matrix (Fin (T - M)) (Fin M) ℂ} (hW : W ∈ opUnitBall (T - M) M) :
    ballToGrassmannian M T hMT W =
      TauCeti.finiteGrassmannian.ofOrthonormalCols
        (blockTopBottom hMT (matRpow ((1 : Matrix (Fin M) (Fin M) ℂ) - Wᴴ * W) (1 / 2 : ℝ)) W)
        (blockTopBottom_sqrt_conjTranspose_mul_self hMT hW) := by
  classical
  exact dite_eq_left hW

/-- Evaluation of `ballToGrassmannian` outside the open operator-norm unit ball. -/
theorem ballToGrassmannian_of_notMem {M T : ℕ} (hMT : M ≤ T)
    {W : Matrix (Fin (T - M)) (Fin M) ℂ} (hW : W ∉ opUnitBall (T - M) M) :
    ballToGrassmannian M T hMT W = TauCeti.finiteGrassmannian.basePlane ℂ hMT := by
  classical
  exact dite_eq_right hW

/-- The unnormalized $U(T)$-invariant Riemannian volume measure on
$\mathbb{G}(M, \mathbb{C}^T)$ (for $M \le T$), defined intrinsically as the pushforward of the
affine-chart Fubini–Study / Riemannian density
$\det(\mathbf{I}_M + \mathbf{A}^{\mathrm{H}}\mathbf{A})^{-T}\,d\mathbf{A}$ along the coordinate
chart $\mathbf{A} \mapsto \mathrm{ballToGrassmannian}(\Theta(\mathbf{A}))$. -/
def grassmannianVolumeMeasure (M T : ℕ) (hMT : M ≤ T) :
    Measure (TauCeti.finiteGrassmannian ℂ M T) :=
  ((matrixLebesgueMeasure (T - M) M).withDensity
    (fun A => ENNReal.ofReal (((1 + Aᴴ * A).det.re) ^ (-(T : ℝ))))).map
    (fun A => ballToGrassmannian M T hMT (thetaMatrix A))

/-- Definitional equation for `grassmannianVolumeMeasure`. -/
theorem grassmannianVolumeMeasure_def (M T : ℕ) (hMT : M ≤ T) :
    grassmannianVolumeMeasure M T hMT =
      ((matrixLebesgueMeasure (T - M) M).withDensity
        (fun A => ENNReal.ofReal (((1 + Aᴴ * A).det.re) ^ (-(T : ℝ))))).map
        (fun A => ballToGrassmannian M T hMT (thetaMatrix A)) := by
  rfl

/-- Prepend a scalar $x_0 \in \mathbb{C}$ to a $(T-1)$-vector $\mathbf{w} \in \mathbb{C}^{T-1}$ to
form $\begin{bmatrix} x_0 \\ \mathbf{w} \end{bmatrix} \in \mathbb{C}^T$ (for $1 \le T$). -/
def vecCons {T : ℕ} (hT : 1 ≤ T) (x₀ : ℂ) (w : Fin (T - 1) → ℂ) : Fin T → ℂ :=
  fun i => if hi : i.1 = 0 then x₀ else w ⟨i.1 - 1, by omega⟩

/-- Head entry of `vecCons`. -/
@[simp]
theorem vecCons_zero {T : ℕ} (hT : 1 ≤ T) (x₀ : ℂ) (w : Fin (T - 1) → ℂ) :
    vecCons hT x₀ w ⟨0, hT⟩ = x₀ := by
  simp [vecCons]

/-- Tail entry of `vecCons`. -/
@[simp]
theorem vecCons_succ {T : ℕ} (hT : 1 ≤ T) (x₀ : ℂ) (w : Fin (T - 1) → ℂ) (k : Fin (T - 1)) :
    vecCons hT x₀ w ⟨k.1 + 1, by omega⟩ = w k := by
  simp [vecCons]

/-- Squared Euclidean norm of `vecCons hT x₀ w`. -/
@[simp]
theorem euclidNormSq_vecCons {T : ℕ} (hT : 1 ≤ T) (x₀ : ℂ) (w : Fin (T - 1) → ℂ) :
    euclidNormSq T (vecCons hT x₀ w) = ‖x₀‖ ^ 2 + euclidNormSq (T - 1) w := by
  rw [euclidNormSq_def, euclidNormSq_def]
  let e : Fin 1 ⊕ Fin (T - 1) ≃ Fin T :=
    finSumFinEquiv.trans (finCongr (by omega : 1 + (T - 1) = T))
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fin.sum_univ_one]
  have h0 : e (Sum.inl 0) = ⟨0, hT⟩ := by ext; rfl
  rw [h0, vecCons_zero]
  refine congrArg (‖x₀‖ ^ 2 + ·) ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  have hidx : e (Sum.inr k) = ⟨k.1 + 1, by omega⟩ := by
    ext
    exact Nat.add_comm 1 k.1
  rw [hidx, vecCons_succ]

/-- Representative vector
$\begin{bmatrix} \sqrt{1 - \|\mathbf{w}\|_2^2} \\ \mathbf{w} \end{bmatrix} \in \mathbb{C}^T$
of the Grassmannian line $\vartheta_3(\mathbf{w})$ (for $1 \le T$). -/
def theta3Vec (T : ℕ) (hT : 1 ≤ T) (w : Fin (T - 1) → ℂ) : Fin T → ℂ :=
  vecCons hT (Real.sqrt (1 - euclidNormSq (T - 1) w) : ℂ) w

/-- Definitional formula for `theta3Vec`. -/
theorem theta3Vec_def (T : ℕ) (hT : 1 ≤ T) (w : Fin (T - 1) → ℂ) :
    theta3Vec T hT w = vecCons hT (Real.sqrt (1 - euclidNormSq (T - 1) w) : ℂ) w := by
  rfl

/-- For $\mathbf{w} \in \mathbb{B}_{\mathbb{C}^{T-1}}(0, 1)$, `theta3Vec T hT w` has unit
Euclidean norm. -/
theorem norm_euclidVec_theta3Vec {T : ℕ} (hT : 1 ≤ T) {w : Fin (T - 1) → ℂ}
    (hw : w ∈ complexUnitBall (T - 1)) :
    ‖euclidVec T (theta3Vec T hT w)‖ = 1 := by
  have hlt : euclidNormSq (T - 1) w < 1 := (mem_complexUnitBall_iff_normSq w).1 hw
  have hsq : ‖euclidVec T (theta3Vec T hT w)‖ ^ 2 = 1 := by
    rw [norm_sq_euclidVec, theta3Vec_def, euclidNormSq_vecCons, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
    ring
  nlinarith [norm_nonneg (euclidVec T (theta3Vec T hT w))]

/-- Helper proof that `‖euclidVec T (theta3Vec T hT w)‖⁻¹ • euclidVec T (theta3Vec T hT w)`
has unit norm for every $\mathbf{w} \in \mathbb{C}^{T-1}$. -/
theorem norm_normalized_theta3Vec {T : ℕ} (hT : 1 ≤ T) (w : Fin (T - 1) → ℂ) :
    ‖‖euclidVec T (theta3Vec T hT w)‖⁻¹ • euclidVec T (theta3Vec T hT w)‖ = 1 := by
  have hne : euclidVec T (theta3Vec T hT w) ≠ 0 := by
    intro h0
    have hsq : ‖euclidVec T (theta3Vec T hT w)‖ ^ 2 = 0 := by simp [h0]
    rw [norm_sq_euclidVec, theta3Vec_def, euclidNormSq_vecCons, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hsq
    have h1 : Real.sqrt (1 - euclidNormSq (T - 1) w) ^ 2 = 0 := by
      nlinarith [euclidNormSq_nonneg w]
    have h2 : euclidNormSq (T - 1) w = 0 := by
      nlinarith [sq_nonneg (Real.sqrt (1 - euclidNormSq (T - 1) w))]
    rw [h2, sub_zero, Real.sqrt_one, one_pow] at h1
    norm_num at h1
  exact norm_smul_inv_norm hne

/-- Mapping $\vartheta_3 : \mathbb{B}_{\mathbb{C}^{T-1}}(0, 1) \to
\mathbb{G}(1, \mathbb{C}^T)$ sending $\mathbf{w}$ to the complex line spanned by
$\begin{bmatrix} \sqrt{1 - \|\mathbf{w}\|_2^2} \\ \mathbf{w} \end{bmatrix}$. -/
def vartheta3 (T : ℕ) (hT : 1 ≤ T) (w : Fin (T - 1) → ℂ) :
    TauCeti.finiteGrassmannian ℂ 1 T :=
  TauCeti.finiteGrassmannian.ofUnitVec
    (‖euclidVec T (theta3Vec T hT w)‖⁻¹ • euclidVec T (theta3Vec T hT w))
    (norm_normalized_theta3Vec hT w)

/-- Definitional formula for `vartheta3`. -/
theorem vartheta3_def (T : ℕ) (hT : 1 ≤ T) (w : Fin (T - 1) → ℂ) :
    vartheta3 T hT w =
      TauCeti.finiteGrassmannian.ofUnitVec
        (‖euclidVec T (theta3Vec T hT w)‖⁻¹ • euclidVec T (theta3Vec T hT w))
        (norm_normalized_theta3Vec hT w) := by
  rfl

/-- Evaluation of `vartheta3` on $\mathbb{B}_{\mathbb{C}^{T-1}}(0, 1)$. -/
theorem vartheta3_of_mem {T : ℕ} (hT : 1 ≤ T) {w : Fin (T - 1) → ℂ}
    (hw : w ∈ complexUnitBall (T - 1)) :
    vartheta3 T hT w =
      TauCeti.finiteGrassmannian.ofUnitVec (euclidVec T (theta3Vec T hT w))
        (norm_euclidVec_theta3Vec hT hw) := by
  have hn : ‖euclidVec T (theta3Vec T hT w)‖ = 1 := norm_euclidVec_theta3Vec hT hw
  have hu : ‖euclidVec T (theta3Vec T hT w)‖⁻¹ • euclidVec T (theta3Vec T hT w) =
      euclidVec T (theta3Vec T hT w) := by
    rw [hn, inv_one, one_smul]
  simp only [vartheta3, hu]

/-! ### 5. Full Grass-Lattice Mapping $\vartheta$ and Codeword Vector -/

/-- Transmitted unit-norm codeword vector $\mathbf{x}(\mathbf{a}, \mathbf{b}) =
\begin{bmatrix} \sqrt{1 - \|\mathbf{w}\|_2^2} \\ \mathbf{w} \end{bmatrix} \in \mathbb{C}^T$
where $\mathbf{w} = (\vartheta_2 \circ \vartheta_1)(\mathbf{a}, \mathbf{b})$ (for $T \ge 2$). -/
def codewordVec (T : ℕ) (hT : 2 ≤ T) (p : HypercubePoint T) : Fin T → ℂ :=
  theta3Vec T (by omega) (vartheta2 T (vartheta1 T p))

/-- Definitional formula for `codewordVec`. -/
theorem codewordVec_def (T : ℕ) (hT : 2 ≤ T) (p : HypercubePoint T) :
    codewordVec T hT p = theta3Vec T (by omega) (vartheta2 T (vartheta1 T p)) := by
  rfl

/-- Full Grass-Lattice mapping $\vartheta = \vartheta_3 \circ \vartheta_2 \circ \vartheta_1 :
\mathcal{I} \to \mathbb{G}(1, \mathbb{C}^T)$ (for $T \ge 2$). -/
def vartheta (T : ℕ) (hT : 2 ≤ T) (p : HypercubePoint T) :
    TauCeti.finiteGrassmannian ℂ 1 T :=
  vartheta3 T (by omega) (vartheta2 T (vartheta1 T p))

/-- Composition identity $\vartheta = \vartheta_3 \circ \vartheta_2 \circ \vartheta_1$. -/
theorem vartheta_def (T : ℕ) (hT : 2 ≤ T) (p : HypercubePoint T) :
    vartheta T hT p = vartheta3 T (by omega) (vartheta2 T (vartheta1 T p)) := by
  rfl

/-! ### 6. SIMO Channel Model, Constellation Lattice, Hopf Map, and Decoders -/

/-- Noncoherent SIMO block-fading channel model
$\mathbf{Y} = \mathbf{x}\mathbf{h}^{\mathrm{T}} + \sqrt{\frac{1}{T\rho}} \mathbf{W}$. -/
def simoReceivedSignal {T N : ℕ} (x : Fin T → ℂ) (h : Fin N → ℂ) (ρ : ℝ)
    (W : Matrix (Fin T) (Fin N) ℂ) : Matrix (Fin T) (Fin N) ℂ :=
  Matrix.of fun t n => x t * h n + (Real.sqrt (1 / ((T : ℝ) * ρ)) : ℂ) * W t n

/-- Entrywise formula for `simoReceivedSignal`. -/
@[simp, grind =]
theorem simoReceivedSignal_apply {T N : ℕ} (x : Fin T → ℂ) (h : Fin N → ℂ) (ρ : ℝ)
    (W : Matrix (Fin T) (Fin N) ℂ) (t : Fin T) (n : Fin N) :
    simoReceivedSignal x h ρ W t n =
      x t * h n + (Real.sqrt (1 / ((T : ℝ) * ρ)) : ℂ) * W t n := by
  rfl

/-- Maximum-likelihood correlation objective $\|\mathbf{Y}^{\mathrm{H}} \mathbf{x}\|_2^2$. -/
def mlMetric {T N : ℕ} (Y : Matrix (Fin T) (Fin N) ℂ) (x : Fin T → ℂ) : ℝ :=
  ∑ n : Fin N, ‖∑ t : Fin T, star (Y t n) * x t‖ ^ 2

/-- Definitional formula for `mlMetric`. -/
theorem mlMetric_def {T N : ℕ} (Y : Matrix (Fin T) (Fin N) ℂ) (x : Fin T → ℂ) :
    mlMetric Y x = ∑ n : Fin N, ‖∑ t : Fin T, star (Y t n) * x t‖ ^ 2 := by
  rfl

/-- Maximum-likelihood codeword criterion $\tilde{\mathbf{x}} \in \arg\max_{\mathbf{x} \in
\mathcal{C}} \|\mathbf{Y}^{\mathrm{H}} \mathbf{x}\|_2^2$. -/
def IsMLCodeword {T N : ℕ} (C : Set (Fin T → ℂ)) (Y : Matrix (Fin T) (Fin N) ℂ)
    (x : Fin T → ℂ) : Prop :=
  x ∈ C ∧ ∀ x' ∈ C, mlMetric Y x' ≤ mlMetric Y x

/-- Unfolding characterization of `IsMLCodeword`. -/
theorem isMLCodeword_iff {T N : ℕ} (C : Set (Fin T → ℂ)) (Y : Matrix (Fin T) (Fin N) ℂ)
    (x : Fin T → ℂ) :
    IsMLCodeword C Y x ↔ x ∈ C ∧ ∀ x' ∈ C, mlMetric Y x' ≤ mlMetric Y x := by
  rfl

/-- Equispaced $B$-bit scalar lattice point $\hat{x}_p = \alpha + p \frac{1 - 2\alpha}{2^B - 1}$
for $0 \le p \le 2^B - 1$. -/
def latticePoint (B : ℕ) (α : ℝ) (p : Fin (2 ^ B)) : ℝ :=
  α + (p : ℝ) * (1 - 2 * α) / ((2 ^ B : ℝ) - 1)

/-- Definitional formula for `latticePoint`. -/
theorem latticePoint_def (B : ℕ) (α : ℝ) (p : Fin (2 ^ B)) :
    latticePoint B α p = α + (p : ℝ) * (1 - 2 * α) / ((2 ^ B : ℝ) - 1) := by
  rfl

/-- The finite set of $2^B$ equispaced real lattice levels in $[\alpha, 1 - \alpha]$. -/
def latticeSet (B : ℕ) (α : ℝ) : Set ℝ :=
  Set.range (latticePoint B α)

/-- Membership characterization for `latticeSet`. -/
@[simp, grind =]
theorem mem_latticeSet_iff {B : ℕ} {α x : ℝ} :
    x ∈ latticeSet B α ↔ ∃ p : Fin (2 ^ B), latticePoint B α p = x := by
  rfl

/-- Product lattice in $\mathcal{I} = (0,1)^{2(T-1)}$ formed by choosing each real and imaginary
component $a_k, b_k$ from `latticeSet B α`. -/
def grassLatticeGrid (T B : ℕ) (α : ℝ) : Set (HypercubePoint T) :=
  {p | (∀ k, p.1 k ∈ latticeSet B α) ∧ (∀ k, p.2 k ∈ latticeSet B α)}

/-- Membership characterization for `grassLatticeGrid`. -/
@[simp, grind =]
theorem mem_grassLatticeGrid_iff {T B : ℕ} {α : ℝ} (p : HypercubePoint T) :
    p ∈ grassLatticeGrid T B α ↔
      (∀ k, p.1 k ∈ latticeSet B α) ∧ (∀ k, p.2 k ∈ latticeSet B α) := by
  rfl

/-- The Grass-Lattice Grassmannian constellation $\mathcal{C} \subset \mathbb{G}(1, \mathbb{C}^T)$
generated by mapping `grassLatticeGrid T B α` through $\vartheta$. -/
def grassLatticeCodebook (T B : ℕ) (hT : 2 ≤ T) (α : ℝ) :
    Set (TauCeti.finiteGrassmannian ℂ 1 T) :=
  vartheta T hT '' grassLatticeGrid T B α

/-- Definitional formula for `grassLatticeCodebook`. -/
theorem grassLatticeCodebook_def (T B : ℕ) (hT : 2 ≤ T) (α : ℝ) :
    grassLatticeCodebook T B hT α = vartheta T hT '' grassLatticeGrid T B α := by
  rfl

/-- The set of unit-norm codeword vectors $\mathbf{x}(\mathbf{a}, \mathbf{b}) \in \mathbb{C}^T$
in the Grass-Lattice constellation. -/
def grassLatticeCodebookVecs (T B : ℕ) (hT : 2 ≤ T) (α : ℝ) : Set (Fin T → ℂ) :=
  codewordVec T hT '' grassLatticeGrid T B α

/-- Definitional formula for `grassLatticeCodebookVecs`. -/
theorem grassLatticeCodebookVecs_def (T B : ℕ) (hT : 2 ≤ T) (α : ℝ) :
    grassLatticeCodebookVecs T B hT α = codewordVec T hT '' grassLatticeGrid T B α := by
  rfl

/-- Spectral efficiency (rate in b/s/Hz) $R = \frac{2B(T-1)}{T}$ of the Grass-Lattice
constellation. -/
def spectralEfficiency (T B : ℕ) : ℝ :=
  (2 * (B : ℝ) * ((T : ℝ) - 1)) / (T : ℝ)

/-- Definitional formula for `spectralEfficiency`. -/
theorem spectralEfficiency_def (T B : ℕ) :
    spectralEfficiency T B = (2 * (B : ℝ) * ((T : ℝ) - 1)) / (T : ℝ) := by
  rfl

/-- Hopf map $p(x_1, x_2) = (2 x_1 x_2^*, |x_2|^2 - |x_1|^2)$ from unit-norm pairs
$(x_1, x_2) \in \mathbb{R} \times \mathbb{C}$ to the two-sphere $\mathbb{S}^2 \subset
\mathbb{C} \times \mathbb{R}$. -/
def hopfMap (x₁ : ℝ) (x₂ : ℂ) : ℂ × ℝ :=
  (2 * (x₁ : ℂ) * star x₂, ‖x₂‖ ^ 2 - x₁ ^ 2)

/-- Definitional formula for `hopfMap`. -/
theorem hopfMap_def (x₁ : ℝ) (x₂ : ℂ) :
    hopfMap x₁ x₂ = (2 * (x₁ : ℂ) * star x₂, ‖x₂‖ ^ 2 - x₁ ^ 2) := by
  rfl

/-- Step 1 of the Grass-Lattice decoder: given $\mathbf{y} = (v_0, \mathbf{v}) \in \mathbb{C}^T$,
compute $\mathbf{w} = \mathbf{v} \frac{|v_0|}{v_0 \|\mathbf{y}\|_2} \in \mathbb{C}^{T-1}$ (returning
$0$ when $v_0 = 0$). -/
def decodeUnitBall (T : ℕ) (hT : 1 ≤ T) (y : Fin T → ℂ) : Fin (T - 1) → ℂ :=
  let v₀ := y ⟨0, hT⟩
  let scale : ℂ := ((‖v₀‖ : ℝ) : ℂ) / (v₀ * ((‖euclidVec T y‖ : ℝ) : ℂ))
  fun k => scale * y ⟨k.1 + 1, by omega⟩

/-- Componentwise formula for `decodeUnitBall`. -/
@[simp, grind =]
theorem decodeUnitBall_apply {T : ℕ} (hT : 1 ≤ T) (y : Fin T → ℂ) (k : Fin (T - 1)) :
    decodeUnitBall T hT y k =
      (((‖y ⟨0, hT⟩‖ : ℝ) : ℂ) / (y ⟨0, hT⟩ * ((‖euclidVec T y‖ : ℝ) : ℂ))) *
        y ⟨k.1 + 1, by omega⟩ := by
  rfl

/-- Step 4 of the Grass-Lattice decoder: nearest lattice point $\lfloor x \rceil$ in
`latticeSet B α`. -/
def nearestLatticePoint (B : ℕ) (α : ℝ) (x : ℝ) : ℝ :=
  latticePoint B α
    (Finset.exists_min_image Finset.univ (fun p : Fin (2 ^ B) => |x - latticePoint B α p|)
      ⟨⟨0, Nat.two_pow_pos B⟩, Finset.mem_univ _⟩).choose

/-- Definitional formula for `nearestLatticePoint`. -/
theorem nearestLatticePoint_def (B : ℕ) (α : ℝ) (x : ℝ) :
    nearestLatticePoint B α x =
      latticePoint B α
        (Finset.exists_min_image Finset.univ (fun p : Fin (2 ^ B) => |x - latticePoint B α p|)
          ⟨⟨0, Nat.two_pow_pos B⟩, Finset.mem_univ _⟩).choose := by
  rfl

/-- Single-antenna ($N = 1$) Grass-Lattice decoder mapping a received vector $\mathbf{y} \in
\mathbb{C}^T$ through steps 1–4 to its decoded lattice point $(\mathbf{a}, \mathbf{b}) \in
\mathcal{I}$. -/
def decodeSIMO (T B : ℕ) (hT : 2 ≤ T) (α : ℝ) (y : Fin T → ℂ) : HypercubePoint T :=
  let w := decodeUnitBall T (by omega) y
  let z := vartheta2Inv T w
  let ahat := fun k => gaussianHalfCdf (z k).re
  let bhat := fun k => gaussianHalfCdf (z k).im
  (fun k => nearestLatticePoint B α (ahat k), fun k => nearestLatticePoint B α (bhat k))

/-- Definitional formula for `decodeSIMO`. -/
theorem decodeSIMO_def (T B : ℕ) (hT : 2 ≤ T) (α : ℝ) (y : Fin T → ℂ) :
    decodeSIMO T B hT α y =
      let z := vartheta2Inv T (decodeUnitBall T (by omega) y)
      (fun k => nearestLatticePoint B α (gaussianHalfCdf (z k).re),
        fun k => nearestLatticePoint B α (gaussianHalfCdf (z k).im)) := by
  rfl

/-- Unit-norm leading left singular vector $\mathbf{r} \in \mathbb{C}^T$ of a received matrix
$\mathbf{Y} \in \mathbb{C}^{T \times N}$ ($T \ge 1$), extracted as the principal eigenvector of
$\mathbf{Y}\mathbf{Y}^{\mathrm{H}}$. -/
def leadingLeftSingularVec {T N : ℕ} (hT : 1 ≤ T) (Y : Matrix (Fin T) (Fin N) ℂ) :
    Fin T → ℂ :=
  let Z := Matrix.toEuclideanLin Y
  (Z.isSymmetric_self_comp_adjoint.eigenvectorBasis
    (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := T)) ⟨0, hT⟩).ofLp

/-- Definitional formula for `leadingLeftSingularVec`. -/
theorem leadingLeftSingularVec_def {T N : ℕ} (hT : 1 ≤ T) (Y : Matrix (Fin T) (Fin N) ℂ) :
    leadingLeftSingularVec hT Y =
      let Z := Matrix.toEuclideanLin Y
      (Z.isSymmetric_self_comp_adjoint.eigenvectorBasis
        (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := T)) ⟨0, hT⟩).ofLp := by
  rfl

/-- Multi-antenna ($N \ge 1$) Grass-Lattice decoder extracting the leading left singular vector
$\mathbf{r}$ of $\mathbf{Y} \in \mathbb{C}^{T \times N}$ and applying the SIMO decoder
`decodeSIMO`. -/
def decodeMIMO (T N B : ℕ) (hT : 2 ≤ T) (α : ℝ) (Y : Matrix (Fin T) (Fin N) ℂ) :
    HypercubePoint T :=
  decodeSIMO T B hT α (leadingLeftSingularVec (by omega) Y)

/-- Definitional formula for `decodeMIMO`. -/
theorem decodeMIMO_def (T N B : ℕ) (hT : 2 ≤ T) (α : ℝ) (Y : Matrix (Fin T) (Fin N) ℂ) :
    decodeMIMO T N B hT α Y =
      decodeSIMO T B hT α (leadingLeftSingularVec (by omega) Y) := by
  rfl

end Papers.arxiv_2209_04172
