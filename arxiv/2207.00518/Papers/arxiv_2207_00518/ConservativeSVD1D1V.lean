module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jing-Mei Qiu, "A Local Macroscopic
   Conservative (LoMaC) low rank tensor method for the Vlasov dynamics", arXiv:2207.00518,
   https://arxiv.org/abs/2207.00518. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Low-Rank 1D1V Representation and Conservative SVD Truncation

Formalizes Sections 3.1 and 3.2 (including Algorithm 1) of Wei Guo and Jing-Mei Qiu, *"A Local
Macroscopic Conservative (LoMaC) low rank tensor method for the Vlasov dynamics"*
(`arXiv:2207.00518v1`):

1. **Low-rank 1D1V discrete representation**: rank-$r$ tensor/matrix expansion
   $\mathbf{f} = \sum_{l=1}^r C_l\,\mathbf{U}_l^{(1)} \otimes \mathbf{U}_l^{(2)}$
   (`lowRankMatrix1D1V`), matrix-rank bound $\le r$, and Algorithm 1 upwind-SSP basis-addition step
   (`sspUpwindPredictor1D1V`).
2. **Discrete $l^2$ and weighted $l^2_{\mathbf{w}}$ velocity inner products**: `velInner`,
   `velWeightedInner`, isometric embedding `velWeightedIso` into `EuclideanSpace ℝ (Fin Nv)`,
   discrete macroscopic densities `discreteRho1D`, `discreteJ1D`, `discreteKappa1D`, and their
   factorized low-rank evaluation formulas.
3. **Rescaled weighted orthogonal projection onto $\mathcal{N} = \mathrm{span}\{\mathbf{1}_v,
   \mathbf{v}, \mathbf{v}^2\}$**: symmetric velocity-grid structure `IsSymmetricVelGrid`
   (instantiated on uniform grids $[-v_{\max}, v_{\max}]$ with Gaussian weights
   $w(v) = \exp(-v^2/2)$ for $N_v \ge 3$), orthogonal basis $\{\mathbf{1}_v, \mathbf{v},
   \mathbf{v}^2 - c\mathbf{1}_v\}$, rank-$3$ macroscopic component `f1RankThree1D`, proof that
   it coincides with the rescaled weighted orthogonal projection onto
   `momentSubspace1D`, exact reproduction of
   $(\boldsymbol{\rho}, \mathbf{J}, \boldsymbol{\kappa})$, and vanishing discrete moments of the
   remainder $\mathbf{f}_2 = \mathbf{f} - \mathbf{f}_1$.
4. **Genuine finite-dimensional SVD threshold truncation**: `svdTruncateLin` and `svdTruncate`
   built from `Matrix.toEuclideanLin`, `LinearMap.singularValues`, and
   `LinearMap.rightSingularBasis`, proving $\ker(A) \subseteq \ker(\mathcal{T}_\varepsilon(A))$ for
   all $\varepsilon \ge 0$, spectral error bound $\le \varepsilon$, rank bound by surviving
   singular values, and exact preservation of discrete mass, momentum, and kinetic energy densities
   by the conservative truncation $T_c(\mathbf{f})$.

## Main declarations

* `Papers.arxiv_2207_00518.lowRankMatrix1D1V`,
  `Papers.arxiv_2207_00518.lowRankMatrix1D1V_rank_le`
* `Papers.arxiv_2207_00518.velInner`, `Papers.arxiv_2207_00518.velWeightedInner`,
  `Papers.arxiv_2207_00518.velWeightedIso`
* `Papers.arxiv_2207_00518.discreteRho1D`, `Papers.arxiv_2207_00518.discreteJ1D`,
  `Papers.arxiv_2207_00518.discreteKappa1D`
* `Papers.arxiv_2207_00518.IsSymmetricVelGrid`,
  `Papers.arxiv_2207_00518.isSymmetricVelGrid_uniformGaussian`
* `Papers.arxiv_2207_00518.momentSubspace1D`, `Papers.arxiv_2207_00518.orthogConst1D`,
  `Papers.arxiv_2207_00518.f1RankThree1D`
* `Papers.arxiv_2207_00518.f1RankThree1D_is_rescaled_orthogProj`,
  `Papers.arxiv_2207_00518.f1RankThree1D_moments`
* `Papers.arxiv_2207_00518.svdTruncateLin`, `Papers.arxiv_2207_00518.svdTruncate`,
  `Papers.arxiv_2207_00518.weightedSVDTruncate1D`,
  `Papers.arxiv_2207_00518.conservativeTruncate1D`,
  `Papers.arxiv_2207_00518.conservativeTruncate1D_preserves_moments`
* `Papers.arxiv_2207_00518.sspUpwindPredictor1D1V`,
  `Papers.arxiv_2207_00518.alg1Step1D1V`
* `Papers.arxiv_2207_00518.literal_double_hv_f1_rho_ne`

## Source correspondence

* `algorithm.tex` (`arXiv:2207.00518v1`, Sections 3.1–3.2,
  lines 49–272): `\label{eq: x_grid}`,
  `\label{eq: fn+1star}`.

## Formalization Notes

* In `algorithm.tex:145-148`, $\langle \mathbf{f}, \mathbf{g}
  \rangle_{\mathbf{w}}$ is written as $\sum_j f_j g_j w_j$ with $w_j = w(v_j) h_v$, while
  `\label{eq: inner_prod_2_d}` includes an explicit $h_v$ factor and `\label{eq:f1}` multiplies by
  $\mathbf{w}$. Substituting $w_j = w(v_j) h_v$ literally into `\label{eq:f1}` scales the discrete
  moments by an extra factor of $h_v$ (`literal_double_hv_f1_rho_ne`). Adopting Section 4's
  point-value convention (`algorithm.tex:480-486`) where $w_j =
  w(v_j) > 0$ and $\langle \mathbf{f}, \mathbf{g} \rangle_{\mathbf{w}} = h_v \sum_j f_j g_j w_j$
  makes `\label{eq: rescale}`–`\label{eq: Tc}` hold identically for every $h_v > 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_00518

open scoped InnerProductSpace Matrix RealInnerProductSpace

/-! ### 1. Low-rank 1D1V discrete matrices and velocity inner products -/

section LowRankAndInnerProducts

/-- Discrete 1D1V low-rank matrix representation:
$f_{ij} = \sum_{l=1}^r C_l\, U_{l,i}^{(1)} U_{l,j}^{(2)}$. -/
def lowRankMatrix1D1V {ιx : Type*} {Nv r : ℕ} (C : Fin r → ℝ)
    (U1 : Fin r → ιx → ℝ) (U2 : Fin r → Fin Nv → ℝ) : Matrix ιx (Fin Nv) ℝ :=
  Matrix.of fun i j ↦ ∑ l : Fin r, C l * U1 l i * U2 l j

theorem lowRankMatrix1D1V_def {ιx : Type*} {Nv r : ℕ} (C : Fin r → ℝ)
    (U1 : Fin r → ιx → ℝ) (U2 : Fin r → Fin Nv → ℝ) :
    lowRankMatrix1D1V C U1 U2 = Matrix.of fun i j ↦ ∑ l : Fin r, C l * U1 l i * U2 l j := by rfl

@[simp]
theorem lowRankMatrix1D1V_apply {ιx : Type*} {Nv r : ℕ} (C : Fin r → ℝ)
    (U1 : Fin r → ιx → ℝ) (U2 : Fin r → Fin Nv → ℝ) (i : ιx) (j : Fin Nv) :
    lowRankMatrix1D1V C U1 U2 i j = ∑ l : Fin r, C l * U1 l i * U2 l j := by rfl

/-- Outer-product sum decomposition of `lowRankMatrix1D1V`. -/
theorem lowRankMatrix1D1V_eq_sum_vecMulVec {ιx : Type*} {Nv r : ℕ} (C : Fin r → ℝ)
    (U1 : Fin r → ιx → ℝ) (U2 : Fin r → Fin Nv → ℝ) :
    lowRankMatrix1D1V C U1 U2 = ∑ l : Fin r, C l • Matrix.vecMulVec (U1 l) (U2 l) := by
  ext i j
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply, mul_assoc]

/-- The matrix rank of a rank-$r$ representation `lowRankMatrix1D1V C U1 U2` is at most $r$. -/
theorem lowRankMatrix1D1V_rank_le {ιx : Type*} {Nv r : ℕ} (C : Fin r → ℝ)
    (U1 : Fin r → ιx → ℝ) (U2 : Fin r → Fin Nv → ℝ) :
    (lowRankMatrix1D1V C U1 U2).rank ≤ r := by
  have hfactor : lowRankMatrix1D1V C U1 U2 =
      Matrix.of (fun i l ↦ C l * U1 l i) * Matrix.of (fun l j ↦ U2 l j) := by
    ext i j
    simp [Matrix.mul_apply, mul_assoc]
  rw [hfactor]
  exact (Matrix.rank_mul_le_right _ _).trans
    ((Matrix.rank_le_card_height (Matrix.of fun l j ↦ U2 l j)).trans (by simp))

/-- Standard discrete velocity $l^2$ inner product
$\langle \mathbf{g}, \mathbf{h} \rangle = h_v \sum_j g_j h_j$. -/
def velInner {Nv : ℕ} (hv : ℝ) (g h : Fin Nv → ℝ) : ℝ :=
  hv * ∑ j : Fin Nv, g j * h j

theorem velInner_def {Nv : ℕ} (hv : ℝ) (g h : Fin Nv → ℝ) :
    velInner hv g h = hv * ∑ j : Fin Nv, g j * h j := by rfl

@[simp]
theorem velInner_zero_left {Nv : ℕ} (hv : ℝ) (h : Fin Nv → ℝ) :
    velInner hv 0 h = 0 := by simp [velInner_def]

@[simp]
theorem velInner_zero_right {Nv : ℕ} (hv : ℝ) (g : Fin Nv → ℝ) :
    velInner hv g 0 = 0 := by simp [velInner_def]

theorem velInner_comm {Nv : ℕ} (hv : ℝ) (g h : Fin Nv → ℝ) :
    velInner hv g h = velInner hv h g := by
  simp only [velInner_def]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (g j) (h j)

theorem velInner_add_left {Nv : ℕ} (hv : ℝ) (g₁ g₂ h : Fin Nv → ℝ) :
    velInner hv (g₁ + g₂) h = velInner hv g₁ h + velInner hv g₂ h := by
  simp [velInner_def, add_mul, Finset.sum_add_distrib, mul_add]

theorem velInner_sub_left {Nv : ℕ} (hv : ℝ) (g₁ g₂ h : Fin Nv → ℝ) :
    velInner hv (g₁ - g₂) h = velInner hv g₁ h - velInner hv g₂ h := by
  simp [velInner_def, sub_mul, Finset.sum_sub_distrib, mul_sub]

theorem velInner_smul_left {Nv : ℕ} (hv a : ℝ) (g h : Fin Nv → ℝ) :
    velInner hv (a • g) h = a * velInner hv g h := by
  simp only [velInner_def, Pi.smul_apply, smul_eq_mul]
  calc hv * ∑ j : Fin Nv, a * g j * h j
      = hv * (a * ∑ j : Fin Nv, g j * h j) := by
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = a * (hv * ∑ j : Fin Nv, g j * h j) := by ring

/-- Quadrature-weighted discrete velocity inner product
$\langle \mathbf{g}, \mathbf{h} \rangle_{\mathbf{w}} = h_v \sum_j g_j h_j w_j$
(`\label{eq: inner_prod_d}` / `\label{eq: 2d2v_inner_w}`). -/
def velWeightedInner {Nv : ℕ} (hv : ℝ) (w g h : Fin Nv → ℝ) : ℝ :=
  hv * ∑ j : Fin Nv, g j * h j * w j

theorem velWeightedInner_def {Nv : ℕ} (hv : ℝ) (w g h : Fin Nv → ℝ) :
    velWeightedInner hv w g h = hv * ∑ j : Fin Nv, g j * h j * w j := by rfl

/-- Squared weighted norm $\lVert\mathbf{g}\rVert_{\mathbf{w}}^2 =
\langle \mathbf{g}, \mathbf{g} \rangle_{\mathbf{w}}$. -/
def velWeightedNormSq {Nv : ℕ} (hv : ℝ) (w g : Fin Nv → ℝ) : ℝ :=
  velWeightedInner hv w g g

theorem velWeightedNormSq_def {Nv : ℕ} (hv : ℝ) (w g : Fin Nv → ℝ) :
    velWeightedNormSq hv w g = velWeightedInner hv w g g := by rfl

theorem velWeightedInner_comm {Nv : ℕ} (hv : ℝ) (w g h : Fin Nv → ℝ) :
    velWeightedInner hv w g h = velWeightedInner hv w h g := by
  simp only [velWeightedInner_def]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem velWeightedInner_add_left {Nv : ℕ} (hv : ℝ) (w g₁ g₂ h : Fin Nv → ℝ) :
    velWeightedInner hv w (g₁ + g₂) h =
      velWeightedInner hv w g₁ h + velWeightedInner hv w g₂ h := by
  simp [velWeightedInner_def, add_mul, Finset.sum_add_distrib, mul_add]

theorem velWeightedInner_sub_left {Nv : ℕ} (hv : ℝ) (w g₁ g₂ h : Fin Nv → ℝ) :
    velWeightedInner hv w (g₁ - g₂) h =
      velWeightedInner hv w g₁ h - velWeightedInner hv w g₂ h := by
  simp [velWeightedInner_def, sub_mul, Finset.sum_sub_distrib, mul_sub]

theorem velWeightedInner_smul_left {Nv : ℕ} (hv a : ℝ) (w g h : Fin Nv → ℝ) :
    velWeightedInner hv w (a • g) h = a * velWeightedInner hv w g h := by
  simp only [velWeightedInner_def, Pi.smul_apply, smul_eq_mul]
  calc hv * ∑ j : Fin Nv, a * g j * h j * w j
      = hv * (a * ∑ j : Fin Nv, g j * h j * w j) := by
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = a * (hv * ∑ j : Fin Nv, g j * h j * w j) := by ring

/-- Duality between rescaling by $\mathbf{w}$ and `velWeightedInner`:
$\langle \mathbf{w} \star \mathbf{g}, \mathbf{h} \rangle = \langle \mathbf{g}, \mathbf{h}
\rangle_{\mathbf{w}}$. -/
theorem velInner_mul_weight_left {Nv : ℕ} (hv : ℝ) (w g h : Fin Nv → ℝ) :
    velInner hv (fun j ↦ w j * g j) h = velWeightedInner hv w g h := by
  simp only [velInner_def, velWeightedInner_def]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Rescaling identity $\langle \mathbf{f} / \mathbf{w}, \mathbf{g} \rangle_{\mathbf{w}} =
\langle \mathbf{f}, \mathbf{g} \rangle$ for nowhere-vanishing weights. -/
theorem velWeightedInner_div_weight_left {Nv : ℕ} (hv : ℝ) {w : Fin Nv → ℝ}
    (hw : ∀ j, w j ≠ 0) (f g : Fin Nv → ℝ) :
    velWeightedInner hv w (fun j ↦ f j / w j) g = velInner hv f g := by
  simp only [velWeightedInner_def, velInner_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hwj := hw j
  field_simp [hwj]

/-- Canonical linear equivalence $g \mapsto (\sqrt{h_v w_j}\, g_j)_j$ identifying
$(\mathbb{R}^{N_v}, \langle \cdot, \cdot \rangle_{\mathbf{w}})$ with
`EuclideanSpace ℝ (Fin Nv)` when $h_v > 0$ and $w_j > 0$. -/
def velWeightedIso {Nv : ℕ} (hv : ℝ) (w : Fin Nv → ℝ)
    (hhv : 0 < hv) (hw : ∀ j, 0 < w j) :
    (Fin Nv → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin Nv) where
  toFun g := WithLp.toLp 2 fun j ↦ Real.sqrt (hv * w j) * g j
  map_add' g₁ g₂ := by ext j; simp [mul_add]
  map_smul' a g := by ext j; simp [mul_left_comm]
  invFun u j := u.ofLp j / Real.sqrt (hv * w j)
  left_inv g := by
    ext j
    have hpos : 0 < Real.sqrt (hv * w j) := Real.sqrt_pos.mpr (mul_pos hhv (hw j))
    exact mul_div_cancel_left₀ (g j) hpos.ne'
  right_inv u := by
    ext j
    have hpos : 0 < Real.sqrt (hv * w j) := Real.sqrt_pos.mpr (mul_pos hhv (hw j))
    exact mul_div_cancel₀ (u.ofLp j) hpos.ne'

@[simp]
theorem velWeightedIso_inner {Nv : ℕ} {hv : ℝ} {w : Fin Nv → ℝ}
    (hhv : 0 < hv) (hw : ∀ j, 0 < w j) (g h : Fin Nv → ℝ) :
    ⟪velWeightedIso hv w hhv hw g, velWeightedIso hv w hhv hw h⟫ =
      velWeightedInner hv w g h := by
  simp only [velWeightedIso, LinearEquiv.coe_mk, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, velWeightedInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnn : 0 ≤ hv * w j := (mul_pos hhv (hw j)).le
  calc Real.sqrt (hv * w j) * h j * (Real.sqrt (hv * w j) * g j)
      = (Real.sqrt (hv * w j) * Real.sqrt (hv * w j)) * (g j * h j) := by ring
    _ = hv * (g j * h j * w j) := by rw [Real.mul_self_sqrt hnn]; ring

/-! ### 2. Discrete macroscopic moments -/

/-- Discrete macroscopic mass (charge) density $\rho_i = \langle \mathbf{f}_{i,:}, \mathbf{1}_v
\rangle$. -/
def discreteRho1D {ιx : Type*} {Nv : ℕ} (hv : ℝ) (f : Matrix ιx (Fin Nv) ℝ) (i : ιx) : ℝ :=
  velInner hv (f i) 1

theorem discreteRho1D_def {ιx : Type*} {Nv : ℕ} (hv : ℝ) (f : Matrix ιx (Fin Nv) ℝ) (i : ιx) :
    discreteRho1D hv f i = velInner hv (f i) 1 := by rfl

/-- Discrete macroscopic momentum (current) density $J_i = \langle \mathbf{f}_{i,:}, \mathbf{v}
\rangle$. -/
def discreteJ1D {ιx : Type*} {Nv : ℕ} (hv : ℝ) (v : Fin Nv → ℝ)
    (f : Matrix ιx (Fin Nv) ℝ) (i : ιx) : ℝ :=
  velInner hv (f i) v

theorem discreteJ1D_def {ιx : Type*} {Nv : ℕ} (hv : ℝ) (v : Fin Nv → ℝ)
    (f : Matrix ιx (Fin Nv) ℝ) (i : ιx) :
    discreteJ1D hv v f i = velInner hv (f i) v := by rfl

/-- Discrete macroscopic kinetic energy density
$\kappa_i = \langle \mathbf{f}_{i,:}, \frac{1}{2}\mathbf{v}^2 \rangle$. -/
def discreteKappa1D {ιx : Type*} {Nv : ℕ} (hv : ℝ) (v : Fin Nv → ℝ)
    (f : Matrix ιx (Fin Nv) ℝ) (i : ιx) : ℝ :=
  velInner hv (f i) (fun j ↦ (1 / 2 : ℝ) * v j ^ 2)

theorem discreteKappa1D_def {ιx : Type*} {Nv : ℕ} (hv : ℝ) (v : Fin Nv → ℝ)
    (f : Matrix ιx (Fin Nv) ℝ) (i : ιx) :
    discreteKappa1D hv v f i = velInner hv (f i) (fun j ↦ (1 / 2 : ℝ) * v j ^ 2) := by rfl

/-- Factorized low-rank evaluation of discrete mass, momentum, and kinetic energy densities. -/
theorem discreteMoments1D_lowRankMatrix1D1V {ιx : Type*} {Nv r : ℕ} (hv : ℝ)
    (v : Fin Nv → ℝ) (C : Fin r → ℝ) (U1 : Fin r → ιx → ℝ) (U2 : Fin r → Fin Nv → ℝ)
    (i : ιx) :
    discreteRho1D hv (lowRankMatrix1D1V C U1 U2) i =
        ∑ l : Fin r, C l * velInner hv (U2 l) 1 * U1 l i ∧
      discreteJ1D hv v (lowRankMatrix1D1V C U1 U2) i =
        ∑ l : Fin r, C l * velInner hv (U2 l) v * U1 l i ∧
      discreteKappa1D hv v (lowRankMatrix1D1V C U1 U2) i =
        ∑ l : Fin r, C l * velInner hv (U2 l) (fun j ↦ (1 / 2 : ℝ) * v j ^ 2) * U1 l i := by
  have hgen : ∀ obs : Fin Nv → ℝ,
      velInner hv (lowRankMatrix1D1V C U1 U2 i) obs =
        ∑ l : Fin r, C l * velInner hv (U2 l) obs * U1 l i := by
    intro obs
    simp only [velInner_def, lowRankMatrix1D1V_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  exact ⟨hgen 1, hgen v, hgen _⟩

end LowRankAndInnerProducts

/-! ### 3. Symmetric velocity grid, moment subspace $\mathcal{N}$, and rank-3 projection -/

section ConservativeProjection

/-- Standing symmetry and non-degeneracy properties of the discrete velocity grid
`\label{eq: v_grid}` and positive even weight $w(v)$ (`algorithm.tex:69, 126`): positive mesh step
$h_v > 0$, strictly positive weights $w_j > 0$, reflection antisymmetry $v_{\mathrm{rev}(j)} =
-v_j$ and symmetry $w_{\mathrm{rev}(j)} = w_j$, a nonzero grid velocity, and at least two distinct
speed magnitudes $\lvert v_{j_1} \rvert \neq \lvert v_{j_2} \rvert$ so $\{1, v, v^2\}$ is
$3$-dimensional. -/
structure IsSymmetricVelGrid {Nv : ℕ} (hv : ℝ) (v w : Fin Nv → ℝ) : Prop where
  /-- Positive velocity grid spacing $h_v > 0$. -/
  hv_pos : 0 < hv
  /-- Strictly positive weight evaluations $w_j > 0$. -/
  w_pos : ∀ j : Fin Nv, 0 < w j
  /-- Antisymmetry of velocity nodes under index reversal. -/
  v_rev : ∀ j : Fin Nv, v (Fin.rev j) = -v j
  /-- Evenness of weight evaluations under index reversal. -/
  w_rev : ∀ j : Fin Nv, w (Fin.rev j) = w j
  /-- At least one velocity node is nonzero. -/
  exists_v_ne_zero : ∃ j : Fin Nv, v j ≠ 0
  /-- At least two distinct speed magnitudes exist on the grid. -/
  exists_abs_ne : ∃ j₁ j₂ : Fin Nv, |v j₁| ≠ |v j₂|

/-- Uniform velocity grid $v_j = -v_{\max} + j \cdot \frac{2 v_{\max}}{N_v - 1}$ on
$[-v_{\max}, v_{\max}]$. -/
def uniformVelGrid (Nv : ℕ) (vmax : ℝ) (j : Fin Nv) : ℝ :=
  -vmax + (j : ℝ) * (2 * vmax / ((Nv : ℝ) - 1))

/-- Standard Gaussian velocity weight $w(v) = \exp(-v^2 / 2)$ (`algorithm.tex:126`). -/
def gaussianVelWeight {Nv : ℕ} (v : Fin Nv → ℝ) (j : Fin Nv) : ℝ :=
  Real.exp (-(v j ^ 2) / 2)

/-- Non-vacuity witness: for every $N_v \ge 3$ and $v_{\max} > 0$, the uniform grid on
$[-v_{\max}, v_{\max}]$ with mesh size $h_v = \frac{2 v_{\max}}{N_v - 1}$ and Gaussian weight
$\exp(-v^2/2)$ satisfies `IsSymmetricVelGrid`. -/
theorem isSymmetricVelGrid_uniformGaussian {Nv : ℕ} (hNv : 3 ≤ Nv) {vmax : ℝ}
    (hvmax : 0 < vmax) :
    IsSymmetricVelGrid (2 * vmax / ((Nv : ℝ) - 1))
      (uniformVelGrid Nv vmax) (gaussianVelWeight (uniformVelGrid Nv vmax)) := by
  have hNv1 : (0 : ℝ) < (Nv : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (Nv : ℝ) := by exact_mod_cast hNv
    linarith
  have hhv : 0 < 2 * vmax / ((Nv : ℝ) - 1) := div_pos (by linarith) hNv1
  have hv_rev : ∀ j : Fin Nv,
      uniformVelGrid Nv vmax (Fin.rev j) = -uniformVelGrid Nv vmax j := by
    intro j
    simp only [uniformVelGrid, Fin.val_rev]
    have hjle : (j : ℕ) + 1 ≤ Nv := j.isLt
    rw [Nat.cast_sub hjle, Nat.cast_add, Nat.cast_one]
    have hne : (Nv : ℝ) - 1 ≠ 0 := hNv1.ne'
    field_simp [hne]
    ring
  refine ⟨hhv, fun j ↦ Real.exp_pos _, hv_rev, ?_, ?_, ?_⟩
  · intro j
    simp [gaussianVelWeight, hv_rev j]
  · refine ⟨⟨0, by omega⟩, ?_⟩
    simp [uniformVelGrid, hvmax.ne']
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
    have h0 : uniformVelGrid Nv vmax ⟨0, by omega⟩ = -vmax := by simp [uniformVelGrid]
    have h1_eq : uniformVelGrid Nv vmax ⟨1, by omega⟩ = -vmax + 2 * vmax / ((Nv : ℝ) - 1) := by
      simp [uniformVelGrid]
    have h1_gt : -vmax < uniformVelGrid Nv vmax ⟨1, by omega⟩ := by
      rw [h1_eq]; linarith
    have h1_lt : uniformVelGrid Nv vmax ⟨1, by omega⟩ < vmax := by
      rw [h1_eq]
      have hdiv : 2 * vmax / ((Nv : ℝ) - 1) < 2 * vmax := by
        rw [div_lt_iff₀ hNv1]
        have : (3 : ℝ) ≤ (Nv : ℝ) := by exact_mod_cast hNv
        nlinarith
      linarith
    rw [h0, abs_neg, abs_of_pos hvmax]
    intro heq
    have habs : |uniformVelGrid Nv vmax ⟨1, by omega⟩| < vmax := abs_lt.mpr ⟨h1_gt, h1_lt⟩
    linarith

/-- Three-moment polynomial velocity subspace
$\mathcal{N} = \mathrm{span}\{\mathbf{1}_v, \mathbf{v}, \mathbf{v}^2\}$ (`algorithm.tex:123`). -/
def momentSubspace1D {Nv : ℕ} (v : Fin Nv → ℝ) : Submodule ℝ (Fin Nv → ℝ) :=
  Submodule.span ℝ {1, v, fun j ↦ v j ^ 2}

theorem momentSubspace1D_def {Nv : ℕ} (v : Fin Nv → ℝ) :
    momentSubspace1D v = Submodule.span ℝ {1, v, fun j ↦ v j ^ 2} := by rfl

/-- Orthogonalization constant $c = \frac{\langle \mathbf{1}_v, \mathbf{v}^2 \rangle_{\mathbf{w}}}
{\lVert\mathbf{1}_v\rVert_{\mathbf{w}}^2}$ (`algorithm.tex:202`). -/
def orthogConst1D {Nv : ℕ} (hv : ℝ) (w v : Fin Nv → ℝ) : ℝ :=
  velWeightedInner hv w 1 (fun j ↦ v j ^ 2) / velWeightedNormSq hv w 1

theorem orthogConst1D_def {Nv : ℕ} (hv : ℝ) (w v : Fin Nv → ℝ) :
    orthogConst1D hv w v =
      velWeightedInner hv w 1 (fun j ↦ v j ^ 2) / velWeightedNormSq hv w 1 := by rfl

/-- Odd velocity moments vanish identically on any `IsSymmetricVelGrid`. -/
theorem IsSymmetricVelGrid.odd_moments_zero {Nv : ℕ} {hv : ℝ} {v w : Fin Nv → ℝ}
    (hG : IsSymmetricVelGrid hv v w) :
    velWeightedInner hv w 1 v = 0 ∧
      velWeightedInner hv w v (fun j ↦ v j ^ 2) = 0 := by
  have hrev_sum : ∀ φ : Fin Nv → ℝ, (∀ j, φ (Fin.rev j) = -φ j) → ∑ j : Fin Nv, φ j = 0 := by
    intro φ hφ
    have hperm : ∑ j : Fin Nv, φ (Fin.revPerm j) = ∑ j : Fin Nv, φ j :=
      Equiv.Perm.sum_comp Fin.revPerm Finset.univ φ (by simp)
    have hneg : ∑ j : Fin Nv, φ (Fin.revPerm j) = -∑ j : Fin Nv, φ j := by
      simp [Fin.revPerm_apply, hφ, Finset.sum_neg_distrib]
    linarith
  refine ⟨?_, ?_⟩
  · simp only [velWeightedInner_def, Pi.one_apply, one_mul]
    rw [hrev_sum (fun j ↦ v j * w j) (fun j ↦ by rw [hG.v_rev, hG.w_rev]; ring), mul_zero]
  · simp only [velWeightedInner_def]
    rw [hrev_sum (fun j ↦ v j * v j ^ 2 * w j) (fun j ↦ by rw [hG.v_rev, hG.w_rev]; ring),
      mul_zero]

/-- All three squared weighted norms $\lVert\mathbf{1}_v\rVert_{\mathbf{w}}^2$,
$\lVert\mathbf{v}\rVert_{\mathbf{w}}^2$, and
$\lVert\mathbf{v}^2 - c\mathbf{1}_v\rVert_{\mathbf{w}}^2$ are strictly positive on any
`IsSymmetricVelGrid`. -/
theorem IsSymmetricVelGrid.basis_normSq_pos {Nv : ℕ} {hv : ℝ} {v w : Fin Nv → ℝ}
    (hG : IsSymmetricVelGrid hv v w) :
    0 < velWeightedNormSq hv w 1 ∧
      0 < velWeightedNormSq hv w v ∧
      0 < velWeightedNormSq hv w (fun j ↦ v j ^ 2 - orthogConst1D hv w v) := by
  have hpos_of_exists_ne : ∀ g : Fin Nv → ℝ, (∃ j, g j ≠ 0) → 0 < velWeightedNormSq hv w g := by
    intro g ⟨j₀, hj₀⟩
    rw [velWeightedNormSq_def, velWeightedInner_def]
    refine mul_pos hG.hv_pos ?_
    refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (mul_self_nonneg (g j)) (hG.w_pos j).le)
      ⟨j₀, Finset.mem_univ j₀, mul_pos (mul_self_pos.mpr hj₀) (hG.w_pos j₀)⟩
  obtain ⟨j₁, j₂, hj12⟩ := hG.exists_abs_ne
  refine ⟨hpos_of_exists_ne 1 ⟨j₁, one_ne_zero⟩, hpos_of_exists_ne v hG.exists_v_ne_zero, ?_⟩
  refine hpos_of_exists_ne (fun j ↦ v j ^ 2 - orthogConst1D hv w v) ?_
  by_contra! hall
  have h1 : v j₁ ^ 2 = orthogConst1D hv w v := sub_eq_zero.mp (hall j₁)
  have h2 : v j₂ ^ 2 = orthogConst1D hv w v := sub_eq_zero.mp (hall j₂)
  have hsq : |v j₁| ^ 2 = |v j₂| ^ 2 := by rw [sq_abs, sq_abs, h1, h2]
  exact hj12 ((sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp hsq)

/-- Pairwise weighted orthogonality of the basis
$\{\mathbf{1}_v, \mathbf{v}, \mathbf{v}^2 - c\mathbf{1}_v\}$ (`algorithm.tex:202`). -/
theorem IsSymmetricVelGrid.basis_orthogonal {Nv : ℕ} {hv : ℝ} {v w : Fin Nv → ℝ}
    (hG : IsSymmetricVelGrid hv v w) :
    velWeightedInner hv w 1 v = 0 ∧
      velWeightedInner hv w 1 (fun j ↦ v j ^ 2 - orthogConst1D hv w v) = 0 ∧
      velWeightedInner hv w v (fun j ↦ v j ^ 2 - orthogConst1D hv w v) = 0 := by
  obtain ⟨h1v, hv3⟩ := hG.odd_moments_zero
  obtain ⟨hnorm1, _, _⟩ := hG.basis_normSq_pos
  refine ⟨h1v, ?_, ?_⟩
  · have hsub : (fun j ↦ v j ^ 2 - orthogConst1D hv w v) =
        (fun j ↦ v j ^ 2) - orthogConst1D hv w v • (1 : Fin Nv → ℝ) := by ext j; simp
    rw [velWeightedInner_comm, hsub, velWeightedInner_sub_left, velWeightedInner_smul_left,
      velWeightedInner_comm hv w (fun j ↦ v j ^ 2) 1, velWeightedInner_comm hv w 1 1,
      ← velWeightedNormSq_def, orthogConst1D_def, div_mul_cancel₀ _ hnorm1.ne', sub_self]
  · have hsub : (fun j ↦ v j ^ 2 - orthogConst1D hv w v) =
        (fun j ↦ v j ^ 2) - orthogConst1D hv w v • (1 : Fin Nv → ℝ) := by ext j; simp
    rw [velWeightedInner_comm, hsub, velWeightedInner_sub_left, velWeightedInner_smul_left,
      velWeightedInner_comm hv w (fun j ↦ v j ^ 2) v, hv3, h1v, mul_zero, sub_zero]

/-- Rank-three macroscopic distribution $\mathbf{f}_1(\boldsymbol{\rho}, \mathbf{J},
\boldsymbol{\kappa})$ (`\label{eq:f1}`, `algorithm.tex:199-201`). -/
def f1RankThree1D {ιx : Type*} {Nv : ℕ} (hv : ℝ) (w v : Fin Nv → ℝ)
    (ρ J κ : ιx → ℝ) : Matrix ιx (Fin Nv) ℝ :=
  let c := orthogConst1D hv w v
  let b3 : Fin Nv → ℝ := fun j ↦ v j ^ 2 - c
  Matrix.of fun i j ↦
    (ρ i / velWeightedNormSq hv w 1) * (w j * 1) +
      (J i / velWeightedNormSq hv w v) * (w j * v j) +
      ((2 * κ i - c * ρ i) / velWeightedNormSq hv w b3) * (w j * b3 j)

theorem f1RankThree1D_def {ιx : Type*} {Nv : ℕ} (hv : ℝ) (w v : Fin Nv → ℝ)
    (ρ J κ : ιx → ℝ) :
    f1RankThree1D hv w v ρ J κ =
      let c := orthogConst1D hv w v
      let b3 : Fin Nv → ℝ := fun j ↦ v j ^ 2 - c
      Matrix.of fun i j ↦
        (ρ i / velWeightedNormSq hv w 1) * (w j * 1) +
          (J i / velWeightedNormSq hv w v) * (w j * v j) +
          ((2 * κ i - c * ρ i) / velWeightedNormSq hv w b3) * (w j * b3 j) := by rfl

/-- `f1RankThree1D` is an explicit rank-$\le 3$ `lowRankMatrix1D1V` tensor (`algorithm.tex:197`). -/
theorem f1RankThree1D_rank_le_three {ιx : Type*} {Nv : ℕ} (hv : ℝ)
    (w v : Fin Nv → ℝ) (ρ J κ : ιx → ℝ) :
    (f1RankThree1D hv w v ρ J κ).rank ≤ 3 := by
  let c := orthogConst1D hv w v
  let b3 : Fin Nv → ℝ := fun j ↦ v j ^ 2 - c
  let U1 : Fin 3 → ιx → ℝ := ![
    fun i ↦ ρ i / velWeightedNormSq hv w 1,
    fun i ↦ J i / velWeightedNormSq hv w v,
    fun i ↦ (2 * κ i - c * ρ i) / velWeightedNormSq hv w b3]
  let U2 : Fin 3 → Fin Nv → ℝ := ![
    fun j ↦ w j * 1,
    fun j ↦ w j * v j,
    fun j ↦ w j * b3 j]
  have heq : f1RankThree1D hv w v ρ J κ = lowRankMatrix1D1V (fun _ ↦ 1) U1 U2 := by
    ext i j
    simp [f1RankThree1D_def, lowRankMatrix1D1V_apply, Fin.sum_univ_three, U1, U2, c, b3, add_assoc]
  rw [heq]
  exact lowRankMatrix1D1V_rank_le _ _ _

/-- `f1RankThree1D hv w v ρ J κ` reproduces the exact discrete macroscopic mass, momentum, and
kinetic energy densities `(ρ, J, κ)` at every spatial grid point `i` (`algorithm.tex:203`). -/
theorem f1RankThree1D_moments {ιx : Type*} {Nv : ℕ} {hv : ℝ} {v w : Fin Nv → ℝ}
    (hG : IsSymmetricVelGrid hv v w) (ρ J κ : ιx → ℝ) (i : ιx) :
    discreteRho1D hv (f1RankThree1D hv w v ρ J κ) i = ρ i ∧
      discreteJ1D hv v (f1RankThree1D hv w v ρ J κ) i = J i ∧
      discreteKappa1D hv v (f1RankThree1D hv w v ρ J κ) i = κ i := by
  obtain ⟨hnorm1, hnormv, hnorm3⟩ := hG.basis_normSq_pos
  obtain ⟨horth1v, horth13, horthv3⟩ := hG.basis_orthogonal
  set c := orthogConst1D hv w v
  set b3 : Fin Nv → ℝ := fun j ↦ v j ^ 2 - c
  set a1 := ρ i / velWeightedNormSq hv w 1
  set a2 := J i / velWeightedNormSq hv w v
  set a3 := (2 * κ i - c * ρ i) / velWeightedNormSq hv w b3
  have hrow : f1RankThree1D hv w v ρ J κ i =
      a1 • (fun j ↦ w j * (1 : Fin Nv → ℝ) j) +
        a2 • (fun j ↦ w j * v j) +
        a3 • (fun j ↦ w j * b3 j) := by
    ext j
    simp [f1RankThree1D_def, a1, a2, a3, c, b3]
  have hcalc : ∀ obs : Fin Nv → ℝ,
      velInner hv (f1RankThree1D hv w v ρ J κ i) obs =
        a1 * velWeightedInner hv w 1 obs +
          a2 * velWeightedInner hv w v obs +
          a3 * velWeightedInner hv w b3 obs := by
    intro obs
    rw [hrow, velInner_add_left, velInner_add_left, velInner_smul_left, velInner_smul_left,
      velInner_smul_left, velInner_mul_weight_left, velInner_mul_weight_left,
      velInner_mul_weight_left]
  refine ⟨?_, ?_, ?_⟩
  · rw [discreteRho1D_def, hcalc 1, ← velWeightedNormSq_def,
      velWeightedInner_comm hv w v 1, horth1v,
      velWeightedInner_comm hv w b3 1, horth13]
    simp only [a1, mul_zero, add_zero]
    exact div_mul_cancel₀ (ρ i) hnorm1.ne'
  · rw [discreteJ1D_def, hcalc v, horth1v, ← velWeightedNormSq_def,
      velWeightedInner_comm hv w b3 v, horthv3]
    simp only [a2, mul_zero, zero_add, add_zero]
    exact div_mul_cancel₀ (J i) hnormv.ne'
  · have hobs : (fun j ↦ (1 / 2 : ℝ) * v j ^ 2) =
        (1 / 2 : ℝ) • b3 + ((1 / 2 : ℝ) * c) • (1 : Fin Nv → ℝ) := by
      ext j
      simp [b3]
      ring
    have h1_obs : velWeightedInner hv w 1 (fun j ↦ (1 / 2 : ℝ) * v j ^ 2) =
        (1 / 2 : ℝ) * c * velWeightedNormSq hv w 1 := by
      rw [velWeightedInner_comm, hobs, velWeightedInner_add_left, velWeightedInner_smul_left,
        velWeightedInner_smul_left, velWeightedInner_comm hv w b3 1, horth13,
        ← velWeightedNormSq_def]
      ring
    have hv_obs : velWeightedInner hv w v (fun j ↦ (1 / 2 : ℝ) * v j ^ 2) = 0 := by
      rw [velWeightedInner_comm, hobs, velWeightedInner_add_left, velWeightedInner_smul_left,
        velWeightedInner_smul_left, velWeightedInner_comm hv w b3 v, horthv3, horth1v]
      ring
    have h3_obs : velWeightedInner hv w b3 (fun j ↦ (1 / 2 : ℝ) * v j ^ 2) =
        (1 / 2 : ℝ) * velWeightedNormSq hv w b3 := by
      rw [velWeightedInner_comm, hobs, velWeightedInner_add_left, velWeightedInner_smul_left,
        velWeightedInner_smul_left, ← velWeightedNormSq_def, horth13]
      ring
    rw [discreteKappa1D_def, hcalc _, h1_obs, hv_obs, h3_obs]
    have h1_cancel : a1 * ((1 / 2 : ℝ) * c * velWeightedNormSq hv w 1) = (1 / 2 : ℝ) * c * ρ i := by
      simp only [a1]
      field_simp [hnorm1.ne']
    have h3_cancel : a3 * ((1 / 2 : ℝ) * velWeightedNormSq hv w b3) =
        (1 / 2 : ℝ) * (2 * κ i - c * ρ i) := by
      simp only [a3]
      field_simp [hnorm3.ne']
    rw [h1_cancel, h3_cancel]
    ring

/-- Variational characterization and agreement with
`Submodule.starProjection`: for each row $i$, the rescaled vector
$\tilde{\mathbf{f}}_{1, i} = \mathbf{f}_{1, i} / \mathbf{w}$ lies in `momentSubspace1D v`, satisfies
$\langle \tilde{\mathbf{f}}_{1, i}, \mathbf{g} \rangle_{\mathbf{w}} =
\langle \tilde{\mathbf{f}}_i, \mathbf{g} \rangle_{\mathbf{w}}$ for all $\mathbf{g} \in
\mathcal{N}$, and maps under `velWeightedIso` to `Submodule.starProjection`. -/
theorem f1RankThree1D_is_rescaled_orthogProj {ιx : Type*} {Nv : ℕ} {hv : ℝ} {v w : Fin Nv → ℝ}
    (hG : IsSymmetricVelGrid hv v w) (f : Matrix ιx (Fin Nv) ℝ) (i : ιx) :
    let f1 := f1RankThree1D hv w v (discreteRho1D hv f) (discreteJ1D hv v f)
      (discreteKappa1D hv v f)
    let f1_tilde : Fin Nv → ℝ := fun j ↦ f1 i j / w j
    let f_tilde : Fin Nv → ℝ := fun j ↦ f i j / w j
    f1_tilde ∈ momentSubspace1D v ∧
      (∀ g ∈ momentSubspace1D v,
        velWeightedInner hv w f1_tilde g = velWeightedInner hv w f_tilde g) ∧
      velWeightedIso hv w hG.hv_pos hG.w_pos f1_tilde =
        ((momentSubspace1D v).map
          (velWeightedIso hv w hG.hv_pos hG.w_pos).toLinearMap).starProjection
          (velWeightedIso hv w hG.hv_pos hG.w_pos f_tilde) := by
  intro f1 f1_tilde f_tilde
  have hw_ne : ∀ j, w j ≠ 0 := fun j ↦ (hG.w_pos j).ne'
  obtain ⟨hrho, hJ, hkap⟩ :=
    f1RankThree1D_moments hG (discreteRho1D hv f) (discreteJ1D hv v f) (discreteKappa1D hv v f) i
  have hmem : f1_tilde ∈ momentSubspace1D v := by
    set c := orthogConst1D hv w v
    set b3 : Fin Nv → ℝ := fun j ↦ v j ^ 2 - c
    have h1 : (1 : Fin Nv → ℝ) ∈ momentSubspace1D v :=
      Submodule.subset_span (by simp)
    have hv_mem : v ∈ momentSubspace1D v :=
      Submodule.subset_span (by simp)
    have hv2_mem : (fun j ↦ v j ^ 2) ∈ momentSubspace1D v :=
      Submodule.subset_span (by simp)
    have hb3_mem : b3 ∈ momentSubspace1D v := by
      have : b3 = (fun j ↦ v j ^ 2) - c • (1 : Fin Nv → ℝ) := by ext j; simp [b3]
      rw [this]
      exact Submodule.sub_mem _ hv2_mem (Submodule.smul_mem _ _ h1)
    have hf1_eq : f1_tilde =
        (discreteRho1D hv f i / velWeightedNormSq hv w 1) • (1 : Fin Nv → ℝ) +
          (discreteJ1D hv v f i / velWeightedNormSq hv w v) • v +
          ((2 * discreteKappa1D hv v f i - c * discreteRho1D hv f i) /
            velWeightedNormSq hv w b3) • b3 := by
      ext j
      have hwj := hw_ne j
      simp only [f1_tilde, f1, f1RankThree1D_def, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.one_apply, c, b3]
      field_simp [hwj]
    rw [hf1_eq]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ hv_mem))
      (Submodule.smul_mem _ _ hb3_mem)
  have hvar : ∀ g ∈ momentSubspace1D v,
      velWeightedInner hv w f1_tilde g = velWeightedInner hv w f_tilde g := by
    intro g hg
    rw [velWeightedInner_div_weight_left hv hw_ne (f1 i) g,
      velWeightedInner_div_weight_left hv hw_ne (f i) g]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro g (rfl | rfl | rfl)
      · exact hrho
      · exact hJ
      · have hsq : (fun j ↦ v j ^ 2) = (2 : ℝ) • (fun j ↦ (1 / 2 : ℝ) * v j ^ 2) := by
          ext j; simp
        rw [velInner_comm hv (f1 i), velInner_comm hv (f i), hsq,
          velInner_smul_left, velInner_smul_left,
          velInner_comm hv _ (f1 i), velInner_comm hv _ (f i)]
        exact congrArg (2 * ·) hkap
    · simp
    · intro x y _ _ hx hy
      rw [velInner_comm hv (f1 i), velInner_add_left, velInner_comm hv x, velInner_comm hv y,
        hx, hy, ← velInner_comm hv x, ← velInner_comm hv y, ← velInner_add_left,
        velInner_comm]
    · intro a x _ hx
      rw [velInner_comm hv (f1 i), velInner_smul_left, velInner_comm hv x, hx,
        ← velInner_comm hv x, ← velInner_smul_left, velInner_comm]
  refine ⟨hmem, hvar, ?_⟩
  let Φ := velWeightedIso hv w hG.hv_pos hG.w_pos
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.mem_map_of_mem hmem) ?_
  intro y hy
  obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hy
  change ⟪Φ f_tilde - Φ f1_tilde, Φ g⟫ = 0
  rw [inner_sub_left, velWeightedIso_inner, velWeightedIso_inner, hvar g hg, sub_self]

/-- Statement discrepancy witness for `algorithm.tex:145-148`: if the
quadrature factor $h_v \neq 1$ is absorbed into $w^{\mathrm{lit}}_j = w(v_j) h_v$ while
$\langle \cdot, \cdot \rangle_{\mathbf{w}}$ omits the outer $h_v$ factor, then substituting
$w^{\mathrm{lit}}$ into `\label{eq:f1}` yields discrete mass $h_v \rho_i \neq \rho_i$ whenever
$\rho_i \neq 0$. -/
theorem literal_double_hv_f1_rho_ne {Nv : ℕ} {hv : ℝ} {v w : Fin Nv → ℝ}
    (hG : IsSymmetricVelGrid hv v w) (hhv1 : hv ≠ 1) {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) :
    let wLit : Fin Nv → ℝ := fun j ↦ w j * hv
    let f1Lit := f1RankThree1D 1 wLit v (fun _ : Unit ↦ ρ₀) (fun _ ↦ 0) (fun _ ↦ 0)
    discreteRho1D hv f1Lit () = hv * ρ₀ ∧ discreteRho1D hv f1Lit () ≠ ρ₀ := by
  intro wLit f1Lit
  have hG1 : IsSymmetricVelGrid 1 v wLit :=
    ⟨ zero_lt_one,
      fun j ↦ mul_pos (hG.w_pos j) hG.hv_pos,
      hG.v_rev,
      fun j ↦ by simp [wLit, hG.w_rev j],
      hG.exists_v_ne_zero,
      hG.exists_abs_ne ⟩
  have h1 := (f1RankThree1D_moments hG1 (fun _ : Unit ↦ ρ₀) (fun _ ↦ 0) (fun _ ↦ 0) ()).1
  have hscale : discreteRho1D hv f1Lit () = hv * discreteRho1D 1 f1Lit () := by
    simp [discreteRho1D_def, velInner_def]
  rw [hscale, h1]
  refine ⟨rfl, fun heq ↦ hhv1 ?_⟩
  exact mul_right_cancel₀ hρ₀ (heq.trans (one_mul ρ₀).symm)

end ConservativeProjection

/-! ### 4. Genuine SVD threshold truncation and conservative low-rank update -/

section ConservativeSVD

/-- Linear-map singular-value threshold truncation $\mathcal{T}_\varepsilon(A) =
\sum_{\sigma_k(A) > \varepsilon} \langle v_k, \cdot \rangle A(v_k)$ built from
`LinearMap.singularValues` and `LinearMap.rightSingularBasis`. -/
def svdTruncateLin {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (ε : ℝ) (A : E →ₗ[ℝ] F) : E →ₗ[ℝ] F where
  toFun x := ∑ k : Fin (Module.finrank ℝ E),
    if ε < A.singularValues k then ⟪A.rightSingularBasis k, x⟫ • A (A.rightSingularBasis k)
    else 0
  map_add' x y := by
    simp only [inner_add_right, add_smul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  map_smul' a x := by
    simp only [inner_smul_right, RingHom.id_apply, mul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp

theorem svdTruncateLin_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (ε : ℝ) (A : E →ₗ[ℝ] F) (x : E) :
    svdTruncateLin ε A x = ∑ k : Fin (Module.finrank ℝ E),
      if ε < A.singularValues k then ⟪A.rightSingularBasis k, x⟫ • A (A.rightSingularBasis k)
      else 0 := by rfl

/-- Fundamental kernel-preservation property of genuine SVD threshold truncation: for every
$\varepsilon \ge 0$, $\ker(A) \subseteq \ker(\mathcal{T}_\varepsilon(A))$. -/
theorem svdTruncateLin_apply_eq_zero_of_apply_eq_zero {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {ε : ℝ} (hε : 0 ≤ ε) (A : E →ₗ[ℝ] F) {z : E} (hz : A z = 0) :
    svdTruncateLin ε A z = 0 := by
  rw [svdTruncateLin_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  split_ifs with hk
  · have hpos : 0 < A.singularValues k := lt_of_le_of_lt hε hk
    have hinner := A.inner_apply_rightSingularBasis k z
    rw [hz, inner_zero_right] at hinner
    have hsq_ne : A.singularValues k ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
    have hkz : ⟪A.rightSingularBasis k, z⟫ = 0 :=
      (mul_eq_zero.mp hinner.symm).resolve_left hsq_ne
    rw [hkz, zero_smul]
  · rfl

/-- At threshold $\varepsilon = 0$, `svdTruncateLin 0 A = A`. -/
@[simp]
theorem svdTruncateLin_zero {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F) :
    svdTruncateLin 0 A = A := by
  ext x
  rw [svdTruncateLin_apply]
  conv_rhs => rw [← A.rightSingularBasis.sum_repr' x, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul]
  split_ifs with hk
  · rfl
  · have hzero : A.singularValues k = 0 :=
      le_antisymm (not_lt.mp hk) (A.singularValues_nonneg k)
    rw [A.apply_rightSingularBasis_eq_zero_iff.mpr hzero, smul_zero]

/-- Spectral approximation bound of `svdTruncateLin`: for $\varepsilon \ge 0$,
$\lVert (A - \mathcal{T}_\varepsilon(A)) x \rVert \le \varepsilon \lVert x \rVert$. -/
theorem norm_sub_svdTruncateLin_apply_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {ε : ℝ} (hε : 0 ≤ ε) (A : E →ₗ[ℝ] F) (x : E) :
    ‖A x - svdTruncateLin ε A x‖ ≤ ε * ‖x‖ := by
  let b := A.rightSingularBasis
  let y : E := ∑ k : Fin (Module.finrank ℝ E),
    if ε < A.singularValues k then 0 else ⟪b k, x⟫ • b k
  have hAy : A x - svdTruncateLin ε A x = A y := by
    have hx : A x = ∑ k : Fin (Module.finrank ℝ E), ⟪b k, x⟫ • A (b k) := by
      conv_lhs => rw [← b.sum_repr' x, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ map_smul A _ _
    rw [hx, svdTruncateLin_apply, ← Finset.sum_sub_distrib]
    simp only [y, map_sum, b]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  have hy_mem : y ∈ b.spanIndices {k | A.singularValues k ≤ ε} := by
    rw [b.spanIndices_eq_span]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    split_ifs with hk
    · exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨k, not_lt.mp hk, rfl⟩
  have hy_norm : ‖y‖ ≤ ‖x‖ := by
    let z : E := ∑ k : Fin (Module.finrank ℝ E),
      if ε < A.singularValues k then ⟪b k, x⟫ • b k else 0
    have hyz_orth : ⟪y, z⟫ = 0 := by
      simp only [y, z, sum_inner, inner_sum]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hi : ε < A.singularValues i
      · by_cases hj : ε < A.singularValues j
        · simp [hi, hj]
        · have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
          rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hi).elim,
            inner_smul_left, inner_smul_right, b.inner_eq_zero hji]
          ring
      · simp [hi]
    have hx_eq : x = y + z := by
      conv_lhs => rw [← b.sum_repr' x]
      simp only [y, z, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    have hpyth : ‖x‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
      rw [hx_eq, norm_add_sq_real, hyz_orth]
      ring
    have hsq : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
    exact (sq_le_sq₀ (norm_nonneg y) (norm_nonneg x)).mp hsq
  rw [hAy]
  have hbound := A.norm_apply_le_of_mem_spanIndices_of_adjoint_comp_self_eigenbasis b
    A.adjoint_comp_self_rightSingularBasis hε
    (fun k hk ↦ pow_le_pow_left₀ (A.singularValues_nonneg k) hk 2) hy_mem
  exact hbound.trans (mul_le_mul_of_nonneg_left hy_norm hε)

/-- Genuine finite-dimensional matrix SVD truncation $\mathcal{T}_\varepsilon(\mathbf{M})$ via
`Matrix.toEuclideanLin` and `svdTruncateLin`. -/
def svdTruncate {ιx : Type*} [Fintype ιx] {Nv : ℕ}
    (ε : ℝ) (M : Matrix ιx (Fin Nv) ℝ) : Matrix ιx (Fin Nv) ℝ :=
  Matrix.toEuclideanLin.symm (svdTruncateLin ε (Matrix.toEuclideanLin M))

theorem svdTruncate_def {ιx : Type*} [Fintype ιx] {Nv : ℕ}
    (ε : ℝ) (M : Matrix ιx (Fin Nv) ℝ) :
    svdTruncate ε M =
      Matrix.toEuclideanLin.symm (svdTruncateLin ε (Matrix.toEuclideanLin M)) := by rfl

@[simp]
theorem svdTruncate_zero {ιx : Type*} [Fintype ιx] {Nv : ℕ}
    (M : Matrix ιx (Fin Nv) ℝ) :
    svdTruncate 0 M = M := by
  simp [svdTruncate_def]

/-- Matrix-vector kernel preservation of `svdTruncate`: for $\varepsilon \ge 0$, if
$\mathbf{M}\mathbf{z} = \mathbf{0}$, then $\mathcal{T}_\varepsilon(\mathbf{M})\mathbf{z} =
\mathbf{0}$. -/
theorem svdTruncate_mulVec_eq_zero {ιx : Type*} [Fintype ιx] {Nv : ℕ}
    {ε : ℝ} (hε : 0 ≤ ε) (M : Matrix ιx (Fin Nv) ℝ) {z : Fin Nv → ℝ}
    (hz : M *ᵥ z = 0) :
    svdTruncate ε M *ᵥ z = 0 := by
  have htoLin : ∀ K : Matrix ιx (Fin Nv) ℝ,
      (Matrix.toEuclideanLin K (WithLp.toLp 2 z)).ofLp = K *ᵥ z := by
    intro K
    rfl
  have hAz : Matrix.toEuclideanLin M (WithLp.toLp 2 z) = 0 := by
    ext i
    simpa [htoLin M] using congrFun hz i
  have htrunc := svdTruncateLin_apply_eq_zero_of_apply_eq_zero hε (Matrix.toEuclideanLin M) hAz
  have hback : (Matrix.toEuclideanLin (svdTruncate ε M) (WithLp.toLp 2 z)).ofLp = 0 := by
    simp [svdTruncate_def, htrunc]
  rwa [htoLin (svdTruncate ε M)] at hback

/-- Rank of `svdTruncate ε M` is bounded by the count of singular values strictly above
$\varepsilon$. -/
theorem svdTruncate_rank_le_card_surviving {ιx : Type*} [Fintype ιx] {Nv : ℕ}
    (ε : ℝ) (M : Matrix ιx (Fin Nv) ℝ) :
    (svdTruncate ε M).rank ≤
      (Finset.univ.filter fun k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin Nv))) ↦
        ε < (Matrix.toEuclideanLin M).singularValues k).card := by
  classical
  let A := Matrix.toEuclideanLin M
  let S := Finset.univ.filter fun k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin Nv))) ↦
    ε < A.singularValues k
  have hexp : svdTruncate ε M =
      ∑ k ∈ S, Matrix.vecMulVec
        (fun i ↦ (A (A.rightSingularBasis k)).ofLp i)
        (fun j ↦ (A.rightSingularBasis k).ofLp j) := by
    ext i j
    have hval : svdTruncate ε M i j =
        (svdTruncateLin ε A (EuclideanSpace.single j 1)).ofLp i := by
      have htoLin : (Matrix.toEuclideanLin (svdTruncate ε M) (EuclideanSpace.single j 1)).ofLp i =
          (svdTruncate ε M *ᵥ (EuclideanSpace.single j 1).ofLp) i := rfl
      have hcol : (svdTruncate ε M *ᵥ (EuclideanSpace.single j 1).ofLp) i =
          svdTruncate ε M i j := by
        simp [Matrix.mulVec, dotProduct, PiLp.single_apply]
      rw [← hcol, ← htoLin, svdTruncate_def, LinearEquiv.apply_symm_apply]
    rw [hval, svdTruncateLin_apply]
    have hofLp_sum : ∀ (f : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin Nv))) →
        EuclideanSpace ℝ ιx),
        (∑ k, f k).ofLp i = ∑ k, (f k).ofLp i := by
      intro f
      simp
    rw [hofLp_sum]
    simp only [S, Finset.sum_filter, Matrix.sum_apply, Matrix.vecMulVec_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · simp [EuclideanSpace.inner_single_right, mul_comm]
    · simp
  let idx : Fin S.card ≃ S := S.equivFin.symm
  have hlow : svdTruncate ε M = lowRankMatrix1D1V (fun _ : Fin S.card ↦ (1 : ℝ))
      (fun l i ↦ (A (A.rightSingularBasis (idx l).1)).ofLp i)
      (fun l j ↦ (A.rightSingularBasis (idx l).1).ofLp j) := by
    rw [hexp, lowRankMatrix1D1V_eq_sum_vecMulVec]
    simp only [one_smul]
    rw [← Finset.sum_attach S]
    exact (Equiv.sum_comp idx fun x : S ↦ Matrix.vecMulVec
      (fun i ↦ (A (A.rightSingularBasis x.1)).ofLp i)
      (fun j ↦ (A.rightSingularBasis x.1).ofLp j)).symm
  rw [hlow]
  exact lowRankMatrix1D1V_rank_le _ _ _

/-- Weighted SVD remainder truncation (`\label{eq: cons_trun_f2}`, `algorithm.tex:212`):
$\mathbf{w} \star \mathcal{T}_\varepsilon^{\mathbf{w}}(\tilde{\mathbf{f}}_2) =
\sqrt{\mathbf{w}} \star \mathcal{T}_\varepsilon\!\left(\frac{1}{\sqrt{\mathbf{w}}} \star
\mathbf{f}_2\right)$. -/
def weightedSVDTruncate1D {ιx : Type*} [Fintype ιx] {Nv : ℕ}
    (w : Fin Nv → ℝ) (ε : ℝ) (f2 : Matrix ιx (Fin Nv) ℝ) : Matrix ιx (Fin Nv) ℝ :=
  let scaled := Matrix.of fun i j ↦ f2 i j / Real.sqrt (w j)
  let trunc := svdTruncate ε scaled
  Matrix.of fun i j ↦ Real.sqrt (w j) * trunc i j

theorem weightedSVDTruncate1D_def {ιx : Type*} [Fintype ιx] {Nv : ℕ}
    (w : Fin Nv → ℝ) (ε : ℝ) (f2 : Matrix ιx (Fin Nv) ℝ) :
    weightedSVDTruncate1D w ε f2 =
      Matrix.of fun i j ↦
        Real.sqrt (w j) * svdTruncate ε (Matrix.of fun i' j' ↦ f2 i' j' / Real.sqrt (w j')) i j :=
  by rfl

/-- Weighted SVD truncation preserves vanishing velocity inner products against any observable
$\mathbf{g}$ for all $\varepsilon \ge 0$ (`algorithm.tex:219, 352`). -/
theorem weightedSVDTruncate1D_velInner_eq_zero {ιx : Type*} [Fintype ιx]
    {Nv : ℕ} {hv : ℝ} {w : Fin Nv → ℝ} (hw : ∀ j, 0 < w j) {ε : ℝ} (hε : 0 ≤ ε)
    {f2 : Matrix ιx (Fin Nv) ℝ} {g : Fin Nv → ℝ}
    (hg : ∀ i : ιx, velInner hv (f2 i) g = 0) (hhv : hv ≠ 0) (i : ιx) :
    velInner hv (weightedSVDTruncate1D w ε f2 i) g = 0 := by
  let M : Matrix ιx (Fin Nv) ℝ := Matrix.of fun i' j' ↦ f2 i' j' / Real.sqrt (w j')
  let z : Fin Nv → ℝ := fun j ↦ Real.sqrt (w j) * g j
  have hMz : M *ᵥ z = 0 := by
    ext i'
    have hi' := (mul_eq_zero.mp (hg i')).resolve_left hhv
    simp only [Matrix.mulVec, dotProduct, M, z, Matrix.of_apply, Pi.zero_apply]
    rw [← hi']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpos : Real.sqrt (w j) ≠ 0 := (Real.sqrt_pos.mpr (hw j)).ne'
    field_simp [hpos]
  have htrunc := congrFun (svdTruncate_mulVec_eq_zero hε M hMz) i
  simp only [Matrix.mulVec, dotProduct, z, Pi.zero_apply] at htrunc
  simp only [velInner_def, weightedSVDTruncate1D_def, Matrix.of_apply]
  have hsum : (∑ j : Fin Nv, Real.sqrt (w j) * svdTruncate ε M i j * g j) =
      ∑ j : Fin Nv, svdTruncate ε M i j * (Real.sqrt (w j) * g j) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, htrunc, mul_zero]

/-- Conservative SVD low-rank truncation operator (`\label{eq: Tc}`, `algorithm.tex:216`):
$T_c(\mathbf{f}) = \mathbf{f}_1 + \sqrt{\mathbf{w}} \star
\mathcal{T}_\varepsilon\!\left(\frac{1}{\sqrt{\mathbf{w}}} \star (\mathbf{f} - \mathbf{f}_1)
\right)$. -/
def conservativeTruncate1D {ιx : Type*} [Fintype ιx] {Nv : ℕ}
    (hv : ℝ) (w v : Fin Nv → ℝ) (ε : ℝ) (f : Matrix ιx (Fin Nv) ℝ) : Matrix ιx (Fin Nv) ℝ :=
  let f1 := f1RankThree1D hv w v (discreteRho1D hv f) (discreteJ1D hv v f) (discreteKappa1D hv v f)
  f1 + weightedSVDTruncate1D w ε (f - f1)

theorem conservativeTruncate1D_def {ιx : Type*} [Fintype ιx] {Nv : ℕ}
    (hv : ℝ) (w v : Fin Nv → ℝ) (ε : ℝ) (f : Matrix ιx (Fin Nv) ℝ) :
    conservativeTruncate1D hv w v ε f =
      let f1 := f1RankThree1D hv w v
        (discreteRho1D hv f) (discreteJ1D hv v f) (discreteKappa1D hv v f)
      f1 + weightedSVDTruncate1D w ε (f - f1) := by rfl

/-- Exact discrete mass, momentum, and kinetic energy density conservation of $T_c(\mathbf{f})$
(`\label{eq: Tc}`, `algorithm.tex:219`) for all $\varepsilon \ge 0$. -/
theorem conservativeTruncate1D_preserves_moments {ιx : Type*} [Fintype ιx]
    {Nv : ℕ} {hv : ℝ} {v w : Fin Nv → ℝ} (hG : IsSymmetricVelGrid hv v w)
    {ε : ℝ} (hε : 0 ≤ ε) (f : Matrix ιx (Fin Nv) ℝ) (i : ιx) :
    discreteRho1D hv (conservativeTruncate1D hv w v ε f) i = discreteRho1D hv f i ∧
      discreteJ1D hv v (conservativeTruncate1D hv w v ε f) i = discreteJ1D hv v f i ∧
      discreteKappa1D hv v (conservativeTruncate1D hv w v ε f) i = discreteKappa1D hv v f i := by
  set f1 := f1RankThree1D hv w v (discreteRho1D hv f) (discreteJ1D hv v f) (discreteKappa1D hv v f)
  have hf1_mom := f1RankThree1D_moments hG
    (discreteRho1D hv f) (discreteJ1D hv v f) (discreteKappa1D hv v f)
  have hf2_rho : ∀ i' : ιx, velInner hv ((f - f1) i') 1 = 0 := fun i' ↦ by
    change velInner hv (f i' - f1 i') 1 = 0
    rw [velInner_sub_left, ← discreteRho1D_def, ← discreteRho1D_def, (hf1_mom i').1, sub_self]
  have hf2_J : ∀ i' : ιx, velInner hv ((f - f1) i') v = 0 := fun i' ↦ by
    change velInner hv (f i' - f1 i') v = 0
    rw [velInner_sub_left, ← discreteJ1D_def, ← discreteJ1D_def, (hf1_mom i').2.1, sub_self]
  have hf2_kap : ∀ i' : ιx, velInner hv ((f - f1) i') (fun j ↦ (1 / 2 : ℝ) * v j ^ 2) = 0 :=
    fun i' ↦ by
      change velInner hv (f i' - f1 i') _ = 0
      rw [velInner_sub_left, ← discreteKappa1D_def, ← discreteKappa1D_def, (hf1_mom i').2.2,
        sub_self]
  refine ⟨?_, ?_, ?_⟩
  · change velInner hv (f1 i + weightedSVDTruncate1D w ε (f - f1) i) 1 = _
    rw [velInner_add_left,
      weightedSVDTruncate1D_velInner_eq_zero hG.w_pos hε hf2_rho hG.hv_pos.ne' i, add_zero]
    exact (hf1_mom i).1
  · change velInner hv (f1 i + weightedSVDTruncate1D w ε (f - f1) i) v = _
    rw [velInner_add_left,
      weightedSVDTruncate1D_velInner_eq_zero hG.w_pos hε hf2_J hG.hv_pos.ne' i, add_zero]
    exact (hf1_mom i).2.1
  · change velInner hv (f1 i + weightedSVDTruncate1D w ε (f - f1) i) _ = _
    rw [velInner_add_left,
      weightedSVDTruncate1D_velInner_eq_zero hG.w_pos hε hf2_kap hG.hv_pos.ne' i, add_zero]
    exact (hf1_mom i).2.2

/-- Upwind and second-order SSP multi-step intermediate low-rank predictor $\mathbf{f}^{n+1,*}$
for 1D1V Vlasov transport. -/
def sspUpwindPredictor1D1V {ιx : Type*} {Nv rPrev rCurr : ℕ}
    (dt : ℝ) (DxPlus DxMinus : (ιx → ℝ) → (ιx → ℝ))
    (DvPlus DvMinus : (Fin Nv → ℝ) → (Fin Nv → ℝ))
    (v : Fin Nv → ℝ) (E : ιx → ℝ)
    (CPrev : Fin rPrev → ℝ) (U1Prev : Fin rPrev → ιx → ℝ) (U2Prev : Fin rPrev → Fin Nv → ℝ)
    (CCurr : Fin rCurr → ℝ) (U1Curr : Fin rCurr → ιx → ℝ) (U2Curr : Fin rCurr → Fin Nv → ℝ) :
    Matrix ιx (Fin Nv) ℝ :=
  (1 / 4 : ℝ) • lowRankMatrix1D1V CPrev U1Prev U2Prev +
    (3 / 4 : ℝ) • lowRankMatrix1D1V CCurr U1Curr U2Curr -
    ((3 / 2 : ℝ) * dt) • (
      lowRankMatrix1D1V CCurr (fun l ↦ DxPlus (U1Curr l)) (fun l j ↦ max (v j) 0 * U2Curr l j) +
      lowRankMatrix1D1V CCurr (fun l ↦ DxMinus (U1Curr l)) (fun l j ↦ min (v j) 0 * U2Curr l j) +
      lowRankMatrix1D1V CCurr (fun l i ↦ max (E i) 0 * U1Curr l i) (fun l ↦ DvPlus (U2Curr l)) +
      lowRankMatrix1D1V CCurr (fun l i ↦ min (E i) 0 * U1Curr l i) (fun l ↦ DvMinus (U2Curr l)))

/-- Single time-step conservative SVD evolution $\mathbf{f}^{n+1} = T_c(\mathbf{f}^{n+1,*})$,
preserving the discrete mass, momentum, and kinetic energy densities of the intermediate predictor
$\mathbf{f}^{n+1,*}$. -/
def alg1Step1D1V {ιx : Type*} [Fintype ιx]
    {Nv rPrev rCurr : ℕ} (hv dt ε : ℝ) (w v : Fin Nv → ℝ)
    (DxPlus DxMinus : (ιx → ℝ) → (ιx → ℝ))
    (DvPlus DvMinus : (Fin Nv → ℝ) → (Fin Nv → ℝ))
    (E : ιx → ℝ)
    (CPrev : Fin rPrev → ℝ) (U1Prev : Fin rPrev → ιx → ℝ) (U2Prev : Fin rPrev → Fin Nv → ℝ)
    (CCurr : Fin rCurr → ℝ) (U1Curr : Fin rCurr → ιx → ℝ) (U2Curr : Fin rCurr → Fin Nv → ℝ) :
    Matrix ιx (Fin Nv) ℝ :=
  conservativeTruncate1D hv w v ε
    (sspUpwindPredictor1D1V dt DxPlus DxMinus DvPlus DvMinus v E
      CPrev U1Prev U2Prev CCurr U1Curr U2Curr)

end ConservativeSVD

end Papers.arxiv_2207_00518

end
