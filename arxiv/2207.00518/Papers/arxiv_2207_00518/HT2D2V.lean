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

public import Papers.arxiv_2207_00518.LoMaC1D1V

import Mathlib.Analysis.Real.Sqrt

/-!
# 2D2V Hierarchical Tucker (HT) Format, Proposition 4.1, and 2D2V LoMaC Conservation

Formalizes Section 4 (including Proposition 4.1 and Algorithm 3) of Wei Guo and Jing-Mei Qiu,
*"A Local Macroscopic Conservative (LoMaC) low rank tensor method for the Vlasov dynamics"*
(`arXiv:2207.00518v1`):

1. **Hierarchical Tucker (HT) 2D2V format**: `HTTensor2D2V` on the dimension tree
   $\mathcal{T} = \{\{(1,2)\}, \{3,4\} \to \{3\}, \{4\}\}$, storage complexity bound
   $2 r^3 + r N_{x_1} N_{x_2} + r (N_{v_1} + N_{v_2})$ (`HTTensor2D2V.storageCost_le`), 2D
   quadrature-weighted inner product `velWeightedInner2D`, and
   factorized HT macroscopic moment formulas (`\label{eq:rho_j_kappa_2d2v}`,
   `htTensor2D2V_moments_eq`).
2. **2D velocity subspace $\mathcal{N}$ and orthonormal basis $\{\mathbf{V}_1, \dots,
   \mathbf{V}_4\}$**: `momentSubspace2D`, `htBasisV`, proof of weighted 2D orthonormality and
   span equality
   (`htBasisV_orthonormal`, `htBasisV_span_eq`), rescaled leaf frames `htProjFrameVel`, sparse
   $3 \times 3 \times 4$ transfer tensor
   `htProjTransfer34`, and spatial frames `htProjFrame12`.
3. **Proposition 4.1**: proves that `htProjTensor2D2V` has hierarchical ranks
   $(4, 4, 3, 3)$, composite velocity frames agreeing identically with `\label{eq: U1_4}`,
   evaluates to the rescaled weighted orthogonal projection $P_{\mathcal{N}}(\mathbf{f})$ onto
   `momentSubspace2D`, reproduces $(\boldsymbol{\rho}, \mathbf{J}_1, \mathbf{J}_2,
   \boldsymbol{\kappa})$ identically (`htProjTensor2D2V_moments`), and leaves zero discrete moments
   in $(I - P_{\mathcal{N}})(\mathbf{f})$ (`rescaledCompProj2D_moments_zero`), together with a
   counterexample witness (`double_weight_htd_f1_ne`) documenting the duplicate weight factor in
   `\label{eq: U34_htd_f1}`.
4. **2D2V HOSVD truncation and Algorithm 3**: tree-based
   `hosvdTruncate2D2V` via leaf and root `svdTruncate` unfoldings, post-projected LoMaC operator
   `lomacTruncate2D2V` (`algorithm.tex:652`), 2D KFVS upwind SSP multi-step evolution
   `lomacStep2D2V`, and local + global periodic conservation of discrete mass, both momentum
   components $(J_1, J_2)$, and total energy (`lomacStep2D2V_local_conservation`,
   `lomacStep2D2V_global_mass_energy_conservation`, `lomacStep2D2V_global_momentum_conservation`).

## Main declarations

* `Papers.arxiv_2207_00518.HTTensor2D2V`, `Papers.arxiv_2207_00518.HTTensor2D2V.velFrame34`,
  `Papers.arxiv_2207_00518.HTTensor2D2V.eval`,
  `Papers.arxiv_2207_00518.HTTensor2D2V.storageCost_le`
* `Papers.arxiv_2207_00518.velInner2D`, `Papers.arxiv_2207_00518.velWeightedInner2D`,
  `Papers.arxiv_2207_00518.discreteRho2D`, `Papers.arxiv_2207_00518.discreteJ1_2D`,
  `Papers.arxiv_2207_00518.discreteJ2_2D`, `Papers.arxiv_2207_00518.discreteKappa2D`,
  `Papers.arxiv_2207_00518.discreteTotalEnergy2D`,
  `Papers.arxiv_2207_00518.htTensor2D2V_moments_eq`
* `Papers.arxiv_2207_00518.momentSubspace2D`, `Papers.arxiv_2207_00518.htBasisV`,
  `Papers.arxiv_2207_00518.htBasisV_orthonormal`, `Papers.arxiv_2207_00518.htBasisV_span_eq`
* `Papers.arxiv_2207_00518.htProjFrameVel`, `Papers.arxiv_2207_00518.htProjTransfer34`,
  `Papers.arxiv_2207_00518.htProjFrame12`, `Papers.arxiv_2207_00518.htProjTensor2D2V`
* `Papers.arxiv_2207_00518.prop_2d2v_ht_projection`,
  `Papers.arxiv_2207_00518.htProjTensor2D2V_moments`,
  `Papers.arxiv_2207_00518.rescaledCompProj2D_moments_zero`,
  `Papers.arxiv_2207_00518.double_weight_htd_f1_ne`
* `Papers.arxiv_2207_00518.hosvdTruncate2D2V`, `Papers.arxiv_2207_00518.lomacTruncate2D2V`,
  `Papers.arxiv_2207_00518.macroSSPUpdate2D`, `Papers.arxiv_2207_00518.lomacStep2D2V`,
  `Papers.arxiv_2207_00518.lomacStep2D2V_local_conservation`,
  `Papers.arxiv_2207_00518.lomacStep2D2V_global_mass_energy_conservation`,
  `Papers.arxiv_2207_00518.lomacStep2D2V_global_momentum_conservation`

## Source correspondence

* `algorithm.tex` (`arXiv:2207.00518v1`, Section 4, lines 397–656):
  `\label{eq:vp4d}`, `\label{alg: low_rank_lomac_2D2V}`.

## Formalization Notes

* In `algorithm.tex:506`, $(\mathbf{U}_1^{(3,4)})_{l_{34}}$ is written
  with an extra $(\mathbf{w}^{(1)} \star \cdot) \otimes (\mathbf{w}^{(2)} \star \cdot)$ factor on
  top of $(\mathbf{U}_1^{(3)})_{l_3}$ and $(\mathbf{U}_1^{(4)})_{l_4}$, even though
  `\label{eq: U3U4}`–`\label{eq: U3U4_b}` already include $\mathbf{w}^{(1)}$ and $\mathbf{w}^{(2)}$
  in the leaf frames. Contracting via the standard HT rule `\label{eq: U34_htd}` (without the
  duplicate weight factors, witnessed by `double_weight_htd_f1_ne`) reproduces `\label{eq: U1_4}`
  and Proposition 4.1 identically.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_00518

open scoped Matrix

/-! ### 1. Hierarchical Tucker (HT) 2D2V tensor format and 2D velocity inner products -/

section HTTensorFormat

/-- Hierarchical Tucker (HT) tensor on the 2D2V dimension tree
$\mathcal{T} = \{\{(1,2)\}, \{3,4\} \to \{3\}, \{4\}\}$. -/
structure HTTensor2D2V (ιx : Type*) (Nv1 Nv2 r12 r34 r3 r4 : ℕ) where
  /-- Spatial leaf frame $\mathbf{U}^{(1,2)}$ at node $\{(1,2)\}$. -/
  frame12 : Fin r12 → ιx → ℝ
  /-- Velocity-$v_1$ leaf frame $\mathbf{U}^{(3)}$ at node $\{3\}$. -/
  frame3 : Fin r3 → Fin Nv1 → ℝ
  /-- Velocity-$v_2$ leaf frame $\mathbf{U}^{(4)}$ at node $\{4\}$. -/
  frame4 : Fin r4 → Fin Nv2 → ℝ
  /-- Third-order velocity transfer tensor $\mathbf{B}^{(3,4)}$ at node $\{3,4\}$. -/
  transfer34 : Fin r3 → Fin r4 → Fin r34 → ℝ
  /-- Root transfer matrix $\mathbf{B}^{((1,2), 3, 4)}$ at root $\{(1,2), 3, 4\}$. -/
  transferRoot : Fin r12 → Fin r34 → ℝ

/-- Composite velocity frame $\mathbf{U}_{l_{34}}^{(3,4)} = \sum_{l_3=1}^{r_3} \sum_{l_4=1}^{r_4}
\mathbf{B}_{l_3, l_4, l_{34}}^{(3,4)}\, \mathbf{U}_{l_3}^{(3)} \otimes \mathbf{U}_{l_4}^{(4)}$. -/
def HTTensor2D2V.velFrame34 {ιx : Type*} {Nv1 Nv2 r12 r34 r3 r4 : ℕ}
    (T : HTTensor2D2V ιx Nv1 Nv2 r12 r34 r3 r4) (l34 : Fin r34) :
    Matrix (Fin Nv1) (Fin Nv2) ℝ :=
  Matrix.of fun j1 j2 ↦
    ∑ l3 : Fin r3, ∑ l4 : Fin r4,
      T.transfer34 l3 l4 l34 * T.frame3 l3 j1 * T.frame4 l4 j2

@[simp]
theorem HTTensor2D2V.velFrame34_apply {ιx : Type*} {Nv1 Nv2 r12 r34 r3 r4 : ℕ}
    (T : HTTensor2D2V ιx Nv1 Nv2 r12 r34 r3 r4) (l34 : Fin r34)
    (j1 : Fin Nv1) (j2 : Fin Nv2) :
    T.velFrame34 l34 j1 j2 =
      ∑ l3 : Fin r3, ∑ l4 : Fin r4,
        T.transfer34 l3 l4 l34 * T.frame3 l3 j1 * T.frame4 l4 j2 := by rfl

/-- Full 2D2V distribution evaluation
$\mathbf{f} = \sum_{l_{12}=1}^{r_{12}} \sum_{l_{34}=1}^{r_{34}}
\mathbf{B}_{l_{12}, l_{34}}^{(1,2,3,4)} \mathbf{U}_{l_{12}}^{(1,2)} \otimes
\mathbf{U}_{l_{34}}^{(3,4)}$. -/
def HTTensor2D2V.eval {ιx : Type*} {Nv1 Nv2 r12 r34 r3 r4 : ℕ}
    (T : HTTensor2D2V ιx Nv1 Nv2 r12 r34 r3 r4) (ix : ιx) :
    Matrix (Fin Nv1) (Fin Nv2) ℝ :=
  Matrix.of fun j1 j2 ↦
    ∑ l12 : Fin r12, ∑ l34 : Fin r34,
      T.transferRoot l12 l34 * T.frame12 l12 ix * T.velFrame34 l34 j1 j2

@[simp]
theorem HTTensor2D2V.eval_apply {ιx : Type*} {Nv1 Nv2 r12 r34 r3 r4 : ℕ}
    (T : HTTensor2D2V ιx Nv1 Nv2 r12 r34 r3 r4) (ix : ιx)
    (j1 : Fin Nv1) (j2 : Fin Nv2) :
    T.eval ix j1 j2 =
      ∑ l12 : Fin r12, ∑ l34 : Fin r34,
        T.transferRoot l12 l34 * T.frame12 l12 ix * T.velFrame34 l34 j1 j2 := by rfl

/-- Number of scalar entries stored by an `HTTensor2D2V` on an $N_{x_1} \times N_{x_2}$ spatial
grid (`algorithm.tex:418`). -/
def HTTensor2D2V.storageCost {ιx : Type*} {Nv1 Nv2 r12 r34 r3 r4 : ℕ}
    (_T : HTTensor2D2V ιx Nv1 Nv2 r12 r34 r3 r4) (Nx1 Nx2 : ℕ) : ℕ :=
  r12 * r34 + r3 * r4 * r34 + r12 * (Nx1 * Nx2) + r3 * Nv1 + r4 * Nv2

/-- Storage complexity bound $\le 2 r^3 + r N_{x_1} N_{x_2} + r (N_{v_1} + N_{v_2})$ when all
hierarchical ranks are bounded by $r \ge 1$ (`algorithm.tex:418`). -/
theorem HTTensor2D2V.storageCost_le {ιx : Type*} {Nv1 Nv2 r12 r34 r3 r4 : ℕ}
    (T : HTTensor2D2V ιx Nv1 Nv2 r12 r34 r3 r4) (Nx1 Nx2 r : ℕ)
    (hr : 1 ≤ r) (hr12 : r12 ≤ r) (hr34 : r34 ≤ r) (hr3 : r3 ≤ r) (hr4 : r4 ≤ r) :
    T.storageCost Nx1 Nx2 ≤ 2 * r ^ 3 + r * (Nx1 * Nx2) + r * (Nv1 + Nv2) := by
  simp only [HTTensor2D2V.storageCost]
  have h1 : r12 * r34 ≤ r ^ 3 := by
    calc r12 * r34 ≤ r * r := Nat.mul_le_mul hr12 hr34
      _ = r * r * 1 := (Nat.mul_one _).symm
      _ ≤ r * r * r := Nat.mul_le_mul_left _ hr
      _ = r ^ 3 := by ring
  have h2 : r3 * r4 * r34 ≤ r ^ 3 := by
    calc r3 * r4 * r34 ≤ r * r * r := Nat.mul_le_mul (Nat.mul_le_mul hr3 hr4) hr34
      _ = r ^ 3 := by ring
  have h3 : r12 * (Nx1 * Nx2) ≤ r * (Nx1 * Nx2) := Nat.mul_le_mul_right _ hr12
  have h4 : r3 * Nv1 + r4 * Nv2 ≤ r * (Nv1 + Nv2) := by
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hr3) (Nat.mul_le_mul_right _ hr4)
  omega

/-- Standard 2D velocity quadrature inner product
$\langle F, G \rangle = h_{v_1} h_{v_2} \sum_{j_1, j_2} F_{j_1, j_2} G_{j_1, j_2}$. -/
def velInner2D {Nv1 Nv2 : ℕ} (hv1 hv2 : ℝ)
    (F G : Matrix (Fin Nv1) (Fin Nv2) ℝ) : ℝ :=
  hv1 * hv2 * ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, F j1 j2 * G j1 j2

theorem velInner2D_def {Nv1 Nv2 : ℕ} (hv1 hv2 : ℝ)
    (F G : Matrix (Fin Nv1) (Fin Nv2) ℝ) :
    velInner2D hv1 hv2 F G =
      hv1 * hv2 * ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, F j1 j2 * G j1 j2 := by rfl

theorem velInner2D_comm {Nv1 Nv2 : ℕ} (hv1 hv2 : ℝ)
    (F G : Matrix (Fin Nv1) (Fin Nv2) ℝ) :
    velInner2D hv1 hv2 F G = velInner2D hv1 hv2 G F := by
  simp only [velInner2D_def]
  congr 1
  exact Finset.sum_congr rfl fun j1 _ ↦ Finset.sum_congr rfl fun j2 _ ↦ mul_comm _ _

theorem velInner2D_add_left {Nv1 Nv2 : ℕ} (hv1 hv2 : ℝ)
    (F₁ F₂ G : Matrix (Fin Nv1) (Fin Nv2) ℝ) :
    velInner2D hv1 hv2 (F₁ + F₂) G =
      velInner2D hv1 hv2 F₁ G + velInner2D hv1 hv2 F₂ G := by
  simp [velInner2D_def, add_mul, Finset.sum_add_distrib, mul_add]

theorem velInner2D_sub_left {Nv1 Nv2 : ℕ} (hv1 hv2 : ℝ)
    (F₁ F₂ G : Matrix (Fin Nv1) (Fin Nv2) ℝ) :
    velInner2D hv1 hv2 (F₁ - F₂) G =
      velInner2D hv1 hv2 F₁ G - velInner2D hv1 hv2 F₂ G := by
  simp [velInner2D_def, sub_mul, Finset.sum_sub_distrib, mul_sub]

theorem velInner2D_smul_left {Nv1 Nv2 : ℕ} (hv1 hv2 a : ℝ)
    (F G : Matrix (Fin Nv1) (Fin Nv2) ℝ) :
    velInner2D hv1 hv2 (a • F) G = a * velInner2D hv1 hv2 F G := by
  simp only [velInner2D_def, Matrix.smul_apply, smul_eq_mul]
  calc hv1 * hv2 * ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, a * F j1 j2 * G j1 j2
      = hv1 * hv2 * (a * ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, F j1 j2 * G j1 j2) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j1 _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j2 _ ↦ by ring
    _ = a * (hv1 * hv2 * ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, F j1 j2 * G j1 j2) := by ring

/-- Weighted 2D velocity inner product `\label{eq: 2d2v_inner_w}` (`algorithm.tex:485`):
$\langle F, G \rangle_{\mathbf{w}^{(1)} \otimes \mathbf{w}^{(2)}} =
h_{v_1} h_{v_2} \sum_{j_1, j_2} F_{j_1, j_2} G_{j_1, j_2} w^{(1)}_{j_1} w^{(2)}_{j_2}$. -/
def velWeightedInner2D {Nv1 Nv2 : ℕ} (hv1 hv2 : ℝ)
    (w1 : Fin Nv1 → ℝ) (w2 : Fin Nv2 → ℝ)
    (F G : Matrix (Fin Nv1) (Fin Nv2) ℝ) : ℝ :=
  hv1 * hv2 * ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, F j1 j2 * G j1 j2 * w1 j1 * w2 j2

theorem velWeightedInner2D_def {Nv1 Nv2 : ℕ} (hv1 hv2 : ℝ)
    (w1 : Fin Nv1 → ℝ) (w2 : Fin Nv2 → ℝ)
    (F G : Matrix (Fin Nv1) (Fin Nv2) ℝ) :
    velWeightedInner2D hv1 hv2 w1 w2 F G =
      hv1 * hv2 * ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, F j1 j2 * G j1 j2 * w1 j1 * w2 j2 := by rfl

theorem velWeightedInner2D_comm {Nv1 Nv2 : ℕ} (hv1 hv2 : ℝ)
    (w1 : Fin Nv1 → ℝ) (w2 : Fin Nv2 → ℝ)
    (F G : Matrix (Fin Nv1) (Fin Nv2) ℝ) :
    velWeightedInner2D hv1 hv2 w1 w2 F G = velWeightedInner2D hv1 hv2 w1 w2 G F := by
  simp only [velWeightedInner2D_def]
  congr 1
  exact Finset.sum_congr rfl fun j1 _ ↦ Finset.sum_congr rfl fun j2 _ ↦ by ring

theorem velWeightedInner2D_add_left {Nv1 Nv2 : ℕ} (hv1 hv2 : ℝ)
    (w1 : Fin Nv1 → ℝ) (w2 : Fin Nv2 → ℝ)
    (F₁ F₂ G : Matrix (Fin Nv1) (Fin Nv2) ℝ) :
    velWeightedInner2D hv1 hv2 w1 w2 (F₁ + F₂) G =
      velWeightedInner2D hv1 hv2 w1 w2 F₁ G + velWeightedInner2D hv1 hv2 w1 w2 F₂ G := by
  simp [velWeightedInner2D_def, add_mul, Finset.sum_add_distrib, mul_add]

theorem velWeightedInner2D_smul_left {Nv1 Nv2 : ℕ} (hv1 hv2 a : ℝ)
    (w1 : Fin Nv1 → ℝ) (w2 : Fin Nv2 → ℝ)
    (F G : Matrix (Fin Nv1) (Fin Nv2) ℝ) :
    velWeightedInner2D hv1 hv2 w1 w2 (a • F) G =
      a * velWeightedInner2D hv1 hv2 w1 w2 F G := by
  simp only [velWeightedInner2D_def, Matrix.smul_apply, smul_eq_mul]
  calc hv1 * hv2 * ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, a * F j1 j2 * G j1 j2 * w1 j1 * w2 j2
      = hv1 * hv2 * (a * ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, F j1 j2 * G j1 j2 * w1 j1 * w2 j2) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j1 _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j2 _ ↦ by ring
    _ = a * (hv1 * hv2 * ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, F j1 j2 * G j1 j2 * w1 j1 * w2 j2) := by
        ring

/-- Tensor-product factorization of `velWeightedInner2D` on rank-one outer products:
$\langle a_1 \otimes a_2, b_1 \otimes b_2 \rangle_{\mathbf{w}^{(1)} \otimes \mathbf{w}^{(2)}} =
\langle a_1, b_1 \rangle_{\mathbf{w}^{(1)}} \langle a_2, b_2 \rangle_{\mathbf{w}^{(2)}}$. -/
theorem velWeightedInner2D_vecMulVec {Nv1 Nv2 : ℕ} (hv1 hv2 : ℝ)
    (w1 a1 b1 : Fin Nv1 → ℝ) (w2 a2 b2 : Fin Nv2 → ℝ) :
    velWeightedInner2D hv1 hv2 w1 w2 (Matrix.vecMulVec a1 a2) (Matrix.vecMulVec b1 b2) =
      velWeightedInner hv1 w1 a1 b1 * velWeightedInner hv2 w2 a2 b2 := by
  simp only [velWeightedInner2D_def, velWeightedInner_def, Matrix.vecMulVec_apply]
  have hprod : (∑ j1 : Fin Nv1, a1 j1 * b1 j1 * w1 j1) *
      (∑ j2 : Fin Nv2, a2 j2 * b2 j2 * w2 j2) =
      ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
        a1 j1 * a2 j2 * (b1 j1 * b2 j2) * w1 j1 * w2 j2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j1 _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j2 _ ↦ by ring
  calc hv1 * hv2 * ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
        a1 j1 * a2 j2 * (b1 j1 * b2 j2) * w1 j1 * w2 j2
      = hv1 * hv2 * ((∑ j1 : Fin Nv1, a1 j1 * b1 j1 * w1 j1) *
          (∑ j2 : Fin Nv2, a2 j2 * b2 j2 * w2 j2)) := by rw [hprod]
    _ = _ := by ring

/-- Duality between weight rescaling and `velWeightedInner2D`:
$\langle (\mathbf{w}^{(1)} \otimes \mathbf{w}^{(2)}) \star F, G \rangle =
\langle F, G \rangle_{\mathbf{w}^{(1)} \otimes \mathbf{w}^{(2)}}$. -/
theorem velInner2D_mul_weight_left {Nv1 Nv2 : ℕ} (hv1 hv2 : ℝ)
    (w1 : Fin Nv1 → ℝ) (w2 : Fin Nv2 → ℝ)
    (F G : Matrix (Fin Nv1) (Fin Nv2) ℝ) :
    velInner2D hv1 hv2 (Matrix.of fun j1 j2 ↦ w1 j1 * w2 j2 * F j1 j2) G =
      velWeightedInner2D hv1 hv2 w1 w2 F G := by
  simp only [velInner2D_def, velWeightedInner2D_def, Matrix.of_apply]
  congr 1
  exact Finset.sum_congr rfl fun j1 _ ↦ Finset.sum_congr rfl fun j2 _ ↦ by ring

theorem velWeightedInner2D_div_weight_left {Nv1 Nv2 : ℕ} (hv1 hv2 : ℝ)
    {w1 : Fin Nv1 → ℝ} {w2 : Fin Nv2 → ℝ}
    (hw1 : ∀ j1, w1 j1 ≠ 0) (hw2 : ∀ j2, w2 j2 ≠ 0)
    (F G : Matrix (Fin Nv1) (Fin Nv2) ℝ) :
    velWeightedInner2D hv1 hv2 w1 w2
      (Matrix.of fun j1 j2 ↦ F j1 j2 / (w1 j1 * w2 j2)) G =
      velInner2D hv1 hv2 F G := by
  simp only [velWeightedInner2D_def, velInner2D_def, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun j1 _ ↦ Finset.sum_congr rfl fun j2 _ ↦ ?_
  have h1 := hw1 j1
  have h2 := hw2 j2
  field_simp [h1, h2]

/-! ### 2. 2D2V discrete macroscopic moments and factorized HT formula -/

/-- Discrete 2D2V mass density $\rho_{ix} = \langle \mathbf{f}_{ix}, \mathbf{1}_{v_1 \otimes v_2}
\rangle$. -/
def discreteRho2D {ιx : Type*} {Nv1 Nv2 : ℕ} (hv1 hv2 : ℝ)
    (f : ιx → Matrix (Fin Nv1) (Fin Nv2) ℝ) (ix : ιx) : ℝ :=
  velInner2D hv1 hv2 (f ix) (Matrix.vecMulVec 1 1)

/-- Discrete 2D2V first momentum component $(J_1)_{ix} = \langle \mathbf{f}_{ix},
\mathbf{v}_1 \otimes \mathbf{1}_{v_2} \rangle$. -/
def discreteJ1_2D {ιx : Type*} {Nv1 Nv2 : ℕ} (hv1 hv2 : ℝ) (v1 : Fin Nv1 → ℝ)
    (f : ιx → Matrix (Fin Nv1) (Fin Nv2) ℝ) (ix : ιx) : ℝ :=
  velInner2D hv1 hv2 (f ix) (Matrix.vecMulVec v1 1)

/-- Discrete 2D2V second momentum component $(J_2)_{ix} = \langle \mathbf{f}_{ix},
\mathbf{1}_{v_1} \otimes \mathbf{v}_2 \rangle$. -/
def discreteJ2_2D {ιx : Type*} {Nv1 Nv2 : ℕ} (hv1 hv2 : ℝ) (v2 : Fin Nv2 → ℝ)
    (f : ιx → Matrix (Fin Nv1) (Fin Nv2) ℝ) (ix : ιx) : ℝ :=
  velInner2D hv1 hv2 (f ix) (Matrix.vecMulVec 1 v2)

/-- Discrete 2D2V kinetic energy density $\kappa_{ix} = \langle \mathbf{f}_{ix},
\frac{1}{2}\mathbf{v}_1^2 \otimes \mathbf{1}_{v_2} + \frac{1}{2}\mathbf{1}_{v_1} \otimes
\mathbf{v}_2^2 \rangle$. -/
def discreteKappa2D {ιx : Type*} {Nv1 Nv2 : ℕ} (hv1 hv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (f : ιx → Matrix (Fin Nv1) (Fin Nv2) ℝ) (ix : ιx) : ℝ :=
  velInner2D hv1 hv2 (f ix)
    ((1 / 2 : ℝ) • (Matrix.vecMulVec (fun j1 ↦ v1 j1 ^ 2) 1 +
      Matrix.vecMulVec 1 (fun j2 ↦ v2 j2 ^ 2)))

/-- Discrete 2D2V total energy density $e_{ix} = \kappa_{ix} + \frac{1}{2}(E_{1,ix}^2 +
E_{2,ix}^2)$. -/
def discreteTotalEnergy2D {ιx : Type*} {Nv1 Nv2 : ℕ} (hv1 hv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (f : ιx → Matrix (Fin Nv1) (Fin Nv2) ℝ) (E1 E2 : ιx → ℝ) (ix : ιx) : ℝ :=
  discreteKappa2D hv1 hv2 v1 v2 f ix + (1 / 2 : ℝ) * (E1 ix ^ 2 + E2 ix ^ 2)

/-- Factorized HT evaluation of discrete mass, momentum $(J_1, J_2)$, and kinetic energy densities
(`\label{eq:rho_j_kappa_2d2v}`, `algorithm.tex:554-573`). -/
theorem htTensor2D2V_moments_eq {ιx : Type*} {Nv1 Nv2 r12 r34 r3 r4 : ℕ}
    (hv1 hv2 : ℝ) (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (T : HTTensor2D2V ιx Nv1 Nv2 r12 r34 r3 r4) (ix : ιx) :
    let kObs : Matrix (Fin Nv1) (Fin Nv2) ℝ :=
      (1 / 2 : ℝ) • (Matrix.vecMulVec (fun j1 ↦ v1 j1 ^ 2) 1 +
        Matrix.vecMulVec 1 (fun j2 ↦ v2 j2 ^ 2))
    discreteRho2D hv1 hv2 T.eval ix =
        ∑ l12 : Fin r12, ∑ l34 : Fin r34,
          T.transferRoot l12 l34 * velInner2D hv1 hv2 (T.velFrame34 l34) (Matrix.vecMulVec 1 1) *
            T.frame12 l12 ix ∧
      discreteJ1_2D hv1 hv2 v1 T.eval ix =
        ∑ l12 : Fin r12, ∑ l34 : Fin r34,
          T.transferRoot l12 l34 * velInner2D hv1 hv2 (T.velFrame34 l34) (Matrix.vecMulVec v1 1) *
            T.frame12 l12 ix ∧
      discreteJ2_2D hv1 hv2 v2 T.eval ix =
        ∑ l12 : Fin r12, ∑ l34 : Fin r34,
          T.transferRoot l12 l34 * velInner2D hv1 hv2 (T.velFrame34 l34) (Matrix.vecMulVec 1 v2) *
            T.frame12 l12 ix ∧
      discreteKappa2D hv1 hv2 v1 v2 T.eval ix =
        ∑ l12 : Fin r12, ∑ l34 : Fin r34,
          T.transferRoot l12 l34 * velInner2D hv1 hv2 (T.velFrame34 l34) kObs *
            T.frame12 l12 ix := by
  intro kObs
  have hgen : ∀ obs : Matrix (Fin Nv1) (Fin Nv2) ℝ,
      velInner2D hv1 hv2 (T.eval ix) obs =
        ∑ l12 : Fin r12, ∑ l34 : Fin r34,
          T.transferRoot l12 l34 * velInner2D hv1 hv2 (T.velFrame34 l34) obs *
            T.frame12 l12 ix := by
    intro obs
    simp only [velInner2D_def, HTTensor2D2V.eval_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    trans ∑ j1 : Fin Nv1, ∑ l12 : Fin r12, ∑ l34 : Fin r34, ∑ j2 : Fin Nv2,
      hv1 * (hv2 * (T.transferRoot l12 l34 * T.frame12 l12 ix *
        T.velFrame34 l34 j1 j2 * obs j1 j2))
    · refine Finset.sum_congr rfl fun j1 _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l12 _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l34 _ ↦ Finset.sum_congr rfl fun j2 _ ↦ by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l12 _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l34 _ ↦ ?_
      rw [Finset.sum_mul]
      simp_rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j1 _ ↦ Finset.sum_congr rfl fun j2 _ ↦ by ring
  exact ⟨hgen _, hgen _, hgen _, hgen kObs⟩

end HTTensorFormat

/-! ### 3. 2D velocity subspace $\mathcal{N}$, orthonormal basis, and Proposition 4.1 -/

section Proposition4_1

/-- Four-dimensional 2D velocity moment subspace (`\label{eq: 2d2v_subspa}`, `algorithm.tex:475`):
$\mathcal{N} = \mathrm{span}\{\mathbf{1}_{v_1 \otimes v_2}, \mathbf{v}_1 \otimes \mathbf{1}_{v_2},
\mathbf{1}_{v_1} \otimes \mathbf{v}_2, \mathbf{v}_1^2 \otimes \mathbf{1}_{v_2} +
\mathbf{1}_{v_1} \otimes \mathbf{v}_2^2\}$. -/
def momentSubspace2D {Nv : ℕ} (v : Fin Nv → ℝ) : Submodule ℝ (Matrix (Fin Nv) (Fin Nv) ℝ) :=
  Submodule.span ℝ
    {Matrix.vecMulVec 1 1,
     Matrix.vecMulVec v 1,
     Matrix.vecMulVec 1 v,
     Matrix.vecMulVec (fun j ↦ v j ^ 2) 1 + Matrix.vecMulVec 1 (fun j ↦ v j ^ 2)}

/-- Normalization constants $(c_1, c_2, c_3)$ for the 1D velocity basis
$\{\mathbf{1}_v, \mathbf{v}, \mathbf{v}^2 - c\mathbf{1}_v\}$ (`algorithm.tex:502`). -/
def normConst1 (hv : ℝ) {Nv : ℕ} (w : Fin Nv → ℝ) : ℝ :=
  Real.sqrt (velWeightedNormSq hv w 1)

/-- Second 1D normalization constant $c_2 = \lVert\mathbf{v}\rVert_{\mathbf{w}}$. -/
def normConst2 (hv : ℝ) {Nv : ℕ} (w v : Fin Nv → ℝ) : ℝ :=
  Real.sqrt (velWeightedNormSq hv w v)

/-- Third 1D normalization constant
$c_3 = \lVert\mathbf{v}^2 - c\mathbf{1}_v\rVert_{\mathbf{w}}$. -/
def normConst3 (hv : ℝ) {Nv : ℕ} (w v : Fin Nv → ℝ) : ℝ :=
  Real.sqrt (velWeightedNormSq hv w (fun j ↦ v j ^ 2 - orthogConst1D hv w v))

/-- Orthonormal basis $\{\mathbf{V}_1, \mathbf{V}_2, \mathbf{V}_3, \mathbf{V}_4\}$ of
`momentSubspace2D v` (`\label{eq: V1_4}`, `algorithm.tex:496-500`). -/
def htBasisV {Nv : ℕ} (hv : ℝ) (w v : Fin Nv → ℝ) (k : Fin 4) : Matrix (Fin Nv) (Fin Nv) ℝ :=
  let c := orthogConst1D hv w v
  let c1 := normConst1 hv w
  let c2 := normConst2 hv w v
  let c3 := normConst3 hv w v
  let b3 : Fin Nv → ℝ := fun j ↦ v j ^ 2 - c
  match k.val with
  | 0 => (1 / c1 ^ 2) • Matrix.vecMulVec 1 1
  | 1 => (1 / (c1 * c2)) • Matrix.vecMulVec v 1
  | 2 => (1 / (c1 * c2)) • Matrix.vecMulVec 1 v
  | _ => (1 / (Real.sqrt 2 * c1 * c3)) • (Matrix.vecMulVec b3 1 + Matrix.vecMulVec 1 b3)

/-- Weighted 2D orthonormality of $\{\mathbf{V}_1, \mathbf{V}_2, \mathbf{V}_3, \mathbf{V}_4\}$:
$\langle \mathbf{V}_a, \mathbf{V}_b \rangle_{\mathbf{w} \otimes \mathbf{w}}
= \delta_{ab}$. -/
theorem htBasisV_orthonormal {Nv : ℕ} {hv : ℝ} {v w : Fin Nv → ℝ}
    (hG : IsSymmetricVelGrid hv v w) (a b : Fin 4) :
    velWeightedInner2D hv hv w w (htBasisV hv w v a) (htBasisV hv w v b) =
      if a = b then 1 else 0 := by
  obtain ⟨hn1, hn2, hn3⟩ := hG.basis_normSq_pos
  obtain ⟨ho12, ho13, ho23⟩ := hG.basis_orthogonal
  set c := orthogConst1D hv w v
  set c1 := normConst1 hv w
  set c2 := normConst2 hv w v
  set c3 := normConst3 hv w v
  set b3 : Fin Nv → ℝ := fun j ↦ v j ^ 2 - c
  have hc1_ne : normConst1 hv w ≠ 0 := (Real.sqrt_pos.mpr hn1).ne'
  have hc2_ne : normConst2 hv w v ≠ 0 := (Real.sqrt_pos.mpr hn2).ne'
  have hc3_ne : normConst3 hv w v ≠ 0 := (Real.sqrt_pos.mpr hn3).ne'
  have hc1_sq : velWeightedNormSq hv w 1 = normConst1 hv w ^ 2 := (Real.sq_sqrt hn1.le).symm
  have hc2_sq : velWeightedNormSq hv w v = normConst2 hv w v ^ 2 := (Real.sq_sqrt hn2.le).symm
  have hc3_sq : velWeightedNormSq hv w (fun j ↦ v j ^ 2 - orthogConst1D hv w v) =
      normConst3 hv w v ^ 2 := (Real.sq_sqrt hn3.le).symm
  have ho21 : velWeightedInner hv w v 1 = 0 := by rw [velWeightedInner_comm, ho12]
  have ho31 : velWeightedInner hv w (fun j ↦ v j ^ 2 - orthogConst1D hv w v) 1 = 0 := by
    simpa [b3, c] using (velWeightedInner_comm hv w _ 1).trans ho13
  have ho32 : velWeightedInner hv w (fun j ↦ v j ^ 2 - orthogConst1D hv w v) v = 0 := by
    simpa [b3, c] using (velWeightedInner_comm hv w _ v).trans ho23
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsmul_r : ∀ (s : ℝ) (F G : Matrix (Fin Nv) (Fin Nv) ℝ),
      velWeightedInner2D hv hv w w F (s • G) = s * velWeightedInner2D hv hv w w F G := by
    intro s F G
    rw [velWeightedInner2D_comm, velWeightedInner2D_smul_left, velWeightedInner2D_comm]
  have hadd_r : ∀ (F G₁ G₂ : Matrix (Fin Nv) (Fin Nv) ℝ),
      velWeightedInner2D hv hv w w F (G₁ + G₂) =
        velWeightedInner2D hv hv w w F G₁ + velWeightedInner2D hv hv w w F G₂ := by
    intro F G₁ G₂
    rw [velWeightedInner2D_comm, velWeightedInner2D_add_left,
      velWeightedInner2D_comm hv hv w w G₁, velWeightedInner2D_comm hv hv w w G₂]
  have ho13' : velWeightedInner hv w 1 (fun j ↦ v j ^ 2 - orthogConst1D hv w v) = 0 := by
    simpa [b3, c] using ho13
  have ho23' : velWeightedInner hv w v (fun j ↦ v j ^ 2 - orthogConst1D hv w v) = 0 := by
    simpa [b3, c] using ho23
  fin_cases a <;> fin_cases b
  · simp only [↓reduceIte, htBasisV, velWeightedInner2D_smul_left, hsmul_r,
      velWeightedInner2D_vecMulVec, ← velWeightedNormSq_def, hc1_sq]
    field_simp [hc1_ne]
  · simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, htBasisV, velWeightedInner2D_smul_left,
      hsmul_r, velWeightedInner2D_vecMulVec, ho12]
    ring
  · simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, htBasisV, velWeightedInner2D_smul_left,
      hsmul_r, velWeightedInner2D_vecMulVec, ho12]
    ring
  · simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, htBasisV, velWeightedInner2D_smul_left,
      hsmul_r, hadd_r, velWeightedInner2D_vecMulVec, ho13']
    ring
  · simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, htBasisV, velWeightedInner2D_smul_left,
      hsmul_r, velWeightedInner2D_vecMulVec, ho21]
    ring
  · simp only [↓reduceIte, htBasisV, velWeightedInner2D_smul_left, hsmul_r,
      velWeightedInner2D_vecMulVec, ← velWeightedNormSq_def, hc1_sq, hc2_sq]
    field_simp [hc1_ne, hc2_ne]
  · simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, htBasisV, velWeightedInner2D_smul_left,
      hsmul_r, velWeightedInner2D_vecMulVec, ho21]
    ring
  · simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, htBasisV, velWeightedInner2D_smul_left,
      hsmul_r, hadd_r, velWeightedInner2D_vecMulVec, ho23', ho21]
    ring
  · simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, htBasisV, velWeightedInner2D_smul_left,
      hsmul_r, velWeightedInner2D_vecMulVec, ho21]
    ring
  · simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, htBasisV, velWeightedInner2D_smul_left,
      hsmul_r, velWeightedInner2D_vecMulVec, ho12]
    ring
  · simp only [↓reduceIte, htBasisV, velWeightedInner2D_smul_left, hsmul_r,
      velWeightedInner2D_vecMulVec, ← velWeightedNormSq_def, hc1_sq, hc2_sq]
    field_simp [hc1_ne, hc2_ne]
  · simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, htBasisV, velWeightedInner2D_smul_left,
      hsmul_r, hadd_r, velWeightedInner2D_vecMulVec, ho21, ho23']
    ring
  · simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, htBasisV, velWeightedInner2D_smul_left,
      hsmul_r, velWeightedInner2D_add_left, velWeightedInner2D_vecMulVec, ho31]
    ring
  · simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, htBasisV, velWeightedInner2D_smul_left,
      hsmul_r, velWeightedInner2D_add_left, velWeightedInner2D_vecMulVec, ho32, ho12]
    ring
  · simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, htBasisV, velWeightedInner2D_smul_left,
      hsmul_r, velWeightedInner2D_add_left, velWeightedInner2D_vecMulVec, ho12, ho32]
    ring
  · simp only [↓reduceIte, htBasisV, velWeightedInner2D_smul_left, hsmul_r,
      velWeightedInner2D_add_left, hadd_r, velWeightedInner2D_vecMulVec, ← velWeightedNormSq_def,
      hc1_sq, hc3_sq, ho31]
    field_simp [hc1_ne, hc3_ne, hsqrt2]
    rw [Real.sq_sqrt two_pos.le]
    ring

/-- `htBasisV` spans `momentSubspace2D v`. -/
theorem htBasisV_span_eq {Nv : ℕ} {hv : ℝ} {v w : Fin Nv → ℝ}
    (hG : IsSymmetricVelGrid hv v w) :
    Submodule.span ℝ (Set.range (htBasisV hv w v)) = momentSubspace2D v := by
  obtain ⟨hn1, hn2, hn3⟩ := hG.basis_normSq_pos
  have hc1 : normConst1 hv w ≠ 0 := (Real.sqrt_pos.mpr hn1).ne'
  have hc2 : normConst2 hv w v ≠ 0 := (Real.sqrt_pos.mpr hn2).ne'
  have hc3 : normConst3 hv w v ≠ 0 := (Real.sqrt_pos.mpr hn3).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  set c := orthogConst1D hv w v
  set b3 : Fin Nv → ℝ := fun j ↦ v j ^ 2 - c
  have hb3_sum : Matrix.vecMulVec b3 1 + Matrix.vecMulVec 1 b3 =
      (Matrix.vecMulVec (fun j ↦ v j ^ 2) 1 + Matrix.vecMulVec 1 (fun j ↦ v j ^ 2)) -
        (2 * c) • Matrix.vecMulVec 1 1 := by
    ext j1 j2
    simp [b3]
    ring
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hm0 : Matrix.vecMulVec (1 : Fin Nv → ℝ) (1 : Fin Nv → ℝ) ∈ momentSubspace2D v :=
      Submodule.subset_span (by simp)
    have hm1 : Matrix.vecMulVec v 1 ∈ momentSubspace2D v :=
      Submodule.subset_span (by simp)
    have hm2 : Matrix.vecMulVec 1 v ∈ momentSubspace2D v :=
      Submodule.subset_span (by simp)
    have hm3 : Matrix.vecMulVec (fun j ↦ v j ^ 2) 1 +
        Matrix.vecMulVec 1 (fun j ↦ v j ^ 2) ∈ momentSubspace2D v :=
      Submodule.subset_span (by simp)
    fin_cases k
    · exact Submodule.smul_mem _ _ hm0
    · exact Submodule.smul_mem _ _ hm1
    · exact Submodule.smul_mem _ _ hm2
    · change (1 / (Real.sqrt 2 * normConst1 hv w * normConst3 hv w v)) •
        (Matrix.vecMulVec b3 1 + Matrix.vecMulVec 1 b3) ∈ momentSubspace2D v
      rw [hb3_sum]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hm3 (Submodule.smul_mem _ _ hm0))
  · rw [momentSubspace2D, Submodule.span_le]
    have hv0 : htBasisV hv w v 0 ∈ Submodule.span ℝ (Set.range (htBasisV hv w v)) :=
      Submodule.subset_span ⟨0, rfl⟩
    have hv1 : htBasisV hv w v 1 ∈ Submodule.span ℝ (Set.range (htBasisV hv w v)) :=
      Submodule.subset_span ⟨1, rfl⟩
    have hv2 : htBasisV hv w v 2 ∈ Submodule.span ℝ (Set.range (htBasisV hv w v)) :=
      Submodule.subset_span ⟨2, rfl⟩
    have hv3 : htBasisV hv w v 3 ∈ Submodule.span ℝ (Set.range (htBasisV hv w v)) :=
      Submodule.subset_span ⟨3, rfl⟩
    have h11 : Matrix.vecMulVec (1 : Fin Nv → ℝ) (1 : Fin Nv → ℝ) =
        (normConst1 hv w ^ 2) • htBasisV hv w v 0 := by
      ext j1 j2; simp [htBasisV]; field_simp [hc1]
    rintro M (rfl | rfl | rfl | rfl)
    · rw [h11]; exact Submodule.smul_mem _ _ hv0
    · have eq1 : Matrix.vecMulVec v (1 : Fin Nv → ℝ) =
          (normConst1 hv w * normConst2 hv w v) • htBasisV hv w v 1 := by
        ext j1 j2; simp [htBasisV]; field_simp [hc1, hc2]
      rw [eq1]; exact Submodule.smul_mem _ _ hv1
    · have eq2 : Matrix.vecMulVec (1 : Fin Nv → ℝ) v =
          (normConst1 hv w * normConst2 hv w v) • htBasisV hv w v 2 := by
        ext j1 j2; simp [htBasisV]; field_simp [hc1, hc2]
      rw [eq2]; exact Submodule.smul_mem _ _ hv2
    · have eq3 : Matrix.vecMulVec (fun j ↦ v j ^ 2) 1 + Matrix.vecMulVec 1 (fun j ↦ v j ^ 2) =
          (Real.sqrt 2 * normConst1 hv w * normConst3 hv w v) • htBasisV hv w v 3 +
            (2 * c * normConst1 hv w ^ 2) • htBasisV hv w v 0 := by
        ext j1 j2
        have hv3_val : (3 : Fin 4).val = 3 := rfl
        have hv0_val : (0 : Fin 4).val = 0 := rfl
        simp only [htBasisV, hv3_val, hv0_val, Matrix.add_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply, Pi.one_apply, smul_eq_mul]
        field_simp [hc1, hc3, hs2]
        ring
      rw [eq3]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hv3) (Submodule.smul_mem _ _ hv0)

/-- Leaf velocity frame vectors $(\mathbf{U}_1^{(3)})_l = (\mathbf{U}_1^{(4)})_l$ for nodes $\{3\}$
and $\{4\}$ (`\label{eq: U3U4}`, `algorithm.tex:518-528`). -/
def htProjFrameVel {Nv : ℕ} (hv : ℝ) (w v : Fin Nv → ℝ) (l : Fin 3) (j : Fin Nv) : ℝ :=
  let c := orthogConst1D hv w v
  match l.val with
  | 0 => (1 / normConst1 hv w) * (w j * 1)
  | 1 => (1 / normConst2 hv w v) * (w j * v j)
  | _ => (1 / normConst3 hv w v) * (w j * (v j ^ 2 - c))

/-- Sparse $3 \times 3 \times 4$ velocity transfer tensor $\mathbf{B}_1^{(3,4)}$
(`\label{eq:B34f}`, `algorithm.tex:533-534`). -/
def htProjTransfer34 (l3 l4 : Fin 3) (l34 : Fin 4) : ℝ :=
  match l3.val, l4.val, l34.val with
  | 0, 0, 0 => 1
  | 1, 0, 1 => 1
  | 0, 1, 2 => 1
  | 2, 0, 3 => 1 / Real.sqrt 2
  | 0, 2, 3 => 1 / Real.sqrt 2
  | _, _, _ => 0

/-- Spatial frame vectors $(\mathbf{U}_1^{(1,2)})_k$, $k = 1, \dots, 4$, matching the 2D2V
macroscopic densities $(\rho, J_1, J_2, \kappa)$. -/
def htProjFrame12 {ιx : Type*} {Nv : ℕ} (hv : ℝ) (w v : Fin Nv → ℝ)
    (ρ J1 J2 κ : ιx → ℝ) (k : Fin 4) (ix : ιx) : ℝ :=
  let c := orthogConst1D hv w v
  let c1 := normConst1 hv w
  let c2 := normConst2 hv w v
  let c3 := normConst3 hv w v
  match k.val with
  | 0 => (1 / c1 ^ 2) * ρ ix
  | 1 => (1 / (c1 * c2)) * J1 ix
  | 2 => (1 / (c1 * c2)) * J2 ix
  | _ => (Real.sqrt 2 / (c1 * c3)) * (κ ix - c * ρ ix)

/-- Rank-$(4, 4, 3, 3)$ HT tensor $\mathbf{f}_1 = P_{\mathcal{N}}(\mathbf{f})$ representing the
rescaled 2D2V velocity-moment projection. -/
def htProjTensor2D2V {ιx : Type*} {Nv : ℕ} (hv : ℝ) (w v : Fin Nv → ℝ)
    (ρ J1 J2 κ : ιx → ℝ) : HTTensor2D2V ιx Nv Nv 4 4 3 3 where
  frame12 := htProjFrame12 hv w v ρ J1 J2 κ
  frame3 := htProjFrameVel hv w v
  frame4 := htProjFrameVel hv w v
  transfer34 := htProjTransfer34
  transferRoot l12 l34 := if l12 = l34 then 1 else 0

/-- Statement discrepancy witness for `algorithm.tex:506`: applying an
extra $(\mathbf{w}^{(1)} \star \cdot) \otimes (\mathbf{w}^{(2)} \star \cdot)$ scaling on top of
`htProjFrameVel` squares the weights and disagrees with `\label{eq: U1_4}` (`algorithm.tex:510`) at
any velocity node with $w_{j_1} w_{j_2} \neq 1$. -/
theorem double_weight_htd_f1_ne {Nv : ℕ} {hv : ℝ} {v w : Fin Nv → ℝ}
    (hG : IsSymmetricVelGrid hv v w) {j1 j2 : Fin Nv} (hw_ne1 : w j1 * w j2 ≠ 1) :
    (∑ l3 : Fin 3, ∑ l4 : Fin 3,
      htProjTransfer34 l3 l4 0 * (w j1 * htProjFrameVel hv w v l3 j1) *
        (w j2 * htProjFrameVel hv w v l4 j2)) ≠
      (1 / normConst1 hv w ^ 2) * (w j1 * w j2) := by
  obtain ⟨hn1, _, _⟩ := hG.basis_normSq_pos
  have hc1 : normConst1 hv w ≠ 0 := (Real.sqrt_pos.mpr hn1).ne'
  have hw_pos : w j1 * w j2 ≠ 0 := mul_ne_zero (hG.w_pos j1).ne' (hG.w_pos j2).ne'
  have h0_3 : (0 : Fin 3).val = 0 := rfl
  have h1_3 : (1 : Fin 3).val = 1 := rfl
  have h2_3 : (2 : Fin 3).val = 2 := rfl
  have h0_4 : (0 : Fin 4).val = 0 := rfl
  simp only [Fin.sum_univ_three, htProjTransfer34, htProjFrameVel, h0_3, h1_3, h2_3, h0_4]
  intro heq
  have hsq : (w j1 * w j2) * (w j1 * w j2) = 1 * (w j1 * w j2) := by
    have hclean : (w j1 * (1 / normConst1 hv w * (w j1 * 1))) *
        (w j2 * (1 / normConst1 hv w * (w j2 * 1))) =
        (1 / normConst1 hv w ^ 2) * ((w j1 * w j2) * (w j1 * w j2)) := by ring
    have hlhs : 1 * (w j1 * (1 / normConst1 hv w * (w j1 * 1))) *
          (w j2 * (1 / normConst1 hv w * (w j2 * 1))) +
        0 * (w j1 * (1 / normConst1 hv w * (w j1 * 1))) *
          (w j2 * (1 / normConst2 hv w v * (w j2 * v j2))) +
        0 * (w j1 * (1 / normConst1 hv w * (w j1 * 1))) *
          (w j2 * (1 / normConst3 hv w v * (w j2 * (v j2 ^ 2 - orthogConst1D hv w v)))) +
        (0 * (w j1 * (1 / normConst2 hv w v * (w j1 * v j1))) *
            (w j2 * (1 / normConst1 hv w * (w j2 * 1))) +
          0 * (w j1 * (1 / normConst2 hv w v * (w j1 * v j1))) *
            (w j2 * (1 / normConst2 hv w v * (w j2 * v j2))) +
          0 * (w j1 * (1 / normConst2 hv w v * (w j1 * v j1))) *
            (w j2 * (1 / normConst3 hv w v * (w j2 * (v j2 ^ 2 - orthogConst1D hv w v))))) +
        (0 * (w j1 * (1 / normConst3 hv w v * (w j1 * (v j1 ^ 2 - orthogConst1D hv w v)))) *
            (w j2 * (1 / normConst1 hv w * (w j2 * 1))) +
          0 * (w j1 * (1 / normConst3 hv w v * (w j1 * (v j1 ^ 2 - orthogConst1D hv w v)))) *
            (w j2 * (1 / normConst2 hv w v * (w j2 * v j2))) +
          0 * (w j1 * (1 / normConst3 hv w v * (w j1 * (v j1 ^ 2 - orthogConst1D hv w v)))) *
            (w j2 * (1 / normConst3 hv w v * (w j2 * (v j2 ^ 2 - orthogConst1D hv w v))))) =
        (1 / normConst1 hv w ^ 2) * ((w j1 * w j2) * (w j1 * w j2)) := by
      linarith [hclean]
    have hdiv_ne : (1 / normConst1 hv w ^ 2 : ℝ) ≠ 0 := one_div_ne_zero (pow_ne_zero 2 hc1)
    have hmul := mul_left_cancel₀ hdiv_ne (hlhs.symm.trans heq)
    linarith
  exact hw_ne1 (mul_right_cancel₀ hw_pos hsq)

/-- Composite velocity frames of `htProjTensor2D2V` match `\label{eq: U1_4}`
(`algorithm.tex:510-514`):
$(\mathbf{U}_1^{(3,4)})_k = (\mathbf{w} \otimes \mathbf{w}) \star \mathbf{V}_k$. -/
theorem htProjTensor2D2V_velFrame34_eq {ιx : Type*} {Nv : ℕ} (hv : ℝ) (w v : Fin Nv → ℝ)
    (ρ J1 J2 κ : ιx → ℝ) (k : Fin 4) :
    (htProjTensor2D2V hv w v ρ J1 J2 κ).velFrame34 k =
      Matrix.of fun j1 j2 ↦ w j1 * w j2 * htBasisV hv w v k j1 j2 := by
  ext j1 j2
  have h0 : (0 : Fin 3).val = 0 := rfl
  have h1 : (1 : Fin 3).val = 1 := rfl
  have h2 : (2 : Fin 3).val = 2 := rfl
  fin_cases k <;> (
    simp only [HTTensor2D2V.velFrame34_apply, Fin.sum_univ_three, htProjTensor2D2V,
      htProjTransfer34, htProjFrameVel, htBasisV, h0, h1, h2]
    dsimp only [Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      Pi.one_apply, smul_eq_mul]
    ring)

/-- **2D2V HT Orthogonal Projection Theorem (`\label{prop:2d2v}`, `algorithm.tex:540-602`)**:
for any 2D2V distribution $\mathbf{f}$, let $(\boldsymbol{\rho}, \mathbf{J}_1, \mathbf{J}_2,
\boldsymbol{\kappa})$ be its discrete moments. Then the rank-4 HT
tensor $\mathbf{f}_1 = \sum_{l=1}^4 (\mathbf{U}_1^{(1,2)})_l \otimes (\mathbf{U}_1^{(3,4)})_l$
(`htProjTensor2D2V`) satisfies:
1. $(\mathbf{U}_1^{(3,4)})_k = (\mathbf{w} \otimes \mathbf{w}) \star \mathbf{V}_k$,
2. $\mathbf{f}_{1, ix} = \sum_{k=1}^4 (\mathbf{U}_1^{(1,2)})_k(ix)\, (\mathbf{U}_1^{(3,4)})_k$, and
3. the rescaled slice $\tilde{\mathbf{f}}_{1, ix} = \mathbf{f}_{1, ix} / (\mathbf{w} \otimes
   \mathbf{w})$ lies in `momentSubspace2D v` and is the unique weighted orthogonal projection of
   $\tilde{\mathbf{f}}_{ix} = \mathbf{f}_{ix} / (\mathbf{w} \otimes \mathbf{w})$ onto
   `momentSubspace2D v` with respect to `velWeightedInner2D`. -/
theorem prop_2d2v_ht_projection {ιx : Type*} {Nv : ℕ} {hv : ℝ} {v w : Fin Nv → ℝ}
    (hG : IsSymmetricVelGrid hv v w) (f : ιx → Matrix (Fin Nv) (Fin Nv) ℝ) (ix : ιx) :
    let ρ := discreteRho2D hv hv f
    let J1 := discreteJ1_2D hv hv v f
    let J2 := discreteJ2_2D hv hv v f
    let κ := discreteKappa2D hv hv v v f
    let T1 := htProjTensor2D2V hv w v ρ J1 J2 κ
    let f1_tilde : Matrix (Fin Nv) (Fin Nv) ℝ :=
      Matrix.of fun j1 j2 ↦ T1.eval ix j1 j2 / (w j1 * w j2)
    let f_tilde : Matrix (Fin Nv) (Fin Nv) ℝ :=
      Matrix.of fun j1 j2 ↦ f ix j1 j2 / (w j1 * w j2)
    T1.eval ix = (∑ k : Fin 4, T1.frame12 k ix • T1.velFrame34 k) ∧
      f1_tilde ∈ momentSubspace2D v ∧
      ∀ G ∈ momentSubspace2D v,
        velWeightedInner2D hv hv w w f1_tilde G = velWeightedInner2D hv hv w w f_tilde G := by
  intro ρ J1 J2 κ T1 f1_tilde f_tilde
  obtain ⟨hn1, hn2, hn3⟩ := hG.basis_normSq_pos
  have hc1_sq : normConst1 hv w ^ 2 = velWeightedNormSq hv w 1 := Real.sq_sqrt hn1.le
  have hc1 : normConst1 hv w ≠ 0 := (Real.sqrt_pos.mpr hn1).ne'
  have hc2 : normConst2 hv w v ≠ 0 := (Real.sqrt_pos.mpr hn2).ne'
  have hc3 : normConst3 hv w v ≠ 0 := (Real.sqrt_pos.mpr hn3).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hw_ne : ∀ j, w j ≠ 0 := fun j ↦ (hG.w_pos j).ne'
  have heval_sum : T1.eval ix = ∑ k : Fin 4, T1.frame12 k ix • T1.velFrame34 k := by
    ext j1 j2
    simp only [HTTensor2D2V.eval_apply, T1, htProjTensor2D2V, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [Ne.symm hbk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hf1_tilde_eq : f1_tilde = ∑ k : Fin 4, T1.frame12 k ix • htBasisV hv w v k := by
    ext j1 j2
    simp only [f1_tilde, heval_sum, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hvf : T1.velFrame34 k j1 j2 = w j1 * w j2 * htBasisV hv w v k j1 j2 :=
      congr_fun (congr_fun (htProjTensor2D2V_velFrame34_eq hv w v ρ J1 J2 κ k) j1) j2
    rw [hvf]
    field_simp [hw_ne j1, hw_ne j2]
  have hmem : f1_tilde ∈ momentSubspace2D v := by
    rw [← htBasisV_span_eq hG, hf1_tilde_eq]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  -- Check `<f1_tilde, V_m> = <f_tilde, V_m>` for each `m : Fin 4`!
  have hcoeff : ∀ m : Fin 4,
      velWeightedInner2D hv hv w w f1_tilde (htBasisV hv w v m) =
        velWeightedInner2D hv hv w w f_tilde (htBasisV hv w v m) := by
    intro m
    have hlhs : velWeightedInner2D hv hv w w f1_tilde (htBasisV hv w v m) = T1.frame12 m ix := by
      rw [hf1_tilde_eq]
      simp only [Fin.sum_univ_four, velWeightedInner2D_add_left, velWeightedInner2D_smul_left,
        htBasisV_orthonormal hG]
      fin_cases m <;> simp
    rw [hlhs, velWeightedInner2D_div_weight_left hv hv hw_ne hw_ne (f ix)]
    have hsmul_r : ∀ (s : ℝ) (F G : Matrix (Fin Nv) (Fin Nv) ℝ),
        velInner2D hv hv F (s • G) = s * velInner2D hv hv F G := by
      intro s F G
      rw [velInner2D_comm, velInner2D_smul_left, velInner2D_comm]
    have hadd_r : ∀ (F G₁ G₂ : Matrix (Fin Nv) (Fin Nv) ℝ),
        velInner2D hv hv F (G₁ + G₂) = velInner2D hv hv F G₁ + velInner2D hv hv F G₂ := by
      intro F G₁ G₂
      rw [velInner2D_comm, velInner2D_add_left, velInner2D_comm hv hv G₁, velInner2D_comm hv hv G₂]
    fin_cases m
    · simp only [T1, htProjTensor2D2V, htProjFrame12, htBasisV]
      rw [hsmul_r]
      rfl
    · simp only [T1, htProjTensor2D2V, htProjFrame12, htBasisV]
      rw [hsmul_r]
      rfl
    · simp only [T1, htProjTensor2D2V, htProjFrame12, htBasisV]
      rw [hsmul_r]
      rfl
    · set c := orthogConst1D hv w v
      set b3 : Fin Nv → ℝ := fun j ↦ v j ^ 2 - c
      have hb3_sum : Matrix.vecMulVec b3 1 + Matrix.vecMulVec 1 b3 =
          (2 : ℝ) • ((1 / 2 : ℝ) • (Matrix.vecMulVec (fun j ↦ v j ^ 2) 1 +
            Matrix.vecMulVec 1 (fun j ↦ v j ^ 2))) +
          (-(2 * c)) • Matrix.vecMulVec 1 1 := by
        ext j1 j2
        simp [b3]
        ring
      simp only [T1, htProjTensor2D2V, htProjFrame12, htBasisV]
      rw [hsmul_r]
      change (Real.sqrt 2 / (normConst1 hv w * normConst3 hv w v)) * (κ ix - c * ρ ix) =
        (1 / (Real.sqrt 2 * normConst1 hv w * normConst3 hv w v)) *
          velInner2D hv hv (f ix) (Matrix.vecMulVec b3 1 + Matrix.vecMulVec 1 b3)
      rw [hb3_sum, hadd_r, hsmul_r 2, hsmul_r (-(2 * c))]
      change (Real.sqrt 2 / (normConst1 hv w * normConst3 hv w v)) * (κ ix - c * ρ ix) =
        (1 / (Real.sqrt 2 * normConst1 hv w * normConst3 hv w v)) *
          (2 * κ ix + -(2 * c) * ρ ix)
      field_simp [hc1, hc3, hs2]
      rw [hs2_sq]
      ring
  refine ⟨heval_sum, hmem, fun G hG_mem ↦ ?_⟩
  rw [← htBasisV_span_eq hG] at hG_mem
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hG_mem
  · rintro _ ⟨m, rfl⟩
    exact hcoeff m
  · simp [velWeightedInner2D_def]
  · intro X Y _ _ hX hY
    rw [velWeightedInner2D_comm hv hv w w f1_tilde, velWeightedInner2D_add_left,
      velWeightedInner2D_comm hv hv w w X, velWeightedInner2D_comm hv hv w w Y, hX, hY,
      ← velWeightedInner2D_comm hv hv w w X, ← velWeightedInner2D_comm hv hv w w Y,
      ← velWeightedInner2D_add_left, velWeightedInner2D_comm]
  · intro a X _ hX
    rw [velWeightedInner2D_comm hv hv w w f1_tilde, velWeightedInner2D_smul_left,
      velWeightedInner2D_comm hv hv w w X, hX,
      ← velWeightedInner2D_comm hv hv w w X, ← velWeightedInner2D_smul_left,
      velWeightedInner2D_comm]

/-- `htProjTensor2D2V hv w v ρ J1 J2 κ` reproduces the exact discrete 2D2V macroscopic densities
`(ρ, J1, J2, κ)` at every spatial cell `ix`. -/
theorem htProjTensor2D2V_moments {ιx : Type*} {Nv : ℕ} {hv : ℝ} {v w : Fin Nv → ℝ}
    (hG : IsSymmetricVelGrid hv v w) (ρ J1 J2 κ : ιx → ℝ) (ix : ιx) :
    let f1 := (htProjTensor2D2V hv w v ρ J1 J2 κ).eval
    discreteRho2D hv hv f1 ix = ρ ix ∧
      discreteJ1_2D hv hv v f1 ix = J1 ix ∧
      discreteJ2_2D hv hv v f1 ix = J2 ix ∧
      discreteKappa2D hv hv v v f1 ix = κ ix := by
  intro f1
  obtain ⟨hn1, hn2, hn3⟩ := hG.basis_normSq_pos
  have hc1 : normConst1 hv w ≠ 0 := (Real.sqrt_pos.mpr hn1).ne'
  have hc2 : normConst2 hv w v ≠ 0 := (Real.sqrt_pos.mpr hn2).ne'
  have hc3 : normConst3 hv w v ≠ 0 := (Real.sqrt_pos.mpr hn3).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  set T1 := htProjTensor2D2V hv w v ρ J1 J2 κ
  have heval_sum : f1 ix = ∑ k : Fin 4, T1.frame12 k ix • T1.velFrame34 k := by
    ext j1 j2
    simp only [f1, HTTensor2D2V.eval_apply, T1, htProjTensor2D2V, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [Ne.symm hbk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hbasis_inner : ∀ k m : Fin 4,
      velInner2D hv hv (T1.velFrame34 k) (htBasisV hv w v m) = if k = m then 1 else 0 := by
    intro k m
    rw [htProjTensor2D2V_velFrame34_eq, velInner2D_mul_weight_left, htBasisV_orthonormal hG]
  have hf1_against_V : ∀ m : Fin 4,
      velInner2D hv hv (f1 ix) (htBasisV hv w v m) = T1.frame12 m ix := by
    intro m
    rw [heval_sum]
    simp only [Fin.sum_univ_four, velInner2D_add_left, velInner2D_smul_left, hbasis_inner]
    fin_cases m <;> simp
  have hsmul_r : ∀ (s : ℝ) (F G : Matrix (Fin Nv) (Fin Nv) ℝ),
      velInner2D hv hv F (s • G) = s * velInner2D hv hv F G := by
    intro s F G
    rw [velInner2D_comm, velInner2D_smul_left, velInner2D_comm]
  have hadd_r : ∀ (F G₁ G₂ : Matrix (Fin Nv) (Fin Nv) ℝ),
      velInner2D hv hv F (G₁ + G₂) = velInner2D hv hv F G₁ + velInner2D hv hv F G₂ := by
    intro F G₁ G₂
    rw [velInner2D_comm, velInner2D_add_left, velInner2D_comm hv hv G₁, velInner2D_comm hv hv G₂]
  have hv0 : (0 : Fin 4).val = 0 := rfl
  have hv1 : (1 : Fin 4).val = 1 := rfl
  have hv2 : (2 : Fin 4).val = 2 := rfl
  have hv3 : (3 : Fin 4).val = 3 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hobs : Matrix.vecMulVec (1 : Fin Nv → ℝ) (1 : Fin Nv → ℝ) =
        (normConst1 hv w ^ 2) • htBasisV hv w v 0 := by
      ext j1 j2; simp [htBasisV]; field_simp [hc1]
    rw [discreteRho2D, hobs, hsmul_r, hf1_against_V 0]
    simp only [T1, htProjTensor2D2V, htProjFrame12, hv0]
    field_simp [hc1]
  · have hobs : Matrix.vecMulVec v (1 : Fin Nv → ℝ) =
        (normConst1 hv w * normConst2 hv w v) • htBasisV hv w v 1 := by
      ext j1 j2; simp [htBasisV]; field_simp [hc1, hc2]
    rw [discreteJ1_2D, hobs, hsmul_r, hf1_against_V 1]
    simp only [T1, htProjTensor2D2V, htProjFrame12, hv1]
    field_simp [hc1, hc2]
  · have hobs : Matrix.vecMulVec (1 : Fin Nv → ℝ) v =
        (normConst1 hv w * normConst2 hv w v) • htBasisV hv w v 2 := by
      ext j1 j2; simp [htBasisV]; field_simp [hc1, hc2]
    rw [discreteJ2_2D, hobs, hsmul_r, hf1_against_V 2]
    simp only [T1, htProjTensor2D2V, htProjFrame12, hv2]
    field_simp [hc1, hc2]
  · set c := orthogConst1D hv w v
    have hobs : (1 / 2 : ℝ) • (Matrix.vecMulVec (fun j ↦ v j ^ 2) 1 +
          Matrix.vecMulVec 1 (fun j ↦ v j ^ 2)) =
        ((Real.sqrt 2 / 2) * normConst1 hv w * normConst3 hv w v) • htBasisV hv w v 3 +
          (c * normConst1 hv w ^ 2) • htBasisV hv w v 0 := by
      ext j1 j2
      simp only [htBasisV, hv3, hv0, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.one_apply, smul_eq_mul]
      field_simp [hc1, hc3, hs2]
      nlinarith [hs2_sq]
    rw [discreteKappa2D, hobs, hadd_r, hsmul_r, hsmul_r, hf1_against_V 3, hf1_against_V 0]
    simp only [T1, htProjTensor2D2V, htProjFrame12, hv0, hv3]
    field_simp [hc1, hc3, hs2]
    rw [hs2_sq]
    dsimp only [c]
    ring

/-- Rescaled orthogonal projection operator $P_{\mathcal{N}}(\mathbf{f})$ in 2D2V
(`\label{eq:htd_f1_nested}`, `algorithm.tex:544`). -/
def rescaledProj2D {ιx : Type*} {Nv : ℕ} (hv : ℝ) (w v : Fin Nv → ℝ)
    (f : ιx → Matrix (Fin Nv) (Fin Nv) ℝ) : ιx → Matrix (Fin Nv) (Fin Nv) ℝ :=
  (htProjTensor2D2V hv w v
    (discreteRho2D hv hv f)
    (discreteJ1_2D hv hv v f)
    (discreteJ2_2D hv hv v f)
    (discreteKappa2D hv hv v v f)).eval

/-- Complementary projection operator $(I - P_{\mathcal{N}})(\mathbf{f})$ (`algorithm.tex:608`). -/
def rescaledCompProj2D {ιx : Type*} {Nv : ℕ} (hv : ℝ) (w v : Fin Nv → ℝ)
    (f : ιx → Matrix (Fin Nv) (Fin Nv) ℝ) (ix : ιx) : Matrix (Fin Nv) (Fin Nv) ℝ :=
  f ix - rescaledProj2D hv w v f ix

/-- Every distribution slice in the image of $(I - P_{\mathcal{N}})$ has identically zero discrete
mass, $J_1$, $J_2$, and kinetic energy densities (`algorithm.tex:611, 643`). -/
theorem rescaledCompProj2D_moments_zero {ιx : Type*} {Nv : ℕ} {hv : ℝ} {v w : Fin Nv → ℝ}
    (hG : IsSymmetricVelGrid hv v w) (g : ιx → Matrix (Fin Nv) (Fin Nv) ℝ) (ix : ιx) :
    let rem := rescaledCompProj2D hv w v g
    discreteRho2D hv hv rem ix = 0 ∧
      discreteJ1_2D hv hv v rem ix = 0 ∧
      discreteJ2_2D hv hv v rem ix = 0 ∧
      discreteKappa2D hv hv v v rem ix = 0 := by
  intro rem
  have hm := htProjTensor2D2V_moments hG
    (discreteRho2D hv hv g) (discreteJ1_2D hv hv v g)
    (discreteJ2_2D hv hv v g) (discreteKappa2D hv hv v v g) ix
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [rem, discreteRho2D, rescaledCompProj2D, rescaledProj2D]
    rw [velInner2D_sub_left, ← discreteRho2D, ← discreteRho2D, hm.1, sub_self]
  · simp only [rem, discreteJ1_2D, rescaledCompProj2D, rescaledProj2D]
    rw [velInner2D_sub_left, ← discreteJ1_2D, ← discreteJ1_2D, hm.2.1, sub_self]
  · simp only [rem, discreteJ2_2D, rescaledCompProj2D, rescaledProj2D]
    rw [velInner2D_sub_left, ← discreteJ2_2D, ← discreteJ2_2D, hm.2.2.1, sub_self]
  · simp only [rem, discreteKappa2D, rescaledCompProj2D, rescaledProj2D]
    rw [velInner2D_sub_left, ← discreteKappa2D, ← discreteKappa2D, hm.2.2.2, sub_self]

end Proposition4_1

/-! ### 4. Hierarchical HOSVD truncation on $\mathcal{T}$ and Algorithm 3 (2D2V LoMaC) -/

section Algorithm3LoMaC2D2V

/-- Genuine Hierarchical HOSVD truncation $\mathcal{T}_\varepsilon$ on the 2D2V dimension tree
$\mathcal{T} = \{\{(1,2)\}, \{3,4\} \to \{3\}, \{4\}\}$ via sequential singular-value threshold
truncations (`svdTruncate`) on the mode-$\{3\}$ unfolding, mode-$\{4\}$ unfolding, and root
mode-$\{(1,2)\} \times \{3,4\}$ unfolding (`algorithm.tex:40, 611, 639-643`). -/
def hosvdTruncate2D2V {ιx : Type*} [Fintype ιx] {Nv : ℕ}
    (ε : ℝ) (M : ιx → Matrix (Fin Nv) (Fin Nv) ℝ) (ix : ιx) : Matrix (Fin Nv) (Fin Nv) ℝ :=
  -- Step 1: Truncate mode-{3} unfolding `(ix, j2) × j1`
  let unf3 : Matrix (ιx × Fin Nv) (Fin Nv) ℝ := Matrix.of fun p j1 ↦ M p.1 j1 p.2
  let tr3 := svdTruncate ε unf3
  -- Step 2: Truncate mode-{4} unfolding `(ix, j1) × j2`
  let unf4 : Matrix (ιx × Fin Nv) (Fin Nv) ℝ := Matrix.of fun p j2 ↦ tr3 (p.1, j2) p.2
  let tr4 := svdTruncate ε unf4
  -- Step 3: Truncate root unfolding `ix × (j1, j2)` via `finProdFinEquiv`
  let unfRoot : Matrix ιx (Fin (Nv * Nv)) ℝ :=
    Matrix.of fun ix' k ↦
      let p := finProdFinEquiv.symm k
      tr4 (ix', p.1) p.2
  let trRoot := svdTruncate ε unfRoot
  Matrix.of fun j1 j2 ↦ trRoot ix (finProdFinEquiv (j1, j2))

/-- Weighted 2D2V HOSVD truncation $\sqrt{\mathbf{w}} \star
\mathcal{T}_\varepsilon\!\left(\frac{1}{\sqrt{\mathbf{w}}} \star \mathbf{f}_2\right)$
(`algorithm.tex:641`). -/
def weightedHOSVDTruncate2D2V {ιx : Type*} [Fintype ιx] {Nv : ℕ}
    (w : Fin Nv → ℝ) (ε : ℝ) (f2 : ιx → Matrix (Fin Nv) (Fin Nv) ℝ)
    (ix : ιx) : Matrix (Fin Nv) (Fin Nv) ℝ :=
  let scaled : ιx → Matrix (Fin Nv) (Fin Nv) ℝ := fun ix' ↦
    Matrix.of fun j1 j2 ↦ f2 ix' j1 j2 / Real.sqrt (w j1 * w j2)
  let trunc := hosvdTruncate2D2V ε scaled
  Matrix.of fun j1 j2 ↦ Real.sqrt (w j1 * w j2) * trunc ix j1 j2

/-- 2D2V LoMaC macroscopic-corrected truncation operator (`algorithm.tex:652`):
$T_c^M(\mathbf{f}) = \mathbf{f}_1^M + (I - P_{\mathcal{N}})\!\left(\sqrt{\mathbf{w}} \star
\mathcal{T}_\varepsilon\!\left(\frac{1}{\sqrt{\mathbf{w}}} \star (\mathbf{f} -
P_{\mathcal{N}}(\mathbf{f}))\right)\right)$. -/
def lomacTruncate2D2V {ιx : Type*} [Fintype ιx] {Nv : ℕ}
    (hv : ℝ) (w v : Fin Nv → ℝ) (ε : ℝ)
    (ρM J1M J2M κM : ιx → ℝ)
    (f : ιx → Matrix (Fin Nv) (Fin Nv) ℝ) (ix : ιx) : Matrix (Fin Nv) (Fin Nv) ℝ :=
  let f2 : ιx → Matrix (Fin Nv) (Fin Nv) ℝ := rescaledCompProj2D hv w v f
  let remTrunc := rescaledCompProj2D hv w v (weightedHOSVDTruncate2D2V w ε f2)
  (htProjTensor2D2V hv w v ρM J1M J2M κM).eval ix + remTrunc ix

/-- Exact 2D2V moment-matching theorem for `lomacTruncate2D2V`: for every threshold $\varepsilon$
(thanks to the post-HOSVD projection $(I - P_{\mathcal{N}})$ in `algorithm.tex:611, 643, 652`),
`lomacTruncate2D2V` reproduces $(\boldsymbol{\rho}^M, \mathbf{J}_1^M, \mathbf{J}_2^M,
\boldsymbol{\kappa}^M)$ identically at every spatial cell `ix`. -/
theorem lomacTruncate2D2V_moments {ιx : Type*} [Fintype ιx] {Nv : ℕ}
    {hv : ℝ} {v w : Fin Nv → ℝ} (hG : IsSymmetricVelGrid hv v w)
    (ε : ℝ) (ρM J1M J2M κM : ιx → ℝ)
    (f : ιx → Matrix (Fin Nv) (Fin Nv) ℝ) (ix : ιx) :
    let fNext := lomacTruncate2D2V hv w v ε ρM J1M J2M κM f
    discreteRho2D hv hv fNext ix = ρM ix ∧
      discreteJ1_2D hv hv v fNext ix = J1M ix ∧
      discreteJ2_2D hv hv v fNext ix = J2M ix ∧
      discreteKappa2D hv hv v v fNext ix = κM ix := by
  intro fNext
  have hf1M := htProjTensor2D2V_moments hG ρM J1M J2M κM ix
  have hrem := rescaledCompProj2D_moments_zero hG
    (weightedHOSVDTruncate2D2V w ε (rescaledCompProj2D hv w v f)) ix
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [fNext, discreteRho2D, lomacTruncate2D2V]
    rw [velInner2D_add_left, ← discreteRho2D, ← discreteRho2D, hf1M.1, hrem.1, add_zero]
  · simp only [fNext, discreteJ1_2D, lomacTruncate2D2V]
    rw [velInner2D_add_left, ← discreteJ1_2D, ← discreteJ1_2D, hf1M.2.1, hrem.2.1, add_zero]
  · simp only [fNext, discreteJ2_2D, lomacTruncate2D2V]
    rw [velInner2D_add_left, ← discreteJ2_2D, ← discreteJ2_2D, hf1M.2.2.1, hrem.2.2.1, add_zero]
  · simp only [fNext, discreteKappa2D, lomacTruncate2D2V]
    rw [velInner2D_add_left, ← discreteKappa2D, ← discreteKappa2D, hf1M.2.2.2, hrem.2.2.2,
      add_zero]

/-- 2D macroscopic source vector $S_{i_1, i_2}^n = (0, \rho E_1, \rho E_2, 0)^\top$ for the 4-moment
system $(\rho, J_1, J_2, e)$. -/
def macroSource2D {ιx : Type*} (ρ E1 E2 : ιx → ℝ) (ix : ιx) : Fin 4 → ℝ :=
  ![0, ρ ix * E1 ix, ρ ix * E2 ix, 0]

/-- Second-order SSP multi-step 2D flux-difference macroscopic update on a periodic grid
`ZMod Nx1 × ZMod Nx2` (`algorithm.tex:607, 646`):
$U_{i_1, i_2}^{n+1} = \frac{1}{4} U_{i_1, i_2}^{n-2} + \frac{3}{4} U_{i_1, i_2}^n +
\frac{3}{2}\Delta t\left(-\frac{1}{h_{x_1}}(\hat{F}_{i_1+1/2, i_2}^{(1)} -
\hat{F}_{i_1-1/2, i_2}^{(1)}) - \frac{1}{h_{x_2}}(\hat{F}_{i_1, i_2+1/2}^{(2)} -
\hat{F}_{i_1, i_2-1/2}^{(2)}) + S_{i_1, i_2}^n\right)$. -/
def macroSSPUpdate2D {Nx1 Nx2 : ℕ} (dt hx1 hx2 : ℝ)
    (UPrev UCurr : ZMod Nx1 × ZMod Nx2 → Fin 4 → ℝ)
    (Fhat1 Fhat2 : ZMod Nx1 × ZMod Nx2 → Fin 4 → ℝ)
    (S : ZMod Nx1 × ZMod Nx2 → Fin 4 → ℝ)
    (ix : ZMod Nx1 × ZMod Nx2) (comp : Fin 4) : ℝ :=
  (1 / 4 : ℝ) * UPrev ix comp + (3 / 4 : ℝ) * UCurr ix comp +
    (3 / 2 : ℝ) * dt * (
      -(1 / hx1) * (Fhat1 ix comp - Fhat1 (ix.1 - 1, ix.2) comp) -
      (1 / hx2) * (Fhat2 ix comp - Fhat2 (ix.1, ix.2 - 1) comp) +
      S ix comp)

/-- Recovery of 2D macroscopic kinetic energy density from total energy and electrostatic field
$(E_1, E_2)$ (`algorithm.tex:648`): $\kappa^{n+1, M} = e^{n+1, M} - \frac{1}{2}(E_1^2 + E_2^2)$. -/
def kineticEnergyFromMacro2D {ιx : Type*} (eM E1 E2 : ιx → ℝ) (ix : ιx) : ℝ :=
  eM ix - (1 / 2 : ℝ) * (E1 ix ^ 2 + E2 ix ^ 2)

/-- Single time-step 2D2V LoMaC evolution on `ZMod Nx1 × ZMod Nx2`. -/
def lomacStep2D2V {Nx1 Nx2 Nv : ℕ} [NeZero Nx1] [NeZero Nx2]
    (hv hx1 hx2 dt ε : ℝ) (w v : Fin Nv → ℝ)
    (fStar : ZMod Nx1 × ZMod Nx2 → Matrix (Fin Nv) (Fin Nv) ℝ)
    (UPrev UCurr : ZMod Nx1 × ZMod Nx2 → Fin 4 → ℝ)
    (Fhat1 Fhat2 : ZMod Nx1 × ZMod Nx2 → Fin 4 → ℝ)
    (ρCurr E1Curr E2Curr : ZMod Nx1 × ZMod Nx2 → ℝ)
    (poissonSolve2D : (ZMod Nx1 × ZMod Nx2 → ℝ) →
      (ZMod Nx1 × ZMod Nx2 → ℝ) × (ZMod Nx1 × ZMod Nx2 → ℝ)) :
    ZMod Nx1 × ZMod Nx2 → Matrix (Fin Nv) (Fin Nv) ℝ :=
  let UNext := macroSSPUpdate2D dt hx1 hx2 UPrev UCurr Fhat1 Fhat2
    (macroSource2D ρCurr E1Curr E2Curr)
  let ρM := fun ix ↦ UNext ix 0
  let J1M := fun ix ↦ UNext ix 1
  let J2M := fun ix ↦ UNext ix 2
  let eM := fun ix ↦ UNext ix 3
  let ENext := poissonSolve2D ρM
  let κM := kineticEnergyFromMacro2D eM ENext.1 ENext.2
  lomacTruncate2D2V hv w v ε ρM J1M J2M κM fStar

/-- **2D2V Local Macroscopic Conservation**: at every spatial cell
$(i_1, i_2) \in \mathrm{ZMod}\, N_{x_1} \times \mathrm{ZMod}\, N_{x_2}$, the updated distribution
$\mathbf{f}^{n+1}$ of `lomacStep2D2V` satisfies the exact 2D flux-difference conservation laws for
mass $\rho$, momentum components $(J_1, J_2)$, and total energy
$e = \kappa + \frac{1}{2}(E_1^2 + E_2^2)$. -/
theorem lomacStep2D2V_local_conservation {Nx1 Nx2 Nv : ℕ} [NeZero Nx1] [NeZero Nx2]
    {hv : ℝ} {v w : Fin Nv → ℝ} (hG : IsSymmetricVelGrid hv v w)
    (hx1 hx2 dt ε : ℝ)
    (fStar : ZMod Nx1 × ZMod Nx2 → Matrix (Fin Nv) (Fin Nv) ℝ)
    (UPrev UCurr Fhat1 Fhat2 : ZMod Nx1 × ZMod Nx2 → Fin 4 → ℝ)
    (ρCurr E1Curr E2Curr : ZMod Nx1 × ZMod Nx2 → ℝ)
    (poissonSolve2D : (ZMod Nx1 × ZMod Nx2 → ℝ) →
      (ZMod Nx1 × ZMod Nx2 → ℝ) × (ZMod Nx1 × ZMod Nx2 → ℝ))
    (ix : ZMod Nx1 × ZMod Nx2) :
    let fNext := lomacStep2D2V hv hx1 hx2 dt ε w v fStar UPrev UCurr Fhat1 Fhat2
      ρCurr E1Curr E2Curr poissonSolve2D
    let UNext := macroSSPUpdate2D dt hx1 hx2 UPrev UCurr Fhat1 Fhat2
      (macroSource2D ρCurr E1Curr E2Curr)
    let ENext := poissonSolve2D (fun p ↦ UNext p 0)
    discreteRho2D hv hv fNext ix = UNext ix 0 ∧
      discreteJ1_2D hv hv v fNext ix = UNext ix 1 ∧
      discreteJ2_2D hv hv v fNext ix = UNext ix 2 ∧
      discreteTotalEnergy2D hv hv v v fNext ENext.1 ENext.2 ix = UNext ix 3 := by
  intro fNext UNext ENext
  have hm := lomacTruncate2D2V_moments hG ε
    (fun p ↦ UNext p 0) (fun p ↦ UNext p 1) (fun p ↦ UNext p 2)
    (kineticEnergyFromMacro2D (fun p ↦ UNext p 3) ENext.1 ENext.2) fStar ix
  refine ⟨hm.1, hm.2.1, hm.2.2.1, ?_⟩
  rw [discreteTotalEnergy2D, show discreteKappa2D hv hv v v fNext ix = _ from hm.2.2.2]
  simp only [kineticEnergyFromMacro2D, ENext, UNext]
  ring

private theorem sum_flux_diff_2d_x1_eq_zero {Nx1 Nx2 : ℕ} [NeZero Nx1] [NeZero Nx2]
    (g : ZMod Nx1 × ZMod Nx2 → ℝ) :
    ∑ ix : ZMod Nx1 × ZMod Nx2, (g ix - g (ix.1 - 1, ix.2)) = 0 := by
  rw [Finset.sum_sub_distrib]
  let sh : ZMod Nx1 × ZMod Nx2 ≃ ZMod Nx1 × ZMod Nx2 :=
    (Equiv.subRight (1 : ZMod Nx1)).prodCongr (Equiv.refl _)
  have hsh : (∑ ix : ZMod Nx1 × ZMod Nx2, g (ix.1 - 1, ix.2)) = ∑ ix, g ix :=
    Equiv.sum_comp sh g
  rw [hsh, sub_self]

private theorem sum_flux_diff_2d_x2_eq_zero {Nx1 Nx2 : ℕ} [NeZero Nx1] [NeZero Nx2]
    (g : ZMod Nx1 × ZMod Nx2 → ℝ) :
    ∑ ix : ZMod Nx1 × ZMod Nx2, (g ix - g (ix.1, ix.2 - 1)) = 0 := by
  rw [Finset.sum_sub_distrib]
  let sh : ZMod Nx1 × ZMod Nx2 ≃ ZMod Nx1 × ZMod Nx2 :=
    (Equiv.refl _).prodCongr (Equiv.subRight (1 : ZMod Nx2))
  have hsh : (∑ ix : ZMod Nx1 × ZMod Nx2, g (ix.1, ix.2 - 1)) = ∑ ix, g ix :=
    Equiv.sum_comp sh g
  rw [hsh, sub_self]

/-- **2D2V Global Periodic Mass and Total Energy Conservation**: summing over the 2D periodic grid
`ZMod Nx1 × ZMod Nx2`, total discrete mass and total discrete energy satisfy
$M^{n+1} = \frac{1}{4} M^{n-2} + \frac{3}{4} M^n$ and
$\mathcal{E}^{n+1} = \frac{1}{4}\mathcal{E}^{n-2} + \frac{3}{4}\mathcal{E}^n$ identically for all
thresholds $\varepsilon$. -/
theorem lomacStep2D2V_global_mass_energy_conservation {Nx1 Nx2 Nv : ℕ} [NeZero Nx1] [NeZero Nx2]
    {hv hx1 hx2 dt ε : ℝ} {v w : Fin Nv → ℝ} (hG : IsSymmetricVelGrid hv v w)
    (fStar : ZMod Nx1 × ZMod Nx2 → Matrix (Fin Nv) (Fin Nv) ℝ)
    (UPrev UCurr Fhat1 Fhat2 : ZMod Nx1 × ZMod Nx2 → Fin 4 → ℝ)
    (ρCurr E1Curr E2Curr : ZMod Nx1 × ZMod Nx2 → ℝ)
    (poissonSolve2D : (ZMod Nx1 × ZMod Nx2 → ℝ) →
      (ZMod Nx1 × ZMod Nx2 → ℝ) × (ZMod Nx1 × ZMod Nx2 → ℝ)) :
    let fNext := lomacStep2D2V hv hx1 hx2 dt ε w v fStar UPrev UCurr Fhat1 Fhat2
      ρCurr E1Curr E2Curr poissonSolve2D
    let UNext := macroSSPUpdate2D dt hx1 hx2 UPrev UCurr Fhat1 Fhat2
      (macroSource2D ρCurr E1Curr E2Curr)
    let ENext := poissonSolve2D (fun p ↦ UNext p 0)
    hx1 * hx2 * (∑ ix : ZMod Nx1 × ZMod Nx2, discreteRho2D hv hv fNext ix) =
        (1 / 4 : ℝ) * (hx1 * hx2 * ∑ ix, UPrev ix 0) +
          (3 / 4 : ℝ) * (hx1 * hx2 * ∑ ix, UCurr ix 0) ∧
      hx1 * hx2 *
          (∑ ix : ZMod Nx1 × ZMod Nx2,
            discreteTotalEnergy2D hv hv v v fNext ENext.1 ENext.2 ix) =
        (1 / 4 : ℝ) * (hx1 * hx2 * ∑ ix, UPrev ix 3) +
          (3 / 4 : ℝ) * (hx1 * hx2 * ∑ ix, UCurr ix 3) := by
  intro fNext UNext ENext
  have hloc := lomacStep2D2V_local_conservation hG hx1 hx2 dt ε fStar UPrev UCurr Fhat1 Fhat2
    ρCurr E1Curr E2Curr poissonSolve2D
  have hzero_src : ∀ comp : Fin 4,
      (∀ ix, macroSource2D ρCurr E1Curr E2Curr ix comp = 0) →
      ∑ ix : ZMod Nx1 × ZMod Nx2, UNext ix comp =
        (1 / 4 : ℝ) * (∑ ix, UPrev ix comp) + (3 / 4 : ℝ) * (∑ ix, UCurr ix comp) := by
    intro comp hsrc
    have hexp : ∀ ix, UNext ix comp =
        (1 / 4 : ℝ) * UPrev ix comp + (3 / 4 : ℝ) * UCurr ix comp -
          ((3 / 2 : ℝ) * dt / hx1) * (Fhat1 ix comp - Fhat1 (ix.1 - 1, ix.2) comp) -
          ((3 / 2 : ℝ) * dt / hx2) * (Fhat2 ix comp - Fhat2 (ix.1, ix.2 - 1) comp) := by
      intro ix
      simp only [UNext, macroSSPUpdate2D, hsrc ix]
      ring
    simp_rw [hexp]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_flux_diff_2d_x1_eq_zero (fun ix ↦ Fhat1 ix comp),
      sum_flux_diff_2d_x2_eq_zero (fun ix ↦ Fhat2 ix comp)]
    ring
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_congr rfl fun ix _ ↦ (hloc ix).1, hzero_src 0 (fun _ ↦ rfl)]
    ring
  · rw [Finset.sum_congr rfl fun ix _ ↦ (hloc ix).2.2.2, hzero_src 3 (fun _ ↦ rfl)]
    ring

/-- **2D2V Global Periodic Momentum Conservation**: both discrete momentum components $J_1$ and
$J_2$ are globally conserved whenever the discrete electrostatic self-forces vanish
($\sum_{ix} \rho_{ix}^n E_{1, ix}^n = 0$ and $\sum_{ix} \rho_{ix}^n E_{2, ix}^n = 0$). -/
theorem lomacStep2D2V_global_momentum_conservation {Nx1 Nx2 Nv : ℕ} [NeZero Nx1] [NeZero Nx2]
    {hv hx1 hx2 dt ε : ℝ} {v w : Fin Nv → ℝ} (hG : IsSymmetricVelGrid hv v w)
    (fStar : ZMod Nx1 × ZMod Nx2 → Matrix (Fin Nv) (Fin Nv) ℝ)
    (UPrev UCurr Fhat1 Fhat2 : ZMod Nx1 × ZMod Nx2 → Fin 4 → ℝ)
    (ρCurr E1Curr E2Curr : ZMod Nx1 × ZMod Nx2 → ℝ)
    (poissonSolve2D : (ZMod Nx1 × ZMod Nx2 → ℝ) →
      (ZMod Nx1 × ZMod Nx2 → ℝ) × (ZMod Nx1 × ZMod Nx2 → ℝ))
    (hf1 : ∑ ix : ZMod Nx1 × ZMod Nx2, ρCurr ix * E1Curr ix = 0)
    (hf2 : ∑ ix : ZMod Nx1 × ZMod Nx2, ρCurr ix * E2Curr ix = 0) :
    let fNext := lomacStep2D2V hv hx1 hx2 dt ε w v fStar UPrev UCurr Fhat1 Fhat2
      ρCurr E1Curr E2Curr poissonSolve2D
    hx1 * hx2 * (∑ ix : ZMod Nx1 × ZMod Nx2, discreteJ1_2D hv hv v fNext ix) =
        (1 / 4 : ℝ) * (hx1 * hx2 * ∑ ix, UPrev ix 1) +
          (3 / 4 : ℝ) * (hx1 * hx2 * ∑ ix, UCurr ix 1) ∧
      hx1 * hx2 * (∑ ix : ZMod Nx1 × ZMod Nx2, discreteJ2_2D hv hv v fNext ix) =
        (1 / 4 : ℝ) * (hx1 * hx2 * ∑ ix, UPrev ix 2) +
          (3 / 4 : ℝ) * (hx1 * hx2 * ∑ ix, UCurr ix 2) := by
  intro fNext
  have hloc := lomacStep2D2V_local_conservation hG hx1 hx2 dt ε fStar UPrev UCurr Fhat1 Fhat2
    ρCurr E1Curr E2Curr poissonSolve2D
  set UNext := macroSSPUpdate2D dt hx1 hx2 UPrev UCurr Fhat1 Fhat2
    (macroSource2D ρCurr E1Curr E2Curr)
  have hcomp : ∀ (comp : Fin 4),
      (∑ ix : ZMod Nx1 × ZMod Nx2, macroSource2D ρCurr E1Curr E2Curr ix comp = 0) →
      ∑ ix : ZMod Nx1 × ZMod Nx2, UNext ix comp =
        (1 / 4 : ℝ) * (∑ ix, UPrev ix comp) + (3 / 4 : ℝ) * (∑ ix, UCurr ix comp) := by
    intro comp hsrc
    have hexp : ∀ ix, UNext ix comp =
        (1 / 4 : ℝ) * UPrev ix comp + (3 / 4 : ℝ) * UCurr ix comp -
          ((3 / 2 : ℝ) * dt / hx1) * (Fhat1 ix comp - Fhat1 (ix.1 - 1, ix.2) comp) -
          ((3 / 2 : ℝ) * dt / hx2) * (Fhat2 ix comp - Fhat2 (ix.1, ix.2 - 1) comp) +
          ((3 / 2 : ℝ) * dt) * macroSource2D ρCurr E1Curr E2Curr ix comp := by
      intro ix
      simp only [UNext, macroSSPUpdate2D]
      ring
    simp_rw [hexp]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_flux_diff_2d_x1_eq_zero (fun ix ↦ Fhat1 ix comp),
      sum_flux_diff_2d_x2_eq_zero (fun ix ↦ Fhat2 ix comp), hsrc]
    ring
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_congr rfl fun ix _ ↦ (hloc ix).2.1, hcomp 1 hf1]
    ring
  · rw [Finset.sum_congr rfl fun ix _ ↦ (hloc ix).2.2.1, hcomp 2 hf2]
    ring

end Algorithm3LoMaC2D2V

end Papers.arxiv_2207_00518

end
