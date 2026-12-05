module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jing-Mei Qiu, "A conservative low
   rank tensor method for the Vlasov dynamics", arXiv:2201.10397,
   https://arxiv.org/abs/2201.10397, DOI: https://doi.org/10.1137/22m1473960. Original paper
   copyright (c) 2022 Wei Guo, Jing-Mei Qiu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj

/-!
# Discrete 1D1V Inner Products, Moments, and Low-Rank Representation

Discrete velocity inner products, macroscopic moments, and low-rank matrix representation for the
1D1V Vlasov–Poisson low-rank method (`algorithm.tex`).

## Main declarations

- **Discrete inner products & symmetry**: `discInner`, `discWeightedInner`, `discWeightedNormSq`,
  `discWeightedNorm`, `posDef_smul_diagonal`, `discWeightedInner_div_left`,
  `discWeightedInner_eq_zero_of_equiv`.
- **Discrete moments & low-rank representation**: `discRho`, `discJ`, `discKappa`, `discSigma`,
  `discHeatFlux`, `lowRankMat`, `disc_moments_lowRank`.

## Source correspondence

- `algorithm.tex`:
  - `\label{eq: inner_prod_2_d}`, `\label{eq: inner_prod_d}`: `discInner`, `discWeightedInner`,
    `discWeightedNormSq`, `discWeightedNorm`, `discWeightedInner_eq_qInner`,
    `posDef_smul_diagonal`, `discWeightedInner_div_left`.
  - `\label{eq: fn2}`, `\label{eq:rho_j_kappa}`: `lowRankMat`, `discRho`, `discJ`, `discKappa`,
    `discSigma`, `discHeatFlux`, `disc_moments_lowRank`.

## Source Notes

- **Source Note 3** (`\label{eq: inner_prod_d}` vs `\label{eq: rescale}`, `\label{eq: mM}`, and
  `\label{eq: 2d2v_inner_w}`): The source writes $w_j = w(v_j) h_v$ alongside
  $\langle f, g \rangle_{\mathbf{w}} = \sum_j f_j g_j w_j$, creating an $h_v$ scaling convention
  difference between $\langle \mathbf{w}^{-1} \star f, g \rangle_{\mathbf{w}}$ and
  $\langle f, g \rangle$ whenever $h_v \neq 1$. Consistent with `\label{eq: 2d2v_inner_w}`, we take
  $w_j = w(v_j)$ as the pointwise weight vector and place $h_v$ in `discWeightedInner hv w`.
- **Source Note 4** (`\label{prop: f_decomp_d}`, `\label{eq: mM}`): The source leaves implicit the
  odd-moment symmetry conditions ($\langle 1, v \rangle_{\mathbf{w}} = 0$,
  $\langle v^2, v \rangle_{\mathbf{w}} = 0$) and the positivity/non-degeneracy assumptions
  ($0 < h_v$, $\forall j, 0 < w_j$, $0 < \sum_j w_j v_j^2$, and $0 < \|V_3\|_{\mathbf{w}}^2$).
  These hypotheses are made explicit and derived from any velocity-reversal equivalence $\sigma$.
-/

@[expose] public section

namespace Papers.arxiv_2201_10397

open scoped Matrix

/-! ### 1. Discrete $l^2$ and Weighted $l^2_{\mathbf{w}}$ Inner Products -/

section InnerProducts

section DiagonalHelpers

variable {ιv : Type*} [DecidableEq ιv]

private lemma smul_diagonal_eq (hv : ℝ) (w : ιv → ℝ) :
    hv • Matrix.diagonal w = Matrix.diagonal (fun j ↦ hv * w j) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Positive definiteness of `hv • Matrix.diagonal w` when `0 < hv` and `∀ j, 0 < w j`. -/
theorem posDef_smul_diagonal {hv : ℝ} {w : ιv → ℝ} (hhv : 0 < hv) (hw : ∀ j, 0 < w j) :
    (hv • Matrix.diagonal w).PosDef := by
  rw [smul_diagonal_eq]; exact Matrix.PosDef.diagonal fun j ↦ mul_pos hhv (hw j)

private lemma posSemidef_smul_diagonal {hv : ℝ} {w : ιv → ℝ} (hhv : 0 ≤ hv) (hw : ∀ j, 0 ≤ w j) :
    (hv • Matrix.diagonal w).PosSemidef := by
  rw [smul_diagonal_eq]; exact Matrix.PosSemidef.diagonal fun j ↦ mul_nonneg hhv (hw j)

private lemma isSymm_smul_diagonal (hv : ℝ) (w : ιv → ℝ) : (hv • Matrix.diagonal w).IsSymm := by
  rw [smul_diagonal_eq]; exact Matrix.isSymm_diagonal _

end DiagonalHelpers

variable {ιv : Type*} [Fintype ιv]

/-- Standard discrete $l^2$ inner product $\langle f, g \rangle = h_v \sum_j f_j g_j$. -/
def discInner (hv : ℝ) (f g : ιv → ℝ) : ℝ := hv * dotProduct f g
theorem discInner_def (hv : ℝ) (f g : ιv → ℝ) : discInner hv f g = hv * dotProduct f g := rfl
theorem discInner_eq_sum (hv : ℝ) (f g : ιv → ℝ) :
    discInner hv f g = hv * ∑ j : ιv, f j * g j := rfl
theorem discInner_comm (hv : ℝ) (f g : ιv → ℝ) : discInner hv f g = discInner hv g f := by
  rw [discInner_def, dotProduct_comm, discInner_def]
@[simp, grind =] theorem discInner_zero_left (hv : ℝ) (g : ιv → ℝ) : discInner hv 0 g = 0 := by
  rw [discInner_def, zero_dotProduct, mul_zero]
@[simp, grind =] theorem discInner_zero_right (hv : ℝ) (f : ιv → ℝ) : discInner hv f 0 = 0 := by
  rw [discInner_def, dotProduct_zero, mul_zero]
theorem discInner_add_left (hv : ℝ) (f₁ f₂ g : ιv → ℝ) :
    discInner hv (f₁ + f₂) g = discInner hv f₁ g + discInner hv f₂ g := by
  rw [discInner_def, add_dotProduct, mul_add, discInner_def, discInner_def]
theorem discInner_add_right (hv : ℝ) (f g₁ g₂ : ιv → ℝ) :
    discInner hv f (g₁ + g₂) = discInner hv f g₁ + discInner hv f g₂ := by
  rw [discInner_def, dotProduct_add, mul_add, discInner_def, discInner_def]
theorem discInner_sub_left (hv : ℝ) (f₁ f₂ g : ιv → ℝ) :
    discInner hv (f₁ - f₂) g = discInner hv f₁ g - discInner hv f₂ g := by
  rw [discInner_def, sub_dotProduct, mul_sub, discInner_def, discInner_def]
theorem discInner_sub_right (hv : ℝ) (f g₁ g₂ : ιv → ℝ) :
    discInner hv f (g₁ - g₂) = discInner hv f g₁ - discInner hv f g₂ := by
  rw [discInner_def, dotProduct_sub, mul_sub, discInner_def, discInner_def]
theorem discInner_smul_left (hv c : ℝ) (f g : ιv → ℝ) :
    discInner hv (c • f) g = c * discInner hv f g := by
  rw [discInner_def, smul_dotProduct, smul_eq_mul, discInner_def]; ring
theorem discInner_smul_right (hv c : ℝ) (f g : ιv → ℝ) :
    discInner hv f (c • g) = c * discInner hv f g := by
  rw [discInner_def, dotProduct_smul, smul_eq_mul, discInner_def]; ring
theorem discInner_sum_left {ιr : Type*} (s : Finset ιr) (hv : ℝ) (f : ιr → ιv → ℝ) (g : ιv → ℝ) :
    discInner hv (∑ l ∈ s, f l) g = ∑ l ∈ s, discInner hv (f l) g := by
  rw [discInner_def, sum_dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
theorem discInner_self_nonneg {hv : ℝ} (hhv : 0 ≤ hv) (f : ιv → ℝ) : 0 ≤ discInner hv f f :=
  mul_nonneg hhv (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (f j))

variable [DecidableEq ιv]

/-- Consistent discrete weighted $l^2_{\mathbf{w}}$ inner product
$\langle f, g \rangle_{\mathbf{w}} = h_v \sum_j f_j g_j w_j$ using the pointwise weight vector
$w_j = w(v_j)$, defined via `Matrix.qInner`. -/
def discWeightedInner (hv : ℝ) (w f g : ιv → ℝ) : ℝ :=
  hv * Matrix.qInner (Matrix.diagonal w) f g
theorem discWeightedInner_def (hv : ℝ) (w f g : ιv → ℝ) :
    discWeightedInner hv w f g = hv * Matrix.qInner (Matrix.diagonal w) f g := rfl

/-- Bridge between `discWeightedInner` and `Matrix.qInner (hv • Matrix.diagonal w)`. -/
theorem discWeightedInner_eq_qInner (hv : ℝ) (w f g : ιv → ℝ) :
    discWeightedInner hv w f g = Matrix.qInner (hv • Matrix.diagonal w) f g := by
  rw [discWeightedInner_def, Matrix.qInner_def, Matrix.qInner_def, smul_diagonal_eq,
    dotProduct, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.mulVec_diagonal]; ring

/-- Summation expansion of `discWeightedInner`. -/
theorem discWeightedInner_eq_sum (hv : ℝ) (w f g : ιv → ℝ) :
    discWeightedInner hv w f g = hv * ∑ j : ιv, f j * g j * w j := by
  rw [discWeightedInner_def, Matrix.qInner_def, dotProduct]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [Matrix.mulVec_diagonal]; ring

/-- Squared discrete weighted norm $\|f\|_{\mathbf{w}}^2 = \langle f, f \rangle_{\mathbf{w}}$. -/
def discWeightedNormSq (hv : ℝ) (w f : ιv → ℝ) : ℝ := discWeightedInner hv w f f
theorem discWeightedNormSq_def (hv : ℝ) (w f : ιv → ℝ) :
    discWeightedNormSq hv w f = discWeightedInner hv w f f := rfl
theorem discWeightedNormSq_eq_qNormSq (hv : ℝ) (w f : ιv → ℝ) :
    discWeightedNormSq hv w f = Matrix.qNormSq (hv • Matrix.diagonal w) f := by
  rw [discWeightedNormSq_def, Matrix.qNormSq_def, discWeightedInner_eq_qInner]

/-- Discrete weighted norm $\|f\|_{\mathbf{w}} = \sqrt{\langle f, f \rangle_{\mathbf{w}}}$. -/
noncomputable def discWeightedNorm (hv : ℝ) (w f : ιv → ℝ) : ℝ :=
  Real.sqrt (discWeightedNormSq hv w f)
theorem discWeightedNorm_def (hv : ℝ) (w f : ιv → ℝ) :
    discWeightedNorm hv w f = Real.sqrt (discWeightedNormSq hv w f) := rfl
theorem discWeightedNorm_eq_qNorm (hv : ℝ) (w f : ιv → ℝ) :
    discWeightedNorm hv w f = Matrix.qNorm (hv • Matrix.diagonal w) f := by
  rw [discWeightedNorm_def, Matrix.qNorm_def, discWeightedNormSq_eq_qNormSq]

theorem discWeightedInner_comm (hv : ℝ) (w f g : ιv → ℝ) :
    discWeightedInner hv w f g = discWeightedInner hv w g f := by
  rw [discWeightedInner_eq_qInner, Matrix.qInner_symm (isSymm_smul_diagonal hv w),
    ← discWeightedInner_eq_qInner]
@[simp, grind =] theorem discWeightedInner_zero_left (hv : ℝ) (w g : ιv → ℝ) :
    discWeightedInner hv w 0 g = 0 := by
  rw [discWeightedInner_def, Matrix.qInner_zero_left, mul_zero]
@[simp, grind =] theorem discWeightedInner_zero_right (hv : ℝ) (w f : ιv → ℝ) :
    discWeightedInner hv w f 0 = 0 := by
  rw [discWeightedInner_def, Matrix.qInner_zero_right, mul_zero]
theorem discWeightedInner_add_left (hv : ℝ) (w f₁ f₂ g : ιv → ℝ) :
    discWeightedInner hv w (f₁ + f₂) g =
      discWeightedInner hv w f₁ g + discWeightedInner hv w f₂ g := by
  simp only [discWeightedInner_eq_qInner, Matrix.qInner_add_left]
theorem discWeightedInner_add_right (hv : ℝ) (w f g₁ g₂ : ιv → ℝ) :
    discWeightedInner hv w f (g₁ + g₂) =
      discWeightedInner hv w f g₁ + discWeightedInner hv w f g₂ := by
  simp only [discWeightedInner_eq_qInner, Matrix.qInner_add_right]
theorem discWeightedInner_sub_left (hv : ℝ) (w f₁ f₂ g : ιv → ℝ) :
    discWeightedInner hv w (f₁ - f₂) g =
      discWeightedInner hv w f₁ g - discWeightedInner hv w f₂ g := by
  simp only [discWeightedInner_eq_qInner, Matrix.qInner_sub_left]
theorem discWeightedInner_sub_right (hv : ℝ) (w f g₁ g₂ : ιv → ℝ) :
    discWeightedInner hv w f (g₁ - g₂) =
      discWeightedInner hv w f g₁ - discWeightedInner hv w f g₂ := by
  simp only [discWeightedInner_eq_qInner, Matrix.qInner_sub_right]
theorem discWeightedInner_smul_left (hv : ℝ) (w : ιv → ℝ) (c : ℝ) (f g : ιv → ℝ) :
    discWeightedInner hv w (c • f) g = c * discWeightedInner hv w f g := by
  simp only [discWeightedInner_eq_qInner, Matrix.qInner_smul_left]
theorem discWeightedInner_smul_right (hv : ℝ) (w : ιv → ℝ) (c : ℝ) (f g : ιv → ℝ) :
    discWeightedInner hv w f (c • g) = c * discWeightedInner hv w f g := by
  simp only [discWeightedInner_eq_qInner, Matrix.qInner_smul_right]
theorem discWeightedNormSq_nonneg {hv : ℝ} {w : ιv → ℝ} (hhv : 0 ≤ hv) (hw : ∀ j, 0 ≤ w j)
    (f : ιv → ℝ) : 0 ≤ discWeightedNormSq hv w f := by
  rw [discWeightedNormSq_eq_qNormSq]
  exact Matrix.qNormSq_nonneg (posSemidef_smul_diagonal hhv hw) f
theorem discWeightedNormSq_pos {hv : ℝ} {w : ιv → ℝ} (hhv : 0 < hv) (hw : ∀ j, 0 < w j)
    {f : ιv → ℝ} (hf : f ≠ 0) : 0 < discWeightedNormSq hv w f := by
  rw [discWeightedNormSq_eq_qNormSq]; exact Matrix.qNormSq_pos (posDef_smul_diagonal hhv hw) hf
theorem discWeightedNormSq_eq_zero_iff {hv : ℝ} {w : ιv → ℝ} (hhv : 0 < hv) (hw : ∀ j, 0 < w j)
    {f : ιv → ℝ} : discWeightedNormSq hv w f = 0 ↔ f = 0 := by
  rw [discWeightedNormSq_eq_qNormSq]; exact Matrix.qNormSq_eq_zero_iff (posDef_smul_diagonal hhv hw)
theorem discWeightedNorm_sq {hv : ℝ} {w : ιv → ℝ} (hhv : 0 ≤ hv) (hw : ∀ j, 0 ≤ w j)
    (f : ιv → ℝ) : discWeightedNorm hv w f ^ 2 = discWeightedNormSq hv w f :=
  Real.sq_sqrt (discWeightedNormSq_nonneg hhv hw f)

/-- Rescaling duality: $\langle f / w, g \rangle_{\mathbf{w}} = \langle f, g \rangle$ whenever
`∀ j, w j ≠ 0`. -/
theorem discWeightedInner_div_left (hv : ℝ) {w : ιv → ℝ} (hw : ∀ j, w j ≠ 0) (f g : ιv → ℝ) :
    discWeightedInner hv w (fun j ↦ f j / w j) g = discInner hv f g := by
  rw [discWeightedInner_eq_sum, discInner_eq_sum]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_right_comm, div_mul_cancel₀ _ (hw j)]

/-- Multiplier conversion: $\langle f, g \rangle_{\mathbf{w}} = \langle w \star f, g \rangle$. -/
theorem discWeightedInner_eq_discInner_mul (hv : ℝ) (w f g : ιv → ℝ) :
    discWeightedInner hv w f g = discInner hv (fun j ↦ w j * f j) g := by
  rw [discWeightedInner_eq_sum, discInner_eq_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Odd-moment vanishing under any weight-preserving velocity equivalence `σ : ιv ≃ ιv` that
preserves `f` and negates `g`. -/
theorem discWeightedInner_eq_zero_of_equiv {σ : ιv ≃ ιv} (hv : ℝ) {w f g : ιv → ℝ}
    (hw : ∀ j, w (σ j) = w j) (hf : ∀ j, f (σ j) = f j) (hg : ∀ j, g (σ j) = -g j) :
    discWeightedInner hv w f g = 0 := by
  rw [discWeightedInner_eq_sum]
  have hsum : ∑ j : ιv, f j * g j * w j = -∑ j : ιv, f j * g j * w j := by
    calc ∑ j : ιv, f j * g j * w j
        = ∑ j : ιv, f (σ j) * g (σ j) * w (σ j) := (Equiv.sum_comp σ _).symm
      _ = ∑ j : ιv, -(f j * g j * w j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hf j, hg j, hw j]; ring
      _ = -∑ j : ιv, f j * g j * w j := by rw [Finset.sum_neg_distrib]
  have h0 : ∑ j : ιv, f j * g j * w j = 0 := by linarith
  rw [h0, mul_zero]

/-- Odd-moment vanishing $\langle 1, v \rangle_{\mathbf{w}} = 0$ under sign-reversal `σ`. -/
theorem discWeightedInner_one_right_eq_zero_of_equiv {σ : ιv ≃ ιv} (hv : ℝ) {w v : ιv → ℝ}
    (hw : ∀ j, w (σ j) = w j) (hv_neg : ∀ j, v (σ j) = -v j) :
    discWeightedInner hv w 1 v = 0 :=
  discWeightedInner_eq_zero_of_equiv hv hw (fun _ ↦ rfl) hv_neg

/-- Odd-moment vanishing $\langle v^2, v \rangle_{\mathbf{w}} = 0$ under sign-reversal `σ`. -/
theorem discWeightedInner_sq_right_eq_zero_of_equiv {σ : ιv ≃ ιv} (hv : ℝ) {w v : ιv → ℝ}
    (hw : ∀ j, w (σ j) = w j) (hv_neg : ∀ j, v (σ j) = -v j) :
    discWeightedInner hv w (v ^ 2) v = 0 :=
  discWeightedInner_eq_zero_of_equiv hv hw
    (fun j ↦ by simp only [Pi.pow_apply, hv_neg j, neg_sq]) hv_neg

end InnerProducts

/-! ### 2. Discrete Moments and Low-Rank Matrix Representation -/

section Moments

section LowRankDef

variable {ιx ιv ιr : Type*} [Fintype ιr]

/-- Low-rank matrix representation $\sum_l C_l \, U_l^{(1)} \otimes U_l^{(2)}$. -/
def lowRankMat (C : ιr → ℝ) (U1 : ιr → ιx → ℝ) (U2 : ιr → ιv → ℝ) : Matrix ιx ιv ℝ :=
  ∑ l : ιr, C l • Matrix.vecMulVec (U1 l) (U2 l)
theorem lowRankMat_def (C : ιr → ℝ) (U1 : ιr → ιx → ℝ) (U2 : ιr → ιv → ℝ) :
    lowRankMat C U1 U2 = ∑ l : ιr, C l • Matrix.vecMulVec (U1 l) (U2 l) := rfl
@[simp, grind =] theorem lowRankMat_apply (C : ιr → ℝ) (U1 : ιr → ιx → ℝ) (U2 : ιr → ιv → ℝ)
    (i : ιx) (j : ιv) : lowRankMat C U1 U2 i j = ∑ l : ιr, C l * (U1 l i * U2 l j) := by
  simp [lowRankMat_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

end LowRankDef

variable {ιx ιv : Type*} [Fintype ιv]

/-- Discrete macroscopic mass density $\boldsymbol{\rho}_i = \langle f(i, :), 1 \rangle$. -/
def discRho (hv : ℝ) (f : Matrix ιx ιv ℝ) : ιx → ℝ := fun i ↦ discInner hv (f i) 1
theorem discRho_def (hv : ℝ) (f : Matrix ιx ιv ℝ) :
    discRho hv f = fun i ↦ discInner hv (f i) 1 := rfl
@[simp, grind =] theorem discRho_apply (hv : ℝ) (f : Matrix ιx ιv ℝ) (i : ιx) :
    discRho hv f i = discInner hv (f i) 1 := rfl

/-- Discrete macroscopic current density $\mathbf{J}_i = \langle f(i, :), v \rangle$. -/
def discJ (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ) : ιx → ℝ := fun i ↦ discInner hv (f i) v
theorem discJ_def (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ) :
    discJ hv v f = fun i ↦ discInner hv (f i) v := rfl
@[simp, grind =] theorem discJ_apply (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ) (i : ιx) :
    discJ hv v f i = discInner hv (f i) v := rfl

/-- Discrete kinetic energy density
$\boldsymbol{\kappa}_i = \langle f(i, :), \frac{1}{2} v^2 \rangle$. -/
noncomputable def discKappa (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ) : ιx → ℝ :=
  fun i ↦ discInner hv (f i) ((1 / 2 : ℝ) • v ^ 2)
theorem discKappa_def (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ) :
    discKappa hv v f = fun i ↦ discInner hv (f i) ((1 / 2 : ℝ) • v ^ 2) := rfl
@[simp, grind =] theorem discKappa_apply (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ) (i : ιx) :
    discKappa hv v f i = discInner hv (f i) ((1 / 2 : ℝ) • v ^ 2) := rfl

/-- Discrete momentum flux $\boldsymbol{\sigma}_i = \langle f(i, :), v^2 \rangle$. -/
def discSigma (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ) : ιx → ℝ :=
  fun i ↦ discInner hv (f i) (v ^ 2)
theorem discSigma_def (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ) :
    discSigma hv v f = fun i ↦ discInner hv (f i) (v ^ 2) := rfl
@[simp, grind =] theorem discSigma_apply (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ) (i : ιx) :
    discSigma hv v f i = discInner hv (f i) (v ^ 2) := rfl
theorem discSigma_eq_two_mul_discKappa (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ) (i : ιx) :
    discSigma hv v f i = 2 * discKappa hv v f i := by
  rw [discSigma_apply, discKappa_apply, discInner_smul_right]; ring

/-- Discrete heat flux $\mathbf{Q}_i = \langle f(i, :), \frac{1}{2} v^3 \rangle$. -/
noncomputable def discHeatFlux (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ) : ιx → ℝ :=
  fun i ↦ discInner hv (f i) ((1 / 2 : ℝ) • v ^ 3)
theorem discHeatFlux_def (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ) :
    discHeatFlux hv v f = fun i ↦ discInner hv (f i) ((1 / 2 : ℝ) • v ^ 3) := rfl
@[simp, grind =] theorem discHeatFlux_apply (hv : ℝ) (v : ιv → ℝ) (f : Matrix ιx ιv ℝ) (i : ιx) :
    discHeatFlux hv v f i = discInner hv (f i) ((1 / 2 : ℝ) • v ^ 3) := rfl

theorem discRho_add (hv : ℝ) (f₁ f₂ : Matrix ιx ιv ℝ) :
    discRho hv (f₁ + f₂) = discRho hv f₁ + discRho hv f₂ :=
  funext fun i ↦ discInner_add_left hv (f₁ i) (f₂ i) 1
theorem discJ_add (hv : ℝ) (v : ιv → ℝ) (f₁ f₂ : Matrix ιx ιv ℝ) :
    discJ hv v (f₁ + f₂) = discJ hv v f₁ + discJ hv v f₂ :=
  funext fun i ↦ discInner_add_left hv (f₁ i) (f₂ i) v
theorem discKappa_add (hv : ℝ) (v : ιv → ℝ) (f₁ f₂ : Matrix ιx ιv ℝ) :
    discKappa hv v (f₁ + f₂) = discKappa hv v f₁ + discKappa hv v f₂ :=
  funext fun i ↦ discInner_add_left hv (f₁ i) (f₂ i) ((1 / 2 : ℝ) • v ^ 2)
theorem discSigma_add (hv : ℝ) (v : ιv → ℝ) (f₁ f₂ : Matrix ιx ιv ℝ) :
    discSigma hv v (f₁ + f₂) = discSigma hv v f₁ + discSigma hv v f₂ :=
  funext fun i ↦ discInner_add_left hv (f₁ i) (f₂ i) (v ^ 2)
theorem discRho_sub (hv : ℝ) (f₁ f₂ : Matrix ιx ιv ℝ) :
    discRho hv (f₁ - f₂) = discRho hv f₁ - discRho hv f₂ :=
  funext fun i ↦ discInner_sub_left hv (f₁ i) (f₂ i) 1
theorem discJ_sub (hv : ℝ) (v : ιv → ℝ) (f₁ f₂ : Matrix ιx ιv ℝ) :
    discJ hv v (f₁ - f₂) = discJ hv v f₁ - discJ hv v f₂ :=
  funext fun i ↦ discInner_sub_left hv (f₁ i) (f₂ i) v
theorem discKappa_sub (hv : ℝ) (v : ιv → ℝ) (f₁ f₂ : Matrix ιx ιv ℝ) :
    discKappa hv v (f₁ - f₂) = discKappa hv v f₁ - discKappa hv v f₂ :=
  funext fun i ↦ discInner_sub_left hv (f₁ i) (f₂ i) ((1 / 2 : ℝ) • v ^ 2)

private lemma discInner_lowRankMat_row {ιr : Type*} [Fintype ιr] (hv : ℝ) (C : ιr → ℝ)
    (U1 : ιr → ιx → ℝ) (U2 : ιr → ιv → ℝ) (g : ιv → ℝ) (i : ιx) :
    discInner hv (lowRankMat C U1 U2 i) g = ∑ l : ιr, (C l * discInner hv (U2 l) g) * U1 l i := by
  have hrow : lowRankMat C U1 U2 i = ∑ l : ιr, (C l * U1 l i) • U2 l := by
    ext j; simp only [lowRankMat_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hrow, discInner_sum_left]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [discInner_smul_left]; ring

/-- Discrete moments `(discRho, discJ, discKappa)` of a low-rank matrix `lowRankMat C U1 U2`. -/
theorem disc_moments_lowRank {ιr : Type*} [Fintype ιr] (hv : ℝ) (v : ιv → ℝ) (C : ιr → ℝ)
    (U1 : ιr → ιx → ℝ) (U2 : ιr → ιv → ℝ) :
    discRho hv (lowRankMat C U1 U2) = ∑ l : ιr, (C l * discInner hv (U2 l) 1) • U1 l ∧
    discJ hv v (lowRankMat C U1 U2) = ∑ l : ιr, (C l * discInner hv (U2 l) v) • U1 l ∧
    discKappa hv v (lowRankMat C U1 U2) =
      ∑ l : ιr, (C l * discInner hv (U2 l) ((1 / 2 : ℝ) • v ^ 2)) • U1 l := by
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;>
    simp only [discRho_apply, discJ_apply, discKappa_apply, discInner_lowRankMat_row,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Discrete momentum flux `discSigma` of a low-rank matrix `lowRankMat C U1 U2`. -/
theorem discSigma_lowRankMat {ιr : Type*} [Fintype ιr] (hv : ℝ) (v : ιv → ℝ) (C : ιr → ℝ)
    (U1 : ιr → ιx → ℝ) (U2 : ιr → ιv → ℝ) :
    discSigma hv v (lowRankMat C U1 U2) =
      ∑ l : ιr, (C l * discInner hv (U2 l) (v ^ 2)) • U1 l := by
  ext i; simp only [discSigma_apply, discInner_lowRankMat_row, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm]

/-- Discrete heat flux `discHeatFlux` of a low-rank matrix `lowRankMat C U1 U2`. -/
theorem discHeatFlux_lowRankMat {ιr : Type*} [Fintype ιr] (hv : ℝ) (v : ιv → ℝ) (C : ιr → ℝ)
    (U1 : ιr → ιx → ℝ) (U2 : ιr → ιv → ℝ) :
    discHeatFlux hv v (lowRankMat C U1 U2) =
      ∑ l : ιr, (C l * discInner hv (U2 l) ((1 / 2 : ℝ) • v ^ 3)) • U1 l := by
  ext i; simp only [discHeatFlux_apply, discInner_lowRankMat_row, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm]

end Moments

end Papers.arxiv_2201_10397

