module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Muhammad Adil, Ramtin Madani, Sasan Tavakkol,
and Ali Davoudi, "A First-Order Numerical Algorithm without Matrix Operations",
arXiv:2203.05027 (v1), https://arxiv.org/abs/2203.05027. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2203_05027.ConicReformulation
public import Papers.arxiv_2203_05027.UVDecomposition

/-!
# Augmented Lagrangian and Two-Block ADMM Closed-Form Subproblems

Formalization of Section IV-A, Section IV-B, and Section IV-C of Adil, Madani, Tavakkol, and
Davoudi (`arXiv:2203.05027`):
1. The augmented Lagrangian $\mathcal{L}(\mathbf{x}, \mathbf{y}, \mathbf{z}, \boldsymbol{\lambda},
   \boldsymbol{\gamma}, \boldsymbol{\delta})$ for the UV-split conic reformulation (eq. (11),
   ).
2. Block 1 ($\mathcal{P}_1 = \{\mathbf{x}\}$, eq. (12), ): closed-form update via
   $\mathbf{F}_{\mathbf{V}} = (\mathbf{I} + \mathbf{V}\mathbf{V}^\top)^{-1}$ and proof that it
   uniquely minimizes $\mathcal{L}$ with respect to $\mathbf{x} \in \mathbb{R}^n$.
3. Block 2 ($\mathcal{P}_2 = \{\mathbf{y}, \mathbf{z}\}$, eqs. (13)–(16)):
   - Minimization with respect to $\mathbf{y} \in \mathbb{R}^o$, equivalence of the direct inverse
     $(\mathbf{I} + \mathbf{U}^\top \mathbf{U})^{-1}$ and the Woodbury matrix-free form
     $\mathbf{I} - \mathbf{U}^\top \mathbf{F}_{\mathbf{U}} \mathbf{U}$, and proof of global
     uniqueness.
   - Minimization with respect to $\mathbf{z} \in \mathcal{K}$ via the closed-form Lorentz cone
     projection $\mathrm{proj}_{\mathcal{K}}(\mathbf{x}^{k+1} - \mu^{-1}\boldsymbol{\delta}^k)$
     and proof of joint Block 2 global optimality.
4. Dual variable updates for $(\boldsymbol{\lambda}, \boldsymbol{\gamma}, \boldsymbol{\delta})$
   (eqs. (17a)–(17c)).

## Main declarations

* **Augmented Lagrangian**: `Papers.arxiv_2203_05027.uvAugLagrangian`,
  `Papers.arxiv_2203_05027.uvAugLagrangian_def`.
* **Block 1 (`x`-update)**: `Papers.arxiv_2203_05027.admmBlock1X`,
  `Papers.arxiv_2203_05027.admmBlock1X_def`,
  `Papers.arxiv_2203_05027.uvAugLagrangian_sub_block1`,
  `Papers.arxiv_2203_05027.isMin_uvAugLagrangian_block1`,
  `Papers.arxiv_2203_05027.unique_min_uvAugLagrangian_block1`,
  `Papers.arxiv_2203_05027.admmBlock1X_apply_of_isDiag`.
* **Block 2 (`y`- and `z`-updates)**: `Papers.arxiv_2203_05027.admmBlock2YDirect`,
  `Papers.arxiv_2203_05027.admmBlock2Y`,
  `Papers.arxiv_2203_05027.admmBlock2Y_eq_admmBlock2YDirect`,
  `Papers.arxiv_2203_05027.uvAugLagrangian_sub_block2Y`,
  `Papers.arxiv_2203_05027.isMin_uvAugLagrangian_block2Y`,
  `Papers.arxiv_2203_05027.unique_min_uvAugLagrangian_block2Y`,
  `Papers.arxiv_2203_05027.admmBlock2Z`,
  `Papers.arxiv_2203_05027.admmBlock2Z_mem`,
  `Papers.arxiv_2203_05027.isMin_uvAugLagrangian_block2Z`,
  `Papers.arxiv_2203_05027.unique_min_uvAugLagrangian_block2Z`,
  `Papers.arxiv_2203_05027.isMin_uvAugLagrangian_block2`.
* **Dual updates**: `Papers.arxiv_2203_05027.admmDualLam`,
  `Papers.arxiv_2203_05027.admmDualGam`, `Papers.arxiv_2203_05027.admmDualDel`.

## Source correspondence

Corresponds to Section IV-A, Section IV-B, and Section IV-C (`main_admm.tex`, lines 553–650) of
`arXiv:2203.05027`:
* Augmented Lagrangian $\mathcal{L}$ (eq. (11), , lines 556–563): `uvAugLagrangian`.
* Block 1 minimization (eq. (12), , lines 579–596): `admmBlock1X`,
  `isMin_uvAugLagrangian_block1`, `unique_min_uvAugLagrangian_block1`,
  `admmBlock1X_apply_of_isDiag`.
* Block 2 minimization (eqs. (13)–(16), lines 599–638): `admmBlock2YDirect`, `admmBlock2Y`,
  `admmBlock2Y_eq_admmBlock2YDirect`, `isMin_uvAugLagrangian_block2Y`,
  `unique_min_uvAugLagrangian_block2Y`, `admmBlock2Z`, `isMin_uvAugLagrangian_block2Z`,
  `isMin_uvAugLagrangian_block2`.
* Dual variable updates (eqs. (17a)–(17c), lines 642–650): `admmDualLam`, `admmDualGam`,
  `admmDualDel`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_05027

open Matrix

/-! ### 1. Augmented Lagrangian function (eq. (11)) -/

section AugLag

/-- The augmented Lagrangian $\mathcal{L}(\mathbf{x}, \mathbf{y}, \mathbf{z}, \boldsymbol{\lambda},
\boldsymbol{\gamma}, \boldsymbol{\delta})$ for the UV-split conic reformulation (eq. (11),
). -/
noncomputable def uvAugLagrangian {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]
    (U : Matrix m o ℝ) (V : Matrix n o ℝ) (b : m → ℝ) (c : n → ℝ) (μ : ℝ)
    (x : n → ℝ) (y : o → ℝ) (z : n → ℝ)
    (lam : m → ℝ) (gam : o → ℝ) (del : n → ℝ) : ℝ :=
  c ⬝ᵥ x +
    lam ⬝ᵥ (U *ᵥ y - b) + (μ / 2) * ‖WithLp.toLp 2 (U *ᵥ y - b)‖ ^ 2 +
    gam ⬝ᵥ (y - Vᵀ *ᵥ x) + (μ / 2) * ‖WithLp.toLp 2 (y - Vᵀ *ᵥ x)‖ ^ 2 +
    del ⬝ᵥ (z - x) + (μ / 2) * ‖WithLp.toLp 2 (z - x)‖ ^ 2

/-- Definitional equation for `uvAugLagrangian`. -/
theorem uvAugLagrangian_def {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]
    (U : Matrix m o ℝ) (V : Matrix n o ℝ) (b : m → ℝ) (c : n → ℝ) (μ : ℝ)
    (x : n → ℝ) (y : o → ℝ) (z : n → ℝ)
    (lam : m → ℝ) (gam : o → ℝ) (del : n → ℝ) :
    uvAugLagrangian U V b c μ x y z lam gam del =
      c ⬝ᵥ x +
        lam ⬝ᵥ (U *ᵥ y - b) + (μ / 2) * ‖WithLp.toLp 2 (U *ᵥ y - b)‖ ^ 2 +
        gam ⬝ᵥ (y - Vᵀ *ᵥ x) + (μ / 2) * ‖WithLp.toLp 2 (y - Vᵀ *ᵥ x)‖ ^ 2 +
        del ⬝ᵥ (z - x) + (μ / 2) * ‖WithLp.toLp 2 (z - x)‖ ^ 2 := by
  rfl

private lemma norm_toLp_sq_diff {α : Type*} [Fintype α] (a b c : α → ℝ) :
    ‖WithLp.toLp 2 (a - b)‖ ^ 2 - ‖WithLp.toLp 2 (a - c)‖ ^ 2 =
      2 * ((c - b) ⬝ᵥ (a - c)) + ‖WithLp.toLp 2 (b - c)‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Pi.sub_apply, dotProduct,
    Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end AugLag

/-! ### 2. Block 1 closed-form update and global optimality (eq. (12)) -/

section Block1

/-- Closed-form Block 1 update for `x` (eq. (12), ):
`x^{k+1} = F_V (V (y^k + μ⁻¹ γ^k) + z^k + μ⁻¹ δ^k - μ⁻¹ c)`. -/
noncomputable def admmBlock1X {n o : Type*} [Fintype n] [DecidableEq n] [Fintype o]
    (V : Matrix n o ℝ) (c : n → ℝ) (μ : ℝ)
    (y : o → ℝ) (z : n → ℝ) (gam : o → ℝ) (del : n → ℝ) : n → ℝ :=
  uvFactorF V *ᵥ (V *ᵥ (y + μ⁻¹ • gam) + z + μ⁻¹ • del - μ⁻¹ • c)

/-- Definitional equation for `admmBlock1X`. -/
theorem admmBlock1X_def {n o : Type*} [Fintype n] [DecidableEq n] [Fintype o]
    (V : Matrix n o ℝ) (c : n → ℝ) (μ : ℝ)
    (y : o → ℝ) (z : n → ℝ) (gam : o → ℝ) (del : n → ℝ) :
    admmBlock1X V c μ y z gam del =
      uvFactorF V *ᵥ (V *ᵥ (y + μ⁻¹ • gam) + z + μ⁻¹ • del - μ⁻¹ • c) := by
  rfl

/-- Normal equation satisfied by `admmBlock1X V c μ y z gam del` when `μ ≠ 0`. -/
theorem admmBlock1X_normal_eq {n o : Type*} [Fintype n] [DecidableEq n] [Fintype o]
    (V : Matrix n o ℝ) (c : n → ℝ) {μ : ℝ} (hμ : μ ≠ 0)
    (y : o → ℝ) (z : n → ℝ) (gam : o → ℝ) (del : n → ℝ) :
    c - V *ᵥ gam - del +
      μ • (admmBlock1X V c μ y z gam del - z +
        V *ᵥ (Vᵀ *ᵥ admmBlock1X V c μ y z gam del - y)) = 0 := by
  set xStar := admmBlock1X V c μ y z gam del
  have hmul1 : (1 + V * Vᵀ) *ᵥ xStar =
      V *ᵥ (y + μ⁻¹ • gam) + z + μ⁻¹ • del - μ⁻¹ • c := by
    dsimp only [xStar, admmBlock1X]
    rw [mulVec_mulVec, one_add_mul_transpose_mul_uvFactorF, one_mulVec]
  have hmul2 : μ • ((1 + V * Vᵀ) *ᵥ xStar) =
      μ • (V *ᵥ (y + μ⁻¹ • gam) + z + μ⁻¹ • del - μ⁻¹ • c) :=
    congrArg (fun u ↦ μ • u) hmul1
  ext j
  have hj := congrFun hmul2 j
  simp only [add_mulVec, one_mulVec, mulVec_mulVec, mulVec_add, mulVec_sub, mulVec_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
  change _ = (0 : ℝ)
  have hcancel : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ
  linear_combination hj + (V *ᵥ gam) j * hcancel + del j * hcancel - c j * hcancel

/-- Exact quadratic expansion of `uvAugLagrangian` around
`xStar = admmBlock1X V c μ y z gam del`. -/
theorem uvAugLagrangian_sub_block1 {m n o : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype o] (U : Matrix m o ℝ) (V : Matrix n o ℝ) (b : m → ℝ) (c : n → ℝ)
    {μ : ℝ} (hμ : μ ≠ 0) (x : n → ℝ) (y : o → ℝ) (z : n → ℝ)
    (lam : m → ℝ) (gam : o → ℝ) (del : n → ℝ) :
    uvAugLagrangian U V b c μ x y z lam gam del -
      uvAugLagrangian U V b c μ (admmBlock1X V c μ y z gam del) y z lam gam del =
      (μ / 2) * (‖WithLp.toLp 2 (x - admmBlock1X V c μ y z gam del)‖ ^ 2 +
        ‖WithLp.toLp 2 (Vᵀ *ᵥ (x - admmBlock1X V c μ y z gam del))‖ ^ 2) := by
  set xStar := admmBlock1X V c μ y z gam del
  set dx := x - xStar
  rw [uvAugLagrangian_def, uvAugLagrangian_def]
  have hVdiff : (y - Vᵀ *ᵥ x) - (y - Vᵀ *ᵥ xStar) = -(Vᵀ *ᵥ dx) := by
    rw [sub_sub_sub_cancel_left, ← mulVec_sub, ← neg_sub x xStar, mulVec_neg]
  have hVsq : ‖WithLp.toLp 2 (y - Vᵀ *ᵥ x)‖ ^ 2 - ‖WithLp.toLp 2 (y - Vᵀ *ᵥ xStar)‖ ^ 2 =
      2 * ((Vᵀ *ᵥ xStar - y) ⬝ᵥ (Vᵀ *ᵥ dx)) + ‖WithLp.toLp 2 (Vᵀ *ᵥ dx)‖ ^ 2 := by
    have h := norm_toLp_sq_diff y (Vᵀ *ᵥ x) (Vᵀ *ᵥ xStar)
    have hsub : Vᵀ *ᵥ x - Vᵀ *ᵥ xStar = Vᵀ *ᵥ dx := by rw [← mulVec_sub]
    have hdot : (Vᵀ *ᵥ xStar - Vᵀ *ᵥ x) ⬝ᵥ (y - Vᵀ *ᵥ xStar) =
        (Vᵀ *ᵥ xStar - y) ⬝ᵥ (Vᵀ *ᵥ dx) := by
      have h1 : Vᵀ *ᵥ xStar - Vᵀ *ᵥ x = -(Vᵀ *ᵥ dx) := by
        rw [← mulVec_sub, ← neg_sub x xStar, mulVec_neg]
      have h2 : y - Vᵀ *ᵥ xStar = -(Vᵀ *ᵥ xStar - y) := by ext k; simp
      rw [h1, h2, neg_dotProduct_neg, dotProduct_comm]
    rwa [hsub, hdot] at h
  have hzsq : ‖WithLp.toLp 2 (z - x)‖ ^ 2 - ‖WithLp.toLp 2 (z - xStar)‖ ^ 2 =
      2 * ((xStar - z) ⬝ᵥ dx) + ‖WithLp.toLp 2 dx‖ ^ 2 := by
    have h := norm_toLp_sq_diff z x xStar
    have hdot : (xStar - x) ⬝ᵥ (z - xStar) = (xStar - z) ⬝ᵥ dx := by
      have h1 : xStar - x = -dx := by ext j; simp [dx]
      have h2 : z - xStar = -(xStar - z) := by ext j; simp
      rw [h1, h2, neg_dotProduct_neg, dotProduct_comm]
    rwa [hdot] at h
  have hgrad := admmBlock1X_normal_eq V c hμ y z gam del
  have hgrad_dot : (c - V *ᵥ gam - del +
      μ • (xStar - z + V *ᵥ (Vᵀ *ᵥ xStar - y))) ⬝ᵥ dx = 0 := by
    rw [hgrad, zero_dotProduct]
  have hVdot1 : gam ⬝ᵥ (Vᵀ *ᵥ dx) = (V *ᵥ gam) ⬝ᵥ dx := by
    have h := dotProduct_transpose_mulVec Vᵀ dx gam
    rw [transpose_transpose] at h
    exact h.symm.trans (dotProduct_comm dx (V *ᵥ gam))
  have hVdot2 : (Vᵀ *ᵥ xStar - y) ⬝ᵥ (Vᵀ *ᵥ dx) = (V *ᵥ (Vᵀ *ᵥ xStar - y)) ⬝ᵥ dx := by
    have h := dotProduct_transpose_mulVec Vᵀ dx (Vᵀ *ᵥ xStar - y)
    rw [transpose_transpose] at h
    exact h.symm.trans (dotProduct_comm dx (V *ᵥ (Vᵀ *ᵥ xStar - y)))
  rw [hVdot2] at hVsq
  have hc_dot : c ⬝ᵥ x - c ⬝ᵥ xStar = c ⬝ᵥ dx := by rw [← dotProduct_sub]
  have hgam_dot : gam ⬝ᵥ (y - Vᵀ *ᵥ x) - gam ⬝ᵥ (y - Vᵀ *ᵥ xStar) = -((V *ᵥ gam) ⬝ᵥ dx) := by
    rw [← dotProduct_sub, hVdiff, dotProduct_neg, hVdot1]
  have hdel_dot : del ⬝ᵥ (z - x) - del ⬝ᵥ (z - xStar) = -(del ⬝ᵥ dx) := by
    have hsub : (z - x) - (z - xStar) = -dx := by ext j; simp [dx]
    rw [← dotProduct_sub, hsub, dotProduct_neg]
  simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul] at hgrad_dot
  rw [sub_dotProduct] at hzsq
  change _ = (μ / 2) * (‖WithLp.toLp 2 dx‖ ^ 2 + ‖WithLp.toLp 2 (Vᵀ *ᵥ dx)‖ ^ 2)
  linear_combination hc_dot + hgam_dot + hdel_dot + (μ / 2) * hVsq + (μ / 2) * hzsq + hgrad_dot

/-- **Global optimality of Block 1 update**: for `μ > 0`, `admmBlock1X V c μ y z gam del`
minimizes `x ↦ uvAugLagrangian U V b c μ x y z lam gam del` over all `x : n → ℝ`. -/
theorem isMin_uvAugLagrangian_block1 {m n o : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype o] (U : Matrix m o ℝ) (V : Matrix n o ℝ) (b : m → ℝ) (c : n → ℝ)
    {μ : ℝ} (hμ : 0 < μ) (x : n → ℝ) (y : o → ℝ) (z : n → ℝ)
    (lam : m → ℝ) (gam : o → ℝ) (del : n → ℝ) :
    uvAugLagrangian U V b c μ (admmBlock1X V c μ y z gam del) y z lam gam del ≤
      uvAugLagrangian U V b c μ x y z lam gam del := by
  have hdiff := uvAugLagrangian_sub_block1 U V b c hμ.ne' x y z lam gam del
  have hnonneg :
      0 ≤ (μ / 2) * (‖WithLp.toLp 2 (x - admmBlock1X V c μ y z gam del)‖ ^ 2 +
        ‖WithLp.toLp 2 (Vᵀ *ᵥ (x - admmBlock1X V c μ y z gam del))‖ ^ 2) := by
    positivity
  linarith

/-- **Uniqueness of Block 1 minimizer**: for `μ > 0`, `admmBlock1X V c μ y z gam del` is the
unique global minimizer of `x ↦ uvAugLagrangian U V b c μ x y z lam gam del`. -/
theorem unique_min_uvAugLagrangian_block1 {m n o : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype o] (U : Matrix m o ℝ) (V : Matrix n o ℝ) (b : m → ℝ) (c : n → ℝ)
    {μ : ℝ} (hμ : 0 < μ) {x : n → ℝ} (y : o → ℝ) (z : n → ℝ)
    (lam : m → ℝ) (gam : o → ℝ) (del : n → ℝ)
    (hmin : uvAugLagrangian U V b c μ x y z lam gam del ≤
      uvAugLagrangian U V b c μ (admmBlock1X V c μ y z gam del) y z lam gam del) :
    x = admmBlock1X V c μ y z gam del := by
  have hdiff := uvAugLagrangian_sub_block1 U V b c hμ.ne' x y z lam gam del
  have hsum_le :
      (μ / 2) * (‖WithLp.toLp 2 (x - admmBlock1X V c μ y z gam del)‖ ^ 2 +
        ‖WithLp.toLp 2 (Vᵀ *ᵥ (x - admmBlock1X V c μ y z gam del))‖ ^ 2) ≤ 0 := by
    linarith
  have hsq_le : ‖WithLp.toLp 2 (x - admmBlock1X V c μ y z gam del)‖ ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg ‖WithLp.toLp 2 (x - admmBlock1X V c μ y z gam del)‖,
      sq_nonneg ‖WithLp.toLp 2 (Vᵀ *ᵥ (x - admmBlock1X V c μ y z gam del))‖]
  have hzero : WithLp.toLp 2 (x - admmBlock1X V c μ y z gam del) = 0 :=
    norm_le_zero_iff.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _)) ▸ le_rfl)
  ext j
  exact sub_eq_zero.mp (congrFun (congrArg WithLp.ofLp hzero) j)

/-- Matrix-free coordinatewise evaluation of `admmBlock1X` whenever `V * Vᵀ` is diagonal. -/
theorem admmBlock1X_apply_of_isDiag {n o : Type*} [Fintype n] [DecidableEq n] [Fintype o]
    {V : Matrix n o ℝ} (hV : (V * Vᵀ).IsDiag) (c : n → ℝ) (μ : ℝ)
    (y : o → ℝ) (z : n → ℝ) (gam : o → ℝ) (del : n → ℝ) (j : n) :
    admmBlock1X V c μ y z gam del j =
      (1 + ∑ l : o, V j l ^ 2)⁻¹ *
        (V *ᵥ (y + μ⁻¹ • gam) + z + μ⁻¹ • del - μ⁻¹ • c) j := by
  rw [admmBlock1X_def, uvFactorF_mulVec_apply hV]

end Block1

/-! ### 3. Block 2 closed-form updates and joint optimality (eqs. (13)–(16)) -/

section Block2

/-- Direct inverse formula for Block 2 `y`-update (eq. (13)):
`y^{k+1} = (I + Uᵀ U)⁻¹ (Uᵀ (b - μ⁻¹ λ^k) + Vᵀ x^{k+1} - μ⁻¹ γ^k)`. -/
noncomputable def admmBlock2YDirect {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]
    [DecidableEq o] (U : Matrix m o ℝ) (V : Matrix n o ℝ) (b : m → ℝ) (μ : ℝ)
    (x : n → ℝ) (lam : m → ℝ) (gam : o → ℝ) : o → ℝ :=
  (1 + Uᵀ * U)⁻¹ *ᵥ (Uᵀ *ᵥ (b - μ⁻¹ • lam) + Vᵀ *ᵥ x - μ⁻¹ • gam)

/-- Definitional equation for `admmBlock2YDirect`. -/
theorem admmBlock2YDirect_def {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]
    [DecidableEq o] (U : Matrix m o ℝ) (V : Matrix n o ℝ) (b : m → ℝ) (μ : ℝ)
    (x : n → ℝ) (lam : m → ℝ) (gam : o → ℝ) :
    admmBlock2YDirect U V b μ x lam gam =
      (1 + Uᵀ * U)⁻¹ *ᵥ (Uᵀ *ᵥ (b - μ⁻¹ • lam) + Vᵀ *ᵥ x - μ⁻¹ • gam) :=
  rfl

/-- Matrix-free Woodbury formula for Block 2 `y`-update (eq. (14) & Algorithm 1 Step 6):
`y^{k+1} = (I - Uᵀ F_U U) (Uᵀ (b - μ⁻¹ λ^k) + Vᵀ x^{k+1} - μ⁻¹ γ^k)`. -/
noncomputable def admmBlock2Y {m n o : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [Fintype o] [DecidableEq o] (U : Matrix m o ℝ) (V : Matrix n o ℝ) (b : m → ℝ) (μ : ℝ)
    (x : n → ℝ) (lam : m → ℝ) (gam : o → ℝ) : o → ℝ :=
  (1 - Uᵀ * uvFactorF U * U) *ᵥ (Uᵀ *ᵥ (b - μ⁻¹ • lam) + Vᵀ *ᵥ x - μ⁻¹ • gam)

/-- Definitional equation for `admmBlock2Y`. -/
theorem admmBlock2Y_def {m n o : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [Fintype o] [DecidableEq o] (U : Matrix m o ℝ) (V : Matrix n o ℝ) (b : m → ℝ) (μ : ℝ)
    (x : n → ℝ) (lam : m → ℝ) (gam : o → ℝ) :
    admmBlock2Y U V b μ x lam gam =
      (1 - Uᵀ * uvFactorF U * U) *ᵥ (Uᵀ *ᵥ (b - μ⁻¹ • lam) + Vᵀ *ᵥ x - μ⁻¹ • gam) :=
  rfl

/-- Equivalence of the matrix-free Woodbury `y`-update `admmBlock2Y` and the direct inverse
formula `admmBlock2YDirect` via the matrix inversion lemma (eq. (14)). -/
theorem admmBlock2Y_eq_admmBlock2YDirect {m n o : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [Fintype o] [DecidableEq o] (U : Matrix m o ℝ) (V : Matrix n o ℝ) (b : m → ℝ) (μ : ℝ)
    (x : n → ℝ) (lam : m → ℝ) (gam : o → ℝ) :
    admmBlock2Y U V b μ x lam gam = admmBlock2YDirect U V b μ x lam gam := by
  rw [admmBlock2Y_def, admmBlock2YDirect, one_add_transpose_mul_inv_eq_sub_uvFactorF]

/-- Normal equation satisfied by `admmBlock2Y U V b μ x lam gam` when `μ ≠ 0`. -/
theorem admmBlock2Y_normal_eq {m n o : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [Fintype o] [DecidableEq o] (U : Matrix m o ℝ) (V : Matrix n o ℝ) (b : m → ℝ)
    {μ : ℝ} (hμ : μ ≠ 0) (x : n → ℝ) (lam : m → ℝ) (gam : o → ℝ) :
    Uᵀ *ᵥ lam + gam +
      μ • (Uᵀ *ᵥ (U *ᵥ admmBlock2Y U V b μ x lam gam - b) +
        (admmBlock2Y U V b μ x lam gam - Vᵀ *ᵥ x)) = 0 := by
  set yStar := admmBlock2Y U V b μ x lam gam
  have hyStar : yStar = admmBlock2YDirect U V b μ x lam gam :=
    admmBlock2Y_eq_admmBlock2YDirect U V b μ x lam gam
  have hunit := (isUnit_iff_isUnit_det _).mp (isUnit_one_add_transpose_mul U)
  have hmul1 : (1 + Uᵀ * U) *ᵥ yStar =
      Uᵀ *ᵥ (b - μ⁻¹ • lam) + Vᵀ *ᵥ x - μ⁻¹ • gam := by
    rw [hyStar, admmBlock2YDirect, mulVec_mulVec, mul_nonsing_inv _ hunit, one_mulVec]
  have hmul2 : μ • ((1 + Uᵀ * U) *ᵥ yStar) =
      μ • (Uᵀ *ᵥ (b - μ⁻¹ • lam) + Vᵀ *ᵥ x - μ⁻¹ • gam) :=
    congrArg (fun u ↦ μ • u) hmul1
  ext l
  have hl := congrFun hmul2 l
  simp only [add_mulVec, one_mulVec, mulVec_mulVec, mulVec_sub, mulVec_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hl ⊢
  have hcancel : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ
  linear_combination hl - (Uᵀ *ᵥ lam) l * hcancel - gam l * hcancel

/-- Exact quadratic expansion of `uvAugLagrangian` around
`yStar = admmBlock2Y U V b μ x lam gam`. -/
theorem uvAugLagrangian_sub_block2Y {m n o : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [Fintype o] [DecidableEq o] (U : Matrix m o ℝ) (V : Matrix n o ℝ) (b : m → ℝ) (c : n → ℝ)
    {μ : ℝ} (hμ : μ ≠ 0) (x : n → ℝ) (y : o → ℝ) (z : n → ℝ)
    (lam : m → ℝ) (gam : o → ℝ) (del : n → ℝ) :
    uvAugLagrangian U V b c μ x y z lam gam del -
      uvAugLagrangian U V b c μ x (admmBlock2Y U V b μ x lam gam) z lam gam del =
      (μ / 2) * (‖WithLp.toLp 2 (y - admmBlock2Y U V b μ x lam gam)‖ ^ 2 +
        ‖WithLp.toLp 2 (U *ᵥ (y - admmBlock2Y U V b μ x lam gam))‖ ^ 2) := by
  set yStar := admmBlock2Y U V b μ x lam gam
  set dy := y - yStar
  rw [uvAugLagrangian_def, uvAugLagrangian_def]
  have hUdiff : (U *ᵥ y - b) - (U *ᵥ yStar - b) = U *ᵥ dy := by
    rw [sub_sub_sub_cancel_right, ← mulVec_sub]
  have hUsq : ‖WithLp.toLp 2 (U *ᵥ y - b)‖ ^ 2 - ‖WithLp.toLp 2 (U *ᵥ yStar - b)‖ ^ 2 =
      2 * ((U *ᵥ yStar - b) ⬝ᵥ (U *ᵥ dy)) + ‖WithLp.toLp 2 (U *ᵥ dy)‖ ^ 2 := by
    have h := norm_toLp_sq_diff b (U *ᵥ y) (U *ᵥ yStar)
    have h1 : ‖WithLp.toLp 2 (b - U *ᵥ y)‖ ^ 2 = ‖WithLp.toLp 2 (U *ᵥ y - b)‖ ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Pi.sub_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have h2 : ‖WithLp.toLp 2 (b - U *ᵥ yStar)‖ ^ 2 = ‖WithLp.toLp 2 (U *ᵥ yStar - b)‖ ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Pi.sub_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have h3 : ‖WithLp.toLp 2 (U *ᵥ y - U *ᵥ yStar)‖ ^ 2 = ‖WithLp.toLp 2 (U *ᵥ dy)‖ ^ 2 := by
      rw [← mulVec_sub]
    have h4 : (U *ᵥ yStar - U *ᵥ y) ⬝ᵥ (b - U *ᵥ yStar) = (U *ᵥ yStar - b) ⬝ᵥ (U *ᵥ dy) := by
      have hsub1 : U *ᵥ yStar - U *ᵥ y = -(U *ᵥ dy) := by
        rw [← mulVec_sub, ← neg_sub y yStar, mulVec_neg]
      have hsub2 : b - U *ᵥ yStar = -(U *ᵥ yStar - b) := by ext i; simp
      rw [hsub1, hsub2, neg_dotProduct_neg, dotProduct_comm]
    rw [h1, h2, h3, h4] at h
    exact h
  have hVsq : ‖WithLp.toLp 2 (y - Vᵀ *ᵥ x)‖ ^ 2 - ‖WithLp.toLp 2 (yStar - Vᵀ *ᵥ x)‖ ^ 2 =
      2 * ((yStar - Vᵀ *ᵥ x) ⬝ᵥ dy) + ‖WithLp.toLp 2 dy‖ ^ 2 := by
    have h := norm_toLp_sq_diff (Vᵀ *ᵥ x) y yStar
    have h1 : ‖WithLp.toLp 2 (Vᵀ *ᵥ x - y)‖ ^ 2 = ‖WithLp.toLp 2 (y - Vᵀ *ᵥ x)‖ ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Pi.sub_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
    have h2 : ‖WithLp.toLp 2 (Vᵀ *ᵥ x - yStar)‖ ^ 2 = ‖WithLp.toLp 2 (yStar - Vᵀ *ᵥ x)‖ ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, Pi.sub_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
    have h3 : (yStar - y) ⬝ᵥ (Vᵀ *ᵥ x - yStar) = (yStar - Vᵀ *ᵥ x) ⬝ᵥ dy := by
      have hsub1 : yStar - y = -dy := by ext l; simp [dy]
      have hsub2 : Vᵀ *ᵥ x - yStar = -(yStar - Vᵀ *ᵥ x) := by ext l; simp
      rw [hsub1, hsub2, neg_dotProduct_neg, dotProduct_comm]
    rw [h1, h2, h3] at h
    exact h
  have hgrad := admmBlock2Y_normal_eq U V b hμ x lam gam
  have hgrad_dot : (Uᵀ *ᵥ lam + gam +
      μ • (Uᵀ *ᵥ (U *ᵥ yStar - b) + (yStar - Vᵀ *ᵥ x))) ⬝ᵥ dy = 0 := by
    rw [hgrad, zero_dotProduct]
  have hUdot1 : lam ⬝ᵥ (U *ᵥ dy) = (Uᵀ *ᵥ lam) ⬝ᵥ dy :=
    (dotProduct_transpose_mulVec U dy lam).symm.trans (dotProduct_comm dy (Uᵀ *ᵥ lam))
  have hUdot2 : (U *ᵥ yStar - b) ⬝ᵥ (U *ᵥ dy) = (Uᵀ *ᵥ (U *ᵥ yStar - b)) ⬝ᵥ dy :=
    (dotProduct_transpose_mulVec U dy (U *ᵥ yStar - b)).symm.trans
      (dotProduct_comm dy (Uᵀ *ᵥ (U *ᵥ yStar - b)))
  rw [hUdot2] at hUsq
  have hlam_dot : lam ⬝ᵥ (U *ᵥ y - b) - lam ⬝ᵥ (U *ᵥ yStar - b) = (Uᵀ *ᵥ lam) ⬝ᵥ dy := by
    rw [← dotProduct_sub, hUdiff, hUdot1]
  have hgam_dot : gam ⬝ᵥ (y - Vᵀ *ᵥ x) - gam ⬝ᵥ (yStar - Vᵀ *ᵥ x) = gam ⬝ᵥ dy := by
    have hsub : (y - Vᵀ *ᵥ x) - (yStar - Vᵀ *ᵥ x) = dy := by ext l; simp [dy]
    rw [← dotProduct_sub, hsub]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at hgrad_dot
  change _ = (μ / 2) * (‖WithLp.toLp 2 dy‖ ^ 2 + ‖WithLp.toLp 2 (U *ᵥ dy)‖ ^ 2)
  linear_combination hlam_dot + hgam_dot + (μ / 2) * hUsq + (μ / 2) * hVsq + hgrad_dot

/-- **Global optimality of Block 2 `y`-update**: for `μ > 0`, `admmBlock2Y U V b μ x lam gam`
minimizes `y ↦ uvAugLagrangian U V b c μ x y z lam gam del` over all `y : o → ℝ`. -/
theorem isMin_uvAugLagrangian_block2Y {m n o : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [Fintype o] [DecidableEq o] (U : Matrix m o ℝ) (V : Matrix n o ℝ) (b : m → ℝ) (c : n → ℝ)
    {μ : ℝ} (hμ : 0 < μ) (x : n → ℝ) (y : o → ℝ) (z : n → ℝ)
    (lam : m → ℝ) (gam : o → ℝ) (del : n → ℝ) :
    uvAugLagrangian U V b c μ x (admmBlock2Y U V b μ x lam gam) z lam gam del ≤
      uvAugLagrangian U V b c μ x y z lam gam del := by
  have hdiff := uvAugLagrangian_sub_block2Y U V b c hμ.ne' x y z lam gam del
  have hnonneg :
      0 ≤ (μ / 2) * (‖WithLp.toLp 2 (y - admmBlock2Y U V b μ x lam gam)‖ ^ 2 +
        ‖WithLp.toLp 2 (U *ᵥ (y - admmBlock2Y U V b μ x lam gam))‖ ^ 2) := by
    positivity
  linarith

/-- **Uniqueness of Block 2 `y`-minimizer**: for `μ > 0`, `admmBlock2Y U V b μ x lam gam` is the
unique global minimizer of `y ↦ uvAugLagrangian U V b c μ x y z lam gam del`. -/
theorem unique_min_uvAugLagrangian_block2Y {m n o : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [Fintype o] [DecidableEq o] (U : Matrix m o ℝ) (V : Matrix n o ℝ) (b : m → ℝ) (c : n → ℝ)
    {μ : ℝ} (hμ : 0 < μ) (x : n → ℝ) {y : o → ℝ} (z : n → ℝ)
    (lam : m → ℝ) (gam : o → ℝ) (del : n → ℝ)
    (hmin : uvAugLagrangian U V b c μ x y z lam gam del ≤
      uvAugLagrangian U V b c μ x (admmBlock2Y U V b μ x lam gam) z lam gam del) :
    y = admmBlock2Y U V b μ x lam gam := by
  have hdiff := uvAugLagrangian_sub_block2Y U V b c hμ.ne' x y z lam gam del
  have hsum_le :
      (μ / 2) * (‖WithLp.toLp 2 (y - admmBlock2Y U V b μ x lam gam)‖ ^ 2 +
        ‖WithLp.toLp 2 (U *ᵥ (y - admmBlock2Y U V b μ x lam gam))‖ ^ 2) ≤ 0 := by
    linarith
  have hsq_le : ‖WithLp.toLp 2 (y - admmBlock2Y U V b μ x lam gam)‖ ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg ‖WithLp.toLp 2 (y - admmBlock2Y U V b μ x lam gam)‖,
      sq_nonneg ‖WithLp.toLp 2 (U *ᵥ (y - admmBlock2Y U V b μ x lam gam))‖]
  have hzero : WithLp.toLp 2 (y - admmBlock2Y U V b μ x lam gam) = 0 :=
    norm_le_zero_iff.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _)) ▸ le_rfl)
  ext l
  exact sub_eq_zero.mp (congrFun (congrArg WithLp.ofLp hzero) l)

/-- Closed-form Block 2 `z`-update via projection onto the product Lorentz cone (eqs. (15)–(16)):
`z^{k+1} = proj_K (x^{k+1} - μ⁻¹ δ^k)`. -/
noncomputable def admmBlock2Z {ι : Type*} (d : ι → ℕ) (μ : ℝ)
    (x del : SocIdx d → ℝ) : SocIdx d → ℝ :=
  projProductLorentzCone d (x - μ⁻¹ • del)

/-- Definitional equation for `admmBlock2Z`. -/
theorem admmBlock2Z_def {ι : Type*} (d : ι → ℕ) (μ : ℝ)
    (x del : SocIdx d → ℝ) :
    admmBlock2Z d μ x del = projProductLorentzCone d (x - μ⁻¹ • del) :=
  rfl

/-- `admmBlock2Z d μ x del` always belongs to `productLorentzCone d`. -/
theorem admmBlock2Z_mem {ι : Type*} (d : ι → ℕ) (μ : ℝ) (x del : SocIdx d → ℝ) :
    admmBlock2Z d μ x del ∈ productLorentzCone d :=
  projProductLorentzCone_mem d (x - μ⁻¹ • del)

private lemma augLag_z_term_eq_dist_sq {α : Type*} [Fintype α] {μ : ℝ} (hμ : μ ≠ 0)
    (x z del : α → ℝ) :
    del ⬝ᵥ (z - x) + (μ / 2) * ‖WithLp.toLp 2 (z - x)‖ ^ 2 =
      (μ / 2) * ‖WithLp.toLp 2 (z - (x - μ⁻¹ • del))‖ ^ 2 -
        (μ⁻¹ / 2) * ‖WithLp.toLp 2 del‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, dotProduct, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcancel : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ
  calc
    del k * (z k - x k) + μ / 2 * (z k - x k) ^ 2 =
        μ / 2 * (z k - (x k - μ⁻¹ * del k)) ^ 2 - μ⁻¹ / 2 * del k ^ 2 +
          (1 - μ * μ⁻¹) * (del k * (z k - x k) + (μ⁻¹ / 2) * del k ^ 2) := by ring
    _ = μ / 2 * (z k - (x k - μ⁻¹ * del k)) ^ 2 - μ⁻¹ / 2 * del k ^ 2 := by
        rw [hcancel]; ring

/-- **Conic optimality of Block 2 `z`-update**: for `μ > 0`, `admmBlock2Z d μ x del` minimizes
`z ↦ uvAugLagrangian U V b c μ x y z lam gam del` over all `z ∈ productLorentzCone d`. -/
theorem isMin_uvAugLagrangian_block2Z {m o ι : Type*} {d : ι → ℕ} [Fintype m] [Fintype o]
    [Fintype ι] (U : Matrix m o ℝ) (V : Matrix (SocIdx d) o ℝ) (b : m → ℝ) (c : SocIdx d → ℝ)
    {μ : ℝ} (hμ : 0 < μ) (x : SocIdx d → ℝ) (y : o → ℝ)
    {z : SocIdx d → ℝ} (hz : z ∈ productLorentzCone d)
    (lam : m → ℝ) (gam : o → ℝ) (del : SocIdx d → ℝ) :
    uvAugLagrangian U V b c μ x y (admmBlock2Z d μ x del) lam gam del ≤
      uvAugLagrangian U V b c μ x y z lam gam del := by
  simp only [uvAugLagrangian_def, add_assoc, augLag_z_term_eq_dist_sq hμ.ne']
  have hdist := projProductLorentzCone_dist_sq_le d (x - μ⁻¹ • del) hz
  have hmul : (μ / 2) * ‖WithLp.toLp 2 (admmBlock2Z d μ x del - (x - μ⁻¹ • del))‖ ^ 2 ≤
      (μ / 2) * ‖WithLp.toLp 2 (z - (x - μ⁻¹ • del))‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hdist (by positivity)
  linarith

/-- **Uniqueness of Block 2 `z`-minimizer**: for `μ > 0`, `admmBlock2Z d μ x del` is the unique
global minimizer of `z ↦ uvAugLagrangian U V b c μ x y z lam gam del` on `productLorentzCone d`. -/
theorem unique_min_uvAugLagrangian_block2Z {m o ι : Type*} {d : ι → ℕ} [Fintype m] [Fintype o]
    [Fintype ι] (U : Matrix m o ℝ) (V : Matrix (SocIdx d) o ℝ) (b : m → ℝ) (c : SocIdx d → ℝ)
    {μ : ℝ} (hμ : 0 < μ) (x : SocIdx d → ℝ) (y : o → ℝ)
    {z : SocIdx d → ℝ} (hz : z ∈ productLorentzCone d)
    (lam : m → ℝ) (gam : o → ℝ) (del : SocIdx d → ℝ)
    (hmin : uvAugLagrangian U V b c μ x y z lam gam del ≤
      uvAugLagrangian U V b c μ x y (admmBlock2Z d μ x del) lam gam del) :
    z = admmBlock2Z d μ x del := by
  simp only [uvAugLagrangian_def, add_assoc, augLag_z_term_eq_dist_sq hμ.ne'] at hmin
  have hmul : (μ / 2) * ‖WithLp.toLp 2 (z - (x - μ⁻¹ • del))‖ ^ 2 ≤
      (μ / 2) * ‖WithLp.toLp 2 (admmBlock2Z d μ x del - (x - μ⁻¹ • del))‖ ^ 2 := by
    linarith
  have hdist : ‖WithLp.toLp 2 (z - (x - μ⁻¹ • del))‖ ^ 2 ≤
      ‖WithLp.toLp 2 (admmBlock2Z d μ x del - (x - μ⁻¹ • del))‖ ^ 2 :=
    le_of_mul_le_mul_left hmul (by positivity)
  exact projProductLorentzCone_unique_min d (x - μ⁻¹ • del) hz hdist

/-- **Joint Block 2 global optimality**: minimizing `uvAugLagrangian` jointly over
`(y, z) ∈ ℝ^o × productLorentzCone d` separates into the independent `admmBlock2Y` and
`admmBlock2Z` subproblems. -/
theorem isMin_uvAugLagrangian_block2 {m o ι : Type*} {d : ι → ℕ} [Fintype m] [DecidableEq m]
    [Fintype o] [DecidableEq o] [Fintype ι] (U : Matrix m o ℝ) (V : Matrix (SocIdx d) o ℝ)
    (b : m → ℝ) (c : SocIdx d → ℝ) {μ : ℝ} (hμ : 0 < μ) (x : SocIdx d → ℝ) (y : o → ℝ)
    {z : SocIdx d → ℝ} (hz : z ∈ productLorentzCone d)
    (lam : m → ℝ) (gam : o → ℝ) (del : SocIdx d → ℝ) :
    uvAugLagrangian U V b c μ x (admmBlock2Y U V b μ x lam gam) (admmBlock2Z d μ x del)
        lam gam del ≤
      uvAugLagrangian U V b c μ x y z lam gam del := by
  calc
    uvAugLagrangian U V b c μ x (admmBlock2Y U V b μ x lam gam) (admmBlock2Z d μ x del)
        lam gam del ≤
      uvAugLagrangian U V b c μ x y (admmBlock2Z d μ x del) lam gam del :=
        isMin_uvAugLagrangian_block2Y U V b c hμ x y (admmBlock2Z d μ x del) lam gam del
    _ ≤ uvAugLagrangian U V b c μ x y z lam gam del :=
        isMin_uvAugLagrangian_block2Z U V b c hμ x y hz lam gam del

end Block2

/-! ### 4. Dual variable updates (Section IV-C, eqs. (17a)–(17c)) -/

section DualUpdates

/-- Dual ascent update for `λ` (eq. (17a)): `λ^{k+1} = λ^k + μ (U y^{k+1} - b)`. -/
def admmDualLam {m o : Type*} [Fintype o] (μ : ℝ) (U : Matrix m o ℝ) (b : m → ℝ)
    (y : o → ℝ) (lam : m → ℝ) : m → ℝ :=
  lam + μ • (U *ᵥ y - b)

/-- Definitional equation for `admmDualLam`. -/
theorem admmDualLam_def {m o : Type*} [Fintype o] (μ : ℝ) (U : Matrix m o ℝ) (b : m → ℝ)
    (y : o → ℝ) (lam : m → ℝ) :
    admmDualLam μ U b y lam = lam + μ • (U *ᵥ y - b) := by
  rfl

/-- Dual ascent update for `γ` (eq. (17b)): `γ^{k+1} = γ^k + μ (y^{k+1} - Vᵀ x^{k+1})`. -/
def admmDualGam {n o : Type*} [Fintype n] (μ : ℝ) (V : Matrix n o ℝ)
    (x : n → ℝ) (y : o → ℝ) (gam : o → ℝ) : o → ℝ :=
  gam + μ • (y - Vᵀ *ᵥ x)

/-- Definitional equation for `admmDualGam`. -/
theorem admmDualGam_def {n o : Type*} [Fintype n] (μ : ℝ) (V : Matrix n o ℝ)
    (x : n → ℝ) (y : o → ℝ) (gam : o → ℝ) :
    admmDualGam μ V x y gam = gam + μ • (y - Vᵀ *ᵥ x) := by
  rfl

/-- Dual ascent update for `δ` (eq. (17c)): `δ^{k+1} = δ^k + μ (z^{k+1} - x^{k+1})`. -/
def admmDualDel {n : Type*} (μ : ℝ) (x z del : n → ℝ) : n → ℝ :=
  del + μ • (z - x)

/-- Definitional equation for `admmDualDel`. -/
theorem admmDualDel_def {n : Type*} (μ : ℝ) (x z del : n → ℝ) :
    admmDualDel μ x z del = del + μ • (z - x) := by
  rfl

end DualUpdates

end Papers.arxiv_2203_05027
