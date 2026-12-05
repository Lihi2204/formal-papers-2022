module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Muhammad Adil, Ramtin Madani, Sasan Tavakkol,
and Ali Davoudi, "A First-Order Numerical Algorithm without Matrix Operations",
arXiv:2203.05027 (v1), https://arxiv.org/abs/2203.05027. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2203_05027.AugmentedLagrangianADMM
public import Papers.arxiv_2203_05027.SparseUVExample

/-!
# Matrix-Free Two-Block ADMM Algorithm (Algorithm 1), Fixed-Point Optimality, and Stopping Criteria

Formalization of Algorithm 1 and the termination criteria in
Section V of Adil, Madani, Tavakkol, and Davoudi (`arXiv:2203.05027`):
1. The iterate state `AdmmUVState`, single step `admmUVStep` (Steps 5–10), and $k$-step iteration
   `admmUVIterate`, together with per-step conic feasibility (`z^{k+1} ∈ K`) and Block 1 / Block 2
   variational optimality.
2. Matrix-free coordinatewise evaluation theorems when $(\mathbf{U}, \mathbf{V})$ is a UV
   decomposition (and specifically for the sparse nonzero-entry factors `sparseUVFactorU`,
   `sparseUVFactorV`).
3. Exact equivalence between fixed points of Algorithm 1 and KKT saddle points of the UV-split
   conic program, yielding weak duality, zero duality gap, and global primal optimality for eq. (1).
4. Termination criteria from Section V for OSQP (eq. (18), ), POGS (eq. (19),
   ), and SCS (eq. (20)), feasible test-instance generation
   $\mathbf{b} = \mathbf{A}\,\mathrm{proj}_{\mathcal{K}}(\dot{\mathbf{x}})$, and an end-to-end
   concrete witness on `example1A`.

## Main declarations

* **Algorithm 1 state and transition**: `Papers.arxiv_2203_05027.AdmmUVState`,
  `Papers.arxiv_2203_05027.admmUVStep`, `Papers.arxiv_2203_05027.admmUVIterate`,
  `Papers.arxiv_2203_05027.admmUVStep_z_mem`,
  `Papers.arxiv_2203_05027.admmUVStep_block1_min`,
  `Papers.arxiv_2203_05027.admmUVStep_block2_min`.
* **Matrix-free coordinatewise evaluation**:
  `Papers.arxiv_2203_05027.admmUVStep_x_apply_of_isUVDecomposition`,
  `Papers.arxiv_2203_05027.admmUVStep_x_apply_sparseUV`.
* **Fixed-point KKT characterization & global optimality**:
  `Papers.arxiv_2203_05027.IsAdmmUVKKTPoint`,
  `Papers.arxiv_2203_05027.admmUVStep_eq_self_iff_isAdmmUVKKTPoint`,
  `Papers.arxiv_2203_05027.admmUVStep_fixedPoint_isPrimalFeasible`,
  `Papers.arxiv_2203_05027.admmUVStep_fixedPoint_isDualFeasible`,
  `Papers.arxiv_2203_05027.admmUVStep_fixedPoint_weak_duality`,
  `Papers.arxiv_2203_05027.admmUVStep_fixedPoint_duality_gap_zero`,
  `Papers.arxiv_2203_05027.admmUVStep_fixedPoint_isPrimalOptimal`,
  `Papers.arxiv_2203_05027.admmUVStep_fixedPoint_isUVSplitOptimal`.
* **Section V feasible instances & stopping criteria**:
  `Papers.arxiv_2203_05027.feasibleInstanceB`,
  `Papers.arxiv_2203_05027.isPrimalFeasible_projProductLorentzCone`,
  `Papers.arxiv_2203_05027.SatisfiesOSQPTermination`,
  `Papers.arxiv_2203_05027.SatisfiesPOGSTermination`,
  `Papers.arxiv_2203_05027.SatisfiesSCSTermination`,
  `Papers.arxiv_2203_05027.admmUVStep_fixedPoint_satisfiesPOGS`,
  `Papers.arxiv_2203_05027.admmUVStep_fixedPoint_satisfiesSCS`,
  `Papers.arxiv_2203_05027.exists_example1_admmUV_optimal_fixedPoint`.

## Source correspondence

Corresponds to Section IV-D (, , `main_admm.tex`, lines 658–696)
and Section V (, `main_admm.tex`, lines 708–800) of `arXiv:2203.05027`:
* Algorithm 1 (, , lines 658–696): `AdmmUVState`, `admmUVStep`,
  `admmUVIterate`, `admmUVStep_x_apply_of_isUVDecomposition`,
  `admmUVStep_eq_self_iff_isAdmmUVKKTPoint`, `admmUVStep_fixedPoint_isPrimalOptimal`.
* Feasible random problem instance (line 711): `feasibleInstanceB`,
  `isPrimalFeasible_projProductLorentzCone`.
* OSQP, POGS, and SCS stopping criteria (eqs. (18)–(20), , ,
  lines 753–799): `SatisfiesOSQPTermination`, `SatisfiesPOGSTermination`,
  `SatisfiesSCSTermination`, `admmUVStep_fixedPoint_satisfiesPOGS`,
  `admmUVStep_fixedPoint_satisfiesSCS`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_05027

open Matrix ProperCone

/-! ### 1. Algorithm 1 state, iteration map, and per-step properties -/

section Algorithm1

/-- Primal-dual state `(x, y, z, λ, γ, δ)` maintained by Algorithm 1. -/
@[ext]
structure AdmmUVState (m o : Type*) {ι : Type*} (d : ι → ℕ) where
  /-- Primal decision variable `x ∈ ℝ^n`. -/
  x : SocIdx d → ℝ
  /-- Auxiliary split variable `y ∈ ℝ^o`. -/
  y : o → ℝ
  /-- Conic auxiliary variable `z ∈ ℝ^n`. -/
  z : SocIdx d → ℝ
  /-- Dual multiplier `λ ∈ ℝ^m` for `U y = b`. -/
  lam : m → ℝ
  /-- Dual multiplier `γ ∈ ℝ^o` for `y = Vᵀ x`. -/
  gam : o → ℝ
  /-- Dual multiplier `δ ∈ ℝ^n` for `z = x`. -/
  del : SocIdx d → ℝ

/-- One full iteration (Steps 5–10) of Algorithm 1. -/
noncomputable def admmUVStep {m o ι : Type*} {d : ι → ℕ} [Fintype m] [DecidableEq m] [Fintype o]
    [DecidableEq o] [Fintype ι] [DecidableEq ι] (U : Matrix m o ℝ) (V : Matrix (SocIdx d) o ℝ)
    (b : m → ℝ) (c : SocIdx d → ℝ) (μ : ℝ) (s : AdmmUVState m o d) : AdmmUVState m o d :=
  let x' := admmBlock1X V c μ s.y s.z s.gam s.del
  let y' := admmBlock2Y U V b μ x' s.lam s.gam
  let z' := admmBlock2Z d μ x' s.del
  { x := x'
    y := y'
    z := z'
    lam := admmDualLam μ U b y' s.lam
    gam := admmDualGam μ V x' y' s.gam
    del := admmDualDel μ x' z' s.del }

/-- Definitional equation for `admmUVStep`. -/
theorem admmUVStep_def {m o ι : Type*} {d : ι → ℕ} [Fintype m] [DecidableEq m] [Fintype o]
    [DecidableEq o] [Fintype ι] [DecidableEq ι] (U : Matrix m o ℝ) (V : Matrix (SocIdx d) o ℝ)
    (b : m → ℝ) (c : SocIdx d → ℝ) (μ : ℝ) (s : AdmmUVState m o d) :
    admmUVStep U V b c μ s =
      let x' := admmBlock1X V c μ s.y s.z s.gam s.del
      let y' := admmBlock2Y U V b μ x' s.lam s.gam
      let z' := admmBlock2Z d μ x' s.del
      { x := x'
        y := y'
        z := z'
        lam := admmDualLam μ U b y' s.lam
        gam := admmDualGam μ V x' y' s.gam
        del := admmDualDel μ x' z' s.del } :=
  rfl

/-- `k`-th iterate of Algorithm 1 starting from `s₀`. -/
noncomputable def admmUVIterate {m o ι : Type*} {d : ι → ℕ} [Fintype m] [DecidableEq m] [Fintype o]
    [DecidableEq o] [Fintype ι] [DecidableEq ι] (U : Matrix m o ℝ) (V : Matrix (SocIdx d) o ℝ)
    (b : m → ℝ) (c : SocIdx d → ℝ) (μ : ℝ) (s₀ : AdmmUVState m o d) (k : ℕ) :
    AdmmUVState m o d :=
  (admmUVStep U V b c μ)^[k] s₀

/-- Definitional equation for `admmUVIterate`. -/
theorem admmUVIterate_def {m o ι : Type*} {d : ι → ℕ} [Fintype m] [DecidableEq m] [Fintype o]
    [DecidableEq o] [Fintype ι] [DecidableEq ι] (U : Matrix m o ℝ) (V : Matrix (SocIdx d) o ℝ)
    (b : m → ℝ) (c : SocIdx d → ℝ) (μ : ℝ) (s₀ : AdmmUVState m o d) (k : ℕ) :
    admmUVIterate U V b c μ s₀ k = (admmUVStep U V b c μ)^[k] s₀ :=
  rfl

/-- The `z`-component produced by every iteration of Algorithm 1 belongs to
`productLorentzCone d`. -/
theorem admmUVStep_z_mem {m o ι : Type*} {d : ι → ℕ} [Fintype m] [DecidableEq m] [Fintype o]
    [DecidableEq o] [Fintype ι] [DecidableEq ι] (U : Matrix m o ℝ) (V : Matrix (SocIdx d) o ℝ)
    (b : m → ℝ) (c : SocIdx d → ℝ) (μ : ℝ) (s : AdmmUVState m o d) :
    (admmUVStep U V b c μ s).z ∈ productLorentzCone d :=
  admmBlock2Z_mem d μ _ s.del

/-- Every step of Algorithm 1 globally minimizes the augmented Lagrangian over Block 1 (`x`). -/
theorem admmUVStep_block1_min {m o ι : Type*} {d : ι → ℕ} [Fintype m] [DecidableEq m] [Fintype o]
    [DecidableEq o] [Fintype ι] [DecidableEq ι] (U : Matrix m o ℝ) (V : Matrix (SocIdx d) o ℝ)
    (b : m → ℝ) (c : SocIdx d → ℝ) {μ : ℝ} (hμ : 0 < μ) (s : AdmmUVState m o d)
    (x : SocIdx d → ℝ) :
    uvAugLagrangian U V b c μ (admmUVStep U V b c μ s).x s.y s.z s.lam s.gam s.del ≤
      uvAugLagrangian U V b c μ x s.y s.z s.lam s.gam s.del :=
  isMin_uvAugLagrangian_block1 U V b c hμ x s.y s.z s.lam s.gam s.del

/-- Every step of Algorithm 1 jointly minimizes the augmented Lagrangian over Block 2
`(y, z) ∈ ℝ^o × productLorentzCone d`. -/
theorem admmUVStep_block2_min {m o ι : Type*} {d : ι → ℕ} [Fintype m] [DecidableEq m] [Fintype o]
    [DecidableEq o] [Fintype ι] [DecidableEq ι] (U : Matrix m o ℝ) (V : Matrix (SocIdx d) o ℝ)
    (b : m → ℝ) (c : SocIdx d → ℝ) {μ : ℝ} (hμ : 0 < μ) (s : AdmmUVState m o d)
    (y : o → ℝ) {z : SocIdx d → ℝ} (hz : z ∈ productLorentzCone d) :
    uvAugLagrangian U V b c μ (admmUVStep U V b c μ s).x (admmUVStep U V b c μ s).y
        (admmUVStep U V b c μ s).z s.lam s.gam s.del ≤
      uvAugLagrangian U V b c μ (admmUVStep U V b c μ s).x y z s.lam s.gam s.del :=
  isMin_uvAugLagrangian_block2 U V b c hμ (admmUVStep U V b c μ s).x y hz s.lam s.gam s.del

/-- **Matrix-free Step 5 coordinatewise formula**: whenever `(U, V)` is a UV decomposition of `A`,
the `j`-th coordinate of `(admmUVStep U V b c μ s).x` is computed without matrix inversion by
dividing by `1 + ∑ l, V j l ^ 2`. -/
theorem admmUVStep_x_apply_of_isUVDecomposition {m o ι : Type*} {d : ι → ℕ} [Fintype m]
    [DecidableEq m] [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι]
    {A : Matrix m (SocIdx d) ℝ} {U : Matrix m o ℝ} {V : Matrix (SocIdx d) o ℝ}
    (hUV : IsUVDecomposition A U V) (b : m → ℝ) (c : SocIdx d → ℝ) (μ : ℝ)
    (s : AdmmUVState m o d) (j : SocIdx d) :
    (admmUVStep U V b c μ s).x j =
      (1 + ∑ l : o, V j l ^ 2)⁻¹ *
        (V *ᵥ (s.y + μ⁻¹ • s.gam) + s.z + μ⁻¹ • s.del - μ⁻¹ • c) j :=
  admmBlock1X_apply_of_isDiag hUV.isDiag_mul_transpose_right c μ s.y s.z s.gam s.del j

/-- **Sparse matrix-free Step 5 formula**: for the nonzero-entry UV factors
`(sparseUVFactorU A e, sparseUVFactorV A e)`, the denominator `1 + ∑ l, V j l ^ 2` simplifies to
`1 + nnz_col(A, j)`. -/
theorem admmUVStep_x_apply_sparseUV {m κ ι : Type*} {d : ι → ℕ} [Fintype m] [DecidableEq m]
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] (A : Matrix m (SocIdx d) ℝ)
    (e : κ ≃ {p : m × SocIdx d // A p.1 p.2 ≠ 0}) (b : m → ℝ) (c : SocIdx d → ℝ) (μ : ℝ)
    (s : AdmmUVState m κ d) (j : SocIdx d) :
    (admmUVStep (sparseUVFactorU A e) (sparseUVFactorV A e) b c μ s).x j =
      (1 + ((Finset.univ.filter fun i : m ↦ A i j ≠ 0).card : ℝ))⁻¹ *
        (sparseUVFactorV A e *ᵥ (s.y + μ⁻¹ • s.gam) + s.z + μ⁻¹ • s.del - μ⁻¹ • c) j := by
  rw [admmUVStep_x_apply_of_isUVDecomposition (isUVDecomposition_sparseUV A e)]
  have hdiag : (1 + ∑ l : κ, sparseUVFactorV A e j l ^ 2) =
      1 + ((Finset.univ.filter fun i : m ↦ A i j ≠ 0).card : ℝ) := by
    have h := congrFun (congrFun (sparseUVFactorV_mul_transpose_eq_diagonal A e) j) j
    simp only [Matrix.mul_apply, transpose_apply, diagonal_apply_eq] at h
    simp only [sq, h]
  rw [hdiag]

end Algorithm1

/-! ### 2. Fixed-point KKT equivalence and global primal optimality -/

section FixedPointOptimality

/-- KKT saddle-point conditions for a primal-dual state `s` of the UV-split conic program:
1. Primal split feasibility: `U *ᵥ s.y = b`, `s.y = Vᵀ *ᵥ s.x`, `s.z = s.x`, and
   `s.x ∈ productLorentzCone d`.
2. Dual stationarity: `c - V *ᵥ s.gam - s.del = 0` and `Uᵀ *ᵥ s.lam + s.gam = 0`.
3. Conic dual feasibility and complementary slackness: `∀ w ∈ productLorentzCone d, 0 ≤ s.del ⬝ᵥ w`
   and `s.del ⬝ᵥ s.x = 0`. -/
def IsAdmmUVKKTPoint {m o ι : Type*} {d : ι → ℕ} [Fintype m] [Fintype o] [Fintype ι]
    (U : Matrix m o ℝ) (V : Matrix (SocIdx d) o ℝ) (b : m → ℝ) (c : SocIdx d → ℝ)
    (s : AdmmUVState m o d) : Prop :=
  U *ᵥ s.y = b ∧
    s.y = Vᵀ *ᵥ s.x ∧
    s.z = s.x ∧
    s.x ∈ productLorentzCone d ∧
    c - V *ᵥ s.gam - s.del = 0 ∧
    Uᵀ *ᵥ s.lam + s.gam = 0 ∧
    (∀ w : SocIdx d → ℝ, w ∈ productLorentzCone d → 0 ≤ s.del ⬝ᵥ w) ∧
    s.del ⬝ᵥ s.x = 0

/-- **Fixed-point characterization of Algorithm 1**: for any penalty parameter `μ > 0`, a state
`s` is a fixed point of `admmUVStep U V b c μ` if and only if `IsAdmmUVKKTPoint U V b c s`. -/
theorem admmUVStep_eq_self_iff_isAdmmUVKKTPoint {m o ι : Type*} {d : ι → ℕ} [Fintype m]
    [DecidableEq m] [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι] (U : Matrix m o ℝ)
    (V : Matrix (SocIdx d) o ℝ) (b : m → ℝ) (c : SocIdx d → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (s : AdmmUVState m o d) :
    admmUVStep U V b c μ s = s ↔ IsAdmmUVKKTPoint U V b c s := by
  constructor
  · intro hfp
    have hx : admmBlock1X V c μ s.y s.z s.gam s.del = s.x :=
      congrArg AdmmUVState.x hfp
    have hy : admmBlock2Y U V b μ s.x s.lam s.gam = s.y := by
      have hy0 := congrArg AdmmUVState.y hfp
      dsimp only [admmUVStep] at hy0
      rwa [hx] at hy0
    have hz : admmBlock2Z d μ s.x s.del = s.z := by
      have hz0 := congrArg AdmmUVState.z hfp
      dsimp only [admmUVStep] at hz0
      rwa [hx] at hz0
    have hlam : admmDualLam μ U b s.y s.lam = s.lam := by
      have hlam0 := congrArg AdmmUVState.lam hfp
      dsimp only [admmUVStep] at hlam0
      rw [hx, hy] at hlam0
      exact hlam0
    have hgam : admmDualGam μ V s.x s.y s.gam = s.gam := by
      have hgam0 := congrArg AdmmUVState.gam hfp
      dsimp only [admmUVStep] at hgam0
      rw [hx, hy] at hgam0
      exact hgam0
    have hdel : admmDualDel μ s.x s.z s.del = s.del := by
      have hdel0 := congrArg AdmmUVState.del hfp
      dsimp only [admmUVStep] at hdel0
      rw [hx, hz] at hdel0
      exact hdel0
    have hUy : U *ᵥ s.y = b := by
      rw [admmDualLam_def, add_eq_left, smul_eq_zero] at hlam
      exact sub_eq_zero.mp (hlam.resolve_left hμ.ne')
    have hyVx : s.y = Vᵀ *ᵥ s.x := by
      rw [admmDualGam_def, add_eq_left, smul_eq_zero] at hgam
      exact sub_eq_zero.mp (hgam.resolve_left hμ.ne')
    have hzx : s.z = s.x := by
      rw [admmDualDel_def, add_eq_left, smul_eq_zero] at hdel
      exact sub_eq_zero.mp (hdel.resolve_left hμ.ne')
    have hxK : s.x ∈ productLorentzCone d := by
      rw [← hzx, ← hz]
      exact admmBlock2Z_mem d μ s.x s.del
    have hproj : projProductLorentzCone d (s.x - μ⁻¹ • s.del) = s.x := by
      rw [← admmBlock2Z_def, hz, hzx]
    have hdual : ∀ w : SocIdx d → ℝ, w ∈ productLorentzCone d → 0 ≤ s.del ⬝ᵥ w := by
      intro w hw
      have hnonneg := projProductLorentzCone_sub_dotProduct_nonneg d (s.x - μ⁻¹ • s.del) hw
      rw [hproj] at hnonneg
      have hsub : s.x - (s.x - μ⁻¹ • s.del) = μ⁻¹ • s.del := by
        ext k; simp
      rw [hsub, smul_dotProduct, smul_eq_mul] at hnonneg
      have hpos : 0 < μ⁻¹ := inv_pos.mpr hμ
      nlinarith
    have hcomp : s.del ⬝ᵥ s.x = 0 := by
      have horth := projProductLorentzCone_dotProduct_self d (s.x - μ⁻¹ • s.del)
      rw [hproj] at horth
      have hsub : s.x - (s.x - μ⁻¹ • s.del) = μ⁻¹ • s.del := by
        ext k; simp
      rw [hsub, smul_dotProduct, smul_eq_mul] at horth
      exact (mul_eq_zero.mp horth).resolve_left (inv_ne_zero hμ.ne')
    have hstatX : c - V *ᵥ s.gam - s.del = 0 := by
      have hn := admmBlock1X_normal_eq V c hμ.ne' s.y s.z s.gam s.del
      rw [hx, hzx, ← hyVx] at hn
      simpa using hn
    have hstatY : Uᵀ *ᵥ s.lam + s.gam = 0 := by
      have hn := admmBlock2Y_normal_eq U V b hμ.ne' s.x s.lam s.gam
      rw [hy, hUy, ← hyVx] at hn
      simpa using hn
    exact ⟨hUy, hyVx, hzx, hxK, hstatX, hstatY, hdual, hcomp⟩
  · rintro ⟨hUy, hyVx, hzx, hxK, hstatX, hstatY, hdual, hcomp⟩
    have hx : admmBlock1X V c μ s.y s.z s.gam s.del = s.x := by
      have hn2 : c - V *ᵥ s.gam - s.del +
          μ • (s.x - s.z + V *ᵥ (Vᵀ *ᵥ s.x - s.y)) = 0 := by
        rw [hzx, ← hyVx]; simpa using hstatX
      have hlin : (1 + V * Vᵀ) *ᵥ s.x =
          V *ᵥ (s.y + μ⁻¹ • s.gam) + s.z + μ⁻¹ • s.del - μ⁻¹ • c := by
        ext j
        have hj := congrFun hn2 j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
        rw [mulVec_sub, Pi.sub_apply] at hj
        simp only [add_mulVec, one_mulVec, mulVec_add, mulVec_smul, Pi.add_apply,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [← mulVec_mulVec]
        have hcancel : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ.ne'
        linear_combination μ⁻¹ * hj -
          (s.x j - s.z j + (V *ᵥ Vᵀ *ᵥ s.x) j - (V *ᵥ s.y) j) * hcancel
      rw [admmBlock1X_def, ← hlin, mulVec_mulVec, uvFactorF_mul_one_add_mul_transpose,
        one_mulVec]
    have hy : admmBlock2Y U V b μ s.x s.lam s.gam = s.y := by
      have hn2 : Uᵀ *ᵥ s.lam + s.gam +
          μ • (Uᵀ *ᵥ (U *ᵥ s.y - b) + (s.y - Vᵀ *ᵥ s.x)) = 0 := by
        rw [hUy, ← hyVx]; simpa using hstatY
      have hlin : (1 + Uᵀ * U) *ᵥ s.y =
          Uᵀ *ᵥ (b - μ⁻¹ • s.lam) + Vᵀ *ᵥ s.x - μ⁻¹ • s.gam := by
        ext l
        have hl := congrFun hn2 l
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hl
        rw [mulVec_sub, Pi.sub_apply, Pi.sub_apply] at hl
        simp only [add_mulVec, one_mulVec, mulVec_sub, mulVec_smul, Pi.add_apply,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [← mulVec_mulVec]
        have hcancel : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ.ne'
        linear_combination μ⁻¹ * hl -
          ((Uᵀ *ᵥ U *ᵥ s.y) l - (Uᵀ *ᵥ b) l + s.y l - (Vᵀ *ᵥ s.x) l) * hcancel
      have hunit := (isUnit_iff_isUnit_det _).mp (isUnit_one_add_transpose_mul U)
      rw [admmBlock2Y_eq_admmBlock2YDirect, admmBlock2YDirect_def, ← hlin, mulVec_mulVec,
        nonsing_inv_mul _ hunit, one_mulVec]
    have hz : admmBlock2Z d μ s.x s.del = s.z := by
      rw [admmBlock2Z_def, hzx]
      symm
      refine unique_min_uvAugLagrangian_block2Z U V b c hμ s.x s.y hxK s.lam s.gam s.del ?_
      rw [uvAugLagrangian_def, uvAugLagrangian_def]
      set z' := admmBlock2Z d μ s.x s.del
      have hz'K : z' ∈ productLorentzCone d := admmBlock2Z_mem d μ s.x s.del
      have hdel_nonneg : 0 ≤ s.del ⬝ᵥ z' := hdual z' hz'K
      have hsq_nonneg : 0 ≤ (μ / 2) * ‖WithLp.toLp 2 (z' - s.x)‖ ^ 2 := by positivity
      have hdot_id : s.del ⬝ᵥ (z' - s.x) = s.del ⬝ᵥ z' - s.del ⬝ᵥ s.x := dotProduct_sub _ _ _
      have hlp0 : WithLp.toLp 2 (0 : SocIdx d → ℝ) = 0 := rfl
      simp only [sub_self, dotProduct_zero, hlp0, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, add_zero]
      linarith
    rw [hzx] at hx
    ext : 1 <;>
      simp [admmUVStep, hx, hy, hz, admmDualLam_def, admmDualGam_def, admmDualDel_def,
        hUy, ← hyVx, hzx]

/-- Any fixed point of Algorithm 1 yields a primal-feasible point `s.x` for eq. (1). -/
theorem admmUVStep_fixedPoint_isPrimalFeasible {m o ι : Type*} {d : ι → ℕ} [Fintype m]
    [DecidableEq m] [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι]
    {A : Matrix m (SocIdx d) ℝ} {U : Matrix m o ℝ} {V : Matrix (SocIdx d) o ℝ}
    (hA : A = U * Vᵀ) (b : m → ℝ) (c : SocIdx d → ℝ) {μ : ℝ} (hμ : 0 < μ)
    {s : AdmmUVState m o d} (hfp : admmUVStep U V b c μ s = s) :
    IsPrimalFeasible A b s.x := by
  rcases (admmUVStep_eq_self_iff_isAdmmUVKKTPoint U V b c hμ s).mp hfp with
    ⟨hUy, hyVx, _, hxK, _, _, _, _⟩
  refine ⟨?_, hxK⟩
  rw [hA, ← mulVec_mulVec, ← hyVx, hUy]

/-- At any fixed point of Algorithm 1, `Aᵀ *ᵥ s.lam + c = s.del` lies in the self-dual product
Lorentz cone `productLorentzCone d`. -/
theorem admmUVStep_fixedPoint_isDualFeasible {m o ι : Type*} {d : ι → ℕ} [Fintype m]
    [DecidableEq m] [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι]
    {A : Matrix m (SocIdx d) ℝ} {U : Matrix m o ℝ} {V : Matrix (SocIdx d) o ℝ}
    (hA : A = U * Vᵀ) (b : m → ℝ) (c : SocIdx d → ℝ) {μ : ℝ} (hμ : 0 < μ)
    {s : AdmmUVState m o d} (hfp : admmUVStep U V b c μ s = s) :
    Aᵀ *ᵥ s.lam + c ∈ productLorentzCone d := by
  rcases (admmUVStep_eq_self_iff_isAdmmUVKKTPoint U V b c hμ s).mp hfp with
    ⟨_, _, _, _, hstatX, hstatY, hdual, _⟩
  have hAt : Aᵀ *ᵥ s.lam + c = s.del := by
    have hV : V *ᵥ (Uᵀ *ᵥ s.lam + s.gam) = 0 := by rw [hstatY, mulVec_zero]
    rw [hA, transpose_mul, transpose_transpose, ← mulVec_mulVec]
    ext k
    have hk1 := congrFun hstatX k
    have hk2 := congrFun hV k
    simp only [mulVec_add, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hk1 hk2 ⊢
    linarith
  rw [hAt, ← productLorentzCone_dual_eq d]
  intro w hw
  rw [dotProduct_comm]
  exact hdual w hw

/-- **Weak duality at any fixed point of Algorithm 1**: for every primal feasible `x'`,
`-(b ⬝ᵥ s.lam) ≤ c ⬝ᵥ x'`. -/
theorem admmUVStep_fixedPoint_weak_duality {m o ι : Type*} {d : ι → ℕ} [Fintype m]
    [DecidableEq m] [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι]
    {A : Matrix m (SocIdx d) ℝ} {U : Matrix m o ℝ} {V : Matrix (SocIdx d) o ℝ}
    (hA : A = U * Vᵀ) (b : m → ℝ) (c : SocIdx d → ℝ) {μ : ℝ} (hμ : 0 < μ)
    {s : AdmmUVState m o d} (hfp : admmUVStep U V b c μ s = s) {x' : SocIdx d → ℝ}
    (hx' : IsPrimalFeasible A b x') :
    -(b ⬝ᵥ s.lam) ≤ c ⬝ᵥ x' := by
  have hdual := admmUVStep_fixedPoint_isDualFeasible hA b c hμ hfp
  have hnonneg := dotProduct_nonneg_of_mem_productLorentzCone hx'.2 hdual
  rw [dotProduct_add, dotProduct_transpose_mulVec, hx'.1, dotProduct_comm s.lam b,
    dotProduct_comm x' c] at hnonneg
  linarith

/-- **Zero duality gap at any fixed point of Algorithm 1**: `c ⬝ᵥ s.x + b ⬝ᵥ s.lam = 0`. -/
theorem admmUVStep_fixedPoint_duality_gap_zero {m o ι : Type*} {d : ι → ℕ} [Fintype m]
    [DecidableEq m] [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι]
    {A : Matrix m (SocIdx d) ℝ} {U : Matrix m o ℝ} {V : Matrix (SocIdx d) o ℝ}
    (hA : A = U * Vᵀ) (b : m → ℝ) (c : SocIdx d → ℝ) {μ : ℝ} (hμ : 0 < μ)
    {s : AdmmUVState m o d} (hfp : admmUVStep U V b c μ s = s) :
    c ⬝ᵥ s.x + b ⬝ᵥ s.lam = 0 := by
  rcases (admmUVStep_eq_self_iff_isAdmmUVKKTPoint U V b c hμ s).mp hfp with
    ⟨_, _, _, _, hstatX, hstatY, _, hcomp⟩
  have hfeas := admmUVStep_fixedPoint_isPrimalFeasible hA b c hμ hfp
  have hAt : Aᵀ *ᵥ s.lam + c = s.del := by
    have hV : V *ᵥ (Uᵀ *ᵥ s.lam + s.gam) = 0 := by rw [hstatY, mulVec_zero]
    rw [hA, transpose_mul, transpose_transpose, ← mulVec_mulVec]
    ext k
    have hk1 := congrFun hstatX k
    have hk2 := congrFun hV k
    simp only [mulVec_add, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hk1 hk2 ⊢
    linarith
  have hdot : (Aᵀ *ᵥ s.lam + c) ⬝ᵥ s.x = 0 := by
    rw [hAt, hcomp]
  rw [add_dotProduct, dotProduct_comm (Aᵀ *ᵥ s.lam) s.x, dotProduct_transpose_mulVec, hfeas.1,
    dotProduct_comm s.lam b] at hdot
  linarith

/-- **Global primal optimality of Algorithm 1 fixed points**: any fixed point `s` of Algorithm 1
with `μ > 0` yields a globally optimal solution `s.x` of the primal conic program eq. (1). -/
theorem admmUVStep_fixedPoint_isPrimalOptimal {m o ι : Type*} {d : ι → ℕ} [Fintype m]
    [DecidableEq m] [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι]
    {A : Matrix m (SocIdx d) ℝ} {U : Matrix m o ℝ} {V : Matrix (SocIdx d) o ℝ}
    (hA : A = U * Vᵀ) (b : m → ℝ) (c : SocIdx d → ℝ) {μ : ℝ} (hμ : 0 < μ)
    {s : AdmmUVState m o d} (hfp : admmUVStep U V b c μ s = s) :
    IsPrimalOptimal A b c s.x := by
  refine ⟨admmUVStep_fixedPoint_isPrimalFeasible hA b c hμ hfp, fun x' hx' ↦ ?_⟩
  have hgap := admmUVStep_fixedPoint_duality_gap_zero hA b c hμ hfp
  have hweak := admmUVStep_fixedPoint_weak_duality hA b c hμ hfp hx'
  linarith

/-- **Global UV-split optimality of Algorithm 1 fixed points**: any fixed point `s` of
Algorithm 1 with `μ > 0` yields a globally optimal triple `(s.x, s.y, s.z)` of eq. (10). -/
theorem admmUVStep_fixedPoint_isUVSplitOptimal {m o ι : Type*} {d : ι → ℕ} [Fintype m]
    [DecidableEq m] [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι]
    {A : Matrix m (SocIdx d) ℝ} {U : Matrix m o ℝ} {V : Matrix (SocIdx d) o ℝ}
    (hA : A = U * Vᵀ) (b : m → ℝ) (c : SocIdx d → ℝ) {μ : ℝ} (hμ : 0 < μ)
    {s : AdmmUVState m o d} (hfp : admmUVStep U V b c μ s = s) :
    IsUVSplitOptimal U V b c s.x s.y s.z := by
  rcases (admmUVStep_eq_self_iff_isAdmmUVKKTPoint U V b c hμ s).mp hfp with
    ⟨_, hyVx, hzx, _, _, _, _, _⟩
  exact (isUVSplitOptimal_iff_isPrimalOptimal hA b c s.x s.y s.z).mpr
    ⟨hyVx, hzx, admmUVStep_fixedPoint_isPrimalOptimal hA b c hμ hfp⟩

end FixedPointOptimality

/-! ### 3. Section V problem instance feasibility, stopping criteria, and Example 1 witness -/

section ExperimentsAndWitness

/-- Feasible right-hand side construction `b := A *ᵥ proj_K(xDot)` from Section V (line 711). -/
noncomputable def feasibleInstanceB {m ι : Type*} {d : ι → ℕ} [Fintype ι]
    (A : Matrix m (SocIdx d) ℝ) (xDot : SocIdx d → ℝ) : m → ℝ :=
  A *ᵥ projProductLorentzCone d xDot

/-- `projProductLorentzCone d xDot` is always primal feasible for `b = A *ᵥ proj_K(xDot)`. -/
theorem isPrimalFeasible_projProductLorentzCone {m ι : Type*} {d : ι → ℕ} [Fintype ι]
    (A : Matrix m (SocIdx d) ℝ) (xDot : SocIdx d → ℝ) :
    IsPrimalFeasible A (feasibleInstanceB A xDot) (projProductLorentzCone d xDot) :=
  ⟨rfl, projProductLorentzCone_mem d xDot⟩

/-- OSQP termination criteria from Section V-A1 (eq. (18), ). -/
def SatisfiesOSQPTermination {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (epsAbs epsRel : ℝ)
    (xRef : n → ℝ) (yRef : m → ℝ) (x : n → ℝ) (lam : m → ℝ) : Prop :=
  ‖WithLp.toLp ⊤ (A *ᵥ x - b)‖ <
      epsAbs + epsRel * max ‖WithLp.toLp ⊤ (A *ᵥ x)‖ ‖WithLp.toLp ⊤ b‖ ∧
    ‖WithLp.toLp ⊤ (Aᵀ *ᵥ lam + c)‖ <
      epsAbs + epsRel * max ‖WithLp.toLp ⊤ (Aᵀ *ᵥ lam)‖ ‖WithLp.toLp ⊤ c‖ ∧
    |c ⬝ᵥ x + b ⬝ᵥ lam| < |c ⬝ᵥ xRef + b ⬝ᵥ yRef|

/-- POGS termination criteria from Section V-A2 (eq. (19), ). -/
def SatisfiesPOGSTermination {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (xPOGS : n → ℝ) (lamPOGS : m → ℝ) (x : n → ℝ) (lam : m → ℝ) : Prop :=
  ‖WithLp.toLp 2 (A *ᵥ x - b)‖ < ‖WithLp.toLp 2 (A *ᵥ xPOGS - b)‖ ∧
    |c ⬝ᵥ x + b ⬝ᵥ lam| < |c ⬝ᵥ xPOGS + b ⬝ᵥ lamPOGS|

/-- SCS termination criteria from Section V-B1 (eq. (20)). -/
def SatisfiesSCSTermination {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (epsPrim epsDual epsGap : ℝ)
    (x : n → ℝ) (lam : m → ℝ) : Prop :=
  ‖WithLp.toLp 2 (A *ᵥ x - b)‖ ≤ epsPrim * (1 + ‖WithLp.toLp 2 b‖) ∧
    ‖WithLp.toLp 2 (Aᵀ *ᵥ lam + c)‖ ≤ epsDual * (1 + ‖WithLp.toLp 2 c‖) ∧
    c ⬝ᵥ x + b ⬝ᵥ lam ≤ epsGap * (1 + |c ⬝ᵥ x| + |b ⬝ᵥ lam|)

/-- Any fixed point of Algorithm 1 satisfies the POGS stopping criteria (eq. (19)) whenever the
competing POGS iterate has nonzero primal residual and nonzero duality gap. -/
theorem admmUVStep_fixedPoint_satisfiesPOGS {m o ι : Type*} {d : ι → ℕ} [Fintype m]
    [DecidableEq m] [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι]
    {A : Matrix m (SocIdx d) ℝ} {U : Matrix m o ℝ} {V : Matrix (SocIdx d) o ℝ}
    (hA : A = U * Vᵀ) (b : m → ℝ) (c : SocIdx d → ℝ) {μ : ℝ} (hμ : 0 < μ)
    {s : AdmmUVState m o d} (hfp : admmUVStep U V b c μ s = s) {xPOGS : SocIdx d → ℝ}
    {lamPOGS : m → ℝ} (hprim : A *ᵥ xPOGS ≠ b) (hgap : c ⬝ᵥ xPOGS + b ⬝ᵥ lamPOGS ≠ 0) :
    SatisfiesPOGSTermination A b c xPOGS lamPOGS s.x s.lam := by
  have hfeas := admmUVStep_fixedPoint_isPrimalFeasible hA b c hμ hfp
  have hzero_gap := admmUVStep_fixedPoint_duality_gap_zero hA b c hμ hfp
  refine ⟨?_, ?_⟩
  · have h0 : WithLp.toLp 2 (A *ᵥ s.x - b) = 0 := by
      rw [hfeas.1, sub_self]; rfl
    have hne : WithLp.toLp 2 (A *ᵥ xPOGS - b) ≠ 0 := by
      intro h
      exact hprim (sub_eq_zero.mp (congrArg WithLp.ofLp h))
    rw [h0, norm_zero]
    exact norm_pos_iff.mpr hne
  · rw [hzero_gap, abs_zero]
    exact abs_pos.mpr hgap

/-- Any fixed point of Algorithm 1 with `s.del = 0` satisfies the SCS stopping criteria
(eq. (20)) for all nonnegative tolerances. -/
theorem admmUVStep_fixedPoint_satisfiesSCS {m o ι : Type*} {d : ι → ℕ} [Fintype m]
    [DecidableEq m] [Fintype o] [DecidableEq o] [Fintype ι] [DecidableEq ι]
    {A : Matrix m (SocIdx d) ℝ} {U : Matrix m o ℝ} {V : Matrix (SocIdx d) o ℝ}
    (hA : A = U * Vᵀ) (b : m → ℝ) (c : SocIdx d → ℝ) {μ : ℝ} (hμ : 0 < μ)
    {s : AdmmUVState m o d} (hfp : admmUVStep U V b c μ s = s) (hdel0 : s.del = 0)
    {epsPrim epsDual epsGap : ℝ} (hprim : 0 ≤ epsPrim) (hdual : 0 ≤ epsDual) (hgap : 0 ≤ epsGap) :
    SatisfiesSCSTermination A b c epsPrim epsDual epsGap s.x s.lam := by
  have hfeas := admmUVStep_fixedPoint_isPrimalFeasible hA b c hμ hfp
  have hzero_gap := admmUVStep_fixedPoint_duality_gap_zero hA b c hμ hfp
  rcases (admmUVStep_eq_self_iff_isAdmmUVKKTPoint U V b c hμ s).mp hfp with
    ⟨_, _, _, _, hstatX, hstatY, _, _⟩
  have hAt : Aᵀ *ᵥ s.lam + c = 0 := by
    have hV : V *ᵥ (Uᵀ *ᵥ s.lam + s.gam) = 0 := by rw [hstatY, mulVec_zero]
    rw [hA, transpose_mul, transpose_transpose, ← mulVec_mulVec]
    ext k
    have hk1 := congrFun hstatX k
    have hk2 := congrFun hV k
    simp only [hdel0, mulVec_add, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, sub_zero] at hk1 hk2 ⊢
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have h0 : WithLp.toLp 2 (A *ᵥ s.x - b) = 0 := by rw [hfeas.1, sub_self]; rfl
    rw [h0, norm_zero]
    have : 0 ≤ 1 + ‖WithLp.toLp 2 b‖ := by positivity
    positivity
  · have h0 : WithLp.toLp 2 (Aᵀ *ᵥ s.lam + c) = 0 := by rw [hAt]; rfl
    rw [h0, norm_zero]
    have : 0 ≤ 1 + ‖WithLp.toLp 2 c‖ := by positivity
    positivity
  · rw [hzero_gap]
    have : 0 ≤ 1 + |c ⬝ᵥ s.x| + |b ⬝ᵥ s.lam| := by positivity
    positivity

/-- Cone tail dimensions `(1, 1, 0)` corresponding to the product Lorentz cone
`K_2 × K_2 × K_1` over `ℝ^5` for Example 1. -/
def example1ConeDims : Fin 3 → ℕ := ![1, 1, 0]

/-- Explicit coordinate equivalence between the three-block Lorentz index `SocIdx example1ConeDims`
and `Fin 5`. -/
def example1IdxEquiv : SocIdx example1ConeDims ≃ Fin 5 where
  toFun p :=
    match p with
    | ⟨0, 0⟩ => 0
    | ⟨0, 1⟩ => 1
    | ⟨1, 0⟩ => 2
    | ⟨1, 1⟩ => 3
    | ⟨2, 0⟩ => 4
  invFun j :=
    match j with
    | 0 => ⟨0, 0⟩
    | 1 => ⟨0, 1⟩
    | 2 => ⟨1, 0⟩
    | 3 => ⟨1, 1⟩
    | 4 => ⟨2, 0⟩
  left_inv p := by
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> rfl
  right_inv j := by
    fin_cases j <;> rfl

/-- **End-to-end concrete non-vacuity witness on Example 1**: instantiating Algorithm 1 on the
$3 \times 5$ matrix `example1A` with its UV decomposition `(example1U, example1V)` over the
three-block Lorentz cone `K_2 × K_2 × K_1` (`d = ![1, 1, 0]`), there exists a nontrivial KKT
fixed-point state `sStar` of `admmUVStep` with `sStar.x ≠ 0` and `sStar.lam ≠ 0` such that
`sStar.x` is globally primal optimal for eq. (1) and `(sStar.x, sStar.y, sStar.z)` is globally
optimal for the UV-split reformulation eq. (10). -/
theorem exists_example1_admmUV_optimal_fixedPoint :
    let U : Matrix (Fin 3) (Fin 8) ℝ := example1U
    let V : Matrix (SocIdx example1ConeDims) (Fin 8) ℝ :=
      example1V.submatrix example1IdxEquiv id
    let A : Matrix (Fin 3) (SocIdx example1ConeDims) ℝ :=
      example1A.submatrix id example1IdxEquiv
    let b : Fin 3 → ℝ := ![10, 5, 7]
    let c : SocIdx example1ConeDims → ℝ := fun p ↦
      (![3, 3, 4, 13, 8] : Fin 5 → ℝ) (example1IdxEquiv p)
    ∃ sStar : AdmmUVState (Fin 3) (Fin 8) example1ConeDims,
      sStar.x ≠ 0 ∧
      sStar.lam ≠ 0 ∧
      admmUVStep U V b c 1 sStar = sStar ∧
      IsPrimalOptimal A b c sStar.x ∧
      IsUVSplitOptimal U V b c sStar.x sStar.y sStar.z := by
  dsimp only
  set U : Matrix (Fin 3) (Fin 8) ℝ := example1U
  set V : Matrix (SocIdx example1ConeDims) (Fin 8) ℝ :=
    example1V.submatrix example1IdxEquiv id
  set A : Matrix (Fin 3) (SocIdx example1ConeDims) ℝ :=
    example1A.submatrix id example1IdxEquiv
  set b : Fin 3 → ℝ := ![10, 5, 7]
  set c : SocIdx example1ConeDims → ℝ := fun p ↦
    (![3, 3, 4, 13, 8] : Fin 5 → ℝ) (example1IdxEquiv p)
  have hA : A = U * Vᵀ := by
    ext i p
    have h0 := congrFun (congrFun example1A_eq_mul_transpose i) (example1IdxEquiv p)
    simpa [A, U, V, Matrix.mul_apply] using h0
  let x₀ : SocIdx example1ConeDims → ℝ := fun p ↦
    (![0, 0, 1, 1, 0] : Fin 5 → ℝ) (example1IdxEquiv p)
  let lam₀ : Fin 3 → ℝ := ![-1, 0, -1]
  let del₀ : SocIdx example1ConeDims → ℝ := fun _ ↦ 0
  let sStar : AdmmUVState (Fin 3) (Fin 8) example1ConeDims :=
    { x := x₀
      y := Vᵀ *ᵥ x₀
      z := x₀
      lam := lam₀
      gam := -(Uᵀ *ᵥ lam₀)
      del := del₀ }
  have hkkt : IsAdmmUVKKTPoint U V b c sStar := by
    refine ⟨?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · change U *ᵥ (Vᵀ *ᵥ x₀) = b
      rw [mulVec_mulVec, ← hA]
      ext i
      have hsum : (A *ᵥ x₀) i =
          ∑ j : Fin 5, example1A i j * (![0, 0, 1, 1, 0] : Fin 5 → ℝ) j := by
        simp only [A, x₀, mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
        exact Equiv.sum_comp example1IdxEquiv
          (fun j ↦ example1A i j * (![0, 0, 1, 1, 0] : Fin 5 → ℝ) j)
      rw [hsum]
      fin_cases i
      · simp [b, example1A_def, Fin.sum_univ_five]; norm_num
      · simp [b, example1A_def, Fin.sum_univ_five]
      · simp [b, example1A_def, Fin.sum_univ_five]
    · change x₀ ∈ productLorentzCone example1ConeDims
      intro i
      fin_cases i
      · have hb0 : socBlock example1ConeDims x₀ ⟨0, by decide⟩ = 0 := by
          ext j; fin_cases j
          · rfl
          · rfl
        rw [hb0]
        exact zero_mem_productLorentzCone example1ConeDims 0
      · have hhead : socBlock example1ConeDims x₀ ⟨1, by decide⟩ 0 = 1 := rfl
        rw [mem_lorentzCone_iff, hhead, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
          PiLp.norm_sq_eq_of_L2]
        have h0 : socTail (socBlock example1ConeDims x₀ 1) (0 : Fin 1) = 1 := rfl
        have htail : ∑ i : Fin (example1ConeDims ⟨1, by decide⟩),
            ‖socTail (socBlock example1ConeDims x₀ ⟨1, by decide⟩) i‖ ^ 2 = 1 := by
          change ∑ i : Fin 1, _ = 1
          simp [h0]
        rw [htail]
        norm_num
      · have hb2 : socBlock example1ConeDims x₀ ⟨2, by decide⟩ = 0 := by
          ext j; fin_cases j; rfl
        rw [hb2]
        exact zero_mem_productLorentzCone example1ConeDims 2
    · change c - V *ᵥ (-(Uᵀ *ᵥ lam₀)) - del₀ = 0
      have hVU : V *ᵥ (-(Uᵀ *ᵥ lam₀)) = -(Aᵀ *ᵥ lam₀) := by
        rw [mulVec_neg, mulVec_mulVec, ← transpose_transpose V, ← transpose_mul, ← hA]
      rw [hVU]
      ext p
      obtain ⟨q, rfl⟩ := example1IdxEquiv.symm.surjective p
      fin_cases q <;>
        simp [A, c, lam₀, del₀, example1A_def, mulVec, dotProduct, Fin.sum_univ_three] <;>
        norm_num
    · exact add_neg_cancel (Uᵀ *ᵥ lam₀)
    · intro w _
      change del₀ ⬝ᵥ w ≥ 0
      simp [del₀]
    · change del₀ ⬝ᵥ x₀ = 0
      simp [del₀]
  have hfp : admmUVStep U V b c 1 sStar = sStar :=
    (admmUVStep_eq_self_iff_isAdmmUVKKTPoint U V b c zero_lt_one sStar).mpr hkkt
  refine ⟨sStar, ?_, ?_, hfp,
    admmUVStep_fixedPoint_isPrimalOptimal hA b c zero_lt_one hfp,
    admmUVStep_fixedPoint_isUVSplitOptimal hA b c zero_lt_one hfp⟩
  · intro hx
    have h2 : sStar.x ⟨1, 0⟩ = 1 := rfl
    rw [hx] at h2
    simp at h2
  · intro hl
    have h0 : sStar.lam 0 = -1 := rfl
    rw [hl] at h0
    simp at h0

end ExperimentsAndWitness

end Papers.arxiv_2203_05027
