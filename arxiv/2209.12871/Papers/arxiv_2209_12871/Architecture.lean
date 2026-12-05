module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Patel, Deep Ray, Michael R. A.
   Abdelmalik, Thomas J. R. Hughes, Assad A. Oberai, "Variationally Mimetic Operator Networks",
   arXiv:2209.12871, https://arxiv.org/abs/2209.12871. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12871.VariationalDiscretization

/-!
# VarMiON Architecture, Data Sensing, Quadrature, and Training Loss

Formalization of Section 3 of Patel, Ray, Abdelmalik, Hughes, and Oberai,
*Variationally Mimetic Operator Networks* (`arXiv:2209.12871`): pointwise sensor sampling, the
data sensing operator, the linear-PDE `VarMiON` operator network architecture, square-integral
quadrature accuracy, and the per-sample and empirical training losses.

## Main declarations

* `sampleVec`, `dataSensingOp`, `norm_sampleVec_sq`, `sampleVec_basisComb`, and
  `norm_sampleVec_le_sqrt_mul`.
* `VarMiON`, `VarMiON.beta`, `VarMiON.betaTilde`, `VarMiON.trunkSpace`, `VarMiON.eval`,
  `VarMiON.evalSensed`, `VarMiON.eval_sub_eval_eq`, `VarMiON.evalSensed_sub_neg_f`,
  `VarMiON.sampleVec_eval_zero_bdry`, `VarMiON.memLp_eval`, and `VarMiON.memLp_evalSensed`.
* `IsSqQuadApprox`, `cq_nonneg_of_isSqQuadApprox`, `isSqQuadApprox_integral_le`, and
  `isSqQuadApprox_sum_le`.
* `sampleLoss`, `empiricalLoss`, `sampleLoss_nonneg`, `empiricalLoss_nonneg`, and
  `empiricalLoss_lt_of_forall_sampleLoss_lt`.

## Source correspondence

* Section 3 (Eqs. (3.1)–(3.7), Remark 3.1, and Eq. (4.13)): `sampleVec`, `dataSensingOp`,
  `norm_sampleVec_le_sqrt_mul`, `VarMiON`, `VarMiON.beta`, `VarMiON.betaTilde`,
  `VarMiON.trunkSpace`, `VarMiON.eval`, `VarMiON.evalSensed`, `IsSqQuadApprox`, `sampleLoss`,
  `empiricalLoss`.
-/

public section
noncomputable section
namespace Papers.arxiv_2209_12871

open MeasureTheory Matrix
open scoped BigOperators

local notation "Euc " n:max => EuclideanSpace ℝ (Fin n)

/-! ### Data sensing and sensor norm bounds -/

section SampleAndSensing
variable {d k k' : ℕ} (nodes xNodes : Fin k → Euc d) (xbNodes : Fin k' → Euc d)
  (f θ η g g₁ g₂ : Euc d → ℝ) (i : Fin k) (c : ℝ)

/-- Pointwise sensor evaluation vector `(g(x̂_1), ..., g(x̂_k))ᵀ` in `EuclideanSpace ℝ (Fin k)`. -/
def sampleVec (g : Euc d → ℝ) : Euc k := WithLp.toLp 2 (fun i ↦ g (nodes i))
theorem sampleVec_def : sampleVec nodes g = WithLp.toLp 2 (fun i ↦ g (nodes i)) := by rfl
@[simp, grind =] theorem sampleVec_apply : sampleVec nodes g i = g (nodes i) := by rfl
@[simp, grind =] theorem sampleVec_zero : sampleVec nodes 0 = 0 := by ext j; simp [sampleVec]
/-- Negation rule for `sampleVec` in the sampled function. -/
@[simp, grind =] theorem sampleVec_neg : sampleVec nodes (-g) = -sampleVec nodes g := by
  ext j; simp [sampleVec]
/-- Additivity of `sampleVec` in the sampled function. -/
theorem sampleVec_add : sampleVec nodes (g₁ + g₂) = sampleVec nodes g₁ + sampleVec nodes g₂ := by
  ext j; simp [sampleVec]
/-- Subtraction rule for `sampleVec` in the sampled function. -/
theorem sampleVec_sub : sampleVec nodes (g₁ - g₂) = sampleVec nodes g₁ - sampleVec nodes g₂ := by
  ext j; simp [sampleVec]
/-- Scalar homogeneity of `sampleVec` in the sampled function. -/
theorem sampleVec_smul : sampleVec nodes (c • g) = c • sampleVec nodes g := by
  ext j; simp [sampleVec]
/-- Squared Euclidean norm `‖sampleVec nodes g‖ ^ 2 = ∑ i, (g (nodes i)) ^ 2`. -/
theorem norm_sampleVec_sq : ‖sampleVec nodes g‖ ^ 2 = ∑ j : Fin k, (g (nodes j)) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp_rw [sampleVec_apply, Real.norm_eq_abs, sq_abs]
/-- Nodal evaluation of `basisComb Φ F` at `nodes` equals the collocation matrix-vector product. -/
theorem sampleVec_basisComb {q : ℕ} (Φ : Fin q → Euc d → ℝ) (F : Fin q → ℝ) :
    (sampleVec nodes (basisComb Φ F)).ofLp = (Matrix.of fun i j ↦ Φ j (nodes i)) *ᵥ F := by
  ext j; simp [sampleVec, mulVec, dotProduct, mul_comm]

/-- Data sensing operator `𝒫̂(f, θ, η) = (F̂, Θ̂, N̂)`. -/
def dataSensingOp (f θ η : Euc d → ℝ) : Euc k × Euc k × Euc k' :=
  (sampleVec xNodes f, sampleVec xNodes θ, sampleVec xbNodes η)
theorem dataSensingOp_def : dataSensingOp xNodes xbNodes f θ η =
    (sampleVec xNodes f, sampleVec xNodes θ, sampleVec xbNodes η) := by rfl
@[simp, grind =] theorem dataSensingOp_fst :
    (dataSensingOp xNodes xbNodes f θ η).1 = sampleVec xNodes f := by rfl
@[simp, grind =] theorem dataSensingOp_snd_fst :
    (dataSensingOp xNodes xbNodes f θ η).2.1 = sampleVec xNodes θ := by rfl
@[simp, grind =] theorem dataSensingOp_snd_snd :
    (dataSensingOp xNodes xbNodes f θ η).2.2 = sampleVec xbNodes η := by rfl
end SampleAndSensing

/-- Pointwise bound `|g (nodes i)| ≤ C` implies `‖sampleVec nodes g‖ ≤ √k * C`. -/
theorem norm_sampleVec_le_sqrt_mul {d k : ℕ} {nodes : Fin k → Euc d} {g : Euc d → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hg : ∀ i, |g (nodes i)| ≤ C) : ‖sampleVec nodes g‖ ≤ Real.sqrt (k : ℝ) * C := by
  have hsq : ‖sampleVec nodes g‖ ^ 2 ≤ (k : ℝ) * C ^ 2 := by
    rw [norm_sampleVec_sq]
    exact (Finset.sum_le_sum (g := fun _ ↦ C ^ 2) fun i _ ↦ by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg i) 2).trans_eq (by simp)
  rw [← Real.sqrt_sq (norm_nonneg (sampleVec nodes g)),
    ← Real.sqrt_sq hC, ← Real.sqrt_mul (Nat.cast_nonneg k)]
  exact Real.sqrt_le_sqrt hsq

/-! ### Linear-PDE VarMiON architecture -/

/-- Variationally Mimetic Operator Network (`VarMiON`) architecture for linear elliptic PDEs. -/
@[ext]
structure VarMiON (d k k' p : ℕ) where
  /-- Nonlinear material-parameter branch `D : ℝ^k → ℝ^{p × p}`. -/
  branchD : Euc k → Matrix (Fin p) (Fin p) ℝ
  /-- Learnable linear forcing-branch matrix `A ∈ ℝ^{p × k}`. -/
  branchA : Matrix (Fin p) (Fin k) ℝ
  /-- Learnable linear boundary-branch matrix `Ã ∈ ℝ^{p × k'}`. -/
  branchAtilde : Matrix (Fin p) (Fin k') ℝ
  /-- Nonlinear trunk basis functions `τ_1, ..., τ_p : ℝ^d → ℝ`. -/
  trunk : Fin p → Euc d → ℝ

namespace VarMiON
section Defs
variable {d k k' p : ℕ} (M : VarMiON d k k' p) (Fhat Thhat Fhat' Thhat' : Euc k)
  (Nhat Nhat' : Euc k') (xNodes : Fin k → Euc d) (xbNodes : Fin k' → Euc d)
  (f θ η : Euc d → ℝ) (x : Euc d) (i : Fin p)

/-- Interior branch latent vector `β(F̂, Θ̂) = D(Θ̂) A F̂` in `EuclideanSpace ℝ (Fin p)`. -/
def beta (Fhat Thhat : Euc k) : Euc p :=
  WithLp.toLp 2 ((M.branchD Thhat * M.branchA) *ᵥ Fhat.ofLp)
theorem beta_def :
    M.beta Fhat Thhat = WithLp.toLp 2 ((M.branchD Thhat * M.branchA) *ᵥ Fhat.ofLp) := by rfl
theorem beta_ofLp : (M.beta Fhat Thhat).ofLp = (M.branchD Thhat * M.branchA) *ᵥ Fhat.ofLp := by rfl
@[simp, grind =] theorem beta_apply :
    M.beta Fhat Thhat i = ((M.branchD Thhat * M.branchA) *ᵥ Fhat.ofLp) i := by rfl
@[simp, grind =] theorem beta_zero_left : M.beta 0 Thhat = 0 := by ext j; simp [beta]
/-- Negation rule for `VarMiON.beta` in the forcing input. -/
@[simp, grind =] theorem beta_neg_left : M.beta (-Fhat) Thhat = -M.beta Fhat Thhat := by
  ext j; simp [beta, Matrix.mulVec_neg]
/-- Telescoping perturbation identity for `VarMiON.beta`. -/
theorem beta_sub_beta_ofLp : (M.beta Fhat Thhat - M.beta Fhat' Thhat').ofLp =
    ((M.branchD Thhat - M.branchD Thhat') * M.branchA) *ᵥ Fhat.ofLp +
      (M.branchD Thhat' * M.branchA) *ᵥ (Fhat - Fhat').ofLp := by
  rw [WithLp.ofLp_sub, beta_ofLp, beta_ofLp, WithLp.ofLp_sub,
    Matrix.sub_mul, Matrix.sub_mulVec, mulVec_sub]; abel

/-- Boundary branch latent vector `β̃(N̂, Θ̂) = D(Θ̂) Ã N̂` in `EuclideanSpace ℝ (Fin p)`. -/
def betaTilde (Nhat : Euc k') (Thhat : Euc k) : Euc p :=
  WithLp.toLp 2 ((M.branchD Thhat * M.branchAtilde) *ᵥ Nhat.ofLp)
theorem betaTilde_def :
    M.betaTilde Nhat Thhat = WithLp.toLp 2 ((M.branchD Thhat * M.branchAtilde) *ᵥ Nhat.ofLp) := by
  rfl
theorem betaTilde_ofLp :
    (M.betaTilde Nhat Thhat).ofLp = (M.branchD Thhat * M.branchAtilde) *ᵥ Nhat.ofLp := by rfl
@[simp, grind =] theorem betaTilde_apply :
    M.betaTilde Nhat Thhat i = ((M.branchD Thhat * M.branchAtilde) *ᵥ Nhat.ofLp) i := by rfl
@[simp, grind =] theorem betaTilde_zero_left : M.betaTilde 0 Thhat = 0 := by ext j; simp [betaTilde]
/-- Negation rule for `VarMiON.betaTilde` in the boundary input. -/
@[simp, grind =] theorem betaTilde_neg_left :
    M.betaTilde (-Nhat) Thhat = -M.betaTilde Nhat Thhat := by
  ext j; simp [betaTilde, Matrix.mulVec_neg]
/-- Telescoping perturbation identity for `VarMiON.betaTilde`. -/
theorem betaTilde_sub_betaTilde_ofLp : (M.betaTilde Nhat Thhat - M.betaTilde Nhat' Thhat').ofLp =
    ((M.branchD Thhat - M.branchD Thhat') * M.branchAtilde) *ᵥ Nhat.ofLp +
      (M.branchD Thhat' * M.branchAtilde) *ᵥ (Nhat - Nhat').ofLp := by
  rw [WithLp.ofLp_sub, betaTilde_ofLp, betaTilde_ofLp, WithLp.ofLp_sub,
    Matrix.sub_mul, Matrix.sub_mulVec, mulVec_sub]; abel

/-- Function space `𝒱^τ = span_ℝ {τ_1, ..., τ_p}` spanned by the trained trunk functions. -/
def trunkSpace : Submodule ℝ (Euc d → ℝ) := discreteSpace M.trunk
theorem trunkSpace_def : M.trunkSpace = Submodule.span ℝ (Set.range M.trunk) :=
  discreteSpace_def M.trunk

/-- VarMiON operator evaluation `𝒮̂(F̂, Θ̂, N̂)(x) = (β(F̂, Θ̂) + β̃(N̂, Θ̂))ᵀ τ(x)`. -/
def eval (Fhat Thhat : Euc k) (Nhat : Euc k') (x : Euc d) : ℝ :=
  basisComb M.trunk ((M.beta Fhat Thhat + M.betaTilde Nhat Thhat).ofLp) x
theorem eval_def : M.eval Fhat Thhat Nhat =
    basisComb M.trunk ((M.beta Fhat Thhat + M.betaTilde Nhat Thhat).ofLp) := by rfl
@[simp, grind =] theorem eval_apply : M.eval Fhat Thhat Nhat x =
    basisComb M.trunk ((M.beta Fhat Thhat + M.betaTilde Nhat Thhat).ofLp) x := by rfl
@[simp, grind =] theorem eval_zero_bdry :
    M.eval Fhat Thhat 0 = basisComb M.trunk (M.beta Fhat Thhat).ofLp := by ext y; simp [eval]
@[simp, grind =] theorem eval_zero_forcing :
    M.eval 0 Thhat Nhat = basisComb M.trunk (M.betaTilde Nhat Thhat).ofLp := by ext y; simp [eval]
@[grind =] theorem eval_zero_zero : M.eval 0 Thhat 0 = 0 := by simp
/-- Every output function of `VarMiON.eval` lies in `M.trunkSpace`. -/
theorem eval_mem_trunkSpace : M.eval Fhat Thhat Nhat ∈ M.trunkSpace :=
  basisComb_mem_discreteSpace M.trunk _
/-- Difference decomposition for `VarMiON.eval`. -/
theorem eval_sub_eval_eq : M.eval Fhat Thhat Nhat - M.eval Fhat' Thhat' Nhat' =
    basisComb M.trunk (M.beta Fhat Thhat - M.beta Fhat' Thhat').ofLp +
      basisComb M.trunk (M.betaTilde Nhat Thhat - M.betaTilde Nhat' Thhat').ofLp := by
  ext y; simp only [Pi.sub_apply, Pi.add_apply, eval_apply, WithLp.ofLp_add, WithLp.ofLp_sub,
    basisComb_add, basisComb_sub]; ring
/-- Nodal values of `M.eval Fhat Thhat 0` at `outNodes` equal `T * D(Θ̂) * A * F̂`. -/
theorem sampleVec_eval_zero_bdry {q : ℕ} (outNodes : Fin q → Euc d) :
    (sampleVec outNodes (M.eval Fhat Thhat 0)).ofLp =
      (Matrix.of fun i j ↦ M.trunk j (outNodes i)) *ᵥ
        ((M.branchD Thhat * M.branchA) *ᵥ Fhat.ofLp) := by
  rw [eval_zero_bdry, sampleVec_basisComb, beta_ofLp]

/-- End-to-end sensed VarMiON operator `(𝒮̂ ∘ 𝒫̂)(f, θ, η)`. -/
def evalSensed (xNodes : Fin k → Euc d) (xbNodes : Fin k' → Euc d) (f θ η : Euc d → ℝ) :
    Euc d → ℝ := M.eval (sampleVec xNodes f) (sampleVec xNodes θ) (sampleVec xbNodes η)
theorem evalSensed_def : M.evalSensed xNodes xbNodes f θ η =
    M.eval (sampleVec xNodes f) (sampleVec xNodes θ) (sampleVec xbNodes η) := by rfl
@[simp, grind =] theorem evalSensed_apply : M.evalSensed xNodes xbNodes f θ η x =
    M.eval (sampleVec xNodes f) (sampleVec xNodes θ) (sampleVec xbNodes η) x := by rfl
/-- Odd-part identity in the forcing input: subtracting `M.evalSensed` at `±f` cancels the
boundary branch and leaves twice the zero-boundary VarMiON output. -/
theorem evalSensed_sub_neg_f :
    M.evalSensed xNodes xbNodes f θ η - M.evalSensed xNodes xbNodes (-f) θ η =
      (2 : ℝ) • M.eval (sampleVec xNodes f) (sampleVec xNodes θ) 0 := by
  ext y
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, evalSensed_apply, sampleVec_neg,
    eval_apply, eval_zero_bdry, beta_neg_left, WithLp.ofLp_add, WithLp.ofLp_neg,
    basisComb_apply, Pi.add_apply, Pi.neg_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring
end Defs

/-- Membership of `M.eval Fhat Thhat Nhat` in `L²(Ω)` when all trunk functions belong to `L²(Ω)`. -/
theorem memLp_eval {d k k' p : ℕ} {Ω : Set (Euc d)} (M : VarMiON d k k' p)
    (hτ : ∀ i, MemLp (M.trunk i) 2 (volume.restrict Ω)) (Fhat Thhat : Euc k) (Nhat : Euc k') :
    MemLp (M.eval Fhat Thhat Nhat) 2 (volume.restrict Ω) := memLp_basisComb hτ _
/-- Membership of `M.evalSensed` in `L²(Ω)` when all trunk functions belong to `L²(Ω)`. -/
theorem memLp_evalSensed {d k k' p : ℕ} {Ω : Set (Euc d)} (M : VarMiON d k k' p)
    (hτ : ∀ i, MemLp (M.trunk i) 2 (volume.restrict Ω)) (xNodes : Fin k → Euc d)
    (xbNodes : Fin k' → Euc d) (f θ η : Euc d → ℝ) :
    MemLp (M.evalSensed xNodes xbNodes f θ η) 2 (volume.restrict Ω) := M.memLp_eval hτ _ _ _
end VarMiON

/-! ### Square-integral quadrature and empirical training loss -/

section Quadrature
variable {d m : ℕ} (S : Set (Euc d)) (μ : Measure (Euc d)) (nodes : Fin m → Euc d)
  (weights : Fin m → ℝ) (rate : ℝ) (CQ : (Euc d → ℝ) → ℝ) (g : Euc d → ℝ)

/-- Square-integral quadrature accuracy bound. -/
def IsSqQuadApprox : Prop :=
  |∑ l : Fin m, weights l * (g (nodes l)) ^ 2 - ∫ x in S, (g x) ^ 2 ∂μ| ≤ CQ g / (m : ℝ) ^ rate
theorem isSqQuadApprox_def : IsSqQuadApprox S μ nodes weights rate CQ g =
    (|∑ l : Fin m, weights l * (g (nodes l)) ^ 2 - ∫ x in S, (g x) ^ 2 ∂μ| ≤
      CQ g / (m : ℝ) ^ rate) := by rfl
@[simp, grind =] theorem isSqQuadApprox_iff : IsSqQuadApprox S μ nodes weights rate CQ g ↔
    |∑ l : Fin m, weights l * (g (nodes l)) ^ 2 - ∫ x in S, (g x) ^ 2 ∂μ| ≤
      CQ g / (m : ℝ) ^ rate := by rfl
end Quadrature

section QuadratureLemmas
variable {d m : ℕ} {S : Set (Euc d)} {μ : Measure (Euc d)} {nodes : Fin m → Euc d}
  {weights : Fin m → ℝ} {rate : ℝ} {CQ : (Euc d → ℝ) → ℝ} {g : Euc d → ℝ}

/-- For `[NeZero m]`, any quadrature constant satisfying `IsSqQuadApprox` is nonnegative. -/
theorem cq_nonneg_of_isSqQuadApprox [NeZero m] (hq : IsSqQuadApprox S μ nodes weights rate CQ g) :
    0 ≤ CQ g := by
  have hm_pos : 0 < (m : ℝ) ^ rate := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos m)) rate
  exact ((div_nonneg_iff.mp ((abs_nonneg _).trans hq)).resolve_right
    fun ⟨_, hle⟩ ↦ (not_lt_of_ge hle) hm_pos).1
/-- Upper bound on the square integral from the quadrature sum and error term. -/
theorem isSqQuadApprox_integral_le (hq : IsSqQuadApprox S μ nodes weights rate CQ g) :
    ∫ x in S, (g x) ^ 2 ∂μ ≤
      ∑ l : Fin m, weights l * (g (nodes l)) ^ 2 + CQ g / (m : ℝ) ^ rate := by
  linarith [(abs_sub_le_iff.mp hq).2]
/-- Upper bound on the quadrature sum from the square integral and error term. -/
theorem isSqQuadApprox_sum_le (hq : IsSqQuadApprox S μ nodes weights rate CQ g) :
    ∑ l : Fin m, weights l * (g (nodes l)) ^ 2 ≤
      ∫ x in S, (g x) ^ 2 ∂μ + CQ g / (m : ℝ) ^ rate := by
  linarith [(abs_sub_le_iff.mp hq).1]
end QuadratureLemmas

section Loss
variable {d L J : ℕ} (outNodes : Fin L → Euc d) (outWeights : Fin L → ℝ)

/-- Per-sample weighted squared training loss `Π_j`. -/
def sampleLoss (uh uhat : Euc d → ℝ) : ℝ :=
  ∑ l : Fin L, outWeights l * (uh (outNodes l) - uhat (outNodes l)) ^ 2
theorem sampleLoss_def (uh uhat : Euc d → ℝ) : sampleLoss outNodes outWeights uh uhat =
    ∑ l : Fin L, outWeights l * (uh (outNodes l) - uhat (outNodes l)) ^ 2 := by rfl
@[simp, grind =] theorem sampleLoss_self (uh : Euc d → ℝ) :
    sampleLoss outNodes outWeights uh uh = 0 := by simp [sampleLoss]
/-- Identification of `sampleLoss` with the quadrature sum of `(uh - uhat) ^ 2`. -/
theorem sampleLoss_eq_sum_sub_sq (uh uhat : Euc d → ℝ) : sampleLoss outNodes outWeights uh uhat =
    ∑ l : Fin L, outWeights l * ((uh - uhat) (outNodes l)) ^ 2 := by rfl

/-- Empirical training loss `Π = (1 / J) * ∑ j, sampleLoss outNodes outWeights (uh j) (uhat j)`. -/
def empiricalLoss (uh uhat : Fin J → Euc d → ℝ) : ℝ :=
  (1 / (J : ℝ)) * ∑ j : Fin J, sampleLoss outNodes outWeights (uh j) (uhat j)
theorem empiricalLoss_def (uh uhat : Fin J → Euc d → ℝ) :
    empiricalLoss outNodes outWeights uh uhat =
      (1 / (J : ℝ)) * ∑ j : Fin J, sampleLoss outNodes outWeights (uh j) (uhat j) := by rfl
@[simp, grind =] theorem empiricalLoss_self (uh : Fin J → Euc d → ℝ) :
    empiricalLoss outNodes outWeights uh uh = 0 := by simp [empiricalLoss]
end Loss

section LossBounds
variable {d L J : ℕ} {outNodes : Fin L → Euc d} {outWeights : Fin L → ℝ}

/-- Nonnegativity of `sampleLoss` when all quadrature weights are nonnegative. -/
theorem sampleLoss_nonneg (hw : ∀ l, 0 ≤ outWeights l) (uh uhat : Euc d → ℝ) :
    0 ≤ sampleLoss outNodes outWeights uh uhat :=
  Finset.sum_nonneg fun l _ ↦ mul_nonneg (hw l) (sq_nonneg _)
/-- Nonnegativity of `empiricalLoss` when all quadrature weights are nonnegative. -/
theorem empiricalLoss_nonneg (hw : ∀ l, 0 ≤ outWeights l) (uh uhat : Fin J → Euc d → ℝ) :
    0 ≤ empiricalLoss outNodes outWeights uh uhat :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ sampleLoss_nonneg hw (uh j) (uhat j))
/-- For `[NeZero J]`, per-sample losses strictly below `εt` imply `empiricalLoss < εt`. -/
theorem empiricalLoss_lt_of_forall_sampleLoss_lt [NeZero J] {uh uhat : Fin J → Euc d → ℝ} {εt : ℝ}
    (h : ∀ j, sampleLoss outNodes outWeights (uh j) (uhat j) < εt) :
    empiricalLoss outNodes outWeights uh uhat < εt := by
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr (NeZero.pos J)
  have hsum : ∑ j : Fin J, sampleLoss outNodes outWeights (uh j) (uhat j) < ∑ _j : Fin J, εt :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ h j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [empiricalLoss, one_div, inv_mul_lt_iff₀ hJ_pos]; exact hsum
end LossBounds

end Papers.arxiv_2209_12871
end
