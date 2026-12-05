module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Anilkumar Parsi, Diyou Liu, Andrea Iannelli, Roy S. Smith,
  "Dual adaptive MPC using an exact set-membership reformulation",
  arXiv:2211.16300 (v1), https://arxiv.org/abs/2211.16300.
Original paper copyright (c) 2022 the author(s), licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2211_16300.HomotheticTube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MPC Stage Cost, Terminal Cost, and HT/FT Cost Reformulations

This module formalizes Section 4.3 (MPC cost function, Equations (37)–(39)) of Anilkumar Parsi,
Diyou Liu, Andrea Iannelli, and Roy S. Smith, *"Dual adaptive MPC using an exact set-membership
reformulation"* (`arXiv:2211.16300v1`), together with boundedness and compactness `BddAbove`
lemmas for supremum stage-cost evaluation.

## Main declarations

* `Papers.arxiv_2211_16300.mpcStageCostIntegrand`,
  `Papers.arxiv_2211_16300.convexOn_mpcStageCostIntegrand`,
  `Papers.arxiv_2211_16300.continuous_mpcStageCostIntegrand`: stage cost integrand
  $\|Q(x - r_{k+l})\|_\infty + \|R(u_{l|k}(x) - \bar{u}_{l|k})\|_\infty$, nonnegativity,
  convexity on `Set.univ`, and continuity.
* `Papers.arxiv_2211_16300.mpcStageCost`,
  `Papers.arxiv_2211_16300.terminalScalingBeta`,
  `Papers.arxiv_2211_16300.mpcTerminalCost`: supremum stage cost
  $J_{\mathcal{S}}(\hat{\mathbb{X}}_{l|k}, v_{l|k})$, terminal scaling factor
  $\beta(j) = \frac{1 - \lambda_c^{T - j}}{1 - \lambda_c}$, and terminal cost
  $J_{\mathcal{T}}(\hat{\mathbb{X}}_{N|k}, k)$ (Equation (37), `eq:CostFunction`).
* `Papers.arxiv_2211_16300.htVertexStageCost`,
  `Papers.arxiv_2211_16300.mpcStageCost_convexHull_eq_htVertexStageCost`,
  `Papers.arxiv_2211_16300.mpcStageCost_homotheticPolyhedralSet_eq_htVertexStageCost`:
  homothetic vertex stage cost $J_{\mathcal{S}}^H(\hat{\mathbb{X}}_{l|k}^H, v_{l|k})$ and its
  exact equivalence with `mpcStageCost` on convex hulls and homothetic polyhedral tubes
  (Section 4.3.1, Equation (38), `eq:CostFunction_HT`).
* `Papers.arxiv_2211_16300.ftSeparatedStageCost`,
  `Papers.arxiv_2211_16300.mpcStageCost_le_ftSeparatedStageCost`: separated flexible-tube
  stage cost $J_{\mathcal{S}}^F(\hat{\mathbb{X}}_{l|k}^F, v_{l|k})$ and its upper-bounding
  property over `mpcStageCost` (Section 4.3.2, Equation (39), `eq:CostFunction_FT`).
* `Papers.arxiv_2211_16300.bddAbove_vecInfNorm_mulVec_sub_of_isBounded`,
  `Papers.arxiv_2211_16300.bddAbove_vecInfNorm_Q_of_isBounded`,
  `Papers.arxiv_2211_16300.bddAbove_vecInfNorm_R_of_isBounded`,
  `Papers.arxiv_2211_16300.bddAbove_mpcStageCost_of_isBounded`,
  `Papers.arxiv_2211_16300.bddAbove_mpcStageCost_of_isCompact`: boundedness and compactness
  `BddAbove` helpers for stage-cost suprema.

## Source correspondence

* Section 4.3, `eq:CostFunction` (Equation (37)):
  `mpcStageCostIntegrand`, `mpcStageCost`, `terminalScalingBeta`, `mpcTerminalCost`.
* Section 4.3.1, `eq:CostFunction_HT` (Equation (38)):
  `htVertexStageCost`, `mpcStageCostIntegrand_le_htVertexStageCost_of_mem_convexHull`,
  `mpcStageCost_convexHull_eq_htVertexStageCost`,
  `mpcStageCost_homotheticPolyhedralSet_eq_htVertexStageCost`.
* Section 4.3.2, `eq:CostFunction_FT` (Equation (39)):
  `ftSeparatedStageCost`, `mpcStageCost_le_ftSeparatedStageCost`.

## Formalization notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2211_16300

/-! ### Continuity and Boundedness Helpers -/

private lemma continuous_mulVec_fn {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ) :
    Continuous (fun x : Fin c → ℝ ↦ M *ᵥ x) := by
  refine continuous_pi fun i ↦ ?_
  let ℓ : (Fin c → ℝ) →L[ℝ] ℝ := ∑ j : Fin c, M i j • ContinuousLinearMap.proj j
  have hℓ : (fun x : Fin c → ℝ ↦ (M *ᵥ x) i) = ℓ := by
    ext x
    simp [ℓ, Matrix.mulVec, dotProduct]
  exact hℓ ▸ ℓ.continuous

private lemma bddAbove_image_of_continuous_of_isBounded {n : ℕ}
    {g : (Fin n → ℝ) → ℝ} (hg : Continuous g)
    {X : Set (Fin n → ℝ)} (hX : Bornology.IsBounded X) :
    BddAbove (g '' X) := by
  have hK : IsCompact (closure X) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hX.closure
  have hbdd : BddAbove (g '' closure X) := hK.bddAbove_image hg.continuousOn
  exact hbdd.mono (Set.image_mono subset_closure)

/-- Whenever `X ⊆ ℝ^n` is metrically bounded, the image of `X` under the affine $\ell_\infty$
norm map `x ↦ ‖M (L x + a) + b‖_∞` is bounded above. -/
theorem bddAbove_vecInfNorm_mulVec_sub_of_isBounded {d₁ d₂ n : ℕ}
    (M : Matrix (Fin d₁) (Fin d₂) ℝ) (L : Matrix (Fin d₂) (Fin n) ℝ)
    (a : Fin d₂ → ℝ) (b : Fin d₁ → ℝ)
    {X : Set (Fin n → ℝ)} (hX : Bornology.IsBounded X) :
    BddAbove ((fun x ↦ vecInfNorm (M *ᵥ (L *ᵥ x + a) + b)) '' X) := by
  have hcont : Continuous (fun x : Fin n → ℝ ↦ vecInfNorm (M *ᵥ (L *ᵥ x + a) + b)) :=
    continuous_vecInfNorm.comp
      (((continuous_mulVec_fn M).comp
        ((continuous_mulVec_fn L).add continuous_const)).add continuous_const)
  exact bddAbove_image_of_continuous_of_isBounded hcont hX

/-- Whenever `X ⊆ ℝ^n` is metrically bounded, the state-error stage-cost term
`x ↦ ‖Q (x - r_l)‖_∞` is bounded above on `X`. -/
theorem bddAbove_vecInfNorm_Q_of_isBounded {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (r_l : Fin n → ℝ) {X : Set (Fin n → ℝ)} (hX : Bornology.IsBounded X) :
    BddAbove ((fun x ↦ vecInfNorm (Q *ᵥ (x - r_l))) '' X) := by
  have hcont : Continuous (fun x : Fin n → ℝ ↦ vecInfNorm (Q *ᵥ (x - r_l))) :=
    continuous_vecInfNorm.comp ((continuous_mulVec_fn Q).comp (continuous_id.sub continuous_const))
  exact bddAbove_image_of_continuous_of_isBounded hcont hX

/-- Whenever `X ⊆ ℝ^n` is metrically bounded, the input-error stage-cost term
`x ↦ ‖R (u_{l|k}(x) - u_bar_l)‖_∞` is bounded above on `X`. -/
theorem bddAbove_vecInfNorm_R_of_isBounded {n m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (r_l : Fin n → ℝ) (u_bar_l v_l : Fin m → ℝ)
    {X : Set (Fin n → ℝ)} (hX : Bornology.IsBounded X) :
    BddAbove
      ((fun x ↦ vecInfNorm (R *ᵥ (tubeControlLaw K r_l v_l x - u_bar_l))) '' X) := by
  have hfn :
      (fun x : Fin n → ℝ ↦ vecInfNorm (R *ᵥ (tubeControlLaw K r_l v_l x - u_bar_l))) =
        fun x ↦ vecInfNorm (R *ᵥ (K *ᵥ (x - r_l) + v_l - u_bar_l)) := by
    ext x
    rw [tubeControlLaw_def]
  rw [hfn]
  have hcont :
      Continuous (fun x : Fin n → ℝ ↦ vecInfNorm (R *ᵥ (K *ᵥ (x - r_l) + v_l - u_bar_l))) :=
    continuous_vecInfNorm.comp ((continuous_mulVec_fn R).comp
      ((((continuous_mulVec_fn K).comp
        (continuous_id.sub continuous_const)).add continuous_const).sub continuous_const))
  exact bddAbove_image_of_continuous_of_isBounded hcont hX

/-! ### Section 4.3: MPC Stage Cost and Terminal Cost (Equation (37)) -/

/-- Stage tracking cost integrand
$\|Q(x - r_{k+l})\|_\infty + \|R(u_{l|k}(x) - \bar{u}_{l|k})\|_\infty$ under the tube feedback
policy $u_{l|k}(x) = K(x - r_{k+l}) + v_{l|k}$ (integrand of Equation (37), `eq:CostFunction`). -/
def mpcStageCostIntegrand {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (u_bar_l v_l : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  vecInfNorm (Q *ᵥ (x - r_l)) +
    vecInfNorm (R *ᵥ (tubeControlLaw K r_l v_l x - u_bar_l))

/-- Definitional unfolding of `mpcStageCostIntegrand`. -/
theorem mpcStageCostIntegrand_def {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (u_bar_l v_l : Fin m → ℝ) (x : Fin n → ℝ) :
    mpcStageCostIntegrand Q R K r_l u_bar_l v_l x =
      vecInfNorm (Q *ᵥ (x - r_l)) +
        vecInfNorm (R *ᵥ (tubeControlLaw K r_l v_l x - u_bar_l)) := by
  rfl

/-- `mpcStageCostIntegrand` coincides with `trackingStageCost` evaluated at the tube feedback
input $u_{l|k}(x)$ and setpoint $\bar{u}_{l|k}$. -/
theorem mpcStageCostIntegrand_eq_trackingStageCost {n m : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (r_l : Fin n → ℝ) (u_bar_l v_l : Fin m → ℝ)
    (x : Fin n → ℝ) :
    mpcStageCostIntegrand Q R K r_l u_bar_l v_l x =
      trackingStageCost Q R x r_l (tubeControlLaw K r_l v_l x) u_bar_l := by
  rw [mpcStageCostIntegrand_def, trackingStageCost_def]

/-- The stage cost integrand `mpcStageCostIntegrand` is everywhere nonnegative. -/
theorem mpcStageCostIntegrand_nonneg {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (u_bar_l v_l : Fin m → ℝ) (x : Fin n → ℝ) :
    0 ≤ mpcStageCostIntegrand Q R K r_l u_bar_l v_l x :=
  add_nonneg (vecInfNorm_nonneg _) (vecInfNorm_nonneg _)

/-- The stage cost integrand `mpcStageCostIntegrand` is convex over `ℝ` on `Set.univ`. -/
theorem convexOn_mpcStageCostIntegrand {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (u_bar_l v_l : Fin m → ℝ) :
    ConvexOn ℝ Set.univ (mpcStageCostIntegrand Q R K r_l u_bar_l v_l) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsub_x : a • x + b • y - r_l = a • (x - r_l) + b • (y - r_l) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      a * x i + b * y i - r_l i = a * x i + b * y i - (a + b) * r_l i := by rw [hab, one_mul]
      _ = a * (x i - r_l i) + b * (y i - r_l i) := by ring
  have hQ_comb :
      Q *ᵥ (a • x + b • y - r_l) =
        a • (Q *ᵥ (x - r_l)) + b • (Q *ᵥ (y - r_l)) := by
    rw [hsub_x, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hu_comb :
      tubeControlLaw K r_l v_l (a • x + b • y) - u_bar_l =
        a • (tubeControlLaw K r_l v_l x - u_bar_l) +
          b • (tubeControlLaw K r_l v_l y - u_bar_l) := by
    rw [tubeControlLaw_def, tubeControlLaw_def, tubeControlLaw_def, hsub_x, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      (a * (K *ᵥ (x - r_l)) i + b * (K *ᵥ (y - r_l)) i + v_l i) - u_bar_l i
          = (a * (K *ᵥ (x - r_l)) i + b * (K *ᵥ (y - r_l)) i) + (a + b) * (v_l i - u_bar_l i) := by
            rw [hab, one_mul]
            ring
      _ = a * ((K *ᵥ (x - r_l)) i + v_l i - u_bar_l i) +
            b * ((K *ᵥ (y - r_l)) i + v_l i - u_bar_l i) := by ring
  have hR_comb :
      R *ᵥ (tubeControlLaw K r_l v_l (a • x + b • y) - u_bar_l) =
        a • (R *ᵥ (tubeControlLaw K r_l v_l x - u_bar_l)) +
          b • (R *ᵥ (tubeControlLaw K r_l v_l y - u_bar_l)) := by
    rw [hu_comb, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hQ_le :
      vecInfNorm (Q *ᵥ (a • x + b • y - r_l)) ≤
        a * vecInfNorm (Q *ᵥ (x - r_l)) + b * vecInfNorm (Q *ᵥ (y - r_l)) := by
    rw [hQ_comb]
    refine le_trans (vecInfNorm_add_le _ _) ?_
    rw [vecInfNorm_smul, vecInfNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hR_le :
      vecInfNorm (R *ᵥ (tubeControlLaw K r_l v_l (a • x + b • y) - u_bar_l)) ≤
        a * vecInfNorm (R *ᵥ (tubeControlLaw K r_l v_l x - u_bar_l)) +
          b * vecInfNorm (R *ᵥ (tubeControlLaw K r_l v_l y - u_bar_l)) := by
    rw [hR_comb]
    refine le_trans (vecInfNorm_add_le _ _) ?_
    rw [vecInfNorm_smul, vecInfNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  simp only [mpcStageCostIntegrand_def, smul_eq_mul]
  linarith

/-- The stage cost integrand `mpcStageCostIntegrand` is continuous on `ℝ^n`. -/
theorem continuous_mpcStageCostIntegrand {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (u_bar_l v_l : Fin m → ℝ) :
    Continuous (mpcStageCostIntegrand Q R K r_l u_bar_l v_l) := by
  have hfn :
      mpcStageCostIntegrand Q R K r_l u_bar_l v_l =
        fun x ↦ vecInfNorm (Q *ᵥ (x - r_l)) +
          vecInfNorm (R *ᵥ (K *ᵥ (x - r_l) + v_l - u_bar_l)) := by
    ext x
    rw [mpcStageCostIntegrand_def, tubeControlLaw_def]
  rw [hfn]
  have hQ : Continuous (fun x : Fin n → ℝ ↦ vecInfNorm (Q *ᵥ (x - r_l))) :=
    continuous_vecInfNorm.comp
      ((continuous_mulVec_fn Q).comp (continuous_id.sub continuous_const))
  have hR :
      Continuous (fun x : Fin n → ℝ ↦ vecInfNorm (R *ᵥ (K *ᵥ (x - r_l) + v_l - u_bar_l))) :=
    continuous_vecInfNorm.comp ((continuous_mulVec_fn R).comp
      ((((continuous_mulVec_fn K).comp
        (continuous_id.sub continuous_const)).add continuous_const).sub continuous_const))
  exact hQ.add hR

/-- Whenever `X ⊆ ℝ^n` is compact, the stage cost integrand image is bounded above. -/
theorem bddAbove_mpcStageCost_of_isCompact {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (u_bar_l v_l : Fin m → ℝ)
    {X : Set (Fin n → ℝ)} (hX : IsCompact X) :
    BddAbove (mpcStageCostIntegrand Q R K r_l u_bar_l v_l '' X) :=
  hX.bddAbove_image (continuous_mpcStageCostIntegrand Q R K r_l u_bar_l v_l).continuousOn

/-- Whenever `X ⊆ ℝ^n` is metrically bounded, the stage cost integrand image is bounded above. -/
theorem bddAbove_mpcStageCost_of_isBounded {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (u_bar_l v_l : Fin m → ℝ)
    {X : Set (Fin n → ℝ)} (hX : Bornology.IsBounded X) :
    BddAbove (mpcStageCostIntegrand Q R K r_l u_bar_l v_l '' X) :=
  bddAbove_image_of_continuous_of_isBounded
    (continuous_mpcStageCostIntegrand Q R K r_l u_bar_l v_l) hX

/-- Worst-case predicted stage cost
$J_{\mathcal{S}}(\hat{\mathbb{X}}_{l|k}, v_{l|k}) = \sup_{x \in \hat{\mathbb{X}}_{l|k}}
(\|Q(x - r_{k+l})\|_\infty + \|R(u_{l|k}(x) - \bar{u}_{l|k})\|_\infty)$
(Equation (37), `eq:CostFunction`). -/
noncomputable def mpcStageCost {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (u_bar_l : Fin m → ℝ)
    (X_hat : Set (Fin n → ℝ)) (v_l : Fin m → ℝ) : ℝ :=
  sSup (mpcStageCostIntegrand Q R K r_l u_bar_l v_l '' X_hat)

/-- Definitional unfolding of `mpcStageCost`. -/
theorem mpcStageCost_def {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (u_bar_l : Fin m → ℝ)
    (X_hat : Set (Fin n → ℝ)) (v_l : Fin m → ℝ) :
    mpcStageCost Q R K r_l u_bar_l X_hat v_l =
      sSup (mpcStageCostIntegrand Q R K r_l u_bar_l v_l '' X_hat) := by
  rfl

/-- The supremum MPC stage cost `mpcStageCost` is nonnegative. -/
theorem mpcStageCost_nonneg {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (u_bar_l : Fin m → ℝ)
    (X_hat : Set (Fin n → ℝ)) (v_l : Fin m → ℝ) :
    0 ≤ mpcStageCost Q R K r_l u_bar_l X_hat v_l := by
  rw [mpcStageCost_def]
  exact Real.sSup_nonneg fun _ ⟨x, _, hx⟩ ↦
    hx ▸ mpcStageCostIntegrand_nonneg Q R K r_l u_bar_l v_l x

/-- Every state $x \in \hat{\mathbb{X}}_{l|k}$ has integrand bounded by `mpcStageCost` whenever
the image is bounded above. -/
theorem mpcStageCostIntegrand_le_mpcStageCost {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (u_bar_l v_l : Fin m → ℝ)
    {X_hat : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hx : x ∈ X_hat)
    (hbdd : BddAbove (mpcStageCostIntegrand Q R K r_l u_bar_l v_l '' X_hat)) :
    mpcStageCostIntegrand Q R K r_l u_bar_l v_l x ≤
      mpcStageCost Q R K r_l u_bar_l X_hat v_l := by
  rw [mpcStageCost_def]
  exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- Monotonicity of `mpcStageCost` with respect to set inclusion $\hat{\mathbb{X}}_{l|k} \subseteq
\mathbb{X}_{l|k}$ when the larger set has bounded stage cost. -/
theorem mpcStageCost_mono {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (u_bar_l v_l : Fin m → ℝ)
    {X₁ X₂ : Set (Fin n → ℝ)} (hsub : X₁ ⊆ X₂)
    (hbdd : BddAbove (mpcStageCostIntegrand Q R K r_l u_bar_l v_l '' X₂)) :
    mpcStageCost Q R K r_l u_bar_l X₁ v_l ≤
      mpcStageCost Q R K r_l u_bar_l X₂ v_l := by
  rw [mpcStageCost_def]
  refine Real.sSup_le ?_ (mpcStageCost_nonneg Q R K r_l u_bar_l X₂ v_l)
  rintro _ ⟨x, hx, rfl⟩
  exact mpcStageCostIntegrand_le_mpcStageCost Q R K r_l u_bar_l v_l (hsub hx) hbdd

/-- Time-dependent terminal scaling factor $\beta(j) = \frac{1 - \lambda_c^{T - j}}{1 - \lambda_c}$
(with continuous limit $T - j$ at $\lambda_c = 1$) appearing in Equation (37) (`main_ESM.tex:446`).
-/
noncomputable def terminalScalingBeta (lam_c : ℝ) (T j : ℕ) : ℝ :=
  if lam_c = 1 then ((T - j : ℕ) : ℝ) else (1 - lam_c ^ (T - j)) / (1 - lam_c)

/-- Definitional unfolding of `terminalScalingBeta`. -/
theorem terminalScalingBeta_def (lam_c : ℝ) (T j : ℕ) :
    terminalScalingBeta lam_c T j =
      if lam_c = 1 then ((T - j : ℕ) : ℝ) else (1 - lam_c ^ (T - j)) / (1 - lam_c) := by
  rfl

/-- Quotient form $\beta(j) = \frac{1 - \lambda_c^{T - j}}{1 - \lambda_c}$ of
`terminalScalingBeta` for $\lambda_c \ne 1$ (Section 4.3, `main_ESM.tex:446`). -/
theorem terminalScalingBeta_eq_div {lam_c : ℝ} (hlam : lam_c ≠ 1) (T j : ℕ) :
    terminalScalingBeta lam_c T j = (1 - lam_c ^ (T - j)) / (1 - lam_c) := by
  rw [terminalScalingBeta_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlam]

/-- Geometric-sum identity $\beta(j) = \sum_{t=0}^{T - j - 1} \lambda_c^t$ for
`terminalScalingBeta`. -/
theorem terminalScalingBeta_eq_geom_sum (lam_c : ℝ) (T j : ℕ) :
    terminalScalingBeta lam_c T j = ∑ t ∈ Finset.range (T - j), lam_c ^ t := by
  rw [terminalScalingBeta_def]
  by_cases hlam : lam_c = 1
  · subst hlam
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlam, geom_sum_eq hlam]
    have hne : 1 - lam_c ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
    have hne' : lam_c - 1 ≠ 0 := sub_ne_zero.mpr hlam
    field_simp [hne, hne']
    ring

/-- For any $\lambda_c \ge 0$, the terminal scaling factor $\beta(j)$ is nonnegative. -/
theorem terminalScalingBeta_nonneg {lam_c : ℝ} (hlam : 0 ≤ lam_c) (T j : ℕ) :
    0 ≤ terminalScalingBeta lam_c T j := by
  rw [terminalScalingBeta_eq_geom_sum]
  exact Finset.sum_nonneg fun _ _ ↦ pow_nonneg hlam _

/-- When $T \le j$, the terminal scaling factor $\beta(j)$ vanishes. -/
@[simp]
theorem terminalScalingBeta_of_le (lam_c : ℝ) {T j : ℕ} (hTj : T ≤ j) :
    terminalScalingBeta lam_c T j = 0 := by
  rw [terminalScalingBeta_eq_geom_sum, Nat.sub_eq_zero_of_le hTj, Finset.range_zero,
    Finset.sum_empty]

/-- Worst-case terminal cost
$J_{\mathcal{T}}(\hat{\mathbb{X}}_{N|k}, k) = \beta(k + N)
\hat{J}_{\mathcal{S}}(\hat{\mathbb{X}}_{N|k}, \bar{u}_{N|k})$
(Equation (37), `eq:CostFunction`). -/
noncomputable def mpcTerminalCost {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (lam_c : ℝ) (T N k : ℕ) (r_N : Fin n → ℝ) (u_bar_N : Fin m → ℝ)
    (X_hat_N : Set (Fin n → ℝ)) : ℝ :=
  terminalScalingBeta lam_c T (k + N) *
    mpcStageCost Q R K r_N u_bar_N X_hat_N u_bar_N

/-- Definitional unfolding of `mpcTerminalCost`. -/
theorem mpcTerminalCost_def {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (lam_c : ℝ) (T N k : ℕ) (r_N : Fin n → ℝ) (u_bar_N : Fin m → ℝ)
    (X_hat_N : Set (Fin n → ℝ)) :
    mpcTerminalCost Q R K lam_c T N k r_N u_bar_N X_hat_N =
      terminalScalingBeta lam_c T (k + N) *
        mpcStageCost Q R K r_N u_bar_N X_hat_N u_bar_N := by
  rfl

/-- Whenever $\lambda_c \ge 0$, `mpcTerminalCost` is nonnegative. -/
theorem mpcTerminalCost_nonneg {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    {lam_c : ℝ} (hlam : 0 ≤ lam_c) (T N k : ℕ)
    (r_N : Fin n → ℝ) (u_bar_N : Fin m → ℝ) (X_hat_N : Set (Fin n → ℝ)) :
    0 ≤ mpcTerminalCost Q R K lam_c T N k r_N u_bar_N X_hat_N :=
  mul_nonneg (terminalScalingBeta_nonneg hlam T (k + N))
    (mpcStageCost_nonneg Q R K r_N u_bar_N X_hat_N u_bar_N)

/-! ### Section 4.3.1: Homothetic Tube Vertex Stage Cost (Equation (38)) -/

/-- Homothetic tube vertex stage cost
$J_{\mathcal{S}}^H(\hat{\mathbb{X}}_{l|k}^H, v_{l|k}) = \max_{j \in \mathbb{N}_1^q}
(\|Q(\hat{x}_{l|k}^j - r_{k+l})\|_\infty + \|R(\hat{u}_{l|k}^j - \bar{u}_{l|k})\|_\infty)$
over the tube vertices $\hat{x}_{l|k}^j = \hat{z}_{l|k} + \hat{\alpha}_{l|k} x^j$
(Section 4.3.1, Equation (38), `eq:CostFunction_HT`). -/
noncomputable def htVertexStageCost {n m q : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (u_bar_l v_l : Fin m → ℝ)
    (x_hat_vert : Fin q → Fin n → ℝ) : ℝ :=
  sSup (Set.range fun j : Fin q ↦
    mpcStageCostIntegrand Q R K r_l u_bar_l v_l (x_hat_vert j))

/-- Definitional unfolding of `htVertexStageCost`. -/
theorem htVertexStageCost_def {n m q : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (u_bar_l v_l : Fin m → ℝ)
    (x_hat_vert : Fin q → Fin n → ℝ) :
    htVertexStageCost Q R K r_l u_bar_l v_l x_hat_vert =
      sSup (Set.range fun j : Fin q ↦
        mpcStageCostIntegrand Q R K r_l u_bar_l v_l (x_hat_vert j)) := by
  rfl

/-- The homothetic vertex stage cost `htVertexStageCost` is nonnegative. -/
theorem htVertexStageCost_nonneg {n m q : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (u_bar_l v_l : Fin m → ℝ)
    (x_hat_vert : Fin q → Fin n → ℝ) :
    0 ≤ htVertexStageCost Q R K r_l u_bar_l v_l x_hat_vert := by
  rw [htVertexStageCost_def]
  exact Real.sSup_nonneg fun _ ⟨j, hj⟩ ↦
    hj ▸ mpcStageCostIntegrand_nonneg Q R K r_l u_bar_l v_l (x_hat_vert j)

/-- For $q = 0$, `htVertexStageCost` vanishes. -/
@[simp]
theorem htVertexStageCost_zero {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (u_bar_l v_l : Fin m → ℝ)
    (x_hat_vert : Fin 0 → Fin n → ℝ) :
    htVertexStageCost Q R K r_l u_bar_l v_l x_hat_vert = 0 := by
  rw [htVertexStageCost_def, Set.range_eq_empty, Real.sSup_empty]

/-- When $q > 0$, `htVertexStageCost` equals the finite maximum `Finset.univ.sup'` over `Fin q`.
-/
theorem htVertexStageCost_eq_sup' {n m q : ℕ} (hq : 0 < q)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (r_l : Fin n → ℝ) (u_bar_l v_l : Fin m → ℝ)
    (x_hat_vert : Fin q → Fin n → ℝ) :
    htVertexStageCost Q R K r_l u_bar_l v_l x_hat_vert =
      Finset.univ.sup' ⟨⟨0, hq⟩, Finset.mem_univ _⟩
        (fun j : Fin q ↦ mpcStageCostIntegrand Q R K r_l u_bar_l v_l (x_hat_vert j)) := by
  rw [htVertexStageCost_def]
  apply le_antisymm
  · refine Real.sSup_le ?_ ?_
    · rintro _ ⟨j, rfl⟩
      exact Finset.le_sup' (fun j : Fin q ↦
        mpcStageCostIntegrand Q R K r_l u_bar_l v_l (x_hat_vert j)) (Finset.mem_univ j)
    · exact Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, hq⟩)
        (mpcStageCostIntegrand_nonneg Q R K r_l u_bar_l v_l (x_hat_vert ⟨0, hq⟩))
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    exact le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨j, rfl⟩

/-- Every point $x \in \mathrm{co}\{x^1, \dots, x^q\}$ has stage-cost integrand bounded above by
`htVertexStageCost`. -/
theorem mpcStageCostIntegrand_le_htVertexStageCost_of_mem_convexHull {n m q : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (r_l : Fin n → ℝ) (u_bar_l v_l : Fin m → ℝ)
    (x_hat_vert : Fin q → Fin n → ℝ) {x : Fin n → ℝ}
    (hx : x ∈ convexHull ℝ (Set.range x_hat_vert)) :
    mpcStageCostIntegrand Q R K r_l u_bar_l v_l x ≤
      htVertexStageCost Q R K r_l u_bar_l v_l x_hat_vert := by
  let c : ℝ := htVertexStageCost Q R K r_l u_bar_l v_l x_hat_vert
  let S : Set (Fin n → ℝ) :=
    {y | y ∈ Set.univ ∧ mpcStageCostIntegrand Q R K r_l u_bar_l v_l y ≤ c}
  have hS_conv : Convex ℝ S :=
    (convexOn_mpcStageCostIntegrand Q R K r_l u_bar_l v_l).convex_le c
  have h_verts : Set.range x_hat_vert ⊆ S := by
    rintro _ ⟨j, rfl⟩
    exact ⟨trivial, le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨j, rfl⟩⟩
  exact (convexHull_min h_verts hS_conv hx).2

/-- Exact vertex equivalence for the stage cost over a polytope convex hull:
$\sup_{x \in \mathrm{co}\{x^1, \dots, x^q\}} J_{\mathcal{S}}(x) = J_{\mathcal{S}}^H$
(Section 4.3.1, Equation (38), `eq:CostFunction_HT`). -/
theorem mpcStageCost_convexHull_eq_htVertexStageCost {n m q : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (r_l : Fin n → ℝ) (u_bar_l v_l : Fin m → ℝ)
    (x_hat_vert : Fin q → Fin n → ℝ) :
    mpcStageCost Q R K r_l u_bar_l (convexHull ℝ (Set.range x_hat_vert)) v_l =
      htVertexStageCost Q R K r_l u_bar_l v_l x_hat_vert := by
  have hbdd :
      BddAbove (mpcStageCostIntegrand Q R K r_l u_bar_l v_l ''
        convexHull ℝ (Set.range x_hat_vert)) := by
    refine ⟨htVertexStageCost Q R K r_l u_bar_l v_l x_hat_vert, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact mpcStageCostIntegrand_le_htVertexStageCost_of_mem_convexHull
      Q R K r_l u_bar_l v_l x_hat_vert hx
  apply le_antisymm
  · rw [mpcStageCost_def]
    refine Real.sSup_le ?_ (htVertexStageCost_nonneg Q R K r_l u_bar_l v_l x_hat_vert)
    rintro _ ⟨x, hx, rfl⟩
    exact mpcStageCostIntegrand_le_htVertexStageCost_of_mem_convexHull
      Q R K r_l u_bar_l v_l x_hat_vert hx
  · rw [htVertexStageCost_def]
    refine Real.sSup_le ?_
      (mpcStageCost_nonneg Q R K r_l u_bar_l (convexHull ℝ (Set.range x_hat_vert)) v_l)
    rintro _ ⟨j, rfl⟩
    exact mpcStageCostIntegrand_le_mpcStageCost Q R K r_l u_bar_l v_l
      (subset_convexHull ℝ _ ⟨j, rfl⟩) hbdd

/-- Exact equivalence between the supremum stage cost `mpcStageCost` on a homothetic polyhedral
tube cross-section $\{x \mid H_x(x - \hat{z}) \le \hat{\alpha} \mathbf{1}\}$ ($\hat{\alpha} \ge 0$)
and the finite vertex stage cost `htVertexStageCost` (Section 4.3.1, Equation (38),
`eq:CostFunction_HT`). -/
theorem mpcStageCost_homotheticPolyhedralSet_eq_htVertexStageCost {n m n_x q : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    {x_vert : Fin q → Fin n → ℝ} (hbase : IsHTBasePolytope H_x x_vert)
    (r_l z : Fin n → ℝ) {α : ℝ} (hα : 0 ≤ α) (u_bar_l v_l : Fin m → ℝ) :
    mpcStageCost Q R K r_l u_bar_l (homotheticPolyhedralSet H_x z α) v_l =
      htVertexStageCost Q R K r_l u_bar_l v_l (htVertexState x_vert z α) := by
  rw [hbase.homotheticPolyhedralSet_eq_convexHull hα,
    mpcStageCost_convexHull_eq_htVertexStageCost]

/-- Exact equivalence between `mpcTerminalCost` on a homothetic polyhedral terminal set
$\{x \mid H_x(x - \hat{z}_N) \le \hat{\alpha}_N \mathbf{1}\}$ ($\hat{\alpha}_N \ge 0$) and the
scaled finite vertex terminal cost (Equations (37)–(38)). -/
theorem mpcTerminalCost_homotheticPolyhedralSet_eq {n m n_x q : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    {x_vert : Fin q → Fin n → ℝ} (hbase : IsHTBasePolytope H_x x_vert)
    (lam_c : ℝ) (T N k : ℕ) (r_N z_N : Fin n → ℝ) {α_N : ℝ} (hα : 0 ≤ α_N)
    (u_bar_N : Fin m → ℝ) :
    mpcTerminalCost Q R K lam_c T N k r_N u_bar_N (homotheticPolyhedralSet H_x z_N α_N) =
      terminalScalingBeta lam_c T (k + N) *
        htVertexStageCost Q R K r_N u_bar_N u_bar_N (htVertexState x_vert z_N α_N) := by
  rw [mpcTerminalCost_def,
    mpcStageCost_homotheticPolyhedralSet_eq_htVertexStageCost Q R K hbase r_N z_N hα]

/-! ### Section 4.3.2: Flexible Tube Separated Stage Cost (Equation (39)) -/

/-- Flexible tube separated stage cost
$J_{\mathcal{S}}^F(\hat{\mathbb{X}}_{l|k}^F, v_{l|k}) =
\sup_{x \in \hat{\mathbb{X}}_{l|k}^F} \|Q(x - r_{k+l})\|_\infty +
\sup_{x \in \hat{\mathbb{X}}_{l|k}^F} \|R(u_{l|k}(x) - \bar{u}_{l|k})\|_\infty$
(Section 4.3.2, Equation (39), `eq:CostFunction_FT`). -/
noncomputable def ftSeparatedStageCost {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (u_bar_l : Fin m → ℝ)
    (X_hat : Set (Fin n → ℝ)) (v_l : Fin m → ℝ) : ℝ :=
  sSup ((fun x ↦ vecInfNorm (Q *ᵥ (x - r_l))) '' X_hat) +
    sSup ((fun x ↦ vecInfNorm (R *ᵥ (tubeControlLaw K r_l v_l x - u_bar_l))) '' X_hat)

/-- Definitional unfolding of `ftSeparatedStageCost`. -/
theorem ftSeparatedStageCost_def {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (u_bar_l : Fin m → ℝ)
    (X_hat : Set (Fin n → ℝ)) (v_l : Fin m → ℝ) :
    ftSeparatedStageCost Q R K r_l u_bar_l X_hat v_l =
      sSup ((fun x ↦ vecInfNorm (Q *ᵥ (x - r_l))) '' X_hat) +
        sSup ((fun x ↦ vecInfNorm (R *ᵥ (tubeControlLaw K r_l v_l x - u_bar_l))) '' X_hat) := by
  rfl

/-- The separated flexible-tube stage cost `ftSeparatedStageCost` is nonnegative. -/
theorem ftSeparatedStageCost_nonneg {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (u_bar_l : Fin m → ℝ)
    (X_hat : Set (Fin n → ℝ)) (v_l : Fin m → ℝ) :
    0 ≤ ftSeparatedStageCost Q R K r_l u_bar_l X_hat v_l := by
  rw [ftSeparatedStageCost_def]
  exact add_nonneg
    (Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ vecInfNorm_nonneg _)
    (Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ vecInfNorm_nonneg _)

/-- Separating the state and input suprema yields an upper bound on the exact MPC stage cost:
$J_{\mathcal{S}}(\hat{\mathbb{X}}_{l|k}, v_{l|k}) \le
J_{\mathcal{S}}^F(\hat{\mathbb{X}}_{l|k}, v_{l|k})$
(Section 4.3.2, `main_ESM.tex:465`, Equation (39)). -/
theorem mpcStageCost_le_ftSeparatedStageCost {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (r_l : Fin n → ℝ) (u_bar_l v_l : Fin m → ℝ) {X_hat : Set (Fin n → ℝ)}
    (hbddQ : BddAbove ((fun x ↦ vecInfNorm (Q *ᵥ (x - r_l))) '' X_hat))
    (hbddR : BddAbove
      ((fun x ↦ vecInfNorm (R *ᵥ (tubeControlLaw K r_l v_l x - u_bar_l))) '' X_hat)) :
    mpcStageCost Q R K r_l u_bar_l X_hat v_l ≤
      ftSeparatedStageCost Q R K r_l u_bar_l X_hat v_l := by
  rw [mpcStageCost_def]
  refine Real.sSup_le ?_ (ftSeparatedStageCost_nonneg Q R K r_l u_bar_l X_hat v_l)
  rintro _ ⟨x, hx, rfl⟩
  rw [mpcStageCostIntegrand_def, ftSeparatedStageCost_def]
  exact add_le_add (le_csSup hbddQ ⟨x, hx, rfl⟩) (le_csSup hbddR ⟨x, hx, rfl⟩)

/-- Bounded-set version of `mpcStageCost_le_ftSeparatedStageCost`: for any bounded set
$\hat{\mathbb{X}}_{l|k} \subseteq \mathbb{R}^n$, the separated flexible-tube stage cost
upper-bounds `mpcStageCost` without explicit `BddAbove` assumptions. -/
theorem mpcStageCost_le_ftSeparatedStageCost_of_isBounded {n m : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (r_l : Fin n → ℝ) (u_bar_l v_l : Fin m → ℝ)
    {X_hat : Set (Fin n → ℝ)} (hX : Bornology.IsBounded X_hat) :
    mpcStageCost Q R K r_l u_bar_l X_hat v_l ≤
      ftSeparatedStageCost Q R K r_l u_bar_l X_hat v_l :=
  mpcStageCost_le_ftSeparatedStageCost Q R K r_l u_bar_l v_l
    (bddAbove_vecInfNorm_Q_of_isBounded Q r_l hX)
    (bddAbove_vecInfNorm_R_of_isBounded R K r_l u_bar_l v_l hX)

end Papers.arxiv_2211_16300
