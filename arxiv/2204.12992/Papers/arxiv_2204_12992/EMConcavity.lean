module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien Mai, The Viet Bui, Quoc Phong Nguyen,
   Tho V. Le, "Estimation of Recursive Route Choice Models with Incomplete Trip Observations",
   arXiv:2204.12992 (v1), https://arxiv.org/abs/2204.12992. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_12992.EMAlgorithm

/-!
# Concavity of the Sampled EM Surrogate Under Recursive Logit

Formalizes Proposition 1 (`\label{eq:prop1-eq1}`, Section 3, lines 490–535) of Tien Mai, The Viet
Bui, Quoc Phong Nguyen, and Tho V. Le, *"Estimation of Recursive Route Choice Models with Incomplete
Trip Observations"* (`arXiv:2204.12992v1`) under standard Lean axioms, building on
`Papers.arxiv_2204_12992.EMAlgorithm`:

1. **Concavity under RL (Proposition 1, Eq. 12)**: `IsLinearInParams`, `IsLinearInParamsOn`,
   `pathUtilityLinearMap`, `pathUtilityLinearMapOn`, `rlPathSetChoiceProb`,
   `concaveOn_univ_sampledExpectedLogLikelihood_pathSet`, `convexOn_univ_rlDAGValue`,
   `concaveOn_log_pathChoiceProb_rlLinkProb`, `concaveOn_sampledExpectedLogLikelihood_rl`,
   `concaveOn_univ_sampledExpectedLogLikelihood_rl_of_dag`, and
   `concaveOn_univ_sampledExpectedLogLikelihoodFromProbs_rl_of_dag_eval`.
2. **Non-vacuity witness**: `emDiamondNetwork`, `emDiamondObs`, `emDiamondFillings`,
   `emDiamondWeights`, `emDiamondValue`, and
   `nonvacuity_concaveOn_univ_sampledExpectedLogLikelihood_rl_of_dag`.

## Main declarations

- `IsLinearInParams`, `IsLinearInParamsOn`, `isLinearInParams_borlangeLinkUtility`
- `pathUtilityLinearMap`, `pathUtilityDivLinearMap`, `pathUtilityLinearMapOn`
- `rlPathSetChoiceProb`, `log_rlPathSetChoiceProb_eq`, `convexOn_univ_logSumExp_pathUtility`
- `concaveOn_univ_log_rlPathSetChoiceProb`, `concaveOn_univ_sampledExpectedLogLikelihood_pathSet`
- `convexOn_univ_rlDAGValue`, `concaveOn_log_pathChoiceProb_rlLinkProb`
- `concaveOn_sampledExpectedLogLikelihood_rl`, `concaveOn_univ_sampledExpectedLogLikelihood_rl`
- `concaveOn_univ_sampledExpectedLogLikelihood_rl_of_bellman`
- `concaveOn_univ_sampledExpectedLogLikelihood_rl_of_dag`
- `concaveOn_univ_sampledExpectedLogLikelihoodFromProbs_rl_of_dag`
- `concaveOn_univ_sampledExpectedLogLikelihoodFromProbs_rl_of_dag_eval`
- `emDiamondNetwork`, `emDiamondObs`, `emDiamondFillings`, `emDiamondWeights`, `emDiamondValue`
- `nonvacuity_concaveOn_univ_sampledExpectedLogLikelihood_rl_of_dag`

## Source correspondence

- Section 3, Proposition 1 (lines 490–492) and Equation (12) (`\label{eq:prop1-eq1}`, lines
  525–535): `IsLinearInParams`, `IsLinearInParamsOn`, `rlPathSetChoiceProb`,
  `log_rlPathSetChoiceProb_eq`, `concaveOn_univ_sampledExpectedLogLikelihood_pathSet`,
  `concaveOn_log_pathChoiceProb_rlLinkProb`, `concaveOn_sampledExpectedLogLikelihood_rl`,
  `concaveOn_univ_sampledExpectedLogLikelihood_rl_of_bellman`,
  `concaveOn_univ_sampledExpectedLogLikelihood_rl_of_dag`,
  `concaveOn_univ_sampledExpectedLogLikelihoodFromProbs_rl_of_dag_eval`, and
  `nonvacuity_concaveOn_univ_sampledExpectedLogLikelihood_rl_of_dag`.
-/

namespace Papers.arxiv_2204_12992

public section

variable {L Θ : Type*}

/-! ### 1. Concavity of $\widehat{R}(\boldsymbol{\theta} \mid \boldsymbol{\theta}^t)$ under RL -/

section LinearUtilities

variable [AddCommGroup Θ] [Module ℝ Θ]

/-- Global linearity of link utilities $v : \Theta \to L \to L \to \mathbb{R}$. -/
def IsLinearInParams (v : Θ → L → L → ℝ) : Prop :=
  ∀ k a : L, (∀ θ₁ θ₂ : Θ, v (θ₁ + θ₂) k a = v θ₁ k a + v θ₂ k a) ∧
    (∀ (c : ℝ) (θ : Θ), v (c • θ) k a = c * v θ k a)

/-- Definitional expansion of `IsLinearInParams`. -/
theorem isLinearInParams_def (v : Θ → L → L → ℝ) : IsLinearInParams v = (∀ k a : L,
    (∀ θ₁ θ₂ : Θ, v (θ₁ + θ₂) k a = v θ₁ k a + v θ₂ k a) ∧
      (∀ (c : ℝ) (θ : Θ), v (c • θ) k a = c * v θ k a)) := by rfl

/-- Unfolding equivalence for `IsLinearInParams`. -/
@[simp, grind =] theorem isLinearInParams_iff {v : Θ → L → L → ℝ} :
    IsLinearInParams v ↔ ∀ k a : L, (∀ θ₁ θ₂ : Θ, v (θ₁ + θ₂) k a = v θ₁ k a + v θ₂ k a) ∧
      (∀ (c : ℝ) (θ : Θ), v (c • θ) k a = c * v θ k a) := by exact Iff.rfl

/-- Additivity of `v` in $\boldsymbol{\theta}$ under `IsLinearInParams`. -/
theorem IsLinearInParams.map_add {v : Θ → L → L → ℝ} (hv : IsLinearInParams v) (θ₁ θ₂ : Θ)
    (k a : L) : v (θ₁ + θ₂) k a = v θ₁ k a + v θ₂ k a := (hv k a).1 θ₁ θ₂

/-- Scalar homogeneity of `v` in $\boldsymbol{\theta}$ under `IsLinearInParams`. -/
theorem IsLinearInParams.map_smul {v : Θ → L → L → ℝ} (hv : IsLinearInParams v) (c : ℝ) (θ : Θ)
    (k a : L) : v (c • θ) k a = c * v θ k a := (hv k a).2 c θ

/-- Bundled $\mathbb{R}$-linear map $\theta \mapsto v(a \mid k; \theta)$. -/
def IsLinearInParams.toLinearMap {v : Θ → L → L → ℝ} (hv : IsLinearInParams v) (k a : L) :
    Θ →ₗ[ℝ] ℝ where
  toFun θ := v θ k a; map_add' θ₁ θ₂ := hv.map_add θ₁ θ₂ k a
  map_smul' c θ := by simp [hv.map_smul]

/-- Function-level expansion of `IsLinearInParams.toLinearMap`. -/
theorem IsLinearInParams.toLinearMap_def {v : Θ → L → L → ℝ} (hv : IsLinearInParams v) (k a : L) :
    (hv.toLinearMap k a : Θ → ℝ) = fun θ ↦ v θ k a := by rfl

/-- Pointwise evaluation of `IsLinearInParams.toLinearMap`. -/
@[simp, grind =] theorem IsLinearInParams.toLinearMap_apply {v : Θ → L → L → ℝ}
    (hv : IsLinearInParams v) (k a : L) (θ : Θ) : hv.toLinearMap k a θ = v θ k a := by rfl

/-- Edgewise linearity of link utilities $v(a \mid k; \boldsymbol{\theta})$ for $a \in A(k)$. -/
def IsLinearInParamsOn (net : RouteNetwork L) (v : Θ → L → L → ℝ) : Prop :=
  ∀ k : L, ∀ a ∈ net.outgoing k, (∀ θ₁ θ₂ : Θ, v (θ₁ + θ₂) k a = v θ₁ k a + v θ₂ k a) ∧
    (∀ (c : ℝ) (θ : Θ), v (c • θ) k a = c * v θ k a)

/-- Definitional expansion of `IsLinearInParamsOn`. -/
theorem isLinearInParamsOn_def (net : RouteNetwork L) (v : Θ → L → L → ℝ) :
    IsLinearInParamsOn net v = (∀ k : L, ∀ a ∈ net.outgoing k,
      (∀ θ₁ θ₂ : Θ, v (θ₁ + θ₂) k a = v θ₁ k a + v θ₂ k a) ∧
        (∀ (c : ℝ) (θ : Θ), v (c • θ) k a = c * v θ k a)) := by rfl

/-- Unfolding equivalence for `IsLinearInParamsOn`. -/
@[simp, grind =] theorem isLinearInParamsOn_iff {net : RouteNetwork L} {v : Θ → L → L → ℝ} :
    IsLinearInParamsOn net v ↔ ∀ k : L, ∀ a ∈ net.outgoing k,
      (∀ θ₁ θ₂ : Θ, v (θ₁ + θ₂) k a = v θ₁ k a + v θ₂ k a) ∧
        (∀ (c : ℝ) (θ : Θ), v (c • θ) k a = c * v θ k a) := by exact Iff.rfl

/-- Additivity of `v` in $\boldsymbol{\theta}$ on a connected link under `IsLinearInParamsOn`. -/
theorem IsLinearInParamsOn.map_add {net : RouteNetwork L} {v : Θ → L → L → ℝ}
    (hv : IsLinearInParamsOn net v) {k a : L} (ha : a ∈ net.outgoing k) (θ₁ θ₂ : Θ) :
    v (θ₁ + θ₂) k a = v θ₁ k a + v θ₂ k a := (hv k a ha).1 θ₁ θ₂

/-- Scalar homogeneity of `v` on a connected link under `IsLinearInParamsOn`. -/
theorem IsLinearInParamsOn.map_smul {net : RouteNetwork L} {v : Θ → L → L → ℝ}
    (hv : IsLinearInParamsOn net v) {k a : L} (ha : a ∈ net.outgoing k) (c : ℝ) (θ : Θ) :
    v (c • θ) k a = c * v θ k a := (hv k a ha).2 c θ

/-- Bundled $\mathbb{R}$-linear map for a connected edge $a \in A(k)$. -/
def IsLinearInParamsOn.toLinearMap {net : RouteNetwork L} {v : Θ → L → L → ℝ}
    (hv : IsLinearInParamsOn net v) {k a : L} (ha : a ∈ net.outgoing k) : Θ →ₗ[ℝ] ℝ where
  toFun θ := v θ k a; map_add' θ₁ θ₂ := hv.map_add ha θ₁ θ₂
  map_smul' c θ := by simp [hv.map_smul ha]

/-- Function-level expansion of `IsLinearInParamsOn.toLinearMap`. -/
theorem IsLinearInParamsOn.toLinearMap_def {net : RouteNetwork L} {v : Θ → L → L → ℝ}
    (hv : IsLinearInParamsOn net v) {k a : L} (ha : a ∈ net.outgoing k) :
    (hv.toLinearMap ha : Θ → ℝ) = fun θ ↦ v θ k a := by rfl

/-- Pointwise evaluation of `IsLinearInParamsOn.toLinearMap`. -/
@[simp, grind =] theorem IsLinearInParamsOn.toLinearMap_apply {net : RouteNetwork L}
    {v : Θ → L → L → ℝ} (hv : IsLinearInParamsOn net v) {k a : L} (ha : a ∈ net.outgoing k)
    (θ : Θ) : hv.toLinearMap ha θ = v θ k a := by rfl

/-- Global linearity `IsLinearInParams` implies edgewise linearity `IsLinearInParamsOn net`. -/
theorem IsLinearInParams.isLinearInParamsOn {v : Θ → L → L → ℝ} (hv : IsLinearInParams v)
    (net : RouteNetwork L) : IsLinearInParamsOn net v := fun k a _ ↦ hv k a

end LinearUtilities

/-- `borlangeLinkUtility TT angle` satisfies `IsLinearInParams`. -/
theorem isLinearInParams_borlangeLinkUtility (TT : L → ℝ) (angle : L → L → ℝ) :
    IsLinearInParams (borlangeLinkUtility TT angle) :=
  fun k a ↦ ⟨fun θ₁ θ₂ ↦ borlangeLinkUtility_add TT angle θ₁ θ₂ k a,
    fun c θ ↦ borlangeLinkUtility_smul TT angle c θ k a⟩

/-- `borlangeLinkUtility TT angle` satisfies `IsLinearInParamsOn net` for every network `net`. -/
theorem isLinearInParamsOn_borlangeLinkUtility (net : RouteNetwork L) (TT : L → ℝ)
    (angle : L → L → ℝ) : IsLinearInParamsOn net (borlangeLinkUtility TT angle) :=
  (isLinearInParams_borlangeLinkUtility TT angle).isLinearInParamsOn net

private theorem sum_map_add_of_mem [Add Θ] {v : Θ → L → L → ℝ} (ps : List (L × L))
    (hadd : ∀ p ∈ ps, ∀ θ₁ θ₂ : Θ, v (θ₁ + θ₂) p.1 p.2 = v θ₁ p.1 p.2 + v θ₂ p.1 p.2)
    (θ₁ θ₂ : Θ) : (ps.map (fun p ↦ v (θ₁ + θ₂) p.1 p.2)).sum =
      (ps.map (fun p ↦ v θ₁ p.1 p.2)).sum + (ps.map (fun p ↦ v θ₂ p.1 p.2)).sum := by
  induction ps with | nil => simp | cons p ps ih =>
    simp [ih (fun q hq ↦ hadd q (List.mem_cons_of_mem p hq)), hadd p List.mem_cons_self]; ring

private theorem sum_map_smul_of_mem [SMul ℝ Θ] {v : Θ → L → L → ℝ} (ps : List (L × L))
    (hsmul : ∀ p ∈ ps, ∀ (c : ℝ) (θ : Θ), v (c • θ) p.1 p.2 = c * v θ p.1 p.2) (c : ℝ) (θ : Θ) :
    (ps.map (fun p ↦ v (c • θ) p.1 p.2)).sum = c * (ps.map (fun p ↦ v θ p.1 p.2)).sum := by
  induction ps with | nil => simp | cons p ps ih =>
    simp [ih (fun q hq ↦ hsmul q (List.mem_cons_of_mem p hq)), hsmul p List.mem_cons_self]; ring

section PathUtilityLinearity

variable [AddCommGroup Θ] [Module ℝ Θ]

/-- Under `IsLinearInParams v`, `pathUtility (v θ) τ` is additive in $\boldsymbol{\theta}$. -/
theorem pathUtility_add_of_isLinearInParams {v : Θ → L → L → ℝ} (hv : IsLinearInParams v)
    (τ : List L) (θ₁ θ₂ : Θ) :
    pathUtility (v (θ₁ + θ₂)) τ = pathUtility (v θ₁) τ + pathUtility (v θ₂) τ := by
  rw [pathUtility_def, pathUtility_def, pathUtility_def]
  exact sum_map_add_of_mem _ (fun p _ θ₁ θ₂ ↦ hv.map_add θ₁ θ₂ p.1 p.2) θ₁ θ₂

/-- Under `IsLinearInParams v`, `pathUtility (v θ) τ` is homogeneous in $\boldsymbol{\theta}$. -/
theorem pathUtility_smul_of_isLinearInParams {v : Θ → L → L → ℝ} (hv : IsLinearInParams v)
    (τ : List L) (c : ℝ) (θ : Θ) : pathUtility (v (c • θ)) τ = c * pathUtility (v θ) τ := by
  rw [pathUtility_def, pathUtility_def]
  exact sum_map_smul_of_mem _ (fun p _ c θ ↦ hv.map_smul c θ p.1 p.2) c θ

/-- Under `IsLinearInParamsOn net v`, `pathUtility (v θ) τ` is additive along complete $\tau$. -/
theorem pathUtility_add_of_isCompletePath {net : RouteNetwork L} {v : Θ → L → L → ℝ}
    (hv : IsLinearInParamsOn net v) {τ : List L} (hτ : net.IsCompletePath τ) (θ₁ θ₂ : Θ) :
    pathUtility (v (θ₁ + θ₂)) τ = pathUtility (v θ₁) τ + pathUtility (v θ₂) τ := by
  rw [pathUtility_def, pathUtility_def, pathUtility_def]
  exact sum_map_add_of_mem _ (fun p hp ↦ hv.map_add (RouteNetwork.isConnectedPair_iff.mp
    (RouteNetwork.isCompletePath_iff.mp hτ p hp))) θ₁ θ₂

/-- Homogeneity of `pathUtility (v θ) τ` along complete $\tau$ under `IsLinearInParamsOn`. -/
theorem pathUtility_smul_of_isCompletePath {net : RouteNetwork L} {v : Θ → L → L → ℝ}
    (hv : IsLinearInParamsOn net v) {τ : List L} (hτ : net.IsCompletePath τ) (c : ℝ) (θ : Θ) :
    pathUtility (v (c • θ)) τ = c * pathUtility (v θ) τ := by
  rw [pathUtility_def, pathUtility_def]
  exact sum_map_smul_of_mem _ (fun p hp ↦ hv.map_smul (RouteNetwork.isConnectedPair_iff.mp
    (RouteNetwork.isCompletePath_iff.mp hτ p hp))) c θ

/-- Bundled $\mathbb{R}$-linear map $\theta \mapsto v(\tau \mid \theta)$. -/
def pathUtilityLinearMap {v : Θ → L → L → ℝ} (hv : IsLinearInParams v) (τ : List L) :
    Θ →ₗ[ℝ] ℝ where
  toFun θ := pathUtility (v θ) τ; map_add' := pathUtility_add_of_isLinearInParams hv τ
  map_smul' c θ := by simp [pathUtility_smul_of_isLinearInParams hv τ c θ]

/-- Function-level expansion of `pathUtilityLinearMap`. -/
theorem pathUtilityLinearMap_def {v : Θ → L → L → ℝ} (hv : IsLinearInParams v) (τ : List L) :
    (pathUtilityLinearMap hv τ : Θ → ℝ) = fun θ ↦ pathUtility (v θ) τ := by rfl

/-- Evaluation of `pathUtilityLinearMap`. -/
@[simp, grind =] theorem pathUtilityLinearMap_apply {v : Θ → L → L → ℝ} (hv : IsLinearInParams v)
    (τ : List L) (θ : Θ) : pathUtilityLinearMap hv τ θ = pathUtility (v θ) τ := by rfl

/-- Bundled $\mathbb{R}$-linear map $\theta \mapsto v(\tau \mid \theta) / \mu$. -/
noncomputable def pathUtilityDivLinearMap {v : Θ → L → L → ℝ} (hv : IsLinearInParams v) (μ : ℝ)
    (τ : List L) : Θ →ₗ[ℝ] ℝ where
  toFun θ := pathUtility (v θ) τ / μ
  map_add' θ₁ θ₂ := by rw [pathUtility_add_of_isLinearInParams hv τ, add_div]
  map_smul' c θ := by simp [pathUtility_smul_of_isLinearInParams hv τ c θ, mul_div_assoc]

/-- Function-level expansion of `pathUtilityDivLinearMap`. -/
theorem pathUtilityDivLinearMap_def {v : Θ → L → L → ℝ} (hv : IsLinearInParams v) (μ : ℝ)
    (τ : List L) :
    (pathUtilityDivLinearMap hv μ τ : Θ → ℝ) = fun θ ↦ pathUtility (v θ) τ / μ := by rfl

/-- Evaluation of `pathUtilityDivLinearMap`. -/
@[simp, grind =] theorem pathUtilityDivLinearMap_apply {v : Θ → L → L → ℝ}
    (hv : IsLinearInParams v) (μ : ℝ) (τ : List L) (θ : Θ) :
    pathUtilityDivLinearMap hv μ τ θ = pathUtility (v θ) τ / μ := by rfl

/-- Bundled $\mathbb{R}$-linear map of path utility along complete $\tau$. -/
def pathUtilityLinearMapOn {net : RouteNetwork L} {v : Θ → L → L → ℝ}
    (hv : IsLinearInParamsOn net v) {τ : List L} (hτ : net.IsCompletePath τ) : Θ →ₗ[ℝ] ℝ where
  toFun θ := pathUtility (v θ) τ; map_add' := pathUtility_add_of_isCompletePath hv hτ
  map_smul' c θ := by simp [pathUtility_smul_of_isCompletePath hv hτ c θ]

/-- Function-level expansion of `pathUtilityLinearMapOn`. -/
theorem pathUtilityLinearMapOn_def {net : RouteNetwork L} {v : Θ → L → L → ℝ}
    (hv : IsLinearInParamsOn net v) {τ : List L} (hτ : net.IsCompletePath τ) :
    (pathUtilityLinearMapOn hv hτ : Θ → ℝ) = fun θ ↦ pathUtility (v θ) τ := by rfl

/-- Evaluation of `pathUtilityLinearMapOn`. -/
@[simp, grind =] theorem pathUtilityLinearMapOn_apply {net : RouteNetwork L} {v : Θ → L → L → ℝ}
    (hv : IsLinearInParamsOn net v) {τ : List L} (hτ : net.IsCompletePath τ) (θ : Θ) :
    pathUtilityLinearMapOn hv hτ θ = pathUtility (v θ) τ := by rfl

/-- Bundled $\mathbb{R}$-linear map of scaled path utility along complete $\tau$. -/
noncomputable def pathUtilityDivLinearMapOn {net : RouteNetwork L} {v : Θ → L → L → ℝ}
    (hv : IsLinearInParamsOn net v) (μ : ℝ) {τ : List L} (hτ : net.IsCompletePath τ) :
    Θ →ₗ[ℝ] ℝ where
  toFun θ := pathUtility (v θ) τ / μ
  map_add' θ₁ θ₂ := by rw [pathUtility_add_of_isCompletePath hv hτ, add_div]
  map_smul' c θ := by simp [pathUtility_smul_of_isCompletePath hv hτ c θ, mul_div_assoc]

/-- Function-level expansion of `pathUtilityDivLinearMapOn`. -/
theorem pathUtilityDivLinearMapOn_def {net : RouteNetwork L} {v : Θ → L → L → ℝ}
    (hv : IsLinearInParamsOn net v) (μ : ℝ) {τ : List L} (hτ : net.IsCompletePath τ) :
    (pathUtilityDivLinearMapOn hv μ hτ : Θ → ℝ) = fun θ ↦ pathUtility (v θ) τ / μ := by rfl

/-- Evaluation of `pathUtilityDivLinearMapOn`. -/
@[simp, grind =] theorem pathUtilityDivLinearMapOn_apply {net : RouteNetwork L}
    {v : Θ → L → L → ℝ} (hv : IsLinearInParamsOn net v) (μ : ℝ) {τ : List L}
    (hτ : net.IsCompletePath τ) (θ : Θ) :
    pathUtilityDivLinearMapOn hv μ hτ θ = pathUtility (v θ) τ / μ := by rfl

/-- Under `IsLinearInParams v`, `θ ↦ pathUtility (v θ) τ / μ` is concave on `Set.univ`. -/
theorem concaveOn_univ_pathUtility_div {v : Θ → L → L → ℝ} (hv : IsLinearInParams v) (μ : ℝ)
    (τ : List L) : ConcaveOn ℝ Set.univ (fun θ ↦ pathUtility (v θ) τ / μ) :=
  (pathUtilityDivLinearMap hv μ τ).concaveOn convex_univ

/-- Convexity of `pathUtility (v θ) τ` along complete $\tau$ under `IsLinearInParamsOn`. -/
theorem convexOn_univ_pathUtility_of_isCompletePath {net : RouteNetwork L} {v : Θ → L → L → ℝ}
    (hv : IsLinearInParamsOn net v) {τ : List L} (hτ : net.IsCompletePath τ) :
    ConvexOn ℝ Set.univ (fun θ ↦ pathUtility (v θ) τ) :=
  (pathUtilityLinearMapOn hv hτ).convexOn convex_univ

/-- Concavity of `pathUtility (v θ) τ` along complete $\tau$ under `IsLinearInParamsOn`. -/
theorem concaveOn_univ_pathUtility_of_isCompletePath {net : RouteNetwork L} {v : Θ → L → L → ℝ}
    (hv : IsLinearInParamsOn net v) {τ : List L} (hτ : net.IsCompletePath τ) :
    ConcaveOn ℝ Set.univ (fun θ ↦ pathUtility (v θ) τ) :=
  (pathUtilityLinearMapOn hv hτ).concaveOn convex_univ

/-- Convexity of `pathUtility (v θ) τ / μ` along complete $\tau$. -/
theorem convexOn_univ_pathUtility_div_of_isCompletePath {net : RouteNetwork L} {v : Θ → L → L → ℝ}
    (hv : IsLinearInParamsOn net v) (μ : ℝ) {τ : List L} (hτ : net.IsCompletePath τ) :
    ConvexOn ℝ Set.univ (fun θ ↦ pathUtility (v θ) τ / μ) :=
  (pathUtilityDivLinearMapOn hv μ hτ).convexOn convex_univ

/-- Concavity of `pathUtility (v θ) τ / μ` along complete $\tau$. -/
theorem concaveOn_univ_pathUtility_div_of_isCompletePath {net : RouteNetwork L}
    {v : Θ → L → L → ℝ} (hv : IsLinearInParamsOn net v) (μ : ℝ) {τ : List L}
    (hτ : net.IsCompletePath τ) : ConcaveOn ℝ Set.univ (fun θ ↦ pathUtility (v θ) τ / μ) :=
  (pathUtilityDivLinearMapOn hv μ hτ).concaveOn convex_univ

end PathUtilityLinearity

/-- Recursive Logit path choice probability over a finite path set $\Omega^n$. -/
noncomputable def rlPathSetChoiceProb (v : Θ → L → L → ℝ) (μ : ℝ) (Ω_n : Finset (List L))
    (τ : List L) (θ : Θ) : ℝ :=
  Real.exp (pathUtility (v θ) τ / μ) / ∑ τ' ∈ Ω_n, Real.exp (pathUtility (v θ) τ' / μ)

/-- Definitional expansion of `rlPathSetChoiceProb`. -/
theorem rlPathSetChoiceProb_def (v : Θ → L → L → ℝ) (μ : ℝ) (Ω_n : Finset (List L))
    (τ : List L) (θ : Θ) : rlPathSetChoiceProb v μ Ω_n τ θ =
      Real.exp (pathUtility (v θ) τ / μ) /
        ∑ τ' ∈ Ω_n, Real.exp (pathUtility (v θ) τ' / μ) := by rfl

/-- `rlPathSetChoiceProb` equals `Finset.softmax` of scaled path utilities over $\Omega^n$. -/
theorem rlPathSetChoiceProb_eq_softmax (v : Θ → L → L → ℝ) (μ : ℝ) (Ω_n : Finset (List L))
    (τ : List L) (θ : Θ) :
    rlPathSetChoiceProb v μ Ω_n τ θ = Ω_n.softmax (fun τ' ↦ pathUtility (v θ) τ' / μ) τ := by rfl

/-- Strict positivity of `rlPathSetChoiceProb` on nonempty $\Omega^n$. -/
theorem rlPathSetChoiceProb_pos (v : Θ → L → L → ℝ) (μ : ℝ) {Ω_n : Finset (List L)}
    (hΩ : Ω_n.Nonempty) (τ : List L) (θ : Θ) : 0 < rlPathSetChoiceProb v μ Ω_n τ θ :=
  Ω_n.softmax_pos hΩ (fun τ' ↦ pathUtility (v θ) τ' / μ) τ

/-- Normalization of `rlPathSetChoiceProb` over nonempty $\Omega^n$. -/
theorem sum_rlPathSetChoiceProb_eq_one (v : Θ → L → L → ℝ) (μ : ℝ) {Ω_n : Finset (List L)}
    (hΩ : Ω_n.Nonempty) (θ : Θ) : ∑ τ ∈ Ω_n, rlPathSetChoiceProb v μ Ω_n τ θ = 1 :=
  Ω_n.sum_softmax hΩ (fun τ' ↦ pathUtility (v θ) τ' / μ)

/-- Logarithmic decomposition of `rlPathSetChoiceProb` on nonempty $\Omega^n$. -/
theorem log_rlPathSetChoiceProb_eq (v : Θ → L → L → ℝ) (μ : ℝ) {Ω_n : Finset (List L)}
    (hΩ : Ω_n.Nonempty) (τ : List L) (θ : Θ) : Real.log (rlPathSetChoiceProb v μ Ω_n τ θ) =
      pathUtility (v θ) τ / μ - Ω_n.logSumExp (fun τ' ↦ pathUtility (v θ) τ' / μ) :=
  Ω_n.log_softmax hΩ (fun τ' ↦ pathUtility (v θ) τ' / μ) τ

/-- Unit-scale ($\mu = 1$) logarithmic RL path-set choice probability identity. -/
theorem log_rlPathSetChoiceProb_one_eq (v : Θ → L → L → ℝ) {Ω_n : Finset (List L)}
    (hΩ : Ω_n.Nonempty) (τ : List L) (θ : Θ) : Real.log (rlPathSetChoiceProb v 1 Ω_n τ θ) =
      pathUtility (v θ) τ - Real.log (∑ τ' ∈ Ω_n, Real.exp (pathUtility (v θ) τ')) := by
  simpa [Finset.logSumExp_def, div_one] using log_rlPathSetChoiceProb_eq v 1 hΩ τ θ

section PathSetConcavity

variable [AddCommGroup Θ] [Module ℝ Θ]

private theorem concaveOn_congr {S : Set Θ} {f g : Θ → ℝ} (hg : ConcaveOn ℝ S g)
    (h : Set.EqOn f g S) : ConcaveOn ℝ S f :=
  ⟨hg.1, fun _ hx _ hy _ _ ha hb hab ↦ by
    rw [h hx, h hy, h (hg.1 hx hy ha hb hab)]; exact hg.2 hx hy ha hb hab⟩

private theorem concaveOn_sum {ι : Type*} {S : Set Θ} (hS : Convex ℝ S) (s : Finset ι)
    (f : ι → Θ → ℝ) (hf : ∀ i ∈ s, ConcaveOn ℝ S (f i)) :
    ConcaveOn ℝ S (fun θ ↦ ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using concaveOn_const (0 : ℝ) hS
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Under `IsLinearInParams v` and nonempty $\Omega^n$, `Ω_n.logSumExp` is convex. -/
theorem convexOn_univ_logSumExp_pathUtility {v : Θ → L → L → ℝ} (hv : IsLinearInParams v)
    (μ : ℝ) {Ω_n : Finset (List L)} (hΩ : Ω_n.Nonempty) :
    ConvexOn ℝ Set.univ (fun θ ↦ Ω_n.logSumExp (fun τ' ↦ pathUtility (v θ) τ' / μ)) :=
  (Ω_n.convexOn_univ_logSumExp hΩ).comp_linearMap
    (LinearMap.pi (fun τ' ↦ pathUtilityDivLinearMap hv μ τ'))

/-- Convexity of `logSumExp` of complete-path utilities under `IsLinearInParamsOn`. -/
theorem convexOn_univ_logSumExp_pathUtility_of_isCompletePath {net : RouteNetwork L}
    {v : Θ → L → L → ℝ} (hv : IsLinearInParamsOn net v) (μ : ℝ) {Ω_n : Finset (List L)}
    (hΩ : Ω_n.Nonempty) (hcomp : ∀ τ' ∈ Ω_n, net.IsCompletePath τ') :
    ConvexOn ℝ Set.univ (fun θ ↦ Ω_n.logSumExp (fun τ' ↦ pathUtility (v θ) τ' / μ)) := by
  rw [show (fun θ ↦ Ω_n.logSumExp (fun τ' ↦ pathUtility (v θ) τ' / μ)) =
      fun θ ↦ (Finset.univ : Finset ↥Ω_n).logSumExp (fun τ' ↦ pathUtility (v θ) τ'.1 / μ) from
    funext fun θ ↦ by simp_rw [Finset.logSumExp_def, (Finset.sum_coe_sort Ω_n _).symm]]
  have hne : (Finset.univ : Finset ↥Ω_n).Nonempty :=
    let ⟨τ₀, hτ₀⟩ := hΩ; ⟨⟨τ₀, hτ₀⟩, Finset.mem_univ _⟩
  exact ((Finset.univ : Finset ↥Ω_n).convexOn_univ_logSumExp hne).comp_linearMap
    (LinearMap.pi fun τ' : ↥Ω_n ↦ pathUtilityDivLinearMapOn hv μ (hcomp τ'.1 τ'.2))

/-- Concavity of $\ln P(\tau \mid \boldsymbol{\theta})$ on `Set.univ`. -/
theorem concaveOn_univ_log_rlPathSetChoiceProb {v : Θ → L → L → ℝ} (hv : IsLinearInParams v)
    (μ : ℝ) {Ω_n : Finset (List L)} (hΩ : Ω_n.Nonempty) (τ : List L) :
    ConcaveOn ℝ Set.univ (fun θ ↦ Real.log (rlPathSetChoiceProb v μ Ω_n τ θ)) := by
  rw [show (fun θ ↦ Real.log (rlPathSetChoiceProb v μ Ω_n τ θ)) =
      (fun θ ↦ pathUtility (v θ) τ / μ) -
        (fun θ ↦ Ω_n.logSumExp (fun τ' ↦ pathUtility (v θ) τ' / μ)) from
    funext fun θ ↦ log_rlPathSetChoiceProb_eq v μ hΩ τ θ]
  exact (concaveOn_univ_pathUtility_div hv μ τ).sub (convexOn_univ_logSumExp_pathUtility hv μ hΩ)

/-- Concavity of $\widehat{R}$ in path-set form (`IsLinearInParams`). -/
theorem concaveOn_univ_sampledExpectedLogLikelihood_pathSet {v : Θ → L → L → ℝ}
    (hv : IsLinearInParams v) (μ : ℝ) {N S : ℕ} (K : Fin N → ℕ) (Ω_n : Fin N → Finset (List L))
    (hΩ : ∀ n, (Ω_n n).Nonempty) (τ : ∀ n, (Fin (K n) → Fin S) → List L)
    (p : ∀ n, Fin (K n) → Fin S → ℝ) (hp : ∀ n i s, 0 ≤ p n i s) :
    ConcaveOn ℝ Set.univ (fun θ ↦ ∑ n : Fin N, ∑ s : (Fin (K n) → Fin S),
      tupleSampleWeight (p n) s * Real.log (rlPathSetChoiceProb v μ (Ω_n n) (τ n s) θ)) :=
  concaveOn_sum convex_univ Finset.univ _ fun n _ ↦ concaveOn_sum convex_univ Finset.univ _
    fun s _ ↦ (concaveOn_univ_log_rlPathSetChoiceProb hv μ (hΩ n) (τ n s)).smul
      (tupleSampleWeight_nonneg (hp n) s)

end PathSetConcavity

/-- Log RL link choice probability $\ln P(a \mid k) = (v(a \mid k) + V(a) - V(k)) / \mu$. -/
theorem log_rlLinkProb_of_mem [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ) (μ : ℝ)
    (V : L → ℝ) {k a : L} (ha : a ∈ net.outgoing k) :
    Real.log (rlLinkProb net v μ V k a) = (v k a + V a - V k) / μ := by
  rw [rlLinkProb_def, ite_eq_left ha, Real.log_exp]

/-- Telescoping log RL path choice probability along a complete path $\sigma$. -/
theorem log_pathChoiceProb_rlLinkProb_eq [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : ℝ) (V : L → ℝ) {σ : List L} {k₀ k_T : L} {rest : List L} (hhead : σ = k₀ :: rest)
    (hlast : σ.getLast? = some k_T) (hσ : net.IsCompletePath σ) :
    Real.log (pathChoiceProb (rlLinkProb net v μ V) σ) =
      (pathUtility v σ + V k_T - V k₀) / μ := by
  rw [pathChoiceProb_rlLinkProb_eq_exp net v μ V hhead hlast hσ, Real.log_exp]

/-- Equivalence of Bellman RL and path-set choice probabilities when $V(d) = 0$. -/
theorem pathChoiceProb_rlLinkProb_eq_rlPathSetChoiceProb [DecidableEq L] (net : RouteNetwork L)
    (v : Θ → L → L → ℝ) (μ : ℝ) (V : Θ → L → ℝ) {Ω_n : Finset (List L)} {τ : List L} {k₀ : L}
    {rest : List L} (θ : Θ) (hhead : τ = k₀ :: rest) (hlast : τ.getLast? = some net.dest)
    (hτ : net.IsCompletePath τ) (hVd : V θ net.dest = 0)
    (hZ : rlExpValue μ (V θ) k₀ = ∑ τ' ∈ Ω_n, Real.exp (pathUtility (v θ) τ' / μ)) :
    pathChoiceProb (rlLinkProb net (v θ) μ (V θ)) τ = rlPathSetChoiceProb v μ Ω_n τ θ := by
  rw [pathChoiceProb_rlLinkProb_dest_eq_div net (v θ) μ (V θ) hhead hlast hτ hVd, hZ,
    rlPathSetChoiceProb_def]

section RLCapacityConcavity

variable [AddCommGroup Θ] [Module ℝ Θ]

/-- Convexity of scaled `logSumExp` of path utilities (`IsLinearInParams`). -/
theorem convexOn_univ_mul_logSumExp_pathUtility {v : Θ → L → L → ℝ} (hv : IsLinearInParams v)
    {μ : ℝ} (hμ : 0 < μ) {Ω_n : Finset (List L)} (hΩ : Ω_n.Nonempty) :
    ConvexOn ℝ Set.univ (fun θ ↦ μ * Ω_n.logSumExp (fun τ' ↦ pathUtility (v θ) τ' / μ)) :=
  (convexOn_univ_logSumExp_pathUtility hv μ hΩ).smul hμ.le

/-- Convexity of scaled `logSumExp` over complete paths (`IsLinearInParamsOn`). -/
theorem convexOn_univ_mul_logSumExp_pathUtility_of_isCompletePath {net : RouteNetwork L}
    {v : Θ → L → L → ℝ} (hv : IsLinearInParamsOn net v) {μ : ℝ} (hμ : 0 < μ)
    {Ω_n : Finset (List L)} (hΩ : Ω_n.Nonempty) (hcomp : ∀ τ' ∈ Ω_n, net.IsCompletePath τ') :
    ConvexOn ℝ Set.univ (fun θ ↦ μ * Ω_n.logSumExp (fun τ' ↦ pathUtility (v θ) τ' / μ)) :=
  (convexOn_univ_logSumExp_pathUtility_of_isCompletePath hv μ hΩ hcomp).smul hμ.le

/-- Convexity of `rlDAGValue net (v θ) μ k` on a finite reaching DAG. -/
theorem convexOn_univ_rlDAGValue [Fintype L] [DecidableEq L] (net : RouteNetwork L)
    (hacyc : net.toDigraph.IsAcyclic)
    (hreach : ∀ k, Relation.ReflTransGen net.toDigraph.Adj k net.dest) {v : Θ → L → L → ℝ}
    (hv : IsLinearInParamsOn net v) {μ : ℝ} (hμ : 0 < μ) (k : L) :
    ConvexOn ℝ Set.univ (fun θ ↦ rlDAGValue net (v θ) μ k) := by
  rw [show (fun θ ↦ rlDAGValue net (v θ) μ k) = fun θ ↦ μ *
      (completePathsToDest net k).logSumExp (fun τ ↦ pathUtility (v θ) τ / μ) from
    funext fun θ ↦ rlDAGValue_def net (v θ) μ k]
  exact convexOn_univ_mul_logSumExp_pathUtility_of_isCompletePath hv hμ
    (completePathsToDest_nonempty net hacyc (hreach k))
    (fun _ hτ ↦ (completePathsToDest_spec net hτ).2.2.2)

/-- Concavity of $\ln P(\sigma \mid \theta)$ on any convex parameter domain `S` (including
convergence domains of cyclic networks) under Bellman boundary and convex $V$ on `S`. -/
theorem concaveOn_log_pathChoiceProb_rlLinkProb [DecidableEq L] (net : RouteNetwork L)
    {v : Θ → L → L → ℝ} (hv : IsLinearInParamsOn net v) {μ : ℝ} (hμ : 0 < μ) (V : Θ → L → ℝ)
    (V_dest : ℝ) {S : Set Θ} (hS : Convex ℝ S) (hVd : ∀ θ ∈ S, V θ net.dest = V_dest) {σ : List L}
    {k₀ : L} (hhead : σ.head? = some k₀) (hlast : σ.getLast? = some net.dest)
    (hσ : net.IsCompletePath σ) (hV_conv : ConvexOn ℝ S (fun θ ↦ V θ k₀)) : ConcaveOn ℝ S
      (fun θ ↦ Real.log (pathChoiceProb (rlLinkProb net (v θ) μ (V θ)) σ)) := by
  rcases List.head?_eq_some_iff.mp hhead with ⟨rest, hσ_eq⟩
  refine concaveOn_congr
    ((((pathUtilityLinearMapOn hv hσ).concaveOn hS).add_const V_dest |>.sub hV_conv).smul
      (inv_nonneg.mpr hμ.le)) fun θ hθ ↦ ?_
  rw [log_pathChoiceProb_rlLinkProb_eq net (v θ) μ (V θ) hσ_eq hlast hσ, hVd θ hθ]
  simp only [Pi.sub_apply, Pi.add_apply, pathUtilityLinearMapOn_apply, smul_eq_mul, div_eq_inv_mul]

/-- Concavity of $\ln P(\sigma \mid \theta)$ on `Set.univ` under Bellman boundary and convex $V$. -/
theorem concaveOn_univ_log_pathChoiceProb_rlLinkProb [DecidableEq L] (net : RouteNetwork L)
    {v : Θ → L → L → ℝ} (hv : IsLinearInParamsOn net v) {μ : ℝ} (hμ : 0 < μ) (V : Θ → L → ℝ)
    (V_dest : ℝ) (hVd : ∀ θ, V θ net.dest = V_dest) {σ : List L} {k₀ : L}
    (hhead : σ.head? = some k₀) (hlast : σ.getLast? = some net.dest) (hσ : net.IsCompletePath σ)
    (hV_conv : ConvexOn ℝ Set.univ (fun θ ↦ V θ k₀)) : ConcaveOn ℝ Set.univ
      (fun θ ↦ Real.log (pathChoiceProb (rlLinkProb net (v θ) μ (V θ)) σ)) :=
  concaveOn_log_pathChoiceProb_rlLinkProb net hv hμ V V_dest convex_univ (fun θ _ ↦ hVd θ) hhead
    hlast hσ hV_conv

/-- Concavity of $\widehat{R}$ in Bellman form on an arbitrary convex parameter set `S` (covering
both DAGs and cyclic networks on their Bellman convergence domain). -/
theorem concaveOn_sampledExpectedLogLikelihood_rl [DecidableEq L] (net : RouteNetwork L)
    {v : Θ → L → L → ℝ} (hv : IsLinearInParamsOn net v) {μ : ℝ} (hμ : 0 < μ) (V : Θ → L → ℝ)
    (V_dest : ℝ) {S : Set Θ} (hS : Convex ℝ S) (hVd : ∀ θ ∈ S, V θ net.dest = V_dest) {N S' : ℕ}
    (σ : Fin N → List L) (γ : ∀ n, Fin (unconnectedLinkPairs net (σ n)).length → Fin S' → List L)
    (p : ∀ n, Fin (unconnectedLinkPairs net (σ n)).length → Fin S' → ℝ)
    (hp_nonneg : ∀ n i s, 0 ≤ p n i s) (hp_sum : ∀ n i, ∑ s : Fin S', p n i s = 1)
    (orig : Fin N → L) (hhead : ∀ n, (σ n).head? = some (orig n))
    (hlast : ∀ n, (σ n).getLast? = some net.dest)
    (hhead_gap : ∀ n i s, (γ n i s).head? = some ((unconnectedLinkPairs net (σ n)).get i).1)
    (hlast_gap : ∀ n i s, (γ n i s).getLast? = some ((unconnectedLinkPairs net (σ n)).get i).2)
    (hcomp_gap : ∀ n i s, net.IsCompletePath (γ n i s))
    (hV_conv : ∀ n, ConvexOn ℝ S (fun θ ↦ V θ (orig n))) : ConcaveOn ℝ S
      (fun θ ↦ sampledExpectedLogLikelihood (fun θ' ↦ rlLinkProb net (v θ') μ (V θ'))
        (fun n ↦ connectedLinkPairs net (σ n))
        (fun n ↦ (unconnectedLinkPairs net (σ n)).length) γ p θ) := by
  simp_rw [sampledExpectedLogLikelihood_eq_sum_tupleSampleWeight_completePath net v μ V σ γ p
    hp_sum hhead_gap hlast_gap hcomp_gap]
  refine concaveOn_sum hS Finset.univ _ fun n _ ↦ concaveOn_sum hS Finset.univ _ fun s _ ↦ ?_
  have hσ_ne : σ n ≠ [] := fun h ↦ by have hn := hhead n; rw [h] at hn; cases hn
  exact (concaveOn_log_pathChoiceProb_rlLinkProb net hv hμ V V_dest hS hVd
    ((head?_stitchIncompletePath net _ hσ_ne (fun i ↦ hhead_gap n i (s i))
      (fun i ↦ hlast_gap n i (s i))).trans (hhead n))
    ((getLast?_stitchIncompletePath net _ hσ_ne (fun i ↦ hhead_gap n i (s i))
      (fun i ↦ hlast_gap n i (s i))).trans (hlast n))
    (isCompletePath_stitchIncompletePath net _ (fun i ↦ hhead_gap n i (s i))
      (fun i ↦ hlast_gap n i (s i)) fun i ↦ hcomp_gap n i (s i))
    (hV_conv n)).smul (tupleSampleWeight_nonneg (hp_nonneg n) s)

/-- Concavity of $\widehat{R}$ on `Set.univ` in Bellman form via `stitchIncompletePath`. -/
theorem concaveOn_univ_sampledExpectedLogLikelihood_rl [DecidableEq L] (net : RouteNetwork L)
    {v : Θ → L → L → ℝ} (hv : IsLinearInParamsOn net v) {μ : ℝ} (hμ : 0 < μ) (V : Θ → L → ℝ)
    (V_dest : ℝ) (hVd : ∀ θ, V θ net.dest = V_dest) {N S : ℕ} (σ : Fin N → List L)
    (γ : ∀ n, Fin (unconnectedLinkPairs net (σ n)).length → Fin S → List L)
    (p : ∀ n, Fin (unconnectedLinkPairs net (σ n)).length → Fin S → ℝ)
    (hp_nonneg : ∀ n i s, 0 ≤ p n i s) (hp_sum : ∀ n i, ∑ s : Fin S, p n i s = 1)
    (orig : Fin N → L) (hhead : ∀ n, (σ n).head? = some (orig n))
    (hlast : ∀ n, (σ n).getLast? = some net.dest)
    (hhead_gap : ∀ n i s, (γ n i s).head? = some ((unconnectedLinkPairs net (σ n)).get i).1)
    (hlast_gap : ∀ n i s, (γ n i s).getLast? = some ((unconnectedLinkPairs net (σ n)).get i).2)
    (hcomp_gap : ∀ n i s, net.IsCompletePath (γ n i s))
    (hV_conv : ∀ n, ConvexOn ℝ Set.univ (fun θ ↦ V θ (orig n))) : ConcaveOn ℝ Set.univ
      (fun θ ↦ sampledExpectedLogLikelihood (fun θ' ↦ rlLinkProb net (v θ') μ (V θ'))
        (fun n ↦ connectedLinkPairs net (σ n))
        (fun n ↦ (unconnectedLinkPairs net (σ n)).length) γ p θ) :=
  concaveOn_sampledExpectedLogLikelihood_rl net hv hμ V V_dest convex_univ (fun θ _ ↦ hVd θ)
    σ γ p hp_nonneg hp_sum orig hhead hlast hhead_gap hlast_gap hcomp_gap hV_conv

/-- Concavity of $\widehat{R}$ when $V$ is a finite complete-path log-sum-exp. -/
theorem concaveOn_univ_sampledExpectedLogLikelihood_rl_of_logSumExp [DecidableEq L]
    (net : RouteNetwork L) {v : Θ → L → L → ℝ} (hv : IsLinearInParamsOn net v) {μ : ℝ}
    (hμ : 0 < μ) (V : Θ → L → ℝ) (V_dest : ℝ) (hVd : ∀ θ, V θ net.dest = V_dest) {N S : ℕ}
    (σ : Fin N → List L) (γ : ∀ n, Fin (unconnectedLinkPairs net (σ n)).length → Fin S → List L)
    (p : ∀ n, Fin (unconnectedLinkPairs net (σ n)).length → Fin S → ℝ)
    (hp_nonneg : ∀ n i s, 0 ≤ p n i s) (hp_sum : ∀ n i, ∑ s : Fin S, p n i s = 1)
    (orig : Fin N → L) (Ω_n : Fin N → Finset (List L)) (hΩ : ∀ n, (Ω_n n).Nonempty)
    (hΩ_comp : ∀ n, ∀ τ' ∈ Ω_n n, net.IsCompletePath τ')
    (hhead : ∀ n, (σ n).head? = some (orig n)) (hlast : ∀ n, (σ n).getLast? = some net.dest)
    (hhead_gap : ∀ n i s, (γ n i s).head? = some ((unconnectedLinkPairs net (σ n)).get i).1)
    (hlast_gap : ∀ n i s, (γ n i s).getLast? = some ((unconnectedLinkPairs net (σ n)).get i).2)
    (hcomp_gap : ∀ n i s, net.IsCompletePath (γ n i s))
    (hV_eq : ∀ θ n, V θ (orig n) =
      μ * (Ω_n n).logSumExp (fun τ' ↦ pathUtility (v θ) τ' / μ)) :
    ConcaveOn ℝ Set.univ (fun θ ↦ sampledExpectedLogLikelihood
      (fun θ' ↦ rlLinkProb net (v θ') μ (V θ')) (fun n ↦ connectedLinkPairs net (σ n))
      (fun n ↦ (unconnectedLinkPairs net (σ n)).length) γ p θ) :=
  concaveOn_univ_sampledExpectedLogLikelihood_rl net hv hμ V V_dest hVd σ γ p hp_nonneg hp_sum
    orig hhead hlast hhead_gap hlast_gap hcomp_gap fun n ↦
      (show (fun θ ↦ V θ (orig n)) = _ from funext fun θ ↦ hV_eq θ n) ▸
        convexOn_univ_mul_logSumExp_pathUtility_of_isCompletePath hv hμ (hΩ n) (hΩ_comp n)

private theorem satisfiesRLBellman_sub_const_of_withBoundary (net : RouteNetwork L)
    (v : L → L → ℝ) {μ : ℝ} (hμ : μ ≠ 0) (V_dest : ℝ) {V : L → ℝ}
    (hnet : net.HasNonemptyOutgoing) (hV : SatisfiesRLBellmanWithBoundary net v μ V_dest V) :
    SatisfiesRLBellman net v μ (fun k ↦ V k - V_dest) := by
  rw [satisfiesRLBellmanWithBoundary_iff] at hV; rw [satisfiesRLBellman_iff]
  refine ⟨fun k hk ↦ ?_, by rw [hV.2, sub_self]⟩
  have hsum : ∑ a ∈ net.outgoing k, Real.exp ((v k a + V a) / μ) =
      (∑ a ∈ net.outgoing k, Real.exp ((v k a + (V a - V_dest)) / μ)) *
        Real.exp (V_dest / μ) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hs_pos : 0 < ∑ a ∈ net.outgoing k, Real.exp ((v k a + (V a - V_dest)) / μ) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) (RouteNetwork.hasNonemptyOutgoing_iff.mp hnet k hk)
  rw [hV.1 k hk, rlBellmanRHS_eq_mul_log_sum_exp, rlBellmanRHS_eq_mul_log_sum_exp, hsum,
    Real.log_mul hs_pos.ne' (Real.exp_ne_zero _), Real.log_exp, mul_add, mul_div_cancel₀ _ hμ,
    add_sub_cancel_right]

/-- **Proposition 1 (general Bellman boundary)**: concavity of $\widehat{R}$ on a finite DAG. -/
theorem concaveOn_univ_sampledExpectedLogLikelihood_rl_of_bellman [Finite L] [DecidableEq L]
    (net : RouteNetwork L) (hacyc : net.toDigraph.IsAcyclic)
    (hreach : ∀ k, Relation.ReflTransGen net.toDigraph.Adj k net.dest) {v : Θ → L → L → ℝ}
    (hv : IsLinearInParamsOn net v) {μ : ℝ} (hμ : 0 < μ) (V : Θ → L → ℝ) (V_dest : ℝ)
    (hV : ∀ θ, SatisfiesRLBellmanWithBoundary net (v θ) μ V_dest (V θ)) {N S : ℕ}
    (σ : Fin N → List L) (γ : ∀ n, Fin (unconnectedLinkPairs net (σ n)).length → Fin S → List L)
    (p : ∀ n, Fin (unconnectedLinkPairs net (σ n)).length → Fin S → ℝ)
    (hp_nonneg : ∀ n i s, 0 ≤ p n i s) (hp_sum : ∀ n i, ∑ s : Fin S, p n i s = 1)
    (orig : Fin N → L) (hhead : ∀ n, (σ n).head? = some (orig n))
    (hlast : ∀ n, (σ n).getLast? = some net.dest)
    (hhead_gap : ∀ n i s, (γ n i s).head? = some ((unconnectedLinkPairs net (σ n)).get i).1)
    (hlast_gap : ∀ n i s, (γ n i s).getLast? = some ((unconnectedLinkPairs net (σ n)).get i).2)
    (hcomp_gap : ∀ n i s, net.IsCompletePath (γ n i s)) : ConcaveOn ℝ Set.univ
      (fun θ ↦ sampledExpectedLogLikelihood (fun θ' ↦ rlLinkProb net (v θ') μ (V θ'))
        (fun n ↦ connectedLinkPairs net (σ n))
        (fun n ↦ (unconnectedLinkPairs net (σ n)).length) γ p θ) := by
  have : Fintype L := Fintype.ofFinite L
  have hV_shift (θ : Θ) (k : L) : V θ k = rlDAGValue net (v θ) μ k + V_dest := by
    have hbell := satisfiesRLBellman_sub_const_of_withBoundary net (v θ) hμ.ne' V_dest
      (net.hasNonemptyOutgoing_of_reflTransGen_dest hreach) (hV θ)
    linarith [congrFun
      (eq_rlDAGValue_of_satisfiesRLBellman net hacyc hreach (v θ) hμ.ne' hbell) k]
  exact concaveOn_univ_sampledExpectedLogLikelihood_rl net hv hμ V V_dest
    (fun θ ↦ (satisfiesRLBellmanWithBoundary_iff.mp (hV θ)).2) σ γ p hp_nonneg hp_sum orig
    hhead hlast hhead_gap hlast_gap hcomp_gap fun n ↦
      (show (fun θ ↦ V θ (orig n)) = _ from funext fun θ ↦ hV_shift θ (orig n)) ▸
        (convexOn_univ_rlDAGValue net hacyc hreach hv hμ (orig n)).add_const V_dest

/-- **Proposition 1 (zero-terminal Bellman)**: concavity of $\widehat{R}$ on a finite DAG. -/
theorem concaveOn_univ_sampledExpectedLogLikelihood_rl_of_dag [Finite L] [DecidableEq L]
    (net : RouteNetwork L) (hacyc : net.toDigraph.IsAcyclic)
    (hreach : ∀ k, Relation.ReflTransGen net.toDigraph.Adj k net.dest) {v : Θ → L → L → ℝ}
    (hv : IsLinearInParamsOn net v) {μ : ℝ} (hμ : 0 < μ) (V : Θ → L → ℝ)
    (hV : ∀ θ, SatisfiesRLBellman net (v θ) μ (V θ)) {N S : ℕ} (σ : Fin N → List L)
    (γ : ∀ n, Fin (unconnectedLinkPairs net (σ n)).length → Fin S → List L)
    (p : ∀ n, Fin (unconnectedLinkPairs net (σ n)).length → Fin S → ℝ)
    (hp_nonneg : ∀ n i s, 0 ≤ p n i s) (hp_sum : ∀ n i, ∑ s : Fin S, p n i s = 1)
    (orig : Fin N → L) (hhead : ∀ n, (σ n).head? = some (orig n))
    (hlast : ∀ n, (σ n).getLast? = some net.dest)
    (hhead_gap : ∀ n i s, (γ n i s).head? = some ((unconnectedLinkPairs net (σ n)).get i).1)
    (hlast_gap : ∀ n i s, (γ n i s).getLast? = some ((unconnectedLinkPairs net (σ n)).get i).2)
    (hcomp_gap : ∀ n i s, net.IsCompletePath (γ n i s)) : ConcaveOn ℝ Set.univ
      (fun θ ↦ sampledExpectedLogLikelihood (fun θ' ↦ rlLinkProb net (v θ') μ (V θ'))
        (fun n ↦ connectedLinkPairs net (σ n))
        (fun n ↦ (unconnectedLinkPairs net (σ n)).length) γ p θ) :=
  concaveOn_univ_sampledExpectedLogLikelihood_rl_of_bellman net hacyc hreach hv hμ V 0
    (fun θ ↦ satisfiesRLBellman_def net (v θ) μ (V θ) ▸ hV θ) σ γ p hp_nonneg hp_sum orig
    hhead hlast hhead_gap hlast_gap hcomp_gap

/-- **Proposition 1 (`sampledExpectedLogLikelihoodFromProbs`)** on a finite DAG. -/
theorem concaveOn_univ_sampledExpectedLogLikelihoodFromProbs_rl_of_dag [Finite L] [DecidableEq L]
    (net : RouteNetwork L) (hacyc : net.toDigraph.IsAcyclic)
    (hreach : ∀ k, Relation.ReflTransGen net.toDigraph.Adj k net.dest) {v : Θ → L → L → ℝ}
    (hv : IsLinearInParamsOn net v) {μ : ℝ} (hμ : 0 < μ) (V : Θ → L → ℝ)
    (hV : ∀ θ, SatisfiesRLBellman net (v θ) μ (V θ)) {N S : ℕ} (σ : Fin N → List L)
    (γ : ∀ n, Fin (unconnectedLinkPairs net (σ n)).length → Fin S → List L)
    (W : ∀ n, Fin (unconnectedLinkPairs net (σ n)).length → Fin S → ℝ)
    (hW_nonneg : ∀ n i s, 0 ≤ W n i s) (hW_pos : ∀ n i, 0 < totalSampleProb (W n i))
    (orig : Fin N → L) (hhead : ∀ n, (σ n).head? = some (orig n))
    (hlast : ∀ n, (σ n).getLast? = some net.dest)
    (hhead_gap : ∀ n i s, (γ n i s).head? = some ((unconnectedLinkPairs net (σ n)).get i).1)
    (hlast_gap : ∀ n i s, (γ n i s).getLast? = some ((unconnectedLinkPairs net (σ n)).get i).2)
    (hcomp_gap : ∀ n i s, net.IsCompletePath (γ n i s)) : ConcaveOn ℝ Set.univ
      (fun θ ↦ sampledExpectedLogLikelihoodFromProbs (fun θ' ↦ rlLinkProb net (v θ') μ (V θ'))
        (fun n ↦ connectedLinkPairs net (σ n))
        (fun n ↦ (unconnectedLinkPairs net (σ n)).length) γ W θ) := by
  simp_rw [sampledExpectedLogLikelihoodFromProbs_eq_sampledExpectedLogLikelihood]
  exact concaveOn_univ_sampledExpectedLogLikelihood_rl_of_dag net hacyc hreach hv hμ V hV σ γ
    (fun n i ↦ normalizedSampleWeight (W n i))
    (sampledExpectedLogLikelihoodFromProbs_nonneg_weights hW_nonneg)
    (sampledExpectedLogLikelihoodFromProbs_sum_weights_eq_one hW_pos)
    orig hhead hlast hhead_gap hlast_gap hcomp_gap

/-- **Algorithm 1 E-step Proposition 1**: concavity at evaluated sample weights ($S > 0$). -/
theorem concaveOn_univ_sampledExpectedLogLikelihoodFromProbs_rl_of_dag_eval [Finite L]
    [DecidableEq L] (net : RouteNetwork L) (hacyc : net.toDigraph.IsAcyclic)
    (hreach : ∀ k, Relation.ReflTransGen net.toDigraph.Adj k net.dest) {v : Θ → L → L → ℝ}
    (hv : IsLinearInParamsOn net v) {μ : ℝ} (hμ : 0 < μ) (V : Θ → L → ℝ)
    (hV : ∀ θ, SatisfiesRLBellman net (v θ) μ (V θ)) {N S : ℕ} (hS : 0 < S) (θ_curr : Θ)
    (σ : Fin N → List L) (γ : ∀ n, Fin (unconnectedLinkPairs net (σ n)).length → Fin S → List L)
    (orig : Fin N → L) (hhead : ∀ n, (σ n).head? = some (orig n))
    (hlast : ∀ n, (σ n).getLast? = some net.dest)
    (hhead_gap : ∀ n i s, (γ n i s).head? = some ((unconnectedLinkPairs net (σ n)).get i).1)
    (hlast_gap : ∀ n i s, (γ n i s).getLast? = some ((unconnectedLinkPairs net (σ n)).get i).2)
    (hcomp_gap : ∀ n i s, net.IsCompletePath (γ n i s)) : ConcaveOn ℝ Set.univ
      (fun θ ↦ sampledExpectedLogLikelihoodFromProbs (fun θ' ↦ rlLinkProb net (v θ') μ (V θ'))
        (fun n ↦ connectedLinkPairs net (σ n))
        (fun n ↦ (unconnectedLinkPairs net (σ n)).length) γ
        (fun n i s ↦ pathChoiceProb (rlLinkProb net (v θ_curr) μ (V θ_curr)) (γ n i s)) θ) :=
  concaveOn_univ_sampledExpectedLogLikelihoodFromProbs_rl_of_dag net hacyc hreach hv hμ V hV σ γ _
    (fun _ _ _ ↦ pathChoiceProb_nonneg (rlLinkProb_nonneg net (v θ_curr) μ (V θ_curr)) _)
    (fun n i ↦ totalSampleProb_pos
      (fun _ ↦ pathChoiceProb_nonneg (rlLinkProb_nonneg net (v θ_curr) μ (V θ_curr)) _)
      ⟨⟨0, hS⟩, pathChoiceProb_rlLinkProb_pos net (v θ_curr) μ (V θ_curr)
        (hcomp_gap n i ⟨0, hS⟩)⟩)
    orig hhead hlast hhead_gap hlast_gap hcomp_gap

end RLCapacityConcavity

/-! ### 2. Non-Vacuity Witness on a Four-Link DAG Diamond Network -/

/-- Explicit 4-link DAG diamond route network on `Fin 4` (`0 → {1, 2} → 3 = dest`). -/
def emDiamondNetwork : RouteNetwork (Fin 4) where
  outgoing k := if k = 0 then {1, 2} else if k = 1 then {3} else if k = 2 then {3} else ∅
  dest := 3; outgoing_dest := by decide

/-- Definitional expansion of `emDiamondNetwork.outgoing`. -/
theorem emDiamondNetwork_outgoing (k : Fin 4) : emDiamondNetwork.outgoing k =
    if k = 0 then {1, 2} else if k = 1 then {3} else if k = 2 then {3} else ∅ := by rfl

/-- The absorbing destination link of `emDiamondNetwork` is `3`. -/
@[simp, grind =] theorem emDiamondNetwork_dest : emDiamondNetwork.dest = 3 := by rfl

/-- `emDiamondNetwork.toDigraph` is acyclic. -/
theorem emDiamondNetwork_isAcyclic : emDiamondNetwork.toDigraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_exists_equiv_fin]
  refine ⟨finCongr (Fintype.card_fin 4).symm, fun u v huv ↦ ?_⟩
  rw [RouteNetwork.toDigraph_adj] at huv
  fin_cases u <;> fin_cases v <;> simp [emDiamondNetwork_outgoing] at huv <;> decide

/-- Every link in `emDiamondNetwork` reaches `emDiamondNetwork.dest = 3`. -/
theorem emDiamondNetwork_reflTransGen_dest (k : Fin 4) :
    Relation.ReflTransGen emDiamondNetwork.toDigraph.Adj k emDiamondNetwork.dest := by
  have h13 : emDiamondNetwork.toDigraph.Adj 1 3 := by rw [RouteNetwork.toDigraph_adj]; decide
  fin_cases k <;> [exact .head (by rw [RouteNetwork.toDigraph_adj]; decide) (.single h13);
    exact .single h13; exact .single (by rw [RouteNetwork.toDigraph_adj]; decide); exact .refl]

/-- Linear-in-parameters deterministic link utility `v θ k a = θ • (-1)` on `emDiamondNetwork`. -/
def emDiamondUtility (θ : ℝ) (_ _ : Fin 4) : ℝ := θ • (-1 : ℝ)

/-- Definitional expansion of `emDiamondUtility`. -/
theorem emDiamondUtility_def (θ : ℝ) (k a : Fin 4) :
    emDiamondUtility θ k a = θ • (-1 : ℝ) := by rfl

/-- Pointwise evaluation of `emDiamondUtility`. -/
@[simp, grind =] theorem emDiamondUtility_apply (θ : ℝ) (k a : Fin 4) :
    emDiamondUtility θ k a = -θ := by simp [emDiamondUtility_def]

/-- `emDiamondUtility` satisfies `IsLinearInParamsOn emDiamondNetwork`. -/
theorem isLinearInParamsOn_emDiamondUtility :
    IsLinearInParamsOn emDiamondNetwork emDiamondUtility :=
  (show IsLinearInParams emDiamondUtility from fun _ _ ↦
    ⟨fun _ _ ↦ by simp only [emDiamondUtility_apply]; ring,
      fun _ _ ↦ by simp only [emDiamondUtility_apply]; ring⟩).isLinearInParamsOn _

/-- Single incomplete observation `[0, 3]` on `emDiamondNetwork`. -/
def emDiamondObs : Fin 1 → List (Fin 4) := fun _ ↦ [0, 3]

/-- Definitional expansion of `emDiamondObs`. -/
@[simp, grind =] theorem emDiamondObs_apply (n : Fin 1) : emDiamondObs n = [0, 3] := by rfl

/-- `emDiamondObs n` has a single unconnected pair `(0, 3)` and no connected pairs. -/
theorem unconnectedLinkPairs_emDiamondObs (n : Fin 1) :
    connectedLinkPairs emDiamondNetwork (emDiamondObs n) = [] ∧
      unconnectedLinkPairs emDiamondNetwork (emDiamondObs n) = [(0, 3)] := by
  have h30 : (3 : Fin 4) ∉ emDiamondNetwork.outgoing 0 := by decide
  rw [emDiamondObs_apply]
  exact ⟨by rw [connectedLinkPairs_cons_cons_of_notMem _ [] h30, connectedLinkPairs_singleton],
    by rw [unconnectedLinkPairs_cons_cons_of_notMem _ [] h30, unconnectedLinkPairs_singleton]⟩

/-- Two sampled complete filling paths `[0, 1, 3]` and `[0, 2, 3]` for the gap `(0, 3)`. -/
def emDiamondFillings (n : Fin 1) :
    Fin (unconnectedLinkPairs emDiamondNetwork (emDiamondObs n)).length → Fin 2 → List (Fin 4) :=
  fun _ s ↦ if s = 0 then [0, 1, 3] else [0, 2, 3]

/-- Evaluation of `emDiamondFillings`. -/
@[simp, grind =] theorem emDiamondFillings_apply (n : Fin 1)
    (i : Fin (unconnectedLinkPairs emDiamondNetwork (emDiamondObs n)).length) (s : Fin 2) :
    emDiamondFillings n i s = if s = 0 then [0, 1, 3] else [0, 2, 3] := by rfl

/-- Uniform sample weights $p_{n,i,s} = 1/2$ over the two filling paths of `emDiamondObs`. -/
noncomputable def emDiamondWeights (n : Fin 1) :
    Fin (unconnectedLinkPairs emDiamondNetwork (emDiamondObs n)).length → Fin 2 → ℝ :=
  fun _ _ ↦ (1 : ℝ) / 2

/-- Evaluation of `emDiamondWeights`. -/
@[simp, grind =] theorem emDiamondWeights_apply (n : Fin 1)
    (i : Fin (unconnectedLinkPairs emDiamondNetwork (emDiamondObs n)).length) (s : Fin 2) :
    emDiamondWeights n i s = (1 : ℝ) / 2 := by rfl

/-- Closed-form DAG RL value function on `emDiamondNetwork` with $\mu = 1$. -/
noncomputable def emDiamondValue (θ : ℝ) : Fin 4 → ℝ :=
  rlDAGValue emDiamondNetwork (emDiamondUtility θ) 1

/-- Definitional expansion of `emDiamondValue`. -/
theorem emDiamondValue_def (θ : ℝ) :
    emDiamondValue θ = rlDAGValue emDiamondNetwork (emDiamondUtility θ) 1 := by rfl

/-- Endpoint, completeness, and stitching verification for `emDiamondFillings`. -/
theorem emDiamondFillings_spec (n : Fin 1)
    (i : Fin (unconnectedLinkPairs emDiamondNetwork (emDiamondObs n)).length) (s : Fin 2) :
    (emDiamondFillings n i s).head? =
        some ((unconnectedLinkPairs emDiamondNetwork (emDiamondObs n)).get i).1 ∧
      (emDiamondFillings n i s).getLast? =
        some ((unconnectedLinkPairs emDiamondNetwork (emDiamondObs n)).get i).2 ∧
      emDiamondNetwork.IsCompletePath (emDiamondFillings n i s) := by
  have hget : (unconnectedLinkPairs emDiamondNetwork (emDiamondObs n)).get i = (0, 3) := by
    revert i; rw [(unconnectedLinkPairs_emDiamondObs n).2]; intro i; fin_cases i; rfl
  rw [hget, emDiamondFillings_apply]; fin_cases s <;>
    exact ⟨rfl, rfl, (emDiamondNetwork.isCompletePath_cons_cons_iff _ _ [3]).mpr
      ⟨by decide, (emDiamondNetwork.isCompletePath_cons_cons_iff _ 3 []).mpr
        ⟨by decide, emDiamondNetwork.isCompletePath_singleton 3⟩⟩⟩

/-- **Non-vacuity witness for Proposition 1** on `emDiamondNetwork`. -/
theorem nonvacuity_concaveOn_univ_sampledExpectedLogLikelihood_rl_of_dag :
    emDiamondNetwork.IsIncompletePath (emDiamondObs 0) ∧ emDiamondNetwork.toDigraph.IsAcyclic ∧
      (∀ k, Relation.ReflTransGen emDiamondNetwork.toDigraph.Adj k emDiamondNetwork.dest) ∧
      IsLinearInParamsOn emDiamondNetwork emDiamondUtility ∧
      (∀ θ : ℝ, SatisfiesRLBellman emDiamondNetwork (emDiamondUtility θ) 1 (emDiamondValue θ)) ∧
      (∀ n, (emDiamondObs n).head? = some 0 ∧
        (emDiamondObs n).getLast? = some emDiamondNetwork.dest) ∧
      (∀ n i s, 0 ≤ emDiamondWeights n i s) ∧ (∀ n i, ∑ s : Fin 2, emDiamondWeights n i s = 1) ∧
      ConcaveOn ℝ Set.univ (fun θ : ℝ ↦ sampledExpectedLogLikelihood
        (fun θ' ↦ rlLinkProb emDiamondNetwork (emDiamondUtility θ') 1 (emDiamondValue θ'))
        (fun n ↦ connectedLinkPairs emDiamondNetwork (emDiamondObs n))
        (fun n ↦ (unconnectedLinkPairs emDiamondNetwork (emDiamondObs n)).length)
        emDiamondFillings emDiamondWeights θ) := by
  have hbell (θ : ℝ) := satisfiesRLBellman_rlDAGValue emDiamondNetwork emDiamondNetwork_isAcyclic
    emDiamondNetwork_reflTransGen_dest (emDiamondUtility θ) one_ne_zero
  exact ⟨by rw [isIncompletePath_iff_unconnectedLinkPairs_ne_nil,
        (unconnectedLinkPairs_emDiamondObs 0).2]; exact List.cons_ne_nil _ _,
    emDiamondNetwork_isAcyclic, emDiamondNetwork_reflTransGen_dest,
    isLinearInParamsOn_emDiamondUtility, hbell, fun _ ↦ ⟨rfl, rfl⟩,
    fun _ _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
    concaveOn_univ_sampledExpectedLogLikelihood_rl_of_dag emDiamondNetwork
      emDiamondNetwork_isAcyclic emDiamondNetwork_reflTransGen_dest
      isLinearInParamsOn_emDiamondUtility one_pos emDiamondValue hbell emDiamondObs
      emDiamondFillings emDiamondWeights (fun _ _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
      (fun _ ↦ 0) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun n i s ↦ (emDiamondFillings_spec n i s).1)
      (fun n i s ↦ (emDiamondFillings_spec n i s).2.1)
      (fun n i s ↦ (emDiamondFillings_spec n i s).2.2)⟩

end

end Papers.arxiv_2204_12992
