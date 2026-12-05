module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mancho Manev, "Yamabe Solitons on Conformal
   Almost Contact Complex Riemannian Manifolds with Vertical Torse-Forming Vector Field",
   arXiv:2212.10982 (v1), https://arxiv.org/abs/2212.10982, DOI:
   https://doi.org/10.3390/axioms12010044. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10982.AccRLeeForms

/-!
# Yamabe Solitons on accR Manifolds with Vertical Torse-Forming Vector Field

Formalization of Section 3 of Manev (`arXiv:2212.10982v1`): Yamabe solitons on almost contact
B-metric manifolds (`\label{YS}`), vertical torse-forming vector fields `ϑ = k ξ` and their GMG
class restriction (`\label{tf-v}`–`\label{Lee-tf-F5}`), transformed fundamental tensor `F̄` and
Lie derivative `𝓛_{ξ̄} ḡ` for `𝓕₅`-manifolds (`\label{ff5}`–`\label{Lxi0}`), and the main
characterization theorem (`\label{thm:F0-YS}`) together with its `φ`-holomorphic `𝓕₀` corollary.

## Main declarations

- **Yamabe solitons (`\label{YS}`)**:
  `IsYamabeSoliton`, `isYamabeSoliton_def`, `isYamabeSoliton_iff`, `IsYamabeSolitonReeb`,
  `isYamabeSolitonReeb_def`, `isYamabeSolitonReeb_iff`,
  `isYamabeSoliton_iff_isRicciSoliton_of_isEinstein`.
- **Vertical torse-forming vector fields (`\label{tf-v}`–`\label{Lee-tf-F5}`)**:
  `IsVerticalTorseForming`, `isVerticalTorseForming_def`, `isVerticalTorseForming_iff`,
  `verticalTorseForming_k_eq_η`, `verticalTorseForming_mvfderiv_k`,
  `verticalTorseForming_isTorseFormingReeb`, `verticalTorseForming_covDerivEta_eq`,
  `verticalTorseForming_tensorF_ξ`, `verticalTorseForming_tensorF_ξ_props`,
  `verticalTorseForming_leeForms`, `verticalTorseForming_gmgClassSet`,
  `verticalTorseForming_eq_four_of_basicClass`, `isF5_verticalTorseForming_leeForms`.
- **`𝓕₅`-manifolds under accR transformation (`\label{ff5}`–`\label{Lxi0}`)**:
  `accRLambda`, `accRLambda_def`, `accRLambda_apply`, `accRMu`, `accRMu_def`, `accRMu_apply`,
  `accRTransform_tensorF_of_isF5`, `accRTransform_metric_cov_ξ`,
  `accRTransform_metric_cov_ξ_bar`, `accRAlpha_barξ`, `accRBeta_barξ`,
  `accRTransform_lieDerivMetric_ξ`.
- **Main theorem & `φ`-holomorphic corollary (`\label{thm:F0-YS}`–`\label{F1}`)**:
  `IsPhiHolomorphicPair`, `isPhiHolomorphicPair_def`, `isPhiHolomorphicPair_iff`,
  `accRTransform_tensorF_bar_form`, `accRTransform_leeForms_isF5`,
  `accRTransform_isKillingField_ξ_iff`, `accRTransform_isF1_of_killing`,
  `thm_F0_YS_forward`, `thm_F0_YS_iff`, `thm_F0_YS_corollary_isF0`,
  `thm_F0_YS_horizontal_vertical_const`, `counterexample_thm_F0_YS_converse`.

## Source correspondence

- `main.tex` (`arXiv:2212.10982v1`, Section 3):
  - `\label{YS}`: `IsYamabeSoliton`, `IsYamabeSolitonReeb`,
    `isYamabeSoliton_iff_isRicciSoliton_of_isEinstein`.
  - `\label{tf-v}`, `\label{vert}`, `\label{dkxxi}`, `\label{dk}`, `\label{nxi}`:
    `IsVerticalTorseForming`, `verticalTorseForming_k_eq_η`, `verticalTorseForming_mvfderiv_k`,
    `verticalTorseForming_isTorseFormingReeb`.
  - `\label{Fxyxi}`, `\label{Fxi-prop}`, `\label{Lee}`, `\label{Lee-tf}`, `\label{Lee-tf-F5}`:
    `verticalTorseForming_covDerivEta_eq`, `verticalTorseForming_tensorF_ξ`,
    `verticalTorseForming_tensorF_ξ_props`, `verticalTorseForming_leeForms`,
    `verticalTorseForming_gmgClassSet`, `verticalTorseForming_eq_four_of_basicClass`,
    `isF5_verticalTorseForming_leeForms`.
  - `\label{ff5}`, `\label{xi0}`, `\label{xi0bar}`, `\label{albtxi}`, `\label{Lxi0}`:
    `accRLambda`, `accRMu`, `accRTransform_tensorF_of_isF5`, `accRTransform_metric_cov_ξ`,
    `accRTransform_metric_cov_ξ_bar`, `accRAlpha_barξ`, `accRBeta_barξ`,
    `accRTransform_lieDerivMetric_ξ`.
  - `\label{thm:F0-YS}` (`\label{F5-YS-uv}`, `\label{dw}`, `\label{F0F1-YS}`, `\label{Lxi00}`,
    `\label{tsDw}`, `\label{tausigma}`, `\label{ff5=}`, `\label{tataAB}`, `\label{tataAB=}`,
    `\label{tataAB==}`, `\label{ff0bar2}`, `\label{F1}`):
    `thm_F0_YS_forward`, `thm_F0_YS_iff`, `thm_F0_YS_corollary_isF0`,
    `thm_F0_YS_horizontal_vertical_const`, `counterexample_thm_F0_YS_converse`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2212_10982

open TauCeti.Manifold

section YamabeSolitonDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (S : AlmostContactBMetricStructure I M)

/-- A pseudo-Riemannian metric `g` on an almost contact B-metric manifold generates a
**Yamabe soliton** with potential vector field `V` and soliton constant `σ : ℝ` if
`(1 / 2) 𝓛_V g = (τ - σ) g`, where `τ` is the scalar curvature of `g`. -/
def IsYamabeSoliton (V : Π x : M, TangentSpace I x) (σ : ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    (1 / 2 : ℝ) * S.metric.lieDerivMetric S.cov V x u v =
      (S.scalarCurvature x - σ) * S.metric x u v

theorem isYamabeSoliton_def (V : Π x : M, TangentSpace I x) (σ : ℝ) :
    IsYamabeSoliton S V σ ↔
      ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) * S.metric.lieDerivMetric S.cov V x u v =
          (S.scalarCurvature x - σ) * S.metric x u v :=
  Iff.rfl

@[simp, grind =] theorem isYamabeSoliton_iff (V : Π x : M, TangentSpace I x) (σ : ℝ) :
    IsYamabeSoliton S V σ ↔
      ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) * S.metric.lieDerivMetric S.cov V x u v =
          (S.scalarCurvature x - σ) * S.metric x u v :=
  Iff.rfl

/-- A **Yamabe soliton with potential the Reeb vector field `ξ`** and soliton constant `σ : ℝ`:
`(1 / 2) 𝓛_ξ g = (τ - σ) g`. -/
def IsYamabeSolitonReeb (σ : ℝ) : Prop :=
  IsYamabeSoliton S S.ξ σ

theorem isYamabeSolitonReeb_def (σ : ℝ) :
    IsYamabeSolitonReeb S σ ↔ IsYamabeSoliton S S.ξ σ :=
  Iff.rfl

@[simp, grind =] theorem isYamabeSolitonReeb_iff (σ : ℝ) :
    IsYamabeSolitonReeb S σ ↔
      ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) * S.metric.lieDerivMetric S.cov S.ξ x u v =
          (S.scalarCurvature x - σ) * S.metric x u v :=
  Iff.rfl

/-- Bridge to `TauCeti.Manifold.AlmostContactBMetricStructure.IsRicciSoliton`: on an Einstein
almost contact B-metric manifold (`Ric = c g`), a Yamabe soliton with potential `V` and constant
`σ` is equivalent to a Ricci soliton with potential `V` and constant
`σ - (2n + 2) c`. -/
theorem isYamabeSoliton_iff_isRicciSoliton_of_isEinstein {c : ℝ} (hE : S.IsEinstein c)
    (V : Π x : M, TangentSpace I x) (σ : ℝ) :
    IsYamabeSoliton S V σ ↔
      S.IsRicciSoliton V (σ - (2 * (S.halfDim : ℝ) + 2) * c) := by
  simp only [isYamabeSoliton_iff, S.isRicciSoliton_iff]
  refine forall₃_congr fun x u v ↦ ?_
  have hric : S.cov.ricciTensor x u v = c * S.metric x u v :=
    (S.isEinstein_iff c).mp hE x u v
  have htau : S.scalarCurvature x = (2 * (S.halfDim : ℝ) + 1) * c := by
    linarith [((S.isEinstein_def c).mp hE).scalarCurvature_eq x]
  rw [hric, htau]
  constructor <;> intro h <;> linarith

end YamabeSolitonDefs

section VerticalTorseForming

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

/-- A vector field `ϑ` on an almost contact B-metric manifold is **vertical torse-forming** with
conformal scalar `f`, nowhere-vanishing vertical scale `k`, and generating `1`-form `γ` if
`∇_x ϑ = f x + γ(x) ϑ` and `ϑ = k ξ` with `k` smooth and nowhere zero. -/
def IsVerticalTorseForming (ϑ : Π x : M, TangentSpace I x)
    (f k : M → ℝ) (γ : ∀ x : M, Module.Dual ℝ (TangentSpace I x)) : Prop :=
  S.IsTorseFormingField ϑ f γ ∧
    (∀ x : M, ϑ x = k x • S.ξ x) ∧
    (∀ x : M, k x ≠ 0) ∧
    ContMDiff I 𝓘(ℝ) ∞ k

theorem isVerticalTorseForming_def (ϑ : Π x : M, TangentSpace I x)
    (f k : M → ℝ) (γ : ∀ x : M, Module.Dual ℝ (TangentSpace I x)) :
    IsVerticalTorseForming S ϑ f k γ ↔
      S.IsTorseFormingField ϑ f γ ∧
        (∀ x : M, ϑ x = k x • S.ξ x) ∧
        (∀ x : M, k x ≠ 0) ∧
        ContMDiff I 𝓘(ℝ) ∞ k :=
  Iff.rfl

@[simp, grind =] theorem isVerticalTorseForming_iff (ϑ : Π x : M, TangentSpace I x)
    (f k : M → ℝ) (γ : ∀ x : M, Module.Dual ℝ (TangentSpace I x)) :
    IsVerticalTorseForming S ϑ f k γ ↔
      S.IsTorseFormingField ϑ f γ ∧
        (∀ x : M, ϑ x = k x • S.ξ x) ∧
        (∀ x : M, k x ≠ 0) ∧
        ContMDiff I 𝓘(ℝ) ∞ k :=
  Iff.rfl

variable {S} {ϑ : Π x : M, TangentSpace I x} {f k : M → ℝ}
  {γ : ∀ x : M, Module.Dual ℝ (TangentSpace I x)}

/-- For `ϑ = k ξ`, `k = η(ϑ)` (`\label{vert}`). -/
theorem verticalTorseForming_k_eq_η (h : IsVerticalTorseForming S ϑ f k γ) (x : M) :
    k x = S.η x (ϑ x) := by
  rw [h.2.1 x, map_smul, smul_eq_mul, S.η_ξ, mul_one]

/-- Differential identity `dk(x) = f η(x) + k γ(x)` (`\label{dk}`). -/
theorem verticalTorseForming_mvfderiv_k (h : IsVerticalTorseForming S ϑ f k γ) (x : M)
    (u : TangentSpace I x) :
    mvfderiv I k x u = f x * S.η x u + k x * γ x u := by
  have hk_d : MDiffAt k x := (h.2.2.2 x).mdifferentiableAt (by simp)
  have hξ_d : MDiffAt (T% S.ξ) x := S.mdifferentiableAt_ξ x
  have hcov_k : S.cov ϑ x u = mvfderiv I k x u • S.ξ x + k x • S.cov S.ξ x u := by
    have heq : ϑ = k • S.ξ := funext h.2.1
    rw [heq, S.cov.isCovariantDerivativeOnUniv.leibniz hξ_d hk_d (Set.mem_univ x)]
    simp [add_comm]
  have htf := (S.isTorseFormingField_iff _ _ _).mp h.1 x u
  rw [hcov_k, h.2.1 x] at htf
  have hη := congrArg (S.η x) htf
  simp only [map_add, map_smul, smul_eq_mul, S.η_ξ, mul_one, S.η_cov_ξ, mul_zero, add_zero] at hη
  linarith

/-- The Reeb vector field `ξ` of an accR manifold with a vertical torse-forming vector field
`ϑ = k ξ` is torse-forming with generator `f / k`: `∇_u ξ = -(f / k) φ² u` (`\label{nxi}`). -/
theorem verticalTorseForming_isTorseFormingReeb (h : IsVerticalTorseForming S ϑ f k γ) :
    S.IsTorseFormingReeb (fun x ↦ f x / k x) := by
  rw [S.isTorseFormingReeb_iff]
  intro x u
  have hk_d : MDiffAt k x := (h.2.2.2 x).mdifferentiableAt (by simp)
  have hξ_d : MDiffAt (T% S.ξ) x := S.mdifferentiableAt_ξ x
  have hcov_k : S.cov ϑ x u = mvfderiv I k x u • S.ξ x + k x • S.cov S.ξ x u := by
    have heq : ϑ = k • S.ξ := funext h.2.1
    rw [heq, S.cov.isCovariantDerivativeOnUniv.leibniz hξ_d hk_d (Set.mem_univ x)]
    simp [add_comm]
  have htf := (S.isTorseFormingField_iff _ _ _).mp h.1 x u
  rw [hcov_k, h.2.1 x, verticalTorseForming_mvfderiv_k h x u] at htf
  have hk0 : k x ≠ 0 := h.2.2.1 x
  have hscaled : k x • S.cov S.ξ x u = k x • (-(f x / k x) • S.φ x (S.φ x u)) := by
    rw [S.φ_apply_φ, smul_smul, mul_neg, mul_div_cancel₀ _ hk0]
    have hrhs : (-f x) • (-u + S.η x u • S.ξ x) =
        (f x • u + γ x u • k x • S.ξ x) - (f x * S.η x u + k x * γ x u) • S.ξ x := by
      rw [smul_smul, mul_comm (γ x u) (k x)]
      module
    rw [hrhs, ← htf]
    module
  exact smul_right_injective _ hk0 hscaled

/-- Covariant derivative of `η` and fundamental tensor `F(u, v, ξ)` for a vertical torse-forming
vector field (`\label{Fxyxi}`). -/
theorem verticalTorseForming_covDerivEta_eq (h : IsVerticalTorseForming S ϑ f k γ)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ S.η y (Y y)) x u - S.η x (S.cov Y x u) =
      -(f x / k x) * S.metric x (S.φ x u) (S.φ x (Y x)) :=
  (S.isTorseFormingReeb_iff_covDerivEta (fun y ↦ f y / k y)).1
    (verticalTorseForming_isTorseFormingReeb h) Y x u hY

/-- Fundamental tensor evaluation `F(u, v, ξ) = -(f / k) g(u, φ v)` (`\label{Fxyxi}`). -/
theorem verticalTorseForming_tensorF_ξ (h : IsVerticalTorseForming S ϑ f k γ) (x : M)
    (u v : TangentSpace I x) :
    S.tensorF x u v (S.ξ x) = -(f x / k x) * S.metric x u (S.φ x v) := by
  have htf := (S.isTorseFormingReeb_iff _).mp (verticalTorseForming_isTorseFormingReeb h) x u
  rw [S.tensorF_apply_ξ_eq, htf, S.φ_apply_φ, map_smul, smul_apply, smul_eq_mul,
    map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply, smul_eq_mul,
    S.metric_ξ_apply, S.η_φ]
  ring

/-- Symmetry and `φ`-invariance identities for `F(·, ·, ξ)` (`\label{Fxi-prop}`). -/
theorem verticalTorseForming_tensorF_ξ_props (h : IsVerticalTorseForming S ϑ f k γ) (x : M)
    (u v : TangentSpace I x) :
    S.tensorF x u v (S.ξ x) = S.tensorF x v u (S.ξ x) ∧
      S.tensorF x u v (S.ξ x) = -S.tensorF x (S.φ x u) (S.φ x v) (S.ξ x) ∧
      S.tensorF x u v (S.ξ x) = S.tensorF x (S.φ x (S.φ x u)) (S.φ x (S.φ x v)) (S.ξ x) := by
  have h1 : S.tensorF x u v (S.ξ x) = S.tensorF x v u (S.ξ x) := by
    rw [verticalTorseForming_tensorF_ξ h, verticalTorseForming_tensorF_ξ h,
      S.metric.apply_comm x u, S.metric_φ_apply]
  have h2_of (a b : TangentSpace I x) :
      S.tensorF x a b (S.ξ x) = -S.tensorF x (S.φ x a) (S.φ x b) (S.ξ x) := by
    rw [verticalTorseForming_tensorF_ξ h, verticalTorseForming_tensorF_ξ h,
      S.metric_φ_φ', S.η_φ, mul_zero, add_zero]
    ring
  have h2 := h2_of u v
  have h2' := h2_of (S.φ x u) (S.φ x v)
  have h3 : S.tensorF x u v (S.ξ x) = S.tensorF x (S.φ x (S.φ x u)) (S.φ x (S.φ x v)) (S.ξ x) := by
    linarith
  exact ⟨h1, h2, h3⟩

/-- Lee-form identities for an accR manifold with a vertical torse-forming vector field
(`\label{Lee}`, `\label{Lee-tf}`). -/
theorem verticalTorseForming_leeForms (h : IsVerticalTorseForming S ϑ f k γ) (x : M)
    (z : TangentSpace I x) :
    S.leeFormTheta x (S.ξ x) = 0 ∧
      S.leeFormThetaStar x (S.ξ x) = 2 * (S.halfDim : ℝ) * (f x / k x) ∧
      S.leeFormOmega x = 0 ∧
      S.leeFormTheta x z = -S.leeFormTheta x (S.φ x (S.φ x z)) ∧
      S.leeFormThetaStar x z =
        -S.leeFormThetaStar x (S.φ x (S.φ x z)) +
          2 * (S.halfDim : ℝ) * (f x / k x) * S.η x z := by
  have htf := verticalTorseForming_isTorseFormingReeb h
  have hθξ : S.leeFormTheta x (S.ξ x) = 0 := htf.leeFormTheta_ξ_eq_zero x
  have hθsξ : S.leeFormThetaStar x (S.ξ x) = 2 * (S.halfDim : ℝ) * (f x / k x) :=
    htf.leeFormThetaStar_ξ_eq x
  have hω : S.leeFormOmega x = 0 := htf.leeFormOmega_eq_zero x
  have hθφφ : S.leeFormTheta x z = -S.leeFormTheta x (S.φ x (S.φ x z)) := by
    rw [S.φ_apply_φ, map_add, map_neg, map_smul, hθξ, smul_zero, add_zero, neg_neg]
  have hθsφφ : S.leeFormThetaStar x z =
      -S.leeFormThetaStar x (S.φ x (S.φ x z)) +
        2 * (S.halfDim : ℝ) * (f x / k x) * S.η x z := by
    rw [S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul, hθsξ]
    ring
  exact ⟨hθξ, hθsξ, hω, hθφφ, hθsφφ⟩

/-- Any accR manifold with a vertical torse-forming vector field belongs to the direct sum
`𝓕₁ ⊕ 𝓕₂ ⊕ 𝓕₃ ⊕ 𝓕₅ ⊕ 𝓕₁₀`. -/
theorem verticalTorseForming_gmgClassSet (h : IsVerticalTorseForming S ϑ f k γ) :
    S.IsInGMGClassSet {0, 1, 2, 4, 9} :=
  S.isInGMGClassSet_of_torseForming
    ((S.isTorseFormingReeb_iff _).mp (verticalTorseForming_isTorseFormingReeb h))

/-- Among the 11 basic GMG classes (`halfDim ≥ 1`), only `𝓕₅` (`j = 4`) can contain an accR
manifold with a non-parallel vertical torse-forming vector field (`∃ x, f x ≠ 0`). -/
theorem verticalTorseForming_eq_four_of_basicClass (hn : 1 ≤ S.halfDim)
    (h : IsVerticalTorseForming S ϑ f k γ) {j : Fin 11} (hj : S.IsGMGBasicClass j)
    (hf : ∃ x : M, f x ≠ 0) :
    j = 4 := by
  refine S.eq_four_of_isGMGBasicClass_of_torseForming hn
    ((S.isTorseFormingReeb_iff _).mp (verticalTorseForming_isTorseFormingReeb h)) hj ?_
  obtain ⟨x, hfx⟩ := hf
  exact ⟨x, div_ne_zero hfx (h.2.2.1 x)⟩

/-- On an `𝓕₅`-manifold with a vertical torse-forming vector field (`halfDim ≥ 1`), the Lee
forms satisfy `θ = 0`, `θ^*(z) = 2n (f / k) η(z)`, and `ω = 0` (`\label{Lee-tf-F5}`). -/
theorem isF5_verticalTorseForming_leeForms (h5 : S.IsF5) (_hn : 1 ≤ S.halfDim)
    (h : IsVerticalTorseForming S ϑ f k γ) (x : M) (z : TangentSpace I x) :
    S.leeFormTheta x z = 0 ∧
      S.leeFormThetaStar x z = 2 * (S.halfDim : ℝ) * (f x / k x) * S.η x z ∧
      S.leeFormOmega x = 0 := by
  have ⟨_, hθsξ, hω, _, _⟩ := verticalTorseForming_leeForms h x z
  have h5_eval (a b c : TangentSpace I x) :
      S.tensorF x a b c =
        -(S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) *
          (S.metric x a (S.φ x b) * S.η x c + S.metric x a (S.φ x c) * S.η x b) := by
    have h0 := (S.isF5_iff.mp h5) x a b c
    simp only [S.gmgComponent_four] at h0
    exact h0
  have hθ : S.leeFormTheta x z = 0 := by
    rw [S.leeFormTheta_def]
    have h0 : LinearMap.BilinForm.comp (LinearMap.mk₂ ℝ (fun a b ↦ S.tensorF x a b z)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) (S.horizProj x) (S.horizProj x) =
        (-(S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) * S.η x z) •
          (S.metric x).toBilinForm.compRight (S.φ x) := by
      ext a b
      change S.tensorF x (S.horizProj x a) (S.horizProj x b) z =
        (-(S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) * S.η x z) *
          S.metric x a (S.φ x b)
      rw [h5_eval, S.η_horizProj, mul_zero, add_zero, S.φ_horizProj, S.horizProj_apply,
        map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, S.metric_ξ_apply, S.η_φ,
        mul_zero, sub_zero]
      ring
    rw [h0, LinearMap.BilinForm.metricTrace_smul,
      LinearMap.BilinForm.metricTrace_compRight (S.metric.symm x), S.φ_def,
      (S.toAlmostContact x).trace_φ_eq_zero, mul_zero]
  have hθs_horiz : S.leeFormThetaStar x (S.horizProj x z) = 0 := by
    rw [S.leeFormThetaStar_def]
    have h0 : LinearMap.BilinForm.compRight
        (LinearMap.mk₂ ℝ (fun a b ↦ S.tensorF x a b (S.horizProj x z))
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) (S.φ x) = 0 := by
      ext a b
      change S.tensorF x a (S.φ x b) (S.horizProj x z) = 0
      rw [h5_eval, S.η_horizProj, S.η_φ]
      ring
    rw [h0, LinearMap.BilinForm.metricTrace_zero]
  have hθs : S.leeFormThetaStar x z = 2 * (S.halfDim : ℝ) * (f x / k x) * S.η x z := by
    conv_lhs => rw [← S.horizProj_add_smul_ξ x z]
    rw [map_add, map_smul, smul_eq_mul, hθs_horiz, hθsξ, zero_add]
    ring
  exact ⟨hθ, hθs, hω⟩

end VerticalTorseForming

section ClassF5AccR

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M) (u v f k : M → ℝ)

/-- Auxiliary `1`-form `λ(Z) = cos(2v) α(Z) + sin(2v) (β(Z) + (f/k) η(Z))` (`\label{ff5}`). -/
@[expose] def accRLambda (x : M) : TangentSpace I x →ₗ[ℝ] ℝ :=
  Real.cos (2 * v x) • accRAlpha S u v x +
    Real.sin (2 * v x) • (accRBeta S u v x + (f x / k x) • S.η x)

/-- Auxiliary `1`-form `μ(Z) = cos(2v) (β(Z) + (f/k) η(Z)) - sin(2v) α(Z)` (`\label{ff5}`). -/
@[expose] def accRMu (x : M) : TangentSpace I x →ₗ[ℝ] ℝ :=
  Real.cos (2 * v x) • (accRBeta S u v x + (f x / k x) • S.η x) -
    Real.sin (2 * v x) • accRAlpha S u v x

theorem accRLambda_def (x : M) :
    accRLambda S u v f k x =
      Real.cos (2 * v x) • accRAlpha S u v x +
        Real.sin (2 * v x) • (accRBeta S u v x + (f x / k x) • S.η x) := rfl

theorem accRMu_def (x : M) :
    accRMu S u v f k x =
      Real.cos (2 * v x) • (accRBeta S u v x + (f x / k x) • S.η x) -
        Real.sin (2 * v x) • accRAlpha S u v x := rfl

@[simp, grind =] theorem accRLambda_apply (x : M) (Z : TangentSpace I x) :
    accRLambda S u v f k x Z =
      Real.cos (2 * v x) * accRAlpha S u v x Z +
        Real.sin (2 * v x) * (accRBeta S u v x Z + (f x / k x) * S.η x Z) := rfl

@[simp, grind =] theorem accRMu_apply (x : M) (Z : TangentSpace I x) :
    accRMu S u v f k x Z =
      Real.cos (2 * v x) * (accRBeta S u v x Z + (f x / k x) * S.η x Z) -
        Real.sin (2 * v x) * accRAlpha S u v x Z := rfl

variable {S u v f k}

/-- Transformed fundamental tensor `F̄` for an `𝓕₅`-manifold with a vertical torse-forming
vector field (`\label{ff5}`). -/
theorem accRTransform_tensorF_of_isF5 [T2Space M] {ϑ : Π x : M, TangentSpace I x}
    {γ : ∀ x : M, Module.Dual ℝ (TangentSpace I x)}
    (h5 : S.IsF5) (hn : 1 ≤ S.halfDim) (h : IsVerticalTorseForming S ϑ f k γ)
    {w : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) (x : M) (X Y Z : TangentSpace I x) :
    (accRTransform S u v w hu hv hw).tensorF x X Y Z =
      -Real.exp (2 * u x) *
        (accRLambda S u v f k x Z * S.metric x (S.φ x X) (S.φ x Y) +
          accRLambda S u v f k x Y * S.metric x (S.φ x X) (S.φ x Z) +
          accRMu S u v f k x Z * S.metric x X (S.φ x Y) +
          accRMu S u v f k x Y * S.metric x X (S.φ x Z)) +
        Real.exp (2 * w x) * S.η x X *
          (S.η x Y * mvfderiv I w x (S.φ x Z) + S.η x Z * mvfderiv I w x (S.φ x Y)) := by
  have h2n : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  have hθsξ : S.leeFormThetaStar x (S.ξ x) = 2 * (S.halfDim : ℝ) * (f x / k x) :=
    (verticalTorseForming_leeForms h x Z).2.1
  have hF_eq (A B C : TangentSpace I x) :
      S.tensorF x A B C =
        -(f x / k x) * (S.metric x A (S.φ x B) * S.η x C + S.metric x A (S.φ x C) * S.η x B) := by
    have h0 := (S.isF5_iff.mp h5) x A B C
    simp only [S.gmgComponent_four] at h0
    rw [h0, hθsξ]
    field_simp [h2n]
  have hbarF := accRTransform_tensorF S hu hv hw x X Y Z
  rw [hF_eq X Y Z, hF_eq (S.φ x Y) Z X, hF_eq Y (S.φ x Z) X, hF_eq X (S.φ x Y) (S.ξ x),
    hF_eq (S.φ x Z) Y X, hF_eq Z (S.φ x Y) X, hF_eq X (S.φ x Z) (S.ξ x),
    hF_eq X Y (S.ξ x), hF_eq (S.φ x Y) (S.φ x X) (S.ξ x),
    hF_eq X Z (S.ξ x), hF_eq (S.φ x Z) (S.φ x X) (S.ξ x),
    hF_eq Y Z (S.ξ x), hF_eq (S.φ x Z) (S.φ x Y) (S.ξ x),
    hF_eq Z Y (S.ξ x), hF_eq (S.φ x Y) (S.φ x Z) (S.ξ x)] at hbarF
  have hm1 : S.metric x (S.φ x Y) (S.φ x X) = S.metric x (S.φ x X) (S.φ x Y) :=
    S.metric.apply_comm x _ _
  have hm2 : S.metric x Y (S.φ x (S.φ x Z)) = S.metric x (S.φ x Y) (S.φ x Z) :=
    (S.metric_φ_apply x Y (S.φ x Z)).symm
  have hm3 : S.metric x X (S.φ x (S.φ x Y)) = S.metric x (S.φ x X) (S.φ x Y) :=
    (S.metric_φ_apply x X (S.φ x Y)).symm
  have hm4 : S.metric x (S.φ x Z) (S.φ x X) = S.metric x (S.φ x X) (S.φ x Z) :=
    S.metric.apply_comm x _ _
  have hm5 : S.metric x Z (S.φ x (S.φ x Y)) = S.metric x (S.φ x Y) (S.φ x Z) := by
    rw [← S.metric_φ_apply, S.metric.apply_comm]
  have hm6 : S.metric x X (S.φ x (S.φ x Z)) = S.metric x (S.φ x X) (S.φ x Z) :=
    (S.metric_φ_apply x X (S.φ x Z)).symm
  have hm7 : S.metric x (S.φ x Y) (S.φ x (S.φ x X)) = -S.metric x X (S.φ x Y) := by
    rw [S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul,
      S.metric_apply_ξ, S.η_φ, mul_zero, add_zero, S.metric.apply_comm]
  have hm8 : S.metric x (S.φ x Z) (S.φ x (S.φ x X)) = -S.metric x X (S.φ x Z) := by
    rw [S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul,
      S.metric_apply_ξ, S.η_φ, mul_zero, add_zero, S.metric.apply_comm]
  have hm9 : S.metric x (S.φ x Z) (S.φ x (S.φ x Y)) = -S.metric x Y (S.φ x Z) := by
    rw [S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul,
      S.metric_apply_ξ, S.η_φ, mul_zero, add_zero, S.metric.apply_comm]
  have hm10 : S.metric x (S.φ x Y) (S.φ x (S.φ x Z)) = -S.metric x Z (S.φ x Y) := by
    rw [S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul,
      S.metric_apply_ξ, S.η_φ, mul_zero, add_zero, S.metric.apply_comm]
  have hm11 : S.metric x Z (S.φ x Y) = S.metric x Y (S.φ x Z) := by
    rw [S.metric.apply_comm, S.metric_φ_apply]
  have hm12 : S.metric x (S.φ x Z) (S.φ x Y) = S.metric x (S.φ x Y) (S.φ x Z) :=
    S.metric.apply_comm x _ _
  simp only [S.η_φ, S.η_ξ, S.φ_ξ, map_zero, mul_zero, zero_mul, mul_one, add_zero,
    hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12,
    accRLambda_apply, accRMu_apply] at hbarF ⊢
  ring_nf at hbarF ⊢
  linarith

/-- Formula `\label{xi0}` for `ḡ(∇̄_X ξ̄, Y)` in terms of `g`, `λ(ξ)`, and `μ(ξ)`. -/
theorem accRTransform_metric_cov_ξ [T2Space M] {ϑ : Π x : M, TangentSpace I x}
    {γ : ∀ x : M, Module.Dual ℝ (TangentSpace I x)}
    (h5 : S.IsF5) (hn : 1 ≤ S.halfDim) (h : IsVerticalTorseForming S ϑ f k γ)
    {w : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) (x : M) (X Y : TangentSpace I x) :
    (accRTransform S u v w hu hv hw).metric x
        ((accRTransform S u v w hu hv hw).cov (accRTransform S u v w hu hv hw).ξ x X) Y =
      Real.exp (2 * u x - w x) *
          (accRLambda S u v f k x (S.ξ x) * S.metric x X (S.φ x Y) -
            accRMu S u v f k x (S.ξ x) * S.metric x (S.φ x X) (S.φ x Y)) +
        Real.exp (w x) * S.η x X * mvfderiv I w x (S.φ x (S.φ x Y)) := by
  let barS := accRTransform S u v w hu hv hw
  have hF := accRTransform_tensorF_of_isF5 h5 hn h hu hv hw x X (S.φ x Y) (barS.ξ x)
  have hrel : barS.metric x (barS.cov barS.ξ x X) Y = barS.tensorF x X (S.φ x Y) (barS.ξ x) := by
    rw [barS.tensorF_apply_ξ_eq, accRTransform_φ, S.φ_apply_φ, map_add, map_neg, map_smul,
      smul_eq_mul]
    have hξ0 : barS.metric x (barS.cov barS.ξ x X) (S.ξ x) = 0 := by
      have h1 : barS.metric x (barS.cov barS.ξ x X) (barS.ξ x) = 0 := by
        rw [barS.metric_apply_ξ, barS.η_cov_ξ]
      dsimp only [barS] at h1
      rw [accRTransform_ξ, map_smul, smul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left (Real.exp_ne_zero _)
    rw [hξ0, mul_zero, add_zero, neg_neg]
  rw [hrel, hF]
  have hm1 : S.metric x (S.φ x X) (S.φ x (S.φ x Y)) = -S.metric x X (S.φ x Y) := by
    rw [S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul,
      S.metric_apply_ξ, S.η_φ, mul_zero, add_zero, S.metric_φ_apply]
  have hm2 : S.metric x (S.φ x X) (S.φ x (S.ξ x)) = 0 := by simp [S.φ_ξ]
  have hm3 : S.metric x X (S.φ x (S.φ x Y)) = S.metric x (S.φ x X) (S.φ x Y) :=
    (S.metric_φ_apply x X (S.φ x Y)).symm
  have hm4 : S.metric x X (S.φ x (S.ξ x)) = 0 := by simp [S.φ_ξ]
  have he1 : Real.exp (2 * u x) * Real.exp (-w x) = Real.exp (2 * u x - w x) := by
    rw [← Real.exp_add]; ring_nf
  have he2 : Real.exp (2 * w x) * Real.exp (-w x) = Real.exp (w x) := by
    rw [← Real.exp_add]; ring_nf
  dsimp only [barS]
  simp only [accRTransform_ξ, map_smul, smul_eq_mul, S.η_φ, S.η_ξ, mul_one, mul_zero, zero_mul,
    add_zero, zero_add, hm1, hm2, hm3, hm4]
  calc
    -Real.exp (2 * u x) *
          (Real.exp (-w x) * accRLambda S u v f k x (S.ξ x) * (-S.metric x X (S.φ x Y)) +
            Real.exp (-w x) * accRMu S u v f k x (S.ξ x) * S.metric x (S.φ x X) (S.φ x Y)) +
        Real.exp (2 * w x) * S.η x X * (Real.exp (-w x) * mvfderiv I w x (S.φ x (S.φ x Y)))
      = (Real.exp (2 * u x) * Real.exp (-w x)) *
          (accRLambda S u v f k x (S.ξ x) * S.metric x X (S.φ x Y) -
            accRMu S u v f k x (S.ξ x) * S.metric x (S.φ x X) (S.φ x Y)) +
        (Real.exp (2 * w x) * Real.exp (-w x)) * S.η x X * mvfderiv I w x (S.φ x (S.φ x Y)) := by
          ring
    _ = _ := by rw [he1, he2]

/-- Evaluation of `α` and `β` on `ξ̄ = e^{-w} ξ` (`\label{albtxi}`). -/
theorem accRAlpha_barξ {w : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) (x : M) :
    accRAlpha S u v x ((accRTransform S u v w hu hv hw).ξ x) =
      mvfderiv I v x ((accRTransform S u v w hu hv hw).ξ x) := by
  rw [accRAlpha_apply, accRTransform_ξ, map_smul, map_smul, S.φ_ξ, map_zero, smul_zero, zero_add]

theorem accRBeta_barξ {w : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) (x : M) :
    accRBeta S u v x ((accRTransform S u v w hu hv hw).ξ x) =
      mvfderiv I u x ((accRTransform S u v w hu hv hw).ξ x) := by
  rw [accRBeta_apply, accRTransform_ξ, map_smul, map_smul, S.φ_ξ, smul_zero, map_zero, sub_zero]

/-- Formula `\label{xi0bar}` for `ḡ(∇̄_X ξ̄, Y)` in terms of `ḡ` and `η̄`. -/
theorem accRTransform_metric_cov_ξ_bar [T2Space M] {ϑ : Π x : M, TangentSpace I x}
    {γ : ∀ x : M, Module.Dual ℝ (TangentSpace I x)}
    (h5 : S.IsF5) (hn : 1 ≤ S.halfDim) (h : IsVerticalTorseForming S ϑ f k γ)
    {w : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) (x : M) (X Y : TangentSpace I x) :
    (accRTransform S u v w hu hv hw).metric x
        ((accRTransform S u v w hu hv hw).cov (accRTransform S u v w hu hv hw).ξ x X) Y =
      accRAlpha S u v x ((accRTransform S u v w hu hv hw).ξ x) *
          (accRTransform S u v w hu hv hw).metric x X (S.φ x Y) -
        (accRBeta S u v x ((accRTransform S u v w hu hv hw).ξ x) +
          (f x / k x) * Real.exp (-w x)) *
          (accRTransform S u v w hu hv hw).metric x (S.φ x X) (S.φ x Y) +
        (accRTransform S u v w hu hv hw).η x X * mvfderiv I w x (S.φ x (S.φ x Y)) := by
  rw [accRTransform_metric_cov_ξ h5 hn h hu hv hw x X Y,
    metric_φ_right_eq_accRTransform S hu hv hw x X Y,
    metric_φ_φ_eq_accRTransform S hu hv hw x X Y]
  have he : Real.exp (2 * u x - w x) * Real.exp (-2 * u x) = Real.exp (-w x) := by
    rw [← Real.exp_add]; ring_nf
  have htrig : Real.cos (2 * v x) ^ 2 + Real.sin (2 * v x) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (2 * v x)
  simp only [accRLambda_apply, accRMu_apply, S.η_ξ, mul_one, accRTransform_ξ,
    accRTransform_η, map_smul, smul_eq_mul]
  calc
    Real.exp (2 * u x - w x) *
          ((Real.cos (2 * v x) * accRAlpha S u v x (S.ξ x) +
              Real.sin (2 * v x) * (accRBeta S u v x (S.ξ x) + f x / k x)) *
            (Real.exp (-2 * u x) * Real.cos (2 * v x) *
                (accRTransform S u v w hu hv hw).metric x X (S.φ x Y) -
              Real.exp (-2 * u x) * Real.sin (2 * v x) *
                (accRTransform S u v w hu hv hw).metric x (S.φ x X) (S.φ x Y)) -
            (Real.cos (2 * v x) * (accRBeta S u v x (S.ξ x) + f x / k x) -
              Real.sin (2 * v x) * accRAlpha S u v x (S.ξ x)) *
            (Real.exp (-2 * u x) * Real.cos (2 * v x) *
                (accRTransform S u v w hu hv hw).metric x (S.φ x X) (S.φ x Y) +
              Real.exp (-2 * u x) * Real.sin (2 * v x) *
                (accRTransform S u v w hu hv hw).metric x X (S.φ x Y))) +
        Real.exp (w x) * S.η x X * mvfderiv I w x (S.φ x (S.φ x Y))
      = (Real.exp (2 * u x - w x) * Real.exp (-2 * u x)) *
          (Real.cos (2 * v x) ^ 2 + Real.sin (2 * v x) ^ 2) *
          (accRAlpha S u v x (S.ξ x) *
              (accRTransform S u v w hu hv hw).metric x X (S.φ x Y) -
            (accRBeta S u v x (S.ξ x) + f x / k x) *
              (accRTransform S u v w hu hv hw).metric x (S.φ x X) (S.φ x Y)) +
        Real.exp (w x) * S.η x X * mvfderiv I w x (S.φ x (S.φ x Y)) := by ring
    _ = _ := by rw [he, htrig]; ring

/-- Formula `\label{Lxi0}` for the Lie derivative `(𝓛_{ξ̄} ḡ)(X, Y)` on a transformed
`𝓕₅`-manifold with vertical torse-forming vector field. -/
theorem accRTransform_lieDerivMetric_ξ [T2Space M] {ϑ : Π x : M, TangentSpace I x}
    {γ : ∀ x : M, Module.Dual ℝ (TangentSpace I x)}
    (h5 : S.IsF5) (hn : 1 ≤ S.halfDim) (h : IsVerticalTorseForming S ϑ f k γ)
    {w : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) (x : M) (X Y : TangentSpace I x) :
    (accRTransform S u v w hu hv hw).metric.lieDerivMetric
        (accRTransform S u v w hu hv hw).cov (accRTransform S u v w hu hv hw).ξ x X Y =
      2 * (mvfderiv I v x ((accRTransform S u v w hu hv hw).ξ x) *
            (accRTransform S u v w hu hv hw).metric x X (S.φ x Y) -
          (mvfderiv I u x ((accRTransform S u v w hu hv hw).ξ x) +
            (f x / k x) * Real.exp (-w x)) *
            (accRTransform S u v w hu hv hw).metric x (S.φ x X) (S.φ x Y)) +
        (accRTransform S u v w hu hv hw).η x X * mvfderiv I w x (S.φ x (S.φ x Y)) +
        (accRTransform S u v w hu hv hw).η x Y * mvfderiv I w x (S.φ x (S.φ x X)) := by
  have hφ_symm : (accRTransform S u v w hu hv hw).metric x Y (S.φ x X) =
      (accRTransform S u v w hu hv hw).metric x X (S.φ x Y) := by
    have h1 : (accRTransform S u v w hu hv hw).metric x Y ((accRTransform S u v w hu hv hw).φ x X) =
        (accRTransform S u v w hu hv hw).metric x ((accRTransform S u v w hu hv hw).φ x Y) X :=
      ((accRTransform S u v w hu hv hw).metric_φ_apply x Y X).symm
    simpa [accRTransform_φ,
      (accRTransform S u v w hu hv hw).metric.apply_comm x (S.φ x Y) X] using h1
  rw [accRTransform_lieDerivMetric_ξ_eq_cov, (accRTransform S u v w hu hv hw).metric.apply_comm x X,
    accRTransform_metric_cov_ξ_bar h5 hn h hu hv hw x X Y,
    accRTransform_metric_cov_ξ_bar h5 hn h hu hv hw x Y X,
    accRAlpha_barξ hu hv hw x, accRBeta_barξ hu hv hw x,
    hφ_symm,
    (accRTransform S u v w hu hv hw).metric.apply_comm x (S.φ x Y) (S.φ x X)]
  ring

end ClassF5AccR

section MainTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (S : AlmostContactBMetricStructure I M) (u v : M → ℝ)

/-- A pair `(u, v)` of smooth functions is **`φ`-holomorphic** on `(M, φ, ξ, η)` if
`du ∘ φ = dv ∘ φ²` and `du ∘ φ² = -dv ∘ φ` everywhere. -/
def IsPhiHolomorphicPair : Prop :=
  ∀ (x : M) (X : TangentSpace I x),
    mvfderiv I u x (S.φ x X) = mvfderiv I v x (S.φ x (S.φ x X)) ∧
      mvfderiv I u x (S.φ x (S.φ x X)) = -mvfderiv I v x (S.φ x X)

omit [T2Space M] in
theorem isPhiHolomorphicPair_def :
    IsPhiHolomorphicPair S u v ↔
      ∀ (x : M) (X : TangentSpace I x),
        mvfderiv I u x (S.φ x X) = mvfderiv I v x (S.φ x (S.φ x X)) ∧
          mvfderiv I u x (S.φ x (S.φ x X)) = -mvfderiv I v x (S.φ x X) :=
  Iff.rfl

omit [T2Space M] in
@[simp, grind =] theorem isPhiHolomorphicPair_iff :
    IsPhiHolomorphicPair S u v ↔
      ∀ (x : M) (X : TangentSpace I x),
        mvfderiv I u x (S.φ x X) = mvfderiv I v x (S.φ x (S.φ x X)) ∧
          mvfderiv I u x (S.φ x (S.φ x X)) = -mvfderiv I v x (S.φ x X) :=
  Iff.rfl

variable {S u v}

/-- Expression `\label{ff5=}` for `F̄` in terms of `ḡ`, `α`, `β`, and `dw ∘ φ`. -/
theorem accRTransform_tensorF_bar_form {f k : M → ℝ}
    {ϑ : Π x : M, TangentSpace I x} {γ : ∀ x : M, Module.Dual ℝ (TangentSpace I x)}
    (h5 : S.IsF5) (hn : 1 ≤ S.halfDim) (h : IsVerticalTorseForming S ϑ f k γ)
    {w : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) (x : M) (X Y Z : TangentSpace I x) :
    (accRTransform S u v w hu hv hw).tensorF x X Y Z =
      -accRAlpha S u v x Z * (accRTransform S u v w hu hv hw).metric x (S.φ x X) (S.φ x Y) -
        (accRBeta S u v x Z + (f x / k x) * S.η x Z) *
          (accRTransform S u v w hu hv hw).metric x X (S.φ x Y) -
        accRAlpha S u v x Y * (accRTransform S u v w hu hv hw).metric x (S.φ x X) (S.φ x Z) -
        (accRBeta S u v x Y + (f x / k x) * S.η x Y) *
          (accRTransform S u v w hu hv hw).metric x X (S.φ x Z) +
        (accRTransform S u v w hu hv hw).η x X *
          ((accRTransform S u v w hu hv hw).η x Y * mvfderiv I w x (S.φ x Z) +
            (accRTransform S u v w hu hv hw).η x Z * mvfderiv I w x (S.φ x Y)) := by
  rw [accRTransform_tensorF_of_isF5 h5 hn h hu hv hw x X Y Z,
    metric_φ_φ_eq_accRTransform S hu hv hw x X Y,
    metric_φ_φ_eq_accRTransform S hu hv hw x X Z,
    metric_φ_right_eq_accRTransform S hu hv hw x X Y,
    metric_φ_right_eq_accRTransform S hu hv hw x X Z]
  have he : Real.exp (2 * u x) * Real.exp (-2 * u x) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hew : Real.exp (w x) * Real.exp (w x) = Real.exp (2 * w x) := by
    rw [← Real.exp_add]; ring_nf
  have htrig : Real.cos (2 * v x) ^ 2 + Real.sin (2 * v x) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (2 * v x)
  simp only [accRLambda_apply, accRMu_apply, accRTransform_η]
  calc
    -Real.exp (2 * u x) *
          ((Real.cos (2 * v x) * accRAlpha S u v x Z +
              Real.sin (2 * v x) * (accRBeta S u v x Z + f x / k x * S.η x Z)) *
            (Real.exp (-2 * u x) * Real.cos (2 * v x) *
                (accRTransform S u v w hu hv hw).metric x (S.φ x X) (S.φ x Y) +
              Real.exp (-2 * u x) * Real.sin (2 * v x) *
                (accRTransform S u v w hu hv hw).metric x X (S.φ x Y)) +
            (Real.cos (2 * v x) * accRAlpha S u v x Y +
              Real.sin (2 * v x) * (accRBeta S u v x Y + f x / k x * S.η x Y)) *
            (Real.exp (-2 * u x) * Real.cos (2 * v x) *
                (accRTransform S u v w hu hv hw).metric x (S.φ x X) (S.φ x Z) +
              Real.exp (-2 * u x) * Real.sin (2 * v x) *
                (accRTransform S u v w hu hv hw).metric x X (S.φ x Z)) +
            (Real.cos (2 * v x) * (accRBeta S u v x Z + f x / k x * S.η x Z) -
              Real.sin (2 * v x) * accRAlpha S u v x Z) *
            (Real.exp (-2 * u x) * Real.cos (2 * v x) *
                (accRTransform S u v w hu hv hw).metric x X (S.φ x Y) -
              Real.exp (-2 * u x) * Real.sin (2 * v x) *
                (accRTransform S u v w hu hv hw).metric x (S.φ x X) (S.φ x Y)) +
            (Real.cos (2 * v x) * (accRBeta S u v x Y + f x / k x * S.η x Y) -
              Real.sin (2 * v x) * accRAlpha S u v x Y) *
            (Real.exp (-2 * u x) * Real.cos (2 * v x) *
                (accRTransform S u v w hu hv hw).metric x X (S.φ x Z) -
              Real.exp (-2 * u x) * Real.sin (2 * v x) *
                (accRTransform S u v w hu hv hw).metric x (S.φ x X) (S.φ x Z))) +
        Real.exp (2 * w x) * S.η x X *
          (S.η x Y * mvfderiv I w x (S.φ x Z) + S.η x Z * mvfderiv I w x (S.φ x Y))
      = -(Real.exp (2 * u x) * Real.exp (-2 * u x)) *
          (Real.cos (2 * v x) ^ 2 + Real.sin (2 * v x) ^ 2) *
          (accRAlpha S u v x Z * (accRTransform S u v w hu hv hw).metric x (S.φ x X) (S.φ x Y) +
            (accRBeta S u v x Z + f x / k x * S.η x Z) *
              (accRTransform S u v w hu hv hw).metric x X (S.φ x Y) +
            accRAlpha S u v x Y * (accRTransform S u v w hu hv hw).metric x (S.φ x X) (S.φ x Z) +
            (accRBeta S u v x Y + f x / k x * S.η x Y) *
              (accRTransform S u v w hu hv hw).metric x X (S.φ x Z)) +
        (Real.exp (w x) * Real.exp (w x)) * S.η x X *
          (S.η x Y * mvfderiv I w x (S.φ x Z) + S.η x Z * mvfderiv I w x (S.φ x Y)) := by
      rw [← hew]; ring
    _ = _ := by rw [he, htrig]; ring

/-- Transformed Lee forms `\label{tataAB}` on an `𝓕₅`-manifold with vertical torse-forming
vector field: `θ̄ = 2n α`, `θ̄^* = 2n (β + (f/k) η)`, `ω̄ = dw ∘ φ`. -/
theorem accRTransform_leeForms_isF5 {f k : M → ℝ}
    {ϑ : Π x : M, TangentSpace I x} {γ : ∀ x : M, Module.Dual ℝ (TangentSpace I x)}
    (h5 : S.IsF5) (hn : 1 ≤ S.halfDim) (h : IsVerticalTorseForming S ϑ f k γ)
    {w : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) (x : M) (Z : TangentSpace I x) :
    (accRTransform S u v w hu hv hw).leeFormTheta x Z =
        2 * (S.halfDim : ℝ) * accRAlpha S u v x Z ∧
      (accRTransform S u v w hu hv hw).leeFormThetaStar x Z =
        2 * (S.halfDim : ℝ) * (accRBeta S u v x Z + (f x / k x) * S.η x Z) ∧
      (accRTransform S u v w hu hv hw).leeFormOmega x Z = mvfderiv I w x (S.φ x Z) := by
  have ⟨hθ, hθs, hω⟩ := isF5_verticalTorseForming_leeForms h5 hn h x Z
  refine ⟨?_, ?_, ?_⟩
  · rw [accRTransform_leeFormTheta, hθ, zero_add]
  · rw [accRTransform_leeFormThetaStar, hθs]; ring
  · rw [accRTransform_leeFormOmega, hω, LinearMap.zero_apply, zero_add]

/-- Characterization of when `ξ̄` is a Killing vector field of `ḡ` on a transformed
`𝓕₅`-manifold with vertical torse-forming vector field (`\label{F5-YS-uv}`, `\label{dw}`). -/
theorem accRTransform_isKillingField_ξ_iff {f k : M → ℝ}
    {ϑ : Π x : M, TangentSpace I x} {γ : ∀ x : M, Module.Dual ℝ (TangentSpace I x)}
    (h5 : S.IsF5) (hn : 1 ≤ S.halfDim) (h : IsVerticalTorseForming S ϑ f k γ)
    {w : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) :
    (∀ (x : M) (X Y : TangentSpace I x),
        (accRTransform S u v w hu hv hw).metric.lieDerivMetric
          (accRTransform S u v w hu hv hw).cov (accRTransform S u v w hu hv hw).ξ x X Y = 0) ↔
      ∀ x : M,
        mvfderiv I u x (S.ξ x) = -(f x / k x) ∧
          mvfderiv I v x (S.ξ x) = 0 ∧
          ∀ X : TangentSpace I x, mvfderiv I w x X = mvfderiv I w x (S.ξ x) * S.η x X := by
  let barS := accRTransform S u v w hu hv hw
  constructor
  · intro hkill x
    have hL := accRTransform_lieDerivMetric_ξ h5 hn h hu hv hw x
    have hdw_φφ : ∀ X : TangentSpace I x, mvfderiv I w x (S.φ x (S.φ x X)) = 0 := by
      intro X
      have h0 := hkill x X (barS.ξ x)
      rw [hL X (barS.ξ x)] at h0
      dsimp only [barS] at h0
      simp only [accRTransform_ξ, map_smul, S.φ_ξ, smul_zero, map_zero,
        mul_zero, add_zero, sub_zero] at h0
      rw [accRTransform_η, smul_eq_mul, S.η_ξ, mul_one, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, one_mul, zero_add] at h0
      exact h0
    have hdw : ∀ X : TangentSpace I x, mvfderiv I w x X = mvfderiv I w x (S.ξ x) * S.η x X := by
      intro X
      have h0 := hdw_φφ X
      rw [S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul] at h0
      linarith
    let a := mvfderiv I v x (barS.ξ x)
    let b := mvfderiv I u x (barS.ξ x) + (f x / k x) * Real.exp (-w x)
    have hhor : ∀ X Y : TangentSpace I x,
        S.η x X = 0 → S.η x Y = 0 →
          a * barS.metric x X (S.φ x Y) + b * barS.metric x X Y = 0 := by
      intro X Y hX hY
      have h0 := hkill x X Y
      rw [hL X Y] at h0
      have hm : barS.metric x (S.φ x X) (S.φ x Y) = -barS.metric x X Y := by
        dsimp only [barS]
        have hm0 := (accRTransform S u v w hu hv hw).metric_φ_φ' x X Y
        rw [accRTransform_φ, accRTransform_η, accRTransform_η, hX, hY] at hm0
        linarith
      simp only [accRTransform_η, hX, hY, mul_zero, zero_mul, add_zero] at h0
      change 2 * (a * barS.metric x X (S.φ x Y) - b * barS.metric x (S.φ x X) (S.φ x Y)) = 0 at h0
      rw [hm] at h0
      linarith
    have hhor2 : ∀ X Y : TangentSpace I x,
        S.η x X = 0 → S.η x Y = 0 →
          b * barS.metric x X (S.φ x Y) - a * barS.metric x X Y = 0 := by
      intro X Y hX hY
      have h0 := hhor X (S.φ x Y) hX (S.η_φ x Y)
      rw [S.φ_apply_φ, hY, zero_smul, add_zero, map_neg] at h0
      linarith
    have hsumsq : ∀ X Y : TangentSpace I x,
        S.η x X = 0 → S.η x Y = 0 → (a ^ 2 + b ^ 2) * barS.metric x X Y = 0 := by
      intro X Y hX hY
      have e1 := hhor X Y hX hY
      have e2 := hhor2 X Y hX hY
      have hlin : b * (a * barS.metric x X (S.φ x Y) + b * barS.metric x X Y) -
          a * (b * barS.metric x X (S.φ x Y) - a * barS.metric x X Y) =
          (a ^ 2 + b ^ 2) * barS.metric x X Y := by ring
      rw [← hlin, e1, e2]; ring
    have hnd_hor : ∃ X Y : TangentSpace I x,
        S.η x X = 0 ∧ S.η x Y = 0 ∧ barS.metric x X Y ≠ 0 := by
      have _ : Nonempty M := ⟨x⟩
      have hdim : Module.finrank ℝ (TangentSpace I x) = 2 * S.halfDim + 1 :=
        S.finrank_eq_two_mul_halfDim_add_one
      have hker : 0 < Module.finrank ℝ (LinearMap.ker (S.η x)) := by
        have hk := (S.toAlmostContact x).finrank_ker_η
        change Module.finrank ℝ (LinearMap.ker (S.η x)) =
          Module.finrank ℝ (TangentSpace I x) - 1 at hk
        omega
      have _ : Nontrivial (LinearMap.ker (S.η x)) := Module.nontrivial_of_finrank_pos (R := ℝ) hker
      obtain ⟨⟨Y, hYmem⟩, hY0⟩ := exists_ne (0 : LinearMap.ker (S.η x))
      have hYη : S.η x Y = 0 := LinearMap.mem_ker.mp hYmem
      have hYne : Y ≠ 0 := fun h0 ↦ hY0 (Subtype.ext h0)
      have ⟨U, hUY⟩ : ∃ U : TangentSpace I x, barS.metric x U Y ≠ 0 := by
        by_contra hall; push Not at hall
        exact hYne ((barS.metric.nondegenerate x).2 Y hall)
      refine ⟨U - S.η x U • S.ξ x, Y, ?_, hYη, ?_⟩
      · simp [map_sub, map_smul, S.η_ξ]
      · have hξY : barS.metric x (S.ξ x) Y = 0 := by
          have h1 : barS.metric x (barS.ξ x) Y = 0 := by
            rw [barS.metric.apply_comm, barS.metric_apply_ξ, accRTransform_η, hYη, mul_zero]
          dsimp only [barS] at h1
          rw [accRTransform_ξ, map_smul, smul_apply, smul_eq_mul] at h1
          exact (mul_eq_zero.mp h1).resolve_left (Real.exp_ne_zero _)
        rw [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, hξY, mul_zero, sub_zero]
        exact hUY
    obtain ⟨X₀, Y₀, hX₀, hY₀, hM₀⟩ := hnd_hor
    have hab0 : a ^ 2 + b ^ 2 = 0 := (mul_eq_zero.mp (hsumsq X₀ Y₀ hX₀ hY₀)).resolve_right hM₀
    have ha0 : a = 0 := by nlinarith
    have hb0 : b = 0 := by nlinarith
    have hew : Real.exp (-w x) ≠ 0 := Real.exp_ne_zero _
    have hdu : mvfderiv I u x (S.ξ x) = -(f x / k x) := by
      have hb' : Real.exp (-w x) * (mvfderiv I u x (S.ξ x) + f x / k x) = 0 := by
        have : b = Real.exp (-w x) * (mvfderiv I u x (S.ξ x) + f x / k x) := by
          dsimp only [b]
          rw [accRTransform_ξ, map_smul, smul_eq_mul]
          ring
        linarith
      linarith [(mul_eq_zero.mp hb').resolve_left hew]
    have hdv : mvfderiv I v x (S.ξ x) = 0 := by
      have ha' : Real.exp (-w x) * mvfderiv I v x (S.ξ x) = 0 := by
        have : a = Real.exp (-w x) * mvfderiv I v x (S.ξ x) := by
          dsimp only [a]
          rw [accRTransform_ξ, map_smul, smul_eq_mul]
        linarith
      exact (mul_eq_zero.mp ha').resolve_left hew
    exact ⟨hdu, hdv, hdw⟩
  · intro hcond x X Y
    obtain ⟨hdu, hdv, hdw⟩ := hcond x
    rw [accRTransform_lieDerivMetric_ξ h5 hn h hu hv hw x X Y]
    have hdw_φφ (Z : TangentSpace I x) : mvfderiv I w x (S.φ x (S.φ x Z)) = 0 := by
      rw [hdw, S.η_φ, mul_zero]
    simp only [accRTransform_ξ, map_smul, smul_eq_mul, hdu, hdv, hdw_φφ]
    ring

/-- Under the Killing conditions `\label{F5-YS-uv}` and `\label{dw}`, the transformed manifold
belongs to the main class `𝓕₁` with the prescribed Lee forms `\label{F0F1-YS}`. -/
theorem accRTransform_isF1_of_killing {f k : M → ℝ}
    {ϑ : Π x : M, TangentSpace I x} {γ : ∀ x : M, Module.Dual ℝ (TangentSpace I x)}
    (h5 : S.IsF5) (hn : 1 ≤ S.halfDim) (h : IsVerticalTorseForming S ϑ f k γ)
    {w : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    (hcond : ∀ x : M,
      mvfderiv I u x (S.ξ x) = -(f x / k x) ∧
        mvfderiv I v x (S.ξ x) = 0 ∧
        ∀ X : TangentSpace I x, mvfderiv I w x X = mvfderiv I w x (S.ξ x) * S.η x X) :
    IsF1 (accRTransform S u v w hu hv hw) ∧
      (accRTransform S u v w hu hv hw).IsGMGBasicClass 0 ∧
      ∀ (x : M) (Z : TangentSpace I x),
        (accRTransform S u v w hu hv hw).leeFormTheta x Z =
            2 * (S.halfDim : ℝ) * (mvfderiv I u x (S.φ x Z) + mvfderiv I v x Z) ∧
          (accRTransform S u v w hu hv hw).leeFormThetaStar x Z =
            -2 * (S.halfDim : ℝ) *
              (mvfderiv I u x (S.φ x (S.φ x Z)) + mvfderiv I v x (S.φ x Z)) ∧
          (accRTransform S u v w hu hv hw).leeFormOmega x Z = 0 := by
  let barS := accRTransform S u v w hu hv hw
  have h2n : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  have hlee : ∀ (x : M) (Z : TangentSpace I x),
      barS.leeFormTheta x Z =
          2 * (S.halfDim : ℝ) * (mvfderiv I u x (S.φ x Z) + mvfderiv I v x Z) ∧
        barS.leeFormThetaStar x Z =
          -2 * (S.halfDim : ℝ) *
            (mvfderiv I u x (S.φ x (S.φ x Z)) + mvfderiv I v x (S.φ x Z)) ∧
        barS.leeFormOmega x Z = 0 := by
    intro x Z
    obtain ⟨hdu, hdv, hdw⟩ := hcond x
    have ⟨hθ, hθs, hω⟩ := accRTransform_leeForms_isF5 h5 hn h hu hv hw x Z
    refine ⟨?_, ?_, ?_⟩
    · rw [hθ, accRAlpha_apply]
    · rw [hθs, accRBeta_apply, S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul, hdu]
      ring
    · rw [hω, hdw, S.η_φ, mul_zero]
  have hF1 : IsF1 barS := by
    intro x X Y Z
    obtain ⟨hdu, hdv, hdw⟩ := hcond x
    have ⟨hθZ, hθsZ, _⟩ := hlee x Z
    have ⟨hθY, hθsY, _⟩ := hlee x Y
    have hθ_φφZ : barS.leeFormTheta x (S.φ x (S.φ x Z)) =
        -2 * (S.halfDim : ℝ) * (mvfderiv I u x (S.φ x Z) + mvfderiv I v x Z) := by
      rw [(hlee x (S.φ x (S.φ x Z))).1, S.φ_apply_φ x (S.φ x Z), S.η_φ, zero_smul, add_zero,
        S.φ_apply_φ x Z, map_neg, map_add, map_neg, map_smul, smul_eq_mul, hdv, mul_zero,
        add_zero]
      ring
    have hθ_φφY : barS.leeFormTheta x (S.φ x (S.φ x Y)) =
        -2 * (S.halfDim : ℝ) * (mvfderiv I u x (S.φ x Y) + mvfderiv I v x Y) := by
      rw [(hlee x (S.φ x (S.φ x Y))).1, S.φ_apply_φ x (S.φ x Y), S.η_φ, zero_smul, add_zero,
        S.φ_apply_φ x Y, map_neg, map_add, map_neg, map_smul, smul_eq_mul, hdv, mul_zero,
        add_zero]
      ring
    have hθ_φZ : barS.leeFormTheta x (S.φ x Z) =
        2 * (S.halfDim : ℝ) * (mvfderiv I u x (S.φ x (S.φ x Z)) + mvfderiv I v x (S.φ x Z)) :=
      (hlee x (S.φ x Z)).1
    have hθ_φY : barS.leeFormTheta x (S.φ x Y) =
        2 * (S.halfDim : ℝ) * (mvfderiv I u x (S.φ x (S.φ x Y)) + mvfderiv I v x (S.φ x Y)) :=
      (hlee x (S.φ x Y)).1
    dsimp only [barS] at hθ_φφZ hθ_φφY hθ_φZ hθ_φY ⊢
    rw [accRTransform_tensorF_bar_form h5 hn h hu hv hw x X Y Z,
      (accRTransform S u v w hu hv hw).gmgComponent_zero, accRTransform_φ, accRTransform_halfDim,
      hθ_φφZ, hθ_φφY, hθ_φZ, hθ_φY, accRAlpha_apply, accRAlpha_apply,
      accRBeta_apply, accRBeta_apply, hdw (S.φ x Z), hdw (S.φ x Y), S.η_φ, S.η_φ,
      mul_zero, mul_zero, zero_add, mul_zero]
    have hβZ : mvfderiv I u x Z - mvfderiv I v x (S.φ x Z) + f x / k x * S.η x Z =
        -(mvfderiv I u x (S.φ x (S.φ x Z)) + mvfderiv I v x (S.φ x Z)) := by
      rw [S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul, hdu]; ring
    have hβY : mvfderiv I u x Y - mvfderiv I v x (S.φ x Y) + f x / k x * S.η x Y =
        -(mvfderiv I u x (S.φ x (S.φ x Y)) + mvfderiv I v x (S.φ x Y)) := by
      rw [S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul, hdu]; ring
    rw [hβZ, hβY]
    field_simp [h2n]
    ring
  exact ⟨hF1, (isF1_iff_isGMGBasicClass_zero barS).mp hF1, hlee⟩

/-- **Theorem 3.1 (`\label{thm:F0-YS}`, forward implication)**: if an accR manifold of class
`𝓕₅` (`halfDim ≥ 1`) with a vertical torse-forming vector field `ϑ = k ξ` is transformed by an
accR transformation `(u, v, w)` into a Yamabe soliton with potential `ξ̄` and constant `σ`,
then:
1. `du(ξ) = -f / k`, `dv(ξ) = 0`, and `dw = dw(ξ) η` (`\label{F5-YS-uv}`, `\label{dw}`);
2. the transformed scalar curvature is constant with value `τ̄ = σ` (`\label{tausigma}`);
3. the transformed manifold belongs to the main class `𝓕₁` (`IsF1` and `IsGMGBasicClass 0`) with
   Lee forms `θ̄ = 2n (du ∘ φ + dv)`, `θ̄^* = -2n (du ∘ φ² + dv ∘ φ)`, and `ω̄ = 0`
   (`\label{F0F1-YS}`). -/
theorem thm_F0_YS_forward {f k : M → ℝ}
    {ϑ : Π x : M, TangentSpace I x} {γ : ∀ x : M, Module.Dual ℝ (TangentSpace I x)}
    (h5 : S.IsF5) (hn : 1 ≤ S.halfDim) (h : IsVerticalTorseForming S ϑ f k γ)
    {w : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) {σ : ℝ}
    (hys : IsYamabeSolitonReeb (accRTransform S u v w hu hv hw) σ) :
    (∀ x : M,
        mvfderiv I u x (S.ξ x) = -(f x / k x) ∧
          mvfderiv I v x (S.ξ x) = 0 ∧
          (∀ X : TangentSpace I x, mvfderiv I w x X = mvfderiv I w x (S.ξ x) * S.η x X) ∧
          (accRTransform S u v w hu hv hw).scalarCurvature x = σ) ∧
      IsF1 (accRTransform S u v w hu hv hw) ∧
      (accRTransform S u v w hu hv hw).IsGMGBasicClass 0 ∧
      ∀ (x : M) (Z : TangentSpace I x),
        (accRTransform S u v w hu hv hw).leeFormTheta x Z =
            2 * (S.halfDim : ℝ) * (mvfderiv I u x (S.φ x Z) + mvfderiv I v x Z) ∧
          (accRTransform S u v w hu hv hw).leeFormThetaStar x Z =
            -2 * (S.halfDim : ℝ) *
              (mvfderiv I u x (S.φ x (S.φ x Z)) + mvfderiv I v x (S.φ x Z)) ∧
          (accRTransform S u v w hu hv hw).leeFormOmega x Z = 0 := by
  let barS := accRTransform S u v w hu hv hw
  have htau : ∀ x : M, barS.scalarCurvature x = σ := by
    intro x
    have h0 := hys x (barS.ξ x) (barS.ξ x)
    have hm1 : barS.metric x (barS.ξ x) (barS.ξ x) = 1 := barS.metric_ξ_ξ x
    rw [hm1, mul_one, accRTransform_lieDerivMetric_ξ h5 hn h hu hv hw x (barS.ξ x) (barS.ξ x)] at h0
    dsimp only [barS] at h0 ⊢
    simp only [accRTransform_ξ, map_smul, S.φ_ξ, smul_zero, map_zero,
      mul_zero, add_zero, sub_zero] at h0
    exact sub_eq_zero.mp h0.symm
  have hkill : ∀ (x : M) (X Y : TangentSpace I x),
      barS.metric.lieDerivMetric barS.cov barS.ξ x X Y = 0 := by
    intro x X Y
    have h0 := hys x X Y
    rw [htau x, sub_self, zero_mul] at h0
    linarith
  have hcond := (accRTransform_isKillingField_ξ_iff h5 hn h hu hv hw).mp hkill
  have ⟨hF1, h0, hlee⟩ := accRTransform_isF1_of_killing h5 hn h hu hv hw hcond
  exact ⟨fun x ↦ ⟨(hcond x).1, (hcond x).2.1, (hcond x).2.2, htau x⟩, hF1, h0, hlee⟩

/-- **Theorem 3.1 (`\label{thm:F0-YS}`, sharp equivalence)**: `(accRTransform S u v w ...)` is a
Yamabe soliton with potential `ξ̄` and constant `σ` if and only if `(u, v, w)` satisfy
`du(ξ) = -f / k`, `dv(ξ) = 0`, `dw = dw(ξ) η`, and the transformed scalar curvature satisfies
`τ̄ = σ` everywhere. -/
theorem thm_F0_YS_iff {f k : M → ℝ}
    {ϑ : Π x : M, TangentSpace I x} {γ : ∀ x : M, Module.Dual ℝ (TangentSpace I x)}
    (h5 : S.IsF5) (hn : 1 ≤ S.halfDim) (h : IsVerticalTorseForming S ϑ f k γ)
    {w : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) (σ : ℝ) :
    IsYamabeSolitonReeb (accRTransform S u v w hu hv hw) σ ↔
      ∀ x : M,
        mvfderiv I u x (S.ξ x) = -(f x / k x) ∧
          mvfderiv I v x (S.ξ x) = 0 ∧
          (∀ X : TangentSpace I x, mvfderiv I w x X = mvfderiv I w x (S.ξ x) * S.η x X) ∧
          (accRTransform S u v w hu hv hw).scalarCurvature x = σ := by
  refine ⟨fun hys ↦ (thm_F0_YS_forward h5 hn h hu hv hw hys).1, fun hcond ↦ ?_⟩
  have hkill := (accRTransform_isKillingField_ξ_iff h5 hn h hu hv hw).mpr
    fun x ↦ ⟨(hcond x).1, (hcond x).2.1, (hcond x).2.2.1⟩
  intro x X Y
  rw [hkill x X Y, (hcond x).2.2.2, sub_self, zero_mul, mul_zero]

/-- **Corollary to Theorem 3.1 (`\label{thm:F0-YS}`)**: if `(u, v)` is a `φ`-holomorphic pair
and `(accRTransform S u v w ...)` is a Yamabe soliton with potential `ξ̄`, then the transformed
manifold belongs to the special class `𝓕₀` of cosymplectic accR manifolds (`F̄ = 0`,
`IsCosymplectic` and `IsInGMGClassSet ∅`). -/
theorem thm_F0_YS_corollary_isF0 {f k : M → ℝ}
    {ϑ : Π x : M, TangentSpace I x} {γ : ∀ x : M, Module.Dual ℝ (TangentSpace I x)}
    (h5 : S.IsF5) (hn : 1 ≤ S.halfDim) (h : IsVerticalTorseForming S ϑ f k γ)
    {w : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) {σ : ℝ}
    (hys : IsYamabeSolitonReeb (accRTransform S u v w hu hv hw) σ)
    (hhol : IsPhiHolomorphicPair S u v) :
    (accRTransform S u v w hu hv hw).IsCosymplectic ∧
      (accRTransform S u v w hu hv hw).IsInGMGClassSet ∅ := by
  let barS := accRTransform S u v w hu hv hw
  have ⟨_, hF1, _, hlee⟩ := thm_F0_YS_forward h5 hn h hu hv hw hys
  have hθ0 : ∀ (x : M) (Z : TangentSpace I x), barS.leeFormTheta x Z = 0 := by
    intro x Z
    rw [(hlee x Z).1, (hhol x Z).1]
    have hφφ : mvfderiv I v x (S.φ x (S.φ x Z)) = -mvfderiv I v x Z := by
      rw [S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul,
        ((thm_F0_YS_forward h5 hn h hu hv hw hys).1 x).2.1]
      ring
    rw [hφφ]
    ring
  have hcos : barS.IsCosymplectic := by
    rw [barS.isCosymplectic_iff]
    intro x X Y Z
    rw [hF1 x X Y Z, barS.gmgComponent_zero, hθ0, hθ0, hθ0, hθ0]
    ring
  exact ⟨hcos, (barS.isCosymplectic_iff_isInGMGClassSet_empty).mp hcos⟩

/-- Geometric interpretation after Theorem 3.1: `v` is vertically constant (`dv(ξ) = 0`) and
`w` is horizontally constant (`dw(X) = 0` for all `X ∈ ker η`). -/
theorem thm_F0_YS_horizontal_vertical_const {f k : M → ℝ}
    {ϑ : Π x : M, TangentSpace I x} {γ : ∀ x : M, Module.Dual ℝ (TangentSpace I x)}
    (h5 : S.IsF5) (hn : 1 ≤ S.halfDim) (h : IsVerticalTorseForming S ϑ f k γ)
    {w : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) {σ : ℝ}
    (hys : IsYamabeSolitonReeb (accRTransform S u v w hu hv hw) σ) (x : M) :
    mvfderiv I v x (S.ξ x) = 0 ∧
      ∀ X : TangentSpace I x, S.η x X = 0 → mvfderiv I w x X = 0 := by
  have hc := (thm_F0_YS_forward h5 hn h hu hv hw hys).1 x
  refine ⟨hc.2.1, fun X hX ↦ ?_⟩
  rw [hc.2.2.1 X, hX, mul_zero]

end MainTheorem

section ConverseCounterexample

/-- **Sharpness / Converse Counterexample to Theorem 3.1 (`\label{thm:F0-YS}`)**:
on a genuine `3`-dimensional `𝓕₅` accR manifold `SemidirectProdR 0` (`halfDim = 1 ≥ 1`) with
vertical torse-forming Reeb vector field `ϑ = ξ` (`f = 0`, `k = 1`, `γ = 0`), the trivial accR
transformation `(u, v, w) = (0, 0, 0)` satisfies all differential conditions `\label{F5-YS-uv}`
and `\label{dw}` (`du(ξ) = -f/k = 0`, `dv(ξ) = 0`, `dw = dw(ξ) η = 0`), yet the transformed
metric `ḡ` is **not** a Yamabe soliton with potential `ξ̄` for arbitrary `σ : ℝ` (it holds only
when `σ = τ̄`). -/
theorem counterexample_thm_F0_YS_converse :
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := 0
    let S₀ := semidirectBMetric3 A
    let u₀ : TauCeti.SemidirectProdR A → ℝ := fun _ ↦ 0
    let v₀ : TauCeti.SemidirectProdR A → ℝ := fun _ ↦ 0
    let w₀ : TauCeti.SemidirectProdR A → ℝ := fun _ ↦ 0
    have hu₀ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ) ∞ u₀ := contMDiff_const
    have hv₀ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ) ∞ v₀ := contMDiff_const
    have hw₀ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ) ∞ w₀ := contMDiff_const
    S₀.IsF5 ∧
      1 ≤ S₀.halfDim ∧
      IsVerticalTorseForming S₀ S₀.ξ (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) ∧
      (∀ x : TauCeti.SemidirectProdR A,
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) u₀ x (S₀.ξ x) = -((0 : ℝ) / 1) ∧
          mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) v₀ x (S₀.ξ x) = 0 ∧
          ∀ X : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) x,
            mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) w₀ x X =
              mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) w₀ x (S₀.ξ x) * S₀.η x X) ∧
      ¬ ∀ σ : ℝ, IsYamabeSolitonReeb (accRTransform S₀ u₀ v₀ w₀ hu₀ hv₀ hw₀) σ := by
  intro A S₀ u₀ v₀ w₀ hu₀ hv₀ hw₀
  have hcos : S₀.IsCosymplectic := isCosymplectic_semidirectBMetric3_zero
  rw [S₀.isCosymplectic_iff] at hcos
  have h5 : S₀.IsF5 := by
    rw [S₀.isF5_iff]
    intro x u v w
    rw [hcos x u v w, S₀.gmgComponent_four, S₀.leeFormThetaStar_def]
    have h0 : LinearMap.BilinForm.compRight
        (LinearMap.mk₂ ℝ (fun a b ↦ S₀.tensorF x a b (S₀.ξ x))
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) (S₀.φ x) = 0 := by
      ext a b; exact hcos x a (S₀.φ x b) (S₀.ξ x)
    rw [h0, LinearMap.BilinForm.metricTrace_zero, zero_div, neg_zero, zero_mul]
  have hn : 1 ≤ S₀.halfDim := by rw [halfDim_semidirectBMetric3]
  have htf : IsVerticalTorseForming S₀ S₀.ξ (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) := by
    refine ⟨?_, fun x ↦ (one_smul ℝ _).symm, fun _ ↦ one_ne_zero, contMDiff_const⟩
    rw [S₀.isTorseFormingField_iff]
    intro x u
    have hcov0 : S₀.cov S₀.ξ x u = 0 := by
      refine (S₀.metric.nondegenerate x).1 _ fun v ↦ ?_
      change S₀.metric x (S₀.cov S₀.ξ x u) v = 0
      rw [← S₀.tensorF_φ_left_ξ x u v, hcos x u (S₀.φ x v) (S₀.ξ x)]
    rw [hcov0]
    simp
  refine ⟨h5, hn, htf, fun x ↦ ?_, fun hall ↦ ?_⟩
  · simp [u₀, v₀, w₀, mvfderiv_const]
  · have h0 := ((thm_F0_YS_forward h5 hn htf hu₀ hv₀ hw₀ (hall 0)).1 1).2.2.2
    have h1 := ((thm_F0_YS_forward h5 hn htf hu₀ hv₀ hw₀ (hall 1)).1 1).2.2.2
    linarith

end ConverseCounterexample

end Papers.arxiv_2212_10982

end
