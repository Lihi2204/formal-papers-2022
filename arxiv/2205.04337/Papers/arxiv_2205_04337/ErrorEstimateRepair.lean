module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Zougheib, Toufic El Arwadi, Mohammad
   El-Hindi, "Energy decay analysis for Porous elastic system with microtemperature : A second
   spectrum approach", arXiv:2205.04337, https://arxiv.org/abs/2205.04337. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_04337.ErrorEstimate
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Compatible Initialization and Repaired Six-Term Theorem 4b (`arXiv:2205.04337v1`)

Constructs the discrete-compatible initial state `compatibleInitialState` solving discrete Eq. 1
and Eq. 2 simultaneously at `n = 0`, proves its `O(h²)` initial projected error, and establishes
the repaired full 6-term `O(h² + Δt²)` a priori error estimate (**Theorem 4b**, `main.tex:634-639`)
including `‖φ̂_h^n - φ_t(t_n)‖²`.

## Main declarations

- `Papers.«arxiv-2205.04337».compatibleInitialPair`,
  `Papers.«arxiv-2205.04337».compatibleInitialState`: discrete-compatible initial datum at `n = 0`.
- `Papers.«arxiv-2205.04337».isDiscreteStateCompatible_compatibleInitialState`,
  `Papers.«arxiv-2205.04337».errorEnergyZ_compatibleInitialState_le`: compatibility and `O(h²)`
  initial projected error.
- `Papers.«arxiv-2205.04337».apriori_error_six_terms_compatibleInit`: **Theorem 4b** (repaired full
  6-term `O(h² + Δt²)` a priori error estimate under compatible initialization).
-/

public section
noncomputable section
namespace Papers.arxiv_2205_04337

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
attribute [local instance] TauCeti.W1p0.instInnerProductSpace
private local instance instAddCommGroupFemSubspaceER (P : PorousCoefficients) {s : ℕ}
    (hs : 2 ≤ s) : AddCommGroup ↥(femSubspace P hs) := Submodule.addCommGroup (femSubspace P hs)
private local instance instModuleFemSubspaceER (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    Module ℝ ↥(femSubspace P hs) := Submodule.module (femSubspace P hs)

/-! ### Section 3: Discrete-compatible initial state and repaired 6-term Theorem 4b -/

private lemma existsUnique_of_inj_dual {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] Module.Dual ℝ V) (hA : Function.Injective A)
    (b : Module.Dual ℝ V) : ∃! x : V, A x = b := by
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hA b
  exact ⟨x, hx, fun y hy ↦ hA (hy.trans hx.symm)⟩

private abbrev FemPair (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) : Type :=
  ↥(femSubspace P hs) × ↥(femSubspace P hs)

private def compatPairBilin (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    FemPair P hs →ₗ[ℝ] Module.Dual ℝ (FemPair P hs) :=
  LinearMap.mk₂ ℝ (fun x y ↦
      P.μ * ⟪h10GradL P.l (x.1 : BeamH10 P.l), h10GradL P.l (y.1 : BeamH10 P.l)⟫_ℝ +
        P.b * ⟪h10ValL P.l (x.2 : BeamH10 P.l), h10GradL P.l (y.1 : BeamH10 P.l)⟫_ℝ +
        P.δ * ⟪h10GradL P.l (x.2 : BeamH10 P.l), h10GradL P.l (y.2 : BeamH10 P.l)⟫_ℝ +
        P.b * ⟪h10GradL P.l (x.1 : BeamH10 P.l), h10ValL P.l (y.2 : BeamH10 P.l)⟫_ℝ +
        P.ξ * ⟪h10ValL P.l (x.2 : BeamH10 P.l), h10ValL P.l (y.2 : BeamH10 P.l)⟫_ℝ)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add, inner_add_left]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, map_smul, inner_smul_left,
        conj_trivial]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add, inner_add_right]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, map_smul, inner_smul_right]; ring)

private def compatPairRhs (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (u₂ w₀ : BeamH20 P.l) :
    Module.Dual ℝ (FemPair P hs) where
  toFun y :=
    -P.ρ * ⟪h10ValL P.l (ritzProjL P hs (h20ToH10L P.l u₂)), h10ValL P.l (y.1 : BeamH10 P.l)⟫_ℝ -
    P.J * ⟪h10ValL P.l (ritzProjL P hs (h20ToH10L P.l u₂)), h10GradL P.l (y.2 : BeamH10 P.l)⟫_ℝ -
    P.d * ⟪h10GradL P.l (ritzProjL P hs (h20ToH10L P.l w₀)), h10ValL P.l (y.2 : BeamH10 P.l)⟫_ℝ
  map_add' _ _ := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add, inner_add_right]; ring
  map_smul' _ _ := by
    simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, map_smul, inner_smul_right,
      RingHom.id_apply, smul_eq_mul]; ring

private lemma existsUnique_compatPair_spec (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u₂ w₀ : BeamH20 P.l) :
    ∃ p : FemPair P hs,
      (∀ u_bar ∈ femSubspace P hs,
        P.ρ * ⟪h10ValL P.l (ritzProjL P hs (h20ToH10L P.l u₂)), h10ValL P.l u_bar⟫_ℝ +
          P.μ * ⟪h10GradL P.l (p.1 : BeamH10 P.l), h10GradL P.l u_bar⟫_ℝ +
          P.b * ⟪h10ValL P.l (p.2 : BeamH10 P.l), h10GradL P.l u_bar⟫_ℝ = 0) ∧
      (∀ φ_bar ∈ femSubspace P hs,
        P.J * ⟪h10ValL P.l (ritzProjL P hs (h20ToH10L P.l u₂)), h10GradL P.l φ_bar⟫_ℝ +
          P.δ * ⟪h10GradL P.l (p.2 : BeamH10 P.l), h10GradL P.l φ_bar⟫_ℝ +
          P.b * ⟪h10GradL P.l (p.1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
          P.ξ * ⟪h10ValL P.l (p.2 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
          P.d * ⟪h10GradL P.l (ritzProjL P hs (h20ToH10L P.l w₀)), h10ValL P.l φ_bar⟫_ℝ = 0) := by
  have hex : ∃! p : FemPair P hs, compatPairBilin P hs p = compatPairRhs P hs u₂ w₀ := by
    refine existsUnique_of_inj_dual (compatPairBilin P hs) ?_ (compatPairRhs P hs u₂ w₀)
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨u, φ⟩ hker
    have h0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hker) (u, φ)
    change P.μ * ⟪h10GradL P.l (u : BeamH10 P.l), h10GradL P.l (u : BeamH10 P.l)⟫_ℝ +
        P.b * ⟪h10ValL P.l (φ : BeamH10 P.l), h10GradL P.l (u : BeamH10 P.l)⟫_ℝ +
        P.δ * ⟪h10GradL P.l (φ : BeamH10 P.l), h10GradL P.l (φ : BeamH10 P.l)⟫_ℝ +
        P.b * ⟪h10GradL P.l (u : BeamH10 P.l), h10ValL P.l (φ : BeamH10 P.l)⟫_ℝ +
        P.ξ * ⟪h10ValL P.l (φ : BeamH10 P.l), h10ValL P.l (φ : BeamH10 P.l)⟫_ℝ = 0 at h0
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm (h10GradL P.l (u : BeamH10 P.l)) (h10ValL P.l (φ : BeamH10 P.l))] at h0
    set S : DiscreteState P hs := (u, 0, 0, φ, 0)
    have hE := (discreteEnergyQuadratic_eq_discreteEnergy P hs S).symm.trans
      (discreteEnergyQuadratic_eq P hs S)
    have hzero : ∀ (f : BeamH10 P.l →L[ℝ] BeamL2 P.l),
        ‖f ((0 : ↥(femSubspace P hs)) : BeamH10 P.l)‖ ^ 2 = 0 := by
      intro f; rw [ZeroMemClass.coe_zero, map_zero, norm_zero, sq, mul_zero]
    change discreteEnergy P hs S = (1 / 2 : ℝ) * (
      P.ρ * ‖h10ValL P.l ((0 : ↥(femSubspace P hs)) : BeamH10 P.l)‖ ^ 2 +
      P.μ * ‖h10GradL P.l (u : BeamH10 P.l)‖ ^ 2 +
      P.δ * ‖h10GradL P.l (φ : BeamH10 P.l)‖ ^ 2 +
      P.ξ * ‖h10ValL P.l (φ : BeamH10 P.l)‖ ^ 2 +
      (P.J * P.ρ / P.b) * ‖h10ValL P.l ((0 : ↥(femSubspace P hs)) : BeamH10 P.l)‖ ^ 2 +
      (P.J * P.μ / P.b) * ‖h10GradL P.l ((0 : ↥(femSubspace P hs)) : BeamH10 P.l)‖ ^ 2 +
      P.α * ‖h10ValL P.l ((0 : ↥(femSubspace P hs)) : BeamH10 P.l)‖ ^ 2 +
      2 * P.b * ⟪h10GradL P.l (u : BeamH10 P.l), h10ValL P.l (φ : BeamH10 P.l)⟫_ℝ) at hE
    rw [hzero (h10ValL P.l), hzero (h10GradL P.l)] at hE
    have hE0 : discreteEnergy P hs S = 0 := by linarith only [h0, hE]
    exact congrArg (fun x : DiscreteState P hs ↦ (x.1, x.2.2.2.1))
      ((discreteEnergy_eq_zero_iff P hs S).mp hE0)
  obtain ⟨p, hp, _⟩ := hex
  refine ⟨p, fun u_bar hu ↦ ?_, fun φ_bar hφ ↦ ?_⟩
  · have h := LinearMap.congr_fun hp (⟨u_bar, hu⟩, 0)
    dsimp only [compatPairBilin, LinearMap.mk₂_apply, compatPairRhs, LinearMap.coe_mk,
      AddHom.coe_mk] at h
    simp only [ZeroMemClass.coe_zero, map_zero, inner_zero_right, mul_zero, add_zero,
      sub_zero, neg_mul] at h
    change P.ρ * _ + P.μ * _ + P.b * _ = 0
    linear_combination h
  · have h := LinearMap.congr_fun hp (0, ⟨φ_bar, hφ⟩)
    dsimp only [compatPairBilin, LinearMap.mk₂_apply, compatPairRhs, LinearMap.coe_mk,
      AddHom.coe_mk] at h
    simp only [ZeroMemClass.coe_zero, map_zero, inner_zero_right, mul_zero, add_zero, zero_add,
      zero_sub] at h
    change P.J * _ + P.δ * _ + P.b * _ + P.ξ * _ + P.d * _ = 0
    linear_combination h

/-- Unique `(u_h^0, φ_h^0) ∈ (femSubspace P hs)²` solving discrete Eq. 1 and Eq. 2 simultaneously
for Ritz-projected `(P_h^0 u₂, P_h^0 w₀)`. -/
def compatibleInitialPair (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (u₂ w₀ : BeamH20 P.l) :
    ↥(femSubspace P hs) × ↥(femSubspace P hs) := (existsUnique_compatPair_spec P hs u₂ w₀).choose

private lemma compatibleInitialPair_eq1 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u₂ w₀ : BeamH20 P.l) {u_bar : BeamH10 P.l} (hu : u_bar ∈ femSubspace P hs) :
    let p := compatibleInitialPair P hs u₂ w₀
    P.ρ * ⟪h10ValL P.l (ritzProjL P hs (h20ToH10L P.l u₂)), h10ValL P.l u_bar⟫_ℝ +
      P.μ * ⟪h10GradL P.l (p.1 : BeamH10 P.l), h10GradL P.l u_bar⟫_ℝ +
      P.b * ⟪h10ValL P.l (p.2 : BeamH10 P.l), h10GradL P.l u_bar⟫_ℝ = 0 :=
  (existsUnique_compatPair_spec P hs u₂ w₀).choose_spec.1 u_bar hu

private lemma compatibleInitialPair_eq2 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u₂ w₀ : BeamH20 P.l) {φ_bar : BeamH10 P.l} (hφ : φ_bar ∈ femSubspace P hs) :
    let p := compatibleInitialPair P hs u₂ w₀
    P.J * ⟪h10ValL P.l (ritzProjL P hs (h20ToH10L P.l u₂)), h10GradL P.l φ_bar⟫_ℝ +
      P.δ * ⟪h10GradL P.l (p.2 : BeamH10 P.l), h10GradL P.l φ_bar⟫_ℝ +
      P.b * ⟪h10GradL P.l (p.1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
      P.ξ * ⟪h10ValL P.l (p.2 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
      P.d * ⟪h10GradL P.l (ritzProjL P hs (h20ToH10L P.l w₀)), h10ValL P.l φ_bar⟫_ℝ = 0 :=
  (existsUnique_compatPair_spec P hs u₂ w₀).choose_spec.2 φ_bar hφ

attribute [irreducible] compatibleInitialPair

/-- Discrete-compatible initial state `(u_h^0, P_h^0 u₁, P_h^0 u₂, φ_h^0, P_h^0 w₀)` satisfying
both discrete Eq. 1 and discrete Eq. 2 at `n = 0`. -/
@[expose] def compatibleInitialState (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u₂ u₁ w₀ : BeamH20 P.l) : DiscreteState P hs :=
  let p := compatibleInitialPair P hs u₂ w₀
  (p.1, ritzProjOntoL P hs (h20ToH10L P.l u₁), ritzProjOntoL P hs (h20ToH10L P.l u₂),
   p.2, ritzProjOntoL P hs (h20ToH10L P.l w₀))

/-- `compatibleInitialState` satisfies discrete first-equation compatibility. -/
theorem isDiscreteStateCompatible_compatibleInitialState (P : PorousCoefficients) {s : ℕ}
    (hs : 2 ≤ s) (u₂ u₁ w₀ : BeamH20 P.l) :
    IsDiscreteStateCompatible P hs (compatibleInitialState P hs u₂ u₁ w₀) := by
  rw [isDiscreteStateCompatible_iff, isDiscreteEq1Compatible_iff]
  dsimp only [compatibleInitialState]
  intro _ hu; rw [coe_ritzProjOntoL_apply]; exact compatibleInitialPair_eq1 P hs u₂ w₀ hu

private lemma coe_projErr_1 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (u u_t u_tt φ w : ℝ → BeamH10 P.l) (seq : ℕ → DiscreteState P hs) (n : ℕ) :
    ((projectedErrorState P hs Δt u u_t u_tt φ w seq n).1 : BeamH10 P.l) =
      ((seq n).1 : BeamH10 P.l) - ritzProjL P hs (u (timeGrid Δt n)) := by
  rw [projectedErrorState_def]; dsimp only; rw [Submodule.coe_sub, coe_ritzProjOntoL_apply]

private lemma coe_projErr_2 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (u u_t u_tt φ w : ℝ → BeamH10 P.l) (seq : ℕ → DiscreteState P hs) (n : ℕ) :
    ((projectedErrorState P hs Δt u u_t u_tt φ w seq n).2.1 : BeamH10 P.l) =
      ((seq n).2.1 : BeamH10 P.l) - ritzProjL P hs (u_t (timeGrid Δt n)) := by
  rw [projectedErrorState_def]; dsimp only; rw [Submodule.coe_sub, coe_ritzProjOntoL_apply]

private lemma coe_projErr_3 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (u u_t u_tt φ w : ℝ → BeamH10 P.l) (seq : ℕ → DiscreteState P hs) (n : ℕ) :
    ((projectedErrorState P hs Δt u u_t u_tt φ w seq n).2.2.1 : BeamH10 P.l) =
      (effectiveAccel P hs seq n : BeamH10 P.l) - ritzProjL P hs (u_tt (timeGrid Δt n)) := by
  rw [projectedErrorState_def]; dsimp only; rw [Submodule.coe_sub, coe_ritzProjOntoL_apply]

private lemma coe_projErr_4 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (u u_t u_tt φ w : ℝ → BeamH10 P.l) (seq : ℕ → DiscreteState P hs) (n : ℕ) :
    ((projectedErrorState P hs Δt u u_t u_tt φ w seq n).2.2.2.1 : BeamH10 P.l) =
      ((seq n).2.2.2.1 : BeamH10 P.l) - ritzProjL P hs (φ (timeGrid Δt n)) := by
  rw [projectedErrorState_def]; dsimp only; rw [Submodule.coe_sub, coe_ritzProjOntoL_apply]

private lemma coe_projErr_5 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (u u_t u_tt φ w : ℝ → BeamH10 P.l) (seq : ℕ → DiscreteState P hs) (n : ℕ) :
    ((projectedErrorState P hs Δt u u_t u_tt φ w seq n).2.2.2.2 : BeamH10 P.l) =
      ((seq n).2.2.2.2 : BeamH10 P.l) - ritzProjL P hs (w (timeGrid Δt n)) := by
  rw [projectedErrorState_def]; dsimp only; rw [Submodule.coe_sub, coe_ritzProjOntoL_apply]

private lemma compatInit_1 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u₂ u₁ w₀ : BeamH20 P.l) :
    (compatibleInitialState P hs u₂ u₁ w₀).1 = (compatibleInitialPair P hs u₂ w₀).1 := rfl

private lemma compatInit_2 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u₂ u₁ w₀ : BeamH20 P.l) :
    (compatibleInitialState P hs u₂ u₁ w₀).2.1 = ritzProjOntoL P hs (h20ToH10L P.l u₁) := rfl

private lemma compatInit_3 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u₂ u₁ w₀ : BeamH20 P.l) :
    (compatibleInitialState P hs u₂ u₁ w₀).2.2.1 = ritzProjOntoL P hs (h20ToH10L P.l u₂) := rfl

private lemma compatInit_4 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u₂ u₁ w₀ : BeamH20 P.l) :
    (compatibleInitialState P hs u₂ u₁ w₀).2.2.2.1 = (compatibleInitialPair P hs u₂ w₀).2 := rfl

private lemma compatInit_5 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u₂ u₁ w₀ : BeamH20 P.l) :
    (compatibleInitialState P hs u₂ u₁ w₀).2.2.2.2 = ritzProjOntoL P hs (h20ToH10L P.l w₀) := rfl

private lemma inner_mul_le_young_h {l c A B ε h : ℝ} (hc : 0 < c) (hε : 0 < ε)
    {x y : BeamL2 l} (hx : ‖x‖ ≤ h * A) (hy : ‖y‖ ≤ B) :
    c * ⟪x, y⟫_ℝ ≤ ((c * A) ^ 2 / (4 * ε)) * h ^ 2 + ε * B ^ 2 := by
  have h1 : c * ⟪x, y⟫_ℝ ≤ (c * (h * A)) * B := by
    have hAB := mul_le_mul hx hy (norm_nonneg y) ((norm_nonneg x).trans hx)
    calc c * ⟪x, y⟫_ℝ ≤ c * (h * A * B) :=
          mul_le_mul_of_nonneg_left ((real_inner_le_norm x y).trans hAB) hc.le
      _ = (c * (h * A)) * B := by ring
  have hsp : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hexp : (c * (h * A) / (2 * Real.sqrt ε) - Real.sqrt ε * B) ^ 2 =
      ((c * A) ^ 2 / (4 * ε)) * h ^ 2 + ε * B ^ 2 - (c * (h * A)) * B := by
    field_simp [hε.ne', hsp.ne']; rw [Real.sq_sqrt hε.le]; ring
  linarith [sq_nonneg (c * (h * A) / (2 * Real.sqrt ε) - Real.sqrt ε * B)]

/-- Explicit `s`-independent constant for the `O(h²)` initial error of `compatibleInitialState`. -/
@[expose] def compatInitErrorConst (P : PorousCoefficients) (u₀ u₂ φ₀ w₀ : BeamH20 P.l) : ℝ :=
  let c₁ := errorCoercivityConst P
  (2 / c₁) * ((P.ρ * P.l * ‖h20GradL P.l u₂‖) ^ 2 / (c₁ * P.μ) +
    (P.b * ‖h20GradL P.l φ₀‖) ^ 2 / (c₁ * P.μ) +
    (P.J * ‖h20GradL P.l u₂‖) ^ 2 / (2 * c₁ * P.δ) +
    (P.b * ‖h20LaplacianL P.l u₀‖) ^ 2 / (2 * c₁ * P.ξ / 3) +
    (P.ξ * ‖h20GradL P.l φ₀‖) ^ 2 / (2 * c₁ * P.ξ / 3) +
    (P.d * ‖h20LaplacianL P.l w₀‖) ^ 2 / (2 * c₁ * P.ξ / 3))

private lemma compatInit_young_step (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u₀ u₂ φ₀ w₀ : BeamH20 P.l) (e₀ q₀ : BeamH10 P.l) :
    let c₁ := errorCoercivityConst P; let h := meshStep P s
    P.ρ * ⟪h10ValL P.l (h20ToH10L P.l u₂ - ritzProjL P hs (h20ToH10L P.l u₂)),
        h10ValL P.l e₀⟫_ℝ +
      P.b * ⟪h10ValL P.l (h20ToH10L P.l φ₀ - ritzProjL P hs (h20ToH10L P.l φ₀)),
        h10GradL P.l e₀⟫_ℝ +
      P.J * ⟪h10ValL P.l (h20ToH10L P.l u₂ - ritzProjL P hs (h20ToH10L P.l u₂)),
        h10GradL P.l q₀⟫_ℝ +
      P.b * ⟪h10GradL P.l (h20ToH10L P.l u₀ - ritzProjL P hs (h20ToH10L P.l u₀)),
        h10ValL P.l q₀⟫_ℝ +
      P.ξ * ⟪h10ValL P.l (h20ToH10L P.l φ₀ - ritzProjL P hs (h20ToH10L P.l φ₀)),
        h10ValL P.l q₀⟫_ℝ +
      P.d * ⟪h10GradL P.l (h20ToH10L P.l w₀ - ritzProjL P hs (h20ToH10L P.l w₀)),
        h10ValL P.l q₀⟫_ℝ ≤
      ((c₁ / 2) * compatInitErrorConst P u₀ u₂ φ₀ w₀) * h ^ 2 +
        (c₁ / 2) * (P.μ * ‖h10GradL P.l e₀‖ ^ 2 + P.δ * ‖h10GradL P.l q₀‖ ^ 2 +
          P.ξ * ‖h10ValL P.l q₀‖ ^ 2) := by
  intro c₁ h; have hc₁ : 0 < c₁ := errorCoercivityConst_pos P
  have hb_v (f : BeamH20 P.l) :
      ‖h10ValL P.l (h20ToH10L P.l f - ritzProjL P hs (h20ToH10L P.l f))‖ ≤
        h * ‖h20GradL P.l f‖ := by
    have hb := norm_h10Val_sub_ritzProjL_le P hs (h20ToH10L P.l f)
    rwa [← h20GradL_apply] at hb
  have h1 : P.ρ * ⟪h10ValL P.l (h20ToH10L P.l u₂ - ritzProjL P hs (h20ToH10L P.l u₂)),
        h10ValL P.l e₀⟫_ℝ ≤
      ((P.ρ * P.l * ‖h20GradL P.l u₂‖) ^ 2 / (c₁ * P.μ)) * h ^ 2 +
        (c₁ / 4) * (P.μ * ‖h10GradL P.l e₀‖ ^ 2) :=
    (inner_mul_le_young_h P.ρ_pos (by have := P.μ_pos; have := P.l_pos; positivity)
      (hb_v u₂) (norm_h10Val_le_mul_grad P e₀) (ε := c₁ * P.μ / (4 * P.l ^ 2))).trans_eq
      (by field_simp [hc₁.ne', P.μ_pos.ne', P.l_pos.ne'])
  have h2 : P.b * ⟪h10ValL P.l (h20ToH10L P.l φ₀ - ritzProjL P hs (h20ToH10L P.l φ₀)),
        h10GradL P.l e₀⟫_ℝ ≤
      ((P.b * ‖h20GradL P.l φ₀‖) ^ 2 / (c₁ * P.μ)) * h ^ 2 +
        (c₁ / 4) * (P.μ * ‖h10GradL P.l e₀‖ ^ 2) :=
    (inner_mul_le_young_h P.b_pos (by have := P.μ_pos; positivity)
      (hb_v φ₀) le_rfl (ε := c₁ * P.μ / 4)).trans_eq
      (by field_simp [hc₁.ne', P.μ_pos.ne'])
  have h3 : P.J * ⟪h10ValL P.l (h20ToH10L P.l u₂ - ritzProjL P hs (h20ToH10L P.l u₂)),
        h10GradL P.l q₀⟫_ℝ ≤
      ((P.J * ‖h20GradL P.l u₂‖) ^ 2 / (2 * c₁ * P.δ)) * h ^ 2 +
        (c₁ / 2) * (P.δ * ‖h10GradL P.l q₀‖ ^ 2) :=
    (inner_mul_le_young_h P.J_pos (by have := P.δ_pos; positivity)
      (hb_v u₂) le_rfl (ε := c₁ * P.δ / 2)).trans_eq
      (by field_simp [hc₁.ne', P.δ_pos.ne']; ring)
  have h4 : P.b * ⟪h10GradL P.l (h20ToH10L P.l u₀ - ritzProjL P hs (h20ToH10L P.l u₀)),
        h10ValL P.l q₀⟫_ℝ ≤
      ((P.b * ‖h20LaplacianL P.l u₀‖) ^ 2 / (2 * c₁ * P.ξ / 3)) * h ^ 2 +
        (c₁ / 6) * (P.ξ * ‖h10ValL P.l q₀‖ ^ 2) :=
    (inner_mul_le_young_h P.b_pos (by have := P.ξ_pos; positivity)
      (norm_h10Grad_h20_sub_ritzProjL_le P hs u₀) le_rfl (ε := c₁ * P.ξ / 6)).trans_eq
      (by field_simp [hc₁.ne', P.ξ_pos.ne']; ring)
  have h5 : P.ξ * ⟪h10ValL P.l (h20ToH10L P.l φ₀ - ritzProjL P hs (h20ToH10L P.l φ₀)),
        h10ValL P.l q₀⟫_ℝ ≤
      ((P.ξ * ‖h20GradL P.l φ₀‖) ^ 2 / (2 * c₁ * P.ξ / 3)) * h ^ 2 +
        (c₁ / 6) * (P.ξ * ‖h10ValL P.l q₀‖ ^ 2) :=
    (inner_mul_le_young_h P.ξ_pos (by have := P.ξ_pos; positivity)
      (hb_v φ₀) le_rfl (ε := c₁ * P.ξ / 6)).trans_eq
      (by field_simp [hc₁.ne', P.ξ_pos.ne']; ring)
  have h6 : P.d * ⟪h10GradL P.l (h20ToH10L P.l w₀ - ritzProjL P hs (h20ToH10L P.l w₀)),
        h10ValL P.l q₀⟫_ℝ ≤
      ((P.d * ‖h20LaplacianL P.l w₀‖) ^ 2 / (2 * c₁ * P.ξ / 3)) * h ^ 2 +
        (c₁ / 6) * (P.ξ * ‖h10ValL P.l q₀‖ ^ 2) :=
    (inner_mul_le_young_h P.d_pos (by have := P.ξ_pos; positivity)
      (norm_h10Grad_h20_sub_ritzProjL_le P hs w₀) le_rfl (ε := c₁ * P.ξ / 6)).trans_eq
      (by field_simp [hc₁.ne', P.ξ_pos.ne']; ring)
  have hfac : (c₁ / 2) * compatInitErrorConst P u₀ u₂ φ₀ w₀ =
      (P.ρ * P.l * ‖h20GradL P.l u₂‖) ^ 2 / (c₁ * P.μ) +
      (P.b * ‖h20GradL P.l φ₀‖) ^ 2 / (c₁ * P.μ) +
      (P.J * ‖h20GradL P.l u₂‖) ^ 2 / (2 * c₁ * P.δ) +
      (P.b * ‖h20LaplacianL P.l u₀‖) ^ 2 / (2 * c₁ * P.ξ / 3) +
      (P.ξ * ‖h20GradL P.l φ₀‖) ^ 2 / (2 * c₁ * P.ξ / 3) +
      (P.d * ‖h20LaplacianL P.l w₀‖) ^ 2 / (2 * c₁ * P.ξ / 3) := by
    dsimp only [compatInitErrorConst, c₁]
    field_simp [(errorCoercivityConst_pos P).ne']
  rw [hfac]; linarith only [h1, h2, h3, h4, h5, h6]

private lemma compat_init_energy_algebra {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H]
    {twoE Z_val μ δ ξ ρ b J d : ℝ}
    {ut_c ut_d e_val e_grad q_val q_grad u_gc u_gd φ_vc φ_vd φ_gc w_gc w_gd : H}
    (h2E : twoE = Z_val + 2 * b * ⟪e_grad, q_val⟫_ℝ)
    (hZ : Z_val = μ * ⟪e_grad, e_grad⟫_ℝ + δ * ⟪q_grad, q_grad⟫_ℝ + ξ * ⟪q_val, q_val⟫_ℝ)
    (hd1 : ρ * ⟪ut_d, e_val⟫_ℝ + μ * (⟪e_grad, e_grad⟫_ℝ + ⟪u_gc, e_grad⟫_ℝ) +
        b * (⟪q_val, e_grad⟫_ℝ + ⟪φ_vd, e_grad⟫_ℝ) = 0)
    (hc1 : ρ * ⟪ut_c, e_val⟫_ℝ + μ * ⟪u_gc, e_grad⟫_ℝ + b * ⟪φ_vc, e_grad⟫_ℝ = 0)
    (hd2 : J * ⟪ut_d, q_grad⟫_ℝ + δ * (⟪q_grad, q_grad⟫_ℝ + ⟪φ_gc, q_grad⟫_ℝ) +
        b * (⟪e_grad, q_val⟫_ℝ + ⟪u_gd, q_val⟫_ℝ) + ξ * (⟪q_val, q_val⟫_ℝ + ⟪φ_vd, q_val⟫_ℝ) +
        d * ⟪w_gd, q_val⟫_ℝ = 0)
    (hc2 : J * ⟪ut_c, q_grad⟫_ℝ + δ * ⟪φ_gc, q_grad⟫_ℝ + b * ⟪u_gc, q_val⟫_ℝ +
        ξ * ⟪φ_vc, q_val⟫_ℝ + d * ⟪w_gc, q_val⟫_ℝ = 0) :
    twoE = ρ * ⟪ut_c - ut_d, e_val⟫_ℝ + b * ⟪φ_vc - φ_vd, e_grad⟫_ℝ +
      J * ⟪ut_c - ut_d, q_grad⟫_ℝ + b * ⟪u_gc - u_gd, q_val⟫_ℝ +
      ξ * ⟪φ_vc - φ_vd, q_val⟫_ℝ + d * ⟪w_gc - w_gd, q_val⟫_ℝ := by
  rw [inner_sub_left, inner_sub_left, inner_sub_left, inner_sub_left, inner_sub_left,
    inner_sub_left]
  have hcomm : ⟪q_val, e_grad⟫_ℝ = ⟪e_grad, q_val⟫_ℝ := real_inner_comm e_grad q_val
  linear_combination h2E + hZ + hd1 - hc1 + hd2 - hc2 - b * hcomm

private lemma errorEnergyZ_of_coe_235_zeros (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (S : DiscreteState P hs) (h2 : (S.2.1 : BeamH10 P.l) = 0)
    (h3 : (S.2.2.1 : BeamH10 P.l) = 0) (h5 : (S.2.2.2.2 : BeamH10 P.l) = 0) :
    errorEnergyZ P hs S = P.μ * ‖h10GradL P.l (S.1 : BeamH10 P.l)‖ ^ 2 +
      P.δ * ‖h10GradL P.l (S.2.2.2.1 : BeamH10 P.l)‖ ^ 2 +
      P.ξ * ‖h10ValL P.l (S.2.2.2.1 : BeamH10 P.l)‖ ^ 2 := by
  rw [errorEnergyZ_def, h2, h3, h5]
  simp only [map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, zero_add]

private lemma compatInit_hd1_expanded (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u₀ u₂ φ₀ w₀ : BeamH20 P.l) {e₀ q₀ : BeamH10 P.l} (he₀_mem : e₀ ∈ femSubspace P hs)
    (he₀_eq : ((compatibleInitialPair P hs u₂ w₀).1 : BeamH10 P.l) =
      e₀ + ritzProjL P hs (h20ToH10L P.l u₀))
    (hq₀_eq : ((compatibleInitialPair P hs u₂ w₀).2 : BeamH10 P.l) =
      q₀ + ritzProjL P hs (h20ToH10L P.l φ₀)) :
    P.ρ * ⟪h10ValL P.l (ritzProjL P hs (h20ToH10L P.l u₂)), h10ValL P.l e₀⟫_ℝ +
      P.μ * (⟪h10GradL P.l e₀, h10GradL P.l e₀⟫_ℝ +
        ⟪h10GradL P.l (h20ToH10L P.l u₀), h10GradL P.l e₀⟫_ℝ) +
      P.b * (⟪h10ValL P.l q₀, h10GradL P.l e₀⟫_ℝ +
        ⟪h10ValL P.l (ritzProjL P hs (h20ToH10L P.l φ₀)), h10GradL P.l e₀⟫_ℝ) = 0 := by
  have hd1 := compatibleInitialPair_eq1 P hs u₂ w₀ he₀_mem
  dsimp only at hd1
  rw [he₀_eq, hq₀_eq] at hd1
  simp only [map_add, inner_add_left] at hd1
  rwa [inner_h10Grad_ritzProjL P hs (h20ToH10L P.l u₀) he₀_mem] at hd1

private lemma compatInit_hd2_expanded (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u₀ u₂ φ₀ w₀ : BeamH20 P.l) {e₀ q₀ : BeamH10 P.l} (hq₀_mem : q₀ ∈ femSubspace P hs)
    (he₀_eq : ((compatibleInitialPair P hs u₂ w₀).1 : BeamH10 P.l) =
      e₀ + ritzProjL P hs (h20ToH10L P.l u₀))
    (hq₀_eq : ((compatibleInitialPair P hs u₂ w₀).2 : BeamH10 P.l) =
      q₀ + ritzProjL P hs (h20ToH10L P.l φ₀)) :
    P.J * ⟪h10ValL P.l (ritzProjL P hs (h20ToH10L P.l u₂)), h10GradL P.l q₀⟫_ℝ +
      P.δ * (⟪h10GradL P.l q₀, h10GradL P.l q₀⟫_ℝ +
        ⟪h10GradL P.l (h20ToH10L P.l φ₀), h10GradL P.l q₀⟫_ℝ) +
      P.b * (⟪h10GradL P.l e₀, h10ValL P.l q₀⟫_ℝ +
        ⟪h10GradL P.l (ritzProjL P hs (h20ToH10L P.l u₀)), h10ValL P.l q₀⟫_ℝ) +
      P.ξ * (⟪h10ValL P.l q₀, h10ValL P.l q₀⟫_ℝ +
        ⟪h10ValL P.l (ritzProjL P hs (h20ToH10L P.l φ₀)), h10ValL P.l q₀⟫_ℝ) +
      P.d * ⟪h10GradL P.l (ritzProjL P hs (h20ToH10L P.l w₀)), h10ValL P.l q₀⟫_ℝ = 0 := by
  have hd2 := compatibleInitialPair_eq2 P hs u₂ w₀ hq₀_mem
  dsimp only at hd2
  rw [he₀_eq, hq₀_eq] at hd2
  simp only [map_add, inner_add_left] at hd2
  rwa [inner_h10Grad_ritzProjL P hs (h20ToH10L P.l φ₀) hq₀_mem] at hd2

private lemma compatInit_young_step_sub (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u₀ u₂ φ₀ w₀ : BeamH20 P.l) (e₀ q₀ : BeamH10 P.l) :
    let c₁ := errorCoercivityConst P; let h := meshStep P s
    P.ρ * ⟪h10ValL P.l (h20ToH10L P.l u₂) - h10ValL P.l (ritzProjL P hs (h20ToH10L P.l u₂)),
        h10ValL P.l e₀⟫_ℝ +
      P.b * ⟪h10ValL P.l (h20ToH10L P.l φ₀) - h10ValL P.l (ritzProjL P hs (h20ToH10L P.l φ₀)),
        h10GradL P.l e₀⟫_ℝ +
      P.J * ⟪h10ValL P.l (h20ToH10L P.l u₂) - h10ValL P.l (ritzProjL P hs (h20ToH10L P.l u₂)),
        h10GradL P.l q₀⟫_ℝ +
      P.b * ⟪h10GradL P.l (h20ToH10L P.l u₀) - h10GradL P.l (ritzProjL P hs (h20ToH10L P.l u₀)),
        h10ValL P.l q₀⟫_ℝ +
      P.ξ * ⟪h10ValL P.l (h20ToH10L P.l φ₀) - h10ValL P.l (ritzProjL P hs (h20ToH10L P.l φ₀)),
        h10ValL P.l q₀⟫_ℝ +
      P.d * ⟪h10GradL P.l (h20ToH10L P.l w₀) - h10GradL P.l (ritzProjL P hs (h20ToH10L P.l w₀)),
        h10ValL P.l q₀⟫_ℝ ≤
      ((c₁ / 2) * compatInitErrorConst P u₀ u₂ φ₀ w₀) * h ^ 2 +
        (c₁ / 2) * (P.μ * ‖h10GradL P.l e₀‖ ^ 2 + P.δ * ‖h10GradL P.l q₀‖ ^ 2 +
          P.ξ * ‖h10ValL P.l q₀‖ ^ 2) := by
  have h := compatInit_young_step P hs u₀ u₂ φ₀ w₀ e₀ q₀
  simp only [map_sub] at h
  exact h

private lemma compatInit_projErr_235_zero (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    {u u_t u_tt φ w : ℝ → BeamH20 P.l} {seq : ℕ → DiscreteState P hs}
    (h0 : seq 0 = compatibleInitialState P hs (u_tt 0) (u_t 0) (w 0)) :
    let E₀ := projectedErrorState P hs Δt (fun t ↦ h20ToH10L P.l (u t))
      (fun t ↦ h20ToH10L P.l (u_t t)) (fun t ↦ h20ToH10L P.l (u_tt t))
      (fun t ↦ h20ToH10L P.l (φ t)) (fun t ↦ h20ToH10L P.l (w t)) seq 0
    (E₀.2.1 : BeamH10 P.l) = 0 ∧ (E₀.2.2.1 : BeamH10 P.l) = 0 ∧
      (E₀.2.2.2.2 : BeamH10 P.l) = 0 := by
  intro E₀
  have hcomp0 : IsDiscreteStateCompatible P hs (seq 0) :=
    h0 ▸ isDiscreteStateCompatible_compatibleInitialState P hs (u_tt 0) (u_t 0) (w 0)
  refine ⟨?_, ?_, ?_⟩
  · rw [coe_projErr_2, timeGrid_zero,
      congrArg (fun S : DiscreteState P hs ↦ S.2.1) h0, compatInit_2,
      coe_ritzProjOntoL_apply, sub_self]
  · rw [coe_projErr_3, effectiveAccel_eq_of_compatible P hs hcomp0, timeGrid_zero,
      congrArg (fun S : DiscreteState P hs ↦ S.2.2.1) h0, compatInit_3,
      coe_ritzProjOntoL_apply, sub_self]
  · rw [coe_projErr_5, timeGrid_zero,
      congrArg (fun S : DiscreteState P hs ↦ S.2.2.2.2) h0, compatInit_5,
      coe_ritzProjOntoL_apply, sub_self]

private lemma compatInit_projErr_14_eq (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    {u u_t u_tt φ w : ℝ → BeamH20 P.l} {seq : ℕ → DiscreteState P hs}
    (h0 : seq 0 = compatibleInitialState P hs (u_tt 0) (u_t 0) (w 0)) :
    let E₀ := projectedErrorState P hs Δt (fun t ↦ h20ToH10L P.l (u t))
      (fun t ↦ h20ToH10L P.l (u_t t)) (fun t ↦ h20ToH10L P.l (u_tt t))
      (fun t ↦ h20ToH10L P.l (φ t)) (fun t ↦ h20ToH10L P.l (w t)) seq 0
    ((compatibleInitialPair P hs (u_tt 0) (w 0)).1 : BeamH10 P.l) =
        (E₀.1 : BeamH10 P.l) + ritzProjL P hs (h20ToH10L P.l (u 0)) ∧
      ((compatibleInitialPair P hs (u_tt 0) (w 0)).2 : BeamH10 P.l) =
        (E₀.2.2.2.1 : BeamH10 P.l) + ritzProjL P hs (h20ToH10L P.l (φ 0)) := by
  intro E₀
  refine ⟨?_, ?_⟩
  · have he : (E₀.1 : BeamH10 P.l) =
        ((compatibleInitialPair P hs (u_tt 0) (w 0)).1 : BeamH10 P.l) -
          ritzProjL P hs (h20ToH10L P.l (u 0)) := by
      rw [coe_projErr_1, timeGrid_zero,
        congrArg (fun S : DiscreteState P hs ↦ S.1) h0, compatInit_1]
    rw [he, sub_add_cancel]
  · have hq : (E₀.2.2.2.1 : BeamH10 P.l) =
        ((compatibleInitialPair P hs (u_tt 0) (w 0)).2 : BeamH10 P.l) -
          ritzProjL P hs (h20ToH10L P.l (φ 0)) := by
      rw [coe_projErr_4, timeGrid_zero,
        congrArg (fun S : DiscreteState P hs ↦ S.2.2.2.1) h0, compatInit_4]
    rw [hq, sub_add_cancel]

/-- **`O(h²)` initial projected error energy** for `compatibleInitialState` whenever
`(u₀, u₂, φ₀, w₀)` satisfies continuous `WeakEq1` and `WeakEq2`. -/
theorem errorEnergyZ_compatibleInitialState_le (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (Δt : ℝ) {u u_t u_tt φ w : ℝ → BeamH20 P.l} {seq : ℕ → DiscreteState P hs}
    (h0 : seq 0 = compatibleInitialState P hs (u_tt 0) (u_t 0) (w 0))
    (heq1 : WeakEq1 P (h20ToH10L P.l (u 0)) (h20ValL P.l (u_tt 0)) (h20ToH10L P.l (φ 0)))
    (heq2 : WeakEq2 P (h20ToH10L P.l (u 0)) (h20ValL P.l (u_tt 0)) (h20ToH10L P.l (φ 0))
      (h20ToH10L P.l (w 0))) :
    errorEnergyZ P hs (projectedErrorState P hs Δt
      (fun t ↦ h20ToH10L P.l (u t)) (fun t ↦ h20ToH10L P.l (u_t t))
      (fun t ↦ h20ToH10L P.l (u_tt t)) (fun t ↦ h20ToH10L P.l (φ t))
      (fun t ↦ h20ToH10L P.l (w t)) seq 0) ≤
      compatInitErrorConst P (u 0) (u_tt 0) (φ 0) (w 0) * (meshStep P s) ^ 2 := by
  let E₀ := projectedErrorState P hs Δt (fun t ↦ h20ToH10L P.l (u t))
    (fun t ↦ h20ToH10L P.l (u_t t)) (fun t ↦ h20ToH10L P.l (u_tt t))
    (fun t ↦ h20ToH10L P.l (φ t)) (fun t ↦ h20ToH10L P.l (w t)) seq 0
  obtain ⟨h2, h3, h5⟩ := compatInit_projErr_235_zero P hs Δt (u := u) (u_t := u_t) (u_tt := u_tt)
    (φ := φ) (w := w) h0
  obtain ⟨he₀_eq, hq₀_eq⟩ := compatInit_projErr_14_eq P hs Δt (u := u) (u_t := u_t) (u_tt := u_tt)
    (φ := φ) (w := w) h0
  have hZ_eq := errorEnergyZ_of_coe_235_zeros P hs E₀ h2 h3 h5
  let e₀ : BeamH10 P.l := (E₀.1 : BeamH10 P.l)
  let q₀ : BeamH10 P.l := (E₀.2.2.2.1 : BeamH10 P.l)
  have hZ_inner : errorEnergyZ P hs E₀ =
      P.μ * ⟪h10GradL P.l e₀, h10GradL P.l e₀⟫_ℝ +
        P.δ * ⟪h10GradL P.l q₀, h10GradL P.l q₀⟫_ℝ +
        P.ξ * ⟪h10ValL P.l q₀, h10ValL P.l q₀⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact hZ_eq
  have hd1 := compatInit_hd1_expanded P hs (u 0) (u_tt 0) (φ 0) (w 0) E₀.1.2 he₀_eq hq₀_eq
  have hd2 := compatInit_hd2_expanded P hs (u 0) (u_tt 0) (φ 0) (w 0) E₀.2.2.2.1.2 he₀_eq hq₀_eq
  have hc1 := heq1 e₀; have hc2 := heq2 q₀
  rw [h20ValL_apply] at hc1 hc2
  have h2E_raw := two_mul_discreteEnergy_eq_errorEnergyZ_add P hs E₀
  have h2E := compat_init_energy_algebra h2E_raw hZ_inner hd1 hc1 hd2 hc2
  have hcoer := (errorEnergyZ_equiv_two_mul_discreteEnergy P hs E₀).1
  have hyoung := compatInit_young_step_sub P hs (u 0) (u_tt 0) (φ 0) (w 0) e₀ q₀
  have hle : 2 * discreteEnergy P hs E₀ ≤
      ((errorCoercivityConst P / 2) * compatInitErrorConst P (u 0) (u_tt 0) (φ 0) (w 0)) *
        meshStep P s ^ 2 + (errorCoercivityConst P / 2) * errorEnergyZ P hs E₀ := by
    rw [hZ_eq]; exact h2E.trans_le hyoung
  have hhalf : (errorCoercivityConst P / 2) * errorEnergyZ P hs E₀ ≤
      (errorCoercivityConst P / 2) * (compatInitErrorConst P (u 0) (u_tt 0) (φ 0) (w 0) *
        meshStep P s ^ 2) := by linarith only [hcoer, hle]
  exact le_of_mul_le_mul_left hhalf (div_pos (errorCoercivityConst_pos P) two_pos)

private def alphaMassBilin (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    ↥(femSubspace P hs) →ₗ[ℝ] Module.Dual ℝ ↥(femSubspace P hs) :=
  LinearMap.mk₂ ℝ (fun x y ↦ P.α * ⟪h10ValL P.l (x : BeamH10 P.l), h10ValL P.l (y : BeamH10 P.l)⟫_ℝ)
    (fun _ _ _ ↦ by simp only [Submodule.coe_add, map_add, inner_add_left]; ring)
    (fun _ _ _ ↦ by simp only [SetLike.val_smul, map_smul, inner_smul_left, conj_trivial]; ring)
    (fun _ _ _ ↦ by simp only [Submodule.coe_add, map_add, inner_add_right]; ring)
    (fun _ _ _ ↦ by simp only [SetLike.val_smul, map_smul, inner_smul_right]; ring)

private def eq3InitRhs (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (w₀ φ₁ : BeamH20 P.l) :
    Module.Dual ℝ ↥(femSubspace P hs) where
  toFun y :=
    -P.κ * ⟪h10GradL P.l (ritzProjL P hs (h20ToH10L P.l w₀)), h10GradL P.l (y : BeamH10 P.l)⟫_ℝ -
    P.d * ⟪h10GradL P.l (ritzProjL P hs (h20ToH10L P.l φ₁)), h10ValL P.l (y : BeamH10 P.l)⟫_ℝ -
    P.k * ⟪h10ValL P.l (ritzProjL P hs (h20ToH10L P.l w₀)), h10ValL P.l (y : BeamH10 P.l)⟫_ℝ
  map_add' _ _ := by
    simp only [Submodule.coe_add, map_add, inner_add_right]; ring
  map_smul' _ _ := by
    simp only [SetLike.val_smul, map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul]; ring

private lemma existsUnique_wCompatRateZero_spec (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (w₀ φ₁ : BeamH20 P.l) :
    ∃ w_hat : ↥(femSubspace P hs), ∀ w_bar ∈ femSubspace P hs,
      P.α * ⟪h10ValL P.l (w_hat : BeamH10 P.l), h10ValL P.l w_bar⟫_ℝ +
        P.κ * ⟪h10GradL P.l (ritzProjL P hs (h20ToH10L P.l w₀)), h10GradL P.l w_bar⟫_ℝ +
        P.d * ⟪h10GradL P.l (ritzProjL P hs (h20ToH10L P.l φ₁)), h10ValL P.l w_bar⟫_ℝ +
        P.k * ⟪h10ValL P.l (ritzProjL P hs (h20ToH10L P.l w₀)), h10ValL P.l w_bar⟫_ℝ = 0 := by
  have hex : ∃! w_hat : ↥(femSubspace P hs), alphaMassBilin P hs w_hat = eq3InitRhs P hs w₀ φ₁ := by
    refine existsUnique_of_inj_dual (alphaMassBilin P hs) ?_ (eq3InitRhs P hs w₀ φ₁)
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
    have h0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hw) w
    simp only [alphaMassBilin, LinearMap.mk₂_apply, LinearMap.zero_apply,
      real_inner_self_eq_norm_sq] at h0
    exact Subtype.ext (h10ValL_injective P.l ((norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp h0).resolve_left P.α_pos.ne'))).trans (map_zero _).symm))
  obtain ⟨w_hat, hw_hat, _⟩ := hex
  refine ⟨w_hat, fun w_bar hw ↦ ?_⟩
  have h := LinearMap.congr_fun hw_hat ⟨w_bar, hw⟩
  dsimp only [alphaMassBilin, LinearMap.mk₂_apply, eq3InitRhs, LinearMap.coe_mk,
    AddHom.coe_mk] at h
  simp only [neg_mul] at h
  linear_combination h

private def wCompatRateZero (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (w₀ φ₁ : BeamH20 P.l) :
    ↥(femSubspace P hs) := (existsUnique_wCompatRateZero_spec P hs w₀ φ₁).choose

private lemma wCompatRateZero_eq3 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (w₀ φ₁ : BeamH20 P.l) {w_bar : BeamH10 P.l} (hw : w_bar ∈ femSubspace P hs) :
    P.α * ⟪h10ValL P.l (wCompatRateZero P hs w₀ φ₁ : BeamH10 P.l), h10ValL P.l w_bar⟫_ℝ +
      P.κ * ⟪h10GradL P.l (ritzProjL P hs (h20ToH10L P.l w₀)), h10GradL P.l w_bar⟫_ℝ +
      P.d * ⟪h10GradL P.l (ritzProjL P hs (h20ToH10L P.l φ₁)), h10ValL P.l w_bar⟫_ℝ +
      P.k * ⟪h10ValL P.l (ritzProjL P hs (h20ToH10L P.l w₀)), h10ValL P.l w_bar⟫_ℝ = 0 :=
  (existsUnique_wCompatRateZero_spec P hs w₀ φ₁).choose_spec w_bar hw

private lemma norm_wCompatRateZero_sub_ritzProjL_le (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {w₀ w₁ φ₁ : BeamH20 P.l}
    (heq3 : WeakEq3 P (h20ValL P.l w₁) (h20ToH10L P.l w₀) (h20ToH10L P.l φ₁)) :
    ‖h10ValL P.l ((wCompatRateZero P hs w₀ φ₁ : BeamH10 P.l) -
        ritzProjL P hs (h20ToH10L P.l w₁))‖ ≤
      meshStep P s * (‖h20GradL P.l w₁‖ + (P.d / P.α) * ‖h20LaplacianL P.l φ₁‖ +
        (P.k / P.α) * ‖h20GradL P.l w₀‖) := by
  set η : BeamH10 P.l := (wCompatRateZero P hs w₀ φ₁ : BeamH10 P.l) -
    ritzProjL P hs (h20ToH10L P.l w₁)
  have hη : η ∈ femSubspace P hs :=
    Submodule.sub_mem _ (wCompatRateZero P hs w₀ φ₁).2 (ritzProjL_mem P hs _)
  have hd := wCompatRateZero_eq3 P hs w₀ φ₁ hη; have hc := heq3 η; rw [h20ValL_apply] at hc
  rw [(sub_add_cancel (wCompatRateZero P hs w₀ φ₁ : BeamH10 P.l) _).symm, map_add, inner_add_left,
    real_inner_self_eq_norm_sq, inner_h10Grad_ritzProjL P hs _ hη] at hd
  have hdiff : P.α * ‖h10ValL P.l η‖ ^ 2 =
      P.α * ⟪h10ValL P.l (h20ToH10L P.l w₁ - ritzProjL P hs (h20ToH10L P.l w₁)),
          h10ValL P.l η⟫_ℝ +
        P.d * ⟪h10GradL P.l (h20ToH10L P.l φ₁ - ritzProjL P hs (h20ToH10L P.l φ₁)),
          h10ValL P.l η⟫_ℝ +
        P.k * ⟪h10ValL P.l (h20ToH10L P.l w₀ - ritzProjL P hs (h20ToH10L P.l w₀)),
          h10ValL P.l η⟫_ℝ := by
    simp only [map_sub, inner_sub_left]
    linear_combination hd - hc
  rcases eq_or_lt_of_le (norm_nonneg (h10ValL P.l η)) with h0 | hpos
  · rw [← h0]; have := P.d_pos; have := P.k_pos; have := P.α_pos
    have := meshStep_nonneg P s; positivity
  · have hv1 := norm_h10Val_sub_ritzProjL_le P hs (h20ToH10L P.l w₁); rw [← h20GradL_apply] at hv1
    have h1 := (real_inner_le_norm _ (h10ValL P.l η)).trans
      (mul_le_mul_of_nonneg_right hv1 (norm_nonneg _))
    have h2 := (real_inner_le_norm _ (h10ValL P.l η)).trans (mul_le_mul_of_nonneg_right
      (norm_h10Grad_h20_sub_ritzProjL_le P hs φ₁) (norm_nonneg _))
    have hv0 := norm_h10Val_sub_ritzProjL_le P hs (h20ToH10L P.l w₀); rw [← h20GradL_apply] at hv0
    have h3 := (real_inner_le_norm _ (h10ValL P.l η)).trans
      (mul_le_mul_of_nonneg_right hv0 (norm_nonneg _))
    have hle : (P.α * ‖h10ValL P.l η‖) * ‖h10ValL P.l η‖ ≤
        (P.α * (meshStep P s * (‖h20GradL P.l w₁‖ + (P.d / P.α) * ‖h20LaplacianL P.l φ₁‖ +
          (P.k / P.α) * ‖h20GradL P.l w₀‖))) * ‖h10ValL P.l η‖ := by
      have hm := add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 P.α_pos.le)
        (mul_le_mul_of_nonneg_left h2 P.d_pos.le)) (mul_le_mul_of_nonneg_left h3 P.k_pos.le)
      have heq : P.α * (meshStep P s * ‖h20GradL P.l w₁‖ * ‖h10ValL P.l η‖) +
          P.d * (meshStep P s * ‖h20LaplacianL P.l φ₁‖ * ‖h10ValL P.l η‖) +
          P.k * (meshStep P s * ‖h20GradL P.l w₀‖ * ‖h10ValL P.l η‖) =
          P.α * (meshStep P s * (‖h20GradL P.l w₁‖ + (P.d / P.α) * ‖h20LaplacianL P.l φ₁‖ +
            (P.k / P.α) * ‖h20GradL P.l w₀‖)) * ‖h10ValL P.l η‖ := by
        field_simp [P.α_pos.ne']
      linarith
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_right hle hpos) P.α_pos

private def femSubDiff (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (a b : ↥(femSubspace P hs)) : ↥(femSubspace P hs) :=
  ⟨backwardDiff Δt (a : BeamH10 P.l) (b : BeamH10 P.l),
    Submodule.smul_mem _ _ (Submodule.sub_mem _ a.2 b.2)⟩

private lemma femSubDiff_eq_backwardDiff (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (a b : ↥(femSubspace P hs)) :
    femSubDiff P hs Δt a b = backwardDiff Δt a b :=
  Subtype.ext (coe_backwardDiff_submodule (femSubspace P hs) Δt a b).symm

private def stateBackwardDiff (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (a b : DiscreteState P hs) : DiscreteState P hs :=
  (femSubDiff P hs Δt a.1 b.1, femSubDiff P hs Δt a.2.1 b.2.1,
    femSubDiff P hs Δt a.2.2.1 b.2.2.1, femSubDiff P hs Δt a.2.2.2.1 b.2.2.2.1,
    femSubDiff P hs Δt a.2.2.2.2 b.2.2.2.2)

private lemma bd_state_1 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (a b : DiscreteState P hs) :
    (stateBackwardDiff P hs Δt a b).1 = backwardDiff Δt a.1 b.1 :=
  femSubDiff_eq_backwardDiff P hs Δt a.1 b.1

private lemma bd_state_2 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (a b : DiscreteState P hs) :
    (stateBackwardDiff P hs Δt a b).2.1 = backwardDiff Δt a.2.1 b.2.1 :=
  femSubDiff_eq_backwardDiff P hs Δt a.2.1 b.2.1

private lemma bd_state_4 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (a b : DiscreteState P hs) :
    (stateBackwardDiff P hs Δt a b).2.2.2.1 = backwardDiff Δt a.2.2.2.1 b.2.2.2.1 :=
  femSubDiff_eq_backwardDiff P hs Δt a.2.2.2.1 b.2.2.2.1

private lemma bd_state_5 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (a b : DiscreteState P hs) :
    (stateBackwardDiff P hs Δt a b).2.2.2.2 = backwardDiff Δt a.2.2.2.2 b.2.2.2.2 :=
  femSubDiff_eq_backwardDiff P hs Δt a.2.2.2.2 b.2.2.2.2

private lemma coe_bd_state_1 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (a b : DiscreteState P hs) :
    ((stateBackwardDiff P hs Δt a b).1 : BeamH10 P.l) =
      backwardDiff Δt (a.1 : BeamH10 P.l) (b.1 : BeamH10 P.l) := rfl

private lemma coe_bd_state_4 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (a b : DiscreteState P hs) :
    ((stateBackwardDiff P hs Δt a b).2.2.2.1 : BeamH10 P.l) =
      backwardDiff Δt (a.2.2.2.1 : BeamH10 P.l) (b.2.2.2.1 : BeamH10 P.l) := rfl

private lemma coe_bd_state_5 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (a b : DiscreteState P hs) :
    ((stateBackwardDiff P hs Δt a b).2.2.2.2 : BeamH10 P.l) =
      backwardDiff Δt (a.2.2.2.2 : BeamH10 P.l) (b.2.2.2.2 : BeamH10 P.l) := rfl

private lemma inner_L_backwardDiff_sub {H L : Type*} [AddCommGroup H] [Module ℝ H]
    [TopologicalSpace H] [SeminormedAddCommGroup L] [InnerProductSpace ℝ L]
    (f : H →L[ℝ] L) (Δt : ℝ) (a b : H) (c : L) :
    ⟪f (backwardDiff Δt a b), c⟫_ℝ = Δt⁻¹ * (⟪f a, c⟫_ℝ - ⟪f b, c⟫_ℝ) := by
  rw [backwardDiff_def, map_smul, map_sub, inner_smul_left, inner_sub_left, conj_trivial]

private lemma diff_step_eq1 {H L : Type*} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
    [SeminormedAddCommGroup L] [InnerProductSpace ℝ L]
    (V G : H →L[ℝ] L) (ρ μ b Δt : ℝ) (u₁ u₀ uHat₁ uHat₀ φ₁ φ₀ u_bar : H)
    (e1 : ρ * ⟪V uHat₁, V u_bar⟫_ℝ + μ * ⟪G u₁, G u_bar⟫_ℝ + b * ⟪V φ₁, G u_bar⟫_ℝ = 0)
    (e0 : ρ * ⟪V uHat₀, V u_bar⟫_ℝ + μ * ⟪G u₀, G u_bar⟫_ℝ + b * ⟪V φ₀, G u_bar⟫_ℝ = 0) :
    ρ * ⟪V (backwardDiff Δt uHat₁ uHat₀), V u_bar⟫_ℝ +
      μ * ⟪G (backwardDiff Δt u₁ u₀), G u_bar⟫_ℝ +
      b * ⟪V (backwardDiff Δt φ₁ φ₀), G u_bar⟫_ℝ = 0 := by
  rw [inner_L_backwardDiff_sub V Δt uHat₁ uHat₀, inner_L_backwardDiff_sub G Δt u₁ u₀,
    inner_L_backwardDiff_sub V Δt φ₁ φ₀]
  linear_combination Δt⁻¹ * (e1 - e0)

private lemma diff_step_eq2 {H L : Type*} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
    [SeminormedAddCommGroup L] [InnerProductSpace ℝ L]
    (V G : H →L[ℝ] L) (J δ b ξ d Δt : ℝ) (u₁ u₀ uHat₁ uHat₀ φ₁ φ₀ w₁ w₀ φ_bar : H)
    (e1 : J * ⟪V uHat₁, G φ_bar⟫_ℝ + δ * ⟪G φ₁, G φ_bar⟫_ℝ + b * ⟪G u₁, V φ_bar⟫_ℝ +
      ξ * ⟪V φ₁, V φ_bar⟫_ℝ + d * ⟪G w₁, V φ_bar⟫_ℝ = 0)
    (e0 : J * ⟪V uHat₀, G φ_bar⟫_ℝ + δ * ⟪G φ₀, G φ_bar⟫_ℝ + b * ⟪G u₀, V φ_bar⟫_ℝ +
      ξ * ⟪V φ₀, V φ_bar⟫_ℝ + d * ⟪G w₀, V φ_bar⟫_ℝ = 0) :
    J * ⟪V (backwardDiff Δt uHat₁ uHat₀), G φ_bar⟫_ℝ +
      δ * ⟪G (backwardDiff Δt φ₁ φ₀), G φ_bar⟫_ℝ +
      b * ⟪G (backwardDiff Δt u₁ u₀), V φ_bar⟫_ℝ +
      ξ * ⟪V (backwardDiff Δt φ₁ φ₀), V φ_bar⟫_ℝ +
      d * ⟪G (backwardDiff Δt w₁ w₀), V φ_bar⟫_ℝ = 0 := by
  rw [inner_L_backwardDiff_sub V Δt uHat₁ uHat₀, inner_L_backwardDiff_sub G Δt φ₁ φ₀,
    inner_L_backwardDiff_sub G Δt u₁ u₀, inner_L_backwardDiff_sub V Δt φ₁ φ₀,
    inner_L_backwardDiff_sub G Δt w₁ w₀]
  linear_combination Δt⁻¹ * (e1 - e0)

private lemma diff_step_eq3 {H L : Type*} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
    [SeminormedAddCommGroup L] [InnerProductSpace ℝ L]
    (V G : H →L[ℝ] L) (α κ d k Δt : ℝ) (φ1_d φp w₁ w₀ w1_d wp w_bar : H)
    (e1 : α * ⟪V w1_d, V w_bar⟫_ℝ + κ * ⟪G w₁, G w_bar⟫_ℝ +
      d * ⟪G φ1_d, V w_bar⟫_ℝ + k * ⟪V w₁, V w_bar⟫_ℝ = 0)
    (e0 : α * ⟪V wp, V w_bar⟫_ℝ + κ * ⟪G w₀, G w_bar⟫_ℝ +
      d * ⟪G φp, V w_bar⟫_ℝ + k * ⟪V w₀, V w_bar⟫_ℝ = 0) :
    α * ⟪V (backwardDiff Δt w1_d wp), V w_bar⟫_ℝ +
      κ * ⟪G (backwardDiff Δt w₁ w₀), G w_bar⟫_ℝ +
      d * ⟪G (backwardDiff Δt φ1_d φp), V w_bar⟫_ℝ +
      k * ⟪V (backwardDiff Δt w₁ w₀), V w_bar⟫_ℝ = 0 := by
  rw [inner_L_backwardDiff_sub V Δt w1_d wp, inner_L_backwardDiff_sub G Δt w₁ w₀,
    inner_L_backwardDiff_sub G Δt φ1_d φp, inner_L_backwardDiff_sub V Δt w₁ w₀]
  linear_combination Δt⁻¹ * (e1 - e0)

private lemma isDiscreteStepNP_of_diff (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    {s₀ s₁ prev : DiscreteState P hs} (hs1 : IsDiscreteStepNP P hs Δt s₀ s₁)
    (hp1 : prev.1 = s₀.2.1) (hp2 : prev.2.1 = s₀.2.2.1)
    (he1 : ∀ u_bar ∈ femSubspace P hs,
      P.ρ * ⟪h10ValL P.l (s₀.2.2.1 : BeamH10 P.l), h10ValL P.l u_bar⟫_ℝ +
        P.μ * ⟪h10GradL P.l (s₀.1 : BeamH10 P.l), h10GradL P.l u_bar⟫_ℝ +
        P.b * ⟪h10ValL P.l (s₀.2.2.2.1 : BeamH10 P.l), h10GradL P.l u_bar⟫_ℝ = 0)
    (he2 : ∀ φ_bar ∈ femSubspace P hs,
      P.J * ⟪h10ValL P.l (s₀.2.2.1 : BeamH10 P.l), h10GradL P.l φ_bar⟫_ℝ +
        P.δ * ⟪h10GradL P.l (s₀.2.2.2.1 : BeamH10 P.l), h10GradL P.l φ_bar⟫_ℝ +
        P.b * ⟪h10GradL P.l (s₀.1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
        P.ξ * ⟪h10ValL P.l (s₀.2.2.2.1 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ +
        P.d * ⟪h10GradL P.l (s₀.2.2.2.2 : BeamH10 P.l), h10ValL P.l φ_bar⟫_ℝ = 0)
    (he3 : ∀ w_bar ∈ femSubspace P hs,
      P.α * ⟪h10ValL P.l (prev.2.2.2.2 : BeamH10 P.l), h10ValL P.l w_bar⟫_ℝ +
        P.κ * ⟪h10GradL P.l (s₀.2.2.2.2 : BeamH10 P.l), h10GradL P.l w_bar⟫_ℝ +
        P.d * ⟪h10GradL P.l (prev.2.2.2.1 : BeamH10 P.l), h10ValL P.l w_bar⟫_ℝ +
        P.k * ⟪h10ValL P.l (s₀.2.2.2.2 : BeamH10 P.l), h10ValL P.l w_bar⟫_ℝ = 0) :
    IsDiscreteStepNP P hs Δt prev (stateBackwardDiff P hs Δt s₁ s₀) := by
  have hk2_sub : (stateBackwardDiff P hs Δt s₁ s₀).2.1 = s₁.2.2.1 :=
    (bd_state_2 P hs Δt s₁ s₀).trans hs1.kinematic_uHat.symm
  have hk2_coe : ((stateBackwardDiff P hs Δt s₁ s₀).2.1 : BeamH10 P.l) =
      (s₁.2.2.1 : BeamH10 P.l) := congrArg Subtype.val hk2_sub
  have hp2_coe : (prev.2.1 : BeamH10 P.l) = (s₀.2.2.1 : BeamH10 P.l) := congrArg Subtype.val hp2
  have hs1_u : backwardDiff Δt (s₁.1 : BeamH10 P.l) (s₀.1 : BeamH10 P.l) =
      (s₁.2.1 : BeamH10 P.l) := by
    have h := congrArg Subtype.val hs1.kinematic_u.symm
    rwa [coe_backwardDiff_submodule (femSubspace P hs) Δt s₁.1 s₀.1] at h
  have hs1_uHat : backwardDiff Δt (s₁.2.1 : BeamH10 P.l) (s₀.2.1 : BeamH10 P.l) =
      (s₁.2.2.1 : BeamH10 P.l) := by
    have h := congrArg Subtype.val hs1.kinematic_uHat.symm
    rwa [coe_backwardDiff_submodule (femSubspace P hs) Δt s₁.2.1 s₀.2.1] at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Subtype.ext (by
      rw [coe_backwardDiff_submodule, coe_bd_state_1, hp1, hs1_u, hk2_coe, ← hs1_uHat])
  · exact Subtype.ext (by
      rw [coe_backwardDiff_submodule, hk2_coe, hp2_coe]; rfl)
  · intro u_bar hu
    have e1 := hs1.eq1 u_bar hu; rw [hs1_uHat] at e1
    have hstep := diff_step_eq1 (h10ValL P.l) (h10GradL P.l) P.ρ P.μ P.b Δt
      (s₁.1 : BeamH10 P.l) (s₀.1 : BeamH10 P.l) (s₁.2.2.1 : BeamH10 P.l) (s₀.2.2.1 : BeamH10 P.l)
      (s₁.2.2.2.1 : BeamH10 P.l) (s₀.2.2.2.1 : BeamH10 P.l) u_bar e1 (he1 u_bar hu)
    simpa only [coe_bd_state_1, coe_bd_state_4, hk2_coe, hp2_coe] using hstep
  · intro φ_bar hφ
    have e1 := hs1.eq2 φ_bar hφ; rw [hs1_uHat] at e1
    have hstep := diff_step_eq2 (h10ValL P.l) (h10GradL P.l) P.J P.δ P.b P.ξ P.d Δt
      (s₁.1 : BeamH10 P.l) (s₀.1 : BeamH10 P.l) (s₁.2.2.1 : BeamH10 P.l) (s₀.2.2.1 : BeamH10 P.l)
      (s₁.2.2.2.1 : BeamH10 P.l) (s₀.2.2.2.1 : BeamH10 P.l)
      (s₁.2.2.2.2 : BeamH10 P.l) (s₀.2.2.2.2 : BeamH10 P.l) φ_bar e1 (he2 φ_bar hφ)
    simpa only [coe_bd_state_1, coe_bd_state_4, coe_bd_state_5, hk2_coe, hp2_coe] using hstep
  · intro w_bar hw
    have hstep := diff_step_eq3 (h10ValL P.l) (h10GradL P.l) P.α P.κ P.d P.k Δt
      (backwardDiff Δt (s₁.2.2.2.1 : BeamH10 P.l) (s₀.2.2.2.1 : BeamH10 P.l))
      (prev.2.2.2.1 : BeamH10 P.l) (s₁.2.2.2.2 : BeamH10 P.l) (s₀.2.2.2.2 : BeamH10 P.l)
      (backwardDiff Δt (s₁.2.2.2.2 : BeamH10 P.l) (s₀.2.2.2.2 : BeamH10 P.l))
      (prev.2.2.2.2 : BeamH10 P.l) w_bar (hs1.eq3 w_bar hw) (he3 w_bar hw)
    simpa only [coe_bd_state_4, coe_bd_state_5] using hstep

private def shiftedTrajectory (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (u₁ u₂ φ₁ w₀ : BeamH20 P.l) (seq : ℕ → DiscreteState P hs) : ℕ → DiscreteState P hs
  | 0 => (ritzProjOntoL P hs (h20ToH10L P.l u₁), ritzProjOntoL P hs (h20ToH10L P.l u₂),
      zCompatZero P hs u₁ φ₁, ritzProjOntoL P hs (h20ToH10L P.l φ₁), wCompatRateZero P hs w₀ φ₁)
  | n + 1 => stateBackwardDiff P hs Δt (seq (n + 1)) (seq n)

private lemma shiftedTrajectory_zero_1 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (u₁ u₂ φ₁ w₀ : BeamH20 P.l) (seq : ℕ → DiscreteState P hs) :
    (shiftedTrajectory P hs Δt u₁ u₂ φ₁ w₀ seq 0).1 =
      ritzProjOntoL P hs (h20ToH10L P.l u₁) := rfl

private lemma shiftedTrajectory_zero_2 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (u₁ u₂ φ₁ w₀ : BeamH20 P.l) (seq : ℕ → DiscreteState P hs) :
    (shiftedTrajectory P hs Δt u₁ u₂ φ₁ w₀ seq 0).2.1 =
      ritzProjOntoL P hs (h20ToH10L P.l u₂) := rfl

private lemma shiftedTrajectory_zero_3 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (u₁ u₂ φ₁ w₀ : BeamH20 P.l) (seq : ℕ → DiscreteState P hs) :
    (shiftedTrajectory P hs Δt u₁ u₂ φ₁ w₀ seq 0).2.2.1 =
      zCompatZero P hs u₁ φ₁ := rfl

private lemma shiftedTrajectory_zero_4 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (u₁ u₂ φ₁ w₀ : BeamH20 P.l) (seq : ℕ → DiscreteState P hs) :
    (shiftedTrajectory P hs Δt u₁ u₂ φ₁ w₀ seq 0).2.2.2.1 =
      ritzProjOntoL P hs (h20ToH10L P.l φ₁) := rfl

private lemma shiftedTrajectory_zero_5 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (u₁ u₂ φ₁ w₀ : BeamH20 P.l) (seq : ℕ → DiscreteState P hs) :
    (shiftedTrajectory P hs Δt u₁ u₂ φ₁ w₀ seq 0).2.2.2.2 =
      wCompatRateZero P hs w₀ φ₁ := rfl

private lemma shiftedTrajectory_succ (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (u₁ u₂ φ₁ w₀ : BeamH20 P.l) (seq : ℕ → DiscreteState P hs) (n : ℕ) :
    shiftedTrajectory P hs Δt u₁ u₂ φ₁ w₀ seq (n + 1) =
      stateBackwardDiff P hs Δt (seq (n + 1)) (seq n) := rfl

private lemma discreteTrajectoryNP_shiftedTrajectory (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {Δt : ℝ} {N : ℕ} {u₁ u₂ φ₁ w₀ : BeamH20 P.l} {seq : ℕ → DiscreteState P hs}
    (htraj : DiscreteTrajectoryNP P hs Δt N (compatibleInitialState P hs u₂ u₁ w₀) seq) :
    DiscreteTrajectoryNP P hs Δt N (shiftedTrajectory P hs Δt u₁ u₂ φ₁ w₀ seq 0)
      (shiftedTrajectory P hs Δt u₁ u₂ φ₁ w₀ seq) := by
  refine ⟨rfl, fun n hn ↦ ?_⟩
  cases n with
  | zero =>
    rw [shiftedTrajectory_succ]
    refine isDiscreteStepNP_of_diff P hs Δt (htraj.2 0 hn)
      (by rw [htraj.1, shiftedTrajectory_zero_1, compatInit_2])
      (by rw [htraj.1, shiftedTrajectory_zero_2, compatInit_3]) ?_ ?_ ?_
    · intro u_bar hu; simp only [htraj.1, compatInit_3, compatInit_1, compatInit_4,
        coe_ritzProjOntoL_apply]
      exact compatibleInitialPair_eq1 P hs u₂ w₀ hu
    · intro φ_bar hφ; simp only [htraj.1, compatInit_3, compatInit_4, compatInit_1, compatInit_5,
        coe_ritzProjOntoL_apply]
      exact compatibleInitialPair_eq2 P hs u₂ w₀ hφ
    · intro w_bar hw; simp only [htraj.1, shiftedTrajectory_zero_5, shiftedTrajectory_zero_4,
        compatInit_5, coe_ritzProjOntoL_apply]
      exact wCompatRateZero_eq3 P hs w₀ φ₁ hw
  | succ m =>
    have hsp := htraj.2 m (by omega)
    have hbd : backwardDiff Δt ((seq (m + 1)).2.1 : BeamH10 P.l) ((seq m).2.1 : BeamH10 P.l) =
        ((seq (m + 1)).2.2.1 : BeamH10 P.l) := by
      have h := congrArg Subtype.val hsp.kinematic_uHat.symm
      rwa [coe_backwardDiff_submodule (femSubspace P hs) Δt (seq (m + 1)).2.1 (seq m).2.1] at h
    rw [shiftedTrajectory_succ, shiftedTrajectory_succ]
    refine isDiscreteStepNP_of_diff P hs Δt (htraj.2 (m + 1) hn)
      ((bd_state_1 P hs Δt (seq (m + 1)) (seq m)).trans hsp.kinematic_u.symm)
      ((bd_state_2 P hs Δt (seq (m + 1)) (seq m)).trans hsp.kinematic_uHat.symm)
      (fun u hu ↦ by have e := hsp.eq1 u hu; rwa [hbd] at e)
      (fun φ hφ ↦ by have e := hsp.eq2 φ hφ; rwa [hbd] at e) ?_
    intro w hw
    simp only [bd_state_5, bd_state_4, coe_backwardDiff_submodule]
    exact hsp.eq3 w hw

private lemma norm_sq_from_proj (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {Δt w_c C_Z R : ℝ} (hw : 0 < w_c) (L : BeamH10 P.l →L[ℝ] BeamL2 P.l)
    (v_h f : BeamH10 P.l)
    (hZ : w_c * ‖L (v_h - ritzProjL P hs f)‖ ^ 2 ≤ C_Z * (meshStep P s ^ 2 + Δt ^ 2))
    (hR : ‖L (ritzProjL P hs f) - L f‖ ^ 2 ≤ R * (meshStep P s ^ 2 + Δt ^ 2)) :
    ‖L v_h - L f‖ ^ 2 ≤ (2 * (C_Z / w_c) + 2 * R) * (meshStep P s ^ 2 + Δt ^ 2) := by
  have h1 : ‖L v_h - L (ritzProjL P hs f)‖ ^ 2 ≤ (C_Z / w_c) * (meshStep P s ^ 2 + Δt ^ 2) := by
    rw [← map_sub]; have hm := mul_le_mul_of_nonneg_left hZ (inv_nonneg.mpr hw.le)
    rw [← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul] at hm; exact hm.trans_eq (by ring)
  have ht := norm_add_le (L v_h - L (ritzProjL P hs f)) (L (ritzProjL P hs f) - L f)
  rw [sub_add_sub_cancel] at ht
  nlinarith [sq_nonneg (‖L v_h - L (ritzProjL P hs f)‖ - ‖L (ritzProjL P hs f) - L f‖),
    norm_nonneg (L v_h - L f)]

private lemma ritz_val_sq_le (P : PorousCoefficients) {T : ℝ} {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ}
    {N n : ℕ} (hΔt : 0 < Δt) (hNT : (N : ℝ) * Δt ≤ T) (hnN : n ≤ N) {f : ℝ → BeamH20 P.l}
    (hf : ContinuousOn f (Icc 0 T)) :
    ‖h10ValL P.l (ritzProjL P hs (h20ToH10L P.l (f (timeGrid Δt n)))) -
        h10ValL P.l (h20ToH10L P.l (f (timeGrid Δt n)))‖ ^ 2 ≤
      (supNormOn T (fun t ↦ h20LaplacianL P.l (f t)) ^ 2 * P.l ^ 2) *
        (meshStep P s ^ 2 + Δt ^ 2) := by
  rw [norm_sub_rev, ← map_sub]
  have hlap : ‖h20LaplacianL P.l (f (timeGrid Δt n))‖ ≤
      supNormOn T (fun t ↦ h20LaplacianL P.l (f t)) :=
    norm_le_supNormOn ((h20LaplacianL P.l).continuous.comp_continuousOn hf)
      (timeGrid_mem_Icc hΔt hNT hnN)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ((norm_h10Val_h20_sub_ritzProjL_le P hs _).trans
    (mul_le_mul_of_nonneg_left hlap (sq_nonneg (meshStep P s)))) 2
  have hhl : meshStep P s ^ 4 ≤ P.l ^ 2 * meshStep P s ^ 2 := by
    have h2 := pow_le_pow_left₀ (meshStep_nonneg P s) (meshStep_le_length P (by omega)) 2
    nlinarith [sq_nonneg (meshStep P s)]
  rw [mul_pow, show (meshStep P s ^ 2) ^ 2 = meshStep P s ^ 4 by ring] at hsq
  have hle := (hsq.trans_eq (mul_comm _ _)).trans (mul_le_mul_of_nonneg_left hhl (sq_nonneg _))
  exact (hle.trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg Δt)) (by positivity))

private lemma ritz_grad_sq_le (P : PorousCoefficients) {T : ℝ} {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ}
    {N n : ℕ} (hΔt : 0 < Δt) (hNT : (N : ℝ) * Δt ≤ T) (hnN : n ≤ N) {f : ℝ → BeamH20 P.l}
    (hf : ContinuousOn f (Icc 0 T)) :
    ‖h10GradL P.l (ritzProjL P hs (h20ToH10L P.l (f (timeGrid Δt n)))) -
        h10GradL P.l (h20ToH10L P.l (f (timeGrid Δt n)))‖ ^ 2 ≤
      supNormOn T (fun t ↦ h20LaplacianL P.l (f t)) ^ 2 * (meshStep P s ^ 2 + Δt ^ 2) := by
  rw [norm_sub_rev, ← map_sub]
  have hlap : ‖h20LaplacianL P.l (f (timeGrid Δt n))‖ ≤
      supNormOn T (fun t ↦ h20LaplacianL P.l (f t)) :=
    norm_le_supNormOn ((h20LaplacianL P.l).continuous.comp_continuousOn hf)
      (timeGrid_mem_Icc hΔt hNT hnN)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ((norm_h10Grad_h20_sub_ritzProjL_le P hs _).trans
    (mul_le_mul_of_nonneg_left hlap (meshStep_nonneg P s))) 2
  rw [mul_pow] at hsq
  exact (hsq.trans_eq (mul_comm _ _)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg Δt)) (sq_nonneg _))

private lemma errorEnergyZ_of_coe_124_zeros (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (S : DiscreteState P hs) (h1 : (S.1 : BeamH10 P.l) = 0)
    (h2 : (S.2.1 : BeamH10 P.l) = 0) (h4 : (S.2.2.2.1 : BeamH10 P.l) = 0) :
    errorEnergyZ P hs S =
      (P.J * P.ρ / P.b) * ‖h10ValL P.l (S.2.2.1 : BeamH10 P.l)‖ ^ 2 +
        P.α * ‖h10ValL P.l (S.2.2.2.2 : BeamH10 P.l)‖ ^ 2 := by
  rw [errorEnergyZ_def, h1, h2, h4]
  simp only [map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, zero_add]

private lemma errorEnergyZ_shiftedTrajectory_zero (P : PorousCoefficients) {T : ℝ} (hT : 0 < T)
    {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    {u u_t u_tt u_ttt : ℝ → BeamH20 P.l} {u_tttt : ℝ → BeamH10 P.l}
    {φ φ_t φ_tt : ℝ → BeamH20 P.l} {φ_ttt : ℝ → BeamH10 P.l}
    {w w_t : ℝ → BeamH20 P.l} {w_tt w_ttt : ℝ → BeamH10 P.l}
    (hsol : IsRegularExactSolution P T u u_t u_tt u_ttt u_tttt φ φ_t φ_tt φ_ttt w w_t w_tt w_ttt)
    (seq : ℕ → DiscreteState P hs) :
    errorEnergyZ P hs (projectedErrorState P hs Δt
      (fun t ↦ h20ToH10L P.l (u_t t)) (fun t ↦ h20ToH10L P.l (u_tt t))
      (fun t ↦ h20ToH10L P.l (u_ttt t)) (fun t ↦ h20ToH10L P.l (φ_t t))
      (fun t ↦ h20ToH10L P.l (w_t t))
      (shiftedTrajectory P hs Δt (u_t 0) (u_tt 0) (φ_t 0) (w 0) seq) 0) ≤
      ((P.J * P.ρ / P.b) *
          (‖h20GradL P.l (u_ttt 0)‖ + (P.b / P.ρ) * ‖h20LaplacianL P.l (φ_t 0)‖) ^ 2 +
        P.α * (‖h20GradL P.l (w_t 0)‖ + (P.d / P.α) * ‖h20LaplacianL P.l (φ_t 0)‖ +
          (P.k / P.α) * ‖h20GradL P.l (w 0)‖) ^ 2) * meshStep P s ^ 2 := by
  set E_sh0 := projectedErrorState P hs Δt (fun t ↦ h20ToH10L P.l (u_t t))
    (fun t ↦ h20ToH10L P.l (u_tt t)) (fun t ↦ h20ToH10L P.l (u_ttt t))
    (fun t ↦ h20ToH10L P.l (φ_t t)) (fun t ↦ h20ToH10L P.l (w_t t))
    (shiftedTrajectory P hs Δt (u_t 0) (u_tt 0) (φ_t 0) (w 0) seq) 0
  have hs0_1 : (E_sh0.1 : BeamH10 P.l) = 0 := by
    rw [coe_projErr_1, shiftedTrajectory_zero_1, timeGrid_zero, coe_ritzProjOntoL_apply, sub_self]
  have hs0_2 : (E_sh0.2.1 : BeamH10 P.l) = 0 := by
    rw [coe_projErr_2, shiftedTrajectory_zero_2, timeGrid_zero, coe_ritzProjOntoL_apply, sub_self]
  have hs0_4 : (E_sh0.2.2.2.1 : BeamH10 P.l) = 0 := by
    rw [coe_projErr_4, shiftedTrajectory_zero_4, timeGrid_zero, coe_ritzProjOntoL_apply, sub_self]
  have hs0_3 : (E_sh0.2.2.1 : BeamH10 P.l) =
      (zCompatZero P hs (u_t 0) (φ_t 0) : BeamH10 P.l) -
        ritzProjL P hs (h20ToH10L P.l (u_ttt 0)) := by
    rw [coe_projErr_3, effectiveAccel_def]
    simp only [↓reduceIte, shiftedTrajectory_zero_1, shiftedTrajectory_zero_4, timeGrid_zero]
    rfl
  have hs0_5 : (E_sh0.2.2.2.2 : BeamH10 P.l) =
      (wCompatRateZero P hs (w 0) (φ_t 0) : BeamH10 P.l) -
        ritzProjL P hs (h20ToH10L P.l (w_t 0)) := by
    rw [coe_projErr_5, shiftedTrajectory_zero_5, timeGrid_zero]
  rw [errorEnergyZ_of_coe_124_zeros P hs E_sh0 hs0_1 hs0_2 hs0_4, hs0_3, hs0_5]
  have h1 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_zCompatZero_sub_ritzProjL_le P hs (hsol.weakEq1_deriv hT ⟨le_rfl, hT.le⟩)) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_wCompatRateZero_sub_ritzProjL_le P hs (hsol.eq3 0 ⟨le_rfl, hT.le⟩)) 2
  rw [mul_pow] at h1 h2
  have hJrb : 0 ≤ P.J * P.ρ / P.b := by
    have := P.J_pos; have := P.ρ_pos; have := P.b_pos; positivity
  have hm1 := mul_le_mul_of_nonneg_left h1 hJrb
  have hm2 := mul_le_mul_of_nonneg_left h2 P.α_pos.le
  linarith only [hm1, hm2]

private def compatShiftInitConst (P : PorousCoefficients) (u₃ φ₁ w₀ w₁ : BeamH20 P.l) : ℝ :=
  (P.J * P.ρ / P.b) *
      (‖h20GradL P.l u₃‖ + (P.b / P.ρ) * ‖h20LaplacianL P.l φ₁‖) ^ 2 +
    P.α * (‖h20GradL P.l w₁‖ + (P.d / P.α) * ‖h20LaplacianL P.l φ₁‖ +
      (P.k / P.α) * ‖h20GradL P.l w₀‖) ^ 2

private lemma compatInitErrorConst_nonneg (P : PorousCoefficients) (u₀ u₂ φ₀ w₀ : BeamH20 P.l) :
    0 ≤ compatInitErrorConst P u₀ u₂ φ₀ w₀ := by
  have hc1 := errorCoercivityConst_pos P
  have hρ := P.ρ_pos; have hJ := P.J_pos; have hb := P.b_pos
  have hμ := P.μ_pos; have hδ := P.δ_pos; have hξ := P.ξ_pos; have hd := P.d_pos
  dsimp only [compatInitErrorConst]; positivity

private lemma compatShiftInitConst_nonneg (P : PorousCoefficients) (u₃ φ₁ w₀ w₁ : BeamH20 P.l) :
    0 ≤ compatShiftInitConst P u₃ φ₁ w₀ w₁ := by
  have hρ := P.ρ_pos; have hJ := P.J_pos; have hb := P.b_pos; have hα := P.α_pos
  dsimp only [compatShiftInitConst]; positivity

private lemma six_terms_combine_3 {t1 t2 t3 c1 c2 c3 S : ℝ}
    (b1 : t1 ≤ c1 * S) (b2 : t2 ≤ c2 * S) (b3 : t3 ≤ c3 * S) :
    t1 + t2 + t3 ≤ (c1 + c2 + c3) * S := by
  linarith [add_le_add (add_le_add b1 b2) b3,
    show c1 * S + c2 * S + c3 * S = (c1 + c2 + c3) * S by ring]

private lemma six_terms_combine {t1 t2 t3 t4 t5 t6 c1 c2 c3 c4 c5 c6 S : ℝ}
    (b123 : t1 + t2 + t3 ≤ (c1 + c2 + c3) * S)
    (b456 : t4 + t5 + t6 ≤ (c4 + c5 + c6) * S) :
    t1 + t2 + t3 + t4 + t5 + t6 ≤ (c1 + c2 + c3 + c4 + c5 + c6) * S := by
  linarith [add_le_add b123 b456,
    show (c1 + c2 + c3) * S + (c4 + c5 + c6) * S =
      (c1 + c2 + c3 + c4 + c5 + c6) * S by ring]

private lemma scale_init_gronwall {Z_n Z_0 K Ci Ce h dt : ℝ}
    (hCi : 0 < Ci) (hK : 0 ≤ K)
    (hZ0 : Z_0 ≤ K * h ^ 2) (hgron : Z_n ≤ Ci * Z_0 + Ce * (h ^ 2 + dt ^ 2)) :
    Z_n ≤ (Ci * K + Ce) * (h ^ 2 + dt ^ 2) := by
  have hm1 := mul_le_mul_of_nonneg_left hZ0 hCi.le
  have hm2 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a := h ^ 2) (sq_nonneg dt))
    (mul_nonneg hCi.le hK)
  linarith only [hgron, hm1, hm2,
    show Ci * (K * (h ^ 2 + dt ^ 2)) + Ce * (h ^ 2 + dt ^ 2) =
      (Ci * K + Ce) * (h ^ 2 + dt ^ 2) by ring]

private lemma shiftedTrajectory_succ_4_coe (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (Δt : ℝ)
    (u₁ u₂ φ₁ w₀ : BeamH20 P.l) (seq : ℕ → DiscreteState P hs) {n : ℕ} (hn1 : 1 ≤ n) :
    ((shiftedTrajectory P hs Δt u₁ u₂ φ₁ w₀ seq n).2.2.2.1 : BeamH10 P.l) =
      backwardDiff Δt ((seq n).2.2.2.1 : BeamH10 P.l) ((seq (n - 1)).2.2.2.1 : BeamH10 P.l) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn1)
  rw [shiftedTrajectory_succ, Nat.succ_sub_one, bd_state_4 P hs Δt (seq (m + 1)) (seq m),
    coe_backwardDiff_submodule (femSubspace P hs) Δt (seq (m + 1)).2.2.2.1 (seq m).2.2.2.1]

private lemma six_term_val_bound (P : PorousCoefficients) {T : ℝ}
    {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ} {N n : ℕ} (hΔt : 0 < Δt) (hNT : (N : ℝ) * Δt ≤ T)
    (hnN : n ≤ N) {w_c C_Z : ℝ} (hwc : 0 < w_c)
    (v_h : BeamH10 P.l) {f : ℝ → BeamH20 P.l} (hf : ContinuousOn f (Icc 0 T))
    (hZ : w_c * ‖h10ValL P.l (v_h - ritzProjL P hs (h20ToH10L P.l (f (timeGrid Δt n))))‖ ^ 2 ≤
      C_Z * (meshStep P s ^ 2 + Δt ^ 2)) :
    ‖h10ValL P.l v_h - h20ValL P.l (f (timeGrid Δt n))‖ ^ 2 ≤
      (2 * (C_Z / w_c) + 2 * (supNormOn T (fun t ↦ h20LaplacianL P.l (f t)) ^ 2 * P.l ^ 2)) *
        (meshStep P s ^ 2 + Δt ^ 2) := by
  have b := norm_sq_from_proj P hs hwc (h10ValL P.l) v_h (h20ToH10L P.l (f (timeGrid Δt n))) hZ
    (ritz_val_sq_le P hs hΔt hNT hnN hf)
  rwa [← h20ValL_apply (f (timeGrid Δt n))] at b

private lemma six_term_grad_bound (P : PorousCoefficients) {T : ℝ}
    {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ} {N n : ℕ} (hΔt : 0 < Δt) (hNT : (N : ℝ) * Δt ≤ T)
    (hnN : n ≤ N) {w_c C_Z : ℝ} (hwc : 0 < w_c)
    (v_h : BeamH10 P.l) {f : ℝ → BeamH20 P.l} (hf : ContinuousOn f (Icc 0 T))
    (hZ : w_c * ‖h10GradL P.l (v_h - ritzProjL P hs (h20ToH10L P.l (f (timeGrid Δt n))))‖ ^ 2 ≤
      C_Z * (meshStep P s ^ 2 + Δt ^ 2)) :
    ‖h10GradL P.l v_h - h20GradL P.l (f (timeGrid Δt n))‖ ^ 2 ≤
      (2 * (C_Z / w_c) + 2 * supNormOn T (fun t ↦ h20LaplacianL P.l (f t)) ^ 2) *
        (meshStep P s ^ 2 + Δt ^ 2) := by
  have b := norm_sq_from_proj P hs hwc (h10GradL P.l) v_h (h20ToH10L P.l (f (timeGrid Δt n))) hZ
    (ritz_grad_sq_le P hs hΔt hNT hnN hf)
  rwa [← h20GradL_apply (f (timeGrid Δt n))] at b

private lemma six_terms_combine6 {t1 t2 t3 t4 t5 t6 c1 c2 c3 c4 c5 c6 S : ℝ}
    (b1 : t1 ≤ c1 * S) (b2 : t2 ≤ c2 * S) (b3 : t3 ≤ c3 * S)
    (b4 : t4 ≤ c4 * S) (b5 : t5 ≤ c5 * S) (b6 : t6 ≤ c6 * S) :
    t1 + t2 + t3 + t4 + t5 + t6 ≤ (c1 + c2 + c3 + c4 + c5 + c6) * S := by
  have h := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b1 b2) b3) b4) b5) b6
  rw [← add_mul, ← add_mul, ← add_mul, ← add_mul, ← add_mul] at h
  exact h

private def compatFiveConst (P : PorousCoefficients) (T : ℝ)
    (u u_t u_tt φ w : ℝ → BeamH20 P.l) (Ci1 Ce1 : ℝ) : ℝ :=
  let CZ1 := Ci1 * compatInitErrorConst P (u 0) (u_tt 0) (φ 0) (w 0) + Ce1
  (2 * (CZ1 / P.ρ) + 2 * (supNormOn T (fun t ↦ h20LaplacianL P.l (u_t t)) ^ 2 * P.l ^ 2)) +
    (2 * (CZ1 / P.μ) + 2 * supNormOn T (fun t ↦ h20LaplacianL P.l (u t)) ^ 2) +
    (2 * (CZ1 / P.δ) + 2 * supNormOn T (fun t ↦ h20LaplacianL P.l (φ t)) ^ 2) +
    (2 * (CZ1 / P.ξ) + 2 * (supNormOn T (fun t ↦ h20LaplacianL P.l (φ t)) ^ 2 * P.l ^ 2)) +
    (2 * (CZ1 / P.α) + 2 * (supNormOn T (fun t ↦ h20LaplacianL P.l (w t)) ^ 2 * P.l ^ 2))

private lemma compatFiveConst_pos (P : PorousCoefficients) (T : ℝ)
    (u u_t u_tt φ w : ℝ → BeamH20 P.l) {Ci1 Ce1 : ℝ} (hCi1 : 0 < Ci1) (hCe1 : 0 < Ce1) :
    0 < compatFiveConst P T u u_t u_tt φ w Ci1 Ce1 := by
  have hCZ1 : 0 < Ci1 * compatInitErrorConst P (u 0) (u_tt 0) (φ 0) (w 0) + Ce1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hCi1.le (compatInitErrorConst_nonneg P _ _ _ _)) hCe1
  have h1 : 0 < 2 * ((Ci1 * compatInitErrorConst P (u 0) (u_tt 0) (φ 0) (w 0) + Ce1) / P.ρ) +
      2 * (supNormOn T (fun t ↦ h20LaplacianL P.l (u_t t)) ^ 2 * P.l ^ 2) :=
    add_pos_of_pos_of_nonneg (mul_pos two_pos (div_pos hCZ1 P.ρ_pos))
      (mul_nonneg two_pos.le (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have h2 : 0 ≤ 2 * ((Ci1 * compatInitErrorConst P (u 0) (u_tt 0) (φ 0) (w 0) + Ce1) / P.μ) +
      2 * supNormOn T (fun t ↦ h20LaplacianL P.l (u t)) ^ 2 :=
    add_nonneg (mul_nonneg two_pos.le (div_nonneg hCZ1.le P.μ_pos.le))
      (mul_nonneg two_pos.le (sq_nonneg _))
  have h3 : 0 ≤ 2 * ((Ci1 * compatInitErrorConst P (u 0) (u_tt 0) (φ 0) (w 0) + Ce1) / P.δ) +
      2 * supNormOn T (fun t ↦ h20LaplacianL P.l (φ t)) ^ 2 :=
    add_nonneg (mul_nonneg two_pos.le (div_nonneg hCZ1.le P.δ_pos.le))
      (mul_nonneg two_pos.le (sq_nonneg _))
  have h4 : 0 ≤ 2 * ((Ci1 * compatInitErrorConst P (u 0) (u_tt 0) (φ 0) (w 0) + Ce1) / P.ξ) +
      2 * (supNormOn T (fun t ↦ h20LaplacianL P.l (φ t)) ^ 2 * P.l ^ 2) :=
    add_nonneg (mul_nonneg two_pos.le (div_nonneg hCZ1.le P.ξ_pos.le))
      (mul_nonneg two_pos.le (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have h5 : 0 ≤ 2 * ((Ci1 * compatInitErrorConst P (u 0) (u_tt 0) (φ 0) (w 0) + Ce1) / P.α) +
      2 * (supNormOn T (fun t ↦ h20LaplacianL P.l (w t)) ^ 2 * P.l ^ 2) :=
    add_nonneg (mul_nonneg two_pos.le (div_nonneg hCZ1.le P.α_pos.le))
      (mul_nonneg two_pos.le (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg h1 h2) h3) h4) h5

private def compatPhiRateConst (P : PorousCoefficients) (T : ℝ)
    (u_ttt φ_t w w_t : ℝ → BeamH20 P.l) (Ci2 Ce2 : ℝ) : ℝ :=
  let CZ2 := Ci2 * compatShiftInitConst P (u_ttt 0) (φ_t 0) (w 0) (w_t 0) + Ce2
  2 * (CZ2 / P.ξ) + 2 * (supNormOn T (fun t ↦ h20LaplacianL P.l (φ_t t)) ^ 2 * P.l ^ 2)

private lemma compatPhiRateConst_pos (P : PorousCoefficients) (T : ℝ)
    (u_ttt φ_t w w_t : ℝ → BeamH20 P.l) {Ci2 Ce2 : ℝ} (hCi2 : 0 < Ci2) (hCe2 : 0 < Ce2) :
    0 < compatPhiRateConst P T u_ttt φ_t w w_t Ci2 Ce2 := by
  have hCZ2 : 0 < Ci2 * compatShiftInitConst P (u_ttt 0) (φ_t 0) (w 0) (w_t 0) + Ce2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hCi2.le (compatShiftInitConst_nonneg P _ _ _ _)) hCe2
  exact add_pos_of_pos_of_nonneg (mul_pos two_pos (div_pos hCZ2 P.ξ_pos))
    (mul_nonneg two_pos.le (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

private lemma compatInit_five_bounds (P : PorousCoefficients) {T : ℝ} (hT : 0 < T)
    {u u_t u_tt u_ttt : ℝ → BeamH20 P.l} {u_tttt : ℝ → BeamH10 P.l}
    {φ φ_t φ_tt : ℝ → BeamH20 P.l} {φ_ttt : ℝ → BeamH10 P.l}
    {w w_t : ℝ → BeamH20 P.l} {w_tt w_ttt : ℝ → BeamH10 P.l}
    (hsol : IsRegularExactSolution P T u u_t u_tt u_ttt u_tttt φ φ_t φ_tt φ_ttt w w_t w_tt w_ttt)
    {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ} (hΔt : 0 < Δt) {N : ℕ} (hNT : (N : ℝ) * Δt ≤ T)
    {seq : ℕ → DiscreteState P hs}
    (h0 : seq 0 = compatibleInitialState P hs (u_tt 0) (u_t 0) (w 0))
    {n : ℕ} (hnN : n ≤ N) {Ci1 Ce1 : ℝ} (hCi1 : 0 < Ci1)
    (hgron1 : errorEnergyZ P hs (projectedErrorState P hs Δt
        (fun t ↦ h20ToH10L P.l (u t)) (fun t ↦ h20ToH10L P.l (u_t t))
        (fun t ↦ h20ToH10L P.l (u_tt t)) (fun t ↦ h20ToH10L P.l (φ t))
        (fun t ↦ h20ToH10L P.l (w t)) seq n) ≤
      Ci1 * errorEnergyZ P hs (projectedErrorState P hs Δt
        (fun t ↦ h20ToH10L P.l (u t)) (fun t ↦ h20ToH10L P.l (u_t t))
        (fun t ↦ h20ToH10L P.l (u_tt t)) (fun t ↦ h20ToH10L P.l (φ t))
        (fun t ↦ h20ToH10L P.l (w t)) seq 0) + Ce1 * (meshStep P s ^ 2 + Δt ^ 2)) :
    let tn := timeGrid Δt n
    ‖h10ValL P.l ((seq n).2.1 : BeamH10 P.l) - h20ValL P.l (u_t tn)‖ ^ 2 +
      ‖h10GradL P.l ((seq n).1 : BeamH10 P.l) - h20GradL P.l (u tn)‖ ^ 2 +
      ‖h10GradL P.l ((seq n).2.2.2.1 : BeamH10 P.l) - h20GradL P.l (φ tn)‖ ^ 2 +
      ‖h10ValL P.l ((seq n).2.2.2.1 : BeamH10 P.l) - h20ValL P.l (φ tn)‖ ^ 2 +
      ‖h10ValL P.l ((seq n).2.2.2.2 : BeamH10 P.l) - h20ValL P.l (w tn)‖ ^ 2 ≤
      compatFiveConst P T u u_t u_tt φ w Ci1 Ce1 * (meshStep P s ^ 2 + Δt ^ 2) := by
  have h01 := errorEnergyZ_compatibleInitialState_le P hs Δt h0
    (hsol.eq1 0 ⟨le_rfl, hT.le⟩) (hsol.eq2 0 ⟨le_rfl, hT.le⟩)
  have hZ1 := scale_init_gronwall hCi1 (compatInitErrorConst_nonneg P (u 0) (u_tt 0) (φ 0) (w 0))
    h01 hgron1
  set E₁ := projectedErrorState P hs Δt (fun t ↦ h20ToH10L P.l (u t))
    (fun t ↦ h20ToH10L P.l (u_t t)) (fun t ↦ h20ToH10L P.l (u_tt t))
    (fun t ↦ h20ToH10L P.l (φ t)) (fun t ↦ h20ToH10L P.l (w t)) seq n
  have hc1 := errorEnergyZ_comp_bounds P hs E₁
  have hz_ut : P.ρ * ‖h10ValL P.l ((seq n).2.1 -
      ritzProjL P hs (h20ToH10L P.l (u_t (timeGrid Δt n))))‖ ^ 2 ≤
      (Ci1 * compatInitErrorConst P (u 0) (u_tt 0) (φ 0) (w 0) + Ce1) *
        (meshStep P s ^ 2 + Δt ^ 2) := by
    have h := hc1.1.trans hZ1; rwa [coe_projErr_2] at h
  have b1 := six_term_val_bound P hs hΔt hNT hnN P.ρ_pos ((seq n).2.1 : BeamH10 P.l)
    hsol.continuousOn_ut hz_ut
  have hz_u : P.μ * ‖h10GradL P.l ((seq n).1 -
      ritzProjL P hs (h20ToH10L P.l (u (timeGrid Δt n))))‖ ^ 2 ≤
      (Ci1 * compatInitErrorConst P (u 0) (u_tt 0) (φ 0) (w 0) + Ce1) *
        (meshStep P s ^ 2 + Δt ^ 2) := by
    have h := hc1.2.2.2.1.trans hZ1; rwa [coe_projErr_1] at h
  have b3 := six_term_grad_bound P hs hΔt hNT hnN P.μ_pos ((seq n).1 : BeamH10 P.l)
    hsol.continuousOn_u hz_u
  have hz_φx : P.δ * ‖h10GradL P.l ((seq n).2.2.2.1 -
      ritzProjL P hs (h20ToH10L P.l (φ (timeGrid Δt n))))‖ ^ 2 ≤
      (Ci1 * compatInitErrorConst P (u 0) (u_tt 0) (φ 0) (w 0) + Ce1) *
        (meshStep P s ^ 2 + Δt ^ 2) := by
    have h := hc1.2.2.2.2.1.trans hZ1; rwa [coe_projErr_4] at h
  have b4 := six_term_grad_bound P hs hΔt hNT hnN P.δ_pos ((seq n).2.2.2.1 : BeamH10 P.l)
    hsol.continuousOn_φ hz_φx
  have hz_φ : P.ξ * ‖h10ValL P.l ((seq n).2.2.2.1 -
      ritzProjL P hs (h20ToH10L P.l (φ (timeGrid Δt n))))‖ ^ 2 ≤
      (Ci1 * compatInitErrorConst P (u 0) (u_tt 0) (φ 0) (w 0) + Ce1) *
        (meshStep P s ^ 2 + Δt ^ 2) := by
    have h := hc1.2.2.2.2.2.1.trans hZ1; rwa [coe_projErr_4] at h
  have b5 := six_term_val_bound P hs hΔt hNT hnN P.ξ_pos ((seq n).2.2.2.1 : BeamH10 P.l)
    hsol.continuousOn_φ hz_φ
  have hz_w : P.α * ‖h10ValL P.l ((seq n).2.2.2.2 -
      ritzProjL P hs (h20ToH10L P.l (w (timeGrid Δt n))))‖ ^ 2 ≤
      (Ci1 * compatInitErrorConst P (u 0) (u_tt 0) (φ 0) (w 0) + Ce1) *
        (meshStep P s ^ 2 + Δt ^ 2) := by
    have h := hc1.2.2.2.2.2.2.trans hZ1; rwa [coe_projErr_5] at h
  have b6 := six_term_val_bound P hs hΔt hNT hnN P.α_pos ((seq n).2.2.2.2 : BeamH10 P.l)
    hsol.continuousOn_w hz_w
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add b1 b3) b4) b5) b6
  rw [← add_mul, ← add_mul, ← add_mul, ← add_mul] at hsum
  exact hsum

private lemma compatInit_phiRate_bound (P : PorousCoefficients) {T : ℝ} (hT : 0 < T)
    {u u_t u_tt u_ttt : ℝ → BeamH20 P.l} {u_tttt : ℝ → BeamH10 P.l}
    {φ φ_t φ_tt : ℝ → BeamH20 P.l} {φ_ttt : ℝ → BeamH10 P.l}
    {w w_t : ℝ → BeamH20 P.l} {w_tt w_ttt : ℝ → BeamH10 P.l}
    (hsol : IsRegularExactSolution P T u u_t u_tt u_ttt u_tttt φ φ_t φ_tt φ_ttt w w_t w_tt w_ttt)
    {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ} (hΔt : 0 < Δt) {N : ℕ} (hNT : (N : ℝ) * Δt ≤ T)
    (seq : ℕ → DiscreteState P hs) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) {Ci2 Ce2 : ℝ}
    (hCi2 : 0 < Ci2)
    (hgron2 : errorEnergyZ P hs (projectedErrorState P hs Δt
        (fun t ↦ h20ToH10L P.l (u_t t)) (fun t ↦ h20ToH10L P.l (u_tt t))
        (fun t ↦ h20ToH10L P.l (u_ttt t)) (fun t ↦ h20ToH10L P.l (φ_t t))
        (fun t ↦ h20ToH10L P.l (w_t t))
        (shiftedTrajectory P hs Δt (u_t 0) (u_tt 0) (φ_t 0) (w 0) seq) n) ≤
      Ci2 * errorEnergyZ P hs (projectedErrorState P hs Δt
        (fun t ↦ h20ToH10L P.l (u_t t)) (fun t ↦ h20ToH10L P.l (u_tt t))
        (fun t ↦ h20ToH10L P.l (u_ttt t)) (fun t ↦ h20ToH10L P.l (φ_t t))
        (fun t ↦ h20ToH10L P.l (w_t t))
        (shiftedTrajectory P hs Δt (u_t 0) (u_tt 0) (φ_t 0) (w 0) seq) 0) +
        Ce2 * (meshStep P s ^ 2 + Δt ^ 2)) :
    ‖h10ValL P.l (backwardDiff Δt ((seq n).2.2.2.1 : BeamH10 P.l)
        ((seq (n - 1)).2.2.2.1 : BeamH10 P.l)) - h20ValL P.l (φ_t (timeGrid Δt n))‖ ^ 2 ≤
      compatPhiRateConst P T u_ttt φ_t w w_t Ci2 Ce2 * (meshStep P s ^ 2 + Δt ^ 2) := by
  have h02 := errorEnergyZ_shiftedTrajectory_zero P hT hs Δt hsol seq
  have hZ2 := scale_init_gronwall hCi2
    (compatShiftInitConst_nonneg P (u_ttt 0) (φ_t 0) (w 0) (w_t 0)) h02 hgron2
  set E₂ := projectedErrorState P hs Δt (fun t ↦ h20ToH10L P.l (u_t t))
    (fun t ↦ h20ToH10L P.l (u_tt t)) (fun t ↦ h20ToH10L P.l (u_ttt t))
    (fun t ↦ h20ToH10L P.l (φ_t t)) (fun t ↦ h20ToH10L P.l (w_t t))
    (shiftedTrajectory P hs Δt (u_t 0) (u_tt 0) (φ_t 0) (w 0) seq) n
  have hc2 := (errorEnergyZ_comp_bounds P hs E₂).2.2.2.2.2.1.trans hZ2
  rw [coe_projErr_4, shiftedTrajectory_succ_4_coe P hs Δt (u_t 0) (u_tt 0) (φ_t 0) (w 0) seq hn1]
    at hc2
  exact six_term_val_bound P hs hΔt hNT hnN P.ξ_pos
    (backwardDiff Δt ((seq n).2.2.2.1 : BeamH10 P.l) ((seq (n - 1)).2.2.2.1 : BeamH10 P.l))
    hsol.continuousOn_φt hc2

/-- **Theorem 4b (repaired full 6-term `O(h² + Δt²)` a priori error estimate under compatible
initialization, `main.tex:634-639`)**: for every `IsRegularExactSolution` on `[0, T]` (`0 < T`),
starting `(NP)` from `compatibleInitialState P hs (u_tt 0) (u_t 0) (w 0)`, all six error terms
including `‖φ̂_h^n - φ_t(t_n)‖²` converge at rate `O(h² + Δt²)` for all `1 ≤ n ≤ N`. -/
theorem apriori_error_six_terms_compatibleInit (P : PorousCoefficients) {T : ℝ} (hT : 0 < T)
    {u u_t u_tt u_ttt : ℝ → BeamH20 P.l} {u_tttt : ℝ → BeamH10 P.l}
    {φ φ_t φ_tt : ℝ → BeamH20 P.l} {φ_ttt : ℝ → BeamH10 P.l}
    {w w_t : ℝ → BeamH20 P.l} {w_tt w_ttt : ℝ → BeamH10 P.l}
    (hsol : IsRegularExactSolution P T u u_t u_tt u_ttt u_tttt φ φ_t φ_tt φ_ttt w w_t w_tt w_ttt) :
    ∃ (C Δt₀ : ℝ), 0 < C ∧ 0 < Δt₀ ∧
      ∀ {s : ℕ} (hs : 2 ≤ s) {Δt : ℝ}, 0 < Δt → Δt ≤ Δt₀ →
        ∀ {N : ℕ}, (N : ℝ) * Δt ≤ T → ∀ {seq : ℕ → DiscreteState P hs},
          DiscreteTrajectoryNP P hs Δt N
            (compatibleInitialState P hs (u_tt 0) (u_t 0) (w 0)) seq →
            ∀ n, 1 ≤ n → n ≤ N →
              let tn := timeGrid Δt n
              ‖h10ValL P.l ((seq n).2.1 : BeamH10 P.l) - h20ValL P.l (u_t tn)‖ ^ 2 +
                ‖h10ValL P.l (backwardDiff Δt ((seq n).2.2.2.1 : BeamH10 P.l)
                  ((seq (n - 1)).2.2.2.1 : BeamH10 P.l)) - h20ValL P.l (φ_t tn)‖ ^ 2 +
                ‖h10GradL P.l ((seq n).1 : BeamH10 P.l) - h20GradL P.l (u tn)‖ ^ 2 +
                ‖h10GradL P.l ((seq n).2.2.2.1 : BeamH10 P.l) - h20GradL P.l (φ tn)‖ ^ 2 +
                ‖h10ValL P.l ((seq n).2.2.2.1 : BeamH10 P.l) - h20ValL P.l (φ tn)‖ ^ 2 +
                ‖h10ValL P.l ((seq n).2.2.2.2 : BeamH10 P.l) - h20ValL P.l (w tn)‖ ^ 2 ≤
                C * ((meshStep P s) ^ 2 + Δt ^ 2) := by
  obtain ⟨Ci1, Ce1, dt1, hCi1, hCe1, hdt1, hgron1⟩ :=
    projectedError_gronwall_bound P hT hsol.toH1Base
  obtain ⟨Ci2, Ce2, dt2, hCi2, hCe2, hdt2, hgron2⟩ :=
    projectedError_gronwall_bound P hT (hsol.toH1Shift hT)
  let C5 := compatFiveConst P T u u_t u_tt φ w Ci1 Ce1
  let C2 := compatPhiRateConst P T u_ttt φ_t w w_t Ci2 Ce2
  refine ⟨C5 + C2, min dt1 dt2, add_pos (compatFiveConst_pos P T u u_t u_tt φ w hCi1 hCe1)
    (compatPhiRateConst_pos P T u_ttt φ_t w w_t hCi2 hCe2), lt_min hdt1 hdt2, ?_⟩
  intro s hs Δt hΔt hdt N hNT seq htraj n hn1 hnN
  dsimp only
  have hfive := compatInit_five_bounds P hT hsol hs hΔt hNT htraj.1 hnN hCi1
    (hgron1 hs hΔt (hdt.trans (min_le_left _ _)) hNT htraj n hn1 hnN)
  have htwo := compatInit_phiRate_bound P hT hsol hs hΔt hNT seq hn1 hnN hCi2
    (hgron2 hs hΔt (hdt.trans (min_le_right _ _)) hNT
      (discreteTrajectoryNP_shiftedTrajectory P hs (φ₁ := φ_t 0) htraj) n hn1 hnN)
  linarith only [hfive, htwo, show (C5 + C2) * (meshStep P s ^ 2 + Δt ^ 2) =
    C5 * (meshStep P s ^ 2 + Δt ^ 2) + C2 * (meshStep P s ^ 2 + Δt ^ 2) by ring]

end Papers.arxiv_2205_04337
