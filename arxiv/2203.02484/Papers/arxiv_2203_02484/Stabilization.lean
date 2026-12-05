module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias Panagiotopoulos, Jens Starke, Jan
   Sieber, Wolfram Just, "Continuation with Non-invasive Control Schemes: Revealing Unstable
   States in a Pedestrian Evacuation Scenario", arXiv:2203.02484,
   https://arxiv.org/abs/2203.02484, DOI: https://doi.org/10.1137/22m1482032. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2203_02484.Controllability
public import Papers.arxiv_2203_02484.Defs

import PaperLib.Analysis.ODE.LocalStability
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Hautus
import PaperLib.Optimization.Control.Riccati.ContinuousExistence
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Arbitrary-Rate Stabilization, Implicit Persistence, and Nonlinear Control Corollaries

This module establishes the linear stabilization criteria, uniform prescribed-rate
Poincaré–Lyapunov local exponential stability theorem, `C^1` equilibrium persistence engine via
the implicit function theorem, and nonlinear stabilization corollaries for zero-in-equilibrium
(ZIE), washout-filter, parameter-control, and classical state-feedback schemes in
`arXiv:2203.02484`, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_02484.exists_feedbackGain_shifted_isHurwitzStable`,
  `Papers.arxiv_2203_02484.isControllable_iff_forall_exists_shifted_isHurwitzStable`:
  arbitrary-decay-rate linear feedback stabilization and its exact equivalence with Kalman
  controllability.
- `Papers.arxiv_2203_02484.exists_washout_gains_shifted_isHurwitzStable_iff`,
  `Papers.arxiv_2203_02484.exists_paramControl_gains_shifted_isHurwitzStable_iff`,
  `Papers.arxiv_2203_02484.exists_zie_gains_shifted_isHurwitzStable_iff`:
  exact arbitrary-rate linear stabilization criteria for washout-filter, parameter-control, and
  zero-in-equilibrium feedback laws.
- `Papers.arxiv_2203_02484.exists_uniform_localExpDecay_gt_of_shifted_isHurwitzStable`:
  uniform prescribed-rate Poincaré–Lyapunov local exponential stability (`α > γ`) under small
  Jacobian perturbations.
- `Papers.arxiv_2203_02484.exists_persistent_eq_localExpDecay_gt`:
  general `C^1` equilibrium persistence, Lipschitz displacement bound, local uniqueness, and
  prescribed-rate exponential stability via the implicit function theorem.
- `Papers.arxiv_2203_02484.cor_zie_stabilizing_gains`,
  `Papers.arxiv_2203_02484.washout_stabilizing_gains`,
  `Papers.arxiv_2203_02484.paramControl_stabilizing_gains`,
  `Papers.arxiv_2203_02484.stateFeedback_invasive_persistence_and_fixedPoint`,
  `Papers.arxiv_2203_02484.algebraicParamFeedback_noninvasive`:
  nonlinear stabilization, non-invasiveness, and fixed-point persistence corollaries.
- `Papers.arxiv_2203_02484.cor_zie_stabilizing_gains_fold2D_witness`:
  concrete non-degenerate 2D nonlinear fold instantiation of `cor_zie_stabilizing_gains`.

## Source correspondence

Compiled source `Pedestrian_flows_revised.tex` (`arXiv:2203.02484`):
-  (L473–494): `exists_feedbackGain_shifted_isHurwitzStable`,
  `isControllable_iff_forall_exists_shifted_isHurwitzStable`.
- , , ,
  ,  (L510–569):
  `stateFeedback_invasive_persistence_and_fixedPoint`.
- ,  (L177–180, L641–646):
  `exists_washout_gains_shifted_isHurwitzStable_iff`, `washout_stabilizing_gains`.
- , ,  (L213–218, L799–812):
  `exists_paramControl_gains_shifted_isHurwitzStable_iff`, `paramControl_stabilizing_gains`,
  `algebraicParamFeedback_noninvasive`.
- , ,
  (L238–243, L969–999): `exists_zie_gains_shifted_isHurwitzStable_iff`,
  `cor_zie_stabilizing_gains`, `cor_zie_stabilizing_gains_fold2D_witness`.

## Formalization Notes

None in the results formalized in this module; see `README.md#formalization-notes`.
-/

public section

open Matrix Filter
open scoped Topology ContDiff

namespace Papers.arxiv_2203_02484

/-! ### 1. Arbitrary-Decay-Rate Linear Feedback Stabilization -/

section LinearStabilization

/-- If `(Aᵀ, Bᵀ)` has an uncontrollable eigenpair `(μ, v)` with `0 ≤ μ.re + γ`, then no feedback
gain `K` can make `A + B * K + γ • 1` Hurwitz stable. -/
private lemma not_isHurwitzStable_of_pbh_fail {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {μ : ℂ} {v : n → ℂ} {γ : ℝ}
    (hv : v ≠ 0)
    (hA : (Aᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v)
    (hB : (Bᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = 0)
    (hγ : 0 ≤ μ.re + γ) (K : Matrix m n ℝ) :
    ¬ (A + B * K + γ • (1 : Matrix n n ℝ)).IsHurwitzStable := by
  intro hHurw
  have htr : ((A + B * K)ᵀ + γ • (1 : Matrix n n ℝ)).IsHurwitzStable := by
    have h := (Matrix.isHurwitzStable_transpose_iff _).mpr hHurw
    simpa [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one] using h
  have heig : ((A + B * K)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v := by
    have hmap : (A + B * K)ᵀ.map (algebraMap ℝ ℂ) =
        Aᵀ.map (algebraMap ℝ ℂ) +
          Kᵀ.map (algebraMap ℝ ℂ) * Bᵀ.map (algebraMap ℝ ℂ) := by
      ext i j
      simp [Matrix.mul_apply]
    rw [hmap, Matrix.add_mulVec, hA, ← Matrix.mulVec_mulVec, hB, Matrix.mulVec_zero, add_zero]
  have hlt := (Matrix.isHurwitzStable_add_smul_one_iff (A + B * K)ᵀ γ).mp htr μ v hv heig
  linarith

/-- Any complex eigenvalue of `Aᵀ` is a root of the complexified characteristic polynomial of
`A`. -/
private lemma eval_map_charpoly_eq_zero_of_transpose_eigenvector {n : Type*}
    [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} {μ : ℂ} {v : n → ℂ}
    (hv : v ≠ 0) (hA : (Aᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v) :
    (Polynomial.map (algebraMap ℝ ℂ) A.charpoly).eval μ = 0 := by
  let B : Matrix n n ℂ := Aᵀ.map (algebraMap ℝ ℂ)
  have hzero : (Matrix.scalar n μ - B) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, hA]
    ext i
    simp [Matrix.scalar_apply]
  have hdet : (Matrix.scalar n μ - B).det = 0 :=
    (Matrix.exists_mulVec_eq_zero_iff (M := Matrix.scalar n μ - B)).mp ⟨v, hv, hzero⟩
  have hcp : Polynomial.map (algebraMap ℝ ℂ) A.charpoly = B.charpoly := by
    rw [← Matrix.charpoly_transpose A, ← Matrix.charpoly_map Aᵀ (algebraMap ℝ ℂ)]
  rw [hcp, Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  have hmat : (Polynomial.evalRingHom μ).mapMatrix (Matrix.charmatrix B) =
      Matrix.scalar n μ - B := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.charmatrix, Matrix.scalar_apply]
    · simp [Matrix.charmatrix, Matrix.scalar_apply, hij]
  rw [hmat]
  exact hdet

/-- Controllability implies arbitrary-decay-rate linear feedback stabilization: for any real shift
`γ`, there exists a feedback gain `K` such that `A + B * K + γ • 1` is Hurwitz stable. -/
theorem exists_feedbackGain_shifted_isHurwitzStable {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hctrl : A.IsControllable B) (γ : ℝ) :
    ∃ K : Matrix m n ℝ, (A + B * K + γ • (1 : Matrix n n ℝ)).IsHurwitzStable := by
  have hctrl' : (A + γ • (1 : Matrix n n ℝ)).IsControllable B :=
    (Matrix.isControllable_add_smul_one_iff A B γ).mpr hctrl
  obtain ⟨K, hK⟩ := Matrix.isContinuousStabilizable_iff.mp hctrl'.isContinuousStabilizable
  exact ⟨K, by simpa [add_right_comm] using hK⟩

/-- A real LTI pair `(A, B)` is controllable if and only if every prescribed decay rate `γ > 0`
can be achieved by linear state feedback `K` making `A + B * K + γ • 1` Hurwitz stable. -/
theorem isControllable_iff_forall_exists_shifted_isHurwitzStable {n m : Type*}
    [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    A.IsControllable B ↔
      ∀ γ : ℝ, 0 < γ →
        ∃ K : Matrix m n ℝ, (A + B * K + γ • (1 : Matrix n n ℝ)).IsHurwitzStable := by
  constructor
  · intro hctrl γ _
    exact exists_feedbackGain_shifted_isHurwitzStable hctrl γ
  · intro hstab
    by_contra hnc
    rw [Matrix.isControllable_real_iff_pbh] at hnc
    push Not at hnc
    obtain ⟨μ, v, hv, hA, hB⟩ := hnc
    let γ : ℝ := max 1 (1 - μ.re)
    have hγ_pos : 0 < γ := lt_of_lt_of_le one_pos (le_max_left _ _)
    obtain ⟨K, hK⟩ := hstab γ hγ_pos
    have hge : 0 ≤ μ.re + γ := by
      have : 1 - μ.re ≤ γ := le_max_right _ _
      linarith
    exact not_isHurwitzStable_of_pbh_fail hv hA hB hge K hK

/-- Arbitrary-rate linear feedback stabilization for washout-filter control is possible if and
only if `(A, B)` is controllable and `A` is nonsingular. -/
theorem exists_washout_gains_shifted_isHurwitzStable_iff {n_x n_u : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u] [DecidableEq n_u]
    (A : Matrix n_x n_x ℝ) (B : Matrix n_x n_u ℝ) :
    (∀ γ : ℝ, 0 < γ →
      ∃ (kSt : Matrix n_u n_x ℝ) (kWo : Matrix n_u n_u ℝ),
        (washoutA A n_u + washoutB B * Matrix.fromCols kSt kWo +
          γ • (1 : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ)).IsHurwitzStable) ↔
      A.IsControllable B ∧ A.det ≠ 0 := by
  rw [← isControllable_washout_iff, isControllable_iff_forall_exists_shifted_isHurwitzStable]
  refine forall₂_congr fun γ _ ↦ ?_
  constructor
  · rintro ⟨kSt, kWo, hK⟩
    exact ⟨Matrix.fromCols kSt kWo, hK⟩
  · rintro ⟨K, hK⟩
    refine ⟨fun i j ↦ K i (Sum.inl j), fun i j ↦ K i (Sum.inr j), ?_⟩
    have hKeq : Matrix.fromCols (fun i j ↦ K i (Sum.inl j)) (fun i j ↦ K i (Sum.inr j)) = K := by
      ext i j
      cases j <;> rfl
    rwa [hKeq]

/-- Arbitrary-rate linear feedback stabilization for parameter control is possible if and only if
`(fx, fμ)` is controllable. -/
theorem exists_paramControl_gains_shifted_isHurwitzStable_iff {n_x : Type*}
    [Fintype n_x] [DecidableEq n_x]
    (fx : Matrix n_x n_x ℝ) (fμ : n_x → ℝ) :
    (∀ γ : ℝ, 0 < γ →
      ∃ (kStX : n_x → ℝ) (kStμ : ℝ),
        (paramControlA fx fμ +
          paramControlB n_x * Matrix.replicateRow (Fin 1) (Sum.elim kStX (fun _ ↦ kStμ)) +
          γ • (1 : Matrix (n_x ⊕ Fin 1) (n_x ⊕ Fin 1) ℝ)).IsHurwitzStable) ↔
      fx.IsControllable (Matrix.replicateCol (Fin 1) fμ) := by
  rw [← isControllable_paramControl_iff, isControllable_iff_forall_exists_shifted_isHurwitzStable]
  refine forall₂_congr fun γ _ ↦ ?_
  constructor
  · rintro ⟨kStX, kStμ, hK⟩
    exact ⟨Matrix.replicateRow (Fin 1) (Sum.elim kStX (fun _ ↦ kStμ)), hK⟩
  · rintro ⟨K, hK⟩
    refine ⟨fun i ↦ K 0 (Sum.inl i), K 0 (Sum.inr 0), ?_⟩
    have hKeq : Matrix.replicateRow (Fin 1)
        (Sum.elim (fun i ↦ K 0 (Sum.inl i)) (fun _ ↦ K 0 (Sum.inr 0))) = K := by
      ext i j
      fin_cases i
      cases j with
      | inl k => rfl
      | inr k => fin_cases k; rfl
    rwa [hKeq]

/-- Arbitrary-rate linear feedback stabilization for zero-in-equilibrium (ZIE) control is possible
if and only if the matrix pair `(R_μ, fx * R_u)` is regular. -/
theorem exists_zie_gains_shifted_isHurwitzStable_iff {n : ℕ}
    (fx : Matrix (Fin n) (Fin n) ℝ) (fμ fu : Fin n → ℝ) :
    (∀ γ : ℝ, 0 < γ →
      ∃ (a : ℝ) (kStX : Fin n → ℝ) (kStμ : ℝ),
        (zieA fx fμ +
          zieB fu a * Matrix.replicateRow (Fin 1) (Sum.elim (-kStX) (fun _ ↦ -kStμ)) +
          γ • (1 : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ)).IsHurwitzStable) ↔
      IsRegularMatrixPair (controllabilitySquareMatrix fx fμ)
        (fx * controllabilitySquareMatrix fx fu) := by
  rw [← exists_isControllable_zie_iff_isRegularMatrixPair]
  constructor
  · intro hstab
    by_contra hnc
    push Not at hnc
    let p : Polynomial ℂ := Polynomial.map (algebraMap ℝ ℂ) (zieA fx fμ).charpoly
    have hp_ne : p ≠ 0 :=
      ((zieA fx fμ).charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
    let S : Multiset ℝ := p.roots.map (fun z : ℂ ↦ |z.re|)
    have hS_nonneg : 0 ≤ S.sum := Multiset.sum_nonneg fun r hr ↦ by
      rcases Multiset.mem_map.mp hr with ⟨z, _, rfl⟩
      exact abs_nonneg _
    let γ : ℝ := 1 + S.sum
    have hγ_pos : 0 < γ := by linarith
    obtain ⟨a, kStX, kStμ, hHurw⟩ := hstab γ hγ_pos
    have hnca := hnc a
    rw [Matrix.isControllable_real_iff_pbh] at hnca
    push Not at hnca
    obtain ⟨μ, v, hv, hA, hB⟩ := hnca
    have hroot : p.IsRoot μ :=
      eval_map_charpoly_eq_zero_of_transpose_eigenvector hv hA
    have hmem : |μ.re| ∈ S :=
      Multiset.mem_map_of_mem (fun z : ℂ ↦ |z.re|) ((Polynomial.mem_roots hp_ne).mpr hroot)
    have hle : |μ.re| ≤ S.sum := Multiset.single_le_sum (fun r hr ↦ by
      rcases Multiset.mem_map.mp hr with ⟨z, _, rfl⟩
      exact abs_nonneg _) _ hmem
    have hge : 0 ≤ μ.re + γ := by
      have hneg : -μ.re ≤ |μ.re| := neg_le_abs μ.re
      dsimp only [γ]
      linarith
    exact not_isHurwitzStable_of_pbh_fail hv hA hB hge
      (Matrix.replicateRow (Fin 1) (Sum.elim (-kStX) (fun _ ↦ -kStμ))) hHurw
  · rintro ⟨a, hctrl⟩ γ _
    obtain ⟨K, hK⟩ := exists_feedbackGain_shifted_isHurwitzStable hctrl γ
    refine ⟨a, fun i ↦ -K 0 (Sum.inl i), -K 0 (Sum.inr 0), ?_⟩
    have hKeq : Matrix.replicateRow (Fin 1)
        (Sum.elim (-(fun i ↦ -K 0 (Sum.inl i))) (fun _ ↦ -(-K 0 (Sum.inr 0)))) = K := by
      ext i j
      fin_cases i
      cases j with
      | inl k => simp
      | inr k => fin_cases k; simp
    rwa [hKeq]

end LinearStabilization

/-! ### 2. Uniform Prescribed-Rate Poincaré–Lyapunov Local Exponential Stability -/

section UniformPrescribedRateStability

/-- Inner-product-space core of uniform prescribed-rate Poincaré–Lyapunov local exponential
stability (`α > γ`) under small operator perturbations `‖A - A₀‖ < η`. -/
private lemma exists_uniform_localExpDecay_gt_innerProductSpace
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {A₀ : H →L[ℝ] H} {γ r : ℝ} (hγ : 0 ≤ γ) (hr : 0 < r)
    (hB : (A₀ + γ • ContinuousLinearMap.id ℝ H).IsHurwitzStable) :
    ∃ η > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ α > γ,
      ∀ (g : H → H) (x₀ : H) (A : H →L[ℝ] H),
        g x₀ = 0 → HasFDerivAt g A x₀ → ‖A - A₀‖ < η →
        ∃ δ ∈ Set.Ioo (0 : ℝ) r,
          ∀ x : ℝ → H, ContinuousOn x (Set.Ici 0) →
            (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (g (x t)) (Set.Ici 0) t) →
            ‖x 0 - x₀‖ < δ →
            ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ < r ∧
              ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖ := by
  let B : H →L[ℝ] H := A₀ + γ • ContinuousLinearMap.id ℝ H
  let c₁ : ℝ := 1 / (2 * (‖B‖ + 1))
  have hc₁ : 0 < c₁ := by positivity
  have hlow : ∀ u : H, c₁ * ‖u‖ ^ 2 ≤ B.lyapunovQuadratic u := hB.le_lyapunovQuadratic
  obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  have hup : ∀ u : H, B.lyapunovQuadratic u ≤ c₂ * ‖u‖ ^ 2 := fun u ↦ by
    calc B.lyapunovQuadratic u ≤ |B.lyapunovBilinForm u u| := le_abs_self _
      _ ≤ c₂ * ‖u‖ * ‖u‖ := hub u u
      _ = c₂ * ‖u‖ ^ 2 := by ring
  let η : ℝ := 1 / (8 * c₂)
  let μ : ℝ := 2 * γ + 1 / (2 * c₂)
  let α : ℝ := μ / 2
  let K : ℝ := max 1 (Real.sqrt (c₂ / c₁))
  have hη : 0 < η := by positivity
  have hμ : 0 < μ := by positivity
  have hα : γ < α := by
    have hpos : (0 : ℝ) < 1 / (4 * c₂) := by positivity
    have hα_eq : α = γ + 1 / (4 * c₂) := by
      dsimp only [α, μ]
      ring
    linarith
  refine ⟨η, hη, K, le_max_left _ _, α, hα, fun g x₀ A hg0 hgderiv hA ↦ ?_⟩
  obtain ⟨ρ₁, hρ₁, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hgderiv.isLittleO hη)
  let ρ : ℝ := min r ρ₁
  have hρ : 0 < ρ := lt_min hr hρ₁
  let Bbar : ℝ := c₁ * (ρ / 2) ^ 2
  have hBbar : 0 < Bbar := by positivity
  let δ : ℝ := min (r / 2) (Real.sqrt (Bbar / c₂))
  refine ⟨δ, ⟨lt_min (half_pos hr) (Real.sqrt_pos.mpr (div_pos hBbar hc₂)),
    (min_le_left _ _).trans_lt (half_lt_self hr)⟩, fun x hx_cont hx_deriv hx0 ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ B.lyapunovQuadratic (x s - x₀)
  let V' : ℝ → ℝ := fun s ↦ 2 * B.lyapunovBilinForm (x s - x₀) (g (x s))
  have hV_cont : ContinuousOn V (Set.Ici 0) :=
    hB.continuous_lyapunovQuadratic.comp_continuousOn (hx_cont.sub continuousOn_const)
  have hV_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Set.Ici s) s := fun s hs ↦
    hB.hasDerivWithinAt_lyapunovQuadratic_comp
      (((hx_deriv s hs).mono (Set.Ici_subset_Ici.mpr hs)).sub_const x₀)
  have hV0_le : V 0 ≤ Bbar := by
    have hsq : ‖x 0 - x₀‖ ^ 2 ≤ Bbar / c₂ := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hx0.le.trans (min_le_right _ _)) 2
      rwa [Real.sq_sqrt (div_pos hBbar hc₂).le] at this
    calc V 0 ≤ c₂ * ‖x 0 - x₀‖ ^ 2 := hup _
      _ ≤ c₂ * (Bbar / c₂) := mul_le_mul_of_nonneg_left hsq hc₂.le
      _ = Bbar := mul_div_cancel₀ Bbar hc₂.ne'
  have hbelow_norm : ∀ u : H, B.lyapunovQuadratic u ≤ Bbar → ‖u‖ ≤ ρ / 2 := fun u hu ↦
    le_of_sq_le_sq (le_of_mul_le_mul_left ((hlow u).trans hu) hc₁) (by positivity)
  have hV_dec : ∀ s ∈ Set.Ici (0 : ℝ), V s ≤ Bbar → V' s ≤ -μ * V s := fun s _ hVs ↦ by
    set u : H := x s - x₀
    have hu_lt : dist (x s) x₀ < ρ₁ := by
      rw [dist_eq_norm]
      exact (hbelow_norm u hVs).trans_lt ((half_lt_self hρ).trans_le (min_le_right r ρ₁))
    have hrem_s : ‖g (x s) - A u‖ ≤ η * ‖u‖ := by
      simpa only [hg0, sub_zero, u] using hrem hu_lt
    set w : H := g (x s) - A₀ u
    have hw_le : ‖w‖ ≤ (1 / (4 * c₂)) * ‖u‖ := by
      have hsplit : w = (g (x s) - A u) + (A - A₀) u := by
        simp [w]
      calc ‖w‖ ≤ ‖g (x s) - A u‖ + ‖(A - A₀) u‖ := hsplit ▸ norm_add_le _ _
        _ ≤ η * ‖u‖ + ‖A - A₀‖ * ‖u‖ :=
            add_le_add hrem_s (ContinuousLinearMap.le_opNorm (A - A₀) u)
        _ ≤ η * ‖u‖ + η * ‖u‖ := by gcongr
        _ = (1 / (4 * c₂)) * ‖u‖ := by dsimp only [η]; ring
    have hg_eq : g (x s) = B u + ((-γ) • u + w) := by
      simp [B, w, neg_smul]
    have hV's : V' s = -(‖u‖ ^ 2) - 2 * γ * V s + 2 * B.lyapunovBilinForm u w := by
      dsimp only [V', V]
      rw [hg_eq, hB.lyapunovBilinForm_add_right, hB.lyapunovBilinForm_add_right,
        ContinuousLinearMap.lyapunovBilinForm_smul_right, mul_add, mul_add,
        hB.two_mul_lyapunovBilinForm_apply, ← ContinuousLinearMap.lyapunovQuadratic_def]
      ring
    have hpert : 2 * B.lyapunovBilinForm u w ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
      have h1 : B.lyapunovBilinForm u w ≤ c₂ * ‖u‖ * ‖w‖ := (le_abs_self _).trans (hub u w)
      have h2 : c₂ * ‖u‖ * ‖w‖ ≤ c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) :=
        mul_le_mul_of_nonneg_left hw_le (by positivity)
      have h3 : c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) = (1 / 4 : ℝ) * ‖u‖ ^ 2 := by
        field_simp [hc₂.ne']
      linarith
    have hdiv : V s / c₂ ≤ ‖u‖ ^ 2 := (div_le_iff₀ hc₂).mpr (by rw [mul_comm]; exact hup u)
    calc V' s ≤ -(1 / 2 : ℝ) * ‖u‖ ^ 2 - 2 * γ * V s := by linarith
      _ ≤ -(1 / 2 : ℝ) * (V s / c₂) - 2 * γ * V s := by
          linarith [mul_le_mul_of_nonpos_left hdiv (by norm_num : -(1 / 2 : ℝ) ≤ 0)]
      _ = -μ * V s := by dsimp only [μ]; ring
  intro t ht
  obtain ⟨hVt_bar, hVt_exp⟩ :=
    ODE.le_of_hasDerivWithinAt_le_neg_below_barrier hμ hBbar hV_cont hV_deriv hV0_le hV_dec ht
  rw [sub_zero] at hVt_exp
  refine ⟨(hbelow_norm (x t - x₀) hVt_bar).trans_lt ((half_lt_self hρ).trans_le (min_le_left r ρ₁)),
    le_of_sq_le_sq ?_ (by positivity)⟩
  have h1 : c₁ * ‖x t - x₀‖ ^ 2 ≤ c₂ * ‖x 0 - x₀‖ ^ 2 * Real.exp (-μ * t) :=
    (hlow _).trans (hVt_exp.trans (mul_le_mul_of_nonneg_right (hup _) (Real.exp_pos _).le))
  have h2 : ‖x t - x₀‖ ^ 2 ≤ (c₂ / c₁) * ‖x 0 - x₀‖ ^ 2 * Real.exp (-μ * t) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₁]; linarith
  have hsq_exp : (Real.exp (-α * t)) ^ 2 = Real.exp (-μ * t) := by
    rw [← Real.exp_nat_mul]; congr 1; dsimp only [α]; ring
  have hKsq : c₂ / c₁ ≤ K ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right (1 : ℝ) (Real.sqrt (c₂ / c₁))) 2
    rwa [Real.sq_sqrt (div_pos hc₂ hc₁).le] at this
  calc ‖x t - x₀‖ ^ 2 ≤ (c₂ / c₁) * ‖x 0 - x₀‖ ^ 2 * Real.exp (-μ * t) := h2
    _ ≤ K ^ 2 * ‖x 0 - x₀‖ ^ 2 * Real.exp (-μ * t) := by gcongr
    _ = (K * Real.exp (-α * t) * ‖x 0 - x₀‖) ^ 2 := by rw [mul_pow, mul_pow, hsq_exp]; ring

/-- Uniform prescribed-rate Poincaré–Lyapunov local exponential stability: if `A₀ + γ • id` is
Hurwitz stable with `γ ≥ 0`, then there exist uniform constants `η > 0`, `K ≥ 1`, and `α > γ`
such that every nonlinear vector field `g` with `g x₀ = 0` and Fréchet derivative `A` within `η`
of `A₀` at `x₀` attracts nearby trajectories within the `r`-ball at exponential rate `α > γ`. -/
theorem exists_uniform_localExpDecay_gt_of_shifted_isHurwitzStable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A₀ : E →L[ℝ] E} {γ r : ℝ} (hγ : 0 ≤ γ) (hr : 0 < r)
    (hB₀ : (A₀ + γ • ContinuousLinearMap.id ℝ E).IsHurwitzStable) :
    ∃ η > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ α > γ,
      ∀ (g : E → E) (x₀ : E) (A : E →L[ℝ] E),
        g x₀ = 0 → HasFDerivAt g A x₀ → ‖A - A₀‖ < η →
        ∃ δ ∈ Set.Ioo (0 : ℝ) r,
          ∀ x : ℝ → E, ContinuousOn x (Set.Ici 0) →
            (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (g (x t)) (Set.Ici 0) t) →
            ‖x 0 - x₀‖ < δ →
            ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ < r ∧
              ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖ := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨1, one_pos, 1, le_rfl, γ + 1, by linarith, fun _ x₀ _ _ _ _ ↦
      ⟨r / 2, ⟨half_pos hr, half_lt_self hr⟩, fun x _ _ _ t _ ↦ ?_⟩⟩
    simp [Subsingleton.elim (x t - x₀) 0, Subsingleton.elim (x 0 - x₀) 0, hr]
  · let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    let e : E ≃L[ℝ] H := ((Module.finBasis ℝ E).equivFun.trans
      (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm).toContinuousLinearEquiv
    let A₀H : H →L[ℝ] H := (e : E →L[ℝ] H).comp (A₀.comp (e.symm : H →L[ℝ] E))
    have hshift : A₀H + γ • ContinuousLinearMap.id ℝ H =
        (e : E →L[ℝ] H).comp
          ((A₀ + γ • ContinuousLinearMap.id ℝ E).comp (e.symm : H →L[ℝ] E)) := by
      ext v
      simp [A₀H]
    have hBH : (A₀H + γ • ContinuousLinearMap.id ℝ H).IsHurwitzStable := by
      rw [hshift]
      exact (ContinuousLinearMap.isHurwitzStable_conj_iff e _).mpr hB₀
    have hC₁ : 0 < ‖(e : E →L[ℝ] H)‖ := norm_pos_iff.mpr fun h ↦ by
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      have hev : e v = 0 := by simpa using DFunLike.congr_fun h v
      exact hv (e.injective (hev.trans (map_zero e).symm))
    have hC₂ : 0 < ‖(e.symm : H →L[ℝ] E)‖ := norm_pos_iff.mpr fun h ↦ by
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      exact hv (by simpa using DFunLike.congr_fun h (e v))
    let C₁ : ℝ := ‖(e : E →L[ℝ] H)‖
    let C₂ : ℝ := ‖(e.symm : H →L[ℝ] E)‖
    obtain ⟨ηH, hηH, KH, hKH, α, hα, hdecayH⟩ :=
      exists_uniform_localExpDecay_gt_innerProductSpace (r := r / C₂) hγ (div_pos hr hC₂) hBH
    let η : ℝ := ηH / (C₁ * C₂)
    let K : ℝ := max 1 (C₂ * KH * C₁)
    refine ⟨η, div_pos hηH (mul_pos hC₁ hC₂), K, le_max_left _ _, α, hα,
      fun g x₀ A hg0 hgderiv hA ↦ ?_⟩
    let gH : H → H := fun y ↦ e (g (e.symm y))
    let y₀ : H := e x₀
    let AH : H →L[ℝ] H := (e : E →L[ℝ] H).comp (A.comp (e.symm : H →L[ℝ] E))
    have hgH0 : gH y₀ = 0 := by simp [gH, y₀, hg0]
    have hgHderiv : HasFDerivAt gH AH y₀ := by
      have hg' : HasFDerivAt g A (e.symm y₀) := by simpa [y₀] using hgderiv
      exact (e : E →L[ℝ] H).hasFDerivAt.comp y₀ (hg'.comp y₀ (e.symm : H →L[ℝ] E).hasFDerivAt)
    have hAH_lt : ‖AH - A₀H‖ < ηH := by
      have hsub_eq : AH - A₀H = (e : E →L[ℝ] H).comp ((A - A₀).comp (e.symm : H →L[ℝ] E)) := by
        ext v
        simp [AH, A₀H]
      calc ‖AH - A₀H‖
          ≤ ‖(e : E →L[ℝ] H)‖ * ‖(A - A₀).comp (e.symm : H →L[ℝ] E)‖ :=
            hsub_eq ▸ ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ C₁ * (‖A - A₀‖ * C₂) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hC₁.le
        _ = (C₁ * C₂) * ‖A - A₀‖ := by ring
        _ < (C₁ * C₂) * η := mul_lt_mul_of_pos_left hA (mul_pos hC₁ hC₂)
        _ = ηH := mul_div_cancel₀ ηH (mul_pos hC₁ hC₂).ne'
    obtain ⟨δH, ⟨hδH_pos, _⟩, hdecH⟩ := hdecayH gH y₀ AH hgH0 hgHderiv hAH_lt
    let δ : ℝ := min (r / 2) (δH / C₁)
    refine ⟨δ, ⟨lt_min (half_pos hr) (div_pos hδH_pos hC₁),
      (min_le_left _ _).trans_lt (half_lt_self hr)⟩, fun x hx_cont hx_deriv hx0 t ht ↦ ?_⟩
    let y : ℝ → H := fun s ↦ e (x s)
    have hy_cont : ContinuousOn y (Set.Ici 0) := e.continuous.comp_continuousOn hx_cont
    have hy_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt y (gH (y s)) (Set.Ici 0) s :=
      fun s hs ↦ by
        simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, y, gH,
          ContinuousLinearEquiv.symm_apply_apply] using
          (e : E →L[ℝ] H).hasFDerivAt.comp_hasDerivWithinAt s (hx_deriv s hs)
    have h0le : ‖y 0 - y₀‖ ≤ C₁ * ‖x 0 - x₀‖ := by
      rw [show y 0 - y₀ = (e : E →L[ℝ] H) (x 0 - x₀) by simp [y, y₀]]
      exact ContinuousLinearMap.le_opNorm (e : E →L[ℝ] H) (x 0 - x₀)
    have hy0 : ‖y 0 - y₀‖ < δH :=
      h0le.trans_lt ((mul_lt_mul_of_pos_left (hx0.trans_le (min_le_right _ _)) hC₁).trans_eq
        (mul_div_cancel₀ δH hC₁.ne'))
    obtain ⟨hballH, hdecHt⟩ := hdecH y hy_cont hy_deriv hy0 t ht
    have hback : ‖x t - x₀‖ ≤ C₂ * ‖y t - y₀‖ := by
      rw [show x t - x₀ = (e.symm : H →L[ℝ] E) (y t - y₀) by simp [y, y₀]]
      exact ContinuousLinearMap.le_opNorm (e.symm : H →L[ℝ] E) (y t - y₀)
    refine ⟨hback.trans_lt ((mul_lt_mul_of_pos_left hballH hC₂).trans_eq
      (mul_div_cancel₀ r hC₂.ne')), ?_⟩
    calc ‖x t - x₀‖ ≤ C₂ * ‖y t - y₀‖ := hback
      _ ≤ C₂ * (KH * Real.exp (-α * t) * ‖y 0 - y₀‖) := mul_le_mul_of_nonneg_left hdecHt hC₂.le
      _ ≤ C₂ * (KH * Real.exp (-α * t) * (C₁ * ‖x 0 - x₀‖)) := by gcongr
      _ = (C₂ * KH * C₁) * Real.exp (-α * t) * ‖x 0 - x₀‖ := by ring
      _ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖ := by gcongr; exact le_max_right _ _

end UniformPrescribedRateStability

/-! ### 3. General `C^1` Equilibrium Persistence and Prescribed-Rate Stability via IFT -/

section ImplicitPersistence

/-- If `A₀ + γ • id` is Hurwitz stable with `γ ≥ 0` on a finite-dimensional real normed space,
then `A₀` is invertible as a continuous linear map. -/
private lemma isInvertible_of_shifted_isHurwitzStable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A₀ : E →L[ℝ] E} {γ : ℝ} (hγ : 0 ≤ γ)
    (hB₀ : (A₀ + γ • ContinuousLinearMap.id ℝ E).IsHurwitzStable) :
    A₀.IsInvertible := by
  let b := Module.finBasis ℝ E
  let M : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    LinearMap.toMatrix b b (A₀ : E →ₗ[ℝ] E)
  have hMshift : (M + γ • (1 : Matrix _ _ ℝ)).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff]
    intro z hz
    have hcp : (M + γ • (1 : Matrix _ _ ℝ)).charpoly =
        (((A₀ + γ • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E)).charpoly := by
      rw [← LinearMap.charpoly_toMatrix _ b]
      congr 1
      ext i j
      simp [M, map_add, map_smul]
    rw [hcp] at hz
    exact (ContinuousLinearMap.isHurwitzStable_iff.mp hB₀) z hz
  have hM : M.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
    intro μ v hv hmul
    have hlt := (Matrix.isHurwitzStable_add_smul_one_iff M γ).mp hMshift μ v hv hmul
    linarith
  have hbij : Function.Bijective (A₀ : E →ₗ[ℝ] E) := by
    have hMbij : Function.Bijective M.mulVecLin := hM.mulVecLin_bijective
    have hconj : (A₀ : E →ₗ[ℝ] E) =
        b.equivFun.symm.toLinearMap.comp (M.mulVecLin.comp b.equivFun.toLinearMap) := by
      ext x
      simp [M, LinearMap.toMatrix_mulVec_repr]
    rw [hconj]
    exact b.equivFun.symm.bijective.comp (hMbij.comp b.equivFun.bijective)
  let e : E ≃L[ℝ] E := (LinearEquiv.ofBijective (A₀ : E →ₗ[ℝ] E) hbij).toContinuousLinearEquiv
  have he : (e : E →L[ℝ] E) = A₀ := by
    ext x
    rfl
  rw [← he]
  exact ContinuousLinearMap.isInvertible_equiv

/-- General `C^1` equilibrium persistence and prescribed-rate exponential stability: if
`F : P × E → E` is `C^1` at `(p₀, z₀)`, vanishes there, and its state Jacobian `A₀` satisfies
`(A₀ + γ • id).IsHurwitzStable` for `γ ≥ 0`, then there exists a locally unique `C^1` equilibrium
branch `zCn : P → E` through `(p₀, z₀)` with Lipschitz displacement bound
`‖zCn p - z₀‖ ≤ C * ‖p - p₀‖` and uniform local exponential decay rate `α > γ`. -/
theorem exists_persistent_eq_localExpDecay_gt
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : P × E → E} {p₀ : P} {z₀ : E} {A₀ : E →L[ℝ] E} {γ r : ℝ}
    (hγ : 0 ≤ γ) (hr : 0 < r)
    (hF : ContDiffAt ℝ 1 F (p₀, z₀))
    (hF0 : F (p₀, z₀) = 0)
    (hA₀ : HasFDerivAt (fun z ↦ F (p₀, z)) A₀ z₀)
    (hB₀ : (A₀ + γ • ContinuousLinearMap.id ℝ E).IsHurwitzStable) :
    ∃ (zCn : P → E) (K α C : ℝ) (U : Set P),
      1 ≤ K ∧ γ < α ∧ 0 ≤ C ∧ U ∈ 𝓝 p₀ ∧
      zCn p₀ = z₀ ∧ ContDiffAt ℝ 1 zCn p₀ ∧
      (∀ᶠ q in 𝓝 (p₀, z₀), F q = 0 ↔ zCn q.1 = q.2) ∧
      ∀ p ∈ U,
        F (p, zCn p) = 0 ∧
        ‖zCn p - z₀‖ < r ∧
        ‖zCn p - z₀‖ ≤ C * ‖p - p₀‖ ∧
        ∃ δ ∈ Set.Ioo (0 : ℝ) r,
          ∀ z : ℝ → E, ContinuousOn z (Set.Ici 0) →
            (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt z (F (p, z t)) (Set.Ici 0) t) →
            ‖z 0 - zCn p‖ < δ →
            ∀ t ≥ (0 : ℝ), ‖z t - zCn p‖ < r ∧
              ‖z t - zCn p‖ ≤ K * Real.exp (-α * t) * ‖z 0 - zCn p‖ := by
  have hFdiff0 : DifferentiableAt ℝ F (p₀, z₀) := hF.differentiableAt one_ne_zero
  have hD2_eq : fderiv ℝ F (p₀, z₀) ∘L ContinuousLinearMap.inr ℝ P E = A₀ := by
    have hcomp : HasFDerivAt (fun z ↦ F (p₀, z))
        (fderiv ℝ F (p₀, z₀) ∘L ContinuousLinearMap.inr ℝ P E) z₀ := by
      have hinr : HasFDerivAt (fun z : E ↦ (p₀, z)) (ContinuousLinearMap.inr ℝ P E) z₀ := by
        simpa [ContinuousLinearMap.inr] using (hasFDerivAt_const p₀ z₀).prodMk (hasFDerivAt_id z₀)
      exact hFdiff0.hasFDerivAt.comp z₀ hinr
    exact hcomp.unique hA₀
  have hinv : (fderiv ℝ F (p₀, z₀) ∘L ContinuousLinearMap.inr ℝ P E).IsInvertible := by
    rw [hD2_eq]
    exact isInvertible_of_shifted_isHurwitzStable hγ hB₀
  let zCn : P → E := hF.implicitFunction one_ne_zero hinv
  have hzCn0 : zCn p₀ = z₀ := hF.implicitFunction_apply_self one_ne_zero hinv
  have hzCnC1 : ContDiffAt ℝ 1 zCn p₀ := hF.contDiffAt_implicitFunction one_ne_zero hinv
  have hzCnStrict := hF.hasStrictFDerivAt_implicitFunction one_ne_zero hinv
  have hzCn_cont : ContinuousAt zCn p₀ := hzCnStrict.continuousAt
  have hzCn_eq : ∀ᶠ p in 𝓝 p₀, F (p, zCn p) = 0 := by
    filter_upwards [hF.eventually_apply_implicitFunction one_ne_zero hinv] with p hp
    rwa [hF0] at hp
  have hzCn_uniq : ∀ᶠ q in 𝓝 (p₀, z₀), F q = 0 ↔ zCn q.1 = q.2 := by
    filter_upwards [hF.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv] with q hq
    rwa [hF0] at hq
  let L := -(fderiv ℝ F (p₀, z₀) ∘L ContinuousLinearMap.inr ℝ P E).inverse ∘L
    (fderiv ℝ F (p₀, z₀) ∘L ContinuousLinearMap.inl ℝ P E)
  let C : ℝ := 1 + ‖L‖
  have hC : 0 ≤ C := by positivity
  have hzCn_lip : ∀ᶠ p in 𝓝 p₀, ‖zCn p - z₀‖ ≤ C * ‖p - p₀‖ := by
    filter_upwards [Asymptotics.isLittleO_iff.mp hzCnStrict.hasFDerivAt.isLittleO one_pos] with p hp
    change ‖zCn p - zCn p₀ - L (p - p₀)‖ ≤ 1 * ‖p - p₀‖ at hp
    rw [hzCn0] at hp
    have hsplit : zCn p - z₀ = (zCn p - z₀ - L (p - p₀)) + L (p - p₀) := by abel
    calc ‖zCn p - z₀‖
        = ‖(zCn p - z₀ - L (p - p₀)) + L (p - p₀)‖ := congrArg norm hsplit
      _ ≤ ‖zCn p - z₀ - L (p - p₀)‖ + ‖L (p - p₀)‖ := norm_add_le _ _
      _ ≤ 1 * ‖p - p₀‖ + ‖L‖ * ‖p - p₀‖ := add_le_add hp (ContinuousLinearMap.le_opNorm L _)
      _ = C * ‖p - p₀‖ := by dsimp only [C]; ring
  have hzCn_ball : ∀ᶠ p in 𝓝 p₀, ‖zCn p - z₀‖ < r := by
    have htend : Tendsto (fun p ↦ ‖zCn p - z₀‖) (𝓝 p₀) (𝓝 0) := by
      have h1 : ContinuousAt (fun p ↦ ‖zCn p - z₀‖) p₀ :=
        (hzCn_cont.sub (continuousAt_const (y := z₀))).norm
      simpa [ContinuousAt, hzCn0] using h1
    exact htend.eventually (gt_mem_nhds hr)
  obtain ⟨η, hη, K, hK, α, hα, hdecay⟩ :=
    exists_uniform_localExpDecay_gt_of_shifted_isHurwitzStable hγ hr hB₀
  let J : P × E → (E →L[ℝ] E) := fun q ↦ fderiv ℝ F q ∘L ContinuousLinearMap.inr ℝ P E
  have hpair_cont : ContinuousAt (fun p : P ↦ (p, zCn p)) p₀ :=
    continuousAt_id.prodMk hzCn_cont
  have hpair0 : (p₀, zCn p₀) = (p₀, z₀) := by simp [hzCn0]
  have hF_ev_diff : ∀ᶠ q in 𝓝 (p₀, z₀), DifferentiableAt ℝ F q := by
    filter_upwards [hF.eventually (by simp)] with q hq
    exact hq.differentiableAt one_ne_zero
  have hdiff_ev : ∀ᶠ p in 𝓝 p₀, DifferentiableAt ℝ F (p, zCn p) :=
    hpair_cont.eventually (by change ∀ᶠ y in 𝓝 (p₀, zCn p₀), _; rwa [hpair0])
  have hJ_cont : ContinuousAt J (p₀, z₀) := by
    have hfderiv_cont : ContinuousAt (fderiv ℝ F) (p₀, z₀) :=
      hF.continuousAt_fderiv one_ne_zero
    exact hfderiv_cont.clm_comp continuousAt_const
  have hJ_ev : ∀ᶠ p in 𝓝 p₀, ‖J (p, zCn p) - A₀‖ < η := by
    have htend : Tendsto (fun p ↦ ‖J (p, zCn p) - A₀‖) (𝓝 p₀) (𝓝 0) := by
      have hJ_cont' : ContinuousAt J (p₀, zCn p₀) := by rwa [hpair0]
      have hcomp : ContinuousAt (fun p ↦ J (p, zCn p)) p₀ :=
        ContinuousAt.comp (g := J) (f := fun p ↦ (p, zCn p)) hJ_cont' hpair_cont
      have h1 : ContinuousAt (fun p ↦ ‖J (p, zCn p) - A₀‖) p₀ :=
        (hcomp.sub (continuousAt_const (y := A₀))).norm
      simpa [ContinuousAt, J, hpair0, hD2_eq] using h1
    exact htend.eventually (gt_mem_nhds hη)
  have hU_ev : ∀ᶠ p in 𝓝 p₀,
      F (p, zCn p) = 0 ∧ ‖zCn p - z₀‖ < r ∧ ‖zCn p - z₀‖ ≤ C * ‖p - p₀‖ ∧
        DifferentiableAt ℝ F (p, zCn p) ∧ ‖J (p, zCn p) - A₀‖ < η :=
    hzCn_eq.and (hzCn_ball.and (hzCn_lip.and (hdiff_ev.and hJ_ev)))
  refine ⟨zCn, K, α, C, {p | F (p, zCn p) = 0 ∧ ‖zCn p - z₀‖ < r ∧
    ‖zCn p - z₀‖ ≤ C * ‖p - p₀‖ ∧ DifferentiableAt ℝ F (p, zCn p) ∧
    ‖J (p, zCn p) - A₀‖ < η}, hK, hα, hC, hU_ev, hzCn0, hzCnC1, hzCn_uniq, ?_⟩
  rintro p ⟨hp0, hpball, hplip, hpdiff, hpJ⟩
  refine ⟨hp0, hpball, hplip, ?_⟩
  have hslice : HasFDerivAt (fun z ↦ F (p, z)) (J (p, zCn p)) (zCn p) := by
    have hinr : HasFDerivAt (fun z : E ↦ (p, z)) (ContinuousLinearMap.inr ℝ P E) (zCn p) := by
      simpa [ContinuousLinearMap.inr] using (hasFDerivAt_const p (zCn p)).prodMk (hasFDerivAt_id _)
    exact hpdiff.hasFDerivAt.comp (zCn p) hinr
  exact hdecay (fun z ↦ F (p, z)) (zCn p) (J (p, zCn p)) hp0 hslice hpJ

end ImplicitPersistence

/-! ### 4. Headline Nonlinear Stabilization and Persistence Corollaries -/

section NonlinearCorollaries

/-- Canonical continuous linear equivalence between `(n_x → ℝ) × (n_u → ℝ)` and `n_x ⊕ n_u → ℝ`. -/
private noncomputable def prodSumEquiv (n_x n_u : Type*) [Fintype n_x] [Fintype n_u] :
    ((n_x → ℝ) × (n_u → ℝ)) ≃L[ℝ] (n_x ⊕ n_u → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ Sum.elim z.1 z.2
      invFun := fun v ↦ (fun i ↦ v (Sum.inl i), fun j ↦ v (Sum.inr j))
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun v ↦ by
        ext i
        cases i <;> rfl
      map_add' := fun _ _ ↦ by
        ext i
        cases i <;> rfl
      map_smul' := fun _ _ ↦ by
        ext i
        cases i <;> rfl }

/-- Shifting a matrix-conjugated continuous linear operator preserves Hurwitz stability. -/
private lemma isHurwitzStable_conj_add_smul_id
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] [DecidableEq ι]
    (e : E ≃L[ℝ] (ι → ℝ)) {M : Matrix ι ι ℝ} {γ : ℝ}
    (hM : (M + γ • (1 : Matrix ι ι ℝ)).IsHurwitzStable) :
    ((e.symm : (ι → ℝ) →L[ℝ] E).comp
        (M.mulVecLin.toContinuousLinearMap.comp (e : E →L[ℝ] (ι → ℝ))) +
      γ • ContinuousLinearMap.id ℝ E).IsHurwitzStable := by
  have heq :
      ((e.symm : (ι → ℝ) →L[ℝ] E).comp
          (M.mulVecLin.toContinuousLinearMap.comp (e : E →L[ℝ] (ι → ℝ))) +
        γ • ContinuousLinearMap.id ℝ E) =
      (e.symm : (ι → ℝ) →L[ℝ] E).comp
        ((M + γ • (1 : Matrix ι ι ℝ)).mulVecLin.toContinuousLinearMap.comp
          (e : E →L[ℝ] (ι → ℝ))) := by
    ext x
    simp [map_add, map_smul]
  rw [heq]
  exact (ContinuousLinearMap.isHurwitzStable_conj_iff e.symm _).mpr
    ((Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff _).mpr hM)

/-- Existence of stabilizing gains for zero-in-equilibrium (ZIE) feedback control: for any
prescribed decay rate `γ > 0` and ball radius `r > 0`, if the matrix pair `(R_μ, fx * R_u)` is
regular at a `C^1` equilibrium `(xEq, μEq, 0)` of `f`, then there exist gains `a`, `kStX`, `kStμ`
and a persistent `C^1` family of non-invasive closed-loop equilibria `zCn` near `(xEq, μEq)`
attracting nearby trajectories at exponential rate `α > γ`. -/
theorem cor_zie_stabilizing_gains {n : ℕ}
    {f : (Fin n → ℝ) × ℝ × ℝ → (Fin n → ℝ)}
    {Df : ((Fin n → ℝ) × ℝ × ℝ) →L[ℝ] (Fin n → ℝ)}
    {fx : Matrix (Fin n) (Fin n) ℝ} {fμ fu : Fin n → ℝ}
    {xEq : Fin n → ℝ} {μEq γ r : ℝ}
    (hγ : 0 < γ) (hr : 0 < r)
    (hfC1 : ContDiffAt ℝ 1 f (xEq, μEq, 0))
    (hf0 : f (xEq, μEq, 0) = 0)
    (hfderiv : HasFDerivAt f Df (xEq, μEq, 0))
    (hDf : ∀ dx dμ du, Df (dx, dμ, du) = fx *ᵥ dx + dμ • fμ + du • fu)
    (hreg : IsRegularMatrixPair (controllabilitySquareMatrix fx fμ)
      (fx * controllabilitySquareMatrix fx fu)) :
    ∃ (a : ℝ) (kStX : Fin n → ℝ) (kStμ : ℝ)
      (zCn : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ))
      (K : ℝ) (α : ℝ) (U : Set ((Fin n → ℝ) × ℝ)),
      1 ≤ K ∧ γ < α ∧ U ∈ 𝓝 (xEq, μEq) ∧
      zCn (xEq, μEq) = (xEq, μEq) ∧
      ContDiffAt ℝ 1 zCn (xEq, μEq) ∧
      ∀ zRef ∈ U,
        zieClosedLoopField f a kStX kStμ zRef (zCn zRef) = 0 ∧
        f ((zCn zRef).1, (zCn zRef).2, 0) = 0 ∧
        ‖zCn zRef - (xEq, μEq)‖ < r ∧
        ∃ δ ∈ Set.Ioo (0 : ℝ) r,
          ∀ z : ℝ → (Fin n → ℝ) × ℝ, ContinuousOn z (Set.Ici 0) →
            (∀ t ∈ Set.Ici (0 : ℝ),
              HasDerivWithinAt z (zieClosedLoopField f a kStX kStμ zRef (z t)) (Set.Ici 0) t) →
            ‖z 0 - zCn zRef‖ < δ →
            ∀ t ≥ (0 : ℝ), ‖z t - zCn zRef‖ < r ∧
              ‖z t - zCn zRef‖ ≤ K * Real.exp (-α * t) * ‖z 0 - zCn zRef‖ := by
  obtain ⟨a, kStX, kStμ, hHurw⟩ :=
    (exists_zie_gains_shifted_isHurwitzStable_iff fx fμ fu).mpr hreg γ hγ
  let Kmat : Matrix (Fin 1) (Fin n ⊕ Fin 1) ℝ :=
    Matrix.replicateRow (Fin 1) (Sum.elim (-kStX) (fun _ ↦ -kStμ))
  let M : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := zieA fx fμ + zieB fu a * Kmat
  let e := stateParamEquiv (Fin n)
  let A₀ : ((Fin n → ℝ) × ℝ) →L[ℝ] ((Fin n → ℝ) × ℝ) :=
    (e.symm : (Fin n ⊕ Fin 1 → ℝ) →L[ℝ] ((Fin n → ℝ) × ℝ)).comp
      (M.mulVecLin.toContinuousLinearMap.comp (e : ((Fin n → ℝ) × ℝ) →L[ℝ] (Fin n ⊕ Fin 1 → ℝ)))
  let F : ((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) :=
    fun p ↦ zieClosedLoopField f a kStX kStμ p.1 p.2
  have hF0 : F ((xEq, μEq), (xEq, μEq)) = 0 := by
    simp [F, zieClosedLoopField_apply, hf0]
  let fbLin : (((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ)) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p ↦ zieFeedback kStX kStμ p.1.1 p.1.2 p.2.1 p.2.2
        map_add' := fun p q ↦ by
          simp only [zieFeedback_apply, Prod.fst_add, Prod.snd_add, add_sub_add_comm,
            dotProduct_add]
          ring
        map_smul' := fun c p ↦ by
          simp only [zieFeedback_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
            smul_eq_mul, ← smul_sub, dotProduct_smul]
          ring }
  let argLin : (((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ)) →L[ℝ] ((Fin n → ℝ) × ℝ × ℝ) :=
    ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ ((Fin n → ℝ) × ℝ) ((Fin n → ℝ) × ℝ))).prod
      (((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp
        (ContinuousLinearMap.snd ℝ ((Fin n → ℝ) × ℝ) ((Fin n → ℝ) × ℝ))).prod (a • fbLin))
  have hFeq : F = fun p ↦ (f (argLin p), fbLin p) := by
    funext ⟨⟨xRef, μRef⟩, ⟨x, μ⟩⟩
    simp [F, zieClosedLoopField_apply, argLin, fbLin]
  have hFC1 : ContDiffAt ℝ 1 F ((xEq, μEq), (xEq, μEq)) := by
    have harg0 : argLin ((xEq, μEq), (xEq, μEq)) = (xEq, μEq, 0) := by
      ext i
      · rfl
      · rfl
      · simp [argLin, fbLin]
    have h1 : ContDiffAt ℝ 1 (f ∘ argLin) ((xEq, μEq), (xEq, μEq)) :=
      (harg0 ▸ hfC1).comp _ argLin.contDiff.contDiffAt
    rw [hFeq]
    exact h1.prodMk fbLin.contDiff.contDiffAt
  have hA₀ : HasFDerivAt (fun z ↦ F ((xEq, μEq), z)) A₀ (xEq, μEq) := by
    let hinr := ContinuousLinearMap.inr ℝ ((Fin n → ℝ) × ℝ) ((Fin n → ℝ) × ℝ)
    let Lfb : ((Fin n → ℝ) × ℝ) →L[ℝ] ℝ := fbLin.comp hinr
    let Larg : ((Fin n → ℝ) × ℝ) →L[ℝ] ((Fin n → ℝ) × ℝ × ℝ) := argLin.comp hinr
    have harg_deriv : HasFDerivAt (fun z ↦ argLin ((xEq, μEq), z)) Larg (xEq, μEq) := by
      have h1 : HasFDerivAt (fun z : (Fin n → ℝ) × ℝ ↦ ((xEq, μEq), z)) hinr (xEq, μEq) := by
        simpa [hinr, ContinuousLinearMap.inr] using
          (hasFDerivAt_const (xEq, μEq) (xEq, μEq)).prodMk (hasFDerivAt_id _)
      exact argLin.hasFDerivAt.comp (xEq, μEq) h1
    have hfb_deriv : HasFDerivAt (fun z ↦ fbLin ((xEq, μEq), z)) Lfb (xEq, μEq) := by
      have h1 : HasFDerivAt (fun z : (Fin n → ℝ) × ℝ ↦ ((xEq, μEq), z)) hinr (xEq, μEq) := by
        simpa [hinr, ContinuousLinearMap.inr] using
          (hasFDerivAt_const (xEq, μEq) (xEq, μEq)).prodMk (hasFDerivAt_id _)
      exact fbLin.hasFDerivAt.comp (xEq, μEq) h1
    have harg0 : argLin ((xEq, μEq), (xEq, μEq)) = (xEq, μEq, 0) := by
      ext i
      · rfl
      · rfl
      · simp [argLin, fbLin]
    have hf_comp : HasFDerivAt (fun z ↦ f (argLin ((xEq, μEq), z))) (Df.comp Larg) (xEq, μEq) :=
      (harg0 ▸ hfderiv).comp (xEq, μEq) harg_deriv
    have hF_deriv :
        HasFDerivAt (fun z ↦ F ((xEq, μEq), z)) ((Df.comp Larg).prod Lfb) (xEq, μEq) := by
      rw [hFeq]
      exact hf_comp.prodMk hfb_deriv
    have hAeq : (Df.comp Larg).prod Lfb = A₀ := by
      refine ContinuousLinearMap.ext fun ⟨dx, dμ⟩ ↦ ?_
      have hfb_val : Lfb (dx, dμ) = (-kStX) ⬝ᵥ dx + (-kStμ) * dμ := by
        simp [Lfb, fbLin, hinr, zieFeedback_apply]
      have hK_val : Kmat *ᵥ e (dx, dμ) = fun _ ↦ Lfb (dx, dμ) := by
        ext j
        rw [Fin.eq_zero j, hfb_val]
        simp [Kmat, e, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      have hMvec : M *ᵥ e (dx, dμ) =
          zieA fx fμ *ᵥ e (dx, dμ) + zieB fu a *ᵥ (fun _ ↦ Lfb (dx, dμ)) := by
        dsimp only [M]
        rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hK_val]
      refine Prod.ext (funext fun i ↦ ?_) ?_
      · have hval := congr_fun (hDf dx dμ (a * Lfb (dx, dμ))) i
        have hLhs : (((Df.comp Larg).prod Lfb) (dx, dμ)).1 i =
            (Df (dx, dμ, a * Lfb (dx, dμ))) i := by
          simp [Larg, argLin, Lfb, hinr]
        have hRhs : (A₀ (dx, dμ)).1 i = (M *ᵥ e (dx, dμ)) (Sum.inl i) := by
          simp [A₀, e]
        rw [hLhs, hRhs, hval, hMvec]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, zieA_inl_inl, zieA_inl_inr, zieB_inl, Fin.sum_univ_one,
          e, stateParamEquiv_apply_inl, stateParamEquiv_apply_inr]
        ring
      · have hLhs : (((Df.comp Larg).prod Lfb) (dx, dμ)).2 = Lfb (dx, dμ) := rfl
        have hRhs : (A₀ (dx, dμ)).2 = (M *ᵥ e (dx, dμ)) (Sum.inr 0) := by
          simp [A₀, e]
        rw [hLhs, hRhs, hMvec]
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          zieA_inr_inl, zieA_inr_inr, zieB_inr, Fin.sum_univ_one, zero_mul,
          Finset.sum_const_zero, zero_add, one_mul]
    rwa [hAeq] at hF_deriv
  have hB₀ : (A₀ + γ • ContinuousLinearMap.id ℝ ((Fin n → ℝ) × ℝ)).IsHurwitzStable :=
    isHurwitzStable_conj_add_smul_id e hHurw
  obtain ⟨zCn, K, α, _, U, hK, hα, _, hU, hz0, hzC1, _, hprop⟩ :=
    exists_persistent_eq_localExpDecay_gt hγ.le hr hFC1 hF0 hA₀ hB₀
  refine ⟨a, kStX, kStμ, zCn, K, α, U, hK, hα, hU, hz0, hzC1, fun zRef hzRef ↦ ?_⟩
  obtain ⟨hFz, hball, _, hdec⟩ := hprop zRef hzRef
  exact ⟨hFz, eq_zero_of_zieClosedLoopField_eq_zero hFz, hball, hdec⟩

/-- Nonlinear stabilization for washout-filter feedback control: if `(fx, fu)` is controllable and
`fx` is nonsingular at a `C^1` equilibrium `(xEq, μEq, 0)`, then for every `γ > 0` and `r > 0`
there exist washout gains `(kSt, kWo)` and a persistent `C^1` family of non-invasive equilibria
near `(xEq, 0)` with uniform local exponential decay rate `α > γ`. -/
theorem washout_stabilizing_gains {n_x n_u : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u]
    {f : (n_x → ℝ) × ℝ × (n_u → ℝ) → (n_x → ℝ)}
    {Df : ((n_x → ℝ) × ℝ × (n_u → ℝ)) →L[ℝ] (n_x → ℝ)}
    {fx : Matrix n_x n_x ℝ} {fu : Matrix n_x n_u ℝ}
    {xEq : n_x → ℝ} {μEq γ r : ℝ}
    (hγ : 0 < γ) (hr : 0 < r)
    (hfC1 : ContDiffAt ℝ 1 f (xEq, μEq, 0))
    (hf0 : f (xEq, μEq, 0) = 0)
    (hfderiv : HasFDerivAt f Df (xEq, μEq, 0))
    (hDf : ∀ dx du, Df (dx, 0, du) = fx *ᵥ dx + fu *ᵥ du)
    (hctrl : fx.IsControllable fu) (hdet : fx.det ≠ 0) :
    ∃ (kSt : Matrix n_u n_x ℝ) (kWo : Matrix n_u n_u ℝ)
      (zCn : ((n_x → ℝ) × (n_u → ℝ)) → ((n_x → ℝ) × (n_u → ℝ)))
      (K : ℝ) (α : ℝ) (U : Set ((n_x → ℝ) × (n_u → ℝ))),
      1 ≤ K ∧ γ < α ∧ U ∈ 𝓝 (xEq, (0 : n_u → ℝ)) ∧
      zCn (xEq, 0) = (xEq, 0) ∧
      ContDiffAt ℝ 1 zCn (xEq, 0) ∧
      ∀ zRef ∈ U,
        washoutClosedLoopField (fun x μ u ↦ f (x, μ, u)) μEq kSt kWo zRef.1 zRef.2 (zCn zRef) = 0 ∧
        f ((zCn zRef).1, μEq, 0) = 0 ∧
        ‖zCn zRef - (xEq, (0 : n_u → ℝ))‖ < r ∧
        ∃ δ ∈ Set.Ioo (0 : ℝ) r,
          ∀ z : ℝ → (n_x → ℝ) × (n_u → ℝ), ContinuousOn z (Set.Ici 0) →
            (∀ t ∈ Set.Ici (0 : ℝ),
              HasDerivWithinAt z
                (washoutClosedLoopField (fun x μ u ↦ f (x, μ, u)) μEq kSt kWo
                  zRef.1 zRef.2 (z t))
                (Set.Ici 0) t) →
            ‖z 0 - zCn zRef‖ < δ →
            ∀ t ≥ (0 : ℝ), ‖z t - zCn zRef‖ < r ∧
              ‖z t - zCn zRef‖ ≤ K * Real.exp (-α * t) * ‖z 0 - zCn zRef‖ := by
  classical
  obtain ⟨kSt, kWo, hHurw⟩ :=
    (exists_washout_gains_shifted_isHurwitzStable_iff fx fu).mpr ⟨hctrl, hdet⟩ γ hγ
  let M : Matrix (n_x ⊕ n_u) (n_x ⊕ n_u) ℝ :=
    washoutA fx n_u + washoutB fu * Matrix.fromCols kSt kWo
  let e := prodSumEquiv n_x n_u
  let A₀ : ((n_x → ℝ) × (n_u → ℝ)) →L[ℝ] ((n_x → ℝ) × (n_u → ℝ)) :=
    (e.symm : (n_x ⊕ n_u → ℝ) →L[ℝ] ((n_x → ℝ) × (n_u → ℝ))).comp
      (M.mulVecLin.toContinuousLinearMap.comp
        (e : ((n_x → ℝ) × (n_u → ℝ)) →L[ℝ] (n_x ⊕ n_u → ℝ)))
  let F : ((n_x → ℝ) × (n_u → ℝ)) × ((n_x → ℝ) × (n_u → ℝ)) → ((n_x → ℝ) × (n_u → ℝ)) :=
    fun p ↦ washoutClosedLoopField (fun x μ u ↦ f (x, μ, u)) μEq kSt kWo p.1.1 p.1.2 p.2
  have hF0 : F ((xEq, 0), (xEq, 0)) = 0 := by
    simp [F, washoutClosedLoopField_apply, hf0]
  let fbLin : (((n_x → ℝ) × (n_u → ℝ)) × ((n_x → ℝ) × (n_u → ℝ))) →L[ℝ] (n_u → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p ↦ washoutFeedback kSt kWo p.1.1 p.1.2 p.2.1 p.2.2
        map_add' := fun p q ↦ by
          simp only [washoutFeedback_apply, Prod.fst_add, Prod.snd_add, add_sub_add_comm,
            Matrix.mulVec_add]
          abel
        map_smul' := fun c p ↦ by
          simp only [washoutFeedback_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
            ← smul_sub, Matrix.mulVec_smul, smul_add] }
  let argFun : ((n_x → ℝ) × (n_u → ℝ)) × ((n_x → ℝ) × (n_u → ℝ)) →
      ((n_x → ℝ) × ℝ × (n_u → ℝ)) :=
    fun p ↦ (p.2.1, μEq, fbLin p)
  have hFeq : F = fun p ↦ (f (argFun p), fbLin p) := by
    funext ⟨⟨xRef, wRef⟩, ⟨x, w⟩⟩
    simp [F, washoutClosedLoopField_apply, argFun, fbLin]
  have hFC1 : ContDiffAt ℝ 1 F ((xEq, 0), (xEq, 0)) := by
    have hargC1 : ContDiffAt ℝ 1 argFun ((xEq, 0), (xEq, 0)) :=
      (contDiffAt_fst.comp _ contDiffAt_snd).prodMk
        (contDiffAt_const.prodMk fbLin.contDiff.contDiffAt)
    have harg0 : argFun ((xEq, 0), (xEq, 0)) = (xEq, μEq, 0) := by
      simp [argFun, fbLin]
    rw [hFeq]
    exact ((harg0 ▸ hfC1).comp _ hargC1).prodMk fbLin.contDiff.contDiffAt
  have hA₀ : HasFDerivAt (fun z ↦ F ((xEq, 0), z)) A₀ (xEq, 0) := by
    let hinr := ContinuousLinearMap.inr ℝ ((n_x → ℝ) × (n_u → ℝ)) ((n_x → ℝ) × (n_u → ℝ))
    let Lfb : ((n_x → ℝ) × (n_u → ℝ)) →L[ℝ] (n_u → ℝ) := fbLin.comp hinr
    let Larg : ((n_x → ℝ) × (n_u → ℝ)) →L[ℝ] ((n_x → ℝ) × ℝ × (n_u → ℝ)) :=
      (ContinuousLinearMap.fst ℝ (n_x → ℝ) (n_u → ℝ)).prod ((0 : _ →L[ℝ] ℝ).prod Lfb)
    have hfb_deriv : HasFDerivAt (fun z ↦ fbLin ((xEq, 0), z)) Lfb (xEq, 0) := by
      have h1 : HasFDerivAt (fun z : (n_x → ℝ) × (n_u → ℝ) ↦ ((xEq, 0), z)) hinr (xEq, 0) := by
        simpa [hinr, ContinuousLinearMap.inr] using
          (hasFDerivAt_const (xEq, (0 : n_u → ℝ)) (xEq, (0 : n_u → ℝ))).prodMk (hasFDerivAt_id _)
      exact fbLin.hasFDerivAt.comp (xEq, 0) h1
    have harg_deriv : HasFDerivAt (fun z ↦ argFun ((xEq, 0), z)) Larg (xEq, 0) :=
      (ContinuousLinearMap.fst ℝ (n_x → ℝ) (n_u → ℝ)).hasFDerivAt.prodMk
        ((hasFDerivAt_const μEq _).prodMk hfb_deriv)
    have harg0 : argFun ((xEq, 0), (xEq, 0)) = (xEq, μEq, 0) := by
      simp [argFun, fbLin]
    have hF_deriv : HasFDerivAt (fun z ↦ F ((xEq, 0), z)) ((Df.comp Larg).prod Lfb) (xEq, 0) := by
      rw [hFeq]
      exact ((harg0 ▸ hfderiv).comp (xEq, 0) harg_deriv).prodMk hfb_deriv
    have hAeq : (Df.comp Larg).prod Lfb = A₀ := by
      refine ContinuousLinearMap.ext fun ⟨dx, dxWo⟩ ↦ ?_
      have hfb_val : Lfb (dx, dxWo) = kSt *ᵥ dx + kWo *ᵥ dxWo := by
        simp [Lfb, fbLin, hinr, washoutFeedback_apply]
      have hK_val : Matrix.fromCols kSt kWo *ᵥ e (dx, dxWo) = Lfb (dx, dxWo) := by
        rw [hfb_val]
        ext i
        simp [e, prodSumEquiv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      have hMvec : M *ᵥ e (dx, dxWo) =
          washoutA fx n_u *ᵥ e (dx, dxWo) + washoutB fu *ᵥ Lfb (dx, dxWo) := by
        dsimp only [M]
        rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hK_val]
      refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
      · have hval := congr_fun (hDf dx (Lfb (dx, dxWo))) i
        have hLhs : (((Df.comp Larg).prod Lfb) (dx, dxWo)).1 i =
            (Df (dx, 0, Lfb (dx, dxWo))) i := by
          simp [Larg, Lfb]
        have hRhs : (A₀ (dx, dxWo)).1 i = (M *ᵥ e (dx, dxWo)) (Sum.inl i) := rfl
        rw [hLhs, hRhs, hval, hMvec]
        simp [e, prodSumEquiv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      · have hLhs : (((Df.comp Larg).prod Lfb) (dx, dxWo)).2 j = (Lfb (dx, dxWo)) j := rfl
        have hRhs : (A₀ (dx, dxWo)).2 j = (M *ᵥ e (dx, dxWo)) (Sum.inr j) := rfl
        rw [hLhs, hRhs, hMvec]
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    rwa [hAeq] at hF_deriv
  have hB₀ : (A₀ + γ • ContinuousLinearMap.id ℝ ((n_x → ℝ) × (n_u → ℝ))).IsHurwitzStable :=
    isHurwitzStable_conj_add_smul_id e hHurw
  obtain ⟨zCn, K, α, _, U, hK, hα, _, hU, hz0, hzC1, _, hprop⟩ :=
    exists_persistent_eq_localExpDecay_gt hγ.le hr hFC1 hF0 hA₀ hB₀
  refine ⟨kSt, kWo, zCn, K, α, U, hK, hα, hU, hz0, hzC1, fun zRef hzRef ↦ ?_⟩
  obtain ⟨hFz, hball, _, hdec⟩ := hprop zRef hzRef
  exact ⟨hFz, eq_zero_of_washoutClosedLoopField_eq_zero hFz, hball, hdec⟩

/-- Nonlinear stabilization for parameter-control feedback: if `(fx, fμ)` is controllable at a
`C^1` equilibrium `(xEq, μEq)` of `f`, then for every `γ > 0` and `r > 0` there exist gains
`(kStX, kStμ)` and a persistent `C^1` family of non-invasive equilibria near `(xEq, μEq)` with
uniform local exponential decay rate `α > γ`. -/
theorem paramControl_stabilizing_gains {n_x : Type*}
    [Fintype n_x] [DecidableEq n_x]
    {f : (n_x → ℝ) × ℝ → (n_x → ℝ)}
    {Df : ((n_x → ℝ) × ℝ) →L[ℝ] (n_x → ℝ)}
    {fx : Matrix n_x n_x ℝ} {fμ : n_x → ℝ}
    {xEq : n_x → ℝ} {μEq γ r : ℝ}
    (hγ : 0 < γ) (hr : 0 < r)
    (hfC1 : ContDiffAt ℝ 1 f (xEq, μEq))
    (hf0 : f (xEq, μEq) = 0)
    (hfderiv : HasFDerivAt f Df (xEq, μEq))
    (hDf : ∀ dx dμ, Df (dx, dμ) = fx *ᵥ dx + dμ • fμ)
    (hctrl : fx.IsControllable (Matrix.replicateCol (Fin 1) fμ)) :
    ∃ (kStX : n_x → ℝ) (kStμ : ℝ)
      (zCn : ((n_x → ℝ) × ℝ) → ((n_x → ℝ) × ℝ))
      (K : ℝ) (α : ℝ) (U : Set ((n_x → ℝ) × ℝ)),
      1 ≤ K ∧ γ < α ∧ U ∈ 𝓝 (xEq, μEq) ∧
      zCn (xEq, μEq) = (xEq, μEq) ∧
      ContDiffAt ℝ 1 zCn (xEq, μEq) ∧
      ∀ zRef ∈ U,
        paramControlClosedLoopField (fun x μ ↦ f (x, μ)) kStX kStμ zRef (zCn zRef) = 0 ∧
        f (zCn zRef) = 0 ∧
        ‖zCn zRef - (xEq, μEq)‖ < r ∧
        ∃ δ ∈ Set.Ioo (0 : ℝ) r,
          ∀ z : ℝ → (n_x → ℝ) × ℝ, ContinuousOn z (Set.Ici 0) →
            (∀ t ∈ Set.Ici (0 : ℝ),
              HasDerivWithinAt z
                (paramControlClosedLoopField (fun x μ ↦ f (x, μ)) kStX kStμ zRef (z t))
                (Set.Ici 0) t) →
            ‖z 0 - zCn zRef‖ < δ →
            ∀ t ≥ (0 : ℝ), ‖z t - zCn zRef‖ < r ∧
              ‖z t - zCn zRef‖ ≤ K * Real.exp (-α * t) * ‖z 0 - zCn zRef‖ := by
  obtain ⟨kStX, kStμ, hHurw⟩ :=
    (exists_paramControl_gains_shifted_isHurwitzStable_iff fx fμ).mpr hctrl γ hγ
  let Kmat : Matrix (Fin 1) (n_x ⊕ Fin 1) ℝ :=
    Matrix.replicateRow (Fin 1) (Sum.elim kStX (fun _ ↦ kStμ))
  let M : Matrix (n_x ⊕ Fin 1) (n_x ⊕ Fin 1) ℝ := paramControlA fx fμ + paramControlB n_x * Kmat
  let e := stateParamEquiv n_x
  let A₀ : ((n_x → ℝ) × ℝ) →L[ℝ] ((n_x → ℝ) × ℝ) :=
    (e.symm : (n_x ⊕ Fin 1 → ℝ) →L[ℝ] ((n_x → ℝ) × ℝ)).comp
      (M.mulVecLin.toContinuousLinearMap.comp (e : ((n_x → ℝ) × ℝ) →L[ℝ] (n_x ⊕ Fin 1 → ℝ)))
  let F : ((n_x → ℝ) × ℝ) × ((n_x → ℝ) × ℝ) → ((n_x → ℝ) × ℝ) :=
    fun p ↦ paramControlClosedLoopField (fun x μ ↦ f (x, μ)) kStX kStμ p.1 p.2
  have hF0 : F ((xEq, μEq), (xEq, μEq)) = 0 := by
    simp [F, paramControlClosedLoopField_apply, hf0]
  let fbLin : (((n_x → ℝ) × ℝ) × ((n_x → ℝ) × ℝ)) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p ↦ paramFeedback kStX kStμ p.1.1 p.1.2 p.2.1 p.2.2
        map_add' := fun p q ↦ by
          simp only [paramFeedback_apply, Prod.fst_add, Prod.snd_add, add_sub_add_comm,
            dotProduct_add]
          ring
        map_smul' := fun c p ↦ by
          simp only [paramFeedback_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
            smul_eq_mul, ← smul_sub, dotProduct_smul]
          ring }
  have hFeq : F = fun p ↦ (f p.2, fbLin p) := by
    funext ⟨⟨xRef, μRef⟩, ⟨x, μ⟩⟩
    simp [F, paramControlClosedLoopField_apply, fbLin]
  have hFC1 : ContDiffAt ℝ 1 F ((xEq, μEq), (xEq, μEq)) := by
    rw [hFeq]
    exact (hfC1.comp ((xEq, μEq), (xEq, μEq)) contDiffAt_snd).prodMk fbLin.contDiff.contDiffAt
  have hA₀ : HasFDerivAt (fun z ↦ F ((xEq, μEq), z)) A₀ (xEq, μEq) := by
    let hinr := ContinuousLinearMap.inr ℝ ((n_x → ℝ) × ℝ) ((n_x → ℝ) × ℝ)
    let Lfb : ((n_x → ℝ) × ℝ) →L[ℝ] ℝ := fbLin.comp hinr
    have hfb_deriv : HasFDerivAt (fun z ↦ fbLin ((xEq, μEq), z)) Lfb (xEq, μEq) := by
      have h1 : HasFDerivAt (fun z : (n_x → ℝ) × ℝ ↦ ((xEq, μEq), z)) hinr (xEq, μEq) := by
        simpa [hinr, ContinuousLinearMap.inr] using
          (hasFDerivAt_const (xEq, μEq) (xEq, μEq)).prodMk (hasFDerivAt_id _)
      exact fbLin.hasFDerivAt.comp (xEq, μEq) h1
    have hF_deriv : HasFDerivAt (fun z ↦ F ((xEq, μEq), z)) (Df.prod Lfb) (xEq, μEq) := by
      rw [hFeq]
      exact hfderiv.prodMk hfb_deriv
    have hAeq : Df.prod Lfb = A₀ := by
      refine ContinuousLinearMap.ext fun ⟨dx, dμ⟩ ↦ ?_
      have hfb_val : Lfb (dx, dμ) = kStX ⬝ᵥ dx + kStμ * dμ := by
        simp [Lfb, fbLin, hinr, paramFeedback_apply]
      have hK_val : Kmat *ᵥ e (dx, dμ) = fun _ ↦ Lfb (dx, dμ) := by
        ext j
        rw [Fin.eq_zero j, hfb_val]
        simp [Kmat, e, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      have hMvec : M *ᵥ e (dx, dμ) =
          paramControlA fx fμ *ᵥ e (dx, dμ) + paramControlB n_x *ᵥ (fun _ ↦ Lfb (dx, dμ)) := by
        dsimp only [M]
        rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hK_val]
      refine Prod.ext (funext fun i ↦ ?_) ?_
      · have hval := congr_fun (hDf dx dμ) i
        have hLhs : ((Df.prod Lfb) (dx, dμ)).1 i = (Df (dx, dμ)) i := rfl
        have hRhs : (A₀ (dx, dμ)).1 i = (M *ᵥ e (dx, dμ)) (Sum.inl i) := by
          simp [A₀, e]
        rw [hLhs, hRhs, hval, hMvec]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          Fintype.sum_sum_type, paramControlA_inl_inl, paramControlA_inl_inr, paramControlB_inl,
          Fin.sum_univ_one, e, stateParamEquiv_apply_inl, stateParamEquiv_apply_inr, zero_mul,
          add_zero]
        ring
      · have hLhs : ((Df.prod Lfb) (dx, dμ)).2 = Lfb (dx, dμ) := rfl
        have hRhs : (A₀ (dx, dμ)).2 = (M *ᵥ e (dx, dμ)) (Sum.inr 0) := by
          simp [A₀, e]
        rw [hLhs, hRhs, hMvec]
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          paramControlA_inr_inl, paramControlA_inr_inr, paramControlB_inr, Fin.sum_univ_one,
          zero_mul, Finset.sum_const_zero, zero_add, one_mul]
    rwa [hAeq] at hF_deriv
  have hB₀ : (A₀ + γ • ContinuousLinearMap.id ℝ ((n_x → ℝ) × ℝ)).IsHurwitzStable :=
    isHurwitzStable_conj_add_smul_id e hHurw
  obtain ⟨zCn, K, α, _, U, hK, hα, _, hU, hz0, hzC1, _, hprop⟩ :=
    exists_persistent_eq_localExpDecay_gt hγ.le hr hFC1 hF0 hA₀ hB₀
  refine ⟨kStX, kStμ, zCn, K, α, U, hK, hα, hU, hz0, hzC1, fun zRef hzRef ↦ ?_⟩
  obtain ⟨hFz, hball, _, hdec⟩ := hprop zRef hzRef
  exact ⟨hFz, eq_zero_of_paramControlClosedLoopField_eq_zero hFz, hball, hdec⟩

/-- Classical linear state-feedback persistence, `O(xRef - xEq)` displacement bound, and
fixed-point non-invasiveness characterization: for `u = kCn *ᵥ (x - xRef)` with `fx + fu * kCn`
Hurwitz stable at a `C^1` equilibrium `(xEq, μEq, 0)`, there exists a locally unique `C^1`
controlled-equilibrium map `xCn` satisfying `‖xCn xRef - xEq‖ ≤ C * ‖xRef - xEq‖`, uniform local
exponential stability, and `xCn xRef = xRef ↔ f (xRef, μEq, 0) = 0` on a neighborhood of `xEq`. -/
theorem stateFeedback_invasive_persistence_and_fixedPoint {n_x n_u : Type*}
    [Fintype n_x] [DecidableEq n_x] [Fintype n_u]
    {f : (n_x → ℝ) × ℝ × (n_u → ℝ) → (n_x → ℝ)}
    {Df : ((n_x → ℝ) × ℝ × (n_u → ℝ)) →L[ℝ] (n_x → ℝ)}
    {fx : Matrix n_x n_x ℝ} {fu : Matrix n_x n_u ℝ} {kCn : Matrix n_u n_x ℝ}
    {xEq : n_x → ℝ} {μEq r : ℝ}
    (hr : 0 < r)
    (hfC1 : ContDiffAt ℝ 1 f (xEq, μEq, 0))
    (hf0 : f (xEq, μEq, 0) = 0)
    (hfderiv : HasFDerivAt f Df (xEq, μEq, 0))
    (hDf : ∀ dx du, Df (dx, 0, du) = fx *ᵥ dx + fu *ᵥ du)
    (hHurw : (fx + fu * kCn).IsHurwitzStable) :
    ∃ (xCn : (n_x → ℝ) → (n_x → ℝ)) (C K α : ℝ) (U : Set (n_x → ℝ)),
      0 ≤ C ∧ 1 ≤ K ∧ 0 < α ∧ U ∈ 𝓝 xEq ∧
      xCn xEq = xEq ∧
      ContDiffAt ℝ 1 xCn xEq ∧
      ∀ xRef ∈ U,
        f (xCn xRef, μEq, kCn *ᵥ (xCn xRef - xRef)) = 0 ∧
        ‖xCn xRef - xEq‖ < r ∧
        ‖xCn xRef - xEq‖ ≤ C * ‖xRef - xEq‖ ∧
        (xCn xRef = xRef ↔ f (xRef, μEq, 0) = 0) ∧
        ∃ δ ∈ Set.Ioo (0 : ℝ) r,
          ∀ x : ℝ → n_x → ℝ, ContinuousOn x (Set.Ici 0) →
            (∀ t ∈ Set.Ici (0 : ℝ),
              HasDerivWithinAt x (f (x t, μEq, kCn *ᵥ (x t - xRef))) (Set.Ici 0) t) →
            ‖x 0 - xCn xRef‖ < δ →
            ∀ t ≥ (0 : ℝ), ‖x t - xCn xRef‖ < r ∧
              ‖x t - xCn xRef‖ ≤ K * Real.exp (-α * t) * ‖x 0 - xCn xRef‖ := by
  let F : (n_x → ℝ) × (n_x → ℝ) → (n_x → ℝ) := fun p ↦ f (p.2, μEq, kCn *ᵥ (p.2 - p.1))
  let fbLin : ((n_x → ℝ) × (n_x → ℝ)) →L[ℝ] (n_u → ℝ) :=
    kCn.mulVecLin.toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ (n_x → ℝ) (n_x → ℝ)) -
        (ContinuousLinearMap.fst ℝ (n_x → ℝ) (n_x → ℝ)))
  let argFun : (n_x → ℝ) × (n_x → ℝ) → (n_x → ℝ) × ℝ × (n_u → ℝ) :=
    fun p ↦ (p.2, μEq, fbLin p)
  have hF0 : F (xEq, xEq) = 0 := by
    simp [F, hf0]
  have hFC1 : ContDiffAt ℝ 1 F (xEq, xEq) := by
    have hargC1 : ContDiffAt ℝ 1 argFun (xEq, xEq) :=
      contDiffAt_snd.prodMk (contDiffAt_const.prodMk fbLin.contDiff.contDiffAt)
    have harg0 : argFun (xEq, xEq) = (xEq, μEq, 0) := by
      simp [argFun, fbLin]
    exact (harg0 ▸ hfC1).comp _ hargC1
  let A₀ : (n_x → ℝ) →L[ℝ] (n_x → ℝ) := (fx + fu * kCn).mulVecLin.toContinuousLinearMap
  have hA₀ : HasFDerivAt (fun x ↦ F (xEq, x)) A₀ xEq := by
    let Larg : (n_x → ℝ) →L[ℝ] ((n_x → ℝ) × ℝ × (n_u → ℝ)) :=
      (ContinuousLinearMap.id ℝ (n_x → ℝ)).prod
        ((0 : (n_x → ℝ) →L[ℝ] ℝ).prod kCn.mulVecLin.toContinuousLinearMap)
    have hfb_deriv : HasFDerivAt (fun x ↦ kCn *ᵥ (x - xEq))
        kCn.mulVecLin.toContinuousLinearMap xEq := by
      simpa using kCn.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp xEq
        ((hasFDerivAt_id xEq).sub_const xEq)
    have harg_deriv : HasFDerivAt (fun x ↦ (x, μEq, kCn *ᵥ (x - xEq))) Larg xEq :=
      (hasFDerivAt_id xEq).prodMk ((hasFDerivAt_const μEq xEq).prodMk hfb_deriv)
    have hcomp : HasFDerivAt (fun x ↦ F (xEq, x)) (Df.comp Larg) xEq := by
      have hf' : HasFDerivAt f Df (xEq, μEq, kCn *ᵥ (xEq - xEq)) := by simpa using hfderiv
      exact hf'.comp xEq harg_deriv
    have hAeq : Df.comp Larg = A₀ := by
      refine ContinuousLinearMap.ext fun dx ↦ ?_
      change Df (dx, 0, kCn *ᵥ dx) = (fx + fu * kCn) *ᵥ dx
      rw [hDf dx (kCn *ᵥ dx), Matrix.add_mulVec, Matrix.mulVec_mulVec]
    rwa [hAeq] at hcomp
  have hB₀ : (A₀ + (0 : ℝ) • ContinuousLinearMap.id ℝ (n_x → ℝ)).IsHurwitzStable := by
    simpa [A₀] using (Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff _).mpr hHurw
  obtain ⟨xCn, K, α, C, U₀, hK, hα, hC, hU₀, hx0, hxC1, huniq, hprop⟩ :=
    exists_persistent_eq_localExpDecay_gt le_rfl hr hFC1 hF0 hA₀ hB₀
  have hdiag : ∀ᶠ xRef in 𝓝 xEq, F (xRef, xRef) = 0 ↔ xCn xRef = xRef :=
    (continuousAt_id.prodMk continuousAt_id).eventually huniq
  let U : Set (n_x → ℝ) := U₀ ∩ {xRef | F (xRef, xRef) = 0 ↔ xCn xRef = xRef}
  have hU : U ∈ 𝓝 xEq := Filter.inter_mem hU₀ hdiag
  refine ⟨xCn, C, K, α, U, hC, hK, hα, hU, hx0, hxC1, fun xRef ⟨hxU₀, hxFix⟩ ↦ ?_⟩
  obtain ⟨hFx, hball, hlip, hdec⟩ := hprop xRef hxU₀
  have hiff : xCn xRef = xRef ↔ f (xRef, μEq, 0) = 0 := by
    have hFself : F (xRef, xRef) = f (xRef, μEq, 0) := by simp [F]
    rw [← hFself]
    exact hxFix.symm
  exact ⟨hFx, hball, hlip, hiff, hdec⟩

/-- Non-invasiveness of algebraic parameter feedback `μ = μRef + kSt · (x - xRef)`: any
equilibrium `f x (μRef + kSt · (x - xRef)) = 0` yields an uncontrolled equilibrium `(x, μ)` of
`f` and simultaneously solves the dynamic parameter-control equilibrium equation for every gain
scaling `(c • kSt, -c)`. -/
theorem algebraicParamFeedback_noninvasive {n_x : Type*} [Fintype n_x]
    (f : (n_x → ℝ) → ℝ → (n_x → ℝ)) (kSt xRef x : n_x → ℝ) (μRef : ℝ)
    (heq : f x (μRef + kSt ⬝ᵥ (x - xRef)) = 0) :
    let μ : ℝ := μRef + kSt ⬝ᵥ (x - xRef)
    f x μ = 0 ∧
      ∀ c : ℝ, paramControlClosedLoopField f (c • kSt) (-c) (xRef, μRef) (x, μ) = 0 := by
  intro μ
  refine ⟨heq, fun c ↦ ?_⟩
  rw [paramControlClosedLoopField_eq_zero_iff]
  refine ⟨?_, heq⟩
  simp only [paramFeedback_apply, smul_dotProduct, smul_eq_mul, μ, add_sub_cancel_left]
  ring

end NonlinearCorollaries

/-! ### 5. Non-Degenerate 2D Nonlinear Fold Witness -/

section Fold2DWitness

/-- Concrete 2D nonlinear fold witness instantiating `cor_zie_stabilizing_gains` on
`f (x, μ, u) = (μ - x₀² + u, -10 x₁ + x₀)` at the singular fold equilibrium `(0, 0, 0)` for
`γ = 1` and `r = 1`, verifying joint satisfiability of all ZIE stabilization hypotheses on a
real intended-domain nonlinear system. -/
theorem cor_zie_stabilizing_gains_fold2D_witness :
    let f : (Fin 2 → ℝ) × ℝ × ℝ → (Fin 2 → ℝ) :=
      fun p ↦ ![p.2.1 - (p.1 0) ^ 2 + p.2.2, -10 * p.1 1 + p.1 0]
    ∃ (a : ℝ) (kStX : Fin 2 → ℝ) (kStμ : ℝ)
      (zCn : ((Fin 2 → ℝ) × ℝ) → ((Fin 2 → ℝ) × ℝ))
      (K : ℝ) (α : ℝ) (U : Set ((Fin 2 → ℝ) × ℝ)),
      1 ≤ K ∧ (1 : ℝ) < α ∧ U ∈ 𝓝 ((0 : Fin 2 → ℝ), (0 : ℝ)) ∧
      zCn (0, 0) = (0, 0) ∧
      ContDiffAt ℝ 1 zCn (0, 0) ∧
      ∀ zRef ∈ U,
        zieClosedLoopField f a kStX kStμ zRef (zCn zRef) = 0 ∧
        f ((zCn zRef).1, (zCn zRef).2, 0) = 0 ∧
        ‖zCn zRef - ((0 : Fin 2 → ℝ), (0 : ℝ))‖ < 1 ∧
        ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
          ∀ z : ℝ → (Fin 2 → ℝ) × ℝ, ContinuousOn z (Set.Ici 0) →
            (∀ t ∈ Set.Ici (0 : ℝ),
              HasDerivWithinAt z (zieClosedLoopField f a kStX kStμ zRef (z t)) (Set.Ici 0) t) →
            ‖z 0 - zCn zRef‖ < δ →
            ∀ t ≥ (0 : ℝ), ‖z t - zCn zRef‖ < 1 ∧
              ‖z t - zCn zRef‖ ≤ K * Real.exp (-α * t) * ‖z 0 - zCn zRef‖ := by
  dsimp only
  let f : (Fin 2 → ℝ) × ℝ × ℝ → (Fin 2 → ℝ) :=
    fun p ↦ ![p.2.1 - (p.1 0) ^ 2 + p.2.2, -10 * p.1 1 + p.1 0]
  let fx : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, -10]]
  let fμ : Fin 2 → ℝ := ![1, 0]
  let fu : Fin 2 → ℝ := ![1, 0]
  let pX0 : ((Fin 2 → ℝ) × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (ℝ × ℝ))
  let pX1 : ((Fin 2 → ℝ) × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (ℝ × ℝ))
  let pμ : ((Fin 2 → ℝ) × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (ℝ × ℝ))
  let pU : ((Fin 2 → ℝ) × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (ℝ × ℝ))
  let Df : ((Fin 2 → ℝ) × ℝ × ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      match i with
      | 0 => pμ + pU
      | 1 => (-10 : ℝ) • pX1 + pX0
  have hfC1 : ContDiffAt ℝ 1 f (0, 0, 0) := by
    rw [contDiffAt_pi]
    intro i
    fin_cases i
    · change ContDiffAt ℝ 1 (fun p ↦ pμ p - (pX0 p) ^ 2 + pU p) (0, 0, 0)
      exact (pμ.contDiff.contDiffAt.sub (pX0.contDiff.contDiffAt.pow 2)).add
        pU.contDiff.contDiffAt
    · change ContDiffAt ℝ 1 (fun p ↦ -10 * pX1 p + pX0 p) (0, 0, 0)
      exact (contDiffAt_const.mul pX1.contDiff.contDiffAt).add pX0.contDiff.contDiffAt
  have hf0 : f (0, 0, 0) = 0 := by
    ext i
    fin_cases i <;> simp [f]
  have hfderiv : HasFDerivAt f Df (0, 0, 0) := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · have hsq : HasFDerivAt (fun p ↦ (pX0 p) ^ 2) (0 : ((Fin 2 → ℝ) × ℝ × ℝ) →L[ℝ] ℝ)
          (0, 0, 0) := by
        simpa [pX0] using (pX0.hasFDerivAt (x := (0, 0, 0))).pow 2
      have hcomb : HasFDerivAt (fun p ↦ pμ p - (pX0 p) ^ 2 + pU p) (pμ - 0 + pU) (0, 0, 0) :=
        ((pμ.hasFDerivAt (x := (0, 0, 0))).sub hsq).add (pU.hasFDerivAt (x := (0, 0, 0)))
      rw [sub_zero] at hcomb
      exact hcomb
    · change HasFDerivAt (fun p ↦ -10 * pX1 p + pX0 p) ((-10 : ℝ) • pX1 + pX0) (0, 0, 0)
      exact (pX1.hasFDerivAt.const_mul (-10)).add pX0.hasFDerivAt
  have hDf : ∀ dx dμ du, Df (dx, dμ, du) = fx *ᵥ dx + dμ • fμ + du • fu := by
    intro dx dμ du
    ext i
    fin_cases i
    · simp [Df, pμ, pU, fx, fμ, fu, dotProduct, Fin.sum_univ_two]
    · simp [Df, pX0, pX1, fx, fμ, fu, dotProduct, Fin.sum_univ_two]
      ring
  have hreg : IsRegularMatrixPair (controllabilitySquareMatrix fx fμ)
      (fx * controllabilitySquareMatrix fx fu) := by
    rw [isRegularMatrixPair_iff_exists_det_ne_zero]
    refine ⟨0, ?_⟩
    rw [zero_smul, add_zero, Matrix.det_fin_two]
    simp [controllabilitySquareMatrix_apply, fx, fμ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact cor_zie_stabilizing_gains one_pos one_pos hfC1 hf0 hfderiv hDf hreg

end Fold2DWitness

end Papers.arxiv_2203_02484
