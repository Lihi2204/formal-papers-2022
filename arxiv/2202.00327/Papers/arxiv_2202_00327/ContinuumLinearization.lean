module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Chertock, P. Degond, G. Dimarco, M.
   Lukáčová-Medviďová, A. Ruhi, "On a hybrid continuum-kinetic model for complex fluids",
   arXiv:2202.00327v1, https://arxiv.org/abs/2202.00327v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00327.ContinuumModels
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linearized Hybrid Multiscale Model (`Linearized_HM2`) and Wave Witness (`arXiv:2202.00327`)

Formalization of the Section 3 Gateaux linearization derivation (`Linearized_HM2`) of the
hybrid multiscale continuum model (`HM2`) from Chertock--Degond--Dimarco--Lukáčová-Medviďová--
Ruhi, *On a hybrid continuum-kinetic model for complex fluids* (`arXiv:2202.00327`), building
on `Papers.arxiv_2202_00327.ContinuumModels`.

## Main declarations

- **Linearized `HM2` operators and predicate**: `linearizedHM2MassResidual`,
  `linearizedHM2Stress`, `linearizedHM2MomentumResidual`, `IsLinearizedHM2Solution` (and their
  `_def` / `_apply` API).
- **Gateaux linearization theorems**: `hasDerivAt_hm2MassResidual`,
  `hasDerivAt_hm2MomentumResidual`, `hasDerivAt_hm2Residual_zero_iff_isLinearizedHM2Solution`.
- **Linear wave witness**: `waveDensity2D`, `waveVelocity2D`, `waveDensity2D_nonconst`,
  `isLinearizedHM2Solution_wave2D`.

## Source correspondence

Corresponds to `Hybrid_complex_fluids_submitted.tex`:
Section 3 (`\label{sec3}`, `\label{Linearized_HM2}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_00327

open Set Filter Topology
open scoped ContDiff Matrix

/-! ### 1. Section 3 Linearization Derivation (`Linearized_HM2`) -/

section LinearizedHM2

/-- Linearized `HM2` continuity residual about $(\rho_0, \mathbf{u}_0)$. -/
def linearizedHM2MassResidual {d : ℕ} (ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d))
    (ρ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u₁ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  timeDeriv ρ₁ p + ρ₀ * spaceDiv u₁ p + inner ℝ u₀ (spaceGrad ρ₁ p)
theorem linearizedHM2MassResidual_def {d : ℕ} (ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d))
    (ρ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u₁ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    linearizedHM2MassResidual ρ₀ u₀ ρ₁ u₁ p =
      timeDeriv ρ₁ p + ρ₀ * spaceDiv u₁ p + inner ℝ u₀ (spaceGrad ρ₁ p) := rfl

/-- Linearized `HM2` viscous stress tensor on the RHS of `(Linearized_HM2)`. -/
def linearizedHM2Stress {d : ℕ} (τ_hmm R T ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d))
    (ρ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u₁ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (τ_hmm * R * T) • ((2 * ρ₀) • (velJac u₁ p + (velJac u₁ p)ᵀ) +
    (ρ₀ * spaceDiv u₁ p + inner ℝ u₀ (spaceGrad ρ₁ p)) • (1 : Matrix (Fin d) (Fin d) ℝ))
theorem linearizedHM2Stress_def {d : ℕ} (τ_hmm R T ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d))
    (ρ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u₁ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    linearizedHM2Stress τ_hmm R T ρ₀ u₀ ρ₁ u₁ p = (τ_hmm * R * T) •
      ((2 * ρ₀) • (velJac u₁ p + (velJac u₁ p)ᵀ) +
        (ρ₀ * spaceDiv u₁ p + inner ℝ u₀ (spaceGrad ρ₁ p)) • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl
@[simp, grind =] theorem linearizedHM2Stress_apply {d : ℕ} (τ_hmm R T ρ₀ : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (ρ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u₁ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    linearizedHM2Stress τ_hmm R T ρ₀ u₀ ρ₁ u₁ p i j = (τ_hmm * R * T) *
      (2 * ρ₀ * (spacePartial j (fun q ↦ u₁ q i) p + spacePartial i (fun q ↦ u₁ q j) p) +
        if i = j then ρ₀ * spaceDiv u₁ p + inner ℝ u₀ (spaceGrad ρ₁ p) else 0) := by
  simp only [linearizedHM2Stress_def, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.one_apply, velJac_apply, smul_eq_mul, mul_add]; split_ifs <;> ring

/-- Linearized `HM2` momentum residual (LHS minus RHS of `(Linearized_HM2)`). -/
def linearizedHM2MomentumResidual {d : ℕ} (τ_hmm R T ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d))
    (ρ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u₁ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ρ₀ • (timeDeriv u₁ p + directionalAdvection u₀ u₁ p) +
    (R * T) • spaceGrad ρ₁ p - tensorDiv (linearizedHM2Stress τ_hmm R T ρ₀ u₀ ρ₁ u₁) p
theorem linearizedHM2MomentumResidual_def {d : ℕ} (τ_hmm R T ρ₀ : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (ρ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u₁ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    linearizedHM2MomentumResidual τ_hmm R T ρ₀ u₀ ρ₁ u₁ p =
      ρ₀ • (timeDeriv u₁ p + directionalAdvection u₀ u₁ p) +
        (R * T) • spaceGrad ρ₁ p - tensorDiv (linearizedHM2Stress τ_hmm R T ρ₀ u₀ ρ₁ u₁) p := rfl

/-- Classical $C^2$ solution predicate on open $\Omega$ for the linearized `HM2` system. -/
def IsLinearizedHM2Solution {d : ℕ} (α τ_hat R T ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d))
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d)))
    (ρ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u₁ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ α ∧ IsOpen Ω ∧ ContDiffOn ℝ 2 ρ₁ Ω ∧ ContDiffOn ℝ 2 u₁ Ω ∧
    (∀ p ∈ Ω, linearizedHM2MassResidual ρ₀ u₀ ρ₁ u₁ p = 0) ∧
    (∀ p ∈ Ω, linearizedHM2MomentumResidual (hmmTau α τ_hat) R T ρ₀ u₀ ρ₁ u₁ p = 0)
theorem isLinearizedHM2Solution_def {d : ℕ} (α τ_hat R T ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d))
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))) (ρ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u₁ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsLinearizedHM2Solution α τ_hat R T ρ₀ u₀ Ω ρ₁ u₁ ↔ 0 ≤ α ∧ IsOpen Ω ∧ ContDiffOn ℝ 2 ρ₁ Ω ∧
      ContDiffOn ℝ 2 u₁ Ω ∧ (∀ p ∈ Ω, linearizedHM2MassResidual ρ₀ u₀ ρ₁ u₁ p = 0) ∧
      (∀ p ∈ Ω, linearizedHM2MomentumResidual (hmmTau α τ_hat) R T ρ₀ u₀ ρ₁ u₁ p = 0) :=
  Iff.rfl

private lemma diff_csmul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {f : ℝ × EuclideanSpace ℝ (Fin d) → E} {p : ℝ × EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f p) : DifferentiableAt ℝ (fun q ↦ c • f q) p :=
  hf.const_smul c

private lemma spaceDiv_pert_eq {d : ℕ} (ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d))
    {ρ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u₁ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hρ₁ : DifferentiableAt ℝ ρ₁ p)
    (hu₁ : DifferentiableAt ℝ u₁ p) (β : ℝ) :
    spaceDiv (fun q ↦ (ρ₀ + β * ρ₁ q) • (u₀ + β • u₁ q)) p =
      β * (ρ₀ * spaceDiv u₁ p + inner ℝ u₀ (spaceGrad ρ₁ p)) +
        β ^ 2 * spaceDiv (fun q ↦ ρ₁ q • u₁ q) p := by
  have hd_lin : DifferentiableAt ℝ (fun q ↦ ρ₀ • u₁ q + ρ₁ q • u₀) p :=
    (diff_csmul ρ₀ hu₁).fun_add (hρ₁.fun_smul (differentiableAt_const u₀))
  have h12 : DifferentiableAt ℝ (fun q ↦ ρ₀ • u₀ + β • (ρ₀ • u₁ q + ρ₁ q • u₀)) p :=
    (differentiableAt_const (ρ₀ • u₀)).fun_add (diff_csmul β hd_lin)
  rw [show (fun q ↦ (ρ₀ + β * ρ₁ q) • (u₀ + β • u₁ q)) =
      fun q ↦ (ρ₀ • u₀ + β • (ρ₀ • u₁ q + ρ₁ q • u₀)) + β ^ 2 • (ρ₁ q • u₁ q) from by
      ext q i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring,
    spaceDiv_add h12 (diff_csmul (β ^ 2) (hρ₁.fun_smul hu₁)),
    spaceDiv_add (differentiableAt_const _) (diff_csmul β hd_lin), spaceDiv_const, zero_add,
    spaceDiv_const_smul β hd_lin, spaceDiv_const_smul (β ^ 2) (hρ₁.fun_smul hu₁),
    spaceDiv_add (diff_csmul ρ₀ hu₁) (hρ₁.fun_smul (differentiableAt_const u₀)),
    spaceDiv_const_smul ρ₀ hu₁, spaceDiv_smul hρ₁ (differentiableAt_const u₀),
    spaceDiv_const, mul_zero, zero_add]

private lemma hmmViscousStress_pert_eq {d : ℕ} (τ_hmm R T ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d))
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {ρ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hρ₁ : ContDiffOn ℝ 2 ρ₁ Ω)
    {u₁ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu₁ : ContDiffOn ℝ 2 u₁ Ω)
    (β : ℝ) {q : ℝ × EuclideanSpace ℝ (Fin d)} (hq : q ∈ Ω) :
    hmmViscousStress τ_hmm R T (fun r ↦ ρ₀ + β * ρ₁ r) (fun r ↦ u₀ + β • u₁ r) q =
      β • linearizedHM2Stress τ_hmm R T ρ₀ u₀ ρ₁ u₁ q +
        β ^ 2 • hmmViscousStress τ_hmm R T ρ₁ u₁ q := by
  have hρ₁q := diff_of_c hΩ (by norm_num) hρ₁ hq; have hu₁q := diff_of_c hΩ (by norm_num) hu₁ hq
  have hjac : ∀ k l : Fin d,
      spacePartial l (fun r ↦ (u₀ + β • u₁ r) k) q = β * spacePartial l (fun r ↦ u₁ r k) q :=
    fun k l ↦ by
      rw [show (fun r ↦ (u₀ + β • u₁ r) k) = fun r ↦ u₀ k + β • u₁ r k from by
          ext r; simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul],
        spacePartial_add l (differentiableAt_const _) (diff_csmul β (diff_coord hu₁q k)),
        spacePartial_const, zero_add, spacePartial_const_smul l β (diff_coord hu₁q k), smul_eq_mul]
  have hdiv_pert := spaceDiv_pert_eq ρ₀ u₀ hρ₁q hu₁q β
  ext i j
  simp only [hmmViscousStress_apply, linearizedHM2Stress_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, hjac, hdiv_pert]
  split_ifs <;> ring

private lemma hm2MomentumResidual_pert_eq {d : ℕ} (τ_hmm R T ρ₀ : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {ρ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hρ₁ : ContDiffOn ℝ 2 ρ₁ Ω)
    {u₁ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu₁ : ContDiffOn ℝ 2 u₁ Ω)
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hp : p ∈ Ω) :
    ∃ Q C : EuclideanSpace ℝ (Fin d), ∀ β : ℝ,
      hm2MomentumResidual τ_hmm R T (fun q ↦ ρ₀ + β * ρ₁ q) (fun q ↦ u₀ + β • u₁ q) p =
        β • (linearizedHM2MassResidual ρ₀ u₀ ρ₁ u₁ p • u₀ +
            linearizedHM2MomentumResidual τ_hmm R T ρ₀ u₀ ρ₁ u₁ p) +
          β ^ 2 • Q + β ^ 3 • C := by
  have hρ₁d := diff_of_c hΩ (by norm_num) hρ₁ hp; have hu₁d := diff_of_c hΩ (by norm_num) hu₁ hp
  let A_lin : ℝ × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun q ↦
    ρ₁ q • outerProd u₀ u₀ + ρ₀ • outerProd (u₁ q) u₀ + ρ₀ • outerProd u₀ (u₁ q)
  let A_quad : ℝ × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun q ↦
    ρ₁ q • outerProd (u₁ q) u₀ + ρ₁ q • outerProd u₀ (u₁ q) + ρ₀ • outerProd (u₁ q) (u₁ q)
  let A_cub : ℝ × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun q ↦
    ρ₁ q • outerProd (u₁ q) (u₁ q)
  have hA0_d : ∀ i j, DifferentiableAt ℝ (fun _ : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (ρ₀ • outerProd u₀ u₀) i j) p := fun _ _ ↦ differentiableAt_const _
  have hAlin_d : ∀ i j, DifferentiableAt ℝ (fun q ↦ A_lin q i j) p := fun i j ↦ by
    simpa [A_lin] using ((hρ₁d.fun_mul (differentiableAt_const _)).fun_add
      ((differentiableAt_const ρ₀).fun_mul
        ((diff_coord hu₁d i).fun_mul (differentiableAt_const _)))).fun_add
      ((differentiableAt_const ρ₀).fun_mul
        ((differentiableAt_const _).fun_mul (diff_coord hu₁d j)))
  have hAquad_d : ∀ i j, DifferentiableAt ℝ (fun q ↦ A_quad q i j) p := fun i j ↦ by
    have hui := diff_coord hu₁d i; have huj := diff_coord hu₁d j
    simpa [A_quad] using ((hρ₁d.fun_mul (hui.fun_mul (differentiableAt_const _))).fun_add
      (hρ₁d.fun_mul ((differentiableAt_const _).fun_mul huj))).fun_add
      ((differentiableAt_const ρ₀).fun_mul (hui.fun_mul huj))
  have hAcub_d : ∀ i j, DifferentiableAt ℝ (fun q ↦ A_cub q i j) p := fun i j ↦ by
    simpa [A_cub] using hρ₁d.fun_mul ((diff_coord hu₁d i).fun_mul (diff_coord hu₁d j))
  have hSlin_d : ∀ i j, DifferentiableAt ℝ
      (fun q ↦ linearizedHM2Stress τ_hmm R T ρ₀ u₀ ρ₁ u₁ q i j) p := fun i j ↦ by
    have hdiv : ContDiffOn ℝ 1 (fun q ↦ ρ₀ * spaceDiv u₁ q + inner ℝ u₀ (spaceGrad ρ₁ q)) Ω :=
      ((contDiffOn_const (c := ρ₀)).mul (ContDiffOn.sum fun k _ ↦
        contDiffOn_spacePartial hΩ k (cd_coord hu₁ k))).add
        (ContDiffOn.sum fun k _ ↦
          (contDiffOn_spacePartial hΩ k hρ₁).mul (contDiffOn_const (c := u₀ k)))
    have hdiag : ContDiffOn ℝ 1
        (fun q ↦ if i = j then ρ₀ * spaceDiv u₁ q + inner ℝ u₀ (spaceGrad ρ₁ q) else 0) Ω :=
      if hij : i = j then by simpa [hij] using hdiv else by simpa [hij] using contDiffOn_const
    refine diff_of_c hΩ le_rfl (((contDiffOn_const (c := τ_hmm * R * T)).mul
      (((contDiffOn_const (c := 2 * ρ₀)).mul
        ((contDiffOn_spacePartial hΩ j (cd_coord hu₁ i)).add
          (contDiffOn_spacePartial hΩ i (cd_coord hu₁ j)))).add hdiag)).congr fun q _ ↦ ?_) hp
    simp [linearizedHM2Stress_apply, PiLp.inner_apply, spaceGrad_apply, RCLike.inner_apply,
      conj_trivial]
  have hSquad_d : ∀ i j, DifferentiableAt ℝ (fun q ↦ hmmViscousStress τ_hmm R T ρ₁ u₁ q i j) p :=
    fun i j ↦ diff_of_c hΩ le_rfl (contDiffOn_hmmViscousStress τ_hmm R T hΩ hρ₁ hu₁ i j) hp
  refine ⟨timeDeriv (fun q ↦ ρ₁ q • u₁ q) p + tensorDiv A_quad p -
      tensorDiv (hmmViscousStress τ_hmm R T ρ₁ u₁) p, tensorDiv A_cub p, fun β ↦ ?_⟩
  have hdt : timeDeriv (fun q ↦ (ρ₀ + β * ρ₁ q) • (u₀ + β • u₁ q)) p =
      β • (timeDeriv ρ₁ p • u₀ + ρ₀ • timeDeriv u₁ p) +
        β ^ 2 • timeDeriv (fun q ↦ ρ₁ q • u₁ q) p := by
    have hd_lin : DifferentiableAt ℝ (fun q ↦ ρ₀ • u₁ q + ρ₁ q • u₀) p :=
      (diff_csmul ρ₀ hu₁d).fun_add (hρ₁d.fun_smul (differentiableAt_const u₀))
    have h12 : DifferentiableAt ℝ (fun q ↦ ρ₀ • u₀ + β • (ρ₀ • u₁ q + ρ₁ q • u₀)) p :=
      (differentiableAt_const (ρ₀ • u₀)).fun_add (diff_csmul β hd_lin)
    have hru₀ : timeDeriv (fun q ↦ ρ₁ q • u₀) p = timeDeriv ρ₁ p • u₀ := by
      ext i; rw [timeDeriv_coord (hρ₁d.fun_smul (differentiableAt_const u₀)) i, PiLp.smul_apply,
        smul_eq_mul, show (fun q ↦ (ρ₁ q • u₀) i) = fun q ↦ u₀ i • ρ₁ q from by
        ext q; simp [mul_comm], timeDeriv_const_smul (u₀ i) hρ₁d, smul_eq_mul, mul_comm]
    rw [show (fun q ↦ (ρ₀ + β * ρ₁ q) • (u₀ + β • u₁ q)) =
        fun q ↦ (ρ₀ • u₀ + β • (ρ₀ • u₁ q + ρ₁ q • u₀)) + β ^ 2 • (ρ₁ q • u₁ q) from by
        ext q i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring,
      timeDeriv_add h12 (diff_csmul (β ^ 2) (hρ₁d.fun_smul hu₁d)),
      timeDeriv_add (differentiableAt_const _) (diff_csmul β hd_lin), timeDeriv_const, zero_add,
      timeDeriv_const_smul β hd_lin, timeDeriv_const_smul (β ^ 2) (hρ₁d.fun_smul hu₁d),
      timeDeriv_add (diff_csmul ρ₀ hu₁d) (hρ₁d.fun_smul (differentiableAt_const u₀)),
      timeDeriv_const_smul ρ₀ hu₁d, hru₀]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have htdiv : tensorDiv (fun q ↦ (ρ₀ + β * ρ₁ q) • outerProd (u₀ + β • u₁ q) (u₀ + β • u₁ q)) p =
      β • tensorDiv A_lin p + β ^ 2 • tensorDiv A_quad p + β ^ 3 • tensorDiv A_cub p := by
    have h01 := fun i j ↦ (hA0_d i j).fun_add (diff_csmul β (hAlin_d i j))
    have h012 := fun i j ↦ (h01 i j).fun_add (diff_csmul (β ^ 2) (hAquad_d i j))
    rw [show (fun q ↦ (ρ₀ + β * ρ₁ q) • outerProd (u₀ + β • u₁ q) (u₀ + β • u₁ q)) =
        fun q ↦ ((fun _ ↦ ρ₀ • outerProd u₀ u₀) q + (fun r ↦ β • A_lin r) q +
          (fun r ↦ β ^ 2 • A_quad r) q) + (fun r ↦ β ^ 3 • A_cub r) q from by
        ext q i j; simp only [A_lin, A_quad, A_cub, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, outerProd_apply, PiLp.add_apply, PiLp.smul_apply]; ring,
      tensorDiv_add (A := fun q ↦ ((fun _ ↦ ρ₀ • outerProd u₀ u₀) q + (fun r ↦ β • A_lin r) q) +
        (fun r ↦ β ^ 2 • A_quad r) q) (B := fun r ↦ β ^ 3 • A_cub r) h012
        (fun i j ↦ diff_csmul (β ^ 3) (hAcub_d i j)),
      tensorDiv_add (A := fun q ↦ (fun _ ↦ ρ₀ • outerProd u₀ u₀) q + (fun r ↦ β • A_lin r) q)
        (B := fun r ↦ β ^ 2 • A_quad r) h01 (fun i j ↦ diff_csmul (β ^ 2) (hAquad_d i j)),
      tensorDiv_add (A := fun _ ↦ ρ₀ • outerProd u₀ u₀) (B := fun r ↦ β • A_lin r) hA0_d
        (fun i j ↦ diff_csmul β (hAlin_d i j)),
      tensorDiv_const, zero_add, tensorDiv_const_smul β hAlin_d,
      tensorDiv_const_smul (β ^ 2) hAquad_d, tensorDiv_const_smul (β ^ 3) hAcub_d]
  have hgrad_p : spaceGrad (fun q ↦ idealGasPressure R T (ρ₀ + β * ρ₁ q)) p =
      β • ((R * T) • spaceGrad ρ₁ p) := by
    ext i; rw [spaceGrad_apply, PiLp.smul_apply, PiLp.smul_apply, spaceGrad_apply,
      smul_eq_mul, smul_eq_mul, show (fun q ↦ idealGasPressure R T (ρ₀ + β * ρ₁ q)) =
        fun q ↦ (ρ₀ * R * T) + (β * R * T) • ρ₁ q from by
        ext q; simp [idealGasPressure_def, smul_eq_mul]; ring,
      spacePartial_add i (differentiableAt_const _) (diff_csmul (β * R * T) hρ₁d),
      spacePartial_const, zero_add, spacePartial_const_smul i (β * R * T) hρ₁d, smul_eq_mul]; ring
  have hvisc : tensorDiv (hmmViscousStress τ_hmm R T (fun q ↦ ρ₀ + β * ρ₁ q)
      (fun q ↦ u₀ + β • u₁ q)) p = β • tensorDiv (linearizedHM2Stress τ_hmm R T ρ₀ u₀ ρ₁ u₁) p +
        β ^ 2 • tensorDiv (hmmViscousStress τ_hmm R T ρ₁ u₁) p := by
    rw [tensorDiv_congr_of_isOpen hΩ hp (fun q hq ↦
        hmmViscousStress_pert_eq τ_hmm R T ρ₀ u₀ hΩ hρ₁ hu₁ β hq),
      tensorDiv_add (A := fun q ↦ β • linearizedHM2Stress τ_hmm R T ρ₀ u₀ ρ₁ u₁ q)
        (B := fun q ↦ β ^ 2 • hmmViscousStress τ_hmm R T ρ₁ u₁ q)
        (fun i j ↦ diff_csmul β (hSlin_d i j)) (fun i j ↦ diff_csmul (β ^ 2) (hSquad_d i j)),
      tensorDiv_const_smul β hSlin_d, tensorDiv_const_smul (β ^ 2) hSquad_d]
  have hAlin_val : tensorDiv A_lin p =
      (ρ₀ * spaceDiv u₁ p + inner ℝ u₀ (spaceGrad ρ₁ p)) • u₀ +
        ρ₀ • directionalAdvection u₀ u₁ p := by
    ext i; simp only [tensorDiv_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      directionalAdvection_apply, spaceDiv_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      spaceGrad_apply]
    have hterm : ∀ j : Fin d, spacePartial j (fun q ↦ A_lin q i j) p =
        (u₀ j * spacePartial j ρ₁ p) * u₀ i + ρ₀ * (u₀ j * spacePartial j (fun q ↦ u₁ q i) p) +
          ρ₀ * spacePartial j (fun q ↦ u₁ q j) p * u₀ i := fun j ↦ by
      have hui := diff_coord hu₁d i; have huj := diff_coord hu₁d j
      rw [show (fun q ↦ A_lin q i j) =
          fun q ↦ (u₀ i * u₀ j) • ρ₁ q + ((ρ₀ * u₀ j) • u₁ q i + (ρ₀ * u₀ i) • u₁ q j) from by
          ext q
          simp only [A_lin, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, outerProd_apply]
          ring,
        spacePartial_add j (diff_csmul _ hρ₁d)
          ((diff_csmul _ hui).fun_add (diff_csmul _ huj)),
        spacePartial_add j (diff_csmul _ hui) (diff_csmul _ huj),
        spacePartial_const_smul j _ hρ₁d, spacePartial_const_smul j _ hui,
        spacePartial_const_smul j _ huj, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    simp only [mul_comm (u₀ _) (spacePartial _ ρ₁ p)]; ring
  rw [hm2MomentumResidual_def, hdt, htdiv, hgrad_p, hvisc, hAlin_val,
    linearizedHM2MassResidual_def, linearizedHM2MomentumResidual_def]
  ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Gateaux $\beta$-derivative of `hm2MassResidual` at $\beta = 0$. -/
theorem hasDerivAt_hm2MassResidual {d : ℕ} (ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d))
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {ρ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hρ₁ : ContDiffOn ℝ 2 ρ₁ Ω)
    {u₁ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu₁ : ContDiffOn ℝ 2 u₁ Ω)
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hp : p ∈ Ω) :
    HasDerivAt (fun β : ℝ ↦ hm2MassResidual (fun q ↦ ρ₀ + β * ρ₁ q) (fun q ↦ u₀ + β • u₁ q) p)
      (linearizedHM2MassResidual ρ₀ u₀ ρ₁ u₁ p) 0 := by
  have hρ₁d := diff_of_c hΩ (by norm_num) hρ₁ hp; have hu₁d := diff_of_c hΩ (by norm_num) hu₁ hp
  rw [show (fun β : ℝ ↦ hm2MassResidual (fun q ↦ ρ₀ + β * ρ₁ q) (fun q ↦ u₀ + β • u₁ q) p) =
      fun β ↦ β * linearizedHM2MassResidual ρ₀ u₀ ρ₁ u₁ p +
        β ^ 2 * spaceDiv (fun q ↦ ρ₁ q • u₁ q) p from funext fun β ↦ by
    have hdt : timeDeriv (fun q ↦ ρ₀ + β * ρ₁ q) p = β * timeDeriv ρ₁ p := by
      rw [show (fun q ↦ ρ₀ + β * ρ₁ q) = fun q ↦ ρ₀ + β • ρ₁ q from rfl,
        timeDeriv_add (differentiableAt_const ρ₀) (diff_csmul β hρ₁d), timeDeriv_const, zero_add]
      simpa only [smul_eq_mul] using timeDeriv_const_smul β hρ₁d
    rw [hm2MassResidual_def, hdt, spaceDiv_pert_eq ρ₀ u₀ hρ₁d hu₁d β, linearizedHM2MassResidual_def]
    ring]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const _).fun_add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)

/-- Gateaux $\beta$-derivative of `hm2MomentumResidual` at $\beta = 0$. -/
theorem hasDerivAt_hm2MomentumResidual {d : ℕ} (τ_hmm R T ρ₀ : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {ρ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hρ₁ : ContDiffOn ℝ 2 ρ₁ Ω)
    {u₁ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu₁ : ContDiffOn ℝ 2 u₁ Ω)
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hp : p ∈ Ω) :
    HasDerivAt
      (fun β : ℝ ↦
        hm2MomentumResidual τ_hmm R T (fun q ↦ ρ₀ + β * ρ₁ q) (fun q ↦ u₀ + β • u₁ q) p)
      (linearizedHM2MassResidual ρ₀ u₀ ρ₁ u₁ p • u₀ +
        linearizedHM2MomentumResidual τ_hmm R T ρ₀ u₀ ρ₁ u₁ p) 0 := by
  obtain ⟨Q, C, hpoly⟩ := hm2MomentumResidual_pert_eq τ_hmm R T ρ₀ u₀ hΩ hρ₁ hu₁ hp
  rw [show (fun β : ℝ ↦
      hm2MomentumResidual τ_hmm R T (fun q ↦ ρ₀ + β * ρ₁ q) (fun q ↦ u₀ + β • u₁ q) p) =
    fun β ↦ β • (linearizedHM2MassResidual ρ₀ u₀ ρ₁ u₁ p • u₀ +
      linearizedHM2MomentumResidual τ_hmm R T ρ₀ u₀ ρ₁ u₁ p) + β ^ 2 • Q + β ^ 3 • C from
    funext hpoly]
  have hd := (((hasDerivAt_id (0 : ℝ)).smul_const
    (linearizedHM2MassResidual ρ₀ u₀ ρ₁ u₁ p • u₀ +
      linearizedHM2MomentumResidual τ_hmm R T ρ₀ u₀ ρ₁ u₁ p)).fun_add
    ((hasDerivAt_pow 2 (0 : ℝ)).smul_const Q)).fun_add ((hasDerivAt_pow 3 (0 : ℝ)).smul_const C)
  convert hd using 1
  · norm_num
  · simp

/-- **Main Linearization Theorem (`Linearized_HM2`)**: the $\beta$-derivatives at $\beta = 0$ of
the nonlinear `HM2` continuity and momentum residuals vanish identically on $\Omega$ iff
$(\rho_1, \mathbf{u}_1)$ satisfies `IsLinearizedHM2Solution`. -/
theorem hasDerivAt_hm2Residual_zero_iff_isLinearizedHM2Solution {d : ℕ}
    {α τ_hat R T ρ₀ : ℝ} (hα : 0 ≤ α) (u₀ : EuclideanSpace ℝ (Fin d))
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {ρ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hρ₁ : ContDiffOn ℝ 2 ρ₁ Ω)
    {u₁ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu₁ : ContDiffOn ℝ 2 u₁ Ω) :
    (∀ p ∈ Ω,
      HasDerivAt
          (fun β : ℝ ↦ hm2MassResidual (fun q ↦ ρ₀ + β * ρ₁ q) (fun q ↦ u₀ + β • u₁ q) p) 0 0 ∧
        HasDerivAt
          (fun β : ℝ ↦ hm2MomentumResidual (hmmTau α τ_hat) R T
            (fun q ↦ ρ₀ + β * ρ₁ q) (fun q ↦ u₀ + β • u₁ q) p) 0 0) ↔
      IsLinearizedHM2Solution α τ_hat R T ρ₀ u₀ Ω ρ₁ u₁ := by
  constructor
  · intro hderiv
    refine ⟨hα, hΩ, hρ₁, hu₁, fun p hp ↦
      (hasDerivAt_hm2MassResidual ρ₀ u₀ hΩ hρ₁ hu₁ hp).unique (hderiv p hp).1, fun p hp ↦ ?_⟩
    have hm := (hasDerivAt_hm2MassResidual ρ₀ u₀ hΩ hρ₁ hu₁ hp).unique (hderiv p hp).1
    have hmom := (hasDerivAt_hm2MomentumResidual (hmmTau α τ_hat) R T ρ₀ u₀ hΩ hρ₁ hu₁ hp).unique
      (hderiv p hp).2
    rwa [hm, zero_smul, zero_add] at hmom
  · rintro ⟨_, _, _, _, hmass, hmom⟩ p hp
    exact ⟨by simpa [hmass p hp] using hasDerivAt_hm2MassResidual ρ₀ u₀ hΩ hρ₁ hu₁ hp,
      by simpa [hmass p hp, hmom p hp] using
        hasDerivAt_hm2MomentumResidual (hmmTau α τ_hat) R T ρ₀ u₀ hΩ hρ₁ hu₁ hp⟩

end LinearizedHM2

/-! ### 2. Linearized Acoustic-Viscous Damped Wave Witness -/

section WaveWitness

/-- Coupled damped acoustic-viscous perturbation density $\rho_1(t, x) = e^{-t} \cos(x_0)$. -/
def waveDensity2D (p : ℝ × EuclideanSpace ℝ (Fin 2)) : ℝ := Real.exp (-p.1) * Real.cos (p.2 0)
theorem waveDensity2D_def (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    waveDensity2D p = Real.exp (-p.1) * Real.cos (p.2 0) := rfl

/-- Coupled damped acoustic-viscous perturbation velocity $\mathbf{u}_1(t, x) =
(e^{-t} \sin(x_0), 0)$. -/
def waveVelocity2D (p : ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then Real.exp (-p.1) * Real.sin (p.2 0) else 0)
theorem waveVelocity2D_def (p : ℝ × EuclideanSpace ℝ (Fin 2)) : waveVelocity2D p =
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then Real.exp (-p.1) * Real.sin (p.2 0) else 0) := rfl

/-- The damped wave perturbation density `waveDensity2D` is non-constant. -/
theorem waveDensity2D_nonconst : waveDensity2D (0, 0) ≠ waveDensity2D (1, 0) := by
  simp only [waveDensity2D_def, neg_zero, Real.exp_zero, PiLp.zero_apply,
    Real.cos_zero, mul_one, ne_eq]
  exact ne_of_gt (Real.exp_lt_one_iff.mpr (by norm_num))

/-- Non-constant coupled $C^\infty$ acoustic-viscous damped wave witness solving
`IsLinearizedHM2Solution` about $(\rho_0, \mathbf{u}_0) = (1, \mathbf{0})$ with
$R = T = 1$, $\alpha = 1$, $\hat{\tau} = 2/5$. -/
theorem isLinearizedHM2Solution_wave2D {Ω : Set (ℝ × EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) :
    IsLinearizedHM2Solution 1 (2 / 5) 1 1 1 (0 : EuclideanSpace ℝ (Fin 2)) Ω
      waveDensity2D waveVelocity2D := by
  have hρ₁_cd : ContDiff ℝ 2 waveDensity2D :=
    (Real.contDiff_exp.comp contDiff_fst.neg).mul (Real.contDiff_cos.comp
      ((contDiff_piLp_apply (𝕜 := ℝ) (n := 2) 2 (i := (0 : Fin 2))).comp contDiff_snd))
  have hu₀_cd : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-p.1) * Real.sin (p.2 0)) :=
    (Real.contDiff_exp.comp contDiff_fst.neg).mul (Real.contDiff_sin.comp
      ((contDiff_piLp_apply (𝕜 := ℝ) (n := 2) 2 (i := (0 : Fin 2))).comp contDiff_snd))
  have hu₁_cd : ContDiff ℝ 2 waveVelocity2D := by
    refine (contDiff_piLp 2).2 fun i ↦ ?_
    match i with | 0 => exact hu₀_cd | 1 => exact contDiff_const
  have hρ_sp : ∀ (l : Fin 2) (p : ℝ × EuclideanSpace ℝ (Fin 2)),
      spacePartial l waveDensity2D p =
        if l = 0 then -Real.exp (-p.1) * Real.sin (p.2 0) else 0 := fun l p ↦ by
    have h := spacePartial_exp_trig_2d 0 l (-1) 1 p
      (by simpa using Real.hasDerivAt_cos (p.2 0))
    simp only [neg_one_mul, one_mul] at h
    rw [show waveDensity2D = fun q ↦ Real.exp (-q.1) * Real.cos (q.2 0) from rfl, h]
    split_ifs <;> ring
  have hu_sp : ∀ (i l : Fin 2) (p : ℝ × EuclideanSpace ℝ (Fin 2)),
      spacePartial l (fun q ↦ waveVelocity2D q i) p =
        if i = 0 ∧ l = 0 then waveDensity2D p else 0 := fun i l p ↦ by
    match i with
    | 0 => simpa [waveVelocity2D, waveDensity2D] using
        spacePartial_exp_trig_2d 0 l (-1) 1 p (by simpa using Real.hasDerivAt_sin (p.2 0))
    | 1 => rw [show (fun q ↦ waveVelocity2D q 1) = fun _ ↦ 0 from rfl, spacePartial_const]; simp
  have hdiv : ∀ p, spaceDiv waveVelocity2D p = waveDensity2D p := fun p ↦ by
    simp [spaceDiv_def, hu_sp]
  have hdt_exp : ∀ (c : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 2)),
      timeDeriv (fun q ↦ Real.exp (-q.1) * c) p = -Real.exp (-p.1) * c := fun c p ↦ by
    have he := ((Real.hasDerivAt_exp (-p.1)).comp p.1 (hasDerivAt_neg p.1)).mul_const c
    rw [timeDeriv_def, show (fun s ↦ Real.exp (-(s, p.2).1) * c) =
      fun s ↦ (Real.exp ∘ Neg.neg) s * c from rfl, he.deriv]; ring
  refine ⟨zero_le_one, hΩ, hρ₁_cd.contDiffOn, hu₁_cd.contDiffOn,
    fun p _ ↦ by
      have hdt0 : timeDeriv waveDensity2D p = -Real.exp (-p.1) * Real.cos (p.2 0) :=
        hdt_exp (Real.cos (p.2 0)) p
      simp [linearizedHM2MassResidual_def, waveDensity2D, hdt0, hdiv p],
    fun p _ ↦ ?_⟩
  have hu_dt : timeDeriv waveVelocity2D p =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -waveVelocity2D p 0 else 0) := by
    ext i; rw [timeDeriv_coord (hu₁_cd.differentiable (by norm_num) p) i]
    match i with
    | 0 =>
      rw [timeDeriv_def, show (fun s ↦ (waveVelocity2D (s, p.2)).ofLp 0) =
          fun s ↦ Real.exp (-s) * Real.sin (p.2 0) from rfl]
      simpa [waveVelocity2D, timeDeriv_def] using hdt_exp (Real.sin (p.2 0)) p
    | 1 => simp [timeDeriv_def, waveVelocity2D]
  have htau_val : hmmTau 1 (2 / 5) = 2 / 5 := by simp [hmmTau_def]
  have hstress_div : tensorDiv (linearizedHM2Stress (hmmTau 1 (2 / 5)) 1 1 1 0
      waveDensity2D waveVelocity2D) p =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -2 * waveVelocity2D p 0 else 0) := by
    ext i; rw [tensorDiv_apply, Fin.sum_univ_two]
    have hρ_da := hρ₁_cd.differentiable (by norm_num) p
    match i with
    | 0 =>
      rw [show (fun q ↦ linearizedHM2Stress (hmmTau 1 (2 / 5)) 1 1 1 0
          waveDensity2D waveVelocity2D q 0 0) = fun q ↦ (2 : ℝ) • waveDensity2D q from by
          ext q; simp only [linearizedHM2Stress_apply, htau_val, hu_sp, hdiv, inner_zero_left,
            add_zero]; norm_num; ring,
        show (fun q ↦ linearizedHM2Stress (hmmTau 1 (2 / 5)) 1 1 1 0
          waveDensity2D waveVelocity2D q 0 1) = fun _ ↦ 0 from by
          ext q; simp [linearizedHM2Stress_apply, hu_sp],
        spacePartial_const, add_zero, spacePartial_const_smul 0 (2 : ℝ) hρ_da, hρ_sp 0 p]
      simp [waveVelocity2D]
    | 1 =>
      rw [show (fun q ↦ linearizedHM2Stress (hmmTau 1 (2 / 5)) 1 1 1 0
          waveDensity2D waveVelocity2D q 1 0) = fun _ ↦ 0 from by
          ext q; simp [linearizedHM2Stress_apply, hu_sp],
        show (fun q ↦ linearizedHM2Stress (hmmTau 1 (2 / 5)) 1 1 1 0
          waveDensity2D waveVelocity2D q 1 1) = fun q ↦ (2 / 5 : ℝ) • waveDensity2D q from by
          ext q; simp only [linearizedHM2Stress_apply, htau_val, hu_sp, hdiv, inner_zero_left,
            add_zero, smul_eq_mul]; norm_num,
        spacePartial_const, zero_add, spacePartial_const_smul 1 (2 / 5) hρ_da, hρ_sp 1 p]
      simp
  rw [linearizedHM2MomentumResidual_def, hu_dt, hstress_div]
  ext i; fin_cases i
  · simp [directionalAdvection_apply, spaceGrad_apply, hρ_sp, waveVelocity2D]; ring
  · simp [directionalAdvection_apply, spaceGrad_apply, hρ_sp]

end WaveWitness

end Papers.arxiv_2202_00327
