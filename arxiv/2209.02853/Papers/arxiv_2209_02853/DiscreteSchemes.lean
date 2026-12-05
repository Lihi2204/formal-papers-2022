module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Carter, Daozhi Han, Nan Jiang, "Second
   Order, Unconditionally Stable, Linear Ensemble Algorithms for the Magnetohydrodynamics
   Equations", arXiv:2209.02853, https://arxiv.org/abs/2209.02853, DOI:
   https://doi.org/10.1007/s10915-022-02091-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02853.Defs
public import PaperLib.Analysis.PDE.SteadyNavierStokes.StokesAgmon
public import PaperLib.Analysis.PDE.SteadyNavierStokes.TemamForm

/-!
# Weak Formulation and Finite-Element Discrete Schemes for Ensemble MHD

Under standard Lean axioms, this module formalizes the continuous weak MHD formulation and the
three full finite-element discretizations in John Carter, Daozhi Han, and Nan Jiang, *"Second
Order, Unconditionally Stable, Linear Ensemble Algorithms for the Magnetohydrodynamics
Equations"* (`arXiv:2209.02853`).

## Main definitions
- `IsWeakMHDState`, `IsWeakMHDSolution`: weak formulation of the full MHD equations on
  `SobolevH10Vec Ω` and `l2ZeroMeanSubmodule Ω` (Section 2).
- `IsAlgoCNDStep`: full finite-element Crank–Nicolson GPAV ensemble step (Algorithm 3).
- `IsAlgoBDFDStep`: full finite-element BDF2 GPAV ensemble step (Algorithm 4).
- `IsPrimitiveStep`: traditional semi-implicit comparison scheme (Section 5.3).
-/

public section

noncomputable section

namespace Papers.arxiv_2209_02853

open Bornology Filter MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.PDE NumericalAnalysis
open scoped InnerProductSpace SobolevVec

section Helpers

/-- Squared `velocityGradForm` norm matches the diagonal Galerkin gradient form. -/
theorem galerkinGradForm_self_eq_formNorm_sq {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (w : Xh) :
    galerkinGradForm Xh w w = formNorm (velocityGradForm Ω) w.1 ^ 2 := by
  rw [galerkinGradForm_apply, velocityGradForm_apply, real_inner_self_eq_norm_sq,
    formNorm_velocityGradForm_eq]

/-- Discrete divergence-free elements pair to zero against every test pressure in `Qh`. -/
theorem divPressureBilin_eq_zero_of_mem_discretelyDivFree {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {u : Xh} (hu : u ∈ discretelyDivFreeSubmodule Xh Qh) (q : Qh) :
    divPressureBilin Ω u.1 q.1 = 0 := by
  rw [divPressureBilin_apply, neg_eq_zero]
  exact (mem_discretelyDivFreeSubmodule_iff Xh Qh u).mp hu q.1 q.2

/-- Crank–Nicolson midpoint averages of discretely divergence-free velocities pair to zero
with midpoint pressures in `Qh`. -/
theorem divPressureBilin_cnAvg_eq_zero {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {u₀ u₁ : Xh} (hu₀ : u₀ ∈ discretelyDivFreeSubmodule Xh Qh)
    (hu₁ : u₁ ∈ discretelyDivFreeSubmodule Xh Qh) (q₀ q₁ : Qh) :
    divPressureBilin Ω (cnAvg u₀ u₁).1 (cnAvg q₀ q₁).1 = 0 := by
  have hmem : cnAvg u₀ u₁ ∈ discretelyDivFreeSubmodule Xh Qh := by
    rw [cnAvg_apply]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ hu₀ hu₁)
  exact divPressureBilin_eq_zero_of_mem_discretelyDivFree hmem (cnAvg q₀ q₁)

end Helpers

section WeakMHD

/-- Pointwise-in-time weak formulation of the MHD equations on `(SobolevH10Vec Ω,
l2ZeroMeanSubmodule Ω)` (Section 2), normalizing the print typo `γ_j (∇ u_j, ∇ χ)` to
`γ_j (∇ B_j, ∇ χ)` matching the strong PDE. -/
def IsWeakMHDState {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (s νj γj : ℝ) (f gCurl : L2Vec Ω)
    (u : SobolevH10Vec Ω) (uDeriv : L2Vec Ω)
    (B : SobolevH10Vec Ω) (BDeriv : L2Vec Ω)
    (p lam : l2ZeroMeanSubmodule Ω) : Prop :=
  (∀ v : SobolevH10Vec Ω,
    ⟪uDeriv, sobolevH10VecValueL v⟫_ℝ + temamTrilinearForm hb hd1 hd3 u u v -
        s * temamTrilinearForm hb hd1 hd3 B B v + νj * velocityGradForm Ω u v +
        divPressureBilin Ω v p =
      ⟪f, sobolevH10VecValueL v⟫_ℝ) ∧
  (∀ l : l2ZeroMeanSubmodule Ω, divPressureBilin Ω u l = 0) ∧
  (∀ χ : SobolevH10Vec Ω,
    ⟪BDeriv, sobolevH10VecValueL χ⟫_ℝ + temamTrilinearForm hb hd1 hd3 u B χ -
        temamTrilinearForm hb hd1 hd3 B u χ + γj * velocityGradForm Ω B χ +
        divPressureBilin Ω χ lam =
      ⟪gCurl, sobolevH10VecValueL χ⟫_ℝ) ∧
  (∀ ψ : l2ZeroMeanSubmodule Ω, divPressureBilin Ω B ψ = 0)

@[grind =]
theorem isWeakMHDState_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (s νj γj : ℝ) (f gCurl : L2Vec Ω)
    (u : SobolevH10Vec Ω) (uDeriv : L2Vec Ω)
    (B : SobolevH10Vec Ω) (BDeriv : L2Vec Ω)
    (p lam : l2ZeroMeanSubmodule Ω) :
    IsWeakMHDState hb hd1 hd3 s νj γj f gCurl u uDeriv B BDeriv p lam ↔
      (∀ v : SobolevH10Vec Ω,
        ⟪uDeriv, sobolevH10VecValueL v⟫_ℝ + temamTrilinearForm hb hd1 hd3 u u v -
            s * temamTrilinearForm hb hd1 hd3 B B v + νj * velocityGradForm Ω u v +
            divPressureBilin Ω v p =
          ⟪f, sobolevH10VecValueL v⟫_ℝ) ∧
      (∀ l : l2ZeroMeanSubmodule Ω, divPressureBilin Ω u l = 0) ∧
      (∀ χ : SobolevH10Vec Ω,
        ⟪BDeriv, sobolevH10VecValueL χ⟫_ℝ + temamTrilinearForm hb hd1 hd3 u B χ -
            temamTrilinearForm hb hd1 hd3 B u χ + γj * velocityGradForm Ω B χ +
            divPressureBilin Ω χ lam =
          ⟪gCurl, sobolevH10VecValueL χ⟫_ℝ) ∧
      (∀ ψ : l2ZeroMeanSubmodule Ω, divPressureBilin Ω B ψ = 0) := by
  rfl

theorem IsWeakMHDState.u_momentum {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3} {s νj γj : ℝ} {f gCurl : L2Vec Ω}
    {u : SobolevH10Vec Ω} {uDeriv : L2Vec Ω} {B : SobolevH10Vec Ω} {BDeriv : L2Vec Ω}
    {p lam : l2ZeroMeanSubmodule Ω}
    (h : IsWeakMHDState hb hd1 hd3 s νj γj f gCurl u uDeriv B BDeriv p lam) :
    ∀ v : SobolevH10Vec Ω,
      ⟪uDeriv, sobolevH10VecValueL v⟫_ℝ + temamTrilinearForm hb hd1 hd3 u u v -
          s * temamTrilinearForm hb hd1 hd3 B B v + νj * velocityGradForm Ω u v +
          divPressureBilin Ω v p =
        ⟪f, sobolevH10VecValueL v⟫_ℝ :=
  ((isWeakMHDState_iff hb hd1 hd3 s νj γj f gCurl u uDeriv B BDeriv p lam).mp h).1

theorem IsWeakMHDState.u_divfree {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3} {s νj γj : ℝ} {f gCurl : L2Vec Ω}
    {u : SobolevH10Vec Ω} {uDeriv : L2Vec Ω} {B : SobolevH10Vec Ω} {BDeriv : L2Vec Ω}
    {p lam : l2ZeroMeanSubmodule Ω}
    (h : IsWeakMHDState hb hd1 hd3 s νj γj f gCurl u uDeriv B BDeriv p lam) :
    ∀ l : l2ZeroMeanSubmodule Ω, divPressureBilin Ω u l = 0 :=
  ((isWeakMHDState_iff hb hd1 hd3 s νj γj f gCurl u uDeriv B BDeriv p lam).mp h).2.1

theorem IsWeakMHDState.B_induction {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3} {s νj γj : ℝ} {f gCurl : L2Vec Ω}
    {u : SobolevH10Vec Ω} {uDeriv : L2Vec Ω} {B : SobolevH10Vec Ω} {BDeriv : L2Vec Ω}
    {p lam : l2ZeroMeanSubmodule Ω}
    (h : IsWeakMHDState hb hd1 hd3 s νj γj f gCurl u uDeriv B BDeriv p lam) :
    ∀ χ : SobolevH10Vec Ω,
      ⟪BDeriv, sobolevH10VecValueL χ⟫_ℝ + temamTrilinearForm hb hd1 hd3 u B χ -
          temamTrilinearForm hb hd1 hd3 B u χ + γj * velocityGradForm Ω B χ +
          divPressureBilin Ω χ lam =
        ⟪gCurl, sobolevH10VecValueL χ⟫_ℝ :=
  ((isWeakMHDState_iff hb hd1 hd3 s νj γj f gCurl u uDeriv B BDeriv p lam).mp h).2.2.1

theorem IsWeakMHDState.B_divfree {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3} {s νj γj : ℝ} {f gCurl : L2Vec Ω}
    {u : SobolevH10Vec Ω} {uDeriv : L2Vec Ω} {B : SobolevH10Vec Ω} {BDeriv : L2Vec Ω}
    {p lam : l2ZeroMeanSubmodule Ω}
    (h : IsWeakMHDState hb hd1 hd3 s νj γj f gCurl u uDeriv B BDeriv p lam) :
    ∀ ψ : l2ZeroMeanSubmodule Ω, divPressureBilin Ω B ψ = 0 :=
  ((isWeakMHDState_iff hb hd1 hd3 s νj γj f gCurl u uDeriv B BDeriv p lam).mp h).2.2.2

theorem IsWeakMHDState.u_mem_solenoidal {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3} {s νj γj : ℝ} {f gCurl : L2Vec Ω}
    {u : SobolevH10Vec Ω} {uDeriv : L2Vec Ω} {B : SobolevH10Vec Ω} {BDeriv : L2Vec Ω}
    {p lam : l2ZeroMeanSubmodule Ω}
    (h : IsWeakMHDState hb hd1 hd3 s νj γj f gCurl u uDeriv B BDeriv p lam) :
    u ∈ solenoidalH10Submodule Ω :=
  (mem_solenoidalH10Submodule_iff_divPressureBilin_eq_zero hb u).mpr h.u_divfree

theorem IsWeakMHDState.B_mem_solenoidal {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3} {s νj γj : ℝ} {f gCurl : L2Vec Ω}
    {u : SobolevH10Vec Ω} {uDeriv : L2Vec Ω} {B : SobolevH10Vec Ω} {BDeriv : L2Vec Ω}
    {p lam : l2ZeroMeanSubmodule Ω}
    (h : IsWeakMHDState hb hd1 hd3 s νj γj f gCurl u uDeriv B BDeriv p lam) :
    B ∈ solenoidalH10Submodule Ω :=
  (mem_solenoidalH10Submodule_iff_divPressureBilin_eq_zero hb B).mpr h.B_divfree

/-- Equivalence between `IsWeakMHDState` and the literal convective weak form using
`sobolevConvectiveForm` when `u` and `B` are weakly divergence-free. -/
theorem isWeakMHDState_iff_convective {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (s νj γj : ℝ) (f gCurl : L2Vec Ω)
    (u : SobolevH10Vec Ω) (uDeriv : L2Vec Ω)
    (B : SobolevH10Vec Ω) (BDeriv : L2Vec Ω)
    (p lam : l2ZeroMeanSubmodule Ω) :
    IsWeakMHDState hb hd1 hd3 s νj γj f gCurl u uDeriv B BDeriv p lam ↔
      (∀ v : SobolevH10Vec Ω,
        ⟪uDeriv, sobolevH10VecValueL v⟫_ℝ + sobolevConvectiveForm hb hd1 hd3 u u v -
            s * sobolevConvectiveForm hb hd1 hd3 B B v + νj * velocityGradForm Ω u v +
            divPressureBilin Ω v p =
          ⟪f, sobolevH10VecValueL v⟫_ℝ) ∧
      (∀ l : l2ZeroMeanSubmodule Ω, divPressureBilin Ω u l = 0) ∧
      (∀ χ : SobolevH10Vec Ω,
        ⟪BDeriv, sobolevH10VecValueL χ⟫_ℝ + sobolevConvectiveForm hb hd1 hd3 u B χ -
            sobolevConvectiveForm hb hd1 hd3 B u χ + γj * velocityGradForm Ω B χ +
            divPressureBilin Ω χ lam =
          ⟪gCurl, sobolevH10VecValueL χ⟫_ℝ) ∧
      (∀ ψ : l2ZeroMeanSubmodule Ω, divPressureBilin Ω B ψ = 0) := by
  unfold IsWeakMHDState
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hu : u ∈ solenoidalH10Submodule Ω :=
      (mem_solenoidalH10Submodule_iff_divPressureBilin_eq_zero hb u).mpr h2
    have hB : B ∈ solenoidalH10Submodule Ω :=
      (mem_solenoidalH10Submodule_iff_divPressureBilin_eq_zero hb B).mpr h4
    refine ⟨fun v ↦ ?_, h2, fun χ ↦ ?_, h4⟩
    · simpa only [temamTrilinearForm_eq_convective_of_mem_solenoidal hb hd1 hd3 hu,
        temamTrilinearForm_eq_convective_of_mem_solenoidal hb hd1 hd3 hB] using h1 v
    · simpa only [temamTrilinearForm_eq_convective_of_mem_solenoidal hb hd1 hd3 hu,
        temamTrilinearForm_eq_convective_of_mem_solenoidal hb hd1 hd3 hB] using h3 χ
  · rintro ⟨h1, h2, h3, h4⟩
    have hu : u ∈ solenoidalH10Submodule Ω :=
      (mem_solenoidalH10Submodule_iff_divPressureBilin_eq_zero hb u).mpr h2
    have hB : B ∈ solenoidalH10Submodule Ω :=
      (mem_solenoidalH10Submodule_iff_divPressureBilin_eq_zero hb B).mpr h4
    refine ⟨fun v ↦ ?_, h2, fun χ ↦ ?_, h4⟩
    · simpa only [← temamTrilinearForm_eq_convective_of_mem_solenoidal hb hd1 hd3 hu,
        ← temamTrilinearForm_eq_convective_of_mem_solenoidal hb hd1 hd3 hB] using h1 v
    · simpa only [← temamTrilinearForm_eq_convective_of_mem_solenoidal hb hd1 hd3 hu,
        ← temamTrilinearForm_eq_convective_of_mem_solenoidal hb hd1 hd3 hB] using h3 χ

/-- Testing a weak MHD state against divergence-free test functions in
`solenoidalH10Submodule Ω` eliminates the pressure and Lagrange multiplier terms. -/
theorem isWeakMHDState_solenoidal_test {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3} {s νj γj : ℝ} {f gCurl : L2Vec Ω}
    {u : SobolevH10Vec Ω} {uDeriv : L2Vec Ω} {B : SobolevH10Vec Ω} {BDeriv : L2Vec Ω}
    {p lam : l2ZeroMeanSubmodule Ω}
    (h : IsWeakMHDState hb hd1 hd3 s νj γj f gCurl u uDeriv B BDeriv p lam) :
    let V := solenoidalH10Submodule Ω
    let uSol : V := ⟨u, h.u_mem_solenoidal⟩
    let BSol : V := ⟨B, h.B_mem_solenoidal⟩
    (∀ v : V,
      ⟪uDeriv, sobolevH10VecValueL v.1⟫_ℝ + galerkinTemamForm hb hd1 hd3 V uSol uSol v -
          s * galerkinTemamForm hb hd1 hd3 V BSol BSol v + νj * galerkinGradForm V uSol v =
        ⟪f, sobolevH10VecValueL v.1⟫_ℝ) ∧
    (∀ χ : V,
      ⟪BDeriv, sobolevH10VecValueL χ.1⟫_ℝ + galerkinTemamForm hb hd1 hd3 V uSol BSol χ -
          galerkinTemamForm hb hd1 hd3 V BSol uSol χ + γj * galerkinGradForm V BSol χ =
        ⟪gCurl, sobolevH10VecValueL χ.1⟫_ℝ) := by
  intro V uSol BSol
  constructor
  · intro v
    have hp : divPressureBilin Ω v.1 p = 0 :=
      (mem_solenoidalH10Submodule_iff_divPressureBilin_eq_zero hb v.1).mp v.2 p
    simpa only [galerkinTemamForm_apply, galerkinGradForm_apply, hp, add_zero] using
      h.u_momentum v.1
  · intro χ
    have hlam : divPressureBilin Ω χ.1 lam = 0 :=
      (mem_solenoidalH10Submodule_iff_divPressureBilin_eq_zero hb χ.1).mp χ.2 lam
    simpa only [galerkinTemamForm_apply, galerkinGradForm_apply, hlam, add_zero] using
      h.B_induction χ.1

/-- Weak MHD trajectory solution on `[0, T]` (Section 2). -/
def IsWeakMHDSolution {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (T s νj γj : ℝ)
    (f gCurl : ℝ → L2Vec Ω)
    (u : ℝ → SobolevH10Vec Ω) (uDeriv : ℝ → L2Vec Ω)
    (B : ℝ → SobolevH10Vec Ω) (BDeriv : ℝ → L2Vec Ω)
    (p lam : ℝ → l2ZeroMeanSubmodule Ω) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T,
    HasDerivWithinAt (fun τ ↦ sobolevH10VecValueL (u τ)) (uDeriv t) (Set.Icc 0 T) t ∧
    HasDerivWithinAt (fun τ ↦ sobolevH10VecValueL (B τ)) (BDeriv t) (Set.Icc 0 T) t ∧
    IsWeakMHDState hb hd1 hd3 s νj γj (f t) (gCurl t) (u t) (uDeriv t) (B t) (BDeriv t)
      (p t) (lam t)

@[grind =]
theorem isWeakMHDSolution_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (T s νj γj : ℝ)
    (f gCurl : ℝ → L2Vec Ω)
    (u : ℝ → SobolevH10Vec Ω) (uDeriv : ℝ → L2Vec Ω)
    (B : ℝ → SobolevH10Vec Ω) (BDeriv : ℝ → L2Vec Ω)
    (p lam : ℝ → l2ZeroMeanSubmodule Ω) :
    IsWeakMHDSolution hb hd1 hd3 T s νj γj f gCurl u uDeriv B BDeriv p lam ↔
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivWithinAt (fun τ ↦ sobolevH10VecValueL (u τ)) (uDeriv t) (Set.Icc 0 T) t ∧
        HasDerivWithinAt (fun τ ↦ sobolevH10VecValueL (B τ)) (BDeriv t) (Set.Icc 0 T) t ∧
        IsWeakMHDState hb hd1 hd3 s νj γj (f t) (gCurl t) (u t) (uDeriv t) (B t) (BDeriv t)
          (p t) (lam t) := by
  rfl

end WeakMHD

section AlgoCND

/-- Full finite-element Crank–Nicolson GPAV ensemble step (Algorithm 3), normalizing the
two print typos in the scalar equation (`∇ v_h → ∇ u^{n+1/2}_{j,h}` and
`\tilde{B}^{n+1}_{j,h} → \tilde{B}^{n+1/2}_{j,h}`). -/
def IsAlgoCNDStep {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    (gp : GPAVPair) (s C₀ dt α αM h : ℝ)
    (νBar νPrime γBar γPrime νj γj : ℝ)
    (fNextHalf gCurlNextHalf : L2Vec Ω) (bs : ℝ)
    (uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext : Xh)
    (pCurr pNext lamCurr lamNext : Qh)
    (rCurr rNext xi : ℝ) : Prop :=
  (∀ vh : Xh,
    galerkinL2Form Xh ((1 / dt) • (uNext - uCurr)) vh =
      -xi * galerkinTemamForm hb hd1 hd3 Xh uTilde uTilde vh +
        s * xi * galerkinTemamForm hb hd1 hd3 Xh BTilde BTilde vh -
        νBar * galerkinGradForm Xh (cnAvg uCurr uNext) vh -
        νPrime * galerkinGradForm Xh uTilde vh -
        divPressureBilin Ω vh.1 (cnAvg pCurr pNext).1 -
        α * h * galerkinGradForm Xh (uNext - uCurr) vh +
        ⟪fNextHalf, sobolevH10VecValueL vh.1⟫_ℝ) ∧
  uNext ∈ discretelyDivFreeSubmodule Xh Qh ∧
  (∀ χh : Xh,
    galerkinL2Form Xh ((1 / dt) • (BNext - BCurr)) χh =
      xi * galerkinTemamForm hb hd1 hd3 Xh BTilde uTilde χh -
        xi * galerkinTemamForm hb hd1 hd3 Xh uTilde BTilde χh -
        γBar * galerkinGradForm Xh (cnAvg BCurr BNext) χh -
        γPrime * galerkinGradForm Xh BTilde χh -
        divPressureBilin Ω χh.1 (cnAvg lamCurr lamNext).1 -
        αM * h * galerkinGradForm Xh (BNext - BCurr) χh +
        ⟪gCurlNextHalf, sobolevH10VecValueL χh.1⟫_ℝ) ∧
  BNext ∈ discretelyDivFreeSubmodule Xh Qh ∧
  xi = gp.F rNext / shiftedEnergy Ω s C₀ uBarNext.1 BBarNext.1 ∧
  (gp.F rNext - gp.F rCurr) / dt =
    galerkinL2Form Xh ((1 / dt) • (uNext - uCurr)) (cnAvg uCurr uNext) +
      s * galerkinL2Form Xh ((1 / dt) • (BNext - BCurr)) (cnAvg BCurr BNext) +
      xi * galerkinTemamForm hb hd1 hd3 Xh uTilde uTilde (cnAvg uCurr uNext) -
      s * xi * galerkinTemamForm hb hd1 hd3 Xh BTilde BTilde (cnAvg uCurr uNext) +
      νBar * formNorm (velocityGradForm Ω) (cnAvg uCurr uNext).1 ^ 2 +
      νPrime * galerkinGradForm Xh uTilde (cnAvg uCurr uNext) +
      divPressureBilin Ω (cnAvg uCurr uNext).1 (cnAvg pCurr pNext).1 +
      α * h * galerkinGradForm Xh (uNext - uCurr) (cnAvg uCurr uNext) -
      ⟪fNextHalf, sobolevH10VecValueL (cnAvg uCurr uNext).1⟫_ℝ -
      s * xi * galerkinTemamForm hb hd1 hd3 Xh BTilde uTilde (cnAvg BCurr BNext) +
      s * xi * galerkinTemamForm hb hd1 hd3 Xh uTilde BTilde (cnAvg BCurr BNext) +
      s * γBar * formNorm (velocityGradForm Ω) (cnAvg BCurr BNext).1 ^ 2 +
      s * γPrime * galerkinGradForm Xh BTilde (cnAvg BCurr BNext) +
      s * divPressureBilin Ω (cnAvg BCurr BNext).1 (cnAvg lamCurr lamNext).1 +
      s * αM * h * galerkinGradForm Xh (BNext - BCurr) (cnAvg BCurr BNext) -
      s * ⟪gCurlNextHalf, sobolevH10VecValueL (cnAvg BCurr BNext).1⟫_ℝ +
      xi * (-discreteDissipation Ω s νj γj (cnAvg uCurr uBarNext).1 (cnAvg BCurr BBarNext).1 +
        weakForcingPairing Ω s fNextHalf gCurlNextHalf
          (cnAvg uCurr uBarNext).1 (cnAvg BCurr BBarNext).1 bs) +
      (1 - xi) * |weakForcingPairing Ω s fNextHalf gCurlNextHalf
        (cnAvg uCurr uBarNext).1 (cnAvg BCurr BBarNext).1 bs|

@[grind =]
theorem isAlgoCNDStep_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    (gp : GPAVPair) (s C₀ dt α αM h : ℝ)
    (νBar νPrime γBar γPrime νj γj : ℝ)
    (fNextHalf gCurlNextHalf : L2Vec Ω) (bs : ℝ)
    (uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext : Xh)
    (pCurr pNext lamCurr lamNext : Qh)
    (rCurr rNext xi : ℝ) :
    IsAlgoCNDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
        fNextHalf gCurlNextHalf bs uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext
        pCurr pNext lamCurr lamNext rCurr rNext xi ↔
      (∀ vh : Xh,
        galerkinL2Form Xh ((1 / dt) • (uNext - uCurr)) vh =
          -xi * galerkinTemamForm hb hd1 hd3 Xh uTilde uTilde vh +
            s * xi * galerkinTemamForm hb hd1 hd3 Xh BTilde BTilde vh -
            νBar * galerkinGradForm Xh (cnAvg uCurr uNext) vh -
            νPrime * galerkinGradForm Xh uTilde vh -
            divPressureBilin Ω vh.1 (cnAvg pCurr pNext).1 -
            α * h * galerkinGradForm Xh (uNext - uCurr) vh +
            ⟪fNextHalf, sobolevH10VecValueL vh.1⟫_ℝ) ∧
      uNext ∈ discretelyDivFreeSubmodule Xh Qh ∧
      (∀ χh : Xh,
        galerkinL2Form Xh ((1 / dt) • (BNext - BCurr)) χh =
          xi * galerkinTemamForm hb hd1 hd3 Xh BTilde uTilde χh -
            xi * galerkinTemamForm hb hd1 hd3 Xh uTilde BTilde χh -
            γBar * galerkinGradForm Xh (cnAvg BCurr BNext) χh -
            γPrime * galerkinGradForm Xh BTilde χh -
            divPressureBilin Ω χh.1 (cnAvg lamCurr lamNext).1 -
            αM * h * galerkinGradForm Xh (BNext - BCurr) χh +
            ⟪gCurlNextHalf, sobolevH10VecValueL χh.1⟫_ℝ) ∧
      BNext ∈ discretelyDivFreeSubmodule Xh Qh ∧
      xi = gp.F rNext / shiftedEnergy Ω s C₀ uBarNext.1 BBarNext.1 ∧
      (gp.F rNext - gp.F rCurr) / dt =
        galerkinL2Form Xh ((1 / dt) • (uNext - uCurr)) (cnAvg uCurr uNext) +
          s * galerkinL2Form Xh ((1 / dt) • (BNext - BCurr)) (cnAvg BCurr BNext) +
          xi * galerkinTemamForm hb hd1 hd3 Xh uTilde uTilde (cnAvg uCurr uNext) -
          s * xi * galerkinTemamForm hb hd1 hd3 Xh BTilde BTilde (cnAvg uCurr uNext) +
          νBar * formNorm (velocityGradForm Ω) (cnAvg uCurr uNext).1 ^ 2 +
          νPrime * galerkinGradForm Xh uTilde (cnAvg uCurr uNext) +
          divPressureBilin Ω (cnAvg uCurr uNext).1 (cnAvg pCurr pNext).1 +
          α * h * galerkinGradForm Xh (uNext - uCurr) (cnAvg uCurr uNext) -
          ⟪fNextHalf, sobolevH10VecValueL (cnAvg uCurr uNext).1⟫_ℝ -
          s * xi * galerkinTemamForm hb hd1 hd3 Xh BTilde uTilde (cnAvg BCurr BNext) +
          s * xi * galerkinTemamForm hb hd1 hd3 Xh uTilde BTilde (cnAvg BCurr BNext) +
          s * γBar * formNorm (velocityGradForm Ω) (cnAvg BCurr BNext).1 ^ 2 +
          s * γPrime * galerkinGradForm Xh BTilde (cnAvg BCurr BNext) +
          s * divPressureBilin Ω (cnAvg BCurr BNext).1 (cnAvg lamCurr lamNext).1 +
          s * αM * h * galerkinGradForm Xh (BNext - BCurr) (cnAvg BCurr BNext) -
          s * ⟪gCurlNextHalf, sobolevH10VecValueL (cnAvg BCurr BNext).1⟫_ℝ +
          xi * (-discreteDissipation Ω s νj γj (cnAvg uCurr uBarNext).1
              (cnAvg BCurr BBarNext).1 +
            weakForcingPairing Ω s fNextHalf gCurlNextHalf
              (cnAvg uCurr uBarNext).1 (cnAvg BCurr BBarNext).1 bs) +
          (1 - xi) * |weakForcingPairing Ω s fNextHalf gCurlNextHalf
            (cnAvg uCurr uBarNext).1 (cnAvg BCurr BBarNext).1 bs| := by
  rfl

theorem IsAlgoCNDStep.algp1 {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {fNextHalf gCurlNextHalf : L2Vec Ω} {bs : ℝ}
    {uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext : Xh}
    {pCurr pNext lamCurr lamNext : Qh} {rCurr rNext xi : ℝ}
    (hstep : IsAlgoCNDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
      fNextHalf gCurlNextHalf bs uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext
      pCurr pNext lamCurr lamNext rCurr rNext xi) :
    ∀ vh : Xh,
      galerkinL2Form Xh ((1 / dt) • (uNext - uCurr)) vh =
        -xi * galerkinTemamForm hb hd1 hd3 Xh uTilde uTilde vh +
          s * xi * galerkinTemamForm hb hd1 hd3 Xh BTilde BTilde vh -
          νBar * galerkinGradForm Xh (cnAvg uCurr uNext) vh -
          νPrime * galerkinGradForm Xh uTilde vh -
          divPressureBilin Ω vh.1 (cnAvg pCurr pNext).1 -
          α * h * galerkinGradForm Xh (uNext - uCurr) vh +
          ⟪fNextHalf, sobolevH10VecValueL vh.1⟫_ℝ :=
  ((isAlgoCNDStep_iff hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
    fNextHalf gCurlNextHalf bs uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext
    pCurr pNext lamCurr lamNext rCurr rNext xi).mp hstep).1

theorem IsAlgoCNDStep.udivfree {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {fNextHalf gCurlNextHalf : L2Vec Ω} {bs : ℝ}
    {uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext : Xh}
    {pCurr pNext lamCurr lamNext : Qh} {rCurr rNext xi : ℝ}
    (hstep : IsAlgoCNDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
      fNextHalf gCurlNextHalf bs uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext
      pCurr pNext lamCurr lamNext rCurr rNext xi) :
    uNext ∈ discretelyDivFreeSubmodule Xh Qh :=
  ((isAlgoCNDStep_iff hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
    fNextHalf gCurlNextHalf bs uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext
    pCurr pNext lamCurr lamNext rCurr rNext xi).mp hstep).2.1

theorem IsAlgoCNDStep.algp2 {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {fNextHalf gCurlNextHalf : L2Vec Ω} {bs : ℝ}
    {uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext : Xh}
    {pCurr pNext lamCurr lamNext : Qh} {rCurr rNext xi : ℝ}
    (hstep : IsAlgoCNDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
      fNextHalf gCurlNextHalf bs uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext
      pCurr pNext lamCurr lamNext rCurr rNext xi) :
    ∀ χh : Xh,
      galerkinL2Form Xh ((1 / dt) • (BNext - BCurr)) χh =
        xi * galerkinTemamForm hb hd1 hd3 Xh BTilde uTilde χh -
          xi * galerkinTemamForm hb hd1 hd3 Xh uTilde BTilde χh -
          γBar * galerkinGradForm Xh (cnAvg BCurr BNext) χh -
          γPrime * galerkinGradForm Xh BTilde χh -
          divPressureBilin Ω χh.1 (cnAvg lamCurr lamNext).1 -
          αM * h * galerkinGradForm Xh (BNext - BCurr) χh +
          ⟪gCurlNextHalf, sobolevH10VecValueL χh.1⟫_ℝ :=
  ((isAlgoCNDStep_iff hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
    fNextHalf gCurlNextHalf bs uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext
    pCurr pNext lamCurr lamNext rCurr rNext xi).mp hstep).2.2.1

theorem IsAlgoCNDStep.bdivfree {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {fNextHalf gCurlNextHalf : L2Vec Ω} {bs : ℝ}
    {uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext : Xh}
    {pCurr pNext lamCurr lamNext : Qh} {rCurr rNext xi : ℝ}
    (hstep : IsAlgoCNDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
      fNextHalf gCurlNextHalf bs uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext
      pCurr pNext lamCurr lamNext rCurr rNext xi) :
    BNext ∈ discretelyDivFreeSubmodule Xh Qh :=
  ((isAlgoCNDStep_iff hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
    fNextHalf gCurlNextHalf bs uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext
    pCurr pNext lamCurr lamNext rCurr rNext xi).mp hstep).2.2.2.1

theorem IsAlgoCNDStep.xi_eq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {fNextHalf gCurlNextHalf : L2Vec Ω} {bs : ℝ}
    {uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext : Xh}
    {pCurr pNext lamCurr lamNext : Qh} {rCurr rNext xi : ℝ}
    (hstep : IsAlgoCNDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
      fNextHalf gCurlNextHalf bs uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext
      pCurr pNext lamCurr lamNext rCurr rNext xi) :
    xi = gp.F rNext / shiftedEnergy Ω s C₀ uBarNext.1 BBarNext.1 :=
  ((isAlgoCNDStep_iff hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
    fNextHalf gCurlNextHalf bs uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext
    pCurr pNext lamCurr lamNext rCurr rNext xi).mp hstep).2.2.2.2.1

theorem IsAlgoCNDStep.scalarEq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {fNextHalf gCurlNextHalf : L2Vec Ω} {bs : ℝ}
    {uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext : Xh}
    {pCurr pNext lamCurr lamNext : Qh} {rCurr rNext xi : ℝ}
    (hstep : IsAlgoCNDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
      fNextHalf gCurlNextHalf bs uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext
      pCurr pNext lamCurr lamNext rCurr rNext xi) :
    (gp.F rNext - gp.F rCurr) / dt =
      galerkinL2Form Xh ((1 / dt) • (uNext - uCurr)) (cnAvg uCurr uNext) +
        s * galerkinL2Form Xh ((1 / dt) • (BNext - BCurr)) (cnAvg BCurr BNext) +
        xi * galerkinTemamForm hb hd1 hd3 Xh uTilde uTilde (cnAvg uCurr uNext) -
        s * xi * galerkinTemamForm hb hd1 hd3 Xh BTilde BTilde (cnAvg uCurr uNext) +
        νBar * formNorm (velocityGradForm Ω) (cnAvg uCurr uNext).1 ^ 2 +
        νPrime * galerkinGradForm Xh uTilde (cnAvg uCurr uNext) +
        divPressureBilin Ω (cnAvg uCurr uNext).1 (cnAvg pCurr pNext).1 +
        α * h * galerkinGradForm Xh (uNext - uCurr) (cnAvg uCurr uNext) -
        ⟪fNextHalf, sobolevH10VecValueL (cnAvg uCurr uNext).1⟫_ℝ -
        s * xi * galerkinTemamForm hb hd1 hd3 Xh BTilde uTilde (cnAvg BCurr BNext) +
        s * xi * galerkinTemamForm hb hd1 hd3 Xh uTilde BTilde (cnAvg BCurr BNext) +
        s * γBar * formNorm (velocityGradForm Ω) (cnAvg BCurr BNext).1 ^ 2 +
        s * γPrime * galerkinGradForm Xh BTilde (cnAvg BCurr BNext) +
        s * divPressureBilin Ω (cnAvg BCurr BNext).1 (cnAvg lamCurr lamNext).1 +
        s * αM * h * galerkinGradForm Xh (BNext - BCurr) (cnAvg BCurr BNext) -
        s * ⟪gCurlNextHalf, sobolevH10VecValueL (cnAvg BCurr BNext).1⟫_ℝ +
        xi * (-discreteDissipation Ω s νj γj (cnAvg uCurr uBarNext).1
            (cnAvg BCurr BBarNext).1 +
          weakForcingPairing Ω s fNextHalf gCurlNextHalf
            (cnAvg uCurr uBarNext).1 (cnAvg BCurr BBarNext).1 bs) +
        (1 - xi) * |weakForcingPairing Ω s fNextHalf gCurlNextHalf
          (cnAvg uCurr uBarNext).1 (cnAvg BCurr BBarNext).1 bs| :=
  ((isAlgoCNDStep_iff hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
    fNextHalf gCurlNextHalf bs uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext
    pCurr pNext lamCurr lamNext rCurr rNext xi).mp hstep).2.2.2.2.2

theorem divPressureBilin_cnAvg_eq_zero_of_step {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {fNextHalf gCurlNextHalf : L2Vec Ω} {bs : ℝ}
    {uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext : Xh}
    {pCurr pNext lamCurr lamNext : Qh} {rCurr rNext xi : ℝ}
    (hstep : IsAlgoCNDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
      fNextHalf gCurlNextHalf bs uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext
      pCurr pNext lamCurr lamNext rCurr rNext xi)
    (huCurr : uCurr ∈ discretelyDivFreeSubmodule Xh Qh) :
    divPressureBilin Ω (cnAvg uCurr uNext).1 (cnAvg pCurr pNext).1 = 0 :=
  divPressureBilin_cnAvg_eq_zero huCurr hstep.udivfree pCurr pNext

theorem divPressureBilin_cnAvg_mag_eq_zero_of_step {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {fNextHalf gCurlNextHalf : L2Vec Ω} {bs : ℝ}
    {uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext : Xh}
    {pCurr pNext lamCurr lamNext : Qh} {rCurr rNext xi : ℝ}
    (hstep : IsAlgoCNDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
      fNextHalf gCurlNextHalf bs uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext
      pCurr pNext lamCurr lamNext rCurr rNext xi)
    (hBCurr : BCurr ∈ discretelyDivFreeSubmodule Xh Qh) :
    divPressureBilin Ω (cnAvg BCurr BNext).1 (cnAvg lamCurr lamNext).1 = 0 :=
  divPressureBilin_cnAvg_eq_zero hBCurr hstep.bdivfree lamCurr lamNext

end AlgoCND

section AlgoBDFD

/-- Full finite-element BDF2 GPAV ensemble step (Algorithm 4), normalizing the scalar ratio
index `n+1 → n+3/2` and the two scalar-equation print typos
(`∇ v_h → ∇ u^{n+1}_{j,h}` and `∇ χ_h → ∇ B^{n+1}_{j,h}`). -/
def IsAlgoBDFDStep {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    (gp : GPAVPair) (s C₀ dt α αM h : ℝ)
    (νBar νPrime γBar γPrime νj γj : ℝ)
    (fNext gCurlNext : L2Vec Ω) (bs : ℝ)
    (uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext : Xh)
    (pNext lamNext : Qh)
    (rStarCurr rStarNext xi : ℝ) : Prop :=
  (∀ vh : Xh,
    galerkinL2Form Xh (bdf2Diff dt uPrev uCurr uNext) vh =
      -xi * galerkinTemamForm hb hd1 hd3 Xh uTilde uTilde vh +
        s * xi * galerkinTemamForm hb hd1 hd3 Xh BTilde BTilde vh -
        νBar * galerkinGradForm Xh uNext vh -
        νPrime * galerkinGradForm Xh uTilde vh -
        divPressureBilin Ω vh.1 pNext.1 -
        α * h * galerkinGradForm Xh ((3 : ℝ) • uNext - (4 : ℝ) • uCurr + uPrev) vh +
        ⟪fNext, sobolevH10VecValueL vh.1⟫_ℝ) ∧
  uNext ∈ discretelyDivFreeSubmodule Xh Qh ∧
  (∀ χh : Xh,
    galerkinL2Form Xh (bdf2Diff dt BPrev BCurr BNext) χh =
      xi * galerkinTemamForm hb hd1 hd3 Xh BTilde uTilde χh -
        xi * galerkinTemamForm hb hd1 hd3 Xh uTilde BTilde χh -
        γBar * galerkinGradForm Xh BNext χh -
        γPrime * galerkinGradForm Xh BTilde χh -
        divPressureBilin Ω χh.1 lamNext.1 -
        αM * h * galerkinGradForm Xh ((3 : ℝ) • BNext - (4 : ℝ) • BCurr + BPrev) χh +
        ⟪gCurlNext, sobolevH10VecValueL χh.1⟫_ℝ) ∧
  BNext ∈ discretelyDivFreeSubmodule Xh Qh ∧
  xi = gp.F rStarNext / shiftedEnergy Ω s C₀ uBarHalfNext.1 BBarHalfNext.1 ∧
  (gp.F rStarNext - gp.F rStarCurr) / dt =
    galerkinL2Form Xh (bdf2Diff dt uPrev uCurr uNext) uNext +
      s * galerkinL2Form Xh (bdf2Diff dt BPrev BCurr BNext) BNext +
      xi * galerkinTemamForm hb hd1 hd3 Xh uTilde uTilde uNext -
      s * xi * galerkinTemamForm hb hd1 hd3 Xh BTilde BTilde uNext +
      νBar * formNorm (velocityGradForm Ω) uNext.1 ^ 2 +
      νPrime * galerkinGradForm Xh uTilde uNext +
      divPressureBilin Ω uNext.1 pNext.1 +
      α * h * galerkinGradForm Xh ((3 : ℝ) • uNext - (4 : ℝ) • uCurr + uPrev) uNext -
      ⟪fNext, sobolevH10VecValueL uNext.1⟫_ℝ -
      s * xi * galerkinTemamForm hb hd1 hd3 Xh BTilde uTilde BNext +
      s * xi * galerkinTemamForm hb hd1 hd3 Xh uTilde BTilde BNext +
      s * γBar * formNorm (velocityGradForm Ω) BNext.1 ^ 2 +
      s * γPrime * galerkinGradForm Xh BTilde BNext +
      s * divPressureBilin Ω BNext.1 lamNext.1 +
      s * αM * h * galerkinGradForm Xh ((3 : ℝ) • BNext - (4 : ℝ) • BCurr + BPrev) BNext -
      s * ⟪gCurlNext, sobolevH10VecValueL BNext.1⟫_ℝ +
      xi * (-discreteDissipation Ω s νj γj uBarNext.1 BBarNext.1 +
        weakForcingPairing Ω s fNext gCurlNext uBarNext.1 BBarNext.1 bs) +
      (1 - xi) * |weakForcingPairing Ω s fNext gCurlNext uBarNext.1 BBarNext.1 bs|

@[grind =]
theorem isAlgoBDFDStep_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    (gp : GPAVPair) (s C₀ dt α αM h : ℝ)
    (νBar νPrime γBar γPrime νj γj : ℝ)
    (fNext gCurlNext : L2Vec Ω) (bs : ℝ)
    (uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext : Xh)
    (pNext lamNext : Qh)
    (rStarCurr rStarNext xi : ℝ) :
    IsAlgoBDFDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
        fNext gCurlNext bs uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
        uBarNext BBarNext uBarHalfNext BBarHalfNext pNext lamNext rStarCurr rStarNext xi ↔
      (∀ vh : Xh,
        galerkinL2Form Xh (bdf2Diff dt uPrev uCurr uNext) vh =
          -xi * galerkinTemamForm hb hd1 hd3 Xh uTilde uTilde vh +
            s * xi * galerkinTemamForm hb hd1 hd3 Xh BTilde BTilde vh -
            νBar * galerkinGradForm Xh uNext vh -
            νPrime * galerkinGradForm Xh uTilde vh -
            divPressureBilin Ω vh.1 pNext.1 -
            α * h * galerkinGradForm Xh ((3 : ℝ) • uNext - (4 : ℝ) • uCurr + uPrev) vh +
            ⟪fNext, sobolevH10VecValueL vh.1⟫_ℝ) ∧
      uNext ∈ discretelyDivFreeSubmodule Xh Qh ∧
      (∀ χh : Xh,
        galerkinL2Form Xh (bdf2Diff dt BPrev BCurr BNext) χh =
          xi * galerkinTemamForm hb hd1 hd3 Xh BTilde uTilde χh -
            xi * galerkinTemamForm hb hd1 hd3 Xh uTilde BTilde χh -
            γBar * galerkinGradForm Xh BNext χh -
            γPrime * galerkinGradForm Xh BTilde χh -
            divPressureBilin Ω χh.1 lamNext.1 -
            αM * h * galerkinGradForm Xh ((3 : ℝ) • BNext - (4 : ℝ) • BCurr + BPrev) χh +
            ⟪gCurlNext, sobolevH10VecValueL χh.1⟫_ℝ) ∧
      BNext ∈ discretelyDivFreeSubmodule Xh Qh ∧
      xi = gp.F rStarNext / shiftedEnergy Ω s C₀ uBarHalfNext.1 BBarHalfNext.1 ∧
      (gp.F rStarNext - gp.F rStarCurr) / dt =
        galerkinL2Form Xh (bdf2Diff dt uPrev uCurr uNext) uNext +
          s * galerkinL2Form Xh (bdf2Diff dt BPrev BCurr BNext) BNext +
          xi * galerkinTemamForm hb hd1 hd3 Xh uTilde uTilde uNext -
          s * xi * galerkinTemamForm hb hd1 hd3 Xh BTilde BTilde uNext +
          νBar * formNorm (velocityGradForm Ω) uNext.1 ^ 2 +
          νPrime * galerkinGradForm Xh uTilde uNext +
          divPressureBilin Ω uNext.1 pNext.1 +
          α * h * galerkinGradForm Xh ((3 : ℝ) • uNext - (4 : ℝ) • uCurr + uPrev) uNext -
          ⟪fNext, sobolevH10VecValueL uNext.1⟫_ℝ -
          s * xi * galerkinTemamForm hb hd1 hd3 Xh BTilde uTilde BNext +
          s * xi * galerkinTemamForm hb hd1 hd3 Xh uTilde BTilde BNext +
          s * γBar * formNorm (velocityGradForm Ω) BNext.1 ^ 2 +
          s * γPrime * galerkinGradForm Xh BTilde BNext +
          s * divPressureBilin Ω BNext.1 lamNext.1 +
          s * αM * h * galerkinGradForm Xh ((3 : ℝ) • BNext - (4 : ℝ) • BCurr + BPrev) BNext -
          s * ⟪gCurlNext, sobolevH10VecValueL BNext.1⟫_ℝ +
          xi * (-discreteDissipation Ω s νj γj uBarNext.1 BBarNext.1 +
            weakForcingPairing Ω s fNext gCurlNext uBarNext.1 BBarNext.1 bs) +
          (1 - xi) * |weakForcingPairing Ω s fNext gCurlNext uBarNext.1 BBarNext.1 bs| := by
  rfl

theorem IsAlgoBDFDStep.algp1 {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {fNext gCurlNext : L2Vec Ω} {bs : ℝ}
    {uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext : Xh}
    {pNext lamNext : Qh} {rStarCurr rStarNext xi : ℝ}
    (hstep : IsAlgoBDFDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
      fNext gCurlNext bs uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext pNext lamNext rStarCurr rStarNext xi) :
    ∀ vh : Xh,
      galerkinL2Form Xh (bdf2Diff dt uPrev uCurr uNext) vh =
        -xi * galerkinTemamForm hb hd1 hd3 Xh uTilde uTilde vh +
          s * xi * galerkinTemamForm hb hd1 hd3 Xh BTilde BTilde vh -
          νBar * galerkinGradForm Xh uNext vh -
          νPrime * galerkinGradForm Xh uTilde vh -
          divPressureBilin Ω vh.1 pNext.1 -
          α * h * galerkinGradForm Xh ((3 : ℝ) • uNext - (4 : ℝ) • uCurr + uPrev) vh +
          ⟪fNext, sobolevH10VecValueL vh.1⟫_ℝ :=
  ((isAlgoBDFDStep_iff hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
    fNext gCurlNext bs uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
    uBarNext BBarNext uBarHalfNext BBarHalfNext pNext lamNext rStarCurr rStarNext xi).mp
    hstep).1

theorem IsAlgoBDFDStep.udivfree {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {fNext gCurlNext : L2Vec Ω} {bs : ℝ}
    {uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext : Xh}
    {pNext lamNext : Qh} {rStarCurr rStarNext xi : ℝ}
    (hstep : IsAlgoBDFDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
      fNext gCurlNext bs uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext pNext lamNext rStarCurr rStarNext xi) :
    uNext ∈ discretelyDivFreeSubmodule Xh Qh :=
  ((isAlgoBDFDStep_iff hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
    fNext gCurlNext bs uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
    uBarNext BBarNext uBarHalfNext BBarHalfNext pNext lamNext rStarCurr rStarNext xi).mp
    hstep).2.1

theorem IsAlgoBDFDStep.algp2 {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {fNext gCurlNext : L2Vec Ω} {bs : ℝ}
    {uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext : Xh}
    {pNext lamNext : Qh} {rStarCurr rStarNext xi : ℝ}
    (hstep : IsAlgoBDFDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
      fNext gCurlNext bs uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext pNext lamNext rStarCurr rStarNext xi) :
    ∀ χh : Xh,
      galerkinL2Form Xh (bdf2Diff dt BPrev BCurr BNext) χh =
        xi * galerkinTemamForm hb hd1 hd3 Xh BTilde uTilde χh -
          xi * galerkinTemamForm hb hd1 hd3 Xh uTilde BTilde χh -
          γBar * galerkinGradForm Xh BNext χh -
          γPrime * galerkinGradForm Xh BTilde χh -
          divPressureBilin Ω χh.1 lamNext.1 -
          αM * h * galerkinGradForm Xh ((3 : ℝ) • BNext - (4 : ℝ) • BCurr + BPrev) χh +
          ⟪gCurlNext, sobolevH10VecValueL χh.1⟫_ℝ :=
  ((isAlgoBDFDStep_iff hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
    fNext gCurlNext bs uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
    uBarNext BBarNext uBarHalfNext BBarHalfNext pNext lamNext rStarCurr rStarNext xi).mp
    hstep).2.2.1

theorem IsAlgoBDFDStep.bdivfree {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {fNext gCurlNext : L2Vec Ω} {bs : ℝ}
    {uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext : Xh}
    {pNext lamNext : Qh} {rStarCurr rStarNext xi : ℝ}
    (hstep : IsAlgoBDFDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
      fNext gCurlNext bs uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext pNext lamNext rStarCurr rStarNext xi) :
    BNext ∈ discretelyDivFreeSubmodule Xh Qh :=
  ((isAlgoBDFDStep_iff hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
    fNext gCurlNext bs uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
    uBarNext BBarNext uBarHalfNext BBarHalfNext pNext lamNext rStarCurr rStarNext xi).mp
    hstep).2.2.2.1

theorem IsAlgoBDFDStep.xi_eq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {fNext gCurlNext : L2Vec Ω} {bs : ℝ}
    {uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext : Xh}
    {pNext lamNext : Qh} {rStarCurr rStarNext xi : ℝ}
    (hstep : IsAlgoBDFDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
      fNext gCurlNext bs uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext pNext lamNext rStarCurr rStarNext xi) :
    xi = gp.F rStarNext / shiftedEnergy Ω s C₀ uBarHalfNext.1 BBarHalfNext.1 :=
  ((isAlgoBDFDStep_iff hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
    fNext gCurlNext bs uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
    uBarNext BBarNext uBarHalfNext BBarHalfNext pNext lamNext rStarCurr rStarNext xi).mp
    hstep).2.2.2.2.1

theorem IsAlgoBDFDStep.scalarEq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {fNext gCurlNext : L2Vec Ω} {bs : ℝ}
    {uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext : Xh}
    {pNext lamNext : Qh} {rStarCurr rStarNext xi : ℝ}
    (hstep : IsAlgoBDFDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
      fNext gCurlNext bs uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext pNext lamNext rStarCurr rStarNext xi) :
    (gp.F rStarNext - gp.F rStarCurr) / dt =
      galerkinL2Form Xh (bdf2Diff dt uPrev uCurr uNext) uNext +
        s * galerkinL2Form Xh (bdf2Diff dt BPrev BCurr BNext) BNext +
        xi * galerkinTemamForm hb hd1 hd3 Xh uTilde uTilde uNext -
        s * xi * galerkinTemamForm hb hd1 hd3 Xh BTilde BTilde uNext +
        νBar * formNorm (velocityGradForm Ω) uNext.1 ^ 2 +
        νPrime * galerkinGradForm Xh uTilde uNext +
        divPressureBilin Ω uNext.1 pNext.1 +
        α * h * galerkinGradForm Xh ((3 : ℝ) • uNext - (4 : ℝ) • uCurr + uPrev) uNext -
        ⟪fNext, sobolevH10VecValueL uNext.1⟫_ℝ -
        s * xi * galerkinTemamForm hb hd1 hd3 Xh BTilde uTilde BNext +
        s * xi * galerkinTemamForm hb hd1 hd3 Xh uTilde BTilde BNext +
        s * γBar * formNorm (velocityGradForm Ω) BNext.1 ^ 2 +
        s * γPrime * galerkinGradForm Xh BTilde BNext +
        s * divPressureBilin Ω BNext.1 lamNext.1 +
        s * αM * h * galerkinGradForm Xh ((3 : ℝ) • BNext - (4 : ℝ) • BCurr + BPrev) BNext -
        s * ⟪gCurlNext, sobolevH10VecValueL BNext.1⟫_ℝ +
        xi * (-discreteDissipation Ω s νj γj uBarNext.1 BBarNext.1 +
          weakForcingPairing Ω s fNext gCurlNext uBarNext.1 BBarNext.1 bs) +
        (1 - xi) * |weakForcingPairing Ω s fNext gCurlNext uBarNext.1 BBarNext.1 bs| :=
  ((isAlgoBDFDStep_iff hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
    fNext gCurlNext bs uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
    uBarNext BBarNext uBarHalfNext BBarHalfNext pNext lamNext rStarCurr rStarNext xi).mp
    hstep).2.2.2.2.2

end AlgoBDFD

section PrimitiveScheme

/-- Traditional semi-implicit primitive comparison finite-element scheme (Section 5.3),
normalizing the print typo `ν (∇ u^{n+1}_{j,h}, v_h)` to `ν (∇ u^{n+1}_{j,h}, ∇ v_h)`. -/
def IsPrimitiveStep {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    (s dt α αM h ν γ : ℝ) (fNext gCurlNext : L2Vec Ω)
    (uCurr uNext BCurr BNext : Xh) (pNext lamNext : Qh) : Prop :=
  (∀ vh : Xh,
    (1 / dt) * galerkinL2Form Xh uNext vh +
        ν * galerkinGradForm Xh uNext vh +
        α * h * galerkinGradForm Xh uNext vh +
        galerkinTemamForm hb hd1 hd3 Xh uCurr uNext vh -
        s * galerkinTemamForm hb hd1 hd3 Xh BCurr BNext vh +
        divPressureBilin Ω vh.1 pNext.1 =
      (1 / dt) * galerkinL2Form Xh uCurr vh +
        α * h * galerkinGradForm Xh uCurr vh +
        ⟪fNext, sobolevH10VecValueL vh.1⟫_ℝ) ∧
  uNext ∈ discretelyDivFreeSubmodule Xh Qh ∧
  (∀ χh : Xh,
    (1 / dt) * galerkinL2Form Xh BNext χh +
        γ * galerkinGradForm Xh BNext χh +
        αM * h * galerkinGradForm Xh BNext χh +
        galerkinTemamForm hb hd1 hd3 Xh uCurr BNext χh -
        galerkinTemamForm hb hd1 hd3 Xh BCurr uNext χh +
        divPressureBilin Ω χh.1 lamNext.1 =
      (1 / dt) * galerkinL2Form Xh BCurr χh +
        αM * h * galerkinGradForm Xh BCurr χh +
        ⟪gCurlNext, sobolevH10VecValueL χh.1⟫_ℝ) ∧
  BNext ∈ discretelyDivFreeSubmodule Xh Qh

@[grind =]
theorem isPrimitiveStep_iff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    (Xh : Submodule ℝ (SobolevH10Vec Ω)) (Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω))
    (s dt α αM h ν γ : ℝ) (fNext gCurlNext : L2Vec Ω)
    (uCurr uNext BCurr BNext : Xh) (pNext lamNext : Qh) :
    IsPrimitiveStep hb hd1 hd3 Xh Qh s dt α αM h ν γ fNext gCurlNext
        uCurr uNext BCurr BNext pNext lamNext ↔
      (∀ vh : Xh,
        (1 / dt) * galerkinL2Form Xh uNext vh +
            ν * galerkinGradForm Xh uNext vh +
            α * h * galerkinGradForm Xh uNext vh +
            galerkinTemamForm hb hd1 hd3 Xh uCurr uNext vh -
            s * galerkinTemamForm hb hd1 hd3 Xh BCurr BNext vh +
            divPressureBilin Ω vh.1 pNext.1 =
          (1 / dt) * galerkinL2Form Xh uCurr vh +
            α * h * galerkinGradForm Xh uCurr vh +
            ⟪fNext, sobolevH10VecValueL vh.1⟫_ℝ) ∧
      uNext ∈ discretelyDivFreeSubmodule Xh Qh ∧
      (∀ χh : Xh,
        (1 / dt) * galerkinL2Form Xh BNext χh +
            γ * galerkinGradForm Xh BNext χh +
            αM * h * galerkinGradForm Xh BNext χh +
            galerkinTemamForm hb hd1 hd3 Xh uCurr BNext χh -
            galerkinTemamForm hb hd1 hd3 Xh BCurr uNext χh +
            divPressureBilin Ω χh.1 lamNext.1 =
          (1 / dt) * galerkinL2Form Xh BCurr χh +
            αM * h * galerkinGradForm Xh BCurr χh +
            ⟪gCurlNext, sobolevH10VecValueL χh.1⟫_ℝ) ∧
      BNext ∈ discretelyDivFreeSubmodule Xh Qh := by
  rfl

theorem IsPrimitiveStep.primS1 {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {s dt α αM h ν γ : ℝ} {fNext gCurlNext : L2Vec Ω}
    {uCurr uNext BCurr BNext : Xh} {pNext lamNext : Qh}
    (hstep : IsPrimitiveStep hb hd1 hd3 Xh Qh s dt α αM h ν γ fNext gCurlNext
      uCurr uNext BCurr BNext pNext lamNext) :
    ∀ vh : Xh,
      (1 / dt) * galerkinL2Form Xh uNext vh +
          ν * galerkinGradForm Xh uNext vh +
          α * h * galerkinGradForm Xh uNext vh +
          galerkinTemamForm hb hd1 hd3 Xh uCurr uNext vh -
          s * galerkinTemamForm hb hd1 hd3 Xh BCurr BNext vh +
          divPressureBilin Ω vh.1 pNext.1 =
        (1 / dt) * galerkinL2Form Xh uCurr vh +
          α * h * galerkinGradForm Xh uCurr vh +
          ⟪fNext, sobolevH10VecValueL vh.1⟫_ℝ :=
  ((isPrimitiveStep_iff hb hd1 hd3 Xh Qh s dt α αM h ν γ fNext gCurlNext
    uCurr uNext BCurr BNext pNext lamNext).mp hstep).1

theorem IsPrimitiveStep.udivfree {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {s dt α αM h ν γ : ℝ} {fNext gCurlNext : L2Vec Ω}
    {uCurr uNext BCurr BNext : Xh} {pNext lamNext : Qh}
    (hstep : IsPrimitiveStep hb hd1 hd3 Xh Qh s dt α αM h ν γ fNext gCurlNext
      uCurr uNext BCurr BNext pNext lamNext) :
    uNext ∈ discretelyDivFreeSubmodule Xh Qh :=
  ((isPrimitiveStep_iff hb hd1 hd3 Xh Qh s dt α αM h ν γ fNext gCurlNext
    uCurr uNext BCurr BNext pNext lamNext).mp hstep).2.1

theorem IsPrimitiveStep.primS3 {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {s dt α αM h ν γ : ℝ} {fNext gCurlNext : L2Vec Ω}
    {uCurr uNext BCurr BNext : Xh} {pNext lamNext : Qh}
    (hstep : IsPrimitiveStep hb hd1 hd3 Xh Qh s dt α αM h ν γ fNext gCurlNext
      uCurr uNext BCurr BNext pNext lamNext) :
    ∀ χh : Xh,
      (1 / dt) * galerkinL2Form Xh BNext χh +
          γ * galerkinGradForm Xh BNext χh +
          αM * h * galerkinGradForm Xh BNext χh +
          galerkinTemamForm hb hd1 hd3 Xh uCurr BNext χh -
          galerkinTemamForm hb hd1 hd3 Xh BCurr uNext χh +
          divPressureBilin Ω χh.1 lamNext.1 =
        (1 / dt) * galerkinL2Form Xh BCurr χh +
          αM * h * galerkinGradForm Xh BCurr χh +
          ⟪gCurlNext, sobolevH10VecValueL χh.1⟫_ℝ :=
  ((isPrimitiveStep_iff hb hd1 hd3 Xh Qh s dt α αM h ν γ fNext gCurlNext
    uCurr uNext BCurr BNext pNext lamNext).mp hstep).2.2.1

theorem IsPrimitiveStep.bdivfree {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {s dt α αM h ν γ : ℝ} {fNext gCurlNext : L2Vec Ω}
    {uCurr uNext BCurr BNext : Xh} {pNext lamNext : Qh}
    (hstep : IsPrimitiveStep hb hd1 hd3 Xh Qh s dt α αM h ν γ fNext gCurlNext
      uCurr uNext BCurr BNext pNext lamNext) :
    BNext ∈ discretelyDivFreeSubmodule Xh Qh :=
  ((isPrimitiveStep_iff hb hd1 hd3 Xh Qh s dt α αM h ν γ fNext gCurlNext
    uCurr uNext BCurr BNext pNext lamNext).mp hstep).2.2.2

end PrimitiveScheme

end Papers.arxiv_2209_02853

end
