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

public import PaperLib.NumericalAnalysis.TimeIntegration.DIRKTableaus
public import Papers.arxiv_2202_00327.BGKDiscretization

/-!
# IMEX-RK `(eq:GIMEX)`/`(eq:GIMEX2)`, `ARS(2,2,2)`, Moment Decoupling, and Explicit Solvability

Formalization of the IMEX Runge–Kutta time integration (`ARS(2,2,2)` double Butcher tableau,
diagonally split formulation `(eq:GIMEX2)`, macroscopic moment decoupling `(mac)`, and explicit
solvability without nonlinear root-finding) for the 2D DVM-BGK system `(eq:DM1)` from Section 4.1
(`lines 880–941`) of `Hybrid_complex_fluids_submitted.tex`.
The asymptotic-preserving `τ → 0⁺` limit and WENO3 spatial coupling are formalized in
`Papers/arxiv_2202_00327/BGKWenoAP.lean`.

## Main declarations

- **`ARS(2,2,2)` tableau identification**:
  `Papers.arxiv_2202_00327.dirk2Nu_eq_one_sub_inv_sqrt_two`,
  `Papers.arxiv_2202_00327.ars222Tableau_matches_paper`.
- **General IMEX-RK DVM formulation `(eq:GIMEX)` / `(eq:GIMEX2)` and `(mac)` decoupling**:
  `Papers.arxiv_2202_00327.IsIMEXDVMStageStep`,
  `Papers.arxiv_2202_00327.isIMEXDVMStageStep_iff_diagSplit`,
  `Papers.arxiv_2202_00327.dvm_imex_moment_decoupling`,
  `Papers.arxiv_2202_00327.imexDVMStageExplicitPart`,
  `Papers.arxiv_2202_00327.dvm_imex_stage_closed_form`.
- **Explicit `ARS(2,2,2)` forward stages and unique solvability**:
  `Papers.arxiv_2202_00327.ars222Stage1Density`, `Papers.arxiv_2202_00327.ars222Stage1Momentum`,
  `Papers.arxiv_2202_00327.ars222Stage1Velocity`, `Papers.arxiv_2202_00327.ars222LimitingDensity`,
  `Papers.arxiv_2202_00327.ars222LimitingMomentum`,
  `Papers.arxiv_2202_00327.ars222DVMForwardStages`,
  `Papers.arxiv_2202_00327.ars222DVMForwardStages_zero`,
  `Papers.arxiv_2202_00327.ars222DVMForwardStages_one`,
  `Papers.arxiv_2202_00327.ars222DVMForwardStages_two`,
  `Papers.arxiv_2202_00327.dvm_ars222_explicit_stage_solution`,
  `Papers.arxiv_2202_00327.ars222_stage0_eq`, `Papers.arxiv_2202_00327.ars222_stage_last_eq`,
  `Papers.arxiv_2202_00327.ars222_stage1_moments_eq`,
  `Papers.arxiv_2202_00327.ars222_stage1_closed_form`.
- **Line 932 moment note (`\label{mac}`)**:
  `Papers.arxiv_2202_00327.IsLiteralLine932MomentIdentity`,
  `Papers.arxiv_2202_00327.erratum_line932_counterexample`.

## Source correspondence

Corresponds to Section 4.1 (`lines 880–941`) of `Hybrid_complex_fluids_submitted.tex`:
- `\label{eq:GIMEX}` & `\label{eq:GIMEX2}`: `ars222Tableau_matches_paper`, `IsIMEXDVMStageStep`,
  `isIMEXDVMStageStep_iff_diagSplit`, `dvm_imex_stage_closed_form`.
- `\label{mac}`: `dvm_imex_moment_decoupling`, `dvm_ars222_explicit_stage_solution`.

## Formalization notes

- **Line 932 (`\label{mac}`, `README.md#formalization-notes` §7)**: The paper prints
  $(\rho^{(i)}(\bm{x}), \bm{u}^{(i)}(\bm{x})) = \sum_{\bm{k}} (1, \bm{v}_{\bm{k}})
  F^{(i)}_{\bm{k}}(\bm{x})\, \Delta\bm{v}$, omitting $\rho^{(i)}$ on the second component.
  The physical moment vector is $(\rho^{(i)}, \rho^{(i)} \bm{u}^{(i)})$;
  `IsLiteralLine932MomentIdentity` and `erratum_line932_counterexample` record this discrepancy
  whenever $\rho \neq 1$ and momentum is nonzero.
-/

@[expose] public section

namespace Papers.arxiv_2202_00327

section IMEXDVM

/-- Equivalence between `dirk2Nu = 1 - √2 / 2` in `DIRKTableaus` and the paper's
$\gamma_1 = 1 - 1 / \sqrt{2}$ (`line 916`). -/
theorem dirk2Nu_eq_one_sub_inv_sqrt_two :
    dirk2Nu = 1 - 1 / Real.sqrt 2 := by
  rw [dirk2Nu_def]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hdiv : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
    rw [div_eq_div_iff (by norm_num) hsqrt_ne, one_mul, ← sq, hsq]
  rw [hdiv]

/-- Exact entrywise identification of `ars222Tableau` with the paper's double
Butcher tableau `ARS(2,2,2)` (`lines 900–916`, $\gamma_1 = \mathrm{dirk2Nu}$,
$\gamma_2 = \mathrm{ars222Delta} = 1 - 1 / (2\gamma_1)$), together with its node-consistency,
DIRK-explicitness, stiff accuracy, and order-2 IMEX properties. -/
theorem ars222Tableau_matches_paper :
    ars222Tableau.IsNodeConsistent ∧
    ars222Tableau.IsDIRKExplicit ∧
    ars222Tableau.IsStifflyAccurate ∧
    ars222Tableau.IsIMEXOrderTwo ∧
    ars222Delta = 1 - 1 / (2 * dirk2Nu) ∧
    (ars222Tableau.explicit.matrix 1 0 = dirk2Nu ∧
     ars222Tableau.explicit.matrix 2 0 = ars222Delta ∧
     ars222Tableau.explicit.matrix 2 1 = 1 - ars222Delta ∧
     ars222Tableau.explicit.weights 0 = ars222Delta ∧
     ars222Tableau.explicit.weights 1 = 1 - ars222Delta ∧
     ars222Tableau.explicit.weights 2 = 0) ∧
    (ars222Tableau.implicit.matrix 1 1 = dirk2Nu ∧
     ars222Tableau.implicit.matrix 2 1 = 1 - dirk2Nu ∧
     ars222Tableau.implicit.matrix 2 2 = dirk2Nu ∧
     ars222Tableau.implicit.weights 0 = 0 ∧
     ars222Tableau.implicit.weights 1 = 1 - dirk2Nu ∧
     ars222Tableau.implicit.weights 2 = dirk2Nu) := by
  refine ⟨ars222Tableau_isNodeConsistent,
    ars222Tableau_isDIRKExplicit,
    ars222Tableau_isStifflyAccurate,
    ars222Tableau_isIMEXOrderTwo,
    ars222Delta_def, ?_, ?_⟩ <;> simp

/-- General IMEX-RK stage and readout system `(eq:GIMEX)` (`lines 885–895`) for the DVM-BGK
model on velocity grid `K`, with spatial advection operator `advOp` and discrete equilibrium map
`eqM ρ u k`. -/
def IsIMEXDVMStageStep {s : ℕ} (T : IMEXButcherTableau s)
    (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2)) (τ dt : ℝ)
    (advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (F : Fin s → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (fNext : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ) : Prop :=
  (∀ i : Fin s, ∀ x, ∀ k ∈ K,
    F i x k = fn x k -
      dt * ∑ j : Fin s, T.explicit.matrix i j * advOp k (fun y ↦ F j y k) x +
      dt * ∑ j : Fin s, T.implicit.matrix i j * (1 / τ) *
        (eqM (dvmDensity K Δv (F j x)) (dvmVelocity K a Δv (F j x)) k - F j x k)) ∧
  (∀ x, ∀ k ∈ K,
    fNext x k = fn x k -
      dt * ∑ i : Fin s, T.explicit.weights i * advOp k (fun y ↦ F i y k) x +
      dt * ∑ i : Fin s, T.implicit.weights i * (1 / τ) *
        (eqM (dvmDensity K Δv (F i x)) (dvmVelocity K a Δv (F i x)) k - F i x k))

/-- Definitional unfolding of `IsIMEXDVMStageStep`. -/
lemma isIMEXDVMStageStep_def {s : ℕ} (T : IMEXButcherTableau s)
    (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2)) (τ dt : ℝ)
    (advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (F : Fin s → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (fNext : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ) :
    IsIMEXDVMStageStep T K a Δv τ dt advOp eqM fn F fNext =
      ((∀ i : Fin s, ∀ x, ∀ k ∈ K,
        F i x k = fn x k -
          dt * ∑ j : Fin s, T.explicit.matrix i j * advOp k (fun y ↦ F j y k) x +
          dt * ∑ j : Fin s, T.implicit.matrix i j * (1 / τ) *
            (eqM (dvmDensity K Δv (F j x)) (dvmVelocity K a Δv (F j x)) k - F j x k)) ∧
      (∀ x, ∀ k ∈ K,
        fNext x k = fn x k -
          dt * ∑ i : Fin s, T.explicit.weights i * advOp k (fun y ↦ F i y k) x +
          dt * ∑ i : Fin s, T.implicit.weights i * (1 / τ) *
            (eqM (dvmDensity K Δv (F i x)) (dvmVelocity K a Δv (F i x)) k - F i x k))) := rfl

/-- Characterization of `IsIMEXDVMStageStep`. -/
@[simp, grind =] lemma isIMEXDVMStageStep_iff {s : ℕ}
    {T : IMEXButcherTableau s}
    {K : Finset (ℤ × ℤ)} {a Δv : EuclideanSpace ℝ (Fin 2)} {τ dt : ℝ}
    {advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    {fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    {F : Fin s → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    {fNext : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ} :
    IsIMEXDVMStageStep T K a Δv τ dt advOp eqM fn F fNext ↔
      (∀ i : Fin s, ∀ x, ∀ k ∈ K,
        F i x k = fn x k -
          dt * ∑ j : Fin s, T.explicit.matrix i j * advOp k (fun y ↦ F j y k) x +
          dt * ∑ j : Fin s, T.implicit.matrix i j * (1 / τ) *
            (eqM (dvmDensity K Δv (F j x)) (dvmVelocity K a Δv (F j x)) k - F j x k)) ∧
      (∀ x, ∀ k ∈ K,
        fNext x k = fn x k -
          dt * ∑ i : Fin s, T.explicit.weights i * advOp k (fun y ↦ F i y k) x +
          dt * ∑ i : Fin s, T.implicit.weights i * (1 / τ) *
            (eqM (dvmDensity K Δv (F i x)) (dvmVelocity K a Δv (F i x)) k - F i x k)) :=
  Iff.rfl

private lemma sum_eq_diag_add_filter_lt_of_isDiagonallyImplicit {s : ℕ}
    {T : ButcherTableau s} (hDI : T.IsDiagonallyImplicit) (i : Fin s)
    {E : Type*} [AddCommMonoid E] [Module ℝ E] (g : Fin s → E) :
    (∑ j : Fin s, T.matrix i j • g j) =
      T.matrix i i • g i + ∑ j ∈ Finset.univ.filter (· < i), T.matrix i j • g j := by
  have hsub : (∑ j : Fin s, T.matrix i j • g j) =
      ∑ j ∈ Finset.univ.filter (· ≤ i), T.matrix i j • g j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    have hlt : i < j := lt_of_not_ge fun hle ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    rw [hDI i j hlt, zero_smul]
  have hpart : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
    ext j; simp [le_iff_eq_or_lt, eq_comm]
  rw [hsub, hpart, Finset.sum_insert (by simp)]

private lemma sum_eq_filter_lt_of_isExplicit {s : ℕ} {T : ButcherTableau s}
    (hE : T.IsExplicit) (i : Fin s) {E : Type*} [AddCommMonoid E] [Module ℝ E] (g : Fin s → E) :
    (∑ j : Fin s, T.matrix i j • g j) =
      ∑ j ∈ Finset.univ.filter (· < i), T.matrix i j • g j := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  have hle : i ≤ j := le_of_not_gt fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  rw [hE i j hle, zero_smul]

/-- Exact equivalence between the general IMEX formulation `(eq:GIMEX)` and the diagonally-split
stage formulation `(eq:GIMEX2)` (`lines 920–926`) whenever `T.IsDIRKExplicit`: the explicit sums
truncate to `j < i` and the implicit sum splits into `j < i` plus the diagonal term `a_{ii}`. -/
theorem isIMEXDVMStageStep_iff_diagSplit {s : ℕ}
    {T : IMEXButcherTableau s} (hDIRK : T.IsDIRKExplicit)
    (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2)) (τ dt : ℝ)
    (advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (F : Fin s → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (fNext : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ) :
    IsIMEXDVMStageStep T K a Δv τ dt advOp eqM fn F fNext ↔
      (∀ i : Fin s, ∀ x, ∀ k ∈ K,
        F i x k = fn x k -
          dt * ∑ j ∈ Finset.univ.filter (· < i),
            T.explicit.matrix i j * advOp k (fun y ↦ F j y k) x +
          dt * ∑ j ∈ Finset.univ.filter (· < i), T.implicit.matrix i j * (1 / τ) *
            (eqM (dvmDensity K Δv (F j x)) (dvmVelocity K a Δv (F j x)) k - F j x k) +
          dt * (T.implicit.matrix i i / τ) *
            (eqM (dvmDensity K Δv (F i x)) (dvmVelocity K a Δv (F i x)) k - F i x k)) ∧
      (∀ x, ∀ k ∈ K,
        fNext x k = fn x k -
          dt * ∑ i : Fin s, T.explicit.weights i * advOp k (fun y ↦ F i y k) x +
          dt * ∑ i : Fin s, T.implicit.weights i * (1 / τ) *
            (eqM (dvmDensity K Δv (F i x)) (dvmVelocity K a Δv (F i x)) k - F i x k)) := by
  have hI : T.implicit.IsDiagonallyImplicit := (IMEXButcherTableau.isDIRKExplicit_iff.mp hDIRK).1
  have hE : T.explicit.IsExplicit := (IMEXButcherTableau.isDIRKExplicit_iff.mp hDIRK).2
  rw [isIMEXDVMStageStep_iff]
  refine and_congr (forall_congr' fun i ↦ forall_congr' fun x ↦
    forall₂_congr fun k _ ↦ ?_) Iff.rfl
  have hexp :
      (∑ j : Fin s, T.explicit.matrix i j * advOp k (fun y ↦ F j y k) x) =
        ∑ j ∈ Finset.univ.filter (· < i),
          T.explicit.matrix i j * advOp k (fun y ↦ F j y k) x := by
    simpa [smul_eq_mul] using
      sum_eq_filter_lt_of_isExplicit hE i (fun j ↦ advOp k (fun y ↦ F j y k) x)
  have himp :
      (∑ j : Fin s, T.implicit.matrix i j * (1 / τ) *
          (eqM (dvmDensity K Δv (F j x)) (dvmVelocity K a Δv (F j x)) k - F j x k)) =
        T.implicit.matrix i i * (1 / τ) *
            (eqM (dvmDensity K Δv (F i x)) (dvmVelocity K a Δv (F i x)) k - F i x k) +
          ∑ j ∈ Finset.univ.filter (· < i), T.implicit.matrix i j * (1 / τ) *
            (eqM (dvmDensity K Δv (F j x)) (dvmVelocity K a Δv (F j x)) k - F j x k) := by
    have h := sum_eq_diag_add_filter_lt_of_isDiagonallyImplicit
      hI i (fun j ↦ (1 / τ) *
        (eqM (dvmDensity K Δv (F j x)) (dvmVelocity K a Δv (F j x)) k - F j x k))
    simpa [smul_eq_mul, mul_assoc] using h
  rw [hexp, himp]
  have hdiag :
      dt * (T.implicit.matrix i i * (1 / τ) *
          (eqM (dvmDensity K Δv (F i x)) (dvmVelocity K a Δv (F i x)) k - F i x k)) =
        dt * (T.implicit.matrix i i / τ) *
          (eqM (dvmDensity K Δv (F i x)) (dvmVelocity K a Δv (F i x)) k - F i x k) := by ring
  constructor <;> intro h <;> linarith

/-- **Macroscopic moment decoupling `(mac)` (`lines 929–938`)**: for ANY IMEX-RK tableau `T`
(and in particular `ARS(2,2,2)`), whenever the discrete equilibrium `eqM` preserves mass and
momentum (`IsDiscreteMaxwellianFor`), the implicit collision sums annihilate identically under
`dvmDensity` and `dvmMomentum`. Thus each stage's density and momentum `(ρ^{(i)}, ρ^{(i)} u^{(i)})`
depend strictly on the explicit history `j < i` (`T.explicit.IsExplicit`). -/
theorem dvm_imex_moment_decoupling {s : ℕ}
    {T : IMEXButcherTableau s} (hE : T.explicit.IsExplicit)
    {K : Finset (ℤ × ℤ)} {a Δv : EuclideanSpace ℝ (Fin 2)} {τ dt : ℝ}
    {advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    {fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    {F : Fin s → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    {fNext : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    (hcons : ∀ j : Fin s, ∀ x,
      IsDiscreteMaxwellianFor K a Δv
        (eqM (dvmDensity K Δv (F j x)) (dvmVelocity K a Δv (F j x))) (F j x))
    (hstep : IsIMEXDVMStageStep T K a Δv τ dt advOp eqM fn F fNext) :
    (∀ i : Fin s, ∀ x,
      dvmDensity K Δv (F i x) = dvmDensity K Δv (fn x) -
        dt * ∑ j ∈ Finset.univ.filter (· < i),
          T.explicit.matrix i j * dvmDensity K Δv (fun k ↦ advOp k (fun y ↦ F j y k) x)) ∧
    (∀ i : Fin s, ∀ x,
      dvmMomentum K a Δv (F i x) = dvmMomentum K a Δv (fn x) -
        dt • ∑ j ∈ Finset.univ.filter (· < i),
          T.explicit.matrix i j • dvmMomentum K a Δv (fun k ↦ advOp k (fun y ↦ F j y k) x)) ∧
    (∀ x,
      dvmDensity K Δv (fNext x) = dvmDensity K Δv (fn x) -
        dt * ∑ i : Fin s,
          T.explicit.weights i * dvmDensity K Δv (fun k ↦ advOp k (fun y ↦ F i y k) x)) ∧
    (∀ x,
      dvmMomentum K a Δv (fNext x) = dvmMomentum K a Δv (fn x) -
        dt • ∑ i : Fin s,
          T.explicit.weights i • dvmMomentum K a Δv (fun k ↦ advOp k (fun y ↦ F i y k) x)) := by
  have hdz : ∀ w : Fin s → ℝ, ∀ x,
      dvmDensity K Δv (fun k ↦ ∑ j : Fin s, w j * (1 / τ) *
        (eqM (dvmDensity K Δv (F j x)) (dvmVelocity K a Δv (F j x)) k - F j x k)) = 0 := by
    intro w x
    rw [dvmDensity_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp_rw [mul_assoc]
    rw [dvmDensity_smul, dvmDensity_smul, (hcons j x).density_sub_eq_zero, mul_zero, mul_zero]
  have hmz : ∀ w : Fin s → ℝ, ∀ x,
      dvmMomentum K a Δv (fun k ↦ ∑ j : Fin s, w j * (1 / τ) *
        (eqM (dvmDensity K Δv (F j x)) (dvmVelocity K a Δv (F j x)) k - F j x k)) = 0 := by
    intro w x
    rw [dvmMomentum_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp_rw [mul_assoc]
    rw [dvmMomentum_smul, dvmMomentum_smul, (hcons j x).momentum_sub_eq_zero, smul_zero,
      smul_zero]
  refine ⟨fun i x ↦ ?_, fun i x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hF : dvmDensity K Δv (F i x) = dvmDensity K Δv (fun k ↦ fn x k -
        dt * ∑ j : Fin s, T.explicit.matrix i j * advOp k (fun y ↦ F j y k) x +
        dt * ∑ j : Fin s, T.implicit.matrix i j * (1 / τ) *
          (eqM (dvmDensity K Δv (F j x)) (dvmVelocity K a Δv (F j x)) k - F j x k)) := by
      rw [dvmDensity_def, dvmDensity_def]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [hstep.1 i x k hk]
    rw [hF, dvmDensity_add, dvmDensity_sub, dvmDensity_smul, dvmDensity_sum, dvmDensity_smul,
      hdz, mul_zero, add_zero]
    simp_rw [dvmDensity_smul]
    simpa [smul_eq_mul] using congrArg (fun r ↦ dvmDensity K Δv (fn x) - dt * r)
      (sum_eq_filter_lt_of_isExplicit hE i
        (fun j ↦ dvmDensity K Δv (fun k ↦ advOp k (fun y ↦ F j y k) x)))
  · have hF : dvmMomentum K a Δv (F i x) = dvmMomentum K a Δv (fun k ↦ fn x k -
        dt * ∑ j : Fin s, T.explicit.matrix i j * advOp k (fun y ↦ F j y k) x +
        dt * ∑ j : Fin s, T.implicit.matrix i j * (1 / τ) *
          (eqM (dvmDensity K Δv (F j x)) (dvmVelocity K a Δv (F j x)) k - F j x k)) := by
      rw [dvmMomentum_def, dvmMomentum_def]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [hstep.1 i x k hk]
    rw [hF, dvmMomentum_add, dvmMomentum_sub, dvmMomentum_smul, dvmMomentum_sum, dvmMomentum_smul,
      hmz, smul_zero, add_zero]
    simp_rw [dvmMomentum_smul]
    rw [sum_eq_filter_lt_of_isExplicit hE i]
  · have hf : dvmDensity K Δv (fNext x) = dvmDensity K Δv (fun k ↦ fn x k -
        dt * ∑ i : Fin s, T.explicit.weights i * advOp k (fun y ↦ F i y k) x +
        dt * ∑ i : Fin s, T.implicit.weights i * (1 / τ) *
          (eqM (dvmDensity K Δv (F i x)) (dvmVelocity K a Δv (F i x)) k - F i x k)) := by
      rw [dvmDensity_def, dvmDensity_def]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [hstep.2 x k hk]
    rw [hf, dvmDensity_add, dvmDensity_sub, dvmDensity_smul, dvmDensity_sum, dvmDensity_smul,
      hdz, mul_zero, add_zero]
    simp_rw [dvmDensity_smul]
  · have hf : dvmMomentum K a Δv (fNext x) = dvmMomentum K a Δv (fun k ↦ fn x k -
        dt * ∑ i : Fin s, T.explicit.weights i * advOp k (fun y ↦ F i y k) x +
        dt * ∑ i : Fin s, T.implicit.weights i * (1 / τ) *
          (eqM (dvmDensity K Δv (F i x)) (dvmVelocity K a Δv (F i x)) k - F i x k)) := by
      rw [dvmMomentum_def, dvmMomentum_def]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [hstep.2 x k hk]
    rw [hf, dvmMomentum_add, dvmMomentum_sub, dvmMomentum_smul, dvmMomentum_sum, dvmMomentum_smul,
      hmz, smul_zero, add_zero]
    simp_rw [dvmMomentum_smul]

/-- The strictly lower-triangular explicit-plus-previous-stage right-hand side `R_i(x, k)` for
stage `i` of a diagonally split IMEX-RK DVM step. -/
noncomputable def imexDVMStageExplicitPart {s : ℕ} (T : IMEXButcherTableau s)
    (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2)) (τ dt : ℝ)
    (advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (F : Fin s → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (i : Fin s) (x : EuclideanSpace ℝ (Fin 2)) (k : ℤ × ℤ) : ℝ :=
  fn x k -
    dt * ∑ j ∈ Finset.univ.filter (· < i),
      T.explicit.matrix i j * advOp k (fun y ↦ F j y k) x +
    dt * ∑ j ∈ Finset.univ.filter (· < i),
      T.implicit.matrix i j * (1 / τ) *
        (eqM (dvmDensity K Δv (F j x)) (dvmVelocity K a Δv (F j x)) k - F j x k)

/-- Definitional unfolding of `imexDVMStageExplicitPart`. -/
lemma imexDVMStageExplicitPart_def {s : ℕ} (T : IMEXButcherTableau s)
    (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2)) (τ dt : ℝ)
    (advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (F : Fin s → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (i : Fin s) (x : EuclideanSpace ℝ (Fin 2)) (k : ℤ × ℤ) :
    imexDVMStageExplicitPart T K a Δv τ dt advOp eqM fn F i x k =
      fn x k -
        dt * ∑ j ∈ Finset.univ.filter (· < i),
          T.explicit.matrix i j * advOp k (fun y ↦ F j y k) x +
        dt * ∑ j ∈ Finset.univ.filter (· < i),
          T.implicit.matrix i j * (1 / τ) *
            (eqM (dvmDensity K Δv (F j x)) (dvmVelocity K a Δv (F j x)) k - F j x k) := rfl

/-- Closed-form diagonal inversion of stage `i` in `(eq:GIMEX2)`: whenever `T.IsDIRKExplicit`,
`τ ≠ 0`, and `τ + dt * T.implicit.matrix i i ≠ 0`, the stage equation for `F i x k` solves
linearly as `(τ * R_i + dt * a_{ii} * M^(i)) / (τ + dt * a_{ii})`. -/
theorem dvm_imex_stage_closed_form {s : ℕ}
    {T : IMEXButcherTableau s} (hDIRK : T.IsDIRKExplicit)
    {K : Finset (ℤ × ℤ)} {a Δv : EuclideanSpace ℝ (Fin 2)} {τ dt : ℝ}
    (hτ : τ ≠ 0) (hden : ∀ i : Fin s, τ + dt * T.implicit.matrix i i ≠ 0)
    {advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    {fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    {F : Fin s → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    {fNext : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    (hstep : IsIMEXDVMStageStep T K a Δv τ dt advOp eqM fn F fNext)
    (i : Fin s) (x : EuclideanSpace ℝ (Fin 2)) {k : ℤ × ℤ} (hk : k ∈ K) :
    F i x k =
      (τ * imexDVMStageExplicitPart T K a Δv τ dt advOp eqM fn F i x k +
        dt * T.implicit.matrix i i *
          eqM (dvmDensity K Δv (F i x)) (dvmVelocity K a Δv (F i x)) k) /
      (τ + dt * T.implicit.matrix i i) := by
  have hsplit := ((isIMEXDVMStageStep_iff_diagSplit hDIRK K a Δv τ dt advOp eqM fn F fNext).mp
    hstep).1 i x k hk
  rw [← imexDVMStageExplicitPart_def] at hsplit
  rw [eq_div_iff (hden i)]
  have h1 : F i x k * τ = imexDVMStageExplicitPart T K a Δv τ dt advOp eqM fn F i x k * τ +
      dt * T.implicit.matrix i i *
        (eqM (dvmDensity K Δv (F i x)) (dvmVelocity K a Δv (F i x)) k - F i x k) := by
    conv_lhs => rw [hsplit]
    field_simp [hτ]
  linarith

/-- Stage-1 explicit density `ρ^(1)(x)` of `ARS(2,2,2)` on DVM grid `K`. -/
noncomputable def ars222Stage1Density (K : Finset (ℤ × ℤ)) (Δv : EuclideanSpace ℝ (Fin 2)) (dt : ℝ)
    (advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dvmDensity K Δv (fn x) -
    dt * dirk2Nu * dvmDensity K Δv (fun m ↦ advOp m (fun y ↦ fn y m) x)

/-- Definitional unfolding of `ars222Stage1Density`. -/
lemma ars222Stage1Density_def (K : Finset (ℤ × ℤ)) (Δv : EuclideanSpace ℝ (Fin 2)) (dt : ℝ)
    (advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ars222Stage1Density K Δv dt advOp fn x =
      dvmDensity K Δv (fn x) -
        dt * dirk2Nu * dvmDensity K Δv (fun m ↦ advOp m (fun y ↦ fn y m) x) := rfl

/-- Stage-1 explicit momentum `(ρ u)^(1)(x)` of `ARS(2,2,2)` on DVM grid `K`. -/
noncomputable def ars222Stage1Momentum (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2))
    (dt : ℝ) (advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  dvmMomentum K a Δv (fn x) -
    dt • (dirk2Nu • dvmMomentum K a Δv (fun m ↦ advOp m (fun y ↦ fn y m) x))

/-- Definitional unfolding of `ars222Stage1Momentum`. -/
lemma ars222Stage1Momentum_def (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2))
    (dt : ℝ) (advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ars222Stage1Momentum K a Δv dt advOp fn x =
      dvmMomentum K a Δv (fn x) -
        dt • (dirk2Nu • dvmMomentum K a Δv (fun m ↦ advOp m (fun y ↦ fn y m) x)) := rfl

/-- Stage-1 explicit bulk velocity `u^(1)(x)` of `ARS(2,2,2)` (0 if `ρ^(1)(x) = 0`). -/
noncomputable def ars222Stage1Velocity (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2))
    (dt : ℝ) (advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let ρ1 := ars222Stage1Density K Δv dt advOp fn x
  if ρ1 = 0 then 0 else ρ1⁻¹ • ars222Stage1Momentum K a Δv dt advOp fn x

/-- Definitional unfolding of `ars222Stage1Velocity`. -/
lemma ars222Stage1Velocity_def (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2))
    (dt : ℝ) (advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ars222Stage1Velocity K a Δv dt advOp fn x =
      (if ars222Stage1Density K Δv dt advOp fn x = 0 then 0
        else (ars222Stage1Density K Δv dt advOp fn x)⁻¹ •
          ars222Stage1Momentum K a Δv dt advOp fn x) := rfl

/-- Inviscid asymptotic-preserving limiting density `ρLim(x)` for `ARS(2,2,2)` evaluated from
`fn` and a stage-1 equilibrium field `M1`. -/
noncomputable def ars222LimitingDensity (K : Finset (ℤ × ℤ)) (Δv : EuclideanSpace ℝ (Fin 2))
    (dt : ℝ) (advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (fn M1 : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dvmDensity K Δv (fn x) -
    dt * (ars222Delta * dvmDensity K Δv (fun m ↦ advOp m (fun y ↦ fn y m) x) +
      (1 - ars222Delta) * dvmDensity K Δv (fun m ↦ advOp m (fun y ↦ M1 y m) x))

/-- Definitional unfolding of `ars222LimitingDensity`. -/
lemma ars222LimitingDensity_def (K : Finset (ℤ × ℤ)) (Δv : EuclideanSpace ℝ (Fin 2))
    (dt : ℝ) (advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (fn M1 : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ars222LimitingDensity K Δv dt advOp fn M1 x =
      dvmDensity K Δv (fn x) -
        dt * (ars222Delta * dvmDensity K Δv (fun m ↦ advOp m (fun y ↦ fn y m) x) +
          (1 - ars222Delta) * dvmDensity K Δv (fun m ↦ advOp m (fun y ↦ M1 y m) x)) := rfl

/-- Inviscid asymptotic-preserving limiting momentum `mLim(x)` for `ARS(2,2,2)` evaluated from
`fn` and a stage-1 equilibrium field `M1`. -/
noncomputable def ars222LimitingMomentum (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2))
    (dt : ℝ) (advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (fn M1 : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  dvmMomentum K a Δv (fn x) -
    dt • (ars222Delta • dvmMomentum K a Δv (fun m ↦ advOp m (fun y ↦ fn y m) x) +
      (1 - ars222Delta) • dvmMomentum K a Δv (fun m ↦ advOp m (fun y ↦ M1 y m) x))

/-- Definitional unfolding of `ars222LimitingMomentum`. -/
lemma ars222LimitingMomentum_def (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2))
    (dt : ℝ) (advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (fn M1 : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ars222LimitingMomentum K a Δv dt advOp fn M1 x =
      dvmMomentum K a Δv (fn x) -
        dt • (ars222Delta • dvmMomentum K a Δv (fun m ↦ advOp m (fun y ↦ fn y m) x) +
          (1 - ars222Delta) •
            dvmMomentum K a Δv (fun m ↦ advOp m (fun y ↦ M1 y m) x)) := rfl

/-- Explicit forward-substitution stage generator for `ARS(2,2,2)` on DVM grid `K`. Given `fn`,
`advOp`, and a discrete equilibrium operator `eqM`, stages `0, 1, 2` and `fNext = F 2` are
constructed purely by sequential explicit evaluation without nonlinear root-finding. -/
noncomputable def ars222DVMForwardStages
    (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2)) (τ dt : ℝ)
    (advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ) :
    Fin 3 → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ :=
  let ν := dirk2Nu
  let δ := ars222Delta
  let F0 : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ := fn
  let M1 : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ := fun x ↦
    eqM (ars222Stage1Density K Δv dt advOp fn x) (ars222Stage1Velocity K a Δv dt advOp fn x)
  let F1 : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ := fun x k ↦
    (τ * (F0 x k - dt * ν * advOp k (fun y ↦ F0 y k) x) + dt * ν * M1 x k) / (τ + dt * ν)
  let ρ2 : EuclideanSpace ℝ (Fin 2) → ℝ := ars222LimitingDensity K Δv dt advOp fn F1
  let m2 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    ars222LimitingMomentum K a Δv dt advOp fn F1
  let u2 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    if ρ2 x = 0 then 0 else (ρ2 x)⁻¹ • m2 x
  let M2 : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ := fun x ↦ eqM (ρ2 x) (u2 x)
  let F2 : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ := fun x k ↦
    (τ * (F0 x k - dt * (δ * advOp k (fun y ↦ F0 y k) x +
      (1 - δ) * advOp k (fun y ↦ F1 y k) x) +
      dt * (1 - ν) * (1 / τ) * (M1 x k - F1 x k)) + dt * ν * M2 x k) / (τ + dt * ν)
  fun i ↦ match i.1 with | 0 => F0 | 1 => F1 | _ => F2

/-- Stage-0 evaluation of `ars222DVMForwardStages`. -/
@[simp] lemma ars222DVMForwardStages_zero
    (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2)) (τ dt : ℝ)
    (advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ) :
    ars222DVMForwardStages K a Δv τ dt advOp eqM fn 0 = fn := rfl

/-- Stage-1 explicit evaluation formula for `ars222DVMForwardStages`. -/
lemma ars222DVMForwardStages_one
    (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2)) (τ dt : ℝ)
    (advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (k : ℤ × ℤ) :
    ars222DVMForwardStages K a Δv τ dt advOp eqM fn 1 x k =
      (τ * (fn x k - dt * dirk2Nu * advOp k (fun y ↦ fn y k) x) +
        dt * dirk2Nu * eqM (ars222Stage1Density K Δv dt advOp fn x)
          (ars222Stage1Velocity K a Δv dt advOp fn x) k) /
        (τ + dt * dirk2Nu) := rfl

/-- Stage-2 explicit evaluation formula for `ars222DVMForwardStages`. -/
lemma ars222DVMForwardStages_two
    (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2)) (τ dt : ℝ)
    (advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (k : ℤ × ℤ) :
    let F1 := ars222DVMForwardStages K a Δv τ dt advOp eqM fn 1
    let ρ2 := ars222LimitingDensity K Δv dt advOp fn F1 x
    let m2 := ars222LimitingMomentum K a Δv dt advOp fn F1 x
    ars222DVMForwardStages K a Δv τ dt advOp eqM fn 2 x k =
      (τ * (fn x k - dt * (ars222Delta * advOp k (fun y ↦ fn y k) x +
          (1 - ars222Delta) * advOp k (fun y ↦ F1 y k) x) +
          dt * (1 - dirk2Nu) * (1 / τ) *
            (eqM (ars222Stage1Density K Δv dt advOp fn x)
              (ars222Stage1Velocity K a Δv dt advOp fn x) k - F1 x k)) +
        dt * dirk2Nu * eqM ρ2 (if ρ2 = 0 then 0 else ρ2⁻¹ • m2) k) /
        (τ + dt * dirk2Nu) := rfl

private lemma ars222DVMForwardStages_moments_and_step
    (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2)) {τ dt : ℝ}
    (hτ : 0 < τ) (hdt : 0 ≤ dt)
    (advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (heq_dens : ∀ ρ u, dvmDensity K Δv (eqM ρ u) = ρ)
    (heq_mom : ∀ ρ u, dvmMomentum K a Δv (eqM ρ u) = ρ • u)
    (fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (hρ1 : ∀ x, ars222Stage1Density K Δv dt advOp fn x ≠ 0)
    (hρ2 : ∀ x,
      ars222LimitingDensity K Δv dt advOp fn
        (ars222DVMForwardStages K a Δv τ dt advOp eqM fn 1) x ≠ 0) :
    let F := ars222DVMForwardStages K a Δv τ dt advOp eqM fn
    (∀ x, dvmMomentum K a Δv (eqM (ars222Stage1Density K Δv dt advOp fn x)
      (ars222Stage1Velocity K a Δv dt advOp fn x)) = ars222Stage1Momentum K a Δv dt advOp fn x) ∧
    (∀ x, dvmDensity K Δv (F 1 x) = ars222Stage1Density K Δv dt advOp fn x) ∧
    (∀ x, dvmMomentum K a Δv (F 1 x) = ars222Stage1Momentum K a Δv dt advOp fn x) ∧
    IsIMEXDVMStageStep ars222Tableau K a Δv τ dt advOp eqM fn F (F 2) := by
  dsimp only
  set ν : ℝ := dirk2Nu; set δ : ℝ := ars222Delta
  set F := ars222DVMForwardStages K a Δv τ dt advOp eqM fn
  have hden : 0 < τ + dt * ν := by have hν : 0 < ν := dirk2Nu_pos; nlinarith
  have hden_ne : τ + dt * ν ≠ 0 := hden.ne'
  have hτ_ne : τ ≠ 0 := hτ.ne'
  set ρ1 := ars222Stage1Density K Δv dt advOp fn
  set m1 := ars222Stage1Momentum K a Δv dt advOp fn
  set u1 := ars222Stage1Velocity K a Δv dt advOp fn
  let M1 : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ := fun x ↦ eqM (ρ1 x) (u1 x)
  set ρ2 := ars222LimitingDensity K Δv dt advOp fn (F 1)
  set m2 := ars222LimitingMomentum K a Δv dt advOp fn (F 1)
  let u2 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    if ρ2 x = 0 then 0 else (ρ2 x)⁻¹ • m2 x
  let M2 : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ := fun x ↦ eqM (ρ2 x) (u2 x)
  have hF0 : ∀ x k, F 0 x k = fn x k := fun _ _ ↦ rfl
  have hF1_eq : ∀ x k, F 1 x k =
      (τ * (fn x k - dt * ν * advOp k (fun y ↦ fn y k) x) + dt * ν * M1 x k) / (τ + dt * ν) :=
    fun _ _ ↦ rfl
  have hF2_eq : ∀ x k, F 2 x k =
      (τ * (fn x k - dt * (δ * advOp k (fun y ↦ fn y k) x +
          (1 - δ) * advOp k (fun y ↦ F 1 y k) x) +
          dt * (1 - ν) * (1 / τ) * (M1 x k - F 1 x k)) + dt * ν * M2 x k) / (τ + dt * ν) :=
    fun _ _ ↦ rfl
  have hM1_mom : ∀ x, dvmMomentum K a Δv (M1 x) = m1 x := fun x ↦ by
    rw [heq_mom]; dsimp only [u1, ρ1, m1]
    have hρ1x : ars222Stage1Density K Δv dt advOp fn x ≠ 0 := hρ1 x
    rw [ars222Stage1Velocity_def]
    simp only [hρ1x, ↓reduceIte, smul_smul, mul_inv_cancel₀ hρ1x, one_smul]
  have hF1_dens : ∀ x, dvmDensity K Δv (F 1 x) = ρ1 x := fun x ↦ by
    have hsplit : F 1 x = fun k ↦
        (τ / (τ + dt * ν)) * (fn x k - dt * ν * advOp k (fun y ↦ fn y k) x) +
          ((dt * ν) / (τ + dt * ν)) * M1 x k := by funext k; rw [hF1_eq]; ring
    rw [hsplit, dvmDensity_add, dvmDensity_smul, dvmDensity_smul, dvmDensity_sub,
      dvmDensity_smul, heq_dens]
    change (τ / (τ + dt * ν)) * ρ1 x + (dt * ν / (τ + dt * ν)) * ρ1 x = ρ1 x; field_simp
  have hF1_mom : ∀ x, dvmMomentum K a Δv (F 1 x) = m1 x := fun x ↦ by
    have hsplit : F 1 x = fun k ↦
        (τ / (τ + dt * ν)) * (fn x k - dt * ν * advOp k (fun y ↦ fn y k) x) +
          ((dt * ν) / (τ + dt * ν)) * M1 x k := by funext k; rw [hF1_eq]; ring
    have hm1' : dvmMomentum K a Δv (fn x) -
        (dt * ν) • dvmMomentum K a Δv (fun k ↦ advOp k (fun y ↦ fn y k) x) = m1 x := by
      dsimp only [m1]; rw [ars222Stage1Momentum_def, smul_smul]
    rw [hsplit, dvmMomentum_add, dvmMomentum_smul, dvmMomentum_smul, dvmMomentum_sub,
      dvmMomentum_smul, hM1_mom, hm1', ← add_smul,
      show τ / (τ + dt * ν) + dt * ν / (τ + dt * ν) = 1 from by field_simp, one_smul]
  have hM1_eq : ∀ x, eqM (dvmDensity K Δv (F 1 x)) (dvmVelocity K a Δv (F 1 x)) = M1 x :=
    fun x ↦ by
      have hv : dvmVelocity K a Δv (F 1 x) = u1 x := by
        rw [dvmVelocity_of_density_ne_zero (by rw [hF1_dens]; exact hρ1 x), hF1_dens, hF1_mom]
        dsimp only [u1]; have hρ1x : ars222Stage1Density K Δv dt advOp fn x ≠ 0 := hρ1 x
        rw [ars222Stage1Velocity_def]; simp only [hρ1x, ↓reduceIte]; rfl
      rw [hF1_dens, hv]
  have hM2_mom : ∀ x, dvmMomentum K a Δv (M2 x) = m2 x := fun x ↦ by
    rw [heq_mom]; dsimp only [u2]
    simp only [hρ2 x, ↓reduceIte, smul_smul, mul_inv_cancel₀ (hρ2 x), one_smul]
  have hF2_dens : ∀ x, dvmDensity K Δv (F 2 x) = ρ2 x := fun x ↦ by
    have hsplit : F 2 x = fun k ↦
        (τ / (τ + dt * ν)) * (fn x k - dt * (δ * advOp k (fun y ↦ fn y k) x +
            (1 - δ) * advOp k (fun y ↦ F 1 y k) x)) +
          ((dt * (1 - ν) / (τ + dt * ν)) * (M1 x k - F 1 x k)) +
          ((dt * ν) / (τ + dt * ν)) * M2 x k := by funext k; rw [hF2_eq]; field_simp
    rw [hsplit, dvmDensity_add, dvmDensity_add, dvmDensity_smul, dvmDensity_smul,
      dvmDensity_smul, dvmDensity_sub, dvmDensity_smul, dvmDensity_add, dvmDensity_smul,
      dvmDensity_smul, dvmDensity_sub, heq_dens, hF1_dens, sub_self, mul_zero, add_zero, heq_dens]
    change (τ / (τ + dt * ν)) * ρ2 x + (dt * ν / (τ + dt * ν)) * ρ2 x = ρ2 x; field_simp
  have hF2_mom : ∀ x, dvmMomentum K a Δv (F 2 x) = m2 x := fun x ↦ by
    have hsplit : F 2 x = fun k ↦
        (τ / (τ + dt * ν)) * (fn x k - dt * (δ * advOp k (fun y ↦ fn y k) x +
            (1 - δ) * advOp k (fun y ↦ F 1 y k) x)) +
          ((dt * (1 - ν) / (τ + dt * ν)) * (M1 x k - F 1 x k)) +
          ((dt * ν) / (τ + dt * ν)) * M2 x k := by funext k; rw [hF2_eq]; field_simp
    rw [hsplit, dvmMomentum_add, dvmMomentum_add, dvmMomentum_smul, dvmMomentum_smul,
      dvmMomentum_smul, dvmMomentum_sub, dvmMomentum_smul, dvmMomentum_add, dvmMomentum_smul,
      dvmMomentum_smul, dvmMomentum_sub, hM1_mom, hF1_mom, sub_self, smul_zero, add_zero,
      hM2_mom]
    change (τ / (τ + dt * ν)) • m2 x + (dt * ν / (τ + dt * ν)) • m2 x = m2 x
    rw [← add_smul, show τ / (τ + dt * ν) + dt * ν / (τ + dt * ν) = 1 from by field_simp, one_smul]
  have hM2_eq : ∀ x, eqM (dvmDensity K Δv (F 2 x)) (dvmVelocity K a Δv (F 2 x)) = M2 x :=
    fun x ↦ by
      have hv : dvmVelocity K a Δv (F 2 x) = u2 x := by
        rw [dvmVelocity_of_density_ne_zero (by rw [hF2_dens]; exact hρ2 x), hF2_dens, hF2_mom]
        dsimp only [u2]; simp only [hρ2 x, ↓reduceIte]
      rw [hF2_dens, hv]
  refine ⟨hM1_mom, hF1_dens, hF1_mom, ?_⟩
  rw [isIMEXDVMStageStep_iff]; refine ⟨fun i x k _ ↦ ?_, fun x k _ ↦ ?_⟩
  · match i with
    | ⟨0, _⟩ => change F 0 x k = _; simp [Fin.sum_univ_three, hF0]
    | ⟨1, _⟩ =>
      change F 1 x k = fn x k -
          dt * ∑ j : Fin 3, ars222Tableau.explicit.matrix 1 j * advOp k (fun y ↦ F j y k) x +
          dt * ∑ j : Fin 3, ars222Tableau.implicit.matrix 1 j * (1 / τ) *
            (eqM (dvmDensity K Δv (F j x)) (dvmVelocity K a Δv (F j x)) k - F j x k)
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      have h0' : (fun y ↦ F 0 y k) = fun y ↦ fn y k := funext fun y ↦ hF0 y k
      simp only [ars222Tableau_explicit_matrix_one_zero, ars222Tableau_explicit_matrix_one_one,
        ars222Tableau_explicit_matrix_one_two, ars222Tableau_implicit_matrix_one_zero,
        ars222Tableau_implicit_matrix_one_one, ars222Tableau_implicit_matrix_one_two,
        zero_mul, add_zero, zero_add, hM1_eq, h0']
      have h1 := (eq_div_iff hden_ne).mp (hF1_eq x k); field_simp [hτ_ne]; linarith
    | ⟨2, _⟩ =>
      change F 2 x k = fn x k -
          dt * ∑ j : Fin 3, ars222Tableau.explicit.matrix 2 j * advOp k (fun y ↦ F j y k) x +
          dt * ∑ j : Fin 3, ars222Tableau.implicit.matrix 2 j * (1 / τ) *
            (eqM (dvmDensity K Δv (F j x)) (dvmVelocity K a Δv (F j x)) k - F j x k)
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      have h0' : (fun y ↦ F 0 y k) = fun y ↦ fn y k := funext fun y ↦ hF0 y k
      simp only [ars222Tableau_explicit_matrix_two_zero, ars222Tableau_explicit_matrix_two_one,
        ars222Tableau_explicit_matrix_two_two, ars222Tableau_implicit_matrix_two_zero,
        ars222Tableau_implicit_matrix_two_one, ars222Tableau_implicit_matrix_two_two,
        zero_mul, add_zero, zero_add, hM1_eq, hM2_eq, h0']
      have h2 := (eq_div_iff hden_ne).mp (hF2_eq x k); field_simp [hτ_ne] at h2 ⊢; linarith
  · simp only [Fin.sum_univ_three, ars222Tableau_explicit_weights_zero,
      ars222Tableau_explicit_weights_one, ars222Tableau_explicit_weights_two,
      ars222Tableau_implicit_weights_zero, ars222Tableau_implicit_weights_one,
      ars222Tableau_implicit_weights_two, zero_mul, add_zero, zero_add, hM1_eq, hM2_eq]
    have h2 := (eq_div_iff hden_ne).mp (hF2_eq x k)
    have h0' : (fun y ↦ F 0 y k) = fun y ↦ fn y k := funext fun y ↦ hF0 y k
    rw [h0']; field_simp [hτ_ne] at h2 ⊢; linarith

/-- **Explicit solvability of `ARS(2,2,2)` for DVM-BGK (`lines 939–940`)**: whenever `0 < τ`,
`0 ≤ dt`, `eqM` recovers exact discrete density and momentum (`dvmDensity K Δv (eqM ρ u) = ρ` and
`dvmMomentum K a Δv (eqM ρ u) = ρ • u`), and the stage-1 and stage-2 densities of the explicit
forward-substitution schedule `F := ars222DVMForwardStages K a Δv τ dt advOp eqM fn` are
nonvanishing, `(F, F 2)` is the unique solution (on `K`) of
`IsIMEXDVMStageStep ars222Tableau K a Δv τ dt advOp eqM fn F fNext`. -/
theorem dvm_ars222_explicit_stage_solution
    (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2)) {τ dt : ℝ}
    (hτ : 0 < τ) (hdt : 0 ≤ dt)
    (advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (heq_dens : ∀ ρ u, dvmDensity K Δv (eqM ρ u) = ρ)
    (heq_mom : ∀ ρ u, dvmMomentum K a Δv (eqM ρ u) = ρ • u)
    (fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ)
    (hρ1 : ∀ x, ars222Stage1Density K Δv dt advOp fn x ≠ 0)
    (hρ2 : ∀ x,
      ars222LimitingDensity K Δv dt advOp fn
        (ars222DVMForwardStages K a Δv τ dt advOp eqM fn 1) x ≠ 0) :
    let F := ars222DVMForwardStages K a Δv τ dt advOp eqM fn
    IsIMEXDVMStageStep ars222Tableau K a Δv τ dt advOp eqM fn F (F 2) ∧
    (∀ F' fNext',
      IsIMEXDVMStageStep ars222Tableau K a Δv τ dt advOp eqM fn F' fNext' →
      (∀ i x, ∀ k ∈ K, F' i x k = F i x k) ∧ (∀ x, ∀ k ∈ K, fNext' x k = F 2 x k)) := by
  dsimp only
  obtain ⟨hM1_mom, hF1_dens, hF1_mom, hstep⟩ := ars222DVMForwardStages_moments_and_step
    K a Δv hτ hdt advOp eqM heq_dens heq_mom fn hρ1 hρ2
  set ν : ℝ := dirk2Nu; set δ : ℝ := ars222Delta
  set F := ars222DVMForwardStages K a Δv τ dt advOp eqM fn
  have hden : 0 < τ + dt * ν := by have hν : 0 < ν := dirk2Nu_pos; nlinarith
  have hden_ne : τ + dt * ν ≠ 0 := hden.ne'
  have hτ_ne : τ ≠ 0 := hτ.ne'
  set ρ1 := ars222Stage1Density K Δv dt advOp fn
  set m1 := ars222Stage1Momentum K a Δv dt advOp fn
  set u1 := ars222Stage1Velocity K a Δv dt advOp fn
  let M1 : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ := fun x ↦ eqM (ρ1 x) (u1 x)
  set ρ2 := ars222LimitingDensity K Δv dt advOp fn (F 1)
  set m2 := ars222LimitingMomentum K a Δv dt advOp fn (F 1)
  let u2 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    if ρ2 x = 0 then 0 else (ρ2 x)⁻¹ • m2 x
  let M2 : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ := fun x ↦ eqM (ρ2 x) (u2 x)
  have hF0 : ∀ x k, F 0 x k = fn x k := fun _ _ ↦ rfl
  have hF1_eq : ∀ x k, F 1 x k =
      (τ * (fn x k - dt * ν * advOp k (fun y ↦ fn y k) x) + dt * ν * M1 x k) / (τ + dt * ν) :=
    fun _ _ ↦ rfl
  have hF2_eq : ∀ x k, F 2 x k =
      (τ * (fn x k - dt * (δ * advOp k (fun y ↦ fn y k) x +
          (1 - δ) * advOp k (fun y ↦ F 1 y k) x) +
          dt * (1 - ν) * (1 / τ) * (M1 x k - F 1 x k)) + dt * ν * M2 x k) / (τ + dt * ν) :=
    fun _ _ ↦ rfl
  refine ⟨hstep, fun F' fNext' hstep' ↦ ?_⟩
  have h0' : ∀ x, ∀ k ∈ K, F' 0 x k = F 0 x k := fun x k hk ↦ by
    simpa [Fin.sum_univ_three, hF0] using hstep'.1 0 x k hk
  have hadv0 : ∀ x, ∀ k ∈ K, advOp k (fun y ↦ F' 0 y k) x = advOp k (fun y ↦ fn y k) x :=
    fun x k hk ↦ congrArg (fun g ↦ advOp k g x) (funext fun y ↦ h0' y k hk)
  have hF'1_step : ∀ x, ∀ k ∈ K, F' 1 x k = fn x k - dt * (ν * advOp k (fun y ↦ fn y k) x) +
      dt * (ν * (1 / τ) * (eqM (dvmDensity K Δv (F' 1 x))
        (dvmVelocity K a Δv (F' 1 x)) k - F' 1 x k)) := fun x k hk ↦ by
    have h := hstep'.1 1 x k hk
    simp only [Fin.sum_univ_three, ars222Tableau_explicit_matrix_one_zero,
      ars222Tableau_explicit_matrix_one_one, ars222Tableau_explicit_matrix_one_two,
      ars222Tableau_implicit_matrix_one_zero, ars222Tableau_implicit_matrix_one_one,
      ars222Tableau_implicit_matrix_one_two, zero_mul, add_zero, zero_add, hadv0 x k hk] at h
    exact h
  have hF'1_dens : ∀ x, dvmDensity K Δv (F' 1 x) = ρ1 x := fun x ↦ by
    have hsum : dvmDensity K Δv (F' 1 x) = dvmDensity K Δv (fun k ↦ fn x k -
        dt * (ν * advOp k (fun y ↦ fn y k) x) + dt * (ν * (1 / τ) *
          (eqM (dvmDensity K Δv (F' 1 x)) (dvmVelocity K a Δv (F' 1 x)) k - F' 1 x k))) :=
      Finset.sum_congr rfl fun k hk ↦ congrArg (· * dvmCellVol Δv) (hF'1_step x k hk)
    rw [hsum, dvmDensity_add, dvmDensity_sub, dvmDensity_smul, dvmDensity_smul,
      dvmDensity_smul, dvmDensity_smul, dvmDensity_sub, heq_dens, sub_self, mul_zero,
      mul_zero, add_zero]; dsimp only [ρ1]; rw [ars222Stage1Density_def, mul_assoc]
  have hM'1_cons : ∀ x, IsDiscreteMaxwellianFor K a Δv
      (eqM (dvmDensity K Δv (F' 1 x)) (dvmVelocity K a Δv (F' 1 x))) (F' 1 x) := fun x ↦
    ⟨heq_dens _ _, by rw [heq_mom, dvmDensity_smul_dvmVelocity (by rw [hF'1_dens]; exact hρ1 x)]⟩
  have hF'1_mom : ∀ x, dvmMomentum K a Δv (F' 1 x) = m1 x := fun x ↦ by
    have hsum : dvmMomentum K a Δv (F' 1 x) = dvmMomentum K a Δv (fun k ↦ fn x k -
        dt * (ν * advOp k (fun y ↦ fn y k) x) + dt * (ν * (1 / τ) *
          (eqM (dvmDensity K Δv (F' 1 x)) (dvmVelocity K a Δv (F' 1 x)) k - F' 1 x k))) :=
      Finset.sum_congr rfl fun k hk ↦
        congrArg (fun r ↦ (r * dvmCellVol Δv) • dvmVel a Δv k) (hF'1_step x k hk)
    rw [hsum, dvmMomentum_add, dvmMomentum_sub, dvmMomentum_smul, dvmMomentum_smul,
      dvmMomentum_smul, dvmMomentum_smul, (hM'1_cons x).momentum_sub_eq_zero, smul_zero,
      smul_zero, add_zero]; rfl
  have hM'1_eq : ∀ x, eqM (dvmDensity K Δv (F' 1 x)) (dvmVelocity K a Δv (F' 1 x)) = M1 x :=
    fun x ↦ by
      have hv : dvmVelocity K a Δv (F' 1 x) = u1 x := by
        rw [dvmVelocity_of_density_ne_zero (by rw [hF'1_dens]; exact hρ1 x), hF'1_dens, hF'1_mom]
        dsimp only [u1]; have hρ1x : ars222Stage1Density K Δv dt advOp fn x ≠ 0 := hρ1 x
        rw [ars222Stage1Velocity_def]; simp only [hρ1x, ↓reduceIte]; rfl
      rw [hF'1_dens, hv]
  have h1' : ∀ x, ∀ k ∈ K, F' 1 x k = F 1 x k := fun x k hk ↦ by
    have h := hF'1_step x k hk; rw [hM'1_eq] at h; rw [hF1_eq, eq_div_iff hden_ne]
    field_simp [hτ_ne] at h ⊢; linarith
  have hadv1 : ∀ x, ∀ k ∈ K, advOp k (fun y ↦ F' 1 y k) x = advOp k (fun y ↦ F 1 y k) x :=
    fun x k hk ↦ congrArg (fun g ↦ advOp k g x) (funext fun y ↦ h1' y k hk)
  have hF'2_step : ∀ x, ∀ k ∈ K, F' 2 x k =
      fn x k - dt * (δ * advOp k (fun y ↦ fn y k) x + (1 - δ) * advOp k (fun y ↦ F 1 y k) x) +
      (dt * ((1 - ν) * (1 / τ) * (M1 x k - F 1 x k)) + dt * (ν * (1 / τ) *
        (eqM (dvmDensity K Δv (F' 2 x)) (dvmVelocity K a Δv (F' 2 x)) k - F' 2 x k))) :=
    fun x k hk ↦ by
      have h := hstep'.1 2 x k hk
      simp only [Fin.sum_univ_three, ars222Tableau_explicit_matrix_two_zero,
        ars222Tableau_explicit_matrix_two_one, ars222Tableau_explicit_matrix_two_two,
        ars222Tableau_implicit_matrix_two_zero, ars222Tableau_implicit_matrix_two_one,
        ars222Tableau_implicit_matrix_two_two, zero_mul, add_zero, zero_add,
        hadv0 x k hk, hadv1 x k hk, hM'1_eq, h1' x k hk] at h
      linarith
  have hF'2_dens : ∀ x, dvmDensity K Δv (F' 2 x) = ρ2 x := fun x ↦ by
    have hsum : dvmDensity K Δv (F' 2 x) = dvmDensity K Δv (fun k ↦
        fn x k - dt * (δ * advOp k (fun y ↦ fn y k) x + (1 - δ) * advOp k (fun y ↦ F 1 y k) x) +
        (dt * ((1 - ν) * (1 / τ) * (M1 x k - F 1 x k)) + dt * (ν * (1 / τ) *
          (eqM (dvmDensity K Δv (F' 2 x)) (dvmVelocity K a Δv (F' 2 x)) k - F' 2 x k)))) :=
      Finset.sum_congr rfl fun k hk ↦ congrArg (· * dvmCellVol Δv) (hF'2_step x k hk)
    rw [hsum, dvmDensity_add, dvmDensity_sub, dvmDensity_add, dvmDensity_smul, dvmDensity_add,
      dvmDensity_smul, dvmDensity_smul, dvmDensity_smul, dvmDensity_smul, dvmDensity_smul,
      dvmDensity_sub, heq_dens, hF1_dens, sub_self, mul_zero, mul_zero, zero_add,
      dvmDensity_smul, dvmDensity_sub, heq_dens, sub_self, mul_zero, mul_zero, add_zero]; rfl
  have hM'2_cons : ∀ x, IsDiscreteMaxwellianFor K a Δv
      (eqM (dvmDensity K Δv (F' 2 x)) (dvmVelocity K a Δv (F' 2 x))) (F' 2 x) := fun x ↦
    ⟨heq_dens _ _, by rw [heq_mom, dvmDensity_smul_dvmVelocity (by rw [hF'2_dens]; exact hρ2 x)]⟩
  have hF'2_mom : ∀ x, dvmMomentum K a Δv (F' 2 x) = m2 x := fun x ↦ by
    have hsum : dvmMomentum K a Δv (F' 2 x) = dvmMomentum K a Δv (fun k ↦
        fn x k - dt * (δ * advOp k (fun y ↦ fn y k) x + (1 - δ) * advOp k (fun y ↦ F 1 y k) x) +
        (dt * ((1 - ν) * (1 / τ) * (M1 x k - F 1 x k)) + dt * (ν * (1 / τ) *
          (eqM (dvmDensity K Δv (F' 2 x)) (dvmVelocity K a Δv (F' 2 x)) k - F' 2 x k)))) :=
      Finset.sum_congr rfl fun k hk ↦
        congrArg (fun r ↦ (r * dvmCellVol Δv) • dvmVel a Δv k) (hF'2_step x k hk)
    rw [hsum, dvmMomentum_add, dvmMomentum_sub, dvmMomentum_add, dvmMomentum_smul,
      dvmMomentum_add, dvmMomentum_smul, dvmMomentum_smul, dvmMomentum_smul, dvmMomentum_smul,
      dvmMomentum_smul, dvmMomentum_sub, hM1_mom, hF1_mom, sub_self, smul_zero, smul_zero,
      zero_add, dvmMomentum_smul, (hM'2_cons x).momentum_sub_eq_zero, smul_zero, smul_zero,
      add_zero]; rfl
  have hM'2_eq : ∀ x, eqM (dvmDensity K Δv (F' 2 x)) (dvmVelocity K a Δv (F' 2 x)) = M2 x :=
    fun x ↦ by
      have hv : dvmVelocity K a Δv (F' 2 x) = u2 x := by
        rw [dvmVelocity_of_density_ne_zero (by rw [hF'2_dens]; exact hρ2 x), hF'2_dens, hF'2_mom]
        dsimp only [u2]; simp only [hρ2 x, ↓reduceIte]
      rw [hF'2_dens, hv]
  have h2' : ∀ x, ∀ k ∈ K, F' 2 x k = F 2 x k := fun x k hk ↦ by
    have h := hF'2_step x k hk; rw [hM'2_eq] at h; rw [hF2_eq, eq_div_iff hden_ne]
    field_simp [hτ_ne] at h ⊢; linarith
  refine ⟨fun i x k hk ↦ ?_, fun x k hk ↦ ?_⟩
  · match i with
    | ⟨0, _⟩ => exact h0' x k hk
    | ⟨1, _⟩ => exact h1' x k hk
    | ⟨2, _⟩ => exact h2' x k hk
  · have hnext' := hstep'.2 x k hk; have hst2' := hstep'.1 2 x k hk
    simp only [Fin.sum_univ_three, ars222Tableau_explicit_weights_zero,
      ars222Tableau_explicit_weights_one, ars222Tableau_explicit_weights_two,
      ars222Tableau_implicit_weights_zero, ars222Tableau_implicit_weights_one,
      ars222Tableau_implicit_weights_two, ars222Tableau_explicit_matrix_two_zero,
      ars222Tableau_explicit_matrix_two_one, ars222Tableau_explicit_matrix_two_two,
      ars222Tableau_implicit_matrix_two_zero, ars222Tableau_implicit_matrix_two_one,
      ars222Tableau_implicit_matrix_two_two] at hnext' hst2'
    rw [hnext', ← hst2', h2' x k hk]

/-- Literal discrete moment relation as printed at line 932 `\label{mac}` of the paper:
`ρ = dvmDensity K Δv F` and `u = dvmMomentum K a Δv F` (omitting `ρ` multiplying `u` on the
left-hand side). -/
def IsLiteralLine932MomentIdentity (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2))
    (F : ℤ × ℤ → ℝ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ρ = dvmDensity K Δv F ∧ u = dvmMomentum K a Δv F

/-- Definitional unfolding of `IsLiteralLine932MomentIdentity`. -/
lemma isLiteralLine932MomentIdentity_def (K : Finset (ℤ × ℤ)) (a Δv : EuclideanSpace ℝ (Fin 2))
    (F : ℤ × ℤ → ℝ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    IsLiteralLine932MomentIdentity K a Δv F ρ u =
      (ρ = dvmDensity K Δv F ∧ u = dvmMomentum K a Δv F) := rfl

/-- Characterization of `IsLiteralLine932MomentIdentity`. -/
@[simp, grind =] lemma isLiteralLine932MomentIdentity_iff
    {K : Finset (ℤ × ℤ)} {a Δv : EuclideanSpace ℝ (Fin 2)}
    {F : ℤ × ℤ → ℝ} {ρ : ℝ} {u : EuclideanSpace ℝ (Fin 2)} :
    IsLiteralLine932MomentIdentity K a Δv F ρ u ↔
      ρ = dvmDensity K Δv F ∧ u = dvmMomentum K a Δv F := Iff.rfl

/-- **Counterexample to literal line 932 (`\label{mac}`)**: on the single-cell DVM grid
`K = {(1, 0)}` with `a = (0, 0)`, `Δv = (1, 1)`, `v_{(1,0)} = (1, 0)`, and distribution
`F (1, 0) = 2`, the true density and momentum are `ρ = 2` and `ρ u = (2, 0)` (so `u = (1, 0)`),
whereas the literal line-932 relation asserts `u = (2, 0) ≠ (1, 0) = u`. -/
theorem erratum_line932_counterexample :
    let K : Finset (ℤ × ℤ) := {(1, 0)}
    let a : EuclideanSpace ℝ (Fin 2) := 0
    let Δv : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let F : ℤ × ℤ → ℝ := fun k ↦ if k = (1, 0) then 2 else 0
    dvmDensity K Δv F = 2 ∧
    dvmMomentum K a Δv F 0 = 2 ∧
    dvmVelocity K a Δv F 0 = 1 ∧
    dvmMomentum K a Δv F 0 ≠ dvmVelocity K a Δv F 0 ∧
    ¬ IsLiteralLine932MomentIdentity K a Δv F (dvmDensity K Δv F) (dvmVelocity K a Δv F) := by
  let K : Finset (ℤ × ℤ) := {(1, 0)}
  let a : EuclideanSpace ℝ (Fin 2) := 0
  let Δv : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let F : ℤ × ℤ → ℝ := fun k ↦ if k = (1, 0) then 2 else 0
  have hd : dvmDensity K Δv F = 2 := by
    simp [K, dvmDensity_def, dvmCellVol_def, Δv, F]
  have hm0 : dvmMomentum K a Δv F 0 = 2 := by
    simp [K, dvmMomentum_apply, dvmCellVol_def, dvmVel_apply_zero, a, Δv, F]
  have hv0 : dvmVelocity K a Δv F 0 = 1 := by
    rw [dvmVelocity_of_density_ne_zero (by rw [hd]; norm_num), hd]
    change (2 : ℝ)⁻¹ * dvmMomentum K a Δv F 0 = 1
    rw [hm0]
    norm_num
  refine ⟨hd, hm0, hv0, ?_, ?_⟩
  · rw [hm0, hv0]; norm_num
  · intro ⟨_, hu⟩
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hu
    rw [hv0, hm0] at h0
    norm_num at h0

/-- In any `ARS(2,2,2)` DVM stage step, stage `0` coincides with `fn` on `K`. -/
theorem ars222_stage0_eq {K : Finset (ℤ × ℤ)} {a Δv : EuclideanSpace ℝ (Fin 2)} {τ dt : ℝ}
    {advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    {fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    {F : Fin 3 → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    {fNext : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    (hstep : IsIMEXDVMStageStep ars222Tableau K a Δv τ dt advOp eqM fn F fNext)
    (y : EuclideanSpace ℝ (Fin 2)) {m : ℤ × ℤ} (hm : m ∈ K) : F 0 y m = fn y m := by
  simpa [Fin.sum_univ_three] using hstep.1 0 y m hm

/-- Stiff accuracy readout identity for `ARS(2,2,2)`: `fNext x m = F 2 x m` on `K`. -/
theorem ars222_stage_last_eq {K : Finset (ℤ × ℤ)} {a Δv : EuclideanSpace ℝ (Fin 2)} {τ dt : ℝ}
    {advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    {fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    {F : Fin 3 → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    {fNext : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    (hstep : IsIMEXDVMStageStep ars222Tableau K a Δv τ dt advOp eqM fn F fNext)
    (x : EuclideanSpace ℝ (Fin 2)) {m : ℤ × ℤ} (hm : m ∈ K) : fNext x m = F 2 x m := by
  have hnext := hstep.2 x m hm
  have hst2 := hstep.1 2 x m hm
  simp only [Fin.sum_univ_three,
    ars222Tableau_explicit_weights_zero, ars222Tableau_explicit_weights_one,
    ars222Tableau_explicit_weights_two, ars222Tableau_implicit_weights_zero,
    ars222Tableau_implicit_weights_one, ars222Tableau_implicit_weights_two,
    ars222Tableau_explicit_matrix_two_zero, ars222Tableau_explicit_matrix_two_one,
    ars222Tableau_explicit_matrix_two_two, ars222Tableau_implicit_matrix_two_zero,
    ars222Tableau_implicit_matrix_two_one, ars222Tableau_implicit_matrix_two_two] at hnext hst2
  rw [hnext, ← hst2]

/-- Exact stage-1 macroscopic moments for any conservative `ARS(2,2,2)` DVM stage step:
`dvmDensity K Δv (F 1 x) = ars222Stage1Density`, `dvmMomentum = ars222Stage1Momentum`, and
`dvmVelocity = ars222Stage1Velocity`. -/
theorem ars222_stage1_moments_eq
    {K : Finset (ℤ × ℤ)} {a Δv : EuclideanSpace ℝ (Fin 2)} {τ dt : ℝ}
    {advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    {fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    {F : Fin 3 → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    {fNext : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    (hstep : IsIMEXDVMStageStep ars222Tableau K a Δv τ dt advOp eqM fn F fNext)
    (hcons : ∀ j : Fin 3, ∀ x,
      IsDiscreteMaxwellianFor K a Δv
        (eqM (dvmDensity K Δv (F j x)) (dvmVelocity K a Δv (F j x))) (F j x))
    (x : EuclideanSpace ℝ (Fin 2)) :
    dvmDensity K Δv (F 1 x) = ars222Stage1Density K Δv dt advOp fn x ∧
    dvmMomentum K a Δv (F 1 x) = ars222Stage1Momentum K a Δv dt advOp fn x ∧
    dvmVelocity K a Δv (F 1 x) = ars222Stage1Velocity K a Δv dt advOp fn x := by
  have hdec := dvm_imex_moment_decoupling (ars222Tableau_isDIRKExplicit.2) hcons hstep
  have hlt0 : (0 : Fin 3) < 1 := by decide
  have hlt1 : ¬ ((1 : Fin 3) < 1) := by decide
  have hlt2 : ¬ ((2 : Fin 3) < 1) := by decide
  have hρ : dvmDensity K Δv (F 1 x) = ars222Stage1Density K Δv dt advOp fn x := by
    rw [ars222Stage1Density_def, hdec.1 1 x, Finset.sum_filter, Fin.sum_univ_three]
    simp only [hlt0, hlt1, hlt2, ↓reduceIte, ars222Tableau_explicit_matrix_one_zero, add_zero]
    have hadv : dvmDensity K Δv (fun m ↦ advOp m (fun y ↦ F 0 y m) x) =
        dvmDensity K Δv (fun m ↦ advOp m (fun y ↦ fn y m) x) := by
      rw [dvmDensity_def, dvmDensity_def]
      exact Finset.sum_congr rfl fun m hm ↦ by
        rw [show (fun y ↦ F 0 y m) = fun y ↦ fn y m from
          funext fun y ↦ ars222_stage0_eq hstep y hm]
    rw [hadv, ← mul_assoc]
  have hm : dvmMomentum K a Δv (F 1 x) = ars222Stage1Momentum K a Δv dt advOp fn x := by
    rw [ars222Stage1Momentum_def, hdec.2.1 1 x, Finset.sum_filter, Fin.sum_univ_three]
    simp only [hlt0, hlt1, hlt2, ↓reduceIte, ars222Tableau_explicit_matrix_one_zero, add_zero]
    have hadv : dvmMomentum K a Δv (fun m ↦ advOp m (fun y ↦ F 0 y m) x) =
        dvmMomentum K a Δv (fun m ↦ advOp m (fun y ↦ fn y m) x) := by
      rw [dvmMomentum_def, dvmMomentum_def]
      exact Finset.sum_congr rfl fun m hm ↦ by
        rw [show (fun y ↦ F 0 y m) = fun y ↦ fn y m from
          funext fun y ↦ ars222_stage0_eq hstep y hm]
    rw [hadv]
  exact ⟨hρ, hm, by rw [ars222Stage1Velocity_def, dvmVelocity_def, hρ, hm]⟩

/-- Closed-form stage-1 evaluation for any conservative `ARS(2,2,2)` DVM stage step (`τ > 0`,
`dt ≥ 0`). -/
theorem ars222_stage1_closed_form
    {K : Finset (ℤ × ℤ)} {a Δv : EuclideanSpace ℝ (Fin 2)} {τ dt : ℝ}
    (hτ : 0 < τ) (hdt : 0 ≤ dt)
    {advOp : (ℤ × ℤ) → (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {eqM : ℝ → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    {fn : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    {F : Fin 3 → EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    {fNext : EuclideanSpace ℝ (Fin 2) → (ℤ × ℤ) → ℝ}
    (hstep : IsIMEXDVMStageStep ars222Tableau K a Δv τ dt advOp eqM fn F fNext)
    (hcons : ∀ j : Fin 3, ∀ x,
      IsDiscreteMaxwellianFor K a Δv
        (eqM (dvmDensity K Δv (F j x)) (dvmVelocity K a Δv (F j x))) (F j x))
    (x : EuclideanSpace ℝ (Fin 2)) {k : ℤ × ℤ} (hk : k ∈ K) :
    F 1 x k =
      (τ * (fn x k - dt * dirk2Nu * advOp k (fun y ↦ fn y k) x) +
        dt * dirk2Nu * eqM (ars222Stage1Density K Δv dt advOp fn x)
          (ars222Stage1Velocity K a Δv dt advOp fn x) k) /
        (τ + dt * dirk2Nu) := by
  have hν_nonneg : 0 ≤ dirk2Nu := dirk2Nu_pos.le
  have hden_ne : ∀ i : Fin 3, τ + dt * ars222Tableau.implicit.matrix i i ≠ 0 :=
    fun i ↦ by
      match i with
      | ⟨0, _⟩ => change τ + dt * ars222Tableau.implicit.matrix 0 0 ≠ 0; simp [hτ.ne']
      | ⟨1, _⟩ =>
        change τ + dt * ars222Tableau.implicit.matrix 1 1 ≠ 0
        rw [ars222Tableau_implicit_matrix_one_one]; positivity
      | ⟨2, _⟩ =>
        change τ + dt * ars222Tableau.implicit.matrix 2 2 ≠ 0
        rw [ars222Tableau_implicit_matrix_two_two]; positivity
  have hcf := dvm_imex_stage_closed_form ars222Tableau_isDIRKExplicit
    hτ.ne' hden_ne hstep 1 x hk
  obtain ⟨hρ, _, hu⟩ := ars222_stage1_moments_eq hstep hcons x
  have hlt0 : (0 : Fin 3) < 1 := by decide
  have hlt1 : ¬ ((1 : Fin 3) < 1) := by decide
  have hlt2 : ¬ ((2 : Fin 3) < 1) := by decide
  rw [hcf, imexDVMStageExplicitPart_def, Finset.sum_filter, Finset.sum_filter,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [hlt0, hlt1, hlt2, ↓reduceIte,
    ars222Tableau_explicit_matrix_one_zero,
    ars222Tableau_implicit_matrix_one_zero,
    ars222Tableau_implicit_matrix_one_one,
    zero_mul, add_zero, hρ, hu,
    show (fun y ↦ F 0 y k) = fun y ↦ fn y k from funext fun y ↦ ars222_stage0_eq hstep y hk]
  ring_nf

end IMEXDVM

end Papers.arxiv_2202_00327
