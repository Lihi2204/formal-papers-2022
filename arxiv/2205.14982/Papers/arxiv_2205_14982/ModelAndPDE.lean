module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debasmita Mukherjee, Sishu Shankar Muni,
   Hammed Olawale Fatoyinbo, "Dynamical Model of Mild Atherosclerosis: Applied Mathematical
   Aspects", arXiv:2205.14982, https://arxiv.org/abs/2205.14982. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.TuringInstability
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Dynamical Model of Mild Atherosclerosis: 4D ODE, 2D QSSA Reduction, and Reaction-Diffusion PDE

Formalization of the mathematical model formulation and spatiotemporal partial differential
equation infrastructure of Mukherjee, Muni, and Fatoyinbo, *Dynamical Model of Mild
Atherosclerosis: Applied Mathematical Aspects* (`arXiv:2205.14982`), proved in Lean with standard
axioms.

## Main declarations

* **Model parameters**: `AtheroParams`, `AtheroParams.IsNonneg`, `AtheroParams.IsPositive`,
  `table1Params`, `defaultTable1Params`, `isPositive_table1Params`,
  `isPositive_defaultTable1Params`, `isNonneg_defaultTable1Params`.
* **Full 4D and decoupled 3D ODE system**: `fullField4D`, `fullField3D`, `admissibleDom3D`,
  `admissibleDom4D`, `isOpen_admissibleDom3D`, `isOpen_admissibleDom4D`,
  `isLocalForwardODESol_fullField4D_iff`, `isGlobalForwardODESol_fullField4D_iff`,
  `foamCell_monotoneOn_Icc`, `foamCell_monotoneOn_Ici`, `fullField3D_monocyte_eq_exp_integral`,
  `fullField3D_monocyte_zero_invariant`, `fullField3D_monocyte_pos_invariant`,
  `fullField3D_nonneg_Icc`, `fullField3D_nonneg_Ici`.
* **QSSA steady-state LDL and reduced 2D planar ODE**: `qssaLDL`, `fullField3D_ldl_eq_zero_iff`,
  `fullField3D_ldl_eq_zero_iff_mul`, `reducedDenom`, `admissibleDom`, `isOpen_admissibleDom`,
  `zero_fst_mem_admissibleDom`, `nonneg_quadrant_subset_admissibleDom`, `reducedField1`,
  `reducedField2`, `reducedField`, `reducedField_eq_fullField3D_qssa`, `one_add_qssaLDL`,
  `reducedField1_eq_div_reducedDenom`, `reducedField2_eq_div_reducedDenom`,
  `contDiffOn_reducedField`, `locallyLipschitzOn_reducedField`, `reducedField_zero_fst`,
  `reducedField_monocyte_eq_exp_integral`, `reducedField_monocyte_zero_invariant`,
  `reducedField_monocyte_pos_invariant`, `reducedField_nonneg_Icc`, `reducedField_nonneg_Ici`.
* **Spatiotemporal reaction-diffusion PDE and Neumann eigenmodes**: `IsAtheroPDESol`,
  `IsAtheroPDESol.mono`, `isTwoSpeciesRDSol_of_atheroRescale`, `gaussPerturbation`,
  `perturbedInitial`, `contDiff_gaussPerturbation`, `gaussPerturbation_neg`,
  `gaussPerturbation_le_self_zero`, `gaussPerturbation_lt_self_zero`, `deriv_gaussPerturbation`,
  `deriv_perturbedInitial_boundary_symm`, `isAtheroPDESol_const_space_iff`,
  `isAtheroPDESol_const_iff`, `neumannEigenpair_zero_L`, `symmNeumannCosMode`,
  `contDiff_symmNeumannCosMode`, `deriv_symmNeumannCosMode_neg`, `deriv_symmNeumannCosMode_pos`,
  `deriv_deriv_symmNeumannCosMode`, `symmNeumannCosMode_neumann_eigenpair`,
  `modelAndPDE_nonvacuity_witness`.

## Source correspondence

* `Athero.tex`:
  - Section 2 (Model formulation), Eqs. (1)–(4) and decoupling of foam cells `F`:
    `fullField4D`, `fullField3D`, `isLocalForwardODESol_fullField4D_iff`,
    `isGlobalForwardODESol_fullField4D_iff`.
  - Section 2.1 (Model reduction), Table 1, QSSA steady-state `L_s`, and reduced planar ODE
    Eqs. (5)–(6): `AtheroParams`, `table1Params`, `defaultTable1Params`, `qssaLDL`,
    `reducedDenom`, `admissibleDom`, `reducedField1`, `reducedField2`, `reducedField`,
    `reducedField_eq_fullField3D_qssa`, `reducedField1_eq_div_reducedDenom`,
    `reducedField2_eq_div_reducedDenom`.
  - Section 2.2 (PDE formulation), reaction-diffusion PDE Eqs. (7)–(8) with zero-flux Neumann
    boundary conditions: `IsAtheroPDESol`, `isTwoSpeciesRDSol_of_atheroRescale`,
    `isAtheroPDESol_const_space_iff`, `isAtheroPDESol_const_iff`, `neumannEigenpair_zero_L`.
  - Section 4 (Spatiotemporal dynamics), initial profile Eq. (18) and centered Gaussian
    perturbation Eq. (19) on `[-L, L]`: `gaussPerturbation`, `perturbedInitial`,
    `symmNeumannCosMode`, `symmNeumannCosMode_neumann_eigenpair`.
-/

public section

namespace Papers.arxiv_2205_14982

open Filter MeasureTheory Metric ODE Set
open scoped ContDiff NNReal Topology

/-! ### 1. Model Parameters and Canonical Table 1 Parameter Sets -/

/-- Dimensionless parameter tuple `(a, b, c, d, e, f, ε, σ)` for the mild atherosclerosis ODE and
reaction-diffusion PDE models: monocyte insertion rate `a`, macrophage phagocytosis rate `b`,
monocyte differentiation rate `c`, LDL cholesterol influx rate `d`, macrophage LDL ingestion rate
`e`, saturation constant `f`, monocyte death rate `ε`, and wall shear stress `σ`. -/
@[ext]
structure AtheroParams where
  /-- Rate of monocyte insertion inside the intima. -/
  a : ℝ
  /-- Rate at which macrophages phagocytose oxidized LDL. -/
  b : ℝ
  /-- Rate at which monocytes differentiate into macrophages. -/
  c : ℝ
  /-- Rate of total flux of LDL cholesterol entering into the plaque region. -/
  d : ℝ
  /-- Rate of ingestion of oxidized LDL by macrophages. -/
  e : ℝ
  /-- Saturation constant for monocyte-induced LDL oxidation. -/
  f : ℝ
  /-- Death rate of monocytes. -/
  ε : ℝ
  /-- Wall shear stress parameter. -/
  σ : ℝ

/-- Nonnegativity of all eight dimensionless atherosclerosis model parameters. -/
@[expose] def AtheroParams.IsNonneg (p : AtheroParams) : Prop :=
  0 ≤ p.a ∧ 0 ≤ p.b ∧ 0 ≤ p.c ∧ 0 ≤ p.d ∧ 0 ≤ p.e ∧ 0 ≤ p.f ∧ 0 ≤ p.ε ∧ 0 ≤ p.σ

theorem AtheroParams.isNonneg_def (p : AtheroParams) :
    p.IsNonneg =
      (0 ≤ p.a ∧ 0 ≤ p.b ∧ 0 ≤ p.c ∧ 0 ≤ p.d ∧ 0 ≤ p.e ∧ 0 ≤ p.f ∧ 0 ≤ p.ε ∧ 0 ≤ p.σ) := rfl
@[grind =] theorem AtheroParams.isNonneg_iff {p : AtheroParams} :
    p.IsNonneg ↔
      0 ≤ p.a ∧ 0 ≤ p.b ∧ 0 ≤ p.c ∧ 0 ≤ p.d ∧ 0 ≤ p.e ∧ 0 ≤ p.f ∧ 0 ≤ p.ε ∧ 0 ≤ p.σ := Iff.rfl

theorem AtheroParams.IsNonneg.a_nonneg {p : AtheroParams} (hp : p.IsNonneg) : 0 ≤ p.a := hp.1
theorem AtheroParams.IsNonneg.b_nonneg {p : AtheroParams} (hp : p.IsNonneg) : 0 ≤ p.b := hp.2.1
theorem AtheroParams.IsNonneg.c_nonneg {p : AtheroParams} (hp : p.IsNonneg) : 0 ≤ p.c := hp.2.2.1
theorem AtheroParams.IsNonneg.d_nonneg {p : AtheroParams} (hp : p.IsNonneg) : 0 ≤ p.d := hp.2.2.2.1
theorem AtheroParams.IsNonneg.e_nonneg {p : AtheroParams} (hp : p.IsNonneg) : 0 ≤ p.e :=
  hp.2.2.2.2.1
theorem AtheroParams.IsNonneg.f_nonneg {p : AtheroParams} (hp : p.IsNonneg) : 0 ≤ p.f :=
  hp.2.2.2.2.2.1
theorem AtheroParams.IsNonneg.ε_nonneg {p : AtheroParams} (hp : p.IsNonneg) : 0 ≤ p.ε :=
  hp.2.2.2.2.2.2.1
theorem AtheroParams.IsNonneg.σ_nonneg {p : AtheroParams} (hp : p.IsNonneg) : 0 ≤ p.σ :=
  hp.2.2.2.2.2.2.2

/-- Strict positivity of all eight dimensionless atherosclerosis model parameters. -/
@[expose] def AtheroParams.IsPositive (p : AtheroParams) : Prop :=
  0 < p.a ∧ 0 < p.b ∧ 0 < p.c ∧ 0 < p.d ∧ 0 < p.e ∧ 0 < p.f ∧ 0 < p.ε ∧ 0 < p.σ

theorem AtheroParams.isPositive_def (p : AtheroParams) :
    p.IsPositive =
      (0 < p.a ∧ 0 < p.b ∧ 0 < p.c ∧ 0 < p.d ∧ 0 < p.e ∧ 0 < p.f ∧ 0 < p.ε ∧ 0 < p.σ) := rfl
@[grind =] theorem AtheroParams.isPositive_iff {p : AtheroParams} :
    p.IsPositive ↔
      0 < p.a ∧ 0 < p.b ∧ 0 < p.c ∧ 0 < p.d ∧ 0 < p.e ∧ 0 < p.f ∧ 0 < p.ε ∧ 0 < p.σ := Iff.rfl

theorem AtheroParams.IsPositive.a_pos {p : AtheroParams} (hp : p.IsPositive) : 0 < p.a := hp.1
theorem AtheroParams.IsPositive.b_pos {p : AtheroParams} (hp : p.IsPositive) : 0 < p.b := hp.2.1
theorem AtheroParams.IsPositive.c_pos {p : AtheroParams} (hp : p.IsPositive) : 0 < p.c := hp.2.2.1
theorem AtheroParams.IsPositive.d_pos {p : AtheroParams} (hp : p.IsPositive) : 0 < p.d :=
  hp.2.2.2.1
theorem AtheroParams.IsPositive.e_pos {p : AtheroParams} (hp : p.IsPositive) : 0 < p.e :=
  hp.2.2.2.2.1
theorem AtheroParams.IsPositive.f_pos {p : AtheroParams} (hp : p.IsPositive) : 0 < p.f :=
  hp.2.2.2.2.2.1
theorem AtheroParams.IsPositive.ε_pos {p : AtheroParams} (hp : p.IsPositive) : 0 < p.ε :=
  hp.2.2.2.2.2.2.1
theorem AtheroParams.IsPositive.σ_pos {p : AtheroParams} (hp : p.IsPositive) : 0 < p.σ :=
  hp.2.2.2.2.2.2.2

theorem AtheroParams.IsPositive.isNonneg {p : AtheroParams} (hp : p.IsPositive) : p.IsNonneg :=
  ⟨hp.a_pos.le, hp.b_pos.le, hp.c_pos.le, hp.d_pos.le,
    hp.e_pos.le, hp.f_pos.le, hp.ε_pos.le, hp.σ_pos.le⟩
theorem AtheroParams.IsPositive.one_add_σ_pos {p : AtheroParams} (hp : p.IsPositive) :
    0 < 1 + p.σ := by linarith [hp.σ_pos]

/-- Baseline parameter family fixing `a = 1`, `c = 1/20`, `f = 1`, `ε = 1/100`, `σ = 1` with free
bifurcation parameters `(b, d, e)`. -/
@[expose]
noncomputable def table1Params (b d e : ℝ) : AtheroParams := ⟨1, b, 1 / 20, d, e, 1, 1 / 100, 1⟩
theorem table1Params_def (b d e : ℝ) :
    table1Params b d e = ⟨1, b, 1 / 20, d, e, 1, 1 / 100, 1⟩ := rfl
@[simp, grind =] theorem table1Params_a (b d e : ℝ) : (table1Params b d e).a = 1 := rfl
@[simp, grind =] theorem table1Params_b (b d e : ℝ) : (table1Params b d e).b = b := rfl
@[simp, grind =] theorem table1Params_c (b d e : ℝ) : (table1Params b d e).c = 1 / 20 := rfl
@[simp, grind =] theorem table1Params_d (b d e : ℝ) : (table1Params b d e).d = d := rfl
@[simp, grind =] theorem table1Params_e (b d e : ℝ) : (table1Params b d e).e = e := rfl
@[simp, grind =] theorem table1Params_f (b d e : ℝ) : (table1Params b d e).f = 1 := rfl
@[simp, grind =] theorem table1Params_ε (b d e : ℝ) : (table1Params b d e).ε = 1 / 100 := rfl
@[simp, grind =] theorem table1Params_σ (b d e : ℝ) : (table1Params b d e).σ = 1 := rfl

/-- Default benchmark parameter tuple `table1Params (1 / 5) 3 1` (`b = 0.2, d = 3, e = 1`). -/
@[expose] noncomputable def defaultTable1Params : AtheroParams := table1Params (1 / 5) 3 1
theorem defaultTable1Params_def : defaultTable1Params = table1Params (1 / 5) 3 1 := rfl
@[simp, grind =] theorem defaultTable1Params_a : defaultTable1Params.a = 1 := rfl
@[simp, grind =] theorem defaultTable1Params_b : defaultTable1Params.b = 1 / 5 := rfl
@[simp, grind =] theorem defaultTable1Params_c : defaultTable1Params.c = 1 / 20 := rfl
@[simp, grind =] theorem defaultTable1Params_d : defaultTable1Params.d = 3 := rfl
@[simp, grind =] theorem defaultTable1Params_e : defaultTable1Params.e = 1 := rfl
@[simp, grind =] theorem defaultTable1Params_f : defaultTable1Params.f = 1 := rfl
@[simp, grind =] theorem defaultTable1Params_ε : defaultTable1Params.ε = 1 / 100 := rfl
@[simp, grind =] theorem defaultTable1Params_σ : defaultTable1Params.σ = 1 := rfl

/-- `table1Params b d e` has strictly positive parameters when `0 < b`, `0 < d`, and `0 < e`. -/
theorem isPositive_table1Params {b d e : ℝ} (hb : 0 < b) (hd : 0 < d) (he : 0 < e) :
    (table1Params b d e).IsPositive := by
  simp only [AtheroParams.isPositive_iff, table1Params_a, table1Params_b, table1Params_c,
    table1Params_d, table1Params_e, table1Params_f, table1Params_ε, table1Params_σ]
  exact ⟨by norm_num, hb, by norm_num, hd, he, by norm_num, by norm_num, by norm_num⟩

/-- `defaultTable1Params` has strictly positive parameters. -/
theorem isPositive_defaultTable1Params : defaultTable1Params.IsPositive :=
  isPositive_table1Params (by norm_num) (by norm_num) (by norm_num)

/-- `defaultTable1Params` has nonnegative parameters. -/
theorem isNonneg_defaultTable1Params : defaultTable1Params.IsNonneg :=
  isPositive_defaultTable1Params.isNonneg

/-! ### 2. Full 4D System, Decoupled 3D System, and Positive-Orthant Invariance -/

/-- Decoupled 3D vector field `(m', M', L')` for monocyte, macrophage, and oxidized LDL
concentrations `(m, M, L) = (x.1, x.2.1, x.2.2)`. -/
@[expose] noncomputable def fullField3D (p : AtheroParams) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((p.a * x.2.2 / ((1 + p.σ) * (1 + x.2.2)) - p.ε - p.c) * x.1,
   p.c * x.1 - p.b * x.2.1 * x.2.2 / (1 + x.2.2),
   p.d * x.1 / (p.f + x.1) - p.e * x.2.2 * x.2.1 - x.2.2)
theorem fullField3D_def (p : AtheroParams) (x : ℝ × ℝ × ℝ) :
    fullField3D p x =
      ((p.a * x.2.2 / ((1 + p.σ) * (1 + x.2.2)) - p.ε - p.c) * x.1,
       p.c * x.1 - p.b * x.2.1 * x.2.2 / (1 + x.2.2),
       p.d * x.1 / (p.f + x.1) - p.e * x.2.2 * x.2.1 - x.2.2) := rfl
@[simp, grind =] theorem fullField3D_apply (p : AtheroParams) (m M L : ℝ) :
    fullField3D p (m, M, L) =
      ((p.a * L / ((1 + p.σ) * (1 + L)) - p.ε - p.c) * m,
       p.c * m - p.b * M * L / (1 + L),
       p.d * m / (p.f + m) - p.e * L * M - L) := rfl

/-- Full 4D vector field `(m', M', L', F')` for monocytes `m`, macrophages `M`, oxidized LDL `L`,
and foam cells `F` represented as `(m, M, L, F) = (x.1, x.2.1, x.2.2.1, x.2.2.2)`. -/
@[expose] noncomputable def fullField4D (p : AtheroParams) (x : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let y := fullField3D p (x.1, x.2.1, x.2.2.1)
  (y.1, y.2.1, y.2.2, p.b * x.2.2.1 * x.2.1 / (1 + x.2.2.1))
theorem fullField4D_def (p : AtheroParams) (x : ℝ × ℝ × ℝ × ℝ) :
    fullField4D p x =
      ((p.a * x.2.2.1 / ((1 + p.σ) * (1 + x.2.2.1)) - p.ε - p.c) * x.1,
       p.c * x.1 - p.b * x.2.1 * x.2.2.1 / (1 + x.2.2.1),
       p.d * x.1 / (p.f + x.1) - p.e * x.2.2.1 * x.2.1 - x.2.2.1,
       p.b * x.2.2.1 * x.2.1 / (1 + x.2.2.1)) := rfl
@[simp, grind =] theorem fullField4D_apply (p : AtheroParams) (m M L F : ℝ) :
    fullField4D p (m, M, L, F) =
      ((p.a * L / ((1 + p.σ) * (1 + L)) - p.ε - p.c) * m,
       p.c * m - p.b * M * L / (1 + L),
       p.d * m / (p.f + m) - p.e * L * M - L,
       p.b * L * M / (1 + L)) := rfl

/-- Open admissible domain `{x | 0 < p.f + m ∧ 0 < 1 + L}` of `fullField3D p`. -/
@[expose]
def admissibleDom3D (p : AtheroParams) : Set (ℝ × ℝ × ℝ) := {x | 0 < p.f + x.1 ∧ 0 < 1 + x.2.2}
theorem admissibleDom3D_def (p : AtheroParams) :
    admissibleDom3D p = {x | 0 < p.f + x.1 ∧ 0 < 1 + x.2.2} := rfl
@[simp, grind =] theorem mem_admissibleDom3D_iff {p : AtheroParams} {x : ℝ × ℝ × ℝ} :
    x ∈ admissibleDom3D p ↔ 0 < p.f + x.1 ∧ 0 < 1 + x.2.2 := Iff.rfl

/-- Open admissible domain `{x | 0 < p.f + m ∧ 0 < 1 + L}` of `fullField4D p`. -/
@[expose] def admissibleDom4D (p : AtheroParams) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | 0 < p.f + x.1 ∧ 0 < 1 + x.2.2.1}
theorem admissibleDom4D_def (p : AtheroParams) :
    admissibleDom4D p = {x | 0 < p.f + x.1 ∧ 0 < 1 + x.2.2.1} := rfl
@[simp, grind =] theorem mem_admissibleDom4D_iff {p : AtheroParams} {x : ℝ × ℝ × ℝ × ℝ} :
    x ∈ admissibleDom4D p ↔ 0 < p.f + x.1 ∧ 0 < 1 + x.2.2.1 := Iff.rfl

theorem isOpen_admissibleDom3D (p : AtheroParams) : IsOpen (admissibleDom3D p) :=
  (isOpen_lt continuous_const (continuous_const.add continuous_fst)).inter
    (isOpen_lt continuous_const (continuous_const.add (continuous_snd.comp continuous_snd)))

theorem isOpen_admissibleDom4D (p : AtheroParams) : IsOpen (admissibleDom4D p) :=
  (isOpen_lt continuous_const (continuous_const.add continuous_fst)).inter
    (isOpen_lt continuous_const
      (continuous_const.add (continuous_fst.comp (continuous_snd.comp continuous_snd))))

private lemma hasDerivWithinAt_prod3_iff {m M L : ℝ → ℝ} {dm dM dL : ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun r ↦ (m r, M r, L r)) (dm, dM, dL) s t ↔
      HasDerivWithinAt m dm s t ∧ HasDerivWithinAt M dM s t ∧ HasDerivWithinAt L dL s t :=
  ⟨fun h ↦ ⟨(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t h,
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t h),
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t h)⟩,
    fun ⟨hm, hM, hL⟩ ↦ hm.prodMk (hM.prodMk hL)⟩

private lemma hasDerivWithinAt_prod4_iff {m M L F : ℝ → ℝ} {dm dM dL dF : ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun r ↦ (m r, M r, L r, F r)) (dm, dM, dL, dF) s t ↔
      HasDerivWithinAt (fun r ↦ (m r, M r, L r)) (dm, dM, dL) s t ∧ HasDerivWithinAt F dF s t := by
  rw [hasDerivWithinAt_prod3_iff]
  refine ⟨fun h ↦ ?_, fun ⟨⟨hm, hM, hL⟩, hF⟩ ↦ hm.prodMk (hM.prodMk (hL.prodMk hF))⟩
  have h2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t h
  have h3 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t h2
  exact ⟨⟨(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t h,
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t h2,
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h3⟩,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h3⟩

private lemma foamCell_integral_iff_Icc {p : AtheroParams} {M L F : ℝ → ℝ} {F₀ T : ℝ}
    (hT : 0 ≤ T) (hM : ContinuousOn M (Icc 0 T)) (hL : ContinuousOn L (Icc 0 T))
    (hdom : ∀ s ∈ Icc 0 T, 0 < 1 + L s) :
    (F 0 = F₀ ∧ ∀ t ∈ Icc 0 T,
      HasDerivWithinAt F (p.b * L t * M t / (1 + L t)) (Icc 0 T) t) ↔
      (∀ t ∈ Icc 0 T, F t = F₀ + ∫ s in (0 : ℝ)..t, p.b * L s * M s / (1 + L s)) := by
  let g : ℝ → ℝ := fun s ↦ p.b * L s * M s / (1 + L s)
  have hg : ContinuousOn g (Icc 0 T) :=
    ((continuousOn_const.mul hL).mul hM).div (continuousOn_const.add hL) fun s hs ↦ (hdom s hs).ne'
  set g' : ℝ → ℝ := fun s ↦ g (projIcc 0 T hT s)
  have hg' : Continuous g' :=
    hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.mem _
  have hgg' : ∀ s ∈ Icc 0 T, g' s = g s := fun s hs ↦ by simp only [g', projIcc_of_mem hT hs]
  have hprim : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun u ↦ F₀ + ∫ s in (0 : ℝ)..u, g' s) (g t) (Icc 0 T) t := fun t ht ↦ by
    simpa only [hgg' t ht] using
      ((hg'.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add F₀).hasDerivWithinAt (s := Icc 0 T)
  refine ⟨fun ⟨hF0, hdF⟩ t ht ↦ ?_, fun hEq ↦ ?_⟩
  · have hdiff : ∀ s ∈ Icc 0 T,
        HasDerivWithinAt (fun u ↦ F u - (F₀ + ∫ r in (0 : ℝ)..u, g' r)) 0 (Icc 0 T) s :=
      fun s hs ↦ ((hdF s hs).sub (hprim s hs)).congr_deriv (sub_self _)
    have hconst := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff
      (fun _ _ ↦ norm_zero.le) (convex_Icc 0 T) ⟨le_rfl, hT⟩ ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hF0, intervalIntegral.integral_same, add_zero,
      sub_self, sub_eq_zero] at hconst
    rw [hconst, intervalIntegral.integral_congr
      (fun s hs ↦ hgg' s (by rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩))]
  · have hEq' : EqOn F (fun u ↦ F₀ + ∫ s in (0 : ℝ)..u, g' s) (Icc 0 T) := fun u hu ↦ by
      rw [hEq u hu, intervalIntegral.integral_congr
        (fun s hs ↦ (hgg' s (by rw [uIcc_of_le hu.1] at hs; exact ⟨hs.1, hs.2.trans hu.2⟩)).symm)]
    exact ⟨by rw [hEq 0 ⟨le_rfl, hT⟩, intervalIntegral.integral_same, add_zero],
      fun t ht ↦ (hprim t ht).congr hEq' (hEq' ht)⟩

/-- **Exact decoupling theorem on `[0, T]`**: `(m, M, L, F)` solves `fullField4D p` on
`admissibleDom4D p` iff `(m, M, L)` solves `fullField3D p` on `admissibleDom3D p` and
`F(t) = F₀ + ∫ s in 0..t, p.b * L(s) * M(s) / (1 + L(s))` on `[0, T]`. -/
theorem isLocalForwardODESol_fullField4D_iff (p : AtheroParams) (m₀ M₀ L₀ F₀ T : ℝ)
    (m M L F : ℝ → ℝ) :
    IsLocalForwardODESol (fullField4D p) (admissibleDom4D p) (m₀, M₀, L₀, F₀) T
      (fun t ↦ (m t, M t, L t, F t)) ↔
      IsLocalForwardODESol (fullField3D p) (admissibleDom3D p) (m₀, M₀, L₀) T
        (fun t ↦ (m t, M t, L t)) ∧
        ∀ t ∈ Icc 0 T, F t = F₀ + ∫ s in (0 : ℝ)..t, p.b * L s * M s / (1 + L s) := by
  refine ⟨fun h ↦ ?_, fun ⟨h3, hF⟩ ↦ ?_⟩
  · have h0 := h.apply_zero; simp only [Prod.mk.injEq] at h0
    have h3 : IsLocalForwardODESol (fullField3D p) (admissibleDom3D p) (m₀, M₀, L₀) T
        (fun t ↦ (m t, M t, L t)) :=
      ⟨h.nonneg, by simp [h0.1, h0.2.1, h0.2.2.1], fun t ht ↦ h.mem_domain ht,
        fun t ht ↦ (hasDerivWithinAt_prod4_iff.mp (h.hasDerivWithinAt ht)).1⟩
    exact ⟨h3, (foamCell_integral_iff_Icc h3.nonneg
      ((continuous_fst.comp continuous_snd).comp_continuousOn h3.continuousOn)
      ((continuous_snd.comp continuous_snd).comp_continuousOn h3.continuousOn)
      (fun s hs ↦ (h3.mem_domain hs).2)).mp ⟨h0.2.2.2,
        fun t ht ↦ (hasDerivWithinAt_prod4_iff.mp (h.hasDerivWithinAt ht)).2⟩⟩
  · obtain ⟨hF0, hdF⟩ := (foamCell_integral_iff_Icc h3.nonneg
      ((continuous_fst.comp continuous_snd).comp_continuousOn h3.continuousOn)
      ((continuous_snd.comp continuous_snd).comp_continuousOn h3.continuousOn)
      (fun s hs ↦ (h3.mem_domain hs).2)).mpr hF
    have h0 := h3.apply_zero; simp only [Prod.mk.injEq] at h0
    exact ⟨h3.nonneg, by simp [h0.1, h0.2.1, h0.2.2, hF0], fun t ht ↦ h3.mem_domain ht,
      fun t ht ↦ hasDerivWithinAt_prod4_iff.mpr ⟨h3.hasDerivWithinAt ht, hdF t ht⟩⟩

/-- **Exact decoupling theorem on `[0, ∞)`**: `(m, M, L, F)` solves `fullField4D p` on
`admissibleDom4D p` iff `(m, M, L)` solves `fullField3D p` on `admissibleDom3D p` and
`F(t) = F₀ + ∫ s in 0..t, p.b * L(s) * M(s) / (1 + L(s))` for all `t ≥ 0`. -/
theorem isGlobalForwardODESol_fullField4D_iff (p : AtheroParams) (m₀ M₀ L₀ F₀ : ℝ)
    (m M L F : ℝ → ℝ) :
    IsGlobalForwardODESol (fullField4D p) (admissibleDom4D p) (m₀, M₀, L₀, F₀)
      (fun t ↦ (m t, M t, L t, F t)) ↔
      IsGlobalForwardODESol (fullField3D p) (admissibleDom3D p) (m₀, M₀, L₀)
        (fun t ↦ (m t, M t, L t)) ∧
        ∀ t ≥ 0, F t = F₀ + ∫ s in (0 : ℝ)..t, p.b * L s * M s / (1 + L s) := by
  refine ⟨fun h ↦ ?_, fun ⟨h3, hF⟩ ↦ ?_⟩
  · have h0 := h.apply_zero; simp only [Prod.mk.injEq] at h0
    exact ⟨⟨by simp [h0.1, h0.2.1, h0.2.2.1], fun t ht ↦ h.mem_domain ht,
      fun t ht ↦ (hasDerivWithinAt_prod4_iff.mp (h.hasDerivWithinAt ht)).1⟩,
      fun t ht ↦ ((isLocalForwardODESol_fullField4D_iff p m₀ M₀ L₀ F₀ t m M L F).mp
        (h.restrict_Icc ht)).2 t ⟨ht, le_rfl⟩⟩
  · have h0 := h3.apply_zero; simp only [Prod.mk.injEq] at h0
    refine ⟨by simp [h0.1, h0.2.1, h0.2.2, hF 0 le_rfl], fun t ht ↦ h3.mem_domain ht,
      fun t (ht : 0 ≤ t) ↦ ?_⟩
    have hloc := (isLocalForwardODESol_fullField4D_iff p m₀ M₀ L₀ F₀ (t + 1) m M L F).mpr
      ⟨h3.restrict_Icc (by linarith), fun s hs ↦ hF s hs.1⟩
    exact (hloc.hasDerivWithinAt ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin <|
      mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (lt_add_one t)))
        fun _ hs ↦ ⟨hs.1, hs.2.le⟩

/-- **Monotonicity of foam-cell accumulation on `[0, T]`** when `0 ≤ p.b` and `M, L ≥ 0`. -/
theorem foamCell_monotoneOn_Icc {p : AtheroParams} {m₀ M₀ L₀ F₀ T : ℝ} {m M L F : ℝ → ℝ}
    (hsol : IsLocalForwardODESol (fullField4D p) (admissibleDom4D p) (m₀, M₀, L₀, F₀) T
      (fun t ↦ (m t, M t, L t, F t)))
    (hb : 0 ≤ p.b) (hM : ∀ t ∈ Icc 0 T, 0 ≤ M t) (hL : ∀ t ∈ Icc 0 T, 0 ≤ L t) :
    MonotoneOn F (Icc 0 T) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have hd : ∀ s ∈ Ico t₁ t₂,
      HasDerivWithinAt F (p.b * L s * M s / (1 + L s)) (Ici s) s := fun s hs ↦
    (hasDerivWithinAt_prod4_iff.mp
      (hsol.hasDerivWithinAt_Ici ⟨ht₁.1.trans hs.1, hs.2.trans_le ht₂.2⟩)).2
  have hcont : ContinuousOn F (Icc t₁ t₂) :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).comp_continuousOn
      hsol.continuousOn).mono (Icc_subset_Icc ht₁.1 ht₂.2)
  have hneg := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun r ↦ -F r) (lam := 0)
    hcont.neg (fun s hs ↦ (hd s hs).neg) (fun s hs ↦ by
      have hsI : s ∈ Icc 0 T := ⟨ht₁.1.trans hs.1, hs.2.le.trans ht₂.2⟩
      have hpos := div_nonneg (mul_nonneg (mul_nonneg hb (hL s hsI)) (hM s hsI))
        (hsol.mem_domain hsI).2.le
      linarith) ⟨hle, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hneg; linarith

/-- **Monotonicity of foam-cell accumulation on `[0, ∞)`** when `0 ≤ p.b` and `M, L ≥ 0`. -/
theorem foamCell_monotoneOn_Ici {p : AtheroParams} {m₀ M₀ L₀ F₀ : ℝ} {m M L F : ℝ → ℝ}
    (hsol : IsGlobalForwardODESol (fullField4D p) (admissibleDom4D p) (m₀, M₀, L₀, F₀)
      (fun t ↦ (m t, M t, L t, F t)))
    (hb : 0 ≤ p.b) (hM : ∀ t ≥ 0, 0 ≤ M t) (hL : ∀ t ≥ 0, 0 ≤ L t) :
    MonotoneOn F (Ici 0) :=
  fun _ ht₁ _ ht₂ hle ↦ foamCell_monotoneOn_Icc (hsol.restrict_Icc ht₂) hb
    (fun t ht ↦ hM t ht.1) (fun t ht ↦ hL t ht.1) ⟨ht₁, hle⟩ ⟨ht₂, le_rfl⟩ hle

/-- **Integrating-factor identity for `m(t)` in `fullField3D p`** on `[0, T]`. -/
theorem fullField3D_monocyte_eq_exp_integral {p : AtheroParams} {m₀ M₀ L₀ T : ℝ} {m M L : ℝ → ℝ}
    (hσ : 1 + p.σ ≠ 0)
    (hsol : IsLocalForwardODESol (fullField3D p) (admissibleDom3D p) (m₀, M₀, L₀) T
      (fun t ↦ (m t, M t, L t)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    m t = m₀ * Real.exp
      (∫ s in (0 : ℝ)..t, (p.a * L s / ((1 + p.σ) * (1 + L s)) - p.ε - p.c)) := by
  let g : ℝ → ℝ := fun s ↦ p.a * L s / ((1 + p.σ) * (1 + L s)) - p.ε - p.c
  have hL_cont : ContinuousOn L (Icc 0 T) :=
    (continuous_snd.comp continuous_snd).comp_continuousOn hsol.continuousOn
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (((continuousOn_const.mul hL_cont).div
      (continuousOn_const.mul (continuousOn_const.add hL_cont))
      (fun s hs ↦ mul_ne_zero hσ (hsol.mem_domain hs).2.ne')).sub continuousOn_const).sub
      continuousOn_const
  have hm_deriv : ∀ u ∈ Icc 0 T, HasDerivWithinAt m (g u • m u) (Icc 0 T) u := fun u hu ↦
    ((hasDerivWithinAt_prod3_iff.mp (hsol.hasDerivWithinAt hu)).1).congr_deriv (by
      simp [g, smul_eq_mul])
  have hexp := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Icc hg_cont
    hm_deriv ⟨le_rfl, hsol.nonneg⟩ ht
  rw [(Prod.mk.inj hsol.apply_zero).1, smul_eq_mul, mul_comm] at hexp; exact hexp

/-- **Invariance of the monocyte-free plane `m = 0` in `fullField3D p`**. -/
theorem fullField3D_monocyte_zero_invariant {p : AtheroParams} {M₀ L₀ T : ℝ} {m M L : ℝ → ℝ}
    (hσ : 1 + p.σ ≠ 0)
    (hsol : IsLocalForwardODESol (fullField3D p) (admissibleDom3D p) (0, M₀, L₀) T
      (fun t ↦ (m t, M t, L t)))
    {t : ℝ} (ht : t ∈ Icc 0 T) : m t = 0 := by
  rw [fullField3D_monocyte_eq_exp_integral hσ hsol ht, zero_mul]

/-- **Strict positivity preservation of monocytes `m(0) > 0 → m(t) > 0` in `fullField3D p`**. -/
theorem fullField3D_monocyte_pos_invariant {p : AtheroParams} {m₀ M₀ L₀ T : ℝ} {m M L : ℝ → ℝ}
    (hσ : 1 + p.σ ≠ 0) (hm₀ : 0 < m₀)
    (hsol : IsLocalForwardODESol (fullField3D p) (admissibleDom3D p) (m₀, M₀, L₀) T
      (fun t ↦ (m t, M t, L t)))
    {t : ℝ} (ht : t ∈ Icc 0 T) : 0 < m t := by
  rw [fullField3D_monocyte_eq_exp_integral hσ hsol ht]; exact mul_pos hm₀ (Real.exp_pos _)

private lemma nonneg_of_linear_source_Icc {y α β : ℝ → ℝ} {T : ℝ}
    (hy_cont : ContinuousOn y (Icc 0 T)) (hα_cont : ContinuousOn α (Icc 0 T))
    (hy0 : 0 ≤ y 0) (hβ : ∀ s ∈ Icc 0 T, 0 ≤ β s)
    (hd : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (β s - α s * y s) (Ici s) s) :
    ∀ t ∈ Icc 0 T, 0 ≤ y t := fun t ht ↦ by
  have hle : (0 : ℝ) ≤ T := ht.1.trans ht.2
  set α' : ℝ → ℝ := fun s ↦ α (projIcc 0 T hle s)
  have hα' : Continuous α' :=
    hα_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.mem _
  have hαα' : ∀ s ∈ Icc 0 T, α' s = α s := fun s hs ↦ by simp only [α', projIcc_of_mem hle hs]
  let A : ℝ → ℝ := fun u ↦ ∫ r in (0 : ℝ)..u, α' r
  have hz_cont : ContinuousOn (fun u ↦ -(Real.exp (A u) * y u)) (Icc 0 T) :=
    (((Real.continuous_exp.comp
      (intervalIntegral.continuous_primitive (fun _ _ ↦ hα'.intervalIntegrable _ _) 0)).continuousOn
      ).mul hy_cont).neg
  have hz_deriv : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun u ↦ -(Real.exp (A u) * y u)) (-(Real.exp (A s) * β s)) (Ici s) s :=
    fun s hs ↦ by
      have hA_d : HasDerivWithinAt A (α s) (Ici s) s := by
        simpa only [hαα' s (Ico_subset_Icc_self hs)] using
          (hα'.integral_hasStrictDerivAt 0 s).hasDerivAt.hasDerivWithinAt (s := Ici s)
      exact ((hA_d.exp.mul (hd s hs)).congr_deriv (by ring)).neg
  have hz_le := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hz_cont hz_deriv
    (fun s hs ↦ by
      have hpos := mul_nonneg (Real.exp_pos (A s)).le (hβ s (Ico_subset_Icc_self hs)); linarith) ht
  simp only [A, intervalIntegral.integral_same, Real.exp_zero, one_mul, zero_mul, neg_zero,
    mul_one] at hz_le
  exact nonneg_of_mul_nonneg_right (by linarith) (Real.exp_pos _)

/-- **Positive-orthant forward invariance on `[0, T]` for `fullField3D p`**. -/
theorem fullField3D_nonneg_Icc {p : AtheroParams} {m₀ M₀ L₀ T : ℝ} {m M L : ℝ → ℝ}
    (hp : p.IsNonneg) (hσ : 1 + p.σ ≠ 0) (hm₀ : 0 ≤ m₀) (hM₀ : 0 ≤ M₀) (hL₀ : 0 ≤ L₀)
    (hsol : IsLocalForwardODESol (fullField3D p) (admissibleDom3D p) (m₀, M₀, L₀) T
      (fun t ↦ (m t, M t, L t)))
    {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ m t ∧ 0 ≤ M t ∧ 0 ≤ L t := by
  have hm_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ m s := fun s hs ↦ by
    rw [fullField3D_monocyte_eq_exp_integral hσ hsol hs]; exact mul_nonneg hm₀ (Real.exp_pos _).le
  have hM_cont : ContinuousOn M (Icc 0 T) :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hsol.continuousOn
  have hL_cont : ContinuousOn L (Icc 0 T) :=
    (continuous_snd.comp continuous_snd).comp_continuousOn hsol.continuousOn
  have h0 := hsol.apply_zero; simp only [Prod.mk.injEq] at h0
  exact ⟨hm_nonneg t ht,
    nonneg_of_linear_source_Icc (α := fun s ↦ p.b * L s / (1 + L s)) (β := fun s ↦ p.c * m s)
      hM_cont ((continuousOn_const.mul hL_cont).div (continuousOn_const.add hL_cont)
        fun s hs ↦ (hsol.mem_domain hs).2.ne') (by rw [h0.2.1]; exact hM₀)
      (fun s hs ↦ mul_nonneg hp.c_nonneg (hm_nonneg s hs))
      (fun s hs ↦ ((hasDerivWithinAt_prod3_iff.mp (hsol.hasDerivWithinAt_Ici hs)).2.1).congr_deriv
        (by ring)) t ht,
    nonneg_of_linear_source_Icc (α := fun s ↦ p.e * M s + 1)
      (β := fun s ↦ p.d * m s / (p.f + m s)) hL_cont
      ((continuousOn_const.mul hM_cont).add continuousOn_const) (by rw [h0.2.2]; exact hL₀)
      (fun s hs ↦ div_nonneg (mul_nonneg hp.d_nonneg (hm_nonneg s hs)) (hsol.mem_domain hs).1.le)
      (fun s hs ↦ ((hasDerivWithinAt_prod3_iff.mp (hsol.hasDerivWithinAt_Ici hs)).2.2).congr_deriv
        (by ring)) t ht⟩

/-- **Global positive-orthant forward invariance on `[0, ∞)` for `fullField3D p`** under
`p.IsPositive`. -/
theorem fullField3D_nonneg_Ici {p : AtheroParams} {m₀ M₀ L₀ : ℝ} {m M L : ℝ → ℝ}
    (hp : p.IsPositive) (hm₀ : 0 ≤ m₀) (hM₀ : 0 ≤ M₀) (hL₀ : 0 ≤ L₀)
    (hsol : IsGlobalForwardODESol (fullField3D p) (admissibleDom3D p) (m₀, M₀, L₀)
      (fun t ↦ (m t, M t, L t)))
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ m t ∧ 0 ≤ M t ∧ 0 ≤ L t :=
  fullField3D_nonneg_Icc hp.isNonneg hp.one_add_σ_pos.ne' hm₀ hM₀ hL₀ (hsol.restrict_Icc ht)
    ⟨ht, le_rfl⟩

/-! ### 3. Quasi-Steady-State Approximation (QSSA) and Reduced 2D Planar System -/

/-- Quasi-steady-state oxidized LDL concentration `L_s(m, M) = d * m / ((f + m) * (M * e + 1))`. -/
@[expose] noncomputable def qssaLDL (p : AtheroParams) (m M : ℝ) : ℝ :=
  p.d * m / ((p.f + m) * (M * p.e + 1))
theorem qssaLDL_def (p : AtheroParams) (m M : ℝ) :
    qssaLDL p m M = p.d * m / ((p.f + m) * (M * p.e + 1)) := rfl
@[simp, grind =] theorem qssaLDL_apply (p : AtheroParams) (m M : ℝ) :
    qssaLDL p m M = p.d * m / ((p.f + m) * (M * p.e + 1)) := rfl
/-- Zero monocyte concentration yields zero quasi-steady-state oxidized LDL concentration. -/
theorem qssaLDL_zero_left (p : AtheroParams) (M : ℝ) : qssaLDL p 0 M = 0 := by simp

/-- **Exact QSSA characterization**: when `M * p.e + 1 ≠ 0`, `(fullField3D p (m, M, L)).2.2 = 0` iff
`L = qssaLDL p m M`. -/
theorem fullField3D_ldl_eq_zero_iff {p : AtheroParams} {m M L : ℝ} (hMe : M * p.e + 1 ≠ 0) :
    (fullField3D p (m, M, L)).2.2 = 0 ↔ L = qssaLDL p m M := by
  simp only [fullField3D_apply, qssaLDL_apply]
  rw [show p.d * m / (p.f + m) - p.e * L * M - L = p.d * m / (p.f + m) - L * (M * p.e + 1) by ring,
    sub_eq_zero, eq_comm, ← div_div, eq_div_iff hMe]

/-- **Polynomial QSSA characterization**: when `p.f + m ≠ 0`, `(fullField3D p (m, M, L)).2.2 = 0`
iff `(p.f + m) * (M * p.e + 1) * L = p.d * m`. -/
theorem fullField3D_ldl_eq_zero_iff_mul {p : AtheroParams} {m M L : ℝ} (hfm : p.f + m ≠ 0) :
    (fullField3D p (m, M, L)).2.2 = 0 ↔ (p.f + m) * (M * p.e + 1) * L = p.d * m := by
  simp only [fullField3D_apply]
  rw [show p.d * m / (p.f + m) - p.e * L * M - L = p.d * m / (p.f + m) - L * (M * p.e + 1) by ring,
    sub_eq_zero, div_eq_iff hfm]
  exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

/-- Desingularized common denominator `D(m, M) = (f + m) * (M * e + 1) + d * m` of the reduced
planar atherosclerosis ODE. -/
@[expose] def reducedDenom (p : AtheroParams) (m M : ℝ) : ℝ :=
  (p.f + m) * (M * p.e + 1) + p.d * m
theorem reducedDenom_def (p : AtheroParams) (m M : ℝ) :
    reducedDenom p m M = (p.f + m) * (M * p.e + 1) + p.d * m := rfl
@[simp, grind =] theorem reducedDenom_apply (p : AtheroParams) (m M : ℝ) :
    reducedDenom p m M = (p.f + m) * (M * p.e + 1) + p.d * m := rfl

/-- Open admissible domain `{q | 0 < f + m ∧ 0 < M * e + 1 ∧ 0 < D(m, M)}` of the reduced planar
system. -/
@[expose] def admissibleDom (p : AtheroParams) : Set (ℝ × ℝ) :=
  {q | 0 < p.f + q.1 ∧ 0 < q.2 * p.e + 1 ∧ 0 < reducedDenom p q.1 q.2}
theorem admissibleDom_def (p : AtheroParams) :
    admissibleDom p = {q | 0 < p.f + q.1 ∧ 0 < q.2 * p.e + 1 ∧ 0 < reducedDenom p q.1 q.2} := rfl
@[simp, grind =] theorem mem_admissibleDom_iff {p : AtheroParams} {q : ℝ × ℝ} :
    q ∈ admissibleDom p ↔
      0 < p.f + q.1 ∧ 0 < q.2 * p.e + 1 ∧ 0 < reducedDenom p q.1 q.2 := Iff.rfl

/-- `admissibleDom p` is an open subset of `ℝ × ℝ`. -/
theorem isOpen_admissibleDom (p : AtheroParams) : IsOpen (admissibleDom p) := by
  have h1 : IsOpen {q : ℝ × ℝ | 0 < p.f + q.1} :=
    isOpen_lt continuous_const (continuous_const.add continuous_fst)
  have h2 : IsOpen {q : ℝ × ℝ | 0 < q.2 * p.e + 1} :=
    isOpen_lt continuous_const ((continuous_snd.mul continuous_const).add continuous_const)
  have h3 : IsOpen {q : ℝ × ℝ | 0 < reducedDenom p q.1 q.2} :=
    isOpen_lt continuous_const (((continuous_const.add continuous_fst).mul
      ((continuous_snd.mul continuous_const).add continuous_const)).add
      (continuous_const.mul continuous_fst))
  simpa only [admissibleDom_def, ofPred_and, and_assoc] using h1.inter (h2.inter h3)

/-- Every point `(0, M)` with `0 < p.f` and `0 < M * p.e + 1` lies in `admissibleDom p`. -/
theorem zero_fst_mem_admissibleDom {p : AtheroParams} {M : ℝ}
    (hf : 0 < p.f) (hMe : 0 < M * p.e + 1) : (0, M) ∈ admissibleDom p := by
  simp only [mem_admissibleDom_iff, reducedDenom_apply, add_zero, mul_zero]
  exact ⟨hf, hMe, mul_pos hf hMe⟩

/-- `{q | 0 ≤ q.1 ∧ 0 ≤ q.2} ⊆ admissibleDom p` whenever `0 < p.f`, `0 ≤ p.d`, and `0 ≤ p.e`. -/
theorem nonneg_quadrant_subset_admissibleDom_of {p : AtheroParams}
    (hf : 0 < p.f) (hd : 0 ≤ p.d) (he : 0 ≤ p.e) :
    {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} ⊆ admissibleDom p := fun _ ⟨hm, _⟩ ↦
  ⟨by linarith, by nlinarith, add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by nlinarith))
    (mul_nonneg hd hm)⟩

/-- Under `p.IsPositive`, `{q | 0 ≤ q.1 ∧ 0 ≤ q.2} ⊆ admissibleDom p`. -/
theorem nonneg_quadrant_subset_admissibleDom {p : AtheroParams} (hp : p.IsPositive) :
    {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} ⊆ admissibleDom p :=
  nonneg_quadrant_subset_admissibleDom_of hp.f_pos hp.d_pos.le hp.e_pos.le

/-- First component `dm/dt` of the QSSA-reduced planar atherosclerosis ODE, in literal source
form. -/
@[expose] noncomputable def reducedField1 (p : AtheroParams) (m M : ℝ) : ℝ :=
  (p.a * p.d * m / ((p.f + m) * (M * p.e + 1) * (1 + p.σ)) *
    (1 + p.d * m / ((p.f + m) * (M * p.e + 1)))⁻¹ - p.ε - p.c) * m
theorem reducedField1_def (p : AtheroParams) (m M : ℝ) :
    reducedField1 p m M =
      (p.a * p.d * m / ((p.f + m) * (M * p.e + 1) * (1 + p.σ)) *
        (1 + p.d * m / ((p.f + m) * (M * p.e + 1)))⁻¹ - p.ε - p.c) * m := rfl
@[simp, grind =] theorem reducedField1_apply (p : AtheroParams) (m M : ℝ) :
    reducedField1 p m M =
      (p.a * p.d * m / ((p.f + m) * (M * p.e + 1) * (1 + p.σ)) *
        (1 + p.d * m / ((p.f + m) * (M * p.e + 1)))⁻¹ - p.ε - p.c) * m := rfl

/-- Second component `dM/dt` of the QSSA-reduced planar atherosclerosis ODE, in literal source
form. -/
@[expose] noncomputable def reducedField2 (p : AtheroParams) (m M : ℝ) : ℝ :=
  p.c * m - p.b * M * p.d * m / ((p.f + m) * (M * p.e + 1)) *
    (1 + p.d * m / ((p.f + m) * (M * p.e + 1)))⁻¹
theorem reducedField2_def (p : AtheroParams) (m M : ℝ) :
    reducedField2 p m M =
      p.c * m - p.b * M * p.d * m / ((p.f + m) * (M * p.e + 1)) *
        (1 + p.d * m / ((p.f + m) * (M * p.e + 1)))⁻¹ := rfl
@[simp, grind =] theorem reducedField2_apply (p : AtheroParams) (m M : ℝ) :
    reducedField2 p m M =
      p.c * m - p.b * M * p.d * m / ((p.f + m) * (M * p.e + 1)) *
        (1 + p.d * m / ((p.f + m) * (M * p.e + 1)))⁻¹ := rfl

/-- Planar autonomous vector field `reducedField p (m, M)` for the QSSA-reduced model. -/
@[expose] noncomputable def reducedField (p : AtheroParams) (q : ℝ × ℝ) : ℝ × ℝ :=
  (reducedField1 p q.1 q.2, reducedField2 p q.1 q.2)
theorem reducedField_def (p : AtheroParams) (q : ℝ × ℝ) :
    reducedField p q = (reducedField1 p q.1 q.2, reducedField2 p q.1 q.2) := rfl
@[simp, grind =] theorem reducedField_apply (p : AtheroParams) (m M : ℝ) :
    reducedField p (m, M) = (reducedField1 p m M, reducedField2 p m M) := rfl
@[simp, grind =] theorem reducedField_fst (p : AtheroParams) (q : ℝ × ℝ) :
    (reducedField p q).1 = reducedField1 p q.1 q.2 := rfl
@[simp, grind =] theorem reducedField_snd (p : AtheroParams) (q : ℝ × ℝ) :
    (reducedField p q).2 = reducedField2 p q.1 q.2 := rfl

/-- **QSSA substitution identity**: substituting `L = qssaLDL p m M` into `(m', M')` of
`fullField3D p` recovers `(reducedField1 p m M, reducedField2 p m M)` identically. -/
theorem reducedField_eq_fullField3D_qssa (p : AtheroParams) (m M : ℝ) :
    (reducedField1 p m M, reducedField2 p m M) =
      ((fullField3D p (m, M, qssaLDL p m M)).1, (fullField3D p (m, M, qssaLDL p m M)).2.1) := by
  simp only [reducedField1_apply, reducedField2_apply, fullField3D_apply, qssaLDL_apply]
  set U : ℝ := (p.f + m) * (M * p.e + 1)
  ext <;> dsimp only
  · congr 2; congr 1
    calc p.a * p.d * m / (U * (1 + p.σ)) * (1 + p.d * m / U)⁻¹
        = p.a * (p.d * m * U⁻¹) * ((1 + p.σ)⁻¹ * (1 + p.d * m / U)⁻¹) := by
          rw [div_eq_mul_inv, mul_inv]; ring
      _ = p.a * (p.d * m / U) / ((1 + p.σ) * (1 + p.d * m / U)) := by
          rw [← mul_inv, ← div_eq_mul_inv, ← div_eq_mul_inv]
  · congr 1
    calc p.b * M * p.d * m / U * (1 + p.d * m / U)⁻¹
        = p.b * M * (p.d * m * U⁻¹) * (1 + p.d * m / U)⁻¹ := by rw [div_eq_mul_inv]; ring
      _ = p.b * M * (p.d * m / U) / (1 + p.d * m / U) := by
          rw [← div_eq_mul_inv, ← div_eq_mul_inv]

/-- Algebraic identity `1 + qssaLDL p m M = reducedDenom p m M / ((f + m) * (M * e + 1))` whenever
`f + m ≠ 0` and `M * e + 1 ≠ 0`. -/
theorem one_add_qssaLDL {p : AtheroParams} {m M : ℝ}
    (hfm : p.f + m ≠ 0) (hMe : M * p.e + 1 ≠ 0) :
    1 + qssaLDL p m M = reducedDenom p m M / ((p.f + m) * (M * p.e + 1)) := by
  rw [qssaLDL_apply, reducedDenom_apply, one_add_div (mul_ne_zero hfm hMe)]

/-- **Desingularized rational form of `reducedField1`** when `f + m ≠ 0` and `M * e + 1 ≠ 0`. -/
theorem reducedField1_eq_div_reducedDenom {p : AtheroParams} {m M : ℝ}
    (hfm : p.f + m ≠ 0) (hMe : M * p.e + 1 ≠ 0) :
    reducedField1 p m M =
      (p.a * p.d * m / ((1 + p.σ) * reducedDenom p m M) - p.ε - p.c) * m := by
  have hprod : (p.f + m) * (M * p.e + 1) ≠ 0 := mul_ne_zero hfm hMe
  rw [reducedField1_apply, show 1 + p.d * m / ((p.f + m) * (M * p.e + 1)) =
    reducedDenom p m M / ((p.f + m) * (M * p.e + 1)) from one_add_qssaLDL hfm hMe, inv_div]
  congr 2; set D : ℝ := reducedDenom p m M
  by_cases hD : D = 0
  · simp [hD]
  · by_cases hσ : 1 + p.σ = 0 <;> [simp [hσ]; field_simp [hprod, hD, hσ]]

/-- **Desingularized rational form of `reducedField2`** when `f + m ≠ 0` and `M * e + 1 ≠ 0`. -/
theorem reducedField2_eq_div_reducedDenom {p : AtheroParams} {m M : ℝ}
    (hfm : p.f + m ≠ 0) (hMe : M * p.e + 1 ≠ 0) :
    reducedField2 p m M = p.c * m - p.b * M * p.d * m / reducedDenom p m M := by
  have hprod : (p.f + m) * (M * p.e + 1) ≠ 0 := mul_ne_zero hfm hMe
  rw [reducedField2_apply, show 1 + p.d * m / ((p.f + m) * (M * p.e + 1)) =
    reducedDenom p m M / ((p.f + m) * (M * p.e + 1)) from one_add_qssaLDL hfm hMe, inv_div]
  congr 1; set D : ℝ := reducedDenom p m M
  by_cases hD : D = 0 <;> [simp [hD]; field_simp [hprod, hD]]

/-- Smoothness (`C^∞`) of `reducedField p` on `admissibleDom p` whenever `1 + p.σ ≠ 0`. -/
theorem contDiffOn_reducedField {p : AtheroParams} (hσ : 1 + p.σ ≠ 0) :
    ContDiffOn ℝ ⊤ (reducedField p) (admissibleDom p) := by
  have hD_smooth : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ reducedDenom p q.1 q.2) := by
    rw [show (fun q : ℝ × ℝ ↦ reducedDenom p q.1 q.2) =
      fun q : ℝ × ℝ ↦ (p.f + q.1) * (q.2 * p.e + 1) + p.d * q.1 from rfl]; fun_prop
  let g : ℝ × ℝ → ℝ × ℝ := fun q ↦
    ((p.a * p.d * q.1 / ((1 + p.σ) * reducedDenom p q.1 q.2) - p.ε - p.c) * q.1,
     p.c * q.1 - p.b * q.2 * p.d * q.1 / reducedDenom p q.1 q.2)
  have hg : ContDiffOn ℝ ⊤ g (admissibleDom p) := by
    refine ContDiffOn.prodMk ?_ ?_
    · have hnum1 : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ p.a * p.d * q.1) (admissibleDom p) :=
        contDiffOn_const.mul contDiffOn_fst
      have hden1 : ContDiffOn ℝ ⊤
          (fun q : ℝ × ℝ ↦ (1 + p.σ) * reducedDenom p q.1 q.2) (admissibleDom p) :=
        contDiffOn_const.mul hD_smooth.contDiffOn
      exact (((hnum1.div hden1
        (fun q (hq : q ∈ admissibleDom p) ↦ mul_ne_zero hσ hq.2.2.ne')).sub
        contDiffOn_const).sub contDiffOn_const).mul contDiffOn_fst
    · have hnum2 : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ p.b * q.2 * p.d * q.1) (admissibleDom p) :=
        ((contDiffOn_const.mul contDiffOn_snd).mul contDiffOn_const).mul contDiffOn_fst
      exact (contDiffOn_const.mul contDiffOn_fst).sub
        (hnum2.div hD_smooth.contDiffOn fun q (hq : q ∈ admissibleDom p) ↦ hq.2.2.ne')
  exact hg.congr fun _ hq ↦ Prod.ext (reducedField1_eq_div_reducedDenom hq.1.ne' hq.2.1.ne')
    (reducedField2_eq_div_reducedDenom hq.1.ne' hq.2.1.ne')

/-- `reducedField p` is locally Lipschitz on `admissibleDom p` whenever `1 + p.σ ≠ 0`. -/
theorem locallyLipschitzOn_reducedField {p : AtheroParams} (hσ : 1 + p.σ ≠ 0) :
    LocallyLipschitzOn (admissibleDom p) (reducedField p) := fun _ hq ↦
  let ⟨K, U, hU, hK⟩ := (((contDiffOn_reducedField hσ).contDiffAt
    ((isOpen_admissibleDom p).mem_nhds hq)).of_le le_top).exists_lipschitzOnWith
  ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

/-- First component `reducedField1 p 0 M` vanishes along the macrophage axis `m = 0`. -/
theorem reducedField1_zero_left (p : AtheroParams) (M : ℝ) :
    reducedField1 p 0 M = 0 := by simp
/-- Second component `reducedField2 p 0 M` vanishes along the macrophage axis `m = 0`. -/
theorem reducedField2_zero_left (p : AtheroParams) (M : ℝ) :
    reducedField2 p 0 M = 0 := by simp
/-- Every point `(0, M)` on the macrophage axis is an equilibrium of `reducedField p`. -/
theorem reducedField_zero_fst (p : AtheroParams) (M : ℝ) :
    reducedField p (0, M) = (0, 0) := by simp

/-- **Integrating-factor formula for `m(t)` in the reduced planar ODE**. -/
theorem reducedField_monocyte_eq_exp_integral {p : AtheroParams} {m₀ M₀ T : ℝ} {x : ℝ → ℝ × ℝ}
    (hσ : 1 + p.σ ≠ 0)
    (hsol : IsLocalForwardODESol (reducedField p) (admissibleDom p) (m₀, M₀) T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (x t).1 = m₀ * Real.exp (∫ s in (0 : ℝ)..t,
      (p.a * p.d * (x s).1 / ((1 + p.σ) * reducedDenom p (x s).1 (x s).2) - p.ε - p.c)) := by
  let g : ℝ → ℝ := fun s ↦
    p.a * p.d * (x s).1 / ((1 + p.σ) * reducedDenom p (x s).1 (x s).2) - p.ε - p.c
  have hm_cont : ContinuousOn (fun s ↦ (x s).1) (Icc 0 T) :=
    continuous_fst.comp_continuousOn hsol.continuousOn
  have hM_cont : ContinuousOn (fun s ↦ (x s).2) (Icc 0 T) :=
    continuous_snd.comp_continuousOn hsol.continuousOn
  have hD_cont : ContinuousOn (fun s ↦ reducedDenom p (x s).1 (x s).2) (Icc 0 T) :=
    ((continuousOn_const.add hm_cont).mul
      ((hM_cont.mul continuousOn_const).add continuousOn_const)).add
      (continuousOn_const.mul hm_cont)
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (((continuousOn_const.mul hm_cont).div (continuousOn_const.mul hD_cont)
      (fun s hs ↦ mul_ne_zero hσ (hsol.mem_domain hs).2.2.ne')).sub continuousOn_const).sub
      continuousOn_const
  have hm_deriv : ∀ u ∈ Icc 0 T,
      HasDerivWithinAt (fun s ↦ (x s).1) (g u • (x u).1) (Icc 0 T) u := fun u hu ↦ by
    have hdom := hsol.mem_domain hu
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u
      (hsol.hasDerivWithinAt hu)).congr_deriv (by
        change reducedField1 p (x u).1 (x u).2 = g u • (x u).1
        rw [reducedField1_eq_div_reducedDenom hdom.1.ne' hdom.2.1.ne', smul_eq_mul])
  have hexp := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Icc hg_cont
    hm_deriv ⟨le_rfl, hsol.nonneg⟩ ht
  change (x t).1 = Real.exp (∫ u in (0 : ℝ)..t, g u) * (x 0).1 at hexp
  rw [hsol.apply_zero] at hexp; exact hexp.trans (mul_comm _ _)

/-- **Invariance of `m = 0` in the reduced planar ODE**: if `m₀ = 0`, then `x t = (0, M₀)` on
`[0, T]`. -/
theorem reducedField_monocyte_zero_invariant {p : AtheroParams} {M₀ T : ℝ} {x : ℝ → ℝ × ℝ}
    (hσ : 1 + p.σ ≠ 0)
    (hsol : IsLocalForwardODESol (reducedField p) (admissibleDom p) (0, M₀) T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) : x t = (0, M₀) :=
  eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_reducedField hσ) hsol
    ⟨hsol.nonneg, rfl,
      fun _ _ ↦ by
        have h0 := hsol.mem_domain ⟨le_rfl, hsol.nonneg⟩; rwa [hsol.apply_zero] at h0,
      fun s _ ↦ by rw [reducedField_zero_fst]; exact hasDerivWithinAt_const s (Icc 0 T) (0, M₀)⟩ ht

/-- **Strict positivity preservation of `m(t)` in the reduced planar ODE**. -/
theorem reducedField_monocyte_pos_invariant {p : AtheroParams} {m₀ M₀ T : ℝ} {x : ℝ → ℝ × ℝ}
    (hσ : 1 + p.σ ≠ 0) (hm₀ : 0 < m₀)
    (hsol : IsLocalForwardODESol (reducedField p) (admissibleDom p) (m₀, M₀) T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) : 0 < (x t).1 := by
  rw [reducedField_monocyte_eq_exp_integral hσ hsol ht]; exact mul_pos hm₀ (Real.exp_pos _)

/-- **Positive-quadrant forward invariance on `[0, T]` for `reducedField p`**. -/
theorem reducedField_nonneg_Icc {p : AtheroParams} {m₀ M₀ T : ℝ} {x : ℝ → ℝ × ℝ}
    (hp : p.IsNonneg) (hσ : 1 + p.σ ≠ 0) (hm₀ : 0 ≤ m₀) (hM₀ : 0 ≤ M₀)
    (hsol : IsLocalForwardODESol (reducedField p) (admissibleDom p) (m₀, M₀) T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ (x t).1 ∧ 0 ≤ (x t).2 := by
  have hm_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ (x s).1 := fun s hs ↦ by
    rw [reducedField_monocyte_eq_exp_integral hσ hsol hs]; exact mul_nonneg hm₀ (Real.exp_pos _).le
  have hm_cont : ContinuousOn (fun s ↦ (x s).1) (Icc 0 T) :=
    continuous_fst.comp_continuousOn hsol.continuousOn
  have hM_cont : ContinuousOn (fun s ↦ (x s).2) (Icc 0 T) :=
    continuous_snd.comp_continuousOn hsol.continuousOn
  have hD_cont : ContinuousOn (fun s ↦ reducedDenom p (x s).1 (x s).2) (Icc 0 T) :=
    ((continuousOn_const.add hm_cont).mul
      ((hM_cont.mul continuousOn_const).add continuousOn_const)).add
      (continuousOn_const.mul hm_cont)
  exact ⟨hm_nonneg t ht,
    nonneg_of_linear_source_Icc
      (α := fun s ↦ p.b * p.d * (x s).1 / reducedDenom p (x s).1 (x s).2)
      (β := fun s ↦ p.c * (x s).1) hM_cont
      ((continuousOn_const.mul hm_cont).div hD_cont fun s hs ↦ (hsol.mem_domain hs).2.2.ne')
      (by show 0 ≤ (x 0).2; rw [hsol.apply_zero]; exact hM₀)
      (fun s hs ↦ mul_nonneg hp.c_nonneg (hm_nonneg s hs))
      (fun s hs ↦ by
        have hdom := hsol.mem_domain (Ico_subset_Icc_self hs)
        exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
          (hsol.hasDerivWithinAt_Ici hs)).congr_deriv (by
            change reducedField2 p (x s).1 (x s).2 = _
            rw [reducedField2_eq_div_reducedDenom hdom.1.ne' hdom.2.1.ne']; ring)) t ht⟩

/-- **Global positive-quadrant forward invariance on `[0, ∞)` for `reducedField p`** under
`p.IsPositive`. -/
theorem reducedField_nonneg_Ici {p : AtheroParams} {m₀ M₀ : ℝ} {x : ℝ → ℝ × ℝ}
    (hp : p.IsPositive) (hm₀ : 0 ≤ m₀) (hM₀ : 0 ≤ M₀)
    (hsol : IsGlobalForwardODESol (reducedField p) (admissibleDom p) (m₀, M₀) x)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (x t).1 ∧ 0 ≤ (x t).2 :=
  reducedField_nonneg_Icc hp.isNonneg hp.one_add_σ_pos.ne' hm₀ hM₀ (hsol.restrict_Icc ht)
    ⟨ht, le_rfl⟩

/-! ### 4. Spatiotemporal Reaction-Diffusion PDE, Gaussian Perturbation, and Neumann Eigenmodes -/

/-- Classical solution predicate for the 1D two-species atherosclerosis reaction-diffusion PDE on
`[a_dom, b_dom]` (`a_dom < b_dom`) and time set `I` with zero-flux Neumann boundary conditions:
* `∂_t m(t, x) = D₁ * ∂_xx m(t, x) + reducedField1 p (m(t, x)) (M(t, x))`,
* `∂_t M(t, x) = D₂ * ∂_xx M(t, x) + reducedField2 p (m(t, x)) (M(t, x))`,
* `∂_x m(t, a_dom) = ∂_x m(t, b_dom) = ∂_x M(t, a_dom) = ∂_x M(t, b_dom) = 0`. -/
@[expose] def IsAtheroPDESol (p : AtheroParams) (D₁ D₂ a_dom b_dom : ℝ) (I : Set ℝ)
    (m M : ℝ → ℝ → ℝ) : Prop :=
  a_dom < b_dom ∧ ∀ t ∈ I,
    (∀ x ∈ Icc a_dom b_dom,
      DifferentiableAt ℝ (fun s ↦ m s x) t ∧ DifferentiableAt ℝ (fun s ↦ M s x) t ∧
      ContDiffAt ℝ 2 (m t) x ∧ ContDiffAt ℝ 2 (M t) x ∧
      deriv (fun s ↦ m s x) t = D₁ * deriv (deriv (m t)) x + reducedField1 p (m t x) (M t x) ∧
      deriv (fun s ↦ M s x) t = D₂ * deriv (deriv (M t)) x + reducedField2 p (m t x) (M t x)) ∧
    deriv (m t) a_dom = 0 ∧ deriv (m t) b_dom = 0 ∧
    deriv (M t) a_dom = 0 ∧ deriv (M t) b_dom = 0
theorem isAtheroPDESol_def (p : AtheroParams) (D₁ D₂ a_dom b_dom : ℝ) (I : Set ℝ)
    (m M : ℝ → ℝ → ℝ) :
    IsAtheroPDESol p D₁ D₂ a_dom b_dom I m M = (a_dom < b_dom ∧ ∀ t ∈ I,
      (∀ x ∈ Icc a_dom b_dom,
        DifferentiableAt ℝ (fun s ↦ m s x) t ∧ DifferentiableAt ℝ (fun s ↦ M s x) t ∧
        ContDiffAt ℝ 2 (m t) x ∧ ContDiffAt ℝ 2 (M t) x ∧
        deriv (fun s ↦ m s x) t = D₁ * deriv (deriv (m t)) x + reducedField1 p (m t x) (M t x) ∧
        deriv (fun s ↦ M s x) t = D₂ * deriv (deriv (M t)) x + reducedField2 p (m t x) (M t x)) ∧
      deriv (m t) a_dom = 0 ∧ deriv (m t) b_dom = 0 ∧
      deriv (M t) a_dom = 0 ∧ deriv (M t) b_dom = 0) := rfl
@[grind =] theorem isAtheroPDESol_iff {p : AtheroParams} {D₁ D₂ a_dom b_dom : ℝ} {I : Set ℝ}
    {m M : ℝ → ℝ → ℝ} :
    IsAtheroPDESol p D₁ D₂ a_dom b_dom I m M ↔ a_dom < b_dom ∧ ∀ t ∈ I,
      (∀ x ∈ Icc a_dom b_dom,
        DifferentiableAt ℝ (fun s ↦ m s x) t ∧ DifferentiableAt ℝ (fun s ↦ M s x) t ∧
        ContDiffAt ℝ 2 (m t) x ∧ ContDiffAt ℝ 2 (M t) x ∧
        deriv (fun s ↦ m s x) t = D₁ * deriv (deriv (m t)) x + reducedField1 p (m t x) (M t x) ∧
        deriv (fun s ↦ M s x) t = D₂ * deriv (deriv (M t)) x + reducedField2 p (m t x) (M t x)) ∧
      deriv (m t) a_dom = 0 ∧ deriv (m t) b_dom = 0 ∧
      deriv (M t) a_dom = 0 ∧ deriv (M t) b_dom = 0 := Iff.rfl

/-- Time-set restriction of `IsAtheroPDESol`. -/
theorem IsAtheroPDESol.mono {p : AtheroParams} {D₁ D₂ a_dom b_dom : ℝ} {I J : Set ℝ}
    {m M : ℝ → ℝ → ℝ} (h : IsAtheroPDESol p D₁ D₂ a_dom b_dom J m M) (hIJ : I ⊆ J) :
    IsAtheroPDESol p D₁ D₂ a_dom b_dom I m M := ⟨h.1, fun t ht ↦ h.2 t (hIJ ht)⟩

private lemma deriv_deriv_comp_mul (g : ℝ → ℝ) (c y : ℝ) (hg : ContDiffAt ℝ 2 g (c * y)) :
    deriv (deriv (fun s : ℝ ↦ g (c * s))) y = c ^ 2 * deriv (deriv g) (c * y) := by
  have hd_near : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ g (c * z) :=
    ((continuous_const.mul continuous_id).continuousAt.tendsto.eventually
      (hg.eventually (by simp))).mono fun z hz ↦ hz.differentiableAt (by simp)
  have hd1 : deriv (fun s : ℝ ↦ g (c * s)) =ᶠ[𝓝 y] fun s : ℝ ↦ c * deriv g (c * s) := by
    filter_upwards [hd_near] with z hz
    exact (hz.hasDerivAt.comp z (by simpa using (hasDerivAt_id z).const_mul c)).deriv.trans
      (mul_comm _ _)
  rw [hd1.deriv_eq]
  have hdf2 : DifferentiableAt ℝ (fderiv ℝ g) (c * y) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hg' : DifferentiableAt ℝ (deriv g) (c * y) := by
    rw [show deriv g = fun w ↦ fderiv ℝ g w 1 from funext fun _ ↦ rfl]
    exact hdf2.clm_apply (differentiableAt_const _)
  exact ((hg'.hasDerivAt.comp y
    (by simpa using (hasDerivAt_id y).const_mul c)).const_mul c).deriv.trans (by ring)

/-- **Spatial rescaling bridge to `TauCeti.PDE.IsTwoSpeciesRDSol` on `EuclideanSpace ℝ (Fin 1)`**:
rescaling space by `√D₁` (`0 < D₁`) transforms solutions of the 1D atherosclerosis PDE into
solutions of `TauCeti.PDE.IsTwoSpeciesRDSol` with diffusivity ratio `D₂ / D₁`. -/
theorem isTwoSpeciesRDSol_of_atheroRescale {p : AtheroParams} {D₁ D₂ : ℝ} {I : Set ℝ}
    {m M : ℝ → ℝ → ℝ} (hD₁ : 0 < D₁)
    (hsol : ∀ t ∈ I, ∀ x : ℝ,
      DifferentiableAt ℝ (fun s ↦ m s x) t ∧ DifferentiableAt ℝ (fun s ↦ M s x) t ∧
      ContDiffAt ℝ 2 (m t) x ∧ ContDiffAt ℝ 2 (M t) x ∧
      deriv (fun s ↦ m s x) t = D₁ * deriv (deriv (m t)) x + reducedField1 p (m t x) (M t x) ∧
      deriv (fun s ↦ M s x) t = D₂ * deriv (deriv (M t)) x + reducedField2 p (m t x) (M t x)) :
    TauCeti.PDE.IsTwoSpeciesRDSol (fun q ↦ reducedField1 p q.1 q.2)
      (fun q ↦ reducedField2 p q.1 q.2) (D₂ / D₁) I
      (fun t (y : EuclideanSpace ℝ (Fin 1)) ↦ m t (Real.sqrt D₁ * y 0))
      (fun t (y : EuclideanSpace ℝ (Fin 1)) ↦ M t (Real.sqrt D₁ * y 0)) := by
  intro t ht y
  obtain ⟨hdm, hdM, hc2m, hc2M, heqm, heqM⟩ := hsol t ht (Real.sqrt D₁ * y 0)
  have hproj0 : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  have hproj_c2 : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.sqrt D₁ * z 0) :=
    contDiff_const.mul hproj0
  have hAm : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin 1) ↦ m t (Real.sqrt D₁ * z 0)) y :=
    hc2m.comp y hproj_c2.contDiffAt
  have hBM : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin 1) ↦ M t (Real.sqrt D₁ * z 0)) y :=
    hc2M.comp y hproj_c2.contDiffAt
  have hsingle : ∀ s : ℝ, (EuclideanSpace.single (0 : Fin 1) s) 0 = s := fun s ↦ by simp
  refine ⟨hdm, hdM, hAm, hBM, ?_, ?_⟩
  · dsimp only
    rw [TauCeti.PDE.laplacian_euclideanSpace_fin_one_eq_deriv_deriv hAm]; simp only [hsingle]
    rw [deriv_deriv_comp_mul (m t) (Real.sqrt D₁) (y 0) hc2m, Real.sq_sqrt hD₁.le]; linarith
  · dsimp only
    rw [TauCeti.PDE.laplacian_euclideanSpace_fin_one_eq_deriv_deriv hBM]; simp only [hsingle]
    rw [deriv_deriv_comp_mul (M t) (Real.sqrt D₁) (y 0) hc2M, Real.sq_sqrt hD₁.le, heqM]
    have hne : D₁ ≠ 0 := hD₁.ne'; field_simp [hne]; ring

/-- Centered Gaussian spatial perturbation `F(x) = ψ * exp (-x ^ 2 / (2 * σ_g ^ 2))`. -/
@[expose]
noncomputable def gaussPerturbation (ψ σ_g x : ℝ) : ℝ := ψ * Real.exp (-x ^ 2 / (2 * σ_g ^ 2))
theorem gaussPerturbation_def (ψ σ_g x : ℝ) :
    gaussPerturbation ψ σ_g x = ψ * Real.exp (-x ^ 2 / (2 * σ_g ^ 2)) := rfl
@[simp, grind =] theorem gaussPerturbation_apply (ψ σ_g x : ℝ) :
    gaussPerturbation ψ σ_g x = ψ * Real.exp (-x ^ 2 / (2 * σ_g ^ 2)) := rfl

/-- Initial state profile `(m* + F(x), M* + F(x))` perturbing a homogeneous steady state. -/
@[expose] noncomputable def perturbedInitial (m_star M_star ψ σ_g x : ℝ) : ℝ × ℝ :=
  (m_star + gaussPerturbation ψ σ_g x, M_star + gaussPerturbation ψ σ_g x)
theorem perturbedInitial_def (m_star M_star ψ σ_g x : ℝ) :
    perturbedInitial m_star M_star ψ σ_g x =
      (m_star + gaussPerturbation ψ σ_g x, M_star + gaussPerturbation ψ σ_g x) := rfl
@[simp, grind =] theorem perturbedInitial_apply (m_star M_star ψ σ_g x : ℝ) :
    perturbedInitial m_star M_star ψ σ_g x =
      (m_star + gaussPerturbation ψ σ_g x, M_star + gaussPerturbation ψ σ_g x) := rfl

/-- Smoothness (`C^∞`) of `gaussPerturbation ψ σ_g`. -/
theorem contDiff_gaussPerturbation (ψ σ_g : ℝ) : ContDiff ℝ ⊤ (gaussPerturbation ψ σ_g) := by
  rw [show gaussPerturbation ψ σ_g =
    fun x : ℝ ↦ ψ * Real.exp (-x ^ 2 / (2 * σ_g ^ 2)) from rfl]; fun_prop

/-- Smoothness (`C^∞`) of `perturbedInitial m_star M_star ψ σ_g`. -/
theorem contDiff_perturbedInitial (m_star M_star ψ σ_g : ℝ) :
    ContDiff ℝ ⊤ (perturbedInitial m_star M_star ψ σ_g) :=
  (contDiff_const.add (contDiff_gaussPerturbation ψ σ_g)).prodMk
    (contDiff_const.add (contDiff_gaussPerturbation ψ σ_g))

/-- Even spatial symmetry `F(-x) = F(x)` of `gaussPerturbation`. -/
theorem gaussPerturbation_neg (ψ σ_g x : ℝ) :
    gaussPerturbation ψ σ_g (-x) = gaussPerturbation ψ σ_g x := by simp

/-- Peak value `F(0) = ψ` at the center `x = 0`. -/
theorem gaussPerturbation_zero (ψ σ_g : ℝ) : gaussPerturbation ψ σ_g 0 = ψ := by
  simp

/-- When `0 ≤ ψ`, `gaussPerturbation ψ σ_g` attains its global maximum `ψ` at `x = 0`. -/
theorem gaussPerturbation_le_self_zero {ψ : ℝ} (hψ : 0 ≤ ψ) (σ_g x : ℝ) :
    gaussPerturbation ψ σ_g x ≤ gaussPerturbation ψ σ_g 0 := by
  rw [gaussPerturbation_zero, gaussPerturbation_apply]
  have hexp : Real.exp (-x ^ 2 / (2 * σ_g ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg x])
      (by positivity))
  nlinarith

/-- Strict global maximum at `x = 0` when `0 < ψ`, `σ_g ≠ 0`, and `x ≠ 0`. -/
theorem gaussPerturbation_lt_self_zero {ψ σ_g x : ℝ} (hψ : 0 < ψ) (hσ : σ_g ≠ 0) (hx : x ≠ 0) :
    gaussPerturbation ψ σ_g x < gaussPerturbation ψ σ_g 0 := by
  rw [gaussPerturbation_zero, gaussPerturbation_apply]
  have hneg : -x ^ 2 / (2 * σ_g ^ 2) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hx))
      (mul_pos two_pos (sq_pos_of_ne_zero hσ))
  nlinarith [Real.exp_lt_one_iff.mpr hneg]

private lemma hasDerivAt_gaussPerturbation (ψ σ_g x : ℝ) :
    HasDerivAt (gaussPerturbation ψ σ_g) (-(x / σ_g ^ 2) * gaussPerturbation ψ σ_g x) x := by
  by_cases hσ : σ_g = 0
  · subst hσ; rw [show gaussPerturbation ψ 0 = fun _ ↦ ψ from funext fun _ ↦ by simp,
      sq, mul_zero, div_zero, neg_zero, zero_mul]
    exact hasDerivAt_const x ψ
  · have hq : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / (2 * σ_g ^ 2)) (-x / σ_g ^ 2) x :=
      (((hasDerivAt_pow 2 x).neg.congr_deriv (show -(2 * x ^ (2 - 1)) = -2 * x by ring)).div_const
        (2 * σ_g ^ 2)).congr_deriv (by field_simp [hσ])
    exact (hq.exp.const_mul ψ).congr_deriv (by rw [gaussPerturbation_apply, neg_div]; ring)

/-- Exact spatial derivative `F'(x) = -(x / σ_g ^ 2) * F(x)` of `gaussPerturbation`. -/
theorem deriv_gaussPerturbation (ψ σ_g x : ℝ) :
    deriv (gaussPerturbation ψ σ_g) x = -(x / σ_g ^ 2) * gaussPerturbation ψ σ_g x :=
  (hasDerivAt_gaussPerturbation ψ σ_g x).deriv

/-- Antisymmetric boundary derivative formulas on `[-L, L]` for `perturbedInitial`. -/
theorem deriv_perturbedInitial_boundary_symm (m_star M_star ψ σ_g L : ℝ) :
    deriv (fun x ↦ (perturbedInitial m_star M_star ψ σ_g x).1) L =
      -(L / σ_g ^ 2) * gaussPerturbation ψ σ_g L ∧
    deriv (fun x ↦ (perturbedInitial m_star M_star ψ σ_g x).1) (-L) =
      (L / σ_g ^ 2) * gaussPerturbation ψ σ_g L ∧
    deriv (fun x ↦ (perturbedInitial m_star M_star ψ σ_g x).2) L =
      -(L / σ_g ^ 2) * gaussPerturbation ψ σ_g L ∧
    deriv (fun x ↦ (perturbedInitial m_star M_star ψ σ_g x).2) (-L) =
      (L / σ_g ^ 2) * gaussPerturbation ψ σ_g L := by
  have hd : ∀ c y : ℝ, deriv (fun x ↦ c + gaussPerturbation ψ σ_g x) y =
      -(y / σ_g ^ 2) * gaussPerturbation ψ σ_g y := fun c y ↦
    ((hasDerivAt_gaussPerturbation ψ σ_g y).const_add c).deriv
  simp only [perturbedInitial_apply]
  refine ⟨hd m_star L, ?_, hd M_star L, ?_⟩ <;> (rw [hd _ (-L), gaussPerturbation_neg]; ring)

/-- **Spatially homogeneous ODE–PDE equivalence**: spatially uniform profiles `(t, x) ↦ (u t, v t)`
satisfy `IsAtheroPDESol p D₁ D₂ a_dom b_dom I` (`a_dom < b_dom`) iff `(u, v)` solves the reduced
planar ODE on `I`. -/
theorem isAtheroPDESol_const_space_iff {p : AtheroParams} {D₁ D₂ a_dom b_dom : ℝ} {I : Set ℝ}
    {u v : ℝ → ℝ} (hab : a_dom < b_dom) :
    IsAtheroPDESol p D₁ D₂ a_dom b_dom I (fun t _ ↦ u t) (fun t _ ↦ v t) ↔
      ∀ t ∈ I, DifferentiableAt ℝ u t ∧ DifferentiableAt ℝ v t ∧
        deriv u t = reducedField1 p (u t) (v t) ∧ deriv v t = reducedField2 p (u t) (v t) := by
  rw [isAtheroPDESol_iff]
  have h02 : ∀ c : ℝ, deriv (deriv (fun _ : ℝ ↦ c)) = fun _ ↦ 0 := fun c ↦ by
    rw [show deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ c]
    exact funext fun _ ↦ deriv_const _ 0
  refine ⟨fun ⟨_, h⟩ t ht ↦ ?_, fun h ↦ ⟨hab, fun t ht ↦ ?_⟩⟩
  · obtain ⟨du, dv, _, _, hequ, heqv⟩ := (h t ht).1 a_dom ⟨le_rfl, hab.le⟩
    rw [h02, mul_zero, zero_add] at hequ heqv; exact ⟨du, dv, hequ, heqv⟩
  · obtain ⟨du, dv, hequ, heqv⟩ := h t ht
    refine ⟨fun _ _ ↦ ⟨du, dv, contDiffAt_const, contDiffAt_const, ?_, ?_⟩,
      deriv_const _ _, deriv_const _ _, deriv_const _ _, deriv_const _ _⟩ <;>
      rw [h02, mul_zero, zero_add] <;> assumption

/-- **Homogeneous steady-state equivalence**: on nonempty `I` (`a_dom < b_dom`), constant profiles
`(m_star, M_star)` solve `IsAtheroPDESol` iff `reducedField p (m_star, M_star) = (0, 0)`. -/
theorem isAtheroPDESol_const_iff {p : AtheroParams} {D₁ D₂ a_dom b_dom : ℝ} {I : Set ℝ}
    {m_star M_star : ℝ} (hab : a_dom < b_dom) (hI : I.Nonempty) :
    IsAtheroPDESol p D₁ D₂ a_dom b_dom I (fun _ _ ↦ m_star) (fun _ _ ↦ M_star) ↔
      reducedField p (m_star, M_star) = (0, 0) := by
  rw [isAtheroPDESol_const_space_iff hab, reducedField_apply, Prod.mk.injEq]
  obtain ⟨t₀, ht₀⟩ := hI
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ _ _ ↦
    ⟨differentiableAt_const _, differentiableAt_const _,
      by rw [deriv_const, h1], by rw [deriv_const, h2]⟩⟩
  obtain ⟨_, _, heq1, heq2⟩ := h t₀ ht₀
  rw [deriv_const] at heq1 heq2; exact ⟨heq1.symm, heq2.symm⟩

/-- **Zero-flux Neumann cosine eigenmodes on `[0, L]` (`0 < L`)**. -/
theorem neumannEigenpair_zero_L {L : ℝ} (hL : 0 < L) (n : ℕ) :
    deriv (TauCeti.PDE.neumannCosMode L n) 0 = 0 ∧
    deriv (TauCeti.PDE.neumannCosMode L n) L = 0 ∧
    ∀ x : ℝ, deriv (deriv (TauCeti.PDE.neumannCosMode L n)) x =
      -((n : ℝ) * Real.pi / L) ^ 2 * TauCeti.PDE.neumannCosMode L n x :=
  TauCeti.PDE.neumannCosMode_neumann_eigenpair hL n

/-- Zero-flux Neumann cosine eigenmode `cos ((n * π / (2 * L)) * (x + L))` on `[-L, L]`. -/
@[expose] noncomputable def symmNeumannCosMode (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.cos ((n : ℝ) * Real.pi / (2 * L) * (x + L))
theorem symmNeumannCosMode_def (L : ℝ) (n : ℕ) (x : ℝ) :
    symmNeumannCosMode L n x = Real.cos ((n : ℝ) * Real.pi / (2 * L) * (x + L)) := rfl
@[simp, grind =] theorem symmNeumannCosMode_apply (L : ℝ) (n : ℕ) (x : ℝ) :
    symmNeumannCosMode L n x = Real.cos ((n : ℝ) * Real.pi / (2 * L) * (x + L)) := rfl
theorem symmNeumannCosMode_eq_neumannCosMode_shift (L : ℝ) (n : ℕ) (x : ℝ) :
    symmNeumannCosMode L n x = TauCeti.PDE.neumannCosMode (2 * L) n (x + L) := rfl

/-- Smoothness (`C^∞`) of `symmNeumannCosMode L n`. -/
theorem contDiff_symmNeumannCosMode (L : ℝ) (n : ℕ) : ContDiff ℝ ⊤ (symmNeumannCosMode L n) := by
  rw [show symmNeumannCosMode L n =
    fun x ↦ Real.cos ((n : ℝ) * Real.pi / (2 * L) * (x + L)) from rfl]; fun_prop

private lemma hasDerivAt_symmNeumannCosMode (L : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (symmNeumannCosMode L n)
      (-((n : ℝ) * Real.pi / (2 * L)) *
        Real.sin ((n : ℝ) * Real.pi / (2 * L) * (x + L))) x :=
  (((hasDerivAt_id' x).add_const L).const_mul
    ((n : ℝ) * Real.pi / (2 * L))).cos.congr_deriv (by ring)

/-- Left zero-flux boundary condition `deriv (symmNeumannCosMode L n) (-L) = 0` on `[-L, L]`. -/
theorem deriv_symmNeumannCosMode_neg (L : ℝ) (n : ℕ) :
    deriv (symmNeumannCosMode L n) (-L) = 0 := by
  rw [(hasDerivAt_symmNeumannCosMode L n (-L)).deriv, neg_add_cancel, mul_zero,
    Real.sin_zero, mul_zero]

/-- Right zero-flux boundary condition `deriv (symmNeumannCosMode L n) L = 0` on `[-L, L]` for
`0 < L`. -/
theorem deriv_symmNeumannCosMode_pos {L : ℝ} (hL : 0 < L) (n : ℕ) :
    deriv (symmNeumannCosMode L n) L = 0 := by
  rw [(hasDerivAt_symmNeumannCosMode L n L).deriv, ← two_mul,
    div_mul_cancel₀ _ (mul_pos two_pos hL).ne', Real.sin_nat_mul_pi, mul_zero]

/-- Second-derivative eigenvalue identity for `symmNeumannCosMode L n`. -/
theorem deriv_deriv_symmNeumannCosMode (L : ℝ) (n : ℕ) (x : ℝ) :
    deriv (deriv (symmNeumannCosMode L n)) x =
      -((n : ℝ) * Real.pi / (2 * L)) ^ 2 * symmNeumannCosMode L n x := by
  let k : ℝ := (n : ℝ) * Real.pi / (2 * L)
  have hd1 : deriv (symmNeumannCosMode L n) = fun y ↦ -k * Real.sin (k * (y + L)) :=
    funext fun y ↦ (hasDerivAt_symmNeumannCosMode L n y).deriv
  have hd2 := ((((hasDerivAt_id' x).add_const L).const_mul k).sin.const_mul (-k)).congr_deriv
    (show -k * (Real.cos (k * (x + L)) * (k * 1)) = -k ^ 2 * Real.cos (k * (x + L)) by ring)
  rw [hd1, hd2.deriv, symmNeumannCosMode_apply]

/-- **Combined zero-flux Neumann boundary and eigenmode theorem on `[-L, L]` (`0 < L`)**. -/
theorem symmNeumannCosMode_neumann_eigenpair {L : ℝ} (hL : 0 < L) (n : ℕ) :
    deriv (symmNeumannCosMode L n) (-L) = 0 ∧
    deriv (symmNeumannCosMode L n) L = 0 ∧
    ∀ x : ℝ, deriv (deriv (symmNeumannCosMode L n)) x =
      -((n : ℝ) * Real.pi / (2 * L)) ^ 2 * symmNeumannCosMode L n x :=
  ⟨deriv_symmNeumannCosMode_neg L n, deriv_symmNeumannCosMode_pos hL n,
    deriv_deriv_symmNeumannCosMode L n⟩

/-- **Non-vacuity witness for the 4D ODE, reduced 2D ODE, and 1D reaction-diffusion PDE**: at
`defaultTable1Params` and the positive macrophage boundary state `(0, 1)` (with `L = 0, F = 0`),
the constant trajectory satisfies `IsGlobalForwardODESol` for both `fullField4D` and
`reducedField` as well as `IsAtheroPDESol` on `[-1, 1]`. -/
theorem modelAndPDE_nonvacuity_witness :
    IsGlobalForwardODESol (fullField4D defaultTable1Params)
      (admissibleDom4D defaultTable1Params) (0, 1, 0, 0) (fun _ ↦ (0, 1, 0, 0)) ∧
    IsGlobalForwardODESol (reducedField defaultTable1Params)
      (admissibleDom defaultTable1Params) (0, 1) (fun _ ↦ (0, 1)) ∧
    IsAtheroPDESol defaultTable1Params 1e-4 1e-5 (-1) 1 univ (fun _ _ ↦ 0) (fun _ _ ↦ 1) := by
  refine ⟨⟨rfl, fun _ _ ↦ by simp [mem_admissibleDom4D_iff, defaultTable1Params_f],
    fun t _ ↦ ?_⟩,
    ⟨rfl, fun _ _ ↦ zero_fst_mem_admissibleDom isPositive_defaultTable1Params.f_pos
      (by simp [defaultTable1Params_e]), fun t _ ↦ by
        rw [reducedField_zero_fst]; exact hasDerivWithinAt_const t (Ici 0) (0, 1)⟩,
    (isAtheroPDESol_const_iff (by norm_num) univ_nonempty).mpr
      (reducedField_zero_fst defaultTable1Params 1)⟩
  have h0 : fullField4D defaultTable1Params (0, 1, 0, 0) = (0, 0, 0, 0) := by
    simp [fullField4D_apply]
  rw [h0]
  exact hasDerivWithinAt_const t (Ici 0) (0, 1, 0, 0)

end Papers.arxiv_2205_14982

end
