module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Mai, Siu Wun Cheung, Jun Sur Richard
   Park, "Constraint Energy Minimizing Generalized Multiscale Finite Element Method for
   multi-continuum Richards equations", arXiv:2205.11294 (v1), https://arxiv.org/abs/2205.11294,
   DOI: https://doi.org/10.1016/j.jcp.2023.111915. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11294.VariationalModel
public import Papers.arxiv_2205_11294.ConformingQ1
public import Papers.arxiv_2205_11294.PicardDiscretization

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Numerical Benchmark Models, Error Metrics, and Constitutive Properties

Spatial/temporal discretization parameters, degree-of-freedom identities, constitutive
conductivity and exchange laws, source-sink forcing data, relative $L^2$/$H^1$ error metrics, and
coefficient hypothesis verification for the single- and dual-continuum Richards benchmarks
(`arXiv:2205.11294v1`, Section 5) under standard Lean axioms.

## Main declarations

- Discretization & DOF identities: `Papers.arxiv_2205_11294.unitSquareDomain`,
  `Papers.arxiv_2205_11294.benchmarkFineGrid`, `Papers.arxiv_2205_11294.benchmarkCoarseGrid`,
  `Papers.arxiv_2205_11294.multiscaleBasisCount`,
  `Papers.arxiv_2205_11294.oversamplingLayerFormula`,
  `Papers.arxiv_2205_11294.temporalStepSize_benchmark`.
- Single-continuum exponential Richards model: `Papers.arxiv_2205_11294.IsChannelPermeability`,
  `Papers.arxiv_2205_11294.expRichardsConductivity`,
  `Papers.arxiv_2205_11294.truncatedExpConductivity`,
  `Papers.arxiv_2205_11294.sinusoidalForcingL2`,
  `Papers.arxiv_2205_11294.singleRelativeL2Error`,
  `Papers.arxiv_2205_11294.singleRelativeH1Error`.
- Dual-continuum rational & Gardner--Basha models: `Papers.arxiv_2205_11294.gardnerBashaKr`,
  `Papers.arxiv_2205_11294.truncatedGardnerBashaConductivity`,
  `Papers.arxiv_2205_11294.rationalExchange`,
  `Papers.arxiv_2205_11294.truncatedRationalExchange`,
  `Papers.arxiv_2205_11294.expSourceSinkL2`,
  `Papers.arxiv_2205_11294.exists_benchmarkFineGrid_backwardEulerStep_gardnerBasha`,
  `Papers.arxiv_2205_11294.exists_benchmarkFineGrid_backwardEulerStep_gardnerBasha_sigma100`,
  `Papers.arxiv_2205_11294.multiRelativeL2Error`,
  `Papers.arxiv_2205_11294.multiRelativeH1Error`.

## Source correspondence

- `CEM_Multicontinuum_Richards_Eqs.tex` (`arXiv:2205.11294v1`),
  Section 5 (, lines 1750--2520): `\eqref{eq:original0}`,
  `\eqref{eq:original00}`, `\eqref{errors_single}`, `\eqref{nex}`, `\eqref{nex2}`, `\eqref{Kr}`,
  `\eqref{errors_dual}`, and Tables 1--4.
-/

public section
noncomputable section

namespace Papers.arxiv_2205_11294

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

/-! ### 1. Spatial/Temporal Discretization Parameters and DOF Identities -/

section DiscretizationParameters

/-- Planar unit square domain $\Omega = (0, 1)^2 \subseteq \mathbb{R}^2$. -/
abbrev unitSquareDomain : Opens (EuclideanSpace ℝ (Fin 2)) :=
  FiniteElement.openBox (0 : Fin 2 → ℝ) 1
/-- Definitional unfolding of `unitSquareDomain`. -/
theorem unitSquareDomain_def : unitSquareDomain = FiniteElement.openBox (0 : Fin 2 → ℝ) 1 := by rfl
/-- Coordinatewise membership characterization for `unitSquareDomain`. -/
@[grind =] theorem mem_unitSquareDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquareDomain ↔ ∀ r : Fin 2, 0 < x r ∧ x r < 1 := by
  rw [unitSquareDomain_def, FiniteElement.mem_openBox_iff]; simp
/-- Metric boundedness of `unitSquareDomain`. -/
theorem isBounded_unitSquareDomain :
    IsBounded (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) :=
  FiniteElement.isBounded_openBox (0 : Fin 2 → ℝ) 1

/-- Multi-index type indexing interior mesh vertices of a `CartesianBoxGrid`. -/
abbrev CartesianBoxGrid.InteriorVertexIndex {d : ℕ} {a b : Fin d → ℝ}
    (G : CartesianBoxGrid d a b) : Type := ∀ r : Fin d, Fin (G.cells r - 1)
/-- Geometric interior vertex coordinates `(knot r (v_r + 1))_r` associated with `v`. -/
def CartesianBoxGrid.interiorVertex {d : ℕ} {a b : Fin d → ℝ}
    (G : CartesianBoxGrid d a b) (v : G.InteriorVertexIndex) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun r ↦ G.knot r ⟨(v r : ℕ) + 1, by have := (v r).isLt; omega⟩
/-- Definitional unfolding of `CartesianBoxGrid.interiorVertex`. -/
theorem CartesianBoxGrid.interiorVertex_def {d : ℕ} {a b : Fin d → ℝ}
    (G : CartesianBoxGrid d a b) : G.interiorVertex = fun v ↦
      WithLp.toLp 2 fun r ↦ G.knot r ⟨(v r : ℕ) + 1, by have := (v r).isLt; omega⟩ := by rfl
/-- Coordinate evaluation of `CartesianBoxGrid.interiorVertex`. -/
@[simp, grind =] theorem CartesianBoxGrid.interiorVertex_apply {d : ℕ} {a b : Fin d → ℝ}
    (G : CartesianBoxGrid d a b) (v : G.InteriorVertexIndex) (r : Fin d) :
    G.interiorVertex v r = G.knot r ⟨(v r : ℕ) + 1, by have := (v r).isLt; omega⟩ := by rfl

/-- Interior vertex inclusion in `openBox a b`, injectivity, and cardinality formula. -/
theorem CartesianBoxGrid.interiorVertex_properties {d : ℕ} {a b : Fin d → ℝ}
    (G : CartesianBoxGrid d a b) :
    (∀ v : G.InteriorVertexIndex, G.interiorVertex v ∈ FiniteElement.openBox a b) ∧
      Function.Injective G.interiorVertex ∧
      Fintype.card G.InteriorVertexIndex = ∏ r : Fin d, (G.cells r - 1) := by
  refine ⟨fun v ↦ (FiniteElement.mem_openBox_iff).mpr fun r ↦ ?_, fun v₁ v₂ h ↦ funext fun r ↦ ?_,
    by simp [InteriorVertexIndex]⟩
  · have hv := (v r).isLt
    exact ⟨G.knot_zero r ▸ G.knot_strictMono r (Fin.lt_def.mpr (by dsimp; omega)),
      G.knot_last r ▸ G.knot_strictMono r (Fin.lt_def.mpr (by simp [Fin.val_last]; omega))⟩
  · have hfin := (G.knot_strictMono r).injective (congrArg (fun x ↦ x r) h)
    exact Fin.ext (Nat.succ.inj (congrArg Fin.val hfin))

/-- Fine rectangular mesh $\mathcal{T}_h$ on $(0, 1)^2$ ($128 \times 128$ cells, $h = 1/128$). -/
def benchmarkFineGrid : CartesianBoxGrid 2 0 1 :=
  uniformCartesianBoxGrid (fun _ ↦ zero_lt_one) (fun _ ↦ 128) (fun _ ↦ by norm_num)
/-- Definitional unfolding of `benchmarkFineGrid`. -/
theorem benchmarkFineGrid_def : benchmarkFineGrid =
    uniformCartesianBoxGrid (fun _ ↦ zero_lt_one) (fun _ ↦ 128) (fun _ ↦ by norm_num) := by rfl
/-- Cell counts per coordinate direction on `benchmarkFineGrid`. -/
@[simp, grind =] theorem benchmarkFineGrid_cells : benchmarkFineGrid.cells = fun _ ↦ 128 := by rfl
/-- Fine mesh size `h = 1/128`, cell count `16384`, and interior DOF count `127^2 = 16129`. -/
theorem card_and_meshSize_benchmarkFineGrid :
    benchmarkFineGrid.gridMeshSize = 1 / 128 ∧
      Fintype.card benchmarkFineGrid.CellIndex = 128 ^ 2 ∧
      Fintype.card benchmarkFineGrid.CellIndex = 16384 ∧
      Fintype.card benchmarkFineGrid.InteriorVertexIndex = (128 - 1) ^ 2 ∧
      Fintype.card benchmarkFineGrid.InteriorVertexIndex = 16129 := by
  refine ⟨by rw [benchmarkFineGrid_def, gridMeshSize_uniformCartesianBoxGrid,
    FiniteElement.boxMeshSize_def]; simp, ?_⟩
  rw [CartesianBoxGrid.card_cellIndex, benchmarkFineGrid.interiorVertex_properties.2.2,
    benchmarkFineGrid_cells]; norm_num

/-- Coarse rectangular mesh $\mathcal{T}^H$ on $(0, 1)^2$ with $M_c \times M_c$ blocks. -/
def benchmarkCoarseGrid (M_c : ℕ) (hMc : 0 < M_c) : CartesianBoxGrid 2 0 1 :=
  uniformCartesianBoxGrid (fun _ ↦ zero_lt_one) (fun _ ↦ M_c) (fun _ ↦ hMc)
/-- Definitional unfolding of `benchmarkCoarseGrid`. -/
theorem benchmarkCoarseGrid_def (M_c : ℕ) (hMc : 0 < M_c) : benchmarkCoarseGrid M_c hMc =
    uniformCartesianBoxGrid (fun _ ↦ zero_lt_one) (fun _ ↦ M_c) (fun _ ↦ hMc) := by rfl
/-- Cell counts per coordinate direction on `benchmarkCoarseGrid`. -/
@[simp, grind =] theorem benchmarkCoarseGrid_cells (M_c : ℕ) (hMc : 0 < M_c) :
    (benchmarkCoarseGrid M_c hMc).cells = fun _ ↦ M_c := by rfl
/-- Coarse mesh size `1 / M_c` and block count `M_c ^ 2` on `benchmarkCoarseGrid`. -/
theorem card_and_meshSize_benchmarkCoarseGrid (M_c : ℕ) (hMc : 0 < M_c) :
    (benchmarkCoarseGrid M_c hMc).gridMeshSize = 1 / (M_c : ℝ) ∧
      Fintype.card (benchmarkCoarseGrid M_c hMc).CellIndex = M_c ^ 2 :=
  ⟨by rw [benchmarkCoarseGrid_def, gridMeshSize_uniformCartesianBoxGrid,
      FiniteElement.boxMeshSize_def]; simp,
    by rw [CartesianBoxGrid.card_cellIndex, benchmarkCoarseGrid_cells]; simp [sq]⟩

/-- Total multiscale / auxiliary basis count `L_loc * Fintype.card G.CellIndex`. -/
def multiscaleBasisCount {d : ℕ} {a b : Fin d → ℝ} (G : CartesianBoxGrid d a b) (L_loc : ℕ) : ℕ :=
  L_loc * Fintype.card G.CellIndex
/-- Definitional unfolding of `multiscaleBasisCount`. -/
theorem multiscaleBasisCount_def {d : ℕ} {a b : Fin d → ℝ} (G : CartesianBoxGrid d a b) :
    multiscaleBasisCount G = fun L_loc ↦ L_loc * Fintype.card G.CellIndex := by rfl
/-- Evaluation of `multiscaleBasisCount`. -/
@[simp, grind =] theorem multiscaleBasisCount_apply {d : ℕ} {a b : Fin d → ℝ}
    (G : CartesianBoxGrid d a b) (L_loc : ℕ) :
    multiscaleBasisCount G L_loc = L_loc * Fintype.card G.CellIndex := by rfl
/-- Total multiscale basis count `L_loc * M_c ^ 2` on `benchmarkCoarseGrid M_c hMc`. -/
@[grind =] theorem multiscaleBasisCount_benchmarkCoarseGrid (M_c : ℕ) (hMc : 0 < M_c)
    (L_loc : ℕ) : multiscaleBasisCount (benchmarkCoarseGrid M_c hMc) L_loc = L_loc * M_c ^ 2 := by
  rw [multiscaleBasisCount_apply, (card_and_meshSize_benchmarkCoarseGrid M_c hMc).2]

/-- Coarse multiscale basis counts $L_{\mathrm{loc}} M_c^2$ across $M_c \in \{4, 8, 16, 32\}$ and
$L_{\mathrm{loc}} \in \{4, 5, 6\}$, all strictly below $16129$. -/
theorem multiscaleBasisCount_benchmarkTables :
    (multiscaleBasisCount (benchmarkCoarseGrid 4 (by norm_num)) 4 = 64 ∧
      multiscaleBasisCount (benchmarkCoarseGrid 8 (by norm_num)) 4 = 256 ∧
      multiscaleBasisCount (benchmarkCoarseGrid 16 (by norm_num)) 4 = 1024 ∧
      multiscaleBasisCount (benchmarkCoarseGrid 32 (by norm_num)) 4 = 4096) ∧
    (multiscaleBasisCount (benchmarkCoarseGrid 4 (by norm_num)) 5 = 80 ∧
      multiscaleBasisCount (benchmarkCoarseGrid 8 (by norm_num)) 5 = 320 ∧
      multiscaleBasisCount (benchmarkCoarseGrid 16 (by norm_num)) 5 = 1280 ∧
      multiscaleBasisCount (benchmarkCoarseGrid 32 (by norm_num)) 5 = 5120) ∧
    (multiscaleBasisCount (benchmarkCoarseGrid 4 (by norm_num)) 6 = 96 ∧
      multiscaleBasisCount (benchmarkCoarseGrid 8 (by norm_num)) 6 = 384 ∧
      multiscaleBasisCount (benchmarkCoarseGrid 16 (by norm_num)) 6 = 1536 ∧
      multiscaleBasisCount (benchmarkCoarseGrid 32 (by norm_num)) 6 = 6144) ∧
    multiscaleBasisCount (benchmarkCoarseGrid 32 (by norm_num)) 6 <
      Fintype.card benchmarkFineGrid.InteriorVertexIndex := by
  rw [card_and_meshSize_benchmarkFineGrid.2.2.2.2]; simp

/-- Oversampling-layer scaling $m(H) = 10 \log(1 / H) / \log(64)$ for coarse mesh size $H$. -/
def oversamplingLayerFormula (H : ℝ) : ℝ := 10 * Real.log (1 / H) / Real.log 64
/-- Definitional unfolding of `oversamplingLayerFormula`. -/
theorem oversamplingLayerFormula_def :
    oversamplingLayerFormula = fun H ↦ 10 * Real.log (1 / H) / Real.log 64 := by rfl
/-- Evaluation of `oversamplingLayerFormula`. -/
@[simp, grind =] theorem oversamplingLayerFormula_apply (H : ℝ) :
    oversamplingLayerFormula H = 10 * Real.log (1 / H) / Real.log 64 := by rfl
/-- Positivity on $(0, 1)$, strict antitonicity on $(0, \infty)$, and dyadic value $5 k / 3$. -/
theorem oversamplingLayerFormula_properties :
    (∀ {H : ℝ}, 0 < H → H < 1 → 0 < oversamplingLayerFormula H) ∧
      StrictAntiOn oversamplingLayerFormula (Ioi 0) ∧
      ∀ k : ℕ, oversamplingLayerFormula ((1 / 2 : ℝ) ^ k) = 5 * (k : ℝ) / 3 := by
  have hlog64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  refine ⟨fun {H} h₀ h₁ ↦ div_pos (mul_pos (by norm_num) (Real.log_pos ((one_lt_div h₀).mpr h₁)))
    hlog64, fun H₁ h₁ H₂ h₂ hlt ↦ div_lt_div_of_pos_right (by
      have := Real.strictMonoOn_log (one_div_pos.mpr h₂) (one_div_pos.mpr h₁)
        (one_div_lt_one_div_of_lt h₁ hlt); linarith) hlog64, fun k ↦ ?_⟩
  rw [oversamplingLayerFormula_apply, show (1 : ℝ) / (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ k by
      simp [one_div, inv_pow], show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, Real.log_pow, Real.log_pow]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hlog2]; ring

/-- Benchmark Picard stopping tolerance $\delta_0 = 10^{-5}$. -/
def benchmarkPicardTolerance : ℝ := (10 : ℝ)⁻¹ ^ 5
/-- Definitional unfolding of `benchmarkPicardTolerance`. -/
theorem benchmarkPicardTolerance_def : benchmarkPicardTolerance = (10 : ℝ)⁻¹ ^ 5 := by rfl
/-- Benchmark step size $\tau = 2 / 20 = 1 / 10$ and positivity of `benchmarkPicardTolerance`. -/
theorem temporalStepSize_benchmark :
    temporalStepSize 2 20 = 1 / 10 ∧ 0 < benchmarkPicardTolerance := by
  rw [temporalStepSize_def, benchmarkPicardTolerance_def]; constructor <;> norm_num

end DiscretizationParameters

/-! ### 2. Single-Continuum Exponential Richards Model and Dual-Continuum Laws -/

section ConstitutiveModels

private lemma abs_exp_sub_le_of_le {u v M : ℝ} (hu : u ≤ M) (hv : v ≤ M) :
    |Real.exp u - Real.exp v| ≤ Real.exp M * |u - v| := by
  have haux : ∀ {a b : ℝ}, a ≤ b → b ≤ M →
      |Real.exp b - Real.exp a| ≤ Real.exp M * |b - a| := fun {a b} hab hbM ↦ by
    have hfact : Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (a - b)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
      abs_of_nonneg (sub_nonneg.mpr hab), hfact]
    exact mul_le_mul (Real.exp_le_exp.mpr hbM) (by linarith [Real.add_one_le_exp (a - b)])
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hab))) (Real.exp_pos M).le
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm, abs_sub_comm u v]; exact haux huv hv
  · exact haux hvu hu

private lemma abs_max_sub_max_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  rcases le_total c a <;> rcases le_total c b <;> simp only [max_eq_left, max_eq_right, *]
  · exact le_rfl
  · rw [abs_of_nonneg (by linarith)]; linarith [le_abs_self (a - b)]
  · rw [abs_of_nonpos (by linarith)]; linarith [neg_le_abs (a - b)]
  · simp

private lemma abs_min_sub_min_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  rcases le_total c a <;> rcases le_total c b <;> simp only [min_eq_left, min_eq_right, *]
  · simp
  · rw [abs_of_nonneg (by linarith)]; linarith [le_abs_self (a - b)]
  · rw [abs_of_nonpos (by linarith)]; linarith [neg_le_abs (a - b)]
  · exact le_rfl

variable {d N : ℕ}

/-- Measurable two-phase channelized permeability field with values in `{κ_bg, κ_ch}`. -/
def IsChannelPermeability (κ_sp : EuclideanSpace ℝ (Fin d) → ℝ) (κ_bg κ_ch : ℝ) : Prop :=
  Measurable κ_sp ∧ 0 < κ_bg ∧ κ_bg ≤ κ_ch ∧ ∀ x, κ_sp x = κ_bg ∨ κ_sp x = κ_ch
/-- Definitional characterization of `IsChannelPermeability`. -/
@[simp, grind =] theorem isChannelPermeability_iff {κ_sp : EuclideanSpace ℝ (Fin d) → ℝ}
    {κ_bg κ_ch : ℝ} : IsChannelPermeability κ_sp κ_bg κ_ch ↔
      Measurable κ_sp ∧ 0 < κ_bg ∧ κ_bg ≤ κ_ch ∧ ∀ x, κ_sp x = κ_bg ∨ κ_sp x = κ_ch := by rfl
/-- Pointwise positivity and bounds `κ_bg ≤ κ_sp x ≤ κ_ch` for `IsChannelPermeability`. -/
theorem IsChannelPermeability.bounds {κ_sp : EuclideanSpace ℝ (Fin d) → ℝ} {κ_bg κ_ch : ℝ}
    (h : IsChannelPermeability κ_sp κ_bg κ_ch) (x : EuclideanSpace ℝ (Fin d)) :
    0 < κ_sp x ∧ κ_bg ≤ κ_sp x ∧ κ_sp x ≤ κ_ch := by
  obtain ⟨_, hbg, hle, hcases⟩ := isChannelPermeability_iff.mp h
  rcases hcases x with hx | hx <;> rw [hx]; · exact ⟨hbg, le_rfl, hle⟩
  · exact ⟨hbg.trans_le hle, hle, le_rfl⟩

/-- Non-vacuity witness: measurable two-phase permeability attaining both values in $(0, 1)^2$. -/
theorem exists_isChannelPermeability_unitSquare {κ_bg κ_ch : ℝ}
    (hbg : 0 < κ_bg) (hle : κ_bg ≤ κ_ch) :
    ∃ κ_sp : EuclideanSpace ℝ (Fin 2) → ℝ, IsChannelPermeability κ_sp κ_bg κ_ch ∧
      (∃ x ∈ unitSquareDomain, κ_sp x = κ_bg) ∧ ∃ y ∈ unitSquareDomain, κ_sp y = κ_ch := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ≤ 1 / 2}
  have hS : MeasurableSet S :=
    (isClosed_le (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet
  refine ⟨fun x ↦ if x ∈ S then κ_ch else κ_bg,
    ⟨Measurable.ite hS measurable_const measurable_const, hbg, hle,
      fun x ↦ by dsimp only; by_cases hx : x ∈ S <;> simp [hx]⟩,
    ⟨WithLp.toLp 2 fun _ ↦ (3 / 4 : ℝ), mem_unitSquareDomain_iff.mpr fun _ ↦ by norm_num, ?_⟩,
    ⟨WithLp.toLp 2 fun _ ↦ (1 / 4 : ℝ), mem_unitSquareDomain_iff.mpr fun _ ↦ by norm_num, ?_⟩⟩
  · dsimp only [S]; split_ifs with h; · change (3 / 4 : ℝ) ≤ 1 / 2 at h; norm_num at h
    · rfl
  · dsimp only [S]; split_ifs with h; · rfl
    · exfalso; apply h; change (1 / 4 : ℝ) ≤ 1 / 2; norm_num

/-- Single-continuum exponential Richards conductivity $\varkappa(x, p) = \kappa(x) e^p$. -/
def expRichardsConductivity (κ_sp : EuclideanSpace ℝ (Fin d) → ℝ) (_i : Fin 1)
    (x : EuclideanSpace ℝ (Fin d)) (p : ℝ) : ℝ := κ_sp x * Real.exp p
/-- Definitional unfolding of `expRichardsConductivity`. -/
theorem expRichardsConductivity_def (κ_sp : EuclideanSpace ℝ (Fin d) → ℝ) :
    expRichardsConductivity κ_sp = fun _ x p ↦ κ_sp x * Real.exp p := by rfl
/-- Evaluation of `expRichardsConductivity`. -/
@[simp, grind =] theorem expRichardsConductivity_apply (κ_sp : EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin 1) (x : EuclideanSpace ℝ (Fin d)) (p : ℝ) :
    expRichardsConductivity κ_sp i x p = κ_sp x * Real.exp p := by rfl

/-- Untruncated `expRichardsConductivity` never satisfies global `IsConductivityFamily` bounds on
all of $\mathbb{R}$, because $\kappa(x) e^p \to +\infty$ as $p \to +\infty$. -/
theorem not_isConductivityFamily_expRichardsConductivity {κ_sp : EuclideanSpace ℝ (Fin d) → ℝ}
    {κ_bg κ_ch : ℝ} (hch : IsChannelPermeability κ_sp κ_bg κ_ch) (κ_min κ_max : ℝ) :
    ¬ IsConductivityFamily (expRichardsConductivity κ_sp) κ_min κ_max := by
  intro hfam
  have hbg : 0 < κ_bg := (isChannelPermeability_iff.mp hch).2.1
  have hmax : 0 < κ_max := hfam.pos.trans_le ((hfam.bounds 0 0 0).1.trans (hfam.bounds 0 0 0).2)
  have hub := (hfam.bounds 0 0 (Real.log ((κ_max + 1) / κ_bg))).2
  rw [expRichardsConductivity_apply, Real.exp_log (div_pos (by linarith) hbg), ← mul_div_assoc]
    at hub
  have hmul := mul_le_mul_of_nonneg_right ((one_le_div hbg).mpr (hch.bounds 0).2.1)
    (by linarith : 0 ≤ κ_max + 1)
  rw [one_mul, div_mul_eq_mul_div] at hmul; linarith

/-- Truncated exponential conductivity $\kappa(x) \exp(\max(-M, \min(M, p)))$ on $[-M, M]$. -/
def truncatedExpConductivity (κ_sp : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) (_i : Fin 1)
    (x : EuclideanSpace ℝ (Fin d)) (p : ℝ) : ℝ := κ_sp x * Real.exp (max (-M) (min M p))
/-- Definitional unfolding of `truncatedExpConductivity`. -/
theorem truncatedExpConductivity_def (κ_sp : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) :
    truncatedExpConductivity κ_sp M = fun _ x p ↦ κ_sp x * Real.exp (max (-M) (min M p)) := by rfl
/-- Evaluation of `truncatedExpConductivity`. -/
@[simp, grind =] theorem truncatedExpConductivity_apply (κ_sp : EuclideanSpace ℝ (Fin d) → ℝ)
    (M : ℝ) (i : Fin 1) (x : EuclideanSpace ℝ (Fin d)) (p : ℝ) :
    truncatedExpConductivity κ_sp M i x p = κ_sp x * Real.exp (max (-M) (min M p)) := by rfl

/-- Agreement with `expRichardsConductivity` on $|p| \le M$, `IsConductivityFamily` bounds
`[κ_bg * exp(-M), κ_ch * exp(M)]`, and global Lipschitz continuity in $p$ for $0 \le M$. -/
theorem isConductivityFamily_truncatedExpConductivity {κ_sp : EuclideanSpace ℝ (Fin d) → ℝ}
    {κ_bg κ_ch M : ℝ} (hch : IsChannelPermeability κ_sp κ_bg κ_ch) (hM : 0 ≤ M) :
    (∀ (i : Fin 1) x {p}, |p| ≤ M →
      truncatedExpConductivity κ_sp M i x p = expRichardsConductivity κ_sp i x p) ∧
    IsConductivityFamily (truncatedExpConductivity κ_sp M)
      (κ_bg * Real.exp (-M)) (κ_ch * Real.exp M) ∧
    ∀ i x p₁ p₂, |truncatedExpConductivity κ_sp M i x p₁ -
      truncatedExpConductivity κ_sp M i x p₂| ≤ (κ_ch * Real.exp M) * |p₁ - p₂| := by
  obtain ⟨hmeas, hbg_pos, _, _⟩ := isChannelPermeability_iff.mp hch
  refine ⟨fun i x {p} hp ↦ by rw [truncatedExpConductivity_apply, expRichardsConductivity_apply,
      min_eq_right (abs_le.mp hp).2, max_eq_right (abs_le.mp hp).1],
    isConductivityFamily_iff.mpr ⟨mul_pos hbg_pos (Real.exp_pos (-M)), fun _ ↦
      (hmeas.comp measurable_fst).mul (Real.continuous_exp.measurable.comp
        (measurable_const.max (measurable_const.min measurable_snd))), fun _ x p ↦ ?_⟩,
    fun i x p₁ p₂ ↦ ?_⟩
  · obtain ⟨hx_pos, hx_lo, hx_hi⟩ := hch.bounds x
    exact ⟨mul_le_mul hx_lo (Real.exp_le_exp.mpr (le_max_left _ _)) (Real.exp_pos _).le hx_pos.le,
      mul_le_mul hx_hi (Real.exp_le_exp.mpr (max_le (by linarith) (min_le_left M p)))
        (Real.exp_pos _).le (hx_pos.le.trans hx_hi)⟩
  · obtain ⟨hx_pos, _, hx_hi⟩ := hch.bounds x
    rw [truncatedExpConductivity_apply, truncatedExpConductivity_apply, ← mul_sub, abs_mul,
      abs_of_pos hx_pos, mul_assoc]
    have hcl (p : ℝ) : max (-M) (min M p) ≤ M := max_le (by linarith) (min_le_left M p)
    exact mul_le_mul hx_hi ((abs_exp_sub_le_of_le (hcl p₁) (hcl p₂)).trans
      (mul_le_mul_of_nonneg_left ((abs_max_sub_max_le (-M) _ _).trans
        (abs_min_sub_min_le M p₁ p₂)) (Real.exp_pos M).le)) (abs_nonneg _) (hx_pos.le.trans hx_hi)

/-- Gardner--Basha relative hydraulic conductivity $K_r(p) = e^{-\alpha_G |p|}$. -/
def gardnerBashaKr (α_G p : ℝ) : ℝ := Real.exp (-α_G * |p|)
/-- Definitional unfolding of `gardnerBashaKr`. -/
theorem gardnerBashaKr_def : gardnerBashaKr = fun α_G p ↦ Real.exp (-α_G * |p|) := by rfl
/-- Evaluation of `gardnerBashaKr`. -/
@[simp, grind =] theorem gardnerBashaKr_apply (α_G p : ℝ) :
    gardnerBashaKr α_G p = Real.exp (-α_G * |p|) := by rfl
/-- Unit normalization $K_r(0) = 1$. -/
@[grind =] theorem gardnerBashaKr_zero_right (α_G : ℝ) : gardnerBashaKr α_G 0 = 1 := by
  simp [gardnerBashaKr_apply]
/-- Even symmetry $K_r(-p) = K_r(p)$. -/
@[grind =] theorem gardnerBashaKr_neg (α_G p : ℝ) :
    gardnerBashaKr α_G (-p) = gardnerBashaKr α_G p := by simp [gardnerBashaKr_apply]
/-- Positivity $0 < K_r(p)$, upper bound $K_r(p) \le 1$, and global Lipschitz continuity on
$\mathbb{R}$ for $0 \le \alpha_G$. -/
theorem gardnerBashaKr_properties {α_G : ℝ} (hα : 0 ≤ α_G) :
    (∀ p, 0 < gardnerBashaKr α_G p ∧ gardnerBashaKr α_G p ≤ 1) ∧
      ∀ p₁ p₂, |gardnerBashaKr α_G p₁ - gardnerBashaKr α_G p₂| ≤ α_G * |p₁ - p₂| := by
  refine ⟨fun p ↦ ⟨Real.exp_pos _, by
      rw [gardnerBashaKr_apply, Real.exp_le_one_iff]; nlinarith [abs_nonneg p]⟩,
    fun p₁ p₂ ↦ ?_⟩
  rw [gardnerBashaKr_apply, gardnerBashaKr_apply]
  have hexp := abs_exp_sub_le_of_le (u := -α_G * |p₁|) (v := -α_G * |p₂|) (M := 0)
    (by nlinarith [abs_nonneg p₁]) (by nlinarith [abs_nonneg p₂])
  rw [Real.exp_zero, one_mul, show -α_G * |p₁| - (-α_G * |p₂|) = -α_G * (|p₁| - |p₂|) by ring,
    abs_mul, abs_neg, abs_of_nonneg hα] at hexp
  exact hexp.trans (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub p₁ p₂) hα)

/-- Truncated Gardner--Basha conductivity $\kappa_i(x) \max(e^{-\alpha_G M}, K_r(p))$. -/
def truncatedGardnerBashaConductivity (κ_sp : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (α_G M : ℝ) (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (p : ℝ) : ℝ :=
  κ_sp i x * max (Real.exp (-α_G * M)) (gardnerBashaKr α_G p)
/-- Definitional unfolding of `truncatedGardnerBashaConductivity`. -/
theorem truncatedGardnerBashaConductivity_def (κ_sp : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (α_G M : ℝ) : truncatedGardnerBashaConductivity κ_sp α_G M =
      fun i x p ↦ κ_sp i x * max (Real.exp (-α_G * M)) (gardnerBashaKr α_G p) := by rfl
/-- Evaluation of `truncatedGardnerBashaConductivity`. -/
@[simp, grind =] theorem truncatedGardnerBashaConductivity_apply
    (κ_sp : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (α_G M : ℝ)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (p : ℝ) :
    truncatedGardnerBashaConductivity κ_sp α_G M i x p =
      κ_sp i x * max (Real.exp (-α_G * M)) (gardnerBashaKr α_G p) := by rfl

/-- Agreement with $\kappa_i(x) K_r(p)$ on $|p| \le M$, `IsConductivityFamily` bounds, and global
Lipschitz continuity in $p$ for `truncatedGardnerBashaConductivity`. -/
theorem isConductivityFamily_and_lipschitz_truncatedGardnerBashaConductivity
    {κ_sp : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {κ_min κ_max α_G M : ℝ}
    (hmin : 0 < κ_min) (hmeas : ∀ i, Measurable (κ_sp i))
    (hbds : ∀ i x, κ_min ≤ κ_sp i x ∧ κ_sp i x ≤ κ_max) (hα : 0 ≤ α_G) (hM : 0 ≤ M) :
    (∀ i x {p}, |p| ≤ M →
      truncatedGardnerBashaConductivity κ_sp α_G M i x p = κ_sp i x * gardnerBashaKr α_G p) ∧
    IsConductivityFamily (truncatedGardnerBashaConductivity κ_sp α_G M)
      (κ_min * Real.exp (-α_G * M)) κ_max ∧
    ∀ i x p₁ p₂, |truncatedGardnerBashaConductivity κ_sp α_G M i x p₁ -
      truncatedGardnerBashaConductivity κ_sp α_G M i x p₂| ≤ (κ_max * α_G) * |p₁ - p₂| := by
  have hkr := gardnerBashaKr_properties hα
  refine ⟨fun i x {p} hp ↦ by rw [truncatedGardnerBashaConductivity_apply, gardnerBashaKr_apply,
      max_eq_right (Real.exp_le_exp.mpr (by nlinarith))],
    isConductivityFamily_iff.mpr ⟨mul_pos hmin (Real.exp_pos _), fun i ↦ ((hmeas i).comp
      measurable_fst).mul (continuous_const.max (Real.continuous_exp.comp
        (continuous_const.mul continuous_snd.abs))).measurable, fun i x p ↦ ?_⟩,
    fun i x p₁ p₂ ↦ ?_⟩
  · have hx := hbds i x; have hx0 : 0 ≤ κ_sp i x := hmin.le.trans hx.1
    have hle1 : max (Real.exp (-α_G * M)) (gardnerBashaKr α_G p) ≤ 1 :=
      max_le (Real.exp_le_one_iff.mpr (by nlinarith)) (hkr.1 p).2
    exact ⟨mul_le_mul hx.1 (le_max_left _ _) (Real.exp_pos _).le hx0,
      (mul_le_mul hx.2 hle1 ((Real.exp_pos _).le.trans (le_max_left _ _))
        (hx0.trans hx.2)).trans_eq (mul_one κ_max)⟩
  · have hx := hbds i x; have hx0 : 0 ≤ κ_sp i x := hmin.le.trans hx.1
    rw [truncatedGardnerBashaConductivity_apply, truncatedGardnerBashaConductivity_apply,
      ← mul_sub, abs_mul, abs_of_nonneg hx0, mul_assoc]
    exact mul_le_mul hx.2 ((abs_max_sub_max_le _ _ _).trans (hkr.2 p₁ p₂))
      (abs_nonneg _) (hx0.trans hx.2)

/-- Asymmetric dual-continuum rational mass-transfer coefficient $Q_{il} = \sigma / (1 + |p_i|)$. -/
def rationalExchange (σ : ℝ) (_i _l : Fin 2) (_x : EuclideanSpace ℝ (Fin 2)) (p_i _p_l : ℝ) : ℝ :=
  σ / (1 + |p_i|)
/-- Definitional unfolding of `rationalExchange`. -/
theorem rationalExchange_def (σ : ℝ) :
    rationalExchange σ = fun _ _ _ p_i _ ↦ σ / (1 + |p_i|) := by rfl
/-- Evaluation of `rationalExchange`. -/
@[simp, grind =] theorem rationalExchange_apply (σ : ℝ) (i l : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) (p_i p_l : ℝ) :
    rationalExchange σ i l x p_i p_l = σ / (1 + |p_i|) := by rfl
/-- Positivity ($0 < \sigma$) and upper bound $\le \sigma$ for `rationalExchange`. -/
theorem rationalExchange_bounds {σ : ℝ} (hσ : 0 < σ) (i l : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) (p_i p_l : ℝ) :
    0 < rationalExchange σ i l x p_i p_l ∧ rationalExchange σ i l x p_i p_l ≤ σ :=
  ⟨div_pos hσ (by linarith [abs_nonneg p_i]), div_le_self hσ.le (by linarith [abs_nonneg p_i])⟩

/-- Global Lipschitz continuity $|Q_{il}(x, s_1, s_2) - Q_{il}(x, t_1, t_2)| \le \sigma |s_1 - t_1|$
for $0 \le \sigma$. -/
theorem abs_rationalExchange_sub_le {σ : ℝ} (hσ : 0 ≤ σ) (i l : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) (s₁ s₂ t₁ t₂ : ℝ) :
    |rationalExchange σ i l x s₁ s₂ - rationalExchange σ i l x t₁ t₂| ≤ σ * |s₁ - t₁| := by
  rw [rationalExchange_apply, rationalExchange_apply]
  have hprod : 1 ≤ (1 + |s₁|) * (1 + |t₁|) := by nlinarith [abs_nonneg s₁, abs_nonneg t₁]
  have hdiff : σ / (1 + |s₁|) - σ / (1 + |t₁|) =
      (σ * (|t₁| - |s₁|)) / ((1 + |s₁|) * (1 + |t₁|)) := by
    field_simp [(by linarith [abs_nonneg s₁] : 0 < 1 + |s₁|).ne',
      (by linarith [abs_nonneg t₁] : 0 < 1 + |t₁|).ne']; ring
  rw [hdiff, abs_div, abs_mul, abs_of_nonneg hσ, abs_of_pos (by linarith : 0 < (1 + |s₁|) * _)]
  exact (div_le_self (mul_nonneg hσ (abs_nonneg _)) hprod).trans
    (by rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub s₁ t₁) hσ)

/-- Explicit failure of `IsSymmetricExchange (rationalExchange σ)` for every $\sigma \ne 0$. -/
theorem not_isSymmetricExchange_rationalExchange {σ : ℝ} (hσ : σ ≠ 0) :
    ¬ IsSymmetricExchange (rationalExchange σ) := by
  intro hsymm; have h01 := (isSymmetricExchange_iff.mp hsymm) 0 1 0 0 1
  simp only [rationalExchange_apply, abs_zero, abs_one, add_zero] at h01
  norm_num at h01; exact hσ (by linarith)

/-- Truncated asymmetric rational exchange $Q_{il, M} = \sigma / (1 + \min(M, |p_i|))$. -/
def truncatedRationalExchange (σ M : ℝ) (_i _l : Fin 2) (_x : EuclideanSpace ℝ (Fin 2))
    (p_i _p_l : ℝ) : ℝ := σ / (1 + min M |p_i|)
/-- Definitional unfolding of `truncatedRationalExchange`. -/
theorem truncatedRationalExchange_def (σ M : ℝ) :
    truncatedRationalExchange σ M = fun _ _ _ p_i _ ↦ σ / (1 + min M |p_i|) := by rfl
/-- Evaluation of `truncatedRationalExchange`. -/
@[simp, grind =] theorem truncatedRationalExchange_apply (σ M : ℝ) (i l : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) (p_i p_l : ℝ) :
    truncatedRationalExchange σ M i l x p_i p_l = σ / (1 + min M |p_i|) := by rfl

/-- Agreement with `rationalExchange` on $|p_i| \le M$, `IsExchangeFamily` bounds, explicit
asymmetry `¬ IsSymmetricExchange`, and global Lipschitz continuity for $0 < \sigma, 0 < M$. -/
theorem isExchangeFamily_and_asymmetric_truncatedRationalExchange {σ M : ℝ}
    (hσ : 0 < σ) (hM : 0 < M) :
    (∀ i l x {p_i} p_l, |p_i| ≤ M →
      truncatedRationalExchange σ M i l x p_i p_l = rationalExchange σ i l x p_i p_l) ∧
    IsExchangeFamily (truncatedRationalExchange σ M) (σ / (1 + M)) σ ∧
    ¬ IsSymmetricExchange (truncatedRationalExchange σ M) ∧
    ∀ i l x s₁ s₂ t₁ t₂, |truncatedRationalExchange σ M i l x s₁ s₂ -
      truncatedRationalExchange σ M i l x t₁ t₂| ≤ σ * |s₁ - t₁| := by
  refine ⟨fun i l x {p_i} p_l hp ↦ by rw [truncatedRationalExchange_apply, rationalExchange_apply,
      min_eq_right hp],
    isExchangeFamily_iff.mpr ⟨div_pos hσ (by linarith), fun _ _ ↦ (continuous_const.div
      (continuous_const.add (continuous_const.min (continuous_fst.comp continuous_snd).abs))
      fun q ↦ (add_pos_of_pos_of_nonneg zero_lt_one (le_min hM.le
        (abs_nonneg q.2.1))).ne').measurable,
      fun _ _ _ s₁ _ ↦ ?_⟩, fun hsymm ↦ ?_, fun i l x s₁ s₂ t₁ t₂ ↦ ?_⟩
  · have hm : 0 ≤ min M |s₁| := le_min hM.le (abs_nonneg s₁)
    exact ⟨div_le_div_of_nonneg_left hσ.le (by linarith) (by linarith [min_le_left M |s₁|]),
      div_le_self hσ.le (by linarith)⟩
  · have hδ : 0 < min M 1 := lt_min hM zero_lt_one
    have h0δ := (isSymmetricExchange_iff.mp hsymm) 0 1 0 0 (min M 1)
    rw [truncatedRationalExchange_apply, truncatedRationalExchange_apply, abs_zero,
      min_eq_right hM.le, add_zero, div_one, abs_of_pos hδ, min_eq_right (min_le_left M 1)] at h0δ
    have := (eq_div_iff (by linarith : (1 + min M 1) ≠ 0)).mp h0δ; nlinarith [mul_pos hσ hδ]
  · rw [truncatedRationalExchange_apply, truncatedRationalExchange_apply,
      (abs_of_nonneg (le_min hM.le (abs_nonneg s₁))).symm,
      (abs_of_nonneg (le_min hM.le (abs_nonneg t₁))).symm,
      ← rationalExchange_apply σ i l x (min M |s₁|) s₂,
      ← rationalExchange_apply σ i l x (min M |t₁|) t₂]
    exact (abs_rationalExchange_sub_le hσ.le i l x _ _ _ _).trans
      (mul_le_mul_of_nonneg_left ((abs_min_sub_min_le M |s₁| |t₁|).trans
        (abs_abs_sub_abs_le_abs_sub s₁ t₁)) hσ.le)

end ConstitutiveModels

/-! ### 3. Benchmark Forcing Data, Asymmetric Solvability, and Relative Error Metrics -/

section ForcingAndErrors

private lemma memLp_of_continuous_bounded (f : EuclideanSpace ℝ (Fin 2) → ℝ) (hf : Continuous f)
    {C : ℝ} (hb : ∀ x ∈ unitSquareDomain, ‖f x‖ ≤ C) :
    MemLp f 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
      (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
      (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.mpr isBounded_unitSquareDomain.measure_lt_top.ne
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem unitSquareDomain.isOpen.measurableSet).mono hb)

private lemma toLp_unitSquare_ne_zero {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f)
    {C : ℝ} (hb : ∀ x ∈ unitSquareDomain, ‖f x‖ ≤ C) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ unitSquareDomain) (hfx₀ : f x₀ ≠ 0) :
    (memLp_of_continuous_bounded f hf hb).toLp f ≠ 0 := by
  intro h0
  let μΩ := (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
    (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))
  have hae0 : ∀ᵐ x ∂μΩ, f x = 0 := by
    filter_upwards [(MemLp.coeFn_toLp (memLp_of_continuous_bounded f hf hb)).symm,
      h0 ▸ Lp.coeFn_zero ℝ 2 μΩ] with _ hx hzx using hx.trans hzx
  refine ((isOpen_ne_fun hf continuous_const).inter
    unitSquareDomain.isOpen).measure_ne_zero volume ⟨x₀, hfx₀, hx₀⟩ ?_
  rw [← Measure.restrict_apply (isOpen_ne_fun hf continuous_const).measurableSet]
  exact ae_iff.mp hae0

/-- Single-continuum sinusoidal forcing function $f(x) = \sin(\pi x_0) \sin(\pi x_1)$. -/
def sinusoidalForcingFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1)
/-- Definitional unfolding of `sinusoidalForcingFun`. -/
theorem sinusoidalForcingFun_def :
    sinusoidalForcingFun = fun x ↦ Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) := by rfl
/-- Evaluation of `sinusoidalForcingFun`. -/
@[simp, grind =] theorem sinusoidalForcingFun_apply (x : EuclideanSpace ℝ (Fin 2)) :
    sinusoidalForcingFun x = Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) := by rfl

private lemma memLp_sinusoidalForcingFun :
    MemLp sinusoidalForcingFun 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
      (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
  memLp_of_continuous_bounded sinusoidalForcingFun
    ((Real.continuous_sin.comp (continuous_const.mul (EuclideanSpace.proj 0).continuous)).mul
      (Real.continuous_sin.comp (continuous_const.mul (EuclideanSpace.proj 1).continuous)))
    (C := 1) fun x _ ↦ by
      rw [Real.norm_eq_abs, sinusoidalForcingFun_apply, abs_mul]
      nlinarith [Real.abs_sin_le_one (Real.pi * x 0), Real.abs_sin_le_one (Real.pi * x 1),
        abs_nonneg (Real.sin (Real.pi * x 0)), abs_nonneg (Real.sin (Real.pi * x 1))]

/-- Bundled $[L^2((0, 1)^2)]^1$ sinusoidal forcing element `sinusoidalForcingL2`. -/
def sinusoidalForcingL2 : MultiContinuumL2 1 unitSquareDomain :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ memLp_sinusoidalForcingFun.toLp sinusoidalForcingFun
/-- Almost-everywhere evaluation and nonvanishing `sinusoidalForcingL2 ≠ 0`. -/
theorem sinusoidalForcingL2_ae_and_ne_zero :
    ((sinusoidalForcingL2 0 : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
        (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))] sinusoidalForcingFun) ∧
    sinusoidalForcingL2 ≠ 0 := by
  refine ⟨MemLp.coeFn_toLp memLp_sinusoidalForcingFun, fun h0 ↦ toLp_unitSquare_ne_zero
    ((Real.continuous_sin.comp (continuous_const.mul (EuclideanSpace.proj 0).continuous)).mul
      (Real.continuous_sin.comp (continuous_const.mul (EuclideanSpace.proj 1).continuous)))
    (C := 1) (fun x _ ↦ by
      change |Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1)| ≤ 1
      rw [abs_mul]
      nlinarith [Real.abs_sin_le_one (Real.pi * x 0), Real.abs_sin_le_one (Real.pi * x 1),
        abs_nonneg (Real.sin (Real.pi * x 0)), abs_nonneg (Real.sin (Real.pi * x 1))])
    (x₀ := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)) (mem_unitSquareDomain_iff.mpr fun _ ↦ by norm_num)
    ?_ (congrArg (fun z ↦ z 0) h0)⟩
  change Real.sin (Real.pi * (1 / 2 : ℝ)) * Real.sin (Real.pi * (1 / 2 : ℝ)) ≠ 0
  rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num

/-- Dual-continuum balanced exponential source-sink function $f_0 = e^{x_0+x_1}, f_1 = -f_0$. -/
def expSourceSinkFun (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if i = 0 then Real.exp (x 0 + x 1) else -Real.exp (x 0 + x 1)
/-- Definitional unfolding of `expSourceSinkFun`. -/
theorem expSourceSinkFun_def : expSourceSinkFun =
    fun i x ↦ if i = 0 then Real.exp (x 0 + x 1) else -Real.exp (x 0 + x 1) := by rfl
/-- Evaluation of `expSourceSinkFun`. -/
@[simp, grind =] theorem expSourceSinkFun_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    expSourceSinkFun i x =
      if i = 0 then Real.exp (x 0 + x 1) else -Real.exp (x 0 + x 1) := by rfl
/-- Pointwise mass balance $f_0(x) + f_1(x) = 0$. -/
@[grind =] theorem expSourceSinkFun_sum_eq_zero (x : EuclideanSpace ℝ (Fin 2)) :
    expSourceSinkFun 0 x + expSourceSinkFun 1 x = 0 := by simp

private theorem continuous_expSourceSinkFun (i : Fin 2) : Continuous (expSourceSinkFun i) := by
  have hexp : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (x 0 + x 1)) :=
    Real.continuous_exp.comp ((EuclideanSpace.proj (0 : Fin 2)).continuous.add
      (EuclideanSpace.proj (1 : Fin 2)).continuous)
  fin_cases i
  · exact hexp.congr fun x ↦ by simp [expSourceSinkFun_apply]
  · exact hexp.neg.congr fun x ↦ by simp [expSourceSinkFun_apply]

private lemma norm_expSourceSinkFun_le (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2))
    (hx : x ∈ unitSquareDomain) : ‖expSourceSinkFun i x‖ ≤ Real.exp 2 := by
  have hx' := mem_unitSquareDomain_iff.mp hx
  have hle := Real.exp_le_exp.mpr (by linarith [(hx' 0).2, (hx' 1).2] : x 0 + x 1 ≤ 2)
  fin_cases i <;> simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hle]

/-- Bundled $[L^2((0, 1)^2)]^2$ source-sink forcing element `expSourceSinkL2`. -/
def expSourceSinkL2 : MultiContinuumL2 2 unitSquareDomain :=
  WithLp.toLp 2 fun i : Fin 2 ↦ (memLp_of_continuous_bounded (expSourceSinkFun i)
    (continuous_expSourceSinkFun i) (norm_expSourceSinkFun_le i)).toLp (expSourceSinkFun i)
/-- Almost-everywhere evaluation and nonvanishing `expSourceSinkL2 ≠ 0`. -/
theorem expSourceSinkL2_ae_and_ne_zero :
    (∀ i : Fin 2, (expSourceSinkL2 i : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
        (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))] expSourceSinkFun i) ∧
    expSourceSinkL2 ≠ 0 :=
  ⟨fun i ↦ MemLp.coeFn_toLp (memLp_of_continuous_bounded (expSourceSinkFun i)
      (continuous_expSourceSinkFun i) (norm_expSourceSinkFun_le i)), fun h0 ↦
    toLp_unitSquare_ne_zero (continuous_expSourceSinkFun 0) (norm_expSourceSinkFun_le 0)
      (x₀ := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)) (mem_unitSquareDomain_iff.mpr fun _ ↦ by norm_num)
      (by simp [(Real.exp_pos _).ne']) (congrArg (fun z ↦ z 0) h0)⟩

/-- End-to-end solvability of the Section 5.2 Gardner--Basha / asymmetric rational exchange
backward-Euler step on `multiContinuumQ1Submodule 2 benchmarkFineGrid` via
`exists_isSubspaceBackwardEulerStep_of_asymmetric`, together with uniform satisfaction of the
Gårding small-$\tau$ condition for $\sigma = 10$ (`\eqref{nex}`) at
$\tau = \mathrm{temporalStepSize}\ 2\ 20 = 1 / 10$ for every $M > 0$ (contrast `\eqref{nex2}`
with $\sigma = 10^2 = 100$ in
`exists_benchmarkFineGrid_backwardEulerStep_gardnerBasha_sigma100`). -/
theorem exists_benchmarkFineGrid_backwardEulerStep_gardnerBasha
    {κ_sp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ} {κ_min κ_max α_G σ M τ : ℝ}
    (hmin : 0 < κ_min) (hmeas : ∀ i, Measurable (κ_sp i))
    (hbds : ∀ i x, κ_min ≤ κ_sp i x ∧ κ_sp i x ≤ κ_max)
    (hα : 0 ≤ α_G) (hσ : 0 < σ) (hM : 0 < M) (hτ : (σ - σ / (1 + M)) / 2 < τ⁻¹)
    (p_prev : MultiContinuumSpace 2 unitSquareDomain) :
    ¬ IsSymmetricExchange (truncatedRationalExchange σ M) ∧
      ((10 : ℝ) - 10 / (1 + M)) / 2 < (temporalStepSize 2 20)⁻¹ ∧
      ∃ p_sol : multiContinuumQ1Submodule 2 benchmarkFineGrid,
        IsSubspaceBackwardEulerStep (multiContinuumQ1Submodule 2 benchmarkFineGrid)
          (truncatedGardnerBashaConductivity κ_sp α_G M)
          (truncatedRationalExchange σ M) τ p_prev expSourceSinkL2 p_sol := by
  obtain ⟨_, hκ, _⟩ := isConductivityFamily_and_lipschitz_truncatedGardnerBashaConductivity
    hmin hmeas hbds hα hM.le
  obtain ⟨_, hQ, hQ_asymm, _⟩ := isExchangeFamily_and_asymmetric_truncatedRationalExchange hσ hM
  have hκ_c (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
      Continuous (fun s ↦ truncatedGardnerBashaConductivity κ_sp α_G M i x s) := by
    simp only [truncatedGardnerBashaConductivity_apply, gardnerBashaKr_apply]
    exact continuous_const.mul
      (continuous_const.max (Real.continuous_exp.comp (continuous_const.mul continuous_abs)))
  have hQ_c (i l : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
      Continuous (fun q : ℝ × ℝ ↦ truncatedRationalExchange σ M i l x q.1 q.2) := by
    simp only [truncatedRationalExchange_apply]
    exact continuous_const.div (continuous_const.add (continuous_const.min continuous_fst.abs))
      fun q ↦ (add_pos_of_pos_of_nonneg zero_lt_one (le_min hM.le (abs_nonneg q.1))).ne'
  have h10 : ((10 : ℝ) - 10 / (1 + M)) / 2 < (temporalStepSize 2 20)⁻¹ := by
    rw [temporalStepSize_benchmark.1]
    have : 0 < 10 / (1 + M) := div_pos (by norm_num) (by linarith)
    norm_num; linarith
  exact ⟨hQ_asymm, h10, exists_isSubspaceBackwardEulerStep_of_asymmetric
    (multiContinuumQ1Submodule 2 benchmarkFineGrid) hκ hQ (by norm_num) hκ_c hQ_c
    (by linarith) p_prev expSourceSinkL2⟩

/-- Exact Gårding coercivity threshold at $\sigma = 10^2 = 100$ and
$\tau = \mathrm{temporalStepSize}\ 2\ 20 = 1 / 10$: for $M > 0$,
$(100 - 100 / (1 + M)) / 2 < \tau^{-1}$ holds if and only if $M < 1 / 4$. -/
theorem gardnerBasha_sigma100_garding_iff {M : ℝ} (hM : 0 < M) :
    ((100 : ℝ) - 100 / (1 + M)) / 2 < (temporalStepSize 2 20)⁻¹ ↔ M < 1 / 4 := by
  rw [temporalStepSize_benchmark.1]
  have h1M : 0 < 1 + M := by linarith
  constructor
  · intro hlt
    have hdiv : 80 < 100 / (1 + M) := by linarith
    have hmul : 80 * (1 + M) < 100 := (lt_div_iff₀ h1M).mp hdiv
    linarith
  · intro hM4
    have hmul : 80 * (1 + M) < 100 := by linarith
    have hdiv : 80 < 100 / (1 + M) := (lt_div_iff₀ h1M).mpr hmul
    linarith

/-- End-to-end solvability of the Section 5.2 Gardner--Basha (`\eqref{nex2}`) backward-Euler step
on `multiContinuumQ1Submodule 2 benchmarkFineGrid` at $\sigma = 10^2 = 100$ and
$\tau = \mathrm{temporalStepSize}\ 2\ 20 = 1 / 10$ for $0 < M < 1 / 4$, where the Gårding
coercivity condition $(100 - 100 / (1 + M)) / 2 < \tau^{-1}$ holds iff $M < 1 / 4$. -/
theorem exists_benchmarkFineGrid_backwardEulerStep_gardnerBasha_sigma100
    {κ_sp : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ} {κ_min κ_max α_G M : ℝ}
    (hmin : 0 < κ_min) (hmeas : ∀ i, Measurable (κ_sp i))
    (hbds : ∀ i x, κ_min ≤ κ_sp i x ∧ κ_sp i x ≤ κ_max)
    (hα : 0 ≤ α_G) (hM₀ : 0 < M) (hM : M < 1 / 4)
    (p_prev : MultiContinuumSpace 2 unitSquareDomain) :
    ¬ IsSymmetricExchange (truncatedRationalExchange 100 M) ∧
      ((100 : ℝ) - 100 / (1 + M)) / 2 < (temporalStepSize 2 20)⁻¹ ∧
      ∃ p_sol : multiContinuumQ1Submodule 2 benchmarkFineGrid,
        IsSubspaceBackwardEulerStep (multiContinuumQ1Submodule 2 benchmarkFineGrid)
          (truncatedGardnerBashaConductivity κ_sp α_G M)
          (truncatedRationalExchange 100 M) (temporalStepSize 2 20) p_prev
          expSourceSinkL2 p_sol := by
  have h100 : ((100 : ℝ) - 100 / (1 + M)) / 2 < (temporalStepSize 2 20)⁻¹ :=
    (gardnerBasha_sigma100_garding_iff hM₀).mpr hM
  obtain ⟨h_asymm, _, h_sol⟩ := exists_benchmarkFineGrid_backwardEulerStep_gardnerBasha
    hmin hmeas hbds hα (by norm_num : (0 : ℝ) < 100) hM₀ h100 p_prev
  exact ⟨h_asymm, h100, h_sol⟩

variable {d N : ℕ}

private def gradVectorMap (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    MultiContinuumSpace N Ω →ₗ[ℝ] PiLp 2 (fun _ : Fin N ↦ Lp (EuclideanSpace ℝ (Fin d)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω)) where
  toFun v := WithLp.toLp 2 fun i ↦ TauCeti.W1p.gradientL (v i).1
  map_add' u v := PiLp.ext fun i ↦ map_add TauCeti.W1p.gradientL (u i).1 (v i).1
  map_smul' c v := PiLp.ext fun i ↦ map_smul TauCeti.W1p.gradientL c (v i).1

private lemma norm_gradVectorMap (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (v : MultiContinuumSpace N Ω) :
    ‖gradVectorMap Ω v‖ = Real.sqrt (multiContinuumGradNormSq v) := by
  have hsq : ‖gradVectorMap Ω v‖ ^ 2 = multiContinuumGradNormSq v := by
    rw [PiLp.norm_sq_eq_of_L2, multiContinuumGradNormSq_def]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change ‖TauCeti.W1p.gradientL (v i).1‖ ^ 2 = _; rw [TauCeti.W1p.gradientL_apply]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Poincaré definiteness `multiContinuumGradNormSq v = 0 ↔ v = 0` ($d > 0$, bounded $\Omega$). -/
theorem multiContinuumGradNormSq_eq_zero_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd : 0 < d) (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (v : MultiContinuumSpace N Ω) : multiContinuumGradNormSq v = 0 ↔ v = 0 := by
  refine ⟨fun hg ↦ ?_, fun hv ↦ hv ▸ multiContinuumGradNormSq_zero⟩
  obtain ⟨C_P, _, hP⟩ := exists_poincare_const_of_isBounded (N := N) hd hΩ
  have hvsq : ‖multiContinuumValueL N Ω v‖ ^ 2 ≤ 0 := by simpa [hg] using (hP v).2
  have hnorm : ‖v‖ ^ 2 ≤ 0 := by linarith [norm_multiContinuumSpace_sq v, hg, hvsq]
  exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg v, hnorm]) (norm_nonneg v))

/-- Single-continuum relative $L^2(\Omega)$ error functional. -/
def singleRelativeL2Error (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p_ms p_h : RichardsSpace Ω) : ℝ :=
  ‖TauCeti.W1p0.valueL (p_ms - p_h)‖ / ‖TauCeti.W1p0.valueL p_h‖
/-- Definitional unfolding of `singleRelativeL2Error`. -/
theorem singleRelativeL2Error_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    singleRelativeL2Error Ω = fun p_ms p_h ↦
      ‖TauCeti.W1p0.valueL (p_ms - p_h)‖ / ‖TauCeti.W1p0.valueL p_h‖ := by rfl
/-- Evaluation of `singleRelativeL2Error`. -/
@[simp, grind =] theorem singleRelativeL2Error_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (p_ms p_h : RichardsSpace Ω) : singleRelativeL2Error Ω p_ms p_h =
      ‖TauCeti.W1p0.valueL (p_ms - p_h)‖ / ‖TauCeti.W1p0.valueL p_h‖ := by rfl

/-- Single-continuum relative $H^1(\Omega)$ seminorm error functional. -/
def singleRelativeH1Error (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p_ms p_h : RichardsSpace Ω) : ℝ :=
  ‖TauCeti.W1p.gradient (p_ms - p_h).1‖ / ‖TauCeti.W1p.gradient p_h.1‖
/-- Definitional unfolding of `singleRelativeH1Error`. -/
theorem singleRelativeH1Error_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    singleRelativeH1Error Ω = fun p_ms p_h ↦
      ‖TauCeti.W1p.gradient (p_ms - p_h).1‖ / ‖TauCeti.W1p.gradient p_h.1‖ := by rfl
/-- Evaluation of `singleRelativeH1Error`. -/
@[simp, grind =] theorem singleRelativeH1Error_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (p_ms p_h : RichardsSpace Ω) : singleRelativeH1Error Ω p_ms p_h =
      ‖TauCeti.W1p.gradient (p_ms - p_h).1‖ / ‖TauCeti.W1p.gradient p_h.1‖ := by rfl

/-- Nonnegativity and guarded zero-characterizations for `singleRelativeL2Error` and
`singleRelativeH1Error` ($d > 0$, bounded $\Omega$). -/
theorem singleRelativeError_properties {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (p_ms p_h : RichardsSpace Ω) :
    0 ≤ singleRelativeL2Error Ω p_ms p_h ∧ 0 ≤ singleRelativeH1Error Ω p_ms p_h ∧
      (‖TauCeti.W1p0.valueL p_h‖ ≠ 0 → (singleRelativeL2Error Ω p_ms p_h = 0 ↔ p_ms = p_h)) ∧
      (0 < d → IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        ‖TauCeti.W1p.gradient p_h.1‖ ≠ 0 →
        (singleRelativeH1Error Ω p_ms p_h = 0 ↔ p_ms = p_h)) := by
  refine ⟨div_nonneg (norm_nonneg _) (norm_nonneg _), div_nonneg (norm_nonneg _) (norm_nonneg _),
    fun hph ↦ ?_, fun hd hΩ hph ↦ ?_⟩
  · rw [singleRelativeL2Error_apply, div_eq_zero_iff, or_iff_left hph, norm_eq_zero]
    exact ⟨fun h ↦ sub_eq_zero.mp (w1p0_valueL_injective Ω (h.trans (map_zero _).symm)),
      fun h ↦ by rw [h, sub_self, map_zero]⟩
  · rw [singleRelativeH1Error_apply, div_eq_zero_iff, or_iff_left hph, norm_eq_zero]
    refine ⟨fun hg ↦ sub_eq_zero.mp ?_, fun h ↦ by
      rw [h, sub_self, Submodule.coe_zero, ← TauCeti.W1p.gradientL_apply, map_zero]⟩
    have hg0 : multiContinuumGradNormSq (WithLp.toLp 2 fun _ : Fin 1 ↦ p_ms - p_h) = 0 := by
      rw [multiContinuumGradNormSq_def, Fin.sum_univ_one]
      change ‖TauCeti.W1p.gradient (p_ms - p_h).1‖ ^ 2 = 0
      rw [hg, norm_zero]; norm_num
    exact congrArg (fun z : MultiContinuumSpace 1 Ω ↦ z 0)
      ((multiContinuumGradNormSq_eq_zero_iff (N := 1) hd hΩ _).mp hg0)

/-- Coupled $N$-continuum relative $[L^2(\Omega)]^N$ error. -/
def multiRelativeL2Error (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (p_ms p_h : MultiContinuumSpace N Ω) : ℝ :=
  ‖multiContinuumValueL N Ω (p_ms - p_h)‖ / ‖multiContinuumValueL N Ω p_h‖
/-- Definitional unfolding of `multiRelativeL2Error`. -/
theorem multiRelativeL2Error_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    multiRelativeL2Error (N := N) Ω = fun p_ms p_h ↦
      ‖multiContinuumValueL N Ω (p_ms - p_h)‖ / ‖multiContinuumValueL N Ω p_h‖ := by rfl
/-- Evaluation of `multiRelativeL2Error`. -/
@[simp, grind =] theorem multiRelativeL2Error_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (p_ms p_h : MultiContinuumSpace N Ω) : multiRelativeL2Error Ω p_ms p_h =
      ‖multiContinuumValueL N Ω (p_ms - p_h)‖ / ‖multiContinuumValueL N Ω p_h‖ := by rfl

/-- Coupled $N$-continuum relative Frobenius $H^1(\Omega)$ seminorm error. -/
def multiRelativeH1Error (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (p_ms p_h : MultiContinuumSpace N Ω) : ℝ :=
  Real.sqrt (multiContinuumGradNormSq (p_ms - p_h)) / Real.sqrt (multiContinuumGradNormSq p_h)
/-- Definitional unfolding of `multiRelativeH1Error`. -/
theorem multiRelativeH1Error_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    multiRelativeH1Error (N := N) Ω = fun p_ms p_h ↦
      Real.sqrt (multiContinuumGradNormSq (p_ms - p_h)) /
        Real.sqrt (multiContinuumGradNormSq p_h) := by rfl
/-- Evaluation of `multiRelativeH1Error`. -/
@[simp, grind =] theorem multiRelativeH1Error_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (p_ms p_h : MultiContinuumSpace N Ω) : multiRelativeH1Error Ω p_ms p_h =
      Real.sqrt (multiContinuumGradNormSq (p_ms - p_h)) /
        Real.sqrt (multiContinuumGradNormSq p_h) := by rfl

/-- Consistency of `multiRelativeL2Error` and `multiRelativeH1Error` with the single-continuum
relative error functionals at $N = 1$. -/
theorem multiRelativeError_one_eq_single (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (p_ms p_h : MultiContinuumSpace 1 Ω) :
    multiRelativeL2Error Ω p_ms p_h = singleRelativeL2Error Ω (p_ms 0) (p_h 0) ∧
      multiRelativeH1Error Ω p_ms p_h = singleRelativeH1Error Ω (p_ms 0) (p_h 0) := by
  have hL2 (v : MultiContinuumSpace 1 Ω) :
      ‖multiContinuumValueL 1 Ω v‖ = ‖TauCeti.W1p0.valueL (v 0)‖ := by
    have hsq : ‖multiContinuumValueL 1 Ω v‖ ^ 2 = _ :=
      PiLp.norm_sq_eq_of_L2 _ (multiContinuumValueL 1 Ω v)
    rw [Fin.sum_univ_one, multiContinuumValueL_apply_eq_valueL] at hsq
    nlinarith [norm_nonneg (multiContinuumValueL 1 Ω v), norm_nonneg (TauCeti.W1p0.valueL (v 0))]
  have hH1 (v : MultiContinuumSpace 1 Ω) :
      Real.sqrt (multiContinuumGradNormSq v) = ‖TauCeti.W1p.gradient (v 0).1‖ := by
    rw [multiContinuumGradNormSq_def, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
  have hsub0 : (p_ms - p_h) 0 = p_ms 0 - p_h 0 := rfl
  refine ⟨?_, ?_⟩
  · rw [multiRelativeL2Error_apply, singleRelativeL2Error_apply, hL2 (p_ms - p_h), hL2 p_h]
    exact congrArg (· / _) (congrArg (fun w : RichardsSpace Ω ↦ ‖TauCeti.W1p0.valueL w‖) hsub0)
  · exact (multiRelativeH1Error_apply Ω p_ms p_h).trans
      ((congrArg₂ (· / ·) ((hH1 (p_ms - p_h)).trans
        (congrArg (fun w : RichardsSpace Ω ↦ ‖TauCeti.W1p.gradient w.1‖) hsub0)) (hH1 p_h)).trans
        (singleRelativeH1Error_apply Ω (p_ms 0) (p_h 0)).symm)

/-- Nonnegativity and triangle inequality for `multiRelativeL2Error` and `multiRelativeH1Error`. -/
theorem multiRelativeError_nonneg_and_triangle (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (p_ms q p_h : MultiContinuumSpace N Ω) :
    0 ≤ multiRelativeL2Error Ω p_ms p_h ∧ 0 ≤ multiRelativeH1Error Ω p_ms p_h ∧
      multiRelativeL2Error Ω p_ms p_h ≤
        ‖multiContinuumValueL N Ω (p_ms - q)‖ / ‖multiContinuumValueL N Ω p_h‖ +
          multiRelativeL2Error Ω q p_h ∧
      multiRelativeH1Error Ω p_ms p_h ≤
        Real.sqrt (multiContinuumGradNormSq (p_ms - q)) / Real.sqrt (multiContinuumGradNormSq p_h) +
          multiRelativeH1Error Ω q p_h := by
  refine ⟨div_nonneg (norm_nonneg _) (norm_nonneg _),
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_, ?_⟩
  · rw [multiRelativeL2Error_apply, multiRelativeL2Error_apply, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    rw [show p_ms - p_h = (p_ms - q) + (q - p_h) by abel, map_add]; exact norm_add_le _ _
  · rw [multiRelativeH1Error_apply, multiRelativeH1Error_apply, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [show p_ms - p_h = (p_ms - q) + (q - p_h) by abel, ← norm_gradVectorMap Ω,
      ← norm_gradVectorMap Ω (p_ms - q), ← norm_gradVectorMap Ω (q - p_h), map_add]
    exact norm_add_le _ _

/-- Exact vanishing characterizations `= 0 ↔ p_ms = p_h` for `multiRelativeL2Error` and
`multiRelativeH1Error` ($d > 0$, bounded $\Omega$, `p_h ≠ 0`). -/
theorem multiRelativeError_eq_zero_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {p_ms p_h : MultiContinuumSpace N Ω} (hph : p_h ≠ 0) :
    (multiRelativeL2Error Ω p_ms p_h = 0 ↔ p_ms = p_h) ∧
      (0 < d → IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) →
        (multiRelativeH1Error Ω p_ms p_h = 0 ↔ p_ms = p_h)) := by
  have hden : ‖multiContinuumValueL N Ω p_h‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦
    hph (multiContinuumValueL_injective N Ω (h0.trans (map_zero _).symm))
  refine ⟨?_, fun hd hΩ ↦ ?_⟩
  · rw [multiRelativeL2Error_apply, div_eq_zero_iff, or_iff_left hden, norm_eq_zero]
    exact ⟨fun h ↦ sub_eq_zero.mp (multiContinuumValueL_injective N Ω (h.trans (map_zero _).symm)),
      fun h ↦ by rw [h, sub_self, map_zero]⟩
  · have hg_pos : 0 < multiContinuumGradNormSq p_h :=
      lt_of_le_of_ne (multiContinuumGradNormSq_nonneg p_h)
        (Ne.symm ((multiContinuumGradNormSq_eq_zero_iff hd hΩ p_h).not.mpr hph))
    rw [multiRelativeH1Error_apply, div_eq_zero_iff, or_iff_left (Real.sqrt_pos.mpr hg_pos).ne',
      Real.sqrt_eq_zero (multiContinuumGradNormSq_nonneg _),
      multiContinuumGradNormSq_eq_zero_iff hd hΩ, sub_eq_zero]

end ForcingAndErrors

end Papers.arxiv_2205_11294
