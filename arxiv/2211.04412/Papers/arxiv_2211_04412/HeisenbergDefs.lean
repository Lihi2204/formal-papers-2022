module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Ascher, Armin Schikorra,
   "Carnot-Caratheodory and Koranyi-Geodesics in the Heisenberg Group", arXiv:2211.04412v1,
   https://arxiv.org/abs/2211.04412v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SubRiemannian.HeisenbergCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Geometry.SubRiemannian.VerticalGeodesics
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

import all TauCeti.Geometry.Manifold.Riemannian.Nil.Basic

/-!
# Heisenberg Group Definitions, Horizontal Curves, and Carnot–Carathéodory and Korányi Metrics

This module formalizes the geometric setup of the first Heisenberg group $\mathbb{H}_1$ on
three-dimensional Euclidean space $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`) from the introduction
of Ascher–Schikorra (`arXiv:2211.04412v1`), proved under standard Lean axioms.

We formalize the Euclidean curve length functional and its variational characterization of the
Euclidean $L^2$ distance, the two-dimensional contact horizontal distribution $H_p \mathbb{H}_1$,
horizontal curves satisfying
$\dot{\gamma}^3 = -2(\gamma^1 \dot{\gamma}^2 - \gamma^2 \dot{\gamma}^1)$, explicit smooth
horizontal curve connectivity between arbitrary points of $\mathbb{R}^3$, the Carnot–Carathéodory
length $\mathcal{L}_{cc}$ and distance $d_{cc}$, the Korányi gauge metric $d_K$, the complete
metric space `HeisenbergKoranyi` on $\mathbb{R}^3$ equipped with $d_K$, and exact isometric bridges
to `TauCeti.Nil`, `TauCeti.HeisenbergGroup.WithKoranyiMetric`, and `Heisenberg.ccDist`.

## Main declarations

- `Papers.arxiv_2211_04412.R3`, `Papers.arxiv_2211_04412.mkR3`,
  `Papers.arxiv_2211_04412.coordCLM`, `Papers.arxiv_2211_04412.norm_r3_eq_sqrt`,
  `Papers.arxiv_2211_04412.dist_r3_sq`, `Papers.arxiv_2211_04412.dist_r3_eq_sqrt`,
  `Papers.arxiv_2211_04412.abs_sub_coord_le_dist`: Euclidean $\mathbb{R}^3$ coordinate and
  calculus API.
- `Papers.arxiv_2211_04412.EuclideanConnectingSet`,
  `Papers.arxiv_2211_04412.ContinuousConnectingSet`,
  `Papers.arxiv_2211_04412.euclideanCurveLength`,
  `Papers.arxiv_2211_04412.norm_sub_eq_sInf_euclideanCurveLength`: Euclidean curve length and its
  variational infimum identity
  $|p - q|_{\mathbb{R}^3} = \inf_{\gamma \in X(p, q)} \mathcal{L}(\gamma)$.
- `Papers.arxiv_2211_04412.horizVec1`, `Papers.arxiv_2211_04412.horizVec2`,
  `Papers.arxiv_2211_04412.horizontalSpace`, `Papers.arxiv_2211_04412.mem_horizontalSpace_iff`,
  `Papers.arxiv_2211_04412.IsHorizontalOnIoo`,
  `Papers.arxiv_2211_04412.derivWithin_horizontal_of_contDiffOn`,
  `Papers.arxiv_2211_04412.exists_contDiff_horizontal_connecting`: horizontal contact distribution
  $H_p \mathbb{H}_1$, horizontal differential equation on $(0, 1)$ and $[0, 1]$, and explicit
  $C^\infty$ horizontal connectivity.
- `Papers.arxiv_2211_04412.ccSpeed`, `Papers.arxiv_2211_04412.ccLength`,
  `Papers.arxiv_2211_04412.ccELength`, `Papers.arxiv_2211_04412.AdmissibleHorizontalSet`,
  `Papers.arxiv_2211_04412.ccDistPaper`, `Papers.arxiv_2211_04412.ccDistPaper_eq_ccDist`:
  Carnot–Carathéodory speed, real and extended lengths, admissible horizontal curve family
  $Y(p, q)$, Carnot–Carathéodory distance $d_{cc}$, and exact equality with `Heisenberg.ccDist`.
- `Papers.arxiv_2211_04412.koranyiDist`, `Papers.arxiv_2211_04412.HeisenbergKoranyi`,
  `Papers.arxiv_2211_04412.heisenbergKoranyiIso`, `Papers.arxiv_2211_04412.homeomorphR3`,
  `Papers.arxiv_2211_04412.koranyiELength`, `Papers.arxiv_2211_04412.koranyiLength`: Korányi
  metric $d_K$, complete metric space structure on $\mathbb{R}^3$, homeomorphism with Euclidean
  $\mathbb{R}^3$, and Korányi curve length via metric total variation.

## Source correspondence

- `main.tex`, Section 1 (lines 75–204):
  - Eq. `(1.1)` (`eq:lengtheuclidean`) and Euclidean minimal length: `euclideanCurveLength`,
    `EuclideanConnectingSet`, `norm_sub_eq_sInf_euclideanCurveLength`.
  - Horizontal distribution $H_p \mathbb{H}_1$ and Eq. `(1.2)` (`eq:horizontal`): `horizVec1`,
    `horizVec2`, `horizontalSpace`, `mem_horizontalSpace_iff`, `IsHorizontalOnIoo`.
  - Carnot–Carathéodory length $\mathcal{L}_{cc}$ and Eq. `(1.3)` (`eq:dccpq`): `ccSpeed`,
    `ccLength`, `ccELength`, `AdmissibleHorizontalSet`, `ccDistPaper`, `ccDistPaper_eq_ccDist`.
  - Korányi distance $d_K$ and Korányi curve length $\mathcal{L}_K$: `koranyiDist`,
    `HeisenbergKoranyi`, `koranyiELength`, `koranyiLength`, `ContinuousConnectingSet`.
-/

public section

open Bundle Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

noncomputable section

namespace Papers.arxiv_2211_04412

/-! ### 1. Euclidean `ℝ³` Coordinate Projections, Constructors, Norms, and Calculus -/

/-- Three-dimensional Euclidean space $\mathbb{R}^3$ equipped with the standard $L^2$ norm and
metric, serving as the underlying point manifold of $\mathbb{H}_1$. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Constructs a point `(x, y, z)` in `EuclideanSpace ℝ (Fin 3)`. -/
def mkR3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, y, z]
/-- Definitional unfolding of `mkR3`. -/
theorem mkR3_def (x y z : ℝ) : mkR3 x y z = WithLp.toLp 2 ![x, y, z] := by rfl
/-- First coordinate `(mkR3 x y z) 0 = x`. -/
@[simp, grind =] theorem mkR3_apply_zero (x y z : ℝ) : mkR3 x y z 0 = x := by rfl
/-- Second coordinate `(mkR3 x y z) 1 = y`. -/
@[simp, grind =] theorem mkR3_apply_one (x y z : ℝ) : mkR3 x y z 1 = y := by rfl
/-- Third coordinate `(mkR3 x y z) 2 = z`. -/
@[simp, grind =] theorem mkR3_apply_two (x y z : ℝ) : mkR3 x y z 2 = z := by rfl

/-- Coordinatewise extensionality on `EuclideanSpace ℝ (Fin 3)`. -/
theorem r3_ext {p q : EuclideanSpace ℝ (Fin 3)}
    (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Reconstructing `p : EuclideanSpace ℝ (Fin 3)` from its three coordinates yields `p`. -/
@[simp, grind =] theorem mkR3_eta (p : EuclideanSpace ℝ (Fin 3)) : mkR3 (p 0) (p 1) (p 2) = p :=
  r3_ext (by simp) (by simp) (by simp)
/-- `mkR3 0 0 0` is the origin in `EuclideanSpace ℝ (Fin 3)`. -/
@[simp] theorem mkR3_zero : mkR3 0 0 0 = 0 := r3_ext (by simp) (by simp) (by simp)
/-- Coordinatewise addition for `mkR3`. -/
@[simp] theorem mkR3_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    mkR3 x₁ y₁ z₁ + mkR3 x₂ y₂ z₂ = mkR3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) :=
  r3_ext (by simp) (by simp) (by simp)
/-- Coordinatewise subtraction for `mkR3`. -/
@[simp] theorem mkR3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    mkR3 x₁ y₁ z₁ - mkR3 x₂ y₂ z₂ = mkR3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) :=
  r3_ext (by simp) (by simp) (by simp)
/-- Coordinatewise negation for `mkR3`. -/
@[simp] theorem mkR3_neg (x y z : ℝ) : -mkR3 x y z = mkR3 (-x) (-y) (-z) :=
  r3_ext (by simp) (by simp) (by simp)
/-- Coordinatewise scalar multiplication for `mkR3`. -/
@[simp] theorem smul_mkR3 (c x y z : ℝ) : c • mkR3 x y z = mkR3 (c * x) (c * y) (c * z) :=
  r3_ext (by simp) (by simp) (by simp)
/-- Injectivity characterization for `mkR3`. -/
@[simp] theorem mkR3_eq_iff {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ} :
    mkR3 x₁ y₁ z₁ = mkR3 x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h,
    by simpa using congrArg (· 2) h⟩, fun ⟨h0, h1, h2⟩ ↦ by rw [h0, h1, h2]⟩

/-- Continuous linear `i`-th coordinate projection `EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ`. -/
def coordCLM (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
/-- Definitional unfolding of `coordCLM`. -/
theorem coordCLM_def (i : Fin 3) : coordCLM i = EuclideanSpace.proj i := by rfl
/-- Evaluating `coordCLM i` at `p` extracts `p i`. -/
@[simp, grind =] theorem coordCLM_apply (i : Fin 3) (p : EuclideanSpace ℝ (Fin 3)) :
    coordCLM i p = p i := by rfl

/-- Squared Euclidean norm formula `‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2`. -/
theorem norm_r3_sq (p : EuclideanSpace ℝ (Fin 3)) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]
/-- Euclidean norm formula `‖p‖ = √(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)`. -/
theorem norm_r3_eq_sqrt (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ = √(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg p), norm_r3_sq]
/-- Squared Euclidean distance formula on `EuclideanSpace ℝ (Fin 3)`. -/
theorem dist_r3_sq (p q : EuclideanSpace ℝ (Fin 3)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
  rw [dist_eq_norm, norm_r3_sq]; rfl
/-- Euclidean distance formula `dist p q = √((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2)`.
-/
theorem dist_r3_eq_sqrt (p q : EuclideanSpace ℝ (Fin 3)) :
    dist p q = √((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2) := by
  rw [← Real.sqrt_sq dist_nonneg, dist_r3_sq]

/-- Each coordinate magnitude `|p i|` is bounded above by the Euclidean norm `‖p‖`. -/
theorem abs_coord_le_norm (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : |p i| ≤ ‖p‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg p)
  rw [sq_abs, norm_r3_sq]
  fin_cases i
  · change p 0 ^ 2 ≤ _; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
  · change p 1 ^ 2 ≤ _; nlinarith [sq_nonneg (p 0), sq_nonneg (p 2)]
  · change p 2 ^ 2 ≤ _; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
/-- Each coordinate difference `|p i - q i|` is bounded above by `dist p q`. -/
theorem abs_sub_coord_le_dist (p q : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    |p i - q i| ≤ dist p q := by rw [dist_eq_norm]; exact abs_coord_le_norm (p - q) i

/-- Upper bound `‖p‖ ≤ √3 * max |p 0| (max |p 1| |p 2|)` relating Euclidean and sup norms. -/
theorem norm_le_sqrt_three_mul_max_coord (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ≤ √3 * max (|p 0|) (max (|p 1|) (|p 2|)) := by
  set M := max (|p 0|) (max (|p 1|) (|p 2|))
  have hM : 0 ≤ M := (abs_nonneg (p 0)).trans (le_max_left _ _)
  have h0 : p 0 ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have h1 : p 1 ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((le_max_left _ _).trans (le_max_right _ _)) 2
  have h2 : p 2 ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((le_max_right _ _).trans (le_max_right _ _)) 2
  rw [norm_r3_eq_sqrt, ← Real.sqrt_sq hM, ← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt (by linarith)

/-- If `Θ < dist p q`, at least one coordinate difference strictly exceeds `Θ / √3`. -/
theorem div_sqrt_three_lt_max_sub_of_lt_dist {p q : EuclideanSpace ℝ (Fin 3)} {Θ : ℝ}
    (hΘ : Θ < dist p q) :
    Θ / √3 < max (|p 0 - q 0|) (max (|p 1 - q 1|) (|p 2 - q 2|)) := by
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num)), mul_comm]
  exact hΘ.trans_le (dist_eq_norm p q ▸ norm_le_sqrt_three_mul_max_coord (p - q))

/-- Continuity into `EuclideanSpace ℝ (Fin 3)` is equivalent to coordinatewise continuity. -/
theorem continuous_iff_coord {X : Type*} [TopologicalSpace X]
    {f : X → EuclideanSpace ℝ (Fin 3)} :
    Continuous f ↔ ∀ i : Fin 3, Continuous (fun x ↦ f x i) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  exact ⟨fun hf i ↦ (coordCLM i).continuous.comp hf,
    fun hf ↦ (e.symm.continuous.comp (continuous_pi hf)).congr fun _ ↦ rfl⟩
/-- `ContinuousOn` into `EuclideanSpace ℝ (Fin 3)` is equivalent to coordinatewise `ContinuousOn`.
-/
theorem continuousOn_iff_coord {X : Type*} [TopologicalSpace X]
    {f : X → EuclideanSpace ℝ (Fin 3)} {s : Set X} :
    ContinuousOn f s ↔ ∀ i : Fin 3, ContinuousOn (fun x ↦ f x i) s := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  exact ⟨fun hf i ↦ (coordCLM i).continuous.comp_continuousOn hf,
    fun hf ↦ e.symm.continuous.comp_continuousOn (continuousOn_pi.mpr hf)⟩
/-- Global `C^n` smoothness into `EuclideanSpace ℝ (Fin 3)` is equivalent to coordinatewise `C^n`
smoothness. -/
theorem contDiff_iff_coord {n : ℕ∞ω} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} :
    ContDiff ℝ n γ ↔ ∀ i : Fin 3, ContDiff ℝ n (fun t ↦ γ t i) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  exact ⟨fun hγ i ↦ (coordCLM i).contDiff.comp hγ,
    fun hγ ↦ e.symm.contDiff.comp (contDiff_pi.mpr hγ)⟩
/-- `C^n` smoothness of `t ↦ mkR3 (x t) (y t) (z t)` from coordinatewise smoothness. -/
theorem contDiff_mkR3 {n : ℕ∞ω} {x y z : ℝ → ℝ}
    (hx : ContDiff ℝ n x) (hy : ContDiff ℝ n y) (hz : ContDiff ℝ n z) :
    ContDiff ℝ n (fun t ↦ mkR3 (x t) (y t) (z t)) := by
  rw [contDiff_iff_coord]; intro i; fin_cases i <;> simpa
/-- `ContDiffOn` into `EuclideanSpace ℝ (Fin 3)` is equivalent to coordinatewise `ContDiffOn`. -/
theorem contDiffOn_iff_coord {n : ℕ∞ω} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} :
    ContDiffOn ℝ n γ s ↔ ∀ i : Fin 3, ContDiffOn ℝ n (fun t ↦ γ t i) s := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  exact ⟨fun hγ i ↦ (coordCLM i).contDiff.comp_contDiffOn hγ,
    fun hγ ↦ e.symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hγ)⟩
/-- `ContDiffOn` of `t ↦ mkR3 (x t) (y t) (z t)` from coordinatewise `ContDiffOn`. -/
theorem contDiffOn_mkR3 {n : ℕ∞ω} {x y z : ℝ → ℝ} {s : Set ℝ}
    (hx : ContDiffOn ℝ n x s) (hy : ContDiffOn ℝ n y s) (hz : ContDiffOn ℝ n z s) :
    ContDiffOn ℝ n (fun t ↦ mkR3 (x t) (y t) (z t)) s := by
  rw [contDiffOn_iff_coord]; intro i; fin_cases i <;> simpa

/-- Coordinatewise `HasDerivAt` from `HasDerivAt` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem hasDerivAt_coord {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (h : HasDerivAt γ v t) (i : Fin 3) : HasDerivAt (fun s ↦ γ s i) (v i) t :=
  (coordCLM i).hasFDerivAt.comp_hasDerivAt t h
/-- Assembling coordinatewise `HasDerivAt` into `HasDerivAt` of `mkR3`. -/
theorem hasDerivAt_mkR3 {x y z : ℝ → ℝ} {x' y' z' t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ mkR3 (x s) (y s) (z s)) (mkR3 x' y' z') t := by
  have hsum := ((hx.smul_const (mkR3 1 0 0)).add (hy.smul_const (mkR3 0 1 0))).add
    (hz.smul_const (mkR3 0 0 1))
  have hfun : (((fun s ↦ x s • mkR3 1 0 0) + fun s ↦ y s • mkR3 0 1 0) +
      fun s ↦ z s • mkR3 0 0 1) = fun s ↦ mkR3 (x s) (y s) (z s) := by
    funext s; apply r3_ext <;> simp
  have hval : x' • mkR3 1 0 0 + y' • mkR3 0 1 0 + z' • mkR3 0 0 1 = mkR3 x' y' z' := by
    apply r3_ext <;> simp
  rwa [hfun, hval] at hsum
/-- Coordinate evaluation commutes with `deriv` at differentiable points. -/
theorem deriv_coord {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (h : DifferentiableAt ℝ γ t) (i : Fin 3) : deriv (fun s ↦ γ s i) t = deriv γ t i :=
  (hasDerivAt_coord h.hasDerivAt i).deriv
/-- Coordinatewise `HasDerivWithinAt` from `HasDerivWithinAt` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem hasDerivWithinAt_coord {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt γ v s t) (i : Fin 3) :
    HasDerivWithinAt (fun u ↦ γ u i) (v i) s t :=
  (coordCLM i).hasFDerivAt.comp_hasDerivWithinAt t h
/-- Coordinate evaluation commutes with `derivWithin` on `Icc 0 1` at points where `γ` is
differentiable within `Icc 0 1`. -/
theorem derivWithin_coord_Icc {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : DifferentiableWithinAt ℝ γ (Icc 0 1) t) (i : Fin 3) :
    derivWithin (fun u ↦ γ u i) (Icc 0 1) t = derivWithin γ (Icc 0 1) t i :=
  (hasDerivWithinAt_coord h.hasDerivWithinAt i).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
/-- On the open interval `Ioo 0 1`, `derivWithin · (Icc 0 1)` coincides with `deriv`. -/
theorem derivWithin_Icc_eq_deriv_of_mem_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : derivWithin f (Icc 0 1) t = deriv f t :=
  derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)

/-! ### 2. Euclidean Curve Length and Variational Characterization of `‖p - q‖` -/

/-- The class $X(p, q)$ of continuously differentiable curves $\gamma : [0, 1] \to \mathbb{R}^3$
connecting $p$ at $t = 0$ to $q$ at $t = 1$. -/
def EuclideanConnectingSet (p q : EuclideanSpace ℝ (Fin 3)) :
    Set (ℝ → EuclideanSpace ℝ (Fin 3)) :=
  {γ | ContDiffOn ℝ 1 γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q}
/-- Definitional unfolding of `EuclideanConnectingSet`. -/
theorem euclideanConnectingSet_def (p q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanConnectingSet p q = {γ | ContDiffOn ℝ 1 γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q} := by rfl
/-- Membership characterization in `EuclideanConnectingSet p q`. -/
@[simp, grind =] theorem mem_euclideanConnectingSet_iff {p q : EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} :
    γ ∈ EuclideanConnectingSet p q ↔ ContDiffOn ℝ 1 γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q := by rfl

/-- The class $\tilde{X}(p, q)$ of continuous curves $\gamma : [0, 1] \to \mathbb{R}^3$ connecting
$p$ at $t = 0$ to $q$ at $t = 1$. -/
def ContinuousConnectingSet (p q : EuclideanSpace ℝ (Fin 3)) :
    Set (ℝ → EuclideanSpace ℝ (Fin 3)) :=
  {γ | ContinuousOn γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q}
/-- Definitional unfolding of `ContinuousConnectingSet`. -/
theorem continuousConnectingSet_def (p q : EuclideanSpace ℝ (Fin 3)) :
    ContinuousConnectingSet p q = {γ | ContinuousOn γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q} := by rfl
/-- Membership characterization in `ContinuousConnectingSet p q`. -/
@[simp, grind =] theorem mem_continuousConnectingSet_iff {p q : EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} :
    γ ∈ ContinuousConnectingSet p q ↔ ContinuousOn γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q := by rfl

/-- Euclidean length $\mathcal{L}(\gamma) = \int_0^1 |\dot{\gamma}(t)| \, dt$ of a curve on
$[0, 1]$. -/
def euclideanCurveLength (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ t in (0 : ℝ)..1, ‖derivWithin γ (Icc 0 1) t‖
/-- Definitional unfolding of `euclideanCurveLength`. -/
theorem euclideanCurveLength_def (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    euclideanCurveLength γ = ∫ t in (0 : ℝ)..1, ‖derivWithin γ (Icc 0 1) t‖ := by rfl
/-- Because `{0, 1}` has measure zero and `Icc 0 1` is a neighborhood of every `t ∈ Ioo 0 1`,
`euclideanCurveLength γ` coincides unconditionally with `∫ t in 0..1, ‖deriv γ t‖`. -/
theorem euclideanCurveLength_eq_integral_deriv (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    euclideanCurveLength γ = ∫ t in (0 : ℝ)..1, ‖deriv γ t‖ := by
  rw [euclideanCurveLength_def, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc,
    ← restrict_Ioo_eq_restrict_Icc]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
    rw [derivWithin_Icc_eq_deriv_of_mem_Ioo γ ht]
/-- Nonnegativity of `euclideanCurveLength γ`. -/
theorem euclideanCurveLength_nonneg (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ euclideanCurveLength γ :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _

/-- Straight-line parameterization `t ↦ (1 - t) • p + t • q` connecting `p` to `q` in `ℝ³`. -/
def euclideanLine (p q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 - t) • p + t • q
/-- Definitional unfolding of `euclideanLine`. -/
theorem euclideanLine_def (p q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    euclideanLine p q t = (1 - t) • p + t • q := by rfl
/-- `euclideanLine p q` starts at `p` at `t = 0`. -/
@[simp, grind =] theorem euclideanLine_zero (p q : EuclideanSpace ℝ (Fin 3)) :
    euclideanLine p q 0 = p := by simp [euclideanLine]
/-- `euclideanLine p q` arrives at `q` at `t = 1`. -/
@[simp, grind =] theorem euclideanLine_one (p q : EuclideanSpace ℝ (Fin 3)) :
    euclideanLine p q 1 = q := by simp [euclideanLine]
/-- `euclideanLine p q` is smooth (`C^n` for every `n : ℕ∞ω`). -/
theorem contDiff_euclideanLine {n : ℕ∞ω} (p q : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ n (euclideanLine p q) := by unfold euclideanLine; fun_prop
/-- `euclideanLine p q` belongs to `EuclideanConnectingSet p q`. -/
theorem euclideanLine_mem_euclideanConnectingSet (p q : EuclideanSpace ℝ (Fin 3)) :
    euclideanLine p q ∈ EuclideanConnectingSet p q :=
  ⟨(contDiff_euclideanLine p q).contDiffOn, euclideanLine_zero p q, euclideanLine_one p q⟩
/-- `euclideanLine p q` belongs to `ContinuousConnectingSet p q`. -/
theorem euclideanLine_mem_continuousConnectingSet (p q : EuclideanSpace ℝ (Fin 3)) :
    euclideanLine p q ∈ ContinuousConnectingSet p q :=
  ⟨(contDiff_euclideanLine (n := 0) p q).continuous.continuousOn,
    euclideanLine_zero p q, euclideanLine_one p q⟩

/-- The Euclidean curve length of the straight segment `euclideanLine p q` is `‖p - q‖`. -/
@[simp] theorem euclideanCurveLength_euclideanLine (p q : EuclideanSpace ℝ (Fin 3)) :
    euclideanCurveLength (euclideanLine p q) = ‖p - q‖ := by
  have hd : ∀ t : ℝ, deriv (euclideanLine p q) t = q - p := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • p) (-p) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const p
    have h2 : HasDerivAt (fun s : ℝ ↦ s • q) q t := by
      simpa using (hasDerivAt_id t).smul_const q
    exact ((h1.add h2).congr_deriv (sub_eq_neg_add q p).symm).deriv
  rw [euclideanCurveLength_eq_integral_deriv]; simp_rw [hd, norm_sub_rev]; simp

/-- Fundamental-theorem-of-calculus lower bound `‖p - q‖ ≤ euclideanCurveLength γ` for every
`C¹` curve `γ ∈ EuclideanConnectingSet p q`. -/
theorem norm_sub_le_euclideanCurveLength {p q : EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : γ ∈ EuclideanConnectingSet p q) :
    ‖p - q‖ ≤ euclideanCurveLength γ := by
  rcases hγ with ⟨hc1, h0, h1⟩
  have hcont_d : ContinuousOn (derivWithin γ (Icc 0 1)) (Icc 0 1) :=
    hc1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hdiff_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (derivWithin γ (Icc 0 1) t) t := fun t ht ↦ by
    rw [derivWithin_Icc_eq_deriv_of_mem_Ioo γ ht]
    exact ((hc1.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc1.continuousOn
    hdiff_Ioo ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (hcont_d.integrableOn_compact isCompact_Icc))
  rw [h0, h1] at hftc
  rw [norm_sub_rev p q, ← hftc, euclideanCurveLength_def]
  exact intervalIntegral.norm_integral_le_integral_norm zero_le_one

/-- Variational characterization of the Euclidean norm distance as the infimum of Euclidean curve
lengths over $X(p, q)$: $|p - q|_{\mathbb{R}^3} = \inf_{\gamma \in X(p, q)} \mathcal{L}(\gamma)$. -/
theorem norm_sub_eq_sInf_euclideanCurveLength (p q : EuclideanSpace ℝ (Fin 3)) :
    ‖p - q‖ = sInf (euclideanCurveLength '' EuclideanConnectingSet p q) := by
  apply le_antisymm
  · refine le_csInf ⟨euclideanCurveLength (euclideanLine p q), euclideanLine p q,
      euclideanLine_mem_euclideanConnectingSet p q, rfl⟩ ?_
    rintro _ ⟨γ, hγ, rfl⟩; exact norm_sub_le_euclideanCurveLength hγ
  · rw [← euclideanCurveLength_euclideanLine p q]
    exact csInf_le ⟨0, by rintro _ ⟨γ, _, rfl⟩; exact euclideanCurveLength_nonneg γ⟩
      ⟨euclideanLine p q, euclideanLine_mem_euclideanConnectingSet p q, rfl⟩
/-- Distance form of `norm_sub_eq_sInf_euclideanCurveLength`:
`dist p q = sInf (euclideanCurveLength '' EuclideanConnectingSet p q)`. -/
theorem dist_eq_sInf_euclideanCurveLength (p q : EuclideanSpace ℝ (Fin 3)) :
    dist p q = sInf (euclideanCurveLength '' EuclideanConnectingSet p q) := by
  rw [dist_eq_norm, norm_sub_eq_sInf_euclideanCurveLength]

/-! ### 3. Horizontal Distribution `H_p ℍ₁` and Horizontal Curves -/

/-- First left-invariant horizontal basis vector $(1, 0, 2 p^2)^\top$ at $p \in \mathbb{R}^3$. -/
def horizVec1 (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := mkR3 1 0 (2 * p 1)
/-- Second left-invariant horizontal basis vector $(0, 1, -2 p^1)^\top$ at $p \in \mathbb{R}^3$. -/
def horizVec2 (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := mkR3 0 1 (-2 * p 0)
/-- Definitional unfolding of `horizVec1`. -/
theorem horizVec1_def (p : EuclideanSpace ℝ (Fin 3)) : horizVec1 p = mkR3 1 0 (2 * p 1) := by rfl
/-- Definitional unfolding of `horizVec2`. -/
theorem horizVec2_def (p : EuclideanSpace ℝ (Fin 3)) : horizVec2 p = mkR3 0 1 (-2 * p 0) := by rfl
/-- First coordinate of `horizVec1 p`. -/
@[simp, grind =] theorem horizVec1_apply_zero (p : EuclideanSpace ℝ (Fin 3)) :
    horizVec1 p 0 = 1 := by rfl
/-- Second coordinate of `horizVec1 p`. -/
@[simp, grind =] theorem horizVec1_apply_one (p : EuclideanSpace ℝ (Fin 3)) :
    horizVec1 p 1 = 0 := by rfl
/-- Third coordinate of `horizVec1 p`. -/
@[simp, grind =] theorem horizVec1_apply_two (p : EuclideanSpace ℝ (Fin 3)) :
    horizVec1 p 2 = 2 * p 1 := by rfl
/-- First coordinate of `horizVec2 p`. -/
@[simp, grind =] theorem horizVec2_apply_zero (p : EuclideanSpace ℝ (Fin 3)) :
    horizVec2 p 0 = 0 := by rfl
/-- Second coordinate of `horizVec2 p`. -/
@[simp, grind =] theorem horizVec2_apply_one (p : EuclideanSpace ℝ (Fin 3)) :
    horizVec2 p 1 = 1 := by rfl
/-- Third coordinate of `horizVec2 p`. -/
@[simp, grind =] theorem horizVec2_apply_two (p : EuclideanSpace ℝ (Fin 3)) :
    horizVec2 p 2 = -2 * p 0 := by rfl

/-- The two-dimensional horizontal subspace $H_p \mathbb{H}_1 = \mathrm{span}\{X_1(p), X_2(p)\}$
at $p \in \mathbb{R}^3$. -/
def horizontalSpace (p : EuclideanSpace ℝ (Fin 3)) : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℝ {horizVec1 p, horizVec2 p}
/-- Definitional unfolding of `horizontalSpace`. -/
theorem horizontalSpace_def (p : EuclideanSpace ℝ (Fin 3)) :
    horizontalSpace p = Submodule.span ℝ {horizVec1 p, horizVec2 p} := by rfl
/-- `horizVec1 p` lies in `horizontalSpace p`. -/
theorem horizVec1_mem_horizontalSpace (p : EuclideanSpace ℝ (Fin 3)) :
    horizVec1 p ∈ horizontalSpace p := Submodule.subset_span (by simp)
/-- `horizVec2 p` lies in `horizontalSpace p`. -/
theorem horizVec2_mem_horizontalSpace (p : EuclideanSpace ℝ (Fin 3)) :
    horizVec2 p ∈ horizontalSpace p := Submodule.subset_span (by simp)
/-- Linear combination characterization of membership in `horizontalSpace p`. -/
theorem mem_horizontalSpace_iff_exists (p v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ horizontalSpace p ↔ ∃ c₁ c₂ : ℝ, v = c₁ • horizVec1 p + c₂ • horizVec2 p := by
  rw [horizontalSpace_def, Submodule.mem_span_pair]
  exact ⟨fun ⟨c₁, c₂, h⟩ ↦ ⟨c₁, c₂, h.symm⟩, fun ⟨c₁, c₂, h⟩ ↦ ⟨c₁, c₂, h.symm⟩⟩
/-- Every horizontal vector `v ∈ horizontalSpace p` expands uniquely as
`v = v 0 • horizVec1 p + v 1 • horizVec2 p`. -/
theorem eq_smul_horizVec_of_mem_horizontalSpace {p v : EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ horizontalSpace p) : v = v 0 • horizVec1 p + v 1 • horizVec2 p := by
  obtain ⟨c₁, c₂, rfl⟩ := (mem_horizontalSpace_iff_exists p v).mp hv; congr 1 <;> simp

/-- Contact-form coordinate characterization of `horizontalSpace p`:
`v ∈ horizontalSpace p ↔ v 2 = -2 * (p 0 * v 1 - p 1 * v 0)`. -/
@[simp, grind =] theorem mem_horizontalSpace_iff (p v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ horizontalSpace p ↔ v 2 = -2 * (p 0 * v 1 - p 1 * v 0) := by
  rw [mem_horizontalSpace_iff_exists]
  constructor
  · rintro ⟨c₁, c₂, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, horizVec1_apply_zero,
      horizVec1_apply_one, horizVec1_apply_two, horizVec2_apply_zero, horizVec2_apply_one,
      horizVec2_apply_two]; ring
  · intro hv2
    refine ⟨v 0, v 1, r3_ext (by simp) (by simp) ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, horizVec1_apply_two,
      horizVec2_apply_two, hv2]; ring

/-- The spanning frame `![horizVec1 p, horizVec2 p]` of `horizontalSpace p` is linearly
independent over `ℝ`. -/
theorem linearIndependent_horizVec (p : EuclideanSpace ℝ (Fin 3)) :
    LinearIndependent ℝ ![horizVec1 p, horizVec2 p] := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have h0 := congrArg (· 0) hg; have h1 := congrArg (· 1) hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply,
    PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, horizVec1_apply_zero, horizVec1_apply_one,
    horizVec2_apply_zero, horizVec2_apply_one, mul_one, mul_zero, add_zero, zero_add] at h0 h1
  fin_cases i
  · exact h0
  · exact h1
/-- `horizontalSpace p` has dimension `2` at every point `p ∈ ℝ³`. -/
@[simp] theorem finrank_horizontalSpace (p : EuclideanSpace ℝ (Fin 3)) :
    Module.finrank ℝ (horizontalSpace p) = 2 := by
  have hrange : range ![horizVec1 p, horizVec2 p] = {horizVec1 p, horizVec2 p} := by
    ext v; simp [or_comm]
  rw [horizontalSpace_def, ← hrange, finrank_span_eq_card (linearIndependent_horizVec p),
    Fintype.card_fin]

/-- Horizontality condition $\dot{\gamma}^3(t) = -2(\gamma^1(t)\dot{\gamma}^2(t) -
\gamma^2(t)\dot{\gamma}^1(t))$ for all $t \in (0, 1)$. -/
def IsHorizontalOnIoo (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1,
    deriv (fun s ↦ γ s 2) t =
      -2 * (γ t 0 * deriv (fun s ↦ γ s 1) t - γ t 1 * deriv (fun s ↦ γ s 0) t)
/-- Definitional unfolding of `IsHorizontalOnIoo`. -/
theorem isHorizontalOnIoo_def (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsHorizontalOnIoo γ =
      ∀ t ∈ Ioo (0 : ℝ) 1,
        deriv (fun s ↦ γ s 2) t =
          -2 * (γ t 0 * deriv (fun s ↦ γ s 1) t - γ t 1 * deriv (fun s ↦ γ s 0) t) := by rfl
/-- Pointwise equivalence for `IsHorizontalOnIoo`. -/
@[grind =] theorem isHorizontalOnIoo_iff {γ : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsHorizontalOnIoo γ ↔
      ∀ t ∈ Ioo (0 : ℝ) 1,
        deriv (fun s ↦ γ s 2) t =
          -2 * (γ t 0 * deriv (fun s ↦ γ s 1) t - γ t 1 * deriv (fun s ↦ γ s 0) t) := by rfl
/-- Every constant curve satisfies `IsHorizontalOnIoo`. -/
@[simp] theorem isHorizontalOnIoo_const (p : EuclideanSpace ℝ (Fin 3)) :
    IsHorizontalOnIoo (fun _ ↦ p) := fun _ _ ↦ by simp
/-- For a curve `γ` differentiable on `Ioo 0 1`, `IsHorizontalOnIoo γ` is equivalent to
`deriv γ t ∈ horizontalSpace (γ t)` for every `t ∈ Ioo 0 1`. -/
theorem isHorizontalOnIoo_iff_deriv_mem_horizontalSpace {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : DifferentiableOn ℝ γ (Ioo 0 1)) :
    IsHorizontalOnIoo γ ↔ ∀ t ∈ Ioo (0 : ℝ) 1, deriv γ t ∈ horizontalSpace (γ t) := by
  refine forall₂_congr fun t ht ↦ ?_
  have hd : DifferentiableAt ℝ γ t := hγ.differentiableAt (isOpen_Ioo.mem_nhds ht)
  rw [mem_horizontalSpace_iff, deriv_coord hd 0, deriv_coord hd 1, deriv_coord hd 2]

/-- By density of `(0, 1)` in `[0, 1]` and continuity of `derivWithin · (Icc 0 1)`, every `C¹`
curve on `[0, 1]` satisfying `IsHorizontalOnIoo` satisfies the horizontal equation with
`derivWithin · (Icc 0 1)` at all points of `[0, 1]`, including `0` and `1`. -/
theorem derivWithin_horizontal_of_contDiffOn {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) (hhor : IsHorizontalOnIoo γ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun s ↦ γ s 2) (Icc 0 1) t =
      -2 * (γ t 0 * derivWithin (fun s ↦ γ s 1) (Icc 0 1) t -
        γ t 1 * derivWithin (fun s ↦ γ s 0) (Icc 0 1) t) := by
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hc (i : Fin 3) : ContDiffOn ℝ 1 (fun s ↦ γ s i) (Icc 0 1) :=
    (contDiffOn_iff_coord.mp hγ) i
  have hd (i : Fin 3) : ContinuousOn (derivWithin (fun s ↦ γ s i) (Icc 0 1)) (Icc 0 1) :=
    (hc i).continuousOn_derivWithin hu le_rfl
  let L : ℝ → ℝ := derivWithin (fun s ↦ γ s 2) (Icc 0 1)
  let R : ℝ → ℝ := fun s ↦
    -2 * (γ s 0 * derivWithin (fun u ↦ γ u 1) (Icc 0 1) s -
      γ s 1 * derivWithin (fun u ↦ γ u 0) (Icc 0 1) s)
  have hR : ContinuousOn R (Icc 0 1) := continuousOn_const.mul
    (((hc 0).continuousOn.mul (hd 1)).sub (((hc 1).continuousOn).mul (hd 0)))
  have hIoo : EqOn L R (Ioo 0 1) := fun s hs ↦ by
    dsimp only [L, R]
    rw [derivWithin_Icc_eq_deriv_of_mem_Ioo _ hs, derivWithin_Icc_eq_deriv_of_mem_Ioo _ hs,
      derivWithin_Icc_eq_deriv_of_mem_Ioo _ hs]
    exact hhor s hs
  exact hIoo.of_subset_closure (hd 2) hR Ioo_subset_Icc_self
    (closure_Ioo (zero_ne_one' ℝ)).symm.subset ht

/-- For a globally `C¹` curve `γ` satisfying `IsHorizontalOnIoo γ`, the horizontal ODE holds with
`deriv` on all of `Icc 0 1`. -/
theorem deriv_horizontal_of_contDiff {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ 1 γ) (hhor : IsHorizontalOnIoo γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (fun s ↦ γ s 2) t =
      -2 * (γ t 0 * deriv (fun s ↦ γ s 1) t - γ t 1 * deriv (fun s ↦ γ s 0) t) := by
  have hd (i : Fin 3) : derivWithin (fun s ↦ γ s i) (Icc 0 1) t = deriv (fun s ↦ γ s i) t :=
    (((contDiff_iff_coord.mp hγ i).differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt
      ).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have h := derivWithin_horizontal_of_contDiffOn hγ.contDiffOn hhor ht
  rwa [hd 2, hd 1, hd 0] at h

/-- Second-derivative horizontality identity on `[0, 1]`: for `ContDiffOn ℝ 2 γ (Icc 0 1)` with
`IsHorizontalOnIoo γ`, differentiating the horizontal relation cancels the mixed velocity product
and gives $\ddot{\gamma}^3 = -2(\gamma^1 \ddot{\gamma}^2 - \gamma^2 \ddot{\gamma}^1)$ on `[0, 1]`.
-/
theorem second_derivWithin_horizontal_of_contDiffOn {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 2 γ (Icc 0 1)) (hhor : IsHorizontalOnIoo γ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (derivWithin (fun s ↦ γ s 2) (Icc 0 1)) (Icc 0 1) t =
      -2 * (γ t 0 * derivWithin (derivWithin (fun s ↦ γ s 1) (Icc 0 1)) (Icc 0 1) t -
        γ t 1 * derivWithin (derivWithin (fun s ↦ γ s 0) (Icc 0 1)) (Icc 0 1) t) := by
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hu_t : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := hu t ht
  have hc2 (i : Fin 3) : ContDiffOn ℝ 2 (fun s ↦ γ s i) (Icc 0 1) :=
    (contDiffOn_iff_coord.mp hγ) i
  have hc1 : ContDiffOn ℝ 1 γ (Icc 0 1) := hγ.of_le one_le_two
  let g : Fin 3 → ℝ → ℝ := fun i s ↦ γ s i
  let dg : Fin 3 → ℝ → ℝ := fun i ↦ derivWithin (g i) (Icc 0 1)
  have hdg_c1 (i : Fin 3) : ContDiffOn ℝ 1 (dg i) (Icc 0 1) :=
    (hc2 i).derivWithin hu (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hg_hd (i : Fin 3) : HasDerivWithinAt (g i) (dg i t) (Icc 0 1) t :=
    ((hc2 i).differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have hdg_hd (i : Fin 3) :
      HasDerivWithinAt (dg i) (derivWithin (dg i) (Icc 0 1) t) (Icc 0 1) t :=
    ((hdg_c1 i).differentiableOn one_ne_zero t ht).hasDerivWithinAt
  let F : ℝ → ℝ := fun s ↦ dg 2 s + 2 * (g 0 s * dg 1 s - g 1 s * dg 0 s)
  have hF_zero : EqOn F (fun _ ↦ 0) (Icc 0 1) := fun s hs ↦ by
    dsimp only [F, g, dg]; linarith [derivWithin_horizontal_of_contDiffOn hc1 hhor hs]
  have hF_deriv : HasDerivWithinAt F
      (derivWithin (dg 2) (Icc 0 1) t +
        2 * ((dg 0 t * dg 1 t + g 0 t * derivWithin (dg 1) (Icc 0 1) t) -
          (dg 1 t * dg 0 t + g 1 t * derivWithin (dg 0) (Icc 0 1) t))) (Icc 0 1) t :=
    (hdg_hd 2).add ((((hg_hd 0).mul (hdg_hd 1)).sub ((hg_hd 1).mul (hdg_hd 0))).const_mul 2)
  have hF_deriv0 : HasDerivWithinAt F 0 (Icc 0 1) t :=
    (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℝ)).congr hF_zero (hF_zero ht)
  have heq : derivWithin (dg 2) (Icc 0 1) t +
      2 * ((dg 0 t * dg 1 t + g 0 t * derivWithin (dg 1) (Icc 0 1) t) -
        (dg 1 t * dg 0 t + g 1 t * derivWithin (dg 0) (Icc 0 1) t)) = 0 := by
    rw [← hF_deriv.derivWithin hu_t, hF_deriv0.derivWithin hu_t]
  dsimp only [g, dg] at heq; linarith

/-! ### 4. Explicit Smooth Polynomial Horizontal Connectivity -/

/-- Explicit degree-five polynomial horizontal curve connecting any `p : ℝ³` at `t = 0` to any
`q : ℝ³` at `t = 1`. -/
def horizontalPolyCurve (p q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let dx : ℝ := q 0 - p 0
  let dy : ℝ := q 1 - p 1
  let A : ℝ := -15 * ((q 2 - p 2) / 2 + p 0 * dy - p 1 * dx - dx / 3)
  mkR3
    (p 0 + dx * t + A * (t - 3 * t ^ 2 + 2 * t ^ 3))
    (p 1 + dy * t + (t - t ^ 2))
    (p 2 - 2 * ((p 0 * dy - p 1 * dx) * t + p 0 * (t - t ^ 2) - dx * t ^ 3 / 3 +
      A * (-p 1 * (t - 3 * t ^ 2 + 2 * t ^ 3) + dy * (t ^ 3 - t ^ 4) +
        (2 / 3 * t ^ 3 - t ^ 4 + 2 / 5 * t ^ 5))))
/-- `horizontalPolyCurve p q` starts at `p` at `t = 0`. -/
@[simp, grind =] theorem horizontalPolyCurve_zero (p q : EuclideanSpace ℝ (Fin 3)) :
    horizontalPolyCurve p q 0 = p := by apply r3_ext <;> simp [horizontalPolyCurve]
/-- `horizontalPolyCurve p q` arrives at `q` at `t = 1`. -/
@[simp, grind =] theorem horizontalPolyCurve_one (p q : EuclideanSpace ℝ (Fin 3)) :
    horizontalPolyCurve p q 1 = q := by
  apply r3_ext <;>
    simp only [horizontalPolyCurve, mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two] <;> ring
/-- `horizontalPolyCurve p q` is `C^n` smooth for every `n : ℕ∞ω`. -/
theorem contDiff_horizontalPolyCurve {n : ℕ∞ω} (p q : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ n (horizontalPolyCurve p q) := by apply contDiff_mkR3 <;> fun_prop

/-- `horizontalPolyCurve p q` satisfies the horizontal ODE at every `t ∈ ℝ`. -/
theorem horizontal_deriv_horizontalPolyCurve (p q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    deriv (fun s ↦ horizontalPolyCurve p q s 2) t =
      -2 * (horizontalPolyCurve p q t 0 * deriv (fun s ↦ horizontalPolyCurve p q s 1) t -
        horizontalPolyCurve p q t 1 * deriv (fun s ↦ horizontalPolyCurve p q s 0) t) := by
  let dx : ℝ := q 0 - p 0
  let dy : ℝ := q 1 - p 1
  let A : ℝ := -15 * ((q 2 - p 2) / 2 + p 0 * dy - p 1 * dx - dx / 3)
  have hs2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have hs3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
  have hs4 : HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
  have hs5 : HasDerivAt (fun s : ℝ ↦ s ^ 5) (5 * t ^ 4) t := by simpa using hasDerivAt_pow 5 t
  have hx : HasDerivAt (fun s : ℝ ↦ p 0 + dx * s + A * (s - 3 * s ^ 2 + 2 * s ^ 3))
      (dx + A * (1 - 6 * t + 6 * t ^ 2)) t :=
    ((((hasDerivAt_id t).const_mul dx).const_add (p 0)).add
      ((((hasDerivAt_id t).sub (hs2.const_mul 3)).add (hs3.const_mul 2)).const_mul A)).congr_deriv
      (by ring)
  have hy : HasDerivAt (fun s : ℝ ↦ p 1 + dy * s + (s - s ^ 2)) (dy + (1 - 2 * t)) t :=
    ((((hasDerivAt_id t).const_mul dy).const_add (p 1)).add
      ((hasDerivAt_id t).sub hs2)).congr_deriv (by ring)
  have ha : HasDerivAt (fun s : ℝ ↦ (p 0 * dy - p 1 * dx) * s + p 0 * (s - s ^ 2) -
      dx * s ^ 3 / 3) ((p 0 * dy - p 1 * dx) + p 0 * (1 - 2 * t) - dx * t ^ 2) t :=
    ((((hasDerivAt_id t).const_mul (p 0 * dy - p 1 * dx)).add
      (((hasDerivAt_id t).sub hs2).const_mul (p 0))).sub
      ((hs3.const_mul dx).div_const 3)).congr_deriv (by ring)
  have hb : HasDerivAt (fun s : ℝ ↦ -p 1 * (s - 3 * s ^ 2 + 2 * s ^ 3) + dy * (s ^ 3 - s ^ 4) +
      (2 / 3 * s ^ 3 - s ^ 4 + 2 / 5 * s ^ 5))
      (-p 1 * (1 - 6 * t + 6 * t ^ 2) + dy * (3 * t ^ 2 - 4 * t ^ 3) +
        (2 * t ^ 2 - 4 * t ^ 3 + 2 * t ^ 4)) t :=
    ((((((hasDerivAt_id t).sub (hs2.const_mul 3)).add (hs3.const_mul 2)).const_mul (-p 1)).add
      ((hs3.sub hs4).const_mul dy)).add
      (((hs3.const_mul (2 / 3)).sub hs4).add (hs5.const_mul (2 / 5)))).congr_deriv (by ring)
  have hz : HasDerivAt (fun s : ℝ ↦
      p 2 - 2 * ((p 0 * dy - p 1 * dx) * s + p 0 * (s - s ^ 2) - dx * s ^ 3 / 3 +
        A * (-p 1 * (s - 3 * s ^ 2 + 2 * s ^ 3) + dy * (s ^ 3 - s ^ 4) +
          (2 / 3 * s ^ 3 - s ^ 4 + 2 / 5 * s ^ 5))))
      (-2 * ((p 0 * dy - p 1 * dx) + p 0 * (1 - 2 * t) - dx * t ^ 2 +
        A * (-p 1 * (1 - 6 * t + 6 * t ^ 2) + dy * (3 * t ^ 2 - 4 * t ^ 3) +
          (2 * t ^ 2 - 4 * t ^ 3 + 2 * t ^ 4)))) t :=
    ((hasDerivAt_const t (p 2)).sub ((ha.add (hb.const_mul A)).const_mul 2)).congr_deriv (by ring)
  simp only [horizontalPolyCurve, mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two]
  rw [hx.deriv, hy.deriv, hz.deriv]; ring
/-- `horizontalPolyCurve p q` is horizontal on `(0, 1)`. -/
theorem isHorizontalOnIoo_horizontalPolyCurve (p q : EuclideanSpace ℝ (Fin 3)) :
    IsHorizontalOnIoo (horizontalPolyCurve p q) :=
  fun t _ ↦ horizontal_deriv_horizontalPolyCurve p q t
/-- Between any two points `p, q ∈ ℝ³`, there exists a globally `C^∞` horizontal curve `γ` with
`γ 0 = p` and `γ 1 = q`. -/
theorem exists_contDiff_horizontal_connecting (p q : EuclideanSpace ℝ (Fin 3)) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ γ ∧ γ 0 = p ∧ γ 1 = q ∧ IsHorizontalOnIoo γ :=
  ⟨horizontalPolyCurve p q, contDiff_horizontalPolyCurve p q, horizontalPolyCurve_zero p q,
    horizontalPolyCurve_one p q, isHorizontalOnIoo_horizontalPolyCurve p q⟩

/-! ### 5. Carnot–Carathéodory Length `L_cc`, Distance `d_cc`, and Bridge to `Heisenberg.ccDist` -/

/-- Instantaneous horizontal speed $\sqrt{|\dot{\gamma}^1(t)|^2 + |\dot{\gamma}^2(t)|^2}$ on
`Icc 0 1`, defined using `derivWithin · (Icc 0 1)` so it is well-defined up to the boundary. -/
def ccSpeed (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  √((derivWithin (fun s ↦ γ s 0) (Icc 0 1) t) ^ 2 +
    (derivWithin (fun s ↦ γ s 1) (Icc 0 1) t) ^ 2)
/-- Definitional unfolding of `ccSpeed`. -/
theorem ccSpeed_def (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ccSpeed γ t =
      √((derivWithin (fun s ↦ γ s 0) (Icc 0 1) t) ^ 2 +
        (derivWithin (fun s ↦ γ s 1) (Icc 0 1) t) ^ 2) := by rfl
/-- Nonnegativity of `ccSpeed γ t`. -/
theorem ccSpeed_nonneg (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : 0 ≤ ccSpeed γ t :=
  Real.sqrt_nonneg _
/-- On `(0, 1)`, `ccSpeed γ t` coincides with `√(deriv γ₀ t ^ 2 + deriv γ₁ t ^ 2)`. -/
theorem ccSpeed_eq_of_mem_Ioo (γ : ℝ → EuclideanSpace ℝ (Fin 3)) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ccSpeed γ t = √((deriv (fun s ↦ γ s 0) t) ^ 2 + (deriv (fun s ↦ γ s 1) t) ^ 2) := by
  rw [ccSpeed_def, derivWithin_Icc_eq_deriv_of_mem_Ioo _ ht,
    derivWithin_Icc_eq_deriv_of_mem_Ioo _ ht]
/-- For a globally `C¹` curve `γ`, `ccSpeed γ t = √(deriv γ₀ t ^ 2 + deriv γ₁ t ^ 2)` on `[0, 1]`.
-/
theorem ccSpeed_eq_of_contDiff {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ 1 γ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ccSpeed γ t = √((deriv (fun s ↦ γ s 0) t) ^ 2 + (deriv (fun s ↦ γ s 1) t) ^ 2) := by
  have hd (i : Fin 3) : derivWithin (fun s ↦ γ s i) (Icc 0 1) t = deriv (fun s ↦ γ s i) t :=
    (((contDiff_iff_coord.mp hγ i).differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt
      ).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  rw [ccSpeed_def, hd 0, hd 1]
/-- For any `C¹` curve `γ` on `[0, 1]`, `ccSpeed γ` is continuous on `[0, 1]`. -/
theorem continuousOn_ccSpeed_of_contDiffOn {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) : ContinuousOn (ccSpeed γ) (Icc 0 1) := by
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hd0 := ((contDiffOn_iff_coord.mp hγ) 0).continuousOn_derivWithin hu le_rfl
  have hd1 := ((contDiffOn_iff_coord.mp hγ) 1).continuousOn_derivWithin hu le_rfl
  exact Real.continuous_sqrt.comp_continuousOn ((hd0.pow 2).add (hd1.pow 2))

/-- Real-valued Carnot–Carathéodory curve length
$\mathcal{L}_{cc}(\gamma) = \int_0^1 \sqrt{|\dot{\gamma}^1(t)|^2 + |\dot{\gamma}^2(t)|^2}\,dt$. -/
def ccLength (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ t in (0 : ℝ)..1, √((deriv (fun s ↦ γ s 0) t) ^ 2 + (deriv (fun s ↦ γ s 1) t) ^ 2)
/-- Definitional unfolding of `ccLength`. -/
theorem ccLength_def (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    ccLength γ =
      ∫ t in (0 : ℝ)..1, √((deriv (fun s ↦ γ s 0) t) ^ 2 + (deriv (fun s ↦ γ s 1) t) ^ 2) := by
  rfl
/-- Nonnegativity of `ccLength γ`. -/
theorem ccLength_nonneg (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : 0 ≤ ccLength γ :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.sqrt_nonneg _
/-- `ccLength γ` equals the interval integral of `ccSpeed γ` over `0..1`. -/
theorem ccLength_eq_integral_ccSpeed (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    ccLength γ = ∫ t in (0 : ℝ)..1, ccSpeed γ t := by
  rw [ccLength_def, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc,
    ← restrict_Ioo_eq_restrict_Icc]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ (ccSpeed_eq_of_mem_Ioo γ ht).symm

/-- Extended Carnot–Carathéodory curve length $\mathcal{L}_{cc}(\gamma) \in [0, \infty]$. -/
def ccELength (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞ :=
  ∫⁻ t in Icc (0 : ℝ) 1,
    ENNReal.ofReal √((deriv (fun s ↦ γ s 0) t) ^ 2 + (deriv (fun s ↦ γ s 1) t) ^ 2)
/-- Definitional unfolding of `ccELength`. -/
theorem ccELength_def (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    ccELength γ =
      ∫⁻ t in Icc (0 : ℝ) 1,
        ENNReal.ofReal √((deriv (fun s ↦ γ s 0) t) ^ 2 + (deriv (fun s ↦ γ s 1) t) ^ 2) := by
  rfl
/-- `ccELength γ` coincides with the Lebesgue integral of `ENNReal.ofReal (ccSpeed γ t)` on
`Icc 0 1`. -/
theorem ccELength_eq_lintegral_ccSpeed (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    ccELength γ = ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (ccSpeed γ t) := by
  rw [ccELength_def, ← restrict_Ioo_eq_restrict_Icc]
  exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [ccSpeed_eq_of_mem_Ioo γ ht]
/-- For every `C¹` curve `γ` on `[0, 1]`, `ccELength γ = ENNReal.ofReal (ccLength γ)`. -/
theorem ccELength_eq_ofReal_ccLength {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) : ccELength γ = ENNReal.ofReal (ccLength γ) := by
  have hcont : ContinuousOn (ccSpeed γ) (Icc 0 1) := continuousOn_ccSpeed_of_contDiffOn hγ
  rw [ccELength_eq_lintegral_ccSpeed, ccLength_eq_integral_ccSpeed,
    intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc,
    ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_compact isCompact_Icc)
      (Eventually.of_forall fun t ↦ ccSpeed_nonneg γ t)]
/-- Every `C¹` curve `γ` on `[0, 1]` has finite extended Carnot–Carathéodory length. -/
theorem ccELength_lt_top {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) : ccELength γ < ⊤ := by
  rw [ccELength_eq_ofReal_ccLength hγ]; exact ENNReal.ofReal_lt_top
/-- Extracting the real value of `ccELength γ` for a `C¹` curve yields `ccLength γ`. -/
@[simp] theorem toReal_ccELength {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) : (ccELength γ).toReal = ccLength γ := by
  rw [ccELength_eq_ofReal_ccLength hγ, ENNReal.toReal_ofReal (ccLength_nonneg γ)]

/-- The admissible horizontal curve set $Y(p, q)$ of continuously differentiable curves on $[0, 1]$
joining $p$ to $q$ and satisfying the horizontal ODE on $(0, 1)$. -/
def AdmissibleHorizontalSet (p q : EuclideanSpace ℝ (Fin 3)) :
    Set (ℝ → EuclideanSpace ℝ (Fin 3)) :=
  {γ | ContDiffOn ℝ 1 γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧ IsHorizontalOnIoo γ}
/-- Definitional unfolding of `AdmissibleHorizontalSet`. -/
theorem admissibleHorizontalSet_def (p q : EuclideanSpace ℝ (Fin 3)) :
    AdmissibleHorizontalSet p q =
      {γ | ContDiffOn ℝ 1 γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧ IsHorizontalOnIoo γ} := by rfl
/-- Membership characterization in `AdmissibleHorizontalSet p q`. -/
@[simp, grind =] theorem mem_admissibleHorizontalSet_iff {p q : EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} :
    γ ∈ AdmissibleHorizontalSet p q ↔
      ContDiffOn ℝ 1 γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧ IsHorizontalOnIoo γ := by rfl
/-- `horizontalPolyCurve p q` belongs to `AdmissibleHorizontalSet p q`. -/
theorem horizontalPolyCurve_mem_admissibleHorizontalSet (p q : EuclideanSpace ℝ (Fin 3)) :
    horizontalPolyCurve p q ∈ AdmissibleHorizontalSet p q :=
  ⟨(contDiff_horizontalPolyCurve p q).contDiffOn, horizontalPolyCurve_zero p q,
    horizontalPolyCurve_one p q, isHorizontalOnIoo_horizontalPolyCurve p q⟩
/-- `AdmissibleHorizontalSet p q` is nonempty for all `p, q ∈ ℝ³`. -/
theorem admissibleHorizontalSet_nonempty (p q : EuclideanSpace ℝ (Fin 3)) :
    (AdmissibleHorizontalSet p q).Nonempty :=
  ⟨horizontalPolyCurve p q, horizontalPolyCurve_mem_admissibleHorizontalSet p q⟩

/-- The Carnot–Carathéodory distance
$d_{cc}(p, q) = \inf_{\gamma \in Y(p, q)} \mathcal{L}_{cc}(\gamma)$ between $p, q \in \mathbb{R}^3$.
-/
def ccDistPaper (p q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sInf (ccLength '' AdmissibleHorizontalSet p q)
/-- Definitional unfolding of `ccDistPaper`. -/
theorem ccDistPaper_def (p q : EuclideanSpace ℝ (Fin 3)) :
    ccDistPaper p q = sInf (ccLength '' AdmissibleHorizontalSet p q) := by rfl
/-- Every admissible horizontal curve from `p` to `q` bounds `ccDistPaper p q` from above. -/
theorem ccDistPaper_le_ccLength {p q : EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : γ ∈ AdmissibleHorizontalSet p q) :
    ccDistPaper p q ≤ ccLength γ :=
  csInf_le ⟨0, by rintro _ ⟨η, _, rfl⟩; exact ccLength_nonneg η⟩ ⟨γ, hγ, rfl⟩

/-- Coordinate diffeomorphism `(p₀, p₁, p₂) ↦ (p₀, p₁, -p₂ / 4)` from the paper's coordinates on
`EuclideanSpace ℝ (Fin 3)` to symmetric Heisenberg coordinates `ℝ × ℝ × ℝ`. -/
def toSymmCoords : EuclideanSpace ℝ (Fin 3) ≃ ℝ × ℝ × ℝ where
  toFun p := (p 0, p 1, -p 2 / 4)
  invFun a := mkR3 a.1 a.2.1 (-4 * a.2.2)
  left_inv p := by
    apply r3_ext <;> simp only [mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two]; ring
  right_inv a := by ext <;> simp
/-- Forward evaluation of `toSymmCoords`. -/
@[simp, grind =] theorem toSymmCoords_apply (p : EuclideanSpace ℝ (Fin 3)) :
    toSymmCoords p = (p 0, p 1, -p 2 / 4) := by rfl
/-- Inverse evaluation of `toSymmCoords.symm`. -/
@[simp, grind =] theorem toSymmCoords_symm_apply (a : ℝ × ℝ × ℝ) :
    toSymmCoords.symm a = mkR3 a.1 a.2.1 (-4 * a.2.2) := by rfl

/-- Coordinate equivalence `(p₀, p₁, p₂) ↦ Nil.mk p₀ p₁ (-p₂ / 4 + p₀ * p₁ / 2)` from
`EuclideanSpace ℝ (Fin 3)` to `TauCeti.Nil`. -/
def toNil : EuclideanSpace ℝ (Fin 3) ≃ TauCeti.Nil := toSymmCoords.trans Heisenberg.symmToNil
/-- Forward evaluation of `toNil`. -/
@[simp, grind =] theorem toNil_apply (p : EuclideanSpace ℝ (Fin 3)) :
    toNil p = TauCeti.Nil.mk (p 0) (p 1) (-p 2 / 4 + p 0 * p 1 / 2) := by rfl
/-- Inverse evaluation of `toNil.symm`. -/
@[simp, grind =] theorem toNil_symm_apply (u : TauCeti.Nil) :
    toNil.symm u = mkR3 u.x u.y (-4 * (u.z - u.x * u.y / 2)) := by rfl

private lemma mfderiv_toProd_apply (p : TauCeti.Nil) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil.toProd p v =
      (NormedSpace.fromTangentSpace (TauCeti.Nil.toProd p)).symm
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p v) :=
  congrArg (fun L ↦ L v) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)).mfderiv_eq

private lemma tangentSpaceCastModel_mfderiv_toProd_symm_apply (r : ℝ × ℝ × ℝ)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) r) :
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (TauCeti.Nil.toProd.symm r)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil.toProd.symm r v) =
      NormedSpace.fromTangentSpace r v :=
  congrArg (fun L ↦ L v) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)).mfderiv_eq

private lemma tangentSpaceCastModel_curveVelocity_toProd_symm_comp {g : ℝ → ℝ × ℝ × ℝ}
    {w : ℝ × ℝ × ℝ} {t : ℝ} (hg : HasDerivAt g w t) :
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (TauCeti.Nil.toProd.symm (g t))
      (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) (TauCeti.Nil.toProd.symm ∘ g) t) = w := by
  have hsymm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
      TauCeti.Nil.toProd.symm (g t) := by
    rw [← TauCeti.Nil.coe_toProdDiffeomorph_symm]
    exact (TauCeti.Nil.toProdDiffeomorph.symm.mdifferentiable (by simp)) (g t)
  have hcast := congrArg (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (TauCeti.Nil.toProd.symm (g t)))
    (hsymm.curveVelocity_comp_mfderiv hg)
  exact hcast.trans ((tangentSpaceCastModel_mfderiv_toProd_symm_apply (g t) _).trans
    (NormedSpace.fromTangentSpace_apply (g t) _))

private lemma deriv_toProd_comp {γ : ℝ → TauCeti.Nil} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ t) :
    deriv (TauCeti.Nil.toProd ∘ γ) t =
      tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)
        (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ t) := by
  have hp : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil.toProd (γ t) := by
    rw [← TauCeti.Nil.coe_toProdDiffeomorph]
    exact (TauCeti.Nil.toProdDiffeomorph.mdifferentiable (by simp)) (γ t)
  have hmap := TauCeti.Manifold.curveVelocityWithin_map hp uniqueDiffWithinAt_univ
    hγ.mdifferentiableWithinAt
  rw [TauCeti.Manifold.curveVelocityWithin_univ, TauCeti.Manifold.curveVelocityWithin_univ] at hmap
  have hcast := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (TauCeti.Nil.toProd (γ t))) hmap
  rw [mfderiv_toProd_apply, ContinuousLinearEquiv.apply_symm_apply,
    NormedSpace.fromTangentSpace_apply, TauCeti.Manifold.curveVelocity_eq_deriv] at hcast
  exact hcast

private lemma subRiemannianEDist_toNil_le_of_admissible {p q : EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : γ ∈ AdmissibleHorizontalSet p q) :
    TauCeti.Nil.subRiemannianEDist (toNil p) (toNil q) ≤ ENNReal.ofReal (ccLength γ) := by
  rcases hγ with ⟨hc1, h0, h1, hhor⟩
  let φ : ℝ → ℝ := fun t ↦ Real.smoothTransition (3 * t - 1)
  have hφ_c1 : ContDiff ℝ 1 φ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hφ_mem (t : ℝ) : φ t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hφ0 : φ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hφ1 : φ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hφ_mono : Monotone φ := Real.smoothTransition.monotone.comp fun s t hst ↦ by linarith
  let γ₁ : ℝ → EuclideanSpace ℝ (Fin 3) := γ ∘ φ
  have hγ₁_c1 : ContDiff ℝ 1 γ₁ :=
    contDiffOn_univ.mp (hc1.comp hφ_c1.contDiffOn fun t _ ↦ hφ_mem t)
  have hderiv_γ₁ (i : Fin 3) (t : ℝ) :
      deriv (fun s ↦ γ₁ s i) t =
        derivWithin (fun u ↦ γ u i) (Icc 0 1) (φ t) * deriv φ t := by
    have hg : HasDerivWithinAt (fun u ↦ γ u i)
        (derivWithin (fun u ↦ γ u i) (Icc 0 1) (φ t)) (Icc 0 1) (φ t) :=
      (((contDiffOn_iff_coord.mp hc1) i).differentiableOn one_ne_zero (φ t)
        (hφ_mem t)).hasDerivWithinAt
    have hφw : HasDerivWithinAt φ (deriv φ t) univ t :=
      hasDerivWithinAt_univ.mpr (hφ_c1.differentiable one_ne_zero t).hasDerivAt
    exact (hasDerivWithinAt_univ.mp (hg.comp t hφw fun s _ ↦ hφ_mem s)).deriv
  have hhor_γ₁ (t : ℝ) :
      deriv (fun s ↦ γ₁ s 2) t =
        -2 * (γ₁ t 0 * deriv (fun s ↦ γ₁ s 1) t - γ₁ t 1 * deriv (fun s ↦ γ₁ s 0) t) := by
    rw [hderiv_γ₁ 2 t, hderiv_γ₁ 1 t, hderiv_γ₁ 0 t,
      derivWithin_horizontal_of_contDiffOn hc1 hhor (hφ_mem t)]
    dsimp only [γ₁, Function.comp_apply]; ring
  have hlen_eq : ccLength γ₁ = ccLength γ := by
    let clamp : ℝ → ℝ := fun u ↦ max 0 (min 1 u)
    let G : ℝ → ℝ := fun u ↦ ccSpeed γ (clamp u)
    have hclamp_mem (u : ℝ) : clamp u ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hclamp_id {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : clamp u = u :=
      (max_eq_right (le_min zero_le_one hu.1)).trans (min_eq_right hu.2)
    have hG_cont : Continuous G := (continuousOn_ccSpeed_of_contDiffOn hc1).comp_continuous
      (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
    have hspd (t : ℝ) :
        √((deriv (fun s ↦ γ₁ s 0) t) ^ 2 + (deriv (fun s ↦ γ₁ s 1) t) ^ 2) =
          G (φ t) * deriv φ t := by
      rw [hderiv_γ₁ 0 t, hderiv_γ₁ 1 t,
        show (derivWithin (fun u ↦ γ u 0) (Icc 0 1) (φ t) * deriv φ t) ^ 2 +
            (derivWithin (fun u ↦ γ u 1) (Icc 0 1) (φ t) * deriv φ t) ^ 2 =
          ((derivWithin (fun u ↦ γ u 0) (Icc 0 1) (φ t)) ^ 2 +
            (derivWithin (fun u ↦ γ u 1) (Icc 0 1) (φ t)) ^ 2) * (deriv φ t) ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hφ_mono.deriv_nonneg, ← ccSpeed_def]
      dsimp only [G]; rw [hclamp_id (hφ_mem t)]
    rw [ccLength_def, ccLength_eq_integral_ccSpeed]; simp_rw [hspd]
    have hsub := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := 1)
      (fun t _ ↦ (hφ_c1.differentiable one_ne_zero t).hasDerivAt)
      (hφ_c1.continuous_deriv le_rfl).continuousOn hG_cont
    rw [hφ0, hφ1] at hsub
    exact hsub.trans (intervalIntegral.integral_congr (uIcc_of_le (zero_le_one' ℝ) ▸
      fun u hu ↦ by dsimp only [G]; rw [hclamp_id hu]))
  let g : ℝ → ℝ × ℝ × ℝ := fun t ↦ (γ₁ t 0, γ₁ t 1, -γ₁ t 2 / 4 + γ₁ t 0 * γ₁ t 1 / 2)
  let η : ℝ → TauCeti.Nil := TauCeti.Nil.toProd.symm ∘ g
  have hx_c1 : ContDiff ℝ 1 (fun t ↦ γ₁ t 0) := (contDiff_iff_coord.mp hγ₁_c1) 0
  have hy_c1 : ContDiff ℝ 1 (fun t ↦ γ₁ t 1) := (contDiff_iff_coord.mp hγ₁_c1) 1
  have hz_c1 : ContDiff ℝ 1 (fun t ↦ γ₁ t 2) := (contDiff_iff_coord.mp hγ₁_c1) 2
  have hg_c1 : ContDiff ℝ 1 g := by
    have := hx_c1; have := hy_c1; have := hz_c1; dsimp [g]; fun_prop
  have hsymm_c1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 TauCeti.Nil.toProd.symm := by
    rw [← TauCeti.Nil.coe_toProdDiffeomorph_symm]
    exact TauCeti.Nil.toProdDiffeomorph.symm.contMDiff.of_le (by simp)
  have hη_c1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 η := hsymm_c1.comp hg_c1.contMDiff
  have hvel (t : ℝ) : tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (η t)
      (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) η t) =
        (deriv (fun s ↦ γ₁ s 0) t, deriv (fun s ↦ γ₁ s 1) t,
          γ₁ t 0 * deriv (fun s ↦ γ₁ s 1) t) := by
    have hdx := (hx_c1.differentiable one_ne_zero t).hasDerivAt
    have hdy := (hy_c1.differentiable one_ne_zero t).hasDerivAt
    have hdz := (hz_c1.differentiable one_ne_zero t).hasDerivAt
    have hgz : HasDerivAt (fun s ↦ -γ₁ s 2 / 4 + γ₁ s 0 * γ₁ s 1 / 2)
        (γ₁ t 0 * deriv (fun s ↦ γ₁ s 1) t) t :=
      (((hdz.neg.div_const 4).add ((hdx.mul hdy).div_const 2)).congr_deriv (by
        rw [hhor_γ₁ t]; ring))
    exact tangentSpaceCastModel_curveVelocity_toProd_symm_comp (hdx.prodMk (hdy.prodMk hgz))
  have hη_hor :
      Manifold.IsHorizontalCurve 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil.horizontalDistribution η :=
    Manifold.isHorizontalCurve_iff_curveVelocity.mpr fun t ↦ by
      rw [TauCeti.Nil.mem_horizontalDistribution_iff, hvel t]; rfl
  have hnorm_η (t : ℝ) : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) η t 1‖ =
      √((deriv (fun s ↦ γ₁ s 0) t) ^ 2 + (deriv (fun s ↦ γ₁ s 1) t) ^ 2) := by
    change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) η t (1 : ℝ)‖ = _
    rw [← TauCeti.Manifold.curveVelocity_apply,
      TauCeti.Nil.norm_of_mem_horizontalDistribution
        (Manifold.isHorizontalCurve_iff_curveVelocity.mp hη_hor t), hvel t]
  have hspd_cont : Continuous (fun t ↦
      √((deriv (fun s ↦ γ₁ s 0) t) ^ 2 + (deriv (fun s ↦ γ₁ s 1) t) ^ 2)) := by
    have := hx_c1.continuous_deriv le_rfl; have := hy_c1.continuous_deriv le_rfl; fun_prop
  have hpath_eq : Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) η 0 1 = ENNReal.ofReal (ccLength γ₁) := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc, ccLength_def,
      intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc,
      ofReal_integral_eq_lintegral_ofReal hspd_cont.integrableOn_Icc
        (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)]
    exact lintegral_congr fun t ↦ by rw [← ofReal_norm, hnorm_η t]
  rw [← hlen_eq, ← hpath_eq, TauCeti.Nil.subRiemannianEDist_def]
  exact Manifold.carnotCaratheodoryEDist_le_pathELength hη_c1.contMDiffOn
    (hη_hor.isHorizontalCurveOn (hη_c1.mdifferentiable one_ne_zero) (Icc 0 1))
    (by ext <;> simp [η, g, γ₁, hφ0, h0]) (by ext <;> simp [η, g, γ₁, hφ1, h1]) zero_le_one

/-- Exact equality `ccDistPaper p q = Heisenberg.ccDist (toSymmCoords p) (toSymmCoords q)`
connecting the paper's Carnot–Carathéodory distance $d_{cc}$ to `Heisenberg.ccDist`. -/
theorem ccDistPaper_eq_ccDist (p q : EuclideanSpace ℝ (Fin 3)) :
    ccDistPaper p q = Heisenberg.ccDist (toSymmCoords p) (toSymmCoords q) := by
  have heq_edist : Heisenberg.ccEDist (toSymmCoords p) (toSymmCoords q) =
      TauCeti.Nil.subRiemannianEDist (toNil p) (toNil q) := rfl
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set d := Heisenberg.ccDist (toSymmCoords p) (toSymmCoords q)
    have hd_nn : 0 ≤ d := Heisenberg.ccDist_nonneg _ _
    have hlt : TauCeti.Nil.subRiemannianEDist (toNil p) (toNil q) < ENNReal.ofReal (d + ε) := by
      rw [← heq_edist, ← Heisenberg.ofReal_ccDist]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    obtain ⟨η, hη0, hη1, hη_c1, hη_hor, hlen, -⟩ :=
      Manifold.exists_isHorizontalCurve_lt_of_carnotCaratheodoryEDist_lt hlt
    let g : ℝ → ℝ × ℝ × ℝ := TauCeti.Nil.toProd ∘ η
    have hp_c1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 TauCeti.Nil.toProd := by
      rw [← TauCeti.Nil.coe_toProdDiffeomorph]
      exact TauCeti.Nil.toProdDiffeomorph.contMDiff.of_le (by simp)
    have hg_c1 : ContDiff ℝ 1 g := (hp_c1.comp hη_c1).contDiff
    have hgx_c1 : ContDiff ℝ 1 (fun t ↦ (g t).1) := contDiff_fst.comp hg_c1
    have hgy_c1 : ContDiff ℝ 1 (fun t ↦ (g t).2.1) := contDiff_fst.comp (contDiff_snd.comp hg_c1)
    have hgz_c1 : ContDiff ℝ 1 (fun t ↦ (g t).2.2) := contDiff_snd.comp (contDiff_snd.comp hg_c1)
    have hη_md : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) η := hη_c1.mdifferentiable one_ne_zero
    have hderiv_g (t : ℝ) : deriv g t =
        (deriv (fun u ↦ (g u).1) t, deriv (fun u ↦ (g u).2.1) t,
          deriv (fun u ↦ (g u).2.2) t) :=
      ((hgx_c1.differentiable one_ne_zero t).hasDerivAt.prodMk
        ((hgy_c1.differentiable one_ne_zero t).hasDerivAt.prodMk
          ((hgz_c1.differentiable one_ne_zero t).hasDerivAt))).deriv
    have hhor_g (t : ℝ) :
        deriv (fun u ↦ (g u).2.2) t = (g t).1 * deriv (fun u ↦ (g u).2.1) t := by
      have hm := TauCeti.Nil.mem_horizontalDistribution_iff.mp
        (Manifold.isHorizontalCurve_iff_curveVelocity.mp hη_hor t)
      rw [← deriv_toProd_comp (hη_md t)] at hm
      change (deriv g t).2.2 = (η t).x * (deriv g t).2.1 at hm; rwa [hderiv_g t] at hm
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := toNil.symm ∘ η
    have hγ0_coord (s : ℝ) : γ s 0 = (g s).1 := by
      dsimp only [γ, g, Function.comp_apply]; rw [toNil_symm_apply]; simp
    have hγ1_coord (s : ℝ) : γ s 1 = (g s).2.1 := by
      dsimp only [γ, g, Function.comp_apply]; rw [toNil_symm_apply]; simp
    have hγ2_coord (s : ℝ) : γ s 2 = -4 * ((g s).2.2 - (g s).1 * (g s).2.1 / 2) := by
      dsimp only [γ, g, Function.comp_apply]; rw [toNil_symm_apply]; simp
    have hγ_c1 : ContDiff ℝ 1 γ := by
      rw [contDiff_iff_coord]; intro i; fin_cases i
      · change ContDiff ℝ 1 fun t ↦ γ t 0; simp_rw [hγ0_coord]; exact hgx_c1
      · change ContDiff ℝ 1 fun t ↦ γ t 1; simp_rw [hγ1_coord]; exact hgy_c1
      · change ContDiff ℝ 1 fun t ↦ γ t 2; simp_rw [hγ2_coord]
        have := hgx_c1; have := hgy_c1; have := hgz_c1; fun_prop
    have hγ_hor : IsHorizontalOnIoo γ := fun t _ ↦ by
      simp_rw [hγ0_coord, hγ1_coord, hγ2_coord]
      have hdx := (hgx_c1.differentiable one_ne_zero t).hasDerivAt
      have hdy := (hgy_c1.differentiable one_ne_zero t).hasDerivAt
      have hdz := (hgz_c1.differentiable one_ne_zero t).hasDerivAt
      exact (((hdz.sub ((hdx.mul hdy).div_const 2)).const_mul (-4)).congr_deriv (by
        rw [hhor_g t]; ring)).deriv
    have hγ_adm : γ ∈ AdmissibleHorizontalSet p q :=
      ⟨hγ_c1.contDiffOn,
        by change toNil.symm (η 0) = p; rw [hη0, toNil.symm_apply_apply],
        by change toNil.symm (η 1) = q; rw [hη1, toNil.symm_apply_apply], hγ_hor⟩
    have hspd_cont : Continuous (fun t ↦
        √((deriv (fun u ↦ γ u 0) t) ^ 2 + (deriv (fun u ↦ γ u 1) t) ^ 2)) := by
      simp_rw [hγ0_coord, hγ1_coord]
      have := hgx_c1.continuous_deriv le_rfl; have := hgy_c1.continuous_deriv le_rfl; fun_prop
    have hnorm_eq (t : ℝ) : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) η t 1‖ =
        √((deriv (fun u ↦ γ u 0) t) ^ 2 + (deriv (fun u ↦ γ u 1) t) ^ 2) := by
      simp_rw [hγ0_coord, hγ1_coord]
      change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) η t (1 : ℝ)‖ = _
      rw [← TauCeti.Manifold.curveVelocity_apply,
        TauCeti.Nil.norm_of_mem_horizontalDistribution
          (Manifold.isHorizontalCurve_iff_curveVelocity.mp hη_hor t),
        ← deriv_toProd_comp (hη_md t)]
      change √((deriv g t).1 ^ 2 + (deriv g t).2.1 ^ 2) = _; rw [hderiv_g t]
    have hofReal_len : ENNReal.ofReal (ccLength γ) =
        Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) η 0 1 := by
      rw [ccLength_def, intervalIntegral.integral_of_le zero_le_one,
        restrict_Ioc_eq_restrict_Icc,
        ofReal_integral_eq_lintegral_ofReal hspd_cont.integrableOn_Icc
          (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _),
        Manifold.pathELength_eq_lintegral_mfderiv_Icc]
      exact lintegral_congr fun t ↦ by rw [← hnorm_eq t, ofReal_norm]
    have hcc_le : ccLength γ ≤ d + ε :=
      (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp (hofReal_len.trans_le hlen.le)
    exact (ccDistPaper_le_ccLength hγ_adm).trans hcc_le
  · refine le_csInf ⟨ccLength (horizontalPolyCurve p q), horizontalPolyCurve p q,
      horizontalPolyCurve_mem_admissibleHorizontalSet p q, rfl⟩ ?_
    rintro _ ⟨γ, hγ, rfl⟩
    rw [Heisenberg.ccDist_def, heq_edist, ← ENNReal.toReal_ofReal (ccLength_nonneg γ)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (subRiemannianEDist_toNil_le_of_admissible hγ)

/-- Nonnegativity of `ccDistPaper p q`. -/
theorem ccDistPaper_nonneg (p q : EuclideanSpace ℝ (Fin 3)) : 0 ≤ ccDistPaper p q := by
  rw [ccDistPaper_eq_ccDist]; exact Heisenberg.ccDist_nonneg _ _
/-- `ccDistPaper p p = 0`. -/
@[simp, grind =] theorem ccDistPaper_self (p : EuclideanSpace ℝ (Fin 3)) : ccDistPaper p p = 0 := by
  rw [ccDistPaper_eq_ccDist, Heisenberg.ccDist_self]
/-- Symmetry of `ccDistPaper`. -/
theorem ccDistPaper_comm (p q : EuclideanSpace ℝ (Fin 3)) : ccDistPaper p q = ccDistPaper q p := by
  rw [ccDistPaper_eq_ccDist, ccDistPaper_eq_ccDist, Heisenberg.ccDist_comm]
/-- Triangle inequality for `ccDistPaper`. -/
theorem ccDistPaper_triangle (p q r : EuclideanSpace ℝ (Fin 3)) :
    ccDistPaper p r ≤ ccDistPaper p q + ccDistPaper q r := by
  rw [ccDistPaper_eq_ccDist, ccDistPaper_eq_ccDist, ccDistPaper_eq_ccDist]
  exact Heisenberg.ccDist_triangle _ _ _
/-- Definiteness `ccDistPaper p q = 0 ↔ p = q`. -/
@[simp, grind =] theorem ccDistPaper_eq_zero_iff {p q : EuclideanSpace ℝ (Fin 3)} :
    ccDistPaper p q = 0 ↔ p = q := by
  rw [ccDistPaper_eq_ccDist, Heisenberg.ccDist_eq_zero, toSymmCoords.injective.eq_iff]
/-- Exact Carnot–Carathéodory distance between vertically aligned points `(x₀, y₀, z₁)` and
`(x₀, y₀, z₂)`: `ccDistPaper (mkR3 x₀ y₀ z₁) (mkR3 x₀ y₀ z₂) = √(π * |z₂ - z₁|)`. -/
theorem ccDistPaper_vertical (x₀ y₀ z₁ z₂ : ℝ) :
    ccDistPaper (mkR3 x₀ y₀ z₁) (mkR3 x₀ y₀ z₂) = √(Real.pi * |z₂ - z₁|) := by
  rw [ccDistPaper_eq_ccDist, Heisenberg.ccDist_def, Heisenberg.ccEDist_def]
  change (TauCeti.Nil.subRiemannianEDist
    (toNil (mkR3 x₀ y₀ z₁)) (toNil (mkR3 x₀ y₀ z₂))).toReal = _
  rw [toNil_apply, toNil_apply]
  simp only [mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two]
  rw [TauCeti.Nil.subRiemannianEDist_mk_vertical, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  congr 1
  rw [show (-z₂ / 4 + x₀ * y₀ / 2) - (-z₁ / 4 + x₀ * y₀ / 2) = -(z₂ - z₁) / 4 by ring,
    abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; ring

/-! ### 6. Korányi Metric `d_K`, `HeisenbergKoranyi` Metric Space, and `koranyiELength` -/

/-- The Korányi distance
$d_K(p, q) = ((|p_1 - q_1|^2 + |p_2 - q_2|^2)^2 + |p_3 - q_3 + 2(p_2 q_1 - p_1 q_2)|^2)^{1/4}$
between $p, q \in \mathbb{R}^3$. -/
def koranyiDist (p q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) ^ 2 +
    |p 2 - q 2 + 2 * (p 1 * q 0 - p 0 * q 1)| ^ 2) ^ ((1 : ℝ) / 4)
/-- Definitional unfolding of `koranyiDist`. -/
theorem koranyiDist_def (p q : EuclideanSpace ℝ (Fin 3)) :
    koranyiDist p q =
      (((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) ^ 2 +
        |p 2 - q 2 + 2 * (p 1 * q 0 - p 0 * q 1)| ^ 2) ^ ((1 : ℝ) / 4) := by rfl

/-- Coordinate map `(p₀, p₁, p₂) ↦ ⟨p₀, p₁, -p₂ / 4 + p₀ * p₁ / 2⟩` into
`TauCeti.HeisenbergGroup ℝ`. -/
def toHeisenbergGroup (p : EuclideanSpace ℝ (Fin 3)) : TauCeti.HeisenbergGroup ℝ :=
  ⟨p 0, p 1, -p 2 / 4 + p 0 * p 1 / 2⟩
/-- Definitional unfolding of `toHeisenbergGroup`. -/
theorem toHeisenbergGroup_def (p : EuclideanSpace ℝ (Fin 3)) :
    toHeisenbergGroup p = ⟨p 0, p 1, -p 2 / 4 + p 0 * p 1 / 2⟩ := by rfl
/-- Coordinate equivalence `EuclideanSpace ℝ (Fin 3) ≃ TauCeti.HeisenbergGroup ℝ` induced by
`toHeisenbergGroup`. -/
def toHeisenbergGroupEquiv : EuclideanSpace ℝ (Fin 3) ≃ TauCeti.HeisenbergGroup ℝ where
  toFun := toHeisenbergGroup
  invFun g := mkR3 g.x g.y (2 * g.x * g.y - 4 * g.z)
  left_inv p := by
    apply r3_ext <;>
      simp only [toHeisenbergGroup, mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two]; ring
  right_inv g := by
    ext <;> simp only [toHeisenbergGroup, mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two]; ring
/-- Forward evaluation of `toHeisenbergGroupEquiv`. -/
@[simp, grind =] theorem toHeisenbergGroupEquiv_apply (p : EuclideanSpace ℝ (Fin 3)) :
    toHeisenbergGroupEquiv p = toHeisenbergGroup p := by rfl
/-- Inverse evaluation of `toHeisenbergGroupEquiv.symm`. -/
@[simp, grind =] theorem toHeisenbergGroupEquiv_symm_apply (g : TauCeti.HeisenbergGroup ℝ) :
    toHeisenbergGroupEquiv.symm g = mkR3 g.x g.y (2 * g.x * g.y - 4 * g.z) := by rfl

/-- `koranyiDist p q` coincides with the distance in `TauCeti.HeisenbergGroup.WithKoranyiMetric`
under `toHeisenbergGroup`. -/
theorem koranyiDist_eq_dist_withKoranyiMetric (p q : EuclideanSpace ℝ (Fin 3)) :
    koranyiDist p q =
      dist (TauCeti.HeisenbergGroup.toKoranyi (toHeisenbergGroup p))
        (TauCeti.HeisenbergGroup.toKoranyi (toHeisenbergGroup q)) := by
  rw [TauCeti.HeisenbergGroup.dist_toKoranyi, TauCeti.HeisenbergGroup.koranyiNorm_eq_rpow,
    koranyiDist_def]
  congr 1; rw [sq_abs, TauCeti.HeisenbergGroup.balancedZ_def]
  simp only [toHeisenbergGroup, TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
    TauCeti.HeisenbergGroup.mul_z, TauCeti.HeisenbergGroup.inv_x, TauCeti.HeisenbergGroup.inv_y,
    TauCeti.HeisenbergGroup.inv_z]; ring
/-- `koranyiDist p q` equals `Heisenberg.koranyiNormSymm` of the symmetric group difference via
`toSymmCoords`. -/
theorem koranyiDist_eq_koranyiNormSymm (p q : EuclideanSpace ℝ (Fin 3)) :
    koranyiDist p q =
      Heisenberg.koranyiNormSymm
        (Heisenberg.symmMul (Heisenberg.symmInv (toSymmCoords p)) (toSymmCoords q)) := by
  rw [koranyiDist_def, Heisenberg.koranyiNormSymm_def]; congr 1; rw [sq_abs]
  simp only [toSymmCoords_apply, Heisenberg.symmMul_fst, Heisenberg.symmMul_snd_fst,
    Heisenberg.symmMul_snd_snd, Heisenberg.symmInv_fst, Heisenberg.symmInv_snd_fst,
    Heisenberg.symmInv_snd_snd]; ring

/-- Nonnegativity of `koranyiDist p q`. -/
theorem koranyiDist_nonneg (p q : EuclideanSpace ℝ (Fin 3)) : 0 ≤ koranyiDist p q := by
  rw [koranyiDist_eq_dist_withKoranyiMetric]; exact dist_nonneg
/-- `koranyiDist p p = 0`. -/
@[simp, grind =] theorem koranyiDist_self (p : EuclideanSpace ℝ (Fin 3)) : koranyiDist p p = 0 := by
  rw [koranyiDist_eq_dist_withKoranyiMetric, dist_self]
/-- Symmetry of `koranyiDist`. -/
theorem koranyiDist_comm (p q : EuclideanSpace ℝ (Fin 3)) : koranyiDist p q = koranyiDist q p := by
  rw [koranyiDist_eq_dist_withKoranyiMetric, koranyiDist_eq_dist_withKoranyiMetric, dist_comm]
/-- Cygan's triangle inequality for `koranyiDist`. -/
theorem koranyiDist_triangle (p q r : EuclideanSpace ℝ (Fin 3)) :
    koranyiDist p r ≤ koranyiDist p q + koranyiDist q r := by
  rw [koranyiDist_eq_dist_withKoranyiMetric, koranyiDist_eq_dist_withKoranyiMetric,
    koranyiDist_eq_dist_withKoranyiMetric]; exact dist_triangle _ _ _
/-- Definiteness `koranyiDist p q = 0 ↔ p = q`. -/
@[simp, grind =] theorem koranyiDist_eq_zero_iff {p q : EuclideanSpace ℝ (Fin 3)} :
    koranyiDist p q = 0 ↔ p = q := by
  rw [koranyiDist_eq_dist_withKoranyiMetric, dist_eq_zero,
    TauCeti.HeisenbergGroup.toKoranyi.injective.eq_iff,
    ← toHeisenbergGroupEquiv_apply, ← toHeisenbergGroupEquiv_apply,
    toHeisenbergGroupEquiv.injective.eq_iff]
/-- Fourth-power expansion of `koranyiDist p q`. -/
theorem koranyiDist_pow_four (p q : EuclideanSpace ℝ (Fin 3)) :
    koranyiDist p q ^ 4 =
      ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) ^ 2 +
        (p 2 - q 2 + 2 * (p 1 * q 0 - p 0 * q 1)) ^ 2 := by
  have h0 : 0 ≤ ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) ^ 2 +
      |p 2 - q 2 + 2 * (p 1 * q 0 - p 0 * q 1)| ^ 2 := by positivity
  rw [koranyiDist_def, ← Real.rpow_natCast _ 4, ← Real.rpow_mul h0]; norm_num [sq_abs]
/-- Horizontal Euclidean displacement bound
`√((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) ≤ koranyiDist p q`. -/
theorem hypot_sub_le_koranyiDist (p q : EuclideanSpace ℝ (Fin 3)) :
    √((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) ≤ koranyiDist p q := by
  have h4 : √((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) ^ 4 ≤ koranyiDist p q ^ 4 := by
    rw [show √((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) ^ 4 =
        (√((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by positivity), koranyiDist_pow_four]
    linarith [sq_nonneg (p 2 - q 2 + 2 * (p 1 * q 0 - p 0 * q 1))]
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (koranyiDist_nonneg p q) h4
/-- First horizontal coordinate bound `|p 0 - q 0| ≤ koranyiDist p q`. -/
theorem abs_sub_coord0_le_koranyiDist (p q : EuclideanSpace ℝ (Fin 3)) :
    |p 0 - q 0| ≤ koranyiDist p q :=
  (Real.abs_le_sqrt (by nlinarith [sq_nonneg (p 1 - q 1)])).trans (hypot_sub_le_koranyiDist p q)
/-- Second horizontal coordinate bound `|p 1 - q 1| ≤ koranyiDist p q`. -/
theorem abs_sub_coord1_le_koranyiDist (p q : EuclideanSpace ℝ (Fin 3)) :
    |p 1 - q 1| ≤ koranyiDist p q :=
  (Real.abs_le_sqrt (by nlinarith [sq_nonneg (p 0 - q 0)])).trans (hypot_sub_le_koranyiDist p q)
/-- Twisted vertical displacement bound
`|p 2 - q 2 + 2 * (p 1 * q 0 - p 0 * q 1)| ≤ koranyiDist p q ^ 2`. -/
theorem abs_vertical_le_sq_koranyiDist (p q : EuclideanSpace ℝ (Fin 3)) :
    |p 2 - q 2 + 2 * (p 1 * q 0 - p 0 * q 1)| ≤ koranyiDist p q ^ 2 := by
  have hsq : |p 2 - q 2 + 2 * (p 1 * q 0 - p 0 * q 1)| ^ 2 ≤ (koranyiDist p q ^ 2) ^ 2 := by
    rw [sq_abs, show (koranyiDist p q ^ 2) ^ 2 = koranyiDist p q ^ 4 by ring, koranyiDist_pow_four]
    linarith [sq_nonneg ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)]
  exact le_of_sq_le_sq hsq (sq_nonneg _)
/-- Exact Korányi distance between vertically aligned points `(x₀, y₀, z₁)` and `(x₀, y₀, z₂)`:
`koranyiDist (mkR3 x₀ y₀ z₁) (mkR3 x₀ y₀ z₂) = √|z₁ - z₂|`. -/
theorem koranyiDist_vertical (x₀ y₀ z₁ z₂ : ℝ) :
    koranyiDist (mkR3 x₀ y₀ z₁) (mkR3 x₀ y₀ z₂) = √|z₁ - z₂| := by
  have h4 : koranyiDist (mkR3 x₀ y₀ z₁) (mkR3 x₀ y₀ z₂) ^ 4 = √|z₁ - z₂| ^ 4 := by
    rw [koranyiDist_pow_four, show √|z₁ - z₂| ^ 4 = (√|z₁ - z₂| ^ 2) ^ 2 by ring,
      Real.sq_sqrt (abs_nonneg _), sq_abs]
    simp only [mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two]; ring
  exact (pow_left_inj₀ (koranyiDist_nonneg _ _) (Real.sqrt_nonneg _) (by norm_num : 4 ≠ 0)).mp h4
/-- Global lower comparison `koranyiDist p q / 3 ≤ ccDistPaper p q`. -/
theorem koranyiDist_div_three_le_ccDistPaper (p q : EuclideanSpace ℝ (Fin 3)) :
    koranyiDist p q / 3 ≤ ccDistPaper p q := by
  rw [koranyiDist_eq_koranyiNormSymm, ccDistPaper_eq_ccDist]
  exact Heisenberg.koranyiNormSymm_div_three_le_ccDist _ _
/-- Global upper comparison `ccDistPaper p q ≤ 6 * koranyiDist p q`. -/
theorem ccDistPaper_le_six_mul_koranyiDist (p q : EuclideanSpace ℝ (Fin 3)) :
    ccDistPaper p q ≤ 6 * koranyiDist p q := by
  rw [koranyiDist_eq_koranyiNormSymm, ccDistPaper_eq_ccDist]
  exact Heisenberg.ccDist_le_six_mul_koranyiNormSymm _ _

/-- Type synonym of `EuclideanSpace ℝ (Fin 3)` equipped with the Korányi metric `koranyiDist`. -/
def HeisenbergKoranyi : Type := EuclideanSpace ℝ (Fin 3)
/-- Canonical equivalence from `EuclideanSpace ℝ (Fin 3)` to `HeisenbergKoranyi`. -/
def toHeisenbergKoranyi : EuclideanSpace ℝ (Fin 3) ≃ HeisenbergKoranyi := Equiv.refl _
/-- Canonical equivalence from `HeisenbergKoranyi` to `EuclideanSpace ℝ (Fin 3)`. -/
def ofHeisenbergKoranyi : HeisenbergKoranyi ≃ EuclideanSpace ℝ (Fin 3) := Equiv.refl _
/-- Inverse of `toHeisenbergKoranyi` is `ofHeisenbergKoranyi`. -/
@[simp] theorem toHeisenbergKoranyi_symm : toHeisenbergKoranyi.symm = ofHeisenbergKoranyi := by rfl
/-- Inverse of `ofHeisenbergKoranyi` is `toHeisenbergKoranyi`. -/
@[simp] theorem ofHeisenbergKoranyi_symm : ofHeisenbergKoranyi.symm = toHeisenbergKoranyi := by rfl
/-- Left-inverse simplification for `ofHeisenbergKoranyi` and `toHeisenbergKoranyi`. -/
@[simp, grind =] theorem ofHeisenbergKoranyi_toHeisenbergKoranyi (p : EuclideanSpace ℝ (Fin 3)) :
    ofHeisenbergKoranyi (toHeisenbergKoranyi p) = p := by rfl
/-- Right-inverse simplification for `toHeisenbergKoranyi` and `ofHeisenbergKoranyi`. -/
@[simp, grind =] theorem toHeisenbergKoranyi_ofHeisenbergKoranyi (x : HeisenbergKoranyi) :
    toHeisenbergKoranyi (ofHeisenbergKoranyi x) = x := by rfl
/-- `HeisenbergKoranyi` is nonempty. -/
instance instNonemptyHeisenbergKoranyi : Nonempty HeisenbergKoranyi := ⟨toHeisenbergKoranyi 0⟩
/-- `HeisenbergKoranyi` is nontrivial. -/
instance instNontrivialHeisenbergKoranyi : Nontrivial HeisenbergKoranyi :=
  ⟨toHeisenbergKoranyi 0, toHeisenbergKoranyi (mkR3 1 0 0), fun h ↦ by
    have h0 := congrArg (· 0) (toHeisenbergKoranyi.injective h); norm_num at h0⟩
/-- `MetricSpace` structure on `HeisenbergKoranyi` induced by `koranyiDist`. -/
instance instMetricSpaceHeisenbergKoranyi : MetricSpace HeisenbergKoranyi where
  dist x y := koranyiDist (ofHeisenbergKoranyi x) (ofHeisenbergKoranyi y)
  dist_self _ := koranyiDist_self _
  dist_comm _ _ := koranyiDist_comm _ _
  dist_triangle _ _ _ := koranyiDist_triangle _ _ _
  eq_of_dist_eq_zero h := ofHeisenbergKoranyi.injective (koranyiDist_eq_zero_iff.mp h)
/-- Definitional formula for `dist` on `HeisenbergKoranyi`. -/
theorem dist_heisenbergKoranyi_def (x y : HeisenbergKoranyi) :
    dist x y = koranyiDist (ofHeisenbergKoranyi x) (ofHeisenbergKoranyi y) := by rfl
/-- Distance between `toHeisenbergKoranyi p` and `toHeisenbergKoranyi q` is `koranyiDist p q`. -/
@[simp, grind =] theorem dist_toHeisenbergKoranyi (p q : EuclideanSpace ℝ (Fin 3)) :
    dist (toHeisenbergKoranyi p) (toHeisenbergKoranyi q) = koranyiDist p q := by rfl
/-- Extended distance between `toHeisenbergKoranyi p` and `toHeisenbergKoranyi q`. -/
@[simp, grind =] theorem edist_toHeisenbergKoranyi (p q : EuclideanSpace ℝ (Fin 3)) :
    edist (toHeisenbergKoranyi p) (toHeisenbergKoranyi q) = ENNReal.ofReal (koranyiDist p q) :=
  edist_dist _ _
/-- Isometric equivalence `HeisenbergKoranyi ≃ᵢ TauCeti.HeisenbergGroup.WithKoranyiMetric`. -/
def heisenbergKoranyiIso : HeisenbergKoranyi ≃ᵢ TauCeti.HeisenbergGroup.WithKoranyiMetric where
  toEquiv := ofHeisenbergKoranyi.trans
    (toHeisenbergGroupEquiv.trans TauCeti.HeisenbergGroup.toKoranyi)
  isometry_toFun := Isometry.of_dist_eq fun x y ↦
    (koranyiDist_eq_dist_withKoranyiMetric (ofHeisenbergKoranyi x) (ofHeisenbergKoranyi y)).symm
/-- Forward evaluation of `heisenbergKoranyiIso`. -/
@[simp, grind =] theorem heisenbergKoranyiIso_apply (x : HeisenbergKoranyi) :
    heisenbergKoranyiIso x =
      TauCeti.HeisenbergGroup.toKoranyi (toHeisenbergGroup (ofHeisenbergKoranyi x)) := by rfl
/-- Inverse evaluation of `heisenbergKoranyiIso.symm`. -/
@[simp, grind =] theorem heisenbergKoranyiIso_symm_apply
    (y : TauCeti.HeisenbergGroup.WithKoranyiMetric) :
    heisenbergKoranyiIso.symm y =
      toHeisenbergKoranyi (toHeisenbergGroupEquiv.symm (TauCeti.HeisenbergGroup.ofKoranyi y)) := by
  rfl
/-- `HeisenbergKoranyi` is a complete metric space. -/
instance instCompleteSpaceHeisenbergKoranyi : CompleteSpace HeisenbergKoranyi :=
  (heisenbergKoranyiIso.isometry.isUniformInducing.completeSpace_congr
    heisenbergKoranyiIso.surjective).mpr inferInstance

/-- Homeomorphism `HeisenbergKoranyi ≃ₜ EuclideanSpace ℝ (Fin 3)` whose underlying bijection is
`ofHeisenbergKoranyi`, proving topological equivalence of the Korányi and Euclidean metrics. -/
def homeomorphR3 : HeisenbergKoranyi ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toEquiv := ofHeisenbergKoranyi
  continuous_toFun := by
    let F : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun a ↦ mkR3 a.1 a.2.1 (2 * a.1 * a.2.1 - 4 * a.2.2)
    have hF : Continuous F := by
      rw [continuous_iff_coord]; intro i; fin_cases i
      · change Continuous fun a : ℝ × ℝ × ℝ ↦ a.1; exact continuous_fst
      · change Continuous fun a : ℝ × ℝ × ℝ ↦ a.2.1; exact continuous_fst.comp continuous_snd
      · change Continuous fun a : ℝ × ℝ × ℝ ↦ 2 * a.1 * a.2.1 - 4 * a.2.2
        exact ((continuous_const.mul continuous_fst).mul (continuous_fst.comp continuous_snd)).sub
          (continuous_const.mul (continuous_snd.comp continuous_snd))
    refine (hF.comp (TauCeti.HeisenbergGroup.WithKoranyiMetric.homeomorphProd.continuous.comp
      heisenbergKoranyiIso.continuous)).congr fun x ↦
      toHeisenbergGroupEquiv.symm_apply_apply (ofHeisenbergKoranyi x)
  continuous_invFun := by
    let G : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ := fun p ↦ (p 0, p 1, -p 2 / 4 + p 0 * p 1 / 2)
    have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0 := (coordCLM 0).continuous
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1 := (coordCLM 1).continuous
    have h2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2 := (coordCLM 2).continuous
    have hG : Continuous G :=
      h0.prodMk (h1.prodMk ((h2.neg.div_const 4).add ((h0.mul h1).div_const 2)))
    refine (heisenbergKoranyiIso.symm.continuous.comp
      (TauCeti.HeisenbergGroup.WithKoranyiMetric.homeomorphProd.symm.continuous.comp hG)).congr
      fun p ↦ ?_
    change toHeisenbergKoranyi (toHeisenbergGroupEquiv.symm (toHeisenbergGroupEquiv p)) =
      toHeisenbergKoranyi p
    rw [toHeisenbergGroupEquiv.symm_apply_apply]
/-- Forward evaluation of `homeomorphR3`. -/
@[simp, grind =] theorem homeomorphR3_apply (x : HeisenbergKoranyi) :
    homeomorphR3 x = ofHeisenbergKoranyi x := by rfl
/-- Inverse evaluation of `homeomorphR3.symm`. -/
@[simp, grind =] theorem homeomorphR3_symm_apply (p : EuclideanSpace ℝ (Fin 3)) :
    homeomorphR3.symm p = toHeisenbergKoranyi p := by rfl
/-- `toHeisenbergKoranyi` is continuous from Euclidean `ℝ³` to `HeisenbergKoranyi`. -/
theorem continuous_toHeisenbergKoranyi : Continuous toHeisenbergKoranyi :=
  homeomorphR3.symm.continuous
/-- `ofHeisenbergKoranyi` is continuous from `HeisenbergKoranyi` to Euclidean `ℝ³`. -/
theorem continuous_ofHeisenbergKoranyi : Continuous ofHeisenbergKoranyi := homeomorphR3.continuous
/-- A curve into `EuclideanSpace ℝ (Fin 3)` is continuous on `s` with respect to the Korányi metric
if and only if it is continuous on `s` in the Euclidean metric. -/
@[simp] theorem continuousOn_toHeisenbergKoranyi_comp_iff {X : Type*} [TopologicalSpace X]
    {f : X → EuclideanSpace ℝ (Fin 3)} {s : Set X} :
    ContinuousOn (toHeisenbergKoranyi ∘ f) s ↔ ContinuousOn f s :=
  homeomorphR3.symm.isInducing.continuousOn_iff.symm

/-- Extended Korányi length $\mathcal{L}_K(\gamma) \in [0, \infty]$ of a curve
$\gamma : \mathbb{R} \to \mathbb{R}^3$ on $[0, 1]$, defined as the total variation
`eVariationOn (toHeisenbergKoranyi ∘ γ) (Icc 0 1)`. -/
def koranyiELength (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞ :=
  eVariationOn (toHeisenbergKoranyi ∘ γ) (Icc 0 1)
/-- Definitional unfolding of `koranyiELength`. -/
theorem koranyiELength_def (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    koranyiELength γ = eVariationOn (toHeisenbergKoranyi ∘ γ) (Icc 0 1) := by rfl
/-- Real-valued Korányi length `(koranyiELength γ).toReal` on `[0, 1]`. -/
def koranyiLength (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ := (koranyiELength γ).toReal
/-- Definitional unfolding of `koranyiLength`. -/
theorem koranyiLength_def (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    koranyiLength γ = (koranyiELength γ).toReal := by rfl
/-- Nonnegativity of `koranyiLength γ`. -/
theorem koranyiLength_nonneg (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : 0 ≤ koranyiLength γ :=
  ENNReal.toReal_nonneg
/-- Constant curves have zero extended Korányi length on `[0, 1]`. -/
@[simp] theorem koranyiELength_const (p : EuclideanSpace ℝ (Fin 3)) :
    koranyiELength (fun _ ↦ p) = 0 := by simp [koranyiELength_def, eVariationOn]
/-- Constant curves have zero real Korányi length on `[0, 1]`. -/
@[simp] theorem koranyiLength_const (p : EuclideanSpace ℝ (Fin 3)) :
    koranyiLength (fun _ ↦ p) = 0 := by simp [koranyiLength_def]
/-- Endpoint distance lower bound `ENNReal.ofReal (koranyiDist (γ 0) (γ 1)) ≤ koranyiELength γ`
for every curve `γ` on `[0, 1]`. -/
theorem ofReal_koranyiDist_le_koranyiELength (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    ENNReal.ofReal (koranyiDist (γ 0) (γ 1)) ≤ koranyiELength γ := by
  rw [← edist_toHeisenbergKoranyi, edist_comm, koranyiELength_def]
  exact eVariationOn.edist_le (toHeisenbergKoranyi ∘ γ) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
/-- Real endpoint distance lower bound `koranyiDist (γ 0) (γ 1) ≤ koranyiLength γ` whenever
`koranyiELength γ ≠ ⊤`. -/
theorem koranyiDist_le_koranyiLength {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hfin : koranyiELength γ ≠ ⊤) : koranyiDist (γ 0) (γ 1) ≤ koranyiLength γ := by
  rw [koranyiLength_def, ← ENNReal.toReal_ofReal (koranyiDist_nonneg (γ 0) (γ 1))]
  exact ENNReal.toReal_mono hfin (ofReal_koranyiDist_le_koranyiELength γ)

end Papers.arxiv_2211_04412
