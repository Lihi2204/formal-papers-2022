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

public import Papers.arxiv_2205_04337.Defs
public import PaperLib.NumericalAnalysis.FiniteElement.BrambleHilbert
public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Conforming `P₁` Finite Element Space and Ritz Projection on `(0, l)`

Spatial finite element discretization of `arXiv:2205.04337v1` (Section 4, `main.tex:537-540`, and
Section 5, `main.tex:647-653`) under standard Lean axioms: uniform `s`-cell mesh (`meshStep`,
`meshNode`), continuous `H₀¹(0, l)` evaluation (`h10RepL`, `h10RepFun`), interior hat basis
`hatBasisH10`, `(s - 1)`-dimensional `P₁` space `femSubspace` (`S_h^0`), nodal interpolant
`femInterpH10`, Ritz projection `ritzProjL` (`P_h^0`), exact 1D identity
`ritzProjL_eq_femInterpH10`, `H₀¹` stability, and `O(h)` / `O(h²)` error bounds.

## Main declarations

- `Papers.«arxiv-2205.04337».meshStep`, `meshNode`, `h10RepL`, `h10RepFun`, `hatBasisH10`.
- `Papers.«arxiv-2205.04337».femSubspace`, `femBasis`, `finrank_femSubspace`, `femInterpH10`,
  `intervalRepresentativeL_femInterpH10`.
- `Papers.«arxiv-2205.04337».ritzProjL`, `ritzProjOntoL`, `ritzProjL_eq_femInterpH10`,
  `h10RepFun_ritzProjL_meshNode`, `norm_h10Grad_ritzProjL_le`, `norm_h10Val_sub_ritzProjL_le`,
  `norm_h10Grad_h20_sub_ritzProjL_le`, `norm_h10Val_h20_sub_ritzProjL_le`.

## Source correspondence

- `main.tex:537-540` (Uniform mesh and `S_h^0`) -> `meshStep`, `meshNode`, `hatBasisH10`,
  `femSubspace`
- `main.tex:647-653` (Ritz projection `P_h^0` and error bounds) -> `ritzProjL`,
  `ritzProjL_eq_femInterpH10`, `h10RepFun_ritzProjL_meshNode`, `norm_h10Grad_ritzProjL_le`,
  `norm_h10Val_sub_ritzProjL_le`, `norm_h10Grad_h20_sub_ritzProjL_le`,
  `norm_h10Val_h20_sub_ritzProjL_le`

## Formalization notes

None. (`main.tex:537` writes `h = 1 / s` alongside `x_s = l`, formalized generally as `h = l / s`.)
-/

public section
noncomputable section
namespace Papers.arxiv_2205_04337

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
attribute [local instance] TauCeti.W1p0.instInnerProductSpace

private lemma isFiniteMeasure_beam (l : ℝ) :
    IsFiniteMeasure (volume.restrict (beamInterval l : Set ℝ)) :=
  ⟨by simp [beamInterval, Real.volume_Ioo]⟩

/-! ### Uniform spatial mesh on `[0, l]` -/

/-- Uniform spatial mesh step `h = l / s` of an `s`-cell partition of `[0, l]`. -/
@[expose] def meshStep (P : PorousCoefficients) (s : ℕ) : ℝ := Real.uniformMeshStep 0 P.l s
theorem meshStep_def (P : PorousCoefficients) (s : ℕ) :
    meshStep P s = Real.uniformMeshStep 0 P.l s := rfl
/-- Explicit quotient formula `meshStep P s = P.l / s`. -/
theorem meshStep_eq (P : PorousCoefficients) (s : ℕ) : meshStep P s = P.l / (s : ℝ) := by
  rw [meshStep_def, Real.uniformMeshStep_def, sub_zero]
/-- Strict positivity `0 < meshStep P s` for `1 ≤ s`. -/
theorem meshStep_pos (P : PorousCoefficients) {s : ℕ} (hs : 1 ≤ s) : 0 < meshStep P s :=
  Real.uniformMeshStep_pos P.l_pos hs
/-- Nonnegativity `0 ≤ meshStep P s` for all `s : ℕ`. -/
theorem meshStep_nonneg (P : PorousCoefficients) (s : ℕ) : 0 ≤ meshStep P s :=
  Real.uniformMeshStep_nonneg P.l_pos.le s

/-- The `j`-th uniform mesh node `x_j = j * (l / s)` on `[0, l]`. -/
@[expose] def meshNode (P : PorousCoefficients) (s j : ℕ) : ℝ := Real.uniformMeshNode 0 P.l s j
theorem meshNode_def (P : PorousCoefficients) (s j : ℕ) :
    meshNode P s j = Real.uniformMeshNode 0 P.l s j := rfl
/-- Explicit formula `meshNode P s j = j * meshStep P s`. -/
theorem meshNode_eq (P : PorousCoefficients) (s j : ℕ) :
    meshNode P s j = (j : ℝ) * meshStep P s := by
  rw [meshNode_def, Real.uniformMeshNode_def, zero_add, meshStep_def]
@[simp] theorem meshNode_zero (P : PorousCoefficients) (s : ℕ) : meshNode P s 0 = 0 :=
  Real.uniformMeshNode_zero 0 P.l s
@[simp] theorem meshNode_succ_sub (P : PorousCoefficients) (s j : ℕ) :
    meshNode P s (j + 1) - meshNode P s j = meshStep P s := Real.uniformMeshNode_succ_sub 0 P.l s j
/-- Right endpoint identity `xₛ = l` for `s ≠ 0`. -/
theorem meshNode_self (P : PorousCoefficients) {s : ℕ} (hs : s ≠ 0) : meshNode P s s = P.l :=
  Real.uniformMeshNode_self 0 P.l hs
/-- Monotonicity of uniform mesh nodes `x_j ≤ x_k` for `j ≤ k`. -/
theorem meshNode_mono (P : PorousCoefficients) (s : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    meshNode P s j ≤ meshNode P s k := Real.uniformMeshNode_mono P.l_pos.le s hjk
/-- Strict monotonicity of uniform mesh nodes `x_j < x_k` for `1 ≤ s` and `j < k`. -/
theorem meshNode_strictMono (P : PorousCoefficients) {s : ℕ} (hs : 1 ≤ s) {j k : ℕ} (hjk : j < k) :
    meshNode P s j < meshNode P s k := Real.uniformMeshNode_strictMono P.l_pos hs hjk
/-- Every grid node `x_j` with `j ≤ s` (`1 ≤ s`) belongs to `[0, l]`. -/
theorem meshNode_mem_Icc (P : PorousCoefficients) {s j : ℕ} (hs : 1 ≤ s) (hj : j ≤ s) :
    meshNode P s j ∈ Icc 0 P.l :=
  ⟨(meshNode_zero P s).symm.trans_le (meshNode_mono P s (Nat.zero_le j)),
   (meshNode_mono P s hj).trans_eq (meshNode_self P (by omega))⟩

private lemma meshCell_integral_congr_ae (P : PorousCoefficients) {s j : ℕ} (hs : 1 ≤ s)
    (hj : j + 1 ≤ s) {f g : ℝ → ℝ} (hfg : f =ᵐ[volume.restrict (Ioo 0 P.l)] g) :
    ∫ x in meshNode P s j..meshNode P s (j + 1), f x =
      ∫ x in meshNode P s j..meshNode P s (j + 1), g x := by
  have ha0 := (meshNode_mem_Icc P hs (by omega : j ≤ s)).1
  have hbl := (meshNode_mem_Icc P hs hj).2
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hfg,
    volume.ae_ne (meshNode P s (j + 1))] with x hx hxne hxI
  rw [uIoc_of_le (meshNode_mono P s (Nat.le_succ j))] at hxI
  exact hx ⟨ha0.trans_lt hxI.1, (lt_of_le_of_ne hxI.2 hxne).trans_le hbl⟩

/-! ### Canonical continuous representative on `BeamH10` -/

/-- Continuous linear map sending `u ∈ H₀¹(0, l)` to its continuous representative on `[0, l]`. -/
@[expose] def h10RepL {l : ℝ} (hl : 0 < l) : BeamH10 l →L[ℝ] C(Icc 0 l, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL (p := 2) hl).comp
    (TauCeti.w1p0Submodule volume (beamInterval l) 2).toSubmodule.subtypeL
@[simp] theorem h10RepL_apply {l : ℝ} (hl : 0 < l) (u : BeamH10 l) (t : Icc 0 l) :
    h10RepL hl u t = TauCeti.W1p.intervalRepresentativeL hl (u : BeamH1 l) t := rfl

/-- Canonical continuous representative of `u ∈ H₀¹(0, l)` extended to `ℝ` via `Set.projIcc 0 l`. -/
@[expose] def h10RepFun {l : ℝ} (hl : 0 < l) (u : BeamH10 l) (x : ℝ) : ℝ :=
  h10RepL hl u (projIcc 0 l hl.le x)
theorem h10RepFun_def {l : ℝ} (hl : 0 < l) (u : BeamH10 l) (x : ℝ) :
    h10RepFun hl u x = h10RepL hl u (projIcc 0 l hl.le x) := rfl
/-- On `[0, l]`, `h10RepFun` agrees with `TauCeti.W1p.intervalRepresentativeL`. -/
theorem h10RepFun_of_mem_Icc {l : ℝ} (hl : 0 < l) (u : BeamH10 l) {x : ℝ} (hx : x ∈ Icc 0 l) :
    h10RepFun hl u x = TauCeti.W1p.intervalRepresentativeL hl (u : BeamH1 l) ⟨x, hx⟩ := by
  rw [h10RepFun, projIcc_of_mem hl.le hx, h10RepL_apply]
/-- Continuity of `h10RepFun hl u` on `ℝ`. -/
theorem continuous_h10RepFun {l : ℝ} (hl : 0 < l) (u : BeamH10 l) : Continuous (h10RepFun hl u) :=
  (h10RepL hl u).continuous.comp continuous_projIcc
private lemma h10RepFun_sub {l : ℝ} (hl : 0 < l) (u v : BeamH10 l) (x : ℝ) :
    h10RepFun hl (u - v) x = h10RepFun hl u x - h10RepFun hl v x := by
  simp only [h10RepFun, map_sub, ContinuousMap.sub_apply]
private lemma h10RepFun_smul {l : ℝ} (hl : 0 < l) (c : ℝ) (u : BeamH10 l) (x : ℝ) :
    h10RepFun hl (c • u) x = c * h10RepFun hl u x := by
  simp only [h10RepFun, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
private lemma h10RepFun_sum {ι : Type*} {l : ℝ} (hl : 0 < l) (s : Finset ι) (f : ι → BeamH10 l)
    (x : ℝ) : h10RepFun hl (∑ i ∈ s, f i) x = ∑ i ∈ s, h10RepFun hl (f i) x := by
  induction s using Finset.cons_induction <;> simp [h10RepFun, *]
/-- Left Dirichlet boundary vanishing `(h10RepFun hl u) 0 = 0` for `u ∈ H₀¹(0, l)`. -/
@[simp] theorem h10RepFun_left {l : ℝ} (hl : 0 < l) (u : BeamH10 l) : h10RepFun hl u 0 = 0 := by
  have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hl u.2
  rw [TauCeti.W1p.intervalTraceL_apply] at htr
  rw [h10RepFun_of_mem_Icc hl u (left_mem_Icc.mpr hl.le)]; exact congrArg Prod.fst htr
/-- Right Dirichlet boundary vanishing `(h10RepFun hl u) l = 0` for `u ∈ H₀¹(0, l)`. -/
@[simp] theorem h10RepFun_right {l : ℝ} (hl : 0 < l) (u : BeamH10 l) : h10RepFun hl u l = 0 := by
  have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hl u.2
  rw [TauCeti.W1p.intervalTraceL_apply] at htr
  rw [h10RepFun_of_mem_Icc hl u (right_mem_Icc.mpr hl.le)]; exact congrArg Prod.snd htr
/-- Almost everywhere on `(0, l)`, `h10ValL l u` agrees with `h10RepFun hl u`. -/
theorem h10ValL_ae_eq_h10RepFun {l : ℝ} (hl : 0 < l) (u : BeamH10 l) :
    (h10ValL l u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)] h10RepFun hl u := by
  rw [h10ValL_apply]
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hl (u : BeamH1 l)] with t ht
  rw [ht, h10RepFun, h10RepL_apply]
/-- Fundamental theorem of calculus on `[0, l]` for `u ∈ H₀¹(0, l)`. -/
theorem integral_h10GradL_eq_sub_h10RepFun {l : ℝ} (hl : 0 < l) (u : BeamH10 l)
    {a b : ℝ} (ha : a ∈ Icc 0 l) (hb : b ∈ Icc 0 l) :
    ∫ x in a..b, h10GradL l u x = h10RepFun hl u b - h10RepFun hl u a := by
  rw [h10GradL_apply, h10RepFun_of_mem_Icc hl u ha, h10RepFun_of_mem_Icc hl u hb]
  exact TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hl (u : BeamH1 l) ⟨a, ha⟩
    ⟨b, hb⟩

/-! ### Conforming `P₁` interior hat basis functions in `BeamH10` -/

/-- Piecewise-constant weak derivative of the `i`-th interior hat function (`i : Fin (s - 1)`),
taking value `+1 / h` on `(x_i, x_{i+1})`, `-1 / h` on `(x_{i+1}, x_{i+2})`, and `0` elsewhere. -/
@[expose] def hatSlopeFun (P : PorousCoefficients) (s : ℕ) (i : Fin (s - 1)) (x : ℝ) : ℝ :=
  if x ∈ Ioo (meshNode P s i.1) (meshNode P s (i.1 + 1)) then (meshStep P s)⁻¹
  else if x ∈ Ioo (meshNode P s (i.1 + 1)) (meshNode P s (i.1 + 2)) then -(meshStep P s)⁻¹ else 0
theorem hatSlopeFun_def (P : PorousCoefficients) (s : ℕ) (i : Fin (s - 1)) (x : ℝ) :
    hatSlopeFun P s i x =
      if x ∈ Ioo (meshNode P s i.1) (meshNode P s (i.1 + 1)) then (meshStep P s)⁻¹
      else if x ∈ Ioo (meshNode P s (i.1 + 1)) (meshNode P s (i.1 + 2)) then -(meshStep P s)⁻¹
      else 0 := rfl
private lemma hatSlopeFun_eq_sub_indicator (P : PorousCoefficients) (s : ℕ) (i : Fin (s - 1))
    (x : ℝ) : hatSlopeFun P s i x =
      (Ioo (meshNode P s i.1) (meshNode P s (i.1 + 1))).indicator (fun _ ↦ (meshStep P s)⁻¹) x -
      (Ioo (meshNode P s (i.1 + 1)) (meshNode P s (i.1 + 2))).indicator
        (fun _ ↦ (meshStep P s)⁻¹) x := by
  by_cases h1 : x ∈ Ioo (meshNode P s i.1) (meshNode P s (i.1 + 1))
  · simp [hatSlopeFun, h1, show x ∉ Ioo (meshNode P s (i.1 + 1)) (meshNode P s (i.1 + 2)) from
      fun hx2 ↦ lt_irrefl _ (h1.2.trans hx2.1)]
  · by_cases h2 : x ∈ Ioo (meshNode P s (i.1 + 1)) (meshNode P s (i.1 + 2)) <;>
      simp [hatSlopeFun, h1, h2]
private lemma memLp_hatSlopeFun (P : PorousCoefficients) (s : ℕ) (i : Fin (s - 1)) :
    MemLp (hatSlopeFun P s i) 2 (volume.restrict (beamInterval P.l : Set ℝ)) := by
  have := isFiniteMeasure_beam P.l
  have hmeas : Measurable (hatSlopeFun P s i) := Measurable.ite measurableSet_Ioo measurable_const
    (Measurable.ite measurableSet_Ioo measurable_const measurable_const)
  refine MemLp.of_bound hmeas.aestronglyMeasurable (meshStep P s)⁻¹ (ae_of_all _ fun x ↦ ?_)
  dsimp only [hatSlopeFun]; have hnonneg := inv_nonneg.mpr (meshStep_nonneg P s)
  split_ifs
  · rw [Real.norm_of_nonneg hnonneg]
  · rw [norm_neg, Real.norm_of_nonneg hnonneg]
  · simpa using hnonneg
private lemma memLp_hatBasisFun (P : PorousCoefficients) (s j : ℕ) :
    MemLp (Real.hatBasisFun 0 P.l s j) 2 (volume.restrict (beamInterval P.l : Set ℝ)) := by
  have := isFiniteMeasure_beam P.l
  refine MemLp.of_bound (Real.continuous_hatBasisFun 0 P.l s j).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.hatBasisFun_nonneg 0 P.l s j x)]
  exact Real.hatBasisFun_le_one P.l_pos.le s j x
private lemma integral_hatSlopeFun_eq_hatBasisFun (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (i : Fin (s - 1)) {t : ℝ} (ht : 0 ≤ t) :
    ∫ r in (0 : ℝ)..t, hatSlopeFun P s i r = Real.hatBasisFun 0 P.l s (i.1 + 1) t := by
  have hs1 : 1 ≤ s := (by omega); set a := meshNode P s i.1; set h := meshStep P s
  have hh_pos : 0 < h := meshStep_pos P hs1
  have ha0 : 0 ≤ a := (meshNode_mem_Icc P hs1 (by omega)).1
  have hn1 : meshNode P s (i.1 + 1) = a + h := by linarith [meshNode_succ_sub P s i.1]
  have hn2 : meshNode P s (i.1 + 2) = a + 2 * h := by linarith [meshNode_succ_sub P s (i.1 + 1)]
  have hint_ind (u v : ℝ) (hu : 0 ≤ u) :
      ∫ r in (0 : ℝ)..t, (Ioo u v).indicator (fun _ ↦ h⁻¹) r = h⁻¹ * max (min v t - u) 0 := by
    rw [intervalIntegral.integral_of_le ht, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      setIntegral_indicator measurableSet_Ioo, Ioo_inter_Ioo, max_eq_right hu, min_comm t v,
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, mul_comm]
  have hi (u v : ℝ) : IntervalIntegrable ((Ioo u v).indicator fun _ ↦ h⁻¹) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
      ((integrableOn_const (by simp)).indicator measurableSet_Ioo)
  have ha1_eq : Real.uniformMeshNode 0 P.l s (i.1 + 1) = a + h := hn1
  rw [show hatSlopeFun P s i = fun r ↦ (Ioo a (a + h)).indicator (fun _ ↦ h⁻¹) r -
      (Ioo (a + h) (a + 2 * h)).indicator (fun _ ↦ h⁻¹) r by
        ext r; rw [hatSlopeFun_eq_sub_indicator, hn1, hn2],
    intervalIntegral.integral_sub (hi a (a + h)) (hi (a + h) (a + 2 * h)),
    hint_ind a (a + h) ha0, hint_ind (a + h) (a + 2 * h) (by linarith),
    Real.hatBasisFun_def, ha1_eq, show Real.uniformMeshStep 0 P.l s = h from rfl, ← mul_sub]
  have hpw : max (min (a + h) t - a) 0 - max (min (a + 2 * h) t - (a + h)) 0 =
      max 0 (h - |t - (a + h)|) := by
    rcases le_or_gt t a with hta | hta
    · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
        max_eq_right (by linarith), abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
    · rcases le_or_gt t (a + h) with ht1 | ht1
      · rw [min_eq_right ht1, max_eq_left (by linarith), min_eq_right (by linarith),
          max_eq_right (by linarith), abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
      · rcases le_or_gt t (a + 2 * h) with ht2 | ht2
        · rw [min_eq_left ht1.le, max_eq_left (by linarith), min_eq_right ht2,
            max_eq_left (by linarith), abs_of_pos (by linarith), max_eq_right (by linarith)]; ring
        · rw [min_eq_left ht1.le, max_eq_left (by linarith), min_eq_left ht2.le,
            max_eq_left (by linarith), abs_of_pos (by linarith), max_eq_left (by linarith)]; ring
  rw [hpw]; rcases le_total 0 (h - |t - (a + h)|) with hpos | hneg
  · rw [max_eq_right hpos, max_eq_right (by rw [sub_nonneg, div_le_one hh_pos]; linarith)]
    field_simp [hh_pos.ne']
  · rw [max_eq_left hneg, max_eq_left (by rw [sub_nonpos, one_le_div hh_pos]; linarith), mul_zero]
private def hatBasisH1 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (i : Fin (s - 1)) :
    BeamH1 P.l :=
  let hv := memLp_hatBasisFun P s (i.1 + 1); let hg := memLp_hatSlopeFun P s i
  TauCeti.W1p.mk (hv.toLp (Real.hatBasisFun 0 P.l s (i.1 + 1))) (hg.toLp (hatSlopeFun P s i)) <| by
    have := isFiniteMeasure_beam P.l
    have hline : TauCeti.HasWeakLineDerivOn volume (beamInterval P.l)
        (Real.hatBasisFun 0 P.l s (i.1 + 1)) (hatSlopeFun P s i) 1 := by
      refine (TauCeti.hasWeakLineDerivOn_intervalIntegral_left
        (hg.integrable (by norm_num))).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact integral_hatSlopeFun_eq_hatBasisFun P hs i ht.1.le
    refine TauCeti.hasWeakFDerivOn_iff.mpr fun v ↦ ?_
    have hv_line := hline.smul_direction v; simp only [smul_eq_mul, mul_one] at hv_line
    refine (hv_line.congr_ae hv.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, hx, innerSL_apply_apply, RCLike.inner_apply,
      conj_trivial]
private lemma hatBasisH1_val_ae (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (i : Fin (s - 1)) :
    (TauCeti.W1p.value (hatBasisH1 P hs i) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l)]
      Real.hatBasisFun 0 P.l s (i.1 + 1) := by
  rw [hatBasisH1, TauCeti.W1p.value_mk]; exact (memLp_hatBasisFun P s (i.1 + 1)).coeFn_toLp
private lemma hatBasisH1_grad_ae (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (i : Fin (s - 1)) :
    (TauCeti.W1p.gradient (hatBasisH1 P hs i) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l)]
      hatSlopeFun P s i := by
  rw [hatBasisH1, TauCeti.W1p.gradient_mk]; exact (memLp_hatSlopeFun P s i).coeFn_toLp

/-- The `i`-th interior piecewise-linear hat basis function (`i : Fin (s - 1)`, centered at
`x_{i+1}`) embedded as a conforming element of `H₀¹(0, l)` (`BeamH10 P.l`). -/
def hatBasisH10 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (i : Fin (s - 1)) : BeamH10 P.l :=
  ⟨hatBasisH1 P hs i, by
    change hatBasisH1 P hs i ∈ TauCeti.w1p0Submodule volume ⟨Ioo 0 P.l, isOpen_Ioo⟩ 2
    rw [TauCeti.W1p.mem_w1p0Submodule_Ioo_iff (by norm_num) P.l_pos]
    have hg_unres := (ae_restrict_iff' measurableSet_Ioo).mp (hatBasisH1_grad_ae P hs i)
    refine ⟨?_, ?_⟩
    · filter_upwards [hatBasisH1_val_ae P hs i, ae_restrict_mem measurableSet_Ioo] with t ht htI
      rw [ht, ← integral_hatSlopeFun_eq_hatBasisFun P hs i htI.1.le]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hg_unres] with r hr hrI
      rw [uIoc_of_le htI.1.le] at hrI; exact (hr ⟨hrI.1, hrI.2.trans_lt htI.2⟩).symm
    · have hcongr : ∫ r in (0 : ℝ)..P.l, TauCeti.W1p.gradient (hatBasisH1 P hs i) r =
          ∫ r in (0 : ℝ)..P.l, hatSlopeFun P s i r := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hg_unres, volume.ae_ne P.l] with r hr hrne hrI
        rw [uIoc_of_le P.l_pos.le] at hrI; exact hr ⟨hrI.1, lt_of_le_of_ne hrI.2 hrne⟩
      have hzero : Real.hatBasisFun 0 P.l s (i.1 + 1) P.l = 0 := by
        nth_rw 2 [(Real.uniformMeshNode_self 0 P.l (by omega : s ≠ 0)).symm]
        exact Real.hatBasisFun_node_of_ne P.l_pos (by omega : 1 ≤ s) (by omega)
      rw [hcongr, integral_hatSlopeFun_eq_hatBasisFun P hs i P.l_pos.le, hzero]⟩
/-- Almost everywhere on `(0, l)`, `h10ValL P.l (hatBasisH10 P hs i)` equals `Real.hatBasisFun`. -/
theorem h10ValL_hatBasisH10_ae (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (i : Fin (s - 1)) :
    (h10ValL P.l (hatBasisH10 P hs i) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l)]
      Real.hatBasisFun 0 P.l s (i.1 + 1) := by
  rw [h10ValL_apply]; exact hatBasisH1_val_ae P hs i
/-- Almost everywhere on `(0, l)`, `h10GradL P.l (hatBasisH10 P hs i)` equals `hatSlopeFun`. -/
theorem h10GradL_hatBasisH10_ae (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (i : Fin (s - 1)) :
    (h10GradL P.l (hatBasisH10 P hs i) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l)]
      hatSlopeFun P s i := by
  rw [h10GradL_apply]; exact hatBasisH1_grad_ae P hs i
/-- On `[0, l]`, `intervalRepresentativeL` of `hatBasisH10 P hs i` equals `Real.hatBasisFun`. -/
theorem intervalRepresentativeL_hatBasisH10 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (i : Fin (s - 1)) (t : Icc 0 P.l) :
    TauCeti.W1p.intervalRepresentativeL P.l_pos (hatBasisH10 P hs i : BeamH1 P.l) t =
      Real.hatBasisFun 0 P.l s (i.1 + 1) t.1 := by
  let w : C(Icc 0 P.l, ℝ) := ⟨fun r ↦ Real.hatBasisFun 0 P.l s (i.1 + 1) r.1,
    (Real.continuous_hatBasisFun 0 P.l s (i.1 + 1)).comp continuous_subtype_val⟩
  have heq : TauCeti.W1p.intervalRepresentativeL P.l_pos (hatBasisH10 P hs i : BeamH1 P.l) = w := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff P.l_pos _ w).2
    filter_upwards [h10ValL_hatBasisH10_ae P hs i, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [← h10ValL_apply, hx]; simp [w, projIcc_of_mem P.l_pos.le (Ioo_subset_Icc_self hxI)]
  exact congrArg (fun f : C(Icc 0 P.l, ℝ) ↦ f t) heq
/-- Globally on `ℝ`, `h10RepFun` of `hatBasisH10 P hs i` equals `Real.hatBasisFun`. -/
@[simp] theorem h10RepFun_hatBasisH10 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (i : Fin (s - 1)) (x : ℝ) :
    h10RepFun P.l_pos (hatBasisH10 P hs i) x = Real.hatBasisFun 0 P.l s (i.1 + 1) x := by
  have hs1 : 1 ≤ s := by omega
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [h10RepFun, projIcc_of_le_left P.l_pos.le hx0.le, h10RepL_apply,
      intervalRepresentativeL_hatBasisH10]
    have h0 : 0 ≤ Real.uniformMeshNode 0 P.l s i.1 := by
      rw [← meshNode_def, ← meshNode_zero P s]; exact meshNode_mono P s (Nat.zero_le _)
    rw [Real.hatBasisFun_eq_zero_of_le_pred P.l_pos hs1 (j := i.1 + 1) (by omega) h0,
      Real.hatBasisFun_eq_zero_of_le_pred P.l_pos hs1 (j := i.1 + 1) (by omega) (hx0.le.trans h0)]
  · rcases le_or_gt x P.l with hxl | hxl
    · rw [h10RepFun_of_mem_Icc P.l_pos _ ⟨hx0, hxl⟩, intervalRepresentativeL_hatBasisH10]
    · rw [h10RepFun, projIcc_of_right_le P.l_pos.le hxl.le, h10RepL_apply,
        intervalRepresentativeL_hatBasisH10]
      have hl : Real.uniformMeshNode 0 P.l s (i.1 + 2) ≤ P.l := by
        rw [← meshNode_def, ← meshNode_self P (by omega : s ≠ 0)]
        exact meshNode_mono P s (by omega)
      rw [Real.hatBasisFun_eq_zero_of_succ_le P.l_pos hs1 (i.1 + 1) hl,
        Real.hatBasisFun_eq_zero_of_succ_le P.l_pos hs1 (i.1 + 1) (hl.trans hxl.le)]
private lemma inner_h10Grad_hatBasisH10_eq (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (v : BeamH10 P.l) (i : Fin (s - 1)) :
    ⟪h10GradL P.l v, h10GradL P.l (hatBasisH10 P hs i)⟫_ℝ = (meshStep P s)⁻¹ *
      ((h10RepFun P.l_pos v (meshNode P s (i.1 + 1)) - h10RepFun P.l_pos v (meshNode P s i.1)) -
       (h10RepFun P.l_pos v (meshNode P s (i.1 + 2)) -
         h10RepFun P.l_pos v (meshNode P s (i.1 + 1)))) := by
  have hs1 : 1 ≤ s := (by omega); have := isFiniteMeasure_beam P.l; let g := h10GradL P.l v
  have hg_int : IntegrableOn (g : ℝ → ℝ) (Ioo 0 P.l) volume := (Lp.memLp g).integrable (by norm_num)
  let I₁ := Ioo (meshNode P s i.1) (meshNode P s (i.1 + 1))
  let I₂ := Ioo (meshNode P s (i.1 + 1)) (meshNode P s (i.1 + 2))
  have hI₁ : I₁ ⊆ Ioo 0 P.l := fun x hx ↦ ⟨(meshNode_mem_Icc P hs1 (by omega)).1.trans_lt hx.1,
    hx.2.trans_le (meshNode_mem_Icc P hs1 (by omega)).2⟩
  have hI₂ : I₂ ⊆ Ioo 0 P.l := fun x hx ↦ ⟨(meshNode_mem_Icc P hs1 (by omega)).1.trans_lt hx.1,
    hx.2.trans_le (meshNode_mem_Icc P hs1 (by omega)).2⟩
  have hcongr : ⟪g, h10GradL P.l (hatBasisH10 P hs i)⟫_ℝ = ∫ x in Ioo 0 P.l,
      ((meshStep P s)⁻¹ * I₁.indicator (g : ℝ → ℝ) x -
        (meshStep P s)⁻¹ * I₂.indicator (g : ℝ → ℝ) x) := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [h10GradL_hatBasisH10_ae P hs i] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx]
    by_cases hx1 : x ∈ I₁
    · simp [hatSlopeFun, I₁, I₂, hx1, show x ∉ I₂ from fun h2 ↦ lt_irrefl _ (hx1.2.trans h2.1)]
    · by_cases hx2 : x ∈ I₂ <;> simp [hatSlopeFun, I₁, I₂, hx1, hx2, neg_mul]
  change ⟪g, h10GradL P.l (hatBasisH10 P hs i)⟫_ℝ = _
  rw [hcongr, integral_sub ((hg_int.indicator measurableSet_Ioo).const_mul _)
      ((hg_int.indicator measurableSet_Ioo).const_mul _), integral_const_mul, integral_const_mul,
    setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hI₁,
    setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hI₂,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (meshNode_mono P s (Nat.le_succ i.1)),
    ← intervalIntegral.integral_of_le (meshNode_mono P s (Nat.le_succ (i.1 + 1))),
    integral_h10GradL_eq_sub_h10RepFun P.l_pos v (meshNode_mem_Icc P hs1 (by omega))
      (meshNode_mem_Icc P hs1 (by omega)),
    integral_h10GradL_eq_sub_h10RepFun P.l_pos v (meshNode_mem_Icc P hs1 (by omega))
      (meshNode_mem_Icc P hs1 (by omega))]; dsimp only [Nat.succ_eq_add_one]; ring
/-- Exact squared `L²(0, l)` norm `‖ψ_i‖_{L²}² = (2 / 3) * h` of each interior hat basis. -/
theorem norm_h10Val_hatBasisH10_sq (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (i : Fin (s - 1)) : ‖h10ValL P.l (hatBasisH10 P hs i)‖ ^ 2 = (2 / 3 : ℝ) * meshStep P s := by
  have hs1 : 1 ≤ s := (by omega); set a := meshNode P s i.1; set h := meshStep P s
  have hh_pos : 0 < h := meshStep_pos P hs1; have hh_ne : h ≠ 0 := hh_pos.ne'
  have ha0 : 0 ≤ a := (meshNode_mem_Icc P hs1 (by omega)).1
  have hn1 : meshNode P s (i.1 + 1) = a + h := by linarith [meshNode_succ_sub P s i.1]
  have hn2 : meshNode P s (i.1 + 2) = a + 2 * h := by linarith [meshNode_succ_sub P s (i.1 + 1)]
  have ha2l : a + 2 * h ≤ P.l := hn2 ▸ (meshNode_mem_Icc P hs1 (by omega)).2
  let φ := Real.hatBasisFun 0 P.l s (i.1 + 1)
  have hci (u v : ℝ) : IntervalIntegrable (fun x ↦ (φ x) ^ 2) volume u v :=
    ((Real.continuous_hatBasisFun 0 P.l s (i.1 + 1)).pow 2).intervalIntegrable u v
  have hnorm_int : ‖h10ValL P.l (hatBasisH10 P hs i)‖ ^ 2 = ∫ x in Ioo 0 P.l, (φ x) ^ 2 := by
    rw [h10ValL_apply, ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
    exact integral_congr_ae ((h10ValL_hatBasisH10_ae P hs i).mono fun x hx ↦ by
      dsimp only; rw [← h10ValL_apply, hx])
  rw [hnorm_int, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le P.l_pos.le,
    ← intervalIntegral.integral_add_adjacent_intervals (b := a) (hci _ _) (hci _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := a) (b := a + h) (hci _ _) (hci _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := a + h) (b := a + 2 * h)
      (hci _ _) (hci _ _)]
  have ha1_eq : Real.uniformMeshNode 0 P.l s (i.1 + 1) = a + h := hn1
  have hh_eq : Real.uniformMeshStep 0 P.l s = h := rfl
  have i0 : ∫ x in (0 : ℝ)..a, (φ x) ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
      rw [uIcc_of_le ha0] at hx; dsimp only [φ]
      rw [Real.hatBasisFun_eq_zero_of_le_pred P.l_pos hs1 (j := i.1 + 1) (by omega) hx.2]; ring,
      intervalIntegral.integral_zero]
  have i3 : ∫ x in (a + 2 * h)..P.l, (φ x) ^ 2 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
      rw [uIcc_of_le ha2l] at hx; dsimp only [φ]
      rw [Real.hatBasisFun_eq_zero_of_succ_le P.l_pos hs1 (i.1 + 1)
        (by rw [← meshNode_def]; exact hn2.trans_le hx.1)]; ring, intervalIntegral.integral_zero]
  have i1 : ∫ x in a..(a + h), (φ x) ^ 2 = ∫ x in a..(a + h), ((x - a) / h) ^ 2 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le (by linarith)] at hx; dsimp only [φ]
      rw [Real.hatBasisFun_def, ha1_eq, hh_eq, abs_of_nonpos (by linarith [hx.2]),
        show 1 - -(x - (a + h)) / h = (x - a) / h by
          rw [eq_div_iff hh_ne]; linarith [div_mul_cancel₀ (-(x - (a + h))) hh_ne],
        max_eq_right (div_nonneg (by linarith [hx.1]) hh_pos.le)]
  have i2 : ∫ x in (a + h)..(a + 2 * h), (φ x) ^ 2 =
      ∫ x in (a + h)..(a + 2 * h), ((a + 2 * h - x) / h) ^ 2 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le (by linarith)] at hx; dsimp only [φ]
      rw [Real.hatBasisFun_def, ha1_eq, hh_eq, abs_of_nonneg (by linarith [hx.1]),
        show 1 - (x - (a + h)) / h = (a + 2 * h - x) / h by
          rw [eq_div_iff hh_ne]; linarith [div_mul_cancel₀ (x - (a + h)) hh_ne],
        max_eq_right (div_nonneg (by linarith [hx.2]) hh_pos.le)]
  rw [i0, i1, i2, i3, zero_add, add_zero,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ (t - a) ^ 3 / (3 * h ^ 2))
      (fun x _ ↦ by convert (((hasDerivAt_id' x).sub_const a).pow 3).div_const (3 * h ^ 2) using 1
                    field_simp [hh_ne]; ring)
      ((by fun_prop : Continuous fun x ↦ ((x - a) / h) ^ 2).intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ -((a + 2 * h - t) ^ 3) / (3 * h ^ 2))
      (fun x _ ↦ by convert ((((hasDerivAt_id' x).const_sub (a + 2 * h)).pow 3).neg).div_const
                      (3 * h ^ 2) using 1; field_simp [hh_ne]; ring)
      ((by fun_prop : Continuous fun x ↦ ((a + 2 * h - x) / h) ^ 2).intervalIntegrable _ _)]
  field_simp [hh_ne]; ring
/-- Exact squared `H₀¹` seminorm `‖ψ_{i,x}‖_{L²}² = 2 / h` of each interior hat basis function. -/
theorem norm_h10Grad_hatBasisH10_sq (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (i : Fin (s - 1)) : ‖h10GradL P.l (hatBasisH10 P hs i)‖ ^ 2 = 2 / meshStep P s := by
  rw [← real_inner_self_eq_norm_sq, inner_h10Grad_hatBasisH10_eq]
  simp only [h10RepFun_hatBasisH10, meshNode_def, Real.hatBasisFun_node_self,
    Real.hatBasisFun_node_of_ne P.l_pos (by omega : 1 ≤ s) (by omega : i.1 + 1 ≠ i.1),
    Real.hatBasisFun_node_of_ne P.l_pos (by omega : 1 ≤ s) (by omega : i.1 + 1 ≠ i.1 + 2)]; ring

/-! ### Conforming `P₁` subspace `femSubspace` (`S_h^0`) and nodal interpolant `femInterpH10` -/

/-- Linear independence of the `s - 1` interior hat basis functions in `BeamH10 P.l`. -/
theorem linearIndependent_hatBasisH10 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    LinearIndependent ℝ (hatBasisH10 P hs) := by
  rw [Fintype.linearIndependent_iff]; intro c hc k
  have heval := congrArg (fun u ↦ h10RepFun P.l_pos u (meshNode P s (k.1 + 1))) hc
  have h0 : h10RepFun P.l_pos (0 : BeamH10 P.l) (meshNode P s (k.1 + 1)) = 0 := by simp [h10RepFun]
  rw [h0, h10RepFun_sum] at heval
  have hsum : (∑ i : Fin (s - 1),
      h10RepFun P.l_pos (c i • hatBasisH10 P hs i) (meshNode P s (k.1 + 1))) = c k := by
    rw [Finset.sum_eq_single k]
    · rw [h10RepFun_smul, h10RepFun_hatBasisH10, meshNode_def, Real.hatBasisFun_node_self, mul_one]
    · intro i _ hik; rw [h10RepFun_smul, h10RepFun_hatBasisH10, meshNode_def,
        Real.hatBasisFun_node_of_ne P.l_pos (by omega) (by have := Fin.val_ne_of_ne hik; omega),
        mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_univ k) hnot
  linarith
/-- Conforming `P₁` finite element subspace `S_h^0 ⊂ H₀¹(0, l)` spanned by `hatBasisH10 P hs`. -/
def femSubspace (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    Submodule ℝ (BeamH10 P.l) := Submodule.span ℝ (Set.range (hatBasisH10 P hs))
theorem femSubspace_def (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    femSubspace P hs = Submodule.span ℝ (Set.range (hatBasisH10 P hs)) := by rfl
@[simp] theorem hatBasisH10_mem_femSubspace (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (i : Fin (s - 1)) : hatBasisH10 P hs i ∈ femSubspace P hs := Submodule.subset_span ⟨i, rfl⟩
/-- `femSubspace P hs` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalFemSubspace (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    FiniteDimensional ℝ ↥(femSubspace P hs) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range (hatBasisH10 P hs))
/-- `femSubspace P hs` is a complete subspace of `BeamH10 P.l`. -/
instance instCompleteSpaceFemSubspace (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    CompleteSpace ↥(femSubspace P hs) := FiniteDimensional.completeSpace ℝ ↥(femSubspace P hs)
/-- Canonical nodal hat basis of `femSubspace P hs`. -/
def femBasis (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    Module.Basis (Fin (s - 1)) ℝ ↥(femSubspace P hs) :=
  Module.Basis.span (linearIndependent_hatBasisH10 P hs)
@[simp] theorem coe_femBasis_apply (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (i : Fin (s - 1)) :
    (femBasis P hs i : BeamH10 P.l) = hatBasisH10 P hs i :=
  congrArg Subtype.val (Module.Basis.span_apply (linearIndependent_hatBasisH10 P hs) i)
/-- Exact dimension `finrank ℝ (femSubspace P hs) = s - 1`. -/
@[simp] theorem finrank_femSubspace (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    Module.finrank ℝ ↥(femSubspace P hs) = s - 1 := by
  rw [Module.finrank_eq_card_basis (femBasis P hs), Fintype.card_fin]
/-- Continuous linear nodal `P₁` interpolation operator `I_h : H₀¹(0, l) →L[ℝ] H₀¹(0, l)`. -/
def femInterpH10 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    BeamH10 P.l →L[ℝ] BeamH10 P.l :=
  ∑ i : Fin (s - 1), ((ContinuousMap.evalCLM ℝ ⟨meshNode P s (i.1 + 1),
    meshNode_mem_Icc P (by omega) (by omega)⟩).comp (h10RepL P.l_pos)).smulRight
    (hatBasisH10 P hs i)
/-- Explicit nodal sum expansion of `femInterpH10 P hs u`. -/
theorem femInterpH10_apply (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (u : BeamH10 P.l) :
    femInterpH10 P hs u =
      ∑ i : Fin (s - 1), h10RepFun P.l_pos u (meshNode P s (i.1 + 1)) • hatBasisH10 P hs i := by
  rw [femInterpH10, sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousMap.evalCLM_apply, h10RepL_apply,
    ← h10RepFun_of_mem_Icc P.l_pos u (meshNode_mem_Icc P (by omega) (by omega))]
@[simp] theorem femInterpH10_mem (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (u : BeamH10 P.l) :
    femInterpH10 P hs u ∈ femSubspace P hs := by
  rw [femInterpH10_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hatBasisH10_mem_femSubspace P hs i)
/-- Extended continuous representative of `femInterpH10` equals `Real.globalP1Interp`. -/
theorem h10RepFun_femInterpH10 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (u : BeamH10 P.l)
    (x : ℝ) : h10RepFun P.l_pos (femInterpH10 P hs u) x =
      Real.globalP1Interp 0 P.l s (h10RepFun P.l_pos u) x := by
  rw [femInterpH10_apply, h10RepFun_sum, Real.globalP1Interp_def]
  refine Finset.sum_bij (fun (i : Fin (s - 1)) _ ↦ i.1 + 1)
    (fun i _ ↦ Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) (fun i _ j _ hij ↦ Fin.ext (by omega))
    (fun k hk ↦ ⟨⟨k - 1, by rw [Finset.mem_Ioo] at hk; omega⟩, Finset.mem_univ _,
      by rw [Finset.mem_Ioo] at hk; dsimp; omega⟩)
    (fun i _ ↦ by rw [h10RepFun_smul, h10RepFun_hatBasisH10, meshNode_def])
/-- On `[0, l]`, `intervalRepresentativeL` of `femInterpH10 P hs u` equals `Real.globalP1Interp`
applied to `intervalRepresentativeL P.l_pos u ∘ projIcc 0 P.l P.l_pos.le`. -/
theorem intervalRepresentativeL_femInterpH10 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u : BeamH10 P.l) (t : Icc 0 P.l) :
    TauCeti.W1p.intervalRepresentativeL P.l_pos (femInterpH10 P hs u : BeamH1 P.l) t =
      Real.globalP1Interp 0 P.l s (fun x ↦ TauCeti.W1p.intervalRepresentativeL P.l_pos
        (u : BeamH1 P.l) (projIcc 0 P.l P.l_pos.le x)) t.1 := by
  rw [← h10RepFun_of_mem_Icc P.l_pos _ t.2, h10RepFun_femInterpH10]; rfl
/-- Exact nodal interpolation `(I_h u)(x_j) = u(x_j)` at every grid node `0 ≤ j ≤ s`. -/
theorem h10RepFun_femInterpH10_meshNode (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u : BeamH10 P.l) {j : ℕ} (hj : j ≤ s) :
    h10RepFun P.l_pos (femInterpH10 P hs u) (meshNode P s j) =
      h10RepFun P.l_pos u (meshNode P s j) := by
  rw [h10RepFun_femInterpH10]
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj0
  · rw [meshNode_zero, Real.globalP1Interp_left P.l_pos s, h10RepFun_left]
  · rcases eq_or_lt_of_le hj with rfl | hjs
    · rw [meshNode_self P (by omega), Real.globalP1Interp_right P.l_pos j, h10RepFun_right]
    · rw [meshNode_def, Real.globalP1Interp_node P.l_pos hj0 hjs]

/-! ### Ritz projection `ritzProjL` (`P_h^0`) and exact 1D nodal identity -/

/-- Symmetric Dirichlet bilinear form `B(u, v) = ⟪u_x, v_x⟫_{L²(0, l)}` on `BeamH10 P.l`. -/
def dirichletBilin (P : PorousCoefficients) : BeamH10 P.l →L[ℝ] BeamH10 P.l →L[ℝ] ℝ :=
  (innerSL ℝ (E := BeamL2 P.l)).bilinearComp (h10GradL P.l) (h10GradL P.l)
@[simp] theorem dirichletBilin_apply (P : PorousCoefficients) (u v : BeamH10 P.l) :
    dirichletBilin P u v = ⟪h10GradL P.l u, h10GradL P.l v⟫_ℝ := by
  rw [dirichletBilin, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]
/-- Coercivity of `dirichletBilin P` on `BeamH10 P.l` via Poincaré's inequality. -/
theorem isCoercive_dirichletBilin (P : PorousCoefficients) : IsCoercive (dirichletBilin P) := by
  refine ⟨(1 + poincareConst P.l)⁻¹, inv_pos.mpr (by linarith [poincareConst_pos P.l_pos]),
    fun u ↦ ?_⟩
  rw [dirichletBilin_apply, real_inner_self_eq_norm_sq, inv_mul_eq_div, div_mul_eq_mul_div,
    div_le_iff₀ (by linarith [poincareConst_pos P.l_pos])]
  nlinarith [norm_h10_sq_eq u, norm_h10Val_sq_le_poincareConst P.l_pos u]

/-- The `H₀¹(0, l)` Ritz projection `P_h^0 : H₀¹(0, l) →L[ℝ] H₀¹(0, l)` onto `femSubspace P hs`,
defined via `IsCoercive.galerkinProjector`. -/
def ritzProjL (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    BeamH10 P.l →L[ℝ] BeamH10 P.l :=
  (isCoercive_dirichletBilin P).galerkinProjector (femSubspace P hs)
theorem ritzProjL_def (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    ritzProjL P hs = (isCoercive_dirichletBilin P).galerkinProjector (femSubspace P hs) := by rfl
@[simp] theorem ritzProjL_mem (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (u : BeamH10 P.l) :
    ritzProjL P hs u ∈ femSubspace P hs :=
  (isCoercive_dirichletBilin P).galerkinProjector_mem (femSubspace P hs) u
/-- Codomain-restricted Ritz projection `H₀¹(0, l) →L[ℝ] ↥(femSubspace P hs)`. -/
def ritzProjOntoL (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    BeamH10 P.l →L[ℝ] ↥(femSubspace P hs) :=
  (ritzProjL P hs).codRestrict (femSubspace P hs) (ritzProjL_mem P hs)
@[simp] theorem coe_ritzProjOntoL_apply (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u : BeamH10 P.l) : (ritzProjOntoL P hs u : BeamH10 P.l) = ritzProjL P hs u := by rfl
/-- Defining Ritz variational identity `⟪(P_h^0 u)_x, χ_x⟫ = ⟪u_x, χ_x⟫` for all `χ ∈ S_h^0`. -/
theorem inner_h10Grad_ritzProjL (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (u : BeamH10 P.l)
    {χ : BeamH10 P.l} (hχ : χ ∈ femSubspace P hs) :
    ⟪h10GradL P.l (ritzProjL P hs u), h10GradL P.l χ⟫_ℝ = ⟪h10GradL P.l u, h10GradL P.l χ⟫_ℝ := by
  simpa only [ritzProjL, dirichletBilin_apply] using
    (isCoercive_dirichletBilin P).apply_galerkinProjector_eq (femSubspace P hs) u hχ
/-- Galerkin orthogonality `⟪(u - P_h^0 u)_x, χ_x⟫ = 0` for all `χ ∈ femSubspace P hs`. -/
theorem inner_h10Grad_sub_ritzProjL_eq_zero (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u : BeamH10 P.l) {χ : BeamH10 P.l} (hχ : χ ∈ femSubspace P hs) :
    ⟪h10GradL P.l (u - ritzProjL P hs u), h10GradL P.l χ⟫_ℝ = 0 := by
  simpa only [ritzProjL, dirichletBilin_apply] using
    (isCoercive_dirichletBilin P).apply_sub_galerkinProjector_eq_zero (femSubspace P hs) u hχ
/-- Uniqueness characterization of `ritzProjL P hs u` inside `femSubspace P hs`. -/
theorem eq_ritzProjL (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) {u p : BeamH10 P.l}
    (hp : p ∈ femSubspace P hs) (horth : ∀ χ ∈ femSubspace P hs,
      ⟪h10GradL P.l p, h10GradL P.l χ⟫_ℝ = ⟪h10GradL P.l u, h10GradL P.l χ⟫_ℝ) :
    p = ritzProjL P hs u :=
  (isCoercive_dirichletBilin P).eq_galerkinProjector (femSubspace P hs) hp fun χ hχ ↦ by
    simpa only [dirichletBilin_apply] using horth χ hχ
@[simp] theorem ritzProjL_of_mem (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) {χ : BeamH10 P.l}
    (hχ : χ ∈ femSubspace P hs) : ritzProjL P hs χ = χ :=
  (isCoercive_dirichletBilin P).galerkinProjector_of_mem (femSubspace P hs) hχ
/-- Idempotence `P_h^0 (P_h^0 u) = P_h^0 u` of the Ritz projection. -/
theorem ritzProjL_idem (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (u : BeamH10 P.l) :
    ritzProjL P hs (ritzProjL P hs u) = ritzProjL P hs u :=
  (isCoercive_dirichletBilin P).galerkinProjector_idem (femSubspace P hs) u

/-- **Exact one-dimensional Ritz-interpolation identity**: on `(0, l)`, `ritzProjL P hs` coincides
identically with the piecewise-linear nodal interpolant `femInterpH10`. -/
theorem ritzProjL_eq_femInterpH10 (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u : BeamH10 P.l) : ritzProjL P hs u = femInterpH10 P hs u := by
  symm; refine eq_ritzProjL P hs (femInterpH10_mem P hs u) fun χ hχ ↦ ?_
  rw [femSubspace_def] at hχ
  refine Submodule.span_induction ?_ (by rw [map_zero, inner_zero_right, inner_zero_right])
    (fun x y _ _ hx hy ↦ by rw [map_add, inner_add_right, inner_add_right, hx, hy])
    (fun c x _ hx ↦ by rw [map_smul, inner_smul_right, inner_smul_right, hx]) hχ
  rintro _ ⟨i, rfl⟩
  rw [inner_h10Grad_hatBasisH10_eq P hs (femInterpH10 P hs u) i,
    inner_h10Grad_hatBasisH10_eq P hs u i, h10RepFun_femInterpH10_meshNode P hs u (by omega),
    h10RepFun_femInterpH10_meshNode P hs u (by omega),
    h10RepFun_femInterpH10_meshNode P hs u (by omega)]
/-- **Exact nodal interpolation property of the 1D Ritz projection**: `(P_h^0 u)(x_j) = u(x_j)` at
every mesh node `0 ≤ j ≤ s`. -/
theorem h10RepFun_ritzProjL_meshNode (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u : BeamH10 P.l) {j : ℕ} (hj : j ≤ s) :
    h10RepFun P.l_pos (ritzProjL P hs u) (meshNode P s j) =
      h10RepFun P.l_pos u (meshNode P s j) := by
  rw [ritzProjL_eq_femInterpH10, h10RepFun_femInterpH10_meshNode P hs u hj]

/-! ### Stability and `O(h)` / `O(h²)` approximation bounds for `ritzProjL` -/

/-- Exact `H₀¹`-seminorm Pythagorean identity for `ritzProjL P hs`. -/
theorem norm_h10Grad_sub_ritzProjL_sq_add_sq (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u : BeamH10 P.l) :
    ‖h10GradL P.l (u - ritzProjL P hs u)‖ ^ 2 + ‖h10GradL P.l (ritzProjL P hs u)‖ ^ 2 =
      ‖h10GradL P.l u‖ ^ 2 := by
  have horth := inner_h10Grad_sub_ritzProjL_eq_zero P hs u (ritzProjL_mem P hs u)
  rw [show h10GradL P.l u = h10GradL P.l (u - ritzProjL P hs u) +
    h10GradL P.l (ritzProjL P hs u) by rw [← map_add, sub_add_cancel],
    norm_add_sq_real, horth, mul_zero, add_zero]
/-- `H₀¹`-seminorm stability `‖(P_h^0 u)_x‖_{L²} ≤ ‖u_x‖_{L²}`. -/
theorem norm_h10Grad_ritzProjL_le (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u : BeamH10 P.l) : ‖h10GradL P.l (ritzProjL P hs u)‖ ≤ ‖h10GradL P.l u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    linarith [norm_h10Grad_sub_ritzProjL_sq_add_sq P hs u,
      sq_nonneg ‖h10GradL P.l (u - ritzProjL P hs u)‖])
/-- `H₀¹`-seminorm error stability `‖(u - P_h^0 u)_x‖_{L²} ≤ ‖u_x‖_{L²}`. -/
theorem norm_h10Grad_sub_ritzProjL_le (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u : BeamH10 P.l) : ‖h10GradL P.l (u - ritzProjL P hs u)‖ ≤ ‖h10GradL P.l u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    linarith [norm_h10Grad_sub_ritzProjL_sq_add_sq P hs u,
      sq_nonneg ‖h10GradL P.l (ritzProjL P hs u)‖])

private lemma integral_sq_le_mul_of_forall {a b C : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : Continuous g) (hbound : ∀ x ∈ Icc a b, (g x) ^ 2 ≤ C) :
    ∫ x in a..b, (g x) ^ 2 ≤ (b - a) * C := by
  have hmono := intervalIntegral.integral_mono_on hab ((hg.pow 2).intervalIntegrable a b)
    (intervalIntegrable_const (μ := volume)) hbound
  rwa [intervalIntegral.integral_const, smul_eq_mul] at hmono
private lemma sq_intervalIntegral_le_mul_sq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun t ↦ (f t) ^ 2) volume a b) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, (f t) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · set d := b - a; set δ := ∫ t in a..b, f t
    have hnonneg := intervalIntegral.integral_nonneg (μ := volume) hab
      fun t _ ↦ sq_nonneg (d * f t - δ)
    rw [show (fun t ↦ (d * f t - δ) ^ 2) =
          fun t ↦ d ^ 2 * (f t) ^ 2 - (2 * d * δ) * f t + δ ^ 2 by ext t; ring,
        intervalIntegral.integral_add ((hf2.const_mul (d ^ 2)).sub (hf.const_mul (2 * d * δ)))
          (intervalIntegrable_const (μ := volume)),
        intervalIntegral.integral_sub (hf2.const_mul (d ^ 2)) (hf.const_mul (2 * d * δ)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul] at hnonneg
    have hquad : 0 ≤ d ^ 2 * (∫ t in a..b, (f t) ^ 2) - d * δ ^ 2 := by
      linarith [show 2 * d * δ * (∫ t in a..b, f t) = 2 * d * δ ^ 2 by ring]
    exact le_of_mul_le_mul_left (by linarith) (sub_pos.mpr hlt)
private lemma beamH1_rep_sub_sq_le {l : ℝ} (hl : 0 < l) (w : BeamH1 l) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ l) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (TauCeti.W1p.intervalRepresentativeL hl w (projIcc 0 l hl.le x) -
      TauCeti.W1p.intervalRepresentativeL hl w (projIcc 0 l hl.le y)) ^ 2 ≤
      (b - a) * ∫ t in a..b, (TauCeti.W1p.gradient w t) ^ 2 := by
  wlog hxy : y ≤ x generalizing x y
  · linarith [this hy hx (le_of_not_ge hxy),
      show (TauCeti.W1p.intervalRepresentativeL hl w (projIcc 0 l hl.le x) -
            TauCeti.W1p.intervalRepresentativeL hl w (projIcc 0 l hl.le y)) ^ 2 =
          (TauCeti.W1p.intervalRepresentativeL hl w (projIcc 0 l hl.le y) -
            TauCeti.W1p.intervalRepresentativeL hl w (projIcc 0 l hl.le x)) ^ 2 by ring]
  have := isFiniteMeasure_beam l; let g := TauCeti.W1p.gradient w
  have hg1 : IntervalIntegrable (g : ℝ → ℝ) volume 0 l :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hl.le).2 ((Lp.memLp g).integrable (by norm_num))
  have hg2 : IntervalIntegrable (fun t ↦ (g t) ^ 2) volume 0 l :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hl.le).2 (Lp.memLp g).integrable_sq
  have hsub2 (u v : ℝ) (hu : u ∈ Icc 0 l) (hv : v ∈ Icc 0 l) :=
    hg2.mono_set (uIcc_subset_uIcc (uIcc_of_le hl.le ▸ hu) (uIcc_of_le hl.le ▸ hv))
  have haI : a ∈ Icc 0 l := ⟨ha, hab.trans hb⟩; have hbI : b ∈ Icc 0 l := ⟨ha.trans hab, hb⟩
  have hxI : x ∈ Icc 0 l := ⟨ha.trans hx.1, hx.2.trans hb⟩
  have hyI : y ∈ Icc 0 l := ⟨ha.trans hy.1, hy.2.trans hb⟩
  rw [projIcc_of_mem hl.le hxI, projIcc_of_mem hl.le hyI,
    ← TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hl w ⟨y, hyI⟩ ⟨x, hxI⟩]
  have hcs := sq_intervalIntegral_le_mul_sq hxy
    (hg1.mono_set (uIcc_subset_uIcc (uIcc_of_le hl.le ▸ hyI) (uIcc_of_le hl.le ▸ hxI)))
    (hsub2 y x hyI hxI)
  have hsplit : (∫ t in a..y, (g t) ^ 2) + (∫ t in y..x, (g t) ^ 2) + (∫ t in x..b, (g t) ^ 2) =
      ∫ t in a..b, (g t) ^ 2 := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hsub2 a y haI hyI) (hsub2 y x hyI hxI),
      intervalIntegral.integral_add_adjacent_intervals (hsub2 a x haI hxI) (hsub2 x b hxI hbI)]
  have hay0 := intervalIntegral.integral_nonneg (μ := volume) hy.1 fun t _ ↦ sq_nonneg (g t)
  have hxb0 := intervalIntegral.integral_nonneg (μ := volume) hx.2 fun t _ ↦ sq_nonneg (g t)
  have hyx0 := intervalIntegral.integral_nonneg (μ := volume) hxy fun t _ ↦ sq_nonneg (g t)
  exact hcs.trans (mul_le_mul (by linarith [hy.1, hx.2]) (by linarith) hyx0 (sub_nonneg.mpr hab))
private lemma norm_beamL2_sq_eq_sum_mesh (P : PorousCoefficients) {s : ℕ} (hs : 1 ≤ s)
    (f : BeamL2 P.l) :
    ‖f‖ ^ 2 = ∑ j : Fin s, ∫ x in meshNode P s j.1..meshNode P s (j.1 + 1), (f x) ^ 2 := by
  have := isFiniteMeasure_beam P.l
  have hf : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume 0 P.l :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le P.l_pos.le).2 (Lp.memLp f).integrable_sq
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ ∫ x in meshNode P s j..meshNode P s (j + 1), (f x) ^ 2),
    intervalIntegral.sum_integral_adjacent_intervals fun j hj ↦
      hf.mono_set (uIcc_subset_uIcc (uIcc_of_le P.l_pos.le ▸ meshNode_mem_Icc P hs (by omega))
        (uIcc_of_le P.l_pos.le ▸ meshNode_mem_Icc P hs (by omega))),
    meshNode_zero, meshNode_self P (by omega), intervalIntegral.integral_of_le P.l_pos.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ← Lp.integral_norm_sq_eq_norm_sq f]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])

/-- Subgrid Poincaré error bound `‖u - P_h^0 u‖_{L²} ≤ h * ‖(u - P_h^0 u)_x‖_{L²}` for every
`u ∈ BeamH10 P.l`, deduced from nodal vanishing `(u - P_h^0 u)(x_j) = 0` on each cell. -/
theorem norm_h10Val_sub_ritzProjL_le_grad_sub (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u : BeamH10 P.l) :
    ‖h10ValL P.l (u - ritzProjL P hs u)‖ ≤
      meshStep P s * ‖h10GradL P.l (u - ritzProjL P hs u)‖ := by
  have hs1 : 1 ≤ s := (by omega); let e : BeamH10 P.l := u - ritzProjL P hs u
  have he_node (j : ℕ) (hj : j ≤ s) : h10RepFun P.l_pos e (meshNode P s j) = 0 := by
    rw [h10RepFun_sub, h10RepFun_ritzProjL_meshNode P hs u hj, sub_self]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (meshStep_nonneg P s) (norm_nonneg _))).mp ?_
  rw [mul_pow, norm_beamL2_sq_eq_sum_mesh P hs1 (h10ValL P.l e),
    norm_beamL2_sq_eq_sum_mesh P hs1 (h10GradL P.l e), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have ha0 := (meshNode_mem_Icc P hs1 (by omega : j.1 ≤ s)).1
  have hbl := (meshNode_mem_Icc P hs1 (by omega : j.1 + 1 ≤ s)).2
  have hab := meshNode_mono P s (Nat.le_succ j.1)
  rw [meshCell_integral_congr_ae P hs1 (by omega)
    (show (fun x ↦ (h10ValL P.l e x) ^ 2) =ᵐ[volume.restrict (Ioo 0 P.l)]
        fun x ↦ (h10RepFun P.l_pos e x) ^ 2 by
      filter_upwards [h10ValL_ae_eq_h10RepFun P.l_pos e] with x hx; rw [hx])]
  have hmono := integral_sq_le_mul_of_forall hab (continuous_h10RepFun P.l_pos e) fun x hx ↦ by
    have hpt := beamH1_rep_sub_sq_le P.l_pos (e : BeamH1 P.l) ha0 hab hbl hx ⟨le_rfl, hab⟩
    change (h10RepFun P.l_pos e x - h10RepFun P.l_pos e (meshNode P s j.1)) ^ 2 ≤ _ at hpt
    rwa [he_node j.1 (by omega), sub_zero, meshNode_succ_sub, ← h10GradL_apply] at hpt
  rw [meshNode_succ_sub] at hmono
  linarith [show meshStep P s * (meshStep P s *
      ∫ t in meshNode P s j.1..meshNode P s (j.1 + 1), (h10GradL P.l e t) ^ 2) =
    (meshStep P s) ^ 2 *
      ∫ t in meshNode P s j.1..meshNode P s (j.1 + 1), (h10GradL P.l e t) ^ 2 by ring]
/-- **`O(h)` `L²` approximation bound on `H₀¹(0, l)`**:
`‖u - P_h^0 u‖_{L²(0, l)} ≤ h * ‖u_x‖_{L²(0, l)}` for every `u ∈ BeamH10 P.l`. -/
theorem norm_h10Val_sub_ritzProjL_le (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (u : BeamH10 P.l) : ‖h10ValL P.l (u - ritzProjL P hs u)‖ ≤ meshStep P s * ‖h10GradL P.l u‖ :=
  (norm_h10Val_sub_ritzProjL_le_grad_sub P hs u).trans
    (mul_le_mul_of_nonneg_left (norm_h10Grad_sub_ritzProjL_le P hs u) (meshStep_nonneg P s))

/-- **`O(h)` `H₀¹`-seminorm approximation bound on `H²(0, l) ∩ H₀¹(0, l)`**: for every
`U ∈ BeamH20 P.l` with `u = h20ToH10L P.l U`, `‖(u - P_h^0 u)_x‖_{L²} ≤ h * ‖U_{xx}‖_{L²}`. -/
theorem norm_h10Grad_h20_sub_ritzProjL_le (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (U : BeamH20 P.l) :
    ‖h10GradL P.l (h20ToH10L P.l U - ritzProjL P hs (h20ToH10L P.l U))‖ ≤
      meshStep P s * ‖h20LaplacianL P.l U‖ := by
  have hs1 : 1 ≤ s := by omega
  set u : BeamH10 P.l := h20ToH10L P.l U; set w : BeamH1 P.l := h20DerivH1L P.l U
  set wRep : ℝ → ℝ := fun x ↦
    TauCeti.W1p.intervalRepresentativeL P.l_pos w (projIcc 0 P.l P.l_pos.le x)
  have hwRep_cont : Continuous wRep :=
    (TauCeti.W1p.intervalRepresentativeL P.l_pos w).continuous.comp continuous_projIcc
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (meshStep_nonneg P s) (norm_nonneg _))).mp ?_
  rw [mul_pow, norm_beamL2_sq_eq_sum_mesh P hs1 (h10GradL P.l (u - ritzProjL P hs u)),
    norm_beamL2_sq_eq_sum_mesh P hs1 (h20LaplacianL P.l U), Finset.mul_sum]
  have hw_val_ae : (h10GradL P.l u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l)] wRep := by
    rw [show h10GradL P.l u = TauCeti.W1p.value w by rw [← h20GradL_apply, value_h20DerivH1L] ]
    exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL P.l_pos w
  have hp_grad_ae : ∀ᵐ x ∂volume, x ∈ Ioo 0 P.l → h10GradL P.l (ritzProjL P hs u) x =
      deriv (Real.globalP1Interp 0 P.l s (h10RepFun P.l_pos u)) x := by
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL P.l_pos
      (femInterpH10 P hs u : BeamH1 P.l)] with x hx hxI
    rw [ritzProjL_eq_femInterpH10, h10GradL_apply]
    have hd := hx (by rw [uIoc_of_le P.l_pos.le]; exact ⟨hxI.1, hxI.2.le⟩)
    rw [show (fun t ↦ TauCeti.W1p.intervalRepresentativeL P.l_pos
          (femInterpH10 P hs u : BeamH1 P.l) (projIcc 0 P.l P.l_pos.le t)) =
        Real.globalP1Interp 0 P.l s (h10RepFun P.l_pos u) from
      funext fun t ↦ h10RepFun_femInterpH10 P hs u t] at hd
    exact hd.deriv.symm
  have he_unres := (ae_restrict_iff' measurableSet_Ioo).mp (show
      (h10GradL P.l (u - ritzProjL P hs u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l)]
        fun x ↦ wRep x - h10GradL P.l (ritzProjL P hs u) x by
    rw [map_sub]; filter_upwards [Lp.coeFn_sub (h10GradL P.l u) (h10GradL P.l (ritzProjL P hs u)),
      hw_val_ae] with x hx1 hx2; rw [hx1, Pi.sub_apply, hx2])
  refine Finset.sum_le_sum fun j _ ↦ ?_
  set a := meshNode P s j.1; set b := meshNode P s (j.1 + 1); set h := meshStep P s
  have hh_pos := meshStep_pos P hs1; have hab := meshNode_mono P s (Nat.le_succ j.1)
  have ha0 := (meshNode_mem_Icc P hs1 (by omega : j.1 ≤ s)).1
  have hbl := (meshNode_mem_Icc P hs1 (by omega : j.1 + 1 ≤ s)).2
  have hba : b - a = h := meshNode_succ_sub P s j.1
  set m := (h10RepFun P.l_pos u b - h10RepFun P.l_pos u a) / h
  have hm_int : ∫ y in a..b, wRep y = h * m := by
    rw [← meshCell_integral_congr_ae P hs1 (by omega) hw_val_ae,
      integral_h10GradL_eq_sub_h10RepFun P.l_pos u ⟨ha0, hab.trans hbl⟩ ⟨ha0.trans hab, hbl⟩]
    exact (mul_div_cancel₀ _ hh_pos.ne').symm
  have hcell_congr : ∫ x in a..b, (h10GradL P.l (u - ritzProjL P hs u) x) ^ 2 =
      ∫ x in a..b, (wRep x - m) ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [he_unres, hp_grad_ae, volume.ae_ne b] with x hx1 hx2 hxne hxI
    rw [uIoc_of_le hab] at hxI
    have hx_cell : x ∈ Ioo a b := ⟨hxI.1, lt_of_le_of_ne hxI.2 hxne⟩
    have hx_dom : x ∈ Ioo 0 P.l := ⟨ha0.trans_lt hx_cell.1, hx_cell.2.trans_le hbl⟩
    have hderiv_cell := Real.deriv_globalP1Interp_of_mem_Ioo P.l_pos hs1
      (h10RepFun_left P.l_pos u) (h10RepFun_right P.l_pos u) (by omega : 1 ≤ j.1 + 1) (by omega)
      (by simpa [a, b, meshNode_def] using hx_cell)
    rw [Nat.add_sub_cancel] at hderiv_cell; rw [hx1 hx_dom, hx2 hx_dom, hderiv_cell]; rfl
  rw [hcell_congr, h20LaplacianL_apply]
  change ∫ x in a..b, (wRep x - m) ^ 2 ≤ h ^ 2 * ∫ t in a..b, (TauCeti.W1p.gradient w t) ^ 2
  have hpt (x : ℝ) (hx : x ∈ Icc a b) :
      (wRep x - m) ^ 2 ≤ h * ∫ t in a..b, (TauCeti.W1p.gradient w t) ^ 2 := by
    have hdiff_int : ∫ y in a..b, (wRep x - wRep y) = h * (wRep x - m) := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_const (μ := volume))
          (hwRep_cont.intervalIntegrable a b),
        intervalIntegral.integral_const, smul_eq_mul, hba, hm_int]; ring
    have hcs := sq_intervalIntegral_le_mul_sq hab
      ((show Continuous fun y ↦ wRep x - wRep y by fun_prop).intervalIntegrable a b)
      ((show Continuous fun y ↦ (wRep x - wRep y) ^ 2 by fun_prop).intervalIntegrable a b)
    have hy_int := integral_sq_le_mul_of_forall hab
      (by fun_prop : Continuous fun y ↦ wRep x - wRep y)
      fun y hy ↦ by simpa only [wRep, hba] using beamH1_rep_sub_sq_le P.l_pos w ha0 hab hbl hx hy
    rw [hdiff_int, hba] at hcs; rw [hba] at hy_int
    refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos hh_pos)
    have hmul := mul_le_mul_of_nonneg_left hy_int hh_pos.le; linarith [show (h * (wRep x - m)) ^ 2 =
      h ^ 2 * (wRep x - m) ^ 2 by ring, show h * (h * (h * ∫ t in a..b,
        (TauCeti.W1p.gradient w t) ^ 2)) = h ^ 2 * (h * ∫ t in a..b,
        (TauCeti.W1p.gradient w t) ^ 2) by ring]
  have hmono_x := integral_sq_le_mul_of_forall hab (by fun_prop : Continuous fun x ↦ wRep x - m) hpt
  rw [hba] at hmono_x; linarith [show h * (h * ∫ t in a..b, (TauCeti.W1p.gradient w t) ^ 2) =
    h ^ 2 * ∫ t in a..b, (TauCeti.W1p.gradient w t) ^ 2 by ring]
/-- **`O(h²)` `L²` approximation bound on `H²(0, l) ∩ H₀¹(0, l)`**: for every `U ∈ BeamH20 P.l`
with `u = h20ToH10L P.l U`, `‖u - P_h^0 u‖_{L²(0, l)} ≤ h² * ‖U_{xx}‖_{L²(0, l)}`. -/
theorem norm_h10Val_h20_sub_ritzProjL_le (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (U : BeamH20 P.l) :
    ‖h10ValL P.l (h20ToH10L P.l U - ritzProjL P hs (h20ToH10L P.l U))‖ ≤
      (meshStep P s) ^ 2 * ‖h20LaplacianL P.l U‖ := by
  have h1 := norm_h10Val_sub_ritzProjL_le_grad_sub P hs (h20ToH10L P.l U)
  have h2 := mul_le_mul_of_nonneg_left (norm_h10Grad_h20_sub_ritzProjL_le P hs U)
    (meshStep_nonneg P s)
  linarith [show meshStep P s * (meshStep P s * ‖h20LaplacianL P.l U‖) =
    (meshStep P s) ^ 2 * ‖h20LaplacianL P.l U‖ by ring]

end Papers.arxiv_2205_04337
