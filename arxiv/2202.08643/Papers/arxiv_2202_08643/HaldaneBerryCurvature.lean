module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. R. Horsley, "Tutorial: Topology,
   waves, and the refractive index", arXiv:2202.08643 (v1), https://arxiv.org/abs/2202.08643,
   DOI: https://doi.org/10.1007/s10773-023-05368-y. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2202_08643.Defs
public import Papers.arxiv_2202_08643.OneModeAndHaldane
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2202_08643.CoordCalculus

/-!
# Haldane Honeycomb Berry Curvature, Dirac Cones, and Chern Number

Formalization of the Haldane honeycomb Berry curvature, symmetry parity, Dirac-cone linearization,
Brillouin-zone corner curvature, and Figure 12 Chern number integral from Section VI
(, lines 700–728) and Figure 12 of
S. A. R. Horsley, *Tutorial: Topology, waves, and the refractive index* (`arXiv:2202.08643v1`),
under standard Lean axioms.

## Main declarations

* Berry curvature & parity: `haldaneLowerBandCurvature`, `haldaneLowerBandCurvature_even_f_odd`,
  `haldaneChern_even_f_eq_zero`, `haldaneLowerBandCurvature_zero_f_eq_zero`,
  `haldaneLowerBandCurvature_odd_f_even`, `honeycombBZHexagon`, `honeycombBZHexagon_neg_mem_iff`,
  `haldaneCouplingG_even_f_chern_eq_zero`, `haldaneCouplingG_zero_f_chern_eq_zero`,
  `haldaneCoupling_odd_f_even`.
* BZ corners, Dirac cones, and Figure 12: `haldaneDiracPointPos`, `haldaneDiracPointNeg`,
  `haldaneBZCorners`, `haldaneBZCorners_mem_hexagon`, `haldaneCouplingG_vanishes_bzCorners`,
  `haldaneCouplingF_bzCorners`, `haldaneCouplingG_coordDeriv_diracPos`,
  `haldaneCouplingG_coordDeriv_diracNeg`, `haldaneDiracGPos`, `haldaneDiracGNeg`,
  `haldaneDiracG_linearization`, `haldaneLowerBandCurvature_bzCorners`,
  `haldaneLowerBandCurvature_diracPos`, `haldaneLowerBandCurvature_diracNeg`,
  `haldaneDiracPos_chern_integral`, `haldaneDiracNeg_chern_integral`,
  `haldaneDiracPos_sector_integral`, `haldaneDiracNeg_sector_integral`,
  `haldaneDirac_total_chern_number`, `haldaneFigure12_chern_values`.

## Source correspondence

`topology-book.tex` Section VI (lines 700–728) & Figure 12: `haldaneLowerBandCurvature*`,
`honeycombBZHexagon*`, `haldaneBZCorners*`,
`haldaneDirac*`, `haldaneFigure12_chern_values`.
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Matrix MeasureTheory Filter Electromagnetism
open scoped Matrix Topology

/-- Lower-band Berry curvature density $\Omega_-(K)$ of `haldaneHamiltonian (f K) (g K)`. -/
noncomputable def haldaneLowerBandCurvature (f : Vec2R → ℝ) (g : Vec2R → ℂ) (K : Vec2R) : ℝ :=
  -(1 / 2 : ℝ) * solidAngleDensity (fun q ↦ haldaneSphereVector (f q) (g q)) K

lemma haldaneLowerBandCurvature_def (f : Vec2R → ℝ) (g : Vec2R → ℂ) : haldaneLowerBandCurvature
    f g = fun K ↦ -(1 / 2 : ℝ) * solidAngleDensity (fun q ↦ haldaneSphereVector (f q) (g q)) K :=
  by rfl

@[simp, grind =] lemma haldaneLowerBandCurvature_apply (f : Vec2R → ℝ) (g : Vec2R → ℂ)
    (K : Vec2R) : haldaneLowerBandCurvature f g K =
      -(1 / 2 : ℝ) * solidAngleDensity (fun q ↦ haldaneSphereVector (f q) (g q)) K := by rfl

private noncomputable def proj2R (j : Fin 2) : Vec2R →L[ℝ] ℝ := ContinuousLinearMap.proj j

lemma contDiff_coordDeriv {n m : WithTop ℕ∞} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hm : m + 1 ≤ n) (j : Fin 2) {f : Vec2R → E} (hf : ContDiff ℝ n f) :
    ContDiff ℝ m (coordDeriv j f) :=
  coordDeriv_def j f ▸
    ((ContinuousLinearMap.apply ℝ E (stdBasis j)).contDiff).comp (hf.fderiv_right hm)

lemma coordDeriv_div_real (i : Fin 2) {f g : Vec2R → ℝ} {K : Vec2R}
    (hf : DifferentiableAt ℝ f K) (hg : DifferentiableAt ℝ g K) (hg0 : g K ≠ 0) :
    coordDeriv i (fun q ↦ f q / g q) K =
      (coordDeriv i f K * g K - f K * coordDeriv i g K) / g K ^ 2 := by
  have hinv : coordDeriv i (fun q ↦ (g q)⁻¹) K = -coordDeriv i g K / g K ^ 2 := by
    have hc : (fun q ↦ (g q)⁻¹) = (fun x : ℝ ↦ x⁻¹) ∘ g := rfl
    rw [coordDeriv_apply, coordDeriv_apply, hc,
      ((hasDerivAt_inv hg0).hasFDerivAt.comp K hg.hasFDerivAt).fderiv]
    simp [div_eq_mul_inv]
  have hginv : DifferentiableAt ℝ (fun y ↦ (g y)⁻¹) K := hg.inv hg0
  have hmul : (fun y ↦ f y / g y) = fun y ↦ f y * (g y)⁻¹ := funext fun y ↦ div_eq_mul_inv _ _
  rw [hmul, coordDeriv_mul_real i hf hginv, hinv]; field_simp [hg0]; ring

lemma haldaneSphereVector_contDiffAt {n : WithTop ℕ∞} {f : Vec2R → ℝ} {g : Vec2R → ℂ}
    {K : Vec2R} (hf : ContDiffAt ℝ n f K) (hg : ContDiffAt ℝ n g K)
    (hne : f K ^ 2 + (g K).re ^ 2 + (g K).im ^ 2 ≠ 0) :
    ContDiffAt ℝ n (fun q ↦ haldaneSphereVector (f q) (g q)) K := by
  rw [show (fun q ↦ haldaneSphereVector (f q) (g q)) = fun q ↦
      (Real.sqrt (f q ^ 2 + (g q).re ^ 2 + (g q).im ^ 2))⁻¹ •
        ![-(g q).re, (g q).im, -f q] from funext fun q ↦ haldaneSphereVector_def _ _]
  have hre : ContDiffAt ℝ n (fun q ↦ (g q).re) K := reCLM.contDiff.contDiffAt.comp K hg
  have him : ContDiffAt ℝ n (fun q ↦ (g q).im) K := imCLM.contDiff.contDiffAt.comp K hg
  have hp : 0 < f K ^ 2 + (g K).re ^ 2 + (g K).im ^ 2 := lt_of_le_of_ne (by positivity) hne.symm
  exact ((((hf.pow 2).add (hre.pow 2)).add (him.pow 2)).sqrt hne |>.inv
    (Real.sqrt_pos.mpr hp).ne').smul (contDiffAt_pi.mpr fun i ↦ by
      fin_cases i <;> [exact hre.neg; exact him; exact hf.neg])

lemma differentiableAt_haldaneSphereVector {f : Vec2R → ℝ} {g : Vec2R → ℂ} {K : Vec2R}
    (hf : DifferentiableAt ℝ f K) (hg : DifferentiableAt ℝ g K)
    (hne : f K ^ 2 + (g K).re ^ 2 + (g K).im ^ 2 ≠ 0) :
    DifferentiableAt ℝ (fun q ↦ haldaneSphereVector (f q) (g q)) K := by
  rw [show (fun q ↦ haldaneSphereVector (f q) (g q)) = fun q ↦
      (Real.sqrt (f q ^ 2 + (g q).re ^ 2 + (g q).im ^ 2))⁻¹ •
        ![-(g q).re, (g q).im, -f q] from funext fun q ↦ haldaneSphereVector_def _ _]
  have hre : DifferentiableAt ℝ (fun q ↦ (g q).re) K := reCLM.differentiableAt.comp K hg
  have him : DifferentiableAt ℝ (fun q ↦ (g q).im) K := imCLM.differentiableAt.comp K hg
  have hp : 0 < f K ^ 2 + (g K).re ^ 2 + (g K).im ^ 2 := lt_of_le_of_ne (by positivity) hne.symm
  exact ((((hf.pow 2).add (hre.pow 2)).add (him.pow 2)).sqrt hne |>.inv
    (Real.sqrt_pos.mpr hp).ne').smul (differentiableAt_pi.mpr fun i ↦ by
      fin_cases i <;> [exact hre.neg; exact him; exact hf.neg])

private lemma coordDeriv_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (j : Fin 2)
    {g : Vec2R → E} {K : Vec2R} (hg : DifferentiableAt ℝ g K) :
    coordDeriv j (fun q ↦ L (g q)) K = L (coordDeriv j g K) := by
  have hc : (fun q ↦ L (g q)) = L ∘ g := rfl
  rw [coordDeriv_apply, coordDeriv_apply, hc, (L.hasFDerivAt.comp K hg.hasFDerivAt).fderiv]; rfl

private noncomputable def reflectVec3 {s₁ s₂ : ℝ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) :
    Electromagnetism.Vec3R ≃L[ℝ] Electromagnetism.Vec3R :=
  let φ : Electromagnetism.Vec3R → Electromagnetism.Vec3R := fun v ↦ ![v 0, s₁ * v 1, s₂ * v 2]
  have hc : Continuous φ := continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_const.mul (continuous_apply 1)
    · exact continuous_const.mul (continuous_apply 2)
  { toFun := φ, invFun := φ, continuous_toFun := hc, continuous_invFun := hc
    map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [φ, mul_add]
    map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp [φ, mul_left_comm]
    left_inv := fun v ↦ by
      ext i; fin_cases i <;> simp [φ]
      · linear_combination v 1 * hs₁
      · linear_combination v 2 * hs₂
    right_inv := fun v ↦ by
      ext i; fin_cases i <;> simp [φ]
      · linear_combination v 1 * hs₁
      · linear_combination v 2 * hs₂ }

private lemma reflectVec3_apply {s₁ s₂ : ℝ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1)
    (v : Electromagnetism.Vec3R) : reflectVec3 hs₁ hs₂ v = ![v 0, s₁ * v 1, s₂ * v 2] := by rfl

private lemma coordDeriv_neg_arg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 2) (φ : Vec2R → E) (K : Vec2R) :
    coordDeriv i (fun q ↦ φ (-q)) K = -coordDeriv i φ (-K) := by
  rw [coordDeriv_apply, coordDeriv_apply, show (fun q : Vec2R ↦ φ (-q)) = fun q ↦ φ ((-1 : ℝ) • q)
    from funext fun q ↦ by simp, fderiv_comp_smul (-1 : ℝ)]; simp

lemma haldaneCouplingF_contDiff (β d : ℝ) : ContDiff ℝ ⊤ (haldaneCouplingF β d) := by
  rw [show haldaneCouplingF β d = fun K : Vec2R ↦ 2 * β * (Real.sin (proj2R 0 K * d) -
      Real.sin ((proj2R 0 K + Real.sqrt 3 * proj2R 1 K) * d / 2) - Real.sin ((proj2R 0 K -
      Real.sqrt 3 * proj2R 1 K) * d / 2)) from funext fun K ↦ by simp [haldaneCouplingF_apply,
        proj2R]]
  have hp0 := (proj2R 0).contDiff (n := (⊤ : WithTop ℕ∞))
  have hp1 := (proj2R 1).contDiff (n := (⊤ : WithTop ℕ∞))
  exact contDiff_const.mul (((Real.contDiff_sin.comp (hp0.mul contDiff_const)).sub
    (Real.contDiff_sin.comp (((hp0.add (contDiff_const.mul hp1)).mul contDiff_const).div_const
      2))).sub (Real.contDiff_sin.comp (((hp0.sub (contDiff_const.mul hp1)).mul
        contDiff_const).div_const 2)))

lemma haldaneCouplingG_contDiff (α d : ℝ) : ContDiff ℝ ⊤ (haldaneCouplingG α d) := by
  rw [show haldaneCouplingG α d = fun K : Vec2R ↦ (α : ℂ) * Complex.exp (-Complex.I *
      ofRealCLM (proj2R 1 K * d / Real.sqrt 3)) * (1 + Complex.exp (Complex.I *
      ofRealCLM (K ⬝ᵥ honeycombVecA1 d)) + Complex.exp (Complex.I * ofRealCLM
      (K ⬝ᵥ honeycombVecA2 d))) from funext fun K ↦ by
        simp [haldaneCouplingG_apply, proj2R, ofRealCLM_apply]]
  have hp0 := (proj2R 0).contDiff (n := (⊤ : WithTop ℕ∞))
  have hp1 := (proj2R 1).contDiff (n := (⊤ : WithTop ℕ∞))
  have hd_v : ∀ v : Vec2R, ContDiff ℝ ⊤ (fun K : Vec2R ↦ K ⬝ᵥ v) := fun v ↦ by
    rw [show (fun K : Vec2R ↦ K ⬝ᵥ v) = fun K ↦ proj2R 0 K * v 0 + proj2R 1 K * v 1 from
      funext fun K ↦ by simp [dotProduct, Fin.sum_univ_two, proj2R]]
    exact (hp0.mul contDiff_const).add (hp1.mul contDiff_const)
  exact (contDiff_const.mul (contDiff_const.mul (ofRealCLM.contDiff.comp ((hp1.mul
    contDiff_const).div_const _))).cexp).mul ((contDiff_const.add (contDiff_const.mul
    (ofRealCLM.contDiff.comp (hd_v _))).cexp).add (contDiff_const.mul
    (ofRealCLM.contDiff.comp (hd_v _))).cexp)

private lemma haldaneGap_ne_zero {f : ℝ} {g : ℂ} (h : g = 0 → f ≠ 0) :
    f ^ 2 + g.re ^ 2 + g.im ^ 2 ≠ 0 := by
  by_cases hg0 : g = 0
  · have hf0 := h hg0
    positivity
  · have hpos : 0 < g.re ^ 2 + g.im ^ 2 := by
      simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.mpr hg0
    have hsq : 0 ≤ f ^ 2 := sq_nonneg f
    linarith

private lemma continuousAt_haldaneLowerBandCurvature {f : Vec2R → ℝ} {g : Vec2R → ℂ} {K : Vec2R}
    (hf : ContDiffAt ℝ 1 f K) (hg : ContDiffAt ℝ 1 g K)
    (hgap : f K ^ 2 + (g K).re ^ 2 + (g K).im ^ 2 ≠ 0) :
    ContinuousAt (haldaneLowerBandCurvature f g) K := by
  let n : Vec2R → Electromagnetism.Vec3R := fun q ↦ haldaneSphereVector (f q) (g q)
  have hn1 : ContDiffAt ℝ 1 n K := haldaneSphereVector_contDiffAt hf hg hgap
  have hnc : ∀ k : Fin 3, ContinuousAt (fun q ↦ n q k) K :=
    fun k ↦ continuousAt_pi.mp hn1.continuousAt k
  have hdc : ∀ j : Fin 2, ∀ k : Fin 3, ContinuousAt (fun q ↦ coordDeriv j n q k) K :=
    fun j k ↦ by
    rw [coordDeriv_def]
    exact continuousAt_pi.mp ((ContinuousLinearMap.apply ℝ Electromagnetism.Vec3R
      (stdBasis j)).continuous.continuousAt.comp (hn1.continuousAt_fderiv one_ne_zero)) k
  have hrew : haldaneLowerBandCurvature f g = fun q ↦ -(1 / 2 : ℝ) *
      (n q 0 * (coordDeriv 0 n q 1 * coordDeriv 1 n q 2 -
          coordDeriv 0 n q 2 * coordDeriv 1 n q 1) +
        n q 1 * (coordDeriv 0 n q 2 * coordDeriv 1 n q 0 -
          coordDeriv 0 n q 0 * coordDeriv 1 n q 2) +
        n q 2 * (coordDeriv 0 n q 0 * coordDeriv 1 n q 1 -
          coordDeriv 0 n q 1 * coordDeriv 1 n q 0)) := by
    ext q
    rw [haldaneLowerBandCurvature_apply, solidAngleDensity_apply, dotProduct, Fin.sum_univ_three,
      cross_apply]
    rfl
  rw [hrew]
  exact (((((hnc 0).fun_mul (((hdc 0 1).fun_mul (hdc 1 2)).fun_sub
      ((hdc 0 2).fun_mul (hdc 1 1)))).fun_add
    ((hnc 1).fun_mul (((hdc 0 2).fun_mul (hdc 1 0)).fun_sub
      ((hdc 0 0).fun_mul (hdc 1 2))))).fun_add
    ((hnc 2).fun_mul (((hdc 0 0).fun_mul (hdc 1 1)).fun_sub
      ((hdc 0 1).fun_mul (hdc 1 0))))).const_mul (-(1 / 2 : ℝ)))

private lemma haldaneSphereVector_symm_curvature {f : Vec2R → ℝ} {g : Vec2R → ℂ} {s₂ : ℝ}
    (hs₂ : s₂ ^ 2 = 1) (hf : ∀ q : Vec2R, f (-q) = s₂ * f q)
    (hg : ∀ q : Vec2R, g (-q) = starRingEnd ℂ (g q)) (K : Vec2R)
    (hf_diff : DifferentiableAt ℝ f K) (hg_diff : DifferentiableAt ℝ g K)
    (hgap : f K ^ 2 + (g K).re ^ 2 + (g K).im ^ 2 ≠ 0) :
    haldaneLowerBandCurvature f g (-K) = (-s₂) * haldaneLowerBandCurvature f g K := by
  let R := reflectVec3 (s₁ := -1) (s₂ := s₂) (by norm_num) hs₂
  let n : Vec2R → Electromagnetism.Vec3R := fun q ↦ haldaneSphereVector (f q) (g q)
  have hn : ∀ q : Vec2R, n (-q) = R (n q) := fun q ↦ by
    have hnorm : f (-q) ^ 2 + (g (-q)).re ^ 2 + (g (-q)).im ^ 2 =
        f q ^ 2 + (g q).re ^ 2 + (g q).im ^ 2 := by
      rw [hf q, hg q, conj_re, conj_im, mul_pow, hs₂, one_mul, neg_sq]
    ext i; dsimp [n, R]; rw [reflectVec3_apply, haldaneSphereVector_def, haldaneSphereVector_def,
      hnorm]; fin_cases i <;> simp [hf q, hg q, conj_re, conj_im]; ring
  have hd : ∀ i : Fin 2, coordDeriv i n (-K) = -R (coordDeriv i n K) := fun i ↦ by
    have hl : coordDeriv i (fun q ↦ R (n q)) K = R (coordDeriv i n K) :=
      coordDeriv_comp_clm (R : Electromagnetism.Vec3R →L[ℝ] Electromagnetism.Vec3R) i
        (differentiableAt_haldaneSphereVector hf_diff hg_diff hgap)
    rw [show (fun q ↦ R (n q)) = fun q ↦ n (-q) from funext fun q ↦ (hn q).symm,
      coordDeriv_neg_arg] at hl
    exact neg_eq_iff_eq_neg.mp hl
  have hnc : ∀ u v : Electromagnetism.Vec3R, (-u) ⨯₃ (-v) = u ⨯₃ v := by
    intro u v; ext j; fin_cases j; all_goals (simp [cross_apply]; ring)
  have hdr : ∀ u v w : Electromagnetism.Vec3R,
      R u ⬝ᵥ (R v ⨯₃ R w) = (-1 * s₂) * (u ⬝ᵥ (v ⨯₃ w)) := fun u v w ↦ by
    dsimp [R]; simp [reflectVec3_apply, dotProduct, Fin.sum_univ_three, cross_apply]; ring
  rw [haldaneLowerBandCurvature_apply, haldaneLowerBandCurvature_apply, solidAngleDensity_apply,
    solidAngleDensity_apply]
  change -(1 / 2 : ℝ) * (n (-K) ⬝ᵥ (coordDeriv 0 n (-K) ⨯₃ coordDeriv 1 n (-K))) =
    (-s₂) * (-(1 / 2 : ℝ) * (n K ⬝ᵥ (coordDeriv 0 n K ⨯₃ coordDeriv 1 n K)))
  rw [hn K, hd 0, hd 1, hnc, hdr]; ring

/-- Time-reversal symmetry (`f` even, `g(-K) = conj(g(K))`) makes curvature odd (line 718). -/
theorem haldaneLowerBandCurvature_even_f_odd {f : Vec2R → ℝ} {g : Vec2R → ℂ}
    (hf : ∀ q : Vec2R, f (-q) = f q) (hg : ∀ q : Vec2R, g (-q) = starRingEnd ℂ (g q))
    (K : Vec2R) (hf_diff : DifferentiableAt ℝ f K) (hg_diff : DifferentiableAt ℝ g K)
    (hgap : f K ^ 2 + (g K).re ^ 2 + (g K).im ^ 2 ≠ 0) :
    haldaneLowerBandCurvature f g (-K) = -haldaneLowerBandCurvature f g K := by
  simpa using haldaneSphereVector_symm_curvature (s₂ := 1) (by norm_num)
    (fun q ↦ by simpa using hf q) hg K hf_diff hg_diff hgap

/-- Vanishing Chern integral on inversion-symmetric `S` for even `f` (`topology-book.tex:718`). -/
theorem haldaneChern_even_f_eq_zero {f : Vec2R → ℝ} {g : Vec2R → ℂ}
    (hf : ∀ q : Vec2R, f (-q) = f q) (hg : ∀ q : Vec2R, g (-q) = starRingEnd ℂ (g q))
    {S : Set Vec2R} (hS_meas : MeasurableSet S) (hS : ∀ K : Vec2R, -K ∈ S ↔ K ∈ S)
    (hf_diff : ∀ K ∈ S, DifferentiableAt ℝ f K) (hg_diff : ∀ K ∈ S, DifferentiableAt ℝ g K)
    (hgap : ∀ K ∈ S, f K ^ 2 + (g K).re ^ 2 + (g K).im ^ 2 ≠ 0)
    (hint : IntegrableOn (haldaneLowerBandCurvature f g) S) :
    (2 * Real.pi)⁻¹ * ∫ K in S, haldaneLowerBandCurvature f g K = 0 := by
  have hpre : (Neg.neg ⁻¹' S : Set Vec2R) = S := by ext K; exact hS K
  have him : (Neg.neg '' S : Set Vec2R) = S := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (hS x).mpr hx, fun hy ↦ ⟨-y, (hS y).mpr hy, neg_neg y⟩⟩
  have hint_neg : IntegrableOn (fun K ↦ haldaneLowerBandCurvature f g (-K)) S := by
    rw [← hpre]
    exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg Vec2R).measurableEmbedding).mpr hint
  have hsum : ∫ K in S, (haldaneLowerBandCurvature f g K +
      haldaneLowerBandCurvature f g (-K)) = 0 := by
    refine (setIntegral_congr_fun hS_meas (g := fun _ ↦ (0 : ℝ)) fun K hK ↦ ?_).trans
      (integral_zero _ _)
    dsimp only
    rw [haldaneLowerBandCurvature_even_f_odd hf hg K (hf_diff K hK) (hg_diff K hK) (hgap K hK),
      add_neg_cancel]
  have heq : (∫ K in S, haldaneLowerBandCurvature f g (-K)) =
      ∫ K in S, haldaneLowerBandCurvature f g K := by
    calc ∫ K in S, haldaneLowerBandCurvature f g (-K)
        = ∫ K in (Neg.neg '' S), haldaneLowerBandCurvature f g K :=
          ((Measure.measurePreserving_neg volume).setIntegral_image_emb
            (Homeomorph.neg Vec2R).measurableEmbedding _ S).symm
      _ = ∫ K in S, haldaneLowerBandCurvature f g K := by rw [him]
  have htwo : 2 * ∫ K in S, haldaneLowerBandCurvature f g K = 0 := by
    have hadd := integral_add hint hint_neg
    rw [hsum, heq, ← two_mul] at hadd
    exact hadd.symm
  rw [show ∫ K in S, haldaneLowerBandCurvature f g K = 0 by linarith, mul_zero]

/-- When `f = 0`, the Bloch vector lies on the equator `n_z = 0`, so Berry curvature vanishes. -/
theorem haldaneLowerBandCurvature_zero_f_eq_zero {g : Vec2R → ℂ} {K : Vec2R}
    (hg : DifferentiableAt ℝ g K) (hg0 : g K ≠ 0) :
    haldaneLowerBandCurvature (fun _ ↦ 0) g K = 0 := by
  let n : Vec2R → Electromagnetism.Vec3R := fun q ↦ haldaneSphereVector 0 (g q)
  have hn2 : ∀ q : Vec2R, n q 2 = 0 := fun q ↦ by dsimp [n]; rw [haldaneSphereVector_def]; simp
  have hdiff : DifferentiableAt ℝ n K :=
    differentiableAt_haldaneSphereVector (differentiableAt_const (0 : ℝ)) hg
      (by simpa [Complex.normSq_apply, sq] using (Complex.normSq_pos.mpr hg0).ne')
  have hd2 : ∀ i : Fin 2, coordDeriv i n K 2 = 0 := fun i ↦ by
    rw [← coordDeriv_pi_apply i hdiff 2, show (fun q ↦ n q 2) = fun _ ↦ 0 from funext hn2,
      coordDeriv_const]
  rw [haldaneLowerBandCurvature_apply, solidAngleDensity_apply]
  change -(1 / 2 : ℝ) * (n K ⬝ᵥ (coordDeriv 0 n K ⨯₃ coordDeriv 1 n K)) = 0
  simp only [dotProduct, Fin.sum_univ_three, cross_apply]; dsimp; rw [hn2 K, hd2 0, hd2 1]; ring

private example :
    let g : Vec2R → ℂ := fun K ↦ (K 0 : ℂ) + Complex.I
    let K : Vec2R := ![1, 0]
    DifferentiableAt ℝ g K ∧ g K ≠ 0 ∧ haldaneLowerBandCurvature (fun _ ↦ 0) g K = 0 := by
  intro g K
  have hg : DifferentiableAt ℝ g K :=
    (differentiableAt_ofReal
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt).add_const
      Complex.I
  have hg0 : g K ≠ 0 := fun h ↦ by simpa [g] using congrArg Complex.im h
  exact ⟨hg, hg0, haldaneLowerBandCurvature_zero_f_eq_zero hg hg0⟩

/-- Odd `f(-K) = -f(K)` with `g(-K) = conj(g(K))` makes `haldaneLowerBandCurvature` even. -/
theorem haldaneLowerBandCurvature_odd_f_even {f : Vec2R → ℝ} {g : Vec2R → ℂ}
    (hf : ∀ q : Vec2R, f (-q) = -f q) (hg : ∀ q : Vec2R, g (-q) = starRingEnd ℂ (g q))
    (K : Vec2R) (hf_diff : DifferentiableAt ℝ f K) (hg_diff : DifferentiableAt ℝ g K)
    (hgap : f K ^ 2 + (g K).re ^ 2 + (g K).im ^ 2 ≠ 0) :
    haldaneLowerBandCurvature f g (-K) = haldaneLowerBandCurvature f g K := by
  simpa using haldaneSphereVector_symm_curvature (s₂ := -1) (by norm_num)
    (fun q ↦ by simpa using hf q) hg K hf_diff hg_diff hgap

/-- Regular hexagonal first Brillouin zone of the honeycomb lattice with lattice constant `d`. -/
noncomputable def honeycombBZHexagon (d : ℝ) : Set Vec2R :=
  {K | |K 1| ≤ 2 * Real.pi / (Real.sqrt 3 * |d|) ∧
    |Real.sqrt 3 * K 0 + K 1| ≤ 4 * Real.pi / (Real.sqrt 3 * |d|) ∧
    |Real.sqrt 3 * K 0 - K 1| ≤ 4 * Real.pi / (Real.sqrt 3 * |d|)}

lemma honeycombBZHexagon_def (d : ℝ) : honeycombBZHexagon d =
    {K | |K 1| ≤ 2 * Real.pi / (Real.sqrt 3 * |d|) ∧
      |Real.sqrt 3 * K 0 + K 1| ≤ 4 * Real.pi / (Real.sqrt 3 * |d|) ∧
      |Real.sqrt 3 * K 0 - K 1| ≤ 4 * Real.pi / (Real.sqrt 3 * |d|)} := by rfl

@[simp, grind =] lemma honeycombBZHexagon_mem_iff (d : ℝ) (K : Vec2R) :
    K ∈ honeycombBZHexagon d ↔ |K 1| ≤ 2 * Real.pi / (Real.sqrt 3 * |d|) ∧
      |Real.sqrt 3 * K 0 + K 1| ≤ 4 * Real.pi / (Real.sqrt 3 * |d|) ∧
      |Real.sqrt 3 * K 0 - K 1| ≤ 4 * Real.pi / (Real.sqrt 3 * |d|) := by exact Iff.rfl

/-- Inversion symmetry `-K ∈ honeycombBZHexagon d ↔ K ∈ honeycombBZHexagon d`. -/
theorem honeycombBZHexagon_neg_mem_iff (d : ℝ) (K : Vec2R) :
    -K ∈ honeycombBZHexagon d ↔ K ∈ honeycombBZHexagon d := by
  simp only [honeycombBZHexagon_mem_iff, Pi.neg_apply, abs_neg]
  rw [show Real.sqrt 3 * -K 0 + -K 1 = -(Real.sqrt 3 * K 0 + K 1) by ring, abs_neg,
    show Real.sqrt 3 * -K 0 - -K 1 = -(Real.sqrt 3 * K 0 - K 1) by ring, abs_neg]

private lemma honeycombBZHexagon_isClosed (d : ℝ) : IsClosed (honeycombBZHexagon d) := by
  have hset : honeycombBZHexagon d =
      {K : Vec2R | |K 1| ≤ 2 * Real.pi / (Real.sqrt 3 * |d|)} ∩
        ({K : Vec2R | |Real.sqrt 3 * K 0 + K 1| ≤ 4 * Real.pi / (Real.sqrt 3 * |d|)} ∩
          {K : Vec2R | |Real.sqrt 3 * K 0 - K 1| ≤ 4 * Real.pi / (Real.sqrt 3 * |d|)}) := by
    ext K; simp [honeycombBZHexagon_mem_iff]
  rw [hset]
  exact (isClosed_le (continuous_apply 1).abs continuous_const).inter
    ((isClosed_le ((continuous_const.mul (continuous_apply 0)).add (continuous_apply 1)).abs
      continuous_const).inter
    (isClosed_le ((continuous_const.mul (continuous_apply 0)).sub (continuous_apply 1)).abs
      continuous_const))

private lemma honeycombBZHexagon_isCompact {d : ℝ} (hd : d ≠ 0) :
    IsCompact (honeycombBZHexagon d) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hda : 0 < |d| := abs_pos.mpr hd
  let M : ℝ := 4 * Real.pi / (3 * |d|) + 2 * Real.pi / (Real.sqrt 3 * |d|)
  refine (isCompact_univ_pi fun _ : Fin 2 ↦
      (isCompact_Icc : IsCompact (Set.Icc (-M) M))).of_isClosed_subset
    (honeycombBZHexagon_isClosed d) fun K hK ↦ ?_
  rw [honeycombBZHexagon_mem_iff] at hK
  have hk1 : |K 1| ≤ M := hK.1.trans (le_add_of_nonneg_left (by positivity))
  have hk0_aux : (2 * Real.sqrt 3) * |K 0| ≤ 8 * Real.pi / (Real.sqrt 3 * |d|) := by
    calc (2 * Real.sqrt 3) * |K 0|
        = |2 * Real.sqrt 3| * |K 0| := by rw [abs_of_pos (show 0 < 2 * Real.sqrt 3 by positivity)]
      _ = |(Real.sqrt 3 * K 0 + K 1) + (Real.sqrt 3 * K 0 - K 1)| := by
          rw [← abs_mul]; congr 1; ring
      _ ≤ |Real.sqrt 3 * K 0 + K 1| + |Real.sqrt 3 * K 0 - K 1| := abs_add_le _ _
      _ ≤ 4 * Real.pi / (Real.sqrt 3 * |d|) + 4 * Real.pi / (Real.sqrt 3 * |d|) :=
          add_le_add hK.2.1 hK.2.2
      _ = 8 * Real.pi / (Real.sqrt 3 * |d|) := by ring
  have hk0 : |K 0| ≤ M := by
    have hdiv : |K 0| ≤ (8 * Real.pi / (Real.sqrt 3 * |d|)) / (2 * Real.sqrt 3) :=
      (le_div_iff₀' (by positivity)).mpr hk0_aux
    have heq : (8 * Real.pi / (Real.sqrt 3 * |d|)) / (2 * Real.sqrt 3) =
        4 * Real.pi / (3 * |d|) := by
      rw [div_div, show Real.sqrt 3 * |d| * (2 * Real.sqrt 3) = 2 * (Real.sqrt 3 ^ 2 * |d|) by
        ring, hsq3]
      ring
    exact hdiv.trans (heq ▸ le_add_of_nonneg_right (by positivity))
  intro i _
  fin_cases i
  · exact abs_le.mp hk0
  · exact abs_le.mp hk1

/-- Vanishing Chern integral of `haldaneCouplingG α d` with any even `f`. -/
theorem haldaneCouplingG_even_f_chern_eq_zero (α : ℝ) {d : ℝ} (hd : d ≠ 0) {f : Vec2R → ℝ}
    (hf : ∀ q : Vec2R, f (-q) = f q) (hf_c1 : ContDiff ℝ 1 f)
    {S : Set Vec2R} (hS_meas : MeasurableSet S) (hS : ∀ K : Vec2R, -K ∈ S ↔ K ∈ S)
    (hgap_bz : ∀ K ∈ honeycombBZHexagon d, haldaneCouplingG α d K = 0 → f K ≠ 0)
    (hgap_S : ∀ K ∈ S, haldaneCouplingG α d K = 0 → f K ≠ 0)
    (hint : IntegrableOn (haldaneLowerBandCurvature f (haldaneCouplingG α d)) S) :
    (2 * Real.pi)⁻¹ * ∫ K in honeycombBZHexagon d,
        haldaneLowerBandCurvature f (haldaneCouplingG α d) K = 0 ∧
      (2 * Real.pi)⁻¹ * ∫ K in S, haldaneLowerBandCurvature f (haldaneCouplingG α d) K = 0 := by
  have hbz_closed : IsClosed (honeycombBZHexagon d) := honeycombBZHexagon_isClosed d
  have hbz_compact : IsCompact (honeycombBZHexagon d) := honeycombBZHexagon_isCompact hd
  have hbz_meas : MeasurableSet (honeycombBZHexagon d) := hbz_closed.measurableSet
  have hgap_bz_sum : ∀ K ∈ honeycombBZHexagon d,
      f K ^ 2 + (haldaneCouplingG α d K).re ^ 2 + (haldaneCouplingG α d K).im ^ 2 ≠ 0 :=
    fun K hK ↦ haldaneGap_ne_zero (hgap_bz K hK)
  have hgap_S_sum : ∀ K ∈ S,
      f K ^ 2 + (haldaneCouplingG α d K).re ^ 2 + (haldaneCouplingG α d K).im ^ 2 ≠ 0 :=
    fun K hK ↦ haldaneGap_ne_zero (hgap_S K hK)
  have hcont_bz : ContinuousOn (haldaneLowerBandCurvature f (haldaneCouplingG α d))
      (honeycombBZHexagon d) := fun K hK ↦
    (continuousAt_haldaneLowerBandCurvature hf_c1.contDiffAt
      ((haldaneCouplingG_contDiff α d).of_le le_top).contDiffAt
      (hgap_bz_sum K hK)).continuousWithinAt
  have hint_bz : IntegrableOn (haldaneLowerBandCurvature f (haldaneCouplingG α d))
      (honeycombBZHexagon d) := hcont_bz.integrableOn_compact hbz_compact
  have hf_diff : ∀ K : Vec2R, DifferentiableAt ℝ f K := hf_c1.differentiable one_ne_zero
  have hg_diff : ∀ K : Vec2R, DifferentiableAt ℝ (haldaneCouplingG α d) K :=
    (haldaneCouplingG_contDiff α d).differentiable (by norm_num)
  exact ⟨haldaneChern_even_f_eq_zero hf (haldaneCouplingG_conj_neg α d) hbz_meas
      (honeycombBZHexagon_neg_mem_iff d) (fun K _ ↦ hf_diff K) (fun K _ ↦ hg_diff K)
      hgap_bz_sum hint_bz,
    haldaneChern_even_f_eq_zero hf (haldaneCouplingG_conj_neg α d) hS_meas hS
      (fun K _ ↦ hf_diff K) (fun K _ ↦ hg_diff K) hgap_S_sum hint⟩

private example :
    let f : Vec2R → ℝ := fun _ ↦ 1
    let S : Set Vec2R := honeycombBZHexagon 1
    ContDiff ℝ 1 f ∧ MeasurableSet S ∧ (∀ K : Vec2R, -K ∈ S ↔ K ∈ S) ∧
      (∀ K ∈ honeycombBZHexagon 1, haldaneCouplingG 1 1 K = 0 → f K ≠ 0) ∧
      (∀ K ∈ S, haldaneCouplingG 1 1 K = 0 → f K ≠ 0) ∧
      IntegrableOn (haldaneLowerBandCurvature f (haldaneCouplingG 1 1)) S ∧
      (2 * Real.pi)⁻¹ * ∫ K in honeycombBZHexagon 1,
        haldaneLowerBandCurvature f (haldaneCouplingG 1 1) K = 0 ∧
      (2 * Real.pi)⁻¹ * ∫ K in S, haldaneLowerBandCurvature f (haldaneCouplingG 1 1) K = 0 := by
  intro f S
  have hf_even : ∀ q : Vec2R, f (-q) = f q := fun _ ↦ rfl
  have hf_c1 : ContDiff ℝ 1 f := contDiff_const
  have hS_meas : MeasurableSet S := (honeycombBZHexagon_isClosed 1).measurableSet
  have hS : ∀ K : Vec2R, -K ∈ S ↔ K ∈ S := honeycombBZHexagon_neg_mem_iff 1
  have hgap : ∀ K ∈ S, haldaneCouplingG 1 1 K = 0 → f K ≠ 0 := fun _ _ _ ↦ one_ne_zero
  have hcont : ContinuousOn (haldaneLowerBandCurvature f (haldaneCouplingG 1 1)) S :=
    fun K _ ↦ (continuousAt_haldaneLowerBandCurvature hf_c1.contDiffAt
      ((haldaneCouplingG_contDiff 1 1).of_le le_top).contDiffAt
      (by dsimp only [f]; positivity)).continuousWithinAt
  have hint : IntegrableOn (haldaneLowerBandCurvature f (haldaneCouplingG 1 1)) S :=
    hcont.integrableOn_compact (honeycombBZHexagon_isCompact one_ne_zero)
  have hres := haldaneCouplingG_even_f_chern_eq_zero 1 one_ne_zero hf_even hf_c1 hS_meas hS
    hgap hgap hint
  exact ⟨hf_c1, hS_meas, hS, hgap, hgap, hint, hres.1, hres.2⟩

/-- Zero Berry curvature a.e. and zero Chern integral of `haldaneCouplingG α d` when `f = 0`. -/
theorem haldaneCouplingG_zero_f_chern_eq_zero {α d : ℝ} (hα : α ≠ 0) (hd : d ≠ 0)
    (S : Set Vec2R) :
    (∀ K : Vec2R, haldaneCouplingG α d K ≠ 0 →
        haldaneLowerBandCurvature (fun _ ↦ 0) (haldaneCouplingG α d) K = 0) ∧
      IntegrableOn (haldaneLowerBandCurvature (fun _ ↦ 0) (haldaneCouplingG α d)) S ∧
      (2 * Real.pi)⁻¹ * ∫ K in S,
        haldaneLowerBandCurvature (fun _ ↦ 0) (haldaneCouplingG α d) K = 0 := by
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hpt : ∀ K : Vec2R, haldaneCouplingG α d K ≠ 0 →
      haldaneLowerBandCurvature (fun _ ↦ 0) (haldaneCouplingG α d) K = 0 := fun K hK ↦
    haldaneLowerBandCurvature_zero_f_eq_zero
      ((haldaneCouplingG_contDiff α d).differentiable (by norm_num) K) hK
  have hsub : {K : Vec2R | haldaneCouplingG α d K = 0} ⊆
      ⋃ k : ℤ, {K : Vec2R | K 1 = (k : ℝ) * (2 * Real.pi / (Real.sqrt 3 * d))} := by
    intro K hK
    change haldaneCouplingG α d K = 0 at hK
    rw [haldaneCouplingG_eq_cos_exp] at hK
    have hfac : 1 + 2 * (Real.cos (K 0 * d / 2) : ℂ) *
        Complex.exp (Complex.I * ((Real.sqrt 3 * d * K 1 / 2 : ℝ) : ℂ)) = 0 := by
      rcases mul_eq_zero.mp hK with hpre | hfac
      · exfalso
        exact mul_ne_zero (ofReal_ne_zero.mpr hα) (Complex.exp_ne_zero _) hpre
      · exact hfac
    have hexp : Complex.exp (Complex.I * ((Real.sqrt 3 * d * K 1 / 2 : ℝ) : ℂ)) =
        (Real.cos (Real.sqrt 3 * d * K 1 / 2) : ℂ) +
          (Real.sin (Real.sqrt 3 * d * K 1 / 2) : ℂ) * Complex.I := by
      rw [mul_comm, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    rw [hexp] at hfac
    have hfac' : ((1 + 2 * Real.cos (K 0 * d / 2) * Real.cos (Real.sqrt 3 * d * K 1 / 2) : ℝ) :
          ℂ) + ((2 * Real.cos (K 0 * d / 2) * Real.sin (Real.sqrt 3 * d * K 1 / 2) : ℝ) : ℂ) *
            Complex.I = 0 := by
      calc ((1 + 2 * Real.cos (K 0 * d / 2) * Real.cos (Real.sqrt 3 * d * K 1 / 2) : ℝ) : ℂ) +
          ((2 * Real.cos (K 0 * d / 2) * Real.sin (Real.sqrt 3 * d * K 1 / 2) : ℝ) : ℂ) *
            Complex.I
          = 1 + 2 * (Real.cos (K 0 * d / 2) : ℂ) *
              ((Real.cos (Real.sqrt 3 * d * K 1 / 2) : ℂ) +
                (Real.sin (Real.sqrt 3 * d * K 1 / 2) : ℂ) * Complex.I) := by
            push_cast; ring
        _ = 0 := hfac
    have hre : 1 + 2 * Real.cos (K 0 * d / 2) * Real.cos (Real.sqrt 3 * d * K 1 / 2) = 0 := by
      have hre' := congrArg Complex.re hfac'
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.zero_re] at hre'
      linarith
    have him : 2 * Real.cos (K 0 * d / 2) * Real.sin (Real.sqrt 3 * d * K 1 / 2) = 0 := by
      have him' := congrArg Complex.im hfac'
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, Complex.zero_im] at him'
      linarith
    have hcos : Real.cos (K 0 * d / 2) ≠ 0 := fun hc ↦ by
      rw [hc] at hre; norm_num at hre
    have hsin : Real.sin (Real.sqrt 3 * d * K 1 / 2) = 0 := by
      rcases mul_eq_zero.mp him with h2c | hs
      · exfalso
        exact (mul_ne_zero (by norm_num) hcos) h2c
      · exact hs
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    have hk2 : Real.sqrt 3 * d * K 1 = (k : ℝ) * (2 * Real.pi) := by linarith
    calc K 1 = (Real.sqrt 3 * d * K 1) / (Real.sqrt 3 * d) := by field_simp [hs3, hd]
      _ = ((k : ℝ) * (2 * Real.pi)) / (Real.sqrt 3 * d) := by rw [hk2]
      _ = (k : ℝ) * (2 * Real.pi / (Real.sqrt 3 * d)) := by ring
  have hline : ∀ c : ℝ, volume {K : Vec2R | K 1 = c} = 0 := fun c ↦ by
    have hmp : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)) volume
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      measurePreserving_piFinTwo (fun _ : Fin 2 ↦ (volume : Measure ℝ))
    have hpre : {K : Vec2R | K 1 = c} =
        MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ) ⁻¹' (Set.univ ×ˢ {c}) := by
      ext K
      exact ⟨fun h ↦ ⟨trivial, h⟩, fun h ↦ h.2⟩
    rw [hpre]
    exact hmp.preimage_null (by rw [Measure.prod_prod, Real.volume_singleton, mul_zero])
  have hnull : volume {K : Vec2R | haldaneCouplingG α d K = 0} = 0 :=
    measure_mono_null hsub (measure_iUnion_null fun k : ℤ ↦ hline _)
  have hae_ne : ∀ᵐ K ∂volume, haldaneCouplingG α d K ≠ 0 := compl_mem_ae_iff.mpr hnull
  have hae : haldaneLowerBandCurvature (fun _ ↦ 0) (haldaneCouplingG α d) =ᵐ[volume.restrict S]
      0 :=
    (ae_restrict_of_ae hae_ne).mono fun K hK ↦ hpt K hK
  exact ⟨hpt, integrableOn_zero.congr_fun_ae hae.symm,
    by rw [integral_eq_zero_of_ae hae, mul_zero]⟩

private example :
    (∀ K : Vec2R, haldaneCouplingG 1 1 K ≠ 0 →
        haldaneLowerBandCurvature (fun _ ↦ 0) (haldaneCouplingG 1 1) K = 0) ∧
      IntegrableOn (haldaneLowerBandCurvature (fun _ ↦ 0) (haldaneCouplingG 1 1))
        (honeycombBZHexagon 1) ∧
      (2 * Real.pi)⁻¹ * ∫ K in honeycombBZHexagon 1,
        haldaneLowerBandCurvature (fun _ ↦ 0) (haldaneCouplingG 1 1) K = 0 :=
  haldaneCouplingG_zero_f_chern_eq_zero one_ne_zero one_ne_zero (honeycombBZHexagon 1)

/-- Evenness `Ω(-K) = Ω(K)` of the Haldane Berry curvature for `haldaneCouplingF` and `G`. -/
theorem haldaneCoupling_odd_f_even (α β d : ℝ) (K : Vec2R)
    (hgap : haldaneCouplingF β d K ^ 2 + (haldaneCouplingG α d K).re ^ 2 +
      (haldaneCouplingG α d K).im ^ 2 ≠ 0) :
    haldaneLowerBandCurvature (haldaneCouplingF β d) (haldaneCouplingG α d) (-K) =
      haldaneLowerBandCurvature (haldaneCouplingF β d) (haldaneCouplingG α d) K :=
  haldaneLowerBandCurvature_odd_f_even (haldaneCouplingF_neg β d) (haldaneCouplingG_conj_neg α d)
    K ((haldaneCouplingF_contDiff β d).differentiable (by norm_num) K)
    ((haldaneCouplingG_contDiff α d).differentiable (by norm_num) K) hgap

/-- Primary Dirac corner `K₊ = (4π/(3d), 0)` of the honeycomb Brillouin zone. -/
noncomputable def haldaneDiracPointPos (d : ℝ) : Vec2R := ![4 * Real.pi / (3 * d), 0]

lemma haldaneDiracPointPos_def (d : ℝ) :
    haldaneDiracPointPos d = ![4 * Real.pi / (3 * d), 0] := by rfl

/-- Opposite Dirac corner `K₋ = (-4π/(3d), 0)` of the honeycomb Brillouin zone. -/
noncomputable def haldaneDiracPointNeg (d : ℝ) : Vec2R := ![-(4 * Real.pi / (3 * d)), 0]

lemma haldaneDiracPointNeg_def (d : ℝ) :
    haldaneDiracPointNeg d = ![-(4 * Real.pi / (3 * d)), 0] := by rfl

/-- Six corners of `honeycombBZHexagon d`: `0, 1, 2` in `K₊` and `3, 4, 5` their inversions. -/
noncomputable def haldaneBZCorners (d : ℝ) : Fin 6 → Vec2R
  | 0 => ![4 * Real.pi / (3 * d), 0]
  | 1 => ![-(2 * Real.pi / (3 * d)), 2 * Real.pi / (Real.sqrt 3 * d)]
  | 2 => ![-(2 * Real.pi / (3 * d)), -(2 * Real.pi / (Real.sqrt 3 * d))]
  | 3 => ![-(4 * Real.pi / (3 * d)), 0]
  | 4 => ![2 * Real.pi / (3 * d), -(2 * Real.pi / (Real.sqrt 3 * d))]
  | 5 => ![2 * Real.pi / (3 * d), 2 * Real.pi / (Real.sqrt 3 * d)]

lemma haldaneBZCorners_def (d : ℝ) : haldaneBZCorners d = ![
    ![4 * Real.pi / (3 * d), 0], ![-(2 * Real.pi / (3 * d)), 2 * Real.pi / (Real.sqrt 3 * d)],
    ![-(2 * Real.pi / (3 * d)), -(2 * Real.pi / (Real.sqrt 3 * d))],
    ![-(4 * Real.pi / (3 * d)), 0], ![2 * Real.pi / (3 * d), -(2 * Real.pi / (Real.sqrt 3 * d))],
    ![2 * Real.pi / (3 * d), 2 * Real.pi / (Real.sqrt 3 * d)]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma haldaneBZCorners_neg_pair (d : ℝ) (j : Fin 3) :
    haldaneBZCorners d ⟨j.val + 3, by omega⟩ = -haldaneBZCorners d ⟨j.val, by omega⟩ := by
  rw [haldaneBZCorners_def]; fin_cases j <;> ext k <;> fin_cases k <;> simp

/-- All six corners `haldaneBZCorners d i` belong to `honeycombBZHexagon d` for `d ≠ 0`. -/
theorem haldaneBZCorners_mem_hexagon {d : ℝ} (hd : d ≠ 0) (i : Fin 6) :
    haldaneBZCorners d i ∈ honeycombBZHexagon d := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have habs : ∀ c : ℝ, 0 < c →
      |c * Real.pi / (Real.sqrt 3 * d)| = c * Real.pi / (Real.sqrt 3 * |d|) := fun c hc ↦ by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hc, abs_of_pos Real.pi_pos, abs_of_pos hs3]
  have h4 : Real.sqrt 3 * (4 * Real.pi / (3 * d)) = 4 * Real.pi / (Real.sqrt 3 * d) := by
    field_simp [hs3.ne', hd]; nlinarith [hsq3]
  have h2 : Real.sqrt 3 * (2 * Real.pi / (3 * d)) = 2 * Real.pi / (Real.sqrt 3 * d) := by
    field_simp [hs3.ne', hd]; nlinarith [hsq3]
  have h012 : ∀ j : Fin 3, haldaneBZCorners d ⟨j.val, by omega⟩ ∈ honeycombBZHexagon d := fun j ↦ by
    rw [honeycombBZHexagon_mem_iff]; fin_cases j <;> simp only [haldaneBZCorners, cons_val_zero,
      cons_val_one, add_zero, sub_zero, mul_neg, neg_add_cancel, sub_self, abs_zero, abs_neg, h4,
      h2]
    · exact ⟨by positivity, le_of_eq (habs 4 (by norm_num)), le_of_eq (habs 4 (by norm_num))⟩
    · exact ⟨le_of_eq (habs 2 (by norm_num)), by positivity, le_of_eq (by
        rw [show -(2 * Real.pi / (Real.sqrt 3 * d)) - 2 * Real.pi / (Real.sqrt 3 * d) =
          -(4 * Real.pi / (Real.sqrt 3 * d)) by ring, abs_neg]; exact habs 4 (by norm_num))⟩
    · exact ⟨le_of_eq (habs 2 (by norm_num)), le_of_eq (by
        rw [show -(2 * Real.pi / (Real.sqrt 3 * d)) + -(2 * Real.pi / (Real.sqrt 3 * d)) =
          -(4 * Real.pi / (Real.sqrt 3 * d)) by ring, abs_neg]; exact habs 4 (by norm_num)),
        by positivity⟩
  rcases i with ⟨n, hn⟩; obtain h | h := lt_or_ge n 3
  · exact h012 ⟨n, h⟩
  · rw [show (⟨n, hn⟩ : Fin 6) = ⟨(⟨n - 3, by omega⟩ : Fin 3).val + 3, by omega⟩ from
      Fin.ext (by dsimp; omega), haldaneBZCorners_neg_pair d ⟨n - 3, by omega⟩,
      honeycombBZHexagon_neg_mem_iff]; exact h012 ⟨n - 3, by omega⟩

/-- Nearest-neighbor coupling `g` vanishes at all six corners `haldaneBZCorners d i` for `d ≠ 0`. -/
theorem haldaneCouplingG_vanishes_bzCorners (α : ℝ) {d : ℝ} (hd : d ≠ 0) (i : Fin 6) :
    haldaneCouplingG α d (haldaneBZCorners d i) = 0 := by
  have hv := haldaneCouplingG_vanishes_corners α hd
  fin_cases i <;> [exact hv.1; exact hv.2.2.2.2.1; exact hv.2.2.2.2.2;
    exact hv.2.1; exact hv.2.2.2.1; exact hv.2.2.1]

/-- Next-nearest-neighbor Dirac mass `f(K)` at all six corners (`-3√3 β` vs `+3√3 β`). -/
theorem haldaneCouplingF_bzCorners (β : ℝ) {d : ℝ} (hd : d ≠ 0) (i : Fin 6) :
    haldaneCouplingF β d (haldaneBZCorners d i) =
      if i.val < 3 then -3 * Real.sqrt 3 * β else 3 * Real.sqrt 3 * β := by
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hs23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hs43 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  have h12 : ∀ s : ℝ, s = 1 ∨ s = -1 → haldaneCouplingF β d ![-(2 * Real.pi / (3 * d)),
      s * (2 * Real.pi / (Real.sqrt 3 * d))] = -3 * Real.sqrt 3 * β := fun s hs ↦ by
    rw [haldaneCouplingF_apply]; simp only [cons_val_zero, cons_val_one]
    rw [show -(2 * Real.pi / (3 * d)) * d = -(2 * Real.pi / 3) by field_simp [hd],
      show (-(2 * Real.pi / (3 * d)) + Real.sqrt 3 * (s * (2 * Real.pi /
      (Real.sqrt 3 * d)))) * d / 2 = -(Real.pi / 3) + s * Real.pi by field_simp [hd, hs3],
      show (-(2 * Real.pi / (3 * d)) - Real.sqrt 3 * (s * (2 * Real.pi /
      (Real.sqrt 3 * d)))) * d / 2 = -(Real.pi / 3) - s * Real.pi by field_simp [hd, hs3]]
    rcases hs with rfl | rfl <;> [rw [show -(Real.pi / 3) + 1 * Real.pi = 2 * Real.pi / 3 by ring,
      show -(Real.pi / 3) - 1 * Real.pi = -(4 * Real.pi / 3) by ring]; rw [show -(Real.pi / 3) +
      -1 * Real.pi = -(4 * Real.pi / 3) by ring, show -(Real.pi / 3) - -1 * Real.pi =
      2 * Real.pi / 3 by ring]] <;> simp only [Real.sin_neg, hs23, hs43] <;> ring
  have h012 : ∀ j : Fin 3, haldaneCouplingF β d (haldaneBZCorners d ⟨j.val, by omega⟩) =
      -3 * Real.sqrt 3 * β := fun j ↦ by
    fin_cases j
    · exact haldaneCouplingF_dirac_mass_pos β hd
    · simpa [haldaneBZCorners] using h12 1 (Or.inl rfl)
    · simpa [haldaneBZCorners, neg_div] using h12 (-1) (Or.inr rfl)
  rcases i with ⟨n, hn⟩; obtain h | h := lt_or_ge n 3
  · simp only [h, ↓reduceIte]; exact h012 ⟨n, h⟩
  · have hnot : ¬ n < 3 := by omega
    simp only [hnot, ↓reduceIte]
    rw [show (⟨n, hn⟩ : Fin 6) =
      ⟨(⟨n - 3, by omega⟩ : Fin 3).val + 3, by omega⟩ from Fin.ext (by dsimp; omega),
      haldaneBZCorners_neg_pair d ⟨n - 3, by omega⟩, haldaneCouplingF_neg, h012 ⟨n - 3, by omega⟩]
    ring

private lemma normSq_exp_I_ofReal (x : ℝ) : normSq (Complex.exp (Complex.I * (x : ℂ))) = 1 := by
  have hc := (ofReal_cos x).symm
  have hs := (ofReal_sin x).symm
  rw [mul_comm, exp_mul_I, hc, hs, normSq_apply]
  simp only [add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_zero,
    sub_zero, add_zero, mul_one]
  linear_combination Real.cos_sq_add_sin_sq x

private lemma haldaneCouplingG_coordDeriv_at_dirac_orbit (α d : ℝ) (K : Vec2R)
    (he1 : Complex.exp (Complex.I * ((K ⬝ᵥ honeycombVecA1 d : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)))
    (he2 : Complex.exp (Complex.I * ((K ⬝ᵥ honeycombVecA2 d : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((-(2 * Real.pi / 3) : ℝ) : ℂ))) :
    let u := Complex.exp (-Complex.I * ((K 1 * d / Real.sqrt 3 : ℝ) : ℂ))
    normSq u = 1 ∧ coordDeriv 0 (haldaneCouplingG α d) K =
      u * -((Real.sqrt 3 * α * d / 2 : ℝ) : ℂ) ∧ coordDeriv 1 (haldaneCouplingG α d) K =
      u * (-((Real.sqrt 3 * α * d / 2 : ℝ) : ℂ) * Complex.I) := by
  intro u; let a1 := honeycombVecA1 d; let a2 := honeycombVecA2 d
  have hc1 : Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) =
      -(1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
    rw [mul_comm, exp_mul_I, show ((2 * Real.pi / 3 : ℝ) : ℂ) = ((Real.pi - Real.pi / 3 : ℝ) : ℂ)
      by push_cast; ring, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]; push_cast; ring
  have hc2 : Complex.exp (Complex.I * ((-(2 * Real.pi / 3) : ℝ) : ℂ)) =
      -(1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
    rw [mul_comm, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]; push_cast; ring
  have h0 : 1 + Complex.exp (Complex.I * ((K ⬝ᵥ a1 : ℝ) : ℂ)) +
      Complex.exp (Complex.I * ((K ⬝ᵥ a2 : ℝ) : ℂ)) = 0 := by rw [he1, he2, hc1, hc2]; ring
  have hdot : ∀ (j : Fin 2) (v : Vec2R), HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I *
      (((K + t • stdBasis j) ⬝ᵥ v : ℝ) : ℂ))) (Complex.I * ((v j : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((K ⬝ᵥ v : ℝ) : ℂ))) 0 := fun j v ↦ by
    have hl : HasDerivAt (fun t : ℝ ↦ (K + t • stdBasis j) ⬝ᵥ v) (v j) 0 :=
      (((hasDerivAt_const 0 (K ⬝ᵥ v)).add ((hasDerivAt_id 0).mul_const (v j))).congr_deriv
        (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
          simp only [dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          fin_cases j <;> simp <;> ring)
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      ((ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hl).const_mul Complex.I).cexp
  have hder : ∀ j : Fin 2, coordDeriv j (haldaneCouplingG α d) K = (α : ℂ) * u *
      (Complex.I * ((a1 j : ℝ) : ℂ) * Complex.exp (Complex.I * ((K ⬝ᵥ a1 : ℝ) : ℂ)) +
        Complex.I * ((a2 j : ℝ) : ℂ) * Complex.exp (Complex.I * ((K ⬝ᵥ a2 : ℝ) : ℂ))) := fun j ↦ by
    have hA := ((((ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (((((hasDerivAt_id 0).mul_const
      (stdBasis j 1)).const_add (K 1)).mul_const d).div_const (Real.sqrt 3))).const_mul
      (-Complex.I)).cexp).const_mul (α : ℂ))
    have hg := coordDeriv_eq_of_hasDerivAt_line ((haldaneCouplingG_contDiff α d).differentiable
      (by norm_num) K) j ((hA.mul (((hasDerivAt_const 0 (1 : ℂ)).add (hdot j a1)).add
      (hdot j a2))).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        simp [haldaneCouplingG_apply, a1, a2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]))
    simp only [Function.comp_apply, Pi.add_apply, id_eq, zero_mul, add_zero, zero_smul,
      ofRealCLM_apply] at hg
    rw [hg, h0, mul_zero, zero_add]; dsimp [u]; ring
  refine ⟨by
      dsimp [u]
      rw [show -Complex.I * ((K 1 * d / Real.sqrt 3 : ℝ) : ℂ) =
        Complex.I * ((-(K 1 * d / Real.sqrt 3) : ℝ) : ℂ) by push_cast; ring]
      exact normSq_exp_I_ofReal _,
    ?_, ?_⟩
  · rw [hder 0]; dsimp [a1, a2]; rw [he1, he2, hc1, hc2, honeycombVecA1_zero, honeycombVecA2_zero,
      show Complex.I * ((d / 2 : ℝ) : ℂ) * (-(1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I) +
      Complex.I * ((-(d / 2) : ℝ) : ℂ) * (-(1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℝ) * Complex.I) =
      ((Real.sqrt 3 * d / 2 : ℝ) : ℂ) * Complex.I ^ 2 by push_cast; ring, I_sq]; push_cast; ring
  · rw [hder 1]; dsimp [a1, a2]; rw [he1, he2, hc1, hc2, honeycombVecA1_one, honeycombVecA2_one]
    push_cast; ring

/-- First-order partial derivatives of `haldaneCouplingG α d` at `K₊` (`topology-book.tex:707`). -/
theorem haldaneCouplingG_coordDeriv_diracPos (α d : ℝ) :
    coordDeriv 0 (haldaneCouplingG α d) (haldaneDiracPointPos d) =
        -((Real.sqrt 3 * α * d / 2 : ℝ) : ℂ) ∧
      coordDeriv 1 (haldaneCouplingG α d) (haldaneDiracPointPos d) =
        -((Real.sqrt 3 * α * d / 2 : ℝ) : ℂ) * Complex.I := by
  by_cases hd : d = 0
  · subst hd
    rw [show haldaneCouplingG α 0 = fun _ ↦ (α : ℂ) * 3 from funext fun q ↦ by
        conv_lhs => simp
        ring,
      coordDeriv_const, coordDeriv_const]
    norm_num
  · have horb := haldaneCouplingG_coordDeriv_at_dirac_orbit α d (haldaneDiracPointPos d)
      (by rw [show haldaneDiracPointPos d ⬝ᵥ honeycombVecA1 d = 2 * Real.pi / 3 by
        simp [haldaneDiracPointPos, dotProduct, Fin.sum_univ_two]; field_simp [hd]; ring])
      (by rw [show haldaneDiracPointPos d ⬝ᵥ honeycombVecA2 d = -(2 * Real.pi / 3) by
        simp [haldaneDiracPointPos, dotProduct, Fin.sum_univ_two]; field_simp [hd]; ring])
    have hu1 : Complex.exp (-Complex.I *
        ((haldaneDiracPointPos d 1 * d / Real.sqrt 3 : ℝ) : ℂ)) = 1 := by
      simp [haldaneDiracPointPos]
    dsimp only at horb; rw [hu1, one_mul, one_mul] at horb; exact horb.2

/-- First-order partial derivatives of `haldaneCouplingG α d` at `K₋` (`topology-book.tex:707`). -/
theorem haldaneCouplingG_coordDeriv_diracNeg (α d : ℝ) :
    coordDeriv 0 (haldaneCouplingG α d) (haldaneDiracPointNeg d) =
        ((Real.sqrt 3 * α * d / 2 : ℝ) : ℂ) ∧
      coordDeriv 1 (haldaneCouplingG α d) (haldaneDiracPointNeg d) =
        -((Real.sqrt 3 * α * d / 2 : ℝ) : ℂ) * Complex.I := by
  have hneg : haldaneDiracPointNeg d = -haldaneDiracPointPos d := by
    ext i; fin_cases i <;> simp [haldaneDiracPointNeg, haldaneDiracPointPos]
  have hder : ∀ j : Fin 2, coordDeriv j (haldaneCouplingG α d) (haldaneDiracPointNeg d) =
      -starRingEnd ℂ (coordDeriv j (haldaneCouplingG α d) (haldaneDiracPointPos d)) := fun j ↦ by
    have h1 := coordDeriv_neg_arg j (haldaneCouplingG α d) (haldaneDiracPointPos d)
    rw [show (fun q ↦ haldaneCouplingG α d (-q)) = fun q ↦ starRingEnd ℂ (haldaneCouplingG α d q)
      from funext (haldaneCouplingG_conj_neg α d), coordDeriv_star] at h1
    rw [hneg]; exact neg_eq_iff_eq_neg.mp h1.symm
  have hp := haldaneCouplingG_coordDeriv_diracPos α d
  rw [hder 0, hder 1, hp.1, hp.2]; simp only [map_neg, map_mul, conj_ofReal, conj_I]
  exact ⟨by ring, by ring⟩

/-- Linearized Dirac-cone coupling at `K₊`: `g_+(q) = -(√3 α d / 2)(q₀ + i q₁)`. -/
noncomputable def haldaneDiracGPos (α d : ℝ) (q : Vec2R) : ℂ :=
  -((Real.sqrt 3 * α * d / 2 : ℝ) : ℂ) * ((q 0 : ℂ) + Complex.I * (q 1 : ℂ))

lemma haldaneDiracGPos_def (α d : ℝ) : haldaneDiracGPos α d = fun q : Vec2R ↦
    -((Real.sqrt 3 * α * d / 2 : ℝ) : ℂ) * ((q 0 : ℂ) + Complex.I * (q 1 : ℂ)) := by rfl

@[simp, grind =] lemma haldaneDiracGPos_apply (α d : ℝ) (q : Vec2R) : haldaneDiracGPos α d q =
    -((Real.sqrt 3 * α * d / 2 : ℝ) : ℂ) * ((q 0 : ℂ) + Complex.I * (q 1 : ℂ)) := by rfl

/-- Linearized Dirac-cone coupling at `K₋`: `g_-(q) = +(√3 α d / 2)(q₀ - i q₁)`. -/
noncomputable def haldaneDiracGNeg (α d : ℝ) (q : Vec2R) : ℂ :=
  ((Real.sqrt 3 * α * d / 2 : ℝ) : ℂ) * ((q 0 : ℂ) - Complex.I * (q 1 : ℂ))

lemma haldaneDiracGNeg_def (α d : ℝ) : haldaneDiracGNeg α d = fun q : Vec2R ↦
    ((Real.sqrt 3 * α * d / 2 : ℝ) : ℂ) * ((q 0 : ℂ) - Complex.I * (q 1 : ℂ)) := by rfl

@[simp, grind =] lemma haldaneDiracGNeg_apply (α d : ℝ) (q : Vec2R) : haldaneDiracGNeg α d q =
    ((Real.sqrt 3 * α * d / 2 : ℝ) : ℂ) * ((q 0 : ℂ) - Complex.I * (q 1 : ℂ)) := by rfl

private lemma coordDeriv_linear2C (a b : ℂ) (j : Fin 2) :
    coordDeriv j (fun q : Vec2R ↦ a * (q 0 : ℂ) + b * (q 1 : ℂ)) 0 = if j = 0 then a else b := by
  have hq0 : ∀ k : Fin 2, DifferentiableAt ℝ (fun q : Vec2R ↦ q k) 0 := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).differentiableAt
  have hq : ∀ k : Fin 2, DifferentiableAt ℝ (fun q : Vec2R ↦ (q k : ℂ)) 0 :=
    fun k ↦ ofRealCLM.differentiableAt.comp 0 (hq0 k)
  have hdp : ∀ k : Fin 2, coordDeriv j (fun q : Vec2R ↦ q k) 0 = if k = j then 1 else 0 :=
    fun k ↦ coordDeriv_comp_proj j k 0 (hasDerivAt_id 0)
  rw [coordDeriv_add j ((hq 0).const_mul a) ((hq 1).const_mul b), coordDeriv_const_mul j a (hq 0),
    coordDeriv_const_mul j b (hq 1), coordDeriv_ofReal j (hq0 0), coordDeriv_ofReal j (hq0 1),
    hdp 0, hdp 1]; fin_cases j <;> simp

/-- Exact Fréchet-derivative linearization of `haldaneCouplingG α d` at `K₊` and `K₋`. -/
theorem haldaneDiracG_linearization (α d : ℝ) (q : Vec2R) :
    fderiv ℝ (haldaneCouplingG α d) (haldaneDiracPointPos d) q = haldaneDiracGPos α d q ∧
      fderiv ℝ (haldaneCouplingG α d) (haldaneDiracPointNeg d) q = haldaneDiracGNeg α d q ∧
      coordDeriv 0 (haldaneDiracGPos α d) 0 =
        coordDeriv 0 (haldaneCouplingG α d) (haldaneDiracPointPos d) ∧
      coordDeriv 1 (haldaneDiracGPos α d) 0 =
        coordDeriv 1 (haldaneCouplingG α d) (haldaneDiracPointPos d) ∧
      coordDeriv 0 (haldaneDiracGNeg α d) 0 =
        coordDeriv 0 (haldaneCouplingG α d) (haldaneDiracPointNeg d) ∧
      coordDeriv 1 (haldaneDiracGNeg α d) 0 =
        coordDeriv 1 (haldaneCouplingG α d) (haldaneDiracPointNeg d) := by
  have hp := haldaneCouplingG_coordDeriv_diracPos α d
  have hm := haldaneCouplingG_coordDeriv_diracNeg α d
  have hf_eq : ∀ K, fderiv ℝ (haldaneCouplingG α d) K q = (q 0 : ℂ) * coordDeriv 0
      (haldaneCouplingG α d) K + (q 1 : ℂ) * coordDeriv 1 (haldaneCouplingG α d) K := fun K ↦ by
    have hd : q = q 0 • stdBasis 0 + q 1 • stdBasis 1 := by
      ext j; fin_cases j <;> simp [stdBasis_apply]
    conv_lhs => rw [hd]; simp only [map_add, map_smul, Complex.real_smul]
    rw [← coordDeriv_apply, ← coordDeriv_apply]
  let c : ℂ := ((Real.sqrt 3 * α * d / 2 : ℝ) : ℂ)
  have hGp : haldaneDiracGPos α d = fun y : Vec2R ↦
      (-c) * (y 0 : ℂ) + (-c * Complex.I) * (y 1 : ℂ) :=
    funext fun y ↦ by simp [haldaneDiracGPos_apply, c]; ring
  have hGn : haldaneDiracGNeg α d = fun y : Vec2R ↦
      c * (y 0 : ℂ) + (-c * Complex.I) * (y 1 : ℂ) :=
    funext fun y ↦ by simp [haldaneDiracGNeg_apply, c]; ring
  refine ⟨by rw [hf_eq, hp.1, hp.2, haldaneDiracGPos_apply]; ring,
    by rw [hf_eq, hm.1, hm.2, haldaneDiracGNeg_apply]; ring,
    by rw [hGp, coordDeriv_linear2C, hp.1]; rfl, by rw [hGp, coordDeriv_linear2C, hp.2]; simp [c],
    by rw [hGn, coordDeriv_linear2C, hm.1]; rfl, by rw [hGn, coordDeriv_linear2C, hm.2]; simp [c]⟩

private lemma haldaneLowerBandCurvature_at_g_zero {f : Vec2R → ℝ} {g : Vec2R → ℂ} {K : Vec2R}
    (hf : DifferentiableAt ℝ f K) (hg : DifferentiableAt ℝ g K) (hg0 : g K = 0) (hf0 : f K ≠ 0) :
    haldaneLowerBandCurvature f g K = -(1 / 2 : ℝ) * f K *
      (starRingEnd ℂ (coordDeriv 0 g K) * coordDeriv 1 g K).im / |f K| ^ 3 := by
  have hne : f K ^ 2 + (g K).re ^ 2 + (g K).im ^ 2 ≠ 0 := by rw [hg0]; simp [hf0]
  have hpos : 0 < f K ^ 2 + (g K).re ^ 2 + (g K).im ^ 2 := lt_of_le_of_ne (by positivity) hne.symm
  have hre : DifferentiableAt ℝ (fun q ↦ (g q).re) K := reCLM.differentiableAt.comp K hg
  have him : DifferentiableAt ℝ (fun q ↦ (g q).im) K := imCLM.differentiableAt.comp K hg
  let s : Vec2R → ℝ := fun q ↦ (Real.sqrt (f q ^ 2 + (g q).re ^ 2 + (g q).im ^ 2))⁻¹
  have hs : DifferentiableAt ℝ s K :=
    ((((hf.pow 2).add (hre.pow 2)).add (him.pow 2)).sqrt hne).inv (Real.sqrt_pos.mpr hpos).ne'
  have hv : DifferentiableAt ℝ (fun q : Vec2R ↦ ![-(g q).re, (g q).im, -(f q)]) K :=
    differentiableAt_pi.mpr fun i ↦ by fin_cases i <;> [exact hre.neg; exact him; exact hf.neg]
  have hdv : ∀ j : Fin 2, coordDeriv j (fun q : Vec2R ↦ ![-(g q).re, (g q).im, -(f q)]) K 0 =
      -(coordDeriv j g K).re ∧ coordDeriv j (fun q : Vec2R ↦ ![-(g q).re, (g q).im, -(f q)]) K 1
      = (coordDeriv j g K).im := fun j ↦ ⟨by
        rw [← coordDeriv_pi_apply j hv 0]
        exact (coordDeriv_neg j (fun q ↦ (g q).re) K).trans
          (congrArg Neg.neg (coordDeriv_comp_clm reCLM j hg)),
      by rw [← coordDeriv_pi_apply j hv 1]; exact coordDeriv_comp_clm imCLM j hg⟩
  rw [haldaneLowerBandCurvature_apply, solidAngleDensity_apply,
    show (fun q ↦ haldaneSphereVector (f q) (g q)) = fun q ↦
      s q • ![-(g q).re, (g q).im, -(f q)] from funext fun q ↦ haldaneSphereVector_def _ _,
    coordDeriv_smul 0 hs hv, coordDeriv_smul 1 hs hv]
  simp only [dotProduct, Fin.sum_univ_three, cross_apply]; dsimp [s]
  rw [haldaneSphereVector_def, hg0, show Real.sqrt (f K ^ 2 + (0 : ℂ).re ^ 2 + (0 : ℂ).im ^ 2) =
      |f K| by simp [Real.sqrt_sq_eq_abs], (hdv 0).1, (hdv 0).2, (hdv 1).1, (hdv 1).2]
  simp only [zero_re, zero_im, neg_zero, Pi.smul_apply, cons_val_zero, cons_val_one, cons_val_two,
    vecHead, vecTail, Function.comp_apply, Fin.succ_zero_eq_one, smul_eq_mul, mul_zero, zero_add,
    add_zero, zero_mul, mul_im, conj_re, conj_im]
  field_simp [abs_ne_zero.mpr hf0]; ring

/-- Strictly positive Berry curvature at all six BZ corners (`topology-book.tex:707–711`). -/
theorem haldaneLowerBandCurvature_bzCorners {α d β : ℝ} (hd : d ≠ 0) (hβ : β ≠ 0) (i : Fin 6) :
    haldaneLowerBandCurvature (haldaneCouplingF β d) (haldaneCouplingG α d)
        (haldaneBZCorners d i) = (α ^ 2 * d ^ 2 / (72 * β ^ 2)) * realSign β := by
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hexp2pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * ↑Real.pi * Complex.I by push_cast; ring,
      exp_two_pi_mul_I]
  have h012 : ∀ j : Fin 3, haldaneLowerBandCurvature (haldaneCouplingF β d)
      (haldaneCouplingG α d) (haldaneBZCorners d ⟨j.val, by omega⟩) =
      (α ^ 2 * d ^ 2 / (72 * β ^ 2)) * realSign β := fun j ↦ by
    set K := haldaneBZCorners d ⟨j.val, by omega⟩
    have hg0 := haldaneCouplingG_vanishes_bzCorners α hd ⟨j.val, by omega⟩
    have hfK : haldaneCouplingF β d K = -3 * Real.sqrt 3 * β := by
      rw [haldaneCouplingF_bzCorners β hd]; simp [j.isLt]
    have hf_ne : haldaneCouplingF β d K ≠ 0 := by rw [hfK]; positivity
    have he12 : Complex.exp (Complex.I * ((K ⬝ᵥ honeycombVecA1 d : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) ∧ Complex.exp (Complex.I *
          ((K ⬝ᵥ honeycombVecA2 d : ℝ) : ℂ)) = Complex.exp (Complex.I *
          ((-(2 * Real.pi / 3) : ℝ) : ℂ)) := by
      fin_cases j <;> simp only [K, dotProduct, Fin.sum_univ_two, haldaneBZCorners, cons_val_zero,
        cons_val_one, honeycombVecA1_zero, honeycombVecA1_one, honeycombVecA2_zero,
          honeycombVecA2_one]
      · exact ⟨by rw [show 4 * Real.pi / (3 * d) * (d / 2) + 0 * (d * Real.sqrt 3 / 2) =
          2 * Real.pi / 3 by field_simp [hd]; ring],
          by rw [show 4 * Real.pi / (3 * d) * -(d / 2) +
          0 * (d * Real.sqrt 3 / 2) = -(2 * Real.pi / 3) by field_simp [hd]; ring]⟩
      · rw [show -(2 * Real.pi / (3 * d)) * (d / 2) + 2 * Real.pi / (Real.sqrt 3 * d) *
            (d * Real.sqrt 3 / 2) = 2 * Real.pi / 3 by field_simp [hd, hs3]; nlinarith [hsq3],
          show -(2 * Real.pi / (3 * d)) * -(d / 2) + 2 * Real.pi / (Real.sqrt 3 * d) *
            (d * Real.sqrt 3 / 2) = -(2 * Real.pi / 3) + 2 * Real.pi by
            field_simp [hd, hs3]; nlinarith [hsq3]]
        exact ⟨rfl, by rw [ofReal_add, mul_add, Complex.exp_add, hexp2pi, mul_one]⟩
      · rw [show -(2 * Real.pi / (3 * d)) * (d / 2) + -(2 * Real.pi / (Real.sqrt 3 * d)) *
            (d * Real.sqrt 3 / 2) = 2 * Real.pi / 3 - 2 * Real.pi by
            field_simp [hd, hs3]; nlinarith [hsq3],
          show -(2 * Real.pi / (3 * d)) * -(d / 2) + -(2 * Real.pi / (Real.sqrt 3 * d)) *
            (d * Real.sqrt 3 / 2) = -(2 * Real.pi / 3) by field_simp [hd, hs3]; nlinarith [hsq3]]
        exact ⟨by rw [ofReal_sub, mul_sub, Complex.exp_sub, hexp2pi, div_one], rfl⟩
    have horb := haldaneCouplingG_coordDeriv_at_dirac_orbit α d K he12.1 he12.2
    rw [haldaneLowerBandCurvature_at_g_zero ((haldaneCouplingF_contDiff β d).differentiable
      (by norm_num) K) ((haldaneCouplingG_contDiff α d).differentiable (by norm_num) K) hg0 hf_ne,
      horb.2.1, horb.2.2]
    set u := Complex.exp (-Complex.I * ((K 1 * d / Real.sqrt 3 : ℝ) : ℂ))
    have huu : starRingEnd ℂ u * u = 1 := by rw [mul_comm, mul_conj, horb.1]; simp
    have him : (starRingEnd ℂ (u * -((Real.sqrt 3 * α * d / 2 : ℝ) : ℂ)) * (u *
        (-((Real.sqrt 3 * α * d / 2 : ℝ) : ℂ) * Complex.I))).im =
        (Real.sqrt 3 * α * d / 2) ^ 2 := by
      rw [map_mul, map_neg, conj_ofReal, show starRingEnd ℂ u * -((Real.sqrt 3 * α * d / 2 : ℝ) :
          ℂ) * (u * (-((Real.sqrt 3 * α * d / 2 : ℝ) : ℂ) * Complex.I)) = (starRingEnd ℂ u * u) *
          ((((Real.sqrt 3 * α * d / 2) ^ 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        huu, one_mul, mul_I_im, ofReal_re]
    rw [him, hfK, show |-3 * Real.sqrt 3 * β| = 3 * Real.sqrt 3 * |β| by rw [abs_mul, abs_mul,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by positivity)]]
    rcases lt_or_gt_of_ne hβ with h | h <;> [rw [realSign_of_neg h, abs_of_neg h];
      rw [realSign_of_pos h, abs_of_pos h]] <;> field_simp [hβ, hs3] <;> nlinarith [hsq3]
  rcases i with ⟨n, hn⟩; obtain h | h := lt_or_ge n 3
  · exact h012 ⟨n, h⟩
  · rw [show (⟨n, hn⟩ : Fin 6) = ⟨(⟨n - 3, by omega⟩ : Fin 3).val + 3, by omega⟩ from
      Fin.ext (by dsimp; omega), haldaneBZCorners_neg_pair d ⟨n - 3, by omega⟩,
      haldaneCoupling_odd_f_even]
    · exact h012 ⟨n - 3, by omega⟩
    · rw [haldaneCouplingF_bzCorners β hd]; split_ifs <;> positivity

private lemma rpow_three_halves_haldane {s : ℝ} (hs : 0 < s) :
    s ^ (3 / 2 : ℝ) = s * Real.sqrt s := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hs, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma solidAngleDensity_linear_dirac (p₀ p₁ : ℝ) {p₂ : ℝ} (hp₂ : p₂ ≠ 0) (q : Vec2R) :
    solidAngleDensity (fun y : Vec2R ↦ (Real.sqrt ((p₀ * y 0) ^ 2 + (p₁ * y 1) ^ 2 +
      p₂ ^ 2))⁻¹ • ![p₀ * y 0, p₁ * y 1, p₂]) q =
      p₀ * p₁ * p₂ / ((p₀ * q 0) ^ 2 + (p₁ * q 1) ^ 2 + p₂ ^ 2) ^ (3 / 2 : ℝ) := by
  let s : Vec2R → ℝ := fun y ↦ (Real.sqrt ((p₀ * y 0) ^ 2 + (p₁ * y 1) ^ 2 + p₂ ^ 2))⁻¹
  let u : Vec2R → Electromagnetism.Vec3R := fun y ↦ ![p₀ * y 0, p₁ * y 1, p₂]
  have hpos : 0 < (p₀ * q 0) ^ 2 + (p₁ * q 1) ^ 2 + p₂ ^ 2 := by positivity
  have hq0 : ∀ k : Fin 2, DifferentiableAt ℝ (fun y : Vec2R ↦ y k) q := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).differentiableAt
  have hs_d : DifferentiableAt ℝ s q := (((((hq0 0).const_mul p₀).pow 2).add (((hq0 1).const_mul
    p₁).pow 2)).add (differentiableAt_const _)).sqrt hpos.ne' |>.inv (Real.sqrt_pos.mpr hpos).ne'
  have hu_d : DifferentiableAt ℝ u q := differentiableAt_pi.mpr fun i ↦ by
    fin_cases i <;>
      [exact (hq0 0).const_mul p₀; exact (hq0 1).const_mul p₁; exact differentiableAt_const p₂]
  have hdp : ∀ j k : Fin 2, coordDeriv j (fun y : Vec2R ↦ y k) q = if k = j then 1 else 0 :=
    fun j k ↦ coordDeriv_comp_proj j k q (hasDerivAt_id (q k))
  have hdu : ∀ j : Fin 2, coordDeriv j u q = if j = 0 then ![p₀, 0, 0] else ![0, p₁, 0] :=
    fun j ↦ by
    ext i; rw [← coordDeriv_pi_apply j hu_d i]
    fin_cases i
    · change coordDeriv j (fun y ↦ p₀ * y 0) q = (if j = 0 then ![p₀, 0, 0] else ![0, p₁, 0]) 0
      rw [coordDeriv_const_mul j p₀ (hq0 0), hdp j 0]; fin_cases j <;> simp
    · change coordDeriv j (fun y ↦ p₁ * y 1) q = (if j = 0 then ![p₀, 0, 0] else ![0, p₁, 0]) 1
      rw [coordDeriv_const_mul j p₁ (hq0 1), hdp j 1]; fin_cases j <;> simp
    · change coordDeriv j (fun _ ↦ p₂) q = (if j = 0 then ![p₀, 0, 0] else ![0, p₁, 0]) 2
      rw [coordDeriv_const j p₂ q]; fin_cases j <;> simp
  rw [solidAngleDensity_apply]
  change (s q • u q) ⬝ᵥ (coordDeriv 0 (fun y ↦ s y • u y) q ⨯₃ coordDeriv 1 (fun y ↦ s y • u y) q) =
    _
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [coordDeriv_smul 0 hs_d hu_d, coordDeriv_smul 1 hs_d hu_d, hdu 0, hdu 1]
  simp only [↓reduceIte, h10]
  rw [show (s q • u q) ⬝ᵥ ((coordDeriv 0 s q • u q + s q • ![p₀, 0, 0]) ⨯₃
      (coordDeriv 1 s q • u q + s q • ![0, p₁, 0])) = s q ^ 3 * (p₀ * p₁ * p₂) by
        simp [u, dotProduct, Fin.sum_univ_three, cross_apply]; ring,
    rpow_three_halves_haldane hpos]
  dsimp [s]; field_simp [(Real.sqrt_pos.mpr hpos).ne', hpos.ne']
  rw [Real.sq_sqrt (by positivity)]

private lemma haldaneLowerBandCurvature_dirac_aux {f : Vec2R → ℝ} {g : Vec2R → ℂ} {p₀ p₁ p₂ c m : ℝ}
    (hp₂ : p₂ ≠ 0) (hp01 : p₀ * p₁ * p₂ = -(c ^ 2 * m)) (hvec : (fun y : Vec2R ↦
      haldaneSphereVector (f y) (g y)) = fun y ↦ (Real.sqrt ((p₀ * y 0) ^ 2 + (p₁ * y 1) ^ 2 +
        p₂ ^ 2))⁻¹ • ![p₀ * y 0, p₁ * y 1, p₂]) {q : Vec2R}
    (hsq : (p₀ * q 0) ^ 2 + (p₁ * q 1) ^ 2 + p₂ ^ 2 = c ^ 2 * (q 0 ^ 2 + q 1 ^ 2) + m ^ 2) :
    haldaneLowerBandCurvature f g q =
      (1 / 2 : ℝ) * c ^ 2 * m / (c ^ 2 * (q 0 ^ 2 + q 1 ^ 2) + m ^ 2) ^ (3 / 2 : ℝ) := by
  rw [haldaneLowerBandCurvature_apply, hvec, solidAngleDensity_linear_dirac p₀ p₁ hp₂ q, hp01, hsq]
  ring

/-- Exact Berry curvature of the linearized Dirac cone at `K₊` (`topology-book.tex:707`). -/
theorem haldaneLowerBandCurvature_diracPos (α d : ℝ) {β : ℝ} (hβ : β ≠ 0) (q : Vec2R) :
    haldaneLowerBandCurvature (fun _ ↦ -3 * Real.sqrt 3 * β) (haldaneDiracGPos α d) q =
      (1 / 2 : ℝ) * (Real.sqrt 3 * α * d / 2) ^ 2 * (3 * Real.sqrt 3 * β) /
        ((Real.sqrt 3 * α * d / 2) ^ 2 * (q 0 ^ 2 + q 1 ^ 2) + (3 * Real.sqrt 3 * β) ^ 2) ^
          (3 / 2 : ℝ) := by
  let c := Real.sqrt 3 * α * d / 2; let m := 3 * Real.sqrt 3 * β
  have hm : m ≠ 0 := by dsimp [m]; positivity
  refine haldaneLowerBandCurvature_dirac_aux (p₀ := c) (p₁ := -c) (p₂ := m) (c := c) (m := m)
    hm (by ring) (funext fun y ↦ ?_) (by ring)
  have hsq : (-3 * Real.sqrt 3 * β) ^ 2 + (haldaneDiracGPos α d y).re ^ 2 +
      (haldaneDiracGPos α d y).im ^ 2 = (c * y 0) ^ 2 + (-c * y 1) ^ 2 + m ^ 2 := by
    simp [haldaneDiracGPos_apply, c, m]; ring
  ext i; rw [haldaneSphereVector_def, hsq]
  fin_cases i <;> simp [haldaneDiracGPos_apply, c, m]

/-- Exact Berry curvature of the linearized Dirac cone at `K₋` (`topology-book.tex:707, 725`). -/
theorem haldaneLowerBandCurvature_diracNeg (α d : ℝ) {β : ℝ} (hβ : β ≠ 0) (q : Vec2R) :
    haldaneLowerBandCurvature (fun _ ↦ 3 * Real.sqrt 3 * β) (haldaneDiracGNeg α d) q =
      (1 / 2 : ℝ) * (Real.sqrt 3 * α * d / 2) ^ 2 * (3 * Real.sqrt 3 * β) /
        ((Real.sqrt 3 * α * d / 2) ^ 2 * (q 0 ^ 2 + q 1 ^ 2) + (3 * Real.sqrt 3 * β) ^ 2) ^
          (3 / 2 : ℝ) := by
  let c := Real.sqrt 3 * α * d / 2; let m := 3 * Real.sqrt 3 * β
  have hm : -m ≠ 0 := neg_ne_zero.mpr (by dsimp [m]; positivity)
  refine haldaneLowerBandCurvature_dirac_aux (p₀ := -c) (p₁ := -c) (p₂ := -m) (c := c) (m := m)
    hm (by ring) (funext fun y ↦ ?_) (by ring)
  have hsq : (3 * Real.sqrt 3 * β) ^ 2 + (haldaneDiracGNeg α d y).re ^ 2 +
      (haldaneDiracGNeg α d y).im ^ 2 = (-c * y 0) ^ 2 + (-c * y 1) ^ 2 + (-m) ^ 2 := by
    simp [haldaneDiracGNeg_apply, c, m]; ring
  ext i; rw [haldaneSphereVector_def, hsq]
  fin_cases i <;> simp [haldaneDiracGNeg_apply, c, m]

private lemma haldaneDirac_sector_integral_aux {c m : ℝ} (hc : c ≠ 0) (hm : m ≠ 0) (θ₀ Δθ : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ _θ in θ₀..(θ₀ + Δθ), ∫ r in Set.Ioi (0 : ℝ),
        r * ((1 / 2 : ℝ) * c ^ 2 * m / (c ^ 2 * r ^ 2 + m ^ 2) ^ (3 / 2 : ℝ)) =
      (Δθ / (2 * Real.pi)) * ((1 / 2 : ℝ) * realSign m) := by
  have hrad : (∫ r in Set.Ioi (0 : ℝ), r * ((1 / 2 : ℝ) * c ^ 2 * m / (c ^ 2 * r ^ 2 + m ^ 2) ^
      (3 / 2 : ℝ))) = (1 / 2 : ℝ) * realSign m := by
    have hprim : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * m /
        Real.sqrt (c ^ 2 * t ^ 2 + m ^ 2)) (r * ((1 / 2 : ℝ) * c ^ 2 * m / (c ^ 2 * r ^ 2 +
          m ^ 2) ^ (3 / 2 : ℝ))) r := fun r _ ↦ by
      have hpos : 0 < c ^ 2 * r ^ 2 + m ^ 2 := by positivity
      have hsp : 0 < Real.sqrt (c ^ 2 * r ^ 2 + m ^ 2) := Real.sqrt_pos.mpr hpos
      have hquad : HasDerivAt (fun t : ℝ ↦ c ^ 2 * t ^ 2 + m ^ 2) (2 * c ^ 2 * r) r :=
        (((hasDerivAt_pow 2 r).const_mul (c ^ 2)).add_const (m ^ 2)).congr_deriv (by simp; ring)
      have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (c ^ 2 * t ^ 2 + m ^ 2))
          (c ^ 2 * r / Real.sqrt (c ^ 2 * r ^ 2 + m ^ 2)) r :=
        ((Real.hasDerivAt_sqrt hpos.ne').comp r hquad).congr_deriv (by field_simp [hsp.ne'])
      refine ((hasDerivAt_const r (-(1 / 2 : ℝ) * m)).div hsqrt hsp.ne').congr_deriv ?_
      rw [rpow_three_halves_haldane hpos]; field_simp [hsp.ne', hpos.ne']
      rw [Real.sq_sqrt hpos.le]; ring
    have htend : Tendsto (fun t : ℝ ↦ -(1 / 2 : ℝ) * m / Real.sqrt (c ^ 2 * t ^ 2 + m ^ 2))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (g := fun t : ℝ ↦
        ((|m| / 2) / |c|) * t⁻¹) ?_
        (by simpa using tendsto_inv_atTop_zero.const_mul ((|m| / 2) / |c|))
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hle : |c| * t ≤ Real.sqrt (c ^ 2 * t ^ 2 + m ^ 2) :=
        (Real.sqrt_sq (mul_nonneg (abs_nonneg _) ht.le)).symm.trans_le (Real.sqrt_le_sqrt
          (by rw [mul_pow, sq_abs]; exact le_add_of_nonneg_right (sq_nonneg m)))
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)), abs_mul,
        abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), show (1 / 2 : ℝ) * |m| =
          |m| / 2 by ring]
      exact (div_le_div_of_nonneg_left (by positivity) (mul_pos (abs_pos.mpr hc) ht) hle).trans_eq
        (by ring)
    rcases lt_or_gt_of_ne hm with hneg | hpos
    · rw [integral_Ioi_of_hasDerivAt_of_nonpos' hprim (fun r hr ↦ mul_nonpos_of_nonneg_of_nonpos
        hr.le (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          hneg.le) (by positivity))) htend, realSign_of_neg hneg,
        show c ^ 2 * 0 ^ 2 + m ^ 2 = m ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
      field_simp [hm]; ring
    · rw [integral_Ioi_of_hasDerivAt_of_nonneg' hprim (fun r hr ↦ by
        have hr0 : 0 ≤ r := hr.le; positivity) htend, realSign_of_pos hpos,
        show c ^ 2 * 0 ^ 2 + m ^ 2 = m ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_pos hpos]
      field_simp [hm]; ring
  rw [hrad, intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]; ring

private lemma polar_dirac_sq (r θ : ℝ) :
    ![r * Real.cos θ, r * Real.sin θ] 0 ^ 2 + ![r * Real.cos θ, r * Real.sin θ] 1 ^ 2 = r ^ 2 := by
  dsimp; linear_combination r ^ 2 * (Real.cos_sq_add_sin_sq θ)

private lemma realSign_three_sqrt3_mul (β : ℝ) : realSign (3 * Real.sqrt 3 * β) = realSign β := by
  have hs : 0 < 3 * Real.sqrt 3 := by positivity
  rcases lt_trichotomy β 0 with h | rfl | h <;> [rw [realSign_of_neg h, realSign_of_neg
    (mul_neg_of_pos_of_neg hs h)]; simp [realSign_zero]; rw [realSign_of_pos h,
    realSign_of_pos (mul_pos hs h)]]

private lemma haldaneDirac_integral_common {α d β : ℝ} (hα : α ≠ 0) (hd : d ≠ 0) (hβ : β ≠ 0)
    {f : Vec2R → ℝ} {g : Vec2R → ℂ} (hcurv : ∀ q : Vec2R, haldaneLowerBandCurvature f g q =
      (1 / 2 : ℝ) * (Real.sqrt 3 * α * d / 2) ^ 2 * (3 * Real.sqrt 3 * β) / ((Real.sqrt 3 * α * d /
        2) ^ 2 * (q 0 ^ 2 + q 1 ^ 2) + (3 * Real.sqrt 3 * β) ^ 2) ^ (3 / 2 : ℝ)) (θ₀ Δθ : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ _θ in θ₀..(θ₀ + Δθ), ∫ r in Set.Ioi (0 : ℝ),
        r * haldaneLowerBandCurvature f g ![r * Real.cos _θ, r * Real.sin _θ] =
      (Δθ / (2 * Real.pi)) * ((1 / 2 : ℝ) * realSign β) := by
  simp_rw [hcurv, polar_dirac_sq]
  rw [haldaneDirac_sector_integral_aux (by positivity : Real.sqrt 3 * α * d / 2 ≠ 0)
    (by positivity : 3 * Real.sqrt 3 * β ≠ 0) θ₀ Δθ, realSign_three_sqrt3_mul]

/-- Full-plane polar Chern integral of the `K₊` Dirac cone: equals `(1/2) * realSign β`. -/
theorem haldaneDiracPos_chern_integral {α d β : ℝ} (hα : α ≠ 0) (hd : d ≠ 0) (hβ : β ≠ 0) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in Set.Ioi (0 : ℝ),
        r * haldaneLowerBandCurvature (fun _ ↦ -3 * Real.sqrt 3 * β) (haldaneDiracGPos α d)
          ![r * Real.cos θ, r * Real.sin θ] = (1 / 2 : ℝ) * realSign β := by
  have h := haldaneDirac_integral_common hα hd hβ (haldaneLowerBandCurvature_diracPos α d hβ) 0
    (2 * Real.pi)
  rwa [zero_add, div_self (mul_ne_zero (by norm_num) Real.pi_ne_zero), one_mul] at h

/-- Full-plane polar Chern integral of the `K₋` Dirac cone: equals `(1/2) * realSign β`. -/
theorem haldaneDiracNeg_chern_integral {α d β : ℝ} (hα : α ≠ 0) (hd : d ≠ 0) (hβ : β ≠ 0) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in Set.Ioi (0 : ℝ),
        r * haldaneLowerBandCurvature (fun _ ↦ 3 * Real.sqrt 3 * β) (haldaneDiracGNeg α d)
          ![r * Real.cos θ, r * Real.sin θ] = (1 / 2 : ℝ) * realSign β := by
  have h := haldaneDirac_integral_common hα hd hβ (haldaneLowerBandCurvature_diracNeg α d hβ) 0
    (2 * Real.pi)
  rwa [zero_add, div_self (mul_ne_zero (by norm_num) Real.pi_ne_zero), one_mul] at h

/-- `120°` (`2π/3`) BZ-corner sector Chern integral for `K₊`: equals `(1/6) * realSign β`. -/
theorem haldaneDiracPos_sector_integral {α d β : ℝ} (hα : α ≠ 0) (hd : d ≠ 0) (hβ : β ≠ 0)
    (θ₀ : ℝ) : (2 * Real.pi)⁻¹ * ∫ θ in θ₀..(θ₀ + 2 * Real.pi / 3), ∫ r in Set.Ioi (0 : ℝ),
        r * haldaneLowerBandCurvature (fun _ ↦ -3 * Real.sqrt 3 * β) (haldaneDiracGPos α d)
          ![r * Real.cos θ, r * Real.sin θ] = (1 / 6 : ℝ) * realSign β := by
  rw [haldaneDirac_integral_common hα hd hβ (haldaneLowerBandCurvature_diracPos α d hβ)
    θ₀ (2 * Real.pi / 3)]; field_simp [Real.pi_ne_zero]; ring

/-- `120°` (`2π/3`) BZ-corner sector Chern integral for `K₋`: equals `(1/6) * realSign β`. -/
theorem haldaneDiracNeg_sector_integral {α d β : ℝ} (hα : α ≠ 0) (hd : d ≠ 0) (hβ : β ≠ 0)
    (θ₀ : ℝ) : (2 * Real.pi)⁻¹ * ∫ θ in θ₀..(θ₀ + 2 * Real.pi / 3), ∫ r in Set.Ioi (0 : ℝ),
        r * haldaneLowerBandCurvature (fun _ ↦ 3 * Real.sqrt 3 * β) (haldaneDiracGNeg α d)
          ![r * Real.cos θ, r * Real.sin θ] = (1 / 6 : ℝ) * realSign β := by
  rw [haldaneDirac_integral_common hα hd hβ (haldaneLowerBandCurvature_diracNeg α d hβ)
    θ₀ (2 * Real.pi / 3)]; field_simp [Real.pi_ne_zero]; ring

/-- Total Chern number `C₋ = 1/2 + 1/2 = 6 × (1/6) = sign(β)` (`topology-book.tex:727`, Fig. 12). -/
theorem haldaneDirac_total_chern_number {α d β : ℝ} (hα : α ≠ 0) (hd : d ≠ 0) (hβ : β ≠ 0) :
    ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in Set.Ioi (0 : ℝ),
        r * haldaneLowerBandCurvature (fun _ ↦ -3 * Real.sqrt 3 * β) (haldaneDiracGPos α d)
          ![r * Real.cos θ, r * Real.sin θ]) +
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in Set.Ioi (0 : ℝ),
        r * haldaneLowerBandCurvature (fun _ ↦ 3 * Real.sqrt 3 * β) (haldaneDiracGNeg α d)
          ![r * Real.cos θ, r * Real.sin θ]) = realSign β ∧
      (∑ i : Fin 6, (2 * Real.pi)⁻¹ * ∫ θ in ((i.val : ℝ) * (Real.pi / 3))..
          ((i.val : ℝ) * (Real.pi / 3) + 2 * Real.pi / 3), ∫ r in Set.Ioi (0 : ℝ),
        r * haldaneLowerBandCurvature (fun _ ↦ if i.val < 3 then -3 * Real.sqrt 3 * β
            else 3 * Real.sqrt 3 * β)
          (if i.val < 3 then haldaneDiracGPos α d else haldaneDiracGNeg α d)
          ![r * Real.cos θ, r * Real.sin θ]) = realSign β := by
  have hterm : ∀ k : Fin 6, (2 * Real.pi)⁻¹ * ∫ θ in ((k.val : ℝ) * (Real.pi / 3))..
      ((k.val : ℝ) * (Real.pi / 3) + 2 * Real.pi / 3), ∫ r in Set.Ioi (0 : ℝ),
      r * haldaneLowerBandCurvature (fun _ ↦ if k.val < 3 then -3 * Real.sqrt 3 * β
          else 3 * Real.sqrt 3 * β) (if k.val < 3 then haldaneDiracGPos α d else
          haldaneDiracGNeg α d) ![r * Real.cos θ, r * Real.sin θ] = (1 / 6 : ℝ) * realSign β := by
    intro k; rcases lt_or_ge k.val 3 with hk | hk
    · simp only [hk, ↓reduceIte]; exact haldaneDiracPos_sector_integral hα hd hβ _
    · have hnot : ¬ k.val < 3 := by omega
      simp only [hnot, ↓reduceIte]; exact haldaneDiracNeg_sector_integral hα hd hβ _
  exact ⟨by rw [haldaneDiracPos_chern_integral hα hd hβ,
    haldaneDiracNeg_chern_integral hα hd hβ]; ring,
    by simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring⟩

/-- Figure 12 (`haldane-curvature.pdf`) values at `α = 1, β = 0.01`: corners, valleys, total `1`. -/
theorem haldaneFigure12_chern_values {d : ℝ} (hd : d ≠ 0) :
    (∀ i : Fin 6, 0 < haldaneLowerBandCurvature (haldaneCouplingF (1 / 100) d)
        (haldaneCouplingG 1 d) (haldaneBZCorners d i)) ∧
      (∀ i : Fin 6, haldaneCouplingF (1 / 100) d (haldaneBZCorners d i) =
        if i.val < 3 then -3 * Real.sqrt 3 / 100 else 3 * Real.sqrt 3 / 100) ∧
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in Set.Ioi (0 : ℝ),
        r * haldaneLowerBandCurvature (fun _ ↦ -3 * Real.sqrt 3 * (1 / 100))
          (haldaneDiracGPos 1 d) ![r * Real.cos θ, r * Real.sin θ]) = 1 / 2 ∧
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in Set.Ioi (0 : ℝ),
        r * haldaneLowerBandCurvature (fun _ ↦ 3 * Real.sqrt 3 * (1 / 100))
          (haldaneDiracGNeg 1 d) ![r * Real.cos θ, r * Real.sin θ]) = 1 / 2 ∧
      (∀ θ₀ : ℝ, ((2 * Real.pi)⁻¹ * ∫ θ in θ₀..(θ₀ + 2 * Real.pi / 3), ∫ r in Set.Ioi (0 : ℝ),
        r * haldaneLowerBandCurvature (fun _ ↦ -3 * Real.sqrt 3 * (1 / 100))
          (haldaneDiracGPos 1 d) ![r * Real.cos θ, r * Real.sin θ]) = 1 / 6) ∧
      (∑ i : Fin 6, (2 * Real.pi)⁻¹ * ∫ θ in ((i.val : ℝ) * (Real.pi / 3))..
          ((i.val : ℝ) * (Real.pi / 3) + 2 * Real.pi / 3), ∫ r in Set.Ioi (0 : ℝ),
        r * haldaneLowerBandCurvature (fun _ ↦ if i.val < 3 then -3 * Real.sqrt 3 * (1 / 100)
            else 3 * Real.sqrt 3 * (1 / 100))
          (if i.val < 3 then haldaneDiracGPos 1 d else haldaneDiracGNeg 1 d)
          ![r * Real.cos θ, r * Real.sin θ]) = 1 := by
  have hb : (1 / 100 : ℝ) ≠ 0 := one_div_ne_zero (by norm_num)
  have hbp : (0 : ℝ) < 1 / 100 := one_div_pos.mpr (by norm_num)
  exact ⟨fun i ↦ by rw [haldaneLowerBandCurvature_bzCorners hd hb i,
    realSign_of_pos hbp]; positivity,
    fun i ↦ by rw [haldaneCouplingF_bzCorners (1 / 100) hd i]; split_ifs <;> ring,
    by rw [haldaneDiracPos_chern_integral one_ne_zero hd hb, realSign_of_pos hbp, mul_one],
    by rw [haldaneDiracNeg_chern_integral one_ne_zero hd hb, realSign_of_pos hbp, mul_one],
    fun θ₀ ↦ by rw [haldaneDiracPos_sector_integral one_ne_zero hd hb θ₀, realSign_of_pos hbp,
      mul_one], by rw [(haldaneDirac_total_chern_number one_ne_zero hd hb).2, realSign_of_pos hbp]⟩

end Papers.arxiv_2202_08643
