module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Raymond Cheng and Christopher Felder,
"On Interpolation by Functions in \ell_A^p", arXiv:2210.05823 (v1),
https://arxiv.org/abs/2210.05823. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.NormedSpace.Orthogonality
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Core Space $\ell^p_A$ and Shared Definitions for Interpolation, Separation, and Carleson Measures

Core carrier `LpAnalytic` ($\ell^p_A$) and shared mathematical definitions across Sections 2, 3, 6,
and 7 of Raymond Cheng and Christopher Felder, *On Interpolation by Functions in $\ell_A^p$*
(`arXiv:2210.05823v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_05823.signedPow`: signed conjugate power $\alpha^{\langle s \rangle}$.
* `Papers.arxiv_2210_05823.LpAnalytic`: Banach space $\ell^p_A$ of analytic functions on the open
  unit disk with $p$-summable Maclaurin coefficients, with isometric coefficient equivalence
  `LpAnalytic.coeffEquiv`, forward shift `LpAnalytic.shiftPow`, pairing `LpAnalytic.pairing`, and
  point-evaluation kernel `LpAnalytic.evalKernel`.
* `Papers.arxiv_2210_05823.LpAnalytic.IsPInner`: $p$-inner functions in $\ell^p_A$.
* `Papers.arxiv_2210_05823.LpAnalytic.IsLowerKernelBounded`,
  `Papers.arxiv_2210_05823.LpAnalytic.IsUpperKernelBounded`,
  `Papers.arxiv_2210_05823.LpAnalytic.IsRieszSequence`: conditions `(LB)`, `(UB)`, and Riesz
  systems of normalized evaluation kernels in $\ell^q_A$.
* `Papers.arxiv_2210_05823.LpAnalytic.IsUniversalInterpSeq`,
  `Papers.arxiv_2210_05823.LpAnalytic.IsPreZeroSet`: universal interpolation sequences and
  pre-zero sets for $\ell^p_A$.
* `Papers.arxiv_2210_05823.LpAnalytic.IsMultiplier`,
  `Papers.arxiv_2210_05823.LpAnalytic.multiplierNorm`,
  `Papers.arxiv_2210_05823.LpAnalytic.IsWeaklySeparatedByMultipliers`: multiplier algebra
  $\mathscr{M}_p$ and weak separation.
* `Papers.arxiv_2210_05823.pseudoHyperbolicP`,
  `Papers.arxiv_2210_05823.IsAsymmetricQuasimetricOn`: asymmetric $p$-pseudohyperbolic distance
  $\rho_p$ and asymmetric quasimetrics.
* `Papers.arxiv_2210_05823.carlesonWindow`,
  `Papers.arxiv_2210_05823.IsDiskCarlesonMeasure`: polar Carleson windows and finite Carleson
  measures on $\mathbb{D}$.

## Source correspondence

* `Cheng_Felder_Interpolation.tex`, Section 2:
  `signedPow`, `LpAnalytic`, `LpAnalytic.coeffEquiv`, `LpAnalytic.shiftPow`, `LpAnalytic.pairing`,
  `LpAnalytic.evalKernel`, `LpAnalytic.IsPInner`.
* `Cheng_Felder_Interpolation.tex`, Section 3 (`\label{bnd-cond}`, lines 471--501, 574):
  `LpAnalytic.IsLowerKernelBounded`, `LpAnalytic.IsUpperKernelBounded`,
  `LpAnalytic.IsRieszSequence`, `LpAnalytic.IsUniversalInterpSeq`, `LpAnalytic.IsPreZeroSet`.
* `Cheng_Felder_Interpolation.tex`, Section 6 (`\label{weak-separation}`, lines 1116--1163):
  `LpAnalytic.IsMultiplier`, `LpAnalytic.multiplierNorm`,
  `LpAnalytic.IsWeaklySeparatedByMultipliers`, `pseudoHyperbolicP`, `IsAsymmetricQuasimetricOn`.
* `Cheng_Felder_Interpolation.tex`, Section 7 (lines 1379--1387):
  `carlesonWindow`, `IsDiskCarlesonMeasure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_05823

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal NNReal Real Topology

/-! ### Signed Conjugate Power -/

/-- Signed conjugate power $\alpha^{\langle s \rangle}$: equals $0$ at $\alpha = 0$, and
$\|\alpha\|^s (\overline{\alpha} / \|\alpha\|)$ for $\alpha \ne 0$. -/
noncomputable def signedPow (α : ℂ) (s : ℝ) : ℂ :=
  if α = 0 then 0 else ((‖α‖ ^ s : ℝ) : ℂ) * (starRingEnd ℂ α / (‖α‖ : ℂ))

theorem signedPow_def (α : ℂ) (s : ℝ) : signedPow α s =
    if α = 0 then 0 else ((‖α‖ ^ s : ℝ) : ℂ) * (starRingEnd ℂ α / (‖α‖ : ℂ)) := by rfl

@[simp, grind =] theorem signedPow_zero (s : ℝ) : signedPow 0 s = 0 := by simp [signedPow]

@[simp, grind =] theorem signedPow_one (s : ℝ) : signedPow 1 s = 1 := by simp [signedPow]

@[simp, grind =] theorem signedPow_one_right (α : ℂ) : signedPow α 1 = starRingEnd ℂ α := by
  by_cases hα : α = 0; · simp [hα]
  rw [signedPow_def, ite_eq_right_iff.mpr (absurd · hα), Real.rpow_one,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα))]

/-- Modulus identity $\|\alpha^{\langle s \rangle}\| = \|\alpha\|^s$ for $s > 0$. -/
@[simp] theorem norm_signedPow {s : ℝ} (hs : 0 < s) (α : ℂ) : ‖signedPow α s‖ = ‖α‖ ^ s := by
  by_cases hα : α = 0; · simp [hα, Real.zero_rpow hs.ne']
  have hpos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  rw [signedPow_def, ite_eq_right_iff.mpr (absurd · hα), norm_mul, norm_div, norm_conj,
    Complex.norm_of_nonneg (Real.rpow_nonneg hpos.le s), Complex.norm_of_nonneg hpos.le,
    div_self hpos.ne', mul_one]

/-! ### Analytic Sequence Space $\ell^p_A$ (`LpAnalytic`) -/

/-- Scoped transfer of `[Fact (1 ≤ p)]` on $p \in \mathbb{R}$ to `[Fact (1 ≤ ENNReal.ofReal p)]`. -/
scoped instance instFactOneLeOfReal {p : ℝ} [hp : Fact (1 ≤ p)] : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨ENNReal.one_le_ofReal.mpr hp.out⟩

/-- Scoped `Fact (1 ≤ (1 : ℝ))` instance for $\ell^1_A$. -/
scoped instance instFactOneLeOneReal : Fact ((1 : ℝ) ≤ 1) := ⟨le_rfl⟩

/-- Scoped `Fact (1 ≤ (2 : ℝ))` instance for $\ell^2_A = H^2(\mathbb{D})$. -/
scoped instance instFactOneLeTwoReal : Fact ((1 : ℝ) ≤ 2) := ⟨one_le_two⟩

/-- The analytic sequence space $\ell^p_A$: complex functions holomorphic on $B(0, 1) \subset
\mathbb{C}$ whose Maclaurin coefficients are $p$-summable, canonically extended by zero outside
$B(0, 1)$. -/
structure LpAnalytic (p : ℝ) where
  /-- Underlying planar function $\mathbb{C} \to \mathbb{C}$, vanishing outside $B(0, 1)$. -/
  toFun : ℂ → ℂ
  /-- Complex differentiability on the open unit disk $B(0, 1)$. -/
  differentiableOn' : DifferentiableOn ℂ toFun (ball (0 : ℂ) 1)
  /-- $p$-summability of the Maclaurin coefficients $(n!)^{-1} f^{(n)}(0)$. -/
  memℓp_maclaurinCoeff' :
    Memℓp (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n toFun 0) (ENNReal.ofReal p)
  /-- Canonical zero extension outside $B(0, 1)$. -/
  eq_zero_of_notMem' : ∀ z, z ∉ ball (0 : ℂ) 1 → toFun z = 0

namespace LpAnalytic

section BasicAPI

variable {p : ℝ}

/-- Coercion of elements of `LpAnalytic p` to planar functions $\mathbb{C} \to \mathbb{C}$. -/
instance instFunLike : FunLike (LpAnalytic p) ℂ ℂ :=
  { coe := LpAnalytic.toFun, coe_injective := fun f g h ↦ by cases f; cases g; congr }

@[simp] theorem toFun_eq_coe (f : LpAnalytic p) : f.toFun = (f : ℂ → ℂ) := by rfl

@[ext] theorem ext {f g : LpAnalytic p} (h : ∀ z : ℂ, f z = g z) : f = g := DFunLike.ext f g h

/-- Every $f \in \ell^p_A$ is complex-differentiable on $B(0, 1)$. -/
theorem differentiableOn (f : LpAnalytic p) : DifferentiableOn ℂ f (ball (0 : ℂ) 1) :=
  f.differentiableOn'

/-- Every $f \in \ell^p_A$ vanishes outside $B(0, 1)$. -/
theorem eq_zero_of_notMem (f : LpAnalytic p) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) : f z = 0 :=
  f.eq_zero_of_notMem' z hz

/-- Two functions in $\ell^p_A$ agreeing on $B(0, 1)$ are equal. -/
theorem ext_ball {f g : LpAnalytic p} (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  ext z; by_cases hz : z ∈ ball (0 : ℂ) 1; · exact h z hz
  rw [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz]

/-- The $n$-th Maclaurin coefficient $a_n(f) := (n!)^{-1} f^{(n)}(0)$ of $f \in \ell^p_A$. -/
noncomputable def coeff (f : LpAnalytic p) (n : ℕ) : ℂ := (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

theorem coeff_def (f : LpAnalytic p) (n : ℕ) :
    f.coeff n = (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 := by rfl

@[simp, grind =] theorem coeff_zero (f : LpAnalytic p) : f.coeff 0 = f 0 := by simp [coeff_def]

/-- The Maclaurin coefficient sequence of $f \in \ell^p_A$ satisfies `Memℓp`. -/
theorem memℓp_coeff (f : LpAnalytic p) : Memℓp f.coeff (ENNReal.ofReal p) := f.memℓp_maclaurinCoeff'

/-- Bundled Maclaurin coefficients of $f \in \ell^p_A$ in $\ell^p(\mathbb{N}, \mathbb{C})$. -/
noncomputable def toLp (f : LpAnalytic p) : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) :=
  ⟨f.coeff, f.memℓp_coeff⟩

theorem toLp_def (f : LpAnalytic p) : f.toLp = ⟨f.coeff, f.memℓp_coeff⟩ := by rfl

@[simp, grind =] theorem toLp_apply (f : LpAnalytic p) (n : ℕ) : f.toLp n = f.coeff n := by rfl

/-- On $B(0, 1)$, every $f \in \ell^p_A$ is the sum of $\sum_{n=0}^\infty a_n(f) z^n$. -/
theorem hasSum_coeff_mul_pow (f : LpAnalytic p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ f.coeff n * z ^ n) (f z) :=
  (Complex.hasSum_taylorSeries_on_ball f.differentiableOn hz).congr_fun fun n ↦ by
    simp only [coeff_def, sub_zero, smul_eq_mul]; ring

/-- Maclaurin series identity $\sum_{n=0}^\infty a_n(f) z^n = f(z)$ on $B(0, 1)$. -/
theorem tsum_coeff_mul_pow (f : LpAnalytic p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (∑' n : ℕ, f.coeff n * z ^ n) = f z := (f.hasSum_coeff_mul_pow hz).tsum_eq

/-- Elements of $\ell^p_A$ are uniquely determined by their Maclaurin coefficients. -/
theorem ext_coeff {f g : LpAnalytic p} (h : ∀ n : ℕ, f.coeff n = g.coeff n) : f = g :=
  ext_ball fun z hz ↦ by simp_rw [← tsum_coeff_mul_pow _ hz, h]

/-- Injectivity of `LpAnalytic.toLp`. -/
theorem toLp_injective : Function.Injective (toLp (p := p)) := fun _ _ h ↦
  ext_coeff fun n ↦ congrArg (fun a : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) ↦ a n) h

private noncomputable def powerSeriesExt (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  by classical exact if z ∈ ball (0 : ℂ) 1 then ∑' n : ℕ, c n * z ^ n else 0

private lemma differentiableOn_and_coeff_powerSeriesExt {c : ℕ → ℂ} {C : ℝ} (hC : ∀ n, ‖c n‖ ≤ C) :
    DifferentiableOn ℂ (powerSeriesExt c) (ball (0 : ℂ) 1) ∧
      ∀ n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n (powerSeriesExt c) 0 = c n := by
  let P := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : (1 : ℝ≥0∞) ≤ P.radius := by
    refine ENNReal.le_of_forall_pos_nnreal_lt fun r _ hr ↦ P.le_radius_of_summable_norm ?_
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    refine ((summable_geometric_of_lt_one r.coe_nonneg hr1).mul_left (max C 0)).of_nonneg_of_le
      (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg n)) fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact mul_le_mul_of_nonneg_right ((hC n).trans (le_max_left C 0)) (pow_nonneg r.coe_nonneg n)
  have hP := (P.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad
  have hF_eq : ∀ z ∈ ball (0 : ℂ) 1, powerSeriesExt c z = P.sum z := fun z hz ↦ by
    classical simp only [powerSeriesExt, hz, ↓reduceIte]
    exact (tsum_congr fun n ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]).symm
  have heball : Metric.eball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
    ext w; rw [Metric.mem_eball, mem_ball, edist_dist]; exact ENNReal.ofReal_lt_one
  refine ⟨(heball ▸ hP.analyticOnNhd.differentiableOn).congr hF_eq, fun n ↦ ?_⟩
  have hev : powerSeriesExt c =ᶠ[𝓝 0] P.sum := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz; exact hF_eq z hz
  obtain ⟨r, hr⟩ := hP.hasFPowerSeriesAt.congr hev.symm; have hfact := hr.factorial_smul (1 : ℂ) n
  simp only [P, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    nsmul_eq_mul, ← iteratedDeriv_eq_iteratedFDeriv] at hfact
  rw [← hfact, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]

/-- Construct an element of $\ell^p_A$ ($p > 0$) from $a \in \ell^p(\mathbb{N}, \mathbb{C})$ via
$\sum_{n=0}^\infty a_n z^n$ on $B(0, 1)$ and $0$ outside $B(0, 1)$. -/
noncomputable def ofLp (hp : 0 < p) (a : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)) : LpAnalytic p :=
  { toFun := powerSeriesExt (fun n ↦ a n)
    differentiableOn' := (differentiableOn_and_coeff_powerSeriesExt
      (lp.norm_apply_le_norm (ENNReal.ofReal_pos.mpr hp).ne' a)).1
    memℓp_maclaurinCoeff' := by
      simpa only [(differentiableOn_and_coeff_powerSeriesExt
        (lp.norm_apply_le_norm (ENNReal.ofReal_pos.mpr hp).ne' a)).2] using lp.memℓp a
    eq_zero_of_notMem' := fun z hz ↦ by classical simp [powerSeriesExt, hz] }

theorem ofLp_apply_of_mem (hp : 0 < p) (a : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ofLp hp a z = ∑' n : ℕ, a n * z ^ n := by
  change powerSeriesExt (fun n ↦ a n) z = _; classical simp [powerSeriesExt, hz]

theorem ofLp_apply_of_notMem (hp : 0 < p) (a : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : ofLp hp a z = 0 := (ofLp hp a).eq_zero_of_notMem hz

@[simp, grind =] theorem coeff_ofLp (hp : 0 < p) (a : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p))
    (n : ℕ) : (ofLp hp a).coeff n = a n := (differentiableOn_and_coeff_powerSeriesExt
  (lp.norm_apply_le_norm (ENNReal.ofReal_pos.mpr hp).ne' a)).2 n

@[simp, grind =] theorem toLp_ofLp (hp : 0 < p) (a : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)) :
    (ofLp hp a).toLp = a := by ext n; simp

@[simp, grind =] theorem ofLp_toLp (hp : 0 < p) (f : LpAnalytic p) : ofLp hp f.toLp = f :=
  toLp_injective (toLp_ofLp hp f.toLp)

end BasicAPI

section BanachStructure

variable {p : ℝ}

private lemma contDiffAt_zero (f : LpAnalytic p) (n : ℕ) : ContDiffAt ℂ n f 0 :=
  (f.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).contDiffAt

private lemma maclaurin_zero (n : ℕ) : (n.factorial : ℂ)⁻¹ * iteratedDeriv n (0 : ℂ → ℂ) 0 = 0 := by
  rw [iteratedDeriv_const_zero, mul_zero]

private lemma maclaurin_add (f g : LpAnalytic p) (n : ℕ) :
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n (⇑f + ⇑g) 0 = f.coeff n + g.coeff n := by
  rw [iteratedDeriv_add (contDiffAt_zero f n) (contDiffAt_zero g n), mul_add]; rfl

private lemma maclaurin_neg (f : LpAnalytic p) (n : ℕ) :
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n (-⇑f) 0 = -f.coeff n := by
  rw [iteratedDeriv_neg, mul_neg]; rfl

private lemma maclaurin_smul (c : ℂ) (f : LpAnalytic p) (n : ℕ) :
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n (c • ⇑f) 0 = c * f.coeff n := by
  rw [iteratedDeriv_const_smul (contDiffAt_zero f n) c, smul_eq_mul, mul_left_comm]; rfl

/-- Zero function in $\ell^p_A$. -/
instance instZero : Zero (LpAnalytic p) :=
  { zero := { toFun := 0, differentiableOn' := differentiableOn_const 0
              memℓp_maclaurinCoeff' := by simpa only [maclaurin_zero] using zero_mem_ℓp'
              eq_zero_of_notMem' := fun _ _ ↦ rfl } }

/-- Pointwise addition on $\ell^p_A$. -/
instance instAdd : Add (LpAnalytic p) :=
  { add := fun f g ↦
      { toFun := f + g, differentiableOn' := f.differentiableOn.add g.differentiableOn
        memℓp_maclaurinCoeff' := by
          rw [show (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n (⇑f + ⇑g) 0) =
            f.coeff + g.coeff from funext (maclaurin_add f g)]
          exact f.memℓp_coeff.add g.memℓp_coeff
        eq_zero_of_notMem' := fun z hz ↦ by
          simp [f.eq_zero_of_notMem hz, g.eq_zero_of_notMem hz] } }

/-- Pointwise negation on $\ell^p_A$. -/
instance instNeg : Neg (LpAnalytic p) :=
  { neg := fun f ↦
      { toFun := -f, differentiableOn' := f.differentiableOn.neg
        memℓp_maclaurinCoeff' := by
          rw [show (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n (-⇑f) 0) =
            -f.coeff from funext (maclaurin_neg f)]; exact f.memℓp_coeff.neg
        eq_zero_of_notMem' := fun z hz ↦ by simp [f.eq_zero_of_notMem hz] } }

/-- Pointwise subtraction on $\ell^p_A$. -/
instance instSub : Sub (LpAnalytic p) where sub f g := f + (-g)

/-- Complex scalar multiplication on $\ell^p_A$. -/
instance instSMulComplex : SMul ℂ (LpAnalytic p) :=
  { smul := fun c f ↦
      { toFun := c • ⇑f, differentiableOn' := f.differentiableOn.const_smul c
        memℓp_maclaurinCoeff' := by
          rw [show (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n (c • ⇑f) 0) =
            c • f.coeff from funext (maclaurin_smul c f)]; exact f.memℓp_coeff.const_smul c
        eq_zero_of_notMem' := fun z hz ↦ by simp [f.eq_zero_of_notMem hz] } }

/-- Real scalar multiplication on $\ell^p_A$ via $\mathbb{R} \hookrightarrow \mathbb{C}$. -/
instance instSMulReal : SMul ℝ (LpAnalytic p) where smul r f := (r : ℂ) • f

@[simp] theorem zero_apply (z : ℂ) : (0 : LpAnalytic p) z = 0 := rfl
@[simp] theorem add_apply (f g : LpAnalytic p) (z : ℂ) : (f + g) z = f z + g z := rfl
@[simp] theorem neg_apply (f : LpAnalytic p) (z : ℂ) : (-f) z = -f z := rfl
@[simp] theorem sub_apply (f g : LpAnalytic p) (z : ℂ) : (f - g) z = f z - g z := rfl
@[simp] theorem smul_apply (c : ℂ) (f : LpAnalytic p) (z : ℂ) : (c • f) z = c * f z := rfl
@[simp] theorem real_smul_apply (r : ℝ) (f : LpAnalytic p) (z : ℂ) : (r • f) z = ↑r * f z := rfl

/-- Additive commutative group structure on $\ell^p_A$. -/
instance instAddCommGroup : AddCommGroup (LpAnalytic p) :=
  { add_assoc := fun _ _ _ ↦ ext fun _ ↦ add_assoc _ _ _
    zero_add := fun _ ↦ ext fun _ ↦ zero_add _, add_zero := fun _ ↦ ext fun _ ↦ add_zero _
    neg_add_cancel := fun _ ↦ ext fun _ ↦ neg_add_cancel _
    add_comm := fun _ _ ↦ ext fun _ ↦ add_comm _ _, sub_eq_add_neg := fun _ _ ↦ rfl
    nsmul := nsmulRec, zsmul := zsmulRec }

/-- Complex vector space structure on $\ell^p_A$. -/
instance instModuleComplex : Module ℂ (LpAnalytic p) :=
  { one_smul := fun _ ↦ ext fun _ ↦ one_mul _, mul_smul := fun _ _ _ ↦ ext fun _ ↦ mul_assoc _ _ _
    smul_zero := fun _ ↦ ext fun _ ↦ mul_zero _, smul_add := fun _ _ _ ↦ ext fun _ ↦ mul_add _ _ _
    add_smul := fun _ _ _ ↦ ext fun _ ↦ add_mul _ _ _, zero_smul := fun _ ↦ ext fun _ ↦ zero_mul _ }

/-- Real vector space structure on $\ell^p_A$. -/
noncomputable instance instModuleReal : Module ℝ (LpAnalytic p) :=
  Module.compHom (LpAnalytic p) (algebraMap ℝ ℂ)

/-- Scalar tower `ℝ → ℂ → LpAnalytic p`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (LpAnalytic p) where
  smul_assoc _ _ _ := ext fun _ ↦ by simp [mul_assoc]

@[simp, grind =] theorem coeff_zero_fn (n : ℕ) : (0 : LpAnalytic p).coeff n = 0 := maclaurin_zero n
@[simp, grind =] theorem coeff_add (f g : LpAnalytic p) (n : ℕ) :
    (f + g).coeff n = f.coeff n + g.coeff n := maclaurin_add f g n
@[simp, grind =] theorem coeff_neg (f : LpAnalytic p) (n : ℕ) : (-f).coeff n = -f.coeff n :=
  maclaurin_neg f n
@[simp, grind =] theorem coeff_sub (f g : LpAnalytic p) (n : ℕ) :
    (f - g).coeff n = f.coeff n - g.coeff n := by
  rw [sub_eq_add_neg, coeff_add, coeff_neg, ← sub_eq_add_neg]
@[simp, grind =] theorem coeff_smul (c : ℂ) (f : LpAnalytic p) (n : ℕ) :
    (c • f).coeff n = c * f.coeff n := maclaurin_smul c f n

@[simp] theorem toLp_zero : (0 : LpAnalytic p).toLp = 0 := by ext n; simp
@[simp] theorem toLp_add (f g : LpAnalytic p) : (f + g).toLp = f.toLp + g.toLp := by ext n; simp
@[simp] theorem toLp_neg (f : LpAnalytic p) : (-f).toLp = -f.toLp := by ext n; simp
@[simp] theorem toLp_sub (f g : LpAnalytic p) : (f - g).toLp = f.toLp - g.toLp := by ext n; simp
@[simp] theorem toLp_smul (c : ℂ) (f : LpAnalytic p) : (c • f).toLp = c • f.toLp := by ext n; simp

/-- The $\ell^p_A$ norm $\|f\|_p := \|\{a_n(f)\}_{n=0}^\infty\|_{\ell^p}$. -/
noncomputable instance instNorm : Norm (LpAnalytic p) where norm f := ‖f.toLp‖

theorem norm_def (f : LpAnalytic p) : ‖f‖ = ‖f.toLp‖ := rfl

variable [Fact (1 ≤ p)]

private lemma toReal_ofReal_pos : 0 < (ENNReal.ofReal p).toReal := by
  rw [ENNReal.toReal_ofReal (zero_le_one.trans (Fact.out : 1 ≤ p))]
  exact zero_lt_one.trans_le Fact.out

/-- Normed additive commutative group structure on $\ell^p_A$ for $p \ge 1$. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (LpAnalytic p) :=
  NormedAddCommGroup.ofCore (𝕜 := ℂ)
    { norm_nonneg := fun f ↦ norm_nonneg f.toLp
      norm_smul := fun c f ↦ by rw [norm_def, norm_def, toLp_smul, norm_smul]
      norm_triangle := fun f g ↦ by
        rw [norm_def, norm_def, norm_def, toLp_add]; exact norm_add_le _ _
      norm_eq_zero_iff := fun f ↦ by
        rw [norm_def, norm_eq_zero]
        exact ⟨fun h ↦ toLp_injective (h.trans toLp_zero.symm), fun h ↦ by simp [h]⟩ }

/-- Complex normed space structure on $\ell^p_A$ for $p \ge 1$. -/
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (LpAnalytic p) where
  norm_smul_le c f := by rw [norm_def, norm_def, toLp_smul]; exact norm_smul_le c f.toLp

/-- Real normed space structure on $\ell^p_A$ for $p \ge 1$. -/
noncomputable instance instNormedSpaceReal : NormedSpace ℝ (LpAnalytic p) where
  norm_smul_le r f := by change ‖(r : ℂ) • f‖ ≤ ‖r‖ * ‖f‖; rw [norm_smul, Complex.norm_real]

variable (p) in
/-- Canonical linear isometric equivalence $\ell^p_A \simeq_{\mathbb{C}} \ell^p(\mathbb{N},
\mathbb{C})$. -/
noncomputable def coeffEquiv : LpAnalytic p ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) :=
  { toFun := toLp, invFun := ofLp (zero_lt_one.trans_le Fact.out)
    left_inv := ofLp_toLp (zero_lt_one.trans_le Fact.out)
    right_inv := toLp_ofLp (zero_lt_one.trans_le Fact.out)
    map_add' := toLp_add, map_smul' := toLp_smul, norm_map' := fun _ ↦ rfl }

@[simp, grind =] theorem coeffEquiv_apply (f : LpAnalytic p) : coeffEquiv p f = f.toLp := by rfl

@[simp, grind =] theorem coeffEquiv_symm_apply (a : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)) :
    (coeffEquiv p).symm a = ofLp (zero_lt_one.trans_le Fact.out) a := by rfl

@[grind =] theorem coeff_coeffEquiv_symm (a : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)) (n : ℕ) :
    ((coeffEquiv p).symm a).coeff n = a n := coeff_ofLp (zero_lt_one.trans_le Fact.out) a n

/-- Completeness of $\ell^p_A$ as a complex Banach space for $p \ge 1$. -/
instance instCompleteSpace : CompleteSpace (LpAnalytic p) :=
  (coeffEquiv p).toIsometryEquiv.completeSpace

/-- Summability of $\|a_n(f)\|^p$ for every $f \in \ell^p_A$ ($p \ge 1$). -/
theorem summable_norm_coeff_rpow (f : LpAnalytic p) : Summable (fun n : ℕ ↦ ‖f.coeff n‖ ^ p) := by
  simpa [ENNReal.toReal_ofReal (zero_le_one.trans (Fact.out : 1 ≤ p))] using
    f.memℓp_coeff.summable toReal_ofReal_pos

/-- Identity $\|f\|_p^p = \sum_{n=0}^\infty \|a_n(f)\|^p$ for $f \in \ell^p_A$ ($p \ge 1$). -/
theorem norm_rpow_eq_tsum (f : LpAnalytic p) : ‖f‖ ^ p = ∑' n : ℕ, ‖f.coeff n‖ ^ p := by
  simpa [norm_def, ENNReal.toReal_ofReal (zero_le_one.trans (Fact.out : 1 ≤ p))] using
    lp.norm_rpow_eq_tsum (toReal_ofReal_pos (p := p)) f.toLp

/-- Coefficient bound $\|a_n(f)\| \le \|f\|_p$ for $f \in \ell^p_A$ ($p \ge 1$). -/
theorem norm_coeff_le_norm (f : LpAnalytic p) (n : ℕ) : ‖f.coeff n‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm (by simp [zero_lt_one.trans_le (Fact.out : 1 ≤ p)]) f.toLp n

end BanachStructure

section ShiftPairingAndEvalKernel

private lemma exists_shifted_lpAnalytic {p : ℝ} [Fact (1 ≤ p)] (k : ℕ) (f : LpAnalytic p) :
    ∃ g : LpAnalytic p, (∀ z : ℂ, g z = z ^ k * f z) ∧
      (∀ n : ℕ, g.coeff n = if k ≤ n then f.coeff (n - k) else 0) ∧ ‖g‖ = ‖f‖ := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  let b : ℕ → ℂ := fun n ↦ if k ≤ n then f.coeff (n - k) else 0
  have hb_sum : Summable (fun n : ℕ ↦ ‖b n‖ ^ p) :=
    (_root_.summable_nat_add_iff k).mp (by simpa [b] using f.summable_norm_coeff_rpow)
  have hb_mem : Memℓp b (ENNReal.ofReal p) := by
    rw [memℓp_gen_iff (by rw [ENNReal.toReal_ofReal hp0.le]; exact hp0),
      ENNReal.toReal_ofReal hp0.le]
    exact hb_sum
  let g : LpAnalytic p := (coeffEquiv p).symm ⟨b, hb_mem⟩
  have hgc : ∀ n : ℕ, g.coeff n = b n := fun n ↦ coeff_coeffEquiv_symm ⟨b, hb_mem⟩ n
  refine ⟨g, fun z ↦ ?_, hgc, ?_⟩
  · by_cases hz : z ∈ ball (0 : ℂ) 1
    · rw [← g.tsum_coeff_mul_pow hz, ← f.tsum_coeff_mul_pow hz, ← tsum_mul_left,
        ← (g.hasSum_coeff_mul_pow hz).summable.sum_add_tsum_nat_add k]
      have hzero : ∑ i ∈ Finset.range k, g.coeff i * z ^ i = 0 := Finset.sum_eq_zero fun i hi ↦ by
        rw [hgc i]; simp [b, Nat.not_le.mpr (Finset.mem_range.mp hi)]
      rw [hzero, zero_add]; refine tsum_congr fun m ↦ ?_
      rw [hgc (m + k)]; simp only [b, le_add_iff_nonneg_left, zero_le, ↓reduceIte,
        Nat.add_sub_cancel, pow_add]; ring
    · rw [g.eq_zero_of_notMem hz, f.eq_zero_of_notMem hz, mul_zero]
  · rw [← Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp0.ne', g.norm_rpow_eq_tsum,
      f.norm_rpow_eq_tsum, ← g.summable_norm_coeff_rpow.sum_add_tsum_nat_add k]
    have hzero : ∑ i ∈ Finset.range k, ‖g.coeff i‖ ^ p = 0 := Finset.sum_eq_zero fun i hi ↦ by
      rw [hgc i]; simp [b, Nat.not_le.mpr (Finset.mem_range.mp hi), Real.zero_rpow hp0.ne']
    rw [hzero, zero_add]; exact tsum_congr fun m ↦ by rw [hgc (m + k)]; simp [b]

/-- The $k$-fold forward shift $(S^k f)(z) = z^k f(z)$ on $\ell^p_A$ ($p \ge 1$). -/
noncomputable def shiftPow {p : ℝ} [Fact (1 ≤ p)] (k : ℕ) (f : LpAnalytic p) : LpAnalytic p :=
  { toFun := fun z ↦ z ^ k * f z
    differentiableOn' := (differentiable_id.pow k).differentiableOn.mul f.differentiableOn
    memℓp_maclaurinCoeff' := by
      obtain ⟨g, hg_eq, -, -⟩ := exists_shifted_lpAnalytic k f
      rw [show (fun z : ℂ ↦ z ^ k * f z) = g.toFun from funext fun z ↦ (hg_eq z).symm]
      exact g.memℓp_maclaurinCoeff'
    eq_zero_of_notMem' := fun z hz ↦ by rw [f.eq_zero_of_notMem hz, mul_zero] }

theorem shiftPow_def {p : ℝ} [Fact (1 ≤ p)] (k : ℕ) (f : LpAnalytic p) (z : ℂ) :
    shiftPow k f z = z ^ k * f z := by rfl

@[simp, grind =] theorem shiftPow_apply {p : ℝ} [Fact (1 ≤ p)] (k : ℕ) (f : LpAnalytic p) (z : ℂ) :
    shiftPow k f z = z ^ k * f z := by rfl

@[simp, grind =] theorem shiftPow_coeff {p : ℝ} [Fact (1 ≤ p)] (k : ℕ) (f : LpAnalytic p) (n : ℕ) :
    (shiftPow k f).coeff n = if k ≤ n then f.coeff (n - k) else 0 := by
  obtain ⟨g, hg_eq, hgc, -⟩ := exists_shifted_lpAnalytic k f
  rw [show shiftPow k f = g from ext fun z ↦ (hg_eq z).symm, hgc n]

/-- Every forward shift $f \mapsto z^k f$ is an isometry on $\ell^p_A$ ($p \ge 1$). -/
@[simp] theorem norm_shiftPow {p : ℝ} [Fact (1 ≤ p)] (k : ℕ) (f : LpAnalytic p) :
    ‖shiftPow k f‖ = ‖f‖ := by
  obtain ⟨g, hg_eq, -, hgn⟩ := exists_shifted_lpAnalytic k f
  rwa [show shiftPow k f = g from ext fun z ↦ (hg_eq z).symm]

/-- Bilinear coefficient duality pairing $\langle f, g \rangle := \sum_{k=0}^\infty f_k g_k$. -/
noncomputable def pairing {p q : ℝ} (f : LpAnalytic p) (g : LpAnalytic q) : ℂ :=
  ∑' k : ℕ, f.coeff k * g.coeff k

theorem pairing_def {p q : ℝ} (f : LpAnalytic p) (g : LpAnalytic q) :
    pairing f g = ∑' k : ℕ, f.coeff k * g.coeff k := by rfl

private lemma norm_pow_rpow_eq (w : ℂ) (q : ℝ) (k : ℕ) : ‖w ^ k‖ ^ q = (‖w‖ ^ q) ^ k := by
  rw [norm_pow, ← Real.rpow_natCast ‖w‖ k, ← Real.rpow_mul (norm_nonneg w), mul_comm,
    Real.rpow_mul (norm_nonneg w), Real.rpow_natCast]

/-- Point-evaluation kernel $\Lambda_w(z) := \sum_{k=0}^\infty w^k z^k = (1 - w z)^{-1} \in
\ell^q_A$ ($q \ge 1$) at $w \in B(0, 1)$, extended by zero outside $B(0, 1)$. -/
noncomputable def evalKernel (q : ℝ) [Fact (1 ≤ q)] (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
    LpAnalytic q := by
  have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
  have hwq_lt : ‖w‖ ^ q < 1 := Real.rpow_lt_one (norm_nonneg w) (mem_ball_zero_iff.mp hw) hq0
  have hmem : Memℓp (fun k : ℕ ↦ w ^ k) (ENNReal.ofReal q) := by
    rw [memℓp_gen_iff (by rw [ENNReal.toReal_ofReal hq0.le]; exact hq0),
      ENNReal.toReal_ofReal hq0.le]
    exact (summable_geometric_of_lt_one (Real.rpow_nonneg (norm_nonneg w) q) hwq_lt).congr
      fun k ↦ (norm_pow_rpow_eq w q k).symm
  exact (coeffEquiv q).symm ⟨fun k : ℕ ↦ w ^ k, hmem⟩

theorem evalKernel_def (q : ℝ) [Fact (1 ≤ q)] (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) (k : ℕ) :
    (evalKernel q w hw).coeff k = w ^ k := by simp [evalKernel]

@[simp, grind =] theorem evalKernel_coeff (q : ℝ) [Fact (1 ≤ q)] (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1)
    (k : ℕ) : (evalKernel q w hw).coeff k = w ^ k := evalKernel_def q w hw k

/-- Reproducing identity $\langle f, \Lambda_w \rangle = f(w)$ for $f \in \ell^p_A$. -/
@[simp, grind =] theorem pairing_evalKernel {p : ℝ} (q : ℝ) [Fact (1 ≤ q)] (f : LpAnalytic p)
    (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : pairing f (evalKernel q w hw) = f w := by
  simp_rw [pairing_def, evalKernel_coeff]; exact f.tsum_coeff_mul_pow hw

end ShiftPairingAndEvalKernel

/-! ### Shared Paper Predicates (Sections 2, 3, 6) -/

section PaperPredicates

/-- A function $f \in \ell^p_A$ is **$p$-inner** if $f \ne 0$ and $f$ is Birkhoff--James orthogonal
in $\ell^p_A$ to all of its positive forward shifts $z^k f$ ($k \ge 1$). -/
def IsPInner {p : ℝ} [Fact (1 ≤ p)] (f : LpAnalytic p) : Prop :=
  f ≠ 0 ∧ ∀ k : ℕ, 0 < k → NormedSpace.IsBirkhoffOrthogonal ℂ f (shiftPow k f)

theorem isPInner_def {p : ℝ} [Fact (1 ≤ p)] (f : LpAnalytic p) :
    IsPInner f = (f ≠ 0 ∧ ∀ k : ℕ, 0 < k → NormedSpace.IsBirkhoffOrthogonal ℂ f (shiftPow k f)) :=
  by rfl

@[simp, grind =] theorem isPInner_iff {p : ℝ} [Fact (1 ≤ p)] {f : LpAnalytic p} :
    IsPInner f ↔ f ≠ 0 ∧ ∀ k : ℕ, 0 < k → NormedSpace.IsBirkhoffOrthogonal ℂ f (shiftPow k f) :=
  by rfl

/-- Condition **(LB)**: a sequence $z : \mathbb{N} \to \mathbb{D}$ of distinct points satisfies the
lower kernel bound at exponent $q$ if there exists $C_1 > 0$ such that
$C_1 \le \|\sum_k c_k \Lambda_{z_k}\|_q / (\sum_k |c_k|^q \|\Lambda_{z_k}\|_q^q)^{1/q}$ for every
nonzero finitely supported scalar sequence $c$. -/
def IsLowerKernelBounded (q : ℝ) [Fact (1 ≤ q)] (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) : Prop :=
  Function.Injective z ∧ ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ c : ℕ →₀ ℂ, c ≠ 0 →
    C₁ ≤ ‖c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)‖ /
      (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) ^ (1 / q)

theorem isLowerKernelBounded_def (q : ℝ) [Fact (1 ≤ q)] (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) :
    IsLowerKernelBounded q z hz = (Function.Injective z ∧ ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ c : ℕ →₀ ℂ, c ≠ 0 →
      C₁ ≤ ‖c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)‖ /
        (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) ^ (1 / q)) := by rfl

@[simp, grind =] theorem isLowerKernelBounded_iff {q : ℝ} [Fact (1 ≤ q)] {z : ℕ → ℂ}
    {hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1} :
    IsLowerKernelBounded q z hz ↔ Function.Injective z ∧ ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ c : ℕ →₀ ℂ, c ≠ 0 →
      C₁ ≤ ‖c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)‖ /
        (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) ^ (1 / q) := by rfl

/-- Condition **(UB)**: a sequence $z : \mathbb{N} \to \mathbb{D}$ of distinct points satisfies the
upper kernel bound at exponent $q$ if there exists $C_2 > 0$ such that
$\|\sum_k c_k \Lambda_{z_k}\|_q / (\sum_k |c_k|^q \|\Lambda_{z_k}\|_q^q)^{1/q} \le C_2$ for every
nonzero finitely supported scalar sequence $c$. -/
def IsUpperKernelBounded (q : ℝ) [Fact (1 ≤ q)] (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) : Prop :=
  Function.Injective z ∧ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ c : ℕ →₀ ℂ, c ≠ 0 →
    ‖c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)‖ /
      (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) ^ (1 / q) ≤ C₂

theorem isUpperKernelBounded_def (q : ℝ) [Fact (1 ≤ q)] (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) :
    IsUpperKernelBounded q z hz = (Function.Injective z ∧ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ c : ℕ →₀ ℂ, c ≠ 0 →
      ‖c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)‖ /
        (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) ^ (1 / q) ≤ C₂) := by rfl

@[simp, grind =] theorem isUpperKernelBounded_iff {q : ℝ} [Fact (1 ≤ q)] {z : ℕ → ℂ}
    {hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1} :
    IsUpperKernelBounded q z hz ↔ Function.Injective z ∧ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ c : ℕ →₀ ℂ, c ≠ 0 →
      ‖c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)‖ /
        (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) ^ (1 / q) ≤ C₂ := by rfl

/-- Normalized point-evaluation kernels $\{\Lambda_{z_k} / \|\Lambda_{z_k}\|_q\}_{k=0}^\infty$ form
a **Riesz system** in $\ell^q_A$ if both `(LB)` and `(UB)` hold. -/
def IsRieszSequence (q : ℝ) [Fact (1 ≤ q)] (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) : Prop :=
  IsLowerKernelBounded q z hz ∧ IsUpperKernelBounded q z hz

theorem isRieszSequence_def (q : ℝ) [Fact (1 ≤ q)] (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) :
    IsRieszSequence q z hz = (IsLowerKernelBounded q z hz ∧ IsUpperKernelBounded q z hz) := by rfl

@[simp, grind =] theorem isRieszSequence_iff {q : ℝ} [Fact (1 ≤ q)] {z : ℕ → ℂ}
    {hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1} :
    IsRieszSequence q z hz ↔ IsLowerKernelBounded q z hz ∧ IsUpperKernelBounded q z hz := by rfl

/-- A sequence $z : \mathbb{N} \to \mathbb{D}$ of distinct points is a **universal interpolation
sequence** for $\ell^p_A$ (with conjugate parameter $q$) if for every $w \in \ell^p$ there exists
$f \in \ell^p_A$ such that $f(z_k) (1 - \|z_k\|^q)^{1/q} = w_k$ for all $k \in \mathbb{N}$. -/
def IsUniversalInterpSeq (p q : ℝ) (z : ℕ → ℂ) : Prop :=
  (∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) ∧ Function.Injective z ∧
    ∀ w : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p),
      ∃ f : LpAnalytic p, ∀ k : ℕ, f (z k) * (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) = w k

theorem isUniversalInterpSeq_def (p q : ℝ) (z : ℕ → ℂ) :
    IsUniversalInterpSeq p q z = ((∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) ∧ Function.Injective z ∧
      ∀ w : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p),
        ∃ f : LpAnalytic p, ∀ k : ℕ, f (z k) * (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) = w k) := by
  rfl

@[simp, grind =] theorem isUniversalInterpSeq_iff {p q : ℝ} {z : ℕ → ℂ} :
    IsUniversalInterpSeq p q z ↔ (∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) ∧ Function.Injective z ∧
      ∀ w : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p),
        ∃ f : LpAnalytic p, ∀ k : ℕ, f (z k) * (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) = w k := by
  rfl

/-- A sequence $z : \mathbb{N} \to \mathbb{D}$ of distinct points is a **pre-zero set** of
$\ell^p_A$ if some nonzero $f \in \ell^p_A$ vanishes at every $z_k$. -/
def IsPreZeroSet (p : ℝ) (z : ℕ → ℂ) : Prop :=
  (∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) ∧ Function.Injective z ∧
    ∃ f : LpAnalytic p, f ≠ 0 ∧ ∀ k : ℕ, f (z k) = 0

theorem isPreZeroSet_def (p : ℝ) (z : ℕ → ℂ) :
    IsPreZeroSet p z = ((∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) ∧ Function.Injective z ∧
      ∃ f : LpAnalytic p, f ≠ 0 ∧ ∀ k : ℕ, f (z k) = 0) := by rfl

@[simp, grind =] theorem isPreZeroSet_iff {p : ℝ} {z : ℕ → ℂ} :
    IsPreZeroSet p z ↔ (∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) ∧ Function.Injective z ∧
      ∃ f : LpAnalytic p, f ≠ 0 ∧ ∀ k : ℕ, f (z k) = 0 := by rfl

/-- Membership in the **multiplier algebra** $\mathscr{M}_p$ of $\ell^p_A$: $\varphi \in \ell^p_A$
is a multiplier if for every $f \in \ell^p_A$, the pointwise product $z \mapsto \varphi(z) f(z)$ on
$B(0, 1)$ belongs to $\ell^p_A$. -/
def IsMultiplier (p : ℝ) (φ : LpAnalytic p) : Prop :=
  ∀ f : LpAnalytic p, ∃ g : LpAnalytic p, ∀ z ∈ ball (0 : ℂ) 1, g z = φ z * f z

theorem isMultiplier_def (p : ℝ) (φ : LpAnalytic p) :
    IsMultiplier p φ =
      (∀ f : LpAnalytic p, ∃ g : LpAnalytic p, ∀ z ∈ ball (0 : ℂ) 1, g z = φ z * f z) := by rfl

@[simp, grind =] theorem isMultiplier_iff {p : ℝ} {φ : LpAnalytic p} :
    IsMultiplier p φ ↔
      ∀ f : LpAnalytic p, ∃ g : LpAnalytic p, ∀ z ∈ ball (0 : ℂ) 1, g z = φ z * f z := by rfl

/-- The multiplier norm $\|\varphi\|_{\mathscr{M}_p} = \sup\{\|\varphi f\|_p : f \in \ell^p_A,
\|f\|_p = 1\}$. -/
noncomputable def multiplierNorm {p : ℝ} (φ : LpAnalytic p) : ℝ :=
  sSup {r : ℝ | ∃ (f g : LpAnalytic p), ‖f‖ = 1 ∧
    (∀ z ∈ ball (0 : ℂ) 1, g z = φ z * f z) ∧ r = ‖g‖}

theorem multiplierNorm_def {p : ℝ} (φ : LpAnalytic p) :
    multiplierNorm φ = sSup {r : ℝ | ∃ (f g : LpAnalytic p), ‖f‖ = 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, g z = φ z * f z) ∧ r = ‖g‖} := by rfl

/-- A sequence $z : \mathbb{N} \to \mathbb{D}$ is **weakly separated by $\mathscr{M}_p$** if there
exists $\varepsilon > 0$ such that whenever $i \ne j$, there exists $\varphi \in \mathscr{M}_p$ with
$\|\varphi\|_{\mathscr{M}_p} \le 1$, $\varphi(z_i) = \varepsilon$, and $\varphi(z_j) = 0$. -/
def IsWeaklySeparatedByMultipliers (p : ℝ) (z : ℕ → ℂ) : Prop :=
  (∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ i j : ℕ, i ≠ j →
    ∃ φ : LpAnalytic p, IsMultiplier p φ ∧ multiplierNorm φ ≤ 1 ∧
      φ (z i) = (ε : ℂ) ∧ φ (z j) = 0

theorem isWeaklySeparatedByMultipliers_def (p : ℝ) (z : ℕ → ℂ) :
    IsWeaklySeparatedByMultipliers p z = ((∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ i j : ℕ, i ≠ j → ∃ φ : LpAnalytic p, IsMultiplier p φ ∧ multiplierNorm φ ≤ 1 ∧
        φ (z i) = (ε : ℂ) ∧ φ (z j) = 0) := by rfl

@[simp, grind =] theorem isWeaklySeparatedByMultipliers_iff {p : ℝ} {z : ℕ → ℂ} :
    IsWeaklySeparatedByMultipliers p z ↔ (∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ i j : ℕ, i ≠ j → ∃ φ : LpAnalytic p, IsMultiplier p φ ∧ multiplierNorm φ ≤ 1 ∧
        φ (z i) = (ε : ℂ) ∧ φ (z j) = 0 := by rfl

end PaperPredicates

end LpAnalytic

/-! ### Generalized $p$-Pseudohyperbolic Distance and Polar Carleson Windows -/

/-- Generalized asymmetric $p$-pseudohyperbolic distance
$\rho_p(z_1, z_2) := \left|\frac{z_1 - z_2}{1 - z_2^{\langle q - 1 \rangle} z_1}\right|$ (where
$q - 1 = (p - 1)^{-1}$ for $1 / p + 1 / q = 1$). -/
noncomputable def pseudoHyperbolicP (p : ℝ) (z₁ z₂ : ℂ) : ℝ :=
  ‖(z₁ - z₂) / (1 - signedPow z₂ ((p - 1)⁻¹) * z₁)‖

theorem pseudoHyperbolicP_def (p : ℝ) (z₁ z₂ : ℂ) :
    pseudoHyperbolicP p z₁ z₂ = ‖(z₁ - z₂) / (1 - signedPow z₂ ((p - 1)⁻¹) * z₁)‖ := by rfl

/-- Expression of `pseudoHyperbolicP` in terms of the Hölder-conjugate exponent $q$
($q - 1 = (p - 1)^{-1}$). -/
theorem pseudoHyperbolicP_eq_of_holderConjugate {p q : ℝ} (hpq : p.HolderConjugate q)
    (z₁ z₂ : ℂ) :
    pseudoHyperbolicP p z₁ z₂ = ‖(z₁ - z₂) / (1 - signedPow z₂ (q - 1) * z₁)‖ := by
  have hsub : (p - 1)⁻¹ = q - 1 := by
    have hmul : (q - 1) * (p - 1) = 1 := by linear_combination hpq.sub_one_mul_conj
    exact (eq_inv_of_mul_eq_one_left hmul).symm
  rw [pseudoHyperbolicP_def, hsub]

/-- A (not necessarily symmetric) distance $d : X \to X \to \mathbb{R}$ is an **asymmetric
quasimetric** on $s \subseteq X$ if it is nonnegative and positive-definite on $s$ and satisfies a
relaxed triangle inequality $d(x, z) \le K (d(x, y) + d(y, z))$ with constant $K \ge 1$ on $s$. -/
def IsAsymmetricQuasimetricOn {X : Type*} (d : X → X → ℝ) (s : Set X) : Prop :=
  (∀ x ∈ s, ∀ y ∈ s, 0 ≤ d x y) ∧
    (∀ x ∈ s, ∀ y ∈ s, d x y = 0 ↔ x = y) ∧
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, d x z ≤ K * (d x y + d y z)

theorem isAsymmetricQuasimetricOn_def {X : Type*} (d : X → X → ℝ) (s : Set X) :
    IsAsymmetricQuasimetricOn d s = ((∀ x ∈ s, ∀ y ∈ s, 0 ≤ d x y) ∧
      (∀ x ∈ s, ∀ y ∈ s, d x y = 0 ↔ x = y) ∧
      ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, d x z ≤ K * (d x y + d y z)) := by rfl

@[simp, grind =] theorem isAsymmetricQuasimetricOn_iff {X : Type*} {d : X → X → ℝ} {s : Set X} :
    IsAsymmetricQuasimetricOn d s ↔ (∀ x ∈ s, ∀ y ∈ s, 0 ≤ d x y) ∧
      (∀ x ∈ s, ∀ y ∈ s, d x y = 0 ↔ x = y) ∧
      ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, d x z ≤ K * (d x y + d y z) := by rfl

/-- Polar Carleson window $S(\theta_0, h) = \{r e^{i\theta} \in \mathbb{D} : 1 - h \le r < 1,
\theta_0 \le \theta \le \theta_0 + h\}$. -/
def carlesonWindow (θ₀ h : ℝ) : Set ℂ :=
  {z ∈ ball (0 : ℂ) 1 | ∃ r θ : ℝ, 1 - h ≤ r ∧ r < 1 ∧ θ₀ ≤ θ ∧ θ ≤ θ₀ + h ∧
    z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)}

theorem carlesonWindow_def (θ₀ h : ℝ) :
    carlesonWindow θ₀ h = {z ∈ ball (0 : ℂ) 1 | ∃ r θ : ℝ, 1 - h ≤ r ∧ r < 1 ∧ θ₀ ≤ θ ∧
      θ ≤ θ₀ + h ∧ z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)} := by rfl

@[simp, grind =] theorem mem_carlesonWindow_iff {θ₀ h : ℝ} {z : ℂ} :
    z ∈ carlesonWindow θ₀ h ↔ z ∈ ball (0 : ℂ) 1 ∧ ∃ r θ : ℝ, 1 - h ≤ r ∧ r < 1 ∧ θ₀ ≤ θ ∧
      θ ≤ θ₀ + h ∧ z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by rfl

/-- A Borel measure $\mu$ on $\mathbb{C}$ is a **Carleson measure on $\mathbb{D}$** if
$\mu(\mathbb{D}) < \infty$ and there exists $C > 0$ such that $\mu(S(\theta_0, h)) \le C h$ for
every $0 \le \theta_0 \le 2\pi$ and $0 < h < 1$. -/
def IsDiskCarlesonMeasure (μ : Measure ℂ) : Prop :=
  μ (ball (0 : ℂ) 1) < ∞ ∧ ∃ C : ℝ, 0 < C ∧ ∀ θ₀ h : ℝ,
    0 ≤ θ₀ → θ₀ ≤ 2 * Real.pi → 0 < h → h < 1 →
      μ (carlesonWindow θ₀ h) ≤ ENNReal.ofReal (C * h)

theorem isDiskCarlesonMeasure_def (μ : Measure ℂ) :
    IsDiskCarlesonMeasure μ = (μ (ball (0 : ℂ) 1) < ∞ ∧ ∃ C : ℝ, 0 < C ∧ ∀ θ₀ h : ℝ,
      0 ≤ θ₀ → θ₀ ≤ 2 * Real.pi → 0 < h → h < 1 →
        μ (carlesonWindow θ₀ h) ≤ ENNReal.ofReal (C * h)) := by rfl

@[simp, grind =] theorem isDiskCarlesonMeasure_iff {μ : Measure ℂ} :
    IsDiskCarlesonMeasure μ ↔ μ (ball (0 : ℂ) 1) < ∞ ∧ ∃ C : ℝ, 0 < C ∧ ∀ θ₀ h : ℝ,
      0 ≤ θ₀ → θ₀ ≤ 2 * Real.pi → 0 < h → h < 1 →
        μ (carlesonWindow θ₀ h) ≤ ENNReal.ofReal (C * h) := by rfl

end Papers.arxiv_2210_05823

end
