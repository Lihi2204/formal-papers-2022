module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Meromorphic.Basic
public import Papers.arxiv_2201_07405.QuasiPeriodicAlgebras

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Meromorphic

/-!
# Strip-Holomorphic Banach Algebras and Meromorphic Quasi-Periodic Potentials

Formalization of the translation-invariant Banach algebra `𝔊_r` (`StripHolomorphic r`) of
`1`-periodic bounded holomorphic functions with bounded derivative on the horizontal strip
`stripDomain r = {z : ℂ | |z.im| < r}`, the class `𝔋_r` (`IsMeromorphicPotential r`) of
`1`-periodic meromorphic potentials satisfying the uniform lower bound
`|f(z) - f(z - x)| ≥ c ‖x‖_{ℝ/ℤ}`, Lemma 2.9 (`\label{BLS}`, `bls_meromorphic_distal`), and the
concrete Maryland (`tan (π z)`) and Sarnak (`exp (2πi z)`) potentials together with pole avoidance
at Diophantine lattice points.

## Main declarations

- **Horizontal strips (`stripDomain`)**:
  `Papers.«arxiv-2201.07405».stripDomain`, `Papers.«arxiv-2201.07405».isOpen_stripDomain`,
  `Papers.«arxiv-2201.07405».convex_stripDomain`, `Papers.«arxiv-2201.07405».stripDomain_mono`.
- **Strip-holomorphic Banach algebra `𝔊_r` (`StripHolomorphic`)**:
  `Papers.«arxiv-2201.07405».StripHolomorphic`,
  `Papers.«arxiv-2201.07405».StripHolomorphic.norm_def`,
  `Papers.«arxiv-2201.07405».StripHolomorphic.norm_add_deriv_le`,
  `Papers.«arxiv-2201.07405».StripHolomorphic.norm_deriv_le`,
  `Papers.«arxiv-2201.07405».StripHolomorphic.restrict`,
  `Papers.«arxiv-2201.07405».instTransInvFunBanachAlgebraStripHolomorphic`,
  `Papers.«arxiv-2201.07405».instNontrivialStripHolomorphic`.
- **Meromorphic potentials `𝔋_r` and Lemma 2.9 (`\label{BLS}`)**:
  `Papers.«arxiv-2201.07405».IsMeromorphicPotential`,
  `Papers.«arxiv-2201.07405».IsMeromorphicPotential.mono`,
  `Papers.«arxiv-2201.07405».bls_meromorphic_distal_of_const`,
  `Papers.«arxiv-2201.07405».bls_meromorphic_distal`,
  `Papers.«arxiv-2201.07405».not_isMeromorphicPotential_const`.
- **Concrete potentials and Diophantine pole avoidance**:
  `Papers.«arxiv-2201.07405».isMeromorphicPotential_tan_pi`,
  `Papers.«arxiv-2201.07405».isMeromorphicPotential_exp_two_pi_I`,
  `Papers.«arxiv-2201.07405».cos_pi_latticeDot_ne_zero_of_diophantine`,
  `Papers.«arxiv-2201.07405».analyticAt_tan_pi_latticeDot_of_diophantine`.

## Source correspondence

- `main.tex`:
  - Section 2.6, Example 2.8 (`\mathcal{D}_r`, `\mathfrak{H}_r`, `\mathfrak{P}_r`, lines 557–569):
    `stripDomain`, `StripHolomorphic`, `IsMeromorphicPotential`.
  - Section 2.6, Lemma 2.9 (`\label{BLS}`, lines 570–576): `bls_meromorphic_distal`,
    `isMeromorphicPotential_tan_pi`, `isMeromorphicPotential_exp_two_pi_I`,
    `cos_pi_latticeDot_ne_zero_of_diophantine`, `analyticAt_tan_pi_latticeDot_of_diophantine`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2201_07405

/-! ### 1. Horizontal strip domains -/

section StripDomain

/-- The horizontal open strip `𝒟_r = {z : ℂ | |z.im| < r}` of half-width `r` around `ℝ`. -/
def stripDomain (r : ℝ) : Set ℂ := {z : ℂ | |z.im| < r}

theorem stripDomain_def (r : ℝ) : stripDomain r = {z : ℂ | |z.im| < r} := rfl

@[simp, grind =] theorem mem_stripDomain_iff {r : ℝ} {z : ℂ} :
    z ∈ stripDomain r ↔ |z.im| < r := Iff.rfl

/-- `stripDomain r` is open in `ℂ`. -/
theorem isOpen_stripDomain (r : ℝ) : IsOpen (stripDomain r) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

/-- `stripDomain r` is convex as a subset of `ℂ` over `ℝ`. -/
theorem convex_stripDomain (r : ℝ) : Convex ℝ (stripDomain r) := by
  intro z hz w hw a b ha hb hab
  simp only [mem_stripDomain_iff] at hz hw ⊢
  have him : (a • z + b • w).im = a * z.im + b * w.im := by
    simp [Complex.add_im, Complex.real_smul]
  rw [him]
  calc |a * z.im + b * w.im| ≤ |a * z.im| + |b * w.im| := abs_add_le _ _
    _ = a * |z.im| + b * |w.im| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * r + b * r := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hw
        · have h1 : a * |z.im| < a * r := mul_lt_mul_of_pos_left hz ha_pos
          have h2 : b * |w.im| ≤ b * r := mul_le_mul_of_nonneg_left hw.le hb
          linarith
    _ = r := by rw [← add_mul, hab, one_mul]

/-- Monotonicity of horizontal strips: `r₁ ≤ r₂ → stripDomain r₁ ⊆ stripDomain r₂`. -/
theorem stripDomain_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : stripDomain r₁ ⊆ stripDomain r₂ :=
  fun _ hz ↦ lt_of_lt_of_le hz h

theorem zero_mem_stripDomain {r : ℝ} (hr : 0 < r) : (0 : ℂ) ∈ stripDomain r := by
  simpa [mem_stripDomain_iff] using hr

theorem ofReal_mem_stripDomain {r : ℝ} (hr : 0 < r) (x : ℝ) : (x : ℂ) ∈ stripDomain r := by
  simpa [mem_stripDomain_iff] using hr

theorem add_ofReal_mem_stripDomain {r : ℝ} {z : ℂ} (hz : z ∈ stripDomain r) (x : ℝ) :
    z + (x : ℂ) ∈ stripDomain r := by
  simpa [mem_stripDomain_iff] using hz

theorem sub_ofReal_mem_stripDomain {r : ℝ} {z : ℂ} (hz : z ∈ stripDomain r) (x : ℝ) :
    z - (x : ℂ) ∈ stripDomain r := by
  simpa [mem_stripDomain_iff] using hz

theorem add_one_mem_stripDomain {r : ℝ} {z : ℂ} (hz : z ∈ stripDomain r) :
    z + 1 ∈ stripDomain r := by
  simpa [mem_stripDomain_iff] using hz

theorem closedBall_subset_stripDomain {r r₁ : ℝ} {z : ℂ} (hz : z ∈ stripDomain (r - r₁)) :
    Metric.closedBall z r₁ ⊆ stripDomain r := by
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  rw [mem_stripDomain_iff] at hz ⊢
  have him : |w.im - z.im| ≤ r₁ := by
    calc |w.im - z.im| = |(w - z).im| := by simp
      _ ≤ ‖w - z‖ := Complex.abs_im_le_norm (w - z)
      _ ≤ r₁ := hw
  have htri : |w.im| ≤ |w.im - z.im| + |z.im| := by
    calc |w.im| = |(w.im - z.im) + z.im| := by ring_nf
      _ ≤ |w.im - z.im| + |z.im| := abs_add_le _ _
  linarith

end StripDomain

/-! ### 2. Strip-holomorphic Banach algebra `𝔊_r` (`StripHolomorphic`) -/

section StripHolomorphicSpace

/-- A `1`-periodic holomorphic function on `stripDomain r` with bounded value and derivative,
normalized to `0` outside `stripDomain r` for canonical extensionality. -/
@[ext]
structure StripHolomorphic (r : ℝ) where
  /-- The underlying function `ℂ → ℂ`, normalized to `0` outside `stripDomain r`. -/
  toFun : ℂ → ℂ
  /-- Normalization outside `stripDomain r`. -/
  eq_zero_of_notMem : ∀ z ∉ stripDomain r, toFun z = 0
  /-- Complex differentiability on `stripDomain r`. -/
  differentiableOn : DifferentiableOn ℂ toFun (stripDomain r)
  /-- `1`-periodicity on `stripDomain r`. -/
  periodic : ∀ z ∈ stripDomain r, toFun (z + 1) = toFun z
  /-- Boundedness of `z ↦ ‖f z‖ + ‖f' z‖` on `stripDomain r`. -/
  bddAbove : BddAbove (Set.range fun z : stripDomain r ↦ ‖toFun z‖ + ‖deriv toFun z‖)

private lemma deriv_indicator_stripDomain_eq {r : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ stripDomain r) :
    deriv (Set.indicator (stripDomain r) f) z = deriv f z := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [(isOpen_stripDomain r).mem_nhds hz] with w hw
  exact Set.indicator_of_mem hw f

private lemma differentiableOn_indicator_stripDomain {r : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (stripDomain r)) :
    DifferentiableOn ℂ (Set.indicator (stripDomain r) f) (stripDomain r) :=
  hf.congr fun _ hz ↦ Set.indicator_of_mem hz f

private lemma StripHolomorphic.differentiableAt {r : ℝ} (f : StripHolomorphic r) {z : ℂ}
    (hz : z ∈ stripDomain r) : DifferentiableAt ℂ f.toFun z :=
  f.differentiableOn.differentiableAt ((isOpen_stripDomain r).mem_nhds hz)

private lemma StripHolomorphic.analyticOnNhd {r : ℝ} (f : StripHolomorphic r) :
    AnalyticOnNhd ℂ f.toFun (stripDomain r) :=
  f.differentiableOn.analyticOnNhd (isOpen_stripDomain r)

private lemma StripHolomorphic.analyticAt {r : ℝ} (f : StripHolomorphic r) {z : ℂ}
    (hz : z ∈ stripDomain r) : AnalyticAt ℂ f.toFun z :=
  f.analyticOnNhd z hz

private lemma StripHolomorphic.periodic_int {r : ℝ} (f : StripHolomorphic r) {z : ℂ}
    (hz : z ∈ stripDomain r) (k : ℤ) : f.toFun (z + (k : ℂ)) = f.toFun z := by
  induction k using Int.induction_on generalizing z with
  | zero => simp
  | succ n ih =>
    have hz1 : z + 1 ∈ stripDomain r := add_one_mem_stripDomain hz
    have heq : z + (((n : ℤ) + 1 : ℤ) : ℂ) = (z + 1) + ((n : ℤ) : ℂ) := by push_cast; ring
    rw [heq, ih hz1, f.periodic z hz]
  | pred n ih =>
    have hz1 : z - 1 ∈ stripDomain r := by
      simpa using sub_ofReal_mem_stripDomain hz 1
    have hper_sub : f.toFun (z - 1) = f.toFun z := by
      have := f.periodic (z - 1) hz1; rw [sub_add_cancel] at this; exact this.symm
    have heq : z + ((-(n : ℤ) - 1 : ℤ) : ℂ) = (z - 1) + ((-(n : ℤ) : ℤ) : ℂ) := by push_cast; ring
    rw [heq, ih hz1, hper_sub]

/-- The norm `‖f‖_{𝔊_r} = sup_{z ∈ 𝒟_r} (‖f z‖ + ‖f' z‖)` on `StripHolomorphic r`. -/
noncomputable instance instNormStripHolomorphic (r : ℝ) : Norm (StripHolomorphic r) where
  norm f := ⨆ z : stripDomain r, (‖f.toFun z‖ + ‖deriv f.toFun z‖)

theorem StripHolomorphic.norm_def {r : ℝ} (f : StripHolomorphic r) :
    ‖f‖ = ⨆ z : stripDomain r, (‖f.toFun z‖ + ‖deriv f.toFun z‖) := rfl

/-- Pointwise value-plus-derivative bound `‖f z‖ + ‖f' z‖ ≤ ‖f‖` on `stripDomain r`. -/
theorem StripHolomorphic.norm_add_deriv_le {r : ℝ} (f : StripHolomorphic r) {z : ℂ}
    (hz : z ∈ stripDomain r) : ‖f.toFun z‖ + ‖deriv f.toFun z‖ ≤ ‖f‖ :=
  le_ciSup f.bddAbove ⟨z, hz⟩

/-- Pointwise value bound `‖f z‖ ≤ ‖f‖` on `stripDomain r`. -/
theorem StripHolomorphic.norm_toFun_le {r : ℝ} (f : StripHolomorphic r) {z : ℂ}
    (hz : z ∈ stripDomain r) : ‖f.toFun z‖ ≤ ‖f‖ := by
  linarith [f.norm_add_deriv_le hz, norm_nonneg (deriv f.toFun z)]

/-- Pointwise derivative bound `‖f' z‖ ≤ ‖f‖` on `stripDomain r`. -/
theorem StripHolomorphic.norm_deriv_le {r : ℝ} (f : StripHolomorphic r) {z : ℂ}
    (hz : z ∈ stripDomain r) : ‖deriv f.toFun z‖ ≤ ‖f‖ := by
  linarith [f.norm_add_deriv_le hz, norm_nonneg (f.toFun z)]

private lemma StripHolomorphic.norm_nonneg' {r : ℝ} [Fact (0 < r)] (f : StripHolomorphic r) :
    0 ≤ ‖f‖ :=
  (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans
    (f.norm_add_deriv_le (zero_mem_stripDomain Fact.out))

instance instZeroStripHolomorphic (r : ℝ) : Zero (StripHolomorphic r) where
  zero :=
    { toFun := 0
      eq_zero_of_notMem := fun _ _ ↦ rfl
      differentiableOn := differentiableOn_const 0
      periodic := fun _ _ ↦ rfl
      bddAbove := ⟨0, by rintro _ ⟨z, rfl⟩; simp⟩ }

noncomputable instance instOneStripHolomorphic (r : ℝ) : One (StripHolomorphic r) where
  one :=
    { toFun := Set.indicator (stripDomain r) (fun _ ↦ 1)
      eq_zero_of_notMem := fun _ hz ↦ Set.indicator_of_notMem hz _
      differentiableOn := by
        exact differentiableOn_indicator_stripDomain (differentiableOn_const 1)
      periodic := fun z hz ↦ by
        rw [Set.indicator_of_mem (add_one_mem_stripDomain hz), Set.indicator_of_mem hz]
      bddAbove := ⟨1, by
        rintro _ ⟨⟨z, hz⟩, rfl⟩
        dsimp only
        rw [Set.indicator_of_mem hz, deriv_indicator_stripDomain_eq hz, deriv_const]
        simp⟩ }

instance instAddStripHolomorphic (r : ℝ) : Add (StripHolomorphic r) where
  add f g :=
    { toFun := f.toFun + g.toFun
      eq_zero_of_notMem := fun z hz ↦ by
        simp [f.eq_zero_of_notMem z hz, g.eq_zero_of_notMem z hz]
      differentiableOn := f.differentiableOn.add g.differentiableOn
      periodic := fun z hz ↦ by simp [f.periodic z hz, g.periodic z hz]
      bddAbove := by
        obtain ⟨Mf, hMf⟩ := f.bddAbove
        obtain ⟨Mg, hMg⟩ := g.bddAbove
        refine ⟨Mf + Mg, ?_⟩
        rintro _ ⟨⟨z, hz⟩, rfl⟩
        dsimp only
        have h1 : ‖f.toFun z‖ + ‖deriv f.toFun z‖ ≤ Mf := hMf ⟨⟨z, hz⟩, rfl⟩
        have h2 : ‖g.toFun z‖ + ‖deriv g.toFun z‖ ≤ Mg := hMg ⟨⟨z, hz⟩, rfl⟩
        have hderiv : deriv (f.toFun + g.toFun) z = deriv f.toFun z + deriv g.toFun z :=
          deriv_add (f.differentiableAt hz) (g.differentiableAt hz)
        rw [Pi.add_apply, hderiv]
        linarith [norm_add_le (f.toFun z) (g.toFun z),
          norm_add_le (deriv f.toFun z) (deriv g.toFun z)] }

instance instNegStripHolomorphic (r : ℝ) : Neg (StripHolomorphic r) where
  neg f :=
    { toFun := -f.toFun
      eq_zero_of_notMem := fun z hz ↦ by simp [f.eq_zero_of_notMem z hz]
      differentiableOn := f.differentiableOn.neg
      periodic := fun z hz ↦ by simp [f.periodic z hz]
      bddAbove := by
        obtain ⟨Mf, hMf⟩ := f.bddAbove
        refine ⟨Mf, ?_⟩
        rintro _ ⟨⟨z, hz⟩, rfl⟩
        dsimp only
        have h1 : ‖f.toFun z‖ + ‖deriv f.toFun z‖ ≤ Mf := hMf ⟨⟨z, hz⟩, rfl⟩
        have hderiv : deriv (-f.toFun) z = -deriv f.toFun z := by
          change deriv (fun w ↦ -f.toFun w) z = _; exact deriv.neg
        rw [Pi.neg_apply, hderiv, norm_neg, norm_neg]
        exact h1 }

instance instSubStripHolomorphic (r : ℝ) : Sub (StripHolomorphic r) where
  sub f g :=
    { toFun := f.toFun - g.toFun
      eq_zero_of_notMem := fun z hz ↦ by
        simp [f.eq_zero_of_notMem z hz, g.eq_zero_of_notMem z hz]
      differentiableOn := f.differentiableOn.sub g.differentiableOn
      periodic := fun z hz ↦ by simp [f.periodic z hz, g.periodic z hz]
      bddAbove := by
        obtain ⟨Mf, hMf⟩ := f.bddAbove
        obtain ⟨Mg, hMg⟩ := g.bddAbove
        refine ⟨Mf + Mg, ?_⟩
        rintro _ ⟨⟨z, hz⟩, rfl⟩
        dsimp only
        have h1 : ‖f.toFun z‖ + ‖deriv f.toFun z‖ ≤ Mf := hMf ⟨⟨z, hz⟩, rfl⟩
        have h2 : ‖g.toFun z‖ + ‖deriv g.toFun z‖ ≤ Mg := hMg ⟨⟨z, hz⟩, rfl⟩
        have hderiv : deriv (f.toFun - g.toFun) z = deriv f.toFun z - deriv g.toFun z :=
          deriv_sub (f.differentiableAt hz) (g.differentiableAt hz)
        rw [Pi.sub_apply, hderiv]
        linarith [norm_sub_le (f.toFun z) (g.toFun z),
          norm_sub_le (deriv f.toFun z) (deriv g.toFun z)] }

instance instMulStripHolomorphic (r : ℝ) : Mul (StripHolomorphic r) where
  mul f g :=
    { toFun := f.toFun * g.toFun
      eq_zero_of_notMem := fun z hz ↦ by
        simp [f.eq_zero_of_notMem z hz, g.eq_zero_of_notMem z hz]
      differentiableOn := f.differentiableOn.mul g.differentiableOn
      periodic := fun z hz ↦ by simp [f.periodic z hz, g.periodic z hz]
      bddAbove := by
        obtain ⟨Mf, hMf⟩ := f.bddAbove
        obtain ⟨Mg, hMg⟩ := g.bddAbove
        refine ⟨max Mf 0 * max Mg 0, ?_⟩
        rintro _ ⟨⟨z, hz⟩, rfl⟩
        dsimp only
        have h1 : ‖f.toFun z‖ + ‖deriv f.toFun z‖ ≤ max Mf 0 :=
          (hMf ⟨⟨z, hz⟩, rfl⟩).trans (le_max_left _ _)
        have h2 : ‖g.toFun z‖ + ‖deriv g.toFun z‖ ≤ max Mg 0 :=
          (hMg ⟨⟨z, hz⟩, rfl⟩).trans (le_max_left _ _)
        have hderiv : deriv (f.toFun * g.toFun) z =
            deriv f.toFun z * g.toFun z + f.toFun z * deriv g.toFun z :=
          deriv_mul (f.differentiableAt hz) (g.differentiableAt hz)
        rw [Pi.mul_apply, hderiv, norm_mul]
        have htri : ‖deriv f.toFun z * g.toFun z + f.toFun z * deriv g.toFun z‖ ≤
            ‖deriv f.toFun z‖ * ‖g.toFun z‖ + ‖f.toFun z‖ * ‖deriv g.toFun z‖ := by
          calc ‖deriv f.toFun z * g.toFun z + f.toFun z * deriv g.toFun z‖
              ≤ ‖deriv f.toFun z * g.toFun z‖ + ‖f.toFun z * deriv g.toFun z‖ := norm_add_le _ _
            _ = ‖deriv f.toFun z‖ * ‖g.toFun z‖ + ‖f.toFun z‖ * ‖deriv g.toFun z‖ := by
                rw [norm_mul, norm_mul]
        have hprod : (‖f.toFun z‖ + ‖deriv f.toFun z‖) * (‖g.toFun z‖ + ‖deriv g.toFun z‖) ≤
            max Mf 0 * max Mg 0 :=
          mul_le_mul h1 h2 (add_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_right _ _)
        nlinarith [norm_nonneg (f.toFun z), norm_nonneg (g.toFun z),
          norm_nonneg (deriv f.toFun z), norm_nonneg (deriv g.toFun z)] }

instance instSMulComplexStripHolomorphic (r : ℝ) : SMul ℂ (StripHolomorphic r) where
  smul c f :=
    { toFun := c • f.toFun
      eq_zero_of_notMem := fun z hz ↦ by simp [f.eq_zero_of_notMem z hz]
      differentiableOn := f.differentiableOn.const_smul c
      periodic := fun z hz ↦ by simp [f.periodic z hz]
      bddAbove := by
        obtain ⟨Mf, hMf⟩ := f.bddAbove
        refine ⟨‖c‖ * max Mf 0, ?_⟩
        rintro _ ⟨⟨z, hz⟩, rfl⟩
        dsimp only
        have h1 : ‖f.toFun z‖ + ‖deriv f.toFun z‖ ≤ max Mf 0 :=
          (hMf ⟨⟨z, hz⟩, rfl⟩).trans (le_max_left _ _)
        have hderiv : deriv (c • f.toFun) z = c * deriv f.toFun z := by
          change deriv (fun w ↦ c * f.toFun w) z = _
          exact deriv_const_mul c (f.differentiableAt hz)
        rw [Pi.smul_apply, smul_eq_mul, hderiv, norm_mul, norm_mul, ← mul_add]
        exact mul_le_mul_of_nonneg_left h1 (norm_nonneg c) }

@[simp, grind =] theorem StripHolomorphic.toFun_zero {r : ℝ} (z : ℂ) :
    (0 : StripHolomorphic r).toFun z = 0 := rfl

@[simp, grind =] theorem StripHolomorphic.toFun_one_of_mem {r : ℝ} {z : ℂ}
    (hz : z ∈ stripDomain r) : (1 : StripHolomorphic r).toFun z = 1 := by
  change Set.indicator (stripDomain r) (fun _ ↦ 1) z = 1
  exact Set.indicator_of_mem hz _

@[simp, grind =] theorem StripHolomorphic.toFun_add {r : ℝ} (f g : StripHolomorphic r) (z : ℂ) :
    (f + g).toFun z = f.toFun z + g.toFun z := rfl

@[simp, grind =] theorem StripHolomorphic.toFun_sub {r : ℝ} (f g : StripHolomorphic r) (z : ℂ) :
    (f - g).toFun z = f.toFun z - g.toFun z := rfl

@[simp, grind =] theorem StripHolomorphic.toFun_neg {r : ℝ} (f : StripHolomorphic r) (z : ℂ) :
    (-f).toFun z = -f.toFun z := rfl

@[simp, grind =] theorem StripHolomorphic.toFun_mul {r : ℝ} (f g : StripHolomorphic r) (z : ℂ) :
    (f * g).toFun z = f.toFun z * g.toFun z := rfl

@[simp, grind =] theorem StripHolomorphic.toFun_smul {r : ℝ} (c : ℂ) (f : StripHolomorphic r)
    (z : ℂ) : (c • f).toFun z = c * f.toFun z := rfl

noncomputable instance instCommRingStripHolomorphic (r : ℝ) : CommRing (StripHolomorphic r) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  add_assoc _ _ _ := StripHolomorphic.ext (add_assoc _ _ _)
  zero_add _ := StripHolomorphic.ext (zero_add _)
  add_zero _ := StripHolomorphic.ext (add_zero _)
  add_comm _ _ := StripHolomorphic.ext (add_comm _ _)
  neg_add_cancel _ := StripHolomorphic.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := StripHolomorphic.ext (sub_eq_add_neg _ _)
  mul_assoc _ _ _ := StripHolomorphic.ext (mul_assoc _ _ _)
  one_mul f := StripHolomorphic.ext (funext fun z ↦ by
    by_cases hz : z ∈ stripDomain r
    · simp [hz]
    · simp [f.eq_zero_of_notMem z hz])
  mul_one f := StripHolomorphic.ext (funext fun z ↦ by
    by_cases hz : z ∈ stripDomain r
    · simp [hz]
    · simp [f.eq_zero_of_notMem z hz])
  mul_comm _ _ := StripHolomorphic.ext (mul_comm _ _)
  left_distrib _ _ _ := StripHolomorphic.ext (left_distrib _ _ _)
  right_distrib _ _ _ := StripHolomorphic.ext (right_distrib _ _ _)
  zero_mul _ := StripHolomorphic.ext (zero_mul _)
  mul_zero _ := StripHolomorphic.ext (mul_zero _)

instance instModuleComplexStripHolomorphic (r : ℝ) : Module ℂ (StripHolomorphic r) where
  one_smul _ := StripHolomorphic.ext (by ext z; simp)
  mul_smul _ _ _ := StripHolomorphic.ext (by ext z; simp [mul_assoc])
  smul_zero _ := StripHolomorphic.ext (by ext z; simp)
  smul_add _ _ _ := StripHolomorphic.ext (by ext z; simp [mul_add])
  add_smul _ _ _ := StripHolomorphic.ext (by ext z; simp [add_mul])
  zero_smul _ := StripHolomorphic.ext (by ext z; simp)

noncomputable instance instAlgebraComplexStripHolomorphic (r : ℝ) :
    Algebra ℂ (StripHolomorphic r) where
  algebraMap :=
    { toFun := fun c ↦
        { toFun := Set.indicator (stripDomain r) (fun _ ↦ c)
          eq_zero_of_notMem := fun _ hz ↦ Set.indicator_of_notMem hz _
          differentiableOn := by
            exact differentiableOn_indicator_stripDomain (differentiableOn_const c)
          periodic := fun z hz ↦ by
            rw [Set.indicator_of_mem (add_one_mem_stripDomain hz), Set.indicator_of_mem hz]
          bddAbove := ⟨‖c‖, by
            rintro _ ⟨⟨z, hz⟩, rfl⟩
            dsimp only
            rw [Set.indicator_of_mem hz, deriv_indicator_stripDomain_eq hz, deriv_const]
            simp⟩ }
      map_one' := StripHolomorphic.ext rfl
      map_mul' := fun c₁ c₂ ↦ StripHolomorphic.ext (funext fun z ↦ by
        by_cases hz : z ∈ stripDomain r <;> simp [hz])
      map_zero' := StripHolomorphic.ext (funext fun z ↦ by
        by_cases hz : z ∈ stripDomain r <;> simp [hz])
      map_add' := fun c₁ c₂ ↦ StripHolomorphic.ext (funext fun z ↦ by
        by_cases hz : z ∈ stripDomain r <;> simp [hz]) }
  commutes' _ _ := mul_comm _ _
  smul_def' c f := StripHolomorphic.ext (funext fun z ↦ by
    by_cases hz : z ∈ stripDomain r
    · simp [hz]
    · simp [hz, f.eq_zero_of_notMem z hz])

@[simp, grind =] theorem StripHolomorphic.toFun_algebraMap_of_mem {r : ℝ} (c : ℂ) {z : ℂ}
    (hz : z ∈ stripDomain r) : (algebraMap ℂ (StripHolomorphic r) c).toFun z = c := by
  change Set.indicator (stripDomain r) (fun _ ↦ c) z = c
  exact Set.indicator_of_mem hz _

section StripNormed

variable {r : ℝ} [Fact (0 < r)]

private instance instNonemptyStripDomain : Nonempty (stripDomain r) :=
  ⟨⟨0, zero_mem_stripDomain Fact.out⟩⟩

/-- The `NormedSpace.Core` proposition for `StripHolomorphic r`. -/
theorem StripHolomorphic.normCore : NormedSpace.Core ℂ (StripHolomorphic r) where
  norm_nonneg f := by exact f.norm_nonneg'
  norm_eq_zero_iff f := by
    constructor
    · intro h
      ext z
      by_cases hz : z ∈ stripDomain r
      · have hle : ‖f.toFun z‖ ≤ 0 := (f.norm_toFun_le hz).trans_eq h
        exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      · exact f.eq_zero_of_notMem z hz
    · rintro rfl
      rw [StripHolomorphic.norm_def]
      have hfun : (fun z : stripDomain r ↦ ‖(0 : StripHolomorphic r).toFun z‖ +
          ‖deriv (0 : StripHolomorphic r).toFun z‖) = fun _ ↦ (0 : ℝ) := by
        ext ⟨z, _⟩
        change ‖(0 : ℂ)‖ + ‖deriv (fun _ : ℂ ↦ (0 : ℂ)) z‖ = 0
        rw [deriv_const]; simp
      rw [hfun, ciSup_const]
  norm_smul c f := by
    rw [StripHolomorphic.norm_def, StripHolomorphic.norm_def]
    have hfun : (fun z : stripDomain r ↦
          ‖(c • f).toFun z‖ + ‖deriv (c • f).toFun z‖) =
        fun z : stripDomain r ↦ ‖c‖ * (‖f.toFun z‖ + ‖deriv f.toFun z‖) := by
      ext ⟨z, hz⟩
      have hderiv : deriv (c • f).toFun z = c * deriv f.toFun z := by
        change deriv (fun w ↦ c * f.toFun w) z = _
        exact deriv_const_mul c (f.differentiableAt hz)
      rw [StripHolomorphic.toFun_smul, hderiv, norm_mul, norm_mul, mul_add]
    rw [hfun, Real.mul_iSup_of_nonneg (norm_nonneg c)]
  norm_triangle f g := by
    rw [StripHolomorphic.norm_def]
    refine ciSup_le fun ⟨z, hz⟩ ↦ ?_
    have hderiv : deriv (f + g).toFun z = deriv f.toFun z + deriv g.toFun z :=
      deriv_add (f.differentiableAt hz) (g.differentiableAt hz)
    rw [StripHolomorphic.toFun_add, hderiv]
    linarith [norm_add_le (f.toFun z) (g.toFun z),
      norm_add_le (deriv f.toFun z) (deriv g.toFun z),
      f.norm_add_deriv_le hz, g.norm_add_deriv_le hz]

/-- `StripHolomorphic r` is a normed additive commutative group for `0 < r`. -/
noncomputable instance instNormedAddCommGroupStripHolomorphic :
    NormedAddCommGroup (StripHolomorphic r) :=
  NormedAddCommGroup.ofCore StripHolomorphic.normCore

/-- `StripHolomorphic r` is a commutative normed ring for `0 < r`. -/
noncomputable instance instNormedCommRingStripHolomorphic :
    NormedCommRing (StripHolomorphic r) where
  __ := instCommRingStripHolomorphic r
  __ := instNormedAddCommGroupStripHolomorphic
  norm_mul_le f g := by
    rw [StripHolomorphic.norm_def]
    refine ciSup_le fun ⟨z, hz⟩ ↦ ?_
    have hderiv : deriv (f * g).toFun z =
        deriv f.toFun z * g.toFun z + f.toFun z * deriv g.toFun z :=
      deriv_mul (f.differentiableAt hz) (g.differentiableAt hz)
    rw [StripHolomorphic.toFun_mul, hderiv, norm_mul]
    have htri : ‖deriv f.toFun z * g.toFun z + f.toFun z * deriv g.toFun z‖ ≤
        ‖deriv f.toFun z‖ * ‖g.toFun z‖ + ‖f.toFun z‖ * ‖deriv g.toFun z‖ := by
      calc ‖deriv f.toFun z * g.toFun z + f.toFun z * deriv g.toFun z‖
          ≤ ‖deriv f.toFun z * g.toFun z‖ + ‖f.toFun z * deriv g.toFun z‖ := norm_add_le _ _
        _ = ‖deriv f.toFun z‖ * ‖g.toFun z‖ + ‖f.toFun z‖ * ‖deriv g.toFun z‖ := by
            rw [norm_mul, norm_mul]
    have hprod : (‖f.toFun z‖ + ‖deriv f.toFun z‖) * (‖g.toFun z‖ + ‖deriv g.toFun z‖) ≤
        ‖f‖ * ‖g‖ :=
      mul_le_mul (f.norm_add_deriv_le hz) (g.norm_add_deriv_le hz)
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg f)
    nlinarith [norm_nonneg (f.toFun z), norm_nonneg (g.toFun z),
      norm_nonneg (deriv f.toFun z), norm_nonneg (deriv g.toFun z)]

instance instNormOneClassStripHolomorphic : NormOneClass (StripHolomorphic r) where
  norm_one := by
    rw [StripHolomorphic.norm_def]
    have hfun : (fun z : stripDomain r ↦ ‖(1 : StripHolomorphic r).toFun z‖ +
        ‖deriv (1 : StripHolomorphic r).toFun z‖) = fun _ ↦ (1 : ℝ) := by
      ext ⟨z, hz⟩
      rw [StripHolomorphic.toFun_one_of_mem hz]
      have hd : deriv (1 : StripHolomorphic r).toFun z = 0 := by
        change deriv (Set.indicator (stripDomain r) (fun _ : ℂ ↦ (1 : ℂ))) z = 0
        rw [deriv_indicator_stripDomain_eq hz, deriv_const]
      rw [hd]; simp
    rw [hfun, ciSup_const]

noncomputable instance instNormedSpaceComplexStripHolomorphic :
    NormedSpace ℂ (StripHolomorphic r) :=
  NormedSpace.ofCore StripHolomorphic.normCore

noncomputable instance instNormedAlgebraComplexStripHolomorphic :
    NormedAlgebra ℂ (StripHolomorphic r) where
  __ := instAlgebraComplexStripHolomorphic r
  __ := instNormedSpaceComplexStripHolomorphic

/-- `StripHolomorphic r` is complete (a Banach algebra) for `0 < r`. -/
instance instCompleteSpaceStripHolomorphic : CompleteSpace (StripHolomorphic r) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hval_cauchy : ∀ z ∈ stripDomain r, CauchySeq fun n ↦ (u n).toFun z := fun z hz ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmn : ‖u m - u n‖ < ε := by simpa only [dist_eq_norm] using hN m hm n hn
    rw [dist_eq_norm]
    exact ((u m - u n).norm_toFun_le hz).trans_lt hmn
  have hder_cauchy : ∀ z ∈ stripDomain r, CauchySeq fun n ↦ deriv (u n).toFun z := fun z hz ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmn : ‖u m - u n‖ < ε := by simpa only [dist_eq_norm] using hN m hm n hn
    rw [dist_eq_norm]
    have hsub : deriv (u m - u n).toFun z = deriv (u m).toFun z - deriv (u n).toFun z :=
      deriv_sub ((u m).differentiableAt hz) ((u n).differentiableAt hz)
    rw [← hsub]
    exact ((u m - u n).norm_deriv_le hz).trans_lt hmn
  classical
  let f : ℂ → ℂ := fun z ↦
    if hz : z ∈ stripDomain r then (cauchySeq_tendsto_of_complete (hval_cauchy z hz)).choose else 0
  let g : ℂ → ℂ := fun z ↦
    if hz : z ∈ stripDomain r then (cauchySeq_tendsto_of_complete (hder_cauchy z hz)).choose else 0
  have hf_tend : ∀ z ∈ stripDomain r,
      Filter.Tendsto (fun n ↦ (u n).toFun z) Filter.atTop (𝓝 (f z)) := fun z hz ↦ by
    have hfz : f z = (cauchySeq_tendsto_of_complete (hval_cauchy z hz)).choose := by
      dsimp only [f]; split_ifs; rfl
    rw [hfz]
    exact (cauchySeq_tendsto_of_complete (hval_cauchy z hz)).choose_spec
  have hg_tend : ∀ z ∈ stripDomain r,
      Filter.Tendsto (fun n ↦ deriv (u n).toFun z) Filter.atTop (𝓝 (g z)) := fun z hz ↦ by
    have hgz : g z = (cauchySeq_tendsto_of_complete (hder_cauchy z hz)).choose := by
      dsimp only [g]; split_ifs; rfl
    rw [hgz]
    exact (cauchySeq_tendsto_of_complete (hder_cauchy z hz)).choose_spec
  have hsum_bd : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ z ∈ stripDomain r,
      ‖(u m).toFun z - f z‖ + ‖deriv (u m).toFun z - g z‖ ≤ ε := by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm z hz ↦ ?_⟩
    have htend : Filter.Tendsto
        (fun n ↦ ‖(u m).toFun z - (u n).toFun z‖ + ‖deriv (u m).toFun z - deriv (u n).toFun z‖)
        Filter.atTop
        (𝓝 (‖(u m).toFun z - f z‖ + ‖deriv (u m).toFun z - g z‖)) :=
      ((tendsto_const_nhds.sub (hf_tend z hz)).norm).add
        ((tendsto_const_nhds.sub (hg_tend z hz)).norm)
    refine le_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hmn : ‖u m - u n‖ < ε := by simpa only [dist_eq_norm] using hN m hm n hn
    have hsub : deriv (u m - u n).toFun z = deriv (u m).toFun z - deriv (u n).toFun z :=
      deriv_sub ((u m).differentiableAt hz) ((u n).differentiableAt hz)
    have hle := (u m - u n).norm_add_deriv_le hz
    rw [StripHolomorphic.toFun_sub, hsub] at hle
    exact hle.trans hmn.le
  have hunif : TendstoUniformlyOn (fun n ↦ (u n).toFun) f Filter.atTop (stripDomain r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hsum_bd (ε / 2) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop N] with m hm z hz
    rw [dist_eq_norm, norm_sub_rev]
    linarith [hN m hm z hz, norm_nonneg (deriv (u m).toFun z - g z)]
  have hdiff_on : DifferentiableOn ℂ f (stripDomain r) :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn
      (Filter.Eventually.of_forall fun n ↦ (u n).differentiableOn) (isOpen_stripDomain r)
  have hderiv_tend : TendstoLocallyUniformlyOn (fun n ↦ deriv (u n).toFun) (deriv f)
      Filter.atTop (stripDomain r) :=
    hunif.tendstoLocallyUniformlyOn.deriv
      (Filter.Eventually.of_forall fun n ↦ (u n).differentiableOn) (isOpen_stripDomain r)
  have hg_eq : ∀ z ∈ stripDomain r, deriv f z = g z := fun z hz ↦
    tendsto_nhds_unique (hderiv_tend.tendsto_at hz) (hg_tend z hz)
  have hper : ∀ z ∈ stripDomain r, f (z + 1) = f z := fun z hz ↦ by
    have h1 := hf_tend (z + 1) (add_one_mem_stripDomain hz)
    have h2 : Filter.Tendsto (fun n ↦ (u n).toFun (z + 1)) Filter.atTop (𝓝 (f z)) := by
      have heq : (fun n ↦ (u n).toFun (z + 1)) = fun n ↦ (u n).toFun z :=
        funext fun n ↦ (u n).periodic z hz
      rw [heq]; exact hf_tend z hz
    exact tendsto_nhds_unique h1 h2
  have hbdd : BddAbove (Set.range fun z : stripDomain r ↦ ‖f z‖ + ‖deriv f z‖) := by
    obtain ⟨N, hN⟩ := hsum_bd 1 zero_lt_one
    refine ⟨‖u N‖ + 1, ?_⟩
    rintro _ ⟨⟨z, hz⟩, rfl⟩
    have h1 := hN N le_rfl z hz
    rw [← hg_eq z hz] at h1
    have h2 := (u N).norm_add_deriv_le hz
    have hv : ‖f z‖ ≤ ‖(u N).toFun z‖ + ‖(u N).toFun z - f z‖ := by
      calc ‖f z‖ = ‖(u N).toFun z - ((u N).toFun z - f z)‖ := by congr 1; ring
        _ ≤ ‖(u N).toFun z‖ + ‖(u N).toFun z - f z‖ := norm_sub_le _ _
    have hd : ‖deriv f z‖ ≤ ‖deriv (u N).toFun z‖ + ‖deriv (u N).toFun z - deriv f z‖ := by
      calc ‖deriv f z‖ = ‖deriv (u N).toFun z - (deriv (u N).toFun z - deriv f z)‖ := by
            congr 1; ring
        _ ≤ ‖deriv (u N).toFun z‖ + ‖deriv (u N).toFun z - deriv f z‖ := norm_sub_le _ _
    linarith
  let F : StripHolomorphic r :=
    { toFun := f
      eq_zero_of_notMem := fun z hz ↦ by dsimp only [f]; split_ifs; rfl
      differentiableOn := hdiff_on
      periodic := hper
      bddAbove := hbdd }
  refine ⟨F, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hsum_bd (ε / 2) (by positivity)
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [dist_eq_norm, StripHolomorphic.norm_def]
  have hle : (⨆ z : stripDomain r,
      (‖(u m - F).toFun z‖ + ‖deriv (u m - F).toFun z‖)) ≤ ε / 2 := by
    refine ciSup_le fun ⟨z, hz⟩ ↦ ?_
    have hsub : deriv (u m - F).toFun z = deriv (u m).toFun z - deriv F.toFun z :=
      deriv_sub ((u m).differentiableAt hz) (F.differentiableAt hz)
    rw [StripHolomorphic.toFun_sub, hsub]
    change ‖(u m).toFun z - f z‖ + ‖deriv (u m).toFun z - deriv f z‖ ≤ ε / 2
    rw [hg_eq z hz]
    exact hN m hm z hz
  linarith

/-- `StripHolomorphic r` is a translation-invariant function Banach algebra for `0 < r`. -/
noncomputable instance instTransInvFunBanachAlgebraStripHolomorphic :
    TransInvFunBanachAlgebra (StripHolomorphic r) where
  toFun :=
    { toFun := fun f x ↦ f.toFun (x : ℂ)
      map_one' := by
        ext x; exact StripHolomorphic.toFun_one_of_mem (ofReal_mem_stripDomain Fact.out x)
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun c ↦ by
        ext x
        exact StripHolomorphic.toFun_algebraMap_of_mem c (ofReal_mem_stripDomain Fact.out x) }
  toFun_inj := by
    intro f₁ f₂ h
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f₁.toFun z = f₂.toFun z := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [Metric.mem_nhdsWithin_iff] at hU
      obtain ⟨δ, hδ, hsub⟩ := hU
      refine ⟨((δ / 2 : ℝ) : ℂ), hsub ⟨?_, ?_⟩, h (δ / 2)⟩
      · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        linarith
      · exact Complex.ofReal_ne_zero.mpr (by positivity)
    have heq_on : Set.EqOn f₁.toFun f₂.toFun (stripDomain r) :=
      f₁.analyticOnNhd.eqOn_of_preconnected_of_frequently_eq f₂.analyticOnNhd
        (convex_stripDomain r).isPreconnected (zero_mem_stripDomain Fact.out) hfreq
    ext z
    by_cases hz : z ∈ stripDomain r
    · exact heq_on hz
    · rw [f₁.eq_zero_of_notMem z hz, f₂.eq_zero_of_notMem z hz]
  shift t :=
    { toFun := fun f ↦
        { toFun := fun z ↦ f.toFun (z - (t : ℂ))
          eq_zero_of_notMem := fun z hz ↦ f.eq_zero_of_notMem (z - (t : ℂ)) (by
            simpa [mem_stripDomain_iff] using hz)
          differentiableOn := fun z hz ↦ by
            exact ((f.differentiableAt (sub_ofReal_mem_stripDomain hz t)).comp z
              (differentiableAt_id.sub (differentiableAt_const (t : ℂ)))).differentiableWithinAt
          periodic := fun z hz ↦ by
            have heq : z + 1 - (t : ℂ) = (z - (t : ℂ)) + 1 := by ring
            rw [heq]; exact f.periodic (z - (t : ℂ)) (sub_ofReal_mem_stripDomain hz t)
          bddAbove := by
            obtain ⟨M, hM⟩ := f.bddAbove
            refine ⟨M, ?_⟩
            rintro _ ⟨⟨z, hz⟩, rfl⟩
            dsimp only
            have hderiv : deriv (fun w ↦ f.toFun (w - (t : ℂ))) z =
                deriv f.toFun (z - (t : ℂ)) := deriv_comp_sub_const (f := f.toFun) (t : ℂ) z
            rw [hderiv]
            exact hM ⟨⟨z - (t : ℂ), sub_ofReal_mem_stripDomain hz t⟩, rfl⟩ }
      map_one' := StripHolomorphic.ext (funext fun z ↦ by
        by_cases hz : z ∈ stripDomain r
        · rw [StripHolomorphic.toFun_one_of_mem (sub_ofReal_mem_stripDomain hz t),
            StripHolomorphic.toFun_one_of_mem hz]
        · have hz' : z - (t : ℂ) ∉ stripDomain r := by simpa [mem_stripDomain_iff] using hz
          rw [(1 : StripHolomorphic r).eq_zero_of_notMem _ hz',
            (1 : StripHolomorphic r).eq_zero_of_notMem _ hz])
      map_mul' := fun _ _ ↦ StripHolomorphic.ext rfl
      map_zero' := StripHolomorphic.ext rfl
      map_add' := fun _ _ ↦ StripHolomorphic.ext rfl
      commutes' := fun c ↦ StripHolomorphic.ext (funext fun z ↦ by
        by_cases hz : z ∈ stripDomain r
        · rw [StripHolomorphic.toFun_algebraMap_of_mem c (sub_ofReal_mem_stripDomain hz t),
            StripHolomorphic.toFun_algebraMap_of_mem c hz]
        · have hz' : z - (t : ℂ) ∉ stripDomain r := by simpa [mem_stripDomain_iff] using hz
          rw [(algebraMap ℂ (StripHolomorphic r) c).eq_zero_of_notMem _ hz',
            (algebraMap ℂ (StripHolomorphic r) c).eq_zero_of_notMem _ hz]) }
  toFun_shift t f x := by
    change f.toFun ((x : ℂ) - (t : ℂ)) = f.toFun (((x - t : ℝ) : ℂ))
    push_cast; rfl
  norm_shift t f := by
    apply le_antisymm
    · rw [StripHolomorphic.norm_def]
      refine ciSup_le fun ⟨z, hz⟩ ↦ ?_
      change ‖f.toFun (z - (t : ℂ))‖ + ‖deriv (fun w ↦ f.toFun (w - (t : ℂ))) z‖ ≤ ‖f‖
      rw [deriv_comp_sub_const (f := f.toFun) (t : ℂ) z]
      exact f.norm_add_deriv_le (sub_ofReal_mem_stripDomain hz t)
    · rw [StripHolomorphic.norm_def]
      refine ciSup_le fun ⟨z, hz⟩ ↦ ?_
      have hzt : z + (t : ℂ) ∈ stripDomain r := add_ofReal_mem_stripDomain hz t
      let sf : StripHolomorphic r :=
        { toFun := fun w ↦ f.toFun (w - (t : ℂ))
          eq_zero_of_notMem := fun w hw ↦ f.eq_zero_of_notMem (w - (t : ℂ)) (by
            simpa [mem_stripDomain_iff] using hw)
          differentiableOn := fun w hw ↦ by
            exact ((f.differentiableAt (sub_ofReal_mem_stripDomain hw t)).comp w
              (differentiableAt_id.sub (differentiableAt_const (t : ℂ)))).differentiableWithinAt
          periodic := fun w hw ↦ by
            have heq : w + 1 - (t : ℂ) = (w - (t : ℂ)) + 1 := by ring
            rw [heq]; exact f.periodic (w - (t : ℂ)) (sub_ofReal_mem_stripDomain hw t)
          bddAbove := by
            obtain ⟨M, hM⟩ := f.bddAbove
            refine ⟨M, ?_⟩
            rintro _ ⟨⟨w, hw⟩, rfl⟩
            dsimp only
            rw [deriv_comp_sub_const (f := f.toFun) (t : ℂ) w]
            exact hM ⟨⟨w - (t : ℂ), sub_ofReal_mem_stripDomain hw t⟩, rfl⟩ }
      have hle : ‖sf.toFun (z + (t : ℂ))‖ + ‖deriv sf.toFun (z + (t : ℂ))‖ ≤ ‖sf‖ :=
        sf.norm_add_deriv_le hzt
      change ‖f.toFun (z + (t : ℂ) - (t : ℂ))‖ +
          ‖deriv (fun w ↦ f.toFun (w - (t : ℂ))) (z + (t : ℂ))‖ ≤ ‖sf‖ at hle
      rw [deriv_comp_sub_const (f := f.toFun) (t : ℂ) (z + (t : ℂ)), add_sub_cancel_right] at hle
      exact hle

@[simp, grind =] theorem toFun_stripHolomorphic_apply (f : StripHolomorphic r) (x : ℝ) :
    TransInvFunBanachAlgebra.toFun f x = f.toFun (x : ℂ) := rfl

/-- `StripHolomorphic r` is nontrivial whenever `0 < r`. -/
instance instNontrivialStripHolomorphic : Nontrivial (StripHolomorphic r) :=
  ⟨⟨0, 1, fun h ↦ by
    have h0 := congrFun (congrArg StripHolomorphic.toFun h) 0
    rw [StripHolomorphic.toFun_zero,
      StripHolomorphic.toFun_one_of_mem (zero_mem_stripDomain Fact.out)] at h0
    exact zero_ne_one' ℂ h0⟩⟩

end StripNormed

/-- Contractive `ℂ`-algebra restriction homomorphism `𝔊_{r₁} →ₐ[ℂ] 𝔊_{r₂}` for `r₂ ≤ r₁`. -/
noncomputable def StripHolomorphic.restrict {r₁ r₂ : ℝ}
    (hle : r₂ ≤ r₁) : StripHolomorphic r₁ →ₐ[ℂ] StripHolomorphic r₂ where
  toFun f :=
    { toFun := Set.indicator (stripDomain r₂) f.toFun
      eq_zero_of_notMem := fun z hz ↦ Set.indicator_of_notMem hz f.toFun
      differentiableOn := (f.differentiableOn.mono (stripDomain_mono hle)).congr fun _ hz ↦
        Set.indicator_of_mem hz f.toFun
      periodic := fun z hz ↦ by
        rw [Set.indicator_of_mem (add_one_mem_stripDomain hz), Set.indicator_of_mem hz]
        exact f.periodic z (stripDomain_mono hle hz)
      bddAbove := ⟨‖f‖, by
        rintro _ ⟨⟨z, hz⟩, rfl⟩
        dsimp only
        have hderiv : deriv (Set.indicator (stripDomain r₂) f.toFun) z = deriv f.toFun z := by
          refine Filter.EventuallyEq.deriv_eq ?_
          filter_upwards [(isOpen_stripDomain r₂).mem_nhds hz] with w hw
          exact Set.indicator_of_mem hw f.toFun
        rw [Set.indicator_of_mem hz, hderiv]
        exact f.norm_add_deriv_le (stripDomain_mono hle hz)⟩ }
  map_one' := by
    ext z; by_cases hz : z ∈ stripDomain r₂
    · change Set.indicator (stripDomain r₂) (1 : StripHolomorphic r₁).toFun z =
        (1 : StripHolomorphic r₂).toFun z
      rw [Set.indicator_of_mem hz, StripHolomorphic.toFun_one_of_mem (stripDomain_mono hle hz),
        StripHolomorphic.toFun_one_of_mem hz]
    · change Set.indicator (stripDomain r₂) (1 : StripHolomorphic r₁).toFun z =
        (1 : StripHolomorphic r₂).toFun z
      rw [Set.indicator_of_notMem hz, (1 : StripHolomorphic r₂).eq_zero_of_notMem z hz]
  map_mul' f g := by
    ext z; by_cases hz : z ∈ stripDomain r₂
    · change Set.indicator (stripDomain r₂) (f * g).toFun z =
        Set.indicator (stripDomain r₂) f.toFun z * Set.indicator (stripDomain r₂) g.toFun z
      simp [Set.indicator_of_mem hz]
    · change Set.indicator (stripDomain r₂) (f * g).toFun z =
        Set.indicator (stripDomain r₂) f.toFun z * Set.indicator (stripDomain r₂) g.toFun z
      simp [Set.indicator_of_notMem hz]
  map_zero' := by
    ext z; change Set.indicator (stripDomain r₂) (0 : StripHolomorphic r₁).toFun z = 0
    by_cases hz : z ∈ stripDomain r₂ <;> simp [hz]
  map_add' f g := by
    ext z; by_cases hz : z ∈ stripDomain r₂
    · change Set.indicator (stripDomain r₂) (f + g).toFun z =
        Set.indicator (stripDomain r₂) f.toFun z + Set.indicator (stripDomain r₂) g.toFun z
      simp [Set.indicator_of_mem hz]
    · change Set.indicator (stripDomain r₂) (f + g).toFun z =
        Set.indicator (stripDomain r₂) f.toFun z + Set.indicator (stripDomain r₂) g.toFun z
      simp [Set.indicator_of_notMem hz]
  commutes' c := by
    ext z; by_cases hz : z ∈ stripDomain r₂
    · change Set.indicator (stripDomain r₂) (algebraMap ℂ (StripHolomorphic r₁) c).toFun z =
        (algebraMap ℂ (StripHolomorphic r₂) c).toFun z
      rw [Set.indicator_of_mem hz, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      change c * (1 : StripHolomorphic r₁).toFun z = c * (1 : StripHolomorphic r₂).toFun z
      rw [StripHolomorphic.toFun_one_of_mem (stripDomain_mono hle hz),
        StripHolomorphic.toFun_one_of_mem hz]
    · change Set.indicator (stripDomain r₂) (algebraMap ℂ (StripHolomorphic r₁) c).toFun z =
        (algebraMap ℂ (StripHolomorphic r₂) c).toFun z
      rw [Set.indicator_of_notMem hz,
        (algebraMap ℂ (StripHolomorphic r₂) c).eq_zero_of_notMem z hz]

/-- Evaluation of `StripHolomorphic.restrict` inside the narrower strip `stripDomain r₂`. -/
theorem StripHolomorphic.toFun_restrict_of_mem {r₁ r₂ : ℝ}
    (hle : r₂ ≤ r₁) (f : StripHolomorphic r₁) {z : ℂ} (hz : z ∈ stripDomain r₂) :
    (StripHolomorphic.restrict hle f).toFun z = f.toFun z :=
  Set.indicator_of_mem hz f.toFun

/-- Evaluation of `StripHolomorphic.restrict` on the real line preserves `toFun`. -/
theorem StripHolomorphic.toFun_restrict_real {r₁ r₂ : ℝ} [Fact (0 < r₁)] [Fact (0 < r₂)]
    (hle : r₂ ≤ r₁) (f : StripHolomorphic r₁) (x : ℝ) :
    TransInvFunBanachAlgebra.toFun (StripHolomorphic.restrict hle f) x =
      TransInvFunBanachAlgebra.toFun f x :=
  Set.indicator_of_mem (ofReal_mem_stripDomain Fact.out x) f.toFun

/-- `StripHolomorphic.restrict` is contractive (`‖restrict hle f‖ ≤ ‖f‖`) for `0 < r₂ ≤ r₁`. -/
theorem StripHolomorphic.norm_restrict_le {r₁ r₂ : ℝ} [Fact (0 < r₂)]
    (hle : r₂ ≤ r₁) (f : StripHolomorphic r₁) :
    ‖StripHolomorphic.restrict hle f‖ ≤ ‖f‖ := by
  have : Nonempty (stripDomain r₂) := ⟨⟨0, zero_mem_stripDomain Fact.out⟩⟩
  rw [StripHolomorphic.norm_def]
  refine ciSup_le fun ⟨z, hz⟩ ↦ ?_
  change ‖Set.indicator (stripDomain r₂) f.toFun z‖ +
      ‖deriv (Set.indicator (stripDomain r₂) f.toFun) z‖ ≤ ‖f‖
  rw [Set.indicator_of_mem hz, deriv_indicator_stripDomain_eq hz]
  exact f.norm_add_deriv_le (stripDomain_mono hle hz)

/-- Horizontal Lipschitz estimate on `stripDomain r`:
`‖g z - g (z - x)‖ ≤ ‖g‖ * distToInt x` for every `g : StripHolomorphic r`, `z ∈ stripDomain r`,
and `x : ℝ`. -/
theorem StripHolomorphic.norm_sub_shift_le {r : ℝ} (g : StripHolomorphic r) {z : ℂ}
    (hz : z ∈ stripDomain r) (x : ℝ) :
    ‖g.toFun z - g.toFun (z - (x : ℂ))‖ ≤ ‖g‖ * distToInt x := by
  have hstep : ∀ k : ℤ, ‖g.toFun z - g.toFun (z - (x : ℂ))‖ ≤ ‖g‖ * |x - (k : ℝ)| := fun k ↦ by
    have hper : g.toFun (z - (x : ℂ)) = g.toFun (z - ((x - (k : ℝ) : ℝ) : ℂ)) := by
      have heq : z - ((x - (k : ℝ) : ℝ) : ℂ) = (z - (x : ℂ)) + (k : ℂ) := by push_cast; ring
      rw [heq, g.periodic_int (sub_ofReal_mem_stripDomain hz x) k]
    rw [hper]
    have hlip := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw ↦ g.differentiableAt hw) (fun w hw ↦ g.norm_deriv_le hw) (convex_stripDomain r)
      (sub_ofReal_mem_stripDomain hz (x - (k : ℝ))) hz
    have hnorm : ‖z - (z - ((x - (k : ℝ) : ℝ) : ℂ))‖ = |x - (k : ℝ)| := by
      rw [sub_sub_cancel, Complex.norm_real, Real.norm_eq_abs]
    rwa [hnorm] at hlip
  rw [distToInt_eq_min_fract]
  rcases le_total (Int.fract x) (1 - Int.fract x) with hle | hle
  · rw [min_eq_left hle]
    have h := hstep ⌊x⌋
    have heq : |x - (⌊x⌋ : ℝ)| = Int.fract x := by
      rw [← Int.fract, abs_of_nonneg (Int.fract_nonneg x)]
    rwa [heq] at h
  · rw [min_eq_right hle]
    have h := hstep (⌊x⌋ + 1)
    have heq : |x - ((⌊x⌋ + 1 : ℤ) : ℝ)| = 1 - Int.fract x := by
      have h1 : x - ((⌊x⌋ + 1 : ℤ) : ℝ) = Int.fract x - 1 := by
        rw [Int.fract]; push_cast; ring
      rw [h1, abs_of_neg (by linarith [Int.fract_lt_one x])]; ring
    rwa [heq] at h

end StripHolomorphicSpace

/-! ### 3. Meromorphic potentials `𝔋_r` and Lemma `\label{BLS}` -/

section MeromorphicPotentials

/-- A function `f : ℂ → ℂ` belongs to `𝔋_r` (`IsMeromorphicPotential r f`) if `0 < r`, `f` is
`1`-periodic and meromorphic on `stripDomain r`, and satisfies the uniform lower bound
`c * distToInt x ≤ ‖f z - f (z - x)‖` for some `c > 0` at all analytic points `z, z - x ∈ 𝒟_r`. -/
def IsMeromorphicPotential (r : ℝ) (f : ℂ → ℂ) : Prop :=
  0 < r ∧ MeromorphicOn f (stripDomain r) ∧
    (∀ z ∈ stripDomain r, f (z + 1) = f z) ∧
    ∃ c > 0, ∀ x : ℝ, ∀ z ∈ stripDomain r,
      AnalyticAt ℂ f z → AnalyticAt ℂ f (z - (x : ℂ)) →
      c * distToInt x ≤ ‖f z - f (z - (x : ℂ))‖

theorem isMeromorphicPotential_def (r : ℝ) (f : ℂ → ℂ) :
    IsMeromorphicPotential r f =
      (0 < r ∧ MeromorphicOn f (stripDomain r) ∧
        (∀ z ∈ stripDomain r, f (z + 1) = f z) ∧
        ∃ c > 0, ∀ x : ℝ, ∀ z ∈ stripDomain r,
          AnalyticAt ℂ f z → AnalyticAt ℂ f (z - (x : ℂ)) →
          c * distToInt x ≤ ‖f z - f (z - (x : ℂ))‖) := rfl

@[simp, grind =] theorem isMeromorphicPotential_iff {r : ℝ} {f : ℂ → ℂ} :
    IsMeromorphicPotential r f ↔
      0 < r ∧ MeromorphicOn f (stripDomain r) ∧
        (∀ z ∈ stripDomain r, f (z + 1) = f z) ∧
        ∃ c > 0, ∀ x : ℝ, ∀ z ∈ stripDomain r,
          AnalyticAt ℂ f z → AnalyticAt ℂ f (z - (x : ℂ)) →
          c * distToInt x ≤ ‖f z - f (z - (x : ℂ))‖ := Iff.rfl

/-- Shrinking the strip preserves membership in `𝔋_r`: `0 < r' ≤ r → f ∈ 𝔋_r → f ∈ 𝔋_{r'}`. -/
theorem IsMeromorphicPotential.mono {r r' : ℝ} {f : ℂ → ℂ} (hr' : 0 < r') (hrr : r' ≤ r)
    (hf : IsMeromorphicPotential r f) : IsMeromorphicPotential r' f := by
  obtain ⟨_, hmer, hper, c, hc, hdist⟩ := hf
  have hsub : stripDomain r' ⊆ stripDomain r := stripDomain_mono hrr
  exact ⟨hr', hmer.mono_set hsub, fun z hz ↦ hper z (hsub hz),
    c, hc, fun x z hz h1 h2 ↦ hdist x z (hsub hz) h1 h2⟩

/-- Negative witness: a constant function does not belong to `𝔋_r` for any `r`. -/
theorem not_isMeromorphicPotential_const (r : ℝ) (a : ℂ) :
    ¬ IsMeromorphicPotential r (fun _ : ℂ ↦ a) := by
  rintro ⟨hr, _, _, c, hc, hdist⟩
  have h := hdist (1 / 2) 0 (zero_mem_stripDomain hr) analyticAt_const analyticAt_const
  simp only [sub_self, norm_zero] at h
  have hhalf : distToInt (1 / 2 : ℝ) = 1 / 2 := by
    rw [distToInt_eq_min_fract, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
    norm_num
  rw [hhalf] at h
  linarith

private lemma analyticAt_add_iff_left {f g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun w ↦ f w + g w) z ↔ AnalyticAt ℂ f z := by
  constructor
  · intro hfg
    have : f = fun w ↦ (f w + g w) - g w := by ext w; ring
    rw [this]; exact hfg.sub hg
  · intro hf; exact hf.add hg

/-- Quantitative meromorphic distality stability with explicit perturbation radius `η = c / 2` and
distality constant `(2 / c) * (1 + 1 / r₁)`, used for graded strip-shrinking iterations. -/
theorem bls_meromorphic_distal_of_const {d : ℕ} {r r₁ τ γ c : ℝ} {ω : Fin d → ℝ} {f : ℂ → ℂ}
    (hr₁ : 0 < r₁) (hr₁_lt : r₁ < r) [Fact (0 < r - r₁)]
    (hω : IsDiophantineFreq τ γ ω)
    (hmer : MeromorphicOn f (stripDomain r))
    (hper : ∀ z ∈ stripDomain r, f (z + 1) = f z)
    (hc : 0 < c)
    (hdist : ∀ x : ℝ, ∀ z ∈ stripDomain r,
      AnalyticAt ℂ f z → AnalyticAt ℂ f (z - (x : ℂ)) →
      c * distToInt x ≤ ‖f z - f (z - (x : ℂ))‖) :
    ∀ g : StripHolomorphic r, ‖g‖ ≤ c / 2 →
      IsMeromorphicPotential (r - r₁) (fun z ↦ f z + g.toFun z) ∧
        ∀ i : Fin d → ℤ, i ≠ 0 →
          ∃ h : StripHolomorphic (r - r₁),
            (∀ z ∈ stripDomain (r - r₁), AnalyticAt ℂ f z →
              AnalyticAt ℂ f (z - (latticeDot i ω : ℂ)) →
              h.toFun z = (f z + g.toFun z -
                (f (z - (latticeDot i ω : ℂ)) + g.toFun (z - (latticeDot i ω : ℂ))))⁻¹) ∧
            ‖h‖ ≤ (2 / c) * (1 + 1 / r₁) * γ⁻¹ * ‖i‖ ^ τ := by
  have hrr' : 0 < r - r₁ := sub_pos.mpr hr₁_lt
  intro g hg
  let f₁ : ℂ → ℂ := fun z ↦ f z + g.toFun z
  have hmer_f₁ : MeromorphicOn f₁ (stripDomain r) :=
    hmer.add g.analyticOnNhd.meromorphicOn
  have hper_f₁ : ∀ z ∈ stripDomain r, f₁ (z + 1) = f₁ z := fun z hz ↦ by
    dsimp [f₁]; rw [hper z hz, g.periodic z hz]
  have hlow_f₁ : ∀ x : ℝ, ∀ z ∈ stripDomain r,
      AnalyticAt ℂ f z → AnalyticAt ℂ f (z - (x : ℂ)) →
      (c / 2) * distToInt x ≤ ‖f₁ z - f₁ (z - (x : ℂ))‖ := fun x z hz hfz hfzx ↦ by
    have h1 := hdist x z hz hfz hfzx
    have h2 : ‖g.toFun z - g.toFun (z - (x : ℂ))‖ ≤ (c / 2) * distToInt x :=
      (g.norm_sub_shift_le hz x).trans (mul_le_mul_of_nonneg_right hg (distToInt_nonneg x))
    have hdecomp : f z - f (z - (x : ℂ)) =
        (f₁ z - f₁ (z - (x : ℂ))) - (g.toFun z - g.toFun (z - (x : ℂ))) := by dsimp [f₁]; ring
    have htri : ‖f z - f (z - (x : ℂ))‖ ≤
        ‖f₁ z - f₁ (z - (x : ℂ))‖ + ‖g.toFun z - g.toFun (z - (x : ℂ))‖ := by
      rw [hdecomp]; exact norm_sub_le _ _
    linarith
  have hf₁_pot : IsMeromorphicPotential (r - r₁) f₁ := by
    refine ⟨hrr', hmer_f₁.mono_set (stripDomain_mono (by linarith)),
      fun z hz ↦ hper_f₁ z (stripDomain_mono (by linarith) hz), c / 2, by positivity, ?_⟩
    intro x z hz h1 h2
    have hzr : z ∈ stripDomain r := stripDomain_mono (by linarith) hz
    have hfz : AnalyticAt ℂ f z := (analyticAt_add_iff_left (g.analyticAt hzr)).mp h1
    have hfzx : AnalyticAt ℂ f (z - (x : ℂ)) :=
      (analyticAt_add_iff_left (g.analyticAt (sub_ofReal_mem_stripDomain hzr x))).mp h2
    exact hlow_f₁ x z hzr hfz hfzx
  refine ⟨hf₁_pot, fun i hi ↦ ?_⟩
  set θ : ℝ := latticeDot i ω
  have hi_pos : 0 < ‖i‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_of_ne_zero hi)
  have hδ_ge : γ / ‖i‖ ^ τ ≤ distToInt θ := hω.2.2 i hi
  have hδ_pos : 0 < distToInt θ :=
    lt_of_lt_of_le (div_pos hω.2.1 (Real.rpow_pos_of_pos hi_pos τ)) hδ_ge
  set M : ℝ := 2 / (c * distToInt θ)
  have hM_pos : 0 < M := by positivity
  let ψ : ℂ → ℂ := fun z ↦ (f₁ z - f₁ (z - (θ : ℂ)))⁻¹
  have hψ_at_analytic : ∀ z ∈ stripDomain r,
      AnalyticAt ℂ f z → AnalyticAt ℂ f (z - (θ : ℂ)) →
      DifferentiableAt ℂ ψ z ∧ ‖ψ z‖ ≤ M := fun z hz hfz hfzθ ↦ by
    have hne_ge : (c / 2) * distToInt θ ≤ ‖f₁ z - f₁ (z - (θ : ℂ))‖ :=
      hlow_f₁ θ z hz hfz hfzθ
    have hne_pos : 0 < ‖f₁ z - f₁ (z - (θ : ℂ))‖ :=
      lt_of_lt_of_le (by positivity) hne_ge
    have hne : f₁ z - f₁ (z - (θ : ℂ)) ≠ 0 := norm_pos_iff.mp hne_pos
    have hd1 : DifferentiableAt ℂ f₁ z :=
      (hfz.add (g.analyticAt hz)).differentiableAt
    have hd2 : DifferentiableAt ℂ (fun w ↦ f₁ (w - (θ : ℂ))) z :=
      ((hfzθ.add (g.analyticAt (sub_ofReal_mem_stripDomain hz θ))).differentiableAt).comp z
        (differentiableAt_id.sub (differentiableAt_const (θ : ℂ)))
    refine ⟨(hd1.sub hd2).inv hne, ?_⟩
    change ‖(f₁ z - f₁ (z - (θ : ℂ)))⁻¹‖ ≤ 2 / (c * distToInt θ)
    rw [norm_inv]
    have hinv := (inv_le_inv₀ hne_pos (by positivity : (0 : ℝ) < (c / 2) * distToInt θ)).mpr hne_ge
    calc ‖f₁ z - f₁ (z - (θ : ℂ))‖⁻¹ ≤ ((c / 2) * distToInt θ)⁻¹ := hinv
      _ = 2 / (c * distToInt θ) := by field_simp [hc.ne', hδ_pos.ne']
  classical
  let H : ℂ → ℂ := fun z ↦ if z ∈ stripDomain r then Filter.limUnder (𝓝[≠] z) ψ else 0
  have hH_val : ∀ z ∈ stripDomain r, H z = Filter.limUnder (𝓝[≠] z) ψ := fun z hz ↦ by
    dsimp only [H]; split_ifs; rfl
  have hH_loc : ∀ z₀ ∈ stripDomain r,
      ∃ U ∈ 𝓝 z₀, U ⊆ stripDomain r ∧
        (∀ z ∈ U \ {z₀}, DifferentiableAt ℂ ψ z ∧ ‖ψ z‖ ≤ M ∧ H z = ψ z) ∧
        DifferentiableOn ℂ (Function.update ψ z₀ (Filter.limUnder (𝓝[≠] z₀) ψ)) U := by
    intro z₀ hz₀
    have hev1 : ∀ᶠ z in 𝓝[≠] z₀, AnalyticAt ℂ f z := (hmer z₀ hz₀).eventually_analyticAt
    have hev2 : ∀ᶠ z in 𝓝[≠] z₀, AnalyticAt ℂ f (z - (θ : ℂ)) := by
      have hshift_mer : ∀ᶠ w in 𝓝[≠] (z₀ - (θ : ℂ)), AnalyticAt ℂ f w :=
        (hmer (z₀ - (θ : ℂ)) (sub_ofReal_mem_stripDomain hz₀ θ)).eventually_analyticAt
      have hmaps : Filter.Tendsto (fun z : ℂ ↦ z - (θ : ℂ)) (𝓝[≠] z₀) (𝓝[≠] (z₀ - (θ : ℂ))) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_id.sub continuous_const).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with z hz hsub
        exact hz (sub_left_injective hsub)
      exact hmaps.eventually hshift_mer
    have hev_all : ∀ᶠ z in 𝓝[≠] z₀,
        z ∈ stripDomain r ∧ AnalyticAt ℂ f z ∧ AnalyticAt ℂ f (z - (θ : ℂ)) := by
      filter_upwards [nhdsWithin_le_nhds ((isOpen_stripDomain r).mem_nhds hz₀), hev1, hev2]
        with z hz h1 h2
      exact ⟨hz, h1, h2⟩
    rw [eventually_nhdsWithin_iff] at hev_all
    obtain ⟨U, hU_nhds, hU_sub⟩ := Filter.Eventually.exists_mem hev_all
    let V : Set ℂ := U ∩ stripDomain r
    have hV_nhds : V ∈ 𝓝 z₀ := Filter.inter_mem hU_nhds ((isOpen_stripDomain r).mem_nhds hz₀)
    have hV_props : ∀ z ∈ V \ {z₀}, DifferentiableAt ℂ ψ z ∧ ‖ψ z‖ ≤ M ∧ H z = ψ z := by
      intro z ⟨⟨hzU, hzr⟩, hzne⟩
      have hspec := hU_sub z hzU hzne
      obtain ⟨hd, hbd⟩ := hψ_at_analytic z hzr hspec.2.1 hspec.2.2
      refine ⟨hd, hbd, ?_⟩
      rw [hH_val z hzr]
      have htend : Filter.Tendsto ψ (𝓝[≠] z) (𝓝 (ψ z)) :=
        hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact htend.limUnder_eq
    have hdiff_upd : DifferentiableOn ℂ (Function.update ψ z₀ (Filter.limUnder (𝓝[≠] z₀) ψ)) V :=
      Complex.differentiableOn_update_limUnder_of_bddAbove hV_nhds
        (fun z hz ↦ (hV_props z hz).1.differentiableWithinAt)
        ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact (hV_props z hz).2.1⟩
    exact ⟨V, hV_nhds, Set.inter_subset_right, hV_props, hdiff_upd⟩
  have hH_diff : DifferentiableOn ℂ H (stripDomain r) := by
    intro z₀ hz₀
    obtain ⟨U, hU_nhds, _, hU_props, hdiff_upd⟩ := hH_loc z₀ hz₀
    have heq_on : H =ᶠ[𝓝 z₀] Function.update ψ z₀ (Filter.limUnder (𝓝[≠] z₀) ψ) := by
      filter_upwards [hU_nhds] with z hz
      by_cases hzz : z = z₀
      · subst hzz; rw [Function.update_self, hH_val z hz₀]
      · rw [Function.update_of_ne hzz]; exact (hU_props z ⟨hz, hzz⟩).2.2
    exact ((hdiff_upd.differentiableAt hU_nhds).congr_of_eventuallyEq heq_on).differentiableWithinAt
  have hH_bd : ∀ z₀ ∈ stripDomain r, ‖H z₀‖ ≤ M := fun z₀ hz₀ ↦ by
    obtain ⟨U, hU_nhds, _, hU_props, hdiff_upd⟩ := hH_loc z₀ hz₀
    have htend : Filter.Tendsto ψ (𝓝[≠] z₀) (𝓝 (H z₀)) := by
      have hcont := (hdiff_upd.differentiableAt hU_nhds).continuousAt
      have hlim : Filter.Tendsto (Function.update ψ z₀ (Filter.limUnder (𝓝[≠] z₀) ψ))
          (𝓝[≠] z₀) (𝓝 (H z₀)) := by
        have hval : Function.update ψ z₀ (Filter.limUnder (𝓝[≠] z₀) ψ) z₀ = H z₀ := by
          rw [Function.update_self, hH_val z₀ hz₀]
        rw [← hval]
        exact hcont.tendsto.mono_left nhdsWithin_le_nhds
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hzne
      exact Function.update_of_ne hzne _ _
    refine le_of_tendsto htend.norm ?_
    filter_upwards [nhdsWithin_le_nhds hU_nhds, self_mem_nhdsWithin] with z hzU hzne
    exact (hU_props z ⟨hzU, hzne⟩).2.1
  have hH_eq_ψ : ∀ z₀ ∈ stripDomain r,
      AnalyticAt ℂ f z₀ → AnalyticAt ℂ f (z₀ - (θ : ℂ)) → H z₀ = ψ z₀ := by
    intro z₀ hz₀ h1 h2
    obtain ⟨hd, _⟩ := hψ_at_analytic z₀ hz₀ h1 h2
    rw [hH_val z₀ hz₀]
    exact (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have hH_per : ∀ z₀ ∈ stripDomain r, H (z₀ + 1) = H z₀ := fun z₀ hz₀ ↦ by
    obtain ⟨U, hU_nhds, _, _, hdiff_upd⟩ := hH_loc z₀ hz₀
    have htend0 : Filter.Tendsto ψ (𝓝[≠] z₀) (𝓝 (H z₀)) := by
      have hcont := (hdiff_upd.differentiableAt hU_nhds).continuousAt
      have hval : Function.update ψ z₀ (Filter.limUnder (𝓝[≠] z₀) ψ) z₀ = H z₀ := by
        rw [Function.update_self, hH_val z₀ hz₀]
      refine (hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hzne
      exact Function.update_of_ne hzne _ _
    obtain ⟨U₁, hU₁_nhds, _, _, hdiff_upd₁⟩ := hH_loc (z₀ + 1) (add_one_mem_stripDomain hz₀)
    have htend1 : Filter.Tendsto ψ (𝓝[≠] (z₀ + 1)) (𝓝 (H (z₀ + 1))) := by
      have hcont := (hdiff_upd₁.differentiableAt hU₁_nhds).continuousAt
      have hval : Function.update ψ (z₀ + 1) (Filter.limUnder (𝓝[≠] (z₀ + 1)) ψ) (z₀ + 1) =
          H (z₀ + 1) := by rw [Function.update_self, hH_val (z₀ + 1) (add_one_mem_stripDomain hz₀)]
      refine (hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hzne
      exact Function.update_of_ne hzne _ _
    have hshift : Filter.Tendsto (fun z : ℂ ↦ z + 1) (𝓝[≠] z₀) (𝓝[≠] (z₀ + 1)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact add_left_injective 1 |>.ne hz
    have htend1' : Filter.Tendsto ψ (𝓝[≠] z₀) (𝓝 (H (z₀ + 1))) := by
      refine (htend1.comp hshift).congr' ?_
      filter_upwards [nhdsWithin_le_nhds ((isOpen_stripDomain r).mem_nhds hz₀)] with z hz
      dsimp only [Function.comp_def, ψ]
      have h1 : f₁ (z + 1) = f₁ z := hper_f₁ z hz
      have h2 : f₁ (z + 1 - (θ : ℂ)) = f₁ (z - (θ : ℂ)) := by
        rw [show z + 1 - (θ : ℂ) = (z - (θ : ℂ)) + 1 by ring]
        exact hper_f₁ (z - (θ : ℂ)) (sub_ofReal_mem_stripDomain hz θ)
      rw [h1, h2]
    exact tendsto_nhds_unique htend1' htend0
  have hH_deriv_bd : ∀ z ∈ stripDomain (r - r₁), ‖deriv H z‖ ≤ M / r₁ := fun z hz ↦ by
    have hcb : Metric.closedBall z r₁ ⊆ stripDomain r := closedBall_subset_stripDomain hz
    have hdiff_cl : DiffContOnCl ℂ H (Metric.ball z r₁) := by
      refine ⟨hH_diff.mono (Metric.ball_subset_closedBall.trans hcb), ?_⟩
      exact hH_diff.continuousOn.mono (Metric.closure_ball_subset_closedBall.trans hcb)
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr₁ hdiff_cl
      fun w hw ↦ hH_bd w (hcb (Metric.sphere_subset_closedBall hw))
  let h : StripHolomorphic (r - r₁) :=
    { toFun := Set.indicator (stripDomain (r - r₁)) H
      eq_zero_of_notMem := fun _ hz ↦ Set.indicator_of_notMem hz _
      differentiableOn := differentiableOn_indicator_stripDomain
        (hH_diff.mono (stripDomain_mono (by linarith)))
      periodic := fun z hz ↦ by
        rw [Set.indicator_of_mem (add_one_mem_stripDomain hz), Set.indicator_of_mem hz]
        exact hH_per z (stripDomain_mono (by linarith) hz)
      bddAbove := ⟨M + M / r₁, by
        rintro _ ⟨⟨z, hz⟩, rfl⟩
        dsimp only
        rw [Set.indicator_of_mem hz, deriv_indicator_stripDomain_eq hz]
        exact add_le_add (hH_bd z (stripDomain_mono (by linarith) hz)) (hH_deriv_bd z hz)⟩ }
  refine ⟨h, fun z hz hfz hfzθ ↦ ?_, ?_⟩
  · change Set.indicator (stripDomain (r - r₁)) H z = _
    rw [Set.indicator_of_mem hz]
    exact hH_eq_ψ z (stripDomain_mono (by linarith) hz) hfz hfzθ
  · rw [StripHolomorphic.norm_def]
    refine ciSup_le fun ⟨z, hz⟩ ↦ ?_
    change ‖Set.indicator (stripDomain (r - r₁)) H z‖ +
        ‖deriv (Set.indicator (stripDomain (r - r₁)) H) z‖ ≤ _
    rw [Set.indicator_of_mem hz, deriv_indicator_stripDomain_eq hz]
    have hle1 : ‖H z‖ + ‖deriv H z‖ ≤ M * (1 + 1 / r₁) := by
      have := add_le_add (hH_bd z (stripDomain_mono (by linarith) hz)) (hH_deriv_bd z hz)
      have heq : M + M / r₁ = M * (1 + 1 / r₁) := by ring
      linarith
    have hinv_δ : (distToInt θ)⁻¹ ≤ γ⁻¹ * ‖i‖ ^ τ := by
      have h1 := (inv_le_inv₀ hδ_pos (div_pos hω.2.1 (Real.rpow_pos_of_pos hi_pos τ))).mpr hδ_ge
      rwa [inv_div, div_eq_mul_inv, mul_comm] at h1
    have hM_eq : M * (1 + 1 / r₁) = (2 / c) * (1 + 1 / r₁) * (distToInt θ)⁻¹ := by
      dsimp [M]; field_simp [hc.ne', hδ_pos.ne', hr₁.ne']
    rw [hM_eq] at hle1
    have hle2 : (2 / c) * (1 + 1 / r₁) * (distToInt θ)⁻¹ ≤
        (2 / c) * (1 + 1 / r₁) * (γ⁻¹ * ‖i‖ ^ τ) :=
      mul_le_mul_of_nonneg_left hinv_δ (by positivity)
    linarith [hle1.trans hle2]

/-- Perturbative distality of meromorphic potentials: small `𝔊_r`-perturbations of a meromorphic
potential `f ∈ 𝔋_r` remain in `𝔋_{r - r₁}` and have holomorphic reciprocals
`(f₁ - σ_{i · ω} f₁)⁻¹ ∈ 𝔊_{r - r₁}` obeying the Diophantine bound
`‖h‖_{𝔊_{r - r₁}} ≤ C * γ⁻¹ * ‖i‖ ^ τ` for every `i ≠ 0`. -/
theorem bls_meromorphic_distal {d : ℕ} {r r₁ τ γ : ℝ} {ω : Fin d → ℝ} {f : ℂ → ℂ}
    (hr₁ : 0 < r₁) (hr₁_lt : r₁ < r) [Fact (0 < r - r₁)]
    (hω : IsDiophantineFreq τ γ ω) (hf : IsMeromorphicPotential r f) :
    ∃ C > 0, ∃ η > 0, ∀ g : StripHolomorphic r, ‖g‖ ≤ η →
      IsMeromorphicPotential (r - r₁) (fun z ↦ f z + g.toFun z) ∧
        ∀ i : Fin d → ℤ, i ≠ 0 →
          ∃ h : StripHolomorphic (r - r₁),
            (∀ z ∈ stripDomain (r - r₁), AnalyticAt ℂ f z →
              AnalyticAt ℂ f (z - (latticeDot i ω : ℂ)) →
              h.toFun z = (f z + g.toFun z -
                (f (z - (latticeDot i ω : ℂ)) + g.toFun (z - (latticeDot i ω : ℂ))))⁻¹) ∧
            ‖h‖ ≤ C * γ⁻¹ * ‖i‖ ^ τ := by
  obtain ⟨_, hmer, hper, c, hc, hdist⟩ := hf
  exact ⟨(2 / c) * (1 + 1 / r₁), by positivity, c / 2, by positivity,
    bls_meromorphic_distal_of_const hr₁ hr₁_lt hω hmer hper hc hdist⟩

end MeromorphicPotentials

/-! ### 4. Concrete potentials (`tan (π z)`, `exp (2πi z)`) and Diophantine pole avoidance -/

section ConcretePotentials

private lemma norm_cos_pi_le_exp {r : ℝ} {w : ℂ} (hw : w ∈ stripDomain r) :
    ‖Complex.cos (Real.pi * w)‖ ≤ Real.exp (Real.pi * r) := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp ((Real.pi * w) * Complex.I)‖ ≤ Real.exp (Real.pi * r) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : ((Real.pi * w) * Complex.I).re = -(Real.pi * w.im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    have hle : |w.im| < r := hw
    nlinarith [(abs_lt.mp hle).1, Real.pi_pos]
  have h2 : ‖Complex.exp (-(Real.pi * w) * Complex.I)‖ ≤ Real.exp (Real.pi * r) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (-(Real.pi * w) * Complex.I).re = Real.pi * w.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    have hle : |w.im| < r := hw
    nlinarith [(abs_lt.mp hle).2, Real.pi_pos]
  calc ‖(Complex.exp (Real.pi * w * Complex.I) + Complex.exp (-(Real.pi * w) * Complex.I)) / 2‖
      = ‖Complex.exp (Real.pi * w * Complex.I) + Complex.exp (-(Real.pi * w) * Complex.I)‖ / 2 := by
        rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (Real.pi * w * Complex.I)‖ +
          ‖Complex.exp (-(Real.pi * w) * Complex.I)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ ≤ Real.exp (Real.pi * r) := by linarith

private lemma cos_pi_ne_zero_of_analyticAt_tan_pi {z : ℂ}
    (hz : AnalyticAt ℂ (fun w ↦ Complex.tan (Real.pi * w)) z) :
    Complex.cos (Real.pi * z) ≠ 0 := by
  intro hcos0
  have hcos_ne_near : ∀ᶠ w in 𝓝[≠] z, Complex.cos (Real.pi * w) ≠ 0 := by
    have hball : Metric.ball z (1 / 2) ∈ 𝓝 z := Metric.ball_mem_nhds z (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with w hw hne hcw
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos0
    obtain ⟨m, hm⟩ := Complex.cos_eq_zero_iff.mp hcw
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hdiff : (Real.pi : ℂ) * (w - z) = ((m - k : ℤ) : ℂ) * Real.pi := by
      push_cast; linear_combination hm - hk
    have hwz : w - z = ((m - k : ℤ) : ℂ) := mul_right_cancel₀ hpi (by
      rw [mul_comm (w - z), hdiff])
    have hmk_ne : m - k ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (by rw [hwz, h0, Int.cast_zero]))
    have hge1 : (1 : ℝ) ≤ ‖w - z‖ := by
      rw [hwz, Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hmk_ne
    rw [Metric.mem_ball, dist_eq_norm] at hw
    linarith
  have htend_lhs : Filter.Tendsto (fun w ↦ Complex.tan (Real.pi * w) * Complex.cos (Real.pi * w))
      (𝓝[≠] z) (𝓝 0) := by
    have h1 : Filter.Tendsto (fun w ↦ Complex.tan (Real.pi * w)) (𝓝[≠] z)
        (𝓝 (Complex.tan (Real.pi * z))) :=
      hz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun w ↦ Complex.cos (Real.pi * w)) (𝓝[≠] z) (𝓝 0) := by
      rw [← hcos0]
      exact (Complex.continuous_cos.comp
        (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using h1.mul h2
  have htend_rhs : Filter.Tendsto (fun w ↦ Complex.sin (Real.pi * w)) (𝓝[≠] z)
      (𝓝 (Complex.sin (Real.pi * z))) :=
    (Complex.continuous_sin.comp
      (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hcongr : (fun w ↦ Complex.tan (Real.pi * w) * Complex.cos (Real.pi * w)) =ᶠ[𝓝[≠] z]
      fun w ↦ Complex.sin (Real.pi * w) := by
    filter_upwards [hcos_ne_near] with w hw
    rw [Complex.tan_eq_sin_div_cos, div_mul_cancel₀ _ hw]
  have hsin0 : Complex.sin (Real.pi * z) = 0 :=
    tendsto_nhds_unique htend_rhs (htend_lhs.congr' hcongr)
  have h1 := Complex.sin_sq_add_cos_sq (Real.pi * z)
  rw [hsin0, hcos0] at h1
  norm_num at h1

/-- The Maryland potential `z ↦ tan (π z)` belongs to `𝔋_r` for every `r > 0`. -/
theorem isMeromorphicPotential_tan_pi {r : ℝ} (hr : 0 < r) :
    IsMeromorphicPotential r (fun z ↦ Complex.tan (Real.pi * z)) := by
  refine ⟨hr, ?_, ?_, 2 * Real.exp (-(2 * Real.pi * r)), by positivity, ?_⟩
  · intro z _
    have hcomp : MeromorphicAt (Complex.tan ∘ fun w : ℂ ↦ (Real.pi : ℂ) * w) z :=
      (Complex.meromorphicAt_tan ((Real.pi : ℂ) * z)).comp_analyticAt
        (analyticAt_const.mul analyticAt_id)
    exact hcomp
  · intro z _
    dsimp only
    have heq : (Real.pi : ℂ) * (z + 1) = (Real.pi : ℂ) * z + Real.pi := by ring
    rw [heq, Complex.tan_eq_sin_div_cos, Complex.tan_eq_sin_div_cos,
      Complex.sin_add_pi, Complex.cos_add_pi, neg_div_neg_eq]
  · intro x z hz hfz hfzx
    have hc1 : Complex.cos (Real.pi * z) ≠ 0 := cos_pi_ne_zero_of_analyticAt_tan_pi hfz
    have hc2 : Complex.cos (Real.pi * (z - (x : ℂ))) ≠ 0 := by
      have hfzx' : AnalyticAt ℂ (fun w ↦ Complex.tan (Real.pi * w)) (z - (x : ℂ)) := hfzx
      exact cos_pi_ne_zero_of_analyticAt_tan_pi hfzx'
    have hsub : Complex.tan (Real.pi * z) - Complex.tan (Real.pi * (z - (x : ℂ))) =
        Complex.sin (Real.pi * (x : ℂ)) /
          (Complex.cos (Real.pi * z) * Complex.cos (Real.pi * (z - (x : ℂ)))) := by
      rw [Complex.tan_eq_sin_div_cos, Complex.tan_eq_sin_div_cos, div_sub_div _ _ hc1 hc2]
      have hnum : Complex.sin (Real.pi * z) * Complex.cos (Real.pi * (z - (x : ℂ))) -
          Complex.cos (Real.pi * z) * Complex.sin (Real.pi * (z - (x : ℂ))) =
          Complex.sin (Real.pi * (x : ℂ)) := by
        rw [← Complex.sin_sub]
        congr 1; ring
      rw [hnum]
    rw [hsub, norm_div, norm_mul]
    have hnum_ge : 2 * distToInt x ≤ ‖Complex.sin (Real.pi * (x : ℂ))‖ := by
      rw [show (Real.pi : ℂ) * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
      exact two_mul_distToInt_le_abs_sin_pi x
    have hden_pos : 0 < ‖Complex.cos (Real.pi * z)‖ * ‖Complex.cos (Real.pi * (z - (x : ℂ)))‖ :=
      mul_pos (norm_pos_iff.mpr hc1) (norm_pos_iff.mpr hc2)
    have hden_le : ‖Complex.cos (Real.pi * z)‖ * ‖Complex.cos (Real.pi * (z - (x : ℂ)))‖ ≤
        Real.exp (2 * Real.pi * r) := by
      calc ‖Complex.cos (Real.pi * z)‖ * ‖Complex.cos (Real.pi * (z - (x : ℂ)))‖
          ≤ Real.exp (Real.pi * r) * Real.exp (Real.pi * r) :=
            mul_le_mul (norm_cos_pi_le_exp hz)
              (norm_cos_pi_le_exp (sub_ofReal_mem_stripDomain hz x)) (norm_nonneg _)
              (Real.exp_nonneg _)
        _ = Real.exp (2 * Real.pi * r) := by rw [← Real.exp_add]; ring_nf
    calc 2 * Real.exp (-(2 * Real.pi * r)) * distToInt x
        = (2 * distToInt x) / Real.exp (2 * Real.pi * r) := by
          rw [Real.exp_neg, div_eq_mul_inv]; ring
      _ ≤ ‖Complex.sin (Real.pi * (x : ℂ))‖ /
            (‖Complex.cos (Real.pi * z)‖ * ‖Complex.cos (Real.pi * (z - (x : ℂ)))‖) := by
          refine div_le_div₀ (norm_nonneg _) hnum_ge hden_pos hden_le

/-- Sarnak's potential `z ↦ exp (2πi z)` belongs to `𝔋_r` for every `r > 0`. -/
theorem isMeromorphicPotential_exp_two_pi_I {r : ℝ} (hr : 0 < r) :
    IsMeromorphicPotential r (fun z ↦ Complex.exp (2 * Real.pi * Complex.I * z)) := by
  refine ⟨hr, ?_, ?_, 4 * Real.exp (-(2 * Real.pi * r)), by positivity, ?_⟩
  · intro z _
    have hdiff : DifferentiableOn ℂ (fun w ↦ Complex.exp (2 * Real.pi * Complex.I * w)) Set.univ :=
      (Complex.differentiable_exp.comp
        ((differentiable_const _).mul differentiable_id)).differentiableOn
    exact (hdiff.analyticOnNhd isOpen_univ z trivial).meromorphicAt
  · intro z _
    dsimp only
    have heq : 2 * (Real.pi : ℂ) * Complex.I * (z + 1) =
        2 * (Real.pi : ℂ) * Complex.I * z + 2 * Real.pi * Complex.I := by ring
    rw [heq, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · intro x z hz _ _
    have hfac : Complex.exp (2 * Real.pi * Complex.I * z) -
          Complex.exp (2 * Real.pi * Complex.I * (z - (x : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * z) *
          Complex.exp (-(Real.pi * Complex.I * (x : ℂ))) *
          (2 * Complex.I * Complex.sin (Real.pi * (x : ℂ))) := by
      rw [Complex.sin]
      have harg1 : -(Real.pi * (x : ℂ)) * Complex.I = -(Real.pi * Complex.I * (x : ℂ)) := by ring
      have harg2 : Real.pi * (x : ℂ) * Complex.I = Real.pi * Complex.I * (x : ℂ) := by ring
      rw [harg1, harg2]
      have h1 : 2 * Complex.I * ((Complex.exp (-(Real.pi * Complex.I * (x : ℂ))) -
            Complex.exp (Real.pi * Complex.I * (x : ℂ))) * Complex.I / 2) =
          Complex.exp (Real.pi * Complex.I * (x : ℂ)) -
            Complex.exp (-(Real.pi * Complex.I * (x : ℂ))) := by
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination (Complex.exp (-(Real.pi * Complex.I * (x : ℂ))) -
          Complex.exp (Real.pi * Complex.I * (x : ℂ))) * hI2
      rw [h1]
      calc Complex.exp (2 * Real.pi * Complex.I * z) -
              Complex.exp (2 * Real.pi * Complex.I * (z - (x : ℂ)))
          = Complex.exp (2 * Real.pi * Complex.I * z) *
              Complex.exp (-(Real.pi * Complex.I * (x : ℂ))) *
              Complex.exp (Real.pi * Complex.I * (x : ℂ)) -
            Complex.exp (2 * Real.pi * Complex.I * z) *
              Complex.exp (-(Real.pi * Complex.I * (x : ℂ))) *
              Complex.exp (-(Real.pi * Complex.I * (x : ℂ))) := by
            congr 1
            · rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
            · rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
        _ = Complex.exp (2 * Real.pi * Complex.I * z) *
              Complex.exp (-(Real.pi * Complex.I * (x : ℂ))) *
              (Complex.exp (Real.pi * Complex.I * (x : ℂ)) -
                Complex.exp (-(Real.pi * Complex.I * (x : ℂ)))) := by ring
    rw [hfac, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    have hnorm1 : Real.exp (-(2 * Real.pi * r)) ≤
        ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre : (2 * (Real.pi : ℂ) * Complex.I * z).re = -(2 * Real.pi * z.im) := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre]
      have hle : |z.im| < r := hz
      nlinarith [(abs_lt.mp hle).2, Real.pi_pos]
    have hnorm2 : ‖Complex.exp (-(Real.pi * Complex.I * (x : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (-(Real.pi * Complex.I * (x : ℂ))).re = 0 := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre, Real.exp_zero]
    have hnorm3 : 2 * distToInt x ≤ ‖Complex.sin (Real.pi * (x : ℂ))‖ := by
      rw [show (Real.pi : ℂ) * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
      exact two_mul_distToInt_le_abs_sin_pi x
    rw [hnorm2, mul_one]
    have hprod : Real.exp (-(2 * Real.pi * r)) * (2 * (2 * distToInt x)) ≤
        ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ * (2 * ‖Complex.sin (Real.pi * (x : ℂ))‖) :=
      mul_le_mul hnorm1 (by linarith) (mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
        (distToInt_nonneg x))) (norm_nonneg _)
    linarith

/-- Pole avoidance for the Maryland potential: if `ω` is `(τ, γ)`-Diophantine, then
`Complex.cos (π * (i · ω)) ≠ 0` for every lattice point `i : Fin d → ℤ`. -/
theorem cos_pi_latticeDot_ne_zero_of_diophantine {d : ℕ} {τ γ : ℝ} {ω : Fin d → ℝ}
    (hω : IsDiophantineFreq τ γ ω) (i : Fin d → ℤ) :
    Complex.cos (Real.pi * (latticeDot i ω : ℂ)) ≠ 0 := by
  intro hcos0
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos0
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2c : (Real.pi : ℂ) * ((2 * latticeDot i ω : ℝ) : ℂ) =
      (Real.pi : ℂ) * (((2 * k + 1 : ℤ) : ℝ) : ℂ) := by
    push_cast; linear_combination 2 * hk
  have h2r : 2 * latticeDot i ω = ((2 * k + 1 : ℤ) : ℝ) :=
    Complex.ofReal_injective (mul_left_cancel₀ hpi h2c)
  by_cases hi : i = 0
  · subst hi
    rw [latticeDot_zero, mul_zero] at h2r
    have h2z : (0 : ℤ) = 2 * k + 1 := by exact_mod_cast h2r
    omega
  · have h2i_ne : (2 : ℤ) • i ≠ 0 := by
      intro h0
      apply hi; ext v
      have hv : ((2 : ℤ) • i) v = (0 : Fin d → ℤ) v := congrFun h0 v
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv
      change i v = 0; omega
    have hdot2 : latticeDot ((2 : ℤ) • i) ω = ((2 * k + 1 : ℤ) : ℝ) := by
      rw [latticeDot_smul, Int.cast_ofNat]; exact h2r
    have hle := hω.2.2 ((2 : ℤ) • i) h2i_ne
    rw [hdot2, distToInt_intCast] at hle
    have hpos : 0 < γ / ‖(2 : ℤ) • i‖ ^ τ :=
      div_pos hω.2.1 (Real.rpow_pos_of_pos
        (lt_of_lt_of_le zero_lt_one (one_le_norm_of_ne_zero h2i_ne)) τ)
    linarith

/-- Consequently, `z ↦ tan (π z)` is analytic at every Diophantine lattice point `i · ω`. -/
theorem analyticAt_tan_pi_latticeDot_of_diophantine {d : ℕ} {τ γ : ℝ} {ω : Fin d → ℝ}
    (hω : IsDiophantineFreq τ γ ω) (i : Fin d → ℤ) :
    AnalyticAt ℂ (fun z ↦ Complex.tan (Real.pi * z)) (latticeDot i ω : ℂ) := by
  have heq : (fun z : ℂ ↦ Complex.tan (Real.pi * z)) =
      fun z ↦ Complex.sin (Real.pi * z) / Complex.cos (Real.pi * z) := by
    ext z; exact Complex.tan_eq_sin_div_cos _
  rw [heq]
  exact (Complex.analyticAt_sin.comp (analyticAt_const.mul analyticAt_id)).div
    (Complex.analyticAt_cos.comp (analyticAt_const.mul analyticAt_id))
    (cos_pi_latticeDot_ne_zero_of_diophantine hω i)

end ConcretePotentials

end Papers.arxiv_2201_07405
