module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Towards the Generalized
   Riemann Hypothesis using only zeros of the Riemann zeta function", arXiv:2205.04576,
   https://arxiv.org/abs/2205.04576, DOI: https://doi.org/10.1007/s40993-023-00426-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Test-Function Cutoffs and Smooth Test-Function Witnesses on $(0, \infty)$

This module sets up the canonical space `𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)` of smooth
compactly supported complex-valued test functions on $\mathbb{R}^+ = (0, \infty)$, defines the
fixed scale cutoff $X_B \ge 10$ satisfying $1 \notin X \cdot \mathrm{tsupport}(B)$ for $X > X_B$,
constructs an explicit smooth nonnegative bump witness `bumpIoi`, and provides smooth test-function
constructors (power twists and rescaled shifts) used throughout the formalization.

## Main declarations

- `Papers.arxiv_2205_04576.cutoffX`, `cutoffX_eq_of_nonempty`, `cutoffX_eq_of_empty`,
  `cutoffX_zero`, `ten_le_cutoffX`, `cutoffX_pos`, `exists_Icc_tsupport_subset`,
  `one_notMem_smul_tsupport_of_cutoffX_lt`, `two_le_of_div_mem_tsupport_of_cutoffX_lt`,
  `apply_div_eq_zero_of_lt_two_of_cutoffX_lt`, `tsupport_comp_div_subset_Ici_two`,
  `hasCompactSupport_comp_div`: fixed cutoff $X_B \ge 10$ and rescaled support APIs.
- `Papers.arxiv_2205_04576.bumpIoi`, `bumpIoi_im_eq_zero`, `bumpIoi_re_nonneg`,
  `bumpIoi_eq_ofReal_re`, `tsupport_bumpIoi_subset`, `integral_bumpIoi_re_pos`,
  `integral_bumpIoi_eq`, `integrableOn_testFunction_Ioi`: explicit nonnegative smooth bump witness
  in $C_c^\infty(\mathbb{R}^+)$ supported in $[2, 4]$ and test-function integrability.
- `Papers.arxiv_2205_04576.testFunctionMulCpow`, `testFunctionMulCpow_apply`,
  `tsupport_testFunctionMulCpow_subset`: multiplying a test function in $C_c^\infty(\mathbb{R}^+)$
  by $u^s$ ($s \in \mathbb{C}$) remains in $C_c^\infty(\mathbb{R}^+)$.

## Source correspondence

- `RH_versus_GRH_v02-uncommented.tex` (`arXiv:2205.04576`),
  Section 1 (`\label{sec:intro}`, lines 172–173): $C_c^\infty(\mathbb{R}^+)$ represented by
  `𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)`.
- `RH_versus_GRH_v02-uncommented.tex` (`arXiv:2205.04576`),
  Section 3 (`\label{sec:integralbounds}`, lines 261–267): `cutoffX` and its support properties.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2205_04576

open MeasureTheory Set
open scoped Distributions ContDiff

/-- Fixed scale cutoff $X_B \ge 10$ associated to a test function $B \in C_c^\infty(\mathbb{R}^+)$,
chosen so that $2 \le X u$ for every $u \in \mathrm{tsupport}(B)$ whenever $X \ge X_B$. -/
noncomputable def cutoffX (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) : ℝ := by
  classical
  exact if (tsupport (B : ℝ → ℂ)).Nonempty then max 10 (2 / sInf (tsupport (B : ℝ → ℂ))) else 10

/-- Value of `cutoffX B` when `B` has nonempty topological support. -/
theorem cutoffX_eq_of_nonempty {B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)}
    (hne : (tsupport (B : ℝ → ℂ)).Nonempty) :
    cutoffX B = max 10 (2 / sInf (tsupport (B : ℝ → ℂ))) := by
  classical
  simp only [cutoffX, hne, ↓reduceIte]

/-- Value of `cutoffX B` when `B` has empty topological support. -/
theorem cutoffX_eq_of_empty {B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)}
    (hempty : ¬ (tsupport (B : ℝ → ℂ)).Nonempty) :
    cutoffX B = 10 := by
  classical
  simp only [cutoffX, hempty, ↓reduceIte]

@[simp, grind =]
theorem cutoffX_zero : cutoffX 0 = 10 :=
  cutoffX_eq_of_empty (by simp)

/-- For every test function $B \in C_c^\infty(\mathbb{R}^+)$, `cutoffX B` is at least $10$. -/
theorem ten_le_cutoffX (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) : 10 ≤ cutoffX B := by
  by_cases hne : (tsupport (B : ℝ → ℂ)).Nonempty
  · rw [cutoffX_eq_of_nonempty hne]
    exact le_max_left 10 _
  · rw [cutoffX_eq_of_empty hne]

/-- For every test function $B \in C_c^\infty(\mathbb{R}^+)$, `cutoffX B` is strictly positive. -/
theorem cutoffX_pos (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) : 0 < cutoffX B :=
  lt_of_lt_of_le (by norm_num) (ten_le_cutoffX B)

/-- The topological support of any test function $B \in C_c^\infty(\mathbb{R}^+)$ is contained in
some compact interval $[a, b]$ with $0 < a < b$. -/
theorem exists_Icc_tsupport_subset (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ tsupport (B : ℝ → ℂ) ⊆ Set.Icc a b := by
  by_cases hne : (tsupport (B : ℝ → ℂ)).Nonempty
  · obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := B.hasCompactSupport.isCompact.exists_isLeast hne
    obtain ⟨b₀, _, hb₀_max⟩ := B.hasCompactSupport.isCompact.exists_isGreatest hne
    have ha₀_pos : 0 < a₀ := B.tsupport_subset ha₀_mem
    have hab₀ : a₀ ≤ b₀ := hb₀_max ha₀_mem
    refine ⟨a₀, b₀ + 1, ha₀_pos, by linarith, fun u hu ↦ ⟨ha₀_min hu, ?_⟩⟩
    linarith [hb₀_max hu]
  · rw [not_nonempty_iff_eq_empty] at hne
    refine ⟨1, 2, by norm_num, by norm_num, ?_⟩
    rw [hne]
    exact empty_subset _

private lemma two_lt_mul_of_mem_tsupport_of_cutoffX_lt
    {B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)} {X w : ℝ}
    (hX : cutoffX B < X) (hw : w ∈ tsupport (B : ℝ → ℂ)) : 2 < X * w := by
  have hne : (tsupport (B : ℝ → ℂ)).Nonempty := ⟨w, hw⟩
  obtain ⟨a₀, ha₀⟩ := B.hasCompactSupport.isCompact.exists_isLeast hne
  have ha₀_pos : 0 < a₀ := B.tsupport_subset ha₀.1
  have hsInf : sInf (tsupport (B : ℝ → ℂ)) = a₀ := ha₀.isGLB.csInf_eq hne
  have hdiv_lt : 2 / a₀ < X := by
    rw [cutoffX_eq_of_nonempty hne, hsInf] at hX
    exact (le_max_right 10 (2 / a₀)).trans_lt hX
  have hX_pos : 0 < X := (cutoffX_pos B).trans hX
  have h2_lt : 2 < X * a₀ := (div_lt_iff₀ ha₀_pos).mp hdiv_lt
  exact h2_lt.trans_le (mul_le_mul_of_nonneg_left (ha₀.2 hw) hX_pos.le)

/-- Whenever $X > X_B$, $1$ does not belong to the rescaled topological support
$X \cdot \mathrm{tsupport}(B) = \{X u : u \in \mathrm{tsupport}(B)\}$. -/
theorem one_notMem_smul_tsupport_of_cutoffX_lt
    {B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)} {X : ℝ} (hX : cutoffX B < X) :
    (1 : ℝ) ∉ (fun u ↦ X * u) '' tsupport (B : ℝ → ℂ) := by
  rintro ⟨w, hw, hXw⟩
  linarith [two_lt_mul_of_mem_tsupport_of_cutoffX_lt hX hw]

/-- Whenever $X > X_B$ and $u / X \in \mathrm{tsupport}(B)$, we have $2 \le u$. -/
theorem two_le_of_div_mem_tsupport_of_cutoffX_lt
    {B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)} {X u : ℝ}
    (hX : cutoffX B < X) (hu : u / X ∈ tsupport (B : ℝ → ℂ)) : 2 ≤ u := by
  have hX_pos : 0 < X := (cutoffX_pos B).trans hX
  have hlt := two_lt_mul_of_mem_tsupport_of_cutoffX_lt hX hu
  rw [mul_div_cancel₀ u hX_pos.ne'] at hlt
  exact hlt.le

/-- Whenever $X > X_B$ and $u < 2$, the rescaled test function $B(u / X)$ vanishes. -/
theorem apply_div_eq_zero_of_lt_two_of_cutoffX_lt
    {B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)} {X u : ℝ}
    (hX : cutoffX B < X) (hu : u < 2) : B (u / X) = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
  linarith [two_le_of_div_mem_tsupport_of_cutoffX_lt hX hmem]

/-- Whenever $X > X_B$, the topological support of $u \mapsto B(u / X)$ is contained in
$[2, \infty)$. -/
theorem tsupport_comp_div_subset_Ici_two
    {B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)} {X : ℝ} (hX : cutoffX B < X) :
    tsupport (fun u : ℝ ↦ B (u / X)) ⊆ Set.Ici 2 := by
  refine closure_minimal ?_ isClosed_Ici
  intro u hu
  rw [Function.mem_support] at hu
  rw [Set.mem_Ici]
  by_contra hlt
  exact hu (apply_div_eq_zero_of_lt_two_of_cutoffX_lt hX (not_le.mp hlt))

/-- For any $B \in C_c^\infty(\mathbb{R}^+)$ and $X > 0$, the rescaled function
$u \mapsto B(u / X)$ has compact support on $\mathbb{R}$. -/
theorem hasCompactSupport_comp_div
    (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) {X : ℝ} (hX : 0 < X) :
    HasCompactSupport (fun u : ℝ ↦ B (u / X)) := by
  obtain ⟨a, b, _, _, hab⟩ := exists_Icc_tsupport_subset B
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := X * a) (b := X * b)) ?_
  intro u hu
  have hmem : u / X ∈ Set.Icc a b := hab (subset_tsupport (B : ℝ → ℂ) hu)
  exact ⟨(le_div_iff₀' hX).mp hmem.1, (div_le_iff₀' hX).mp hmem.2⟩

private noncomputable def bumpIoiReal : ContDiffBump (3 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma tsupport_ofReal_bumpIoiReal :
    tsupport (fun u : ℝ ↦ ((bumpIoiReal u : ℝ) : ℂ)) = Set.Icc 2 4 := by
  have hsupp : Function.support (fun u : ℝ ↦ ((bumpIoiReal u : ℝ) : ℂ)) =
      Function.support (bumpIoiReal : ℝ → ℝ) := by
    ext u
    simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero]
  rw [tsupport, hsupp, ← tsupport, bumpIoiReal.tsupport_eq, Real.closedBall_eq_Icc]
  norm_num [bumpIoiReal]

/-- Explicit smooth real-nonnegative test function witness in $C_c^\infty(\mathbb{R}^+)$ supported
in $[2, 4]$ and equal to $1$ on $[5 / 2, 7 / 2]$. -/
noncomputable def bumpIoi : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ) where
  toFun u := (bumpIoiReal u : ℂ)
  contDiff' := Complex.ofRealCLM.contDiff.comp bumpIoiReal.contDiff
  hasCompactSupport' := by
    rw [HasCompactSupport, tsupport_ofReal_bumpIoiReal]
    exact isCompact_Icc
  tsupport_subset' := by
    rw [tsupport_ofReal_bumpIoiReal]
    intro u hu
    simp only [TopologicalSpace.Opens.coe_mk, Set.mem_Ioi]
    linarith [hu.1]

@[simp, grind =]
theorem bumpIoi_im_eq_zero (u : ℝ) : (bumpIoi u).im = 0 :=
  Complex.ofReal_im _

/-- The real part of `bumpIoi` is everywhere nonnegative. -/
theorem bumpIoi_re_nonneg (u : ℝ) : 0 ≤ (bumpIoi u).re := by
  change 0 ≤ ((bumpIoiReal u : ℂ)).re
  rw [Complex.ofReal_re]
  exact bumpIoiReal.nonneg

/-- `bumpIoi` coincides pointwise with the complex coercion of its real part. -/
theorem bumpIoi_eq_ofReal_re (u : ℝ) : bumpIoi u = ((bumpIoi u).re : ℂ) := by
  change (bumpIoiReal u : ℂ) = (((bumpIoiReal u : ℂ)).re : ℂ)
  rw [Complex.ofReal_re]

/-- On $[5 / 2, 7 / 2]$, the real part of `bumpIoi` equals $1$. -/
theorem bumpIoi_re_eq_one_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (5 / 2 : ℝ) (7 / 2)) :
    (bumpIoi u).re = 1 := by
  change ((bumpIoiReal u : ℂ)).re = 1
  rw [Complex.ofReal_re]
  refine bumpIoiReal.one_of_mem_closedBall ?_
  rw [Real.closedBall_eq_Icc]
  exact ⟨by dsimp [bumpIoiReal]; linarith [hu.1], by dsimp [bumpIoiReal]; linarith [hu.2]⟩

/-- The topological support of `bumpIoi` is contained in $[2, 4]$. -/
theorem tsupport_bumpIoi_subset : tsupport (bumpIoi : ℝ → ℂ) ⊆ Set.Icc 2 4 :=
  tsupport_ofReal_bumpIoiReal.subset

/-- Every test function $B \in C_c^\infty(\mathbb{R}^+)$ is Bochner integrable on $(0, \infty)$
with respect to Lebesgue measure. -/
theorem integrableOn_testFunction_Ioi (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    MeasureTheory.IntegrableOn (B : ℝ → ℂ) (Set.Ioi (0 : ℝ)) :=
  (B.continuous.integrable_of_hasCompactSupport B.hasCompactSupport).integrableOn

/-- The integral of the real part of `bumpIoi` over $(0, \infty)$ is strictly positive. -/
theorem integral_bumpIoi_re_pos : 0 < ∫ u in Set.Ioi (0 : ℝ), (bumpIoi u).re := by
  have hint : IntegrableOn (fun u : ℝ ↦ (bumpIoi u).re) (Set.Ioi (0 : ℝ)) := by
    have hcont : Continuous (fun u : ℝ ↦ (bumpIoi u).re) :=
      Complex.continuous_re.comp bumpIoi.continuous
    have hcs : HasCompactSupport (fun u : ℝ ↦ (bumpIoi u).re) :=
      bumpIoi.hasCompactSupport.comp_left Complex.zero_re
    exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn
  have hsub : Set.Icc (5 / 2 : ℝ) (7 / 2) ⊆ Set.Ioi (0 : ℝ) := fun u hu ↦ by
    simp only [Set.mem_Ioi]; linarith [hu.1]
  have hmono : ∫ u in Set.Icc (5 / 2 : ℝ) (7 / 2), (bumpIoi u).re ≤
      ∫ u in Set.Ioi (0 : ℝ), (bumpIoi u).re :=
    setIntegral_mono_set hint (Filter.Eventually.of_forall bumpIoi_re_nonneg)
      (Filter.Eventually.of_forall hsub)
  have hint_sub : ∫ u in Set.Icc (5 / 2 : ℝ) (7 / 2), (bumpIoi u).re = 1 := by
    rw [setIntegral_congr_fun measurableSet_Icc (fun _ hu ↦ bumpIoi_re_eq_one_of_mem_Icc hu),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Icc]
    norm_num
  linarith

/-- The complex integral of `bumpIoi` over $(0, \infty)$ equals the real integral of its real
part. -/
theorem integral_bumpIoi_eq :
    ∫ u in Set.Ioi (0 : ℝ), (bumpIoi u : ℂ) =
      ((∫ u in Set.Ioi (0 : ℝ), (bumpIoi u).re : ℝ) : ℂ) := by
  calc ∫ u in Set.Ioi (0 : ℝ), (bumpIoi u : ℂ)
      = ∫ u in Set.Ioi (0 : ℝ), (((bumpIoi u).re : ℝ) : ℂ) :=
        integral_congr_ae (Filter.Eventually.of_forall bumpIoi_eq_ofReal_re)
    _ = ((∫ u in Set.Ioi (0 : ℝ), (bumpIoi u).re : ℝ) : ℂ) := integral_ofReal

private lemma contDiff_mul_cpow_of_testFunction
    (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (s : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ B u * (u : ℂ) ^ s) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : 0 < u
  · have hcpow : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (x : ℂ) ^ s) u := by
      have hlog : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ Complex.ofReal (Real.log x)) u :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp u (Real.contDiffAt_log.mpr hu.ne')
      have hexp : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun x : ℝ ↦ Complex.exp (Complex.ofReal (Real.log x) * s)) u :=
        ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).contDiffAt.comp u
          (hlog.mul contDiffAt_const)
      refine hexp.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hu] with x hx
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.ofReal_log hx.le]
    exact B.contDiff.contDiffAt.mul hcpow
  · have hnot : u ∉ tsupport (B : ℝ → ℂ) := fun hmem ↦ hu (B.tsupport_subset hmem)
    have hopen : IsOpen (tsupport (B : ℝ → ℂ))ᶜ := (isClosed_tsupport (B : ℝ → ℂ)).isOpen_compl
    have hev : (fun x : ℝ ↦ B x * (x : ℂ) ^ s) =ᶠ[nhds u] 0 := by
      filter_upwards [hopen.mem_nhds hnot] with x hx
      simp [image_eq_zero_of_notMem_tsupport hx]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Multiplying a test function $B \in C_c^\infty(\mathbb{R}^+)$ by $u^s$ ($s \in \mathbb{C}$)
yields a smooth compactly supported test function in $C_c^\infty(\mathbb{R}^+)$. -/
noncomputable def testFunctionMulCpow
    (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (s : ℂ) :
    𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ) where
  toFun u := B u * (u : ℂ) ^ s
  contDiff' := contDiff_mul_cpow_of_testFunction B s
  hasCompactSupport' := B.hasCompactSupport.mul_right
  tsupport_subset' :=
    (tsupport_mul_subset_left (f := (B : ℝ → ℂ)) (g := fun u : ℝ ↦ (u : ℂ) ^ s)).trans
      B.tsupport_subset

@[simp, grind =]
theorem testFunctionMulCpow_apply (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (s : ℂ) (u : ℝ) :
    testFunctionMulCpow B s u = B u * (u : ℂ) ^ s := by
  rfl

/-- The topological support of `testFunctionMulCpow B s` is contained in that of `B`. -/
theorem tsupport_testFunctionMulCpow_subset
    (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (s : ℂ) :
    tsupport (testFunctionMulCpow B s : ℝ → ℂ) ⊆ tsupport (B : ℝ → ℂ) :=
  tsupport_mul_subset_left

end Papers.arxiv_2205_04576
