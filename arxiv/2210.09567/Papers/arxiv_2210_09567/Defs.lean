module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liudmyla Kryvonos, "Almost optimal
   polynomial approximation on convex sets in $\mathbb{C}$", arXiv:2210.09567 (v1),
   https://arxiv.org/abs/2210.09567. Original paper copyright (c) 2022 Liudmyla Kryvonos,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated
   and formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import PaperLib.Analysis.Complex.RationalMinimax.Defs
public import PaperLib.Analysis.CrouzeixPalencia.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Data.EReal.Basic

import PaperLib.Analysis.Complex.Mergelyan
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Function Spaces and Near-Best Polynomial / Harmonic / Rational Approximants

Foundational function spaces ($A(K)$ and $H(K)$), boundary maximum principles, best uniform
harmonic polynomial approximation error functionals, near-best polynomial and harmonic
polynomial sequence predicates, and bounded-degree rational approximant predicates for
`arXiv:2210.09567v1`, built on canonical `PaperLib` uniform norms (`Complex.supNormOn`,
`Complex.uniformNormOn`) and minimax polynomial error (`Complex.polyBestError`).

## Main declarations

* `Papers.«arxiv-2210.09567».ereal_limsup_eq_zero_iff_tendsto_zero`,
  `Papers.«arxiv-2210.09567».ereal_limsup_mul_exp_eq_zero_of_eventually_le`.
* `Papers.«arxiv-2210.09567».MemDiskAlgebraOn`,
  `Papers.«arxiv-2210.09567».supNormOn_eq_frontier_of_memDiskAlgebraOn`,
  `Papers.«arxiv-2210.09567».MemHarmonicSpaceOn`,
  `Papers.«arxiv-2210.09567».uniformNormOn_eq_frontier_of_memHarmonicSpaceOn`.
* `Papers.«arxiv-2210.09567».exists_bestPolyApprox`,
  `Papers.«arxiv-2210.09567».tendsto_bestPolyApproxError_zero`,
  `Papers.«arxiv-2210.09567».IsHarmonicPolyOfDeg`,
  `Papers.«arxiv-2210.09567».bestHarmonicPolyApproxError`,
  `Papers.«arxiv-2210.09567».exists_bestHarmonicPolyApprox`,
  `Papers.«arxiv-2210.09567».IsNearBestPolySeq`,
  `Papers.«arxiv-2210.09567».IsNearBestHarmonicPolySeq`.
* `Papers.«arxiv-2210.09567».IsRationalOfDegOn`.

## Source correspondence

In `main.tex` (`arXiv:2210.09567v1`):
* Section 1, lines 55--68 (`\label{best}`): `Complex.supNormOn`, `MemDiskAlgebraOn`,
  `Complex.polyBestError`, `exists_bestPolyApprox`, `tendsto_bestPolyApproxError_zero`,
  `IsNearBestPolySeq`, `ereal_limsup_eq_zero_iff_tendsto_zero`.
* Section 1, lines 107--118 (`\label{polygon}`) and Section 5, lines 457--472:
  `IsRationalOfDegOn`.
* Section 3, lines 314--323 (`\label{th2}`): `Complex.uniformNormOn`, `MemHarmonicSpaceOn`,
  `uniformNormOn_eq_frontier_of_memHarmonicSpaceOn`, `IsHarmonicPolyOfDeg`,
  `bestHarmonicPolyApproxError`, `exists_bestHarmonicPolyApprox`,
  `IsNearBestHarmonicPolySeq`.
-/

public section

namespace Papers.arxiv_2210_09567

open Bornology Complex Filter InnerProductSpace Metric Polynomial Set Topology
open scoped Pointwise Real

/-! ### 1. Extended-Real Upper Limits -/

/-- For an eventually nonnegative sequence $a : \mathbb{N} \to \mathbb{R}$, its upper limit in
$\overline{\mathbb{R}}$ vanishes if and only if $a_n \to 0$ in $\mathbb{R}$. -/
theorem ereal_limsup_eq_zero_iff_tendsto_zero {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 ≤ a n) :
    limsup (fun n : ℕ ↦ ((a n : ℝ) : EReal)) atTop = 0 ↔ Tendsto a atTop (𝓝 0) := by
  refine ⟨fun hlim ↦ EReal.tendsto_coe.mp ?_, fun ht ↦ ?_⟩
  · have h0_le : (0 : EReal) ≤ liminf (fun n : ℕ ↦ ((a n : ℝ) : EReal)) atTop :=
      le_liminf_of_le (by isBoundedDefault) (ha.mono fun _ hn ↦ EReal.coe_nonneg.mpr hn)
    simpa using tendsto_of_le_liminf_of_limsup_le h0_le hlim.le
  · exact (by simpa using EReal.tendsto_coe.mpr ht :
      Tendsto (fun n : ℕ ↦ ((a n : ℝ) : EReal)) atTop (𝓝 0)).limsup_eq

/-- Sufficient exponential-decay criterion for `limsup (a n * exp (c * n) : EReal) = 0`. -/
theorem ereal_limsup_mul_exp_eq_zero_of_eventually_le {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 ≤ a n)
    {C c₀ c : ℝ} (hc : c < c₀) (hle : ∀ᶠ n in atTop, a n ≤ C * Real.exp (-c₀ * n)) :
    limsup (fun n : ℕ ↦ ((a n * Real.exp (c * n) : ℝ) : EReal)) atTop = 0 := by
  rw [ereal_limsup_eq_zero_iff_tendsto_zero
    (ha.mono fun n hn ↦ mul_nonneg hn (Real.exp_pos _).le)]
  have htend : Tendsto (fun n : ℕ ↦ C * Real.exp (-(c₀ - c) * n)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-(c₀ - c) * (n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)))
    simpa using hexp.const_mul C
  refine squeeze_zero' (ha.mono fun n hn ↦ mul_nonneg hn (Real.exp_pos _).le)
    (hle.mono fun n hn ↦ ?_) htend
  calc a n * Real.exp (c * n)
      ≤ C * Real.exp (-c₀ * n) * Real.exp (c * n) :=
        mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
    _ = C * Real.exp (-(c₀ - c) * n) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-! ### 2. Boundary-Continuous Holomorphic and Harmonic Spaces ($A(K)$ and $H(K)$) -/

section DiskAlgebraAndHarmonic
/-- Membership in $A(K)$: functions continuous on $K$ and holomorphic on $\mathrm{int}(K)$. -/
def MemDiskAlgebraOn (K : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ContinuousOn f K ∧ DifferentiableOn ℂ f (interior K)

/-- Definitional formula for `MemDiskAlgebraOn`. -/
theorem memDiskAlgebraOn_def (K : Set ℂ) (f : ℂ → ℂ) :
    MemDiskAlgebraOn K f = (ContinuousOn f K ∧ DifferentiableOn ℂ f (interior K)) := by rfl

@[simp, grind =] theorem memDiskAlgebraOn_iff {K : Set ℂ} {f : ℂ → ℂ} :
    MemDiskAlgebraOn K f ↔ ContinuousOn f K ∧ DifferentiableOn ℂ f (interior K) := by rfl

/-- Every function in $A(K)$ is continuous on $K$. -/
theorem MemDiskAlgebraOn.continuousOn {K : Set ℂ} {f : ℂ → ℂ} (hf : MemDiskAlgebraOn K f) :
    ContinuousOn f K := hf.1

/-- Every function in $A(K)$ is complex differentiable on $\mathrm{int}(K)$. -/
theorem MemDiskAlgebraOn.differentiableOn {K : Set ℂ} {f : ℂ → ℂ} (hf : MemDiskAlgebraOn K f) :
    DifferentiableOn ℂ f (interior K) := hf.2

/-- Analyticity characterization of `MemDiskAlgebraOn`. -/
theorem memDiskAlgebraOn_iff_analyticOnNhd {K : Set ℂ} {f : ℂ → ℂ} :
    MemDiskAlgebraOn K f ↔ ContinuousOn f K ∧ AnalyticOnNhd ℂ f (interior K) := by
  rw [memDiskAlgebraOn_iff, analyticOnNhd_iff_differentiableOn isOpen_interior]

/-- Restriction monotonicity of `MemDiskAlgebraOn`. -/
theorem MemDiskAlgebraOn.mono {K₁ K₂ : Set ℂ} {f : ℂ → ℂ} (hf : MemDiskAlgebraOn K₂ f)
    (hsub : K₁ ⊆ K₂) : MemDiskAlgebraOn K₁ f := ⟨hf.1.mono hsub, hf.2.mono (interior_mono hsub)⟩

/-- Every constant function belongs to $A(K)$. -/
theorem memDiskAlgebraOn_const (K : Set ℂ) (c : ℂ) : MemDiskAlgebraOn K (fun _ ↦ c) :=
  ⟨continuousOn_const, differentiableOn_const c⟩

/-- Closure of $A(K)$ under addition. -/
theorem MemDiskAlgebraOn.add {K : Set ℂ} {f g : ℂ → ℂ} (hf : MemDiskAlgebraOn K f)
    (hg : MemDiskAlgebraOn K g) : MemDiskAlgebraOn K (fun z ↦ f z + g z) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

/-- Closure of $A(K)$ under subtraction. -/
theorem MemDiskAlgebraOn.sub {K : Set ℂ} {f g : ℂ → ℂ} (hf : MemDiskAlgebraOn K f)
    (hg : MemDiskAlgebraOn K g) : MemDiskAlgebraOn K (fun z ↦ f z - g z) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

/-- Closure of $A(K)$ under negation. -/
theorem MemDiskAlgebraOn.neg {K : Set ℂ} {f : ℂ → ℂ} (hf : MemDiskAlgebraOn K f) :
    MemDiskAlgebraOn K (fun z ↦ -f z) := ⟨hf.1.neg, hf.2.neg⟩

/-- Closure of $A(K)$ under multiplication. -/
theorem MemDiskAlgebraOn.mul {K : Set ℂ} {f g : ℂ → ℂ} (hf : MemDiskAlgebraOn K f)
    (hg : MemDiskAlgebraOn K g) : MemDiskAlgebraOn K (fun z ↦ f z * g z) :=
  ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩

/-- Closure of $A(K)$ under scalar multiplication. -/
theorem MemDiskAlgebraOn.const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {K : Set ℂ}
    {f : ℂ → ℂ} (hf : MemDiskAlgebraOn K f) (c : 𝕜) : MemDiskAlgebraOn K (fun z ↦ c • f z) :=
  (funext fun z ↦ Algebra.smul_def c (f z)) ▸ (memDiskAlgebraOn_const K (algebraMap 𝕜 ℂ c)).mul hf

/-- Every complex polynomial function $z \mapsto P(z)$ belongs to $A(K)$. -/
theorem memDiskAlgebraOn_eval_polynomial (K : Set ℂ) (P : ℂ[X]) :
    MemDiskAlgebraOn K (fun z ↦ P.eval z) := ⟨P.continuousOn, P.differentiableOn⟩

/-- **Maximum modulus principle on $A(K)$**: $\|f\|_K = \|f\|_{\partial K}$ for compact $K$. -/
theorem supNormOn_eq_frontier_of_memDiskAlgebraOn {K : Set ℂ} (hK : IsCompact K)
    {f : ℂ → ℂ} (hf : MemDiskAlgebraOn K f) :
    Complex.supNormOn K f = Complex.supNormOn (frontier K) f := by
  have hfr_sub : frontier K ⊆ K := by rw [frontier, hK.isClosed.closure_eq]; exact Set.sdiff_subset
  have hK_fr : IsCompact (frontier K) := hK.of_isClosed_subset isClosed_frontier hfr_sub
  refine le_antisymm ?_ (Complex.supNormOn_mono_of_isCompact hfr_sub hK hf.1)
  refine Complex.supNormOn_le (fun z hz ↦ ?_) (Complex.supNormOn_nonneg (frontier K) f)
  by_cases hzi : z ∈ interior K
  · have hd : DiffContOnCl ℂ f (interior K) :=
      ⟨hf.2, hf.1.mono (closure_minimal interior_subset hK.isClosed)⟩
    exact norm_le_of_forall_mem_frontier_norm_le (hK.isBounded.subset interior_subset) hd
      (fun _ hw ↦ Complex.norm_le_supNormOn hK_fr (hf.1.mono hfr_sub)
        (frontier_interior_subset hw)) (subset_closure hzi)
  · exact Complex.norm_le_supNormOn hK_fr (hf.1.mono hfr_sub)
      ⟨hK.isClosed.closure_eq.symm ▸ hz, hzi⟩

/-- Membership in $H(K)$: real-valued functions continuous on $K$ and harmonic on
$\mathrm{int}(K)$. -/
def MemHarmonicSpaceOn (K : Set ℂ) (u : ℂ → ℝ) : Prop :=
  ContinuousOn u K ∧ HarmonicOnNhd u (interior K)

/-- Definitional formula for `MemHarmonicSpaceOn`. -/
theorem memHarmonicSpaceOn_def (K : Set ℂ) (u : ℂ → ℝ) :
    MemHarmonicSpaceOn K u = (ContinuousOn u K ∧ HarmonicOnNhd u (interior K)) := by rfl

@[simp, grind =] theorem memHarmonicSpaceOn_iff {K : Set ℂ} {u : ℂ → ℝ} :
    MemHarmonicSpaceOn K u ↔ ContinuousOn u K ∧ HarmonicOnNhd u (interior K) := by rfl

/-- Every function in $H(K)$ is continuous on $K$. -/
theorem MemHarmonicSpaceOn.continuousOn {K : Set ℂ} {u : ℂ → ℝ} (hu : MemHarmonicSpaceOn K u) :
    ContinuousOn u K := hu.1

/-- Every function in $H(K)$ is harmonic on $\mathrm{int}(K)$. -/
theorem MemHarmonicSpaceOn.harmonicOnNhd {K : Set ℂ} {u : ℂ → ℝ} (hu : MemHarmonicSpaceOn K u) :
    HarmonicOnNhd u (interior K) := hu.2

/-- Restriction monotonicity of `MemHarmonicSpaceOn`. -/
theorem MemHarmonicSpaceOn.mono {K₁ K₂ : Set ℂ} {u : ℂ → ℝ} (hu : MemHarmonicSpaceOn K₂ u)
    (hsub : K₁ ⊆ K₂) : MemHarmonicSpaceOn K₁ u := ⟨hu.1.mono hsub, hu.2.mono (interior_mono hsub)⟩

/-- Every real constant function belongs to $H(K)$. -/
theorem memHarmonicSpaceOn_const (K : Set ℂ) (c : ℝ) : MemHarmonicSpaceOn K (fun _ ↦ c) :=
  ⟨continuousOn_const, harmonicOnNhd_const c⟩

/-- Closure of $H(K)$ under addition. -/
theorem MemHarmonicSpaceOn.add {K : Set ℂ} {u v : ℂ → ℝ} (hu : MemHarmonicSpaceOn K u)
    (hv : MemHarmonicSpaceOn K v) : MemHarmonicSpaceOn K (fun z ↦ u z + v z) :=
  ⟨hu.1.add hv.1, hu.2.add hv.2⟩

/-- Closure of $H(K)$ under subtraction. -/
theorem MemHarmonicSpaceOn.sub {K : Set ℂ} {u v : ℂ → ℝ} (hu : MemHarmonicSpaceOn K u)
    (hv : MemHarmonicSpaceOn K v) : MemHarmonicSpaceOn K (fun z ↦ u z - v z) :=
  ⟨hu.1.sub hv.1, hu.2.sub hv.2⟩

/-- Closure of $H(K)$ under negation. -/
theorem MemHarmonicSpaceOn.neg {K : Set ℂ} {u : ℂ → ℝ} (hu : MemHarmonicSpaceOn K u) :
    MemHarmonicSpaceOn K (fun z ↦ -u z) := ⟨hu.1.neg, hu.2.neg⟩

/-- Closure of $H(K)$ under real scalar multiplication. -/
theorem MemHarmonicSpaceOn.const_smul {K : Set ℂ} {u : ℂ → ℝ} (hu : MemHarmonicSpaceOn K u)
    (c : ℝ) : MemHarmonicSpaceOn K (fun z ↦ c • u z) := ⟨hu.1.const_smul c, hu.2.const_smul⟩

/-- The real part of any $f \in A(K)$ belongs to $H(K)$. -/
theorem MemDiskAlgebraOn.re_memHarmonicSpaceOn {K : Set ℂ} {f : ℂ → ℂ} (hf : MemDiskAlgebraOn K f) :
    MemHarmonicSpaceOn K (fun z ↦ (f z).re) :=
  let ⟨hfc, hfa⟩ := memDiskAlgebraOn_iff_analyticOnNhd.mp hf
  ⟨Complex.continuous_re.comp_continuousOn hfc, fun z hz ↦ (hfa z hz).harmonicAt_re⟩

/-- For every $P \in \mathbb{C}[X]$, $z \mapsto \mathrm{Re}(P(z))$ belongs to $H(K)$. -/
theorem memHarmonicSpaceOn_re_eval_polynomial (K : Set ℂ) (P : ℂ[X]) :
    MemHarmonicSpaceOn K (fun z ↦ (P.eval z).re) :=
  (memDiskAlgebraOn_eval_polynomial K P).re_memHarmonicSpaceOn

private lemma le_of_forall_mem_frontier_le_of_memHarmonicSpaceOn {K : Set ℂ} (hK : IsCompact K)
    {v : ℂ → ℝ} (hv : MemHarmonicSpaceOn K v) {C : ℝ} (hC : ∀ ζ ∈ frontier K, v ζ ≤ C)
    {z₀ : ℂ} (hz₀ : z₀ ∈ K) : v z₀ ≤ C := by
  by_cases hz₀i : z₀ ∈ interior K
  · set S : Set ℂ := closure (interior K)
    have hSK : S ⊆ K := closure_minimal interior_subset hK.isClosed
    obtain ⟨w, hwS, hw_max⟩ := (hK.of_isClosed_subset isClosed_closure hSK).exists_isMaxOn
      ⟨z₀, subset_closure hz₀i⟩ (hv.1.mono hSK)
    rcases (by simpa [S, closure_eq_interior_union_frontier, interior_interior] using hwS :
        w ∈ interior K ∨ w ∈ frontier (interior K)) with hwi | hw_fr
    · have hne_univ : interior K ≠ univ := fun huniv ↦
        NormedSpace.unbounded_univ ℝ ℂ (huniv ▸ hK.isBounded.subset interior_subset)
      obtain ⟨ζ, hζ_fr, hdist⟩ := exists_mem_frontier_infDist_compl_eq_dist hwi hne_univ
      set R : ℝ := dist w ζ; have hball_sub : ball w R ⊆ interior K := by
        simpa [R, ← hdist] using ball_infDist_compl_subset (s := interior K) (x := w)
      have hR_pos : 0 < R := dist_pos.mpr fun hwζ ↦
        hζ_fr.2 (hwζ ▸ by simpa [interior_interior] using hwi)
      obtain ⟨F, hFa, hFre⟩ := (hv.2.mono hball_sub).exists_analyticOnNhd_ball_re_eq
      have hFw : (F w).re = v w := hFre (mem_ball_self hR_pos)
      let G : ℂ → ℂ := fun x ↦ Complex.exp (F x)
      have hGd : DifferentiableOn ℂ G (ball w R) := fun x hx ↦
        ((hFa x hx).differentiableAt.cexp).differentiableWithinAt
      have hG_max : IsMaxOn (norm ∘ G) (ball w R) w := fun x hx ↦ by
        have hFx : (F x).re = v x := hFre hx; change ‖G x‖ ≤ ‖G w‖
        simp only [G, Complex.norm_exp, hFx, hFw]
        exact Real.exp_le_exp.mpr (hw_max (subset_closure (hball_sub hx))).out
      have hG_eq := norm_eqOn_of_isPreconnected_of_isMaxOn (convex_ball w R).isPreconnected
        isOpen_ball hGd (mem_ball_self hR_pos) hG_max
      have hv_ball : EqOn v (Function.const ℂ (v w)) (ball w R) := fun x hx ↦ by
        have hFx : (F x).re = v x := hFre hx; have h : Real.exp (F x).re = Real.exp (F w).re := by
          simpa [Function.comp_apply, Function.const_apply, G, Complex.norm_exp] using hG_eq hx
        rw [hFx, hFw] at h; exact Real.exp_injective h
      have hv_cl : EqOn v (Function.const ℂ (v w)) (closedBall w R) := by
        rw [← closure_ball w hR_pos.ne']
        exact hv_ball.of_subset_closure ((hv.1.mono hSK).mono (closure_mono hball_sub))
          continuousOn_const subset_closure Subset.rfl
      have hvζ : v ζ = v w := hv_cl (by simp [mem_closedBall, dist_comm, R])
      exact (hw_max (subset_closure hz₀i)).out.trans (hvζ.symm.trans_le
        (hC ζ (frontier_interior_subset hζ_fr)))
    · exact (hw_max (subset_closure hz₀i)).out.trans (hC w (frontier_interior_subset hw_fr))
  · exact hC z₀ ⟨hK.isClosed.closure_eq.symm ▸ hz₀, hz₀i⟩

/-- **Harmonic maximum principle on $H(K)$**: $\|u\|_K = \|u\|_{\partial K}$ for compact $K$. -/
theorem uniformNormOn_eq_frontier_of_memHarmonicSpaceOn {K : Set ℂ} (hK : IsCompact K)
    {u : ℂ → ℝ} (hu : MemHarmonicSpaceOn K u) :
    Complex.uniformNormOn u K = Complex.uniformNormOn u (frontier K) := by
  have hfr_sub : frontier K ⊆ K := by rw [frontier, hK.isClosed.closure_eq]; exact Set.sdiff_subset
  have hK_fr : IsCompact (frontier K) := hK.of_isClosed_subset isClosed_frontier hfr_sub
  refine le_antisymm ?_
    (Complex.uniformNormOn_mono hfr_sub (hK.image_of_continuousOn hu.1.norm).bddAbove)
  set M : ℝ := Complex.uniformNormOn u (frontier K)
  refine Complex.uniformNormOn_le_of_forall_le
    (Complex.uniformNormOn_nonneg u (frontier K)) fun z hz ↦ ?_
  rw [Real.norm_eq_abs, abs_le]; refine ⟨?_, ?_⟩
  · have hneg : ∀ ζ ∈ frontier K, (-u) ζ ≤ M := fun ζ hζ ↦ (neg_le_abs (u ζ)).trans
      (Real.norm_eq_abs (u ζ) ▸
        Complex.norm_le_uniformNormOn_of_isCompact hK_fr (hu.1.mono hfr_sub) hζ)
    linarith [le_of_forall_mem_frontier_le_of_memHarmonicSpaceOn hK hu.neg hneg hz]
  · have hpos : ∀ ζ ∈ frontier K, u ζ ≤ M := fun ζ hζ ↦ (le_abs_self (u ζ)).trans
      (Real.norm_eq_abs (u ζ) ▸
        Complex.norm_le_uniformNormOn_of_isCompact hK_fr (hu.1.mono hfr_sub) hζ)
    exact le_of_forall_mem_frontier_le_of_memHarmonicSpaceOn hK hu hpos hz
end DiskAlgebraAndHarmonic

/-! ### 3. Best Uniform Approximation and Near-Best Polynomial / Harmonic Sequences -/

section BestApproximation
private lemma continuousMap_norm_eq_uniformNormOn {E : Type*} [NormedAddCommGroup E] {K : Set ℂ}
    (hK : IsCompact K) {d : ℂ → E} (hd : ContinuousOn d K) :
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    ‖(⟨fun z : K ↦ d z.1, hd.comp_continuous continuous_subtype_val Subtype.prop⟩ : C(K, E))‖ =
      Complex.uniformNormOn d K := by
  intro _
  set φ : C(K, E) := ⟨fun z : K ↦ d z.1, hd.comp_continuous continuous_subtype_val Subtype.prop⟩
  exact le_antisymm ((ContinuousMap.norm_le φ (Complex.uniformNormOn_nonneg d K)).mpr fun z ↦
    Complex.norm_le_uniformNormOn_of_isCompact hK hd z.2)
    (Complex.uniformNormOn_le_of_forall_le (norm_nonneg φ) fun z hz ↦
      ContinuousMap.norm_coe_le_norm φ ⟨z, hz⟩)

private lemma exists_mem_submodule_norm_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : Submodule ℝ V) [FiniteDimensional ℝ F] (f₀ : V) :
    ∃ g ∈ F, ∀ h ∈ F, ‖f₀ - g‖ ≤ ‖f₀ - h‖ := by
  let B : Set F := closedBall (0 : F) (2 * ‖f₀‖)
  have hB0 : (0 : F) ∈ B := mem_closedBall_self (by positivity)
  obtain ⟨y₀, -, hy₀_min⟩ := (isCompact_closedBall (0 : F) (2 * ‖f₀‖)).exists_isMinOn ⟨0, hB0⟩
    (continuous_const.sub continuous_subtype_val).norm.continuousOn
  refine ⟨y₀.1, y₀.2, fun h hh ↦ ?_⟩
  by_cases hhB : (⟨h, hh⟩ : F) ∈ B
  · exact (hy₀_min hhB).out
  · have hgt : 2 * ‖f₀‖ < ‖h‖ := by simpa [B, mem_closedBall_zero_iff] using hhB
    have h0_le : ‖f₀ - y₀.1‖ ≤ ‖f₀‖ := by simpa using (hy₀_min hB0).out
    have htri : ‖h‖ ≤ ‖f₀‖ + ‖f₀ - h‖ := (by abel_nf : ‖h‖ = ‖f₀ - (f₀ - h)‖) ▸ norm_sub_le _ _
    linarith

private lemma finiteDimensional_real_degreeLE (n : ℕ) :
    FiniteDimensional ℝ (Polynomial.degreeLE ℂ n) := by
  classical
  have : FiniteDimensional ℂ (Polynomial.degreeLE ℂ n) :=
    .of_fg ⟨_, Polynomial.degreeLE_eq_span_X_pow.symm⟩
  exact Module.Finite.trans ℂ (Polynomial.degreeLE ℂ n)

/-- **Existence of a polynomial of best uniform approximation** on compact $K \subseteq
\mathbb{C}$. -/
theorem exists_bestPolyApprox {K : Set ℂ} (hK : IsCompact K) {f : ℂ → ℂ} (hf : ContinuousOn f K)
    (n : ℕ) : ∃ P : ℂ[X], P.natDegree ≤ n ∧
      Complex.supNormOn K (fun z ↦ f z - P.eval z) = Complex.polyBestError K n f := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have := finiteDimensional_real_degreeLE n; let evalLM : Polynomial.degreeLE ℂ n →ₗ[ℝ] C(K, ℂ) :=
    { toFun := fun P ↦ ⟨fun z : K ↦ P.1.eval z.1, P.1.continuous.comp continuous_subtype_val⟩
      map_add' := fun P Q ↦ by ext z; simp
      map_smul' := fun r P ↦ by ext z; simp [Algebra.smul_def] }
  let f₀ : C(K, ℂ) := ⟨fun z : K ↦ f z.1, hf.comp_continuous continuous_subtype_val Subtype.prop⟩
  obtain ⟨_, ⟨⟨P, hP_mem⟩, rfl⟩, hmin⟩ :=
    exists_mem_submodule_norm_sub_le (LinearMap.range evalLM) f₀
  have hP_deg : P.natDegree ≤ n :=
    Polynomial.natDegree_le_iff_degree_le.mpr (Polynomial.mem_degreeLE.mp hP_mem)
  refine ⟨P, hP_deg, le_antisymm (le_csInf ⟨_, P, hP_deg, rfl⟩ ?_)
    (Complex.polyBestError_le_of_poly P hP_deg)⟩
  rintro _ ⟨Q, hQ_deg, rfl⟩
  have hQ_mem : Q ∈ Polynomial.degreeLE ℂ n :=
    Polynomial.mem_degreeLE.mpr (Polynomial.natDegree_le_iff_degree_le.mp hQ_deg)
  exact (continuousMap_norm_eq_uniformNormOn hK (hf.sub P.continuousOn)).symm.trans_le
    ((hmin (evalLM ⟨Q, hQ_mem⟩) ⟨⟨Q, hQ_mem⟩, rfl⟩).trans_eq
      (continuousMap_norm_eq_uniformNormOn hK (hf.sub Q.continuousOn)))

/-- **Mergelyan convergence of $E_n(f, K)$** for compact $K$ with connected complement. -/
theorem tendsto_bestPolyApproxError_zero {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected Kᶜ)
    {f : ℂ → ℂ} (hf : MemDiskAlgebraOn K f) :
    Tendsto (fun n ↦ Complex.polyBestError K n f) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨P, hP⟩ := mergelyan_polynomial_approx_of_isConnected_compl hK hKc hf.1 hf.2 (half_pos hε)
  refine ⟨P.natDegree, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Complex.polyBestError_nonneg K n f)]
  exact (Complex.polyBestError_le_of_poly P hn).trans_lt
    ((Complex.supNormOn_le (fun z hz ↦ (hP z hz).le) (half_pos hε).le).trans_lt
      (half_lt_self hε))

/-- Harmonic polynomials $h(z) = \mathrm{Re}(P(z))$ of degree $\deg P \le n$. -/
def IsHarmonicPolyOfDeg (n : ℕ) (h : ℂ → ℝ) : Prop :=
  ∃ P : ℂ[X], P.natDegree ≤ n ∧ ∀ z : ℂ, h z = (P.eval z).re

/-- Definitional formula for `IsHarmonicPolyOfDeg`. -/
theorem isHarmonicPolyOfDeg_def (n : ℕ) (h : ℂ → ℝ) :
    IsHarmonicPolyOfDeg n h = (∃ P : ℂ[X], P.natDegree ≤ n ∧ ∀ z : ℂ, h z = (P.eval z).re) := by rfl

@[simp, grind =] theorem isHarmonicPolyOfDeg_iff {n : ℕ} {h : ℂ → ℝ} :
    IsHarmonicPolyOfDeg n h ↔ ∃ P : ℂ[X], P.natDegree ≤ n ∧ ∀ z : ℂ, h z = (P.eval z).re := by rfl

/-- The zero function is a harmonic polynomial of degree at most $n$. -/
theorem isHarmonicPolyOfDeg_zero (n : ℕ) : IsHarmonicPolyOfDeg n (fun _ ↦ 0) :=
  ⟨0, Nat.zero_le n, fun _ ↦ by simp⟩

/-- Every constant function is a harmonic polynomial of degree at most $n$. -/
theorem isHarmonicPolyOfDeg_const (n : ℕ) (c : ℝ) : IsHarmonicPolyOfDeg n (fun _ ↦ c) :=
  ⟨Polynomial.C (c : ℂ), by simp, fun _ ↦ by simp⟩

/-- Degree monotonicity of `IsHarmonicPolyOfDeg`. -/
theorem IsHarmonicPolyOfDeg.mono {m n : ℕ} {h : ℂ → ℝ} (hmn : m ≤ n)
    (hh : IsHarmonicPolyOfDeg m h) : IsHarmonicPolyOfDeg n h :=
  let ⟨P, hP, heq⟩ := hh; ⟨P, hP.trans hmn, heq⟩

/-- Closure of `IsHarmonicPolyOfDeg` under addition. -/
theorem IsHarmonicPolyOfDeg.add {n : ℕ} {h₁ h₂ : ℂ → ℝ} (hh₁ : IsHarmonicPolyOfDeg n h₁)
    (hh₂ : IsHarmonicPolyOfDeg n h₂) : IsHarmonicPolyOfDeg n (fun z ↦ h₁ z + h₂ z) := by
  obtain ⟨P₁, hP₁, heq₁⟩ := hh₁; obtain ⟨P₂, hP₂, heq₂⟩ := hh₂
  exact ⟨P₁ + P₂, (Polynomial.natDegree_add_le P₁ P₂).trans (max_le hP₁ hP₂),
    fun z ↦ by simp [heq₁ z, heq₂ z]⟩

/-- Closure of `IsHarmonicPolyOfDeg` under subtraction. -/
theorem IsHarmonicPolyOfDeg.sub {n : ℕ} {h₁ h₂ : ℂ → ℝ} (hh₁ : IsHarmonicPolyOfDeg n h₁)
    (hh₂ : IsHarmonicPolyOfDeg n h₂) : IsHarmonicPolyOfDeg n (fun z ↦ h₁ z - h₂ z) := by
  obtain ⟨P₁, hP₁, heq₁⟩ := hh₁; obtain ⟨P₂, hP₂, heq₂⟩ := hh₂
  exact ⟨P₁ - P₂, (Polynomial.natDegree_sub_le P₁ P₂).trans (max_le hP₁ hP₂),
    fun z ↦ by simp [heq₁ z, heq₂ z]⟩

/-- Closure of `IsHarmonicPolyOfDeg` under negation. -/
theorem IsHarmonicPolyOfDeg.neg {n : ℕ} {h : ℂ → ℝ} (hh : IsHarmonicPolyOfDeg n h) :
    IsHarmonicPolyOfDeg n (fun z ↦ -h z) := by
  obtain ⟨P, hP, heq⟩ := hh; exact ⟨-P, by simpa using hP, fun z ↦ by simp [heq z]⟩

/-- Closure of `IsHarmonicPolyOfDeg` under real scalar multiplication. -/
theorem IsHarmonicPolyOfDeg.const_smul {n : ℕ} {h : ℂ → ℝ} (hh : IsHarmonicPolyOfDeg n h) (c : ℝ) :
    IsHarmonicPolyOfDeg n (fun z ↦ c • h z) := by
  obtain ⟨P, hP, heq⟩ := hh
  exact ⟨Polynomial.C (c : ℂ) * P, (Polynomial.natDegree_C_mul_le (c : ℂ) P).trans hP,
    fun z ↦ by simp [heq z]⟩

/-- Every harmonic polynomial belongs to $H(K)$. -/
theorem memHarmonicSpaceOn_of_isHarmonicPolyOfDeg {n : ℕ} {h : ℂ → ℝ}
    (hh : IsHarmonicPolyOfDeg n h) (K : Set ℂ) : MemHarmonicSpaceOn K h := by
  obtain ⟨P, -, heq⟩ := hh; exact funext heq ▸ memHarmonicSpaceOn_re_eval_polynomial K P

/-- Best uniform harmonic polynomial approximation error on $K$. -/
noncomputable def bestHarmonicPolyApproxError (n : ℕ) (K : Set ℂ) (u : ℂ → ℝ) : ℝ :=
  sInf ((fun h : ℂ → ℝ ↦ Complex.uniformNormOn (fun z ↦ u z - h z) K) ''
    {h | IsHarmonicPolyOfDeg n h})

/-- Definitional formula for `bestHarmonicPolyApproxError`. -/
theorem bestHarmonicPolyApproxError_def (n : ℕ) (K : Set ℂ) (u : ℂ → ℝ) :
    bestHarmonicPolyApproxError n K u =
      sInf ((fun h : ℂ → ℝ ↦ Complex.uniformNormOn (fun z ↦ u z - h z) K) ''
        {h | IsHarmonicPolyOfDeg n h}) := by rfl

/-- Nonnegativity of `bestHarmonicPolyApproxError`. -/
theorem bestHarmonicPolyApproxError_nonneg (n : ℕ) (K : Set ℂ) (u : ℂ → ℝ) :
    0 ≤ bestHarmonicPolyApproxError n K u :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ Complex.uniformNormOn_nonneg _ K

/-- Upper bound on `bestHarmonicPolyApproxError` for $\deg h \le n$. -/
theorem bestHarmonicPolyApproxError_le {n : ℕ} {K : Set ℂ} {u h : ℂ → ℝ}
    (hh : IsHarmonicPolyOfDeg n h) :
    bestHarmonicPolyApproxError n K u ≤ Complex.uniformNormOn (fun z ↦ u z - h z) K :=
  csInf_le ⟨0, fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ Complex.uniformNormOn_nonneg _ K⟩ ⟨h, hh, rfl⟩

/-- Comparing against $0$ bounds `bestHarmonicPolyApproxError` by $\|u\|_K$. -/
theorem bestHarmonicPolyApproxError_le_uniformNormOn (n : ℕ) (K : Set ℂ) (u : ℂ → ℝ) :
    bestHarmonicPolyApproxError n K u ≤ Complex.uniformNormOn u K := by
  simpa using bestHarmonicPolyApproxError_le (isHarmonicPolyOfDeg_zero n) (K := K) (u := u)

/-- Antitonicity of `bestHarmonicPolyApproxError` in $n$. -/
theorem bestHarmonicPolyApproxError_anti {m n : ℕ} (hmn : m ≤ n) (K : Set ℂ) (u : ℂ → ℝ) :
    bestHarmonicPolyApproxError n K u ≤ bestHarmonicPolyApproxError m K u :=
  csInf_le_csInf ⟨0, fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ Complex.uniformNormOn_nonneg _ K⟩
    ⟨_, _, isHarmonicPolyOfDeg_zero m, rfl⟩ (image_mono fun _ hh ↦ hh.mono hmn)

/-- **Existence of a harmonic polynomial of best uniform approximation** on compact $K$. -/
theorem exists_bestHarmonicPolyApprox {K : Set ℂ} (hK : IsCompact K) {u : ℂ → ℝ}
    (hu : ContinuousOn u K) (n : ℕ) : ∃ h : ℂ → ℝ, IsHarmonicPolyOfDeg n h ∧
      Complex.uniformNormOn (fun z ↦ u z - h z) K = bestHarmonicPolyApproxError n K u := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have := finiteDimensional_real_degreeLE n
  let reEvalLM : Polynomial.degreeLE ℂ n →ₗ[ℝ] C(K, ℝ) :=
    { toFun := fun P ↦ ⟨fun z : K ↦ (P.1.eval z.1).re,
        (Complex.continuous_re.comp P.1.continuous).comp continuous_subtype_val⟩
      map_add' := fun P Q ↦ by ext z; simp
      map_smul' := fun r P ↦ by ext z; simp [Algebra.smul_def] }
  let u₀ : C(K, ℝ) := ⟨fun z : K ↦ u z.1, hu.comp_continuous continuous_subtype_val Subtype.prop⟩
  obtain ⟨_, ⟨⟨P, hP_mem⟩, rfl⟩, hmin⟩ :=
    exists_mem_submodule_norm_sub_le (LinearMap.range reEvalLM) u₀
  have hP_deg : P.natDegree ≤ n :=
    Polynomial.natDegree_le_iff_degree_le.mpr (Polynomial.mem_degreeLE.mp hP_mem)
  let h : ℂ → ℝ := fun z ↦ (P.eval z).re
  have hh : IsHarmonicPolyOfDeg n h := ⟨P, hP_deg, fun _ ↦ rfl⟩
  refine ⟨h, hh, le_antisymm (le_csInf ⟨_, h, hh, rfl⟩ ?_) (bestHarmonicPolyApproxError_le hh)⟩
  rintro _ ⟨h', ⟨Q, hQ_deg, heqQ⟩, rfl⟩; dsimp only
  have hQ_mem : Q ∈ Polynomial.degreeLE ℂ n :=
    Polynomial.mem_degreeLE.mpr (Polynomial.natDegree_le_iff_degree_le.mp hQ_deg)
  have hnormP := continuousMap_norm_eq_uniformNormOn hK
    (hu.sub (Complex.continuous_re.comp P.continuous).continuousOn)
  have hnormQ := continuousMap_norm_eq_uniformNormOn hK
    (hu.sub (Complex.continuous_re.comp Q.continuous).continuousOn)
  have hcongr : Complex.uniformNormOn (fun z ↦ u z - (Q.eval z).re) K =
      Complex.uniformNormOn (fun z ↦ u z - h' z) K :=
    congrArg sSup (Set.image_congr fun z _ ↦ congrArg norm (by simp [heqQ z]))
  exact hnormP.symm.trans_le
    ((hmin (reEvalLM ⟨Q, hQ_mem⟩) ⟨⟨Q, hQ_mem⟩, rfl⟩).trans_eq (hnormQ.trans hcongr))

/-- Almost optimal ("near-best") polynomial approximant sequences for $f$ on $K$. -/
def IsNearBestPolySeq (K : Set ℂ) (f : ℂ → ℂ) (p : ℕ → ℂ[X]) : Prop :=
  (∀ n ≥ 1, (p n).natDegree ≤ n) ∧
    ∃ C > (1 : ℝ), ∀ n ≥ 1,
      Complex.supNormOn K (fun z ↦ f z - (p n).eval z) ≤ C * Complex.polyBestError K n f

/-- Definitional formula for `IsNearBestPolySeq`. -/
theorem isNearBestPolySeq_def (K : Set ℂ) (f : ℂ → ℂ) (p : ℕ → ℂ[X]) :
    IsNearBestPolySeq K f p = ((∀ n ≥ 1, (p n).natDegree ≤ n) ∧ ∃ C > (1 : ℝ), ∀ n ≥ 1,
      Complex.supNormOn K (fun z ↦ f z - (p n).eval z) ≤ C * Complex.polyBestError K n f) := by
  rfl

@[simp, grind =] theorem isNearBestPolySeq_iff {K : Set ℂ} {f : ℂ → ℂ} {p : ℕ → ℂ[X]} :
    IsNearBestPolySeq K f p ↔ (∀ n ≥ 1, (p n).natDegree ≤ n) ∧ ∃ C > (1 : ℝ), ∀ n ≥ 1,
      Complex.supNormOn K (fun z ↦ f z - (p n).eval z) ≤ C * Complex.polyBestError K n f := by
  rfl

/-- Almost optimal ("near-best") harmonic polynomial approximant sequences for $u$ on $K$. -/
def IsNearBestHarmonicPolySeq (K : Set ℂ) (u : ℂ → ℝ) (h : ℕ → (ℂ → ℝ)) : Prop :=
  (∀ n ≥ 1, IsHarmonicPolyOfDeg n (h n)) ∧ ∃ C > (1 : ℝ), ∀ n ≥ 1,
    Complex.uniformNormOn (fun z ↦ u z - h n z) K ≤ C * bestHarmonicPolyApproxError n K u

/-- Definitional formula for `IsNearBestHarmonicPolySeq`. -/
theorem isNearBestHarmonicPolySeq_def (K : Set ℂ) (u : ℂ → ℝ) (h : ℕ → (ℂ → ℝ)) :
    IsNearBestHarmonicPolySeq K u h = ((∀ n ≥ 1, IsHarmonicPolyOfDeg n (h n)) ∧ ∃ C > (1 : ℝ),
      ∀ n ≥ 1, Complex.uniformNormOn (fun z ↦ u z - h n z) K ≤
        C * bestHarmonicPolyApproxError n K u) := by rfl

@[simp, grind =] theorem isNearBestHarmonicPolySeq_iff {K : Set ℂ} {u : ℂ → ℝ} {h : ℕ → (ℂ → ℝ)} :
    IsNearBestHarmonicPolySeq K u h ↔ (∀ n ≥ 1, IsHarmonicPolyOfDeg n (h n)) ∧ ∃ C > (1 : ℝ),
      ∀ n ≥ 1, Complex.uniformNormOn (fun z ↦ u z - h n z) K ≤
        C * bestHarmonicPolyApproxError n K u := by rfl
end BestApproximation

/-! ### 4. Rational Functions of Bounded Degree -/

section RationalFunctions
/-- Rational functions of degree at most $n$ without poles on $S \subseteq \mathbb{C}$. -/
def IsRationalOfDegOn (n : ℕ) (S : Set ℂ) (r : ℂ → ℂ) : Prop :=
  ∃ p q : ℂ[X], p.natDegree ≤ n ∧ q.natDegree ≤ n ∧
    (∀ z ∈ S, q.eval z ≠ 0) ∧ ∀ z ∈ S, r z = p.eval z / q.eval z

/-- Definitional formula for `IsRationalOfDegOn`. -/
theorem isRationalOfDegOn_def (n : ℕ) (S : Set ℂ) (r : ℂ → ℂ) :
    IsRationalOfDegOn n S r = (∃ p q : ℂ[X], p.natDegree ≤ n ∧ q.natDegree ≤ n ∧
      (∀ z ∈ S, q.eval z ≠ 0) ∧ ∀ z ∈ S, r z = p.eval z / q.eval z) := by rfl

@[simp, grind =] theorem isRationalOfDegOn_iff {n : ℕ} {S : Set ℂ} {r : ℂ → ℂ} :
    IsRationalOfDegOn n S r ↔ ∃ p q : ℂ[X], p.natDegree ≤ n ∧ q.natDegree ≤ n ∧
      (∀ z ∈ S, q.eval z ≠ 0) ∧ ∀ z ∈ S, r z = p.eval z / q.eval z := by rfl

/-- Degree monotonicity of `IsRationalOfDegOn`. -/
theorem IsRationalOfDegOn.mono_deg {m n : ℕ} {S : Set ℂ} {r : ℂ → ℂ} (hmn : m ≤ n)
    (hr : IsRationalOfDegOn m S r) : IsRationalOfDegOn n S r :=
  let ⟨p, q, hp, hq, hq0, heq⟩ := hr; ⟨p, q, hp.trans hmn, hq.trans hmn, hq0, heq⟩

/-- Set restriction monotonicity of `IsRationalOfDegOn`. -/
theorem IsRationalOfDegOn.mono_set {n : ℕ} {S₁ S₂ : Set ℂ} {r : ℂ → ℂ} (hsub : S₁ ⊆ S₂)
    (hr : IsRationalOfDegOn n S₂ r) : IsRationalOfDegOn n S₁ r :=
  let ⟨p, q, hp, hq, hq0, heq⟩ := hr
  ⟨p, q, hp, hq, fun z hz ↦ hq0 z (hsub hz), fun z hz ↦ heq z (hsub hz)⟩

/-- Polynomials of degree at most $n$ define rational functions of degree at most $n$ on $S$. -/
theorem isRationalOfDegOn_of_polynomial {n : ℕ} (S : Set ℂ) {P : ℂ[X]} (hP : P.natDegree ≤ n) :
    IsRationalOfDegOn n S (fun z ↦ P.eval z) :=
  ⟨P, 1, hP, by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Sum of rational functions of degrees at most $m$ and $n$ has degree at most $m + n$. -/
theorem IsRationalOfDegOn.add {m n : ℕ} {S : Set ℂ} {r₁ r₂ : ℂ → ℂ}
    (hr₁ : IsRationalOfDegOn m S r₁) (hr₂ : IsRationalOfDegOn n S r₂) :
    IsRationalOfDegOn (m + n) S (fun z ↦ r₁ z + r₂ z) := by
  obtain ⟨p₁, q₁, hp₁, hq₁, hq₁0, heq₁⟩ := hr₁; obtain ⟨p₂, q₂, hp₂, hq₂, hq₂0, heq₂⟩ := hr₂
  refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, ?_,
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add hq₁ hq₂),
    fun z hz ↦ by rw [Polynomial.eval_mul]; exact mul_ne_zero (hq₁0 z hz) (hq₂0 z hz), ?_⟩
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp₁ hq₂)) ?_)
    have := Polynomial.natDegree_mul_le (p := p₂) (q := q₁); omega
  · intro z hz; dsimp only
    rw [heq₁ z hz, heq₂ z hz, div_add_div _ _ (hq₁0 z hz) (hq₂0 z hz)]
    simp only [Polynomial.eval_add, Polynomial.eval_mul]; ring

/-- Every rational function without poles on $S$ is continuous on $S$. -/
theorem IsRationalOfDegOn.continuousOn {n : ℕ} {S : Set ℂ} {r : ℂ → ℂ}
    (hr : IsRationalOfDegOn n S r) : ContinuousOn r S := by
  obtain ⟨p, q, -, -, hq0, heq⟩ := hr
  exact (p.continuousOn.div q.continuousOn hq0).congr heq

/-- Affine-pullback invariance of `IsRationalOfDegOn` under $z \mapsto a z + b$. -/
theorem IsRationalOfDegOn.comp_affine {n : ℕ} {S T : Set ℂ} {r : ℂ → ℂ} (a b : ℂ)
    (hmaps : MapsTo (fun z : ℂ ↦ a * z + b) T S) (hr : IsRationalOfDegOn n S r) :
    IsRationalOfDegOn n T (fun z ↦ r (a * z + b)) := by
  obtain ⟨p, q, hp, hq, hq0, heq⟩ := hr
  let lin : ℂ[X] := Polynomial.C a * Polynomial.X + Polynomial.C b
  have hlin : lin.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_C_mul_le a Polynomial.X).trans Polynomial.natDegree_X_le)
      (by simp))
  refine ⟨p.comp lin, q.comp lin,
    Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul hp hlin).trans_eq (mul_one n)),
    Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul hq hlin).trans_eq (mul_one n)),
    fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · simpa [lin, Polynomial.eval_comp] using hq0 (a * z + b) (hmaps hz)
  · simpa [lin, Polynomial.eval_comp] using heq (a * z + b) (hmaps hz)
end RationalFunctions

end Papers.arxiv_2210_09567
