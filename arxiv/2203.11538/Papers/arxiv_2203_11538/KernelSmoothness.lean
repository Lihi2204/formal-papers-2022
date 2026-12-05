module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadej Kanduc, "Isoparametric singularity
   extraction technique for 3D potential problems in BEM", arXiv:2203.11538,
   https://arxiv.org/abs/2203.11538, DOI: https://doi.org/10.1016/j.cma.2022.115271. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Area
public import PaperLib.NumericalAnalysis.BoundaryElement.Kernel3D
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2203_11538.Defs
public import Papers.arxiv_2203_11538.KernelExpansions
public import Papers.arxiv_2203_11538.KernelSeries
public import Papers.arxiv_2203_11538.Regularity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Smoothness of Subtraction-Regularized Kernels, Dominance, and Continuity (Section 2.5, Part 1)

Formalization of Section 2.5 (`sec:Kregularity`, Part 1) of Kanduč (`arXiv:2203.11538`,
`BEM3D_singExtraction.tex`, lines 1083–1217): series smoothness infrastructure, Theorem 3
(`subRegularized`), Corollary 4 (`cor:dominant`), Remark 5 (`rmk:correctionTerm`), and
Lemma 6 (`lem:cont`), using standard Lean axioms.
-/

public section

namespace Papers.arxiv_2203_11538

open scoped Topology ContDiff

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Series `ContDiffOn` Infrastructure and Homogeneous Bounds -/

private lemma polyTerm_series_smooth_on_ball {f : ℕ → ℝ² → ℝ} {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ j : ℕ, ContDiff ℝ N (f j))
    (hf0 : ∀ (j k : ℕ), k ≤ N → iteratedFDeriv ℝ k (f j) 0 = 0)
    {u : ℕ → ℕ → ℝ} (hu : ∀ k ≤ N, Summable (u k))
    (hbd : ∀ k ≤ N, ∀ j : ℕ, ∀ z ∈ Metric.ball (0 : ℝ²) ε,
      ‖iteratedFDeriv ℝ k (f j) z‖ ≤ u k j) :
    ContDiffOn ℝ N (fun z ↦ ∑' j : ℕ, f j z) (Metric.ball (0 : ℝ²) ε) ∧
    (∀ k ≤ N, ∀ z ∈ Metric.ball (0 : ℝ²) ε,
      iteratedFDeriv ℝ k (fun z ↦ ∑' j : ℕ, f j z) z =
        ∑' j : ℕ, iteratedFDeriv ℝ k (f j) z) ∧
    (∀ k ≤ N, iteratedFDeriv ℝ k (fun z ↦ ∑' j : ℕ, f j z) 0 = 0) ∧
    (∀ z ∈ Metric.ball (0 : ℝ²) ε, Summable (fun j : ℕ ↦ f j z)) := by
  let s : Set ℝ² := Metric.ball 0 ε
  let F : ℝ² → ℝ := fun z ↦ ∑' j : ℕ, f j z
  let p : ℝ² → FormalMultilinearSeries ℝ ℝ² ℝ :=
    fun z k ↦ ∑' j : ℕ, iteratedFDeriv ℝ k (f j) z
  have hs_open : IsOpen s := Metric.isOpen_ball
  have hs_pre : IsPreconnected s := (convex_ball (0 : ℝ²) ε).isPreconnected
  have hz0_mem : (0 : ℝ²) ∈ s := Metric.mem_ball_self hε
  have hs_uniq : UniqueDiffOn ℝ s := hs_open.uniqueDiffOn
  have hp_zero : ∀ z ∈ s, (p z 0).curry0 = F z := fun z _ ↦ by
    dsimp [p, F]
    let e := (continuousMultilinearCurryFin0 ℝ ℝ² ℝ).toContinuousLinearEquiv
    change e (∑' j : ℕ, iteratedFDeriv ℝ 0 (f j) z) = ∑' j : ℕ, f j z
    rw [e.map_tsum]
    simp [e]
  have hsum_bd : ∀ k ≤ N, ∀ z ∈ s, Summable fun j : ℕ ↦ iteratedFDeriv ℝ k (f j) z :=
    fun k hk z hz ↦ Summable.of_norm_bounded (hu k hk) fun j ↦ hbd k hk j z hz
  have hsum_f : ∀ z ∈ s, Summable fun j : ℕ ↦ f j z := fun z hz ↦ by
    have h0 := hsum_bd 0 (Nat.zero_le N) z hz
    simpa [iteratedFDeriv_zero_eq_comp] using
      (continuousMultilinearCurryFin0 ℝ ℝ² ℝ).toContinuousLinearEquiv.summable.mpr h0
  have hcont : ∀ m : ℕ, (m : ℕ∞ω) ≤ (N : ℕ∞) → ContinuousOn (p · m) s := fun m hm ↦ by
    have hmN : m ≤ N := by exact_mod_cast hm
    refine continuousOn_tsum (fun j ↦ ?_) (hu m hmN) (fun j z hz ↦ hbd m hmN j z hz)
    exact ((hf j).continuous_iteratedFDeriv (by exact_mod_cast hmN)).continuousOn
  have hfderiv : ∀ m : ℕ, (m : ℕ∞ω) < (N : ℕ∞) → ∀ z ∈ s,
      HasFDerivWithinAt (p · m) (p z m.succ).curryLeft s z := fun m hm z hz ↦ by
    have hmN : m + 1 ≤ N := by
      have : m < N := by exact_mod_cast hm
      omega
    have hdiff : ∀ j : ℕ, ∀ y ∈ s,
        HasFDerivAt (fun w ↦ iteratedFDeriv ℝ m (f j) w)
          (fderiv ℝ (iteratedFDeriv ℝ m (f j)) y) y := fun j y _ ↦
      ((hf j).differentiable_iteratedFDeriv (by exact_mod_cast (by omega : m < N))
        ).differentiableAt.hasFDerivAt
    have hnorm : ∀ j : ℕ, ∀ y ∈ s,
        ‖fderiv ℝ (iteratedFDeriv ℝ m (f j)) y‖ ≤ u (m + 1) j := fun j y hy ↦ by
      rw [norm_fderiv_iteratedFDeriv]
      exact hbd (m + 1) hmN j y hy
    have h0sum : Summable fun j : ℕ ↦ iteratedFDeriv ℝ m (f j) 0 := by
      simp only [hf0 _ m (by omega), summable_zero]
    have hts := hasFDerivAt_tsum_of_isPreconnected (hu (m + 1) hmN) hs_open hs_pre hdiff hnorm
      hz0_mem h0sum hz
    have heq : (∑' j : ℕ, fderiv ℝ (iteratedFDeriv ℝ m (f j)) z) = (p z m.succ).curryLeft := by
      let e := (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) ↦ ℝ²) ℝ).toContinuousLinearEquiv
      change (∑' j : ℕ, e (iteratedFDeriv ℝ (m + 1) (f j) z)) = e (p z (m + 1))
      exact e.map_tsum.symm
    rw [heq] at hts
    exact hts.hasFDerivWithinAt
  have htaylor : HasFTaylorSeriesUpToOn (N : ℕ∞) F p s := ⟨hp_zero, hfderiv, hcont⟩
  have hifd : ∀ k ≤ N, ∀ z ∈ s, iteratedFDeriv ℝ k F z = p z k := fun k hk z hz ↦ by
    rw [← iteratedFDerivWithin_of_isOpen k hs_open hz]
    exact (htaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hk) hs_uniq hz).symm
  refine ⟨htaylor.contDiffOn, hifd, fun k hk ↦ ?_, hsum_f⟩
  rw [hifd k hk 0 hz0_mem]
  simp [p, hf0 _ k hk]

/-- Iterated partial derivatives of order `lo ≤ dirs.length ≤ N` vanish at `z` whenever
`f` is `C^N` on an open neighborhood `U` of `z` and `iteratedFDeriv ℝ k f z = 0` for
`lo ≤ k ≤ N`. -/
lemma iterPartial_eq_zero_of_iteratedFDeriv {U : Set ℝ²} (hU : IsOpen U) :
    ∀ {N lo : ℕ} {f : ℝ² → ℝ} {z : ℝ²}, z ∈ U → ContDiffOn ℝ N f U →
      (∀ k, lo ≤ k → k ≤ N → iteratedFDeriv ℝ k f z = 0) →
      ∀ dirs : List (Fin 2), lo ≤ dirs.length → dirs.length ≤ N → iterPartial dirs f z = 0
  | _, lo, f, z, _, _, hf0, [], hlo, _ => by
    simp only [List.length_nil] at hlo
    obtain rfl : lo = 0 := by omega
    have h := congrArg (fun M : ℝ² [×0]→L[ℝ] ℝ ↦ M Fin.elim0) (hf0 0 le_rfl (Nat.zero_le _))
    rw [iterPartial_nil]; exact h
  | 0, _, _, _, _, _, _, _ :: _, _, hlen => by simp at hlen
  | N + 1, lo, f, z, hz, hcd, hf0, d :: ds, hlo, hlen => by
    let e : ℝ² := EuclideanSpace.single d (1 : ℝ)
    let L : (ℝ² →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e
    let g₁ : ℝ² → ℝ := fun w ↦ fderiv ℝ f w e
    let g : ℝ² → ℝ := fun w ↦ deriv (fun t : ℝ ↦ f (w + t • e)) 0
    have heq : Set.EqOn g g₁ U := fun w hw ↦ by
      have hfw : HasFDerivAt f (fderiv ℝ f w) (w + (0 : ℝ) • e) := by
        simpa using ((hcd w hw).differentiableWithinAt (by simp)).differentiableAt
          (hU.mem_nhds hw) |>.hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ ↦ w + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add w
      simpa [g, g₁, Function.comp_def] using (hfw.comp_hasDerivAt 0 hline).deriv
    have hfd_cd : ContDiffOn ℝ N (fderiv ℝ f) U :=
      hcd.fderiv_of_isOpen hU (m := (N : ℕ∞ω)) (by norm_cast)
    have hg_cd : ContDiffOn ℝ N g U := (L.contDiff.comp_contDiffOn hfd_cd).congr heq
    have hg0 : ∀ k, lo - 1 ≤ k → k ≤ N → iteratedFDeriv ℝ k g z = 0 := fun k hk1 hk2 ↦ by
      have hloc : g =ᶠ[𝓝 z] g₁ := Filter.eventuallyEq_of_mem (hU.mem_nhds hz) heq
      rw [(hloc.iteratedFDeriv ℝ k).eq_of_nhds]
      have hn := L.norm_iteratedFDeriv_comp_left
        ((hfd_cd z hz).contDiffAt (hU.mem_nhds hz)) (by exact_mod_cast hk2)
      rw [norm_iteratedFDeriv_fderiv, hf0 (k + 1) (by omega) (by omega), norm_zero, mul_zero] at hn
      exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
    rw [iterPartial_cons]
    exact iterPartial_eq_zero_of_iteratedFDeriv hU hz hg_cd hg0 ds
      (by simp at hlo; omega) (by simpa using hlen)

/-- Uniform `ContDiffOn ℝ N` and derivative-decay bounds for a series of `polyTerm`s
indexed by `K.poly (n + 1 + j)` with exponents `a - 2 * j` and regularity `z₀ + j`. -/
lemma polyTerm_series_bounds {K : SingularKernelSeries} (hExp : K.HasExpGrowth)
    (n N : ℕ) (a z₀ : ℤ)
    (hzeta : ∀ j : ℕ, (a - 2 * (j : ℤ)) + (K.polyDeg (n + 1 + j) : ℤ) = z₀ + (j : ℤ))
    (hz₀ : (N : ℤ) + 1 ≤ z₀) :
    ∃ ε > 0, ε ≤ 1 ∧ ∃ B > 0,
      let f : ℕ → ℝ² → ℝ := fun j ↦ polyTerm K.Q (a - 2 * (j : ℤ)) (K.poly (n + 1 + j))
      ContDiffOn ℝ N (fun z ↦ ∑' j : ℕ, f j z) (Metric.ball (0 : ℝ²) ε) ∧
      (∀ k ≤ N, ∀ z ∈ Metric.ball (0 : ℝ²) ε,
        iteratedFDeriv ℝ k (fun z ↦ ∑' j : ℕ, f j z) z =
          ∑' j : ℕ, iteratedFDeriv ℝ k (f j) z) ∧
      (∀ k ≤ N, iteratedFDeriv ℝ k (fun z ↦ ∑' j : ℕ, f j z) 0 = 0) ∧
      (∀ z ∈ Metric.ball (0 : ℝ²) ε, Summable (fun j : ℕ ↦ f j z)) ∧
      (∀ k ≤ N, ∀ z ∈ Metric.ball (0 : ℝ²) ε,
        ‖iteratedFDeriv ℝ k (fun z ↦ ∑' j : ℕ, f j z) z‖ ≤
          (2 * B) * ‖z‖ ^ (z₀ - (k : ℤ)).toNat) := by
  rw [SingularKernelSeries.hasExpGrowth_iff] at hExp
  obtain ⟨M, hM, ρ, hρ, hpoly⟩ := hExp
  let M₁ : ℝ := max M 1
  let ρ₁ : ℝ := max ρ 1
  have hM₁ : 1 ≤ M₁ := le_max_right _ _
  have hρ₁ : 1 ≤ ρ₁ := le_max_right _ _
  have hkey : ∀ k : ℕ, ∃ C > 0, ∃ K_Q ≥ 1,
      ∀ (p : ℤ) (d : ℕ) (P : MvPolynomial (Fin 2) ℝ),
        P.IsHomogeneous d → ∀ z : ℝ², z ≠ 0 →
          ‖iteratedFDeriv ℝ k (polyTerm K.Q p P) z‖ ≤
            C * K_Q ^ (|p - 2 * (k : ℤ)|).toNat *
              (|(p : ℝ)| + (d : ℝ) + 2 * (k : ℝ) + 1) ^ k *
                P.l1Norm * ‖z‖ ^ (p + (d : ℤ) - (k : ℤ)) :=
    fun k ↦ norm_iteratedFDeriv_polyTerm_le K.hQ k
  choose C_fn hC_fn K_fn hK_fn hbd_fn using hkey
  let C_max : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ C_fn
  let K_max : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ K_fn
  have hC_max : 0 < C_max :=
    lt_of_lt_of_le (hC_fn 0) (Finset.le_sup' C_fn (Finset.mem_range.mpr (Nat.zero_lt_succ N)))
  have hK_max : 1 ≤ K_max :=
    le_trans (hK_fn 0) (Finset.le_sup' K_fn (Finset.mem_range.mpr (Nat.zero_lt_succ N)))
  let A₀ : ℝ := max 5 (|(a : ℝ)| + 3 * ((n + 1 : ℕ) : ℝ) + |K.m₂| + 2 * (N : ℝ) + 1)
  have hA₀ : 5 ≤ A₀ := le_max_left _ _
  let R : ℝ := K_max ^ 2 * (2 : ℝ) ^ N * ρ₁
  have hR : 1 ≤ R := by
    have hk2 : 1 ≤ K_max ^ 2 := one_le_pow₀ hK_max
    have h2N : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ one_le_two
    nlinarith [mul_le_mul hk2 h2N zero_le_one (by positivity)]
  let ε : ℝ := min 1 (1 / (2 * R))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  let B : ℝ := C_max * K_max ^ (a.natAbs + 2 * N) * A₀ ^ N * M₁ * ρ₁ ^ (n + 1)
  have hB : 0 < B := by positivity
  let f : ℕ → ℝ² → ℝ := fun j ↦ polyTerm K.Q (a - 2 * (j : ℤ)) (K.poly (n + 1 + j))
  have hf_cd : ∀ j : ℕ, ContDiff ℝ N (f j) := fun j ↦
    (prop13_polyTerm_smooth K.hQ N (a - 2 * (j : ℤ)) (K.polyDeg (n + 1 + j))
      (K.poly (n + 1 + j)) (K.poly_isHomogeneous (by omega)) (by rw [hzeta j]; omega)).1
  have hf0 : ∀ (j k : ℕ), k ≤ N → iteratedFDeriv ℝ k (f j) 0 = 0 := fun j k hk ↦
    (prop13_polyTerm_smooth K.hQ N (a - 2 * (j : ℤ)) (K.polyDeg (n + 1 + j))
      (K.poly (n + 1 + j)) (K.poly_isHomogeneous (by omega)) (by rw [hzeta j]; omega)).2.1 k hk
  have hpoint : ∀ k ≤ N, ∀ j : ℕ, ∀ z ∈ Metric.ball (0 : ℝ²) ε,
      ‖iteratedFDeriv ℝ k (f j) z‖ ≤ B * (1 / 2 : ℝ) ^ j * ‖z‖ ^ (z₀ - (k : ℤ)).toNat := by
    intro k hk j z hz
    have hzk_pos : 1 ≤ z₀ - (k : ℤ) := by omega
    by_cases hzn : z = 0
    · subst hzn; rw [hf0 j k hk, norm_zero, norm_zero, zero_pow (by omega), mul_zero]
    · have hnorm_lt : ‖z‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzn
      have hRz : R * ‖z‖ ≤ 1 / 2 := by
        have h1 : ‖z‖ ≤ 1 / (2 * R) := hnorm_lt.le.trans (min_le_right _ _)
        calc R * ‖z‖ ≤ R * (1 / (2 * R)) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 1 / 2 := by field_simp [show R ≠ 0 by linarith]
      have hk_mem := Finset.mem_range.mpr (by omega : k < N + 1)
      have hC_le : C_fn k ≤ C_max := Finset.le_sup' C_fn hk_mem
      have hK_le : K_fn k ≤ K_max := Finset.le_sup' K_fn hk_mem
      have hbase := hbd_fn k (a - 2 * (j : ℤ)) (K.polyDeg (n + 1 + j)) (K.poly (n + 1 + j))
        (K.poly_isHomogeneous (by omega)) z hzn
      have hpowK : K_fn k ^ (|(a - 2 * (j : ℤ)) - 2 * (k : ℤ)|).toNat ≤
          K_max ^ (a.natAbs + 2 * N) * (K_max ^ 2) ^ j := by
        have h1 : |a - 2 * (j : ℤ) - 2 * (k : ℤ)| ≤ |a - 2 * (j : ℤ)| + |2 * (k : ℤ)| :=
          abs_sub _ _
        have h2 : |a - 2 * (j : ℤ)| ≤ |a| + |2 * (j : ℤ)| := abs_sub _ _
        have habs_le : |a - 2 * (j : ℤ) - 2 * (k : ℤ)| ≤ (a.natAbs : ℤ) + 2 * N + 2 * j := by
          rw [← Int.natCast_natAbs a,
            abs_of_nonneg (show (0 : ℤ) ≤ 2 * (j : ℤ) by positivity)] at h2
          rw [abs_of_nonneg (show (0 : ℤ) ≤ 2 * (k : ℤ) by positivity)] at h1
          omega
        have hexp : (|(a - 2 * (j : ℤ)) - 2 * (k : ℤ)|).toNat ≤ a.natAbs + 2 * N + 2 * j := by
          omega
        calc K_fn k ^ (|(a - 2 * (j : ℤ)) - 2 * (k : ℤ)|).toNat
            ≤ K_max ^ (|(a - 2 * (j : ℤ)) - 2 * (k : ℤ)|).toNat :=
              pow_le_pow_left₀ (by linarith [hK_fn k]) hK_le _
          _ ≤ K_max ^ (a.natAbs + 2 * N + 2 * j) := pow_le_pow_right₀ hK_max hexp
          _ = K_max ^ (a.natAbs + 2 * N) * (K_max ^ 2) ^ j := by rw [pow_add, pow_mul]
      have hlin : |(↑(a - 2 * (j : ℤ)) : ℝ)| + (K.polyDeg (n + 1 + j) : ℝ) + 2 * (k : ℝ) + 1 ≤
          A₀ * (2 : ℝ) ^ j := by
        have hdeg_coe : (K.polyDeg (n + 1 + j) : ℝ) = 3 * ((n + 1 : ℕ) : ℝ) + 3 * (j : ℝ) +
            (K.m₂ : ℝ) := by
          have h2 : ((K.polyDeg (n + 1 + j) : ℤ) : ℝ) =
              (3 * ((n + 1 + j : ℕ) : ℤ) + K.m₂ : ℝ) := by
            exact_mod_cast K.polyDeg_coe (ℓ := n + 1 + j) (by omega)
          push_cast at h2 ⊢; linarith
        have ha_le : |(↑(a - 2 * (j : ℤ)) : ℝ)| ≤ |(a : ℝ)| + 2 * (j : ℝ) := by
          rw [show (↑(a - 2 * (j : ℤ)) : ℝ) = (a : ℝ) - 2 * (j : ℝ) by push_cast; ring]
          exact (abs_sub _ _).trans_eq
            (by rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 * (j : ℝ) by positivity)])
        have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
        have hm2_le : (K.m₂ : ℝ) ≤ |K.m₂| := by exact_mod_cast le_abs_self K.m₂
        have hA₀_ge : |(a : ℝ)| + 3 * ((n + 1 : ℕ) : ℝ) + |K.m₂| + 2 * (N : ℝ) + 1 ≤ A₀ :=
          le_max_right _ _
        have hj2 : (j : ℝ) + 1 ≤ (2 : ℝ) ^ j := by
          exact_mod_cast Nat.lt_two_pow_self (n := j)
        calc |(↑(a - 2 * (j : ℤ)) : ℝ)| + (K.polyDeg (n + 1 + j) : ℝ) + 2 * (k : ℝ) + 1
            ≤ (|(a : ℝ)| + 2 * (j : ℝ)) + (3 * ((n + 1 : ℕ) : ℝ) + 3 * (j : ℝ) + |K.m₂|) +
              2 * (N : ℝ) + 1 := by linarith [hdeg_coe]
          _ = (|(a : ℝ)| + 3 * ((n + 1 : ℕ) : ℝ) + |K.m₂| + 2 * (N : ℝ) + 1) + 5 * (j : ℝ) := by
              ring
          _ ≤ A₀ + A₀ * (j : ℝ) := by linarith [mul_le_mul_of_nonneg_right hA₀ (Nat.cast_nonneg j)]
          _ = A₀ * ((j : ℝ) + 1) := by ring
          _ ≤ A₀ * (2 : ℝ) ^ j := mul_le_mul_of_nonneg_left hj2 (by linarith)
      have hpowA : (|(↑(a - 2 * (j : ℤ)) : ℝ)| + (K.polyDeg (n + 1 + j) : ℝ) +
          2 * (k : ℝ) + 1) ^ k ≤ A₀ ^ N * ((2 : ℝ) ^ N) ^ j := by
        have h1 : (|(↑(a - 2 * (j : ℤ)) : ℝ)| + (K.polyDeg (n + 1 + j) : ℝ) +
            2 * (k : ℝ) + 1) ^ k ≤ (A₀ * (2 : ℝ) ^ j) ^ k :=
          pow_le_pow_left₀ (by positivity) hlin k
        have h2 : A₀ ^ k ≤ A₀ ^ N := pow_le_pow_right₀ (by linarith) hk
        have h3 : ((2 : ℝ) ^ j) ^ k ≤ ((2 : ℝ) ^ j) ^ N :=
          pow_le_pow_right₀ (one_le_pow₀ one_le_two) hk
        calc _ ≤ A₀ ^ k * ((2 : ℝ) ^ j) ^ k := by simpa [mul_pow] using h1
          _ ≤ A₀ ^ N * ((2 : ℝ) ^ j) ^ N := by gcongr
          _ = A₀ ^ N * ((2 : ℝ) ^ N) ^ j := by rw [← pow_mul, mul_comm j N, pow_mul]
      have hpoly_le : (K.poly (n + 1 + j)).l1Norm ≤ M₁ * ρ₁ ^ (n + 1) * ρ₁ ^ j := by
        calc (K.poly (n + 1 + j)).l1Norm ≤ M * ρ ^ (n + 1 + j) := hpoly _ (by omega)
          _ ≤ M₁ * ρ₁ ^ (n + 1 + j) := by
              gcongr <;> exact le_max_left _ _
          _ = M₁ * ρ₁ ^ (n + 1) * ρ₁ ^ j := by rw [pow_add]; ring
      have hz_split : ‖z‖ ^ ((a - 2 * (j : ℤ)) + (K.polyDeg (n + 1 + j) : ℤ) - (k : ℤ)) =
          ‖z‖ ^ (z₀ - (k : ℤ)).toNat * ‖z‖ ^ j := by
        rw [hzeta j]
        have hpow_nat : ‖z‖ ^ (z₀ - (k : ℤ)).toNat = ‖z‖ ^ (z₀ - (k : ℤ)) := by
          conv_rhs => rw [show z₀ - (k : ℤ) = (((z₀ - (k : ℤ)).toNat : ℕ) : ℤ) by omega]
          exact (zpow_natCast _ _).symm
        rw [hpow_nat, show z₀ + (j : ℤ) - (k : ℤ) = (z₀ - (k : ℤ)) + (j : ℤ) by ring,
          zpow_add₀ hnorm_pos.ne', zpow_natCast]
      calc ‖iteratedFDeriv ℝ k (f j) z‖
          ≤ C_fn k * K_fn k ^ (|(a - 2 * (j : ℤ)) - 2 * (k : ℤ)|).toNat *
              (|(↑(a - 2 * (j : ℤ)) : ℝ)| + (K.polyDeg (n + 1 + j) : ℝ) +
                2 * (k : ℝ) + 1) ^ k *
              (K.poly (n + 1 + j)).l1Norm *
              ‖z‖ ^ ((a - 2 * (j : ℤ)) + (K.polyDeg (n + 1 + j) : ℤ) - (k : ℤ)) := hbase
        _ ≤ C_max * (K_max ^ (a.natAbs + 2 * N) * (K_max ^ 2) ^ j) *
              (A₀ ^ N * ((2 : ℝ) ^ N) ^ j) * (M₁ * ρ₁ ^ (n + 1) * ρ₁ ^ j) *
              (‖z‖ ^ (z₀ - (k : ℤ)).toNat * ‖z‖ ^ j) := by
            rw [← hz_split]
            gcongr
            · exact (K.poly (n + 1 + j)).l1Norm_nonneg
            · exact pow_nonneg (by linarith [hK_fn k]) _
        _ = B * (R * ‖z‖) ^ j * ‖z‖ ^ (z₀ - (k : ℤ)).toNat := by
            dsimp [B, R]; rw [mul_pow, mul_pow, mul_pow]; ring
        _ ≤ B * (1 / 2 : ℝ) ^ j * ‖z‖ ^ (z₀ - (k : ℤ)).toNat := by gcongr
  have hunif : ∀ k ≤ N, ∀ j : ℕ, ∀ z ∈ Metric.ball (0 : ℝ²) ε,
      ‖iteratedFDeriv ℝ k (f j) z‖ ≤ B * (1 / 2 : ℝ) ^ j := fun k hk j z hz ↦ by
    have hz_le : ‖z‖ ≤ 1 := by
      have h : ‖z‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hz
      exact h.le.trans hε1
    calc ‖iteratedFDeriv ℝ k (f j) z‖ ≤ B * (1 / 2 : ℝ) ^ j * ‖z‖ ^ (z₀ - (k : ℤ)).toNat :=
          hpoint k hk j z hz
      _ ≤ B * (1 / 2 : ℝ) ^ j * 1 := mul_le_mul_of_nonneg_left
            (pow_le_one₀ (norm_nonneg z) hz_le) (by positivity)
      _ = B * (1 / 2 : ℝ) ^ j := mul_one _
  have hgeom : Summable (fun j : ℕ ↦ B * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B
  obtain ⟨hcd, hifd, hzero, hsum⟩ := polyTerm_series_smooth_on_ball hε hf_cd hf0
    (fun _ _ ↦ hgeom) hunif
  refine ⟨ε, hε, hε1, B, hB, hcd, hifd, hzero, hsum, fun k hk z hz ↦ ?_⟩
  rw [hifd k hk z hz]
  have hsum_bd : Summable fun j : ℕ ↦ B * (1 / 2 : ℝ) ^ j * ‖z‖ ^ (z₀ - (k : ℤ)).toNat :=
    hgeom.mul_right _
  have hsum_j : Summable fun j : ℕ ↦ ‖iteratedFDeriv ℝ k (f j) z‖ :=
    hsum_bd.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ hpoint k hk j z hz
  calc ‖∑' j : ℕ, iteratedFDeriv ℝ k (f j) z‖ ≤ ∑' j : ℕ, ‖iteratedFDeriv ℝ k (f j) z‖ :=
        norm_tsum_le_tsum_norm hsum_j
    _ ≤ ∑' j : ℕ, B * (1 / 2 : ℝ) ^ j * ‖z‖ ^ (z₀ - (k : ℤ)).toNat :=
        hsum_j.tsum_le_tsum (fun j ↦ hpoint k hk j z hz) hsum_bd
    _ = (B * ∑' j : ℕ, (1 / 2 : ℝ) ^ j) * ‖z‖ ^ (z₀ - (k : ℤ)).toNat := by
        rw [tsum_mul_right, tsum_mul_left]
    _ = (2 * B) * ‖z‖ ^ (z₀ - (k : ℤ)).toNat := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

/-- Evaluation of any multivariate polynomial `P ∈ ℝ[X₀, X₁]` on `ℝ²` is smooth (`C^ω`, hence
`C^N` for all `N`). -/
lemma poly_eval_contDiff (P : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ (ω : ℕ∞ω) (fun z : ℝ² ↦ MvPolynomial.eval (fun i ↦ z i) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
      have hsmul : ContDiff ℝ (ω : ℕ∞ω)
          (fun z : ℝ² ↦
            (MvPolynomial.eval (fun j ↦ z j) p) • (EuclideanSpace.proj i (𝕜 := ℝ) z)) :=
        hp.smul (EuclideanSpace.proj i (𝕜 := ℝ)).contDiff
      simpa only [map_mul, MvPolynomial.eval_X, smul_eq_mul, PiLp.proj_apply] using hsmul

private lemma isHomog_eval_lower_bound_abs {P : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hP : P.IsHomogeneous d) {ε : ℝ} (hε : 0 < ε)
    (hne : ∀ z ∈ puncturedDisk ε, MvPolynomial.eval (fun i ↦ z i) P ≠ 0) :
    ∃ c > 0, ∀ z : ℝ², c * ‖z‖ ^ d ≤ |MvPolynomial.eval (fun i ↦ z i) P| := by
  let S : Set ℝ² := Metric.sphere (0 : ℝ²) 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single 0 1, by simp [S]⟩
  have hcont : ContinuousOn (fun z : ℝ² ↦ |MvPolynomial.eval (fun i ↦ z i) P|) S :=
    (continuous_abs.comp (poly_eval_contDiff P).continuous).continuousOn
  obtain ⟨u₀, _, hmin⟩ := hS_comp.exists_isMinOn hS_ne hcont
  let t : ℝ := min (ε / 2) 1
  have ht : 0 < t := lt_min (half_pos hε) one_pos
  have hu₀_pd : t • u₀ ∈ puncturedDisk ε := by
    have hu_n : ‖u₀‖ = 1 := by simpa [S, dist_zero_right] using ‹u₀ ∈ S›
    rw [mem_puncturedDisk, norm_smul, hu_n, mul_one, Real.norm_eq_abs, abs_of_pos ht]
    exact ⟨ht, (min_le_left _ _).trans (by linarith)⟩
  have hPu₀ : MvPolynomial.eval (fun i ↦ u₀ i) P ≠ 0 := fun h ↦ by
    have h1 := hne (t • u₀) hu₀_pd
    rw [eval_isHomogeneous_smul hP t u₀, h, mul_zero] at h1
    exact h1 rfl
  refine ⟨|MvPolynomial.eval (fun i ↦ u₀ i) P|, abs_pos.mpr hPu₀, fun z ↦ ?_⟩
  by_cases hz : z = 0
  · subst hz; rw [norm_zero]
    by_cases hd : d = 0
    · subst hd
      have h0 := eval_isHomogeneous_smul hP 0 u₀
      rw [zero_smul, pow_zero, one_mul] at h0
      rw [← h0, pow_zero, mul_one]
    · rw [zero_pow hd, mul_zero]; exact abs_nonneg _
  · have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let u : ℝ² := ‖z‖⁻¹ • z
    have hu : u ∈ S := by
      simp [S, u, norm_smul, inv_mul_cancel₀ hnorm.ne']
    have hzu : z = ‖z‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnorm.ne']
    conv_rhs => rw [hzu, eval_isHomogeneous_smul hP ‖z‖ u]
    rw [abs_mul, abs_of_nonneg (pow_nonneg hnorm.le d), mul_comm |MvPolynomial.eval _ P|]
    exact mul_le_mul_of_nonneg_left (hmin hu) (pow_nonneg hnorm.le d)

private lemma isHomog_eval_lower_bound_pos {P : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hP : P.IsHomogeneous d) {ε : ℝ} (hε : 0 < ε)
    (hpos : ∀ z ∈ puncturedDisk ε, 0 < MvPolynomial.eval (fun i ↦ z i) P) :
    ∃ c > 0, ∀ z : ℝ², c * ‖z‖ ^ d ≤ MvPolynomial.eval (fun i ↦ z i) P := by
  obtain ⟨c, hc, hbd⟩ := isHomog_eval_lower_bound_abs hP hε fun z hz ↦ (hpos z hz).ne'
  refine ⟨c, hc, fun z ↦ ?_⟩
  by_cases hz : z = 0
  · subst hz
    have h1 := hbd 0
    by_cases hd : d = 0
    · subst hd; simp only [norm_zero, pow_zero, mul_one] at h1 ⊢
      let t := min (ε / 2) 1
      have ht : 0 < t := lt_min (half_pos hε) one_pos
      have hpt : t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ puncturedDisk ε := by
        rw [mem_puncturedDisk, norm_smul, PiLp.norm_single, norm_one, mul_one,
          Real.norm_eq_abs, abs_of_pos ht]
        exact ⟨ht, (min_le_left _ _).trans (by linarith)⟩
      have hp := hpos _ hpt
      rw [eval_isHomogeneous_smul hP _ _, pow_zero, one_mul] at hp
      have hz0 : MvPolynomial.eval (fun i ↦ (0 : ℝ²) i) P =
          MvPolynomial.eval (fun i ↦ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) i) P := by
        rw [← zero_smul ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)),
          eval_isHomogeneous_smul hP 0 _, pow_zero, one_mul]
      rw [hz0] at h1 ⊢; rwa [abs_of_pos hp] at h1
    · simpa [zero_pow hd] using (eval_isHomogeneous_zero hP (Nat.pos_of_ne_zero hd)).ge
  · have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let t : ℝ := min (ε / 2) 1 / ‖z‖
    have ht : 0 < t := div_pos (lt_min (half_pos hε) one_pos) hnorm
    have htz : t • z ∈ puncturedDisk ε := by
      rw [mem_puncturedDisk, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        show t * ‖z‖ = min (ε / 2) 1 by dsimp [t]; field_simp [hnorm.ne']]
      exact ⟨lt_min (half_pos hε) one_pos, (min_le_left _ _).trans (by linarith)⟩
    have hp := hpos (t • z) htz
    rw [eval_isHomogeneous_smul hP t z] at hp
    exact (abs_of_pos (pos_of_mul_pos_right hp (pow_nonneg ht.le d))) ▸ hbd z

/-! ### 2. Theorem 3 (Subtraction Regularization) -/

/-- **Theorem 3** (`BEM3D_singExtraction.tex:1087`): for any singular kernel series `K` with
exponential polynomial growth `HasExpGrowth` and `1 ≤ K.order + n`, the subtraction-regularized
kernel `K.subRegularized n` is `C^{m + n - 1}` on a neighborhood `Metric.ball 0 ε` of the origin,
and all iterated Frechet and partial derivatives up to order `m + n - 1` vanish at `0`. -/
theorem theorem3_subRegularized_smooth {K : SingularKernelSeries} (hExp : K.HasExpGrowth)
    (n : ℕ) (hn : 1 ≤ K.order + (n : ℤ)) :
    let N := (K.order + (n : ℤ) - 1).toNat
    ∃ ε > 0, ContDiffOn ℝ N (K.subRegularized n) (Metric.ball (0 : ℝ²) ε) ∧
      ContDiffAt ℝ N (K.subRegularized n) 0 ∧
      (∀ k ≤ N, iteratedFDeriv ℝ k (K.subRegularized n) 0 = 0) ∧
      (∀ dirs : List (Fin 2), dirs.length ≤ N → iterPartial dirs (K.subRegularized n) 0 = 0) := by
  intro N
  let a : ℤ := -2 * (((n + 1 : ℕ) : ℤ) + (K.m₁ : ℤ)) + 1
  let z₀ : ℤ := K.order + (n : ℤ)
  have hzeta : ∀ j : ℕ, (a - 2 * (j : ℤ)) + (K.polyDeg (n + 1 + j) : ℤ) = z₀ + (j : ℤ) := by
    intro j
    have hdeg := K.polyDeg_coe (ℓ := n + 1 + j) (by omega)
    dsimp [a, z₀]; rw [hdeg, K.order_def]; push_cast; ring
  have hz₀ : (N : ℤ) + 1 ≤ z₀ := by dsimp [N, z₀]; omega
  obtain ⟨ε, hε, _, _, _, hcd, _, hzero, hsum_tail, _⟩ :=
    polyTerm_series_bounds hExp n N a z₀ hzeta hz₀
  have hterm_eq : ∀ j : ℕ, polyTerm K.Q (a - 2 * (j : ℤ)) (K.poly (n + 1 + j)) =
      K.term (n + 1 + j) := fun j ↦ by
    ext w; rw [polyTerm_def, SingularKernelSeries.term_def]
    congr 2; dsimp [a]; ring
  have hfn_eq : Set.EqOn
      (fun z ↦ ∑' j : ℕ, polyTerm K.Q (a - 2 * (j : ℤ)) (K.poly (n + 1 + j)) z)
      (K.subRegularized n) (Metric.ball (0 : ℝ²) ε) := fun z hz ↦ by
    simp_rw [hterm_eq]
    by_cases hzn : z = 0
    · subst hzn; rw [K.subRegularized_zero]
      have hz_zero : ∀ j : ℕ, K.term (n + 1 + j) 0 = 0 := fun j ↦ by
        have hzt : (-2 * (((n + 1 + j : ℕ) : ℤ) + (K.m₁ : ℤ)) + 1) +
            (K.polyDeg (n + 1 + j) : ℤ) = z₀ + (j : ℤ) := by
          have := hzeta j; dsimp [a] at this; convert this using 2; push_cast; ring
        have h1 := (prop13_polyTerm_smooth K.hQ N _ (K.polyDeg (n + 1 + j))
          (K.poly (n + 1 + j)) (K.poly_isHomogeneous (by omega))
          (by rw [hzt]; dsimp [N]; omega)).2.1 0 (Nat.zero_le N)
        have h2 := congrArg (fun M : ℝ² [×0]→L[ℝ] ℝ ↦ M Fin.elim0) h1
        simpa [SingularKernelSeries.term_def, polyTerm_def] using h2
      simp [hz_zero]
    · have hsum_t : Summable fun j : ℕ ↦ K.term (n + 1 + j) z := by
        simpa [hterm_eq] using hsum_tail z hz
      have hsum_full : Summable fun k : ℕ ↦ K.term (k + 1) z := by
        rw [← summable_nat_add_iff n]; convert hsum_t using 1; ext j; congr 1; omega
      have hfull_eq := K.fullKernel_eq_truncKernel_add_tailKernel n hzn hsum_full
      rw [SingularKernelSeries.subRegularized_def, ite_eq_right hzn, hfull_eq, add_sub_cancel_left,
        SingularKernelSeries.tailKernel_def, ite_eq_right hzn]
  have hsub_cd : ContDiffOn ℝ N (K.subRegularized n) (Metric.ball (0 : ℝ²) ε) :=
    hcd.congr fun z hz ↦ (hfn_eq hz).symm
  have hloc : K.subRegularized n =ᶠ[𝓝 (0 : ℝ²)]
      fun z ↦ ∑' j : ℕ, polyTerm K.Q (a - 2 * (j : ℤ)) (K.poly (n + 1 + j)) z :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)) fun z hz ↦
      (hfn_eq hz).symm
  have hsub_zero : ∀ k ≤ N, iteratedFDeriv ℝ k (K.subRegularized n) 0 = 0 := fun k hk ↦ by
    rw [(hloc.iteratedFDeriv ℝ k).eq_of_nhds, hzero k hk]
  exact ⟨ε, hε, hsub_cd, hsub_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)),
    hsub_zero, fun dirs hdirs ↦ iterPartial_eq_zero_of_iteratedFDeriv Metric.isOpen_ball
      (Metric.mem_ball_self hε) hsub_cd (fun k _ hk ↦ hsub_zero k hk) dirs (Nat.zero_le _) hdirs⟩

private lemma theorem3_surfaceKernel_smooth (K : SingularKernelSeries) (hExp : K.HasExpGrowth)
    (hord : K.order = -1) (f : ℝ² → ℝ)
    (hconv : ∃ ε₁ > 0, ∀ z ∈ puncturedDisk ε₁, f z = K.fullKernel z)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ ε > 0, ContDiffOn ℝ (n - 2 : ℕ)
      (fun z ↦ if z = 0 then 0 else f z - K.truncKernel n z) (Metric.ball (0 : ℝ²) ε) ∧
      ∀ k ≤ n - 2, iteratedFDeriv ℝ k
        (fun z ↦ if z = 0 then 0 else f z - K.truncKernel n z) 0 = 0 := by
  have hN : (K.order + (n : ℤ) - 1).toNat = n - 2 := by rw [hord]; omega
  obtain ⟨ε₁, hε₁, hcv⟩ := hconv
  obtain ⟨ε₂, hε₂, hcd, _, hzero, _⟩ := theorem3_subRegularized_smooth hExp n (by rw [hord]; omega)
  rw [hN] at hcd hzero
  have heq : ∀ z ∈ Metric.ball (0 : ℝ²) (min ε₁ ε₂),
      (if z = 0 then 0 else f z - K.truncKernel n z) = K.subRegularized n z := fun z hz ↦ by
    by_cases hzn : z = 0
    · subst hzn; simp [SingularKernelSeries.subRegularized_zero]
    · have hz_pd : z ∈ puncturedDisk ε₁ := mem_puncturedDisk.mpr ⟨norm_pos_iff.mpr hzn,
        by simpa [Metric.mem_ball, dist_zero_right] using
          (Metric.mem_ball.mp hz).le.trans (min_le_left _ _)⟩
      rw [ite_eq_right hzn, hcv z hz_pd, SingularKernelSeries.subRegularized_def, ite_eq_right hzn]
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂,
    (hcd.mono (Metric.ball_subset_ball (min_le_right _ _))).congr fun z hz ↦ heq z hz,
    fun k hk ↦ ?_⟩
  have hev : (fun z ↦ if z = 0 then 0 else f z - K.truncKernel n z) =ᶠ[𝓝 0] K.subRegularized n :=
    Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds (0 : ℝ²) (lt_min hε₁ hε₂)) heq
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, hzero k hk]

/-- Theorem 3 applied to the 3D single-layer surface kernel `4π 𝒢_s(s, s - z)`. -/
theorem theorem3_singleLayer_smooth {F : ℝ² → ℝ³} {s : ℝ²} (hF : AnalyticAt ℝ F s)
    (hreg : ParametricSurface.normalCross F s ≠ 0) (n : ℕ) (hn : 2 ≤ n) :
    let K := singleLayerKernelSeries F s hreg
    ∃ ε > 0, ContDiffOn ℝ (n - 2 : ℕ)
      (fun z ↦ if z = 0 then 0 else
        4 * Real.pi * singleLayerKernel3D (F s) (F (s - z)) - K.truncKernel n z)
      (Metric.ball (0 : ℝ²) ε) ∧
      ∀ k ≤ n - 2, iteratedFDeriv ℝ k
        (fun z ↦ if z = 0 then 0 else
          4 * Real.pi * singleLayerKernel3D (F s) (F (s - z)) - K.truncKernel n z) 0 = 0 :=
  theorem3_surfaceKernel_smooth (singleLayerKernelSeries F s hreg)
    (singleLayerKernelSeries_hasExpGrowth hF hreg) (singleLayerKernelSeries_order F s hreg)
    (fun z ↦ 4 * Real.pi * singleLayerKernel3D (F s) (F (s - z)))
    (singleLayerKernelSeries_converges hF hreg) n hn

/-- Theorem 3 applied to the 3D double-layer surface kernel `4π ℋ̄_s(s, s - z)`. -/
theorem theorem3_doubleLayer_smooth {F : ℝ² → ℝ³} {s : ℝ²} (hF : AnalyticAt ℝ F s)
    (hreg : ParametricSurface.normalCross F s ≠ 0) (n : ℕ) (hn : 2 ≤ n) :
    let K := doubleLayerKernelSeries F s hreg
    ∃ ε > 0, ContDiffOn ℝ (n - 2 : ℕ)
      (fun z ↦ if z = 0 then 0 else
        4 * Real.pi * weightedDoubleLayerKernel F s (s - z) - K.truncKernel n z)
      (Metric.ball (0 : ℝ²) ε) ∧
      ∀ k ≤ n - 2, iteratedFDeriv ℝ k
        (fun z ↦ if z = 0 then 0 else
          4 * Real.pi * weightedDoubleLayerKernel F s (s - z) - K.truncKernel n z) 0 = 0 :=
  theorem3_surfaceKernel_smooth (doubleLayerKernelSeries F s hreg)
    (doubleLayerKernelSeries_hasExpGrowth hF hreg) (doubleLayerKernelSeries_order F s hreg)
    (fun z ↦ 4 * Real.pi * weightedDoubleLayerKernel F s (s - z))
    (doubleLayerKernelSeries_converges hF hreg) n hn

/-! ### 3. Denominator Polynomial Factorization, Corollary 4, Remark 5, and Lemma 6 -/

/-- Homogeneous denominator factor `H_n(z) = ∑_{ℓ=1}^n R^{2(n-ℓ)} P^{[ℓ]}(z)` in eq. (26). -/
noncomputable def truncDenomPoly (K : SingularKernelSeries) (n : ℕ) : MvPolynomial (Fin 2) ℝ :=
  ∑ ℓ ∈ Finset.Icc 1 n, formPoly K.Q ^ (n - ℓ) * K.poly ℓ

lemma truncDenomPoly_def (K : SingularKernelSeries) (n : ℕ) :
    truncDenomPoly K n = ∑ ℓ ∈ Finset.Icc 1 n, formPoly K.Q ^ (n - ℓ) * K.poly ℓ := by rfl

lemma truncKernel_eq_factorized (K : SingularKernelSeries) (n : ℕ)
    {z : ℝ²} (hz : z ≠ 0) :
    K.truncKernel n z =
      quadR K.Q z ^ (-2 * ((n : ℤ) + (K.m₁ : ℤ)) + 1) *
        MvPolynomial.eval (fun i ↦ z i) (truncDenomPoly K n) := by
  have hR := K.hQ.quadR_ne_zero hz
  rw [SingularKernelSeries.truncKernel_def, truncDenomPoly_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓn := Finset.mem_Icc.mp hℓ
  rw [SingularKernelSeries.term_def, map_mul, map_pow, eval_formPoly, ← K.hQ.quadR_sq z,
    ← mul_assoc]
  congr 1
  rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hR]
  congr 1
  push_cast; omega

private lemma truncDenomPoly_split_and_rem (K : SingularKernelSeries) {n : ℕ} (hn : 1 ≤ n) :
    let d₀ : ℕ := (2 * (n : ℤ) + K.m₂ + 1).toNat
    let C_rem : ℝ := ∑ ℓ ∈ Finset.Icc 2 n, (formPoly K.Q ^ (n - ℓ) * K.poly ℓ).l1Norm
    0 ≤ C_rem ∧
    ∀ z : ℝ², ‖z‖ ≤ 1 →
      MvPolynomial.eval (fun i ↦ z i) (truncDenomPoly K n) =
        quadR K.Q z ^ (2 * (n - 1)) * MvPolynomial.eval (fun i ↦ z i) (K.poly 1) +
          ∑ ℓ ∈ Finset.Icc 2 n,
            MvPolynomial.eval (fun i ↦ z i) (formPoly K.Q ^ (n - ℓ) * K.poly ℓ) ∧
      |∑ ℓ ∈ Finset.Icc 2 n,
        MvPolynomial.eval (fun i ↦ z i) (formPoly K.Q ^ (n - ℓ) * K.poly ℓ)| ≤
        C_rem * ‖z‖ ^ (d₀ + 1) := by
  intro d₀ C_rem
  have hd₀_coe : (d₀ : ℤ) = 2 * (n : ℤ) + K.m₂ + 1 := by
    have h1 : 0 ≤ 2 * (n : ℤ) + K.m₂ + 1 := by linarith [K.hm₂]
    exact Int.toNat_of_nonneg h1
  refine ⟨Finset.sum_nonneg fun _ _ ↦ MvPolynomial.l1Norm_nonneg _, fun z hz1 ↦ ⟨?_, ?_⟩⟩
  · have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [truncDenomPoly_def, hIcc, Finset.sum_insert (by simp), map_add, map_mul, map_pow,
      eval_formPoly, ← K.hQ.quadR_sq, ← pow_mul, map_sum]
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    dsimp only [C_rem]; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
    have hℓn := Finset.mem_Icc.mp hℓ
    have hhom : (formPoly K.Q ^ (n - ℓ) * K.poly ℓ).IsHomogeneous
        (2 * (n - ℓ) + K.polyDeg ℓ) := by
      have h1 := (isHomogeneous_formPoly K.Q).pow (n - ℓ)
      exact h1.mul (K.poly_isHomogeneous (by omega))
    have hdeg_ge : d₀ + 1 ≤ 2 * (n - ℓ) + K.polyDeg ℓ := by
      have h2 := K.polyDeg_coe (ℓ := ℓ) (by omega)
      omega
    exact (abs_eval_le_l1Norm hhom z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (norm_nonneg z) hz1 hdeg_ge) (MvPolynomial.l1Norm_nonneg _))

/-- Sharp lower bound `|truncDenomPoly K n z| ≥ c * ‖z‖ ^ d₀` on `D_{ε'}` when `P^{[1]} ≠ 0`. -/
lemma truncDenomPoly_lower_bound (K : SingularKernelSeries) {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε)
    (hne : ∀ z ∈ puncturedDisk ε, MvPolynomial.eval (fun i ↦ z i) (K.poly 1) ≠ 0) :
    let d₀ : ℕ := (2 * (n : ℤ) + K.m₂ + 1).toNat
    ∃ ε' > 0, ∃ c > 0, ∀ z ∈ puncturedDisk ε',
      c * ‖z‖ ^ d₀ ≤ |MvPolynomial.eval (fun i ↦ z i) (truncDenomPoly K n)| := by
  intro d₀
  obtain ⟨c₀, hc₀, hP1⟩ := isHomog_eval_lower_bound_abs (K.poly_isHomogeneous le_rfl) hε hne
  obtain ⟨r₁, _, hr₁, _, hRbd⟩ := K.hQ.quadR_norm_bounds
  obtain ⟨hC_rem, hsplit_rem⟩ := truncDenomPoly_split_and_rem K hn
  let c_lead : ℝ := r₁ ^ (2 * (n - 1)) * c₀
  have hc_lead : 0 < c_lead := by positivity
  let C_rem : ℝ := ∑ ℓ ∈ Finset.Icc 2 n, (formPoly K.Q ^ (n - ℓ) * K.poly ℓ).l1Norm
  let ε' : ℝ := min 1 (c_lead / (2 * (C_rem + 1)))
  have hε' : 0 < ε' := lt_min one_pos (by positivity)
  refine ⟨ε', hε', c_lead / 2, half_pos hc_lead, fun z hz ↦ ?_⟩
  rw [mem_puncturedDisk] at hz
  have hnorm_le1 : ‖z‖ ≤ 1 := hz.2.trans (min_le_left _ _)
  obtain ⟨hsplit, hrem_bd⟩ := hsplit_rem z hnorm_le1
  have hlead_bd : c_lead * ‖z‖ ^ d₀ ≤
      |quadR K.Q z ^ (2 * (n - 1)) * MvPolynomial.eval (fun i ↦ z i) (K.poly 1)| := by
    rw [abs_mul, abs_pow, abs_of_nonneg (quadR_nonneg K.Q z)]
    have hR2 : r₁ ^ (2 * (n - 1)) * ‖z‖ ^ (2 * (n - 1)) ≤ quadR K.Q z ^ (2 * (n - 1)) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hRbd z).1 _
    have hd_sum : d₀ = 2 * (n - 1) + K.polyDeg 1 := by
      have h1 := K.polyDeg_coe (ℓ := 1) le_rfl
      have h0 : 0 ≤ 2 * (n : ℤ) + K.m₂ + 1 := by linarith [K.hm₂]
      omega
    calc c_lead * ‖z‖ ^ d₀
        = (r₁ ^ (2 * (n - 1)) * ‖z‖ ^ (2 * (n - 1))) * (c₀ * ‖z‖ ^ K.polyDeg 1) := by
            rw [hd_sum, pow_add]; dsimp [c_lead]; ring
      _ ≤ quadR K.Q z ^ (2 * (n - 1)) * |MvPolynomial.eval (fun i ↦ z i) (K.poly 1)| :=
          mul_le_mul hR2 (hP1 z) (by positivity) (pow_nonneg (quadR_nonneg K.Q z) _)
  have hC_z : C_rem * ‖z‖ ≤ c_lead / 2 := by
    have hz1 : ‖z‖ ≤ c_lead / (2 * (C_rem + 1)) := hz.2.trans (min_le_right _ _)
    calc C_rem * ‖z‖ ≤ (C_rem + 1) * (c_lead / (2 * (C_rem + 1))) := by
          gcongr; linarith
      _ = c_lead / 2 := by field_simp [show C_rem + 1 ≠ 0 by linarith]
  calc (c_lead / 2) * ‖z‖ ^ d₀
      = c_lead * ‖z‖ ^ d₀ - (c_lead / 2) * ‖z‖ ^ d₀ := by ring
    _ ≤ c_lead * ‖z‖ ^ d₀ - (C_rem * ‖z‖) * ‖z‖ ^ d₀ := by gcongr
    _ = c_lead * ‖z‖ ^ d₀ - C_rem * ‖z‖ ^ (d₀ + 1) := by rw [pow_succ]; ring
    _ ≤ |quadR K.Q z ^ (2 * (n - 1)) * MvPolynomial.eval (fun i ↦ z i) (K.poly 1)| -
          |∑ ℓ ∈ Finset.Icc 2 n,
            MvPolynomial.eval (fun i ↦ z i) (formPoly K.Q ^ (n - ℓ) * K.poly ℓ)| := by gcongr
    _ ≤ |MvPolynomial.eval (fun i ↦ z i) (truncDenomPoly K n)| := by
        rw [hsplit]
        have htri := abs_sub_abs_le_abs_sub
          (quadR K.Q z ^ (2 * (n - 1)) * MvPolynomial.eval (fun i ↦ z i) (K.poly 1))
          (-∑ ℓ ∈ Finset.Icc 2 n,
            MvPolynomial.eval (fun i ↦ z i) (formPoly K.Q ^ (n - ℓ) * K.poly ℓ))
        rw [sub_neg_eq_add, abs_neg] at htri
        linarith

/-- **Corollary 4** (`cor:dominant`, `BEM3D_singExtraction.tex:1149`): if `P^{[1]}(z) > 0` on
some punctured disk `D_ε`, then `K.truncKernel n z > 0` on a smaller punctured disk `D_{ε'}` for
every `n ≥ 1`. -/
theorem cor4_truncKernel_pos {K : SingularKernelSeries} {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε)
    (hpos : ∀ z ∈ puncturedDisk ε, 0 < MvPolynomial.eval (fun i ↦ z i) (K.poly 1)) :
    ∃ ε' > 0, ∀ z ∈ puncturedDisk ε', 0 < K.truncKernel n z := by
  let d₀ : ℕ := (2 * (n : ℤ) + K.m₂ + 1).toNat
  obtain ⟨c₀, hc₀, hP1⟩ := isHomog_eval_lower_bound_pos (K.poly_isHomogeneous le_rfl) hε hpos
  obtain ⟨r₁, _, hr₁, _, hRbd⟩ := K.hQ.quadR_norm_bounds
  obtain ⟨hC_rem, hsplit_rem⟩ := truncDenomPoly_split_and_rem K hn
  let C_rem : ℝ := ∑ ℓ ∈ Finset.Icc 2 n, (formPoly K.Q ^ (n - ℓ) * K.poly ℓ).l1Norm
  let c_lead : ℝ := r₁ ^ (2 * (n - 1)) * c₀
  have hc_lead : 0 < c_lead := by positivity
  let ε' : ℝ := min 1 (c_lead / (2 * (C_rem + 1)))
  refine ⟨ε', lt_min one_pos (by positivity), fun z hz ↦ ?_⟩
  have hzn := ne_zero_of_mem_puncturedDisk hz
  rw [truncKernel_eq_factorized K n hzn]
  refine mul_pos (zpow_pos (K.hQ.quadR_pos hzn) _) ?_
  rw [mem_puncturedDisk] at hz
  have hnorm_pos : 0 < ‖z‖ := hz.1
  have hnorm_le1 : ‖z‖ ≤ 1 := hz.2.trans (min_le_left _ _)
  obtain ⟨hsplit, hrem_bd⟩ := hsplit_rem z hnorm_le1
  have hlead_pos : c_lead * ‖z‖ ^ d₀ ≤
      quadR K.Q z ^ (2 * (n - 1)) * MvPolynomial.eval (fun i ↦ z i) (K.poly 1) := by
    have hd_sum : d₀ = 2 * (n - 1) + K.polyDeg 1 := by
      have h1 := K.polyDeg_coe (ℓ := 1) le_rfl
      have h0 : 0 ≤ 2 * (n : ℤ) + K.m₂ + 1 := by linarith [K.hm₂]
      omega
    have hR2 : r₁ ^ (2 * (n - 1)) * ‖z‖ ^ (2 * (n - 1)) ≤ quadR K.Q z ^ (2 * (n - 1)) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hRbd z).1 _
    calc c_lead * ‖z‖ ^ d₀
        = (r₁ ^ (2 * (n - 1)) * ‖z‖ ^ (2 * (n - 1))) * (c₀ * ‖z‖ ^ K.polyDeg 1) := by
            rw [hd_sum, pow_add]; dsimp [c_lead]; ring
      _ ≤ quadR K.Q z ^ (2 * (n - 1)) * MvPolynomial.eval (fun i ↦ z i) (K.poly 1) :=
          mul_le_mul hR2 (hP1 z) (by positivity) (pow_nonneg (quadR_nonneg K.Q z) _)
  have hC_z : C_rem * ‖z‖ ≤ c_lead / 2 := by
    have hz1 : ‖z‖ ≤ c_lead / (2 * (C_rem + 1)) := hz.2.trans (min_le_right _ _)
    calc C_rem * ‖z‖ ≤ (C_rem + 1) * (c_lead / (2 * (C_rem + 1))) := by gcongr; linarith
      _ = c_lead / 2 := by field_simp [show C_rem + 1 ≠ 0 by linarith]
  have hpos_diff : 0 < (c_lead / 2) * ‖z‖ ^ d₀ := mul_pos (half_pos hc_lead) (pow_pos hnorm_pos d₀)
  rw [hsplit]
  calc 0 < (c_lead / 2) * ‖z‖ ^ d₀ := hpos_diff
    _ = c_lead * ‖z‖ ^ d₀ - (c_lead / 2) * ‖z‖ ^ d₀ := by ring
    _ ≤ c_lead * ‖z‖ ^ d₀ - (C_rem * ‖z‖) * ‖z‖ ^ d₀ := by gcongr
    _ = c_lead * ‖z‖ ^ d₀ - C_rem * ‖z‖ ^ (d₀ + 1) := by rw [pow_succ]; ring
    _ ≤ _ := by linarith [(abs_le.mp hrem_bd).1]

private noncomputable def negSeries (K : SingularKernelSeries) : SingularKernelSeries where
  Q := K.Q
  hQ := K.hQ
  m₁ := K.m₁
  m₂ := K.m₂
  hm₂ := K.hm₂
  hm_neg := K.hm_neg
  poly := fun ℓ ↦ -K.poly ℓ
  poly_homog := fun ℓ hℓ ↦ by
    simpa [SingularKernelSeries.polyDeg_def] using (K.poly_isHomogeneous hℓ).neg

private lemma negSeries_order (K : SingularKernelSeries) : (negSeries K).order = K.order := by
  simp [SingularKernelSeries.order_def, negSeries]

private lemma negSeries_truncKernel (K : SingularKernelSeries) (n : ℕ) (z : ℝ²) :
    (negSeries K).truncKernel n z = -K.truncKernel n z := by
  simp [SingularKernelSeries.truncKernel_def, SingularKernelSeries.term_def, negSeries,
    Finset.sum_neg_distrib]

private lemma negSeries_fullKernel (K : SingularKernelSeries) (z : ℝ²) :
    (negSeries K).fullKernel z = -K.fullKernel z := by
  simp [SingularKernelSeries.fullKernel_def, SingularKernelSeries.term_def, negSeries, tsum_neg]

private lemma negSeries_hasExpGrowth {K : SingularKernelSeries} (hExp : K.HasExpGrowth) :
    (negSeries K).HasExpGrowth := by
  rw [SingularKernelSeries.hasExpGrowth_iff] at hExp ⊢
  obtain ⟨M, hM, ρ, hρ, h⟩ := hExp
  refine ⟨M, hM, ρ, hρ, fun ℓ hℓ ↦ ?_⟩
  have hl1 : (-K.poly ℓ).l1Norm = (K.poly ℓ).l1Norm := by
    simp [MvPolynomial.l1Norm_def, MvPolynomial.support_neg]
  exact hl1 ▸ h ℓ hℓ

/-- `< 0` analogue of Corollary 4 (`P^{[1]} < 0` on `D_ε` implies `𝒦_{s,n} < 0` on `D_{ε'}`). -/
theorem cor4_truncKernel_neg {K : SingularKernelSeries} {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε)
    (hneg : ∀ z ∈ puncturedDisk ε, MvPolynomial.eval (fun i ↦ z i) (K.poly 1) < 0) :
    ∃ ε' > 0, ∀ z ∈ puncturedDisk ε', K.truncKernel n z < 0 := by
  obtain ⟨ε', hε', hpos⟩ := cor4_truncKernel_pos (K := negSeries K) hn hε fun z hz ↦ by
    simpa [negSeries] using neg_pos.mpr (hneg z hz)
  exact ⟨ε', hε', fun z hz ↦ by have := hpos z hz; rw [negSeries_truncKernel] at this; linarith⟩

/-- Nonvanishing version of Corollary 4 (`P^{[1]} ≠ 0` on `D_ε` implies `𝒦_{s,n} ≠ 0`
on `D_{ε'}`). -/
theorem cor4_truncKernel_ne_zero {K : SingularKernelSeries} {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε)
    (hne : ∀ z ∈ puncturedDisk ε, MvPolynomial.eval (fun i ↦ z i) (K.poly 1) ≠ 0) :
    ∃ ε' > 0, ∀ z ∈ puncturedDisk ε', K.truncKernel n z ≠ 0 := by
  obtain ⟨ε', hε', c, hc, hbd⟩ := truncDenomPoly_lower_bound K hn hε hne
  refine ⟨ε', hε', fun z hz ↦ ?_⟩
  have hzn := ne_zero_of_mem_puncturedDisk hz
  rw [truncKernel_eq_factorized K n hzn]
  refine mul_ne_zero (zpow_ne_zero _ (K.hQ.quadR_ne_zero hzn)) ?_
  have hpos : 0 < c * ‖z‖ ^ (2 * (n : ℤ) + K.m₂ + 1).toNat :=
    mul_pos hc (pow_pos (mem_puncturedDisk.mp hz).1 _)
  exact abs_pos.mp (lt_of_lt_of_le hpos (hbd z hz))

private lemma saddle_taylorCoeff {i j : ℕ} (hi : i + j = 2) :
    taylorVectorCoeff (quadGraph 1 0 (-1)) 0 i j =
      if i = 2 ∧ j = 0 then WithLp.toLp 2 ![0, 0, 1]
      else if i = 0 ∧ j = 2 then WithLp.toLp 2 ![0, 0, -1]
      else 0 := by
  let F : ℝ² → ℝ³ := quadGraph 1 0 (-1)
  have hF_an : AnalyticAt ℝ F 0 := by
    have hs : F = fun p : ℝ² ↦ p 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        p 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (p 0 ^ 2 - p 1 ^ 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      ext p m; fin_cases m <;> simp [F, quadGraph_def, EuclideanSpace.single]; ring
    rw [hs]
    have h0 := (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).analyticAt (0 : ℝ²)
    have h1 := (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).analyticAt (0 : ℝ²)
    exact ((h0.smul analyticAt_const).add (h1.smul analyticAt_const)).add
      (((h0.pow 2).sub (h1.pow 2)).smul analyticAt_const)
  have hpt0 : (fun t ↦ ParametricSurface.paramTangent F t 0) =
      fun t ↦ WithLp.toLp 2 ![1, 0, 2 * t 0] := by
    ext t m; simp only [F, paramTangent_quadGraph_zero]; fin_cases m <;> simp
  have hpt1 : (fun t ↦ ParametricSurface.paramTangent F t 1) =
      fun t ↦ WithLp.toLp 2 ![0, 1, -2 * t 1] := by
    ext t m; simp only [F, paramTangent_quadGraph_one]; fin_cases m <;> simp
  have hd_pair : ∀ (c0 c1 : ℝ) (g : ℝ² → ℝ) (L : ℝ² →L[ℝ] ℝ)
      (hg : HasFDerivAt g L 0),
      HasFDerivAt (fun t : ℝ² ↦ WithLp.toLp 2 ![c0, c1, g t])
        ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi ![(0 : ℝ² →L[ℝ] ℝ), (0 : ℝ² →L[ℝ] ℝ), L])) 0 :=
    fun c0 c1 g L hg ↦ by
      have hpi : HasFDerivAt (fun t : ℝ² ↦ ![c0, c1, g t])
          (ContinuousLinearMap.pi ![(0 : ℝ² →L[ℝ] ℝ), (0 : ℝ² →L[ℝ] ℝ), L]) 0 := by
        rw [hasFDerivAt_pi]; intro m; fin_cases m
        · exact hasFDerivAt_const _ _
        · exact hasFDerivAt_const _ _
        · exact hg
      exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp
        _ hpi
  have hd0 := hd_pair 1 0 (fun t : ℝ² ↦ 2 * t 0)
    ((2 : ℝ) • EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ))
    (((EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℝ)).hasFDerivAt (x := (0 : ℝ²))).const_mul 2)
  have hd1 := hd_pair 0 1 (fun t : ℝ² ↦ -2 * t 1)
    ((-2 : ℝ) • EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ))
    (((EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℝ)).hasFDerivAt (x := (0 : ℝ²))).const_mul (-2))
  have hi2 : i ≤ 2 := by omega
  interval_cases i
  · obtain rfl : j = 2 := by omega
    have h1 := taylorVectorCoeff_paramTangent_one hF_an.choose_spec.choose_spec 0 1
    rw [hpt1, taylorVectorCoeff_zero_one, ParametricSurface.paramTangent_def, hd1.fderiv,
      show (1 + 1 : ℕ) = 2 by rfl] at h1
    simp only [OfNat.zero_ne_ofNat, false_and, ↓reduceIte, and_self]
    ext m; have hm := congrArg (fun v : ℝ³ ↦ v m) h1
    fin_cases m <;> simp [EuclideanSpace.single] at hm ⊢ <;> linarith
  · obtain rfl : j = 1 := by omega
    have h1 := taylorVectorCoeff_paramTangent_one hF_an.choose_spec.choose_spec 1 0
    rw [hpt1, taylorVectorCoeff_one_zero, ParametricSurface.paramTangent_def, hd1.fderiv,
      show (0 + 1 : ℕ) = 1 by rfl] at h1
    simp only [one_ne_zero, OfNat.one_ne_ofNat, and_false, ↓reduceIte]
    ext m; have hm := congrArg (fun v : ℝ³ ↦ v m) h1
    fin_cases m <;> simp [EuclideanSpace.single] at hm ⊢ <;> linarith
  · obtain rfl : j = 0 := by omega
    have h1 := taylorVectorCoeff_paramTangent_zero hF_an.choose_spec.choose_spec 1 0
    rw [hpt0, taylorVectorCoeff_one_zero, ParametricSurface.paramTangent_def, hd0.fderiv,
      show (1 + 1 : ℕ) = 2 by rfl] at h1
    simp only [and_self, ↓reduceIte]
    ext m; have hm := congrArg (fun v : ℝ³ ↦ v m) h1
    fin_cases m <;> simp [EuclideanSpace.single] at hm ⊢ <;> linarith

/-- **Remark 5 (Part 1, sign-changing double-layer kernel)**: at the saddle surface
`F(x, y) = (x, y, x² - y²)` around `s = 0`, `doubleLayerKernelSeries.poly 1` changes sign on every
punctured disk `D_ε`, so the naive nonvanishing condition `P^{[1]} ≠ 0` fails. -/
theorem remark5_saddle_doubleLayer_changes_sign :
    let F : ℝ² → ℝ³ := quadGraph 1 0 (-1)
    have hreg : ParametricSurface.normalCross F 0 ≠ 0 := fun h ↦ by
      have h2 := congrArg (fun v : ℝ³ ↦ v 2) h
      rw [normalCross_quadGraph] at h2; simp at h2
    let K := doubleLayerKernelSeries F 0 hreg
    ∀ ε > 0, (∃ z ∈ puncturedDisk ε, 0 < MvPolynomial.eval (fun i ↦ z i) (K.poly 1)) ∧
      (∃ z ∈ puncturedDisk ε, MvPolynomial.eval (fun i ↦ z i) (K.poly 1) < 0) ∧
      (∃ z ∈ puncturedDisk ε, MvPolynomial.eval (fun i ↦ z i) (K.poly 1) = 0) := by
  intro F hreg K ε hε
  have hp : K.poly 1 = dPoly F 0 2 := by
    simp [K, doubleLayerKernelSeries_poly, binomialHomogPoly_def, cTailPowerPoly_zero_zero]
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have eval_pt : ∀ (a b : ℝ), MvPolynomial.eval (fun i ↦ (mkVec2 a b) i) (K.poly 1) =
      a ^ 2 - b ^ 2 := fun a b ↦ by
    rw [hp, dPoly_def, map_sum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, Nat.sub_zero,
      Nat.sub_self, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      mkVec2_apply_zero, mkVec2_apply_one]
    have ht20 := saddle_taylorCoeff (i := 2) (j := 0) rfl
    have ht11 := saddle_taylorCoeff (i := 1) (j := 1) rfl
    have ht02 := saddle_taylorCoeff (i := 0) (j := 2) rfl
    have hc20 : dCoeff F 0 2 0 = 1 := by
      rw [dCoeff_def]; simp [Finset.sum_range_succ, ht20, taylorVectorCoeff_one_zero,
        taylorVectorCoeff_zero_one, F, paramTangent_quadGraph_zero,
        paramTangent_quadGraph_one, tripleProd_eq_det, Matrix.det_fin_three]
    have hc11 : dCoeff F 0 1 1 = 0 := by
      rw [dCoeff_def]; simp [Finset.sum_range_succ, ht11, taylorVectorCoeff_one_zero,
        taylorVectorCoeff_zero_one, F, paramTangent_quadGraph_zero,
        paramTangent_quadGraph_one, tripleProd_eq_det, Matrix.det_fin_three]
    have hc02 : dCoeff F 0 0 2 = -1 := by
      rw [dCoeff_def]; simp [Finset.sum_range_succ, ht02, taylorVectorCoeff_one_zero,
        taylorVectorCoeff_zero_one, F, paramTangent_quadGraph_zero,
        paramTangent_quadGraph_one, tripleProd_eq_det, Matrix.det_fin_three]
    rw [hc20, hc11, hc02]; ring
  refine ⟨⟨mkVec2 r 0, ?_, ?_⟩, ⟨mkVec2 0 r, ?_, ?_⟩, ⟨mkVec2 (r / 2) (r / 2), ?_, ?_⟩⟩
  · rw [mem_puncturedDisk]
    have hn : ‖mkVec2 r 0‖ = r := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_coords]; simp [Real.sqrt_sq hr.le]
    rw [hn]; exact ⟨hr, by dsimp [r]; linarith⟩
  · rw [eval_pt]; simp [hr]
  · rw [mem_puncturedDisk]
    have hn : ‖mkVec2 0 r‖ = r := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_coords]; simp [Real.sqrt_sq hr.le]
    rw [hn]; exact ⟨hr, by dsimp [r]; linarith⟩
  · rw [eval_pt]; nlinarith
  · rw [mem_puncturedDisk]
    have hn : ‖mkVec2 (r / 2) (r / 2)‖ = √2 * (r / 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_coords]
      simp [show (r / 2) ^ 2 + (r / 2) ^ 2 = 2 * (r / 2) ^ 2 by ring,
        Real.sqrt_mul zero_le_two, Real.sqrt_sq (by positivity : 0 ≤ r / 2)]
    rw [hn]
    have hrt2 : √2 * (r / 2) ≤ ε := by
      have : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      dsimp [r]; nlinarith
    exact ⟨by positivity, hrt2⟩
  · rw [eval_pt]; ring

/-- **Remark 5 (Part 2, sign-preserving correction)**: adding `η * ‖z‖²` removes isolated zeros
of `𝒦_{s,n}` when signs match (`η > 0` for `𝒦_{s,n} ≥ 0`). -/
theorem remark5_correctionTerm_sign_nonneg {K : SingularKernelSeries} {n : ℕ} {ε η : ℝ}
    (hη : 0 < η) (hge : ∀ z ∈ puncturedDisk ε, 0 ≤ K.truncKernel n z) :
    ∀ z ∈ puncturedDisk ε, 0 < K.truncKernel n z + η * ‖z‖ ^ 2 := fun z hz ↦ by
  have h1 := hge z hz
  have h2 : 0 < η * ‖z‖ ^ 2 := mul_pos hη (sq_pos_of_pos (mem_puncturedDisk.mp hz).1)
  linarith

/-- **Remark 5 (Part 2, exponential tail regime)**: if `K.HasExpGrowth`, `K.fullKernel > 0` on
`D_ε`, and `3 ≤ K.order + n`, then for any `η > 0` the corrected denominator
`K.truncKernel n z + η * ‖z‖²` is strictly positive on a punctured disk `D_{ε'}`. -/
theorem remark5_correctionTerm_pos_of_fullKernel {K : SingularKernelSeries} (hExp : K.HasExpGrowth)
    (n : ℕ) (hn : 3 ≤ K.order + (n : ℤ)) {ε : ℝ} (hε : 0 < ε)
    (hfull : ∀ z ∈ puncturedDisk ε, 0 < K.fullKernel z) {η : ℝ} (hη : 0 < η) :
    ∃ ε' > 0, ∀ z ∈ puncturedDisk ε', 0 < K.truncKernel n z + η * ‖z‖ ^ 2 := by
  let a : ℤ := -2 * (((n + 1 : ℕ) : ℤ) + (K.m₁ : ℤ)) + 1
  let z₀ : ℤ := K.order + (n : ℤ)
  have hzeta : ∀ j : ℕ, (a - 2 * (j : ℤ)) + (K.polyDeg (n + 1 + j) : ℤ) = z₀ + (j : ℤ) :=
    fun j ↦ by
      have hdeg := K.polyDeg_coe (ℓ := n + 1 + j) (by omega)
      dsimp [a, z₀]; rw [hdeg, K.order_def]; push_cast; ring
  obtain ⟨ε₁, hε₁, _, B, hB, _, _, _, hsum_tail, hbd⟩ :=
    polyTerm_series_bounds hExp n 0 a z₀ hzeta (by dsimp [z₀]; omega)
  let ε' : ℝ := min ε (min (ε₁ / 2) (min 1 (η / (4 * B))))
  have hε' : 0 < ε' := lt_min hε (lt_min (half_pos hε₁) (lt_min one_pos (by positivity)))
  refine ⟨ε', hε', fun z hz ↦ ?_⟩
  have hzn := ne_zero_of_mem_puncturedDisk hz
  have hz_pd : z ∈ puncturedDisk ε := mem_puncturedDisk.mpr
    ⟨(mem_puncturedDisk.mp hz).1, (mem_puncturedDisk.mp hz).2.trans (min_le_left _ _)⟩
  have hz_ball : z ∈ Metric.ball (0 : ℝ²) ε₁ := by
    rw [Metric.mem_ball, dist_zero_right]
    have h2 : ‖z‖ ≤ ε₁ / 2 :=
      (mem_puncturedDisk.mp hz).2.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hterm_eq : ∀ j : ℕ, polyTerm K.Q (a - 2 * (j : ℤ)) (K.poly (n + 1 + j)) z =
      K.term (n + 1 + j) z := fun j ↦ by
    rw [polyTerm_def, SingularKernelSeries.term_def]; congr 2; dsimp [a]; omega
  have hsum_t : Summable fun j : ℕ ↦ K.term (n + 1 + j) z := by
    simpa [hterm_eq] using hsum_tail z hz_ball
  have hsum_full : Summable fun k : ℕ ↦ K.term (k + 1) z := by
    rw [← summable_nat_add_iff n]; convert hsum_t using 1; ext j; congr 1; omega
  have hsplit := K.fullKernel_eq_truncKernel_add_tailKernel n hzn hsum_full
  have htail_le : |K.tailKernel n z| ≤ (2 * B) * ‖z‖ ^ z₀.toNat := by
    have h0 := hbd 0 le_rfl z hz_ball
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero] at h0
    simpa [SingularKernelSeries.tailKernel_def, ite_eq_right hzn, hterm_eq] using h0
  have hz_le1 : ‖z‖ ≤ 1 := (mem_puncturedDisk.mp hz).2.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hz_le_eta : ‖z‖ ≤ η / (4 * B) := (mem_puncturedDisk.mp hz).2.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hzpow : ‖z‖ ^ z₀.toNat ≤ ‖z‖ ^ 3 :=
    pow_le_pow_of_le_one (norm_nonneg z) hz_le1 (by dsimp [z₀]; omega)
  have htail_bd : K.tailKernel n z ≤ (η / 2) * ‖z‖ ^ 2 := by
    calc K.tailKernel n z ≤ |K.tailKernel n z| := le_abs_self _
      _ ≤ (2 * B) * ‖z‖ ^ z₀.toNat := htail_le
      _ ≤ (2 * B) * ‖z‖ ^ 3 := by gcongr
      _ = (2 * B * ‖z‖) * ‖z‖ ^ 2 := by ring
      _ ≤ (2 * B * (η / (4 * B))) * ‖z‖ ^ 2 := by gcongr
      _ = (η / 2) * ‖z‖ ^ 2 := by field_simp [hB.ne']; norm_num
  have hfk := hfull z hz_pd
  have hhz : 0 < (η / 2) * ‖z‖ ^ 2 :=
    mul_pos (half_pos hη) (sq_pos_of_pos (mem_puncturedDisk.mp hz).1)
  linarith

/-- `< 0` analogue of Remark 5: for `K.fullKernel < 0` on `D_ε` and `η < 0`,
`K.truncKernel n z + η * ‖z‖² < 0` on a punctured disk `D_{ε'}`. -/
theorem remark5_correctionTerm_neg_of_fullKernel {K : SingularKernelSeries} (hExp : K.HasExpGrowth)
    (n : ℕ) (hn : 3 ≤ K.order + (n : ℤ)) {ε : ℝ} (hε : 0 < ε)
    (hfull : ∀ z ∈ puncturedDisk ε, K.fullKernel z < 0) {η : ℝ} (hη : η < 0) :
    ∃ ε' > 0, ∀ z ∈ puncturedDisk ε', K.truncKernel n z + η * ‖z‖ ^ 2 < 0 := by
  have hn' : 3 ≤ (negSeries K).order + (n : ℤ) := by rw [negSeries_order]; exact hn
  obtain ⟨ε', hε', hpos⟩ := remark5_correctionTerm_pos_of_fullKernel
    (negSeries_hasExpGrowth hExp) n hn' hε (fun z hz ↦ by
      have := hfull z hz; rw [negSeries_fullKernel]; linarith) (neg_pos.mpr hη)
  refine ⟨ε', hε', fun z hz ↦ ?_⟩
  have := hpos z hz; rw [negSeries_truncKernel] at this; linarith

/-! ### 4. Lemma 6 (`lem:cont`) -/

/-- **Lemma 6** (`lem:cont`, `BEM3D_singExtraction.tex:1182`): if `P` is homogeneous of degree `d`,
positive on a punctured disk `D_ε`, and `ℓ + d ≤ -1`, then `z ↦ (R(z)^ℓ P(z))⁻¹` (extended by `0`
at `0`) is continuous on `ℝ²` and bounded by `C ‖z‖^{-(ℓ+d)}` (`-(ℓ+d) ≥ 1`). -/
theorem lemma6_inv_polyTerm_continuous {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    (ℓ : ℤ) {d : ℕ} {P : MvPolynomial (Fin 2) ℝ} (hP : P.IsHomogeneous d)
    {ε : ℝ} (hε : 0 < ε) (hpos : ∀ z ∈ puncturedDisk ε, 0 < MvPolynomial.eval (fun i ↦ z i) P)
    (hzeta : ℓ + (d : ℤ) ≤ -1) :
    let g : ℝ² → ℝ := fun z ↦ if z = 0 then 0 else (polyTerm Q ℓ P z)⁻¹
    Continuous g ∧ g 0 = 0 ∧ ∃ C > 0, ∀ z : ℝ², |g z| ≤ C * ‖z‖ ^ (-(ℓ + (d : ℤ))).toNat := by
  intro g
  obtain ⟨c₀, hc₀, hPbd⟩ := isHomog_eval_lower_bound_pos hP hε hpos
  obtain ⟨r₁, r₂, hr₁, hr₂, hRbd⟩ := hQ.quadR_norm_bounds
  have hP_pos_nz : ∀ {z : ℝ²}, z ≠ 0 → 0 < MvPolynomial.eval (fun i ↦ z i) P := fun hz ↦
    lt_of_lt_of_le (mul_pos hc₀ (pow_pos (norm_pos_iff.mpr hz) d)) (hPbd _)
  have hpoly_pos_nz : ∀ {z : ℝ²}, z ≠ 0 → 0 < polyTerm Q ℓ P z := fun hz ↦ by
    rw [polyTerm_def]; exact mul_pos (zpow_pos (hQ.quadR_pos hz) ℓ) (hP_pos_nz hz)
  have hinv_R : ∀ {z : ℝ²}, z ≠ 0 → (quadR Q z ^ ℓ)⁻¹ ≤ (max r₁⁻¹ r₂) ^ ℓ.natAbs * ‖z‖ ^ (-ℓ) := by
    intro z hz
    have hnp : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [← zpow_neg]
    rcases le_or_gt 0 (-ℓ) with hp | hp
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hp
      rw [show ℓ.natAbs = k by omega, hk, zpow_natCast]
      have h1 : quadR Q z ≤ max r₁⁻¹ r₂ * ‖z‖ :=
        (hRbd z).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnp.le)
      simpa [mul_pow] using pow_le_pow_left₀ (quadR_nonneg Q z) h1 k
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ ℓ)
      rw [show -ℓ = -(k : ℤ) by omega, show ℓ.natAbs = k by omega, zpow_neg, zpow_neg,
        zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
      have hinv : (quadR Q z)⁻¹ ≤ max r₁⁻¹ r₂ * ‖z‖⁻¹ :=
        calc (quadR Q z)⁻¹ ≤ (r₁ * ‖z‖)⁻¹ := inv_anti₀ (mul_pos hr₁ hnp) (hRbd z).1
          _ = r₁⁻¹ * ‖z‖⁻¹ := mul_inv r₁ ‖z‖
          _ ≤ max r₁⁻¹ r₂ * ‖z‖⁻¹ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hnp.le)
      simpa [mul_pow] using pow_le_pow_left₀ (inv_nonneg.mpr (quadR_nonneg Q z)) hinv k
  let K_R : ℝ := max r₁⁻¹ r₂
  have hKR : 0 < K_R := lt_max_of_lt_left (inv_pos.mpr hr₁)
  let C : ℝ := K_R ^ ℓ.natAbs * c₀⁻¹
  have hC : 0 < C := mul_pos (pow_pos hKR _) (inv_pos.mpr hc₀)
  let k : ℕ := (-(ℓ + (d : ℤ))).toNat
  have hk_pos : 1 ≤ k := by dsimp [k]; omega
  have hbd : ∀ z : ℝ², |g z| ≤ C * ‖z‖ ^ k := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; simp [g, zero_pow (by omega : k ≠ 0)]
    · dsimp only [g]
      rw [ite_eq_right hz, abs_of_pos (inv_pos.mpr (hpoly_pos_nz hz)), polyTerm_def, mul_inv]
      have hPinv : (MvPolynomial.eval (fun i ↦ z i) P)⁻¹ ≤ c₀⁻¹ * (‖z‖ ^ d)⁻¹ := by
        calc (MvPolynomial.eval (fun i ↦ z i) P)⁻¹ ≤ (c₀ * ‖z‖ ^ d)⁻¹ :=
              inv_anti₀ (mul_pos hc₀ (pow_pos (norm_pos_iff.mpr hz) d)) (hPbd z)
          _ = c₀⁻¹ * (‖z‖ ^ d)⁻¹ := mul_inv c₀ (‖z‖ ^ d)
      have hzpow : ‖z‖ ^ (-ℓ) * (‖z‖ ^ d)⁻¹ = ‖z‖ ^ k := by
        rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ (norm_ne_zero_iff.mpr hz)]
        conv_rhs => rw [← zpow_natCast]
        congr 1; omega
      calc (quadR Q z ^ ℓ)⁻¹ * (MvPolynomial.eval (fun i ↦ z i) P)⁻¹
          ≤ (K_R ^ ℓ.natAbs * ‖z‖ ^ (-ℓ)) * (c₀⁻¹ * (‖z‖ ^ d)⁻¹) :=
              mul_le_mul (hinv_R hz) hPinv (inv_nonneg.mpr (hP_pos_nz hz).le) (by positivity)
        _ = C * (‖z‖ ^ (-ℓ) * (‖z‖ ^ d)⁻¹) := by dsimp [C]; ring
        _ = C * ‖z‖ ^ k := by rw [hzpow]
  have hcont : Continuous g := by
    rw [continuous_iff_continuousAt]; intro z
    by_cases hz : z = 0
    · subst hz; dsimp only [g]; rw [ContinuousAt, ite_eq_left rfl, Metric.tendsto_nhds]; intro δ hδ
      have hlim : Filter.Tendsto (fun w : ℝ² ↦ C * ‖w‖ ^ k) (𝓝 0) (𝓝 0) := by
        have ht := Filter.Tendsto.const_mul C
          (((continuous_norm (E := ℝ²)).continuousAt (x := 0)).tendsto.pow k)
        simpa [zero_pow (by omega : k ≠ 0)] using ht
      filter_upwards [(Metric.tendsto_nhds.mp hlim) δ hδ] with w hw
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg hC.le (pow_nonneg (norm_nonneg w) k))] at hw
      rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt (hbd w) hw
    · have hcont_nz : ContinuousOn g {0}ᶜ := by
        have hpoly_cd : ContDiffOn ℝ 0 (polyTerm Q ℓ P) {0}ᶜ :=
          contDiffOn_polyTerm_compl_zero hQ ℓ P
        have hinv_cd := hpoly_cd.inv fun w hw ↦ (hpoly_pos_nz hw).ne'
        exact hinv_cd.continuousOn.congr fun w hw ↦ by
          dsimp only [g]; rw [ite_eq_right (Set.mem_compl_singleton_iff.mp hw), Pi.inv_apply]
      exact (hcont_nz.continuousAt (isOpen_compl_singleton.mem_nhds hz))
  exact ⟨hcont, by dsimp only [g]; simp, C, hC, hbd⟩

end Papers.arxiv_2203_11538

end
