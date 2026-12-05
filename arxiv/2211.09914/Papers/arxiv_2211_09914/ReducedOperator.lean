module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. Mireles James, Francis Motta, Vincent
   Naudot, "State dependent delay maps: numerical algorithms and dynamics of projections",
   arXiv:2211.09914, https://arxiv.org/abs/2211.09914, DOI:
   https://doi.org/10.1080/10586458.2024.2337910. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2211_09914.Basic
public import Papers.arxiv_2211_09914.ChebyshevInterp

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Reduced Contraction Operator $\mathbb{O}_{z,q}$ and Polynomial Fixed Points

Formalization of Section 4.2 (*The reduced operator*) of Mireles James, Motta, and Naudot
(*State dependent delay maps: numerical algorithms and dynamics of projections*,
`arXiv:2211.09914`), under standard Lean axioms:
1. Second-order composition bounds (Eq. `\eqref{2derf}`, `comp_deriv_bounds_of_contDiff`) and
   repaired derivative-Lipschitz estimate for $\mathbf{H} \circ W_1 - \mathbf{H} \circ W_2$
   (Lemma 2, `lemma_2_comp_deriv_dist_le`).
2. Closedness of $\mathbf{P}_q[t] \subseteq C([0, 1/2], \mathbb{R})$ (`isClosed_polySubspaceHalf`)
   and completeness of $\mathbf{P}_q[t] \cap \mathbf{C}^{0,\ell}_0([0, 1/2])$
   (`ReducedC0LZeroFun`).
3. The reduced operator $\mathbb{O}_{z,q}$ from Eq. `\eqref{last}` (`reducedIntegrand`, `opOqFun`,
   `opOqOnFull`, `opOq`), polynomial invariance for $q \ge 2$ (`opOqFun_mem_polySubspaceHalf`),
   and $\mathbf{C}^{0,\ell}_0([0, 1/2])$ invariance for $K_2 = M + \tau K_0$, $\ell \ge 2 \tau K_0$
   (`exists_opOq_invariance_threshold`).
4. Repaired Proposition 3 (`\label{p3}`, `proposition_3_reduced_contraction`,
   `proposition_3_reduced_contraction_explicit`) and its unique polynomial fixed point
   (`halfStroboscopicOq`, `halfStroboscopicOq_fixed`, `halfStroboscopicOq_unique`).

## Source correspondence

`vn_fm_jmj_arch.tex`:
* Section 4.2, Eq. `\eqref{2derf}`: `comp_deriv_bounds_of_contDiff`.
* Section 4.2, Lemma 2: `compDelayMap`, `lemma_2_comp_deriv_dist_le`.
* Section 4.2, Eq. `\eqref{last}`: `isClosed_polySubspaceHalf`, `ReducedC0LZeroFun`,
  `reducedIntegrand`, `opOqFun`, `opOqFun_mem_polySubspaceHalf`, `opOqOnFull`, `opOq`.
* Section 4.2, Proposition 3: `proposition_3_reduced_contraction`,
  `proposition_3_reduced_contraction_explicit`, `halfStroboscopicOq`.

## Formalization Notes

1. In Lemma 2, the paper writes `|(H ∘ W₁ - H ∘ W₂)'|₁` with a spurious outer prime on the LHS
   and omits absolute-value bars around `ε` on the RHS; `lemma_2_comp_deriv_dist_le` restores the
   first-derivative supremum norm `|H ∘ W₁ - H ∘ W₂|₁` and the `|ε|` factor.
2. In the proof of Proposition 3, the paper bounds the derivative supremum norm `d`
   by an interval integral `τ ∫_0^{1/2} |L_{q-1}(G_{w₁} - G_{w₂})(s)| ds`; the repaired proof
   bounds the pointwise supremum directly using `ε₀ * τ * ℓ * K₁ < 1` together with the
   $O(\log(q - 1) / (q - 1))$ decay of the Chebyshev interpolation error from Lemma 1 and Lemma 2.
-/

public section

open Filter Set Topology
open scoped NNReal Polynomial

namespace Papers.arxiv_2211_09914

/-! ### Delay-argument enclosure, Eq. (2derf), and repaired Lemma 2 -/

private lemma abs_mul_le_half {K₂ ε val : ℝ} (hK₂ : 0 < K₂) (hε : |ε| ≤ 1 / (2 * K₂))
    (hval : |val| ≤ K₂) : |ε * val| ≤ 1 / 2 := by
  rw [abs_mul]
  calc |ε| * |val| ≤ (1 / (2 * K₂)) * K₂ :=
        mul_le_mul hε hval (abs_nonneg val) (by positivity)
    _ = 1 / 2 := by field_simp [hK₂.ne']

private lemma delayArg_mem_Icc_hist {K₂ ε : ℝ} (hK₂ : 0 < K₂) (hε : |ε| ≤ 1 / (2 * K₂))
    {s val : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) (hval : |val| ≤ K₂) :
    s - 1 + ε * val ∈ Set.Icc (-3 / 2 : ℝ) 0 := by
  have habs := abs_le.mp (abs_mul_le_half hK₂ hε hval)
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

private lemma delayArg_mem_Ioo_hist {K₂ ε : ℝ} (hK₂ : 0 < K₂) (hε : |ε| ≤ 1 / (2 * K₂))
    {t val : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hval : |val| ≤ K₂) :
    t - 1 + ε * val ∈ Set.Ioo (-3 / 2 : ℝ) 0 := by
  have habs := abs_le.mp (abs_mul_le_half hK₂ hε hval)
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- **Second-order composition bounds** (Section 4.2, Eq. `\eqref{2derf}`): if $F \in C^2$ and
$z \in C([-3/2, 0], \mathbb{R})$ satisfies $|z| \le M$ and is $C^2$ on $(-3/2, 0)$ with
$|z'| \le z_1$ and $|z''| \le z_2$, then $\mathbf{H}(u) = F(z(u))$ is continuous on $[-3/2, 0]$,
$C^2$ on $(-3/2, 0)$, and satisfies $|\mathbf{H}'(u)| \le K_1 z_1$ and
$|\mathbf{H}''(u)| \le K_2^{\mathrm{der}} z_1^2 + K_1 z_2$. -/
theorem comp_deriv_bounds_of_contDiff {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {M z₁ z₂ : ℝ}
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hz_cd : ContDiffOn ℝ 2 (fun s ↦ zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s))
      (Set.Ioo (-3 / 2 : ℝ) 0))
    (hz₁ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
      |deriv (fun s ↦ zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s)) u| ≤ z₁)
    (hz₂ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
      |deriv (deriv (fun s ↦ zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s))) u| ≤ z₂) :
    let H : ℝ → ℝ := fun u ↦ F (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) u))
    ContinuousOn H (Set.Icc (-3 / 2 : ℝ) 0) ∧
      ContDiffOn ℝ 2 H (Set.Ioo (-3 / 2 : ℝ) 0) ∧
      (∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0, DifferentiableAt ℝ H u ∧ DifferentiableAt ℝ (deriv H) u) ∧
      (∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0, |deriv H u| ≤ supAbsOn M (deriv F) * z₁) ∧
      (∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
        |deriv (deriv H) u| ≤
          supAbsOn M (deriv (deriv F)) * z₁ ^ 2 + supAbsOn M (deriv F) * z₂) := by
  intro H
  let zExt : ℝ → ℝ := fun s ↦ zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s)
  have hH_cont : Continuous H := hF.continuous.comp
    (zIcc.continuous.comp
      (continuous_projIcc (a := (-3 / 2 : ℝ)) (b := (0 : ℝ)) (h := by norm_num)))
  have hH_cd : ContDiffOn ℝ 2 H (Set.Ioo (-3 / 2 : ℝ) 0) := hF.comp_contDiffOn hz_cd
  have hsplit_z := (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := (1 : ℕ∞))
    (f := zExt) isOpen_Ioo).mp hz_cd
  have hsplit_H := (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := (1 : ℕ∞))
    (f := H) isOpen_Ioo).mp hH_cd
  have hz_diff := hsplit_z.1
  have hz'_diff := hsplit_z.2.2.differentiableOn (by norm_num)
  have hF₁_cd : ContDiff ℝ 1 (deriv F) := hF.deriv'
  have hF_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hF₁_diff : Differentiable ℝ (deriv F) := hF₁_cd.differentiable (by norm_num)
  have hF₁_cont : Continuous (deriv F) := hF₁_cd.continuous
  have hF₂_cont : Continuous (deriv (deriv F)) := hF₁_cd.continuous_deriv (by norm_num)
  have hderiv1 : ∀ s ∈ Set.Ioo (-3 / 2 : ℝ) 0, deriv H s = deriv F (zExt s) * deriv zExt s := by
    intro s hs
    have hzd := (hz_diff.differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt
    exact ((hF_diff (zExt s)).hasDerivAt.comp s hzd).deriv
  refine ⟨hH_cont.continuousOn, hH_cd, fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · exact ⟨hsplit_H.1.differentiableAt (isOpen_Ioo.mem_nhds hu),
      (hsplit_H.2.2.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hu)⟩
  · rw [hderiv1 u hu, abs_mul]
    have hF1 : |deriv F (zExt u)| ≤ supAbsOn M (deriv F) := abs_le_supAbsOn hF₁_cont (hzM _)
    exact mul_le_mul hF1 (hz₁ u hu) (abs_nonneg _) (le_trans (abs_nonneg _) hF1)
  · have hev : deriv H =ᶠ[𝓝 u] fun s ↦ (deriv F ∘ zExt) s * deriv zExt s :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) hderiv1
    have hzd := (hz_diff.differentiableAt (isOpen_Ioo.mem_nhds hu)).hasDerivAt
    have hz'd := (hz'_diff.differentiableAt (isOpen_Ioo.mem_nhds hu)).hasDerivAt
    have hcomp := (hF₁_diff (zExt u)).hasDerivAt.comp u hzd
    have hprod := (hcomp.fun_mul hz'd).congr_of_eventuallyEq hev
    rw [hprod.deriv]
    have hF1_bd : |deriv F (zExt u)| ≤ supAbsOn M (deriv F) := abs_le_supAbsOn hF₁_cont (hzM _)
    have hF2_bd : |deriv (deriv F) (zExt u)| ≤ supAbsOn M (deriv (deriv F)) :=
      abs_le_supAbsOn hF₂_cont (hzM _)
    have hz1_sq : |deriv zExt u| ^ 2 ≤ z₁ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hz₁ u hu) 2
    calc |deriv (deriv F) (zExt u) * deriv zExt u * deriv zExt u +
          deriv F (zExt u) * deriv (deriv zExt) u|
        ≤ |deriv (deriv F) (zExt u) * deriv zExt u * deriv zExt u| +
            |deriv F (zExt u) * deriv (deriv zExt) u| := abs_add_le _ _
      _ = |deriv (deriv F) (zExt u)| * |deriv zExt u| ^ 2 +
            |deriv F (zExt u)| * |deriv (deriv zExt) u| := by
          rw [abs_mul, abs_mul, abs_mul, sq, mul_assoc]
      _ ≤ supAbsOn M (deriv (deriv F)) * z₁ ^ 2 + supAbsOn M (deriv F) * z₂ :=
          add_le_add (mul_le_mul hF2_bd hz1_sq (sq_nonneg _) (le_trans (abs_nonneg _) hF2_bd))
            (mul_le_mul hF1_bd (hz₂ u hu) (abs_nonneg _) (le_trans (abs_nonneg _) hF1_bd))

/-- Continuous composition map $t \mapsto \mathbf{H}(t - 1 + \varepsilon w(t))$ on $[0, 1/2]$
for $\mathbf{H} \in C([-3/2, 0], \mathbb{R})$ and $|w| \le K_2$ with
$|\varepsilon| \le 1 / (2 K_2)$. -/
noncomputable def compDelayMap (H : ℝ → ℝ) (hH : ContinuousOn H (Set.Icc (-3 / 2 : ℝ) 0))
    {z₀ K₂ L : ℝ} (hK₂ : 0 < K₂) {ε : ℝ} (hε : |ε| ≤ 1 / (2 * K₂))
    (w : C0LZeroFun z₀ K₂ L) : C(Set.Icc (0 : ℝ) (1 / 2), ℝ) where
  toFun t := H (t.1 - 1 + ε * w t)
  continuous_toFun :=
    hH.comp_continuous
      ((continuous_subtype_val.sub continuous_const).add
        (continuous_const.mul w.toContinuousMap.continuous))
      fun t ↦ delayArg_mem_Icc_hist hK₂ hε t.2 (w.abs_le t)

/-- Pointwise evaluation of `compDelayMap`. -/
@[simp, grind =]
theorem compDelayMap_apply (H : ℝ → ℝ) (hH : ContinuousOn H (Set.Icc (-3 / 2 : ℝ) 0))
    {z₀ K₂ L : ℝ} (hK₂ : 0 < K₂) {ε : ℝ} (hε : |ε| ≤ 1 / (2 * K₂))
    (w : C0LZeroFun z₀ K₂ L) (t : Set.Icc (0 : ℝ) (1 / 2)) :
    compDelayMap H hH hK₂ hε w t = H (t.1 - 1 + ε * w t) := by
  rfl

/-- **Repaired Lemma 2** (Section 4.2): for $\mathbf{H}$ continuous on $[-3/2, 0]$ and twice
differentiable on $(-3/2, 0)$ with $|\mathbf{H}'| \le k_1$, $|\mathbf{H}''| \le k_2$, and for
$w_1, w_2 \in \mathbf{C}^{0,L}_0([0, 1/2])$ with $|w_i| \le K_2$ and $|\varepsilon| \le 1/(2K_2)$,
$$|\mathbf{H} \circ W_1 - \mathbf{H} \circ W_2|_1 \le
  |\varepsilon| \left(\frac{(1 + |\varepsilon| L) k_2}{2} + k_1\right) \mathbf{d}(w_1, w_2).$$ -/
theorem lemma_2_comp_deriv_dist_le {z₀ K₂ L : ℝ} (hK₂ : 0 < K₂) {ε : ℝ}
    (hε : |ε| ≤ 1 / (2 * K₂)) (w₁ w₂ : C0LZeroFun z₀ K₂ L)
    (H : ℝ → ℝ) (hH_cont : ContinuousOn H (Set.Icc (-3 / 2 : ℝ) 0))
    (hH_diff₁ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0, DifferentiableAt ℝ H u)
    (hH_diff₂ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0, DifferentiableAt ℝ (deriv H) u)
    {k₁ k₂ : ℝ} (hk₁ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0, |deriv H u| ≤ k₁)
    (hk₂ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0, |deriv (deriv H) u| ≤ k₂) :
    let diffHW := compDelayMap H hH_cont hK₂ hε w₁ - compDelayMap H hH_cont hK₂ hε w₂
    diffHW ∈ C0LSet 0 (1 / 2) (by norm_num) (|ε| * ((1 + |ε| * L) * k₂ / 2 + k₁) * dist w₁ w₂) ∧
      derivSupNorm 0 (1 / 2) (by norm_num) diffHW ≤
        |ε| * ((1 + |ε| * L) * k₂ / 2 + k₁) * dist w₁ w₂ := by
  intro diffHW
  have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      DifferentiableAt ℝ (fun s ↦ diffHW (Set.projIcc 0 (1 / 2) (by norm_num) s)) t ∧
      |deriv (fun s ↦ diffHW (Set.projIcc 0 (1 / 2) (by norm_num) s)) t| ≤
        |ε| * ((1 + |ε| * L) * k₂ / 2 + k₁) * dist w₁ w₂ := by
    intro t ht
    let pIcc : ℝ → Set.Icc (0 : ℝ) (1 / 2) := Set.projIcc 0 (1 / 2) (by norm_num)
    let w₁Ext : ℝ → ℝ := fun s ↦ w₁.toContinuousMap (pIcc s)
    let w₂Ext : ℝ → ℝ := fun s ↦ w₂.toContinuousMap (pIcc s)
    let W₁ : ℝ → ℝ := fun s ↦ s - 1 + ε * w₁Ext s
    let W₂ : ℝ → ℝ := fun s ↦ s - 1 + ε * w₂Ext s
    have hw₁_mem := (mem_C0LSet_iff.mp w₁.mem_C0L) t ht
    have hw₂_mem := (mem_C0LSet_iff.mp w₂.mem_C0L) t ht
    have hW₁_deriv : HasDerivAt W₁ (1 + ε * deriv w₁Ext t) t := by
      simpa [W₁, w₁Ext] using
        ((hasDerivAt_id t).sub_const 1).fun_add (hw₁_mem.1.hasDerivAt.const_mul ε)
    have hW₂_deriv : HasDerivAt W₂ (1 + ε * deriv w₂Ext t) t := by
      simpa [W₂, w₂Ext] using
        ((hasDerivAt_id t).sub_const 1).fun_add (hw₂_mem.1.hasDerivAt.const_mul ε)
    let tIcc : Set.Icc (0 : ℝ) (1 / 2) := ⟨t, ht.1.le, ht.2.le⟩
    have htIcc : pIcc t = tIcc := Set.projIcc_of_mem (by norm_num) ⟨ht.1.le, ht.2.le⟩
    have hW₁_mem : W₁ t ∈ Set.Ioo (-3 / 2 : ℝ) 0 := by
      dsimp [W₁, w₁Ext]; rw [htIcc]; exact delayArg_mem_Ioo_hist hK₂ hε ht (w₁.abs_le tIcc)
    have hW₂_mem : W₂ t ∈ Set.Ioo (-3 / 2 : ℝ) 0 := by
      dsimp [W₂, w₂Ext]; rw [htIcc]; exact delayArg_mem_Ioo_hist hK₂ hε ht (w₂.abs_le tIcc)
    have hHW₁ := (hH_diff₁ (W₁ t) hW₁_mem).hasDerivAt.comp t hW₁_deriv
    have hHW₂ := (hH_diff₁ (W₂ t) hW₂_mem).hasDerivAt.comp t hW₂_deriv
    have hev : (fun s ↦ diffHW (pIcc s)) =ᶠ[𝓝 t] fun s ↦ H (W₁ s) - H (W₂ s) := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      have hps : (pIcc s).1 = s := by dsimp [pIcc]; rw [Set.projIcc_of_mem (by norm_num) hs]
      change compDelayMap H hH_cont hK₂ hε w₁ (pIcc s) -
          compDelayMap H hH_cont hK₂ hε w₂ (pIcc s) = H (W₁ s) - H (W₂ s)
      rw [compDelayMap_apply, compDelayMap_apply, hps]
    have hdiff_deriv := (hHW₁.sub hHW₂).congr_of_eventuallyEq hev
    refine ⟨hdiff_deriv.differentiableAt, ?_⟩
    rw [hdiff_deriv.deriv, show deriv H (W₁ t) * (1 + ε * deriv w₁Ext t) -
        deriv H (W₂ t) * (1 + ε * deriv w₂Ext t) =
      (1 + ε * deriv w₁Ext t) * (deriv H (W₁ t) - deriv H (W₂ t)) +
        ((1 + ε * deriv w₁Ext t) - (1 + ε * deriv w₂Ext t)) * deriv H (W₂ t) by ring]
    have hW₁'_bd : |1 + ε * deriv w₁Ext t| ≤ 1 + |ε| * L := by
      have hm : |ε * deriv w₁Ext t| ≤ |ε| * L := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw₁_mem.2 (abs_nonneg _)
      exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    have hW_diff : |W₁ t - W₂ t| ≤ |ε| * ((1 / 2 : ℝ) * dist w₁ w₂) := by
      have hsub : W₁ t - W₂ t = ε * (w₁ tIcc - w₂ tIcc) := by
        dsimp [W₁, W₂, w₁Ext, w₂Ext]; rw [htIcc]; ring
      rw [hsub, abs_mul]
      exact mul_le_mul_of_nonneg_left (C0LZeroFun.abs_sub_le_half_dist w₁ w₂ tIcc) (abs_nonneg _)
    have hmv : |deriv H (W₁ t) - deriv H (W₂ t)| ≤ k₂ * |W₁ t - W₂ t| := by
      simpa [Real.norm_eq_abs] using (convex_Ioo (-3 / 2 : ℝ) 0).norm_image_sub_le_of_norm_deriv_le
        (fun u hu ↦ hH_diff₂ u hu) (fun u hu ↦ by simpa [Real.norm_eq_abs] using hk₂ u hu)
        hW₂_mem hW₁_mem
    have hd'_bd : |(1 + ε * deriv w₁Ext t) - (1 + ε * deriv w₂Ext t)| ≤ |ε| * dist w₁ w₂ := by
      have hsub : (1 + ε * deriv w₁Ext t) - (1 + ε * deriv w₂Ext t) =
          ε * (deriv w₁Ext t - deriv w₂Ext t) := by ring
      rw [hsub, abs_mul, ← C0LZeroFun.deriv_sub w₁ w₂ ht]
      exact mul_le_mul_of_nonneg_left ((C0LZeroFun.dist_le_iff w₁ w₂).mp le_rfl t ht) (abs_nonneg _)
    have hk₁_bd : |deriv H (W₂ t)| ≤ k₁ := hk₁ (W₂ t) hW₂_mem
    have hk₂_nn : 0 ≤ k₂ := le_trans (abs_nonneg _) (hk₂ (W₂ t) hW₂_mem)
    have hL_nn : 0 ≤ L := le_trans (abs_nonneg _) hw₁_mem.2
    have hterm1 : |(1 + ε * deriv w₁Ext t) * (deriv H (W₁ t) - deriv H (W₂ t))| ≤
        (1 + |ε| * L) * (k₂ * (|ε| * ((1 / 2 : ℝ) * dist w₁ w₂))) := by
      rw [abs_mul]
      exact mul_le_mul hW₁'_bd (hmv.trans (mul_le_mul_of_nonneg_left hW_diff hk₂_nn))
        (abs_nonneg _) (by positivity)
    have hterm2 : |((1 + ε * deriv w₁Ext t) - (1 + ε * deriv w₂Ext t)) * deriv H (W₂ t)| ≤
        (|ε| * dist w₁ w₂) * k₁ := by
      rw [abs_mul]
      exact mul_le_mul hd'_bd hk₁_bd (abs_nonneg _) (mul_nonneg (abs_nonneg _) dist_nonneg)
    calc |(1 + ε * deriv w₁Ext t) * (deriv H (W₁ t) - deriv H (W₂ t)) +
          ((1 + ε * deriv w₁Ext t) - (1 + ε * deriv w₂Ext t)) * deriv H (W₂ t)|
        ≤ |(1 + ε * deriv w₁Ext t) * (deriv H (W₁ t) - deriv H (W₂ t))| +
            |((1 + ε * deriv w₁Ext t) - (1 + ε * deriv w₂Ext t)) * deriv H (W₂ t)| :=
          abs_add_le _ _
      _ ≤ (1 + |ε| * L) * (k₂ * (|ε| * ((1 / 2 : ℝ) * dist w₁ w₂))) +
            (|ε| * dist w₁ w₂) * k₁ := add_le_add hterm1 hterm2
      _ = |ε| * ((1 + |ε| * L) * k₂ / 2 + k₁) * dist w₁ w₂ := by ring
  refine ⟨mem_C0LSet_iff.mpr hpt, derivSupNorm_le (by norm_num) fun t ht ↦ (hpt t ht).2⟩

/-! ### Closedness of `polySubspaceHalf q` and completeness of `ReducedC0LZeroFun` -/

/-- Exact fixed-point characterization `polySubspaceHalf q = { f | chebyshevInterpOp q f = f }`
for `q ≥ 1`. -/
theorem polySubspaceHalf_eq_fixed {q : ℕ} (hq : 1 ≤ q) :
    polySubspaceHalf q = { f : C(Set.Icc (0 : ℝ) (1 / 2), ℝ) | chebyshevInterpOp q f = f } := by
  ext f
  rw [mem_polySubspaceHalf_iff]
  constructor
  · rintro ⟨p, _, hpdeg, rfl⟩
    exact chebyshevInterpOp_toContinuousMapOn_eq_self hq hpdeg
  · intro hfix
    change chebyshevInterpOp q f = f at hfix
    rw [← hfix]
    exact mem_polySubspaceHalf_iff.mp (chebyshevInterpOp_mem_polySubspaceHalf q f)

/-- **Closedness of the polynomial subspace** $\mathbf{P}_q[t]$ in $C([0, 1/2], \mathbb{R})$
for $q \ge 1$. -/
theorem isClosed_polySubspaceHalf {q : ℕ} (hq : 1 ≤ q) : IsClosed (polySubspaceHalf q) := by
  rw [polySubspaceHalf_eq_fixed hq]
  exact isClosed_eq (chebyshevInterpOp q).continuous continuous_id

private lemma isClosed_polySubspaceHalf_all (q : ℕ) : IsClosed (polySubspaceHalf q) := by
  rcases q with _ | n
  · have hzero : polySubspaceHalf 0 = {(0 : C(Set.Icc (0 : ℝ) (1 / 2), ℝ))} := by
      ext f
      rw [mem_polySubspaceHalf_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨p, hp0, _, rfl⟩; rw [hp0 rfl]; ext t; simp
      · rintro rfl; exact ⟨0, fun _ ↦ rfl, by simp, by ext t; simp⟩
    rw [hzero]; exact isClosed_singleton
  · exact isClosed_polySubspaceHalf (Nat.succ_pos n)

/-- Continuity of the canonical inclusion `C0LZeroFun z₀ K₂ ℓ → C([0, 1/2], ℝ)`, proved from
`‖f - g‖ ≤ (1 / 2) * dist f g`. -/
theorem C0LZeroFun.continuous_toContinuousMap (z₀ K₂ ℓ : ℝ) :
    Continuous (fun f : C0LZeroFun z₀ K₂ ℓ ↦ f.toContinuousMap) :=
  (LipschitzWith.of_dist_le_mul (K := (1 / 2 : ℝ≥0)) fun f g ↦ by
    rw [dist_eq_norm]; simpa using C0LZeroFun.norm_sub_le_half_dist f g).continuous

/-- The subset of `C0LZeroFun z₀ K₂ ℓ` consisting of polynomials of degree $\le q - 1$. -/
def reducedC0LZeroSet (z₀ K₂ ℓ : ℝ) (q : ℕ) : Set (C0LZeroFun z₀ K₂ ℓ) :=
  { f | f.toContinuousMap ∈ polySubspaceHalf q }

/-- Membership unfolding for `reducedC0LZeroSet`. -/
@[simp, grind =]
theorem mem_reducedC0LZeroSet_iff {z₀ K₂ ℓ : ℝ} {q : ℕ} {f : C0LZeroFun z₀ K₂ ℓ} :
    f ∈ reducedC0LZeroSet z₀ K₂ ℓ q ↔ f.toContinuousMap ∈ polySubspaceHalf q :=
  Iff.rfl

/-- `reducedC0LZeroSet z₀ K₂ ℓ q` is closed in `C0LZeroFun z₀ K₂ ℓ`. -/
theorem isClosed_reducedC0LZeroSet (z₀ K₂ ℓ : ℝ) (q : ℕ) :
    IsClosed (reducedC0LZeroSet z₀ K₂ ℓ q) :=
  (isClosed_polySubspaceHalf_all q).preimage (C0LZeroFun.continuous_toContinuousMap z₀ K₂ ℓ)

/-- The reduced polynomial function space $\mathbf{P}_q[t] \cap \mathbf{C}^{0,\ell}_0([0, 1/2])$
as a closed metric subtype of `C0LZeroFun z₀ K₂ ℓ`. -/
@[expose] def ReducedC0LZeroFun (z₀ K₂ ℓ : ℝ) (q : ℕ) : Type :=
  { f : C0LZeroFun z₀ K₂ ℓ // f.toContinuousMap ∈ polySubspaceHalf q }

noncomputable instance instMetricSpaceReducedC0LZeroFun (z₀ K₂ ℓ : ℝ) (q : ℕ) :
    MetricSpace (ReducedC0LZeroFun z₀ K₂ ℓ q) :=
  Subtype.metricSpace

noncomputable instance instCompleteSpaceReducedC0LZeroFun (z₀ K₂ ℓ : ℝ) (q : ℕ) :
    CompleteSpace (ReducedC0LZeroFun z₀ K₂ ℓ q) :=
  (isClosed_reducedC0LZeroSet z₀ K₂ ℓ q).completeSpace_coe

instance instCoeFunReducedC0LZeroFun (z₀ K₂ ℓ : ℝ) (q : ℕ) :
    CoeFun (ReducedC0LZeroFun z₀ K₂ ℓ q) (fun _ ↦ Set.Icc (0 : ℝ) (1 / 2) → ℝ) where
  coe w := w.1

/-- Pointwise evaluation unfolding for `ReducedC0LZeroFun`. -/
theorem ReducedC0LZeroFun.coe_apply {z₀ K₂ ℓ : ℝ} {q : ℕ} (w : ReducedC0LZeroFun z₀ K₂ ℓ q)
    (t : Set.Icc (0 : ℝ) (1 / 2)) :
    (w : Set.Icc (0 : ℝ) (1 / 2) → ℝ) t = w.1.toContinuousMap t := by
  rfl

/-- Extensionality on `ReducedC0LZeroFun`. -/
@[ext]
theorem ReducedC0LZeroFun.ext {z₀ K₂ ℓ : ℝ} {q : ℕ} {w₁ w₂ : ReducedC0LZeroFun z₀ K₂ ℓ q}
    (h : w₁.1 = w₂.1) : w₁ = w₂ :=
  Subtype.ext h

/-- Subtype distance identity `dist w₁ w₂ = dist w₁.1 w₂.1`. -/
theorem ReducedC0LZeroFun.dist_def {z₀ K₂ ℓ : ℝ} {q : ℕ} (w₁ w₂ : ReducedC0LZeroFun z₀ K₂ ℓ q) :
    dist w₁ w₂ = dist w₁.1 w₂.1 := by
  rfl

/-- Constant inhabitant of `ReducedC0LZeroFun z₀ K₂ ℓ q` when `1 ≤ q`, `0 ≤ ℓ`, and
`|z₀| ≤ K₂`. -/
noncomputable def constReducedC0LZeroFun {z₀ K₂ ℓ : ℝ} {q : ℕ} (hq : 1 ≤ q) (hℓ : 0 ≤ ℓ)
    (hz₀ : |z₀| ≤ K₂) : ReducedC0LZeroFun z₀ K₂ ℓ q :=
  ⟨{ toContinuousMap := ContinuousMap.const (Set.Icc (0 : ℝ) (1 / 2)) z₀
     mem_C0L := const_mem_C0LSet (by norm_num) hℓ z₀
     map_zero' := rfl
     abs_le' := fun _ ↦ hz₀ },
    mem_polySubspaceHalf_iff.mpr
      ⟨Polynomial.C z₀, fun h0 ↦ absurd h0 (by omega), by simp, by ext t; simp⟩⟩

/-! ### The reduced operator $\mathbb{O}_{z,q}$ and polynomial invariance -/

/-- The nonlinear delay composition integrand $G_w(t) = F(z(t - 1 + \varepsilon w(t)))$ on
$[0, 1/2]$ (clamped outside $[-3/2, 0]$). -/
noncomputable def reducedIntegrand (F : ℝ → ℝ) (hF : Continuous F) (ε : ℝ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) :
    C(Set.Icc (0 : ℝ) (1 / 2), ℝ) where
  toFun t := F (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) (t.1 - 1 + ε * w t)))
  continuous_toFun :=
    hF.comp (zIcc.continuous.comp
      ((continuous_projIcc (a := (-3 / 2 : ℝ)) (b := (0 : ℝ)) (h := by norm_num)).comp
        ((continuous_subtype_val.sub continuous_const).add (continuous_const.mul w.continuous))))

/-- Pointwise evaluation of `reducedIntegrand`. -/
@[simp, grind =]
theorem reducedIntegrand_apply (F : ℝ → ℝ) (hF : Continuous F) (ε : ℝ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ))
    (t : Set.Icc (0 : ℝ) (1 / 2)) :
    reducedIntegrand F hF ε zIcc w t =
      F (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) (t.1 - 1 + ε * w t))) := by
  rfl

/-- Underlying continuous-function formula for $\mathbb{O}_{z,q}$ from Eq. `\eqref{last}`:
$\mathbb{O}_{z,q}(w)(t) = w(0) + \tau \int_0^t \mathcal{L}_{q-1}(G_w)(s)\,ds$. -/
noncomputable def opOqFun (F : ℝ → ℝ) (hF : Continuous F) (q : ℕ) (τ ε : ℝ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) :
    C(Set.Icc (0 : ℝ) (1 / 2), ℝ) where
  toFun t := w ⟨0, by norm_num⟩ + τ * ∫ s in (0 : ℝ)..t.1,
    chebyshevInterpOp (q - 1) (reducedIntegrand F hF ε zIcc w)
      (Set.projIcc 0 (1 / 2) (by norm_num) s)
  continuous_toFun := by
    have hg : Continuous (fun s : ℝ ↦
        chebyshevInterpOp (q - 1) (reducedIntegrand F hF ε zIcc w)
          (Set.projIcc 0 (1 / 2) (by norm_num) s)) :=
      (chebyshevInterpOp (q - 1) (reducedIntegrand F hF ε zIcc w)).continuous.comp
        continuous_projIcc
    exact continuous_const.add (continuous_const.mul (continuous_iff_continuousAt.mpr fun t ↦
      ((hg.integral_hasStrictDerivAt 0 t.1).hasDerivAt.continuousAt).comp
        continuous_subtype_val.continuousAt))

/-- Pointwise evaluation of `opOqFun`. -/
@[simp, grind =]
theorem opOqFun_apply (F : ℝ → ℝ) (hF : Continuous F) (q : ℕ) (τ ε : ℝ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ))
    (t : Set.Icc (0 : ℝ) (1 / 2)) :
    opOqFun F hF q τ ε zIcc w t =
      w ⟨0, by norm_num⟩ + τ * ∫ s in (0 : ℝ)..t.1,
        chebyshevInterpOp (q - 1) (reducedIntegrand F hF ε zIcc w)
          (Set.projIcc 0 (1 / 2) (by norm_num) s) := by
  rfl

/-- Initial value `opOqFun ... w 0 = w 0`. -/
theorem opOqFun_zero (F : ℝ → ℝ) (hF : Continuous F) (q : ℕ) (τ ε : ℝ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) :
    opOqFun F hF q τ ε zIcc w ⟨0, by norm_num⟩ = w ⟨0, by norm_num⟩ := by
  simp [opOqFun_apply]

/-- Interior derivative formula for `opOqFun` on `(0, 1/2)` (extended via interval projection).
-/
theorem hasDerivAt_opOqFun (F : ℝ → ℝ) (hF : Continuous F) (q : ℕ) (τ ε : ℝ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt
      (fun u ↦ opOqFun F hF q τ ε zIcc w (Set.projIcc 0 (1 / 2) (by norm_num) u))
      (τ * chebyshevInterpOp (q - 1) (reducedIntegrand F hF ε zIcc w)
        ⟨t, ht.1.le, ht.2.le⟩) t := by
  let g : ℝ → ℝ := fun s ↦ chebyshevInterpOp (q - 1) (reducedIntegrand F hF ε zIcc w)
    (Set.projIcc 0 (1 / 2) (by norm_num) s)
  have hg : Continuous g :=
    (chebyshevInterpOp (q - 1) (reducedIntegrand F hF ε zIcc w)).continuous.comp continuous_projIcc
  have hraw : HasDerivAt (fun u : ℝ ↦ w ⟨0, by norm_num⟩ + τ * ∫ s in (0 : ℝ)..u, g s)
      (τ * g t) t :=
    ((hg.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul τ).const_add (w ⟨0, by norm_num⟩)
  have hev : (fun u ↦ opOqFun F hF q τ ε zIcc w (Set.projIcc 0 (1 / 2) (by norm_num) u)) =ᶠ[𝓝 t]
      (fun u : ℝ ↦ w ⟨0, by norm_num⟩ + τ * ∫ s in (0 : ℝ)..u, g s) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
    rw [opOqFun_apply, Set.projIcc_of_mem (by norm_num) hu]
  have hgt : g t = chebyshevInterpOp (q - 1) (reducedIntegrand F hF ε zIcc w)
      ⟨t, ht.1.le, ht.2.le⟩ := by
    dsimp [g]; rw [Set.projIcc_of_mem (by norm_num) ⟨ht.1.le, ht.2.le⟩]
  exact hgt ▸ hraw.congr_of_eventuallyEq hev

private noncomputable def polyAntideriv (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)

private lemma polyAntideriv_natDegree_le (p : ℝ[X]) :
    (polyAntideriv p).natDegree ≤ p.natDegree + 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  have hk_le : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by simpa using Nat.succ_le_succ hk_le)

private lemma polyAntideriv_eval_zero (p : ℝ[X]) : (polyAntideriv p).eval 0 = 0 := by
  simp [polyAntideriv, Polynomial.eval_finsetSum]

private lemma polyAntideriv_hasDerivAt (p : ℝ[X]) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (polyAntideriv p).eval x) (p.eval t) t := by
  have hsum : HasDerivAt (fun x : ℝ ↦ ∑ k ∈ Finset.range (p.natDegree + 1),
      (p.coeff k / ((k : ℝ) + 1)) * x ^ (k + 1))
      (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * t ^ k) t := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    refine ((hasDerivAt_pow (k + 1) t).const_mul (p.coeff k / ((k : ℝ) + 1))).congr_deriv ?_
    push_cast; field_simp [hk_ne]
  have heq : (fun x : ℝ ↦ (polyAntideriv p).eval x) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range (p.natDegree + 1),
        (p.coeff k / ((k : ℝ) + 1)) * x ^ (k + 1) := by
    ext x; simp [polyAntideriv, Polynomial.eval_finsetSum]
  rw [heq, Polynomial.eval_eq_sum_range]
  exact hsum

/-- Polynomial subspace preservation: for `q ≥ 2`, `opOqFun` always outputs a polynomial of
degree `≤ q - 1` (`polySubspaceHalf q`). -/
theorem opOqFun_mem_polySubspaceHalf (F : ℝ → ℝ) (hF : Continuous F) {q : ℕ} (hq : 2 ≤ q)
    (τ ε : ℝ) (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) :
    opOqFun F hF q τ ε zIcc w ∈ polySubspaceHalf q := by
  let p : ℝ[X] := chebyshevInterpPoly (q - 1) (reducedIntegrand F hF ε zIcc w)
  let Q : ℝ[X] := Polynomial.C (w ⟨0, by norm_num⟩) + Polynomial.C τ * polyAntideriv p
  have hp_deg : p.natDegree ≤ (q - 1) - 1 := natDegree_chebyshevInterpPoly_le (q - 1) _
  have hQ_deg : Q.natDegree ≤ q - 1 := (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
    ((Polynomial.natDegree_C_mul_le _ _).trans ((polyAntideriv_natDegree_le p).trans (by omega))))
  rw [mem_polySubspaceHalf_iff]
  refine ⟨Q, fun h0 ↦ absurd h0 (by omega), hQ_deg, ?_⟩
  ext t
  rw [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply, opOqFun_apply]
  have hint_eq : (∫ s in (0 : ℝ)..t.1,
      chebyshevInterpOp (q - 1) (reducedIntegrand F hF ε zIcc w)
        (Set.projIcc 0 (1 / 2) (by norm_num) s)) = ∫ s in (0 : ℝ)..t.1, p.eval s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le t.2.1] at hs
    rw [Set.projIcc_of_mem (by norm_num) ⟨hs.1, hs.2.trans t.2.2⟩, chebyshevInterpOp_apply_eq_eval]
  have hint_ftc : ∫ s in (0 : ℝ)..t.1, p.eval s = (polyAntideriv p).eval t.1 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ polyAntideriv_hasDerivAt p x) (p.continuous.intervalIntegrable 0 t.1)
    rwa [polyAntideriv_eval_zero, sub_zero] at hftc
  rw [hint_eq, hint_ftc]; dsimp [Q]; simp

/-- Invariance of `C0LZeroSet` under `opOqFun` whenever the Chebyshev interpolation error on
`reducedIntegrand` is at most `supAbsOn M F`, `2 * τ * supAbsOn M F ≤ ℓ`, and `|zIcc| ≤ M`. -/
theorem opOqFun_mem_C0LZeroSet_of_error_le (F : ℝ → ℝ) (hF : Continuous F) {q : ℕ}
    {τ ε M ℓ : ℝ} (hτ : 0 < τ) (hM : 0 ≤ M) (hℓ : 2 * τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ)
    (herr : ‖chebyshevInterpOp (q - 1) (reducedIntegrand F hF ε zIcc w.toContinuousMap) -
      reducedIntegrand F hF ε zIcc w.toContinuousMap‖ ≤ supAbsOn M F) :
    opOqFun F hF q τ ε zIcc w.toContinuousMap ∈
      C0LZeroSet (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ := by
  let LqG := chebyshevInterpOp (q - 1) (reducedIntegrand F hF ε zIcc w.toContinuousMap)
  have hLqG_bd : ∀ s : Set.Icc (0 : ℝ) (1 / 2), |LqG s| ≤ 2 * supAbsOn M F := fun s ↦ by
    have hdiff : |LqG s - reducedIntegrand F hF ε zIcc w.toContinuousMap s| ≤ supAbsOn M F := by
      have hnorm := ContinuousMap.norm_coe_le_norm
        (LqG - reducedIntegrand F hF ε zIcc w.toContinuousMap) s
      rw [Real.norm_eq_abs, ContinuousMap.sub_apply] at hnorm
      exact hnorm.trans herr
    have hG_bd : |reducedIntegrand F hF ε zIcc w.toContinuousMap s| ≤ supAbsOn M F := by
      rw [reducedIntegrand_apply]; exact abs_le_supAbsOn hF (hzM _)
    calc |LqG s| = |(LqG s - reducedIntegrand F hF ε zIcc w.toContinuousMap s) +
          reducedIntegrand F hF ε zIcc w.toContinuousMap s| := by ring_nf
      _ ≤ |LqG s - reducedIntegrand F hF ε zIcc w.toContinuousMap s| +
            |reducedIntegrand F hF ε zIcc w.toContinuousMap s| := abs_add_le _ _
      _ ≤ supAbsOn M F + supAbsOn M F := add_le_add hdiff hG_bd
      _ = 2 * supAbsOn M F := by ring
  refine mem_C0LZeroSet_iff.mpr ⟨mem_C0LSet_iff.mpr fun t ht ↦ ?_, ?_, fun t ↦ ?_⟩
  · have hd := hasDerivAt_opOqFun F hF q τ ε zIcc w.toContinuousMap ht
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv, abs_mul, abs_of_pos hτ]
    calc τ * |LqG ⟨t, ht.1.le, ht.2.le⟩| ≤ τ * (2 * supAbsOn M F) :=
          mul_le_mul_of_nonneg_left (hLqG_bd ⟨t, ht.1.le, ht.2.le⟩) hτ.le
      _ ≤ ℓ := by linarith
  · simp
  · rw [opOqFun_apply]
    have hz0 : |w ⟨0, by norm_num⟩| ≤ M := by simpa [w.map_zero'] using hzM ⟨0, by norm_num⟩
    have hcont_LqG : Continuous (fun s : ℝ ↦ LqG (Set.projIcc 0 (1 / 2) (by norm_num) s)) :=
      LqG.continuous.comp continuous_projIcc
    have hint_bd : |∫ s in (0 : ℝ)..t.1, LqG (Set.projIcc 0 (1 / 2) (by norm_num) s)| ≤
        (2 * supAbsOn M F) * t.1 := by
      refine (intervalIntegral.abs_integral_le_integral_abs t.2.1 (μ := MeasureTheory.volume)
        (f := fun s ↦ LqG (Set.projIcc 0 (1 / 2) (by norm_num) s))).trans ?_
      have hmono := intervalIntegral.integral_mono_on t.2.1 (hcont_LqG.abs.intervalIntegrable 0 t.1)
        (intervalIntegrable_const (μ := MeasureTheory.volume)) fun s _ ↦ hLqG_bd _
      exact hmono.trans_eq (by simp [smul_eq_mul]; ring)
    have hK₀_nn : 0 ≤ supAbsOn M F := supAbsOn_nonneg hM F
    have ht_bd : τ * ((2 * supAbsOn M F) * t.1) ≤ τ * supAbsOn M F := by
      calc τ * ((2 * supAbsOn M F) * t.1) ≤ τ * ((2 * supAbsOn M F) * (1 / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t.2.2 (by positivity)) hτ.le
        _ = τ * supAbsOn M F := by ring
    calc |w ⟨0, by norm_num⟩ + τ * ∫ s in (0 : ℝ)..t.1,
          LqG (Set.projIcc 0 (1 / 2) (by norm_num) s)|
        ≤ |w ⟨0, by norm_num⟩| + |τ * ∫ s in (0 : ℝ)..t.1,
            LqG (Set.projIcc 0 (1 / 2) (by norm_num) s)| := abs_add_le _ _
      _ ≤ M + τ * ((2 * supAbsOn M F) * t.1) := by
          rw [abs_mul, abs_of_pos hτ]
          exact add_le_add hz0 (mul_le_mul_of_nonneg_left hint_bd hτ.le)
      _ ≤ M + τ * supAbsOn M F := by linarith

private lemma reducedIntegrand_mem_C0LSet {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {τ ε M ℓ : ℝ}
    (hτ : 0 < τ) (hM : 0 ≤ M) (hℓ : 2 * τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzL : zIcc ∈ C0LSet (-3 / 2 : ℝ) 0 (by norm_num) ℓ)
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hK₂ : 0 < M + τ * supAbsOn M F) (hε : |ε| ≤ 1 / (2 * (M + τ * supAbsOn M F)))
    (w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ) :
    reducedIntegrand F hF.continuous ε zIcc w.toContinuousMap ∈
      C0LSet 0 (1 / 2) (by norm_num)
        (supAbsOn M (deriv F) * ℓ * (1 + ℓ / (2 * (M + τ * supAbsOn M F)))) := by
  have hK₀_nn : 0 ≤ supAbsOn M F := supAbsOn_nonneg hM F
  have hℓ_nn : 0 ≤ ℓ := le_trans (by positivity) hℓ
  have hK₁_nn : 0 ≤ supAbsOn M (deriv F) := supAbsOn_nonneg hM (deriv F)
  have hF_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hF₁_cont : Continuous (deriv F) := hF.continuous_deriv (by norm_num)
  rw [mem_C0LSet_iff]
  intro t ht
  let pIcc0 : ℝ → Set.Icc (0 : ℝ) (1 / 2) := Set.projIcc 0 (1 / 2) (by norm_num)
  let pIccZ : ℝ → Set.Icc (-3 / 2 : ℝ) 0 := Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num)
  let wExt : ℝ → ℝ := fun s ↦ w.toContinuousMap (pIcc0 s)
  let W : ℝ → ℝ := fun s ↦ s - 1 + ε * wExt s
  let zExt : ℝ → ℝ := fun u ↦ zIcc (pIccZ u)
  have hw_mem := (mem_C0LSet_iff.mp w.mem_C0L) t ht
  have hW_deriv : HasDerivAt W (1 + ε * deriv wExt t) t := by
    simpa [W, wExt] using ((hasDerivAt_id t).sub_const 1).fun_add (hw_mem.1.hasDerivAt.const_mul ε)
  let tIcc : Set.Icc (0 : ℝ) (1 / 2) := ⟨t, ht.1.le, ht.2.le⟩
  have htIcc : pIcc0 t = tIcc := Set.projIcc_of_mem (by norm_num) ⟨ht.1.le, ht.2.le⟩
  have hW_mem : W t ∈ Set.Ioo (-3 / 2 : ℝ) 0 := by
    dsimp [W, wExt]; rw [htIcc]; exact delayArg_mem_Ioo_hist hK₂ hε ht (w.abs_le tIcc)
  have hz_mem := (mem_C0LSet_iff.mp hzL) (W t) hW_mem
  have hcomp := ((hF_diff (zExt (W t))).hasDerivAt.comp t (hz_mem.1.hasDerivAt.comp t hW_deriv))
  have hev : (fun s ↦ reducedIntegrand F hF.continuous ε zIcc w.toContinuousMap (pIcc0 s)) =ᶠ[𝓝 t]
      fun s ↦ F (zExt (W s)) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    have hps : (pIcc0 s).1 = s := by dsimp [pIcc0]; rw [Set.projIcc_of_mem (by norm_num) hs]
    rw [reducedIntegrand_apply, hps]
  have hfinal := hcomp.congr_of_eventuallyEq hev
  refine ⟨hfinal.differentiableAt, ?_⟩
  rw [hfinal.deriv, abs_mul, abs_mul]
  have hF1_bd : |deriv F (zExt (W t))| ≤ supAbsOn M (deriv F) :=
    abs_le_supAbsOn hF₁_cont (hzM (pIccZ (W t)))
  have hW'_bd : |1 + ε * deriv wExt t| ≤ 1 + ℓ / (2 * (M + τ * supAbsOn M F)) := by
    have hm : |ε * deriv wExt t| ≤ ℓ / (2 * (M + τ * supAbsOn M F)) := by
      rw [abs_mul]
      calc |ε| * |deriv wExt t| ≤ (1 / (2 * (M + τ * supAbsOn M F))) * ℓ :=
            mul_le_mul hε hw_mem.2 (abs_nonneg _) (by positivity)
        _ = ℓ / (2 * (M + τ * supAbsOn M F)) := by ring
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  calc |deriv F (zExt (W t))| * (|deriv zExt (W t)| * |1 + ε * deriv wExt t|)
      ≤ supAbsOn M (deriv F) * (ℓ * (1 + ℓ / (2 * (M + τ * supAbsOn M F)))) :=
        mul_le_mul hF1_bd (mul_le_mul hz_mem.2 hW'_bd (abs_nonneg _) hℓ_nn) (by positivity) hK₁_nn
    _ = supAbsOn M (deriv F) * ℓ * (1 + ℓ / (2 * (M + τ * supAbsOn M F))) := by ring

/-- **Uniform polynomial-order threshold for self-map invariance** (Section 4.2): under
`F ∈ C¹`, `τ > 0`, `M > 0`, `2 * τ * K₀ ≤ ℓ`, `zIcc ∈ C0LSet (-3/2) 0 _ ℓ` with `|zIcc| ≤ M`,
there exists `q₀ ≥ 2` (handling both `K₀ > 0` via Corollary 1 and `K₀ = 0` directly) such that for
all `q ≥ q₀`, `|ε| ≤ 1 / (2 * (M + τ * K₀))`, and `w ∈ C0LZeroFun`, `opOqFun ... w` lies in
`C0LZeroSet (zIcc 0) (M + τ * K₀) ℓ`. -/
theorem exists_opOq_invariance_threshold (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) {τ M ℓ : ℝ}
    (hτ : 0 < τ) (hM : 0 < M) (hℓ : 2 * τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzL : zIcc ∈ C0LSet (-3 / 2 : ℝ) 0 (by norm_num) ℓ)
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M) :
    ∃ q₀ : ℕ, 2 ≤ q₀ ∧ ∀ q : ℕ, q₀ ≤ q → ∀ ε : ℝ,
      |ε| ≤ 1 / (2 * (M + τ * supAbsOn M F)) →
      ∀ w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ,
        ‖chebyshevInterpOp (q - 1) (reducedIntegrand F hF.continuous ε zIcc w.toContinuousMap) -
            reducedIntegrand F hF.continuous ε zIcc w.toContinuousMap‖ ≤ supAbsOn M F ∧
          opOqFun F hF.continuous q τ ε zIcc w.toContinuousMap ∈
            C0LZeroSet (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ := by
  let K₀ := supAbsOn M F
  have hK₀_nn : 0 ≤ K₀ := supAbsOn_nonneg hM.le F
  have hK₂ : 0 < M + τ * K₀ := by positivity
  rcases eq_or_lt_of_le hK₀_nn with hK₀_zero | hK₀_pos
  · refine ⟨2, le_rfl, fun q hq ε _ w ↦ ?_⟩
    have hG_zero : reducedIntegrand F hF.continuous ε zIcc w.toContinuousMap = 0 := by
      ext t
      rw [ContinuousMap.zero_apply, reducedIntegrand_apply]
      have hbd : |F (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num)
          (t.1 - 1 + ε * w.toContinuousMap t)))| ≤ K₀ :=
        abs_le_supAbsOn hF.continuous
          (hzM (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) (t.1 - 1 + ε * w.toContinuousMap t)))
      rwa [← hK₀_zero, abs_nonpos_iff] at hbd
    have herr : ‖chebyshevInterpOp (q - 1)
          (reducedIntegrand F hF.continuous ε zIcc w.toContinuousMap) -
          reducedIntegrand F hF.continuous ε zIcc w.toContinuousMap‖ ≤ K₀ := by
      rw [hG_zero, map_zero, sub_self, norm_zero]; exact hK₀_nn
    exact ⟨herr, opOqFun_mem_C0LZeroSet_of_error_le F hF.continuous hτ hM.le hℓ zIcc hzM w herr⟩
  · let L_G : ℝ := max 1 (supAbsOn M (deriv F) * ℓ * (1 + ℓ / (2 * (M + τ * K₀))))
    have hL_G_pos : 0 < L_G := by positivity
    obtain ⟨q₀, hq₀, hcor⟩ := corollary_1_uniform_bound hL_G_pos hK₀_pos
    refine ⟨q₀ + 1, by omega, fun q hq ε hε w ↦ ?_⟩
    have hG_mem : reducedIntegrand F hF.continuous ε zIcc w.toContinuousMap ∈
        C0LSet 0 (1 / 2) (by norm_num) L_G := by
      have hm := reducedIntegrand_mem_C0LSet hF hτ hM.le hℓ zIcc hzL hzM hK₂ hε w
      rw [mem_C0LSet_iff] at hm ⊢
      exact fun t ht ↦ ⟨(hm t ht).1, (hm t ht).2.trans (le_max_right _ _)⟩
    have herr := hcor (q - 1) (by omega) _ hG_mem
    exact ⟨herr, opOqFun_mem_C0LZeroSet_of_error_le F hF.continuous hτ hM.le hℓ zIcc hzM w herr⟩

/-- The reduced operator $\mathbb{O}_{z,q}$ viewed as a map from
`C0LZeroFun (zIcc 0) (M + τ K₀) ℓ` into `ReducedC0LZeroFun (zIcc 0) (M + τ K₀) ℓ q`. -/
noncomputable def opOqOnFull (F : ℝ → ℝ) (hF : Continuous F) (q : ℕ) (τ ε : ℝ) {M ℓ : ℝ}
    (hq : 2 ≤ q) (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hinv : ∀ w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ,
      opOqFun F hF q τ ε zIcc w.toContinuousMap ∈
        C0LZeroSet (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ) :
    C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ →
      ReducedC0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ q :=
  fun w ↦
    ⟨{ toContinuousMap := opOqFun F hF q τ ε zIcc w.toContinuousMap
       mem_C0L := (mem_C0LZeroSet_iff.mp (hinv w)).1
       map_zero' := (mem_C0LZeroSet_iff.mp (hinv w)).2.1
       abs_le' := (mem_C0LZeroSet_iff.mp (hinv w)).2.2 },
      opOqFun_mem_polySubspaceHalf F hF hq τ ε zIcc w.toContinuousMap⟩

/-- Pointwise evaluation of `opOqOnFull`. -/
@[simp, grind =]
theorem opOqOnFull_apply (F : ℝ → ℝ) (hF : Continuous F) (q : ℕ) (τ ε : ℝ) {M ℓ : ℝ}
    (hq : 2 ≤ q) (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hinv : ∀ w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ,
      opOqFun F hF q τ ε zIcc w.toContinuousMap ∈
        C0LZeroSet (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ)
    (w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ)
    (t : Set.Icc (0 : ℝ) (1 / 2)) :
    opOqOnFull F hF q τ ε hq zIcc hinv w t =
      zIcc ⟨0, by norm_num⟩ + τ * ∫ s in (0 : ℝ)..t.1,
        chebyshevInterpOp (q - 1) (reducedIntegrand F hF ε zIcc w.toContinuousMap)
          (Set.projIcc 0 (1 / 2) (by norm_num) s) := by
  change opOqFun F hF q τ ε zIcc w.toContinuousMap t = _
  rw [opOqFun_apply, C0LZeroFun.coe_apply, w.map_zero]

/-- The reduced contraction operator $\mathbb{O}_{z,q}$ acting as a self-map on the closed
polynomial subspace `ReducedC0LZeroFun (zIcc 0) (M + τ K₀) ℓ q`. -/
noncomputable def opOq (F : ℝ → ℝ) (hF : Continuous F) (q : ℕ) (τ ε : ℝ) {M ℓ : ℝ}
    (hq : 2 ≤ q) (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hinv : ∀ w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ,
      opOqFun F hF q τ ε zIcc w.toContinuousMap ∈
        C0LZeroSet (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ) :
    ReducedC0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ q →
      ReducedC0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ q :=
  fun w ↦ opOqOnFull F hF q τ ε hq zIcc hinv w.1

/-- Pointwise evaluation of `opOq`. -/
@[simp, grind =]
theorem opOq_apply (F : ℝ → ℝ) (hF : Continuous F) (q : ℕ) (τ ε : ℝ) {M ℓ : ℝ}
    (hq : 2 ≤ q) (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hinv : ∀ w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ,
      opOqFun F hF q τ ε zIcc w.toContinuousMap ∈
        C0LZeroSet (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ)
    (w : ReducedC0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ q)
    (t : Set.Icc (0 : ℝ) (1 / 2)) :
    opOq F hF q τ ε hq zIcc hinv w t =
      zIcc ⟨0, by norm_num⟩ + τ * ∫ s in (0 : ℝ)..t.1,
        chebyshevInterpOp (q - 1) (reducedIntegrand F hF ε zIcc w.1.toContinuousMap)
          (Set.projIcc 0 (1 / 2) (by norm_num) s) :=
  opOqOnFull_apply F hF q τ ε hq zIcc hinv w.1 t

/-! ### Repaired Proposition 3 and the reduced Half-Stroboscopic fixed point -/

private lemma abs_F_sub_F_le {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {M : ℝ}
    {ξ₁ ξ₂ : ℝ} (hξ₁ : |ξ₁| ≤ M) (hξ₂ : |ξ₂| ≤ M) :
    |F ξ₁ - F ξ₂| ≤ supAbsOn M (deriv F) * |ξ₁ - ξ₂| := by
  have hdiff : ∀ ξ ∈ Set.Icc (-M) M, DifferentiableAt ℝ F ξ := fun ξ _ ↦
    (hF.differentiable (by norm_num)) ξ
  have hbd : ∀ ξ ∈ Set.Icc (-M) M, ‖deriv F ξ‖ ≤ supAbsOn M (deriv F) := fun ξ hξ ↦ by
    rw [Real.norm_eq_abs]; exact abs_le_supAbsOn (hF.continuous_deriv (by norm_num)) (abs_le.mpr hξ)
  simpa [Real.norm_eq_abs] using (convex_Icc (-M) M).norm_image_sub_le_of_norm_deriv_le hdiff hbd
    (abs_le.mp hξ₂) (abs_le.mp hξ₁)

private lemma opOq_dist_le (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) {q : ℕ} (hq : 2 ≤ q)
    {τ ε M ℓ C_J : ℝ} (hτ : 0 < τ) (hM : 1 < M) (hℓ : 2 * τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzL : zIcc ∈ C0LSet (-3 / 2 : ℝ) 0 (by norm_num) ℓ)
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hH_diff₁ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
      DifferentiableAt ℝ (fun s ↦ F (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s))) u)
    (hH_diff₂ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
      DifferentiableAt ℝ
        (deriv (fun s ↦ F (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s)))) u)
    {l₁ l₂ : ℝ}
    (hl₁ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
      |deriv (fun s ↦ F (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s))) u| ≤ l₁)
    (hl₂ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
      |deriv (deriv (fun s ↦ F (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s)))) u| ≤ l₂)
    (hCJ : 0 < C_J)
    (hlem1 : ∀ (m : ℕ), 1 ≤ m → ∀ (L' : ℝ), 0 ≤ L' →
      ∀ g ∈ C0LSet 0 (1 / 2) (by norm_num) L',
        ‖chebyshevInterpOp m g - g‖ ≤ C_J * L' * (1 + Real.log (m : ℝ)) / (m : ℝ))
    {ε₀ : ℝ} (hε₀ : ε₀ ≤ 1 / (2 * (M + τ * supAbsOn M F))) (hε : |ε| ≤ ε₀)
    (hinv : ∀ w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ,
      opOqFun F hF.continuous q τ ε zIcc w.toContinuousMap ∈
        C0LZeroSet (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ)
    (w₁ w₂ : ReducedC0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ q) :
    dist (opOq F hF.continuous q τ ε hq zIcc hinv w₁)
        (opOq F hF.continuous q τ ε hq zIcc hinv w₂) ≤
      (ε₀ * τ * C_J * ((1 + ε₀ * ℓ) * l₂ / 2 + l₁) *
          ((1 + Real.log ((q - 1 : ℕ) : ℝ)) / ((q - 1 : ℕ) : ℝ)) +
        ε₀ * τ * ℓ * supAbsOn M (deriv F) / 2) * dist w₁ w₂ := by
  have hM_nn : 0 ≤ M := by linarith
  have hK₀_nn : 0 ≤ supAbsOn M F := supAbsOn_nonneg hM_nn F
  have hK₁_nn : 0 ≤ supAbsOn M (deriv F) := supAbsOn_nonneg hM_nn (deriv F)
  have hK₂ : 0 < M + τ * supAbsOn M F := by positivity
  have hℓ_nn : 0 ≤ ℓ := le_trans (by positivity) hℓ
  have hε₁ : |ε| ≤ 1 / (2 * (M + τ * supAbsOn M F)) := hε.trans hε₀
  have hl₁_nn : 0 ≤ l₁ := le_trans (abs_nonneg _) (hl₁ (-1) (by norm_num))
  have hl₂_nn : 0 ≤ l₂ := le_trans (abs_nonneg _) (hl₂ (-1) (by norm_num))
  let H : ℝ → ℝ := fun u ↦ F (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) u))
  have hH_cont : ContinuousOn H (Set.Icc (-3 / 2 : ℝ) 0) :=
    (hF.continuous.comp (zIcc.continuous.comp
      (continuous_projIcc (a := (-3 / 2 : ℝ)) (b := (0 : ℝ)) (h := by norm_num)))).continuousOn
  have hlem2 := lemma_2_comp_deriv_dist_le hK₂ hε₁ w₁.1 w₂.1 H hH_cont
    hH_diff₁ hH_diff₂ hl₁ hl₂
  let ΔG : C(Set.Icc (0 : ℝ) (1 / 2), ℝ) :=
    reducedIntegrand F hF.continuous ε zIcc w₁.1.toContinuousMap -
      reducedIntegrand F hF.continuous ε zIcc w₂.1.toContinuousMap
  have hΔG_eq : ΔG =
      compDelayMap H hH_cont hK₂ hε₁ w₁.1 - compDelayMap H hH_cont hK₂ hε₁ w₂.1 := by
    ext s; simp [ΔG, H]
  let Lbar : ℝ := (1 + ε₀ * ℓ) * l₂ / 2 + l₁
  have hε₀_nn : 0 ≤ ε₀ := le_trans (abs_nonneg ε) hε
  have hLbar_nn : 0 ≤ Lbar := by dsimp [Lbar]; positivity
  have hΔG_C0L : ΔG ∈ C0LSet 0 (1 / 2) (by norm_num) (|ε| * Lbar * dist w₁.1 w₂.1) := by
    rw [hΔG_eq, mem_C0LSet_iff]
    intro s hs
    have hm := (mem_C0LSet_iff.mp hlem2.1) s hs
    refine ⟨hm.1, hm.2.trans ?_⟩
    have hinc : (1 + |ε| * ℓ) * l₂ / 2 + l₁ ≤ Lbar := by
      dsimp [Lbar]; gcongr
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinc (abs_nonneg _)) dist_nonneg
  have hq1_ge : 1 ≤ q - 1 := by omega
  have hcheb_err := hlem1 (q - 1) hq1_ge _
    (mul_nonneg (mul_nonneg (abs_nonneg _) hLbar_nn) dist_nonneg) ΔG hΔG_C0L
  rw [ReducedC0LZeroFun.dist_def, C0LZeroFun.dist_le_iff]
  intro t ht
  rw [C0LZeroFun.deriv_sub _ _ ht]
  have hd₁ := hasDerivAt_opOqFun F hF.continuous q τ ε zIcc w₁.1.toContinuousMap ht
  have hd₂ := hasDerivAt_opOqFun F hF.continuous q τ ε zIcc w₂.1.toContinuousMap ht
  have hd₁_eq : deriv (fun s ↦ (opOq F hF.continuous q τ ε hq zIcc hinv w₁).1.toContinuousMap
      (Set.projIcc 0 (1 / 2) (by norm_num) s)) t =
      τ * chebyshevInterpOp (q - 1)
        (reducedIntegrand F hF.continuous ε zIcc w₁.1.toContinuousMap) ⟨t, ht.1.le, ht.2.le⟩ :=
    hd₁.deriv
  have hd₂_eq : deriv (fun s ↦ (opOq F hF.continuous q τ ε hq zIcc hinv w₂).1.toContinuousMap
      (Set.projIcc 0 (1 / 2) (by norm_num) s)) t =
      τ * chebyshevInterpOp (q - 1)
        (reducedIntegrand F hF.continuous ε zIcc w₂.1.toContinuousMap) ⟨t, ht.1.le, ht.2.le⟩ :=
    hd₂.deriv
  rw [hd₁_eq, hd₂_eq, ← mul_sub, abs_mul, abs_of_pos hτ]
  let tIcc : Set.Icc (0 : ℝ) (1 / 2) := ⟨t, ht.1.le, ht.2.le⟩
  have hlin : chebyshevInterpOp (q - 1)
        (reducedIntegrand F hF.continuous ε zIcc w₁.1.toContinuousMap) tIcc -
      chebyshevInterpOp (q - 1)
        (reducedIntegrand F hF.continuous ε zIcc w₂.1.toContinuousMap) tIcc =
      chebyshevInterpOp (q - 1) ΔG tIcc := by
    have hmap : chebyshevInterpOp (q - 1)
          (reducedIntegrand F hF.continuous ε zIcc w₁.1.toContinuousMap) -
        chebyshevInterpOp (q - 1)
          (reducedIntegrand F hF.continuous ε zIcc w₂.1.toContinuousMap) =
        chebyshevInterpOp (q - 1) ΔG := by rw [← map_sub]
    exact congrArg (fun f : C(Set.Icc (0 : ℝ) (1 / 2), ℝ) ↦ f tIcc) hmap
  rw [hlin]
  have herr_pt : |chebyshevInterpOp (q - 1) ΔG tIcc - ΔG tIcc| ≤
      ‖chebyshevInterpOp (q - 1) ΔG - ΔG‖ := by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm
      (chebyshevInterpOp (q - 1) ΔG - ΔG) tIcc
  have hΔG_pt : |ΔG tIcc| ≤ (|ε| * ℓ * supAbsOn M (deriv F) / 2) * dist w₁.1 w₂.1 := by
    have hm₁ := delayArg_mem_Icc_hist hK₂ hε₁ tIcc.2 (w₁.1.abs_le tIcc)
    have hm₂ := delayArg_mem_Icc_hist hK₂ hε₁ tIcc.2 (w₂.1.abs_le tIcc)
    let p₁ : Set.Icc (-3 / 2 : ℝ) 0 := ⟨t - 1 + ε * w₁.1 tIcc, hm₁⟩
    let p₂ : Set.Icc (-3 / 2 : ℝ) 0 := ⟨t - 1 + ε * w₂.1 tIcc, hm₂⟩
    have hF_lip := abs_F_sub_F_le (hF.of_le (by norm_num)) (hzM p₁) (hzM p₂)
    have hz_lip := lipschitz_of_mem_C0LSet hzL p₁ p₂
    have hp_diff : |p₁.1 - p₂.1| = |ε| * |w₁.1 tIcc - w₂.1 tIcc| := by
      have hsub : p₁.1 - p₂.1 = ε * (w₁.1 tIcc - w₂.1 tIcc) := by dsimp [p₁, p₂]; ring
      rw [hsub, abs_mul]
    have hw_diff := C0LZeroFun.abs_sub_le_half_dist w₁.1 w₂.1 tIcc
    change |reducedIntegrand F hF.continuous ε zIcc w₁.1.toContinuousMap tIcc -
        reducedIntegrand F hF.continuous ε zIcc w₂.1.toContinuousMap tIcc| ≤ _
    rw [reducedIntegrand_apply, reducedIntegrand_apply,
      Set.projIcc_of_mem (by norm_num) hm₁, Set.projIcc_of_mem (by norm_num) hm₂]
    calc |F (zIcc p₁) - F (zIcc p₂)|
        ≤ supAbsOn M (deriv F) * |zIcc p₁ - zIcc p₂| := hF_lip
      _ ≤ supAbsOn M (deriv F) * (ℓ * |p₁.1 - p₂.1|) := mul_le_mul_of_nonneg_left hz_lip hK₁_nn
      _ ≤ supAbsOn M (deriv F) * ℓ * (|ε| * ((1 / 2 : ℝ) * dist w₁.1 w₂.1)) := by
          rw [hp_diff, ← mul_assoc]; gcongr
      _ = (|ε| * ℓ * supAbsOn M (deriv F) / 2) * dist w₁.1 w₂.1 := by ring
  have hlog_nn : 0 ≤ (1 + Real.log ((q - 1 : ℕ) : ℝ)) / ((q - 1 : ℕ) : ℝ) := by
    have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hq1_ge
    have hlog : 0 ≤ Real.log ((q - 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hq1_ge)
    positivity
  have hcheb_le : ‖chebyshevInterpOp (q - 1) ΔG - ΔG‖ ≤
      (ε₀ * C_J * Lbar * ((1 + Real.log ((q - 1 : ℕ) : ℝ)) / ((q - 1 : ℕ) : ℝ))) *
        dist w₁.1 w₂.1 := by
    refine hcheb_err.trans ?_
    rw [show C_J * (|ε| * Lbar * dist w₁.1 w₂.1) *
        (1 + Real.log ((q - 1 : ℕ) : ℝ)) / ((q - 1 : ℕ) : ℝ) =
      (|ε| * C_J * Lbar * ((1 + Real.log ((q - 1 : ℕ) : ℝ)) / ((q - 1 : ℕ) : ℝ))) *
        dist w₁.1 w₂.1 by ring]
    gcongr
  have hΔG_le : |ΔG tIcc| ≤ (ε₀ * ℓ * supAbsOn M (deriv F) / 2) * dist w₁.1 w₂.1 :=
    hΔG_pt.trans (mul_le_mul_of_nonneg_right (by gcongr) dist_nonneg)
  have htri : |chebyshevInterpOp (q - 1) ΔG tIcc| ≤
      |chebyshevInterpOp (q - 1) ΔG tIcc - ΔG tIcc| + |ΔG tIcc| := by
    calc |chebyshevInterpOp (q - 1) ΔG tIcc| =
          |(chebyshevInterpOp (q - 1) ΔG tIcc - ΔG tIcc) + ΔG tIcc| := by ring_nf
      _ ≤ |chebyshevInterpOp (q - 1) ΔG tIcc - ΔG tIcc| + |ΔG tIcc| := abs_add_le _ _
  calc τ * |chebyshevInterpOp (q - 1) ΔG tIcc|
      ≤ τ * ((ε₀ * C_J * Lbar * ((1 + Real.log ((q - 1 : ℕ) : ℝ)) / ((q - 1 : ℕ) : ℝ))) *
          dist w₁.1 w₂.1 + (ε₀ * ℓ * supAbsOn M (deriv F) / 2) * dist w₁.1 w₂.1) :=
        mul_le_mul_of_nonneg_left (htri.trans (add_le_add (herr_pt.trans hcheb_le) hΔG_le)) hτ.le
    _ = (ε₀ * τ * C_J * Lbar * ((1 + Real.log ((q - 1 : ℕ) : ℝ)) / ((q - 1 : ℕ) : ℝ)) +
          ε₀ * τ * ℓ * supAbsOn M (deriv F) / 2) * dist w₁ w₂ := by
        rw [ReducedC0LZeroFun.dist_def]; ring

private lemma tendsto_one_add_log_div_sub_one_atTop :
    Tendsto (fun q : ℕ ↦ (1 + Real.log ((q - 1 : ℕ) : ℝ)) / ((q - 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x + Real.log x / x) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).add
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  refine (h1.comp (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1))).congr fun q ↦ ?_
  dsimp [Function.comp_apply]; rw [add_div]

/-- **Repaired Proposition 3** (`\label{p3}`, Section 4.2): under $F \in C^2$, $\tau > 0$,
$M > 1$, $\ell \ge 2\tau K_0$, $z \in \mathbf{C}^{0,\ell}([-3/2, 0])$ with $|z| \le M$ and
$\mathbf{H}(u) = F(z(u))$ twice differentiable on $(-3/2, 0)$ with $|\mathbf{H}'| \le l_1$ and
$|\mathbf{H}''| \le l_2$, for any $\varepsilon_0 > 0$ satisfying
$\varepsilon_0 \le \frac{1}{2(M + \tau K_0)}$ and $\varepsilon_0 \tau \ell K_1 < 1$, there exists
$q_1 \ge 2$ such that for all $q \ge q_1$ and all $|\varepsilon| \le \varepsilon_0$,
$\mathbb{O}_{z,q}$ leaves $\mathbf{P}_q[t] \cap \mathbf{C}^{0,\ell}_0([0, 1/2])$ invariant
(with $K_2 = M + \tau K_0$) and is a $1/2$-contraction with respect to $\mathbf{d}$. -/
theorem proposition_3_reduced_contraction (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F) {τ M ℓ : ℝ}
    (hτ : 0 < τ) (hM : 1 < M) (hℓ : 2 * τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzL : zIcc ∈ C0LSet (-3 / 2 : ℝ) 0 (by norm_num) ℓ)
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hH_diff₁ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
      DifferentiableAt ℝ (fun s ↦ F (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s))) u)
    (hH_diff₂ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
      DifferentiableAt ℝ
        (deriv (fun s ↦ F (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s)))) u)
    {l₁ l₂ : ℝ}
    (hl₁ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
      |deriv (fun s ↦ F (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s))) u| ≤ l₁)
    (hl₂ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
      |deriv (deriv (fun s ↦ F (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s)))) u| ≤ l₂)
    {ε₀ : ℝ} (hε₀_pos : 0 < ε₀) (hε₀_dom : ε₀ ≤ 1 / (2 * (M + τ * supAbsOn M F)))
    (hε₀_contr : ε₀ * τ * ℓ * supAbsOn M (deriv F) < 1) :
    0 < ε₀ ∧ ∃ q₁ : ℕ, 2 ≤ q₁ ∧ ∀ q : ℕ, q₁ ≤ q → ∀ ε : ℝ, |ε| ≤ ε₀ →
      (∀ w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ,
        opOqFun F hF.continuous q τ ε zIcc w.toContinuousMap ∈
          C0LZeroSet (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ) ∧
      ∀ (hq : 2 ≤ q)
        (hinv : ∀ w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ,
          opOqFun F hF.continuous q τ ε zIcc w.toContinuousMap ∈
            C0LZeroSet (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ),
        ContractingWith (1 / 2 : ℝ≥0)
          (opOq F hF.continuous q τ ε hq zIcc hinv) := by
  obtain ⟨q₀, hq₀_ge, hq₀_inv⟩ :=
    exists_opOq_invariance_threshold F (hF.of_le (by norm_num)) hτ (by linarith) hℓ zIcc hzL hzM
  obtain ⟨C_J, hCJ_pos, hlem1⟩ := lemma_1_chebyshev_interp_error_C0LSet
  let Lbar : ℝ := (1 + ε₀ * ℓ) * l₂ / 2 + l₁
  let δ : ℝ := (1 - ε₀ * τ * ℓ * supAbsOn M (deriv F)) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hlim : Tendsto (fun q : ℕ ↦ (ε₀ * τ * C_J * Lbar) *
      ((1 + Real.log ((q - 1 : ℕ) : ℝ)) / ((q - 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_add_log_div_sub_one_atTop.const_mul (ε₀ * τ * C_J * Lbar)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Iic_mem_nhds hδ_pos))
  refine ⟨hε₀_pos, max q₀ N, le_trans hq₀_ge (le_max_left _ _), fun q hq ε hε ↦ ?_⟩
  have hinv_all : ∀ w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ,
      opOqFun F hF.continuous q τ ε zIcc w.toContinuousMap ∈
        C0LZeroSet (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ :=
    fun w ↦ (hq₀_inv q ((le_max_left q₀ N).trans hq) ε (hε.trans hε₀_dom) w).2
  refine ⟨hinv_all, fun hq2 hinv ↦ ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩⟩
  have hdist := opOq_dist_le F hF hq2 hτ hM hℓ zIcc hzL hzM hH_diff₁ hH_diff₂ hl₁ hl₂ hCJ_pos
    hlem1 hε₀_dom hε hinv w₁ w₂
  have h1 : ε₀ * τ * C_J * ((1 + ε₀ * ℓ) * l₂ / 2 + l₁) *
      ((1 + Real.log ((q - 1 : ℕ) : ℝ)) / ((q - 1 : ℕ) : ℝ)) ≤ δ := by
    simpa [Lbar, mul_assoc] using hN q ((le_max_right q₀ N).trans hq)
  have hfac_le : ε₀ * τ * C_J * ((1 + ε₀ * ℓ) * l₂ / 2 + l₁) *
      ((1 + Real.log ((q - 1 : ℕ) : ℝ)) / ((q - 1 : ℕ) : ℝ)) +
      ε₀ * τ * ℓ * supAbsOn M (deriv F) / 2 ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    dsimp [δ] at h1; norm_num; linarith
  exact hdist.trans (mul_le_mul_of_nonneg_right hfac_le dist_nonneg)

/-- Explicit threshold version of **Proposition 3** (`\label{p3}`, Section 4.2), choosing
`ε₀ = min (1 / (2 * K₂)) (1 / (2 * τ * ℓ * K₁))` (or `1 / (2 * K₂)` when `τ * ℓ * K₁ = 0`)
with `K₂ = M + τ * K₀`. -/
theorem proposition_3_reduced_contraction_explicit (F : ℝ → ℝ) (hF : ContDiff ℝ 2 F)
    {τ M ℓ : ℝ} (hτ : 0 < τ) (hM : 1 < M) (hℓ : 2 * τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzL : zIcc ∈ C0LSet (-3 / 2 : ℝ) 0 (by norm_num) ℓ)
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hH_diff₁ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
      DifferentiableAt ℝ (fun s ↦ F (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s))) u)
    (hH_diff₂ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
      DifferentiableAt ℝ
        (deriv (fun s ↦ F (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s)))) u)
    {l₁ l₂ : ℝ}
    (hl₁ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
      |deriv (fun s ↦ F (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s))) u| ≤ l₁)
    (hl₂ : ∀ u ∈ Set.Ioo (-3 / 2 : ℝ) 0,
      |deriv (deriv (fun s ↦ F (zIcc (Set.projIcc (-3 / 2 : ℝ) 0 (by norm_num) s)))) u| ≤ l₂) :
    let K₀ := supAbsOn M F
    let K₁ := supAbsOn M (deriv F)
    let K₂ := M + τ * K₀
    let ε₀ := if τ * ℓ * K₁ = 0 then 1 / (2 * K₂) else min (1 / (2 * K₂)) (1 / (2 * τ * ℓ * K₁))
    0 < ε₀ ∧ ∃ q₁ : ℕ, 2 ≤ q₁ ∧ ∀ q : ℕ, q₁ ≤ q → ∀ ε : ℝ, |ε| ≤ ε₀ →
      (∀ w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) K₂ ℓ,
        opOqFun F hF.continuous q τ ε zIcc w.toContinuousMap ∈
          C0LZeroSet (zIcc ⟨0, by norm_num⟩) K₂ ℓ) ∧
      ∀ (hq : 2 ≤ q)
        (hinv : ∀ w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) K₂ ℓ,
          opOqFun F hF.continuous q τ ε zIcc w.toContinuousMap ∈
            C0LZeroSet (zIcc ⟨0, by norm_num⟩) K₂ ℓ),
        ContractingWith (1 / 2 : ℝ≥0)
          (opOq F hF.continuous q τ ε hq zIcc hinv) := by
  intro K₀ K₁ K₂ ε₀
  have hM_nn : 0 ≤ M := by linarith
  have hK₀_nn : 0 ≤ K₀ := supAbsOn_nonneg hM_nn F
  have hK₁_nn : 0 ≤ K₁ := supAbsOn_nonneg hM_nn (deriv F)
  have hℓ_nn : 0 ≤ ℓ := le_trans (by positivity) hℓ
  have hK₂_pos : 0 < K₂ := by dsimp [K₂]; positivity
  have hε₀_pos : 0 < ε₀ := by
    dsimp [ε₀]
    split_ifs with hzero
    · positivity
    · have hprod : 0 < τ * ℓ * K₁ := lt_of_le_of_ne (by positivity) (Ne.symm hzero)
      exact lt_min (by positivity) (div_pos one_pos (by linarith))
  have hε₀_dom : ε₀ ≤ 1 / (2 * K₂) := by
    dsimp [ε₀]; split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hε₀_contr : ε₀ * τ * ℓ * K₁ < 1 := by
    dsimp [ε₀]
    split_ifs with hzero
    · rw [show (1 / (2 * K₂)) * τ * ℓ * K₁ = (1 / (2 * K₂)) * (τ * ℓ * K₁) by ring, hzero, mul_zero]
      exact one_pos
    · have hprod : 0 < τ * ℓ * K₁ := lt_of_le_of_ne (by positivity) (Ne.symm hzero)
      calc min (1 / (2 * K₂)) (1 / (2 * τ * ℓ * K₁)) * τ * ℓ * K₁
          = min (1 / (2 * K₂)) (1 / (2 * τ * ℓ * K₁)) * (τ * ℓ * K₁) := by ring
        _ ≤ (1 / (2 * τ * ℓ * K₁)) * (τ * ℓ * K₁) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hprod.le
        _ = (1 / 2) * ((τ * ℓ * K₁)⁻¹ * (τ * ℓ * K₁)) := by ring
        _ = 1 / 2 := by rw [inv_mul_cancel₀ hprod.ne', mul_one]
        _ < 1 := by norm_num
  exact proposition_3_reduced_contraction F hF hτ hM hℓ zIcc hzL hzM hH_diff₁ hH_diff₂
    hl₁ hl₂ hε₀_pos hε₀_dom hε₀_contr

private noncomputable def inhabitedReduced (F : ℝ → ℝ) {q : ℕ} {τ M ℓ : ℝ} (hq : 2 ≤ q)
    (hτ : 0 < τ) (hM : 0 ≤ M) (hℓ : 2 * τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M) :
    ReducedC0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ q :=
  constReducedC0LZeroFun (by omega)
    (le_trans (mul_nonneg (mul_nonneg zero_le_two hτ.le) (supAbsOn_nonneg hM F)) hℓ)
    (by have := supAbsOn_nonneg hM F; have := hzM ⟨0, by norm_num⟩; nlinarith)

/-- The **reduced Half-Stroboscopic map** $\Psi_{\varepsilon,q}(z) \in
\mathbf{P}_q[t] \cap \mathbf{C}^{0,\ell}_0([0, 1/2])$, defined as the unique Banach fixed point of
`opOq` under `ContractingWith`. -/
noncomputable def halfStroboscopicOq (F : ℝ → ℝ) (hF : Continuous F) {q : ℕ} {τ ε M ℓ : ℝ}
    (hq : 2 ≤ q) (hτ : 0 < τ) (hM : 0 ≤ M) (hℓ : 2 * τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hinv : ∀ w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ,
      opOqFun F hF q τ ε zIcc w.toContinuousMap ∈
        C0LZeroSet (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ)
    (hc : ContractingWith (1 / 2 : ℝ≥0) (opOq F hF q τ ε hq zIcc hinv)) :
    ReducedC0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ q :=
  let _ : Nonempty (ReducedC0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ q) :=
    ⟨inhabitedReduced F hq hτ hM hℓ zIcc hzM⟩
  hc.fixedPoint _

/-- Fixed-point equation `opOq ... (halfStroboscopicOq ...) = halfStroboscopicOq ...`. -/
@[simp]
theorem halfStroboscopicOq_fixed (F : ℝ → ℝ) (hF : Continuous F) {q : ℕ} {τ ε M ℓ : ℝ}
    (hq : 2 ≤ q) (hτ : 0 < τ) (hM : 0 ≤ M) (hℓ : 2 * τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hinv : ∀ w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ,
      opOqFun F hF q τ ε zIcc w.toContinuousMap ∈
        C0LZeroSet (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ)
    (hc : ContractingWith (1 / 2 : ℝ≥0) (opOq F hF q τ ε hq zIcc hinv)) :
    opOq F hF q τ ε hq zIcc hinv (halfStroboscopicOq F hF hq hτ hM hℓ zIcc hzM hinv hc) =
      halfStroboscopicOq F hF hq hτ hM hℓ zIcc hzM hinv hc := by
  let _ : Nonempty (ReducedC0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ q) :=
    ⟨inhabitedReduced F hq hτ hM hℓ zIcc hzM⟩
  dsimp [halfStroboscopicOq]
  exact hc.fixedPoint_isFixedPt

/-- Pointwise integral equation satisfied by `halfStroboscopicOq`. -/
theorem halfStroboscopicOq_apply (F : ℝ → ℝ) (hF : Continuous F) {q : ℕ} {τ ε M ℓ : ℝ}
    (hq : 2 ≤ q) (hτ : 0 < τ) (hM : 0 ≤ M) (hℓ : 2 * τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hinv : ∀ w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ,
      opOqFun F hF q τ ε zIcc w.toContinuousMap ∈
        C0LZeroSet (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ)
    (hc : ContractingWith (1 / 2 : ℝ≥0) (opOq F hF q τ ε hq zIcc hinv))
    (t : Set.Icc (0 : ℝ) (1 / 2)) :
    halfStroboscopicOq F hF hq hτ hM hℓ zIcc hzM hinv hc t =
      zIcc ⟨0, by norm_num⟩ + τ * ∫ s in (0 : ℝ)..t.1,
        chebyshevInterpOp (q - 1) (reducedIntegrand F hF ε zIcc
            (halfStroboscopicOq F hF hq hτ hM hℓ zIcc hzM hinv hc).1.toContinuousMap)
          (Set.projIcc 0 (1 / 2) (by norm_num) s) := by
  have hfx := congrArg (fun f : ReducedC0LZeroFun _ _ _ _ ↦ f t)
    (halfStroboscopicOq_fixed F hF hq hτ hM hℓ zIcc hzM hinv hc)
  rw [opOq_apply] at hfx
  exact hfx.symm

/-- Uniqueness of the fixed point `halfStroboscopicOq` in
`ReducedC0LZeroFun (zIcc 0) (M + τ K₀) ℓ q`. -/
theorem halfStroboscopicOq_unique (F : ℝ → ℝ) (hF : Continuous F) {q : ℕ} {τ ε M ℓ : ℝ}
    (hq : 2 ≤ q) (hτ : 0 < τ) (hM : 0 ≤ M) (hℓ : 2 * τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hinv : ∀ w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ,
      opOqFun F hF q τ ε zIcc w.toContinuousMap ∈
        C0LZeroSet (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ)
    (hc : ContractingWith (1 / 2 : ℝ≥0) (opOq F hF q τ ε hq zIcc hinv))
    {w : ReducedC0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ q}
    (hw : opOq F hF q τ ε hq zIcc hinv w = w) :
    w = halfStroboscopicOq F hF hq hτ hM hℓ zIcc hzM hinv hc := by
  let _ : Nonempty (ReducedC0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ q) :=
    ⟨inhabitedReduced F hq hτ hM hℓ zIcc hzM⟩
  dsimp [halfStroboscopicOq]
  exact hc.fixedPoint_unique hw

/-- Interior differential equation satisfied by `halfStroboscopicOq` on `(0, 1/2)`. -/
theorem halfStroboscopicOq_hasDerivAt (F : ℝ → ℝ) (hF : Continuous F) {q : ℕ} {τ ε M ℓ : ℝ}
    (hq : 2 ≤ q) (hτ : 0 < τ) (hM : 0 ≤ M) (hℓ : 2 * τ * supAbsOn M F ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hinv : ∀ w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ,
      opOqFun F hF q τ ε zIcc w.toContinuousMap ∈
        C0LZeroSet (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F) ℓ)
    (hc : ContractingWith (1 / 2 : ℝ≥0) (opOq F hF q τ ε hq zIcc hinv))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt
      (fun u ↦ halfStroboscopicOq F hF hq hτ hM hℓ zIcc hzM hinv hc
        (Set.projIcc 0 (1 / 2) (by norm_num) u))
      (τ * chebyshevInterpOp (q - 1) (reducedIntegrand F hF ε zIcc
        (halfStroboscopicOq F hF hq hτ hM hℓ zIcc hzM hinv hc).1.toContinuousMap)
        ⟨t, ht.1.le, ht.2.le⟩) t := by
  have hd := hasDerivAt_opOqFun F hF q τ ε zIcc
    (halfStroboscopicOq F hF hq hτ hM hℓ zIcc hzM hinv hc).1.toContinuousMap ht
  have hfn :
      (fun u ↦ opOqFun F hF q τ ε zIcc
        (halfStroboscopicOq F hF hq hτ hM hℓ zIcc hzM hinv hc).1.toContinuousMap
        (Set.projIcc 0 (1 / 2) (by norm_num) u)) =
      (fun u ↦ halfStroboscopicOq F hF hq hτ hM hℓ zIcc hzM hinv hc
        (Set.projIcc 0 (1 / 2) (by norm_num) u)) := by
    ext u
    have hfx := congrArg (fun f : ReducedC0LZeroFun _ _ _ _ ↦ f
        (Set.projIcc 0 (1 / 2) (by norm_num) u))
      (halfStroboscopicOq_fixed F hF hq hτ hM hℓ zIcc hzM hinv hc)
    rw [opOq_apply] at hfx
    change opOqFun F hF q τ ε zIcc
        (halfStroboscopicOq F hF hq hτ hM hℓ zIcc hzM hinv hc).1.toContinuousMap
        (Set.projIcc 0 (1 / 2) (by norm_num) u) = _
    rw [opOqFun_apply, C0LZeroFun.coe_apply, C0LZeroFun.map_zero]
    exact hfx
  rwa [hfn] at hd

end Papers.arxiv_2211_09914

end
