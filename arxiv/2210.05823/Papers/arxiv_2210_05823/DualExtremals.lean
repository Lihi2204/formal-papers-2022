module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Raymond Cheng and Christopher Felder,
"On Interpolation by Functions in \ell_A^p", arXiv:2210.05823 (v1),
https://arxiv.org/abs/2210.05823. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2210_05823.Boundedness

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Canonical Extremal Interpolants, Dual Projections, and Convergence $g_{j,N} \to g_j$

Canonical finite and infinite minimal-norm interpolants $f_{j,N}, f_j \in \ell^p_A$ and dual
evaluation-kernel projections and residuals $m_{j,N}, g_{j,N}, m_j, g_j \in \ell^q_A$ for Section 4
(`\label{cont}`, lines 597--689) of Raymond Cheng and Christopher Felder, *On Interpolation by
Functions in $\ell_A^p$* (`arXiv:2210.05823v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_05823.LpAnalytic.normEvalKernel`,
  `Papers.arxiv_2210_05823.LpAnalytic.finiteExtremalInterp`,
  `Papers.arxiv_2210_05823.LpAnalytic.IsInfiniteInterpolantAt`,
  `Papers.arxiv_2210_05823.LpAnalytic.HasExtremalInterp`,
  `Papers.arxiv_2210_05823.LpAnalytic.extremalInterp`: normalized evaluation kernels
  $\hat\Lambda_{z_j} = \Lambda_{z_j} / \|\Lambda_{z_j}\|_q$ and minimal-norm canonical interpolants.
* `Papers.arxiv_2210_05823.LpAnalytic.finiteDualOtherSpan`,
  `Papers.arxiv_2210_05823.LpAnalytic.finiteDualMetricProj`,
  `Papers.arxiv_2210_05823.LpAnalytic.finiteDualExtremal`: finite dual spans
  $\mathscr{N}_{j,N}$, metric projections $m_{j,N}$, and residuals $g_{j,N}$.
* `Papers.arxiv_2210_05823.LpAnalytic.dualOtherSpan`,
  `Papers.arxiv_2210_05823.LpAnalytic.dualMetricProj`,
  `Papers.arxiv_2210_05823.LpAnalytic.dualExtremal`,
  `Papers.arxiv_2210_05823.LpAnalytic.tendsto_finiteDualExtremal_atTop`: infinite dual span
  $\mathscr{N}_j$, metric projection $m_j$, residual $g_j$, monotonicity of $\|g_{j,N}\|_q$, and
  norm convergence $g_{j,N} \to g_j$ in $\ell^q_A$.

## Source correspondence

* `Cheng_Felder_Interpolation.tex`, Section 4 (`\eqref{fsubnjay1}`--`\eqref{fsubj2}`,
  lines 673--689): all definitions and theorems above.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_05823

open Complex Filter Metric Set
open scoped ComplexConjugate ENNReal NNReal Real Topology

namespace LpAnalytic

/-! ### Normalized Evaluation Kernels and Minimal-Norm Canonical Interpolants -/

section CanonicalInterpolants

private lemma weight_pos_of_mem {q : ℝ} (hq : 0 < q) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    0 < (1 - ‖w‖ ^ q) ^ (1 / q) :=
  Real.rpow_pos_of_pos (sub_pos.mpr (Real.rpow_lt_one (norm_nonneg w) (mem_ball_zero_iff.mp hw)
    hq)) _

/-- Unit-normalized point-evaluation kernel $\Lambda_w / \|\Lambda_w\|_q \in \ell^q_A$ ($q \ge 1$)
at $w \in B(0, 1)$. -/
noncomputable def normEvalKernel (q : ℝ) [Fact (1 ≤ q)] (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
    LpAnalytic q :=
  (‖evalKernel q w hw‖⁻¹ : ℝ) • evalKernel q w hw

theorem normEvalKernel_def (q : ℝ) [Fact (1 ≤ q)] (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
    normEvalKernel q w hw = (‖evalKernel q w hw‖⁻¹ : ℝ) • evalKernel q w hw := by rfl

theorem normEvalKernel_eq_weight_smul (q : ℝ) [Fact (1 ≤ q)] (w : ℂ)
    (hw : w ∈ ball (0 : ℂ) 1) :
    normEvalKernel q w hw = ((1 - ‖w‖ ^ q) ^ (1 / q) : ℝ) • evalKernel q w hw := by
  rw [normEvalKernel_def, norm_evalKernel, one_div, inv_inv]

theorem evalKernel_eq_norm_smul_normEvalKernel (q : ℝ) [Fact (1 ≤ q)] (w : ℂ)
    (hw : w ∈ ball (0 : ℂ) 1) :
    evalKernel q w hw = (‖evalKernel q w hw‖ : ℝ) • normEvalKernel q w hw := by
  rw [normEvalKernel_def, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (evalKernel_ne_zero q w hw)), one_smul]

@[simp] theorem norm_normEvalKernel (q : ℝ) [Fact (1 ≤ q)] (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
    ‖normEvalKernel q w hw‖ = 1 := by
  rw [normEvalKernel_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (evalKernel_ne_zero q w hw))]

theorem normEvalKernel_ne_zero (q : ℝ) [Fact (1 ≤ q)] (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) :
    normEvalKernel q w hw ≠ 0 := fun h0 ↦ by
  have h1 := norm_normEvalKernel q w hw; rw [h0, norm_zero] at h1; exact zero_ne_one h1

theorem pairing_normEvalKernel {p : ℝ} (q : ℝ) [Fact (1 ≤ q)] (f : LpAnalytic p) (w : ℂ)
    (hw : w ∈ ball (0 : ℂ) 1) :
    pairing f (normEvalKernel q w hw) = (((1 - ‖w‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * f w := by
  rw [normEvalKernel_eq_weight_smul]
  change pairing f ((((1 - ‖w‖ ^ q) ^ (1 / q) : ℝ) : ℂ) • evalKernel q w hw) = _
  rw [pairing_smul_right, pairing_evalKernel]

theorem linearIndependent_normEvalKernel (q : ℝ) [Fact (1 ≤ q)] {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (hinj : Set.InjOn z (Set.Iic N)) :
    LinearIndependent ℂ (fun k : Fin (N + 1) ↦
      normEvalKernel q (z k) (hz k (Nat.lt_succ_iff.mp k.isLt))) := by
  have hlin := linearIndependent_evalKernel q hz hinj
  rw [Fintype.linearIndependent_iff] at hlin ⊢
  intro c hc k
  let c' : Fin (N + 1) → ℂ := fun m ↦
    c m * ((‖evalKernel q (z m) (hz m (Nat.lt_succ_iff.mp m.isLt))‖⁻¹ : ℝ) : ℂ)
  have hc' :
      ∑ m : Fin (N + 1), c' m • evalKernel q (z m) (hz m (Nat.lt_succ_iff.mp m.isLt)) = 0 := by
    rw [← hc]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [normEvalKernel_def]
    change (c m * ((‖evalKernel q (z m) _‖⁻¹ : ℝ) : ℂ)) • evalKernel q (z m) _ =
      c m • ((‖evalKernel q (z m) _‖⁻¹ : ℝ) : ℂ) • evalKernel q (z m) _
    rw [smul_smul]
  have hinv_ne : (((‖evalKernel q (z k) (hz k (Nat.lt_succ_iff.mp k.isLt))‖⁻¹ : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (evalKernel_ne_zero q _ _)))
  exact (mul_eq_zero.mp (hlin c' hc' k)).resolve_right hinv_ne

theorem span_normEvalKernel_eq_span_evalKernel (q : ℝ) [Fact (1 ≤ q)] {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (j : ℕ) :
    Submodule.span ℂ {g : LpAnalytic q | ∃ k : ℕ, k ≠ j ∧ g = normEvalKernel q (z k) (hz k)} =
      Submodule.span ℂ {g : LpAnalytic q | ∃ k : ℕ, k ≠ j ∧ g = evalKernel q (z k) (hz k)} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨k, hkj, rfl⟩
    rw [normEvalKernel_def]
    change ((‖evalKernel q (z k) (hz k)‖⁻¹ : ℝ) : ℂ) • evalKernel q (z k) (hz k) ∈ _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hkj, rfl⟩)
  · rintro _ ⟨k, hkj, rfl⟩
    rw [evalKernel_eq_norm_smul_normEvalKernel]
    change ((‖evalKernel q (z k) (hz k)‖ : ℝ) : ℂ) • normEvalKernel q (z k) (hz k) ∈ _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hkj, rfl⟩)

/-- Unique minimal-norm finite canonical interpolant $f_{j,N} \in \ell^p_A$ satisfying
`\eqref{fsubnjay1}`--`\eqref{fsubnjay2}` when $j \le N$, and $0$ when $N < j$. -/
noncomputable def finiteExtremalInterp (p q : ℝ) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (N : ℕ) (z : ℕ → ℂ) (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1)
    (hinj : Set.InjOn z (Set.Iic N)) (j : ℕ) : LpAnalytic p :=
  if hj : j ≤ N then
    Classical.choose (existsUnique_minNorm_finiteInterp hpq hz hinj
      (fun k ↦ if k = j then (‖evalKernel q (z j) (hz j hj)‖ : ℂ) else 0)).exists
  else 0

private lemma finiteExtremalInterp_spec {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {N : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1)
    (hinj : Set.InjOn z (Set.Iic N)) {j : ℕ} (hj : j ≤ N) :
    (∀ k ≤ N, finiteExtremalInterp p q hpq N z hz hinj j (z k) =
      if k = j then (‖evalKernel q (z j) (hz j hj)‖ : ℂ) else 0) ∧
    (∀ h : LpAnalytic p,
      (∀ k ≤ N, h (z k) = if k = j then (‖evalKernel q (z j) (hz j hj)‖ : ℂ) else 0) →
        ‖finiteExtremalInterp p q hpq N z hz hinj j‖ ≤ ‖h‖) := by
  have hspec := Classical.choose_spec (existsUnique_minNorm_finiteInterp hpq hz hinj
    (fun k ↦ if k = j then (‖evalKernel q (z j) (hz j hj)‖ : ℂ) else 0)).exists
  have hdef : finiteExtremalInterp p q hpq N z hz hinj j =
      Classical.choose (existsUnique_minNorm_finiteInterp hpq hz hinj
        (fun k ↦ if k = j then (‖evalKernel q (z j) (hz j hj)‖ : ℂ) else 0)).exists := by
    rw [finiteExtremalInterp]; simp only [hj, ↓reduceDIte]
  rw [hdef]; exact ⟨hspec.1, hspec.2.1⟩

theorem finiteExtremalInterp_of_gt {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {N : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1)
    (hinj : Set.InjOn z (Set.Iic N)) {j : ℕ} (hj : N < j) :
    finiteExtremalInterp p q hpq N z hz hinj j = 0 := by
  rw [finiteExtremalInterp]; simp only [not_le.mpr hj, ↓reduceDIte]

theorem finiteExtremalInterp_apply_self_eq_norm {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {N : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1)
    (hinj : Set.InjOn z (Set.Iic N)) {j : ℕ} (hj : j ≤ N) :
    finiteExtremalInterp p q hpq N z hz hinj j (z j) =
      (‖evalKernel q (z j) (hz j hj)‖ : ℂ) := by
  simpa using (finiteExtremalInterp_spec hpq hz hinj hj).1 j hj

/-- Finite canonical interpolant equation `\eqref{fsubnjay1}`:
$(1 - |z_j|^q)^{1/q} f_{j,N}(z_j) = 1$ for $j \le N$. -/
theorem finiteExtremalInterp_apply_self {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {N : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1)
    (hinj : Set.InjOn z (Set.Iic N)) {j : ℕ} (hj : j ≤ N) :
    (((1 - ‖z j‖ ^ q) ^ (1 / q) : ℝ) : ℂ) *
      finiteExtremalInterp p q hpq N z hz hinj j (z j) = 1 := by
  rw [finiteExtremalInterp_apply_self_eq_norm hpq hz hinj hj, norm_evalKernel, Complex.ofReal_div,
    Complex.ofReal_one,
    mul_one_div_cancel (Complex.ofReal_ne_zero.mpr (weight_pos_of_mem hpq.symm.pos (hz j hj)).ne')]

/-- Finite canonical interpolant vanishing `\eqref{fsubnjay2}`: $f_{j,N}(z_k) = 0$ for
$k \le N$, $k \ne j$. -/
theorem finiteExtremalInterp_apply_of_ne {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {N : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1)
    (hinj : Set.InjOn z (Set.Iic N)) {j k : ℕ} (hj : j ≤ N) (hk : k ≤ N) (hkj : k ≠ j) :
    finiteExtremalInterp p q hpq N z hz hinj j (z k) = 0 := by
  simpa [hkj] using (finiteExtremalInterp_spec hpq hz hinj hj).1 k hk

theorem finiteExtremalInterp_minNorm {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {N : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1)
    (hinj : Set.InjOn z (Set.Iic N)) {j : ℕ} (hj : j ≤ N) {h : LpAnalytic p}
    (hhj : (((1 - ‖z j‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * h (z j) = 1)
    (hhk : ∀ k ≤ N, k ≠ j → h (z k) = 0) :
    ‖finiteExtremalInterp p q hpq N z hz hinj j‖ ≤ ‖h‖ := by
  refine (finiteExtremalInterp_spec hpq hz hinj hj).2 h fun k hk ↦ ?_
  by_cases hkj : k = j
  · subst hkj; simp only [↓reduceIte]
    have hwt : (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (weight_pos_of_mem hpq.symm.pos (hz k hk)).ne'
    refine mul_left_cancel₀ hwt ?_
    rw [hhj, norm_evalKernel, Complex.ofReal_div, Complex.ofReal_one, mul_one_div_cancel hwt]
  · simp [hkj, hhk k hk hkj]

theorem finiteExtremalInterp_ne_zero {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {N : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1)
    (hinj : Set.InjOn z (Set.Iic N)) {j : ℕ} (hj : j ≤ N) :
    finiteExtremalInterp p q hpq N z hz hinj j ≠ 0 := fun h0 ↦ by
  have h1 := finiteExtremalInterp_apply_self hpq hz hinj hj
  rw [h0, zero_apply, mul_zero] at h1; exact zero_ne_one h1

theorem norm_finiteExtremalInterp_pos {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {N : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1)
    (hinj : Set.InjOn z (Set.Iic N)) {j : ℕ} (hj : j ≤ N) :
    0 < ‖finiteExtremalInterp p q hpq N z hz hinj j‖ :=
  norm_pos_iff.mpr (finiteExtremalInterp_ne_zero hpq hz hinj hj)

theorem norm_finiteExtremalInterp_monotone {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {N₁ N₂ : ℕ} {z : ℕ → ℂ} (hz₂ : ∀ k ≤ N₂, z k ∈ ball (0 : ℂ) 1)
    (hinj₂ : Set.InjOn z (Set.Iic N₂)) {j : ℕ} (hN : N₁ ≤ N₂) :
    ‖finiteExtremalInterp p q hpq N₁ z (fun k hk ↦ hz₂ k (hk.trans hN))
      (hinj₂.mono (Set.Iic_subset_Iic.mpr hN)) j‖ ≤
    ‖finiteExtremalInterp p q hpq N₂ z hz₂ hinj₂ j‖ := by
  by_cases hj : j ≤ N₁
  · exact finiteExtremalInterp_minNorm hpq _ _ hj
      (finiteExtremalInterp_apply_self hpq hz₂ hinj₂ (hj.trans hN))
      fun k hk hkj ↦ finiteExtremalInterp_apply_of_ne hpq hz₂ hinj₂ (hj.trans hN)
        (hk.trans hN) hkj
  · rw [finiteExtremalInterp_of_gt hpq _ _ (not_le.mp hj), norm_zero]; exact norm_nonneg _

theorem monotone_norm_finiteExtremalInterp {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hinj : Function.Injective z) (j : ℕ) :
    Monotone (fun N : ℕ ↦
      ‖finiteExtremalInterp p q hpq N z (fun k _ ↦ hz k) hinj.injOn j‖) := by
  intro N₁ N₂ hN; dsimp only
  by_cases hj : j ≤ N₁
  · exact finiteExtremalInterp_minNorm hpq _ _ hj
      (finiteExtremalInterp_apply_self hpq _ hinj.injOn (hj.trans hN))
      fun k hk hkj ↦ finiteExtremalInterp_apply_of_ne hpq _ hinj.injOn (hj.trans hN)
        (hk.trans hN) hkj
  · rw [finiteExtremalInterp_of_gt hpq _ _ (not_le.mp hj), norm_zero]; exact norm_nonneg _

/-- Infinite canonical interpolation equations `\eqref{fsubj1}`--`\eqref{fsubj2}` at index $j$. -/
def IsInfiniteInterpolantAt (p q : ℝ) (z : ℕ → ℂ) (j : ℕ) (f : LpAnalytic p) : Prop :=
  (((1 - ‖z j‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * f (z j) = 1 ∧ ∀ k : ℕ, k ≠ j → f (z k) = 0

theorem isInfiniteInterpolantAt_def (p q : ℝ) (z : ℕ → ℂ) (j : ℕ) (f : LpAnalytic p) :
    IsInfiniteInterpolantAt p q z j f =
      ((((1 - ‖z j‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * f (z j) = 1 ∧ ∀ k : ℕ, k ≠ j → f (z k) = 0) :=
  by rfl

theorem isInfiniteInterpolantAt_iff {p q : ℝ} {z : ℕ → ℂ} {j : ℕ} {f : LpAnalytic p} :
    IsInfiniteInterpolantAt p q z j f ↔
      (((1 - ‖z j‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * f (z j) = 1 ∧ ∀ k : ℕ, k ≠ j → f (z k) = 0 :=
  by rfl

theorem isInfiniteInterpolantAt_iff_weighted {p q : ℝ} (hq : 0 < q) {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) {j : ℕ} {f : LpAnalytic p} :
    IsInfiniteInterpolantAt p q z j f ↔
      (((1 - ‖z j‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * f (z j) = 1 ∧
      ∀ k : ℕ, k ≠ j → (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * f (z k) = 0 := by
  rw [isInfiniteInterpolantAt_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun k _ ↦ ?_
  have hwt : (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (weight_pos_of_mem hq (hz k)).ne'
  exact ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.mp h).resolve_left hwt⟩

/-- Existence predicate for the canonical infinite minimal-norm interpolant $f_j \in \ell^p_A$. -/
def HasExtremalInterp (p q : ℝ) (z : ℕ → ℂ) (j : ℕ) : Prop :=
  ∃ f : LpAnalytic p, IsInfiniteInterpolantAt p q z j f

theorem hasExtremalInterp_def (p q : ℝ) (z : ℕ → ℂ) (j : ℕ) :
    HasExtremalInterp p q z j = (∃ f : LpAnalytic p, IsInfiniteInterpolantAt p q z j f) := by rfl

@[simp, grind =] theorem hasExtremalInterp_iff {p q : ℝ} {z : ℕ → ℂ} {j : ℕ} :
    HasExtremalInterp p q z j ↔ ∃ f : LpAnalytic p, IsInfiniteInterpolantAt p q z j f := by rfl

/-- Unique existence of the minimum-norm infinite interpolant $f_j \in \ell^p_A$ whenever
`HasExtremalInterp p q z j` holds ($1 < p < \infty$). -/
theorem existsUnique_minNorm_infiniteInterp {p q : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) {j : ℕ}
    (hex : HasExtremalInterp p q z j) :
    ∃! f₀ : LpAnalytic p, IsInfiniteInterpolantAt p q z j f₀ ∧
      ∀ f : LpAnalytic p, IsInfiniteInterpolantAt p q z j f → ‖f₀‖ ≤ ‖f‖ := by
  let C : Set (LpAnalytic p) := {f : LpAnalytic p | IsInfiniteInterpolantAt p q z j f}
  have hC_ne : C.Nonempty := hasExtremalInterp_iff.mp hex
  have hC_closed : IsClosed C := by
    let wtj : ℂ := (((1 - ‖z j‖ ^ q) ^ (1 / q) : ℝ) : ℂ)
    have heq : C = {f : LpAnalytic p | wtj * evalCLM p (z j) (hz j) f = 1} ∩
        ⋂ k : {k : ℕ // k ≠ j}, {f : LpAnalytic p | evalCLM p (z k.1) (hz k.1) f = 0} := by
      ext f
      simp only [C, Set.mem_ofPred_eq, isInfiniteInterpolantAt_iff, Set.mem_inter_iff,
        Set.mem_iInter, evalCLM_apply, Subtype.forall, wtj]
    rw [heq]
    exact IsClosed.inter (isClosed_eq (continuous_const.mul (evalCLM p (z j) (hz j)).continuous)
      continuous_const) (isClosed_iInter fun k ↦
      isClosed_eq (evalCLM p (z k.1) (hz k.1)).continuous continuous_const)
  have hC_conv : Convex ℝ C := fun f₁ hf₁ f₂ hf₂ a b ha hb hab ↦ by
    refine ⟨?_, fun k hkj ↦ ?_⟩
    · simp only [add_apply, real_smul_apply]
      calc (((1 - ‖z j‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * ((a : ℂ) * f₁ (z j) + (b : ℂ) * f₂ (z j))
          = (a : ℂ) * ((((1 - ‖z j‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * f₁ (z j)) +
            (b : ℂ) * ((((1 - ‖z j‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * f₂ (z j)) := by ring
        _ = (a : ℂ) * 1 + (b : ℂ) * 1 := by rw [hf₁.1, hf₂.1]
        _ = ((a + b : ℝ) : ℂ) := by push_cast; ring
        _ = 1 := by rw [hab, Complex.ofReal_one]
    · simp only [add_apply, real_smul_apply, hf₁.2 k hkj, hf₂.2 k hkj, mul_zero, add_zero]
  exact existsUnique_norm_eq_sInf_of_isClosed_convex hp hC_ne hC_closed hC_conv

/-- The unique minimum-norm canonical infinite interpolant $f_j \in \ell^p_A$ satisfying
`\eqref{fsubj1}`--`\eqref{fsubj2}`, given `HasExtremalInterp p q z j`. -/
noncomputable def extremalInterp (p q : ℝ) [Fact (1 ≤ p)]
    (hpq : p.HolderConjugate q) (z : ℕ → ℂ) (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (j : ℕ)
    (hex : HasExtremalInterp p q z j) : LpAnalytic p :=
  Classical.choose (existsUnique_minNorm_infiniteInterp hpq.lt hz hex).exists

theorem extremalInterp_isInfiniteInterpolantAt {p q : ℝ} [Fact (1 ≤ p)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) {j : ℕ}
    (hex : HasExtremalInterp p q z j) :
    IsInfiniteInterpolantAt p q z j (extremalInterp p q hpq z hz j hex) :=
  (Classical.choose_spec (existsUnique_minNorm_infiniteInterp hpq.lt hz hex).exists).1

theorem extremalInterp_apply_self {p q : ℝ} [Fact (1 ≤ p)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) {j : ℕ}
    (hex : HasExtremalInterp p q z j) :
    (((1 - ‖z j‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * extremalInterp p q hpq z hz j hex (z j) = 1 :=
  (extremalInterp_isInfiniteInterpolantAt hpq hz hex).1

theorem extremalInterp_apply_of_ne {p q : ℝ} [Fact (1 ≤ p)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) {j : ℕ}
    (hex : HasExtremalInterp p q z j) {k : ℕ} (hkj : k ≠ j) :
    extremalInterp p q hpq z hz j hex (z k) = 0 :=
  (extremalInterp_isInfiniteInterpolantAt hpq hz hex).2 k hkj

theorem extremalInterp_minNorm {p q : ℝ} [Fact (1 ≤ p)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) {j : ℕ}
    (hex : HasExtremalInterp p q z j) {f : LpAnalytic p}
    (hf : IsInfiniteInterpolantAt p q z j f) :
    ‖extremalInterp p q hpq z hz j hex‖ ≤ ‖f‖ :=
  (Classical.choose_spec (existsUnique_minNorm_infiniteInterp hpq.lt hz hex).exists).2 f hf

theorem extremalInterp_unique {p q : ℝ} [Fact (1 ≤ p)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) {j : ℕ}
    (hex : HasExtremalInterp p q z j) {f : LpAnalytic p}
    (hf : IsInfiniteInterpolantAt p q z j f)
    (hf_min : ∀ h : LpAnalytic p, IsInfiniteInterpolantAt p q z j h → ‖f‖ ≤ ‖h‖) :
    f = extremalInterp p q hpq z hz j hex :=
  (existsUnique_minNorm_infiniteInterp hpq.lt hz hex).unique ⟨hf, hf_min⟩
    (Classical.choose_spec (existsUnique_minNorm_infiniteInterp hpq.lt hz hex).exists)

theorem extremalInterp_ne_zero {p q : ℝ} [Fact (1 ≤ p)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) {j : ℕ}
    (hex : HasExtremalInterp p q z j) :
    extremalInterp p q hpq z hz j hex ≠ 0 := fun h0 ↦ by
  have h1 := extremalInterp_apply_self hpq hz hex
  rw [h0, zero_apply, mul_zero] at h1; exact zero_ne_one h1

theorem norm_extremalInterp_pos {p q : ℝ} [Fact (1 ≤ p)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) {j : ℕ}
    (hex : HasExtremalInterp p q z j) :
    0 < ‖extremalInterp p q hpq z hz j hex‖ :=
  norm_pos_iff.mpr (extremalInterp_ne_zero hpq hz hex)

end CanonicalInterpolants

/-! ### Dual Subspaces, Metric Projections, Residuals, and Norm Convergence -/

section DualSubspacesAndProjections

/-- Finite span $\mathscr{N}_{j,N} = \mathrm{span}\{\hat\Lambda_{z_k} : 0 \le k \le N, k \ne j\}$
in $\ell^q_A$. -/
noncomputable def finiteDualOtherSpan (q : ℝ) [Fact (1 ≤ q)] (N : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (j : ℕ) : Submodule ℂ (LpAnalytic q) :=
  Submodule.span ℂ (Set.range fun k : {k : Fin (N + 1) // k.1 ≠ j} ↦
    normEvalKernel q (z k.1.1) (hz k.1.1 (Nat.lt_succ_iff.mp k.1.isLt)))

theorem finiteDualOtherSpan_def (q : ℝ) [Fact (1 ≤ q)] (N : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (j : ℕ) :
    finiteDualOtherSpan q N z hz j = Submodule.span ℂ (Set.range fun k : {k : Fin (N + 1) //
      k.1 ≠ j} ↦ normEvalKernel q (z k.1.1) (hz k.1.1 (Nat.lt_succ_iff.mp k.1.isLt))) := by rfl

theorem normEvalKernel_mem_finiteDualOtherSpan (q : ℝ) [Fact (1 ≤ q)] {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) {j k : ℕ} (hk : k ≤ N) (hkj : k ≠ j) :
    normEvalKernel q (z k) (hz k hk) ∈ finiteDualOtherSpan q N z hz j := by
  rw [finiteDualOtherSpan_def]
  exact Submodule.subset_span ⟨⟨⟨k, Nat.lt_succ_of_le hk⟩, hkj⟩, rfl⟩

theorem isClosed_finiteDualOtherSpan (q : ℝ) [Fact (1 ≤ q)] (N : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (j : ℕ) :
    IsClosed (finiteDualOtherSpan q N z hz j : Set (LpAnalytic q)) := by
  have _ : FiniteDimensional ℂ (finiteDualOtherSpan q N z hz j) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  exact (finiteDualOtherSpan q N z hz j).isClosed_of_finiteDimensional

theorem finiteDualOtherSpan_mono (q : ℝ) [Fact (1 ≤ q)] {N₁ N₂ : ℕ} {z : ℕ → ℂ}
    (hz₂ : ∀ k ≤ N₂, z k ∈ ball (0 : ℂ) 1) (j : ℕ) (hN : N₁ ≤ N₂) :
    finiteDualOtherSpan q N₁ z (fun k hk ↦ hz₂ k (hk.trans hN)) j ≤
      finiteDualOtherSpan q N₂ z hz₂ j := by
  rw [finiteDualOtherSpan_def, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  exact normEvalKernel_mem_finiteDualOtherSpan q hz₂
    ((Nat.lt_succ_iff.mp k.1.isLt).trans hN) k.2

/-- Closed infinite span $\mathscr{N}_j = \overline{\mathrm{span}}\{\hat\Lambda_{z_k} : k \ne j\}$
in $\ell^q_A$. -/
noncomputable def dualOtherSpan (q : ℝ) [Fact (1 ≤ q)] (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (j : ℕ) : Submodule ℂ (LpAnalytic q) :=
  (Submodule.span ℂ
    {g : LpAnalytic q | ∃ k : ℕ, k ≠ j ∧ g = normEvalKernel q (z k) (hz k)}).topologicalClosure

theorem dualOtherSpan_def (q : ℝ) [Fact (1 ≤ q)] (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (j : ℕ) :
    dualOtherSpan q z hz j = (Submodule.span ℂ {g : LpAnalytic q |
      ∃ k : ℕ, k ≠ j ∧ g = normEvalKernel q (z k) (hz k)}).topologicalClosure := by rfl

theorem isClosed_dualOtherSpan (q : ℝ) [Fact (1 ≤ q)] (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (j : ℕ) :
    IsClosed (dualOtherSpan q z hz j : Set (LpAnalytic q)) :=
  Submodule.isClosed_topologicalClosure _

theorem normEvalKernel_mem_dualOtherSpan (q : ℝ) [Fact (1 ≤ q)] {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) {j k : ℕ} (hkj : k ≠ j) :
    normEvalKernel q (z k) (hz k) ∈ dualOtherSpan q z hz j :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, hkj, rfl⟩)

theorem finiteDualOtherSpan_le_dualOtherSpan (q : ℝ) [Fact (1 ≤ q)] (N : ℕ) {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (j : ℕ) :
    finiteDualOtherSpan q N z (fun k _ ↦ hz k) j ≤ dualOtherSpan q z hz j := by
  rw [finiteDualOtherSpan_def, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  exact normEvalKernel_mem_dualOtherSpan q hz k.2

theorem pairing_eq_zero_of_mem_finiteDualOtherSpan {p q : ℝ} [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {N : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1)
    {j : ℕ} {f : LpAnalytic p} (hf : ∀ k ≤ N, k ≠ j → f (z k) = 0)
    {m : LpAnalytic q} (hm : m ∈ finiteDualOtherSpan q N z hz j) :
    pairing f m = 0 := by
  rw [finiteDualOtherSpan_def] at hm
  refine Submodule.span_induction (p := fun m _ ↦ pairing f m = 0) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨k, rfl⟩
    rw [pairing_normEvalKernel, hf k.1.1 (Nat.lt_succ_iff.mp k.1.isLt) k.2, mul_zero]
  · exact pairing_zero_right f
  · intro x y _ _ hx hy; rw [pairing_add_right hpq, hx, hy, add_zero]
  · intro c x _ hx; rw [pairing_smul_right, hx, mul_zero]

theorem pairing_eq_zero_of_mem_dualOtherSpan {p q : ℝ} [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    {j : ℕ} {f : LpAnalytic p} (hf : ∀ k : ℕ, k ≠ j → f (z k) = 0)
    {m : LpAnalytic q} (hm : m ∈ dualOtherSpan q z hz j) :
    pairing f m = 0 := by
  let L : LpAnalytic q →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun y ↦ pairing f y
      map_add' := fun y₁ y₂ ↦ pairing_add_right hpq f y₁ y₂
      map_smul' := fun c y ↦ pairing_smul_right c f y }
    ‖f‖ (norm_pairing_le hpq f)
  have hle : dualOtherSpan q z hz j ≤ LinearMap.ker L.toLinearMap := by
    rw [dualOtherSpan_def]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_eq L.continuous continuous_const)
    rintro _ ⟨k, hkj, rfl⟩
    change pairing f (normEvalKernel q (z k) (hz k)) = 0
    rw [pairing_normEvalKernel, hf k hkj, mul_zero]
  exact hle hm

/-- Nearest-point metric projection $m_{j,N}$ of $\hat\Lambda_{z_j}$ onto $\mathscr{N}_{j,N}$
when $j \le N$, and $0$ when $N < j$. -/
noncomputable def finiteDualMetricProj (q : ℝ) [Fact (1 ≤ q)] (hq : 1 < q) (N : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (j : ℕ) : LpAnalytic q :=
  if hj : j ≤ N then
    Classical.choose (existsUnique_metricProjection_submodule hq
      (isClosed_finiteDualOtherSpan q N z hz j) (normEvalKernel q (z j) (hz j hj))).exists
  else 0

/-- Dual projection residual $g_{j,N} := \hat\Lambda_{z_j} - m_{j,N}$ when $j \le N$, and $0$ when
$N < j$. -/
noncomputable def finiteDualExtremal (q : ℝ) [Fact (1 ≤ q)] (hq : 1 < q) (N : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (j : ℕ) : LpAnalytic q :=
  if hj : j ≤ N then
    normEvalKernel q (z j) (hz j hj) - finiteDualMetricProj q hq N z hz j
  else 0

theorem finiteDualExtremal_def (q : ℝ) [Fact (1 ≤ q)] (hq : 1 < q) (N : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (j : ℕ) :
    finiteDualExtremal q hq N z hz j =
      if hj : j ≤ N then
        normEvalKernel q (z j) (hz j hj) - finiteDualMetricProj q hq N z hz j
      else 0 := by rfl

theorem finiteDualExtremal_of_le {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q) {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) {j : ℕ} (hj : j ≤ N) :
    finiteDualExtremal q hq N z hz j =
      normEvalKernel q (z j) (hz j hj) - finiteDualMetricProj q hq N z hz j := by
  rw [finiteDualExtremal_def]; simp only [hj, ↓reduceDIte]

theorem finiteDualMetricProj_of_gt (q : ℝ) [Fact (1 ≤ q)] (hq : 1 < q) {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) {j : ℕ} (hj : N < j) :
    finiteDualMetricProj q hq N z hz j = 0 := by
  rw [finiteDualMetricProj]; simp only [not_le.mpr hj, ↓reduceDIte]

theorem finiteDualExtremal_of_gt (q : ℝ) [Fact (1 ≤ q)] (hq : 1 < q) {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) {j : ℕ} (hj : N < j) :
    finiteDualExtremal q hq N z hz j = 0 := by
  rw [finiteDualExtremal_def]; simp only [not_le.mpr hj, ↓reduceDIte]

private lemma finiteDualMetricProj_spec {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q) {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) {j : ℕ} (hj : j ≤ N) :
    finiteDualMetricProj q hq N z hz j ∈ finiteDualOtherSpan q N z hz j ∧
      ∀ m ∈ finiteDualOtherSpan q N z hz j,
        ‖normEvalKernel q (z j) (hz j hj) - finiteDualMetricProj q hq N z hz j‖ ≤
          ‖normEvalKernel q (z j) (hz j hj) - m‖ := by
  have hdef : finiteDualMetricProj q hq N z hz j =
      Classical.choose (existsUnique_metricProjection_submodule hq
        (isClosed_finiteDualOtherSpan q N z hz j) (normEvalKernel q (z j) (hz j hj))).exists := by
    rw [finiteDualMetricProj]; simp only [hj, ↓reduceDIte]
  rw [hdef]
  exact Classical.choose_spec (existsUnique_metricProjection_submodule hq
    (isClosed_finiteDualOtherSpan q N z hz j) (normEvalKernel q (z j) (hz j hj))).exists

theorem finiteDualMetricProj_mem {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q) {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) {j : ℕ} (hj : j ≤ N) :
    finiteDualMetricProj q hq N z hz j ∈ finiteDualOtherSpan q N z hz j :=
  (finiteDualMetricProj_spec hq hz hj).1

theorem finiteDualMetricProj_min {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q) {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) {j : ℕ} (hj : j ≤ N)
    {m : LpAnalytic q} (hm : m ∈ finiteDualOtherSpan q N z hz j) :
    ‖finiteDualExtremal q hq N z hz j‖ ≤ ‖normEvalKernel q (z j) (hz j hj) - m‖ := by
  rw [finiteDualExtremal_of_le hq hz hj]
  exact (finiteDualMetricProj_spec hq hz hj).2 m hm

theorem finiteDualMetricProj_unique {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q) {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) {j : ℕ} (hj : j ≤ N) {m₀ : LpAnalytic q}
    (hm₀ : m₀ ∈ finiteDualOtherSpan q N z hz j)
    (hmin : ∀ m ∈ finiteDualOtherSpan q N z hz j,
      ‖normEvalKernel q (z j) (hz j hj) - m₀‖ ≤ ‖normEvalKernel q (z j) (hz j hj) - m‖) :
    m₀ = finiteDualMetricProj q hq N z hz j :=
  (existsUnique_metricProjection_submodule hq
    (isClosed_finiteDualOtherSpan q N z hz j) (normEvalKernel q (z j) (hz j hj))).unique
    ⟨hm₀, hmin⟩ (finiteDualMetricProj_spec hq hz hj)

theorem finiteDualExtremal_isBirkhoffOrthogonal {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q) {N : ℕ}
    {z : ℕ → ℂ} (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) {j : ℕ} (hj : j ≤ N)
    {m : LpAnalytic q} (hm : m ∈ finiteDualOtherSpan q N z hz j) :
    NormedSpace.IsBirkhoffOrthogonal ℂ (finiteDualExtremal q hq N z hz j) m := by
  rw [finiteDualExtremal_of_le hq hz hj]
  exact (metricProjection_iff_forall_isBirkhoffOrthogonal
    (finiteDualMetricProj_mem hq hz hj)).mp (finiteDualMetricProj_spec hq hz hj).2 m hm

theorem norm_finiteDualExtremal_eq_infDist {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q) {N : ℕ}
    {z : ℕ → ℂ} (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) {j : ℕ} (hj : j ≤ N) :
    ‖finiteDualExtremal q hq N z hz j‖ =
      Metric.infDist (normEvalKernel q (z j) (hz j hj))
        (finiteDualOtherSpan q N z hz j : Set (LpAnalytic q)) := by
  have hne : (finiteDualOtherSpan q N z hz j : Set (LpAnalytic q)).Nonempty :=
    ⟨0, (finiteDualOtherSpan q N z hz j).zero_mem⟩
  refine le_antisymm ?_ ?_
  · rw [Metric.le_infDist hne]
    intro m hm; rw [dist_eq_norm]; exact finiteDualMetricProj_min hq hz hj hm
  · rw [finiteDualExtremal_of_le hq hz hj, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem (finiteDualMetricProj_mem hq hz hj)

theorem pairing_finiteExtremalInterp_finiteDualExtremal {p q : ℝ} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (hinj : Set.InjOn z (Set.Iic N)) {j : ℕ}
    (hj : j ≤ N) :
    pairing (finiteExtremalInterp p q hpq N z hz hinj j)
      (finiteDualExtremal q hpq.symm.lt N z hz j) = 1 := by
  rw [finiteDualExtremal_of_le hpq.symm.lt hz hj, pairing_sub_right hpq, pairing_normEvalKernel,
    finiteExtremalInterp_apply_self hpq hz hinj hj,
    pairing_eq_zero_of_mem_finiteDualOtherSpan hpq hz
      (fun k hk hkj ↦ finiteExtremalInterp_apply_of_ne hpq hz hinj hj hk hkj)
      (finiteDualMetricProj_mem hpq.symm.lt hz hj),
    sub_zero]

theorem finiteDualExtremal_ne_zero {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q) {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (hinj : Set.InjOn z (Set.Iic N)) {j : ℕ}
    (hj : j ≤ N) :
    finiteDualExtremal q hq N z hz j ≠ 0 := fun h0 ↦ by
  have hpq : q.conjExponent.HolderConjugate q := (Real.HolderConjugate.conjExponent hq).symm
  let _ : Fact (1 ≤ q.conjExponent) := ⟨hpq.lt.le⟩
  have h1 := pairing_finiteExtremalInterp_finiteDualExtremal hpq hz hinj hj
  rw [h0, pairing_zero_right] at h1; exact zero_ne_one h1

theorem norm_finiteDualExtremal_pos {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q) {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (hinj : Set.InjOn z (Set.Iic N)) {j : ℕ}
    (hj : j ≤ N) :
    0 < ‖finiteDualExtremal q hq N z hz j‖ :=
  norm_pos_iff.mpr (finiteDualExtremal_ne_zero hq hz hinj hj)

/-- Infinite nearest-point metric projection $m_j$ of $\hat\Lambda_{z_j}$ onto $\mathscr{N}_j$. -/
noncomputable def dualMetricProj (q : ℝ) [Fact (1 ≤ q)] (hq : 1 < q) (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (j : ℕ) : LpAnalytic q :=
  Classical.choose (existsUnique_metricProjection_submodule hq
    (isClosed_dualOtherSpan q z hz j) (normEvalKernel q (z j) (hz j))).exists

/-- Infinite dual projection residual $g_j := \hat\Lambda_{z_j} - m_j \in \ell^q_A$. -/
noncomputable def dualExtremal (q : ℝ) [Fact (1 ≤ q)] (hq : 1 < q) (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (j : ℕ) : LpAnalytic q :=
  normEvalKernel q (z j) (hz j) - dualMetricProj q hq z hz j

theorem dualExtremal_def (q : ℝ) [Fact (1 ≤ q)] (hq : 1 < q) (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (j : ℕ) :
    dualExtremal q hq z hz j = normEvalKernel q (z j) (hz j) - dualMetricProj q hq z hz j := by rfl

private lemma dualMetricProj_spec {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q) (z : ℕ → ℂ)
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (j : ℕ) :
    dualMetricProj q hq z hz j ∈ dualOtherSpan q z hz j ∧
      ∀ m ∈ dualOtherSpan q z hz j,
        ‖normEvalKernel q (z j) (hz j) - dualMetricProj q hq z hz j‖ ≤
          ‖normEvalKernel q (z j) (hz j) - m‖ :=
  Classical.choose_spec (existsUnique_metricProjection_submodule hq
    (isClosed_dualOtherSpan q z hz j) (normEvalKernel q (z j) (hz j))).exists

theorem dualMetricProj_mem {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q) {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (j : ℕ) :
    dualMetricProj q hq z hz j ∈ dualOtherSpan q z hz j :=
  (dualMetricProj_spec hq z hz j).1

theorem dualMetricProj_min {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q) {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (j : ℕ) {m : LpAnalytic q}
    (hm : m ∈ dualOtherSpan q z hz j) :
    ‖dualExtremal q hq z hz j‖ ≤ ‖normEvalKernel q (z j) (hz j) - m‖ :=
  (dualMetricProj_spec hq z hz j).2 m hm

theorem dualMetricProj_unique {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q) {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (j : ℕ) {m₀ : LpAnalytic q}
    (hm₀ : m₀ ∈ dualOtherSpan q z hz j)
    (hmin : ∀ m ∈ dualOtherSpan q z hz j,
      ‖normEvalKernel q (z j) (hz j) - m₀‖ ≤ ‖normEvalKernel q (z j) (hz j) - m‖) :
    m₀ = dualMetricProj q hq z hz j :=
  (existsUnique_metricProjection_submodule hq
    (isClosed_dualOtherSpan q z hz j) (normEvalKernel q (z j) (hz j))).unique
    ⟨hm₀, hmin⟩ (dualMetricProj_spec hq z hz j)

theorem dualExtremal_isBirkhoffOrthogonal {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q) {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (j : ℕ) {m : LpAnalytic q}
    (hm : m ∈ dualOtherSpan q z hz j) :
    NormedSpace.IsBirkhoffOrthogonal ℂ (dualExtremal q hq z hz j) m := by
  rw [dualExtremal_def]
  exact (metricProjection_iff_forall_isBirkhoffOrthogonal
    (dualMetricProj_mem hq hz j)).mp (dualMetricProj_spec hq z hz j).2 m hm

theorem norm_dualExtremal_eq_infDist {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q) {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (j : ℕ) :
    ‖dualExtremal q hq z hz j‖ = Metric.infDist (normEvalKernel q (z j) (hz j))
      (dualOtherSpan q z hz j : Set (LpAnalytic q)) := by
  have hne : (dualOtherSpan q z hz j : Set (LpAnalytic q)).Nonempty :=
    ⟨0, (dualOtherSpan q z hz j).zero_mem⟩
  refine le_antisymm ?_ ?_
  · rw [Metric.le_infDist hne]
    intro m hm; rw [dist_eq_norm]; exact dualMetricProj_min hq hz j hm
  · rw [dualExtremal_def, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem (dualMetricProj_mem hq hz j)

theorem pairing_extremalInterp_dualExtremal {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) {j : ℕ}
    (hex : HasExtremalInterp p q z j) :
    pairing (extremalInterp p q hpq z hz j hex) (dualExtremal q hpq.symm.lt z hz j) = 1 := by
  rw [dualExtremal_def, pairing_sub_right hpq, pairing_normEvalKernel,
    extremalInterp_apply_self hpq hz hex,
    pairing_eq_zero_of_mem_dualOtherSpan hpq hz
      (fun k hkj ↦ extremalInterp_apply_of_ne hpq hz hex hkj)
      (dualMetricProj_mem hpq.symm.lt hz j),
    sub_zero]

theorem norm_finiteDualExtremal_antitone {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q) {M N : ℕ}
    {z : ℕ → ℂ} (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) {j : ℕ} (hj : j ≤ M) (hMN : M ≤ N) :
    ‖finiteDualExtremal q hq N z hz j‖ ≤
      ‖finiteDualExtremal q hq M z (fun k hk ↦ hz k (hk.trans hMN)) j‖ := by
  rw [finiteDualExtremal_of_le hq _ hj]
  exact finiteDualMetricProj_min hq hz (hj.trans hMN)
    (finiteDualOtherSpan_mono q hz j hMN (finiteDualMetricProj_mem hq _ hj))

theorem norm_dualExtremal_le_norm_finiteDualExtremal {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q)
    {N : ℕ} {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) {j : ℕ} (hj : j ≤ N) :
    ‖dualExtremal q hq z hz j‖ ≤ ‖finiteDualExtremal q hq N z (fun k _ ↦ hz k) j‖ := by
  rw [finiteDualExtremal_of_le hq (fun k _ ↦ hz k) hj]
  exact dualMetricProj_min hq hz j
    (finiteDualOtherSpan_le_dualOtherSpan q N hz j
      (finiteDualMetricProj_mem hq (fun k _ ↦ hz k) hj))

private lemma exists_mem_finiteDualOtherSpan_of_mem_span {q : ℝ} [Fact (1 ≤ q)] {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) {j : ℕ} {v : LpAnalytic q}
    (hv : v ∈ Submodule.span ℂ
      {g : LpAnalytic q | ∃ k : ℕ, k ≠ j ∧ g = normEvalKernel q (z k) (hz k)}) :
    ∃ N : ℕ, v ∈ finiteDualOtherSpan q N z (fun k _ ↦ hz k) j := by
  refine Submodule.span_induction (p := fun v _ ↦ ∃ N : ℕ,
    v ∈ finiteDualOtherSpan q N z (fun k _ ↦ hz k) j) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨k, hkj, rfl⟩
    exact ⟨k, normEvalKernel_mem_finiteDualOtherSpan q (fun _ _ ↦ hz _) le_rfl hkj⟩
  · exact ⟨0, (finiteDualOtherSpan q 0 z (fun k _ ↦ hz k) j).zero_mem⟩
  · rintro x y _ _ ⟨N₁, hx⟩ ⟨N₂, hy⟩
    exact ⟨max N₁ N₂, (finiteDualOtherSpan q (max N₁ N₂) z _ j).add_mem
      (finiteDualOtherSpan_mono q _ j (le_max_left _ _) hx)
      (finiteDualOtherSpan_mono q _ j (le_max_right _ _) hy)⟩
  · rintro c x _ ⟨N, hx⟩
    exact ⟨N, (finiteDualOtherSpan q N z _ j).smul_mem c hx⟩

/-- Norm convergence $\|g_{j,N}\|_q \to \|g_j\|_q$ as $N \to \infty$. -/
theorem tendsto_norm_finiteDualExtremal_atTop {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q)
    {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (j : ℕ) :
    Tendsto (fun N : ℕ ↦ ‖finiteDualExtremal q hq N z (fun k _ ↦ hz k) j‖) atTop
      (𝓝 ‖dualExtremal q hq z hz j‖) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let S : Submodule ℂ (LpAnalytic q) := Submodule.span ℂ
    {g : LpAnalytic q | ∃ k : ℕ, k ≠ j ∧ g = normEvalKernel q (z k) (hz k)}
  have hmem_cl : dualMetricProj q hq z hz j ∈ closure (S : Set (LpAnalytic q)) := by
    rw [← Submodule.topologicalClosure_coe]; exact dualMetricProj_mem hq hz j
  obtain ⟨v, hvS, hv_dist⟩ := Metric.mem_closure_iff.mp hmem_cl ε hε
  obtain ⟨N₀, hvN₀⟩ := exists_mem_finiteDualOtherSpan_of_mem_span hz hvS
  refine ⟨max j N₀, fun N hN ↦ ?_⟩
  have hjN : j ≤ N := (le_max_left j N₀).trans hN
  have hvN : v ∈ finiteDualOtherSpan q N z (fun k _ ↦ hz k) j :=
    finiteDualOtherSpan_mono q (fun k _ ↦ hz k) j ((le_max_right j N₀).trans hN) hvN₀
  have hle := norm_dualExtremal_le_norm_finiteDualExtremal hq hz hjN
  have hup : ‖finiteDualExtremal q hq N z (fun k _ ↦ hz k) j‖ ≤
      ‖dualExtremal q hq z hz j‖ + dist (dualMetricProj q hq z hz j) v := by
    calc ‖finiteDualExtremal q hq N z (fun k _ ↦ hz k) j‖
        ≤ ‖normEvalKernel q (z j) (hz j) - v‖ :=
          finiteDualMetricProj_min hq (fun k _ ↦ hz k) hjN hvN
      _ = ‖dualExtremal q hq z hz j + (dualMetricProj q hq z hz j - v)‖ := by
          rw [dualExtremal_def]; abel_nf
      _ ≤ ‖dualExtremal q hq z hz j‖ + ‖dualMetricProj q hq z hz j - v‖ := norm_add_le _ _
      _ = ‖dualExtremal q hq z hz j‖ + dist (dualMetricProj q hq z hz j) v := by rw [dist_eq_norm]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]; linarith

/-- Norm convergence $g_{j,N} \to g_j$ in $\ell^q_A$ as $N \to \infty$, proved via the
Cheng--Ross lower $r$-Pythagorean inequality `exists_lower_pythagorean`. -/
theorem tendsto_finiteDualExtremal_atTop {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q)
    {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (j : ℕ) :
    Tendsto (fun N : ℕ ↦ finiteDualExtremal q hq N z (fun k _ ↦ hz k) j) atTop
      (𝓝 (dualExtremal q hq z hz j)) := by
  let r : ℝ := max 2 q
  have hr : 1 < r := lt_of_lt_of_le one_lt_two (le_max_left 2 q)
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hqr : (q ≤ 2 ∧ 2 ≤ r) ∨ (2 ≤ q ∧ q ≤ r) := by
    by_cases hq2 : q ≤ 2
    · exact Or.inl ⟨hq2, le_max_left 2 q⟩
    · exact Or.inr ⟨(not_le.mp hq2).le, le_max_right 2 q⟩
  obtain ⟨K, hK, hpyth⟩ := exists_lower_pythagorean (p := q) (r := r) hq hr hqr
  let g : LpAnalytic q := dualExtremal q hq z hz j
  let gN : ℕ → LpAnalytic q := fun N ↦ finiteDualExtremal q hq N z (fun k _ ↦ hz k) j
  have hdiff_pow : ∀ᶠ N : ℕ in atTop, ‖gN N - g‖ ^ r ≤ K⁻¹ * (‖gN N‖ ^ r - ‖g‖ ^ r) := by
    filter_upwards [eventually_ge_atTop j] with N hjN
    have hmem : gN N - g ∈ dualOtherSpan q z hz j := by
      have hsub : gN N - g = dualMetricProj q hq z hz j -
          finiteDualMetricProj q hq N z (fun k _ ↦ hz k) j := by
        dsimp [gN, g]; rw [finiteDualExtremal_of_le hq _ hjN, dualExtremal_def]; abel
      rw [hsub]
      exact (dualOtherSpan q z hz j).sub_mem (dualMetricProj_mem hq hz j)
        (finiteDualOtherSpan_le_dualOtherSpan q N hz j
          (finiteDualMetricProj_mem hq (fun k _ ↦ hz k) hjN))
    have hle := hpyth g (gN N - g) (dualExtremal_isBirkhoffOrthogonal hq hz j hmem)
    rw [show g + (gN N - g) = gN N by abel] at hle
    exact (le_inv_mul_iff₀' hK).mpr (by linarith)
  have hbound_lim : Tendsto (fun N : ℕ ↦ K⁻¹ * (‖gN N‖ ^ r - ‖g‖ ^ r)) atTop (𝓝 0) := by
    have hrpow := ((tendsto_norm_finiteDualExtremal_atTop hq hz j).rpow_const
      (Or.inr hr_pos.le)).sub_const (‖g‖ ^ r)
    simpa [g] using hrpow.const_mul K⁻¹
  have hpow_lim : Tendsto (fun N : ℕ ↦ ‖gN N - g‖ ^ r) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) r)
      hdiff_pow hbound_lim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_lim := hpow_lim.rpow_const (p := 1 / r) (Or.inr (by positivity))
  rw [Real.zero_rpow (one_div_ne_zero hr_pos.ne')] at hnorm_lim
  refine hnorm_lim.congr fun N ↦ ?_
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr_pos.ne', Real.rpow_one]

end DualSubspacesAndProjections

end LpAnalytic

end Papers.arxiv_2210_05823

end
