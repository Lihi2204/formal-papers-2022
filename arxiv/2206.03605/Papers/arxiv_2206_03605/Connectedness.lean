module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Comerford, Anca Radulescu, Kieran
   Cavanagh, "Mandelbrot sets for fixed template iterations", arXiv:2206.03605,
   https://arxiv.org/abs/2206.03605v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03605.Defs

import PaperLib.Dynamics.Complex.PolynomialLemniscate
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Topology.ConnectedComponents

/-!
# Connectedness Locus and Normality Characterizations for Fixed-Template Iterations

This module formalizes in Lean with standard axioms the topological connectedness equivalences
characterizing the fixed-template Mandelbrot set $\mathcal{M}^s$ and the extended-normality
characterization of the iterated Julia sets $\mathcal{J}^s_m$.

## Main declarations

- **Planar frontier connectedness**:
  `Papers.arxiv_2206_03605.isConnected_frontier_iff_of_isCompact_of_isConnected_compl`,
  `Papers.arxiv_2206_03605.isConnected_iteratedJulia_iff_isConnected_iteratedFilledJulia`,
  `Papers.arxiv_2206_03605.isConnected_juliaSet_iff_isConnected_filledJulia`.
- **Lemniscate exhaustion and postcritical connectedness criterion**:
  `Papers.arxiv_2206_03605.isConnected_iteratedFilledJulia_of_forall_zero_mem`,
  `Papers.arxiv_2206_03605.forall_zero_mem_iteratedFilledJulia_of_isConnected_filledJulia`.
- **Six-fold characterization of $\mathcal{M}^s$ (Lemma 1.2)**:
  `Papers.arxiv_2206_03605.mem_fixedTemplateMandelbrot_iff_isConnected_filledJulia`,
  `Papers.arxiv_2206_03605.mem_fixedTemplateMandelbrot_iff_isConnected_juliaSet`,
  `Papers.arxiv_2206_03605
    .mem_fixedTemplateMandelbrot_iff_forall_isConnected_iteratedFilledJulia`,
  `Papers.arxiv_2206_03605.mem_fixedTemplateMandelbrot_iff_forall_isConnected_iteratedJulia`,
  `Papers.arxiv_2206_03605.characterizing_fixedTemplateMandelbrot`.
- **Extended-normality locus characterization of $\mathcal{J}^s_m$**:
  `Papers.arxiv_2206_03605.compl_iteratedJulia_eq_extendedNormalLocus`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.03605v1`):
- Section 1, line 102 (normality characterization of iterated Julia sets $\mathcal{J}^s_m$):
  `compl_iteratedJulia_eq_extendedNormalLocus`.
- Section 1, Lemma 1.2 (`\label{CharacterizingM}`, lines 144–156):
  `isConnected_iteratedJulia_iff_isConnected_iteratedFilledJulia`,
  `isConnected_iteratedFilledJulia_of_forall_zero_mem`,
  `forall_zero_mem_iteratedFilledJulia_of_isConnected_filledJulia`,
  `characterizing_fixedTemplateMandelbrot`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_03605

open Bornology Filter Function Metric Polynomial Set
open scoped Topology

/-! ### Planar Frontier Connectedness Equivalence -/

/-- For a compact set $K \subseteq \mathbb{C}$ whose complement $K^c$ is connected, $K$ is
connected if and only if its topological frontier $\partial K$ is connected. -/
theorem isConnected_frontier_iff_of_isCompact_of_isConnected_compl {K : Set ℂ}
    (hK : IsCompact K) (hKc : IsConnected Kᶜ) : IsConnected K ↔ IsConnected (frontier K) := by
  constructor
  · intro hK_conn
    refine ⟨?_, ?_⟩
    · by_contra hemp
      rw [not_nonempty_iff_eq_empty, frontier_eq_empty_iff] at hemp
      rcases hemp with rfl | rfl
      · exact hK_conn.nonempty.ne_empty rfl
      · exact hKc.nonempty.ne_empty (by simp)
    · by_contra hnot
      have huniv : (K ∪ closure Kᶜ)ᶜ = ∅ := by
        ext z; simp only [mem_compl_iff, mem_union, mem_empty_iff_false, iff_false, not_or]
        exact fun ⟨hzK, hzC⟩ ↦ hzC (subset_closure hzK)
      have hinter : K ∩ closure Kᶜ = frontier K := by
        rw [frontier_eq_closure_inter_closure, hK.isClosed.closure_eq]
      exact TauCeti.not_isPreconnected_compl_union_of_not_isPreconnected_inter
        hK.isClosed isClosed_closure hK_conn.isPreconnected hKc.isPreconnected.closure
        (hinter ▸ hK.isBounded.subset hK.isClosed.frontier_subset)
        (hinter ▸ hnot)
        (huniv ▸ isPreconnected_empty)
  · intro hfr_conn
    obtain ⟨z₀, hz₀⟩ := hfr_conn.nonempty
    refine ⟨⟨z₀, hK.isClosed.frontier_subset hz₀⟩, ?_⟩
    have hpre : IsPreconnected (Kᶜ)ᶜ :=
      TauCeti.isPreconnected_compl_of_isPreconnected_frontier hK.isClosed.isOpen_compl
        (frontier_compl K ▸ hfr_conn.isPreconnected)
    simpa only [compl_compl] using hpre

/-- When $\forall i,\, 2 \le \mathrm{deg}_i$, $\mathcal{J}^s_m$ is connected if and only if
$\mathcal{K}^s_m$ is connected. -/
theorem isConnected_iteratedJulia_iff_isConnected_iteratedFilledJulia {D : ℕ} {c : Fin D → ℂ}
    {deg : Fin D → ℕ} (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) (m : ℕ) :
    IsConnected (iteratedJulia c deg s m) ↔ IsConnected (iteratedFilledJulia c deg s m) := by
  rw [iteratedJulia_def]
  exact (isConnected_frontier_iff_of_isCompact_of_isConnected_compl
    (isCompact_iteratedFilledJulia hdeg s m)
    (compl_iteratedFilledJulia hdeg s m ▸ isConnected_iteratedBasinInf hdeg s m)).symm

/-- When $\forall i,\, 2 \le \mathrm{deg}_i$, $\mathcal{J}^s$ is connected if and only if
$\mathcal{K}^s$ is connected. -/
theorem isConnected_juliaSet_iff_isConnected_filledJulia {D : ℕ} {c : Fin D → ℂ}
    {deg : Fin D → ℕ} (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) :
    IsConnected (juliaSet c deg s) ↔ IsConnected (filledJulia c deg s) :=
  isConnected_iteratedJulia_iff_isConnected_iteratedFilledJulia hdeg s 0

/-! ### Lemniscate Exhaustion and Postcritical Connectedness Criterion -/

private noncomputable def iteratedLemniscate {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ)
    (s : ℕ → Fin D) (m n : ℕ) : Set ℂ :=
  templateComp c deg s m (m + n) ⁻¹' Metric.ball 0 (templateEscapeRadius c)

private lemma closure_iteratedLemniscate_succ_subset {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) (m n : ℕ) :
    closure (iteratedLemniscate c deg s m (n + 1)) ⊆ iteratedLemniscate c deg s m n := by
  have hsub : iteratedLemniscate c deg s m (n + 1) ⊆
      templateComp c deg s m (m + n + 1) ⁻¹' Metric.closedBall 0 (templateEscapeRadius c) := by
    intro z hz
    simpa only [iteratedLemniscate, add_assoc, mem_preimage] using ball_subset_closedBall hz
  refine (closure_minimal hsub
    (isClosed_closedBall.preimage (continuous_templateComp c deg s m (m + n + 1)))).trans ?_
  intro z hz
  simp only [mem_preimage, mem_closedBall, dist_zero_right] at hz
  simp only [iteratedLemniscate, mem_preimage, mem_ball, dist_zero_right]
  by_contra hnot; push Not at hnot
  have hstep : 2 * ‖templateComp c deg s m (m + n) z‖ ≤
      ‖templateComp c deg s m (m + n + 1) z‖ := by
    rw [templateComp_succ_of_le c deg s (Nat.le_add_right m n), templateStepMap_def,
      unicriticalStepMap_def]
    have hz3 : 3 ≤ ‖templateComp c deg s m (m + n) z‖ :=
      (three_le_templateEscapeRadius c).trans hnot
    have hc_le : ‖c (s (m + n))‖ ≤ ‖templateComp c deg s m (m + n) z‖ := by
      linarith [norm_add_one_le_templateEscapeRadius c (s (m + n))]
    have hpow : ‖templateComp c deg s m (m + n) z‖ ^ 2 ≤
        ‖templateComp c deg s m (m + n) z‖ ^ deg (s (m + n)) :=
      pow_le_pow_right₀ (by linarith) (hdeg (s (m + n)))
    have htri : ‖templateComp c deg s m (m + n) z‖ ^ deg (s (m + n)) - ‖c (s (m + n))‖ ≤
        ‖templateComp c deg s m (m + n) z ^ deg (s (m + n)) + c (s (m + n))‖ := by
      simpa only [norm_pow, sub_neg_eq_add, norm_neg] using
        norm_sub_norm_le (templateComp c deg s m (m + n) z ^ deg (s (m + n))) (-c (s (m + n)))
    nlinarith
  linarith [templateEscapeRadius_pos c]

private lemma antitone_iteratedLemniscate {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) (m : ℕ) :
    Antitone (iteratedLemniscate c deg s m) :=
  antitone_nat_of_succ_le fun n ↦
    subset_closure.trans (closure_iteratedLemniscate_succ_subset hdeg s m n)

private lemma iInter_iteratedLemniscate_eq {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) (m : ℕ) :
    (⋂ n, iteratedLemniscate c deg s m n) = iteratedFilledJulia c deg s m := by
  ext z
  simp only [mem_iInter, iteratedLemniscate, mem_preimage, mem_ball, dist_zero_right,
    mem_iteratedFilledJulia_iff_forall_norm_le hdeg]
  refine ⟨fun h n hmn ↦ ?_, fun h k ↦ ?_⟩
  · have hlt := h (n - m)
    rw [Nat.add_sub_of_le hmn] at hlt
    exact hlt.le
  · by_contra hnot; push Not at hnot
    have hle := h (m + k + 1) (by omega)
    rw [templateComp_succ_of_le c deg s (Nat.le_add_right m k), templateStepMap_def,
      unicriticalStepMap_def] at hle
    have hz3 : 3 ≤ ‖templateComp c deg s m (m + k) z‖ :=
      (three_le_templateEscapeRadius c).trans hnot
    have hc_le : ‖c (s (m + k))‖ ≤ ‖templateComp c deg s m (m + k) z‖ := by
      linarith [norm_add_one_le_templateEscapeRadius c (s (m + k))]
    have hpow : ‖templateComp c deg s m (m + k) z‖ ^ 2 ≤
        ‖templateComp c deg s m (m + k) z‖ ^ deg (s (m + k)) :=
      pow_le_pow_right₀ (by linarith) (hdeg (s (m + k)))
    have htri : ‖templateComp c deg s m (m + k) z‖ ^ deg (s (m + k)) - ‖c (s (m + k))‖ ≤
        ‖templateComp c deg s m (m + k) z ^ deg (s (m + k)) + c (s (m + k))‖ := by
      simpa only [norm_pow, sub_neg_eq_add, norm_neg] using
        norm_sub_norm_le (templateComp c deg s m (m + k) z ^ deg (s (m + k))) (-c (s (m + k)))
    nlinarith [templateEscapeRadius_pos c]

private lemma iInter_closure_iteratedLemniscate_eq {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) (m : ℕ) :
    (⋂ n, closure (iteratedLemniscate c deg s m n)) = iteratedFilledJulia c deg s m := by
  refine Subset.antisymm
    (fun z hz ↦ (iInter_iteratedLemniscate_eq hdeg s m) ▸ mem_iInter.mpr fun n ↦
      closure_iteratedLemniscate_succ_subset hdeg s m n (mem_iInter.mp hz (n + 1))) ?_
  rw [← iInter_iteratedLemniscate_eq hdeg s m]
  exact iInter_mono fun _ ↦ subset_closure

private lemma backward_lemniscate_step {D : ℕ} (c : Fin D → ℂ) (deg : Fin D → ℕ)
    (s : ℕ → Fin D) {r M : ℕ} (hrM : r < M) :
    (templateComp c deg s r M ⁻¹' Metric.ball 0 (templateEscapeRadius c)) =
      Complex.unicriticalMap (deg (s r)) 1 (c (s r)) ⁻¹'
        (templateComp c deg s (r + 1) M ⁻¹' Metric.ball 0 (templateEscapeRadius c)) := by
  ext z
  simp only [mem_preimage, Complex.unicriticalMap_def, one_mul]
  rw [← templateComp_comp c deg s (Nat.le_succ r) (Nat.succ_le_of_lt hrM) z,
    templateComp_succ_self, templateStepMap_def, unicriticalStepMap_def]

private lemma backward_lemniscate_props {D : ℕ} (c : Fin D → ℂ) {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) (M : ℕ) :
    ∀ j ≤ M,
      let W : Set ℂ := templateComp c deg s (M - j) M ⁻¹' Metric.ball 0 (templateEscapeRadius c)
      IsOpen W ∧ IsBounded W ∧
        (∀ w ∈ W, IsConnected (connectedComponentIn W w)ᶜ) ∧
        Finite (ConnectedComponents W) := by
  intro j hj
  induction j with
  | zero =>
    dsimp only
    rw [Nat.sub_zero]
    have hball : templateComp c deg s M M ⁻¹' Metric.ball 0 (templateEscapeRadius c) =
        Metric.ball 0 (templateEscapeRadius c) := by
      ext z; simp
    rw [hball]
    have hc0 : IsConnected (Metric.ball (0 : ℂ) (templateEscapeRadius c)) :=
      (convex_ball (0 : ℂ) (templateEscapeRadius c)).isConnected
        (nonempty_ball.mpr (templateEscapeRadius_pos c))
    have : PreconnectedSpace (Metric.ball (0 : ℂ) (templateEscapeRadius c)) :=
      isPreconnected_iff_preconnectedSpace.mp hc0.isPreconnected
    have hcompl_ball : IsConnected (Metric.ball (0 : ℂ) (templateEscapeRadius c))ᶜ := by
      have hcb : IsConnected (Metric.closedBall (0 : ℂ) (templateEscapeRadius c))ᶜ := by
        simpa only [eval_X, preimage_id'] using
          Polynomial.isConnected_compl_preimage_closedBall (P := Polynomial.X) (by simp)
            (templateEscapeRadius c)
      refine ⟨hcb.nonempty.mono (compl_subset_compl.mpr ball_subset_closedBall),
        hcb.isPreconnected.subset_closure (compl_subset_compl.mpr ball_subset_closedBall)
          fun z hz ↦ ?_⟩
      have hRle : templateEscapeRadius c ≤ ‖z‖ :=
        not_lt.mp (by simpa [mem_ball_zero_iff] using hz)
      refine mem_closure_of_tendsto
        (f := fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) * z)
        (by simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
          ((tendsto_const_nhds (x := (1 : ℝ))).add
            tendsto_one_div_add_atTop_nhds_zero_nat)).mul_const z)
        (Eventually.of_forall fun n ↦ by
          rw [mem_compl_iff, mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), not_le]
          nlinarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity,
            templateEscapeRadius_pos c])
    refine ⟨isOpen_ball, isBounded_ball, fun w hw ↦ ?_, Finite.of_subsingleton⟩
    rw [Subset.antisymm (connectedComponentIn_subset _ _)
      (hc0.isPreconnected.subset_connectedComponentIn hw .rfl)]
    exact hcompl_ball
  | succ j ih =>
    obtain ⟨ho, hb, hc, hfin⟩ := ih (by omega)
    dsimp only
    have hrM : M - (j + 1) < M := by omega
    have hsucc_eq : M - (j + 1) + 1 = M - j := by omega
    rw [backward_lemniscate_step c deg s hrM, hsucc_eq]
    have hd1 : 1 ≤ deg (s (M - (j + 1))) := Nat.one_le_of_lt (hdeg _)
    refine ⟨ho.preimage (Complex.continuous_unicriticalMap _ _ _),
      ?_,
      fun _ hw ↦ (Complex.connectedComponentIn_preimage_unicriticalMap_props hd1 one_ne_zero ho hb
        hc hw).2.2.2.1,
      ?_⟩
    · have hev : (Complex.unicriticalPoly (deg (s (M - (j + 1)))) 1 (c (s (M - (j + 1))))).eval =
          Complex.unicriticalMap (deg (s (M - (j + 1)))) 1 (c (s (M - (j + 1)))) :=
        funext (Complex.eval_unicriticalPoly _ _ _)
      rw [← hev]
      exact Polynomial.isBounded_preimage_eval_of_isBounded
        (by rw [Complex.natDegree_unicriticalPoly one_ne_zero]; exact hd1) hb
    · by_cases hbm : c (s (M - (j + 1))) ∈
          templateComp c deg s (M - j) M ⁻¹' Metric.ball 0 (templateEscapeRadius c)
      exacts [(Complex.natCard_connectedComponents_preimage_unicriticalMap_of_mem hd1 one_ne_zero ho
        hb hc hbm hfin).1,
        (Complex.natCard_connectedComponents_preimage_unicriticalMap_of_notMem hd1 one_ne_zero ho hb
          hc hbm).1.mpr hfin]

/-- When $\forall i,\, 2 \le \mathrm{deg}_i$ and $0 \in \mathcal{K}^s_k$ for all $k \ge m$, each
finite backward lemniscate $(Q^s_{m, m+n})^{-1}(B(0, R_c))$ is connected. -/
theorem isConnected_preimage_ball_escapeRadius {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) {m : ℕ}
    (h0 : ∀ k, m ≤ k → (0 : ℂ) ∈ iteratedFilledJulia c deg s k) (n : ℕ) :
    IsConnected
      (templateComp c deg s m (m + n) ⁻¹' Metric.ball 0 (templateEscapeRadius c)) := by
  let M : ℕ := m + n
  have hback : ∀ j ≤ n,
      let W : Set ℂ := templateComp c deg s (M - j) M ⁻¹' Metric.ball 0 (templateEscapeRadius c)
      IsConnected W ∧ IsConnected Wᶜ := by
    intro j hj
    induction j with
    | zero =>
      dsimp only
      rw [Nat.sub_zero]
      have hprops := backward_lemniscate_props c hdeg s M 0 (Nat.zero_le M)
      dsimp only at hprops
      rw [Nat.sub_zero] at hprops
      have hball : templateComp c deg s M M ⁻¹' Metric.ball 0 (templateEscapeRadius c) =
          Metric.ball 0 (templateEscapeRadius c) := by
        ext z; simp
      rw [hball] at hprops ⊢
      refine ⟨(convex_ball (0 : ℂ) (templateEscapeRadius c)).isConnected
        (nonempty_ball.mpr (templateEscapeRadius_pos c)), ?_⟩
      have hw0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (templateEscapeRadius c) :=
        mem_ball_self (templateEscapeRadius_pos c)
      have hsub := hprops.2.2.1 0 hw0
      have heq : connectedComponentIn (Metric.ball (0 : ℂ) (templateEscapeRadius c)) 0 =
          Metric.ball (0 : ℂ) (templateEscapeRadius c) :=
        Subset.antisymm (connectedComponentIn_subset _ _)
          (IsPreconnected.subset_connectedComponentIn
            (convex_ball (0 : ℂ) (templateEscapeRadius c)).isPreconnected hw0 Subset.rfl)
      rwa [heq] at hsub
    | succ j ih =>
      obtain ⟨hWc, hWcc⟩ := ih (by omega)
      have hprops := backward_lemniscate_props c hdeg s M j (by omega)
      dsimp only at hprops ⊢
      have hrM : M - (j + 1) < M := by omega
      have hsucc_eq : M - (j + 1) + 1 = M - j := by omega
      rw [backward_lemniscate_step c deg s hrM, hsucc_eq]
      have hd1 : 1 ≤ deg (s (M - (j + 1))) := Nat.one_le_of_lt (hdeg _)
      have hcmem : c (s (M - (j + 1))) ∈
          templateComp c deg s (M - j) M ⁻¹' Metric.ball 0 (templateEscapeRadius c) := by
        have hz0 := (mem_iteratedFilledJulia_iff_forall_norm_le hdeg).mp
          (h0 (M - (j + 1)) (by omega)) (M + 1) (by omega)
        have hval : templateComp c deg s (M - (j + 1)) (M + 1) 0 =
            templateComp c deg s (M - j) (M + 1) (c (s (M - (j + 1)))) := by
          rw [← templateComp_comp c deg s (by omega : M - (j + 1) ≤ M - j)
            (by omega : M - j ≤ M + 1) 0, ← hsucc_eq, templateComp_succ_self,
            templateStepMap_zero c s hd1]
        rw [hval] at hz0
        simp only [mem_preimage, mem_ball, dist_zero_right]
        by_contra hnot; push Not at hnot
        have hstep : 2 * ‖templateComp c deg s (M - j) M (c (s (M - (j + 1))))‖ ≤
            ‖templateComp c deg s (M - j) (M + 1) (c (s (M - (j + 1))))‖ := by
          rw [templateComp_succ_of_le c deg s (by omega : M - j ≤ M), templateStepMap_def,
            unicriticalStepMap_def]
          have hz3 : 3 ≤ ‖templateComp c deg s (M - j) M (c (s (M - (j + 1))))‖ :=
            (three_le_templateEscapeRadius c).trans hnot
          have hc_le : ‖c (s M)‖ ≤ ‖templateComp c deg s (M - j) M (c (s (M - (j + 1))))‖ := by
            linarith [norm_add_one_le_templateEscapeRadius c (s M)]
          have hpow : ‖templateComp c deg s (M - j) M (c (s (M - (j + 1))))‖ ^ 2 ≤
              ‖templateComp c deg s (M - j) M (c (s (M - (j + 1))))‖ ^ deg (s M) :=
            pow_le_pow_right₀ (by linarith) (hdeg (s M))
          have htri : ‖templateComp c deg s (M - j) M (c (s (M - (j + 1))))‖ ^ deg (s M) -
              ‖c (s M)‖ ≤
              ‖templateComp c deg s (M - j) M (c (s (M - (j + 1)))) ^ deg (s M) + c (s M)‖ := by
            simpa only [norm_pow, sub_neg_eq_add, norm_neg] using
              norm_sub_norm_le
                (templateComp c deg s (M - j) M (c (s (M - (j + 1)))) ^ deg (s M)) (-c (s M))
          nlinarith
        linarith [templateEscapeRadius_pos c]
      have hres := Complex.preimage_unicriticalMap_of_mem hd1 one_ne_zero hprops.1 hWc hprops.2.1
        hWcc hcmem
      exact ⟨hres.2.2.1, hres.2.2.2⟩
  have hn := (hback n le_rfl).1
  rwa [show M - n = m by omega] at hn

/-- If $\forall i,\, 2 \le \mathrm{deg}_i$ and $0 \in \mathcal{K}^s_k$ for all $k \ge m$, then
$\mathcal{K}^s_m$ is connected. -/
theorem isConnected_iteratedFilledJulia_of_forall_zero_mem {D : ℕ} {c : Fin D → ℂ}
    {deg : Fin D → ℕ} (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) {m : ℕ}
    (h0 : ∀ k, m ≤ k → (0 : ℂ) ∈ iteratedFilledJulia c deg s k) :
    IsConnected (iteratedFilledJulia c deg s m) := by
  have hlevel_conn : ∀ n : ℕ, IsConnected (iteratedLemniscate c deg s m n) :=
    isConnected_preimage_ball_escapeRadius hdeg s h0
  rw [← iInter_closure_iteratedLemniscate_eq hdeg s m]
  refine Complex.isConnected_iInter_of_isCompact_antitone
    (antitone_nat_of_succ_le fun n ↦
      closure_mono (subset_closure.trans (closure_iteratedLemniscate_succ_subset hdeg s m n)))
    (fun n ↦ ?_) (fun n ↦ (hlevel_conn n).closure)
  show IsCompact (closure (iteratedLemniscate c deg s m n))
  dsimp only [iteratedLemniscate]
  have hcpt :=
    (backward_lemniscate_props c hdeg s (m + n) n (Nat.le_add_left n m)).2.1.isCompact_closure
  rwa [show m + n - n = m by omega] at hcpt

/-- If $\forall i,\, 2 \le \mathrm{deg}_i$ and the time-$0$ filled Julia set $\mathcal{K}^s$ is
connected, then $0 \in \mathcal{K}^s_m$ for every $m \ge 0$. -/
theorem forall_zero_mem_iteratedFilledJulia_of_isConnected_filledJulia {D : ℕ} {c : Fin D → ℂ}
    {deg : Fin D → ℕ} (hdeg : ∀ i, 2 ≤ deg i) {s : ℕ → Fin D}
    (hconn : IsConnected (filledJulia c deg s)) (m : ℕ) :
    (0 : ℂ) ∈ iteratedFilledJulia c deg s m := by
  by_contra h0
  obtain ⟨K, hK⟩ : ∃ K : ℕ,
      templateEscapeRadius c < ‖templateComp c deg s m (m + 1 + K) 0‖ := by
    rw [mem_iteratedFilledJulia_iff_forall_norm_le hdeg, not_forall] at h0
    obtain ⟨n, hn⟩ := h0
    rw [not_forall] at hn
    obtain ⟨hmn, hgt⟩ := hn
    push Not at hgt
    by_cases heq : n = m
    · subst heq
      rw [templateComp_self, norm_zero] at hgt
      linarith [templateEscapeRadius_pos c]
    · refine ⟨n - (m + 1), ?_⟩
      rwa [show m + 1 + (n - (m + 1)) = n by omega]
  have hcard_ge_two : ∀ n ≥ m + 1 + K,
      2 ≤ Nat.card (ConnectedComponents (iteratedLemniscate c deg s 0 n)) := by
    intro n hn
    have hback_card : ∀ j ≤ n, m + 1 ≤ n - j →
        1 ≤ Nat.card (ConnectedComponents
          (templateComp c deg s (n - j) n ⁻¹' Metric.ball 0 (templateEscapeRadius c))) := by
      intro j hj _
      have hfin_j : Finite (ConnectedComponents
          (templateComp c deg s (n - j) n ⁻¹' Metric.ball 0 (templateEscapeRadius c))) :=
        (backward_lemniscate_props c hdeg s n j hj).2.2.2
      obtain ⟨y, hy⟩ := iteratedFilledJulia_nonempty hdeg s (n - j)
      have hyW : y ∈ templateComp c deg s (n - j) n ⁻¹' Metric.ball 0 (templateEscapeRadius c) := by
        have hle := (mem_iteratedFilledJulia_iff_forall_norm_le hdeg).mp hy n (Nat.sub_le n j)
        simp only [mem_preimage, mem_ball, dist_zero_right]
        by_contra hnot; push Not at hnot
        have hle' := (mem_iteratedFilledJulia_iff_forall_norm_le hdeg).mp hy (n + 1) (by omega)
        rw [templateComp_succ_of_le c deg s (Nat.sub_le n j), templateStepMap_def,
          unicriticalStepMap_def] at hle'
        have hz3 : 3 ≤ ‖templateComp c deg s (n - j) n y‖ :=
          (three_le_templateEscapeRadius c).trans hnot
        have hc_le : ‖c (s n)‖ ≤ ‖templateComp c deg s (n - j) n y‖ := by
          linarith [norm_add_one_le_templateEscapeRadius c (s n)]
        have hpow : ‖templateComp c deg s (n - j) n y‖ ^ 2 ≤
            ‖templateComp c deg s (n - j) n y‖ ^ deg (s n) :=
          pow_le_pow_right₀ (by linarith) (hdeg (s n))
        have htri : ‖templateComp c deg s (n - j) n y‖ ^ deg (s n) - ‖c (s n)‖ ≤
            ‖templateComp c deg s (n - j) n y ^ deg (s n) + c (s n)‖ := by
          simpa only [norm_pow, sub_neg_eq_add, norm_neg] using
            norm_sub_norm_le (templateComp c deg s (n - j) n y ^ deg (s n)) (-c (s n))
        nlinarith [templateEscapeRadius_pos c]
      exact @Nat.card_pos _ ⟨ConnectedComponents.mk ⟨y, hyW⟩⟩ hfin_j
    let j₀ : ℕ := n - (m + 1)
    have hj₀_eq : n - j₀ = m + 1 := by omega
    have hnot_mem_j₀ : c (s m) ∉
        templateComp c deg s (n - j₀) n ⁻¹' Metric.ball 0 (templateEscapeRadius c) := by
      rw [hj₀_eq]
      simp only [mem_preimage, mem_ball, dist_zero_right, not_lt]
      have hval : templateComp c deg s (m + 1) n (c (s m)) = templateComp c deg s m n 0 := by
        rw [← templateComp_comp c deg s (Nat.le_succ m) (by omega : m + 1 ≤ n) 0,
          templateComp_succ_self, templateStepMap_zero c s (Nat.one_le_of_lt (hdeg (s m)))]
      rw [hval]
      by_cases hnm : n = m + 1 + K
      · subst hnm; exact hK.le
      · have hlt : m + 1 + K < n := by omega
        have hgrow :=
          two_pow_mul_norm_le_norm_templateComp (c := c) (deg := deg) hdeg s hlt.le hK.le
        have hcomp := templateComp_comp c deg s (by omega : m ≤ m + 1 + K) hlt.le 0
        rw [hcomp] at hgrow
        have h1 : 1 * templateEscapeRadius c ≤
            2 ^ (n - (m + 1 + K)) * templateEscapeRadius c :=
          mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num))
            (templateEscapeRadius_pos c).le
        have h2 : 2 ^ (n - (m + 1 + K)) * templateEscapeRadius c ≤
            2 ^ (n - (m + 1 + K)) * ‖templateComp c deg s m (m + 1 + K) 0‖ :=
          mul_le_mul_of_nonneg_left hK.le (by positivity)
        linarith
    have hstep_ge : ∀ r, j₀ + 1 ≤ r → r ≤ n →
        2 ≤ Nat.card (ConnectedComponents
          (templateComp c deg s (n - r) n ⁻¹' Metric.ball 0 (templateEscapeRadius c))) := by
      intro r hr_lo hr_hi
      induction r with
      | zero => omega
      | succ r ih =>
        have hprops := backward_lemniscate_props c hdeg s n r (by omega)
        dsimp only at hprops
        have hrn : n - (r + 1) < n := by omega
        have hsucc_eq : n - (r + 1) + 1 = n - r := by omega
        rw [backward_lemniscate_step c deg s hrn, hsucc_eq]
        have hd1 : 1 ≤ deg (s (n - (r + 1))) := Nat.one_le_of_lt (hdeg _)
        by_cases hr_eq : r = j₀
        · subst hr_eq
          have hnr : n - (j₀ + 1) = m := by omega
          rw [hnr]
          rw [(Complex.natCard_connectedComponents_preimage_unicriticalMap_of_notMem
            (Nat.one_le_of_lt (hdeg (s m))) one_ne_zero hprops.1 hprops.2.1 hprops.2.2.1
            hnot_mem_j₀).2]
          have hd2 : 2 ≤ deg (s m) := hdeg (s m)
          have hc1 : 1 ≤ Nat.card (ConnectedComponents
              (templateComp c deg s (n - j₀) n ⁻¹' Metric.ball 0 (templateEscapeRadius c))) :=
            hback_card j₀ (by omega) (by omega)
          nlinarith
        · have hprev := ih (by omega) (by omega)
          by_cases hbm : c (s (n - (r + 1))) ∈
              templateComp c deg s (n - r) n ⁻¹' Metric.ball 0 (templateEscapeRadius c)
          · rw [(Complex.natCard_connectedComponents_preimage_unicriticalMap_of_mem hd1 one_ne_zero
              hprops.1 hprops.2.1 hprops.2.2.1 hbm hprops.2.2.2).2.2]
            have hsub1 : 1 ≤ Nat.card (ConnectedComponents
                (templateComp c deg s (n - r) n ⁻¹' Metric.ball 0 (templateEscapeRadius c))) - 1 :=
              by omega
            nlinarith
          · rw [(Complex.natCard_connectedComponents_preimage_unicriticalMap_of_notMem hd1
              one_ne_zero hprops.1 hprops.2.1 hprops.2.2.1 hbm).2]
            nlinarith
    have hfinal := hstep_ge n (by omega) le_rfl
    rw [Nat.sub_self] at hfinal
    change 2 ≤ Nat.card (ConnectedComponents
      (templateComp c deg s 0 (0 + n) ⁻¹' Metric.ball 0 (templateEscapeRadius c)))
    rwa [zero_add]
  let U : ℕ → Set ℂ := fun k ↦ iteratedLemniscate c deg s 0 (m + 1 + K + k)
  have hmeet : ∀ k, ∀ z ∈ U k,
      (connectedComponentIn (U k) z ∩ ⋂ j, U j).Nonempty := by
    intro k z hz
    let N : ℕ := m + 1 + K + k
    have hz' : z ∈ templateComp c deg s 0 N ⁻¹' Metric.ball 0 (templateEscapeRadius c) := by
      dsimp only [U, iteratedLemniscate] at hz
      rwa [zero_add] at hz
    have hdegN : 0 < (templateCompPoly c deg s 0 N).natDegree :=
      natDegree_templateCompPoly_pos c (fun i ↦ Nat.one_le_of_lt (hdeg i)) s 0 N
    have hev : (templateCompPoly c deg s 0 N).eval = templateComp c deg s 0 N :=
      funext (eval_templateCompPoly c deg s 0 N)
    have hball_conn : IsConnected (Metric.ball (0 : ℂ) (templateEscapeRadius c)) :=
      (convex_ball (0 : ℂ) (templateEscapeRadius c)).isConnected
        (nonempty_ball.mpr (templateEscapeRadius_pos c))
    have him := Polynomial.image_connectedComponentIn_preimage_eval hdegN isOpen_ball hball_conn
      isBounded_ball (by simpa only [hev] using hz' : z ∈ (templateCompPoly c deg s 0 N).eval ⁻¹'
        Metric.ball 0 (templateEscapeRadius c))
    obtain ⟨y, hyK⟩ := iteratedFilledJulia_nonempty hdeg s N
    have hy_ball : y ∈ Metric.ball (0 : ℂ) (templateEscapeRadius c) := by
      rw [mem_ball, dist_zero_right]
      have hle := (mem_iteratedFilledJulia_iff_forall_norm_le hdeg).mp hyK (N + 1) (Nat.le_succ N)
      by_contra hnot; push Not at hnot
      rw [templateComp_succ_of_le c deg s le_rfl, templateStepMap_def, unicriticalStepMap_def,
        templateComp_self] at hle
      have hz3 : 3 ≤ ‖y‖ := (three_le_templateEscapeRadius c).trans hnot
      have hc_le : ‖c (s N)‖ ≤ ‖y‖ := by linarith [norm_add_one_le_templateEscapeRadius c (s N)]
      have hpow : ‖y‖ ^ 2 ≤ ‖y‖ ^ deg (s N) := pow_le_pow_right₀ (by linarith) (hdeg (s N))
      have htri : ‖y‖ ^ deg (s N) - ‖c (s N)‖ ≤ ‖y ^ deg (s N) + c (s N)‖ := by
        simpa only [norm_pow, sub_neg_eq_add, norm_neg] using
          norm_sub_norm_le (y ^ deg (s N)) (-c (s N))
      nlinarith [templateEscapeRadius_pos c]
    rw [← him, hev] at hy_ball
    obtain ⟨w, hw_comp, hwy⟩ := hy_ball
    have hw_filled : w ∈ filledJulia c deg s := by
      rw [filledJulia_def, ← preimage_templateComp_iteratedFilledJulia c deg s (Nat.zero_le N),
        mem_preimage, hwy]
      exact hyK
    have hw_filled' : w ∈ ⋂ j, iteratedLemniscate c deg s 0 j :=
      (iInter_iteratedLemniscate_eq hdeg s 0).symm ▸ hw_filled
    have hw_inter : w ∈ ⋂ j, U j :=
      mem_iInter.mpr fun j ↦ mem_iInter.mp hw_filled' (m + 1 + K + j)
    have hw_comp' : w ∈ connectedComponentIn (U k) z := by
      dsimp only [U, iteratedLemniscate]
      rwa [zero_add]
    exact ⟨w, hw_comp', hw_inter⟩
  have hfin0 : Finite (ConnectedComponents (U 0)) := by
    have hS : templateComp c deg s ((m + 1 + K + 0) - (m + 1 + K + 0)) (m + 1 + K + 0) ⁻¹'
        Metric.ball 0 (templateEscapeRadius c) = U 0 := by
      dsimp only [U, iteratedLemniscate]
      rw [Nat.sub_self, zero_add]
    exact hS ▸ (backward_lemniscate_props c hdeg s (m + 1 + K + 0) (m + 1 + K + 0) le_rfl).2.2.2
  have hcard0 : (2 : ℕ∞) ≤ ENat.card (ConnectedComponents (U 0)) := by
    rw [ENat.card_eq_coe_natCard]
    exact Nat.cast_le.mpr (hcard_ge_two _ le_rfl)
  have htwo_le : (2 : ℕ∞) ≤ ENat.card (ConnectedComponents (⋂ j, U j)) :=
    Complex.le_enatCard_connectedComponents_of_iInter (hmeet 0) hcard0
  have hinter_eq : (⋂ j, U j) = filledJulia c deg s := by
    rw [filledJulia_def, ← iInter_iteratedLemniscate_eq hdeg s 0]
    ext w
    simp only [U, mem_iInter]
    exact ⟨fun h k ↦ antitone_iteratedLemniscate hdeg s 0 (Nat.le_add_left k (m + 1 + K)) (h k),
      fun h k ↦ h _⟩
  rw [hinter_eq] at htwo_le
  have : PreconnectedSpace (filledJulia c deg s) :=
    isPreconnected_iff_preconnectedSpace.mp hconn.isPreconnected
  obtain ⟨z₀, hz₀⟩ := hconn.nonempty
  have : Unique (ConnectedComponents (filledJulia c deg s)) :=
    uniqueOfSubsingleton (ConnectedComponents.mk ⟨z₀, hz₀⟩)
  have hone : ENat.card (ConnectedComponents (filledJulia c deg s)) ≤ 1 := by
    rw [ENat.card_eq_coe_natCard, Nat.card_unique]; norm_num
  exact absurd (htwo_le.trans hone) (by norm_num)

/-! ### Six-Fold Characterization of the Fixed-Template Mandelbrot Set (Lemma 1.2) -/

/-- Critical-point characterization of $\mathcal{M}^s$: $(c, \mathrm{deg}) \in \mathcal{M}^s$ iff
$2 \le \mathrm{deg}_i \le d$ and $\mathcal{K}^s$ is connected. -/
theorem mem_fixedTemplateMandelbrot_iff_isConnected_filledJulia {D d : ℕ} {s : ℕ → Fin D}
    {p : (Fin D → ℂ) × (Fin D → ℕ)} :
    p ∈ fixedTemplateMandelbrot d s ↔
      (∀ i, p.2 i ∈ Set.Icc 2 d) ∧ IsConnected (filledJulia p.1 p.2 s) := by
  rw [mem_fixedTemplateMandelbrot_iff_forall_zero_mem_iteratedFilledJulia]
  refine and_congr_right fun hdeg_mem ↦ ⟨fun h0 ↦ ?_, fun hconn m ↦ ?_⟩
  · rw [filledJulia_def]
    exact isConnected_iteratedFilledJulia_of_forall_zero_mem (fun i ↦ (hdeg_mem i).1) s
      fun k _ ↦ h0 k
  · exact forall_zero_mem_iteratedFilledJulia_of_isConnected_filledJulia
      (fun i ↦ (hdeg_mem i).1) hconn m

/-- Julia-set connectedness characterization of $\mathcal{M}^s$: $(c, \mathrm{deg}) \in
\mathcal{M}^s$ iff $2 \le \mathrm{deg}_i \le d$ and $\mathcal{J}^s$ is connected. -/
theorem mem_fixedTemplateMandelbrot_iff_isConnected_juliaSet {D d : ℕ} {s : ℕ → Fin D}
    {p : (Fin D → ℂ) × (Fin D → ℕ)} :
    p ∈ fixedTemplateMandelbrot d s ↔
      (∀ i, p.2 i ∈ Set.Icc 2 d) ∧ IsConnected (juliaSet p.1 p.2 s) := by
  rw [mem_fixedTemplateMandelbrot_iff_isConnected_filledJulia]
  exact and_congr_right fun hdeg_mem ↦
    (isConnected_juliaSet_iff_isConnected_filledJulia (fun i ↦ (hdeg_mem i).1) s).symm

/-- Iterated filled-Julia connectedness characterization of $\mathcal{M}^s$:
$(c, \mathrm{deg}) \in \mathcal{M}^s$ iff $2 \le \mathrm{deg}_i \le d$ and $\mathcal{K}^s_m$ is
connected for all $m \ge 0$. -/
theorem mem_fixedTemplateMandelbrot_iff_forall_isConnected_iteratedFilledJulia {D d : ℕ}
    {s : ℕ → Fin D} {p : (Fin D → ℂ) × (Fin D → ℕ)} :
    p ∈ fixedTemplateMandelbrot d s ↔
      (∀ i, p.2 i ∈ Set.Icc 2 d) ∧ ∀ m, IsConnected (iteratedFilledJulia p.1 p.2 s m) := by
  refine ⟨fun hp ↦ ?_, fun ⟨hdeg_mem, hall⟩ ↦
    mem_fixedTemplateMandelbrot_iff_isConnected_filledJulia.mpr ⟨hdeg_mem, hall 0⟩⟩
  obtain ⟨hdeg_mem, h0⟩ := mem_fixedTemplateMandelbrot_iff_forall_zero_mem_iteratedFilledJulia.mp hp
  exact ⟨hdeg_mem, fun m ↦ isConnected_iteratedFilledJulia_of_forall_zero_mem
    (fun i ↦ (hdeg_mem i).1) s fun k _ ↦ h0 k⟩

/-- Iterated Julia connectedness characterization of $\mathcal{M}^s$:
$(c, \mathrm{deg}) \in \mathcal{M}^s$ iff $2 \le \mathrm{deg}_i \le d$ and $\mathcal{J}^s_m$ is
connected for all $m \ge 0$. -/
theorem mem_fixedTemplateMandelbrot_iff_forall_isConnected_iteratedJulia {D d : ℕ}
    {s : ℕ → Fin D} {p : (Fin D → ℂ) × (Fin D → ℕ)} :
    p ∈ fixedTemplateMandelbrot d s ↔
      (∀ i, p.2 i ∈ Set.Icc 2 d) ∧ ∀ m, IsConnected (iteratedJulia p.1 p.2 s m) := by
  rw [mem_fixedTemplateMandelbrot_iff_forall_isConnected_iteratedFilledJulia]
  exact and_congr_right fun hdeg_mem ↦ forall_congr' fun m ↦
    (isConnected_iteratedJulia_iff_isConnected_iteratedFilledJulia
      (fun i ↦ (hdeg_mem i).1) s m).symm

/-- **Lemma 1.2 (Six-fold characterization of $\mathcal{M}^s$)**: the fixed-template Mandelbrot
set $\mathcal{M}^s \subseteq \mathbb{C}^D \times \{2, \dots, d\}^D$ coincides with each of the six
loci defined by connectedness of $\mathcal{K}^s$, $\mathcal{J}^s$, $\mathcal{K}^s_m$ ($\forall m$),
$\mathcal{J}^s_m$ ($\forall m$), postcritical membership $0 \in \mathcal{K}^s_m$ ($\forall m$),
and critical-value membership $c_{s_m} \in \mathcal{K}^s_{m+1}$ ($\forall m$). -/
theorem characterizing_fixedTemplateMandelbrot {D : ℕ} (d : ℕ) (s : ℕ → Fin D) :
    fixedTemplateMandelbrot d s =
        {p ∈ paramSpace D d | IsConnected (filledJulia p.1 p.2 s)} ∧
      fixedTemplateMandelbrot d s =
        {p ∈ paramSpace D d | IsConnected (juliaSet p.1 p.2 s)} ∧
      fixedTemplateMandelbrot d s =
        {p ∈ paramSpace D d | ∀ m, IsConnected (iteratedFilledJulia p.1 p.2 s m)} ∧
      fixedTemplateMandelbrot d s =
        {p ∈ paramSpace D d | ∀ m, IsConnected (iteratedJulia p.1 p.2 s m)} ∧
      fixedTemplateMandelbrot d s =
        {p ∈ paramSpace D d | ∀ m, (0 : ℂ) ∈ iteratedFilledJulia p.1 p.2 s m} ∧
      fixedTemplateMandelbrot d s =
        {p ∈ paramSpace D d | ∀ m, p.1 (s m) ∈ iteratedFilledJulia p.1 p.2 s (m + 1)} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext p; simp only [mem_paramSpace_iff, mem_ofPred_eq]
    rw [mem_fixedTemplateMandelbrot_iff_isConnected_filledJulia]
  · ext p; simp only [mem_paramSpace_iff, mem_ofPred_eq]
    rw [mem_fixedTemplateMandelbrot_iff_isConnected_juliaSet]
  · ext p; simp only [mem_paramSpace_iff, mem_ofPred_eq]
    rw [mem_fixedTemplateMandelbrot_iff_forall_isConnected_iteratedFilledJulia]
  · ext p; simp only [mem_paramSpace_iff, mem_ofPred_eq]
    rw [mem_fixedTemplateMandelbrot_iff_forall_isConnected_iteratedJulia]
  · ext p; simp only [mem_paramSpace_iff, mem_ofPred_eq]
    rw [mem_fixedTemplateMandelbrot_iff_forall_zero_mem_iteratedFilledJulia]
  · ext p; simp only [mem_paramSpace_iff, mem_ofPred_eq]
    rw [mem_fixedTemplateMandelbrot_iff_forall_critVal_mem_iteratedFilledJulia]

/-! ### Extended-Normality Locus Characterization of Iterated Julia Sets -/

/-- When $\forall i,\, 2 \le \mathrm{deg}_i$, the complement of the iterated Julia set
$\mathcal{J}^s_m$ is the extended-normality locus of the composition family
$\{Q^s_{m, m+k}\}_{k \in \mathbb{N}}$. -/
theorem compl_iteratedJulia_eq_extendedNormalLocus {D : ℕ} {c : Fin D → ℂ} {deg : Fin D → ℕ}
    (hdeg : ∀ i, 2 ≤ deg i) (s : ℕ → Fin D) (m : ℕ) :
    (iteratedJulia c deg s m)ᶜ =
      {z₀ : ℂ | Dynamics.IsExtendedNormalAt
        (Set.range fun k : ℕ ↦ templateComp c deg s m (m + k)) z₀} := by
  let ℱ : Set (ℂ → ℂ) := Set.range fun k : ℕ ↦ templateComp c deg s m (m + k)
  ext z₀
  rw [mem_compl_iff, iteratedJulia_def,
    (isClosed_iteratedFilledJulia hdeg s m).frontier_eq, Set.mem_sdiff, not_and_or, not_not,
    mem_ofPred_eq]
  constructor
  · rintro (hz_notK | hz_int)
    · have hz_notK' : z₀ ∈ (iteratedFilledJulia c deg s m)ᶜ := hz_notK
      rw [compl_iteratedFilledJulia hdeg s m] at hz_notK'
      obtain ⟨U, hU_nhds, hU_esc⟩ := hz_notK'
      obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU_nhds
      refine ⟨Metric.ball z₀ r, isOpen_ball, (convex_ball z₀ r).isConnected (nonempty_ball.mpr hr),
        mem_ball_self hr, fun g hg ↦ ?_⟩
      choose φ hφ using hg
      by_cases hbdd : BddAbove (Set.range φ)
      · obtain ⟨M, hM⟩ := hbdd
        have hfin : (Set.range φ).Finite := by
          refine (Set.finite_Iic M).subset ?_
          rintro _ ⟨n, rfl⟩
          exact hM ⟨n, rfl⟩
        have : Finite (Set.range φ) := hfin.to_subtype
        obtain ⟨⟨k₀, hk₀_mem⟩, hk₀⟩ :=
          Finite.exists_infinite_fiber fun n : ℕ ↦ (⟨φ n, ⟨n, rfl⟩⟩ : Set.range φ)
        have hinf :
            ((fun n : ℕ ↦ (⟨φ n, ⟨n, rfl⟩⟩ : Set.range φ)) ⁻¹' {⟨k₀, hk₀_mem⟩}).Infinite :=
          Set.infinite_coe_iff.mp hk₀
        have hex0 : ∀ N : ℕ, ∃ a > N, φ a = k₀ := fun N ↦ by
          obtain ⟨a, ha_mem, ha_gt⟩ := Set.Infinite.exists_gt hinf N
          exact ⟨a, ha_gt, congr_arg Subtype.val ha_mem⟩
        let ψ : ℕ → ℕ := Nat.rec (hex0 0).choose fun _ prev ↦ (hex0 prev).choose
        have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦ (hex0 (ψ n)).choose_spec.1
        have hψ_eq : ∀ n, φ (ψ n) = k₀ := fun n ↦ by
          cases n with
          | zero => exact (hex0 0).choose_spec.2
          | succ n => exact (hex0 (ψ n)).choose_spec.2
        refine ⟨ψ, hψ_mono, Or.inl ⟨templateComp c deg s m (m + k₀),
          (differentiable_templateComp c deg s m (m + k₀)).differentiableOn, ?_⟩⟩
        rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
        intro K _ _
        rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        exact Filter.Eventually.of_forall fun n z _ ↦ by
          simpa [← hφ (ψ n), hψ_eq n] using hε
      · have hnot_bdd : ∀ B : ℕ, ∃ n, B < φ n := fun B ↦ by
          by_contra hle; push Not at hle
          refine hbdd ⟨B, ?_⟩
          rintro _ ⟨n, rfl⟩
          exact hle n
        have hex : ∀ n : ℕ, ∃ r_n > n, φ n < φ r_n := fun n ↦ by
          let B : ℕ := (Finset.range (n + 1)).sup φ
          obtain ⟨a, ha⟩ := hnot_bdd B
          have hna : n < a := by
            by_contra hle
            have hleB : φ a ≤ B := Finset.le_sup (Finset.mem_range.mpr (by omega))
            omega
          have hφ_lt : φ n < φ a := by
            have hleB : φ n ≤ B := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self n))
            omega
          exact ⟨a, hna, hφ_lt⟩
        let ψ : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ (hex prev).choose
        have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦ (hex (ψ n)).choose_spec.1
        have hφψ_mono : StrictMono (φ ∘ ψ) :=
          strictMono_nat_of_lt_succ fun n ↦ (hex (ψ n)).choose_spec.2
        refine ⟨ψ, hψ_mono, Or.inr ?_⟩
        have hcob := (hU_esc.mono hrU).comp_strictMono (hφψ_mono.const_add m)
        rw [Dynamics.tendstoLocallyUniformlyCoboundedOn_iff] at hcob ⊢
        intro K hK_sub hK_cpt M
        filter_upwards [hcob K hK_sub hK_cpt M] with n hn w hw
        have hgn : g (ψ n) = templateComp c deg s m (m + (φ ∘ ψ) n) := (hφ (ψ n)).symm
        rw [hgn]
        exact hn w hw
    · obtain ⟨r, hr, hrK⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hz_int)
      have hnorm : Dynamics.IsNormalFamilyOn ℱ (Metric.ball z₀ r) := by
        rw [Dynamics.isNormalFamilyOn_iff_isLocallyBoundedOn isOpen_ball
          (by rintro _ ⟨k, rfl⟩
              exact (differentiable_templateComp c deg s m (m + k)).differentiableOn)]
        refine TauCeti.isLocallyBoundedOn_of_forall_norm_le (C := templateEscapeRadius c) ?_
        intro f z hz
        obtain ⟨k, hk⟩ := f.2
        rw [← hk]
        exact (mem_iteratedFilledJulia_iff_forall_norm_le hdeg).mp
          (interior_subset (hrK hz)) (m + k) (Nat.le_add_right m k)
      exact ⟨Metric.ball z₀ r, isOpen_ball, (convex_ball z₀ r).isConnected (nonempty_ball.mpr hr),
        mem_ball_self hr, hnorm.isExtendedNormalOn⟩
  · rintro ⟨V, hV_open, _, hz₀V, hV_norm⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨hz₀K, hz₀_not_int⟩ := hnot
    obtain ⟨w₁, hw₁V, hw₁_notK⟩ := Set.not_subset.mp fun hsub ↦
      hz₀_not_int (mem_interior.mpr ⟨V, hsub, hV_open, hz₀V⟩)
    have hw₁_notK' : w₁ ∈ (iteratedFilledJulia c deg s m)ᶜ := hw₁_notK
    rw [compl_iteratedFilledJulia hdeg s m] at hw₁_notK'
    have htend_w₁ : Tendsto (fun k : ℕ ↦ ‖templateComp c deg s m (m + k) w₁‖) atTop atTop :=
      ((mem_iteratedBasinInf_iff_tendsto_norm hdeg).mp hw₁_notK').comp
        ((tendsto_add_atTop_nat m).congr fun k ↦ Nat.add_comm k m)
    obtain ⟨φ, hφ_mono, hcase⟩ := hV_norm (fun k ↦ templateComp c deg s m (m + k))
      fun k ↦ ⟨k, rfl⟩
    rcases hcase with ⟨h, _, hunif⟩ | hcob
    · have hconv := hunif.tendsto_at hw₁V
      have hnorm_conv := hconv.norm
      have hdiv := htend_w₁.comp hφ_mono.tendsto_atTop
      exact not_tendsto_atTop_of_tendsto_nhds hnorm_conv hdiv
    · rw [Dynamics.tendstoLocallyUniformlyCoboundedOn_iff] at hcob
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (hcob {z₀} (singleton_subset_iff.mpr hz₀V) isCompact_singleton
          (templateEscapeRadius c + 1))
      have hle := (mem_iteratedFilledJulia_iff_forall_norm_le hdeg).mp hz₀K
        (m + φ N) (Nat.le_add_right m (φ N))
      linarith [hN N le_rfl z₀ (mem_singleton z₀)]

end Papers.arxiv_2206_03605
