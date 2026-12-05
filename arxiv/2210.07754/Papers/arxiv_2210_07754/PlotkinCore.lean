module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Zero-Rate Thresholds and New Capacity Bounds for List-Decoding and List-Recovery",
   arXiv:2210.07754, https://arxiv.org/abs/2210.07754, DOI:
   https://doi.org/10.1109/tit.2024.3430842. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_07754.CoveringAndSymmetry
public import Papers.arxiv_2210_07754.CramerAndRamsey
public import Papers.arxiv_2210_07754.SchurConvexity

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2210_07754.KomlosSymmetry

/-!
# Core Plotkin Machinery: Ramsey Extraction, Komlós Symmetry, and Double Counting

Formalizes the shared technical machinery underlying the finite-blocklength Plotkin bounds for
$q$-ary list-decoding and list-recovery (`arXiv:2210.07754`, under standard Lean axioms):

1. Hypergraph Ramsey monotonicity and positivity (`hypergraphRamseyNum_mono`,
   `hypergraphRamseyNum_pos`).
2. Quantitative Plotkin parameters (`plotkinColorNum`, `plotkinApproxM0`, `plotkinApproxUpperM0`,
   `plotkinConstWtM0`, `plotkinUnconstrM0`).
3. Ramsey extraction of an equicoupled, approximately symmetric subcode
   (`exists_equicoupled_symm_subcode`).
4. Equicoupled distance-to-centroid stability and the double-counting lower and upper bounds
   (`abs_listRecDist_sub_le_of_equicoupled`, `double_count_avgListRecRad_ge`,
   `double_count_avgListRecRad_eq`, `double_count_avgListRecRad_le`).
5. Unified Plotkin contradiction kernel (`plotkin_kernel_of_thresholdUpperFun`).

## Main declarations

* `hypergraphRamseyNum_mono`, `hypergraphRamseyNum_pos`.
* `plotkinColorNum`, `plotkinApproxM0`, `plotkinApproxUpperM0`, `plotkinConstWtM0`,
  `plotkinUnconstrM0`.
* `exists_equicoupled_symm_subcode`, `abs_listRecDist_sub_le_of_equicoupled`,
  `double_count_avgListRecRad_ge`, `double_count_avgListRecRad_eq`,
  `double_count_avgListRecRad_le`, `plotkin_kernel_of_thresholdUpperFun`.

## Source correspondence

* `sec-list-dec-qary-ub.tex` (lines 36–290, 307–309, 332–335):
  `plotkinColorNum`, `plotkinApproxM0`, `plotkinConstWtM0`, `plotkinUnconstrM0`,
  `exists_equicoupled_symm_subcode`, `double_count_avgListRecRad_ge`,
  `double_count_avgListRecRad_eq`, `double_count_avgListRecRad_le`.
* `sec-list-rec-ub.tex` (lines 22–26, 37–130):
  `plotkinApproxUpperM0`, `plotkin_kernel_of_thresholdUpperFun`.

## Formalization Notes

At `sec-list-dec-qary-ub.tex:258`, the average weight $\overline{w}$ is written in
$[\max\{0, w - \varepsilon_1\}, \max\{w + \varepsilon_1, (q - 1)/q\}]$, whereas the
weight-window hypothesis requires $\overline{w} \le \min\{w + \varepsilon_1, (q - 1)/q\}$;
`double_count_avgListRecRad_le` establishes the sharp bound `w + ε₁` unconditionally via the
concave upper envelope `thresholdUpperFun`.
-/

public section

namespace Papers.arxiv_2210_07754

open Finset Function Real Set TauCeti

/-! ### 1. Hypergraph Ramsey Helpers and Plotkin Constants -/

section PlotkinParameters

/-- Monotonicity of `hypergraphRamseyNum c k m` in the target clique size `m`. -/
theorem hypergraphRamseyNum_mono {c k m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    hypergraphRamseyNum c k m₁ ≤ hypergraphRamseyNum c k m₂ := by
  rw [hypergraphRamseyNum_def, hypergraphRamseyNum_def]
  exact Finset.hypergraphRamsey_mono fun _ ↦ hm

/-- Positivity of `hypergraphRamseyNum c k m` whenever `1 ≤ c` and `1 ≤ m`. -/
theorem hypergraphRamseyNum_pos {c k m : ℕ} (hc : 1 ≤ c) (hm : 1 ≤ m) :
    0 < hypergraphRamseyNum c k m :=
  hm.trans (le_hypergraphRamseyNum hc)

/-- Number of colors $c = \lceil (80^2 L^6 q^{4L - 2} / (2 \tau^2) + 1)^{q^L} \rceil$ used to
quantize $\Delta([q]^L)$ in the Plotkin Ramsey reduction. -/
noncomputable def plotkinColorNum (q L : ℕ) (τ : ℝ) : ℕ :=
  ⌈((80 ^ 2 * (L : ℝ) ^ 6 * (q : ℝ) ^ (4 * L - 2) / (2 * τ ^ 2) + 1) ^ (q ^ L))⌉₊

/-- Definitional expansion of `plotkinColorNum`. -/
theorem plotkinColorNum_def (q L : ℕ) (τ : ℝ) :
    plotkinColorNum q L τ =
      ⌈((80 ^ 2 * (L : ℝ) ^ 6 * (q : ℝ) ^ (4 * L - 2) / (2 * τ ^ 2) + 1) ^ (q ^ L))⌉₊ := by rfl

/-- `plotkinColorNum q L τ` is always at least `1`. -/
theorem one_le_plotkinColorNum (q L : ℕ) (τ : ℝ) : 1 ≤ plotkinColorNum q L τ := by
  rw [plotkinColorNum_def]
  refine Nat.ceil_pos.mpr ?_
  have hbase : 1 ≤ 80 ^ 2 * (L : ℝ) ^ 6 * (q : ℝ) ^ (4 * L - 2) / (2 * τ ^ 2) + 1 := by
    have hnn : 0 ≤ 80 ^ 2 * (L : ℝ) ^ 6 * (q : ℝ) ^ (4 * L - 2) / (2 * τ ^ 2) := by positivity
    linarith
  exact lt_of_lt_of_le zero_lt_one (one_le_pow₀ hbase)

/-- Subcode threshold `M₀` for approximately constant-weight Plotkin bounds using `thresholdFun`. -/
noncomputable def plotkinApproxM0 (q ℓ L : ℕ) (w τ ε₁ : ℝ) : ℕ :=
  ⌈max (2 ^ 11 * (L : ℝ) ^ 7 * (q : ℝ) ^ (2 * L) / τ ^ 2 + ((L - 2 : ℕ) : ℝ))
    (((L - 1 : ℕ) : ℝ) * (L : ℝ) *
      (thresholdFun q ℓ L w / ((1 / (L : ℝ)) * lipConstG q L ℓ * ε₁) + 2) + 1)⌉₊

/-- Definitional expansion of `plotkinApproxM0`. -/
theorem plotkinApproxM0_def (q ℓ L : ℕ) (w τ ε₁ : ℝ) :
    plotkinApproxM0 q ℓ L w τ ε₁ =
      ⌈max (2 ^ 11 * (L : ℝ) ^ 7 * (q : ℝ) ^ (2 * L) / τ ^ 2 + ((L - 2 : ℕ) : ℝ))
        (((L - 1 : ℕ) : ℝ) * (L : ℝ) *
          (thresholdFun q ℓ L w / ((1 / (L : ℝ)) * lipConstG q L ℓ * ε₁) + 2) + 1)⌉₊ := by rfl

/-- Subcode threshold `M₀` for approximately constant-weight Plotkin bounds using the concave
upper surrogate `thresholdUpperFun` (`\label{eqn:def-c-m0-list-rec}` envelope repair). -/
noncomputable def plotkinApproxUpperM0 (q ℓ L : ℕ) (w τ ε₁ : ℝ) : ℕ :=
  ⌈max (2 ^ 11 * (L : ℝ) ^ 7 * (q : ℝ) ^ (2 * L) / τ ^ 2 + ((L - 2 : ℕ) : ℝ))
    (((L - 1 : ℕ) : ℝ) * (L : ℝ) *
      (thresholdUpperFun q ℓ L w / ((1 / (L : ℝ)) * lipConstG q L ℓ * ε₁) + 2) + 1)⌉₊

/-- Definitional expansion of `plotkinApproxUpperM0`. -/
theorem plotkinApproxUpperM0_def (q ℓ L : ℕ) (w τ ε₁ : ℝ) :
    plotkinApproxUpperM0 q ℓ L w τ ε₁ =
      ⌈max (2 ^ 11 * (L : ℝ) ^ 7 * (q : ℝ) ^ (2 * L) / τ ^ 2 + ((L - 2 : ℕ) : ℝ))
        (((L - 1 : ℕ) : ℝ) * (L : ℝ) *
          (thresholdUpperFun q ℓ L w / ((1 / (L : ℝ)) * lipConstG q L ℓ * ε₁) + 2) + 1)⌉₊ := by rfl

/-- For `ℓ = 1`, `2 ≤ q`, and `w ∈ [0, (q - 1)/q]`, `plotkinApproxUpperM0` coincides with
`plotkinApproxM0`. -/
theorem plotkinApproxUpperM0_one_eq_plotkinApproxM0 {q L : ℕ} (hq : 2 ≤ q) {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) (((q - 1 : ℕ) : ℝ) / q)) (τ ε₁ : ℝ) :
    plotkinApproxUpperM0 q 1 L w τ ε₁ = plotkinApproxM0 q 1 L w τ ε₁ := by
  rw [plotkinApproxUpperM0_def, plotkinApproxM0_def, thresholdUpperFun_one_eq_thresholdFun hq hw]

/-- Subcode threshold `M₀` for exact constant-weight list-decoding. -/
noncomputable def plotkinConstWtM0 (q L : ℕ) (w τ : ℝ) : ℕ :=
  ⌈max (2 ^ 11 * (L : ℝ) ^ 7 * (q : ℝ) ^ (2 * L) / τ ^ 2 + ((L - 2 : ℕ) : ℝ))
    (((L - 1 : ℕ) : ℝ) * (L : ℝ) * (4 * thresholdFun q 1 L w / τ + 1) + 1)⌉₊

/-- Definitional expansion of `plotkinConstWtM0`. -/
theorem plotkinConstWtM0_def (q L : ℕ) (w τ : ℝ) :
    plotkinConstWtM0 q L w τ =
      ⌈max (2 ^ 11 * (L : ℝ) ^ 7 * (q : ℝ) ^ (2 * L) / τ ^ 2 + ((L - 2 : ℕ) : ℝ))
        (((L - 1 : ℕ) : ℝ) * (L : ℝ) * (4 * thresholdFun q 1 L w / τ + 1) + 1)⌉₊ := by rfl

/-- Subcode threshold `M₀` for weight-unconstrained Plotkin bounds. -/
noncomputable def plotkinUnconstrM0 (q ℓ L : ℕ) (τ : ℝ) : ℕ :=
  ⌈max (2 ^ 11 * (L : ℝ) ^ 7 * (q : ℝ) ^ (2 * L) / τ ^ 2 + ((L - 2 : ℕ) : ℝ))
    (((L - 1 : ℕ) : ℝ) * (L : ℝ) * (8 * thresholdVal q ℓ L / τ + 2) + 1)⌉₊

/-- Definitional expansion of `plotkinUnconstrM0`. -/
theorem plotkinUnconstrM0_def (q ℓ L : ℕ) (τ : ℝ) :
    plotkinUnconstrM0 q ℓ L τ =
      ⌈max (2 ^ 11 * (L : ℝ) ^ 7 * (q : ℝ) ^ (2 * L) / τ ^ 2 + ((L - 2 : ℕ) : ℝ))
        (((L - 1 : ℕ) : ℝ) * (L : ℝ) * (8 * thresholdVal q ℓ L / τ + 2) + 1)⌉₊ := by rfl

/-- First max-branch bound for `plotkinApproxM0`. -/
theorem le_plotkinApproxM0_left (q ℓ L : ℕ) (w τ ε₁ : ℝ) :
    2 ^ 11 * (L : ℝ) ^ 7 * (q : ℝ) ^ (2 * L) / τ ^ 2 + ((L - 2 : ℕ) : ℝ) ≤
      (plotkinApproxM0 q ℓ L w τ ε₁ : ℝ) :=
  (le_max_left _ _).trans (Nat.le_ceil _)

/-- Second max-branch bound for `plotkinApproxM0`. -/
theorem le_plotkinApproxM0_right (q ℓ L : ℕ) (w τ ε₁ : ℝ) :
    ((L - 1 : ℕ) : ℝ) * (L : ℝ) *
      (thresholdFun q ℓ L w / ((1 / (L : ℝ)) * lipConstG q L ℓ * ε₁) + 2) + 1 ≤
      (plotkinApproxM0 q ℓ L w τ ε₁ : ℝ) :=
  (le_max_right _ _).trans (Nat.le_ceil _)

/-- First max-branch bound for `plotkinApproxUpperM0`. -/
theorem le_plotkinApproxUpperM0_left (q ℓ L : ℕ) (w τ ε₁ : ℝ) :
    2 ^ 11 * (L : ℝ) ^ 7 * (q : ℝ) ^ (2 * L) / τ ^ 2 + ((L - 2 : ℕ) : ℝ) ≤
      (plotkinApproxUpperM0 q ℓ L w τ ε₁ : ℝ) :=
  (le_max_left _ _).trans (Nat.le_ceil _)

/-- Second max-branch bound for `plotkinApproxUpperM0`. -/
theorem le_plotkinApproxUpperM0_right (q ℓ L : ℕ) (w τ ε₁ : ℝ) :
    ((L - 1 : ℕ) : ℝ) * (L : ℝ) *
      (thresholdUpperFun q ℓ L w / ((1 / (L : ℝ)) * lipConstG q L ℓ * ε₁) + 2) + 1 ≤
      (plotkinApproxUpperM0 q ℓ L w τ ε₁ : ℝ) :=
  (le_max_right _ _).trans (Nat.le_ceil _)

/-- First max-branch bound for `plotkinConstWtM0`. -/
theorem le_plotkinConstWtM0_left (q L : ℕ) (w τ : ℝ) :
    2 ^ 11 * (L : ℝ) ^ 7 * (q : ℝ) ^ (2 * L) / τ ^ 2 + ((L - 2 : ℕ) : ℝ) ≤
      (plotkinConstWtM0 q L w τ : ℝ) :=
  (le_max_left _ _).trans (Nat.le_ceil _)

/-- Second max-branch bound for `plotkinConstWtM0`. -/
theorem le_plotkinConstWtM0_right (q L : ℕ) (w τ : ℝ) :
    ((L - 1 : ℕ) : ℝ) * (L : ℝ) * (4 * thresholdFun q 1 L w / τ + 1) + 1 ≤
      (plotkinConstWtM0 q L w τ : ℝ) :=
  (le_max_right _ _).trans (Nat.le_ceil _)

/-- Monotonicity of `plotkinApproxM0` relative to `plotkinUnconstrM0` at
`ε₁ = L * τ / (8 * lipConstG q L ℓ)` (`1 ≤ L`, `0 < lipConstG q L ℓ`, `0 < τ`). -/
theorem plotkinApproxM0_le_plotkinUnconstrM0 {q ℓ L : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hL : 1 ≤ L) (hlip : 0 < lipConstG q L ℓ) {w τ : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hτ : 0 < τ) :
    plotkinApproxM0 q ℓ L w τ ((L : ℝ) * τ / (8 * lipConstG q L ℓ)) ≤
      plotkinUnconstrM0 q ℓ L τ := by
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  have hlip0 : lipConstG q L ℓ ≠ 0 := hlip.ne'
  have hden : (1 / (L : ℝ)) * lipConstG q L ℓ * ((L : ℝ) * τ / (8 * lipConstG q L ℓ)) = τ / 8 := by
    field_simp [hL0, hlip0]
  have hthr : thresholdFun q ℓ L w ≤ thresholdVal q ℓ L := thresholdFun_le_thresholdVal hℓ1 hℓq hw
  rw [plotkinApproxM0_def, plotkinUnconstrM0_def, hden]
  refine Nat.ceil_mono (max_le_max_left _ ?_)
  have hdiv : thresholdFun q ℓ L w / (τ / 8) ≤ 8 * thresholdVal q ℓ L / τ := by
    rw [div_div_eq_mul_div, mul_comm (thresholdFun q ℓ L w) 8]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hthr (by norm_num)) hτ.le
  gcongr

/-- Monotonicity of `plotkinApproxUpperM0` relative to `plotkinUnconstrM0` at
`ε₁ = L * τ / (8 * lipConstG q L ℓ)` (`1 ≤ L`, `0 < lipConstG q L ℓ`, `0 < τ`). -/
theorem plotkinApproxUpperM0_le_plotkinUnconstrM0 {q ℓ L : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    (hL : 1 ≤ L) (hlip : 0 < lipConstG q L ℓ) {w τ : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hτ : 0 < τ) :
    plotkinApproxUpperM0 q ℓ L w τ ((L : ℝ) * τ / (8 * lipConstG q L ℓ)) ≤
      plotkinUnconstrM0 q ℓ L τ := by
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  have hlip0 : lipConstG q L ℓ ≠ 0 := hlip.ne'
  have hden : (1 / (L : ℝ)) * lipConstG q L ℓ * ((L : ℝ) * τ / (8 * lipConstG q L ℓ)) = τ / 8 := by
    field_simp [hL0, hlip0]
  have hthr : thresholdUpperFun q ℓ L w ≤ thresholdVal q ℓ L :=
    thresholdUpperFun_le_thresholdVal hℓ1 hℓq hw
  rw [plotkinApproxUpperM0_def, plotkinUnconstrM0_def, hden]
  refine Nat.ceil_mono (max_le_max_left _ ?_)
  have hdiv : thresholdUpperFun q ℓ L w / (τ / 8) ≤ 8 * thresholdVal q ℓ L / τ := by
    rw [div_div_eq_mul_div, mul_comm (thresholdUpperFun q ℓ L w) 8]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hthr (by norm_num)) hτ.le
  gcongr

/-- For `1 ≤ ℓ < q`, `1 ≤ L`, and `w ∈ [0, 1]`, `0 ≤ thresholdFun q ℓ L w`. -/
theorem thresholdFun_nonneg {q ℓ L : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) (hL : 1 ≤ L) {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ thresholdFun q ℓ L w := by
  rw [thresholdFun_def, sub_nonneg, div_le_one (by exact_mod_cast hL)]
  rw [gPoly_def]
  exact fPoly_le (twoBlockDist_mem_stdSimplexSet hℓ1 hℓq hw)

/-- For `1 ≤ ℓ < q`, `1 ≤ L`, and `w ∈ [0, 1]`, `0 ≤ thresholdUpperFun q ℓ L w`. -/
theorem thresholdUpperFun_nonneg {q ℓ L : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q) (hL : 1 ≤ L) {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ thresholdUpperFun q ℓ L w :=
  (thresholdFun_nonneg hℓ1 hℓq hL hw).trans (thresholdFun_le_thresholdUpperFun q ℓ L hw)

/-- For `w ∈ [0, 1]`, `thresholdUpperFun q ℓ L w ≤ 1`. -/
theorem thresholdUpperFun_le_one {q ℓ L : ℕ} {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) : thresholdUpperFun q ℓ L w ≤ 1 := by
  rw [thresholdUpperFun_def, sub_le_self_iff]
  refine div_nonneg ?_ (Nat.cast_nonneg L)
  have hmin : Convex.IsConvexMinorantOf (Set.Icc (0 : ℝ) 1) (gPoly q L ℓ) (fun _ ↦ 0) :=
    Convex.IsConvexMinorantOf.const fun y hy ↦ by
      rw [gPoly_def]
      exact fPoly_nonneg fun i ↦ by
        rw [twoBlockDist_apply]
        split_ifs
        · exact div_nonneg hy.1 (Nat.cast_nonneg _)
        · exact div_nonneg (sub_nonneg.mpr hy.2) (Nat.cast_nonneg _)
  have hle := Convex.le_convexEnvelopeOf_of_mem hmin
    ((convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).convexHull_eq.symm ▸ hw)
  simpa only [← gPolyLowerEnv_apply] using hle

end PlotkinParameters

/-! ### 2. Equicoupled Approximately Symmetric Subcode Extraction -/

section SubcodeExtraction

private lemma orderIso_fin_self_eq_refl {L : ℕ} (e : Fin L ≃o Fin L) :
    e = OrderIso.refl (Fin L) := by
  ext j
  change (e j : ℕ) = (j : ℕ)
  have hle : ∀ {f : Fin L ≃o Fin L} (k : ℕ) (hk : k < L), k ≤ (f ⟨k, hk⟩ : ℕ) := by
    intro f k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      by_cases hk0 : k = 0
      · subst hk0; exact Nat.zero_le _
      · have hk1 : k - 1 < k := Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one
        have hk1L : k - 1 < L := hk1.trans hk
        have hprev := ih (k - 1) hk1 hk1L
        have hlt : f ⟨k - 1, hk1L⟩ < f ⟨k, hk⟩ := f.strictMono (by simp [Fin.lt_def]; omega)
        change (f ⟨k - 1, hk1L⟩ : ℕ) < (f ⟨k, hk⟩ : ℕ) at hlt
        omega
  have h1 : (j : ℕ) ≤ (e j : ℕ) := hle (f := e) j.1 j.2
  have h2 : (e j : ℕ) ≤ (e.symm (e j) : ℕ) := hle (f := e.symm) (e j).1 (e j).2
  rw [e.symm_apply_apply] at h2
  omega

private lemma orderIsoOfFin_comp_eq_of_strictMono {L N : ℕ} (f : Fin L → Fin N)
    (hf : StrictMono f) :
    let T : Finset (Fin N) := Finset.univ.image f
    let hT : T.card = L :=
      (Finset.card_image_of_injective Finset.univ hf.injective).trans (by simp)
    ∀ j : Fin L, (T.orderIsoOfFin hT j).1 = f j := by
  intro T hT
  let g : Fin L ≃o T :=
    { toFun := fun j ↦ ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j)⟩
      invFun := fun y ↦ (Finset.mem_image.mp y.2).choose
      left_inv := fun j ↦ hf.injective (Finset.mem_image.mp
        (Finset.mem_image_of_mem f (Finset.mem_univ j))).choose_spec.2
      right_inv := fun y ↦ Subtype.ext (Finset.mem_image.mp y.2).choose_spec.2
      map_rel_iff' := fun {a b} ↦ by
        change f a ≤ f b ↔ a ≤ b
        exact hf.le_iff_le }
  have hid : g.trans (T.orderIsoOfFin hT).symm = OrderIso.refl (Fin L) :=
    orderIso_fin_self_eq_refl _
  intro j
  have hj := congrArg (fun φ : Fin L ≃o Fin L ↦ (T.orderIsoOfFin hT (φ j)).1) hid
  simpa [g] using hj.symm

/-- **Equicoupled approximately symmetric subcode extraction** (`sec-list-dec-qary-ub.tex:55–125`):
whenever `hypergraphRamseyNum (plotkinColorNum q L τ) L M₀ ≤ C.card` (`1 ≤ n`, `2 ≤ q`, `2 ≤ L`,
`0 < τ < 1`, and `M₀` meets the Komlós size threshold), there exist an injective subcode
`xs : Fin M₀ → Fin n → Fin q` inside `C` and a distribution `Q ∈ stdSimplexSet (Fin L → Fin q)`
such that every ordered `L`-tuple `xs ∘ ι` is within `ε₂ = τ² / (80² L⁶ q^(3L-2))` of `Q` in
`ℓ_∞`, and `Q` is invariant under all `S_L` permutations up to `ε₃ = τ / (8 q^L)`. -/
theorem exists_equicoupled_symm_subcode {n q L M₀ : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q) (hL : 2 ≤ L)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (C : Finset (Fin n → Fin q))
    (hM₀_kom : 2 ^ 11 * (L : ℝ) ^ 7 * (q : ℝ) ^ (2 * L) / τ ^ 2 + ((L - 2 : ℕ) : ℝ) ≤ M₀)
    (hC : hypergraphRamseyNum (plotkinColorNum q L τ) L M₀ ≤ C.card) :
    let ε₂ : ℝ := τ ^ 2 / (80 ^ 2 * (L : ℝ) ^ 6 * (q : ℝ) ^ (3 * L - 2))
    let ε₃ : ℝ := τ / (8 * (q : ℝ) ^ L)
    ∃ (xs : Fin M₀ → Fin n → Fin q) (Q : (Fin L → Fin q) → ℝ),
      Function.Injective xs ∧
      (∀ r : Fin M₀, xs r ∈ C) ∧
      Q ∈ stdSimplexSet (Fin L → Fin q) ∧
      (∀ (ι : Fin L ↪o Fin M₀) (a : Fin L → Fin q),
        |empiricalJointDist (xs ∘ ι) a - Q a| ≤ ε₂) ∧
      (∀ (ρ : Equiv.Perm (Fin L)) (a : Fin L → Fin q), |Q a - Q (a ∘ ρ)| ≤ ε₃) := by
  classical
  dsimp only
  let ε₂ : ℝ := τ ^ 2 / (80 ^ 2 * (L : ℝ) ^ 6 * (q : ℝ) ^ (3 * L - 2))
  let ε₃ : ℝ := τ / (8 * (q : ℝ) ^ L)
  have hε₂_pos : 0 < ε₂ := by positivity
  have hq0 : (0 : ℝ) < q := by positivity
  have hL0 : (0 : ℝ) < L := by positivity
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  let : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  obtain ⟨net, hnet_mem, hnet_card, hnet_cov⟩ :=
    exists_stdSimplex_linf_net (α := Fin L → Fin q) hε₂_pos
  have hcard_net_le : net.card ≤ plotkinColorNum q L τ := by
    have hpow_eq : (q : ℝ) ^ L / (2 * ε₂) + 1 =
        80 ^ 2 * (L : ℝ) ^ 6 * (q : ℝ) ^ (4 * L - 2) / (2 * τ ^ 2) + 1 := by
      have hsub : (4 * L - 2 : ℕ) = (3 * L - 2) + L := by omega
      dsimp only [ε₂]
      rw [hsub, pow_add]
      field_simp [hq0.ne', hL0.ne', hτ.ne']
    have hdim : Fintype.card (Fin L → Fin q) = q ^ L := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [hdim] at hnet_card
    push_cast at hnet_card
    rw [hpow_eq] at hnet_card
    have hceil := Nat.le_ceil ((80 ^ 2 * (L : ℝ) ^ 6 * (q : ℝ) ^ (4 * L - 2) / (2 * τ ^ 2) + 1) ^
      (q ^ L))
    rw [← plotkinColorNum_def] at hceil
    exact_mod_cast hnet_card.trans hceil
  have hnet_ne : net.Nonempty := by
    let P₀ : (Fin L → Fin q) → ℝ :=
      empiricalJointDist (fun (_ : Fin L) (_ : Fin n) ↦ (⟨0, by omega⟩ : Fin q))
    obtain ⟨Q₀, hQ₀, _⟩ := hnet_cov P₀ (empiricalJointDist_mem_stdSimplexSet hn _)
    exact ⟨Q₀, hQ₀⟩
  obtain ⟨Q_dflt, hQ_dflt⟩ := hnet_ne
  let e_net : net ≃ Fin net.card :=
    (Fintype.equivFin net).trans (finCongr (Fintype.card_coe net))
  let col_to_Q : Fin (plotkinColorNum q L τ) → ((Fin L → Fin q) → ℝ) := fun c ↦
    if hc : c.1 < net.card then (e_net.symm ⟨c.1, hc⟩).1 else Q_dflt
  have hcol_to_Q_mem : ∀ c, col_to_Q c ∈ stdSimplexSet (Fin L → Fin q) := fun c ↦ by
    dsimp only [col_to_Q]
    split_ifs
    · exact hnet_mem _ (e_net.symm _).2
    · exact hnet_mem _ hQ_dflt
  let N₀ : ℕ := C.card
  let eC : Fin N₀ ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let edgeDist : {e : Finset (Fin N₀) // e.card = L} → (Fin L → Fin q) → ℝ := fun T ↦
    empiricalJointDist fun j : Fin L ↦ (eC (T.1.orderIsoOfFin T.2 j).1).1
  have hedge_cov : ∀ T : {e : Finset (Fin N₀) // e.card = L},
      ∃ Q ∈ net, ∀ a : Fin L → Fin q, |edgeDist T a - Q a| ≤ ε₂ := fun T ↦
    hnet_cov (edgeDist T) (empiricalJointDist_mem_stdSimplexSet hn _)
  let χ : {e : Finset (Fin N₀) // e.card = L} → Fin (plotkinColorNum q L τ) := fun T ↦
    Fin.castLE hcard_net_le (e_net ⟨(hedge_cov T).choose, (hedge_cov T).choose_spec.1⟩)
  have hχ_eq : ∀ T, col_to_Q (χ T) = (hedge_cov T).choose := fun T ↦ by
    have hlt : (Fin.castLE hcard_net_le
        (e_net ⟨(hedge_cov T).choose, (hedge_cov T).choose_spec.1⟩) : ℕ) < net.card :=
      (e_net ⟨(hedge_cov T).choose, (hedge_cov T).choose_spec.1⟩).2
    dsimp only [col_to_Q, χ]
    simp only [hlt, ↓reduceDIte]
    have hfin : (⟨(Fin.castLE hcard_net_le
        (e_net ⟨(hedge_cov T).choose, (hedge_cov T).choose_spec.1⟩)).1, hlt⟩ : Fin net.card) =
        e_net ⟨(hedge_cov T).choose, (hedge_cov T).choose_spec.1⟩ := by
      ext; rfl
    rw [hfin, e_net.symm_apply_apply]
  obtain ⟨col, S, hScard, hSmono⟩ :=
    exists_monochromatic_subset_of_hypergraphRamseyNum hC χ
  let isoS : Fin M₀ ≃o S := S.orderIsoOfFin hScard
  let xs : Fin M₀ → Fin n → Fin q := fun r ↦ (eC (isoS r).1).1
  let Q : (Fin L → Fin q) → ℝ := col_to_Q col
  have hmarg_main : ∀ (ι : Fin L ↪o Fin M₀) (a : Fin L → Fin q),
      |empiricalJointDist (xs ∘ ι) a - Q a| ≤ ε₂ := fun ι a ↦ by
    let f : Fin L → Fin N₀ := fun j ↦ (isoS (ι j)).1
    have hf_mono : StrictMono f := fun a b hab ↦ isoS.strictMono (ι.strictMono hab)
    let T : Finset (Fin N₀) := Finset.univ.image f
    have hT_card : T.card = L :=
      (Finset.card_image_of_injective Finset.univ hf_mono.injective).trans (by simp)
    have hT_sub : T ⊆ S := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact (isoS (ι j)).2
    have hcol_T : χ ⟨T, hT_card⟩ = col :=
      (Finset.isUniformMono_iff.mp hSmono) T hT_card hT_sub
    have hQ_eq : Q = (hedge_cov ⟨T, hT_card⟩).choose := by
      dsimp only [Q]; rw [← hcol_T, hχ_eq]
    have hxs_eq : xs ∘ ι = fun j : Fin L ↦ (eC (T.orderIsoOfFin hT_card j).1).1 := by
      ext j k
      have hj := orderIsoOfFin_comp_eq_of_strictMono f hf_mono j
      dsimp only [xs, Function.comp_apply]
      rw [show (isoS (ι j)).1 = f j from rfl, hj]
    rw [hxs_eq, hQ_eq]
    exact (hedge_cov ⟨T, hT_card⟩).choose_spec.2 a
  refine ⟨xs, Q, ?_, ?_, hcol_to_Q_mem col, hmarg_main, ?_⟩
  · intro r₁ r₂ heq
    have h1 := eC.injective (Subtype.ext heq)
    exact isoS.injective (Subtype.ext h1)
  · intro r
    exact (eC (isoS r).1).2
  · intro ρ a
    have h2L_le_M₀ : (2 * L : ℝ) ≤ M₀ := by
      have h1 : (2 * L : ℝ) ≤ 2 ^ 11 * (L : ℝ) ^ 7 * (q : ℝ) ^ (2 * L) / τ ^ 2 := by
        have hL_le : (L : ℝ) ≤ (L : ℝ) ^ 7 :=
          le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ L)) (by omega)
        have hpow : (2 : ℝ) ≤ 2 ^ 11 * (q : ℝ) ^ (2 * L) := by
          have h11 : (2 : ℝ) ≤ 2 ^ 11 := by norm_num
          have hq_pow : (1 : ℝ) ≤ (q : ℝ) ^ (2 * L) := one_le_pow₀ hq1
          nlinarith
        have hτsq : τ ^ 2 ≤ 1 := by nlinarith
        calc (2 * L : ℝ) ≤ (L : ℝ) ^ 7 * (2 ^ 11 * (q : ℝ) ^ (2 * L)) := by nlinarith
          _ = (2 ^ 11 * (L : ℝ) ^ 7 * (q : ℝ) ^ (2 * L)) / 1 := by ring
          _ ≤ 2 ^ 11 * (L : ℝ) ^ 7 * (q : ℝ) ^ (2 * L) / τ ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hτsq
      linarith [Nat.cast_nonneg (α := ℝ) (L - 2)]
    have h2L_nat : 2 * L ≤ M₀ := by exact_mod_cast h2L_le_M₀
    have hM₀_ge_nat : 2 * L - 2 ≤ M₀ := by omega
    have hQ_nn : ∀ b, 0 ≤ Q b := fun b ↦ (mem_stdSimplexSet_iff.mp (hcol_to_Q_mem col)).1 b
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hkom := approx_marginal_symmetry_fin (Ω := Fin n) (by omega : 1 ≤ q) hL hM₀_ge_nat
      xs Q hQ_nn hε₂_pos.le (fun ι b ↦ by
        rw [Fintype.card_fin]
        simpa only [empiricalJointDist_apply, Function.comp_apply] using hmarg_main ι b) ρ a
    have hsub_cast : ((M₀ - (L - 2) : ℕ) : ℝ) = (M₀ : ℝ) - ((L - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    have hM_diff : 2 ^ 11 * (L : ℝ) ^ 7 * (q : ℝ) ^ (2 * L) / τ ^ 2 ≤
        ((M₀ - (L - 2) : ℕ) : ℝ) := by
      rw [hsub_cast]; linarith
    have hterm1 : 2 * (L : ℝ) ^ 3 * Real.sqrt (2 * L / ((M₀ - (L - 2) : ℕ) : ℝ)) ≤
        τ / (16 * (q : ℝ) ^ L) := by
      have hdiv : 2 * (L : ℝ) / ((M₀ - (L - 2) : ℕ) : ℝ) ≤
          (τ / (32 * (L : ℝ) ^ 3 * (q : ℝ) ^ L)) ^ 2 := by
        have h_eq : 2 * (L : ℝ) / (2 ^ 11 * (L : ℝ) ^ 7 * (q : ℝ) ^ (2 * L) / τ ^ 2) =
            (τ / (32 * (L : ℝ) ^ 3 * (q : ℝ) ^ L)) ^ 2 := by
          field_simp [hL0.ne', hq0.ne', hτ.ne']; ring
        rw [← h_eq]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hM_diff
      have hsq := Real.sqrt_le_sqrt hdiv
      rw [Real.sqrt_sq (by positivity)] at hsq
      calc 2 * (L : ℝ) ^ 3 * Real.sqrt (2 * L / ((M₀ - (L - 2) : ℕ) : ℝ))
        _ ≤ 2 * (L : ℝ) ^ 3 * (τ / (32 * (L : ℝ) ^ 3 * (q : ℝ) ^ L)) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = τ / (16 * (q : ℝ) ^ L) := by field_simp [hL0.ne', hq0.ne']; ring
    have hterm2 : 4 * (L : ℝ) ^ 3 * Real.sqrt ((q : ℝ) ^ (L - 2) * ε₂) =
        τ / (20 * (q : ℝ) ^ L) := by
      have hsub : 3 * L - 2 = (L - 2) + 2 * L := by omega
      have h_eq : (q : ℝ) ^ (L - 2) * ε₂ = (τ / (80 * (L : ℝ) ^ 3 * (q : ℝ) ^ L)) ^ 2 := by
        dsimp only [ε₂]
        rw [hsub, pow_add]
        field_simp [hq0.ne', hL0.ne', hτ.ne']
        ring
      rw [h_eq, Real.sqrt_sq (by positivity)]
      field_simp [hL0.ne', hq0.ne']
      ring
    have hterm3 : (L : ℝ) ^ 2 * ε₂ ≤ τ / (80 * (q : ℝ) ^ L) := by
      have hsub : 3 * L - 2 = L + (2 * L - 2) := by omega
      have hL4 : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
      have hq2L : (1 : ℝ) ≤ (q : ℝ) ^ (2 * L - 2) := one_le_pow₀ hq1
      have h80_ge : (1 : ℝ) ≤ 80 * (L : ℝ) ^ 4 * (q : ℝ) ^ (2 * L - 2) := by nlinarith
      have h_eq : (L : ℝ) ^ 2 * ε₂ =
          τ * τ / (80 * (q : ℝ) ^ L * (80 * (L : ℝ) ^ 4 * (q : ℝ) ^ (2 * L - 2))) := by
        dsimp only [ε₂]
        rw [hsub, pow_add]
        field_simp [hq0.ne', hL0.ne']
      rw [h_eq]
      have hnum : τ * τ ≤ τ := by nlinarith
      have hden : 80 * (q : ℝ) ^ L ≤
          80 * (q : ℝ) ^ L * (80 * (L : ℝ) ^ 4 * (q : ℝ) ^ (2 * L - 2)) := by
        nlinarith [pow_pos hq0 L]
      exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
        (div_le_div_of_nonneg_left hτ.le (by positivity) hden)
    have hsum_eq : τ / (16 * (q : ℝ) ^ L) + τ / (20 * (q : ℝ) ^ L) + τ / (80 * (q : ℝ) ^ L) =
        τ / (8 * (q : ℝ) ^ L) := by
      field_simp [hq0.ne']; ring
    linarith

end SubcodeExtraction

/-! ### 3. Centroid Distance Stability and Double-Counting Bounds -/

section DoubleCounting

private lemma listRecDist_argEllPlur_div_eq {n q L ℓ : ℕ} (hn : 1 ≤ n) (hℓ : ℓ ≤ q)
    (xs : Fin L → Fin n → Fin q) (i : Fin L) :
    (listRecDist (xs i) (fun k ↦ argEllPlur hℓ (fun r ↦ xs r k)) : ℝ) / n =
      ∑ a : Fin L → Fin q,
        empiricalJointDist xs a * (if a i ∉ (argEllPlur hℓ a).1 then 1 else 0) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  apply mul_right_cancel₀ hn0
  rw [div_mul_cancel₀ _ hn0, Finset.sum_mul]
  have hterm : ∀ a : Fin L → Fin q,
      empiricalJointDist xs a * (if a i ∉ (argEllPlur hℓ a).1 then 1 else 0) * n =
        ((Finset.univ.filter fun k : Fin n ↦ ∀ r : Fin L, xs r k = a r).card : ℝ) *
          (if a i ∉ (argEllPlur hℓ a).1 then 1 else 0) := fun a ↦ by
    rw [empiricalJointDist_apply, mul_right_comm, div_mul_cancel₀ _ hn0]
  simp_rw [hterm]
  rw [listRecDist_def]
  have hf := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun k : Fin n ↦ xs i k ∉ (argEllPlur hℓ (fun r ↦ xs r k)).1)
    (t := (Finset.univ : Finset (Fin L → Fin q)))
    (f := fun k : Fin n ↦ fun r : Fin L ↦ xs r k) (fun _ _ ↦ Finset.mem_univ _)
  rw [hf, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs with hmem
  · rw [mul_zero, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k hk_mem hk_eq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk_mem
    have h2 : xs i k = a i := congrFun hk_eq i
    rw [hk_eq, h2] at hk_mem
    exact hk_mem hmem
  · rw [mul_one]
    refine congrArg (Nat.cast : ℕ → ℝ) (congrArg Finset.card ?_)
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hk2⟩ r
      exact congrFun hk2 r
    · intro hk
      have hk' : (fun r ↦ xs r k) = a := funext hk
      have hki : xs i k = a i := congrFun hk' i
      exact ⟨by rw [hk', hki]; exact hmem, hk'⟩

/-- **Equicoupled distance-to-centroid stability** (`eqn:apply-asymm`, `eqn:lr-dist-close`):
if every ordered joint type of `xs : Fin L → Fin n → Fin q` is within `ε₂` of `Q` and `Q` is
`ε₃`-approximately permutation-invariant, then for the optimal plurality centroid `Y`,
`|d_LR(xs i, Y) - d_LR(xs j, Y)| ≤ n * q^L * (2 * ε₂ + ε₃)`. -/
theorem abs_listRecDist_sub_le_of_equicoupled {n q L ℓ : ℕ} (hℓ : ℓ ≤ q)
    (xs : Fin L → Fin n → Fin q) (Q : (Fin L → Fin q) → ℝ) {ε₂ ε₃ : ℝ}
    (heq : ∀ a : Fin L → Fin q, |empiricalJointDist xs a - Q a| ≤ ε₂)
    (hsymm : ∀ (ρ : Equiv.Perm (Fin L)) (a : Fin L → Fin q), |Q a - Q (a ∘ ρ)| ≤ ε₃)
    (i j : Fin L) :
    let Y : Fin n → {S : Finset (Fin q) // S.card = ℓ} :=
      fun k ↦ argEllPlur hℓ (fun r ↦ xs r k)
    |(listRecDist (xs i) Y : ℝ) - (listRecDist (xs j) Y : ℝ)| ≤
      (n : ℝ) * (q : ℝ) ^ L * (2 * ε₂ + ε₃) := by
  intro Y
  rcases eq_zero_or_pos n with rfl | hn
  · simp [listRecDist_def]
  have hn_pos : (0 : ℝ) < n := by positivity
  let σ : Equiv.Perm (Fin L) := Equiv.swap i j
  have hY_swap : Y = fun k ↦ argEllPlur hℓ (fun r ↦ (xs ∘ σ) r k) := by
    funext k
    change argEllPlur hℓ (fun r ↦ xs r k) = argEllPlur hℓ ((fun r ↦ xs r k) ∘ σ)
    rw [argEllPlur_comp_perm]
  have hi_eq := listRecDist_argEllPlur_div_eq hn hℓ xs i
  have hj_eq : (listRecDist (xs j) Y : ℝ) / n =
      ∑ a : Fin L → Fin q,
        empiricalJointDist (xs ∘ σ) a * (if a i ∉ (argEllPlur hℓ a).1 then 1 else 0) := by
    have hxj : xs j = (xs ∘ σ) i := by simp [σ]
    rw [hxj, hY_swap]
    exact listRecDist_argEllPlur_div_eq hn hℓ (xs ∘ σ) i
  have hdiv_diff : |(listRecDist (xs i) Y : ℝ) / n - (listRecDist (xs j) Y : ℝ) / n| ≤
      (q : ℝ) ^ L * (2 * ε₂ + ε₃) := by
    rw [hi_eq, hj_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a : Fin L → Fin q,
          |empiricalJointDist xs a * (if a i ∉ (argEllPlur hℓ a).1 then (1 : ℝ) else 0) -
            empiricalJointDist (xs ∘ σ) a * (if a i ∉ (argEllPlur hℓ a).1 then (1 : ℝ) else 0)|
      _ ≤ ∑ a : Fin L → Fin q, |empiricalJointDist xs a - empiricalJointDist (xs ∘ σ) a| := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [← sub_mul, abs_mul]
          refine mul_le_of_le_one_right (abs_nonneg _) ?_
          split_ifs <;> norm_num
      _ ≤ ∑ _a : Fin L → Fin q, (2 * ε₂ + ε₃) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [empiricalJointDist_comp_perm]
          have h1 := heq a
          have h2 := hsymm σ.symm a
          have h3 := heq (a ∘ σ.symm)
          rw [abs_sub_comm] at h3
          calc |empiricalJointDist xs a - empiricalJointDist xs (a ∘ σ.symm)|
            _ = |(empiricalJointDist xs a - Q a) + (Q a - Q (a ∘ σ.symm)) +
                  (Q (a ∘ σ.symm) - empiricalJointDist xs (a ∘ σ.symm))| := by ring_nf
            _ ≤ |empiricalJointDist xs a - Q a| + |Q a - Q (a ∘ σ.symm)| +
                  |Q (a ∘ σ.symm) - empiricalJointDist xs (a ∘ σ.symm)| :=
                (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
            _ ≤ ε₂ + ε₃ + ε₂ := by linarith
            _ = 2 * ε₂ + ε₃ := by ring
      _ = (q : ℝ) ^ L * (2 * ε₂ + ε₃) := by
          simp [Finset.sum_const, Fintype.card_fin]; ring
  have hmul := mul_le_mul_of_nonneg_left hdiv_diff hn_pos.le
  have h_abs : (n : ℝ) * |(listRecDist (xs i) Y : ℝ) / n - (listRecDist (xs j) Y : ℝ) / n| =
      |(listRecDist (xs i) Y : ℝ) - (listRecDist (xs j) Y : ℝ)| := by
    rw [← abs_of_pos hn_pos, ← abs_mul, abs_of_pos hn_pos]
    congr 1
    field_simp [hn_pos.ne']
  rw [h_abs] at hmul
  simpa [mul_assoc] using hmul

private lemma exists_orderIso_comp_of_injective {L M : ℕ} (f : Fin L → Fin M)
    (hf : Function.Injective f) :
    ∃ (ι : Fin L ↪o Fin M) (σ : Equiv.Perm (Fin L)), f ∘ σ = ι := by
  let S : Finset (Fin M) := Finset.univ.image f
  have hS : S.card = L := (Finset.card_image_of_injective Finset.univ hf).trans (by simp)
  let iso : Fin L ≃o S := S.orderIsoOfFin hS
  let eL : Fin L ≃ S := Equiv.ofBijective
    (fun j ↦ ⟨f j, Finset.mem_image_of_mem f (Finset.mem_univ j)⟩)
    ⟨fun a b hab ↦ hf (congrArg Subtype.val hab), fun ⟨y, hy⟩ ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨j, rfl⟩⟩
  let σ : Equiv.Perm (Fin L) := iso.toEquiv.trans eL.symm
  let ι : Fin L ↪o Fin M :=
    ⟨⟨fun j ↦ (iso j).1, fun a b hab ↦ iso.injective (Subtype.ext hab)⟩,
      fun {a b} ↦ iso.map_rel_iff⟩
  refine ⟨ι, σ, funext fun j ↦ ?_⟩
  change f (eL.symm (iso j)) = (iso j).1
  exact congrArg Subtype.val (eL.apply_symm_apply (iso j))

/-- **Termwise double-counting lower bound** (`eqn:dc-lb-term`, `sec-list-rec-ub.tex:58–90`):
for an equicoupled approximately symmetric subcode `xs : Fin M → Fin n → Fin q` inside a
`(p_base + τ, ℓ, L)_q`-list-recoverable code `C`, every `L`-tuple `xs ∘ f` with `f` injective has
`n * (p_base + ε₄) ≤ avgListRecRad ℓ (xs ∘ f)` whenever `ε₄ ≤ τ / 4` and `τ < 1`. -/
theorem avgListRecRad_ge_of_equicoupled {n q L ℓ M : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q)
    (hℓ : ℓ ≤ q) (hL : 2 ≤ L) {τ p_base ε₄ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (hε₄ : ε₄ ≤ τ / 4) (C : Finset (Fin n → Fin q))
    (hrec : IsListRecoverable (p_base + τ) ℓ L C)
    (xs : Fin M → Fin n → Fin q) (hxs_inj : Function.Injective xs) (hxs_mem : ∀ r, xs r ∈ C)
    (Q : (Fin L → Fin q) → ℝ)
    (heq : ∀ (ι : Fin L ↪o Fin M) (a : Fin L → Fin q),
      |empiricalJointDist (xs ∘ ι) a - Q a| ≤
        τ ^ 2 / (80 ^ 2 * (L : ℝ) ^ 6 * (q : ℝ) ^ (3 * L - 2)))
    (hsymm : ∀ (ρ : Equiv.Perm (Fin L)) (a : Fin L → Fin q),
      |Q a - Q (a ∘ ρ)| ≤ τ / (8 * (q : ℝ) ^ L))
    {f : Fin L → Fin M} (hf : Function.Injective f) :
    (n : ℝ) * (p_base + ε₄) ≤ avgListRecRad ℓ (xs ∘ f) := by
  obtain ⟨ι, σ, hσ⟩ := exists_orderIso_comp_of_injective f hf
  have hrad_eq : avgListRecRad ℓ (xs ∘ f) = avgListRecRad ℓ (xs ∘ ι) := by
    have hcomp : xs ∘ ι = (xs ∘ f) ∘ σ := by rw [Function.comp_assoc, hσ]
    rw [hcomp]
    exact (avgListRecRad_comp_perm ℓ (xs ∘ f) σ (fun _ ↦ Equiv.refl (Fin q))).symm
  rw [hrad_eq]
  by_contra! hlt
  let ε₂ : ℝ := τ ^ 2 / (80 ^ 2 * (L : ℝ) ^ 6 * (q : ℝ) ^ (3 * L - 2))
  let ε₃ : ℝ := τ / (8 * (q : ℝ) ^ L)
  let Y : Fin n → {S : Finset (Fin q) // S.card = ℓ} :=
    fun k ↦ argEllPlur hℓ (fun r ↦ xs (ι r) k)
  have hcent : (∑ j : Fin L, (listRecDist (xs (ι j)) Y : ℝ)) / L = avgListRecRad ℓ (xs ∘ ι) :=
    avgListRecRad_eq_avg_listRecDist_argEllPlur hℓ (by omega) (xs ∘ ι)
  have hclose : ∀ j : Fin L,
      (listRecDist (xs (ι j)) Y : ℝ) ≤
        avgListRecRad ℓ (xs ∘ ι) + (n : ℝ) * (q : ℝ) ^ L * (2 * ε₂ + ε₃) := fun j ↦ by
    have hsum_bd : ∑ i : Fin L, ((listRecDist (xs (ι j)) Y : ℝ) -
        (listRecDist (xs (ι i)) Y : ℝ)) ≤
        ∑ _i : Fin L, ((n : ℝ) * (q : ℝ) ^ L * (2 * ε₂ + ε₃)) :=
      Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans
        (abs_listRecDist_sub_le_of_equicoupled hℓ (xs ∘ ι) Q (heq ι) hsymm j i)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_bd
    have hL0 : (0 : ℝ) < L := by positivity
    have hmul : (L : ℝ) * ((listRecDist (xs (ι j)) Y : ℝ) - avgListRecRad ℓ (xs ∘ ι)) ≤
        (L : ℝ) * ((n : ℝ) * (q : ℝ) ^ L * (2 * ε₂ + ε₃)) := by
      rw [← hcent, mul_sub, mul_div_cancel₀ _ hL0.ne']
      exact hsum_bd
    linarith [le_of_mul_le_mul_left hmul hL0]
  have hslack_lt : (q : ℝ) ^ L * (2 * ε₂ + ε₃) < τ / 4 := by
    have hq0 : (0 : ℝ) < q := by positivity
    have hL0 : (0 : ℝ) < L := by positivity
    have h2ε₂ : 2 * ε₂ < τ / (8 * (q : ℝ) ^ L) := by
      have hsub : 3 * L - 2 = L + (2 * L - 2) := by omega
      have hL6 : (64 : ℝ) ≤ (L : ℝ) ^ 6 := by
        calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
          _ ≤ (L : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hL) 6
      have hq2L : (4 : ℝ) ≤ (q : ℝ) ^ (2 * L - 2) := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ (2 * L - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ (q : ℝ) ^ (2 * L - 2) := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq) _
      have hden_gt : (16 : ℝ) * (q : ℝ) ^ L < 80 ^ 2 * (L : ℝ) ^ 6 * (q : ℝ) ^ (3 * L - 2) := by
        rw [hsub, pow_add]
        have hpos : 0 < (q : ℝ) ^ L := by positivity
        have hprod : (256 : ℝ) ≤ (L : ℝ) ^ 6 * (q : ℝ) ^ (2 * L - 2) := by
          calc (256 : ℝ) = 64 * 4 := by norm_num
            _ ≤ (L : ℝ) ^ 6 * (q : ℝ) ^ (2 * L - 2) :=
                mul_le_mul hL6 hq2L (by norm_num) (by positivity)
        nlinarith
      have hnum_le : 2 * τ ^ 2 ≤ 2 * τ := by nlinarith
      dsimp only [ε₂]
      calc 2 * (τ ^ 2 / (80 ^ 2 * (L : ℝ) ^ 6 * (q : ℝ) ^ (3 * L - 2)))
        _ = (2 * τ ^ 2) / (80 ^ 2 * (L : ℝ) ^ 6 * (q : ℝ) ^ (3 * L - 2)) := by ring
        _ ≤ (2 * τ) / (80 ^ 2 * (L : ℝ) ^ 6 * (q : ℝ) ^ (3 * L - 2)) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
        _ < (2 * τ) / (16 * (q : ℝ) ^ L) :=
            div_lt_div_of_pos_left (by positivity) (by positivity) hden_gt
        _ = τ / (8 * (q : ℝ) ^ L) := by ring
    calc (q : ℝ) ^ L * (2 * ε₂ + ε₃)
      _ < (q : ℝ) ^ L * (τ / (8 * (q : ℝ) ^ L) + τ / (8 * (q : ℝ) ^ L)) := by
          gcongr
      _ = τ / 4 := by field_simp [hq0.ne']; ring
  have hn0 : (0 : ℝ) < n := by positivity
  have hdist_lt : ∀ j : Fin L, (listRecDist (xs (ι j)) Y : ℝ) < (n : ℝ) * (p_base + τ) :=
    fun j ↦ by
      calc (listRecDist (xs (ι j)) Y : ℝ)
        _ ≤ avgListRecRad ℓ (xs ∘ ι) + (n : ℝ) * (q : ℝ) ^ L * (2 * ε₂ + ε₃) := hclose j
        _ < (n : ℝ) * (p_base + ε₄) + (n : ℝ) * (τ / 4) := by
            have hnq : (n : ℝ) * (q : ℝ) ^ L * (2 * ε₂ + ε₃) < (n : ℝ) * (τ / 4) := by
              rw [mul_assoc]; exact mul_lt_mul_of_pos_left hslack_lt hn0
            linarith
        _ ≤ (n : ℝ) * (p_base + τ / 2) := by nlinarith
        _ < (n : ℝ) * (p_base + τ) := by nlinarith
  let S : Finset (Fin n → Fin q) := Finset.univ.image (xs ∘ ι)
  have hS_inj : Function.Injective (xs ∘ ι) := hxs_inj.comp ι.injective
  have hS_card : S.card = L :=
    (Finset.card_image_of_injective Finset.univ hS_inj).trans (by simp)
  have hS_sub : S ⊆ C ∩ listRecBallReal Y ((n : ℝ) * (p_base + τ)) := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_inter.mpr ⟨hxs_mem (ι j), mem_listRecBallReal.mpr (hdist_lt j).le⟩
  exact (hS_card ▸ Finset.card_le_card hS_sub).not_gt ((isListRecoverable_iff.mp hrec) Y)

/-- **Double-counting lower bound** (`\label{eqn:dc-lb}` / `\label{eqn:dc-lr-lb}`):
averaging `avgListRecRad ℓ (xs ∘ f)` over all `f : Fin L → Fin M` yields at least
`(1 - (L - 1 : ℕ) * L / M) * (n * (p_base + ε₄))` whenever `L ≤ M` and `0 ≤ p_base + ε₄`. -/
theorem double_count_avgListRecRad_ge {n q L ℓ M : ℕ} (hL : 1 ≤ L) (hLM : L ≤ M)
    (xs : Fin M → Fin n → Fin q) {p_base ε₄ : ℝ} (hp_nn : 0 ≤ p_base + ε₄)
    (hinj : ∀ f : Fin L → Fin M, Function.Injective f →
      (n : ℝ) * (p_base + ε₄) ≤ avgListRecRad ℓ (xs ∘ f)) :
    (1 - ((L - 1 : ℕ) : ℝ) * (L : ℝ) / M) * ((n : ℝ) * (p_base + ε₄)) ≤
      (∑ f : Fin L → Fin M, avgListRecRad ℓ (xs ∘ f)) / (M : ℝ) ^ L := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (hL.trans hLM)
  have hsum_inj :
      ((Finset.univ.filter fun f : Fin L → Fin M ↦ Function.Injective f).card : ℝ) *
          ((n : ℝ) * (p_base + ε₄)) ≤
        ∑ f : Fin L → Fin M, avgListRecRad ℓ (xs ∘ f) := by
    have hsplit : ∑ f ∈ Finset.univ.filter (fun f : Fin L → Fin M ↦ Function.Injective f),
        avgListRecRad ℓ (xs ∘ f) ≤ ∑ f : Fin L → Fin M, avgListRecRad ℓ (xs ∘ f) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun f _ _ ↦
        avgListRecRad_nonneg ℓ (xs ∘ f)
    refine le_trans ?_ hsplit
    calc ((Finset.univ.filter fun f : Fin L → Fin M ↦ Function.Injective f).card : ℝ) *
          ((n : ℝ) * (p_base + ε₄))
      _ = ∑ _f ∈ Finset.univ.filter (fun f : Fin L → Fin M ↦ Function.Injective f),
            ((n : ℝ) * (p_base + ε₄)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun f hf ↦ hinj f (Finset.mem_filter.mp hf).2
  have hcard_inj :
      (Finset.univ.filter fun f : Fin L → Fin M ↦ Function.Injective f).card =
        Nat.descFactorial M L := by
    let e : (Fin L ↪ Fin M) ≃ {f : Fin L → Fin M // Function.Injective f} :=
      ⟨fun g ↦ ⟨g.1, g.2⟩, fun g ↦ ⟨g.1, g.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_embedding_eq,
      Fintype.card_fin, Fintype.card_fin]
  have hdesc_ge : (M - (L - 1)) ^ L ≤ Nat.descFactorial M L := by
    rw [Nat.descFactorial_eq_prod_range]
    calc (M - (L - 1)) ^ L
      _ = ∏ _i ∈ Finset.range L, (M - (L - 1)) := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range L, (M - i) := Finset.prod_le_prod fun i hi ↦ by
          rw [Finset.mem_range] at hi; omega
  have hbern : 1 - ((L - 1 : ℕ) : ℝ) * (L : ℝ) / M ≤
      (Nat.descFactorial M L : ℝ) / (M : ℝ) ^ L := by
    have hx_ge : (-1 : ℝ) ≤ -(((L - 1 : ℕ) : ℝ) / M) := by
      have h1 : ((L - 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : L - 1 ≤ M)
      rw [neg_le_neg_iff, div_le_one hM_pos]
      exact h1
    have hpow := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(((L - 1 : ℕ) : ℝ) / M)) L
    have hpow_le : (1 + -(((L - 1 : ℕ) : ℝ) / M)) ^ L ≤
        (Nat.descFactorial M L : ℝ) / (M : ℝ) ^ L := by
      have hsub_cast : ((M - (L - 1) : ℕ) : ℝ) = (M : ℝ) - ((L - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      have hbase_eq : 1 + -(((L - 1 : ℕ) : ℝ) / M) = ((M - (L - 1) : ℕ) : ℝ) / M := by
        rw [hsub_cast]; field_simp [hM_pos.ne']; ring
      rw [hbase_eq, div_pow]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hdesc_ge) (by positivity)
    linarith [hpow, hpow_le, show 1 + (L : ℝ) * -(((L - 1 : ℕ) : ℝ) / M) =
      1 - ((L - 1 : ℕ) : ℝ) * (L : ℝ) / M by ring]
  have hratio_le : (Nat.descFactorial M L : ℝ) / (M : ℝ) ^ L * ((n : ℝ) * (p_base + ε₄)) ≤
      (∑ f : Fin L → Fin M, avgListRecRad ℓ (xs ∘ f)) / (M : ℝ) ^ L := by
    rw [← hcard_inj, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hsum_inj (by positivity)
  exact (mul_le_mul_of_nonneg_right hbern (mul_nonneg (Nat.cast_nonneg n) hp_nn)).trans hratio_le

/-- **Double-counting column identity** (`\label{eqn:interchange-sum-list-dec}`,
`sec-list-rec-ub.tex:100–103`):
averaging `avgListRecRad ℓ (xs ∘ f)` over all `f : Fin L → Fin M` equals
`∑ k : Fin n, (1 - fPoly q L ℓ (colEmpiricalDist xs k) / L)`. -/
theorem double_count_avgListRecRad_eq {M n q L ℓ : ℕ} (hM : 1 ≤ M)
    (xs : Fin M → Fin n → Fin q) :
    (∑ f : Fin L → Fin M, avgListRecRad ℓ (xs ∘ f)) / (M : ℝ) ^ L =
      ∑ k : Fin n, (1 - fPoly q L ℓ (colEmpiricalDist xs k) / L) := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  simp_rw [avgListRecRad_def, Function.comp_apply]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_one, sub_div]
  have hML : ((M ^ L : ℕ) : ℝ) = (M : ℝ) ^ L := by push_cast; rfl
  rw [hML, div_self (pow_ne_zero L hM0)]
  congr 1
  rw [← Finset.sum_div, div_div, mul_comm (L : ℝ) ((M : ℝ) ^ L), ← div_div]
  congr 1
  rw [fPoly_def, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := (Finset.univ : Finset (Fin L → Fin q)))
    (g := fun f : Fin L → Fin M ↦ fun i : Fin L ↦ xs (f i) k) (fun _ _ ↦ Finset.mem_univ _),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hterm : ∀ f ∈ Finset.univ.filter
      (fun f : Fin L → Fin M ↦ (fun i ↦ xs (f i) k) = a),
      ((ellPlur ℓ (fun i ↦ xs (f i) k) : ℕ) : ℝ) = (ellPlur ℓ a : ℝ) := fun f hf ↦ by
    rw [(Finset.mem_filter.mp hf).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm _ (ellPlur ℓ a : ℝ),
    mul_div_assoc]
  congr 1
  have hfilt : (Finset.univ.filter fun f : Fin L → Fin M ↦ (fun i ↦ xs (f i) k) = a) =
      Fintype.piFinset (fun i : Fin L ↦ Finset.univ.filter fun r : Fin M ↦ xs r k = a i) := by
    ext f
    simp [Fintype.mem_piFinset, funext_iff]
  rw [hfilt, Fintype.card_piFinset, Nat.cast_prod]
  simp_rw [colEmpiricalDist_apply, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- **Double-counting upper bound via concave envelope** (`eqn:dc-lr-ub`):
if `1 ≤ n`, `1 ≤ M`, `1 ≤ ℓ < q`, `1 ≤ L`, `w ∈ [0, 1]`, `0 ≤ ε₁`, and every codeword `xs r`
satisfies `n * (w - ε₁) ≤ listRecWt ℓ (xs r) ≤ n * (w + ε₁)`, then the normalized double-counting
average is at most `thresholdUpperFun q ℓ L w_bar` for the mean column weight
`w_bar ∈ [max 0 (w - ε₁), min 1 (w + ε₁)]`, and hence at most
`thresholdUpperFun q ℓ L w + (1 / L) * lipConstG q L ℓ * ε₁`. -/
theorem double_count_avgListRecRad_le {M n q ℓ L : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) (hℓ1 : 1 ≤ ℓ)
    (hℓq : ℓ < q) (hL : 1 ≤ L) {w ε₁ : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (xs : Fin M → Fin n → Fin q)
    (hwt : ∀ r : Fin M,
      (n : ℝ) * (w - ε₁) ≤ listRecWt ℓ (xs r) ∧ (listRecWt ℓ (xs r) : ℝ) ≤ n * (w + ε₁)) :
    let w_bar : ℝ := (∑ r : Fin M, (listRecWt ℓ (xs r) : ℝ) / n) / M
    w_bar ∈ Set.Icc (max 0 (w - ε₁)) (min 1 (w + ε₁)) ∧
    (∑ f : Fin L → Fin M, avgListRecRad ℓ (xs ∘ f)) / ((n : ℝ) * (M : ℝ) ^ L) ≤
      thresholdUpperFun q ℓ L w_bar ∧
    (∑ f : Fin L → Fin M, avgListRecRad ℓ (xs ∘ f)) / ((n : ℝ) * (M : ℝ) ^ L) ≤
      thresholdUpperFun q ℓ L w + (1 / (L : ℝ)) * lipConstG q L ℓ * ε₁ := by
  intro w_bar
  have hn0 : (0 : ℝ) < n := by positivity
  have hM0 : (0 : ℝ) < M := by positivity
  have hL0 : (0 : ℝ) < L := by positivity
  let colWt : Fin n → ℝ := fun k ↦
    ∑ a ∈ Finset.univ.filter (fun a : Fin q ↦ (a : ℕ) < q - ℓ), colEmpiricalDist xs k a
  have hcol_mem : ∀ k : Fin n, colWt k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    have hP := mem_stdSimplexSet_iff.mp (colEmpiricalDist_mem_stdSimplexSet hM xs k)
    refine ⟨Finset.sum_nonneg fun a _ ↦ hP.1 a, ?_⟩
    exact (Finset.sum_le_univ_sum_of_nonneg hP.1).trans_eq hP.2
  have hw_bar_eq : w_bar = (∑ k : Fin n, colWt k) / n := avg_listRecWt_eq_avg_colWeight ℓ xs
  have hw_bar_bounds : w_bar ∈ Set.Icc (max 0 (w - ε₁)) (min 1 (w + ε₁)) := by
    have hlo_r : ∀ r : Fin M, max 0 (w - ε₁) ≤ (listRecWt ℓ (xs r) : ℝ) / n := fun r ↦ by
      refine max_le (div_nonneg (Nat.cast_nonneg _) hn0.le) ?_
      rw [le_div_iff₀ hn0, mul_comm]; exact (hwt r).1
    have hhi_r : ∀ r : Fin M, (listRecWt ℓ (xs r) : ℝ) / n ≤ min 1 (w + ε₁) := fun r ↦ by
      refine le_min ?_ ?_
      · rw [div_le_one hn0]; exact_mod_cast listRecWt_le ℓ (xs r)
      · rw [div_le_iff₀ hn0, mul_comm]; exact (hwt r).2
    refine ⟨?_, ?_⟩
    · calc max 0 (w - ε₁)
        _ = (∑ _r : Fin M, max 0 (w - ε₁)) / M := by
            simp [Finset.sum_const, Fintype.card_fin, mul_div_cancel_left₀ _ hM0.ne']
        _ ≤ w_bar := div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ ↦ hlo_r r) hM0.le
    · calc w_bar
        _ ≤ (∑ _r : Fin M, min 1 (w + ε₁)) / M :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ ↦ hhi_r r) hM0.le
        _ = min 1 (w + ε₁) := by
            simp [Finset.sum_const, Fintype.card_fin, mul_div_cancel_left₀ _ hM0.ne']
  have havg_eq : (∑ f : Fin L → Fin M, avgListRecRad ℓ (xs ∘ f)) / ((n : ℝ) * (M : ℝ) ^ L) =
      (∑ k : Fin n, (1 - fPoly q L ℓ (colEmpiricalDist xs k) / L)) / n := by
    rw [mul_comm (n : ℝ) ((M : ℝ) ^ L), ← div_div, double_count_avgListRecRad_eq hM xs]
  have hschur : ∀ k : Fin n,
      1 - fPoly q L ℓ (colEmpiricalDist xs k) / L ≤ thresholdUpperFun q ℓ L (colWt k) := fun k ↦ by
    have h1 := gPoly_colWeight_le_fPoly (q := q) (L := L) hℓ1 hℓq
      (colEmpiricalDist_mem_stdSimplexSet hM xs k)
    have h2 : 1 - fPoly q L ℓ (colEmpiricalDist xs k) / L ≤ thresholdFun q ℓ L (colWt k) := by
      rw [thresholdFun_def]
      gcongr
    exact h2.trans (thresholdFun_le_thresholdUpperFun q ℓ L (hcol_mem k))
  have hjensen : (∑ k : Fin n, thresholdUpperFun q ℓ L (colWt k)) / n ≤
      thresholdUpperFun q ℓ L w_bar := by
    have hsum_w : ∑ _k : Fin n, ((n : ℝ)⁻¹) = 1 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_inv_cancel₀ hn0.ne']
    have hle := (concaveOn_thresholdUpperFun q ℓ L).le_map_sum
      (t := Finset.univ) (w := fun _ : Fin n ↦ (n : ℝ)⁻¹) (p := colWt)
      (fun _ _ ↦ inv_nonneg.mpr hn0.le) hsum_w (fun k _ ↦ hcol_mem k)
    simp only [smul_eq_mul, ← div_eq_inv_mul] at hle
    rwa [← Finset.sum_div, ← Finset.sum_div, ← hw_bar_eq] at hle
  have hub_bar :
      (∑ f : Fin L → Fin M, avgListRecRad ℓ (xs ∘ f)) / ((n : ℝ) * (M : ℝ) ^ L) ≤
        thresholdUpperFun q ℓ L w_bar := by
    rw [havg_eq]
    exact (div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ hschur k) hn0.le).trans hjensen
  have hw_bar_Icc : w_bar ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(le_max_left 0 (w - ε₁)).trans hw_bar_bounds.1,
      hw_bar_bounds.2.trans (min_le_left 1 (w + ε₁))⟩
  have hdiff_abs : |w_bar - w| ≤ ε₁ := by
    rw [abs_le]
    have hlo : w - ε₁ ≤ w_bar := (le_max_right 0 (w - ε₁)).trans hw_bar_bounds.1
    have hhi : w_bar ≤ w + ε₁ := hw_bar_bounds.2.trans (min_le_right 1 (w + ε₁))
    exact ⟨by linarith, by linarith⟩
  have hlip := abs_gPolyLowerEnv_sub_le_lipConstG q L ℓ hw hw_bar_Icc
  have hlip_thr : thresholdUpperFun q ℓ L w_bar - thresholdUpperFun q ℓ L w ≤
      (1 / (L : ℝ)) * lipConstG q L ℓ * ε₁ := by
    rw [thresholdUpperFun_def, thresholdUpperFun_def]
    have hsub : (1 - gPolyLowerEnv q L ℓ w_bar / L) - (1 - gPolyLowerEnv q L ℓ w / L) =
        (gPolyLowerEnv q L ℓ w - gPolyLowerEnv q L ℓ w_bar) / L := by ring
    rw [hsub, div_le_iff₀ hL0]
    have h1 := (le_abs_self _).trans hlip
    have h2 : lipConstG q L ℓ * |w - w_bar| ≤ lipConstG q L ℓ * ε₁ := by
      rw [abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hdiff_abs (lipConstG_nonneg q L ℓ)
    have h3 : (1 / (L : ℝ)) * lipConstG q L ℓ * ε₁ * (L : ℝ) = lipConstG q L ℓ * ε₁ := by
      field_simp [hL0.ne']
    linarith
  exact ⟨hw_bar_bounds, hub_bar, by linarith⟩

end DoubleCounting

/-! ### 4. Unified Plotkin Contradiction Kernel -/

section PlotkinKernel

/-- **Unified Plotkin contradiction kernel** (`sec-list-dec-qary-ub.tex:45–290`,
`sec-list-rec-ub.tex:37–130`): for any `2 ≤ q`, `1 ≤ ℓ < q`, `2 ≤ L`, `0 < τ`, `0 ≤ ε₁`,
`0 < ε₄ ≤ τ / 4` with `(1 / L) * lip(g_{q,L,ℓ}) * ε₁ < ε₄`, and `w ∈ [0, 1]`, every
`(thresholdUpperFun q ℓ L w + τ, ℓ, L)_q`-list-recoverable code `C ⊆ [q]^n` whose codewords all
have list-recovery weight in `[n(w - ε₁), n(w + ε₁)]` satisfies `C.card < N(c, L, M₀)` whenever
`M₀` meets both the Komlós and double-counting lower thresholds. -/
theorem plotkin_kernel_of_thresholdUpperFun {n q ℓ L M₀ : ℕ} (hq : 2 ≤ q) (hℓ1 : 1 ≤ ℓ)
    (hℓq : ℓ < q) (hL : 2 ≤ L) {w τ ε₁ ε₄ : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) (hτ : 0 < τ)
    (hε₁ : 0 ≤ ε₁) (hε₄ : 0 < ε₄) (hε_gap : (1 / (L : ℝ)) * lipConstG q L ℓ * ε₁ < ε₄)
    (hε₄_tau : ε₄ ≤ τ / 4) (C : Finset (Fin n → Fin q))
    (hrec : IsListRecoverable (thresholdUpperFun q ℓ L w + τ) ℓ L C)
    (hwt : ∀ x ∈ C,
      (n : ℝ) * (w - ε₁) ≤ listRecWt ℓ x ∧ (listRecWt ℓ x : ℝ) ≤ n * (w + ε₁))
    (hM₀_kom : 2 ^ 11 * (L : ℝ) ^ 7 * (q : ℝ) ^ (2 * L) / τ ^ 2 + ((L - 2 : ℕ) : ℝ) ≤ M₀)
    (hM₀_dc : ((L - 1 : ℕ) : ℝ) * (L : ℝ) *
      ((thresholdUpperFun q ℓ L w + ε₄) / (ε₄ - (1 / (L : ℝ)) * lipConstG q L ℓ * ε₁)) + 1 ≤
      M₀) :
    C.card < hypergraphRamseyNum (plotkinColorNum q L τ) L M₀ := by
  have hthr_nn : 0 ≤ thresholdUpperFun q ℓ L w :=
    thresholdUpperFun_nonneg hℓ1 hℓq (by omega) hw
  have ha_nn : 0 ≤ (1 / (L : ℝ)) * lipConstG q L ℓ * ε₁ :=
    mul_nonneg (mul_nonneg (by positivity) (lipConstG_nonneg q L ℓ)) hε₁
  have hden_pos : 0 < ε₄ - (1 / (L : ℝ)) * lipConstG q L ℓ * ε₁ := sub_pos.mpr hε_gap
  have hfrac_ge_one :
      1 ≤ (thresholdUpperFun q ℓ L w + ε₄) / (ε₄ - (1 / (L : ℝ)) * lipConstG q L ℓ * ε₁) := by
    rw [one_le_div hden_pos]
    linarith
  have hL_le_M₀_real : (L : ℝ) ≤ M₀ := by
    have hLm1 : (1 : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ L - 1)
    have hL2 : (L : ℝ) ≤ ((L - 1 : ℕ) : ℝ) * (L : ℝ) * 1 + 1 := by
      have hnat : L ≤ (L - 1) * L + 1 := by
        rcases eq_or_lt_of_le hL with rfl | hL3
        · norm_num
        · nlinarith [show 2 ≤ L - 1 by omega]
      simpa [mul_one] using (Nat.cast_le (α := ℝ).mpr hnat)
    have hmul : ((L - 1 : ℕ) : ℝ) * (L : ℝ) * 1 + 1 ≤
        ((L - 1 : ℕ) : ℝ) * (L : ℝ) *
          ((thresholdUpperFun q ℓ L w + ε₄) / (ε₄ - (1 / (L : ℝ)) * lipConstG q L ℓ * ε₁)) + 1 := by
      gcongr
    exact hL2.trans (hmul.trans hM₀_dc)
  have hL_le_M₀ : L ≤ M₀ := by exact_mod_cast hL_le_M₀_real
  have hM₀_le_N : M₀ ≤ hypergraphRamseyNum (plotkinColorNum q L τ) L M₀ :=
    le_hypergraphRamseyNum (one_le_plotkinColorNum q L τ)
  by_cases hp1 : 1 ≤ thresholdUpperFun q ℓ L w + τ
  · exact (hrec.card_lt_of_one_le hℓq.le hp1).trans_le (hL_le_M₀.trans hM₀_le_N)
  push Not at hp1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hC_le : C.card ≤ 1 := by
      simpa [Fintype.card_pi] using C.card_le_univ
    exact hC_le.trans_lt (lt_of_lt_of_le (by omega) (hL_le_M₀.trans hM₀_le_N))
  have hτ1 : τ < 1 := by linarith
  by_contra! hC_ge
  obtain ⟨xs, Q, hxs_inj, hxs_mem, _, heq, hsymm⟩ :=
    exists_equicoupled_symm_subcode hn hq hL hτ hτ1 C hM₀_kom hC_ge
  have hM₀_pos : 1 ≤ M₀ := by omega
  have hinj : ∀ f : Fin L → Fin M₀, Function.Injective f →
      (n : ℝ) * (thresholdUpperFun q ℓ L w + ε₄) ≤ avgListRecRad ℓ (xs ∘ f) := fun f hf ↦
    avgListRecRad_ge_of_equicoupled hn hq hℓq.le hL hτ hτ1 hε₄_tau C hrec xs hxs_inj hxs_mem
      Q heq hsymm hf
  have hlb := double_count_avgListRecRad_ge (by omega : 1 ≤ L) hL_le_M₀ xs (by linarith) hinj
  have hub := (double_count_avgListRecRad_le hn hM₀_pos hℓ1 hℓq (by omega : 1 ≤ L) hw xs
    fun r ↦ hwt (xs r) (hxs_mem r)).2.2
  have hn0 : (0 : ℝ) < n := by positivity
  have hlb_div : (1 - ((L - 1 : ℕ) : ℝ) * (L : ℝ) / M₀) * (thresholdUpperFun q ℓ L w + ε₄) ≤
      (∑ f : Fin L → Fin M₀, avgListRecRad ℓ (xs ∘ f)) / ((n : ℝ) * (M₀ : ℝ) ^ L) := by
    have hdiv := div_le_div_of_nonneg_right hlb hn0.le
    rw [div_div, mul_comm ((M₀ : ℝ) ^ L) (n : ℝ)] at hdiv
    have h_eq : (1 - ((L - 1 : ℕ) : ℝ) * (L : ℝ) / M₀) * ((n : ℝ) *
        (thresholdUpperFun q ℓ L w + ε₄)) / n =
        (1 - ((L - 1 : ℕ) : ℝ) * (L : ℝ) / M₀) * (thresholdUpperFun q ℓ L w + ε₄) := by
      field_simp [hn0.ne']
    rwa [h_eq] at hdiv
  have hcomb := hlb_div.trans hub
  have hM₀_real_pos : (0 : ℝ) < M₀ := by positivity
  have hcontr : (M₀ : ℝ) ≤ ((L - 1 : ℕ) : ℝ) * (L : ℝ) *
      ((thresholdUpperFun q ℓ L w + ε₄) / (ε₄ - (1 / (L : ℝ)) * lipConstG q L ℓ * ε₁)) := by
    have h1 : ε₄ - (1 / (L : ℝ)) * lipConstG q L ℓ * ε₁ ≤
        ((L - 1 : ℕ) : ℝ) * (L : ℝ) / M₀ * (thresholdUpperFun q ℓ L w + ε₄) := by
      linarith [hcomb]
    have h2 : (M₀ : ℝ) * (ε₄ - (1 / (L : ℝ)) * lipConstG q L ℓ * ε₁) ≤
        ((L - 1 : ℕ) : ℝ) * (L : ℝ) * (thresholdUpperFun q ℓ L w + ε₄) := by
      have hmul := mul_le_mul_of_nonneg_left h1 hM₀_real_pos.le
      have h_eq : (M₀ : ℝ) * (((L - 1 : ℕ) : ℝ) * (L : ℝ) / M₀ *
          (thresholdUpperFun q ℓ L w + ε₄)) =
          ((L - 1 : ℕ) : ℝ) * (L : ℝ) * (thresholdUpperFun q ℓ L w + ε₄) := by
        field_simp [hM₀_real_pos.ne']
      rwa [h_eq] at hmul
    rw [← mul_div_assoc, le_div_iff₀ hden_pos]
    exact h2
  linarith [hM₀_dc, hcontr]

end PlotkinKernel

end Papers.arxiv_2210_07754
