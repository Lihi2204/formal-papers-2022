module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Mondal, Sukila Khatun, "Rough
   convergence of sequences in a S-metric space", arXiv:2204.04696v2,
   https://arxiv.org/abs/2204.04696. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.SMetricSpace.Basic
public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Rough Convergence Definitions, Normed Bridges, and Real-Line $S$-Metric

This module introduces rough convergence, rough limit sets, and cluster points for sequences in
Sedghi–Shobe–Aliouche $S$-metric spaces, bridges them to Phu's normed rough-convergence condition
`∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, ‖u n - x‖ < r + ε` via metric-max and metric-sum $S$-metrics, and
sets up the Euclidean metric-sum $S$-metric on `ℝ` from Rahul Mondal and Sukila Khatun,
*Rough convergence of sequences in a $S$-metric space* (`arXiv:2204.04696v2`,
`main.tex`).
-/

public section

namespace Papers.arxiv_2204_04696

open Filter PaperLib

/-! ### Core Definitions -/

section Definitions

variable {X : Type*}

/-- A sequence `(xseq n)` in `(X, S)` is *$r$-convergent* to `p` if for every `ε > 0` there
exists `k : ℕ` such that `S (xseq n) (xseq n) p < r + ε` for all `n ≥ k`. -/
@[expose] def RoughConvergesTo (S : X → X → X → ℝ) (r : ℝ) (xseq : ℕ → X) (p : X) : Prop :=
  ∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, S (xseq n) (xseq n) p < r + ε

/-- Definitional unfolding of `RoughConvergesTo`. -/
lemma roughConvergesTo_def (S : X → X → X → ℝ) (r : ℝ) (xseq : ℕ → X) (p : X) :
    RoughConvergesTo S r xseq p =
      (∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, S (xseq n) (xseq n) p < r + ε) := rfl

/-- Unfolding characterization of `RoughConvergesTo`. -/
@[simp, grind =]
lemma roughConvergesTo_iff {S : X → X → X → ℝ} {r : ℝ} {xseq : ℕ → X} {p : X} :
    RoughConvergesTo S r xseq p ↔
      ∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, S (xseq n) (xseq n) p < r + ε := Iff.rfl

/-- A sequence `xseq` is *$r$-convergent* with respect to `S` if it admits at least one
$r$-limit point `p : X`. -/
@[expose] def IsRoughConvergent (S : X → X → X → ℝ) (r : ℝ) (xseq : ℕ → X) : Prop :=
  ∃ p : X, RoughConvergesTo S r xseq p

/-- Definitional unfolding of `IsRoughConvergent`. -/
lemma isRoughConvergent_def (S : X → X → X → ℝ) (r : ℝ) (xseq : ℕ → X) :
    IsRoughConvergent S r xseq = (∃ p : X, RoughConvergesTo S r xseq p) := rfl

/-- Unfolding characterization of `IsRoughConvergent`. -/
@[simp, grind =]
lemma isRoughConvergent_iff {S : X → X → X → ℝ} {r : ℝ} {xseq : ℕ → X} :
    IsRoughConvergent S r xseq ↔ ∃ p : X, RoughConvergesTo S r xseq p := Iff.rfl

/-- The *$r$-limit set* of `xseq` with respect to `S`, consisting of all `p : X` to which `xseq`
$r$-converges. -/
@[expose] def roughLimitSet (S : X → X → X → ℝ) (r : ℝ) (xseq : ℕ → X) : Set X :=
  {p | RoughConvergesTo S r xseq p}

/-- Definitional unfolding of `roughLimitSet`. -/
lemma roughLimitSet_def (S : X → X → X → ℝ) (r : ℝ) (xseq : ℕ → X) :
    roughLimitSet S r xseq = {p | RoughConvergesTo S r xseq p} := rfl

/-- Membership characterization of `roughLimitSet`. -/
@[simp, grind =]
lemma mem_roughLimitSet_iff {S : X → X → X → ℝ} {r : ℝ} {xseq : ℕ → X} {p : X} :
    p ∈ roughLimitSet S r xseq ↔ RoughConvergesTo S r xseq p := Iff.rfl

/-- A point `ξ : X` is a *cluster point* of `xseq` with respect to `S` if for every `ε > 0` and
every `p : ℕ` there exists `k > p` such that `S (xseq k) (xseq k) ξ < ε`. -/
@[expose] def IsClusterPoint (S : X → X → X → ℝ) (xseq : ℕ → X) (ξ : X) : Prop :=
  ∀ ε > 0, ∀ p : ℕ, ∃ k : ℕ, p < k ∧ S (xseq k) (xseq k) ξ < ε

/-- Definitional unfolding of `IsClusterPoint`. -/
lemma isClusterPoint_def (S : X → X → X → ℝ) (xseq : ℕ → X) (ξ : X) :
    IsClusterPoint S xseq ξ =
      (∀ ε > 0, ∀ p : ℕ, ∃ k : ℕ, p < k ∧ S (xseq k) (xseq k) ξ < ε) := rfl

/-- Unfolding characterization of `IsClusterPoint`. -/
@[simp, grind =]
lemma isClusterPoint_iff {S : X → X → X → ℝ} {xseq : ℕ → X} {ξ : X} :
    IsClusterPoint S xseq ξ ↔
      ∀ ε > 0, ∀ p : ℕ, ∃ k : ℕ, p < k ∧ S (xseq k) (xseq k) ξ < ε := Iff.rfl

end Definitions

/-! ### Basic API -/

section BasicAPI

variable {X : Type*}

/-- In any $S$-metric space `(X, S)`, two-point symmetry `S x x y = S y y x` holds. -/
theorem smetric_symm_self {S : X → X → X → ℝ} (hS : SMetric.IsSMetric S) (x y : X) :
    S x x y = S y y x :=
  hS.symm_self x y

/-- Monotonicity of $r$-convergence in the degree of roughness: if `xseq` $r_1$-converges to `p`
and `r₁ ≤ r₂`, then `xseq` $r_2$-converges to `p`. -/
theorem RoughConvergesTo.mono {S : X → X → X → ℝ} {r₁ r₂ : ℝ} {xseq : ℕ → X} {p : X}
    (h : RoughConvergesTo S r₁ xseq p) (hr : r₁ ≤ r₂) : RoughConvergesTo S r₂ xseq p :=
  fun ε hε ↦ (h ε hε).imp fun _ hk n hn ↦ (hk n hn).trans_le (add_le_add hr le_rfl)

/-- Monotonicity of `IsRoughConvergent` in the degree of roughness. -/
theorem IsRoughConvergent.mono {S : X → X → X → ℝ} {r₁ r₂ : ℝ} {xseq : ℕ → X}
    (h : IsRoughConvergent S r₁ xseq) (hr : r₁ ≤ r₂) : IsRoughConvergent S r₂ xseq :=
  h.imp fun _ hp ↦ hp.mono hr

/-- Monotonicity of `roughLimitSet` in the degree of roughness. -/
theorem roughLimitSet_mono {S : X → X → X → ℝ} {r₁ r₂ : ℝ} {xseq : ℕ → X} (hr : r₁ ≤ r₂) :
    roughLimitSet S r₁ xseq ⊆ roughLimitSet S r₂ xseq :=
  fun _ hp ↦ (mem_roughLimitSet_iff.mp hp).mono hr

/-- In an $S$-metric space, any degree of roughness `r` for which a sequence `xseq`
$r$-converges to `p` satisfies `0 ≤ r`. -/
theorem RoughConvergesTo.nonneg {S : X → X → X → ℝ} {r : ℝ} {xseq : ℕ → X} {p : X}
    (h : RoughConvergesTo S r xseq p) (hS : SMetric.IsSMetric S) : 0 ≤ r := by
  by_contra! hr
  obtain ⟨k, hk⟩ := h (-r) (neg_pos.mpr hr)
  have hlt := hk k le_rfl
  have hnonneg := hS.nonneg (xseq k) (xseq k) p
  linarith

/-- In an $S$-metric space, any degree of roughness `r` for which a sequence is $r$-convergent
satisfies `0 ≤ r`. -/
theorem IsRoughConvergent.nonneg {S : X → X → X → ℝ} {r : ℝ} {xseq : ℕ → X}
    (h : IsRoughConvergent S r xseq) (hS : SMetric.IsSMetric S) : 0 ≤ r :=
  let ⟨_, hp⟩ := h
  hp.nonneg hS

/-- In an $S$-metric space, every constant sequence is $r$-convergent to its value for any
`0 ≤ r`. -/
theorem roughConvergesTo_const {S : X → X → X → ℝ} (hS : SMetric.IsSMetric S) {r : ℝ}
    (hr : 0 ≤ r) (c : X) : RoughConvergesTo S r (fun _ ↦ c) c :=
  fun _ hε ↦ ⟨0, fun _ _ ↦ by rw [hS.self c]; exact add_pos_of_nonneg_of_pos hr hε⟩

/-- Reindexing an $r$-convergent sequence along any map `φ : ℕ → ℕ` tending to `atTop` preserves
$r$-convergence to the same limit `p`. -/
theorem RoughConvergesTo.comp_tendsto {S : X → X → X → ℝ} {r : ℝ} {xseq : ℕ → X} {p : X}
    (h : RoughConvergesTo S r xseq p) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    RoughConvergesTo S r (xseq ∘ φ) p := by
  intro ε hε
  obtain ⟨k, hk⟩ := h ε hε
  obtain ⟨m, hm⟩ := tendsto_atTop_atTop.mp hφ k
  exact ⟨m, fun n hn ↦ hk (φ n) (hm n hn)⟩

/-- Shifting a sequence by `k` steps preserves $r$-convergence to `p`. -/
theorem RoughConvergesTo.shift {S : X → X → X → ℝ} {r : ℝ} {xseq : ℕ → X} {p : X}
    (h : RoughConvergesTo S r xseq p) (k : ℕ) :
    RoughConvergesTo S r (fun n ↦ xseq (n + k)) p :=
  h.comp_tendsto (tendsto_add_atTop_nat k)

/-- Every strictly monotone subsequence of an $r$-convergent sequence $r$-converges to the same
limit `p`. -/
theorem RoughConvergesTo.subseq {S : X → X → X → ℝ} {r : ℝ} {xseq : ℕ → X} {p : X}
    (h : RoughConvergesTo S r xseq p) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    RoughConvergesTo S r (xseq ∘ φ) p :=
  h.comp_tendsto hφ.tendsto_atTop

end BasicAPI

/-! ### Normed Rough Convergence Bridges -/

section NormedBridge

/-- On any seminormed additive commutative group `E`, $r$-convergence with respect to the
metric-max $S$-metric `SMetric.fromMetricMax dist` coincides with Phu's normed rough-convergence
condition `∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, ‖u n - x‖ < r + ε` for every `r : ℝ`. -/
theorem roughConvergesTo_fromMetricMax_iff_norm {E : Type*} [SeminormedAddCommGroup E]
    {r : ℝ} {u : ℕ → E} {x : E} :
    RoughConvergesTo (SMetric.fromMetricMax (dist : E → E → ℝ)) r u x ↔
      ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ n ≥ k, ‖u n - x‖ < r + ε := by
  rw [roughConvergesTo_iff]
  simp only [SMetric.fromMetricMax_self_eq, dist_eq_norm, gt_iff_lt]

/-- On any seminormed additive commutative group `E`, $(2 r)$-convergence with respect to the
metric-sum $S$-metric `SMetric.fromMetricSum dist` coincides with Phu's normed rough-convergence
condition `∀ ε > 0, ∃ k : ℕ, ∀ n ≥ k, ‖u n - x‖ < r + ε` for every `r : ℝ`. -/
theorem roughConvergesTo_two_mul_fromMetricSum_iff_norm {E : Type*}
    [SeminormedAddCommGroup E] {r : ℝ} {u : ℕ → E} {x : E} :
    RoughConvergesTo (SMetric.fromMetricSum (dist : E → E → ℝ)) (2 * r) u x ↔
      ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ n ≥ k, ‖u n - x‖ < r + ε := by
  rw [roughConvergesTo_iff]
  simp only [SMetric.fromMetricSum_self_eq, dist_eq_norm, gt_iff_lt]
  constructor
  · intro h ε hε
    obtain ⟨k, hk⟩ := h (2 * ε) (by linarith)
    exact ⟨k, fun n hn ↦ by linarith [hk n hn]⟩
  · intro h ε hε
    obtain ⟨k, hk⟩ := h (ε / 2) (half_pos hε)
    exact ⟨k, fun n hn ↦ by linarith [hk n hn]⟩

end NormedBridge

/-! ### Real-Line Metric-Sum $S$-Metric -/

section RealLineMetric

/-- The metric-sum $S$-metric on `ℝ`, given by `(x, y, z) ↦ |x - z| + |y - z|`. -/
@[expose] def realS : ℝ → ℝ → ℝ → ℝ := SMetric.fromMetricSum (dist : ℝ → ℝ → ℝ)

/-- Definitional unfolding of `realS`. -/
lemma realS_def : realS = SMetric.fromMetricSum (dist : ℝ → ℝ → ℝ) := rfl

/-- Pointwise evaluation of `realS`: `realS x y z = |x - z| + |y - z|`. -/
@[simp, grind =]
lemma realS_apply (x y z : ℝ) : realS x y z = |x - z| + |y - z| := by
  rw [realS_def, SMetric.fromMetricSum_apply, Real.dist_eq, Real.dist_eq]

/-- Two-point evaluation of `realS`: `realS x x y = 2 * |x - y|`. -/
lemma realS_self_eq (x y : ℝ) : realS x x y = 2 * |x - y| := by
  rw [realS_apply, two_mul]

/-- `realS` is an $S$-metric on `ℝ`. -/
theorem isSMetric_realS : SMetric.IsSMetric realS := by
  rw [realS_def]
  exact SMetric.isSMetric_fromMetricSum

/-- Bridge between `(2 * r)`-convergence for `realS` and real absolute-value $r$-convergence. -/
theorem roughConvergesTo_realS_iff_abs {r : ℝ} {xseq : ℕ → ℝ} {p : ℝ} :
    RoughConvergesTo realS (2 * r) xseq p ↔
      ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ n ≥ k, |xseq n - p| < r + ε := by
  rw [roughConvergesTo_iff]
  simp only [realS_self_eq]
  constructor
  · intro h ε hε
    obtain ⟨k, hk⟩ := h (2 * ε) (by linarith)
    exact ⟨k, fun n hn ↦ by linarith [hk n hn]⟩
  · intro h ε hε
    obtain ⟨k, hk⟩ := h (ε / 2) (half_pos hε)
    exact ⟨k, fun n hn ↦ by linarith [hk n hn]⟩

end RealLineMetric

end Papers.arxiv_2204_04696
