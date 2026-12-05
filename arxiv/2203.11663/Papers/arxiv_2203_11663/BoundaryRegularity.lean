module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Aram Karakhanyan, Enrico
   Valdinoci, "Classification of global solutions of a free boundary problem in the plane",
   arXiv:2203.11663, https://arxiv.org/abs/2203.11663, DOI: https://doi.org/10.4171/ifb/494.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2203_11663.SpecialFunctions

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Topology.MetricSpace.Holder

/-!
# Boundary Hölder Regularity of the Special Profile `Υ`

This module formalizes the boundary regularity and sharpness analysis of the inverse special
function `Υ` from Section 6 (Proposition 6.1) of Serena Dipierro, Aram Karakhanyan, and Enrico
Valdinoci, *Classification of global solutions of a free boundary problem in the plane*
(`arXiv:2203.11663`), together with canonical `C^{k,α}` and fractional `C^ξ` Hölder regularity
predicates on domains and their pullback along smooth curves.

## Main declarations

In `namespace Papers.arxiv_2203_11663`:
* `IsCkHolderOn`, `IsCkHolderOn1D`, `IsFracContDiffOn`, `isCkHolderOn1D_iff_isCkHolderOn`,
  `IsCkHolderOn.comp_contDiffOn`, `IsCkHolderOn.comp_contDiffOn_of_mapsTo_interior`,
  `IsFracContDiffOn.exists_isCkHolderOn1D_comp`,
  `IsFracContDiffOn.exists_isCkHolderOn1D_comp_of_mapsTo_interior`,
  `IsFracContDiffOn.exists_isCkHolderOn1D_of_lt`: canonical `C^{k,α}` and `C^ξ` regularity
  predicates and smooth-curve pullback lemmas.
* `contDiffOn_one_upsilon_of_lt_one`, `hasDerivWithinAt_upsilon_zero_of_lt_one`,
  `hasDerivWithinAt_upsilon_two_tStar_of_lt_one`, `tendsto_upsilon_div_t_of_lt_one`,
  `tendsto_deriv_upsilon_sub_one_div_rpow_of_lt_one`: `C^1` boundary behavior for `a ∈ (0, 1)`.
* `contDiffOn_two_upsilon_of_lt_half`, `iteratedDerivWithin_two_upsilon_zero`,
  `tendsto_deriv_deriv_upsilon_div_rpow_of_lt_half`, `isCkHolderOn_upsilon_of_lt_half`,
  `not_isCkHolderOn_upsilon_of_lt_half`, `not_isFracContDiffOn_upsilon_of_lt_half`: sharp
  `C^{2, 1 - 2a}` regularity for `a ∈ (0, 1 / 2)`.
* `isCkHolderOn_upsilon_of_half_lt_lt_one`, `not_isCkHolderOn_upsilon_of_half_lt_lt_one`,
  `not_isFracContDiffOn_upsilon_of_half_lt_lt_one`: sharp `C^{1, 2(1 - a)}` regularity for
  `a ∈ (1 / 2, 1)`.
* `tendsto_upsilon_div_rpow_of_one_lt`, `isCkHolderOn_upsilon_of_one_lt`,
  `not_isCkHolderOn_upsilon_of_one_lt`, `not_isFracContDiffOn_upsilon_of_one_lt`: sharp
  `C^{1/a}` regularity for `a > 1` and `m > 0`.

## Source correspondence

* Section 1 ( footnote) and Section 6, Proposition 6.1.
  (The cases `m = 0` and `a = 1 / 2` are formalized in `SpecialFunctions.lean`.)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_11663

open Filter MeasureTheory Set Metric
open scoped NNReal ENNReal Topology ContDiff

/-! ### Canonical `C^{k,α}` and `C^ξ` Hölder Regularity Predicates -/

/-- A map `f : E → F` belongs to `C^{k, α}(s)` when `f` is `C^k` on `s` and its `k`-th
iterated Fréchet derivative within `s` is `α`-Hölder continuous on `s`. -/
def IsCkHolderOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (α : ℝ≥0) (f : E → F) (s : Set E) : Prop :=
  ContDiffOn ℝ k f s ∧ ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDerivWithin ℝ k f s) s

/-- Definitional equality for `IsCkHolderOn`. -/
theorem isCkHolderOn_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (α : ℝ≥0) (f : E → F) (s : Set E) :
    IsCkHolderOn k α f s =
      (ContDiffOn ℝ k f s ∧ ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDerivWithin ℝ k f s) s) := by
  rfl

/-- Characterization of `IsCkHolderOn`. -/
@[simp] theorem isCkHolderOn_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {α : ℝ≥0} {f : E → F} {s : Set E} :
    IsCkHolderOn k α f s ↔
      ContDiffOn ℝ k f s ∧ ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDerivWithin ℝ k f s) s := by
  rfl

/-- One-dimensional `C^{k, α}(s)` regularity using scalar `iteratedDerivWithin k f s`. -/
def IsCkHolderOn1D (k : ℕ) (α : ℝ≥0) (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ContDiffOn ℝ k f s ∧ ∃ C : ℝ≥0, HolderOnWith C α (iteratedDerivWithin k f s) s

/-- Definitional equality for `IsCkHolderOn1D`. -/
theorem isCkHolderOn1D_def (k : ℕ) (α : ℝ≥0) (f : ℝ → ℝ) (s : Set ℝ) :
    IsCkHolderOn1D k α f s =
      (ContDiffOn ℝ k f s ∧ ∃ C : ℝ≥0, HolderOnWith C α (iteratedDerivWithin k f s) s) := by
  rfl

/-- Characterization of `IsCkHolderOn1D`. -/
@[simp] theorem isCkHolderOn1D_iff {k : ℕ} {α : ℝ≥0} {f : ℝ → ℝ} {s : Set ℝ} :
    IsCkHolderOn1D k α f s ↔
      ContDiffOn ℝ k f s ∧ ∃ C : ℝ≥0, HolderOnWith C α (iteratedDerivWithin k f s) s := by
  rfl

/-- Equivalence between `IsCkHolderOn1D` and `IsCkHolderOn` for scalar 1D functions. -/
theorem isCkHolderOn1D_iff_isCkHolderOn {k : ℕ} {α : ℝ≥0} {f : ℝ → ℝ} {s : Set ℝ} :
    IsCkHolderOn1D k α f s ↔ IsCkHolderOn k α f s := by
  simp only [isCkHolderOn1D_iff, isCkHolderOn_iff, and_congr_right_iff]
  refine fun _ ↦ ⟨fun ⟨C, hC⟩ ↦ ⟨C, ?_⟩, fun ⟨C, hC⟩ ↦ ⟨C, ?_⟩⟩
  · rw [iteratedFDerivWithin_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).isometry.comp_holderOnWith hC
  · rw [iteratedDerivWithin_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.isometry.comp_holderOnWith hC

/-- Fractional `C^ξ(s)` regularity: `ContDiffOn ℝ n f s` if `ξ = n ∈ ℕ`, and
`C^{⌊ξ⌋, ξ - ⌊ξ⌋}(s)` otherwise (with `0 ≤ ξ`). -/
def IsFracContDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ξ : ℝ) (f : E → F) (s : Set E) : Prop :=
  0 ≤ ξ ∧ (∀ n : ℕ, (n : ℝ) = ξ → ContDiffOn ℝ n f s) ∧
    ((¬ ∃ n : ℕ, (n : ℝ) = ξ) →
      IsCkHolderOn (Nat.floor ξ) (Real.toNNReal (ξ - Nat.floor ξ)) f s)

/-- Definitional equality for `IsFracContDiffOn`. -/
theorem isFracContDiffOn_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ξ : ℝ) (f : E → F) (s : Set E) :
    IsFracContDiffOn ξ f s =
      (0 ≤ ξ ∧ (∀ n : ℕ, (n : ℝ) = ξ → ContDiffOn ℝ n f s) ∧
        ((¬ ∃ n : ℕ, (n : ℝ) = ξ) →
          IsCkHolderOn (Nat.floor ξ) (Real.toNNReal (ξ - Nat.floor ξ)) f s)) := by
  rfl

/-- Characterization of `IsFracContDiffOn`. -/
@[simp] theorem isFracContDiffOn_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ξ : ℝ} {f : E → F} {s : Set E} :
    IsFracContDiffOn ξ f s ↔
      0 ≤ ξ ∧ (∀ n : ℕ, (n : ℝ) = ξ → ContDiffOn ℝ n f s) ∧
        ((¬ ∃ n : ℕ, (n : ℝ) = ξ) →
          IsCkHolderOn (Nat.floor ξ) (Real.toNNReal (ξ - Nat.floor ξ)) f s) := by
  rfl

/-- Characterization of `IsFracContDiffOn` at natural exponents. -/
theorem isFracContDiffOn_natCast {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {f : E → F} {s : Set E} :
    IsFracContDiffOn (n : ℝ) f s ↔ ContDiffOn ℝ n f s := by
  rw [isFracContDiffOn_iff]
  exact ⟨fun h ↦ h.2.1 n rfl, fun h ↦ ⟨Nat.cast_nonneg n,
    fun m hm ↦ (Nat.cast_injective hm) ▸ h, fun hnot ↦ absurd ⟨n, rfl⟩ hnot⟩⟩

/-- Characterization of `IsFracContDiffOn` at non-integer nonnegative exponents. -/
theorem isFracContDiffOn_of_not_nat {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hnot : ¬ ∃ n : ℕ, (n : ℝ) = ξ) {f : E → F} {s : Set E} :
    IsFracContDiffOn ξ f s ↔
      IsCkHolderOn (Nat.floor ξ) (Real.toNNReal (ξ - Nat.floor ξ)) f s := by
  rw [isFracContDiffOn_iff]
  exact ⟨fun h ↦ h.2.2 hnot, fun h ↦ ⟨hξ, fun n hn ↦ absurd ⟨n, hn⟩ hnot, fun _ ↦ h⟩⟩

/-! #### Pullback and Hierarchy Helpers for `IsCkHolderOn` and `IsFracContDiffOn` -/

private lemma lipschitzOnWith_Icc_of_contDiffOn_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a b : ℝ} (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    ∃ L : ℝ≥0, LipschitzOnWith L f (Icc a b) := by
  rcases lt_or_ge a b with hab | hba
  · obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
      (hf.continuousOn_fderivWithin (uniqueDiffOn_Icc hab) le_rfl).norm
    refine ⟨M.toNNReal, (convex_Icc a b).lipschitzOnWith_of_nnNorm_fderivWithin_le
      (hf.differentiableOn one_ne_zero) fun t ht ↦ ?_⟩
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hM (mem_image_of_mem _ ht)).trans (Real.le_coe_toNNReal M)
  · refine ⟨0, fun x hx y hy ↦ ?_⟩
    have hsub : (Icc a b).Subsingleton := fun u hu v hv ↦ by linarith [hu.1, hu.2, hv.1, hv.2]
    rw [hsub hx hy, edist_self]; exact zero_le

private lemma edist_le_Icc {a b : ℝ} :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, edist x y ≤ ((b - a).toNNReal : ℝ≥0∞) := by
  intro x hx y hy
  rw [edist_dist, Real.dist_eq]
  have hle : |x - y| ≤ b - a :=
    abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩
  calc ENNReal.ofReal |x - y| ≤ ENNReal.ofReal (b - a) := ENNReal.ofReal_le_ofReal hle
    _ = ((b - a).toNNReal : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by linarith [hx.1, hx.2])]

private lemma holderOnWith_Icc_of_contDiffOn_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {a b : ℝ} {α : ℝ≥0} (hα : α ≤ 1)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    ∃ C : ℝ≥0, HolderOnWith C α f (Icc a b) :=
  let ⟨_, hL⟩ := lipschitzOnWith_Icc_of_contDiffOn_one hf
  ⟨_, hL.holderOnWith.of_le edist_le_Icc hα⟩

private lemma holderOnWith_Icc_iteratedFDeriv_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {a b : ℝ} {i : ℕ} {α : ℝ≥0} (hα : α ≤ 1)
    (hg : ContDiffOn ℝ (i + 1 : ℕ) g (Icc a b)) :
    ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDerivWithin ℝ i g (Icc a b)) (Icc a b) := by
  rcases lt_or_ge a b with hab | hba
  · have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
    have h1 : ContDiffOn ℝ 1 (iteratedFDerivWithin ℝ i g (Icc a b)) (Icc a b) := by
      rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_fderivWithin hu]
      refine ⟨hg.differentiableOn_iteratedFDerivWithin
        (by exact_mod_cast Nat.lt_succ_self i) hu, by simp, ?_⟩
      rw [fderivWithin_iteratedFDerivWithin, contDiffOn_zero]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) ↦ ℝ) E).continuous
        |>.comp_continuousOn (hg.continuousOn_iteratedFDerivWithin le_rfl hu)
    exact holderOnWith_Icc_of_contDiffOn_one hα h1
  · refine ⟨0, Set.Subsingleton.holderOnWith (fun u hu v hv ↦ ?_) 0 α _⟩
    linarith [hu.1, hu.2, hv.1, hv.2]

/-- Monotonicity of `IsCkHolderOn` in the Hölder exponent on bounded sets. -/
theorem IsCkHolderOn.of_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {α β : ℝ≥0} {f : E → F} {s : Set E}
    (hbd : Bornology.IsBounded s) (hβα : β ≤ α) (hf : IsCkHolderOn k α f s) :
    IsCkHolderOn k β f s := by
  rcases hf with ⟨hcd, C, hC⟩
  obtain ⟨D, hD⟩ := Metric.isBounded_iff_nndist.1 hbd
  exact ⟨hcd, C * D ^ ((α : ℝ) - β), hC.of_le (D := D) (fun x hx y hy ↦ by
    rw [edist_nndist, ENNReal.coe_le_coe]; exact hD hx hy) hβα⟩

/-- In 1D on a closed interval `[a, b]`, `C^{k + 1}` implies `C^{k, α}` for every `α ≤ 1`. -/
theorem IsCkHolderOn1D.of_contDiffOn_succ_Icc {f : ℝ → ℝ} {a b : ℝ} {k : ℕ} {α : ℝ≥0}
    (hα : α ≤ 1) (hf : ContDiffOn ℝ (k + 1 : ℕ) f (Icc a b)) :
    IsCkHolderOn1D k α f (Icc a b) :=
  isCkHolderOn1D_iff_isCkHolderOn.mpr
    ⟨hf.of_le (by exact_mod_cast Nat.le_succ k),
      holderOnWith_Icc_iteratedFDeriv_of_contDiffOn hα hf⟩

private lemma holderOnWith_taylorComp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {α : ℝ≥0} {u : Set ℝ}
    {p : ℝ → FormalMultilinearSeries ℝ E F} {q : ℝ → FormalMultilinearSeries ℝ ℝ E}
    (hp_bdd : ∀ i ≤ k, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ u, ‖p t i‖ ≤ M)
    (hp_hold : ∀ i ≤ k, ∃ C : ℝ≥0, HolderOnWith C α (fun t ↦ p t i) u)
    (hq_bdd : ∀ i ≤ k, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ u, ‖q t i‖ ≤ M)
    (hq_hold : ∀ i ≤ k, ∃ C : ℝ≥0, HolderOnWith C α (fun t ↦ q t i) u) :
    ∃ C : ℝ≥0, HolderOnWith C α (fun t ↦ (p t).taylorComp (q t) k) u := by
  have hterm : ∀ c : OrderedFinpartition k, ∃ Cc : ℝ≥0, HolderOnWith Cc α
      (fun t ↦ c.compAlongOrderedFinpartition (p t c.length) (fun m ↦ q t (c.partSize m))) u := by
    intro c
    obtain ⟨Mp, _, hMp⟩ := hp_bdd c.length c.length_le
    obtain ⟨Cp, hCp⟩ := hp_hold c.length c.length_le
    choose Mq hMq0 hMq using fun m ↦ hq_bdd (c.partSize m) (c.partSize_le m)
    choose Cq hCq using fun m ↦ hq_hold (c.partSize m) (c.partSize_le m)
    let Msum : ℝ := ∑ m : Fin c.length, Mq m
    have hMsum0 : 0 ≤ Msum := Finset.sum_nonneg fun m _ ↦ hMq0 m
    let Csum : ℝ≥0 := ∑ m : Fin c.length, Cq m
    have hq_norm : ∀ t ∈ u, ‖fun m ↦ q t (c.partSize m)‖ ≤ Msum := fun t ht ↦
      (pi_norm_le_iff_of_nonneg hMsum0).2 fun m ↦
        (hMq m t ht).trans (Finset.single_le_sum (fun j _ ↦ hMq0 j) (Finset.mem_univ m))
    let K : ℝ≥0 := Mp.toNNReal * (c.length : ℝ≥0) * Msum.toNNReal ^ (c.length - 1) * Csum +
      Cp * Msum.toNNReal ^ c.length
    refine ⟨K, HolderOnWith.of_dist_le fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖p t₁ c.length‖ ≤ Mp.toNNReal := (hMp t₁ ht₁).trans (Real.le_coe_toNNReal Mp)
    have h2 : max ‖fun m ↦ q t₁ (c.partSize m)‖ ‖fun m ↦ q t₂ (c.partSize m)‖ ≤ Msum.toNNReal :=
      (max_le (hq_norm t₁ ht₁) (hq_norm t₂ ht₂)).trans (Real.le_coe_toNNReal Msum)
    have h3 : ‖(fun m ↦ q t₁ (c.partSize m)) - (fun m ↦ q t₂ (c.partSize m))‖ ≤
        (Csum : ℝ) * dist t₁ t₂ ^ (α : ℝ) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun m ↦ ?_
      calc ‖q t₁ (c.partSize m) - q t₂ (c.partSize m)‖
          = dist (q t₁ (c.partSize m)) (q t₂ (c.partSize m)) := (dist_eq_norm _ _).symm
        _ ≤ (Cq m : ℝ) * dist t₁ t₂ ^ (α : ℝ) := (hCq m).dist_le ht₁ ht₂
        _ ≤ (Csum : ℝ) * dist t₁ t₂ ^ (α : ℝ) := by
            gcongr; exact_mod_cast Finset.single_le_sum (fun j _ ↦ zero_le) (Finset.mem_univ m)
    have h4 : ‖p t₁ c.length - p t₂ c.length‖ ≤ (Cp : ℝ) * dist t₁ t₂ ^ (α : ℝ) := by
      rw [← dist_eq_norm]; exact hCp.dist_le ht₁ ht₂
    have h5 : ∏ m : Fin c.length, ‖q t₂ (c.partSize m)‖ ≤ (Msum.toNNReal : ℝ) ^ c.length := by
      have hnn := Finset.prod_le_pow_card (Finset.univ : Finset (Fin c.length))
        (fun m ↦ ‖q t₂ (c.partSize m)‖₊) Msum.toNNReal fun m _ ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm]
          exact ((hMq m t₂ ht₂).trans (Finset.single_le_sum (fun j _ ↦ hMq0 j)
            (Finset.mem_univ m))).trans (Real.le_coe_toNNReal Msum)
      simpa using NNReal.coe_le_coe.mpr hnn
    refine (c.norm_compAlongOrderedFinpartition_sub_compAlongOrderedFinpartition_le _ _ _ _).trans
      ?_
    calc ‖p t₁ c.length‖ * ↑c.length *
          max ‖fun m ↦ q t₁ (c.partSize m)‖ ‖fun m ↦ q t₂ (c.partSize m)‖ ^ (c.length - 1) *
          ‖(fun m ↦ q t₁ (c.partSize m)) - (fun m ↦ q t₂ (c.partSize m))‖ +
          ‖p t₁ c.length - p t₂ c.length‖ * ∏ m : Fin c.length, ‖q t₂ (c.partSize m)‖
        ≤ (Mp.toNNReal : ℝ) * ↑c.length * (Msum.toNNReal : ℝ) ^ (c.length - 1) *
            ((Csum : ℝ) * dist t₁ t₂ ^ (α : ℝ)) +
          ((Cp : ℝ) * dist t₁ t₂ ^ (α : ℝ)) * (Msum.toNNReal : ℝ) ^ c.length := by gcongr
      _ = (K : ℝ) * dist t₁ t₂ ^ (α : ℝ) := by
          simp only [K, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow]; ring
  classical
  have hsum : ∃ C : ℝ≥0, HolderOnWith C α (∑ c : OrderedFinpartition k, fun t ↦
      c.compAlongOrderedFinpartition (p t c.length) (fun m ↦ q t (c.partSize m))) u :=
    Finset.sum_induction _ (fun g ↦ ∃ C : ℝ≥0, HolderOnWith C α g u)
      (fun _ _ ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ↦ ⟨C₁ + C₂, h₁.add h₂⟩) ⟨0, fun _ _ _ _ ↦ by simp⟩
      fun c _ ↦ hterm c
  obtain ⟨C, hC⟩ := hsum
  exact ⟨C, fun t₁ ht₁ t₂ ht₂ ↦ by
    simpa [FormalMultilinearSeries.taylorComp,
      FormalMultilinearSeries.compAlongOrderedFinpartition] using hC t₁ ht₁ t₂ ht₂⟩

private lemma gamma_ftaylor_bdd_hold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {α : ℝ≥0} (hα : α ≤ 1) {γ : ℝ → E} {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ (k + 1 : ℕ) γ (Icc a b)) :
    (∀ i ≤ k, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ‖ftaylorSeriesWithin ℝ γ (Icc a b) t i‖ ≤ M) ∧
    (∀ i ≤ k, ∃ C : ℝ≥0,
      HolderOnWith C α (fun t ↦ ftaylorSeriesWithin ℝ γ (Icc a b) t i) (Icc a b)) := by
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hcont : ContinuousOn (fun t ↦ ‖iteratedFDerivWithin ℝ i γ (Icc a b) t‖) (Icc a b) :=
      (hγ.continuousOn_iteratedFDerivWithin (by exact_mod_cast hi.trans (Nat.le_succ k)) hu).norm
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont
    exact ⟨max M 0, le_max_right _ _, fun t ht ↦
      (hM (mem_image_of_mem _ ht)).trans (le_max_left _ _)⟩
  · exact holderOnWith_Icc_iteratedFDeriv_of_contDiffOn hα
      (hγ.of_le (by exact_mod_cast Nat.succ_le_succ hi))

private lemma holderOnWith_Icc_comp_of_hasFDerivWithin {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
    {g' : E → E →L[ℝ] F} {γ : ℝ → E} {s : Set E} {a b : ℝ} {α : ℝ≥0} (hα : α ≤ 1)
    (hg : ∀ x ∈ s, HasFDerivWithinAt g (g' x) s x) (hg' : ContinuousOn g' s)
    (hγ : ContDiffOn ℝ 1 γ (Icc a b)) (hmap : MapsTo γ (Icc a b) s) :
    ∃ C : ℝ≥0, HolderOnWith C α (fun t ↦ g (γ t)) (Icc a b) := by
  rcases lt_or_ge a b with hab | hba
  · have hfd_cont : ContinuousOn
        (fun t ↦ (g' (γ t)).comp (fderivWithin ℝ γ (Icc a b) t)) (Icc a b) :=
      (hg'.comp hγ.continuousOn hmap).clm_comp
        (hγ.continuousOn_fderivWithin (uniqueDiffOn_Icc hab) le_rfl)
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hfd_cont.norm
    have hlip : LipschitzOnWith M.toNNReal (g ∘ γ) (Icc a b) := by
      refine (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (fun t ht ↦ (hg _ (hmap ht)).comp t
          (hγ.differentiableOn one_ne_zero t ht).hasFDerivWithinAt hmap) fun t ht ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact (hM (mem_image_of_mem _ ht)).trans (Real.le_coe_toNNReal M)
    exact ⟨_, hlip.holderOnWith.of_le edist_le_Icc hα⟩
  · refine ⟨0, Set.Subsingleton.holderOnWith (fun u hu v hv ↦ ?_) 0 α _⟩
    linarith [hu.1, hu.2, hv.1, hv.2]

/-- Pullback of `IsCkHolderOn k α f s` along a `C^{k+1}` curve `γ : [a, b] → s` when `s` has
unique derivatives (`UniqueDiffOn ℝ s`). -/
theorem IsCkHolderOn.comp_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {α : ℝ≥0} (hα : α ≤ 1)
    {f : E → F} {s : Set E} (hs : UniqueDiffOn ℝ s) (hf : IsCkHolderOn k α f s)
    {γ : ℝ → E} {a b : ℝ} (hγ : ContDiffOn ℝ (k + 1 : ℕ) γ (Icc a b))
    (hmap : MapsTo γ (Icc a b) s) :
    IsCkHolderOn k α (f ∘ γ) (Icc a b) := by
  have hγk : ContDiffOn ℝ k γ (Icc a b) := hγ.of_le (by exact_mod_cast Nat.le_succ k)
  refine ⟨hf.1.comp hγk hmap, ?_⟩
  rcases lt_or_ge a b with hab | hba
  · have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
    have hγ1 : ContDiffOn ℝ 1 γ (Icc a b) :=
      hγ.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    obtain ⟨Lγ, hLγ⟩ := lipschitzOnWith_Icc_of_contDiffOn_one hγ1
    have hp_bdd : ∀ i ≤ k, ∃ M : ℝ, 0 ≤ M ∧
        ∀ t ∈ Icc a b, ‖ftaylorSeriesWithin ℝ f s (γ t) i‖ ≤ M := fun i hi ↦ by
      obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
        (((hf.1.continuousOn_iteratedFDerivWithin (by exact_mod_cast hi) hs).comp
          hγ.continuousOn hmap).norm)
      exact ⟨max M 0, le_max_right _ _, fun t ht ↦
        (hM (mem_image_of_mem _ ht)).trans (le_max_left _ _)⟩
    have hp_hold : ∀ i ≤ k, ∃ C : ℝ≥0,
        HolderOnWith C α (fun t ↦ ftaylorSeriesWithin ℝ f s (γ t) i) (Icc a b) := by
      intro i hi
      rcases eq_or_lt_of_le hi with rfl | hik
      · obtain ⟨Cf, hCf⟩ := hf.2
        exact ⟨Cf * Lγ ^ (α : ℝ), by
          simpa [ftaylorSeriesWithin, Function.comp_def] using hCf.comp hLγ.holderOnWith hmap⟩
      · have hfd_cont : ContinuousOn (fderivWithin ℝ (iteratedFDerivWithin ℝ i f s) s) s := by
          rw [fderivWithin_iteratedFDerivWithin]
          exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) ↦ E) F).continuous
            |>.comp_continuousOn
            (hf.1.continuousOn_iteratedFDerivWithin (by exact_mod_cast Nat.succ_le_of_lt hik) hs)
        exact holderOnWith_Icc_comp_of_hasFDerivWithin hα
          (fun x hx ↦ (hf.1.differentiableOn_iteratedFDerivWithin
            (by exact_mod_cast hik) hs x hx).hasFDerivWithinAt)
          hfd_cont hγ1 hmap
    obtain ⟨hq_bdd, hq_hold⟩ := gamma_ftaylor_bdd_hold hα hab hγ
    obtain ⟨C, hC⟩ := holderOnWith_taylorComp hp_bdd hp_hold hq_bdd hq_hold
    refine ⟨C, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    rw [iteratedFDerivWithin_comp (hf.1 (γ t₁) (hmap ht₁)) (hγk t₁ ht₁) hs hu ht₁ hmap le_rfl,
      iteratedFDerivWithin_comp (hf.1 (γ t₂) (hmap ht₂)) (hγk t₂ ht₂) hs hu ht₂ hmap le_rfl]
    exact hC t₁ ht₁ t₂ ht₂
  · refine ⟨0, Set.Subsingleton.holderOnWith (fun u hu v hv ↦ ?_) 0 α _⟩
    linarith [hu.1, hu.2, hv.1, hv.2]

private lemma holderOnWith_Icc_of_local_Ioo {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b : ℝ} {α : ℝ≥0} (hab : a < b)
    (hcont : ContinuousOn g (Icc a b))
    (hloc : ∀ t₀ ∈ Icc a b, ∃ r > 0, ∃ C : ℝ≥0, HolderOnWith C α g (Ioo a b ∩ ball t₀ r)) :
    ∃ C : ℝ≥0, HolderOnWith C α g (Icc a b) := by
  choose! r hr0 C hC using hloc
  obtain ⟨tfin, htfin, hcov⟩ := isCompact_Icc.elim_nhds_subcover
    (fun t₀ ↦ ball t₀ (r t₀)) fun t₀ ht₀ ↦ ball_mem_nhds t₀ (hr0 t₀ ht₀)
  obtain ⟨δ, hδ0, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (c := fun z : tfin ↦ ball (z : ℝ) (r z)) (fun _ ↦ isOpen_ball) fun y hy ↦ by
      obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.1 (hcov hy); exact mem_iUnion.2 ⟨⟨z, hzt⟩, hyz⟩
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.bddAbove_image hcont.norm
  let D : ℝ≥0 := 2 * (max Mg 0).toNNReal
  let K : ℝ≥0 := ∑ z ∈ tfin, C z
  have hIoo : HolderOnWith (K + D * δ.toNNReal ^ (-(α : ℝ))) α g (Ioo a b) := by
    refine HolderOnWith.of_dist_lt_of_dist_le (Real.toNNReal_pos.mpr hδ0)
      (fun t₁ ht₁ t₂ ht₂ hlt ↦ ?_) (fun t₁ ht₁ t₂ ht₂ ↦ ?_)
    · rw [Real.coe_toNNReal _ hδ0.le] at hlt
      obtain ⟨⟨z, hzt⟩, hz⟩ := hδ t₁ (Ioo_subset_Icc_self ht₁)
      calc dist (g t₁) (g t₂)
          ≤ (C z : ℝ) * dist t₁ t₂ ^ (α : ℝ) := (hC z (htfin z hzt)).dist_le
            ⟨ht₁, hz (mem_ball_self hδ0)⟩ ⟨ht₂, hz (mem_ball.mpr (by rwa [dist_comm]))⟩
        _ ≤ (K : ℝ) * dist t₁ t₂ ^ (α : ℝ) := by
            gcongr; exact_mod_cast Finset.single_le_sum (fun j _ ↦ zero_le) hzt
    · rw [dist_eq_norm]
      have h1 := ((hMg (mem_image_of_mem _ (Ioo_subset_Icc_self ht₁))).trans
        (le_max_left Mg 0)).trans (Real.le_coe_toNNReal _)
      have h2 := ((hMg (mem_image_of_mem _ (Ioo_subset_Icc_self ht₂))).trans
        (le_max_left Mg 0)).trans (Real.le_coe_toNNReal _)
      calc ‖g t₁ - g t₂‖ ≤ ‖g t₁‖ + ‖g t₂‖ := norm_sub_le _ _
        _ ≤ (D : ℝ) := by push_cast [D]; linarith
  refine ⟨K + D * δ.toNNReal ^ (-(α : ℝ)), HolderOnWith.of_dist_le fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hcl : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
  have hne₁ : (𝓝[Ioo a b] t₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hcl.symm ▸ ht₁)
  have hne₂ : (𝓝[Ioo a b] t₂).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hcl.symm ▸ ht₂)
  have : (𝓝[Ioo a b] t₁ ×ˢ 𝓝[Ioo a b] t₂).NeBot := Filter.prod_neBot.mpr ⟨hne₁, hne₂⟩
  have hl : Tendsto (fun p : ℝ × ℝ ↦ dist (g p.1) (g p.2))
      (𝓝[Ioo a b] t₁ ×ˢ 𝓝[Ioo a b] t₂) (𝓝 (dist (g t₁) (g t₂))) :=
    (((hcont t₁ ht₁).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)).comp
      Filter.tendsto_fst).dist
      (((hcont t₂ ht₂).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)).comp Filter.tendsto_snd)
  have hr : Tendsto (fun p : ℝ × ℝ ↦ ((K + D * δ.toNNReal ^ (-(α : ℝ)) : ℝ≥0) : ℝ) *
      dist p.1 p.2 ^ (α : ℝ))
      (𝓝[Ioo a b] t₁ ×ˢ 𝓝[Ioo a b] t₂)
      (𝓝 (((K + D * δ.toNNReal ^ (-(α : ℝ)) : ℝ≥0) : ℝ) * dist t₁ t₂ ^ (α : ℝ))) :=
    (((Filter.tendsto_fst.mono_right nhdsWithin_le_nhds).dist
      (Filter.tendsto_snd.mono_right nhdsWithin_le_nhds)).rpow_const
      (Or.inr α.coe_nonneg)).const_mul _
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
  exact hIoo.dist_le hp.1 hp.2

/-- Pullback of `IsCkHolderOn k α f s` along a `C^{k+1}` curve `γ : [a, b] → s` mapping `(a, b)`
into `interior s` (without requiring `UniqueDiffOn ℝ s`). -/
theorem IsCkHolderOn.comp_contDiffOn_of_mapsTo_interior {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {α : ℝ≥0} (hα : α ≤ 1)
    {f : E → F} {s : Set E} (hf : IsCkHolderOn k α f s) {γ : ℝ → E} {a b : ℝ}
    (hγ : ContDiffOn ℝ (k + 1 : ℕ) γ (Icc a b)) (hmap : MapsTo γ (Icc a b) s)
    (hint : MapsTo γ (Ioo a b) (interior s)) :
    IsCkHolderOn k α (f ∘ γ) (Icc a b) := by
  have hγk : ContDiffOn ℝ k γ (Icc a b) := hγ.of_le (by exact_mod_cast Nat.le_succ k)
  have hcomp : ContDiffOn ℝ k (f ∘ γ) (Icc a b) := hf.1.comp hγk hmap
  refine ⟨hcomp, ?_⟩
  rcases lt_or_ge a b with hab | hba
  · have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
    have hu₀ : UniqueDiffOn ℝ (Ioo a b) := isOpen_Ioo.uniqueDiffOn
    have hs₀ : UniqueDiffOn ℝ (interior s) := isOpen_interior.uniqueDiffOn
    have hγ1 : ContDiffOn ℝ 1 γ (Icc a b) :=
      hγ.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    obtain ⟨Lγ, hLγ⟩ := lipschitzOnWith_Icc_of_contDiffOn_one hγ1
    obtain ⟨hq_bdd0, hq_hold0⟩ := gamma_ftaylor_bdd_hold hα hab hγ
    have hq_eq : ∀ i, ∀ t ∈ Ioo a b,
        ftaylorSeriesWithin ℝ γ (Ioo a b) t i = ftaylorSeriesWithin ℝ γ (Icc a b) t i :=
      fun i t ht ↦ by rw [ftaylorSeriesWithin, ftaylorSeriesWithin,
        ← inter_eq_right.mpr Ioo_subset_Icc_self, iteratedFDerivWithin_inter_open isOpen_Ioo ht]
    refine holderOnWith_Icc_of_local_Ioo hab (hcomp.continuousOn_iteratedFDerivWithin le_rfl hu)
      fun t₀ ht₀ ↦ ?_
    obtain ⟨U, hU_mem, p₀, hp₀⟩ := hf.1 (γ t₀) (hmap ht₀) k le_rfl
    rw [insert_eq_of_mem (hmap ht₀)] at hU_mem
    obtain ⟨V, hVo, hγV, hVsU⟩ := mem_nhdsWithin.mp hU_mem
    obtain ⟨ε, hε0, hεV⟩ := Metric.isOpen_iff.mp hVo (γ t₀) hγV
    obtain ⟨r, hr0, hrV⟩ := Metric.continuousWithinAt_iff.mp (hγ.continuousOn t₀ ht₀) ε hε0
    have hU_sub : ∀ t ∈ Icc a b ∩ ball t₀ r, γ t ∈ U := fun t ht ↦
      hVsU ⟨hεV (hrV ht.1 (mem_ball.mp ht.2)), hmap ht.1⟩
    have hpeq : ∀ i ≤ k, ∀ t ∈ Ioo a b ∩ ball t₀ r,
        iteratedFDerivWithin ℝ i f (interior s) (γ t) = p₀ (γ t) i := by
      intro i hi t ht
      have hγt_mem : γ t ∈ interior s ∩ V :=
        ⟨hint ht.1, hεV (hrV (Ioo_subset_Icc_self ht.1) (mem_ball.mp ht.2))⟩
      have hp_sub : HasFTaylorSeriesUpToOn k f p₀ (interior s ∩ V) :=
        hp₀.mono fun x hx ↦ hVsU ⟨hx.2, interior_subset hx.1⟩
      rw [← iteratedFDerivWithin_inter_open hVo hγt_mem.2]
      exact (hp_sub.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hi)
        (hs₀.inter hVo) hγt_mem).symm
    let a' := max a (t₀ - r / 2); let b' := min b (t₀ + r / 2)
    let w₀ := Ioo a b ∩ ball t₀ (r / 2)
    have ha'b' : Icc a' b' ⊆ Icc a b := fun t ht ↦
      ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩
    have hsub_ball : Icc a' b' ⊆ Icc a b ∩ ball t₀ r := fun t ht ↦ ⟨ha'b' ht, mem_ball.mpr
      (abs_sub_lt_iff.mpr ⟨by linarith [ht.2.trans (min_le_right b _)],
        by linarith [(le_max_right a _).trans ht.1]⟩)⟩
    have hw₀_sub : w₀ ⊆ Icc a' b' := fun t ht ↦ by
      have hmem := abs_sub_lt_iff.mp (mem_ball.mp ht.2)
      exact ⟨max_le ht.1.1.le (by linarith), le_min ht.1.2.le (by linarith)⟩
    have hw₀_ball : ∀ t ∈ w₀, t ∈ Ioo a b ∩ ball t₀ r := fun t ht ↦
      ⟨ht.1, mem_ball.mpr (lt_trans (mem_ball.mp ht.2) (by linarith))⟩
    have hp_bdd : ∀ i ≤ k, ∃ M : ℝ, 0 ≤ M ∧
        ∀ t ∈ w₀, ‖ftaylorSeriesWithin ℝ f (interior s) (γ t) i‖ ≤ M := fun i hi ↦ by
      obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (((hp₀.cont i (by exact_mod_cast hi)).comp
        (hγ.continuousOn.mono ha'b') fun t ht ↦ hU_sub t (hsub_ball ht)).norm)
      exact ⟨max M 0, le_max_right _ _, fun t ht ↦ by
        rw [ftaylorSeriesWithin, hpeq i hi t (hw₀_ball t ht)]
        exact (hM (mem_image_of_mem _ (hw₀_sub ht))).trans (le_max_left _ _)⟩
    have hp_hold : ∀ i ≤ k, ∃ C : ℝ≥0,
        HolderOnWith C α (fun t ↦ ftaylorSeriesWithin ℝ f (interior s) (γ t) i) w₀ := by
      intro i hi
      rcases eq_or_lt_of_le hi with rfl | hik
      · obtain ⟨Cf, hCf⟩ := hf.2
        refine ⟨Cf * Lγ ^ (α : ℝ), fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
        have he : ∀ t ∈ w₀, ftaylorSeriesWithin ℝ f (interior s) (γ t) i =
            iteratedFDerivWithin ℝ i f s (γ t) := fun t ht ↦ by
          rw [ftaylorSeriesWithin, ← inter_eq_right.mpr (interior_subset (s := s)),
            iteratedFDerivWithin_inter_open isOpen_interior (hint ht.1)]
        dsimp only; rw [he t₁ ht₁, he t₂ ht₂]
        simpa using (hCf.comp hLγ.holderOnWith hmap).edist_le
          (Ioo_subset_Icc_self ht₁.1) (Ioo_subset_Icc_self ht₂.1)
      · obtain ⟨C, hC⟩ := holderOnWith_Icc_comp_of_hasFDerivWithin hα
          (g := fun x ↦ p₀ x i) (g' := fun x ↦ (p₀ x (i + 1)).curryLeft)
          (fun x hx ↦ hp₀.fderivWithin i (by exact_mod_cast hik) x hx)
          ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) ↦ E) F).continuous
            |>.comp_continuousOn (hp₀.cont (i + 1) (by exact_mod_cast Nat.succ_le_of_lt hik)))
          (hγ1.mono ha'b') fun t ht ↦ hU_sub t (hsub_ball ht)
        refine ⟨C, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
        dsimp only; rw [ftaylorSeriesWithin, hpeq i hi t₁ (hw₀_ball t₁ ht₁),
          ftaylorSeriesWithin, hpeq i hi t₂ (hw₀_ball t₂ ht₂)]
        exact hC.edist_le (hw₀_sub ht₁) (hw₀_sub ht₂)
    have hq_bdd : ∀ i ≤ k, ∃ M : ℝ, 0 ≤ M ∧
        ∀ t ∈ w₀, ‖ftaylorSeriesWithin ℝ γ (Ioo a b) t i‖ ≤ M := fun i hi ↦
      let ⟨M, hM0, hM⟩ := hq_bdd0 i hi
      ⟨M, hM0, fun t ht ↦ (hq_eq i t ht.1).symm ▸ hM t (Ioo_subset_Icc_self ht.1)⟩
    have hq_hold : ∀ i ≤ k, ∃ C : ℝ≥0,
        HolderOnWith C α (fun t ↦ ftaylorSeriesWithin ℝ γ (Ioo a b) t i) w₀ := fun i hi ↦
      let ⟨C, hC⟩ := hq_hold0 i hi
      ⟨C, fun t₁ ht₁ t₂ ht₂ ↦ by
        dsimp only; rw [hq_eq i t₁ ht₁.1, hq_eq i t₂ ht₂.1]
        exact hC.edist_le (Ioo_subset_Icc_self ht₁.1) (Ioo_subset_Icc_self ht₂.1)⟩
    obtain ⟨C, hC⟩ := holderOnWith_taylorComp hp_bdd hp_hold hq_bdd hq_hold
    refine ⟨r / 2, half_pos hr0, C, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    have he : ∀ t ∈ w₀, iteratedFDerivWithin ℝ k (f ∘ γ) (Icc a b) t =
        (ftaylorSeriesWithin ℝ f (interior s) (γ t)).taylorComp
          (ftaylorSeriesWithin ℝ γ (Ioo a b) t) k := fun t ht ↦ by
      conv_lhs =>
        rw [← iteratedFDerivWithin_inter_open isOpen_Ioo ht.1,
          inter_eq_right.mpr Ioo_subset_Icc_self]
      exact iteratedFDerivWithin_comp (hf.1.mono interior_subset (γ t) (hint ht.1))
        (hγk.mono Ioo_subset_Icc_self t ht.1) hs₀ hu₀ ht.1 hint le_rfl
    rw [he t₁ ht₁, he t₂ ht₂]; exact hC t₁ ht₁ t₂ ht₂
  · refine ⟨0, Set.Subsingleton.holderOnWith (fun u hu v hv ↦ ?_) 0 α _⟩
    linarith [hu.1, hu.2, hv.1, hv.2]

private lemma exists_alpha_of_nat_gt {threshold : ℝ} {n : ℕ} (hth0 : 0 < threshold)
    (hnt : threshold < (n : ℝ)) :
    ∃ k : ℕ, ∃ α : ℝ≥0, 0 < α ∧ (α : ℝ) < 1 ∧ threshold < (k : ℝ) + α ∧ k + 1 = n := by
  have hn_pos : 0 < n := by
    by_contra! h0; rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero] at hnt; linarith
  let k := n - 1
  have hk1 : k + 1 = n := Nat.sub_add_cancel hn_pos
  have hk_lt : threshold - k < 1 := by
    have : (n : ℝ) = k + 1 := by exact_mod_cast hk1.symm
    linarith
  let l := max (0 : ℝ) (threshold - k)
  let α : ℝ≥0 := ((l + 1) / 2).toNNReal
  have hα_val : (α : ℝ) = (l + 1) / 2 :=
    Real.coe_toNNReal _ (by linarith [le_max_left (0 : ℝ) (threshold - k)])
  exact ⟨k, α, by rw [← NNReal.coe_pos, hα_val]; linarith [le_max_left (0 : ℝ) (threshold - k)],
    by rw [hα_val]; linarith [max_lt zero_lt_one hk_lt],
    by rw [hα_val]; linarith [le_max_right (0 : ℝ) (threshold - k)], hk1⟩

private lemma floor_fraction_bounds {ξ : ℝ} (hξ : 0 ≤ ξ) (hnot : ¬ ∃ n : ℕ, (n : ℝ) = ξ) :
    0 < Real.toNNReal (ξ - Nat.floor ξ) ∧ (Real.toNNReal (ξ - Nat.floor ξ) : ℝ) < 1 ∧
      (Nat.floor ξ : ℝ) + (Real.toNNReal (ξ - Nat.floor ξ) : ℝ) = ξ := by
  have hle : (Nat.floor ξ : ℝ) ≤ ξ := Nat.floor_le hξ
  have hlt : (Nat.floor ξ : ℝ) < ξ := lt_of_le_of_ne hle fun h ↦ hnot ⟨Nat.floor ξ, h⟩
  have hlt1 : ξ - Nat.floor ξ < 1 := by linarith [Nat.lt_floor_add_one ξ]
  have hval : (Real.toNNReal (ξ - Nat.floor ξ) : ℝ) = ξ - Nat.floor ξ :=
    Real.coe_toNNReal _ (sub_nonneg.mpr hle)
  exact ⟨by rw [← NNReal.coe_pos, hval]; linarith, by rw [hval]; linarith, by rw [hval]; ring⟩

/-- Pullback of `IsFracContDiffOn ξ f s` (with `0 < threshold < ξ`) along a `C^∞` curve
`γ : [a, b] → s` when `s` has `UniqueDiffOn ℝ s`. -/
theorem IsFracContDiffOn.exists_isCkHolderOn1D_comp {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {threshold ξ : ℝ}
    (hth0 : 0 < threshold) (hth : threshold < ξ) {f : E → F} {s : Set E}
    (hs : UniqueDiffOn ℝ s) (hf : IsFracContDiffOn ξ f s) {γ : ℝ → E} {a b : ℝ}
    (hγ : ContDiffOn ℝ ∞ γ (Icc a b)) (hmap : MapsTo γ (Icc a b) s) :
    ∃ k : ℕ, ∃ α : ℝ≥0, 0 < α ∧ (α : ℝ) < 1 ∧ threshold < (k : ℝ) + α ∧
      IsCkHolderOn k α (f ∘ γ) (Icc a b) := by
  by_cases hex : ∃ n : ℕ, (n : ℝ) = ξ
  · obtain ⟨n, rfl⟩ := hex
    obtain ⟨k, α, hα0, hα1, htk, hk1⟩ := exists_alpha_of_nat_gt hth0 hth
    have hcomp : ContDiffOn ℝ (k + 1 : ℕ) (f ∘ γ) (Icc a b) := by
      have hfn : ContDiffOn ℝ n f s := isFracContDiffOn_natCast.mp hf
      rw [← hk1] at hfn; exact hfn.comp (hγ.of_le (by simp)) hmap
    exact ⟨k, α, hα0, hα1, htk, hcomp.of_le (by exact_mod_cast Nat.le_succ k),
      holderOnWith_Icc_iteratedFDeriv_of_contDiffOn hα1.le hcomp⟩
  · obtain ⟨hα0, hα1, hsum⟩ := floor_fraction_bounds hf.1 hex
    refine ⟨Nat.floor ξ, Real.toNNReal (ξ - Nat.floor ξ), hα0, hα1, hsum.symm ▸ hth, ?_⟩
    exact ((isFracContDiffOn_of_not_nat hf.1 hex).mp hf).comp_contDiffOn hα1.le hs
      (hγ.of_le (by simp)) hmap

/-- Pullback of `IsFracContDiffOn ξ f s` (with `0 < threshold < ξ`) along a `C^∞` curve
`γ : [a, b] → s` mapping `(a, b)` into `interior s`. -/
theorem IsFracContDiffOn.exists_isCkHolderOn1D_comp_of_mapsTo_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {threshold ξ : ℝ} (hth0 : 0 < threshold)
    (hth : threshold < ξ) {f : E → ℝ} {s : Set E} (hf : IsFracContDiffOn ξ f s)
    {γ : ℝ → E} {a b : ℝ} (hγ : ContDiffOn ℝ ∞ γ (Icc a b))
    (hmap : MapsTo γ (Icc a b) s) (hint : MapsTo γ (Ioo a b) (interior s)) :
    ∃ k : ℕ, ∃ α : ℝ≥0, 0 < α ∧ (α : ℝ) < 1 ∧ threshold < (k : ℝ) + α ∧
      IsCkHolderOn1D k α (f ∘ γ) (Icc a b) := by
  by_cases hex : ∃ n : ℕ, (n : ℝ) = ξ
  · obtain ⟨n, rfl⟩ := hex
    obtain ⟨k, α, hα0, hα1, htk, hk1⟩ := exists_alpha_of_nat_gt hth0 hth
    have hcomp : ContDiffOn ℝ (k + 1 : ℕ) (f ∘ γ) (Icc a b) := by
      have hfn : ContDiffOn ℝ n f s := isFracContDiffOn_natCast.mp hf
      rw [← hk1] at hfn; exact hfn.comp (hγ.of_le (by simp)) hmap
    exact ⟨k, α, hα0, hα1, htk, IsCkHolderOn1D.of_contDiffOn_succ_Icc hα1.le hcomp⟩
  · obtain ⟨hα0, hα1, hsum⟩ := floor_fraction_bounds hf.1 hex
    refine ⟨Nat.floor ξ, Real.toNNReal (ξ - Nat.floor ξ), hα0, hα1, hsum.symm ▸ hth, ?_⟩
    exact isCkHolderOn1D_iff_isCkHolderOn.mpr
      (((isFracContDiffOn_of_not_nat hf.1 hex).mp hf).comp_contDiffOn_of_mapsTo_interior
        hα1.le (hγ.of_le (by simp)) hmap hint)

private lemma exists_isCkHolderOn1D_of_contDiffOn_succ {g : ℝ → ℝ} {a b β₀ : ℝ} {k₀ : ℕ}
    (hβ₀ : 0 ≤ β₀) (hβ₁ : β₀ < 1) (hg : ContDiffOn ℝ (k₀ + 1 : ℕ) g (Icc a b)) :
    ∃ α' : ℝ≥0, β₀ < (α' : ℝ) ∧ (α' : ℝ) < 1 ∧ IsCkHolderOn1D k₀ α' g (Icc a b) := by
  let α' : ℝ≥0 := ((β₀ + 1) / 2).toNNReal
  have hα' : (α' : ℝ) = (β₀ + 1) / 2 := Real.coe_toNNReal _ (by linarith)
  exact ⟨α', by rw [hα']; linarith, by rw [hα']; linarith,
    IsCkHolderOn1D.of_contDiffOn_succ_Icc
      (by rw [← NNReal.coe_le_coe, NNReal.coe_one, hα']; linarith) hg⟩

/-- Lower any `IsCkHolderOn1D k α g (Icc a b)` with `(k₀ : ℝ) + β₀ < k + α` (`0 ≤ β₀ < 1`,
`0 ≤ α < 1`) to a `C^{k₀, α'}` bound with `β₀ < α' < 1`. -/
theorem IsCkHolderOn1D.lower_to_target {g : ℝ → ℝ} {a b : ℝ} {k k₀ : ℕ} {α : ℝ≥0} {β₀ : ℝ}
    (hβ₀ : 0 ≤ β₀) (hβ₁ : β₀ < 1) (hα1 : (α : ℝ) < 1)
    (hlt : (k₀ : ℝ) + β₀ < (k : ℝ) + α) (hg : IsCkHolderOn1D k α g (Icc a b)) :
    ∃ α' : ℝ≥0, β₀ < (α' : ℝ) ∧ (α' : ℝ) < 1 ∧ IsCkHolderOn1D k₀ α' g (Icc a b) := by
  rcases lt_trichotomy k k₀ with hkk₀ | rfl | hk₀k
  · have : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast Nat.succ_le_of_lt hkk₀
    linarith
  · exact ⟨α, by linarith, hα1, hg⟩
  · exact exists_isCkHolderOn1D_of_contDiffOn_succ hβ₀ hβ₁
      (hg.1.of_le (by exact_mod_cast Nat.succ_le_of_lt hk₀k))

/-- Any 1D function in `IsFracContDiffOn ξ g (Icc a b)` with `(k₀ : ℝ) + β₀ < ξ` (`0 ≤ β₀ < 1`)
lies in `IsCkHolderOn1D k₀ α' g (Icc a b)` for some `α' ∈ (β₀, 1)`. -/
theorem IsFracContDiffOn.exists_isCkHolderOn1D_of_lt {g : ℝ → ℝ} {a b ξ β₀ : ℝ} {k₀ : ℕ}
    (hβ₀ : 0 ≤ β₀) (hβ₁ : β₀ < 1) (hlt : (k₀ : ℝ) + β₀ < ξ)
    (hg : IsFracContDiffOn ξ g (Icc a b)) :
    ∃ α' : ℝ≥0, β₀ < (α' : ℝ) ∧ (α' : ℝ) < 1 ∧ IsCkHolderOn1D k₀ α' g (Icc a b) := by
  by_cases hex : ∃ n : ℕ, (n : ℝ) = ξ
  · obtain ⟨n, rfl⟩ := hex
    have hk₀n : k₀ < n := by
      by_contra! hle
      have : (n : ℝ) ≤ k₀ := by exact_mod_cast hle
      linarith
    exact exists_isCkHolderOn1D_of_contDiffOn_succ hβ₀ hβ₁
      ((isFracContDiffOn_natCast.mp hg).of_le (by exact_mod_cast Nat.succ_le_of_lt hk₀n))
  · obtain ⟨_, hα1, hsum⟩ := floor_fraction_bounds hg.1 hex
    exact (isCkHolderOn1D_iff_isCkHolderOn.mpr
      ((isFracContDiffOn_of_not_nat hg.1 hex).mp hg)).lower_to_target
      hβ₀ hβ₁ hα1 (hsum.symm ▸ hlt)

/-! ### Section 6: Boundary Regularity and Sharpness of `Υ` (Proposition 6.1) -/

private lemma contDiffOn_one_of_hasDerivWithinAt {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hdiff : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hcont : ContinuousOn f' (Icc a b)) : ContDiffOn ℝ 1 f (Icc a b) := by
  have hu := uniqueDiffOn_Icc hab
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl,
    contDiffOn_succ_iff_derivWithin hu, contDiffOn_zero]
  exact ⟨fun t ht ↦ (hdiff t ht).differentiableWithinAt, by simp,
    hcont.congr fun t ht ↦ (hdiff t ht).derivWithin (hu t ht)⟩

private lemma holderOnWith_const_mul {C α : ℝ≥0} {f : ℝ → ℝ} {s : Set ℝ} (c : ℝ)
    (hf : HolderOnWith C α f s) : HolderOnWith (‖c‖₊ * C) α (fun t ↦ c * f t) s :=
  HolderOnWith.of_dist_le fun x hx y hy ↦ by
    rw [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, mul_assoc, coe_nnNorm,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hf.dist_le hx hy)
      (abs_nonneg c)

private lemma holderOnWith_congr {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {C α : ℝ≥0} {f g : E → F} {s : Set E} (hf : HolderOnWith C α f s)
    (hfg : ∀ x ∈ s, f x = g x) : HolderOnWith C α g s :=
  fun x hx y hy ↦ by rw [← hfg x hx, ← hfg y hy]; exact hf x hx y hy

private lemma lt_one_adm {a : ℝ} (ha : a ∈ Ioo 0 1) (m : ℝ) :
    0 < a ∧ a ≠ 1 ∧ (1 < a → 0 ≤ m) :=
  ⟨ha.1, ha.2.ne, fun h ↦ absurd h ha.2.not_gt⟩

private lemma psi_zero_of_lt_one {a m : ℝ} (ha : a < 1) : psi a m 0 = 1 := by
  simp [psi_def, Real.zero_rpow (by linarith : 2 * (1 - a) ≠ 0)]

private lemma continuous_psi_of_lt_one {a m : ℝ} (ha : a < 1) : Continuous (psi a m) := by
  rw [show psi a m = fun y ↦ 1 + m * y ^ (2 * (1 - a)) - y ^ 2 from funext (psi_def a m)]
  exact (((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).const_mul m).const_add
    1).sub (continuous_pow 2)

private lemma tendsto_upsilon_nhdsGT_zero {a m : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1)
    (hm : 1 < a → 0 ≤ m) : Tendsto (upsilon a m) (𝓝[>] 0) (𝓝 0) := by
  have hts := tStar_pos ha0 ha1 hm
  have h0 := (continuousOn_upsilon ha0 ha1 hm 0 ⟨le_rfl, by positivity⟩).tendsto
  rw [upsilon_zero ha0 ha1 hm] at h0
  exact h0.mono_left (nhdsWithin_le_iff.mpr <| by
    filter_upwards [Ioo_mem_nhdsGT hts] with t ht using ⟨ht.1.le, by linarith [ht.2]⟩)

private lemma tendsto_rpow_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ t ^ r) (𝓝[>] 0) (𝓝 0) := by
  simpa [Real.zero_rpow hr.ne'] using
    (Real.continuousAt_rpow_const 0 r (Or.inr hr.le)).tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_sqrt_psi_upsilon {a m : ℝ} (ha : a ∈ Ioo 0 1) :
    Tendsto (fun t ↦ Real.sqrt (psi a m (upsilon a m t))) (𝓝[>] 0) (𝓝 1) := by
  rcases lt_one_adm ha m with ⟨ha0, ha1, hm⟩
  have h := (Real.continuous_sqrt.continuousAt.comp
    (continuous_psi_of_lt_one (m := m) ha.2).continuousAt).tendsto.comp
    (tendsto_upsilon_nhdsGT_zero ha0 ha1 hm)
  simpa [Function.comp_def, psi_zero_of_lt_one ha.2] using h

private lemma differentiableAt_upsilon {a m t : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1)
    (hm : 1 < a → 0 ≤ m) (ht : t ∈ Ioo 0 (2 * tStar a m)) :
    DifferentiableAt ℝ (upsilon a m) t :=
  ((contDiffOn_upsilon ha0 ha1 hm).differentiableOn (by norm_num) t ht).differentiableAt
    (Ioo_mem_nhds ht.1 ht.2)

private lemma hasDerivWithinAt_upsilon_zero_Ici_of_lt_one {a m : ℝ} (ha : a ∈ Ioo 0 1) :
    HasDerivWithinAt (upsilon a m) 1 (Ici 0) 0 := by
  rcases lt_one_adm ha m with ⟨ha0, ha1, hm⟩
  have hts := tStar_pos ha0 ha1 hm
  refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo 0 (tStar a m))
    ((contDiffOn_upsilon ha0 ha1 hm).differentiableOn (by norm_num) |>.mono fun _ h ↦
      ⟨h.1, by linarith [h.2]⟩)
    ((continuousOn_upsilon ha0 ha1 hm 0 ⟨le_rfl, by positivity⟩).mono fun _ h ↦
      ⟨h.1.le, by linarith [h.2]⟩) (Ioo_mem_nhdsGT hts) ?_
  refine (tendsto_sqrt_psi_upsilon (m := m) ha).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hts] with t ht
  exact (deriv_upsilon_of_lt_tStar ha0 ha1 hm ht).symm

/-- Right-hand derivative `Υ'(0) = 1` on `[0, 2 t_*]` for `a ∈ (0, 1)`. -/
theorem hasDerivWithinAt_upsilon_zero_of_lt_one {a m : ℝ} (ha : a ∈ Ioo 0 1) :
    HasDerivWithinAt (upsilon a m) 1 (Icc 0 (2 * tStar a m)) 0 :=
  (hasDerivWithinAt_upsilon_zero_Ici_of_lt_one ha).mono Icc_subset_Ici_self

/-- Left-hand derivative `Υ'(2 t_*) = -1` on `[0, 2 t_*]` for `a ∈ (0, 1)`. -/
theorem hasDerivWithinAt_upsilon_two_tStar_of_lt_one {a m : ℝ} (ha : a ∈ Ioo 0 1) :
    HasDerivWithinAt (upsilon a m) (-1) (Icc 0 (2 * tStar a m)) (2 * tStar a m) := by
  have hz : HasDerivWithinAt (upsilon a m) 1 (Icc 0 (2 * tStar a m))
      (2 * tStar a m - 2 * tStar a m) := by
    simpa using hasDerivWithinAt_upsilon_zero_of_lt_one (m := m) ha
  have hc := hz.comp (2 * tStar a m)
    ((hasDerivWithinAt_id (2 * tStar a m) (Icc 0 (2 * tStar a m))).const_sub (2 * tStar a m))
    (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hfun : (upsilon a m ∘ fun t ↦ 2 * tStar a m - t) = upsilon a m :=
    funext (upsilon_symm a m)
  simpa [hfun] using hc

/-- Continuous differentiability `Υ ∈ C^1([0, 2 t_*])` for `a ∈ (0, 1)`. -/
theorem contDiffOn_one_upsilon_of_lt_one {a m : ℝ} (ha : a ∈ Ioo 0 1) :
    ContDiffOn ℝ 1 (upsilon a m) (Icc 0 (2 * tStar a m)) := by
  rcases lt_one_adm ha m with ⟨ha0, ha1, hm⟩
  have hts := tStar_pos ha0 ha1 hm
  let f' : ℝ → ℝ := fun t ↦
    if t ≤ tStar a m then Real.sqrt (psi a m (upsilon a m t))
    else -Real.sqrt (psi a m (upsilon a m t))
  have hsp : ContinuousOn (fun t ↦ Real.sqrt (psi a m (upsilon a m t)))
      (Icc 0 (2 * tStar a m)) :=
    (Real.continuous_sqrt.comp (continuous_psi_of_lt_one ha.2)).comp_continuousOn
      (continuousOn_upsilon ha0 ha1 hm)
  have hcont : ContinuousOn f' (Icc 0 (2 * tStar a m)) := by
    rw [← Icc_union_Icc_eq_Icc hts.le (by linarith : tStar a m ≤ 2 * tStar a m)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (hsp.mono (Icc_subset_Icc_right (by linarith))).congr fun t ht ↦ by simp [f', ht.2]
    · refine ((hsp.neg).mono (Icc_subset_Icc_left hts.le)).congr fun t ht ↦ ?_
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · simp [f', upsilon_tStar ha0 ha1 hm, psi_yStar_eq_zero ha0 ha1 hm]
      · simp [f', not_le.mpr hgt]
  refine contDiffOn_one_of_hasDerivWithinAt (by positivity) (fun t ht ↦ ?_) hcont
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simpa [f', hts.le, upsilon_zero ha0 ha1 hm, psi_zero_of_lt_one ha.2] using
      hasDerivWithinAt_upsilon_zero_of_lt_one (m := m) ha
  rcases eq_or_lt_of_le ht.2 with rfl | ht2
  · simpa [f', show ¬ 2 * tStar a m ≤ tStar a m by linarith, upsilon_two_tStar ha0 ha1 hm,
      psi_zero_of_lt_one ha.2] using hasDerivWithinAt_upsilon_two_tStar_of_lt_one (m := m) ha
  · have hd := (differentiableAt_upsilon ha0 ha1 hm ⟨ht0, ht2⟩).hasDerivAt.hasDerivWithinAt
      (s := Icc 0 (2 * tStar a m))
    rcases lt_trichotomy t (tStar a m) with hlt | rfl | hgt
    · simpa [f', hlt.le, deriv_upsilon_of_lt_tStar ha0 ha1 hm ⟨ht0, hlt⟩] using hd
    · simpa [f', deriv_upsilon_tStar ha0 ha1 hm, upsilon_tStar ha0 ha1 hm,
        psi_yStar_eq_zero ha0 ha1 hm] using hd
    · simpa [f', not_le.mpr hgt, deriv_upsilon_of_gt_tStar ha0 ha1 hm ⟨hgt, ht2⟩] using hd

/-- Linear boundary asymptotic `lim_{t ↘ 0} Υ(t) / t = 1` for `a ∈ (0, 1)`. -/
theorem tendsto_upsilon_div_t_of_lt_one {a m : ℝ} (ha : a ∈ Ioo 0 1) :
    Tendsto (fun t ↦ upsilon a m t / t) (𝓝[>] 0) (𝓝 1) := by
  rcases lt_one_adm ha m with ⟨ha0, ha1, hm⟩
  have h := hasDerivWithinAt_iff_tendsto_slope.mp
    (hasDerivWithinAt_upsilon_zero_Ici_of_lt_one (m := m) ha)
  have h1 : Tendsto (fun t ↦ upsilon a m t / t) (𝓝[Ici 0 \ {0}] 0) (𝓝 1) := by
    refine h.congr fun t ↦ ?_
    simp [slope_def_field, upsilon_zero ha0 ha1 hm]
  exact h1.mono_left (nhdsWithin_mono _ fun t (ht : 0 < t) ↦ ⟨ht.le, ht.ne'⟩)

/-- Higher-order derivative asymptotic `lim_{t ↘ 0} (Υ'(t) - 1) / t^{2(1-a)} = m / 2`
for `a ∈ (0, 1)`. -/
theorem tendsto_deriv_upsilon_sub_one_div_rpow_of_lt_one {a m : ℝ} (ha : a ∈ Ioo 0 1) :
    Tendsto (fun t ↦ (deriv (upsilon a m) t - 1) / t ^ (2 * (1 - a))) (𝓝[>] 0) (𝓝 (m / 2)) := by
  rcases lt_one_adm ha m with ⟨ha0, ha1, hm⟩
  have hts := tStar_pos ha0 ha1 hm
  have hu_div := tendsto_upsilon_div_t_of_lt_one (m := m) ha
  have hsqrt := tendsto_sqrt_psi_upsilon (m := m) ha
  have hta := tendsto_rpow_nhdsGT_zero (by positivity : 0 < 2 * a)
  have hlim : Tendsto (fun t ↦ (m * (upsilon a m t / t) ^ (2 * (1 - a)) -
      (upsilon a m t / t) ^ 2 * t ^ (2 * a)) / (Real.sqrt (psi a m (upsilon a m t)) + 1))
      (𝓝[>] 0) (𝓝 (m / 2)) := by
    have hnum := (((hu_div.rpow_const (p := 2 * (1 - a)) (Or.inl one_ne_zero)).const_mul m).sub
      ((hu_div.pow 2).mul hta))
    have hden : Tendsto (fun t ↦ Real.sqrt (psi a m (upsilon a m t)) + 1)
        (𝓝[>] 0) (𝓝 (1 + 1)) :=
      hsqrt.add tendsto_const_nhds
    have hq : Tendsto (fun t ↦ (m * (upsilon a m t / t) ^ (2 * (1 - a)) -
        (upsilon a m t / t) ^ 2 * t ^ (2 * a)) / (Real.sqrt (psi a m (upsilon a m t)) + 1))
        (𝓝[>] 0) (𝓝 ((m * 1 ^ (2 * (1 - a)) - 1 ^ 2 * 0) / (1 + 1))) :=
      (hnum.div hden (by norm_num)).congr (fun _ ↦ rfl)
    simpa [Real.one_rpow, show (1 : ℝ) + 1 = 2 by norm_num] using hq
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hts] with t ht
  have hu : 0 < upsilon a m t := upsilon_pos ha0 ha1 hm ⟨ht.1, by linarith [ht.2]⟩
  have hpsi : 0 < psi a m (upsilon a m t) := psi_pos_of_mem_Ioo ha0 ha1 hm
    ⟨hu, upsilon_lt_yStar ha0 ha1 hm ⟨⟨ht.1, by linarith [ht.2]⟩, ht.2.ne⟩⟩
  rw [deriv_upsilon_of_lt_tStar ha0 ha1 hm ht]
  have hs1 : Real.sqrt (psi a m (upsilon a m t)) + 1 ≠ 0 := by
    linarith [Real.sqrt_nonneg (psi a m (upsilon a m t))]
  have htr : t ^ (2 * (1 - a)) ≠ 0 := (Real.rpow_pos_of_pos ht.1 _).ne'
  have hsq : Real.sqrt (psi a m (upsilon a m t)) ^ 2 = psi a m (upsilon a m t) :=
    Real.sq_sqrt hpsi.le
  have hpow1 : (upsilon a m t / t) ^ (2 * (1 - a)) * t ^ (2 * (1 - a)) =
      upsilon a m t ^ (2 * (1 - a)) := by
    rw [Real.div_rpow hu.le ht.1.le, div_mul_cancel₀ _ htr]
  have hpow2 : t ^ (2 * a) * t ^ (2 * (1 - a)) = t ^ 2 := by
    rw [← Real.rpow_add ht.1, show 2 * a + 2 * (1 - a) = (2 : ℝ) by ring, Real.rpow_two]
  have hpow3 : (upsilon a m t / t) ^ 2 * t ^ (2 * a) * t ^ (2 * (1 - a)) = upsilon a m t ^ 2 := by
    rw [mul_assoc, hpow2, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 ht.1.ne')]
  rw [div_eq_div_iff hs1 htr]
  linear_combination m * hpow1 - hpow3 - hsq - psi_def a m (upsilon a m t)

private lemma upsilon_deriv2_eq_of_lt_half {a m : ℝ} (ha : a ∈ Ioo 0 (1 / 2)) :
    ContDiffOn ℝ 2 (upsilon a m) (Icc 0 (2 * tStar a m)) ∧
      ∀ t ∈ Icc 0 (2 * tStar a m),
        iteratedDerivWithin 2 (upsilon a m) (Icc 0 (2 * tStar a m)) t =
          m * (1 - a) * upsilon a m t ^ (1 - 2 * a) - upsilon a m t := by
  have ha01 : a ∈ Ioo 0 1 := ⟨ha.1, ha.2.trans (by norm_num)⟩
  rcases lt_one_adm ha01 m with ⟨ha0, ha1, hm⟩
  have hts := tStar_pos ha0 ha1 hm
  have h2a : 0 < 1 - 2 * a := by linarith [ha.2]
  have hu := uniqueDiffOn_Icc (by positivity : 0 < 2 * tStar a m)
  have hcd1 := contDiffOn_one_upsilon_of_lt_one (m := m) ha01
  let s := Icc 0 (2 * tStar a m)
  let g := derivWithin (upsilon a m) s
  let h : ℝ → ℝ := fun t ↦ m * (1 - a) * upsilon a m t ^ (1 - 2 * a) - upsilon a m t
  have hg_cont : ContinuousOn g s := by
    have h1 := hcd1
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_derivWithin hu,
      contDiffOn_zero] at h1
    exact h1.2.2
  have hh_cont : ContinuousOn h s :=
    (((continuous_id.rpow_const fun _ ↦ Or.inr h2a.le).comp_continuousOn
      (continuousOn_upsilon ha0 ha1 hm)).const_mul _).sub (continuousOn_upsilon ha0 ha1 hm)
  have hh0 : h 0 = 0 := by simp [h, upsilon_zero ha0 ha1 hm, Real.zero_rpow h2a.ne']
  have hh2 : h (2 * tStar a m) = 0 := by
    simp [h, upsilon_two_tStar ha0 ha1 hm, Real.zero_rpow h2a.ne']
  have hg_eq : ∀ t ∈ Ioo 0 (2 * tStar a m), g t = deriv (upsilon a m) t := fun t ht ↦
    (differentiableAt_upsilon ha0 ha1 hm ht).hasDerivAt.hasDerivWithinAt.derivWithin
      (hu t (Ioo_subset_Icc_self ht))
  have hderiv_g : ∀ t ∈ Ioo 0 (2 * tStar a m), deriv g t = h t := fun t ht ↦ by
    have hev : g =ᶠ[𝓝 t] deriv (upsilon a m) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr using hg_eq r hr
    rw [hev.deriv_eq, deriv_deriv_upsilon ha0 ha1 hm ht]
  have hg_diff_ioo : DifferentiableOn ℝ g (Ioo 0 (2 * tStar a m)) := fun t ht ↦ by
    have hcd_d : ContDiffOn ℝ 1 (deriv (upsilon a m)) (Ioo 0 (2 * tStar a m)) :=
      ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp (contDiffOn_upsilon ha0 ha1 hm)).2.2
    have hd' : DifferentiableAt ℝ (deriv (upsilon a m)) t :=
      (hcd_d.differentiableOn one_ne_zero t ht).differentiableAt (Ioo_mem_nhds ht.1 ht.2)
    have hev : g =ᶠ[𝓝 t] deriv (upsilon a m) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr using hg_eq r hr
    exact (hd'.hasDerivAt.congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
  have hdiff : ∀ t ∈ s, HasDerivWithinAt g (h t) s t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [hh0]
      refine (hasDerivWithinAt_Ici_of_tendsto_deriv hg_diff_ioo
        ((hg_cont 0 ⟨le_rfl, by positivity⟩).mono Ioo_subset_Icc_self)
        (Ioo_mem_nhdsGT (by positivity)) ?_).mono Icc_subset_Ici_self
      have htend : Tendsto h (𝓝[>] 0) (𝓝 (h 0)) :=
        (hh_cont 0 ⟨le_rfl, by positivity⟩).tendsto.mono_left <| nhdsWithin_le_iff.mpr <| by
          filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < 2 * tStar a m)] with r hr using
            Ioo_subset_Icc_self hr
      refine (htend.congr' ?_).trans (by rw [hh0])
      filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < 2 * tStar a m)] with r hr using
        (hderiv_g r hr).symm
    rcases eq_or_lt_of_le ht.2 with rfl | ht2
    · rw [hh2]
      refine (hasDerivWithinAt_Iic_of_tendsto_deriv hg_diff_ioo
        ((hg_cont (2 * tStar a m) ⟨by positivity, le_rfl⟩).mono Ioo_subset_Icc_self)
        (Ioo_mem_nhdsLT (by positivity)) ?_).mono Icc_subset_Iic_self
      have htend : Tendsto h (𝓝[<] (2 * tStar a m)) (𝓝 (h (2 * tStar a m))) :=
        (hh_cont (2 * tStar a m) ⟨by positivity, le_rfl⟩).tendsto.mono_left <|
          nhdsWithin_le_iff.mpr <| by
            filter_upwards [Ioo_mem_nhdsLT (by positivity : 0 < 2 * tStar a m)] with r hr using
              Ioo_subset_Icc_self hr
      refine (htend.congr' ?_).trans (by rw [hh2])
      filter_upwards [Ioo_mem_nhdsLT (by positivity : 0 < 2 * tStar a m)] with r hr using
        (hderiv_g r hr).symm
    · have hd := (hg_diff_ioo t ⟨ht0, ht2⟩).differentiableAt (Ioo_mem_nhds ht0 ht2)
      rw [← hderiv_g t ⟨ht0, ht2⟩]; exact hd.hasDerivAt.hasDerivWithinAt
  have hcd_g := contDiffOn_one_of_hasDerivWithinAt (by positivity) hdiff hh_cont
  refine ⟨(contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hu).mpr
    ⟨hcd1, by simpa [iteratedDerivWithin_one] using hcd_g⟩, fun t ht ↦ ?_⟩
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  exact (hdiff t ht).derivWithin (hu t ht)

/-- Second-order regularity `Υ ∈ C^2([0, 2 t_*])` for `a ∈ (0, 1 / 2)`. -/
theorem contDiffOn_two_upsilon_of_lt_half {a m : ℝ} (ha : a ∈ Ioo 0 (1 / 2)) :
    ContDiffOn ℝ 2 (upsilon a m) (Icc 0 (2 * tStar a m)) :=
  (upsilon_deriv2_eq_of_lt_half ha).1

/-- Boundary second derivative `Υ''(0) = 0` for `a ∈ (0, 1 / 2)`. -/
theorem iteratedDerivWithin_two_upsilon_zero {a m : ℝ} (ha : a ∈ Ioo 0 (1 / 2)) :
    iteratedDerivWithin 2 (upsilon a m) (Icc 0 (2 * tStar a m)) 0 = 0 := by
  have ha01 : a ∈ Ioo 0 1 := ⟨ha.1, ha.2.trans (by norm_num)⟩
  rcases lt_one_adm ha01 m with ⟨ha0, ha1, hm⟩
  have hts := tStar_pos ha0 ha1 hm
  rw [(upsilon_deriv2_eq_of_lt_half ha).2 0 ⟨le_rfl, by positivity⟩,
    upsilon_zero ha0 ha1 hm, Real.zero_rpow (by linarith [ha.2] : 1 - 2 * a ≠ 0)]
  ring

/-- Higher-order asymptotic `lim_{t ↘ 0} Υ''(t) / t^{1 - 2a} = (1 - a) m` for `a ∈ (0, 1 / 2)`. -/
theorem tendsto_deriv_deriv_upsilon_div_rpow_of_lt_half {a m : ℝ} (ha : a ∈ Ioo 0 (1 / 2)) :
    Tendsto (fun t ↦ deriv (deriv (upsilon a m)) t / t ^ (1 - 2 * a))
      (𝓝[>] 0) (𝓝 ((1 - a) * m)) := by
  have ha01 : a ∈ Ioo 0 1 := ⟨ha.1, ha.2.trans (by norm_num)⟩
  rcases lt_one_adm ha01 m with ⟨ha0, ha1, hm⟩
  have hts := tStar_pos ha0 ha1 hm
  have hu_div := tendsto_upsilon_div_t_of_lt_one (m := m) ha01
  have hta := tendsto_rpow_nhdsGT_zero (by positivity : 0 < 2 * a)
  have hlim : Tendsto (fun t ↦ (1 - a) * m * (upsilon a m t / t) ^ (1 - 2 * a) -
      (upsilon a m t / t) * t ^ (2 * a)) (𝓝[>] 0) (𝓝 ((1 - a) * m)) := by
    simpa [Real.one_rpow] using (((hu_div.rpow_const (Or.inl one_ne_zero)).const_mul
      ((1 - a) * m)).sub (hu_div.mul hta))
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < 2 * tStar a m)] with t ht
  have hu : 0 < upsilon a m t := upsilon_pos ha0 ha1 hm ht
  have htr : t ^ (1 - 2 * a) ≠ 0 := (Real.rpow_pos_of_pos ht.1 _).ne'
  rw [deriv_deriv_upsilon ha0 ha1 hm ht, eq_div_iff htr]
  have h1 : (upsilon a m t / t) ^ (1 - 2 * a) * t ^ (1 - 2 * a) =
      upsilon a m t ^ (1 - 2 * a) := by
    rw [Real.div_rpow hu.le ht.1.le, div_mul_cancel₀ _ htr]
  have h2 : (upsilon a m t / t) * t ^ (2 * a) * t ^ (1 - 2 * a) = upsilon a m t := by
    rw [mul_assoc, ← Real.rpow_add ht.1, show 2 * a + (1 - 2 * a) = (1 : ℝ) by ring,
      Real.rpow_one, div_mul_cancel₀ _ ht.1.ne']
  linear_combination ((1 - a) * m) * h1 - h2

/-- Hölder regularity `Υ ∈ C^{2, 1 - 2a}([0, 2 t_*])` for `a ∈ (0, 1 / 2)`. -/
theorem isCkHolderOn_upsilon_of_lt_half {a m : ℝ} (ha : a ∈ Ioo 0 (1 / 2)) :
    IsCkHolderOn 2 ⟨1 - 2 * a, by linarith [ha.2]⟩ (upsilon a m) (Icc 0 (2 * tStar a m)) := by
  have ha01 : a ∈ Ioo 0 1 := ⟨ha.1, ha.2.trans (by norm_num)⟩
  rcases lt_one_adm ha01 m with ⟨ha0, ha1, hm⟩
  let α : ℝ≥0 := ⟨1 - 2 * a, by linarith [ha.2]⟩
  have hα1 : α ≤ 1 := NNReal.coe_le_coe.mp (by change 1 - 2 * a ≤ 1; linarith [ha.1])
  have hcd1 := contDiffOn_one_upsilon_of_lt_one (m := m) ha01
  obtain ⟨L, hL⟩ := lipschitzOnWith_Icc_of_contDiffOn_one hcd1
  have hrpow : HolderWith 1 α (fun y : ℝ ↦ ‖y‖ ^ (α : ℝ)) := TauCeti.holderWith_norm_rpow hα1
  have hcomp_pow : HolderOnWith (1 * L ^ (α : ℝ)) α (fun t ↦ upsilon a m t ^ (1 - 2 * a))
      (Icc 0 (2 * tStar a m)) := by
    have h0 := hrpow.comp_holderOnWith hL.holderOnWith
    refine HolderOnWith.of_dist_le fun t₁ ht₁ t₂ ht₂ ↦ ?_
    have hd := h0.dist_le ht₁ ht₂
    simp only [Function.comp_def, Real.norm_of_nonneg (upsilon_nonneg ha0 ha1 hm ht₁),
      Real.norm_of_nonneg (upsilon_nonneg ha0 ha1 hm ht₂), mul_one, one_mul] at hd
    change dist (upsilon a m t₁ ^ (α : ℝ)) (upsilon a m t₂ ^ (α : ℝ)) ≤
      ((1 * L ^ (α : ℝ) : ℝ≥0) : ℝ) * dist t₁ t₂ ^ (α : ℝ)
    simpa [NNReal.coe_mul, NNReal.coe_one] using hd
  have hups_hol := hL.holderOnWith.of_le edist_le_Icc hα1
  have hsub := (holderOnWith_const_mul (m * (1 - a)) hcomp_pow).sub hups_hol
  exact isCkHolderOn1D_iff_isCkHolderOn.mp ⟨(upsilon_deriv2_eq_of_lt_half ha).1, _,
    holderOnWith_congr hsub fun t ht ↦ ((upsilon_deriv2_eq_of_lt_half ha).2 t ht).symm⟩

private lemma holderOnWith_symm_Icc {α C : ℝ≥0} {f : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T)
    (hdist : ∀ u ∈ Icc T (2 * T), ∀ v ∈ Icc T (2 * T),
      dist (f u) (f v) = dist (f (2 * T - u)) (f (2 * T - v)))
    (hf : HolderOnWith C α f (Icc 0 T)) :
    HolderOnWith (2 * C) α f (Icc 0 (2 * T)) := by
  have hright : ∀ u ∈ Icc T (2 * T), ∀ v ∈ Icc T (2 * T),
      dist (f u) (f v) ≤ (C : ℝ) * dist u v ^ (α : ℝ) := fun u hu v hv ↦ by
    rw [hdist u hu v hv]
    have hd := hf.dist_le (x := 2 * T - u) (y := 2 * T - v)
      ⟨by linarith [hu.2], by linarith [hu.1]⟩ ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have heq : dist (2 * T - u) (2 * T - v) = dist u v := by
      rw [Real.dist_eq, Real.dist_eq, show (2 * T - u) - (2 * T - v) = -(u - v) by ring, abs_neg]
    rwa [heq] at hd
  have hord : ∀ a' ∈ Icc 0 (2 * T), ∀ b' ∈ Icc 0 (2 * T), a' ≤ b' →
      dist (f a') (f b') ≤ ((2 * C : ℝ≥0) : ℝ) * dist a' b' ^ (α : ℝ) := by
    intro a' ha' b' hb' hab
    have hC1 : (C : ℝ) * dist a' b' ^ (α : ℝ) ≤ ((2 * C : ℝ≥0) : ℝ) * dist a' b' ^ (α : ℝ) := by
      push_cast; nlinarith [show (0 : ℝ) ≤ dist a' b' ^ (α : ℝ) by positivity, NNReal.coe_nonneg C]
    rcases le_total b' T with hb_le | hb_ge
    · exact (hf.dist_le ⟨ha'.1, hab.trans hb_le⟩ ⟨hb'.1, hb_le⟩).trans hC1
    rcases le_total T a' with ha_ge | ha_le
    · exact (hright a' ⟨ha_ge, ha'.2⟩ b' ⟨hb_ge, hb'.2⟩).trans hC1
    · have hd1 : dist a' T ≤ dist a' b' := by
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      have hd2 : dist T b' ≤ dist a' b' := by
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      calc dist (f a') (f b')
          ≤ dist (f a') (f T) + dist (f T) (f b') := dist_triangle _ _ _
        _ ≤ (C : ℝ) * dist a' T ^ (α : ℝ) + (C : ℝ) * dist T b' ^ (α : ℝ) :=
            add_le_add (hf.dist_le ⟨ha'.1, ha_le⟩ ⟨hT, le_rfl⟩)
              (hright T ⟨le_rfl, by linarith⟩ b' ⟨hb_ge, hb'.2⟩)
        _ ≤ (C : ℝ) * dist a' b' ^ (α : ℝ) + (C : ℝ) * dist a' b' ^ (α : ℝ) := by gcongr
        _ = ((2 * C : ℝ≥0) : ℝ) * dist a' b' ^ (α : ℝ) := by push_cast; ring
  refine HolderOnWith.of_dist_le fun t₁ ht₁ t₂ ht₂ ↦ ?_
  rcases le_total t₁ t₂ with hle | hge
  · exact hord t₁ ht₁ t₂ ht₂ hle
  · rw [dist_comm, dist_comm t₁ t₂]; exact hord t₂ ht₂ t₁ ht₁ hge

private lemma holderOnWith_Icc_glue_two {α C₁ C₂ : ℝ≥0} {g : ℝ → ℝ} {a b c d : ℝ}
    (_hab : a ≤ b) (hbc : b < c) (_hcd : c ≤ d)
    (hcont : ContinuousOn g (Icc a d))
    (h1 : HolderOnWith C₁ α g (Icc a c)) (h2 : HolderOnWith C₂ α g (Icc b d)) :
    ∃ C : ℝ≥0, HolderOnWith C α g (Icc a d) := by
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.bddAbove_image hcont.norm
  let K := max C₁ C₂
  let D : ℝ≥0 := 2 * (max Mg 0).toNNReal
  refine ⟨K + D * (c - b).toNNReal ^ (-(α : ℝ)),
    HolderOnWith.of_dist_lt_of_dist_le (Real.toNNReal_pos.mpr (sub_pos.mpr hbc))
      (fun t₁ ht₁ t₂ ht₂ hlt ↦ ?_) (fun t₁ ht₁ t₂ ht₂ ↦ ?_)⟩
  · rw [Real.coe_toNNReal _ (sub_pos.mpr hbc).le, Real.dist_eq] at hlt
    have hsub := abs_sub_lt_iff.mp hlt
    by_cases hle : t₁ ≤ c ∧ t₂ ≤ c
    · exact (h1.dist_le ⟨ht₁.1, hle.1⟩ ⟨ht₂.1, hle.2⟩).trans (by gcongr; exact le_max_left _ _)
    · push Not at hle
      have hge : b ≤ t₁ ∧ b ≤ t₂ := by
        by_cases ht1c : c ≤ t₁
        · exact ⟨hbc.le.trans ht1c, by linarith⟩
        · have ht2c : c ≤ t₂ := by push Not at ht1c; exact (hle ht1c.le).le
          exact ⟨by linarith, hbc.le.trans ht2c⟩
      exact (h2.dist_le ⟨hge.1, ht₁.2⟩ ⟨hge.2, ht₂.2⟩).trans (by gcongr; exact le_max_right _ _)
  · rw [dist_eq_norm]
    have hm1 := ((hMg (mem_image_of_mem _ ht₁)).trans (le_max_left Mg 0)).trans
      (Real.le_coe_toNNReal _)
    have hm2 := ((hMg (mem_image_of_mem _ ht₂)).trans (le_max_left Mg 0)).trans
      (Real.le_coe_toNNReal _)
    calc ‖g t₁ - g t₂‖ ≤ ‖g t₁‖ + ‖g t₂‖ := norm_sub_le _ _
      _ ≤ (D : ℝ) := by push_cast [D]; linarith

/-- Hölder regularity `Υ ∈ C^{1, 2(1 - a)}([0, 2 t_*])` for `a ∈ (1 / 2, 1)`. -/
theorem isCkHolderOn_upsilon_of_half_lt_lt_one {a m : ℝ} (ha : a ∈ Ioo (1 / 2) 1) :
    IsCkHolderOn 1 ⟨2 * (1 - a), by linarith [ha.2]⟩ (upsilon a m) (Icc 0 (2 * tStar a m)) := by
  have ha01 : a ∈ Ioo 0 1 := ⟨by linarith [ha.1], ha.2⟩
  rcases lt_one_adm ha01 m with ⟨ha0, ha1, hm⟩
  have hts := tStar_pos ha0 ha1 hm
  let α : ℝ≥0 := ⟨2 * (1 - a), by linarith [ha.2]⟩
  have hα1 : α ≤ 1 := NNReal.coe_le_coe.mp (by change 2 * (1 - a) ≤ 1; linarith [ha.1])
  let s := Icc 0 (2 * tStar a m)
  let g := derivWithin (upsilon a m) s
  have hcd1 := contDiffOn_one_upsilon_of_lt_one (m := m) ha01
  have hu := uniqueDiffOn_Icc (by positivity : 0 < 2 * tStar a m)
  have hg_cont : ContinuousOn g s := by
    have h1 := hcd1
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_derivWithin hu,
      contDiffOn_zero] at h1
    exact h1.2.2
  have hpsi_cont : ContinuousOn (fun t ↦ psi a m (upsilon a m t)) s :=
    (continuous_psi_of_lt_one ha.2).comp_continuousOn (continuousOn_upsilon ha0 ha1 hm)
  obtain ⟨r, hr0, hr⟩ := Metric.continuousWithinAt_iff.mp (hpsi_cont 0 ⟨le_rfl, by positivity⟩)
    (1 / 2) (by norm_num)
  let δ := min (r / 2) (tStar a m / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hr0) (half_pos hts)
  have hδ_ts : δ < tStar a m := (min_le_right _ _).trans_lt (half_lt_self hts)
  have hpsi_ge : ∀ t ∈ Icc 0 δ, (1 / 2 : ℝ) ≤ psi a m (upsilon a m t) := fun t ht ↦ by
    have hlt := hr ⟨ht.1, ht.2.trans (by linarith)⟩ <| mem_ball.mpr <| by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr0))
    rw [upsilon_zero ha0 ha1 hm, psi_zero_of_lt_one ha.2] at hlt
    linarith [(abs_sub_lt_iff.mp hlt).2]
  obtain ⟨L, hL⟩ := lipschitzOnWith_Icc_of_contDiffOn_one hcd1
  have hrpow : HolderWith 1 α (fun y : ℝ ↦ ‖y‖ ^ (α : ℝ)) := TauCeti.holderWith_norm_rpow hα1
  have hpow_hol : HolderOnWith (1 * L ^ (α : ℝ)) α (fun t ↦ upsilon a m t ^ (2 * (1 - a))) s := by
    have h0 := hrpow.comp_holderOnWith hL.holderOnWith
    refine HolderOnWith.of_dist_le fun t₁ ht₁ t₂ ht₂ ↦ ?_
    have hd := h0.dist_le ht₁ ht₂
    simp only [Function.comp_def, Real.norm_of_nonneg (upsilon_nonneg ha0 ha1 hm ht₁),
      Real.norm_of_nonneg (upsilon_nonneg ha0 ha1 hm ht₂), mul_one, one_mul] at hd
    change dist (upsilon a m t₁ ^ (α : ℝ)) (upsilon a m t₂ ^ (α : ℝ)) ≤
      ((1 * L ^ (α : ℝ) : ℝ≥0) : ℝ) * dist t₁ t₂ ^ (α : ℝ)
    simpa [NNReal.coe_mul, NNReal.coe_one] using hd
  obtain ⟨Csq, hCsq⟩ := holderOnWith_Icc_of_contDiffOn_one hα1 (hcd1.pow 2)
  have h1 : HolderOnWith 0 α (fun _ : ℝ ↦ (1 : ℝ)) s := fun _ _ _ _ ↦ by simp
  have hpsi_hol := holderOnWith_congr ((h1.add (holderOnWith_const_mul m hpow_hol)).sub hCsq)
    fun t _ ↦ (psi_def a m (upsilon a m t)).symm
  have hsqrt_lip : LipschitzOnWith 1 Real.sqrt (Ici (1 / 2 : ℝ)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
    have hsge : 1 ≤ Real.sqrt x + Real.sqrt y := by
      nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Real.sqrt_le_sqrt hx, Real.sqrt_le_sqrt hy]
    have hmul : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
      linear_combination Real.sq_sqrt (show 0 ≤ x by linarith [mem_Ici.mp hx]) -
        Real.sq_sqrt (show 0 ≤ y by linarith [mem_Ici.mp hy])
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    calc |Real.sqrt x - Real.sqrt y|
        ≤ |Real.sqrt x - Real.sqrt y| * (Real.sqrt x + Real.sqrt y) :=
          le_mul_of_one_le_right (abs_nonneg _) hsge
      _ = |x - y| := by
          rw [← abs_of_nonneg (by positivity : 0 ≤ Real.sqrt x + Real.sqrt y), ← abs_mul, hmul]
  have hg_left_eq : ∀ t ∈ Icc 0 δ, g t = Real.sqrt (psi a m (upsilon a m t)) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa [g, upsilon_zero ha0 ha1 hm, psi_zero_of_lt_one ha.2] using
        (hasDerivWithinAt_upsilon_zero_of_lt_one (m := m) ha01).derivWithin
          (hu 0 ⟨le_rfl, by positivity⟩)
    · have ht_ioo : t ∈ Ioo 0 (2 * tStar a m) := ⟨ht0, ht.2.trans_lt (by linarith)⟩
      dsimp only [g, s]
      rw [(differentiableAt_upsilon ha0 ha1 hm ht_ioo).hasDerivAt.hasDerivWithinAt.derivWithin
        (hu t (Ioo_subset_Icc_self ht_ioo))]
      exact deriv_upsilon_of_lt_tStar ha0 ha1 hm ⟨ht0, ht.2.trans_lt hδ_ts⟩
  have hC₁ : HolderOnWith (0 + ‖m‖₊ * (1 * L ^ (α : ℝ)) + Csq) α g (Icc 0 δ) := by
    refine HolderOnWith.of_dist_le fun t₁ ht₁ t₂ ht₂ ↦ ?_
    rw [hg_left_eq t₁ ht₁, hg_left_eq t₂ ht₂]
    have hd := lipschitzOnWith_iff_dist_le_mul.mp hsqrt_lip
      _ (hpsi_ge t₁ ht₁) _ (hpsi_ge t₂ ht₂)
    rw [NNReal.coe_one, one_mul] at hd
    exact hd.trans (hpsi_hol.dist_le ⟨ht₁.1, ht₁.2.trans (by linarith)⟩
      ⟨ht₂.1, ht₂.2.trans (by linarith)⟩)
  have hsub_mid : Icc (δ / 2) (tStar a m) ⊆ Ioo 0 (2 * tStar a m) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨C₂, hC₂_mid⟩ := holderOnWith_Icc_of_contDiffOn_one hα1
    ((((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp
      (contDiffOn_upsilon ha0 ha1 hm)).2.2).mono hsub_mid)
  have hC₂ : HolderOnWith C₂ α g (Icc (δ / 2) (tStar a m)) :=
    holderOnWith_congr hC₂_mid fun t ht ↦ by
      dsimp only [g, s]
      exact ((differentiableAt_upsilon ha0 ha1 hm
        (hsub_mid ht)).hasDerivAt.hasDerivWithinAt.derivWithin
        (hu t (Ioo_subset_Icc_self (hsub_mid ht)))).symm
  obtain ⟨Ch, hCh⟩ := holderOnWith_Icc_glue_two (half_pos hδ0).le (half_lt_self hδ0) hδ_ts.le
    (hg_cont.mono (Icc_subset_Icc_right (by linarith))) hC₁ hC₂
  have hg_symm : ∀ t ∈ s, g t = -g (2 * tStar a m - t) := fun t ht ↦ by
    have ht' : 2 * tStar a m - t ∈ s := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hd := ((hcd1.differentiableOn one_ne_zero (2 * tStar a m - t)
      ht').hasDerivWithinAt).comp t (((hasDerivAt_id t).const_sub
        (2 * tStar a m)).hasDerivWithinAt (s := s))
      (fun r (hr : r ∈ Icc 0 (2 * tStar a m)) ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩)
    have hfun : (upsilon a m ∘ fun r ↦ 2 * tStar a m - r) = upsilon a m :=
      funext (upsilon_symm a m)
    rw [hfun] at hd
    simpa [g] using hd.derivWithin (hu t ht)
  have hglobal := holderOnWith_symm_Icc hts.le (fun u hu v hv ↦ by
    rw [hg_symm u ⟨hts.le.trans hu.1, hu.2⟩, hg_symm v ⟨hts.le.trans hv.1, hv.2⟩, dist_neg_neg]) hCh
  refine isCkHolderOn1D_iff_isCkHolderOn.mp ⟨hcd1, 2 * Ch, ?_⟩
  simpa [iteratedDerivWithin_one] using hglobal

private lemma mul_psi_eq {a m y : ℝ} (hy : 0 < y) :
    y ^ (2 * (a - 1)) * psi a m y = m + y ^ (2 * (a - 1)) - y ^ (2 * a) := by
  rw [psi_def]
  have h1 : y ^ (2 * (a - 1)) * (1 + m * y ^ (2 * (1 - a)) - y ^ 2) =
      y ^ (2 * (a - 1)) + m * (y ^ (2 * (a - 1)) * y ^ (2 * (1 - a))) -
        y ^ (2 * (a - 1)) * y ^ 2 := by ring
  rw [h1, ← Real.rpow_add hy, show 2 * (a - 1) + 2 * (1 - a) = 0 by ring, Real.rpow_zero,
    mul_one, ← Real.rpow_natCast y 2, ← Real.rpow_add hy,
    show 2 * (a - 1) + ((2 : ℕ) : ℝ) = 2 * a by push_cast; ring]
  ring

private lemma hasDerivWithinAt_upsilon_rpow_of_one_lt {a m : ℝ} (ha : 1 < a) (hm : 0 < m) :
    HasDerivWithinAt (fun t ↦ upsilon a m t ^ a) (a * Real.sqrt m) (Ici 0) 0 ∧
      ∀ t ∈ Icc 0 (tStar a m), HasDerivWithinAt (fun s ↦ upsilon a m s ^ a)
        (a * Real.sqrt (m + upsilon a m t ^ (2 * (a - 1)) - upsilon a m t ^ (2 * a)))
        (Icc 0 (tStar a m)) t := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have ha1 : a ≠ 1 := ha.ne'
  have hm_adm : 1 < a → 0 ≤ m := fun _ ↦ hm.le
  have hts := tStar_pos ha0 ha1 hm_adm
  let w : ℝ → ℝ := fun t ↦ upsilon a m t ^ a
  let w' : ℝ → ℝ := fun t ↦
    a * Real.sqrt (m + upsilon a m t ^ (2 * (a - 1)) - upsilon a m t ^ (2 * a))
  have hw_ioo : ∀ t ∈ Ioo 0 (tStar a m), HasDerivAt w (w' t) t := fun t ht ↦ by
    have ht2 : t ∈ Ioo 0 (2 * tStar a m) := ⟨ht.1, by linarith [ht.2]⟩
    have hu : 0 < upsilon a m t := upsilon_pos ha0 ha1 hm_adm ht2
    have hd_u : HasDerivAt (upsilon a m) (Real.sqrt (psi a m (upsilon a m t))) t := by
      have hd := (differentiableAt_upsilon ha0 ha1 hm_adm ht2).hasDerivAt
      rwa [deriv_upsilon_of_lt_tStar ha0 ha1 hm_adm ht] at hd
    have hd_w := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hu.ne')).comp t hd_u
    refine hd_w.congr_deriv ?_
    have hsq1 : upsilon a m t ^ (a - 1) * Real.sqrt (psi a m (upsilon a m t)) =
        Real.sqrt (upsilon a m t ^ (2 * (a - 1)) * psi a m (upsilon a m t)) := by
      rw [← Real.sqrt_sq (Real.rpow_nonneg hu.le _), ← Real.sqrt_mul (sq_nonneg _),
        ← Real.rpow_natCast, ← Real.rpow_mul hu.le,
        show (a - 1) * (2 : ℕ) = 2 * (a - 1) by push_cast; ring]
    dsimp [w']; rw [mul_assoc, hsq1, mul_psi_eq hu]
  have hw_cont : ContinuousOn w (Icc 0 (2 * tStar a m)) :=
    (continuousOn_upsilon ha0 ha1 hm_adm).rpow_const fun _ _ ↦ Or.inr ha0.le
  have hw'_lim : Tendsto w' (𝓝[>] 0) (𝓝 (a * Real.sqrt m)) := by
    have hcont_f : ContinuousAt
        (fun y : ℝ ↦ a * Real.sqrt (m + y ^ (2 * (a - 1)) - y ^ (2 * a))) 0 :=
      (Real.continuous_sqrt.continuousAt.comp (((continuousAt_const.add
        (Real.continuousAt_rpow_const 0 _ (Or.inr (by linarith)))).sub
        (Real.continuousAt_rpow_const 0 _ (Or.inr (by positivity)))))).const_mul a
    simpa [w', Function.comp_def, Real.zero_rpow (by linarith : 2 * (a - 1) ≠ 0),
      Real.zero_rpow (by positivity : 2 * a ≠ 0)] using
      hcont_f.tendsto.comp (tendsto_upsilon_nhdsGT_zero ha0 ha1 hm_adm)
  have hw0_Ici : HasDerivWithinAt w (a * Real.sqrt m) (Ici 0) 0 := by
    refine hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun t ht ↦ (hw_ioo t ht).differentiableAt.differentiableWithinAt)
      ((hw_cont 0 ⟨le_rfl, by positivity⟩).mono fun _ h ↦ ⟨h.1.le, by linarith [h.2]⟩)
      (Ioo_mem_nhdsGT hts) ?_
    refine hw'_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hts] with t ht using (hw_ioo t ht).deriv.symm
  refine ⟨hw0_Ici, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simpa [w', upsilon_zero ha0 ha1 hm_adm, Real.zero_rpow (by linarith : 2 * (a - 1) ≠ 0),
      Real.zero_rpow (by positivity : 2 * a ≠ 0)] using hw0_Ici.mono Icc_subset_Ici_self
  rcases eq_or_lt_of_le ht.2 with rfl | ht2
  · have hts_mem : tStar a m ∈ Ioo 0 (2 * tStar a m) := ⟨hts, by linarith⟩
    have hd_u : HasDerivAt (upsilon a m) 0 (tStar a m) := by
      have hd := (differentiableAt_upsilon ha0 ha1 hm_adm hts_mem).hasDerivAt
      rwa [deriv_upsilon_tStar ha0 ha1 hm_adm] at hd
    have hd_w := (Real.hasDerivAt_rpow_const (p := a)
      (Or.inl (upsilon_pos ha0 ha1 hm_adm hts_mem).ne')).comp (tStar a m) hd_u
    have hw'_ts : w' (tStar a m) = 0 := by
      dsimp [w']
      rw [upsilon_tStar ha0 ha1 hm_adm, ← mul_psi_eq (yStar_pos ha0 ha1 hm_adm),
        psi_yStar_eq_zero ha0 ha1 hm_adm, mul_zero, Real.sqrt_zero, mul_zero]
    change HasDerivWithinAt w (w' (tStar a m)) (Icc 0 (tStar a m)) (tStar a m)
    rw [hw'_ts]
    simpa [w, Function.comp_def] using hd_w.hasDerivWithinAt (s := Icc 0 (tStar a m))
  · exact (hw_ioo t ⟨ht0, ht2⟩).hasDerivWithinAt

/-- Boundary asymptotic `lim_{t ↘ 0} Υ(t) / t^{1/a} = a^{1/a} m^{1/(2a)}` for `a > 1`, `m > 0`. -/
theorem tendsto_upsilon_div_rpow_of_one_lt {a m : ℝ} (ha : 1 < a) (hm : 0 < m) :
    Tendsto (fun t ↦ upsilon a m t / t ^ (1 / a)) (𝓝[>] 0)
      (𝓝 (a ^ (1 / a) * m ^ (1 / (2 * a)))) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hm_adm : 1 < a → 0 ≤ m := fun _ ↦ hm.le
  have hts := tStar_pos ha0 ha.ne' hm_adm
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp
    (hasDerivWithinAt_upsilon_rpow_of_one_lt ha hm).1).mono_left
    (nhdsWithin_mono 0 (s := Ioi 0) fun t ht ↦ ⟨ht.le, ht.ne'⟩)
  have hdiv : Tendsto (fun t ↦ upsilon a m t ^ a / t) (𝓝[>] 0) (𝓝 (a * Real.sqrt m)) := by
    refine hslope.congr fun t ↦ ?_
    simp [slope_def_field, upsilon_zero ha0 ha.ne' hm_adm, Real.zero_rpow ha0.ne']
  have hrpow : Tendsto (fun t ↦ (upsilon a m t ^ a / t) ^ (1 / a)) (𝓝[>] 0)
      (𝓝 ((a * Real.sqrt m) ^ (1 / a))) :=
    (Real.continuousAt_rpow_const _ (1 / a) (Or.inr (by positivity))).tendsto.comp hdiv
  have hrhs : (a * Real.sqrt m) ^ (1 / a) = a ^ (1 / a) * m ^ (1 / (2 * a)) := by
    rw [Real.mul_rpow ha0.le (Real.sqrt_nonneg m), Real.sqrt_eq_rpow, ← Real.rpow_mul hm.le]
    congr 2; ring
  rw [hrhs] at hrpow
  refine hrpow.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hts] with t ht
  have hu0 : 0 ≤ upsilon a m t := upsilon_nonneg ha0 ha.ne' hm_adm ⟨ht.1.le, by linarith [ht.2]⟩
  rw [Real.div_rpow (Real.rpow_nonneg hu0 _) ht.1.le, ← Real.rpow_mul hu0,
    mul_one_div_cancel ha0.ne', Real.rpow_one]

/-- Hölder regularity `Υ ∈ C^{1/a}([0, 2 t_*])` for `a > 1`, `m > 0`. -/
theorem isCkHolderOn_upsilon_of_one_lt {a m : ℝ} (ha : 1 < a) (hm : 0 < m) :
    IsCkHolderOn 0 ⟨1 / a, by positivity⟩ (upsilon a m) (Icc 0 (2 * tStar a m)) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hm_adm : 1 < a → 0 ≤ m := fun _ ↦ hm.le
  have hts := tStar_pos ha0 ha.ne' hm_adm
  let α : ℝ≥0 := ⟨1 / a, by positivity⟩
  have hα_coe : (α : ℝ) = 1 / a := rfl
  have hα1 : α ≤ 1 := NNReal.coe_le_coe.mp ((div_le_one ha0).mpr ha.le)
  let M : ℝ≥0 := (a * Real.sqrt (m + yStar a m ^ (2 * (a - 1)))).toNNReal
  have hlip : LipschitzOnWith M (fun t ↦ upsilon a m t ^ a) (Icc 0 (tStar a m)) := by
    refine (convex_Icc 0 (tStar a m)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (hasDerivWithinAt_upsilon_rpow_of_one_lt ha hm).2 fun t ht ↦ ?_
    have ht2 : t ∈ Icc 0 (2 * tStar a m) := ⟨ht.1, by linarith [ht.2]⟩
    have hu0 : 0 ≤ upsilon a m t := upsilon_nonneg ha0 ha.ne' hm_adm ht2
    have hle : m + upsilon a m t ^ (2 * (a - 1)) - upsilon a m t ^ (2 * a) ≤
        m + yStar a m ^ (2 * (a - 1)) := by
      have h1 := Real.rpow_le_rpow hu0 (upsilon_le_yStar ha0 ha.ne' hm_adm ht2)
        (by linarith : 0 ≤ 2 * (a - 1))
      have h2 := Real.rpow_nonneg hu0 (2 * a)
      linarith
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) ha0.le).trans
      (Real.le_coe_toNNReal _)
  have hrpow : HolderWith 1 α (fun y : ℝ ↦ ‖y‖ ^ (α : ℝ)) := TauCeti.holderWith_norm_rpow hα1
  have hhalf : HolderOnWith (1 * M ^ (α : ℝ)) α (upsilon a m) (Icc 0 (tStar a m)) := by
    have h0 := hrpow.comp_holderOnWith hlip.holderOnWith
    refine HolderOnWith.of_dist_le fun t₁ ht₁ t₂ ht₂ ↦ ?_
    have hrew : ∀ t ∈ Icc 0 (tStar a m),
        ‖upsilon a m t ^ a‖ ^ (α : ℝ) = upsilon a m t := fun t ht ↦ by
      have hu0 := upsilon_nonneg ha0 ha.ne' hm_adm ⟨ht.1, by linarith [ht.2]⟩
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hu0 _), ← Real.rpow_mul hu0, hα_coe,
        mul_one_div_cancel ha0.ne', Real.rpow_one]
    have hle := h0.dist_le ht₁ ht₂
    simp only [Function.comp_def] at hle
    rw [hrew t₁ ht₁, hrew t₂ ht₂] at hle
    simpa using hle
  have hfull := holderOnWith_symm_Icc hts.le (fun u _ v _ ↦ by
    rw [upsilon_symm a m u, upsilon_symm a m v]) hhalf
  refine isCkHolderOn1D_iff_isCkHolderOn.mp
    ⟨contDiffOn_zero.mpr (continuousOn_upsilon ha0 ha.ne' hm_adm), 2 * (1 * M ^ (α : ℝ)), ?_⟩
  rw [iteratedDerivWithin_zero]
  exact hfull

/-! #### Sharpness of Boundary Regularity on `[0, δ]` and `[0, 2 t_*]` -/

private lemma not_holderOnWith_Icc_of_tendsto_div_rpow {g : ℝ → ℝ} {δ β L : ℝ} {ξnn : ℝ≥0}
    (hδ : 0 < δ) (hβξ : β < (ξnn : ℝ)) (hL : L ≠ 0)
    (hlim : Tendsto (fun t ↦ (g t - g 0) / t ^ β) (𝓝[>] 0) (𝓝 L)) :
    ¬ ∃ C : ℝ≥0, HolderOnWith C ξnn g (Icc 0 δ) := by
  rintro ⟨C, hC⟩
  have hexp : 0 < (ξnn : ℝ) - β := sub_pos.mpr hβξ
  have hl : Tendsto (fun t ↦ |(g t - g 0) / t ^ β|) (𝓝[>] 0) (𝓝 |L|) := hlim.abs
  have hr : Tendsto (fun t : ℝ ↦ (C : ℝ) * t ^ ((ξnn : ℝ) - β)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_rpow_nhdsGT_zero hexp).const_mul (C : ℝ)
  have hle : |L| ≤ 0 := by
    refine le_of_tendsto_of_tendsto hl hr ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    have hdist := hC.dist_le ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, hδ.le⟩
    rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht.1] at hdist
    have htb : 0 < t ^ β := Real.rpow_pos_of_pos ht.1 β
    rw [abs_div, abs_of_pos htb, div_le_iff₀ htb]
    calc |g t - g 0| ≤ (C : ℝ) * t ^ (ξnn : ℝ) := hdist
      _ = (C : ℝ) * t ^ ((ξnn : ℝ) - β) * t ^ β := by
          rw [mul_assoc, ← Real.rpow_add ht.1, sub_add_cancel]
  exact hL (abs_nonpos_iff.mp hle)

private lemma not_holderOnWith_Icc_of_eventuallyEq_tendsto_div_rpow {g h : ℝ → ℝ}
    {δ β g₀ L : ℝ} {ξnn : ℝ≥0} (hδ : 0 < δ) (hβ0 : 0 ≤ β) (hβξ : β < (ξnn : ℝ)) (hL : L ≠ 0)
    (heq : ∀ᶠ t in 𝓝[>] 0, g t = h t) (hlim₀ : Tendsto h (𝓝[>] 0) (𝓝 g₀))
    (hlim : Tendsto (fun t ↦ (h t - g₀) / t ^ β) (𝓝[>] 0) (𝓝 L)) :
    ¬ ∃ C : ℝ≥0, HolderOnWith C ξnn g (Icc 0 δ) := by
  rintro ⟨C, hC⟩
  have hξnn_pos : 0 < ξnn := by rw [← NNReal.coe_pos]; linarith
  have hg_cont : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
    ((hC.continuousOn hξnn_pos) 0 ⟨le_rfl, hδ.le⟩).mono_left <| nhdsWithin_le_iff.mpr <| by
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ht using ⟨ht.1.le, ht.2.le⟩
  have hg₀ : g 0 = g₀ := tendsto_nhds_unique (hg_cont.congr' heq) hlim₀
  refine not_holderOnWith_Icc_of_tendsto_div_rpow hδ hβξ hL ?_ ⟨C, hC⟩
  exact hlim.congr' (heq.mono fun t ht ↦ by dsimp only; rw [ht, hg₀])

private lemma eventuallyEq_iteratedDerivWithin_upsilon_Icc {a m δ : ℝ} (ha0 : 0 < a) (ha1 : a ≠ 1)
    (hm : 1 < a → 0 ≤ m) (hδ : 0 < δ) {k : ℕ} (hk : k ≤ 2) :
    ∀ᶠ t in 𝓝[>] 0,
      iteratedDerivWithin k (upsilon a m) (Icc 0 δ) t = iteratedDeriv k (upsilon a m) t := by
  let d := min δ (2 * tStar a m)
  have hd0 : 0 < d := lt_min hδ (by positivity [tStar_pos ha0 ha1 hm])
  filter_upwards [Ioo_mem_nhdsGT hd0] with t ht
  have ht2 : t ∈ Ioo 0 (2 * tStar a m) := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  have hcd := (contDiffOn_upsilon ha0 ha1 hm).contDiffAt (Ioo_mem_nhds ht2.1 ht2.2)
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hδ)
    (hcd.of_le (by exact_mod_cast hk)) ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩

/-- Sharpness on `[0, δ]`: `Υ ∉ C^{2, ξ}([0, δ])` for `a ∈ (0, 1 / 2)`, `m ≠ 0`, `ξ > 1 - 2a`. -/
theorem not_isCkHolderOn_upsilon_of_lt_half_Icc {a m δ ξ : ℝ} (ha : a ∈ Ioo 0 (1 / 2))
    (hm : m ≠ 0) (hδ : 0 < δ) (hξ : 1 - 2 * a < ξ) (hξ0 : 0 ≤ ξ) :
    ¬ IsCkHolderOn 2 ⟨ξ, hξ0⟩ (upsilon a m) (Icc 0 δ) := by
  intro h
  have ha01 : a ∈ Ioo 0 1 := ⟨ha.1, ha.2.trans (by norm_num)⟩
  rcases lt_one_adm ha01 m with ⟨ha0, ha1, hm_adm⟩
  have hlim := tendsto_deriv_deriv_upsilon_div_rpow_of_lt_half (m := m) ha
  have hlim₀ : Tendsto (deriv (deriv (upsilon a m))) (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun t ↦ (deriv (deriv (upsilon a m)) t / t ^ (1 - 2 * a)) *
        t ^ (1 - 2 * a)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hlim.mul (tendsto_rpow_nhdsGT_zero (by linarith [ha.2] : 0 < 1 - 2 * a))
    refine hmul.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht.1 _).ne']
  have heq := (eventuallyEq_iteratedDerivWithin_upsilon_Icc ha0 ha1 hm_adm hδ le_rfl).mono
    fun t ht ↦ by simpa [iteratedDeriv_succ] using ht
  exact not_holderOnWith_Icc_of_eventuallyEq_tendsto_div_rpow hδ (by linarith [ha.2]) hξ
    (mul_ne_zero (show 1 - a ≠ 0 by linarith [ha.2]) hm) heq hlim₀ (by simpa using hlim)
    (isCkHolderOn1D_iff_isCkHolderOn.mpr h).2

/-- Sharpness: `Υ ∉ C^{2, ξ}([0, 2 t_*])` for `a ∈ (0, 1 / 2)`, `m ≠ 0`, `ξ > 1 - 2a`. -/
theorem not_isCkHolderOn_upsilon_of_lt_half {a m ξ : ℝ} (ha : a ∈ Ioo 0 (1 / 2))
    (hm : m ≠ 0) (hξ : 1 - 2 * a < ξ) (hξ0 : 0 ≤ ξ) :
    ¬ IsCkHolderOn 2 ⟨ξ, hξ0⟩ (upsilon a m) (Icc 0 (2 * tStar a m)) :=
  not_isCkHolderOn_upsilon_of_lt_half_Icc ha hm
    (mul_pos two_pos (tStar_pos ha.1 (by linarith [ha.2]) fun h ↦ by linarith [ha.2])) hξ hξ0

/-- Sharpness: `Υ ∉ C^ξ([0, δ])` for `a ∈ (0, 1 / 2)`, `m ≠ 0`, `ξ > 3 - 2a`. -/
theorem not_isFracContDiffOn_upsilon_of_lt_half_Icc {a m δ ξ : ℝ} (ha : a ∈ Ioo 0 (1 / 2))
    (hm : m ≠ 0) (hδ : 0 < δ) (hξ : 3 - 2 * a < ξ) :
    ¬ IsFracContDiffOn ξ (upsilon a m) (Icc 0 δ) := by
  intro h
  obtain ⟨α', hα', _, hhold⟩ := h.exists_isCkHolderOn1D_of_lt (k₀ := 2) (β₀ := 1 - 2 * a)
    (by linarith [ha.2]) (by linarith [ha.1]) (by push_cast; linarith)
  exact not_isCkHolderOn_upsilon_of_lt_half_Icc ha hm hδ hα' α'.coe_nonneg
    (isCkHolderOn1D_iff_isCkHolderOn.mp hhold)

/-- Sharpness: `Υ ∉ C^ξ([0, 2 t_*])` for `a ∈ (0, 1 / 2)`, `m ≠ 0`, `ξ > 3 - 2a`. -/
theorem not_isFracContDiffOn_upsilon_of_lt_half {a m ξ : ℝ} (ha : a ∈ Ioo 0 (1 / 2))
    (hm : m ≠ 0) (hξ : 3 - 2 * a < ξ) :
    ¬ IsFracContDiffOn ξ (upsilon a m) (Icc 0 (2 * tStar a m)) :=
  not_isFracContDiffOn_upsilon_of_lt_half_Icc ha hm
    (mul_pos two_pos (tStar_pos ha.1 (by linarith [ha.2]) fun h ↦ by linarith [ha.2])) hξ

/-- Sharpness on `[0, δ]`: `Υ ∉ C^{1, ξ}([0, δ])` for `a ∈ (1 / 2, 1)`, `m ≠ 0`, `ξ > 2(1-a)`. -/
theorem not_isCkHolderOn_upsilon_of_half_lt_lt_one_Icc {a m δ ξ : ℝ} (ha : a ∈ Ioo (1 / 2) 1)
    (hm : m ≠ 0) (hδ : 0 < δ) (hξ : 2 * (1 - a) < ξ) (hξ0 : 0 ≤ ξ) :
    ¬ IsCkHolderOn 1 ⟨ξ, hξ0⟩ (upsilon a m) (Icc 0 δ) := by
  intro h
  have ha01 : a ∈ Ioo 0 1 := ⟨by linarith [ha.1], ha.2⟩
  rcases lt_one_adm ha01 m with ⟨ha0, ha1, hm_adm⟩
  have hlim := tendsto_deriv_upsilon_sub_one_div_rpow_of_lt_one (m := m) ha01
  have hlim₀ : Tendsto (deriv (upsilon a m)) (𝓝[>] 0) (𝓝 1) := by
    have hadd : Tendsto (fun t ↦ ((deriv (upsilon a m) t - 1) / t ^ (2 * (1 - a))) *
        t ^ (2 * (1 - a)) + 1) (𝓝[>] 0) (𝓝 1) := by
      simpa using (hlim.mul
        (tendsto_rpow_nhdsGT_zero (by linarith [ha.2] : 0 < 2 * (1 - a)))).add_const 1
    refine hadd.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht.1 _).ne']; ring
  have heq := (eventuallyEq_iteratedDerivWithin_upsilon_Icc ha0 ha1 hm_adm hδ
    (by norm_num : 1 ≤ 2)).mono fun t ht ↦ by simpa [iteratedDeriv_succ] using ht
  exact not_holderOnWith_Icc_of_eventuallyEq_tendsto_div_rpow hδ (by linarith [ha.2]) hξ
    (div_ne_zero hm (by norm_num)) heq hlim₀ hlim
    (by simpa [iteratedDerivWithin_one] using (isCkHolderOn1D_iff_isCkHolderOn.mpr h).2)

/-- Sharpness: `Υ ∉ C^{1, ξ}([0, 2 t_*])` for `a ∈ (1 / 2, 1)`, `m ≠ 0`, `ξ > 2(1-a)`. -/
theorem not_isCkHolderOn_upsilon_of_half_lt_lt_one {a m ξ : ℝ} (ha : a ∈ Ioo (1 / 2) 1)
    (hm : m ≠ 0) (hξ : 2 * (1 - a) < ξ) (hξ0 : 0 ≤ ξ) :
    ¬ IsCkHolderOn 1 ⟨ξ, hξ0⟩ (upsilon a m) (Icc 0 (2 * tStar a m)) :=
  not_isCkHolderOn_upsilon_of_half_lt_lt_one_Icc ha hm
    (mul_pos two_pos (tStar_pos (by linarith [ha.1]) ha.2.ne fun h ↦ by linarith [ha.2])) hξ hξ0

/-- Sharpness: `Υ ∉ C^ξ([0, δ])` for `a ∈ (1 / 2, 1)`, `m ≠ 0`, `ξ > 3 - 2a`. -/
theorem not_isFracContDiffOn_upsilon_of_half_lt_lt_one_Icc {a m δ ξ : ℝ} (ha : a ∈ Ioo (1 / 2) 1)
    (hm : m ≠ 0) (hδ : 0 < δ) (hξ : 3 - 2 * a < ξ) :
    ¬ IsFracContDiffOn ξ (upsilon a m) (Icc 0 δ) := by
  intro h
  obtain ⟨α', hα', _, hhold⟩ := h.exists_isCkHolderOn1D_of_lt (k₀ := 1) (β₀ := 2 * (1 - a))
    (by linarith [ha.2]) (by linarith [ha.1]) (by push_cast; linarith)
  exact not_isCkHolderOn_upsilon_of_half_lt_lt_one_Icc ha hm hδ hα' α'.coe_nonneg
    (isCkHolderOn1D_iff_isCkHolderOn.mp hhold)

/-- Sharpness: `Υ ∉ C^ξ([0, 2 t_*])` for `a ∈ (1 / 2, 1)`, `m ≠ 0`, `ξ > 3 - 2a`. -/
theorem not_isFracContDiffOn_upsilon_of_half_lt_lt_one {a m ξ : ℝ} (ha : a ∈ Ioo (1 / 2) 1)
    (hm : m ≠ 0) (hξ : 3 - 2 * a < ξ) :
    ¬ IsFracContDiffOn ξ (upsilon a m) (Icc 0 (2 * tStar a m)) :=
  not_isFracContDiffOn_upsilon_of_half_lt_lt_one_Icc ha hm
    (mul_pos two_pos (tStar_pos (by linarith [ha.1]) ha.2.ne fun h ↦ by linarith [ha.2])) hξ

/-- Sharpness on `[0, δ]`: `Υ ∉ C^{0, ξ}([0, δ])` for `a > 1`, `m > 0`, `ξ > 1 / a`. -/
theorem not_isCkHolderOn_upsilon_of_one_lt_Icc {a m δ ξ : ℝ} (ha : 1 < a) (hm : 0 < m)
    (hδ : 0 < δ) (hξ : 1 / a < ξ) (hξ0 : 0 ≤ ξ) :
    ¬ IsCkHolderOn 0 ⟨ξ, hξ0⟩ (upsilon a m) (Icc 0 δ) := by
  intro h
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hlim := tendsto_upsilon_div_rpow_of_one_lt ha hm
  have hL : a ^ (1 / a) * m ^ (1 / (2 * a)) ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos ha0 _).ne' (Real.rpow_pos_of_pos hm _).ne'
  refine not_holderOnWith_Icc_of_tendsto_div_rpow (g := upsilon a m) hδ
    (ξnn := ⟨ξ, hξ0⟩) hξ hL ?_ ?_
  · simpa [upsilon_zero ha0 ha.ne' (fun _ ↦ hm.le)] using hlim
  · simpa [iteratedDerivWithin_zero] using (isCkHolderOn1D_iff_isCkHolderOn.mpr h).2

/-- Sharpness: `Υ ∉ C^{0, ξ}([0, 2 t_*])` for `a > 1`, `m > 0`, `ξ > 1 / a`. -/
theorem not_isCkHolderOn_upsilon_of_one_lt {a m ξ : ℝ} (ha : 1 < a) (hm : 0 < m)
    (hξ : 1 / a < ξ) (hξ0 : 0 ≤ ξ) :
    ¬ IsCkHolderOn 0 ⟨ξ, hξ0⟩ (upsilon a m) (Icc 0 (2 * tStar a m)) :=
  not_isCkHolderOn_upsilon_of_one_lt_Icc ha hm
    (by positivity [tStar_pos (m := m) (zero_lt_one.trans ha) ha.ne' (fun _ ↦ hm.le)]) hξ hξ0

/-- Sharpness: `Υ ∉ C^ξ([0, δ])` for `a > 1`, `m > 0`, `ξ > 1 / a`. -/
theorem not_isFracContDiffOn_upsilon_of_one_lt_Icc {a m δ ξ : ℝ} (ha : 1 < a) (hm : 0 < m)
    (hδ : 0 < δ) (hξ : 1 / a < ξ) :
    ¬ IsFracContDiffOn ξ (upsilon a m) (Icc 0 δ) := by
  intro h
  have ha0 : 0 < a := zero_lt_one.trans ha
  obtain ⟨α', hα', _, hhold⟩ := h.exists_isCkHolderOn1D_of_lt (k₀ := 0) (β₀ := 1 / a)
    (by positivity) ((div_lt_one ha0).mpr ha) (by simpa using hξ)
  exact not_isCkHolderOn_upsilon_of_one_lt_Icc ha hm hδ hα' α'.coe_nonneg
    (isCkHolderOn1D_iff_isCkHolderOn.mp hhold)

/-- Sharpness: `Υ ∉ C^ξ([0, 2 t_*])` for `a > 1`, `m > 0`, `ξ > 1 / a`. -/
theorem not_isFracContDiffOn_upsilon_of_one_lt {a m ξ : ℝ} (ha : 1 < a) (hm : 0 < m)
    (hξ : 1 / a < ξ) :
    ¬ IsFracContDiffOn ξ (upsilon a m) (Icc 0 (2 * tStar a m)) :=
  not_isFracContDiffOn_upsilon_of_one_lt_Icc ha hm
    (by positivity [tStar_pos (m := m) (zero_lt_one.trans ha) ha.ne' (fun _ ↦ hm.le)]) hξ

end Papers.arxiv_2203_11663
