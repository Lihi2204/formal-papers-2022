module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo R. Ferreira, "A note on forward
   iteration of inner functions", arXiv:2206.00374 (v1), https://arxiv.org/abs/2206.00374, DOI:
   https://doi.org/10.1112/blms.12779. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.InnerSubordination

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.Montel.Basic

/-!
# Forward Iteration of Holomorphic Self-Maps and Inner Functions on the Unit Disc

Formalization of `\label{sec:inner}` and the boundary-limit identity of
G. R. Ferreira, *A note on forward iteration of inner functions* (`arXiv:2206.00374`), together
with `\label{thmout:class}` (from Benini–Evdoridou–Fagella–Rippon–Stallard) and a compiling
counterexample documenting the missing non-constancy hypothesis in `\label{thmout:class}` as stated
in the paper.

## Overview of results

1. **Forward composition operator**: `Papers.arxiv_2206_00374.forwardComp` on raw functions `ℕ → ℂ
   → ℂ` and its
   bundled `HInftyBanachAlg (Metric.ball (0 : ℂ) 1)` counterpart
   `Papers.arxiv_2206_00374.forwardCompHInfty`
   for sequences of origin-fixing disc self-maps (with `forwardComp_def`, `forwardComp_zero`,
   `forwardComp_succ`, `forwardComp_shift`, `forwardComp_eq_comp`, and preservation of holomorphy,
   disc self-mapping, and innerness).
2. **Schwarz--Pick origin distortion**:
   `Papers.arxiv_2206_00374.schwarzPick_lower_estimate`, recalled from
   `Complex.norm_ge_mul_one_sub_of_mapsTo_ball_zero` in
   `PaperLib.Analysis.Complex.InnerSubordination`.
3. **Non-constancy criterion and erratum counterexample**:
   - `Papers.arxiv_2206_00374.exists_counterexample_thmout_class`: disproves the literal statement
     of
     `\label{thmout:class}` when a step map vanishes identically (`f 0 = 0`, `f (n + 1) = id`).
   - `Papers.arxiv_2206_00374.summable_one_sub_norm_deriv_zero_of_not_const`: unconditional
     forward implication
     (non-constant limit implies `∑ (1 - ‖f_n'(0)‖) < ∞`).
   - `Papers.arxiv_2206_00374.not_const_iff_summable_one_sub_norm_deriv_zero`: sharp repaired
     equivalence under
     the hypothesis that no step map `f_n` vanishes identically on `B(0, 1)`.
4. **Inner-limit dichotomy**:
   `Papers.arxiv_2206_00374.forwardComp_inner_dichotomy` and
   `Papers.arxiv_2206_00374.isInnerElement_of_tendstoLocallyUniformlyOn_forwardCompHInfty` — any
   locally uniform
   limit on `B(0, 1)` of forward compositions of origin-fixing inner functions is either constant
   zero or an inner function, and the latter holds if and only if
   `Summable (fun n ↦ 1 - ‖deriv (bcfZeroExtend (f n).1) 0‖)`.
5. **Boundary ratio convergence**:
   `Papers.arxiv_2206_00374.ae_tendsto_radialBoundaryValue_div_toCircle_one` — if origin-fixing
   inner functions
   `f_n` satisfy `f_n'(0) > 0` and their forward compositions converge locally uniformly to a
   non-constant limit, then `f_n^*(e^{2πit}) / e^{2πit} → 1` for almost every `t ∈ 𝕋`. Proved
   directly under standard Lean axioms via `dslope`, the $L^2(\mathbb{T})$ mean-value identity,
   and Tonelli's
   theorem.

## Main declarations

- `Papers.arxiv_2206_00374.forwardComp`, `Papers.arxiv_2206_00374.forwardComp_def`,
  `Papers.arxiv_2206_00374.forwardComp_zero`,
  `Papers.arxiv_2206_00374.forwardComp_succ`, `Papers.arxiv_2206_00374.forwardComp_eq_comp`,
  `Papers.arxiv_2206_00374.forwardComp_shift`.
- `Papers.arxiv_2206_00374.forwardCompHInfty`, `Papers.arxiv_2206_00374.forwardCompHInfty_def`,
  `Papers.arxiv_2206_00374.coe_forwardCompHInfty_apply`,
  `Papers.arxiv_2206_00374.isInnerElement_forwardCompHInfty`.
- `Papers.arxiv_2206_00374.exists_counterexample_thmout_class`,
  `Papers.arxiv_2206_00374.summable_one_sub_norm_deriv_zero_of_not_const`,
  `Papers.arxiv_2206_00374.not_const_iff_summable_one_sub_norm_deriv_zero`.
- `Papers.arxiv_2206_00374.schwarzPick_lower_estimate`.
- `Papers.arxiv_2206_00374.isInnerElement_of_tendstoLocallyUniformlyOn_forwardCompHInfty`,
  `Papers.arxiv_2206_00374.forwardComp_inner_dichotomy`.
- `Papers.arxiv_2206_00374.ae_tendsto_radialBoundaryValue_div_toCircle_one`.

## Source correspondence

- `main.tex`:
  - `\label{lem:estimates}` (lines 146–150):
    `Papers.arxiv_2206_00374.schwarzPick_lower_estimate` (recalled from
    `Complex.norm_ge_mul_one_sub_of_mapsTo_ball_zero` in
    `PaperLib.Analysis.Complex.InnerSubordination`).
  - `\label{thmout:class}` (lines 94–99): counterexample
    `Papers.arxiv_2206_00374.exists_counterexample_thmout_class`, unconditional forward direction
    `Papers.arxiv_2206_00374.summable_one_sub_norm_deriv_zero_of_not_const`, and sharp repaired
    equivalence
    `Papers.arxiv_2206_00374.not_const_iff_summable_one_sub_norm_deriv_zero`.
  - `\label{thm:inner}` (lines 106–109, proof lines 151–185):
    `Papers.arxiv_2206_00374.forwardComp_inner_dichotomy` and
    `Papers.arxiv_2206_00374.isInnerElement_of_tendstoLocallyUniformlyOn_forwardCompHInfty`.
  - `\label{lem:id}` (lines 228–241):
    `Papers.arxiv_2206_00374.ae_tendsto_radialBoundaryValue_div_toCircle_one`.

## Formalization Notes

Item `\label{thmout:class}` (`main.tex`, lines 94–99) omits
the hypothesis that each step map `f_n` is non-constant: taking `f 0 = fun _ ↦ 0` and
`f (n + 1) = id` gives holomorphic self-maps of `B(0, 1)` fixing `0` whose forward compositions
are identically `0` (hence converge locally uniformly to the constant map `0`), even though
`∑ (1 - ‖f_n'(0)‖) = 1 < +∞`. See `Papers.arxiv_2206_00374.exists_counterexample_thmout_class` for
the
counterexample and `Papers.arxiv_2206_00374.not_const_iff_summable_one_sub_norm_deriv_zero` for
the sharp
repaired equivalence.
-/

@[expose] public section

open Complex PaperLib.Complex Set Metric Filter MeasureTheory BoundedContinuousFunction
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Papers.arxiv_2206_00374

/-! ### Forward composition operators on the unit disc and on $H^\infty_b(B(0, 1))$ -/

section ForwardComp

/-- Forward composition of a sequence of planar maps `f : ℕ → ℂ → ℂ`:
`forwardComp f 0 = f 0` and `forwardComp f (n + 1) = f (n + 1) ∘ forwardComp f n`. -/
def forwardComp (f : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => f 0
  | n + 1 => f (n + 1) ∘ forwardComp f n

/-- Explicit recursive specification of `Papers.arxiv_2206_00374.forwardComp`. -/
theorem forwardComp_def (f : ℕ → ℂ → ℂ) (n : ℕ) :
    forwardComp f n = Nat.rec (f 0) (fun k acc ↦ f (k + 1) ∘ acc) n := by
  induction n with
  | zero => rfl
  | succ k ih => change f (k + 1) ∘ forwardComp f k = _; rw [ih]

@[simp, grind =]
theorem forwardComp_zero (f : ℕ → ℂ → ℂ) (z : ℂ) : forwardComp f 0 z = f 0 z := rfl

@[simp, grind =]
theorem forwardComp_succ (f : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) :
    forwardComp f (n + 1) z = f (n + 1) (forwardComp f n z) := rfl

/-- Function-level step composition formula for `Papers.arxiv_2206_00374.forwardComp`. -/
theorem forwardComp_eq_comp (f : ℕ → ℂ → ℂ) (n : ℕ) :
    forwardComp f (n + 1) = f (n + 1) ∘ forwardComp f n := rfl

/-- Tail-splitting identity for forward compositions:
`forwardComp f (N + 1 + k) = forwardComp (fun j ↦ f (N + 1 + j)) k ∘ forwardComp f N`. -/
theorem forwardComp_shift (f : ℕ → ℂ → ℂ) (N k : ℕ) :
    forwardComp f (N + 1 + k) =
      forwardComp (fun j ↦ f (N + 1 + j)) k ∘ forwardComp f N := by
  induction k with
  | zero => rfl
  | succ m ih =>
    funext z
    change f (N + 1 + m + 1) (forwardComp f (N + 1 + m) z) =
      f (N + 1 + (m + 1)) (forwardComp (fun j ↦ f (N + 1 + j)) m (forwardComp f N z))
    rw [ih, Function.comp_apply, Nat.add_assoc]

private lemma mapsTo_forwardComp {f : ℕ → ℂ → ℂ} {s : Set ℂ}
    (hmaps : ∀ n, MapsTo (f n) s s) (n : ℕ) :
    MapsTo (forwardComp f n) s s := by
  induction n with
  | zero => exact hmaps 0
  | succ k ih => exact (hmaps (k + 1)).comp ih

private lemma differentiableOn_forwardComp {f : ℕ → ℂ → ℂ} {s : Set ℂ}
    (hdiff : ∀ n, DifferentiableOn ℂ (f n) s) (hmaps : ∀ n, MapsTo (f n) s s) (n : ℕ) :
    DifferentiableOn ℂ (forwardComp f n) s := by
  induction n with
  | zero => exact hdiff 0
  | succ k ih => exact (hdiff (k + 1)).comp ih (mapsTo_forwardComp hmaps k)

private lemma forwardComp_zero_apply {f : ℕ → ℂ → ℂ} (hf0 : ∀ n, f n 0 = 0) (n : ℕ) :
    forwardComp f n 0 = 0 := by
  induction n with
  | zero => exact hf0 0
  | succ k ih => rw [forwardComp_succ, ih, hf0]

private lemma deriv_forwardComp_zero {f : ℕ → ℂ → ℂ}
    (hdiff : ∀ n, DifferentiableOn ℂ (f n) (ball (0 : ℂ) 1))
    (hmaps : ∀ n, MapsTo (f n) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hf0 : ∀ n, f n 0 = 0) (n : ℕ) :
    deriv (forwardComp f n) 0 = ∏ k ∈ Finset.range (n + 1), deriv (f k) 0 := by
  induction n with
  | zero => simp [forwardComp]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hcomp : forwardComp f (k + 1) = f (k + 1) ∘ forwardComp f k := rfl
    have h1 : DifferentiableAt ℂ (f (k + 1)) (forwardComp f k 0) := by
      rw [forwardComp_zero_apply hf0 k]
      exact (hdiff (k + 1)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have h2 : DifferentiableAt ℂ (forwardComp f k) 0 :=
      (differentiableOn_forwardComp hdiff hmaps k).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    rw [hcomp, deriv_comp 0 h1 h2, forwardComp_zero_apply hf0 k, mul_comm]

/-- Bundled forward composition in `HInftyBanachAlg (Metric.ball (0 : ℂ) 1)` for a sequence of
contractive origin-fixing elements `f : ℕ → HInftyBanachAlg (Metric.ball (0 : ℂ) 1)`. -/
noncomputable def forwardCompHInfty (f : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1))
    (hnorm : ∀ n, ‖f n‖ ≤ 1) (hf0 : ∀ n, (f n).1 ⟨0, mem_ball_self zero_lt_one⟩ = 0) (n : ℕ) :
    HInftyBanachAlg (ball (0 : ℂ) 1) :=
  (Nat.rec
    (motive := fun _ ↦ {g : HInftyBanachAlg (ball (0 : ℂ) 1) //
      ‖g‖ ≤ 1 ∧ g.1 ⟨0, mem_ball_self zero_lt_one⟩ = 0})
    ⟨f 0, hnorm 0, hf0 0⟩
    (fun k prev ↦
      let hmaps := mapsTo_ball_of_norm_le_one_apply_zero prev.2.1 prev.2.2
      ⟨compHInfty (f (k + 1)) prev.1 hmaps,
        (norm_compHInfty_le _ _ _).trans (hnorm (k + 1)),
        by
          rw [coe_compHInfty_apply]
          have h0 : (⟨prev.1.1 ⟨0, mem_ball_self zero_lt_one⟩,
              hmaps ⟨0, mem_ball_self zero_lt_one⟩⟩ : ball (0 : ℂ) 1) =
              ⟨0, mem_ball_self zero_lt_one⟩ := Subtype.ext prev.2.2
          rw [h0, hf0]⟩)
    n).1

/-- Norm bound `‖forwardCompHInfty f hnorm hf0 n‖ ≤ 1`. -/
theorem norm_forwardCompHInfty_le_one (f : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1))
    (hnorm : ∀ n, ‖f n‖ ≤ 1) (hf0 : ∀ n, (f n).1 ⟨0, mem_ball_self zero_lt_one⟩ = 0) (n : ℕ) :
    ‖forwardCompHInfty f hnorm hf0 n‖ ≤ 1 :=
  (Nat.rec
    (motive := fun _ ↦ {g : HInftyBanachAlg (ball (0 : ℂ) 1) //
      ‖g‖ ≤ 1 ∧ g.1 ⟨0, mem_ball_self zero_lt_one⟩ = 0})
    ⟨f 0, hnorm 0, hf0 0⟩
    (fun k prev ↦
      let hmaps := mapsTo_ball_of_norm_le_one_apply_zero prev.2.1 prev.2.2
      ⟨compHInfty (f (k + 1)) prev.1 hmaps,
        (norm_compHInfty_le _ _ _).trans (hnorm (k + 1)),
        by
          rw [coe_compHInfty_apply]
          have h0 : (⟨prev.1.1 ⟨0, mem_ball_self zero_lt_one⟩,
              hmaps ⟨0, mem_ball_self zero_lt_one⟩⟩ : ball (0 : ℂ) 1) =
              ⟨0, mem_ball_self zero_lt_one⟩ := Subtype.ext prev.2.2
          rw [h0, hf0]⟩)
    n).2.1

/-- Origin preservation `(forwardCompHInfty f hnorm hf0 n) 0 = 0`. -/
theorem coe_forwardCompHInfty_zero_apply (f : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1))
    (hnorm : ∀ n, ‖f n‖ ≤ 1) (hf0 : ∀ n, (f n).1 ⟨0, mem_ball_self zero_lt_one⟩ = 0) (n : ℕ) :
    (forwardCompHInfty f hnorm hf0 n).1 ⟨0, mem_ball_self zero_lt_one⟩ = 0 :=
  (Nat.rec
    (motive := fun _ ↦ {g : HInftyBanachAlg (ball (0 : ℂ) 1) //
      ‖g‖ ≤ 1 ∧ g.1 ⟨0, mem_ball_self zero_lt_one⟩ = 0})
    ⟨f 0, hnorm 0, hf0 0⟩
    (fun k prev ↦
      let hmaps := mapsTo_ball_of_norm_le_one_apply_zero prev.2.1 prev.2.2
      ⟨compHInfty (f (k + 1)) prev.1 hmaps,
        (norm_compHInfty_le _ _ _).trans (hnorm (k + 1)),
        by
          rw [coe_compHInfty_apply]
          have h0 : (⟨prev.1.1 ⟨0, mem_ball_self zero_lt_one⟩,
              hmaps ⟨0, mem_ball_self zero_lt_one⟩⟩ : ball (0 : ℂ) 1) =
              ⟨0, mem_ball_self zero_lt_one⟩ := Subtype.ext prev.2.2
          rw [h0, hf0]⟩)
    n).2.2

/-- Explicit recursive specification of `Papers.arxiv_2206_00374.forwardCompHInfty`. -/
theorem forwardCompHInfty_def (f : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1))
    (hnorm : ∀ n, ‖f n‖ ≤ 1) (hf0 : ∀ n, (f n).1 ⟨0, mem_ball_self zero_lt_one⟩ = 0) (n : ℕ) :
    forwardCompHInfty f hnorm hf0 (n + 1) =
      compHInfty (f (n + 1)) (forwardCompHInfty f hnorm hf0 n)
        (mapsTo_ball_of_norm_le_one_apply_zero
          (norm_forwardCompHInfty_le_one f hnorm hf0 n)
          (coe_forwardCompHInfty_zero_apply f hnorm hf0 n)) := rfl

@[simp, grind =]
theorem forwardCompHInfty_zero (f : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1))
    (hnorm : ∀ n, ‖f n‖ ≤ 1) (hf0 : ∀ n, (f n).1 ⟨0, mem_ball_self zero_lt_one⟩ = 0) :
    forwardCompHInfty f hnorm hf0 0 = f 0 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2206_00374.forwardCompHInfty` agrees with
`Papers.arxiv_2206_00374.forwardComp` on the
zero-extensions `bcfZeroExtend (f k).1`. -/
@[simp, grind =]
theorem coe_forwardCompHInfty_apply (f : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1))
    (hnorm : ∀ n, ‖f n‖ ≤ 1) (hf0 : ∀ n, (f n).1 ⟨0, mem_ball_self zero_lt_one⟩ = 0)
    (n : ℕ) (z : ball (0 : ℂ) 1) :
    (forwardCompHInfty f hnorm hf0 n).1 z =
      forwardComp (fun k ↦ bcfZeroExtend (f k).1) n z.1 := by
  induction n with
  | zero =>
    rw [forwardCompHInfty_zero, forwardComp_zero, bcfZeroExtend_of_mem _ z.2]
  | succ k ih =>
    rw [forwardCompHInfty_def, coe_compHInfty_apply, forwardComp_succ, ← ih,
      bcfZeroExtend_of_mem (f (k + 1)).1]

/-- Zero-extension of `Papers.arxiv_2206_00374.forwardCompHInfty` agrees on `B(0, 1)` with
`Papers.arxiv_2206_00374.forwardComp`
of the zero-extensions. -/
theorem bcfZeroExtend_forwardCompHInfty_of_mem (f : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1))
    (hnorm : ∀ n, ‖f n‖ ≤ 1) (hf0 : ∀ n, (f n).1 ⟨0, mem_ball_self zero_lt_one⟩ = 0)
    (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bcfZeroExtend (forwardCompHInfty f hnorm hf0 n).1 z =
      forwardComp (fun k ↦ bcfZeroExtend (f k).1) n z := by
  rw [bcfZeroExtend_of_mem _ hz, coe_forwardCompHInfty_apply]

/-- Every finite forward composition of origin-fixing inner elements is again an inner element. -/
theorem isInnerElement_forwardCompHInfty {f : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hf_in : ∀ n, IsInnerElement (f n))
    (hf0 : ∀ n, (f n).1 ⟨0, mem_ball_self zero_lt_one⟩ = 0) (n : ℕ) :
    IsInnerElement (forwardCompHInfty f (fun k ↦ (hf_in k).1) hf0 n) := by
  induction n with
  | zero => exact hf_in 0
  | succ k ih =>
    rw [forwardCompHInfty_def]
    exact IsInnerElement.comp (hf_in (k + 1)) ih (coe_forwardCompHInfty_zero_apply f _ hf0 k)

end ForwardComp

/-! ### Private analytic helpers for products, Montel extraction, and non-constancy -/

section PrivateHelpers

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finset.prod_insert hxs]
    have hx0 := ha0 x (Finset.mem_insert_self x s)
    have hx1 := ha1 x (Finset.mem_insert_self x s)
    have hs_ih := ih (fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi))
    have hsum_nn := Finset.sum_nonneg fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma exists_tail_sum_lt {a : ℕ → ℝ} (ha_nn : ∀ n, 0 ≤ a n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∑' k : ℕ, a (N + 1 + k) < ε := by
  have htend : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, a (k + N)) atTop (𝓝 0) :=
    tendsto_sum_nat_add a
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨M, ?_⟩
  have hge := hM (M + 1) (Nat.le_succ M)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k ↦ ha_nn (k + (M + 1)))] at hge
  convert hge using 1
  exact tsum_congr fun k ↦ congrArg a (by omega)

private lemma norm_forwardComp_le_norm {f : ℕ → ℂ → ℂ}
    (hdiff : ∀ n, DifferentiableOn ℂ (f n) (ball (0 : ℂ) 1))
    (hmaps : ∀ n, MapsTo (f n) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hf0 : ∀ n, f n 0 = 0) (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖forwardComp f n z‖ ≤ ‖z‖ := by
  have hclosed : MapsTo (forwardComp f n) (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) :=
    (mapsTo_forwardComp hmaps n).mono_right ball_subset_closedBall
  exact Complex.norm_le_norm_of_mapsTo_ball (differentiableOn_forwardComp hdiff hmaps n)
    hclosed (forwardComp_zero_apply hf0 n) (mem_ball_zero_iff.mp hz)

private lemma norm_forwardComp_le_prod {f : ℕ → ℂ → ℂ}
    (hdiff : ∀ n, DifferentiableOn ℂ (f n) (ball (0 : ℂ) 1))
    (hmaps : ∀ n, MapsTo (f n) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hf0 : ∀ n, f n 0 = 0) (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖forwardComp f n z‖ ≤
      ‖z‖ * ∏ k ∈ Finset.range (n + 1), (1 - ((1 - ‖z‖) / 2) * (1 - ‖deriv (f k) 0‖)) := by
  induction n with
  | zero =>
    rw [Finset.prod_range_one, forwardComp_zero]
    exact norm_le_mul_one_sub_of_mapsTo_ball_zero (hdiff 0) (hmaps 0) (hf0 0) hz
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, forwardComp_succ]
    set w : ℂ := forwardComp f k z
    have hw_mem : w ∈ ball (0 : ℂ) 1 := mapsTo_forwardComp hmaps k hz
    have hw_le : ‖w‖ ≤ ‖z‖ := norm_forwardComp_le_norm hdiff hmaps hf0 k hz
    have hstep := norm_le_mul_one_sub_of_mapsTo_ball_zero (hdiff (k + 1)) (hmaps (k + 1))
      (hf0 (k + 1)) hw_mem
    have hlam : ‖deriv (f (k + 1)) 0‖ ≤ 1 :=
      norm_deriv_zero_le_one_of_mapsTo_ball (hdiff (k + 1)) (hmaps (k + 1)) (hf0 (k + 1))
    have hfac_mono : 1 - ((1 - ‖w‖) / 2) * (1 - ‖deriv (f (k + 1)) 0‖) ≤
        1 - ((1 - ‖z‖) / 2) * (1 - ‖deriv (f (k + 1)) 0‖) := by
      have h1 : (1 - ‖z‖) / 2 ≤ (1 - ‖w‖) / 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hlam)
      linarith
    have hfac_nn : 0 ≤ 1 - ((1 - ‖z‖) / 2) * (1 - ‖deriv (f (k + 1)) 0‖) := by
      have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have h1 : (1 - ‖z‖) / 2 ≤ 1 / 2 := by linarith [norm_nonneg z]
      have h2 : 1 - ‖deriv (f (k + 1)) 0‖ ≤ 1 := by linarith [norm_nonneg (deriv (f (k + 1)) 0)]
      nlinarith [sub_nonneg.mpr hlam, sub_pos.mpr hz_lt]
    exact hstep.trans ((mul_le_mul_of_nonneg_left hfac_mono (norm_nonneg w)).trans
      (mul_le_mul_of_nonneg_right ih hfac_nn))

private lemma exists_tail_montel_limit {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ}
    (hdiff : ∀ n, DifferentiableOn ℂ (f n) (ball (0 : ℂ) 1))
    (hmaps : ∀ n, MapsTo (f n) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hf0 : ∀ n, f n 0 = 0)
    (hlim : TendstoLocallyUniformlyOn (forwardComp f) F atTop (ball (0 : ℂ) 1))
    (N : ℕ) {c : ℝ}
    (hprod_ge : ∀ m : ℕ, c ≤ ∏ k ∈ Finset.range (m + 1), ‖deriv (f (N + 1 + k)) 0‖) :
    ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (ball (0 : ℂ) 1) ∧
      MapsTo H (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      H 0 = 0 ∧
      c ≤ ‖deriv H 0‖ ∧
      ∀ z ∈ ball (0 : ℂ) 1, F z = H (forwardComp f N z) := by
  let g : ℕ → ℂ → ℂ := fun j ↦ f (N + 1 + j)
  have hg_diff : ∀ j, DifferentiableOn ℂ (g j) (ball (0 : ℂ) 1) := fun j ↦ hdiff (N + 1 + j)
  have hg_maps : ∀ j, MapsTo (g j) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun j ↦ hmaps (N + 1 + j)
  have hg0 : ∀ j, g j 0 = 0 := fun j ↦ hf0 (N + 1 + j)
  have hH_diff : ∀ k, DifferentiableOn ℂ (forwardComp g k) (ball (0 : ℂ) 1) :=
    differentiableOn_forwardComp hg_diff hg_maps
  have hH_lb : TauCeti.IsLocallyBoundedOn (forwardComp g) (ball (0 : ℂ) 1) :=
    TauCeti.isLocallyBoundedOn_of_forall_norm_le (C := 1) fun k z hz ↦
      (mem_ball_zero_iff.mp (mapsTo_forwardComp hg_maps k hz)).le
  obtain ⟨φ, H, hφ_mono, hH_hol, hH_conv⟩ :=
    TauCeti.montel isOpen_ball hH_diff hH_lb
  have hH0 : H 0 = 0 := by
    have ht := hH_conv.tendsto_at (mem_ball_self zero_lt_one)
    have hconst : (fun k ↦ forwardComp g (φ k) 0) = fun _ ↦ (0 : ℂ) :=
      funext fun k ↦ forwardComp_zero_apply hg0 (φ k)
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hH_maps : MapsTo H (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro w hw
    have hnorm_le : ‖H w‖ ≤ ‖w‖ := by
      have ht := (hH_conv.tendsto_at hw).norm
      exact le_of_tendsto ht (Eventually.of_forall fun k ↦
        norm_forwardComp_le_norm hg_diff hg_maps hg0 (φ k) hw)
    exact mem_ball_zero_iff.mpr (hnorm_le.trans_lt (mem_ball_zero_iff.mp hw))
  have hderiv_lim : Tendsto (fun k ↦ deriv (forwardComp g (φ k)) 0) atTop (𝓝 (deriv H 0)) := by
    have hd := hH_conv.deriv (Eventually.of_forall fun k ↦ hH_diff (φ k)) isOpen_ball
    exact hd.tendsto_at (mem_ball_self zero_lt_one)
  have hc_le : c ≤ ‖deriv H 0‖ := by
    refine ge_of_tendsto hderiv_lim.norm (Eventually.of_forall fun k ↦ ?_)
    rw [deriv_forwardComp_zero hg_diff hg_maps hg0 (φ k), norm_prod]
    exact hprod_ge (φ k)
  have hF_eq : ∀ z ∈ ball (0 : ℂ) 1, F z = H (forwardComp f N z) := by
    intro z hz
    have hFN_mem : forwardComp f N z ∈ ball (0 : ℂ) 1 := mapsTo_forwardComp hmaps N hz
    have hidx : Tendsto (fun k ↦ N + 1 + φ k) atTop atTop :=
      ((tendsto_add_atTop_nat (N + 1)).comp hφ_mono.tendsto_atTop).congr fun k ↦ Nat.add_comm _ _
    have h1 : Tendsto (fun k ↦ forwardComp f (N + 1 + φ k) z) atTop (𝓝 (F z)) :=
      (hlim.tendsto_at hz).comp hidx
    have h2 : Tendsto (fun k ↦ forwardComp g (φ k) (forwardComp f N z)) atTop
        (𝓝 (H (forwardComp f N z))) := hH_conv.tendsto_at hFN_mem
    have heq : (fun k ↦ forwardComp f (N + 1 + φ k) z) =
        fun k ↦ forwardComp g (φ k) (forwardComp f N z) :=
      funext fun k ↦ congrFun (forwardComp_shift f N (φ k)) z
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  exact ⟨H, hH_hol, hH_maps, hH0, hc_le, hF_eq⟩

private lemma not_const_comp_of_not_const {g h : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hh0 : h 0 = 0)
    (hg_nc : ¬ ∀ z ∈ ball (0 : ℂ) 1, g z = g 0)
    (hh_nc : ¬ ∀ z ∈ ball (0 : ℂ) 1, h z = h 0) :
    ¬ ∀ z ∈ ball (0 : ℂ) 1, g (h z) = g (h 0) := by
  intro hconst
  have hh_ana : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) := hh_diff.analyticOnNhd isOpen_ball
  have hg_ana : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) := hg_diff.analyticOnNhd isOpen_ball
  have hopen_im : IsOpen (h '' ball (0 : ℂ) 1) := by
    rcases hh_ana.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with
      ⟨w, hw⟩ | hopen
    · exfalso
      apply hh_nc
      intro z hz
      rw [hw z hz, hw 0 (mem_ball_self zero_lt_one)]
    · exact hopen (ball (0 : ℂ) 1) Subset.rfl isOpen_ball
  have h0_mem : (0 : ℂ) ∈ h '' ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one, hh0⟩
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), g w = g 0 := by
    filter_upwards [hopen_im.mem_nhds h0_mem] with w hw
    rcases hw with ⟨z, hz, rfl⟩
    have hcz := hconst z hz
    rwa [hh0] at hcz
  have hg_all : EqOn g (fun _ ↦ g 0) (ball (0 : ℂ) 1) :=
    hg_ana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) hev
  exact hg_nc fun z hz ↦ hg_all hz

private lemma not_const_forwardComp {f : ℕ → ℂ → ℂ}
    (hdiff : ∀ n, DifferentiableOn ℂ (f n) (ball (0 : ℂ) 1))
    (hmaps : ∀ n, MapsTo (f n) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hf0 : ∀ n, f n 0 = 0)
    (hnc : ∀ n, ¬ ∀ z ∈ ball (0 : ℂ) 1, f n z = 0) (n : ℕ) :
    ¬ ∀ z ∈ ball (0 : ℂ) 1, forwardComp f n z = 0 := by
  induction n with
  | zero => exact hnc 0
  | succ k ih =>
    have h := not_const_comp_of_not_const (hdiff (k + 1))
      (differentiableOn_forwardComp hdiff hmaps k)
      (forwardComp_zero_apply hf0 k)
      (by simpa [hf0 (k + 1)] using hnc (k + 1))
      (by simpa [forwardComp_zero_apply hf0 k] using ih)
    simpa [forwardComp_succ, forwardComp_zero_apply hf0 k, hf0 (k + 1)] using h

private lemma innerSeq_raw_props {f : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1)} {F : ℂ → ℂ}
    (hf_in : ∀ n, IsInnerElement (f n))
    (hf0 : ∀ n, (f n).1 ⟨0, mem_ball_self zero_lt_one⟩ = 0)
    (hlim : TendstoLocallyUniformlyOn
      (fun n z ↦ bcfZeroExtend (forwardCompHInfty f (fun k ↦ (hf_in k).1) hf0 n).1 z)
      F atTop (ball (0 : ℂ) 1)) :
    (∀ n, DifferentiableOn ℂ (bcfZeroExtend (f n).1) (ball (0 : ℂ) 1)) ∧
    (∀ n, MapsTo (bcfZeroExtend (f n).1) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) ∧
    (∀ n, bcfZeroExtend (f n).1 0 = 0) ∧
    TendstoLocallyUniformlyOn (forwardComp (fun n ↦ bcfZeroExtend (f n).1)) F atTop
      (ball (0 : ℂ) 1) := by
  refine ⟨fun n ↦ (f n).2, fun n z hz ↦ ?_, fun n ↦ ?_, ?_⟩
  · rw [bcfZeroExtend_of_mem (f n).1 hz]
    exact mapsTo_ball_of_norm_le_one_apply_zero (hf_in n).1 (hf0 n) ⟨z, hz⟩
  · rw [bcfZeroExtend_of_mem (f n).1 (mem_ball_self zero_lt_one), hf0 n]
  · exact hlim.congr (fun n z hz ↦
      bcfZeroExtend_forwardCompHInfty_of_mem f (fun k ↦ (hf_in k).1) hf0 n hz)

end PrivateHelpers

/-! ### Non-constancy criterion: counterexample and repair -/

section TheoremA

/-- **Counterexample without step-map non-constancy**: without excluding identically zero step
maps, taking `f 0 = fun _ ↦ 0` and `f (n + 1) = id` yields holomorphic origin-fixing self-maps
of `B(0, 1)` whose forward compositions converge locally uniformly to the constant map `0`, while
`∑ (1 - ‖f_n'(0)‖) = 1 < +∞`. -/
theorem exists_counterexample_thmout_class :
    ∃ (f : ℕ → ℂ → ℂ) (F : ℂ → ℂ),
      (∀ n, DifferentiableOn ℂ (f n) (ball (0 : ℂ) 1)) ∧
      (∀ n, MapsTo (f n) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) ∧
      (∀ n, f n 0 = 0) ∧
      DifferentiableOn ℂ F (ball (0 : ℂ) 1) ∧
      MapsTo F (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      TendstoLocallyUniformlyOn (forwardComp f) F atTop (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, F z = F 0) ∧
      Summable (fun n ↦ 1 - ‖deriv (f n) 0‖) := by
  let f : ℕ → ℂ → ℂ := fun n ↦ match n with | 0 => fun _ ↦ 0 | _ + 1 => id
  refine ⟨f, fun _ ↦ 0, ?_, ?_, ?_, differentiableOn_const 0,
      fun _ _ ↦ mem_ball_self zero_lt_one, ?_, fun _ _ ↦ rfl, ?_⟩
  · intro n; cases n with
    | zero => exact differentiableOn_const 0
    | succ _ => exact differentiableOn_id
  · intro n; cases n with
    | zero => intro _ _; exact mem_ball_self zero_lt_one
    | succ _ => exact mapsTo_id _
  · intro n; cases n <;> rfl
  · have hfc : ∀ n, forwardComp f n = fun _ ↦ 0 := by
      intro n; induction n with
      | zero => rfl
      | succ k ih => funext z; rw [forwardComp_succ, ih]; rfl
    have hfun : forwardComp f = fun _ _ ↦ (0 : ℂ) := funext hfc
    rw [hfun]
    exact (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      Eventually.of_forall fun _ _ _ ↦ by simpa using hε).tendstoLocallyUniformlyOn
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    cases n with
    | zero => exact absurd (Finset.mem_singleton_self 0) hn
    | succ _ =>
      change 1 - ‖deriv (fun z : ℂ ↦ z) 0‖ = 0
      rw [deriv_id'']; norm_num

/-- Unconditional forward implication for origin-fixing forward iteration: if forward compositions
of origin-fixing holomorphic self-maps `f_n : B(0, 1) → B(0, 1)` converge locally uniformly on
`B(0, 1)` to a non-constant limit `F`, then `∑ (1 - ‖f_n'(0)‖) < +∞`. -/
theorem summable_one_sub_norm_deriv_zero_of_not_const {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ}
    (hdiff : ∀ n, DifferentiableOn ℂ (f n) (ball (0 : ℂ) 1))
    (hmaps : ∀ n, MapsTo (f n) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hf0 : ∀ n, f n 0 = 0)
    (hlim : TendstoLocallyUniformlyOn (forwardComp f) F atTop (ball (0 : ℂ) 1))
    (hnc : ¬ ∀ z ∈ ball (0 : ℂ) 1, F z = F 0) :
    Summable (fun n ↦ 1 - ‖deriv (f n) 0‖) := by
  by_contra hnsum
  have ha_nn : ∀ n, 0 ≤ 1 - ‖deriv (f n) 0‖ := fun n ↦
    sub_nonneg.mpr (norm_deriv_zero_le_one_of_mapsTo_ball (hdiff n) (hmaps n) (hf0 n))
  have hsum_top : Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), (1 - ‖deriv (f k) 0‖))
      atTop atTop := by
    have ht := not_summable_iff_tendsto_nat_atTop_of_nonneg ha_nn |>.mp hnsum
    exact ht.comp (tendsto_add_atTop_nat 1)
  have hF_zero : ∀ z ∈ ball (0 : ℂ) 1, F z = 0 := by
    intro z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hc_pos : 0 < (1 - ‖z‖) / 2 := by linarith
    have hbound : ∀ n : ℕ, ‖forwardComp f n z‖ ≤
        ‖z‖ * Real.exp (-(((1 - ‖z‖) / 2) *
          ∑ k ∈ Finset.range (n + 1), (1 - ‖deriv (f k) 0‖))) := by
      intro n
      refine (norm_forwardComp_le_prod hdiff hmaps hf0 n hz).trans ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
      refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) fun k _ ↦ ?_
      · have h1 : (1 - ‖z‖) / 2 ≤ 1 / 2 := by linarith [norm_nonneg z]
        have h2 : 1 - ‖deriv (f k) 0‖ ≤ 1 := by linarith [norm_nonneg (deriv (f k) 0)]
        nlinarith [ha_nn k]
      · have hexp := Real.add_one_le_exp (-(((1 - ‖z‖) / 2) * (1 - ‖deriv (f k) 0‖)))
        linarith
    have hrhs_lim : Tendsto
        (fun n ↦ ‖z‖ * Real.exp (-(((1 - ‖z‖) / 2) *
          ∑ k ∈ Finset.range (n + 1), (1 - ‖deriv (f k) 0‖)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ ((1 - ‖z‖) / 2) *
          ∑ k ∈ Finset.range (n + 1), (1 - ‖deriv (f k) 0‖)) atTop atTop :=
        hsum_top.const_mul_atTop hc_pos
      have h2 : Tendsto (fun n ↦ Real.exp (-(((1 - ‖z‖) / 2) *
          ∑ k ∈ Finset.range (n + 1), (1 - ‖deriv (f k) 0‖)))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
      simpa using h2.const_mul ‖z‖
    have hnorm_lim : Tendsto (fun n ↦ ‖forwardComp f n z‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) hbound hrhs_lim
    have hnorm_F : ‖F z‖ = 0 := tendsto_nhds_unique (hlim.tendsto_at hz).norm hnorm_lim
    exact norm_eq_zero.mp hnorm_F
  exact hnc fun z hz ↦ by rw [hF_zero z hz, hF_zero 0 (mem_ball_self zero_lt_one)]

/-- **Non-constancy criterion for origin-fixing forward iteration** (Benini–Evdoridou–Fagella–
Rippon–Stallard, repaired): let `f_n : B(0, 1) → B(0, 1)` be non-constant holomorphic maps fixing
the origin whose forward compositions converge locally uniformly on `B(0, 1)` to `F`. Then `F` is
non-constant on `B(0, 1)` if and only if `∑ (1 - ‖f_n'(0)‖) < +∞`. -/
theorem not_const_iff_summable_one_sub_norm_deriv_zero {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ}
    (hdiff : ∀ n, DifferentiableOn ℂ (f n) (ball (0 : ℂ) 1))
    (hmaps : ∀ n, MapsTo (f n) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hf0 : ∀ n, f n 0 = 0)
    (hnc_step : ∀ n, ¬ ∀ z ∈ ball (0 : ℂ) 1, f n z = 0)
    (hlim : TendstoLocallyUniformlyOn (forwardComp f) F atTop (ball (0 : ℂ) 1)) :
    (¬ ∀ z ∈ ball (0 : ℂ) 1, F z = F 0) ↔ Summable (fun n ↦ 1 - ‖deriv (f n) 0‖) := by
  refine ⟨summable_one_sub_norm_deriv_zero_of_not_const hdiff hmaps hf0 hlim, fun hsum ↦ ?_⟩
  have ha_nn : ∀ n, 0 ≤ 1 - ‖deriv (f n) 0‖ := fun n ↦
    sub_nonneg.mpr (norm_deriv_zero_le_one_of_mapsTo_ball (hdiff n) (hmaps n) (hf0 n))
  obtain ⟨N, hN⟩ := exists_tail_sum_lt ha_nn (by norm_num : (0 : ℝ) < 1 / 2)
  have hprod_ge : ∀ m : ℕ, (1 / 2 : ℝ) ≤
      ∏ k ∈ Finset.range (m + 1), ‖deriv (f (N + 1 + k)) 0‖ := by
    intro m
    have h1 := one_sub_sum_le_prod_one_sub (Finset.range (m + 1))
      (a := fun k ↦ 1 - ‖deriv (f (N + 1 + k)) 0‖)
      (fun k _ ↦ ha_nn (N + 1 + k))
      (fun k _ ↦ by linarith [norm_nonneg (deriv (f (N + 1 + k)) 0)])
    have htail_sum : Summable (fun k ↦ 1 - ‖deriv (f (N + 1 + k)) 0‖) := by
      have hs := (summable_nat_add_iff (N + 1)).mpr hsum
      exact hs.congr fun k ↦ by rw [Nat.add_comm]
    have h2 : ∑ k ∈ Finset.range (m + 1), (1 - ‖deriv (f (N + 1 + k)) 0‖) ≤
        ∑' k : ℕ, (1 - ‖deriv (f (N + 1 + k)) 0‖) :=
      htail_sum.sum_le_tsum (Finset.range (m + 1)) fun k _ ↦ ha_nn (N + 1 + k)
    have hsimp : ∏ k ∈ Finset.range (m + 1), (1 - (1 - ‖deriv (f (N + 1 + k)) 0‖)) =
        ∏ k ∈ Finset.range (m + 1), ‖deriv (f (N + 1 + k)) 0‖ :=
      Finset.prod_congr rfl fun _ _ ↦ by ring
    rw [hsimp] at h1
    linarith
  obtain ⟨H, hH_diff, _, hH0, hH_deriv, hF_eq⟩ :=
    exists_tail_montel_limit hdiff hmaps hf0 hlim N hprod_ge
  have hH_nc : ¬ ∀ w ∈ ball (0 : ℂ) 1, H w = H 0 := by
    intro hH_const
    have hderiv0 : deriv H 0 = 0 := by
      have hev : H =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ H 0 :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hH_const
      rw [hev.deriv_eq, deriv_const]
    rw [hderiv0, norm_zero] at hH_deriv
    linarith
  have hFN_nc : ¬ ∀ z ∈ ball (0 : ℂ) 1, forwardComp f N z = forwardComp f N 0 := by
    rw [forwardComp_zero_apply hf0 N]
    exact not_const_forwardComp hdiff hmaps hf0 hnc_step N
  have hcomp_nc := not_const_comp_of_not_const hH_diff
    (differentiableOn_forwardComp hdiff hmaps N)
    (forwardComp_zero_apply hf0 N) hH_nc hFN_nc
  intro hF_const
  apply hcomp_nc
  intro z hz
  rw [← hF_eq z hz, ← hF_eq 0 (mem_ball_self zero_lt_one)]
  exact hF_const z hz

end TheoremA

/-! ### Schwarz--Pick lower distortion estimate -/

section LemmaEstimates

/-- **Schwarz--Pick lower distortion estimate** (`\label{lem:estimates}`, `main.tex:146–150`):
for any holomorphic self-map `g : B(0, 1) → B(0, 1)` fixing `0` and any `z ∈ B(0, 1)`,
`‖z‖ * (1 - (1 - ‖g'(0)‖) * ((1 + ‖z‖) / (1 - ‖z‖))) ≤ ‖g z‖`.
Recalled from `Complex.norm_ge_mul_one_sub_of_mapsTo_ball_zero`
(`PaperLib.Analysis.Complex.InnerSubordination`). -/
theorem schwarzPick_lower_estimate {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (h0 : g 0 = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z‖ * (1 - (1 - ‖deriv g 0‖) * ((1 + ‖z‖) / (1 - ‖z‖))) ≤ ‖g z‖ :=
  PaperLib.Complex.norm_ge_mul_one_sub_of_mapsTo_ball_zero hg hmaps h0 hz

end LemmaEstimates

/-! ### Inner-limit dichotomy for forward iteration of inner functions -/

section TheoremInner

private lemma ae_exists_radius_norm_ge_of_summable
    {f : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1)} {F : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hf_in : ∀ n, IsInnerElement (f n))
    (hf0 : ∀ n, (f n).1 ⟨0, mem_ball_self zero_lt_one⟩ = 0)
    (hlim : TendstoLocallyUniformlyOn
      (fun n z ↦ bcfZeroExtend (forwardCompHInfty f (fun k ↦ (hf_in k).1) hf0 n).1 z)
      (bcfZeroExtend F.1) atTop (ball (0 : ℂ) 1))
    (hsum : Summable (fun n ↦ 1 - ‖deriv (bcfZeroExtend (f n).1) 0‖)) (k : ℕ) :
    ∀ᵐ t : UnitAddCircle ∂volume,
      ∃ r : ℝ, 1 - 1 / ((k : ℝ) + 4) ≤ r ∧ r < 1 ∧
        1 - 3 / ((k : ℝ) + 4) ≤ ‖bcfZeroExtend F.1 ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ := by
  let g : ℕ → ℂ → ℂ := fun n ↦ bcfZeroExtend (f n).1
  obtain ⟨hg_diff, hg_maps, hg0, hlim_fc⟩ := innerSeq_raw_props hf_in hf0 hlim
  have ha_nn : ∀ n, 0 ≤ 1 - ‖deriv (g n) 0‖ := fun n ↦
    sub_nonneg.mpr (norm_deriv_zero_le_one_of_mapsTo_ball (hg_diff n) (hg_maps n) (hg0 n))
  set δ : ℝ := 1 / ((k : ℝ) + 4)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_quarter : δ ≤ 1 / 4 := by
    dsimp only [δ]
    have hk4 : (4 : ℝ) ≤ (k : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact one_div_le_one_div_of_le (by norm_num) hk4
  obtain ⟨N, hN⟩ := exists_tail_sum_lt ha_nn (sq_pos_of_pos hδ_pos)
  have hprod_ge : ∀ m : ℕ, 1 - δ ^ 2 ≤
      ∏ j ∈ Finset.range (m + 1), ‖deriv (g (N + 1 + j)) 0‖ := fun m ↦ by
    have h1 := one_sub_sum_le_prod_one_sub (Finset.range (m + 1))
      (a := fun j ↦ 1 - ‖deriv (g (N + 1 + j)) 0‖)
      (fun j _ ↦ ha_nn (N + 1 + j))
      (fun j _ ↦ by linarith [norm_nonneg (deriv (g (N + 1 + j)) 0)])
    have htail_sum : Summable (fun j ↦ 1 - ‖deriv (g (N + 1 + j)) 0‖) :=
      ((summable_nat_add_iff (N + 1)).mpr hsum).congr fun j ↦ by rw [Nat.add_comm]
    have h2 : ∑ j ∈ Finset.range (m + 1), (1 - ‖deriv (g (N + 1 + j)) 0‖) ≤
        ∑' j : ℕ, (1 - ‖deriv (g (N + 1 + j)) 0‖) :=
      htail_sum.sum_le_tsum (Finset.range (m + 1)) fun j _ ↦ ha_nn (N + 1 + j)
    have hsimp : ∏ j ∈ Finset.range (m + 1), (1 - (1 - ‖deriv (g (N + 1 + j)) 0‖)) =
        ∏ j ∈ Finset.range (m + 1), ‖deriv (g (N + 1 + j)) 0‖ :=
      Finset.prod_congr rfl fun _ _ ↦ by ring
    rw [hsimp] at h1
    linarith
  obtain ⟨H, hH_diff, hH_maps, hH0, hH_deriv, hF_eq⟩ :=
    exists_tail_montel_limit hg_diff hg_maps hg0 hlim_fc N hprod_ge
  let FN := forwardCompHInfty f (fun j ↦ (hf_in j).1) hf0 N
  have hFN_in : IsInnerElement FN := isInnerElement_forwardCompHInfty hf_in hf0 N
  filter_upwards [hFN_in.ae_tendsto_norm_radial_one] with t ht
  have hmem_inter : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      r ∈ Ioo (0 : ℝ) 1 ∧
        1 - δ < ‖bcfZeroExtend FN.1 ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ :=
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun _ h ↦ h).and
      (ht.eventually (lt_mem_nhds (sub_lt_self 1 hδ_pos)))
  obtain ⟨r₁, ⟨hr₁0, hr₁1⟩, hr₁_gt⟩ := hmem_inter.exists
  let φ : ℝ → ℝ := fun r ↦ ‖bcfZeroExtend FN.1 ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖
  have hφ_cont : ContinuousOn φ (Icc 0 r₁) := by
    refine continuous_norm.comp_continuousOn (FN.2.continuousOn.comp
      (Complex.continuous_ofReal.mul continuous_const).continuousOn fun r hr ↦ ?_)
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr.1]
    exact hr.2.trans_lt hr₁1
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ]
    rw [Complex.ofReal_zero, zero_mul, bcfZeroExtend_of_mem FN.1 (mem_ball_self zero_lt_one),
      coe_forwardCompHInfty_zero_apply, norm_zero]
  obtain ⟨r, hr_mem, hφr⟩ := intermediate_value_Icc hr₁0.le hφ_cont
    ⟨by rw [hφ0]; linarith, hr₁_gt.le⟩
  have hr_lt : r < 1 := hr_mem.2.trans_lt hr₁1
  have hrt_mem : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr_mem.1]
    exact hr_lt
  have hFN_eq_fc : bcfZeroExtend FN.1 ((r : ℂ) * (AddCircle.toCircle t : ℂ)) =
      forwardComp g N ((r : ℂ) * (AddCircle.toCircle t : ℂ)) :=
    bcfZeroExtend_forwardCompHInfty_of_mem f (fun j ↦ (hf_in j).1) hf0 N hrt_mem
  let w : ℂ := forwardComp g N ((r : ℂ) * (AddCircle.toCircle t : ℂ))
  have hw_norm : ‖w‖ = 1 - δ := by
    change ‖forwardComp g N ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ = 1 - δ
    rw [← hFN_eq_fc]; exact hφr
  have hr_ge : 1 - δ ≤ r := by
    have hsch := norm_forwardComp_le_norm hg_diff hg_maps hg0 N hrt_mem
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr_mem.1] at hsch
    linarith [hw_norm]
  have hH_low := norm_ge_mul_one_sub_of_mapsTo_ball_zero hH_diff hH_maps hH0
    (by rw [mem_ball_zero_iff, hw_norm]; exact sub_lt_self 1 hδ_pos)
  rw [hw_norm] at hH_low
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have hsub_le : 1 - ‖deriv H 0‖ ≤ δ ^ 2 := by linarith
  have hmul_le : (1 - ‖deriv H 0‖) * ((1 + (1 - δ)) / (1 - (1 - δ))) ≤
      δ ^ 2 * ((1 + (1 - δ)) / (1 - (1 - δ))) :=
    mul_le_mul_of_nonneg_right hsub_le (div_nonneg (by linarith) (by linarith))
  have halg : (1 - δ) * (1 - δ ^ 2 * ((1 + (1 - δ)) / (1 - (1 - δ)))) =
      1 - 3 * δ + 3 * δ ^ 2 - δ ^ 3 := by
    have h1 : 1 - (1 - δ) = δ := by ring
    rw [h1]; field_simp [hδ_pos.ne']; ring
  have hcub : 1 - 3 * δ ≤ 1 - 3 * δ + 3 * δ ^ 2 - δ ^ 3 := by
    have hsq : 0 ≤ δ ^ 2 * (3 - δ) := mul_nonneg (sq_nonneg δ) (by linarith)
    nlinarith
  have hHw_ge : 1 - 3 * δ ≤ ‖H w‖ := by
    have hstep1 : (1 - δ) * (1 - δ ^ 2 * ((1 + (1 - δ)) / (1 - (1 - δ)))) ≤
        (1 - δ) * (1 - (1 - ‖deriv H 0‖) * ((1 + (1 - δ)) / (1 - (1 - δ)))) :=
      mul_le_mul_of_nonneg_left (by linarith) h1mδ_pos.le
    linarith [hcub.trans (halg ▸ hstep1.trans hH_low)]
  refine ⟨r, hr_ge, hr_lt, ?_⟩
  rw [hF_eq _ hrt_mem]
  have h3δ : 1 - 3 / ((k : ℝ) + 4) = 1 - 3 * δ := by dsimp only [δ]; ring
  rw [h3δ]; exact hHw_ge

private lemma isInnerElement_of_summable_forwardCompHInfty
    {f : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1)} {F : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hf_in : ∀ n, IsInnerElement (f n))
    (hf0 : ∀ n, (f n).1 ⟨0, mem_ball_self zero_lt_one⟩ = 0)
    (hlim : TendstoLocallyUniformlyOn
      (fun n z ↦ bcfZeroExtend (forwardCompHInfty f (fun k ↦ (hf_in k).1) hf0 n).1 z)
      (bcfZeroExtend F.1) atTop (ball (0 : ℂ) 1))
    (hsum : Summable (fun n ↦ 1 - ‖deriv (bcfZeroExtend (f n).1) 0‖)) :
    IsInnerElement F := by
  have hF_norm : ‖F‖ ≤ 1 := by
    refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ ?_
    change ‖F.1 z‖ ≤ 1
    rw [← bcfZeroExtend_of_mem F.1 z.2]
    exact le_of_tendsto (hlim.tendsto_at z.2).norm (Eventually.of_forall fun n ↦
      (norm_bcfZeroExtend_le_norm _ _).trans
        (norm_forwardCompHInfty_le_one f (fun k ↦ (hf_in k).1) hf0 n))
  refine ⟨hF_norm, ?_⟩
  filter_upwards [fatouRadialLimitProperty F,
    ae_all_iff.mpr (ae_exists_radius_norm_ge_of_summable hf_in hf0 hlim hsum)] with t ⟨L, hL⟩ ht_all
  refine ⟨L, hL, le_antisymm ?_ ?_⟩
  · rw [← hL.radialBoundaryValue_eq]
    exact (norm_radialBoundaryValue_le_norm F t).trans hF_norm
  · choose r hr_lo hr_lt hr_val using ht_all
    have hinv_lim : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 4)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 3)).congr fun k ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]; ring_nf
    have hr_tendsto : Tendsto r atTop (𝓝[<] (1 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall hr_lt⟩
      have hlo : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 4)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hinv_lim
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds hr_lo
        fun k ↦ (hr_lt k).le
    have hnorm_lim : Tendsto
        (fun k ↦ ‖bcfZeroExtend F.1 ((r k : ℂ) * (AddCircle.toCircle t : ℂ))‖)
        atTop (𝓝 ‖L‖) :=
      (continuous_norm.continuousAt.tendsto.comp (hasRadialBoundaryLimitAt_iff.mp hL)).comp
        hr_tendsto
    have hlow_lim : Tendsto (fun k : ℕ ↦ 1 - 3 / ((k : ℝ) + 4)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ ↦ 3 / ((k : ℝ) + 4)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using hinv_lim.const_mul 3
      simpa using tendsto_const_nhds.sub h0
    exact le_of_tendsto_of_tendsto hlow_lim hnorm_lim (Eventually.of_forall hr_val)

/-- **Bundled inner-limit dichotomy**: if a sequence of origin-fixing inner elements
`f_n ∈ H^\infty_b(B(0, 1))` has forward compositions converging locally uniformly on `B(0, 1)` to
`F ∈ H^\infty_b(B(0, 1))`, then `F` is inner if and only if `∑ (1 - ‖f_n'(0)‖) < +∞`, and
otherwise `F = 0`. -/
theorem isInnerElement_of_tendstoLocallyUniformlyOn_forwardCompHInfty
    {f : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1)} {F : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hf_in : ∀ n, IsInnerElement (f n))
    (hf0 : ∀ n, (f n).1 ⟨0, mem_ball_self zero_lt_one⟩ = 0)
    (hlim : TendstoLocallyUniformlyOn
      (fun n z ↦ bcfZeroExtend (forwardCompHInfty f (fun k ↦ (hf_in k).1) hf0 n).1 z)
      (bcfZeroExtend F.1) atTop (ball (0 : ℂ) 1)) :
    (F = 0 ∨ IsInnerElement F) ∧
      (IsInnerElement F ↔ Summable (fun n ↦ 1 - ‖deriv (bcfZeroExtend (f n).1) 0‖)) := by
  let g : ℕ → ℂ → ℂ := fun n ↦ bcfZeroExtend (f n).1
  obtain ⟨hg_diff, hg_maps, hg0, hlim_fc⟩ := innerSeq_raw_props hf_in hf0 hlim
  have hF0 : bcfZeroExtend F.1 0 = 0 := by
    have ht := hlim_fc.tendsto_at (mem_ball_self zero_lt_one)
    have hconst : (fun n ↦ forwardComp g n 0) = fun _ ↦ (0 : ℂ) :=
      funext fun n ↦ forwardComp_zero_apply hg0 n
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hiff : IsInnerElement F ↔ Summable (fun n ↦ 1 - ‖deriv (g n) 0‖) := by
    constructor
    · intro hF_in
      refine summable_one_sub_norm_deriv_zero_of_not_const hg_diff hg_maps hg0 hlim_fc ?_
      intro hconst
      have hF_zero : F = 0 := by
        apply Subtype.ext; ext z
        change F.1 z = 0
        rw [← bcfZeroExtend_of_mem F.1 z.2, hconst z.1 z.2, hF0]
      exact not_isInnerElement_zero (hF_zero ▸ hF_in)
    · exact isInnerElement_of_summable_forwardCompHInfty hf_in hf0 hlim
  refine ⟨?_, hiff⟩
  by_cases hsum : Summable (fun n ↦ 1 - ‖deriv (g n) 0‖)
  · exact Or.inr (hiff.mpr hsum)
  · left
    have hconst : ∀ z ∈ ball (0 : ℂ) 1, bcfZeroExtend F.1 z = bcfZeroExtend F.1 0 := by
      by_contra hnc
      exact hsum (summable_one_sub_norm_deriv_zero_of_not_const hg_diff hg_maps hg0 hlim_fc hnc)
    apply Subtype.ext; ext z
    change F.1 z = 0
    rw [← bcfZeroExtend_of_mem F.1 z.2, hconst z.1 z.2, hF0]

/-- **Inner-limit dichotomy for forward iteration** (Ferreira): if `f_n ∈ H^\infty_b(B(0, 1))`
are inner functions fixing the origin and their forward compositions converge locally uniformly
on `B(0, 1)` to a function `F : ℂ → ℂ`, then `F` is bounded holomorphic on `B(0, 1)`, its bundled
element in `H^\infty_b(B(0, 1))` is either constant zero on `B(0, 1)` or an inner element, and it
is inner if and only if `∑ (1 - ‖f_n'(0)‖) < +∞`. -/
theorem forwardComp_inner_dichotomy
    {f : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1)} {F : ℂ → ℂ}
    (hf_in : ∀ n, IsInnerElement (f n))
    (hf0 : ∀ n, (f n).1 ⟨0, mem_ball_self zero_lt_one⟩ = 0)
    (hlim : TendstoLocallyUniformlyOn
      (fun n z ↦ bcfZeroExtend (forwardCompHInfty f (fun k ↦ (hf_in k).1) hf0 n).1 z)
      F atTop (ball (0 : ℂ) 1)) :
    ∃ hF : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) F,
      ((∀ z ∈ ball (0 : ℂ) 1, F z = 0) ∨ IsInnerElement (toHInftyBanachAlg hF)) ∧
        (IsInnerElement (toHInftyBanachAlg hF) ↔
          Summable (fun n ↦ 1 - ‖deriv (bcfZeroExtend (f n).1) 0‖)) := by
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1) :=
    hlim.differentiableOn (Eventually.of_forall fun n ↦
      (forwardCompHInfty f (fun k ↦ (hf_in k).1) hf0 n).2) isOpen_ball
  have hF_bdd : ∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ ≤ 1 := fun z hz ↦
    le_of_tendsto (hlim.tendsto_at hz).norm (Eventually.of_forall fun n ↦
      (norm_bcfZeroExtend_le_norm _ z).trans
        (norm_forwardCompHInfty_le_one f (fun k ↦ (hf_in k).1) hf0 n))
  have hF_bh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) F :=
    isBoundedHolomorphicOn_iff.mpr ⟨hF_diff, 1, zero_le_one, hF_bdd⟩
  have hlim_ext : TendstoLocallyUniformlyOn
      (fun n z ↦ bcfZeroExtend (forwardCompHInfty f (fun k ↦ (hf_in k).1) hf0 n).1 z)
      (bcfZeroExtend (toHInftyBanachAlg hF_bh).1) atTop (ball (0 : ℂ) 1) := by
    refine hlim.congr_right fun z hz ↦ ?_
    rw [bcfZeroExtend_of_mem _ hz, coe_toHInftyBanachAlg_apply]
  obtain ⟨hdich, hiff⟩ :=
    isInnerElement_of_tendstoLocallyUniformlyOn_forwardCompHInfty hf_in hf0 hlim_ext
  refine ⟨hF_bh, ?_, hiff⟩
  rcases hdich with hzero | hin
  · left
    intro z hz
    have hv := congrArg (fun u : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ u.1 ⟨z, hz⟩) hzero
    exact hv
  · exact Or.inr hin

end TheoremInner

/-! ### Almost-everywhere boundary ratio convergence -/

section LemmaId

private lemma volume_unitAddCircle_eq_haar :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  simp [AddCircle.volume_eq_smul_haarAddCircle]

private lemma isBoundedHolomorphicOn_dslope_zero_of_inner
    {g : HInftyBanachAlg (ball (0 : ℂ) 1)} (hg_in : IsInnerElement g)
    (hg0 : g.1 ⟨0, mem_ball_self zero_lt_one⟩ = 0) :
    IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (dslope (bcfZeroExtend g.1) 0) := by
  have hdiff : DifferentiableOn ℂ (dslope (bcfZeroExtend g.1) 0) (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr g.2
  have h0 : bcfZeroExtend g.1 0 = 0 := by
    rw [bcfZeroExtend_of_mem g.1 (mem_ball_self zero_lt_one), hg0]
  have hclosed :
      MapsTo (bcfZeroExtend g.1) (ball (0 : ℂ) 1) (closedBall (bcfZeroExtend g.1 0) 1) := by
    rw [h0]
    intro z _
    exact mem_closedBall_zero_iff.mpr ((norm_bcfZeroExtend_le_norm g z).trans hg_in.1)
  refine isBoundedHolomorphicOn_iff.mpr ⟨hdiff, 1, zero_le_one, fun z hz ↦ ?_⟩
  simpa using Complex.norm_dslope_le_div_of_mapsTo_ball g.2 hclosed hz

private lemma radialBoundaryValue_dslope_zero_ae
    {g : HInftyBanachAlg (ball (0 : ℂ) 1)} (hg_in : IsInnerElement g)
    (hg0 : g.1 ⟨0, mem_ball_self zero_lt_one⟩ = 0) :
    let ψ := toHInftyBanachAlg (isBoundedHolomorphicOn_dslope_zero_of_inner hg_in hg0)
    ∀ᵐ t : UnitAddCircle ∂volume,
      radialBoundaryValue ψ t = radialBoundaryValue g t / (AddCircle.toCircle t : ℂ) := by
  intro ψ
  have h0 : bcfZeroExtend g.1 0 = 0 := by
    rw [bcfZeroExtend_of_mem g.1 (mem_ball_self zero_lt_one), hg0]
  filter_upwards [fatouRadialLimitProperty g] with t ⟨L, hL⟩
  have hcircle_ne : (AddCircle.toCircle t : ℂ) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; exact one_ne_zero)
  have hdenom : Tendsto (fun r : ℝ ↦ (r : ℂ) * (AddCircle.toCircle t : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 (AddCircle.toCircle t : ℂ)) := by
    have hc : Continuous (fun r : ℝ ↦ (r : ℂ) * (AddCircle.toCircle t : ℂ)) := by fun_prop
    exact (hc.tendsto' 1 (AddCircle.toCircle t : ℂ) (by simp)).mono_left nhdsWithin_le_nhds
  have hlim_ψ : HasRadialBoundaryLimitAt ψ t (L / (AddCircle.toCircle t : ℂ)) := by
    rw [hasRadialBoundaryLimitAt_iff]
    refine ((hasRadialBoundaryLimitAt_iff.mp hL).div hdenom hcircle_ne).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hrt_mem : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0.le]
      exact hr1
    have hrt_ne : (r : ℂ) * (AddCircle.toCircle t : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') hcircle_ne
    change bcfZeroExtend g.1 ((r : ℂ) * (AddCircle.toCircle t : ℂ)) /
        ((r : ℂ) * (AddCircle.toCircle t : ℂ)) =
      bcfZeroExtend ψ.1 ((r : ℂ) * (AddCircle.toCircle t : ℂ))
    rw [bcfZeroExtend_of_mem ψ.1 hrt_mem, coe_toHInftyBanachAlg_apply,
      dslope_of_ne _ hrt_ne, slope_def_field, h0, sub_zero, sub_zero]
  rw [hlim_ψ.radialBoundaryValue_eq, hL.radialBoundaryValue_eq]

private lemma integral_norm_sq_radialBoundaryValue_div_toCircle_sub_one
    {g : HInftyBanachAlg (ball (0 : ℂ) 1)} (hg_in : IsInnerElement g)
    (hg0 : g.1 ⟨0, mem_ball_self zero_lt_one⟩ = 0) :
    ∫ t : UnitAddCircle, ‖radialBoundaryValue g t / (AddCircle.toCircle t : ℂ) - 1‖ ^ 2 =
      2 * (1 - (deriv (bcfZeroExtend g.1) 0).re) := by
  let ψ := toHInftyBanachAlg (isBoundedHolomorphicOn_dslope_zero_of_inner hg_in hg0)
  have hψ_ae := radialBoundaryValue_dslope_zero_ae hg_in hg0
  have hpt : (fun t : UnitAddCircle ↦
      ‖radialBoundaryValue g t / (AddCircle.toCircle t : ℂ) - 1‖ ^ 2) =ᵐ[volume]
      fun t ↦ 2 - 2 * (radialBoundaryValue ψ t).re := by
    filter_upwards [hg_in.2, hψ_ae] with t ⟨L, hL, hL1⟩ hψt
    have hψ_norm : ‖radialBoundaryValue ψ t‖ = 1 := by
      rw [hψt, norm_div, hL.radialBoundaryValue_eq, hL1, Circle.norm_coe, div_one]
    have hnorm_sq : ‖radialBoundaryValue ψ t - 1‖ ^ 2 = 2 - 2 * (radialBoundaryValue ψ t).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one,
        Complex.normSq_eq_norm_sq, hψ_norm, one_pow]
      simp
      ring
    rw [← hψt, hnorm_sq]
  rw [integral_congr_ae hpt]
  have hre_int : Integrable (fun t : UnitAddCircle ↦ (radialBoundaryValue ψ t).re) volume :=
    Complex.reCLM.integrable_comp (integrable_radialBoundaryValue ψ)
  rw [integral_sub (integrable_const (2 : ℝ)) (hre_int.const_mul 2), integral_const_mul]
  have h2 : ∫ _ : UnitAddCircle, (2 : ℝ) = 2 := by
    simp [volume_unitAddCircle_eq_haar]
  have hmean : ∫ t : UnitAddCircle, (radialBoundaryValue ψ t).re =
      (deriv (bcfZeroExtend g.1) 0).re := by
    have hcomp := Complex.reCLM.integral_comp_comm (integrable_radialBoundaryValue ψ)
    change (∫ t : UnitAddCircle, Complex.reCLM (radialBoundaryValue ψ t)) = _
    rw [hcomp, integral_radialBoundaryValue_eq_apply_zero ψ]
    change (dslope (bcfZeroExtend g.1) 0 0).re = _
    rw [dslope_same]
  rw [h2, hmean]
  ring

/-- **Almost-everywhere boundary convergence of step maps to the identity**: let
`f_n ∈ H^\infty_b(B(0, 1))` be inner functions with `f_n(0) = 0` and real positive derivatives
`f_n'(0) > 0` for every `n`. If the forward compositions converge locally uniformly on `B(0, 1)`
to a non-constant limit `F`, then `f_n^*(e^{2πit}) / e^{2πit} → 1` for almost every `t ∈ 𝕋`. -/
theorem ae_tendsto_radialBoundaryValue_div_toCircle_one
    {f : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1)} {F : ℂ → ℂ}
    (hf_in : ∀ n, IsInnerElement (f n))
    (hf0 : ∀ n, (f n).1 ⟨0, mem_ball_self zero_lt_one⟩ = 0)
    (hf_pos : ∀ n, (deriv (bcfZeroExtend (f n).1) 0).im = 0 ∧
      0 < (deriv (bcfZeroExtend (f n).1) 0).re)
    (hlim : TendstoLocallyUniformlyOn
      (fun n z ↦ bcfZeroExtend (forwardCompHInfty f (fun k ↦ (hf_in k).1) hf0 n).1 z)
      F atTop (ball (0 : ℂ) 1))
    (hnc : ¬ ∀ z ∈ ball (0 : ℂ) 1, F z = F 0) :
    ∀ᵐ t : UnitAddCircle ∂volume,
      Tendsto (fun n : ℕ ↦ radialBoundaryValue (f n) t / (AddCircle.toCircle t : ℂ))
        atTop (𝓝 1) := by
  let g : ℕ → ℂ → ℂ := fun n ↦ bcfZeroExtend (f n).1
  obtain ⟨hg_diff, hg_maps, hg0, hlim_fc⟩ := innerSeq_raw_props hf_in hf0 hlim
  have hsum_norm : Summable (fun n ↦ 1 - ‖deriv (g n) 0‖) :=
    summable_one_sub_norm_deriv_zero_of_not_const hg_diff hg_maps hg0 hlim_fc hnc
  have hnorm_eq_re : ∀ n, ‖deriv (g n) 0‖ = (deriv (g n) 0).re := fun n ↦ by
    have hre : deriv (g n) 0 = ((deriv (g n) 0).re : ℂ) :=
      Complex.ext (Complex.ofReal_re _).symm (by simpa [g] using (hf_pos n).1)
    rw [hre]
    exact Complex.norm_of_nonneg (hf_pos n).2.le
  have hsum_two : Summable (fun n ↦ 2 * (1 - (deriv (g n) 0).re)) := by
    simpa only [hnorm_eq_re] using hsum_norm.mul_left 2
  have htwo_nn : ∀ n, 0 ≤ 2 * (1 - (deriv (g n) 0).re) := fun n ↦ by
    have hle := norm_deriv_zero_le_one_of_mapsTo_ball (hg_diff n) (hg_maps n) (hg0 n)
    rw [hnorm_eq_re n] at hle
    linarith
  let φ : ℕ → UnitAddCircle → ℝ := fun n t ↦
    ‖radialBoundaryValue (f n) t / (AddCircle.toCircle t : ℂ) - 1‖ ^ 2
  have hφ_int : ∀ n, Integrable (φ n) volume := fun n ↦ by
    let ψ := toHInftyBanachAlg (isBoundedHolomorphicOn_dslope_zero_of_inner (hf_in n) (hf0 n))
    have hmeas_ψ : AEStronglyMeasurable
        (fun t : UnitAddCircle ↦ ‖radialBoundaryValue ψ t - 1‖ ^ 2) volume :=
      (((integrable_radialBoundaryValue ψ).aestronglyMeasurable.sub
        aestronglyMeasurable_const).norm).pow 2
    have hmeas_φ : AEStronglyMeasurable (φ n) volume :=
      hmeas_ψ.congr ((radialBoundaryValue_dslope_zero_ae (hf_in n) (hf0 n)).mono fun t ht ↦
        congrArg (fun z : ℂ ↦ ‖z - 1‖ ^ 2) ht)
    have hbdd_φ : ∀ᵐ t : UnitAddCircle ∂volume, ‖φ n t‖ ≤ (4 : ℝ) :=
      Eventually.of_forall fun t ↦ by
        dsimp only [φ]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hdiv : ‖radialBoundaryValue (f n) t / (AddCircle.toCircle t : ℂ)‖ ≤ 1 := by
          rw [norm_div, Circle.norm_coe, div_one]
          exact (norm_radialBoundaryValue_le_norm (f n) t).trans (hf_in n).1
        have h1 : ‖radialBoundaryValue (f n) t / (AddCircle.toCircle t : ℂ) - 1‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
        nlinarith [norm_nonneg (radialBoundaryValue (f n) t / (AddCircle.toCircle t : ℂ) - 1)]
    exact Integrable.of_bound hmeas_φ 4 hbdd_φ
  have hφ_aemeas : ∀ n, AEMeasurable (fun t : UnitAddCircle ↦ ENNReal.ofReal (φ n t)) volume :=
    fun n ↦ (hφ_int n).aemeasurable.ennreal_ofReal
  have hlint_eq : ∫⁻ t : UnitAddCircle, ∑' n : ℕ, ENNReal.ofReal (φ n t) =
      ENNReal.ofReal (∑' n : ℕ, 2 * (1 - (deriv (g n) 0).re)) := by
    rw [lintegral_tsum hφ_aemeas, ENNReal.ofReal_tsum_of_nonneg htwo_nn hsum_two]
    refine tsum_congr fun n ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hφ_int n) (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    congr 1
    exact integral_norm_sq_radialBoundaryValue_div_toCircle_sub_one (hf_in n) (hf0 n)
  have hae_fin : ∀ᵐ t : UnitAddCircle ∂volume,
      (∑' n : ℕ, ENNReal.ofReal (φ n t)) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum hφ_aemeas) (by rw [hlint_eq]; exact ENNReal.ofReal_ne_top)
  filter_upwards [hae_fin] with t ht
  have hofReal_zero : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (φ n t)) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top ht.ne
  have hφ_zero : Tendsto (fun n : ℕ ↦ φ n t) atTop (𝓝 0) := by
    have ht_toReal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hofReal_zero
    exact ht_toReal.congr fun n ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (φ n t)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hφ_zero
  exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

end LemmaId

/-! ### Nontrivial witnesses -/

section Witnesses

/-- Positive witness for `Papers.arxiv_2206_00374.forwardCompHInfty` and
`Papers.arxiv_2206_00374.forwardComp_inner_dichotomy`:
iterating the constant sequence `f n = hInftyCoord` fixes `hInftyCoord`, satisfies
`∑ (1 - ‖f_n'(0)‖) = 0 < +∞`, and converges locally uniformly to the inner element
`hInftyCoord`. -/
theorem forwardCompHInfty_hInftyCoord_const (n : ℕ) :
    forwardCompHInfty (fun _ ↦ hInftyCoord) (fun _ ↦ isInnerElement_hInftyCoord.1)
      (fun _ ↦ by simp) n = hInftyCoord := by
  induction n with
  | zero => rfl
  | succ k ih =>
    apply Subtype.ext; ext z
    rw [forwardCompHInfty_def, coe_compHInfty_apply]
    simp [ih]

/-- Negative witness for the derivative-deficit series: for the constant contraction sequence
`z ↦ (1 / 2) * z`, the series `∑ (1 - ‖f_n'(0)‖) = ∑ (1 / 2)` is not summable. -/
theorem not_summable_one_sub_norm_deriv_half_id :
    ¬ Summable (fun _ : ℕ ↦ (1 : ℝ) - ‖deriv (fun z : ℂ ↦ ((1 / 2 : ℝ) : ℂ) * z) 0‖) := by
  have hval : (fun _ : ℕ ↦ (1 : ℝ) - ‖deriv (fun z : ℂ ↦ ((1 / 2 : ℝ) : ℂ) * z) 0‖) =
      fun _ : ℕ ↦ (1 / 2 : ℝ) := funext fun _ ↦ by
    have hderiv : deriv (fun z : ℂ ↦ ((1 / 2 : ℝ) : ℂ) * z) 0 = ((1 / 2 : ℝ) : ℂ) := by
      have hd := ((hasDerivAt_id (0 : ℂ)).const_mul ((1 / 2 : ℝ) : ℂ)).deriv
      simpa only [id_eq, mul_one] using hd
    rw [hderiv, Complex.norm_of_nonneg (by norm_num)]
    norm_num
  rw [hval]
  exact fun h ↦ by
    have ht := h.tendsto_atTop_zero
    have h0 : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
    norm_num at h0

end Witnesses

end Papers.arxiv_2206_00374
