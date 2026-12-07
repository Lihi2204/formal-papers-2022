module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Bielawski, Thiparat Chotibut,
   Fryderyk Falniowski, Michal Misiurewicz, Georgios Piliouras, "Unpredictable dynamics in
   congestion games: memory loss can prevent chaos", arXiv:2201.10992 (v2),
   https://arxiv.org/abs/2201.10992. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.Multiplier.Defs
public import PaperLib.Dynamics.Interval.Horseshoe.Basic
public import Papers.arxiv_2201_10992.ConjugateMap
public import Papers.arxiv_2201_10992.Model

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Topological Stability, Interval Dynamics of $f_{a,b,\sigma}$, and Smooth Conjugacy

Formalizes Sections 3.4, 4.1, and 4.2 of Bielawski, Chotibut, Falniowski, Misiurewicz, and
Piliouras (`arXiv:2201.10992v2`): topological stability on subsets of $\mathbb{R}$, boundary
repulsion and derivatives/monotonicity of $f_{a,b,\sigma}$, and conjugacy with $F_{a,b,\sigma}$.

## Source correspondence
- `sigma-jet-arxiv.tex` (`arXiv:2201.10992v2`):
  - Section 3.4 (lines 349--362): stability predicates and derivative tests.
  - Section 4.1 (Eqs. (10)--(12), `sigma-jet-arxiv.tex:506-530`).
  - Section 4.2 (Remark 4.1, `sigma-jet-arxiv.tex:533-552`): conjugacy and dynamical transfer.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2201_10992

open Dynamics Filter Function Set Topology

section TopologicalStability

/-- Attracting fixed point of $f$ on $s \subseteq \mathbb{R}$. -/
@[nolint defsWithUnderscore]
def IsAttractingFixedPtOn (f : ℝ → ℝ) (s : Set ℝ) (x : ℝ) : Prop :=
  x ∈ s ∧ IsFixedPt f x ∧
    ∃ U ∈ nhdsWithin x s, ∀ y ∈ U, Tendsto (fun n ↦ (f^[n]) y) atTop (nhds x)
/-- Definitional unfolding of `IsAttractingFixedPtOn`. -/
theorem isAttractingFixedPtOn_def (f : ℝ → ℝ) (s : Set ℝ) (x : ℝ) :
    IsAttractingFixedPtOn f s x = (x ∈ s ∧ IsFixedPt f x ∧
      ∃ U ∈ nhdsWithin x s, ∀ y ∈ U, Tendsto (fun n ↦ (f^[n]) y) atTop (nhds x)) := by rfl
/-- Characterization of `IsAttractingFixedPtOn`. -/
@[simp] theorem isAttractingFixedPtOn_iff {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ} :
    IsAttractingFixedPtOn f s x ↔ x ∈ s ∧ IsFixedPt f x ∧ ∃ U ∈ nhdsWithin x s,
      ∀ y ∈ U, Tendsto (fun n ↦ (f^[n]) y) atTop (nhds x) := by exact Iff.rfl

private lemma nhdsWithin_exists_open {s U : Set ℝ} {x : ℝ} (hU : U ∈ nhdsWithin x s) :
    ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧ V ∩ s ⊆ U := by
  obtain ⟨W, hW, hWU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
  obtain ⟨V, hWV, hVo, hxV⟩ := mem_nhds_iff.mp hW
  exact ⟨V, hVo, hxV, fun _ hy ↦ hWU ⟨hWV hy.1, hy.2⟩⟩

/-- Open-neighborhood characterization of `IsAttractingFixedPtOn`. -/
theorem isAttractingFixedPtOn_iff_exists_isOpen {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ} :
    IsAttractingFixedPtOn f s x ↔ x ∈ s ∧ IsFixedPt f x ∧ ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V ∩ s, Tendsto (fun n ↦ (f^[n]) y) atTop (nhds x) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun ⟨U, hU, hc⟩ ↦ ?_,
    fun ⟨V, hVo, hxV, h⟩ ↦ ⟨V ∩ s, inter_mem (nhdsWithin_le_nhds (hVo.mem_nhds hxV))
      self_mem_nhdsWithin, h⟩⟩
  obtain ⟨V, hVo, hxV, hsub⟩ := nhdsWithin_exists_open hU
  exact ⟨V, hVo, hxV, fun y hy ↦ hc y (hsub hy)⟩

/-- Repelling fixed point of $f$ on $s \subseteq \mathbb{R}$. -/
@[nolint defsWithUnderscore]
def IsRepellingFixedPtOn (f : ℝ → ℝ) (s : Set ℝ) (x : ℝ) : Prop :=
  x ∈ s ∧ IsFixedPt f x ∧ ∃ U ∈ nhdsWithin x s, ∀ y ∈ U, y ≠ x → ∃ n : ℕ, (f^[n]) y ∉ U
/-- Definitional unfolding of `IsRepellingFixedPtOn`. -/
theorem isRepellingFixedPtOn_def (f : ℝ → ℝ) (s : Set ℝ) (x : ℝ) :
    IsRepellingFixedPtOn f s x = (x ∈ s ∧ IsFixedPt f x ∧
      ∃ U ∈ nhdsWithin x s, ∀ y ∈ U, y ≠ x → ∃ n : ℕ, (f^[n]) y ∉ U) := by rfl
/-- Characterization of `IsRepellingFixedPtOn`. -/
@[simp] theorem isRepellingFixedPtOn_iff {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ} :
    IsRepellingFixedPtOn f s x ↔ x ∈ s ∧ IsFixedPt f x ∧
      ∃ U ∈ nhdsWithin x s, ∀ y ∈ U, y ≠ x → ∃ n : ℕ, (f^[n]) y ∉ U := by exact Iff.rfl

/-- Open-neighborhood characterization of `IsRepellingFixedPtOn`. -/
theorem isRepellingFixedPtOn_iff_exists_isOpen {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ} :
    IsRepellingFixedPtOn f s x ↔ x ∈ s ∧ IsFixedPt f x ∧ ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V ∩ s, y ≠ x → ∃ n : ℕ, (f^[n]) y ∉ V ∩ s := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun ⟨U, hU, hr⟩ ↦ ?_,
    fun ⟨V, hVo, hxV, h⟩ ↦ ⟨V ∩ s, inter_mem (nhdsWithin_le_nhds (hVo.mem_nhds hxV))
      self_mem_nhdsWithin, h⟩⟩
  obtain ⟨V, hVo, hxV, hsub⟩ := nhdsWithin_exists_open hU
  exact ⟨V, hVo, hxV, fun y hy hyx ↦ (hr y (hsub hy) hyx).imp fun _ hn hm ↦ hn (hsub hm)⟩

/-- Attracting periodic point of positive minimal period $k$ on $s$. -/
@[nolint defsWithUnderscore]
def IsAttractingPeriodicPtOn (f : ℝ → ℝ) (s : Set ℝ) (k : ℕ) (x : ℝ) : Prop :=
  0 < k ∧ minimalPeriod f x = k ∧ IsAttractingFixedPtOn (f^[k]) s x
/-- Definitional unfolding of `IsAttractingPeriodicPtOn`. -/
theorem isAttractingPeriodicPtOn_def (f : ℝ → ℝ) (s : Set ℝ) (k : ℕ) (x : ℝ) :
    IsAttractingPeriodicPtOn f s k x =
      (0 < k ∧ minimalPeriod f x = k ∧ IsAttractingFixedPtOn (f^[k]) s x) := by rfl
/-- Characterization of `IsAttractingPeriodicPtOn`. -/
@[simp] theorem isAttractingPeriodicPtOn_iff {f : ℝ → ℝ} {s : Set ℝ} {k : ℕ} {x : ℝ} :
    IsAttractingPeriodicPtOn f s k x ↔
      0 < k ∧ minimalPeriod f x = k ∧ IsAttractingFixedPtOn (f^[k]) s x := by exact Iff.rfl

/-- Period-$1$ attracting periodicity on $s$ coincides with `IsAttractingFixedPtOn`. -/
theorem isAttractingPeriodicPtOn_one_iff {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ} :
    IsAttractingPeriodicPtOn f s 1 x ↔ IsAttractingFixedPtOn f s x := by
  simp only [isAttractingPeriodicPtOn_iff, Nat.zero_lt_one, true_and, iterate_one,
    minimalPeriod_eq_one_iff_isFixedPt]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.2.1, h⟩⟩

/-- Repelling periodic point of positive minimal period $k$ on $s$. -/
@[nolint defsWithUnderscore]
def IsRepellingPeriodicPtOn (f : ℝ → ℝ) (s : Set ℝ) (k : ℕ) (x : ℝ) : Prop :=
  0 < k ∧ minimalPeriod f x = k ∧ IsRepellingFixedPtOn (f^[k]) s x
/-- Definitional unfolding of `IsRepellingPeriodicPtOn`. -/
theorem isRepellingPeriodicPtOn_def (f : ℝ → ℝ) (s : Set ℝ) (k : ℕ) (x : ℝ) :
    IsRepellingPeriodicPtOn f s k x =
      (0 < k ∧ minimalPeriod f x = k ∧ IsRepellingFixedPtOn (f^[k]) s x) := by rfl
/-- Characterization of `IsRepellingPeriodicPtOn`. -/
@[simp] theorem isRepellingPeriodicPtOn_iff {f : ℝ → ℝ} {s : Set ℝ} {k : ℕ} {x : ℝ} :
    IsRepellingPeriodicPtOn f s k x ↔
      0 < k ∧ minimalPeriod f x = k ∧ IsRepellingFixedPtOn (f^[k]) s x := by exact Iff.rfl

/-- Period-$1$ repelling periodicity on $s$ coincides with `IsRepellingFixedPtOn`. -/
theorem isRepellingPeriodicPtOn_one_iff {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ} :
    IsRepellingPeriodicPtOn f s 1 x ↔ IsRepellingFixedPtOn f s x := by
  simp only [isRepellingPeriodicPtOn_iff, Nat.zero_lt_one, true_and, iterate_one,
    minimalPeriod_eq_one_iff_isFixedPt]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.2.1, h⟩⟩

private lemma exists_ball_deriv_sub_le {f : ℝ → ℝ} {d x ε : ℝ} (hd : HasDerivAt f d x)
    (hε : 0 < ε) : ∃ δ > 0, ∀ y, |y - x| < δ → |f y - f x - (y - x) * d| ≤ ε * |y - x| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (by
    filter_upwards [Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto.mp hd) ε hε] with y hy
    simpa [Real.dist_eq, Real.norm_eq_abs, smul_eq_mul, abs_nonneg] using hy)
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  rcases eq_or_ne y x with rfl | hyx
  · simp
  · have hp := abs_pos.mpr (sub_ne_zero.mpr hyx)
    have hm := mul_le_mul_of_nonneg_right (hball (by simpa [Real.dist_eq] using hy)).le hp.le
    rwa [mul_right_comm, inv_mul_cancel₀ hp.ne', one_mul] at hm

/-- An attracting fixed point in `Dynamics.IsAttractingFixedPt` is attracting on $s$. -/
theorem isAttractingFixedPtOn_of_isAttractingFixedPt {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hx : x ∈ s) (h : IsAttractingFixedPt f x) : IsAttractingFixedPtOn f s x := by
  let d := deriv f x; let c := (|d| + 1) / 2
  have hd : |d| < 1 := by simpa [Real.norm_eq_abs] using h.norm_deriv_lt_one
  have hc0 : 0 < c := by { dsimp [c]; positivity }; have hc1 : c < 1 := by dsimp [c]; linarith
  obtain ⟨δ, hδ, hb⟩ := exists_ball_deriv_sub_le h.differentiableAt.hasDerivAt
    (show 0 < c - |d| by dsimp [c]; linarith)
  have hstep : ∀ y, |y - x| < δ → |f y - x| ≤ c * |y - x| := fun y hy ↦ by
    have ha := abs_add_le (f y - f x - (y - x) * d) ((y - x) * d)
    rw [show _ + _ = f y - x by rw [h.isFixedPt.eq]; ring, abs_mul] at ha; linarith [hb y hy]
  refine ⟨hx, h.isFixedPt, Metric.ball x δ ∩ s, inter_mem (nhdsWithin_le_nhds
    (Metric.ball_mem_nhds x hδ)) self_mem_nhdsWithin, fun y hy ↦ ?_⟩
  have hind : ∀ n, |(f^[n]) y - x| < δ ∧ |(f^[n]) y - x| ≤ c ^ n * |y - x| := fun n ↦ by
    induction n with
    | zero => exact ⟨by simpa [Real.dist_eq] using hy.1, by simp⟩
    | succ n ih =>
      rw [iterate_succ_apply']; have h1 := hstep _ ih.1
      exact ⟨(h1.trans (mul_le_of_le_one_left (abs_nonneg _) hc1.le)).trans_lt ih.1,
        (h1.trans (mul_le_mul_of_nonneg_left ih.2 hc0.le)).trans_eq (by ring)⟩
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦
    (hind n).2) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1).mul_const _))

/-- Derivative attraction test on $s$ when $|f'(x)| < 1$. -/
theorem isAttractingFixedPtOn_of_abs_deriv_lt_one {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hx : x ∈ s) (hfix : IsFixedPt f x) (hdiff : DifferentiableAt ℝ f x)
    (hlt : |deriv f x| < 1) : IsAttractingFixedPtOn f s x :=
  isAttractingFixedPtOn_of_isAttractingFixedPt hx ⟨hfix, hdiff, by simpa [Real.norm_eq_abs]⟩

/-- A repelling fixed point in `Dynamics.IsRepellingFixedPt` is repelling on $s$. -/
theorem isRepellingFixedPtOn_of_isRepellingFixedPt {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hx : x ∈ s) (h : IsRepellingFixedPt f x) : IsRepellingFixedPtOn f s x := by
  let d := deriv f x; let c := (1 + |d|) / 2
  have hd : 1 < |d| := by simpa [Real.norm_eq_abs] using h.one_lt_norm_deriv
  have hc1 : 1 < c := by dsimp [c]; linarith
  obtain ⟨δ, hδ, hb⟩ := exists_ball_deriv_sub_le h.differentiableAt.hasDerivAt
    (show 0 < |d| - c by dsimp [c]; linarith)
  have hstep : ∀ y, |y - x| < δ → c * |y - x| ≤ |f y - x| := fun y hy ↦ by
    have ht := abs_sub (f y - x) (f y - f x - (y - x) * d)
    rw [show _ - _ = (y - x) * d by rw [h.isFixedPt.eq]; ring, abs_mul] at ht; linarith [hb y hy]
  refine ⟨hx, h.isFixedPt, Metric.ball x δ ∩ s, inter_mem (nhdsWithin_le_nhds
    (Metric.ball_mem_nhds x hδ)) self_mem_nhdsWithin, fun y _ hyx ↦ ?_⟩
  by_contra! hall
  have hind : ∀ n, c ^ n * |y - x| ≤ |(f^[n]) y - x| := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply']
      exact ((mul_le_mul_of_nonneg_left ih (by linarith)).trans' (by ring_nf; rfl)).trans
        (hstep _ (by simpa [Real.dist_eq] using (hall n).1))
  obtain ⟨n, hn⟩ := (tendsto_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt hc1).atTop_mul_const
    (abs_pos.mpr (sub_ne_zero.mpr hyx))) δ).exists
  linarith [hind n, show |(f^[n]) y - x| < δ by simpa [Real.dist_eq] using (hall n).1]

/-- Derivative repulsion test on $s$ when $1 < |f'(x)|$. -/
theorem isRepellingFixedPtOn_of_one_lt_abs_deriv {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hx : x ∈ s) (hfix : IsFixedPt f x) (hdiff : DifferentiableAt ℝ f x)
    (hlt : 1 < |deriv f x|) : IsRepellingFixedPtOn f s x :=
  isRepellingFixedPtOn_of_isRepellingFixedPt hx ⟨hfix, hdiff, by simpa [Real.norm_eq_abs]⟩

/-- Periodic derivative attraction bridge from `Dynamics.IsAttractingPeriodicPt`. -/
theorem isAttractingPeriodicPtOn_of_isAttractingPeriodicPt {f : ℝ → ℝ} {s : Set ℝ} {k : ℕ}
    {x : ℝ} (hx : x ∈ s) (hk : minimalPeriod f x = k) (h : IsAttractingPeriodicPt f k x) :
    IsAttractingPeriodicPtOn f s k x :=
  ⟨h.1, hk, isAttractingFixedPtOn_of_isAttractingFixedPt hx h.2⟩

/-- Periodic derivative repulsion bridge from `Dynamics.IsRepellingPeriodicPt`. -/
theorem isRepellingPeriodicPtOn_of_isRepellingPeriodicPt {f : ℝ → ℝ} {s : Set ℝ} {k : ℕ}
    {x : ℝ} (hx : x ∈ s) (hk : minimalPeriod f x = k) (h : IsRepellingPeriodicPt f k x) :
    IsRepellingPeriodicPtOn f s k x :=
  ⟨h.1, hk, isRepellingFixedPtOn_of_isRepellingFixedPt hx h.2⟩

private lemma nhdsWithin_Icc_eq_Ioo {x : ℝ} (hx : x ∈ Ioo 0 1) :
    nhdsWithin x (Icc 0 1) = nhdsWithin x (Ioo 0 1) := by
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp (by rwa [interior_Icc])),
    nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hx)]

/-- For $x \in (0, 1)$, attracting fixedness on $[0, 1]$ coincides with that on $(0, 1)$. -/
theorem isAttractingFixedPtOn_Icc_iff_Ioo {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioo 0 1) :
    IsAttractingFixedPtOn f (Icc 0 1) x ↔ IsAttractingFixedPtOn f (Ioo 0 1) x := by
  simp only [isAttractingFixedPtOn_iff, Ioo_subset_Icc_self hx, hx, nhdsWithin_Icc_eq_Ioo hx]
/-- For $x \in (0, 1)$, repelling fixedness on $[0, 1]$ coincides with that on $(0, 1)$. -/
theorem isRepellingFixedPtOn_Icc_iff_Ioo {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioo 0 1) :
    IsRepellingFixedPtOn f (Icc 0 1) x ↔ IsRepellingFixedPtOn f (Ioo 0 1) x := by
  simp only [isRepellingFixedPtOn_iff, Ioo_subset_Icc_self hx, hx, nhdsWithin_Icc_eq_Ioo hx]
/-- For $x \in (0, 1)$, attracting $k$-periodicity on $[0, 1]$ coincides with that on $(0, 1)$. -/
theorem isAttractingPeriodicPtOn_Icc_iff_Ioo {f : ℝ → ℝ} {k : ℕ} {x : ℝ} (hx : x ∈ Ioo 0 1) :
    IsAttractingPeriodicPtOn f (Icc 0 1) k x ↔ IsAttractingPeriodicPtOn f (Ioo 0 1) k x := by
  simp only [isAttractingPeriodicPtOn_iff, isAttractingFixedPtOn_Icc_iff_Ioo hx]
/-- For $x \in (0, 1)$, repelling $k$-periodicity on $[0, 1]$ coincides with that on $(0, 1)$. -/
theorem isRepellingPeriodicPtOn_Icc_iff_Ioo {f : ℝ → ℝ} {k : ℕ} {x : ℝ} (hx : x ∈ Ioo 0 1) :
    IsRepellingPeriodicPtOn f (Icc 0 1) k x ↔ IsRepellingPeriodicPtOn f (Ioo 0 1) k x := by
  simp only [isRepellingPeriodicPtOn_iff, isRepellingFixedPtOn_Icc_iff_Ioo hx]

end TopologicalStability

section EwaIntervalDynamics

private lemma ewaMap_denom_pos {a b σ x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < x ^ (1 - σ) + (1 - x) ^ (1 - σ) * Real.exp (a * (x - b)) :=
  add_pos (Real.rpow_pos_of_pos hx0 _)
    (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hx1) _) (Real.exp_pos _))

private lemma rpow_one_sub_eq {z : ℝ} (hz : 0 < z) (σ : ℝ) : z ^ (1 - σ) = z ^ (-σ) * z := by
  rw [show (1 : ℝ) - σ = -σ + 1 by ring, Real.rpow_add hz, Real.rpow_one]

private lemma ewaMap_ge_mul_near_zero {a b σ x : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hx0 : 0 < x) (hx_b : x ≤ b / 2)
    (hx_r : x ≤ (1 - Real.exp (-a * (b / 2))) / 2) :
    (2 / (1 + Real.exp (-a * (b / 2)))) * x ≤ ewaMap a b σ x := by
  rw [ewaMap_apply]; have hx1 : x < 1 := by linarith [hb.2]
  have hrp : x ≤ x ^ (1 - σ) := by simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge (y := 1) (z := 1 - σ) hx0 hx1.le (by linarith)
  have ht2 : (1 - x) ^ (1 - σ) * Real.exp (a * (x - b)) ≤ Real.exp (-a * (b / 2)) :=
    (mul_le_mul (Real.rpow_le_one (by linarith) (by linarith) (by linarith))
      (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (ewaMap_denom_pos hx0 hx1)]
  linarith [mul_le_mul_of_nonneg_right hx_r (Real.rpow_pos_of_pos hx0 (1 - σ)).le,
    (mul_le_mul_of_nonneg_left ht2 hx0.le).trans
      ((mul_le_mul_of_nonneg_right hrp (Real.exp_pos _).le).trans_eq (mul_comm _ _))]

/-- For $a > 0$, $b \in (0, 1)$, and $\sigma \in [0, 1)$, $0$ is repelling on $[0, 1]$. -/
theorem isRepellingFixedPtOn_ewaMap_zero {a b σ : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) : IsRepellingFixedPtOn (ewaMap a b σ) (Icc 0 1) 0 := by
  refine ⟨⟨le_rfl, zero_le_one⟩, ewaMap_zero hσ1, ?_⟩
  let r := Real.exp (-a * (b / 2)); let δ := min (b / 2) ((1 - r) / 2); let c := 2 / (1 + r)
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [hb.1])
  have hδ : 0 < δ := lt_min (by linarith [hb.1]) (by linarith)
  have hc1 : 1 < c := (one_lt_div (by positivity)).mpr (by linarith)
  refine ⟨Icc 0 δ, Filter.mem_of_superset (inter_mem (nhdsWithin_le_nhds (Iic_mem_nhds hδ))
    self_mem_nhdsWithin) fun _ hx ↦ ⟨hx.2.1, hx.1⟩, fun y hy hy0 ↦ ?_⟩
  have hy_pos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0); by_contra! hall
  have hind : ∀ n : ℕ, y + (n : ℝ) * ((c - 1) * y) ≤ ((ewaMap a b σ)^[n]) y := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply']
      have hge : y ≤ ((ewaMap a b σ)^[n]) y := (le_add_of_nonneg_right (by positivity)).trans ih
      have hm : c * ((ewaMap a b σ)^[n]) y ≤ ewaMap a b σ (((ewaMap a b σ)^[n]) y) :=
        ewaMap_ge_mul_near_zero ha hb hσ0 hσ1 (lt_of_lt_of_le hy_pos hge)
          (le_trans (hall n).2 (min_le_left _ _)) (le_trans (hall n).2 (min_le_right _ _))
      have := mul_le_mul_of_nonneg_left hge (sub_nonneg.mpr hc1.le); push_cast; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (δ / ((c - 1) * y))
  linarith [(div_lt_iff₀ (mul_pos (sub_pos.mpr hc1) hy_pos)).mp hn, hind n, (hall n).2]

/-- For $a > 0$, $b \in (0, 1)$, and $\sigma \in [0, 1)$, $1$ is repelling on $[0, 1]$. -/
theorem isRepellingFixedPtOn_ewaMap_one {a b σ : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) : IsRepellingFixedPtOn (ewaMap a b σ) (Icc 0 1) 1 := by
  obtain ⟨_, _, U, hU, hrep⟩ := isRepellingFixedPtOn_ewaMap_zero (b := 1 - b) (σ := σ)
    ha ⟨by linarith [hb.2], by linarith [hb.1]⟩ hσ0 hσ1
  obtain ⟨V, hV, hVs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
  refine ⟨⟨zero_le_one, le_rfl⟩, ewaMap_one hσ1, (fun x : ℝ ↦ 1 - x) ⁻¹' U ∩ Icc 0 1,
    Filter.mem_of_superset (inter_mem (nhdsWithin_le_nhds ((continuous_const.sub
      continuous_id).continuousAt (by simpa using hV))) self_mem_nhdsWithin)
      fun _ hx ↦ ⟨hVs ⟨hx.1, sub_nonneg.mpr hx.2.2, sub_le_self 1 hx.2.1⟩, hx.2⟩,
    fun y hy hy1 ↦ ?_⟩
  obtain ⟨n, hn⟩ := hrep (1 - y) hy.1 (sub_ne_zero.mpr (Ne.symm hy1))
  exact ⟨n, fun hm ↦ hn (by rw [iterate_ewaMap_one_sub hσ1.le hy.2 n]; exact hm.1)⟩

/-- First derivative `HasDerivAt` formula for $f_{a,b,\sigma}$ at $x \in (0, 1)$. -/
theorem hasDerivAt_ewaMap {a b σ x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (ewaMap a b σ) ((x * (1 - x)) ^ (-σ) * Real.exp (a * (x - b)) *
      (1 - σ - a * x * (1 - x)) /
        (x ^ (1 - σ) + (1 - x) ^ (1 - σ) * Real.exp (a * (x - b))) ^ 2) x := by
  rw [ewaMap_def]; have hx0 := hx.1; have hx1 := sub_pos.mpr hx.2
  have hdu := (hasDerivAt_id x).rpow_const (p := 1 - σ) (Or.inl hx0.ne')
  have hdv := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const
    (p := 1 - σ) (Or.inl hx1.ne')
  refine (hdu.div (hdu.add (hdv.mul ((((hasDerivAt_id x).sub_const b).const_mul a).exp)))
    (ewaMap_denom_pos hx0 hx.2).ne').congr_deriv ?_
  dsimp only [id, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
  rw [show 1 - σ - 1 = -σ by ring, rpow_one_sub_eq hx0 σ, rpow_one_sub_eq hx1 σ,
    Real.mul_rpow hx0.le hx1.le]; ring

/-- Derivative formula for `ewaMap` on $(0, 1)$. -/
theorem deriv_ewaMap_eq {a b σ x : ℝ} (hx : x ∈ Ioo 0 1) :
    deriv (ewaMap a b σ) x = (x * (1 - x)) ^ (-σ) * Real.exp (a * (x - b)) *
      (1 - σ - a * x * (1 - x)) /
        (x ^ (1 - σ) + (1 - x) ^ (1 - σ) * Real.exp (a * (x - b))) ^ 2 :=
  (hasDerivAt_ewaMap hx).deriv

/-- Factored derivative formula for `ewaMap` on $(0, 1)$. -/
theorem deriv_ewaMap_eq_mul {a b σ x : ℝ} (hx : x ∈ Ioo 0 1) :
    deriv (ewaMap a b σ) x =
      ewaMap a b σ x * (1 - ewaMap a b σ x) * ((1 - σ) / (x * (1 - x)) - a) := by
  rw [deriv_ewaMap_eq hx, ewaMap_apply]; have hx0 := hx.1; have hx1 := sub_pos.mpr hx.2
  have hD : x ^ (-σ) * x + (1 - x) ^ (-σ) * (1 - x) * Real.exp (a * (x - b)) ≠ 0 := by
    rw [← rpow_one_sub_eq hx0 σ, ← rpow_one_sub_eq hx1 σ]; exact (ewaMap_denom_pos hx0 hx.2).ne'
  rw [rpow_one_sub_eq hx0 σ, rpow_one_sub_eq hx1 σ, Real.mul_rpow hx0.le hx1.le]
  field_simp [hD, hx0.ne', hx1.ne']; ring

/-- Derivative of `ewaMap` at an interior fixed point $\bar{x} \in (0, 1)$. -/
theorem deriv_ewaMap_of_isFixedPt {a b σ x : ℝ} (hx : x ∈ Ioo 0 1)
    (hfix : IsFixedPt (ewaMap a b σ) x) : deriv (ewaMap a b σ) x = 1 - σ - a * x * (1 - x) := by
  rw [deriv_ewaMap_eq_mul hx, hfix.eq]; field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne']

/-- Left critical point $c_l = \frac{1 - \sqrt{1 - 4(1 - \sigma)/a}}{2}$ of `ewaMap`. -/
@[nolint defsWithUnderscore]
noncomputable def ewaCritLeft (a σ : ℝ) : ℝ := (1 - Real.sqrt (1 - 4 * (1 - σ) / a)) / 2
/-- Definitional unfolding of `ewaCritLeft`. -/
theorem ewaCritLeft_def :
    ewaCritLeft = fun a σ : ℝ ↦ (1 - Real.sqrt (1 - 4 * (1 - σ) / a)) / 2 := by rfl
/-- Evaluation formula for `ewaCritLeft`. -/
@[simp] theorem ewaCritLeft_apply (a σ : ℝ) :
    ewaCritLeft a σ = (1 - Real.sqrt (1 - 4 * (1 - σ) / a)) / 2 := by rfl

/-- Right critical point $c_r = \frac{1 + \sqrt{1 - 4(1 - \sigma)/a}}{2}$ of `ewaMap`. -/
@[nolint defsWithUnderscore]
noncomputable def ewaCritRight (a σ : ℝ) : ℝ := (1 + Real.sqrt (1 - 4 * (1 - σ) / a)) / 2
/-- Definitional unfolding of `ewaCritRight`. -/
theorem ewaCritRight_def :
    ewaCritRight = fun a σ : ℝ ↦ (1 + Real.sqrt (1 - 4 * (1 - σ) / a)) / 2 := by rfl
/-- Evaluation formula for `ewaCritRight`. -/
@[simp] theorem ewaCritRight_apply (a σ : ℝ) :
    ewaCritRight a σ = (1 + Real.sqrt (1 - 4 * (1 - σ) / a)) / 2 := by rfl

/-- Reflection symmetry $c_l + c_r = 1$. -/
theorem ewaCritLeft_add_ewaCritRight (a σ : ℝ) : ewaCritLeft a σ + ewaCritRight a σ = 1 := by
  rw [ewaCritLeft_apply, ewaCritRight_apply]; ring

/-- Product identity $c_l (1 - c_l) = (1 - \sigma) / a$. -/
theorem ewaCritLeft_mul_one_sub {a σ : ℝ} (ha : 0 < a) (haσ : 4 * (1 - σ) ≤ a) :
    ewaCritLeft a σ * (1 - ewaCritLeft a σ) = (1 - σ) / a := by
  rw [ewaCritLeft_apply]; set s := Real.sqrt (1 - 4 * (1 - σ) / a)
  have hsq : s ^ 2 = 1 - 4 * (1 - σ) / a := Real.sq_sqrt (by rwa [sub_nonneg, div_le_one ha])
  ring_nf; rw [hsq]; ring
/-- Product identity $c_r (1 - c_r) = (1 - \sigma) / a$. -/
theorem ewaCritRight_mul_one_sub {a σ : ℝ} (ha : 0 < a) (haσ : 4 * (1 - σ) ≤ a) :
    ewaCritRight a σ * (1 - ewaCritRight a σ) = (1 - σ) / a := by
  rw [show ewaCritRight a σ = 1 - ewaCritLeft a σ by linarith [ewaCritLeft_add_ewaCritRight a σ],
    sub_sub_cancel, mul_comm]; exact ewaCritLeft_mul_one_sub ha haσ

/-- For $a > 0$, $\sigma < 1$, and $4(1 - \sigma) \le a$, $c_l \in (0, 1)$. -/
theorem ewaCritLeft_mem_Ioo {a σ : ℝ} (ha : 0 < a) (hσ : σ < 1) (haσ : 4 * (1 - σ) ≤ a) :
    ewaCritLeft a σ ∈ Ioo 0 1 := by
  rw [ewaCritLeft_apply]
  have := (Real.sqrt_lt_sqrt (by rwa [sub_nonneg, div_le_one ha] : 0 ≤ 1 - 4 * (1 - σ) / a)
    (by linarith [div_pos (by linarith : 0 < 4 * (1 - σ)) ha])).trans_eq Real.sqrt_one
  have := Real.sqrt_nonneg (1 - 4 * (1 - σ) / a); constructor <;> linarith
/-- For $a > 0$, $\sigma < 1$, and $4(1 - \sigma) \le a$, $c_r \in (0, 1)$. -/
theorem ewaCritRight_mem_Ioo {a σ : ℝ} (ha : 0 < a) (hσ : σ < 1) (haσ : 4 * (1 - σ) ≤ a) :
    ewaCritRight a σ ∈ Ioo 0 1 := by
  have ⟨_, _⟩ := ewaCritLeft_mem_Ioo ha hσ haσ
  have := ewaCritLeft_add_ewaCritRight a σ; constructor <;> linarith

private lemma deriv_ewaMap_eq_zero_of_mul {a b σ x : ℝ} (ha : a ≠ 0) (hx : x ∈ Ioo 0 1)
    (hmul : x * (1 - x) = (1 - σ) / a) : deriv (ewaMap a b σ) x = 0 := by
  rw [deriv_ewaMap_eq hx, show 1 - σ - a * x * (1 - x) = 0 by
    rw [mul_assoc, hmul, mul_div_cancel₀ _ ha, sub_self], mul_zero, zero_div]

/-- Vanishing derivative at `ewaCritLeft`. -/
theorem deriv_ewaMap_ewaCritLeft {a b σ : ℝ} (ha : 0 < a) (hσ : σ < 1)
    (haσ : 4 * (1 - σ) ≤ a) : deriv (ewaMap a b σ) (ewaCritLeft a σ) = 0 :=
  deriv_ewaMap_eq_zero_of_mul ha.ne' (ewaCritLeft_mem_Ioo ha hσ haσ)
    (ewaCritLeft_mul_one_sub ha haσ)
/-- Vanishing derivative at `ewaCritRight`. -/
theorem deriv_ewaMap_ewaCritRight {a b σ : ℝ} (ha : 0 < a) (hσ : σ < 1)
    (haσ : 4 * (1 - σ) ≤ a) : deriv (ewaMap a b σ) (ewaCritRight a σ) = 0 :=
  deriv_ewaMap_eq_zero_of_mul ha.ne' (ewaCritRight_mem_Ioo ha hσ haσ)
    (ewaCritRight_mul_one_sub ha haσ)

private lemma deriv_ewaMap_pos_of_ne_half {a b σ x : ℝ} (ha : 0 < a)
    (haσ : a ≤ 4 * (1 - σ)) (hx : x ∈ Ioo 0 1) (hne : x ≠ 1 / 2) :
    0 < deriv (ewaMap a b σ) x := by
  rw [deriv_ewaMap_eq hx]; have := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have : x * (1 - x) < 1 / 4 := by linarith [show x * (1 - x) = 1 / 4 - (x - 1 / 2) ^ 2 by ring]
  have hden := ewaMap_denom_pos (a := a) (b := b) (σ := σ) hx.1 hx.2
  exact div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) _)
    (Real.exp_pos _)) (by nlinarith)) (sq_pos_of_pos hden)

/-- For $0 < a \le 4(1 - \sigma)$ and $\sigma < 1$, `ewaMap a b σ` is strictly increasing on
$[0, 1]$. -/
theorem strictMonoOn_ewaMap_Icc {a b σ : ℝ} (ha : 0 < a) (hσ : σ < 1)
    (haσ : a ≤ 4 * (1 - σ)) : StrictMonoOn (ewaMap a b σ) (Icc 0 1) := by
  have hseg : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → 1 / 2 ∉ Ioo u v →
      StrictMonoOn (ewaMap a b σ) (Icc u v) := fun u v hu _ hv hhalf ↦
    strictMonoOn_of_deriv_pos (convex_Icc u v) ((continuousOn_ewaMap_Icc (a := a) (b := b)
      hσ.le).mono (Icc_subset_Icc hu hv)) fun x hx ↦ by
      rw [interior_Icc] at hx; exact deriv_ewaMap_pos_of_ne_half ha haσ
        ⟨by linarith [hx.1], by linarith [hx.2]⟩ (fun h ↦ hhalf (h ▸ hx))
  have hl := hseg 0 (1 / 2) le_rfl (by norm_num) (by norm_num) (fun h ↦ by linarith [h.2])
  have hr := hseg (1 / 2) 1 (by norm_num) (by norm_num) le_rfl (fun h ↦ by linarith [h.1])
  intro x hx y hy hxy
  rcases le_or_gt y (1 / 2) with hyh | hyh; · exact hl ⟨hx.1, hxy.le.trans hyh⟩ ⟨hy.1, hyh⟩ hxy
  rcases le_or_gt (1 / 2) x with hxh | hxh; · exact hr ⟨hxh, hx.2⟩ ⟨hxh.trans hxy.le, hy.2⟩ hxy
  exact (hl ⟨hx.1, hxh.le⟩ ⟨by norm_num, le_rfl⟩ hxh).trans
    (hr ⟨le_rfl, by norm_num⟩ ⟨hyh.le, hy.2⟩ hyh)

/-- At $\sigma = 1$ and $a > 0$, `ewaMap a b 1` is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_ewaMap_sigma_one {a : ℝ} (ha : 0 < a) (b : ℝ) : StrictAnti (ewaMap a b 1) := by
  intro x y hxy; simp only [ewaMap_sigma_one]
  have := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy b) ha)
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- At $\sigma = 1$, `ewaMap a b 1` maps every $x \in \mathbb{R}$ into $(0, 1)$. -/
theorem ewaMap_sigma_one_mem_Ioo (a b x : ℝ) : ewaMap a b 1 x ∈ Ioo 0 1 := by
  rw [ewaMap_sigma_one]; have := Real.exp_pos (a * (x - b))
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- At $\sigma = 1$, `ewaMap a b 1` maps $[0, 1]$ into $(0, 1)$. -/
theorem mapsTo_ewaMap_sigma_one_Icc_Ioo (a b : ℝ) : MapsTo (ewaMap a b 1) (Icc 0 1) (Ioo 0 1) :=
  fun x _ ↦ ewaMap_sigma_one_mem_Ioo a b x

end EwaIntervalDynamics

section ConjugacyAndTransfer

/-- Forward coordinate change $h(x) = \frac{1}{a} \log\left(\frac{1 - x}{x}\right)$. -/
@[nolint defsWithUnderscore]
noncomputable def ewaToReal (a x : ℝ) : ℝ := (1 / a) * Real.log ((1 - x) / x)
/-- Definitional unfolding of `ewaToReal`. -/
theorem ewaToReal_def : ewaToReal = fun a x : ℝ ↦ (1 / a) * Real.log ((1 - x) / x) := by rfl
/-- Evaluation formula for `ewaToReal`. -/
@[simp] theorem ewaToReal_apply (a x : ℝ) :
    ewaToReal a x = (1 / a) * Real.log ((1 - x) / x) := by rfl

/-- Inverse coordinate change $h^{-1}(y) = \frac{1}{\exp(a y) + 1}$. -/
@[nolint defsWithUnderscore]
noncomputable def ewaFromReal (a y : ℝ) : ℝ := 1 / (Real.exp (a * y) + 1)
/-- Definitional unfolding of `ewaFromReal`. -/
theorem ewaFromReal_def : ewaFromReal = fun a y : ℝ ↦ 1 / (Real.exp (a * y) + 1) := by rfl
/-- Evaluation formula for `ewaFromReal`. -/
@[simp] theorem ewaFromReal_apply (a y : ℝ) :
    ewaFromReal a y = 1 / (Real.exp (a * y) + 1) := by rfl

/-- For all $a, y \in \mathbb{R}$, $h^{-1}(y) \in (0, 1)$. -/
theorem ewaFromReal_mem_Ioo (a y : ℝ) : ewaFromReal a y ∈ Ioo 0 1 := by
  rw [ewaFromReal_apply]; have := Real.exp_pos (a * y)
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- Left inverse identity $h^{-1}(h(x)) = x$ for $a \neq 0$ and $x \in (0, 1)$. -/
theorem ewaFromReal_ewaToReal {a x : ℝ} (ha : a ≠ 0) (hx : x ∈ Ioo 0 1) :
    ewaFromReal a (ewaToReal a x) = x := by
  rw [ewaFromReal_apply, ewaToReal_apply,
    show a * (1 / a * Real.log ((1 - x) / x)) = Real.log ((1 - x) / x) by field_simp [ha],
    Real.exp_log (div_pos (sub_pos.mpr hx.2) hx.1)]
  field_simp [hx.1.ne']; ring

/-- Right inverse identity $h(h^{-1}(y)) = y$ for $a \neq 0$ and $y \in \mathbb{R}$. -/
theorem ewaToReal_ewaFromReal {a y : ℝ} (ha : a ≠ 0) : ewaToReal a (ewaFromReal a y) = y := by
  rw [ewaToReal_apply, ewaFromReal_apply]; have hD : Real.exp (a * y) + 1 ≠ 0 := by positivity
  rw [show (1 - 1 / (Real.exp (a * y) + 1)) / (1 / (Real.exp (a * y) + 1)) = Real.exp (a * y) by
    field_simp [hD]; ring, Real.log_exp]; field_simp [ha]

private lemma injOn_ewaToReal {a : ℝ} (ha : a ≠ 0) : InjOn (ewaToReal a) (Ioo 0 1) :=
  fun _ hx _ hy hxy ↦ by rw [← ewaFromReal_ewaToReal ha hx, hxy, ewaFromReal_ewaToReal ha hy]

/-- For $a > 0$, `ewaToReal a` is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_ewaToReal {a : ℝ} (ha : 0 < a) : StrictAntiOn (ewaToReal a) (Ioo 0 1) := by
  intro x hx y hy hxy; rw [ewaToReal_apply, ewaToReal_apply]
  exact mul_lt_mul_of_pos_left (Real.log_lt_log (div_pos (sub_pos.mpr hy.2) hy.1)
    (by rw [div_lt_div_iff₀ hy.1 hx.1]; nlinarith)) (one_div_pos.mpr ha)

/-- For $a > 0$, `ewaFromReal a` is strictly decreasing on $\mathbb{R}$. -/
theorem strictAnti_ewaFromReal {a : ℝ} (ha : 0 < a) : StrictAnti (ewaFromReal a) := by
  intro x y hxy; rw [ewaFromReal_apply, ewaFromReal_apply]
  exact one_div_lt_one_div_of_lt (by positivity)
    (by linarith [Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy ha)])

/-- Derivative formula for `ewaToReal a` at $x \in (0, 1)$. -/
theorem hasDerivAt_ewaToReal {a x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (ewaToReal a) (-1 / (a * x * (1 - x))) x := by
  rw [ewaToReal_def]; have hx0 := hx.1; have hx1 := sub_pos.mpr hx.2
  have hlog : HasDerivAt (fun z : ℝ ↦ Real.log ((1 - z) / z)) (-1 / (x * (1 - x))) x :=
    ((((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).fun_div
      (hasDerivAt_id x) hx0.ne').log (div_pos hx1 hx0).ne').congr_deriv
        (by dsimp; field_simp [hx0.ne', hx1.ne']; ring)
  exact (hlog.const_mul (1 / a)).congr_deriv (by
    by_cases ha : a = 0 <;> [simp [ha]; field_simp [ha, hx0.ne', hx1.ne']])

/-- Derivative formula for `ewaFromReal a` at $y \in \mathbb{R}$. -/
theorem hasDerivAt_ewaFromReal (a y : ℝ) :
    HasDerivAt (ewaFromReal a) (-a * Real.exp (a * y) / (Real.exp (a * y) + 1) ^ 2) y := by
  rw [ewaFromReal_def]
  exact ((hasDerivAt_const y (1 : ℝ)).fun_div (((by simpa using (hasDerivAt_id y).const_mul a :
    HasDerivAt (fun z : ℝ ↦ a * z) a y).exp).add_const (1 : ℝ)) (by positivity)).congr_deriv
    (by ring)

/-- `ewaFromReal a` is continuous on $\mathbb{R}$. -/
theorem continuous_ewaFromReal (a : ℝ) : Continuous (ewaFromReal a) :=
  continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_ewaFromReal a y).continuousAt

/-- `ewaToReal a` is continuous at every $x \in (0, 1)$. -/
theorem continuousAt_ewaToReal {a x : ℝ} (hx : x ∈ Ioo 0 1) : ContinuousAt (ewaToReal a) x :=
  (hasDerivAt_ewaToReal hx).continuousAt

/-- Conjugacy homeomorphism $h : (0, 1) \simeq_t \mathbb{R}$ for $a \neq 0$. -/
@[nolint defsWithUnderscore]
noncomputable def ewaConjugacyHomeomorph {a : ℝ} (ha : a ≠ 0) : Ioo (0 : ℝ) 1 ≃ₜ ℝ where
  toFun x := ewaToReal a x.1
  invFun y := ⟨ewaFromReal a y, ewaFromReal_mem_Ioo a y⟩
  left_inv x := Subtype.ext (ewaFromReal_ewaToReal ha x.2)
  right_inv _ := ewaToReal_ewaFromReal ha
  continuous_toFun := continuous_iff_continuousAt.mpr fun x ↦
    (continuousAt_ewaToReal x.2).comp continuousAt_subtype_val
  continuous_invFun := Continuous.subtype_mk (continuous_ewaFromReal a) _
/-- Evaluation formula for `ewaConjugacyHomeomorph`. -/
@[simp] theorem ewaConjugacyHomeomorph_apply {a : ℝ} (ha : a ≠ 0) (x : Ioo (0 : ℝ) 1) :
    ewaConjugacyHomeomorph ha x = ewaToReal a x.1 := by rfl
/-- Inverse evaluation formula for `ewaConjugacyHomeomorph`. -/
@[simp] theorem ewaConjugacyHomeomorph_symm_apply {a : ℝ} (ha : a ≠ 0) (y : ℝ) :
    ((ewaConjugacyHomeomorph ha).symm y : ℝ) = ewaFromReal a y := by rfl

/-- Inverse conjugacy $h^{-1}(F_{a,b,\sigma}(y)) = f_{a,b,\sigma}(h^{-1}(y))$ on $\mathbb{R}$. -/
theorem ewaFromReal_ewaConjugateMap (a b σ y : ℝ) :
    ewaFromReal a (ewaConjugateMap a b σ y) = ewaMap a b σ (ewaFromReal a y) := by
  set x := ewaFromReal a y; have hx0 : 0 < x := (ewaFromReal_mem_Ioo a y).1
  have h1x : 1 - x = Real.exp (a * y) * x := by dsimp [x]; rw [ewaFromReal_apply]; field_simp
    [(by positivity : Real.exp (a * y) + 1 ≠ 0)]; ring
  rw [ewaConjugateMap_apply, ewaMap_apply, show 1 / (Real.exp (a * y) + 1) = x from
    (ewaFromReal_apply a y).symm, ewaFromReal_apply, show Real.exp (a * ((1 - σ) * y + x - b)) =
    Real.exp (a * y) ^ (1 - σ) * Real.exp (a * (x - b)) by
    rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring, h1x,
    Real.mul_rpow (Real.exp_pos _).le hx0.le]
  field_simp [(Real.rpow_pos_of_pos hx0 (1 - σ)).ne',
    (by positivity : Real.exp (a * y) ^ (1 - σ) * Real.exp (a * (x - b)) + 1 ≠ 0)]; ring

/-- Topological conjugacy $h(f_{a,b,\sigma}(x)) = F_{a,b,\sigma}(h(x))$ on $(0, 1)$. -/
theorem ewaToReal_ewaMap {a b σ x : ℝ} (ha : a ≠ 0) (hx : x ∈ Ioo 0 1) :
    ewaToReal a (ewaMap a b σ x) = ewaConjugateMap a b σ (ewaToReal a x) := by
  conv_lhs => rw [← ewaFromReal_ewaToReal ha hx, ← ewaFromReal_ewaConjugateMap]
  exact ewaToReal_ewaFromReal ha

/-- Iterated inverse conjugacy
$h^{-1}(F_{a,b,\sigma}^{[n]}(y)) = f_{a,b,\sigma}^{[n]}(h^{-1}(y))$. -/
theorem ewaFromReal_iterate_ewaConjugateMap (a b σ : ℝ) (n : ℕ) (y : ℝ) :
    ewaFromReal a (((ewaConjugateMap a b σ)^[n]) y) = ((ewaMap a b σ)^[n]) (ewaFromReal a y) :=
  Semiconj.iterate_right (ewaFromReal_ewaConjugateMap a b σ) n y

/-- Iterated topological conjugacy $h(f_{a,b,\sigma}^{[n]}(x)) = F_{a,b,\sigma}^{[n]}(h(x))$. -/
theorem ewaToReal_iterate_ewaMap {a b σ x : ℝ} (ha : a ≠ 0) (hx : x ∈ Ioo 0 1) (n : ℕ) :
    ewaToReal a (((ewaMap a b σ)^[n]) x) = ((ewaConjugateMap a b σ)^[n]) (ewaToReal a x) := by
  conv_lhs => rw [← ewaFromReal_ewaToReal ha hx, ← ewaFromReal_iterate_ewaConjugateMap]
  exact ewaToReal_ewaFromReal ha

private lemma conj_isFixedPt_iff {a : ℝ} (ha : a ≠ 0) {f F : ℝ → ℝ}
    (hsemi : Semiconj (ewaFromReal a) F f) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    IsFixedPt f x ↔ IsFixedPt F (ewaToReal a x) :=
  ⟨fun hfx ↦ by change F (ewaToReal a x) = ewaToReal a x; rw [← ewaToReal_ewaFromReal ha
    (y := F _), hsemi _, ewaFromReal_ewaToReal ha hx, hfx.eq],
   fun hFx ↦ by change f x = x; rw [← ewaFromReal_ewaToReal ha hx, ← hsemi _, hFx.eq]⟩

/-- Fixed-point correspondence between `ewaMap` and `ewaConjugateMap`. -/
theorem isFixedPt_ewaMap_iff_ewaConjugateMap {a b σ x : ℝ} (ha : a ≠ 0) (hx : x ∈ Ioo 0 1) :
    IsFixedPt (ewaMap a b σ) x ↔ IsFixedPt (ewaConjugateMap a b σ) (ewaToReal a x) :=
  conj_isFixedPt_iff ha (ewaFromReal_ewaConjugateMap a b σ) hx
/-- Fixed-point correspondence from `ewaConjugateMap` to `ewaMap`. -/
theorem isFixedPt_ewaConjugateMap_iff_ewaMap {a b σ y : ℝ} (ha : a ≠ 0) :
    IsFixedPt (ewaConjugateMap a b σ) y ↔ IsFixedPt (ewaMap a b σ) (ewaFromReal a y) := by
  simpa only [ewaToReal_ewaFromReal ha] using (isFixedPt_ewaMap_iff_ewaConjugateMap
    (a := a) (b := b) (σ := σ) ha (ewaFromReal_mem_Ioo a y)).symm

/-- Minimal-period equality between `ewaMap` and `ewaConjugateMap` for $x \in (0, 1)$. -/
theorem minimalPeriod_ewaMap_eq_ewaConjugateMap {a b σ x : ℝ} (ha : a ≠ 0) (hx : x ∈ Ioo 0 1) :
    minimalPeriod (ewaMap a b σ) x = minimalPeriod (ewaConjugateMap a b σ) (ewaToReal a x) :=
  minimalPeriod_eq_minimalPeriod_iff.mpr fun n ↦
    conj_isFixedPt_iff ha (Semiconj.iterate_right (ewaFromReal_ewaConjugateMap a b σ) n) hx
/-- Minimal-period equality between `ewaConjugateMap` and `ewaMap` for $y \in \mathbb{R}$. -/
theorem minimalPeriod_ewaConjugateMap_eq_ewaMap {a b σ y : ℝ} (ha : a ≠ 0) :
    minimalPeriod (ewaConjugateMap a b σ) y = minimalPeriod (ewaMap a b σ) (ewaFromReal a y) := by
  simpa only [ewaToReal_ewaFromReal ha] using (minimalPeriod_ewaMap_eq_ewaConjugateMap
    (a := a) (b := b) (σ := σ) ha (ewaFromReal_mem_Ioo a y)).symm

private lemma differentiable_iterate_ewaConjugateMap (a b σ : ℝ) (k : ℕ) :
    Differentiable ℝ ((ewaConjugateMap a b σ)^[k]) := by
  induction k with
  | zero => exact differentiable_id
  | succ k ih =>
    rw [iterate_succ']
    exact Differentiable.comp (fun y ↦ (hasDerivAt_ewaConjugateMap a b σ y).differentiableAt) ih

/-- Chain-rule multiplier equality at any $k$-periodic point $x \in (0, 1)$. -/
theorem deriv_iterate_ewaMap_eq_deriv_iterate_ewaConjugateMap {a b σ x : ℝ} {k : ℕ}
    (ha : a ≠ 0) (hx : x ∈ Ioo 0 1) (hper : IsPeriodicPt (ewaMap a b σ) k x) :
    deriv ((ewaMap a b σ)^[k]) x = deriv ((ewaConjugateMap a b σ)^[k]) (ewaToReal a x) := by
  have hIoo := isOpen_Ioo.mem_nhds hx
  have hd_h := (hasDerivAt_ewaToReal (a := a) hx).differentiableAt.hasDerivAt
  have hd_Fk := (differentiable_iterate_ewaConjugateMap a b σ k (ewaToReal a x)).hasDerivAt
  have hd_hinv := (hasDerivAt_ewaFromReal a (ewaToReal a x)).differentiableAt.hasDerivAt
  have h_id : (fun z ↦ ewaFromReal a (ewaToReal a z)) =ᶠ[nhds x] id :=
    eventually_of_mem hIoo fun _ hz ↦ ewaFromReal_ewaToReal ha hz
  have hinv_h : deriv (ewaFromReal a) (ewaToReal a x) * deriv (ewaToReal a) x = 1 := by
    simpa [hasDerivAt_id x] using
      ((hd_hinv.comp x hd_h).congr_of_eventuallyEq h_id.symm).deriv.symm
  have hFk_fix : ((ewaConjugateMap a b σ)^[k]) (ewaToReal a x) = ewaToReal a x := by
    rw [← ewaToReal_iterate_ewaMap ha hx k, hper.eq]
  have h_conj : ((ewaFromReal a ∘ (ewaConjugateMap a b σ)^[k]) ∘ ewaToReal a) =ᶠ[nhds x]
      ((ewaMap a b σ)^[k]) := eventually_of_mem hIoo fun _ hz ↦ by
    simp only [Function.comp_apply, ewaFromReal_iterate_ewaConjugateMap,
      ewaFromReal_ewaToReal ha hz]
  have hd_fk := (((by rwa [hFk_fix] : HasDerivAt (ewaFromReal a) _ _).comp (ewaToReal a x)
    hd_Fk).comp x hd_h).congr_of_eventuallyEq h_conj.symm
  rw [hd_fk.deriv, mul_right_comm, hinv_h, one_mul]

/-- Multiplier equality at any interior fixed point $x \in (0, 1)$. -/
theorem deriv_ewaMap_eq_deriv_ewaConjugateMap_of_isFixedPt {a b σ x : ℝ} (ha : a ≠ 0)
    (hx : x ∈ Ioo 0 1) (hfix : IsFixedPt (ewaMap a b σ) x) :
    deriv (ewaMap a b σ) x = deriv (ewaConjugateMap a b σ) (ewaToReal a x) := by
  simpa using deriv_iterate_ewaMap_eq_deriv_iterate_ewaConjugateMap ha hx (k := 1) hfix

private lemma conj_preimage_nhds {a x : ℝ} (ha : a ≠ 0) (hx : x ∈ Ioo 0 1) {U : Set ℝ}
    (hU : U ∈ nhdsWithin x (Ioo 0 1)) :
    ewaFromReal a ⁻¹' U ∈ nhdsWithin (ewaToReal a x) univ := by
  rw [nhdsWithin_univ]; exact (continuous_ewaFromReal a).continuousAt.preimage_mem_nhds
    (by simpa only [ewaFromReal_ewaToReal ha hx] using
      (nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hx) ▸ hU))

private lemma inv_preimage_nhds {a x : ℝ} (hx : x ∈ Ioo 0 1) {W : Set ℝ}
    (hW : W ∈ nhdsWithin (ewaToReal a x) univ) :
    ewaToReal a ⁻¹' W ∩ Ioo 0 1 ∈ nhdsWithin x (Ioo 0 1) :=
  inter_mem (nhdsWithin_le_nhds ((continuousAt_ewaToReal (a := a) hx).preimage_mem_nhds
    (by rwa [nhdsWithin_univ] at hW))) self_mem_nhdsWithin

private lemma isAttractingFixedPtOn_Ioo_iff_univ_of_conj {a : ℝ} (ha : a ≠ 0)
    {f F : ℝ → ℝ} (hsemi : Semiconj (ewaFromReal a) F f) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    IsAttractingFixedPtOn f (Ioo 0 1) x ↔ IsAttractingFixedPtOn F univ (ewaToReal a x) := by
  have hfix := conj_isFixedPt_iff ha hsemi hx
  refine ⟨fun ⟨_, hfx, U, hU, hc'⟩ ↦ ⟨mem_univ _, hfix.mp hfx, _, conj_preimage_nhds ha hx hU,
    fun y hy ↦ ((continuousAt_ewaToReal (a := a) hx).tendsto.comp (hc' _ hy)).congr fun n ↦ by
      dsimp; rw [← hsemi.iterate_right n, ewaToReal_ewaFromReal ha]⟩,
    fun ⟨_, hFx, W, hW, hc'⟩ ↦ ⟨hx, hfix.mpr hFx, _, inv_preimage_nhds hx hW, fun z hz ↦ ?_⟩⟩
  have htf := (continuous_ewaFromReal a).continuousAt.tendsto.comp (hc' _ hz.1)
  rw [ewaFromReal_ewaToReal ha hx] at htf
  exact htf.congr fun n ↦ by dsimp; rw [hsemi.iterate_right n, ewaFromReal_ewaToReal ha hz.2]

private lemma isRepellingFixedPtOn_Ioo_iff_univ_of_conj {a : ℝ} (ha : a ≠ 0)
    {f F : ℝ → ℝ} (hsemi : Semiconj (ewaFromReal a) F f) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    IsRepellingFixedPtOn f (Ioo 0 1) x ↔ IsRepellingFixedPtOn F univ (ewaToReal a x) := by
  have hfix := conj_isFixedPt_iff ha hsemi hx
  refine ⟨fun ⟨_, hfx, U, hU, hr⟩ ↦ ⟨mem_univ _, hfix.mp hfx, _, conj_preimage_nhds ha hx hU,
    fun y hy hne ↦ ?_⟩, fun ⟨_, hFx, W, hW, hr⟩ ↦ ⟨hx, hfix.mpr hFx, _, inv_preimage_nhds hx hW,
    fun z hz hne ↦ ?_⟩⟩
  · obtain ⟨n, hn⟩ := hr _ hy fun he ↦ hne (by rw [← ewaToReal_ewaFromReal ha (y := y), he])
    exact ⟨n, fun hm ↦ hn (by
      have hm' : ewaFromReal a ((F^[n]) y) ∈ U := hm; rwa [hsemi.iterate_right n] at hm')⟩
  · obtain ⟨n, hn⟩ := hr _ hz.1 fun he ↦ hne (injOn_ewaToReal ha hz.2 hx he)
    exact ⟨n, fun hm ↦ hn (by have hm' : ewaToReal a ((f^[n]) z) ∈ W := hm.1; rwa [←
      ewaFromReal_ewaToReal ha hz.2, ← hsemi.iterate_right n, ewaToReal_ewaFromReal ha] at hm')⟩

/-- Attracting fixed-point transfer between `ewaMap` on $[0, 1]$ and `ewaConjugateMap`. -/
theorem isAttractingFixedPtOn_ewaMap_iff {a b σ x : ℝ} (ha : a ≠ 0) (hx : x ∈ Ioo 0 1) :
    IsAttractingFixedPtOn (ewaMap a b σ) (Icc 0 1) x ↔
      IsAttractingFixedPtOn (ewaConjugateMap a b σ) univ (ewaToReal a x) :=
  (isAttractingFixedPtOn_Icc_iff_Ioo hx).trans
    (isAttractingFixedPtOn_Ioo_iff_univ_of_conj ha (ewaFromReal_ewaConjugateMap a b σ) hx)
/-- Repelling fixed-point transfer between `ewaMap` on $[0, 1]$ and `ewaConjugateMap`. -/
theorem isRepellingFixedPtOn_ewaMap_iff {a b σ x : ℝ} (ha : a ≠ 0) (hx : x ∈ Ioo 0 1) :
    IsRepellingFixedPtOn (ewaMap a b σ) (Icc 0 1) x ↔
      IsRepellingFixedPtOn (ewaConjugateMap a b σ) univ (ewaToReal a x) :=
  (isRepellingFixedPtOn_Icc_iff_Ioo hx).trans
    (isRepellingFixedPtOn_Ioo_iff_univ_of_conj ha (ewaFromReal_ewaConjugateMap a b σ) hx)

/-- Attracting periodic-point transfer between `ewaMap` on $[0, 1]$ and `ewaConjugateMap`. -/
theorem isAttractingPeriodicPtOn_ewaMap_iff {a b σ : ℝ} {k : ℕ} {x : ℝ} (ha : a ≠ 0)
    (hx : x ∈ Ioo 0 1) : IsAttractingPeriodicPtOn (ewaMap a b σ) (Icc 0 1) k x ↔
      IsAttractingPeriodicPtOn (ewaConjugateMap a b σ) univ k (ewaToReal a x) := by
  simp only [isAttractingPeriodicPtOn_Icc_iff_Ioo hx, isAttractingPeriodicPtOn_iff,
    minimalPeriod_ewaMap_eq_ewaConjugateMap ha hx, isAttractingFixedPtOn_Ioo_iff_univ_of_conj
      ha (Semiconj.iterate_right (ewaFromReal_ewaConjugateMap a b σ) k) hx]
/-- Repelling periodic-point transfer between `ewaMap` on $[0, 1]$ and `ewaConjugateMap`. -/
theorem isRepellingPeriodicPtOn_ewaMap_iff {a b σ : ℝ} {k : ℕ} {x : ℝ} (ha : a ≠ 0)
    (hx : x ∈ Ioo 0 1) : IsRepellingPeriodicPtOn (ewaMap a b σ) (Icc 0 1) k x ↔
      IsRepellingPeriodicPtOn (ewaConjugateMap a b σ) univ k (ewaToReal a x) := by
  simp only [isRepellingPeriodicPtOn_Icc_iff_Ioo hx, isRepellingPeriodicPtOn_iff,
    minimalPeriod_ewaMap_eq_ewaConjugateMap ha hx, isRepellingFixedPtOn_Ioo_iff_univ_of_conj
      ha (Semiconj.iterate_right (ewaFromReal_ewaConjugateMap a b σ) k) hx]

private lemma tendsto_subseq_fromReal {a b σ : ℝ} {S : Set ℝ} {F G : Filter ℝ} (m : ℕ → ℕ)
    (ha : a ≠ 0) (hFG : Tendsto (ewaFromReal a) F G)
    (htend : ∀ y ∉ S, Tendsto (fun n ↦ ((ewaConjugateMap a b σ)^[m n]) y) atTop F) :
    ∀ z ∈ Ioo 0 1, z ∉ ewaFromReal a '' S →
      Tendsto (fun n ↦ ((ewaMap a b σ)^[m n]) z) atTop G := fun z hz hzn ↦ by
  have hy : ewaToReal a z ∉ S := fun hm ↦ hzn ⟨ewaToReal a z, hm, ewaFromReal_ewaToReal ha hz⟩
  refine (hFG.comp (htend _ hy)).congr fun n ↦ ?_
  dsimp; rw [ewaFromReal_iterate_ewaConjugateMap, ewaFromReal_ewaToReal ha hz]

/-- Subsequence convergence transfer outside an exception set $S \subseteq \mathbb{R}$. -/
theorem tendsto_subseq_ewaMap_Ioo_of_notMem {a b σ x : ℝ} {S : Set ℝ} (m : ℕ → ℕ)
    (ha : a ≠ 0) (hx : x ∈ Ioo 0 1) (htend : ∀ y ∉ S,
      Tendsto (fun n ↦ ((ewaConjugateMap a b σ)^[m n]) y) atTop (nhds (ewaToReal a x))) :
    ∀ z ∈ Ioo 0 1, z ∉ ewaFromReal a '' S →
      Tendsto (fun n ↦ ((ewaMap a b σ)^[m n]) z) atTop (nhds x) :=
  tendsto_subseq_fromReal m ha (by simpa only [ewaFromReal_ewaToReal ha hx] using
    (continuous_ewaFromReal a).tendsto (ewaToReal a x)) htend

/-- Pointwise convergence transfer outside an exception set $S \subseteq \mathbb{R}$. -/
theorem tendsto_iterate_ewaMap_Ioo_of_notMem {a b σ x : ℝ} {S : Set ℝ} (ha : a ≠ 0)
    (hx : x ∈ Ioo 0 1) (htend : ∀ y ∉ S,
      Tendsto (fun n ↦ ((ewaConjugateMap a b σ)^[n]) y) atTop (nhds (ewaToReal a x))) :
    ∀ z ∈ Ioo 0 1, z ∉ ewaFromReal a '' S →
      Tendsto (fun n ↦ ((ewaMap a b σ)^[n]) z) atTop (nhds x) :=
  tendsto_subseq_ewaMap_Ioo_of_notMem id ha hx htend

/-- Global convergence transfer from `ewaConjugateMap` on $\mathbb{R}$ to `ewaMap` on $(0, 1)$. -/
theorem tendsto_iterate_ewaMap_Ioo_of_ewaConjugateMap {a b σ x : ℝ} (ha : a ≠ 0)
    (hx : x ∈ Ioo 0 1) (htend : ∀ y : ℝ,
      Tendsto (fun n ↦ ((ewaConjugateMap a b σ)^[n]) y) atTop (nhds (ewaToReal a x))) :
    ∀ z ∈ Ioo 0 1, Tendsto (fun n ↦ ((ewaMap a b σ)^[n]) z) atTop (nhds x) := fun z hz ↦
  tendsto_iterate_ewaMap_Ioo_of_notMem (S := ∅) ha hx (fun y _ ↦ htend y) z hz (by simp)

/-- Neighborhood-of-set convergence transfer from `ewaConjugateMap` to `ewaMap` on $(0, 1)$. -/
theorem tendsto_set_ewaMap_Ioo_of_ewaConjugateMap {a b σ : ℝ} {S P : Set ℝ} (ha : a ≠ 0)
    (htend : ∀ y ∉ S, Tendsto (fun n ↦ ((ewaConjugateMap a b σ)^[n]) y) atTop (𝓝ˢ P)) :
    ∀ z ∈ Ioo 0 1, z ∉ ewaFromReal a '' S →
      Tendsto (fun n ↦ ((ewaMap a b σ)^[n]) z) atTop (𝓝ˢ (ewaFromReal a '' P)) :=
  tendsto_subseq_fromReal id ha
    ((continuous_ewaFromReal a).tendsto_nhdsSet (mapsTo_image _ P)) htend

private lemma sigma_one_Icc_lift {a b : ℝ} {S : Set ℝ} (Q : ℝ → Prop)
    (hshift : ∀ z, Q (ewaMap a b 1 z) → Q z) (hIoo : ∀ z ∈ Ioo 0 1, z ∉ S → Q z) :
    ∀ z ∈ Icc 0 1, z ∉ S ∪ ({0, 1} ∩ ewaMap a b 1 ⁻¹' S) → Q z := fun z hz hzn ↦ by
  by_cases hzi : z ∈ Ioo 0 1
  · exact hIoo z hzi fun h ↦ hzn (Or.inl h)
  · have hz01 : z ∈ ({0, 1} : Set ℝ) := by
      rcases eq_or_lt_of_le hz.1 with rfl | h0; · exact Or.inl rfl
      rcases eq_or_lt_of_le hz.2 with rfl | h1 <;> [exact Or.inr rfl; exact (hzi ⟨h0, h1⟩).elim]
    exact hshift z (hIoo _ (ewaMap_sigma_one_mem_Ioo a b z) fun h ↦ hzn (Or.inr ⟨hz01, h⟩))

private lemma tendsto_shift_one {f : ℝ → ℝ} {F : Filter ℝ} {x : ℝ}
    (h : Tendsto (fun n ↦ (f^[n]) (f x)) atTop F) : Tendsto (fun n ↦ (f^[n]) x) atTop F :=
  (tendsto_add_atTop_iff_nat 1).mp (by simpa only [← iterate_succ_apply] using h)

/-- For $\sigma = 1$, global attraction on $(0, 1)$ extends to $[0, 1]$. -/
theorem tendsto_iterate_ewaMap_Icc_of_sigma_one {a b x : ℝ}
    (hIoo : ∀ z ∈ Ioo 0 1, Tendsto (fun n ↦ ((ewaMap a b 1)^[n]) z) atTop (nhds x)) :
    ∀ z ∈ Icc 0 1, Tendsto (fun n ↦ ((ewaMap a b 1)^[n]) z) atTop (nhds x) := fun z _ ↦
  tendsto_shift_one (hIoo _ (ewaMap_sigma_one_mem_Ioo a b z))
/-- For $\sigma = 1$, convergence outside $S$ on $(0, 1)$ extends to $[0, 1]$. -/
theorem tendsto_iterate_ewaMap_Icc_sigma_one_of_notMem {a b x : ℝ} {S : Set ℝ}
    (hconv : ∀ z ∈ Ioo 0 1, z ∉ S → Tendsto (fun n ↦ ((ewaMap a b 1)^[n]) z) atTop (nhds x)) :
    ∀ z ∈ Icc 0 1, z ∉ S ∪ ({0, 1} ∩ ewaMap a b 1 ⁻¹' S) →
      Tendsto (fun n ↦ ((ewaMap a b 1)^[n]) z) atTop (nhds x) :=
  sigma_one_Icc_lift (Q := fun z ↦ Tendsto (fun n ↦ ((ewaMap a b 1)^[n]) z) atTop (nhds x))
    (fun _ ↦ tendsto_shift_one) hconv
/-- For $\sigma = 1$, set convergence outside $S$ on $(0, 1)$ extends to $[0, 1]$. -/
theorem tendsto_set_ewaMap_Icc_of_sigma_one {a b : ℝ} {S P : Set ℝ}
    (hconv : ∀ z ∈ Ioo 0 1, z ∉ S → Tendsto (fun n ↦ ((ewaMap a b 1)^[n]) z) atTop (𝓝ˢ P)) :
    ∀ z ∈ Icc 0 1, z ∉ S ∪ ({0, 1} ∩ ewaMap a b 1 ⁻¹' S) →
      Tendsto (fun n ↦ ((ewaMap a b 1)^[n]) z) atTop (𝓝ˢ P) :=
  sigma_one_Icc_lift (Q := fun z ↦ Tendsto (fun n ↦ ((ewaMap a b 1)^[n]) z) atTop (𝓝ˢ P))
    (fun _ ↦ tendsto_shift_one) hconv

end ConjugacyAndTransfer

end Papers.arxiv_2201_10992
