module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yamilet Quintana, José M. Rodríguez, José
   M. Sigarreta Almira, "Jensen-type inequalities for convex and $m$-convex functions via
   fractional calculus", arXiv:2202.03145, https://arxiv.org/abs/2202.03145. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Discrete Jensen and Jensen–Mercer Inequalities for $m$-Convex Functions

This module formalizes under standard Lean axioms the discrete theory of Toader $m$-convex
real-valued functions and discrete Jensen- and Jensen–Mercer-type inequalities from Section 4 of
Quintana, Rodríguez, and Sigarreta Almira (`arXiv:2202.03145v1`).

## Main declarations

- Toader $m$-convexity and structural properties:
  `isMConvexSet_of_convex_zero_mem`, `combo_mem_of_convex_zero_mem`, `MConvexOn`,
  `mConvexOn_def`, `mConvexOn_iff`, `mConvexOn_iff_of_convex_zero_mem`,
  `mConvexOn_one_iff_convexOn`, `MConvexOn.isMConvexSet`, `MConvexOn.combo_mem`,
  `MConvexOn.mul_mem`, `MConvexOn.map_combo_le`, `MConvexOn.map_mul_le`,
  `MConvexOn.map_zero_nonpos`, `mConvexOn_iff_symm`,
  `mConvexOn_iff_symm_of_convex_zero_mem`, `MConvexOn.symm_combo_mem`,
  `MConvexOn.map_symm_combo_le`, `MConvexOn.add`, `MConvexOn.smul`, `MConvexOn.sup`,
  `mConvexOn_of_convexOn_map_zero_nonpos`.
- Discrete Jensen inequality for $m$-convex functions:
  `MConvexOn.map_mul_sum_le`, `mConvexOn_jensen_fin`, `mConvexOn_jensen_fin_succ`.
- Mercer's discrete inequality for convex functions:
  `mercer_jensen_fin`, `mercer_jensen_fin_succ`, `mercer_jensen_fin_of_nonneg`.
- Three-point midpoint inequality, counterexamples, sharp repair, and scaled companion:
  `lemma1CounterexamplePhi`, `continuous_lemma1CounterexamplePhi`,
  `mConvexOn_lemma1CounterexamplePhi`, `lemma1_counterexample_of_gt`,
  `lemma1SharpCounterexamplePhi`, `continuous_lemma1SharpCounterexamplePhi`,
  `mConvexOn_lemma1SharpCounterexamplePhi`, `lemma1_counterexample_of_le_mul_last`,
  `mConvexOn_add_mul_sub_le_of_le_mul`, `mConvexOn_add_mul_sub_le_of_nonpos`,
  `mConvexOn_mul_add_sq_mul_sub_le`.
- Discrete Jensen–Mercer inequalities for $m$-convex and convex functions:
  `jensen_mercer_arg_mem_of_convex_zero_mem`, `MConvexOn.map_jensen_mercer_le`,
  `mConvexOn_jensen_mercer_sorted_fin`, `mConvexOn_jensen_mercer_sorted_fin_succ`,
  `mConvexOn_jensen_mercer_sorted_fin_of_nonneg`, `convexOn_jensen_mercer_sorted_fin`,
  `convexOn_jensen_mercer_sorted_fin_succ`, `mConvexOn_jensen_mercer_finset_Icc`,
  `mConvexOn_jensen_mercer_Icc_fin`, `mConvexOn_jensen_mercer_Icc_fin_succ`,
  `convexOn_jensen_mercer_finset_Icc`, `convexOn_jensen_mercer_Icc_fin`,
  `convexOn_jensen_mercer_Icc_fin_succ`, `mConvexOn_jensen_mercer_quadratic_benchmark`.

## Source correspondence

Read against `main.tex` (Section 4, lines 454–732 and 993–1002):

- Definition 6 and Eq. (10) (lines 467–476): `MConvexOn`, `mConvexOn_def`,
  `mConvexOn_iff`, `mConvexOn_iff_of_convex_zero_mem`.
- Domain closure when $0 \in I$ (line 478): `isMConvexSet_of_convex_zero_mem`,
  `combo_mem_of_convex_zero_mem`.
- Equivalence with classical convexity at $m = 1$ without $0 \in I$ (lines 483–484):
  `mConvexOn_one_iff_convexOn`.
- Scaling inequality at $t = 0$ (line 488): `MConvexOn.map_mul_le`, `MConvexOn.map_zero_nonpos`.
- Symmetric characterization Eq. (11) (lines 496–501): `mConvexOn_iff_symm`,
  `mConvexOn_iff_symm_of_convex_zero_mem`, `MConvexOn.symm_combo_mem`,
  `MConvexOn.map_symm_combo_le`.
- Theorem 7 and Eq. (12) (lines 507–514): `MConvexOn.map_mul_sum_le`,
  `mConvexOn_jensen_fin`, `mConvexOn_jensen_fin_succ`.
- Theorem 9 (lines 533–541): `mercer_jensen_fin`, `mercer_jensen_fin_succ`,
  `mercer_jensen_fin_of_nonneg`.
- Lemma 10 and Eq. (14) (lines 550–588): disproved in general when
  $m x_k < x_1$ by `lemma1_counterexample_of_gt` and `lemma1_counterexample_of_le_mul_last`;
  repaired sharply under $x_1 \le m x_k$ in `mConvexOn_add_mul_sub_le_of_le_mul` (and uniformly
  for $x_1 \le 0$ in `mConvexOn_add_mul_sub_le_of_nonpos`); proved unconditionally after scaling
  by $m$ in `mConvexOn_mul_add_sq_mul_sub_le`.
- Theorem 11 and Eq. (15) (lines 595–692):
  `jensen_mercer_arg_mem_of_convex_zero_mem`, `MConvexOn.map_jensen_mercer_le`,
  `mConvexOn_jensen_mercer_sorted_fin`, `mConvexOn_jensen_mercer_sorted_fin_succ`,
  `mConvexOn_jensen_mercer_sorted_fin_of_nonneg`.
- Remark 12 (lines 605–608): `convexOn_jensen_mercer_sorted_fin`,
  `convexOn_jensen_mercer_sorted_fin_succ`.
- Theorem 13 and Eq. (16) (lines 707–730): `mConvexOn_jensen_mercer_finset_Icc`,
  `mConvexOn_jensen_mercer_Icc_fin`, `mConvexOn_jensen_mercer_Icc_fin_succ` (generalizing
  Theorem 13 by dropping the continuity assumption on $\varphi$).
- Corollary 16 (lines 995–1001):
  `convexOn_jensen_mercer_finset_Icc`, `convexOn_jensen_mercer_Icc_fin`,
  `convexOn_jensen_mercer_Icc_fin_succ`.

## Formalization Notes

In `arXiv:2202.03145v1`, the proof of Lemma 10 (`main.tex`, lines 564–572) writes
$y_k = x_1 + m x_n - m x_k$ and concludes from $x_1 \le y_k$ and $m x_k \le m x_n$ that there
exists $\lambda \in [0, 1]$ with $m x_k = \lambda x_1 + m (1 - \lambda) x_n$. For $m \in (0, 1)$,
solving for $\lambda \in [0, 1]$ additionally requires $x_1 \le m x_k$ (equivalently
$y_k \le m x_n$). When $m x_k < x_1$, the unscaled inequality Eq. (14) can fail even for a
continuous $m$-convex function on a compact interval containing $0$: `lemma1_counterexample_of_gt`
exhibits an explicit continuous $(1/2)$-convex function on $[0, 3]$ failing Eq. (14) at
$x_1 = 2 < 3 = x_2$ ($k = 1$), and `lemma1_counterexample_of_le_mul_last` shows failure even under
$x_1 \le m x_2$ at $x_1 = 1 \le 3/2 = m x_2$ ($k = 1$, where $m x_1 = 1/2 < 1 = x_1$). Adding the
sharp hypothesis $x_1 \le m x_k$ (`mConvexOn_add_mul_sub_le_of_le_mul`, satisfied for all $k$
whenever $x_1 \le 0$ or $m = 1$) validates the midpoint proof verbatim. Moreover, the $m$-scaled
inequality $\varphi(m x_1 + m^2 x_n - m^2 x_k) \le m \varphi(x_1) + m^2 \varphi(x_n) -
m \varphi(m x_k)$ (`mConvexOn_mul_add_sq_mul_sub_le`) and Theorem 11
(`mConvexOn_jensen_mercer_sorted_fin`) hold unconditionally as stated via direct two-anchor
$m$-convex interpolation between $m x_1$ and $x_n$.
-/

public section

open Set Finset

namespace Papers.arxiv_2202_03145

/-! ### 1. Toader $m$-Convex Functions and Structural Properties -/

/-- A set $I \subseteq \mathbb{R}$ is Toader $m$-convex if $t b + m (1 - t) a \in I$ for all
$a, b \in I$ and $t \in [0, 1]$. -/
def IsMConvexSet (m : ℝ) (I : Set ℝ) : Prop :=
  ∀ ⦃a⦄, a ∈ I → ∀ ⦃b⦄, b ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
    t • b + (m * (1 - t)) • a ∈ I

/-- Characterization of `IsMConvexSet`. -/
@[simp, grind =]
theorem isMConvexSet_iff {m : ℝ} {I : Set ℝ} :
    IsMConvexSet m I ↔
      ∀ ⦃a⦄, a ∈ I → ∀ ⦃b⦄, b ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        t • b + (m * (1 - t)) • a ∈ I := by
  rw [IsMConvexSet]

/-- At $m = 1$, `IsMConvexSet 1 I` coincides with classical convexity `Convex ℝ I`. -/
theorem isMConvexSet_one_iff_convex {I : Set ℝ} : IsMConvexSet 1 I ↔ Convex ℝ I := by
  refine ⟨fun h x hx y hy a b ha hb hab ↦ ?_, fun h x hx y hy t ht ↦ ?_⟩
  · have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
    have h1 := h hy hx ha_mem
    rwa [one_mul, show 1 - a = b by linarith] at h1
  · have h1 := h hy hx ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
    rwa [one_mul]

/-- Specializing `IsMConvexSet` at $t = 0$ yields closure under scaling by $m$. -/
theorem IsMConvexSet.smul_mem {m : ℝ} {I : Set ℝ} (hI : IsMConvexSet m I)
    {y : ℝ} (hy : y ∈ I) : m • y ∈ I := by
  have h := hI hy hy ⟨le_rfl, zero_le_one⟩
  simpa only [zero_smul, zero_add, sub_zero, mul_one] using h

/-- Any `ℝ`-convex set containing `0` is Toader $m$-convex for every $m \in [0, 1]$. -/
theorem isMConvexSet_of_convex_zero_mem {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) : IsMConvexSet m I := by
  rw [isMConvexSet_iff]
  intro a ha b hb t ht
  have hma : m • a ∈ I := by
    have h := hI h0 ha (sub_nonneg.mpr hm.2) hm.1 (sub_add_cancel 1 m)
    rwa [smul_zero, zero_add] at h
  have hcomb : t • b + (1 - t) • (m • a) ∈ I :=
    hI hb hma ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
  simpa only [smul_eq_mul, mul_left_comm, mul_assoc] using hcomb

/-- If $I \subseteq \mathbb{R}$ is convex with $0 \in I$ and $m \in [0, 1]$, then
$t x + m (1 - t) y \in I$ for all $x, y \in I$ and $t \in [0, 1]$. -/
theorem combo_mem_of_convex_zero_mem {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t * x + m * (1 - t) * y ∈ I := by
  have h := isMConvexSet_iff.mp (isMConvexSet_of_convex_zero_mem hI h0 hm) hy hx ht
  simpa only [smul_eq_mul] using h

/-- Toader $m$-convexity of a real-valued function $\varphi : \mathbb{R} \to \mathbb{R}$ on a set
$I \subseteq \mathbb{R}$: $I$ is $m$-convex and
$\varphi(t x + m (1 - t) y) \le t \varphi(x) + m (1 - t) \varphi(y)$ for all $x, y \in I$ and
$t \in [0, 1]$. -/
def MConvexOn (m : ℝ) (I : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  IsMConvexSet m I ∧
    ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
      φ (t * x + m * (1 - t) * y) ≤ t * φ x + m * (1 - t) * φ y

/-- Definitional unfolding of `MConvexOn`. -/
theorem mConvexOn_def (m : ℝ) (I : Set ℝ) (φ : ℝ → ℝ) :
    MConvexOn m I φ =
      (IsMConvexSet m I ∧
        ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          φ (t * x + m * (1 - t) * y) ≤ t * φ x + m * (1 - t) * φ y) := by
  rw [MConvexOn]

/-- Characterization of `MConvexOn`. -/
theorem mConvexOn_iff {m : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} :
    MConvexOn m I φ ↔
      IsMConvexSet m I ∧
        ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
          φ (t * x + m * (1 - t) * y) ≤ t * φ x + m * (1 - t) * φ y := by
  rw [MConvexOn]

/-- Underlying $m$-convexity of the domain of an $m$-convex function. -/
theorem MConvexOn.isMConvexSet {m : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} (hφ : MConvexOn m I φ) :
    IsMConvexSet m I := by
  exact hφ.1

/-- Domain closure under $t x + m (1 - t) y$ for an $m$-convex function. -/
theorem MConvexOn.combo_mem {m : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} (hφ : MConvexOn m I φ)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t * x + m * (1 - t) * y ∈ I := by
  have h := isMConvexSet_iff.mp hφ.1 hy hx ht
  simpa only [smul_eq_mul] using h

/-- Domain closure under scaling by $m$ for an $m$-convex function. -/
theorem MConvexOn.mul_mem {m : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} (hφ : MConvexOn m I φ)
    {y : ℝ} (hy : y ∈ I) : m * y ∈ I := by
  simpa only [smul_eq_mul] using hφ.1.smul_mem hy

/-- Defining two-point inequality of an $m$-convex function. -/
theorem MConvexOn.map_combo_le {m : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} (hφ : MConvexOn m I φ)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    φ (t * x + m * (1 - t) * y) ≤ t * φ x + m * (1 - t) * φ y := by
  exact hφ.2 hx hy ht

/-- On any convex set $I \subseteq \mathbb{R}$ containing $0$ with $m \in [0, 1]$, `MConvexOn m I φ`
is equivalent to the two-point $m$-convexity inequality alone. -/
theorem mConvexOn_iff_of_convex_zero_mem {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) {φ : ℝ → ℝ} :
    MConvexOn m I φ ↔
      ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        φ (t * x + m * (1 - t) * y) ≤ t * φ x + m * (1 - t) * φ y := by
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isMConvexSet_of_convex_zero_mem hI h0 hm, h⟩⟩

/-- At $m = 1$, Toader $m$-convexity coincides with classical convexity `ConvexOn ℝ I φ` without
requiring $0 \in I$. -/
theorem mConvexOn_one_iff_convexOn {I : Set ℝ} {φ : ℝ → ℝ} :
    MConvexOn 1 I φ ↔ ConvexOn ℝ I φ := by
  rw [mConvexOn_iff, isMConvexSet_one_iff_convex]
  refine and_congr_right fun _ ↦ ⟨fun h x hx y hy a b ha hb hab ↦ ?_, fun h x hx y hy t ht ↦ ?_⟩
  · have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
    have hle := h hx hy ha_mem
    rw [one_mul, show 1 - a = b by linarith] at hle
    simpa only [smul_eq_mul] using hle
  · have hle := h hx hy ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
    simpa only [smul_eq_mul, one_mul] using hle

/-- Specializing $m$-convexity at $t = 0$ yields $\varphi(m y) \le m \varphi(y)$ for all
$y \in I$. -/
theorem MConvexOn.map_mul_le {m : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} (hφ : MConvexOn m I φ)
    {y : ℝ} (hy : y ∈ I) : φ (m * y) ≤ m * φ y := by
  have h := hφ.2 hy hy ⟨le_rfl, zero_le_one⟩
  simpa only [zero_mul, zero_add, sub_zero, mul_one] using h

/-- If $\varphi$ is $m$-convex on $I$ with $0 \in I$ and $m < 1$, then $\varphi(0) \le 0$. -/
theorem MConvexOn.map_zero_nonpos {m : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} (hφ : MConvexOn m I φ)
    (h0 : (0 : ℝ) ∈ I) (hm : m < 1) : φ 0 ≤ 0 := by
  have h := hφ.map_mul_le h0
  rw [mul_zero] at h
  nlinarith

/-- Symmetric domain closure $m t x + (1 - t) y \in I$ for an $m$-convex function. -/
theorem MConvexOn.symm_combo_mem {m : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} (hφ : MConvexOn m I φ)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    m * t * x + (1 - t) * y ∈ I := by
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  have h := hφ.combo_mem hy hx ht'
  rwa [sub_sub_cancel, add_comm] at h

/-- Symmetric two-point inequality $\varphi(m t x + (1 - t) y) \le m t \varphi(x) + (1 - t)
\varphi(y)$ for an $m$-convex function. -/
theorem MConvexOn.map_symm_combo_le {m : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} (hφ : MConvexOn m I φ)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    φ (m * t * x + (1 - t) * y) ≤ m * t * φ x + (1 - t) * φ y := by
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  have h := hφ.map_combo_le hy hx ht'
  rw [sub_sub_cancel, add_comm] at h
  linarith

/-- Equivalent symmetric characterization of `MConvexOn` via $m t x + (1 - t) y$. -/
theorem mConvexOn_iff_symm {m : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} :
    MConvexOn m I φ ↔
      (∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        m * t * x + (1 - t) * y ∈ I) ∧
      (∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        φ (m * t * x + (1 - t) * y) ≤ m * t * φ x + (1 - t) * φ y) := by
  constructor
  · intro hφ
    exact ⟨fun _ hx _ hy _ ht ↦ hφ.symm_combo_mem hx hy ht,
      fun _ hx _ hy _ ht ↦ hφ.map_symm_combo_le hx hy ht⟩
  · rintro ⟨hmem, hle⟩
    refine ⟨isMConvexSet_iff.mpr fun a ha b hb t ht ↦ ?_, fun x hx y hy t ht ↦ ?_⟩
    · have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
      have h := hmem ha hb ht'
      rw [sub_sub_cancel, add_comm] at h
      simpa only [smul_eq_mul] using h
    · have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
      have h := hle hy hx ht'
      rw [sub_sub_cancel, add_comm] at h
      linarith

/-- On a convex set $I \subseteq \mathbb{R}$ containing $0$ with $m \in [0, 1]$, `MConvexOn m I φ`
is equivalent to $\varphi(m t x + (1 - t) y) \le m t \varphi(x) + (1 - t) \varphi(y)$ for all
$x, y \in I$ and $t \in [0, 1]$. -/
theorem mConvexOn_iff_symm_of_convex_zero_mem {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) {φ : ℝ → ℝ} :
    MConvexOn m I φ ↔
      ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        φ (m * t * x + (1 - t) * y) ≤ m * t * φ x + (1 - t) * φ y := by
  rw [mConvexOn_iff_symm]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun x hx y hy t ht ↦ ?_, h⟩⟩
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  have hmem := combo_mem_of_convex_zero_mem hI h0 hm hy hx ht'
  rwa [sub_sub_cancel, add_comm] at hmem

/-- Pointwise sum of two $m$-convex functions on $I$ is $m$-convex on $I$. -/
theorem MConvexOn.add {m : ℝ} {I : Set ℝ} {φ ψ : ℝ → ℝ}
    (hφ : MConvexOn m I φ) (hψ : MConvexOn m I ψ) :
    MConvexOn m I (φ + ψ) := by
  exact ⟨hφ.1, fun _ hx _ hy _ ht ↦ by
    simp only [Pi.add_apply]
    linarith [hφ.2 hx hy ht, hψ.2 hx hy ht]⟩

/-- Scaling an $m$-convex function by a nonnegative constant preserves $m$-convexity. -/
theorem MConvexOn.smul {m : ℝ} {I : Set ℝ} {φ : ℝ → ℝ} (hφ : MConvexOn m I φ)
    {c : ℝ} (hc : 0 ≤ c) : MConvexOn m I (c • φ) := by
  exact ⟨hφ.1, fun _ hx _ hy _ ht ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    have h := mul_le_mul_of_nonneg_left (hφ.2 hx hy ht) hc
    linarith⟩

/-- Pointwise maximum of two $m$-convex functions on $I$ is $m$-convex whenever $m \ge 0$. -/
theorem MConvexOn.sup {m : ℝ} {I : Set ℝ} {φ ψ : ℝ → ℝ}
    (hφ : MConvexOn m I φ) (hψ : MConvexOn m I ψ) (hm : 0 ≤ m) :
    MConvexOn m I (fun x ↦ max (φ x) (ψ x)) := by
  refine ⟨hφ.1, fun x hx y hy t ht ↦ max_le ?_ ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (le_max_left (φ x) (ψ x)) ht.1
    have h2 := mul_le_mul_of_nonneg_left (le_max_left (φ y) (ψ y))
      (mul_nonneg hm (sub_nonneg.mpr ht.2))
    linarith [hφ.2 hx hy ht]
  · have h1 := mul_le_mul_of_nonneg_left (le_max_right (φ x) (ψ x)) ht.1
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (φ y) (ψ y))
      (mul_nonneg hm (sub_nonneg.mpr ht.2))
    linarith [hψ.2 hx hy ht]

/-- Every classical convex function $\varphi$ on $I$ with $0 \in I$ and $\varphi(0) \le 0$ is
$m$-convex on $I$ for every $m \in [0, 1]$. -/
theorem mConvexOn_of_convexOn_map_zero_nonpos {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ I φ) (h0 : (0 : ℝ) ∈ I) (hφ0 : φ 0 ≤ 0)
    {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) : MConvexOn m I φ := by
  refine (mConvexOn_iff_of_convex_zero_mem hφ.1 h0 hm).mpr fun x hx y hy t ht ↦ ?_
  have hmy_mem : m * y ∈ I := by
    have h := hφ.1 h0 hy (sub_nonneg.mpr hm.2) hm.1 (sub_add_cancel 1 m)
    simpa only [smul_eq_mul, mul_zero, zero_add] using h
  have hφ_my : φ (m * y) ≤ m * φ y := by
    have h := hφ.2 h0 hy (sub_nonneg.mpr hm.2) hm.1 (sub_add_cancel 1 m)
    simp only [smul_eq_mul, mul_zero, zero_add] at h
    nlinarith [hm.2]
  have hcomb := hφ.2 hx hmy_mem ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
  simp only [smul_eq_mul] at hcomb
  rw [show t * x + (1 - t) * (m * y) = t * x + m * (1 - t) * y by ring] at hcomb
  have hstep : (1 - t) * φ (m * y) ≤ (1 - t) * (m * φ y) :=
    mul_le_mul_of_nonneg_left hφ_my (sub_nonneg.mpr ht.2)
  linarith

/-! ### 2. Discrete Jensen Inequality for $m$-Convex Functions -/

/-- **Discrete Jensen Inequality for $m$-Convex Functions** (`Finset` form): if $\varphi$ is
$m$-convex on $I$ and $\sum_{k \in s} w_k x_k$ is a convex combination of points $x_k \in I$, then
$m \sum_{k \in s} w_k x_k \in I$ and
$\varphi\left(m \sum_{k \in s} w_k x_k\right) \le m \sum_{k \in s} w_k \varphi(x_k)$. -/
theorem MConvexOn.map_mul_sum_le {ι : Type*} {m : ℝ} {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : MConvexOn m I φ) {s : Finset ι} {w x : ι → ℝ}
    (hw : ∀ k ∈ s, 0 ≤ w k) (hsum : ∑ k ∈ s, w k = 1) (hx : ∀ k ∈ s, x k ∈ I) :
    m * ∑ k ∈ s, w k * x k ∈ I ∧ φ (m * ∑ k ∈ s, w k * x k) ≤ m * ∑ k ∈ s, w k * φ (x k) := by
  induction s using Finset.cons_induction generalizing w with
  | empty =>
    rw [sum_empty] at hsum
    exact absurd hsum zero_ne_one
  | cons a t hat ih =>
    rw [sum_cons] at hsum
    have hwa_nonneg : 0 ≤ w a := hw a (mem_cons_self a t)
    have hxa : x a ∈ I := hx a (mem_cons_self a t)
    have ht_nonneg : ∀ k ∈ t, 0 ≤ w k := fun k hk ↦ hw k (mem_cons.mpr (Or.inr hk))
    have hxt : ∀ k ∈ t, x k ∈ I := fun k hk ↦ hx k (mem_cons.mpr (Or.inr hk))
    have hsum_t_nonneg : 0 ≤ ∑ k ∈ t, w k := sum_nonneg ht_nonneg
    have hwa_le_one : w a ≤ 1 := by linarith
    rcases eq_or_lt_of_le hwa_le_one with hwa_eq | hwa_lt
    · have hsum_t_zero : ∑ k ∈ t, w k = 0 := by linarith
      have hw_zero : ∀ k ∈ t, w k = 0 :=
        (sum_eq_zero_iff_of_nonneg ht_nonneg).mp hsum_t_zero
      have hsum_x : ∑ k ∈ cons a t hat, w k * x k = x a := by
        rw [sum_cons, hwa_eq, one_mul, sum_eq_zero fun k hk ↦ by rw [hw_zero k hk, zero_mul],
          add_zero]
      have hsum_φ : ∑ k ∈ cons a t hat, w k * φ (x k) = φ (x a) := by
        rw [sum_cons, hwa_eq, one_mul, sum_eq_zero fun k hk ↦ by rw [hw_zero k hk, zero_mul],
          add_zero]
      rw [hsum_x, hsum_φ]
      exact ⟨hφ.mul_mem hxa, hφ.map_mul_le hxa⟩
    · have hr_pos : 0 < 1 - w a := sub_pos.mpr hwa_lt
      have hr_ne : 1 - w a ≠ 0 := hr_pos.ne'
      let w' : ι → ℝ := fun k ↦ w k / (1 - w a)
      have hw'_nonneg : ∀ k ∈ t, 0 ≤ w' k := fun k hk ↦ div_nonneg (ht_nonneg k hk) hr_pos.le
      have hsum_w' : ∑ k ∈ t, w' k = 1 := by
        dsimp only [w']
        simp_rw [div_eq_mul_inv]
        rw [← sum_mul, show ∑ k ∈ t, w k = 1 - w a by linarith, mul_inv_cancel₀ hr_ne]
      obtain ⟨hS_mem, hS_le⟩ := ih hw'_nonneg hsum_w' hxt
      let S : ℝ := ∑ k ∈ t, w' k * x k
      have hsplit_x : m * ∑ k ∈ cons a t hat, w k * x k =
          m * w a * x a + (1 - w a) * (m * S) := by
        rw [sum_cons]
        have hwx : ∑ k ∈ t, w k * x k = (1 - w a) * S := by
          dsimp only [S, w']
          rw [mul_sum]
          refine sum_congr rfl fun k _ ↦ ?_
          field_simp [hr_ne]
        rw [hwx]
        ring
      have hsplit_φ : m * ∑ k ∈ cons a t hat, w k * φ (x k) =
          m * w a * φ (x a) + (1 - w a) * (m * ∑ k ∈ t, w' k * φ (x k)) := by
        rw [sum_cons]
        have hwφ : ∑ k ∈ t, w k * φ (x k) = (1 - w a) * ∑ k ∈ t, w' k * φ (x k) := by
          dsimp only [w']
          rw [mul_sum]
          refine sum_congr rfl fun k _ ↦ ?_
          field_simp [hr_ne]
        rw [hwφ]
        ring
      have hwa_mem : w a ∈ Icc (0 : ℝ) 1 := ⟨hwa_nonneg, hwa_le_one⟩
      rw [hsplit_x, hsplit_φ]
      refine ⟨hφ.symm_combo_mem hxa hS_mem hwa_mem, ?_⟩
      have hcomb := hφ.map_symm_combo_le hxa hS_mem hwa_mem
      have hstep := mul_le_mul_of_nonneg_left hS_le hr_pos.le
      linarith

/-- **Discrete Jensen Inequality for $m$-Convex Functions** (`Fin n` form): for $w : \mathrm{Fin}\,
n \to [0, 1]$ with $\sum_k w_k = 1$, points $x_k \in I$, and an $m$-convex function $\varphi$ on
$I$, one has $\varphi\left(m \sum_k w_k x_k\right) \le m \sum_k w_k \varphi(x_k)$. -/
theorem mConvexOn_jensen_fin {n : ℕ} {m : ℝ} {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : MConvexOn m I φ) {w x : Fin n → ℝ}
    (hw : ∀ k, w k ∈ Icc (0 : ℝ) 1) (hsum : ∑ k, w k = 1) (hx : ∀ k, x k ∈ I) :
    φ (m * ∑ k, w k * x k) ≤ m * ∑ k, w k * φ (x k) :=
  (hφ.map_mul_sum_le (fun k _ ↦ (hw k).1) hsum (fun k _ ↦ hx k)).2

/-- **Discrete Jensen Inequality for $m$-Convex Functions** (`Fin (n + 1)` form with nonnegative
weights). -/
theorem mConvexOn_jensen_fin_succ {n : ℕ} {m : ℝ} {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : MConvexOn m I φ) {w x : Fin (n + 1) → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1) (hx : ∀ k, x k ∈ I) :
    φ (m * ∑ k, w k * x k) ≤ m * ∑ k, w k * φ (x k) :=
  (hφ.map_mul_sum_le (fun k _ ↦ hw k) hsum (fun k _ ↦ hx k)).2

/-! ### 3. Three-Point Midpoint Inequality: Counterexamples, Sharp Repair & Scaled Form -/

/-- Explicit piecewise-affine continuous function on $\mathbb{R}$ serving as a counterexample to
the unscaled three-point inequality when $m x_n < x_1$. -/
noncomputable def lemma1CounterexamplePhi (z : ℝ) : ℝ :=
  if z ≤ 2 then -z else if z ≤ 9 / 4 then (23 / 2) * z - 25 else (3 / 2) * z - 5 / 2

private lemma lemma1CounterexamplePhi_eq_max_min (z : ℝ) :
    lemma1CounterexamplePhi z = max (-z) (min ((23 / 2) * z - 25) ((3 / 2) * z - 5 / 2)) := by
  dsimp only [lemma1CounterexamplePhi]
  split_ifs with h1 h2
  · have hmin : min ((23 / 2) * z - 25) ((3 / 2) * z - 5 / 2) = (23 / 2) * z - 25 :=
      min_eq_left (by linarith)
    rw [hmin, max_eq_left (by linarith)]
  · have hmin : min ((23 / 2) * z - 25) ((3 / 2) * z - 5 / 2) = (23 / 2) * z - 25 :=
      min_eq_left (by linarith)
    rw [hmin, max_eq_right (by linarith)]
  · have hmin : min ((23 / 2) * z - 25) ((3 / 2) * z - 5 / 2) = (3 / 2) * z - 5 / 2 :=
      min_eq_right (by linarith)
    rw [hmin, max_eq_right (by linarith)]

/-- `lemma1CounterexamplePhi` is continuous on $\mathbb{R}$. -/
theorem continuous_lemma1CounterexamplePhi : Continuous lemma1CounterexamplePhi := by
  have heq : lemma1CounterexamplePhi =
      fun z ↦ max (-z) (min ((23 / 2) * z - 25) ((3 / 2) * z - 5 / 2)) :=
    funext lemma1CounterexamplePhi_eq_max_min
  rw [heq]
  exact continuous_neg.max ((by fun_prop : Continuous fun z : ℝ ↦ (23 / 2) * z - 25).min
    (by fun_prop : Continuous fun z : ℝ ↦ (3 / 2) * z - 5 / 2))

/-- `lemma1CounterexamplePhi` is Toader $(1/2)$-convex on the compact interval $[0, 3]$. -/
theorem mConvexOn_lemma1CounterexamplePhi :
    MConvexOn (1 / 2) (Icc (0 : ℝ) 3) lemma1CounterexamplePhi := by
  have hI : Convex ℝ (Icc (0 : ℝ) 3) := convex_Icc 0 3
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine (mConvexOn_iff_of_convex_zero_mem hI h0 hm).mpr fun x hx y hy t ht ↦ ?_
  simp only [lemma1CounterexamplePhi_eq_max_min]
  set mx : ℝ := min ((23 / 2) * x - 25) ((3 / 2) * x - 5 / 2)
  set my : ℝ := min ((23 / 2) * y - 25) ((3 / 2) * y - 5 / 2)
  set z : ℝ := t * x + 1 / 2 * (1 - t) * y
  refine max_le ?_ ?_
  · have h1 := mul_le_mul_of_nonneg_left (le_max_left (-x) mx) ht.1
    have h2 := mul_le_mul_of_nonneg_left (le_max_left (-y) my)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sub_nonneg.mpr ht.2))
    calc -z = t * (-x) + 1 / 2 * (1 - t) * (-y) := by dsimp only [z]; ring
      _ ≤ t * max (-x) mx + 1 / 2 * (1 - t) * max (-y) my := add_le_add h1 h2
  · rcases le_or_gt x (9 / 4) with hx_le | hx_gt
    · have hmx : mx = (23 / 2) * x - 25 := min_eq_left (by linarith)
      have hx_bound : (23 / 2) * x - 25 ≤ max (-x) mx := hmx ▸ le_max_right (-x) mx
      have hy_bound : (23 / 4) * y - 25 ≤ (1 / 2) * max (-y) my := by
        have hle : -y ≤ max (-y) my := le_max_left (-y) my
        linarith [hy.2]
      have h1 := mul_le_mul_of_nonneg_left hx_bound ht.1
      have h2 := mul_le_mul_of_nonneg_left hy_bound (sub_nonneg.mpr ht.2)
      calc min ((23 / 2) * z - 25) ((3 / 2) * z - 5 / 2)
          ≤ (23 / 2) * z - 25 := min_le_left _ _
        _ = t * ((23 / 2) * x - 25) + (1 - t) * ((23 / 4) * y - 25) := by dsimp only [z]; ring
        _ ≤ t * max (-x) mx + (1 - t) * ((1 / 2) * max (-y) my) := add_le_add h1 h2
        _ = t * max (-x) mx + 1 / 2 * (1 - t) * max (-y) my := by ring
    · have hmx : mx = (3 / 2) * x - 5 / 2 := min_eq_right (by linarith)
      have hx_bound : (3 / 2) * x - 5 / 2 ≤ max (-x) mx := hmx ▸ le_max_right (-x) mx
      have hy_bound : (3 / 4) * y - 5 / 2 ≤ (1 / 2) * max (-y) my := by
        rcases le_or_gt y 2 with hy_le | hy_gt
        · have hle : -y ≤ max (-y) my := le_max_left (-y) my
          linarith
        · have hmy_ge : 2 * ((3 / 4) * y - 5 / 2) ≤ my :=
            le_min (by linarith) (by linarith)
          have hle : my ≤ max (-y) my := le_max_right (-y) my
          linarith
      have h1 := mul_le_mul_of_nonneg_left hx_bound ht.1
      have h2 := mul_le_mul_of_nonneg_left hy_bound (sub_nonneg.mpr ht.2)
      calc min ((23 / 2) * z - 25) ((3 / 2) * z - 5 / 2)
          ≤ (3 / 2) * z - 5 / 2 := min_le_right _ _
        _ = t * ((3 / 2) * x - 5 / 2) + (1 - t) * ((3 / 4) * y - 5 / 2) := by dsimp only [z]; ring
        _ ≤ t * max (-x) mx + (1 - t) * ((1 / 2) * max (-y) my) := add_le_add h1 h2
        _ = t * max (-x) mx + 1 / 2 * (1 - t) * max (-y) my := by ring

/-- **Counterexample to the unscaled three-point inequality when $m x_n < x_1$**: on the compact
interval $I = [0, 3]$ containing $0$, `lemma1CounterexamplePhi` is continuous and $(1/2)$-convex,
and for $x_1 = 2 \le 3 = x_2$ in $I$ one has
$\varphi(x_1 + m x_2 - m x_1) > \varphi(x_1) + m \varphi(x_2) - \varphi(m x_1)$. -/
theorem lemma1_counterexample_of_gt :
    let I := Icc (0 : ℝ) 3
    let m : ℝ := 1 / 2
    let φ := lemma1CounterexamplePhi
    let x : Fin 2 → ℝ := ![2, 3]
    Convex ℝ I ∧ (0 : ℝ) ∈ I ∧ m ∈ Ioc (0 : ℝ) 1 ∧
      ContinuousOn φ I ∧ MConvexOn m I φ ∧
      (∀ k, x k ∈ I) ∧ Monotone x ∧
      φ (x 0 + m * x 1 - m * x 0) > φ (x 0) + m * φ (x 1) - φ (m * x 0) := by
  refine ⟨convex_Icc 0 3, ⟨le_rfl, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    continuous_lemma1CounterexamplePhi.continuousOn, mConvexOn_lemma1CounterexamplePhi,
    ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, lemma1CounterexamplePhi]
    norm_num

/-- Explicit piecewise-affine continuous function on $\mathbb{R}$ showing that even $x_1 \le m x_n$
does not suffice for the unscaled three-point inequality when $m x_1 < x_1$. -/
noncomputable def lemma1SharpCounterexamplePhi (z : ℝ) : ℝ :=
  if z ≤ 3 / 2 then -z else if z ≤ 2 then 6 * z - 21 / 2 else 2 * z - 5 / 2

private lemma lemma1SharpCounterexamplePhi_eq_max_min (z : ℝ) :
    lemma1SharpCounterexamplePhi z = max (-z) (min (6 * z - 21 / 2) (2 * z - 5 / 2)) := by
  dsimp only [lemma1SharpCounterexamplePhi]
  split_ifs with h1 h2
  · have hmin : min (6 * z - 21 / 2) (2 * z - 5 / 2) = 6 * z - 21 / 2 :=
      min_eq_left (by linarith)
    rw [hmin, max_eq_left (by linarith)]
  · have hmin : min (6 * z - 21 / 2) (2 * z - 5 / 2) = 6 * z - 21 / 2 :=
      min_eq_left (by linarith)
    rw [hmin, max_eq_right (by linarith)]
  · have hmin : min (6 * z - 21 / 2) (2 * z - 5 / 2) = 2 * z - 5 / 2 :=
      min_eq_right (by linarith)
    rw [hmin, max_eq_right (by linarith)]

/-- `lemma1SharpCounterexamplePhi` is continuous on $\mathbb{R}$. -/
theorem continuous_lemma1SharpCounterexamplePhi : Continuous lemma1SharpCounterexamplePhi := by
  have heq : lemma1SharpCounterexamplePhi =
      fun z ↦ max (-z) (min (6 * z - 21 / 2) (2 * z - 5 / 2)) :=
    funext lemma1SharpCounterexamplePhi_eq_max_min
  rw [heq]
  exact continuous_neg.max ((by fun_prop : Continuous fun z : ℝ ↦ 6 * z - 21 / 2).min
    (by fun_prop : Continuous fun z : ℝ ↦ 2 * z - 5 / 2))

/-- `lemma1SharpCounterexamplePhi` is Toader $(1/2)$-convex on $[0, 3]$. -/
theorem mConvexOn_lemma1SharpCounterexamplePhi :
    MConvexOn (1 / 2) (Icc (0 : ℝ) 3) lemma1SharpCounterexamplePhi := by
  have hI : Convex ℝ (Icc (0 : ℝ) 3) := convex_Icc 0 3
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine (mConvexOn_iff_of_convex_zero_mem hI h0 hm).mpr fun x hx y hy t ht ↦ ?_
  simp only [lemma1SharpCounterexamplePhi_eq_max_min]
  set mx : ℝ := min (6 * x - 21 / 2) (2 * x - 5 / 2)
  set my : ℝ := min (6 * y - 21 / 2) (2 * y - 5 / 2)
  set z : ℝ := t * x + 1 / 2 * (1 - t) * y
  refine max_le ?_ ?_
  · have h1 := mul_le_mul_of_nonneg_left (le_max_left (-x) mx) ht.1
    have h2 := mul_le_mul_of_nonneg_left (le_max_left (-y) my)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sub_nonneg.mpr ht.2))
    calc -z = t * (-x) + 1 / 2 * (1 - t) * (-y) := by dsimp only [z]; ring
      _ ≤ t * max (-x) mx + 1 / 2 * (1 - t) * max (-y) my := add_le_add h1 h2
  · rcases le_or_gt x 2 with hx_le | hx_gt
    · have hmx : mx = 6 * x - 21 / 2 := min_eq_left (by linarith)
      have hx_bound : 6 * x - 21 / 2 ≤ max (-x) mx := hmx ▸ le_max_right (-x) mx
      have hy_bound : 3 * y - 21 / 2 ≤ (1 / 2) * max (-y) my := by
        have hle : -y ≤ max (-y) my := le_max_left (-y) my
        linarith [hy.2]
      have h1 := mul_le_mul_of_nonneg_left hx_bound ht.1
      have h2 := mul_le_mul_of_nonneg_left hy_bound (sub_nonneg.mpr ht.2)
      calc min (6 * z - 21 / 2) (2 * z - 5 / 2)
          ≤ 6 * z - 21 / 2 := min_le_left _ _
        _ = t * (6 * x - 21 / 2) + (1 - t) * (3 * y - 21 / 2) := by dsimp only [z]; ring
        _ ≤ t * max (-x) mx + (1 - t) * ((1 / 2) * max (-y) my) := add_le_add h1 h2
        _ = t * max (-x) mx + 1 / 2 * (1 - t) * max (-y) my := by ring
    · have hmx : mx = 2 * x - 5 / 2 := min_eq_right (by linarith)
      have hx_bound : 2 * x - 5 / 2 ≤ max (-x) mx := hmx ▸ le_max_right (-x) mx
      have hy_bound : y - 5 / 2 ≤ (1 / 2) * max (-y) my := by
        rcases le_or_gt y (3 / 2) with hy_le | hy_gt
        · have hle : -y ≤ max (-y) my := le_max_left (-y) my
          linarith
        · have hmy_ge : 2 * (y - 5 / 2) ≤ my := le_min (by linarith) (by linarith)
          have hle : my ≤ max (-y) my := le_max_right (-y) my
          linarith
      have h1 := mul_le_mul_of_nonneg_left hx_bound ht.1
      have h2 := mul_le_mul_of_nonneg_left hy_bound (sub_nonneg.mpr ht.2)
      calc min (6 * z - 21 / 2) (2 * z - 5 / 2)
          ≤ 2 * z - 5 / 2 := min_le_right _ _
        _ = t * (2 * x - 5 / 2) + (1 - t) * (y - 5 / 2) := by dsimp only [z]; ring
        _ ≤ t * max (-x) mx + (1 - t) * ((1 / 2) * max (-y) my) := add_le_add h1 h2
        _ = t * max (-x) mx + 1 / 2 * (1 - t) * max (-y) my := by ring

/-- **Sharpness counterexample even when $x_1 \le m x_n$**: on $I = [0, 3]$ with $m = 1/2$,
`lemma1SharpCounterexamplePhi` is continuous and $(1/2)$-convex, and for $x_1 = 1 \le 3 = x_2$ one
has $x_1 \le m x_2$ ($1 \le 3/2$) yet $m x_1 = 1/2 < 1 = x_1$ and
$\varphi(x_1 + m x_2 - m x_1) > \varphi(x_1) + m \varphi(x_2) - \varphi(m x_1)$. -/
theorem lemma1_counterexample_of_le_mul_last :
    let I := Icc (0 : ℝ) 3
    let m : ℝ := 1 / 2
    let φ := lemma1SharpCounterexamplePhi
    let x : Fin 2 → ℝ := ![1, 3]
    Convex ℝ I ∧ (0 : ℝ) ∈ I ∧ m ∈ Ioc (0 : ℝ) 1 ∧
      ContinuousOn φ I ∧ MConvexOn m I φ ∧
      (∀ k, x k ∈ I) ∧ Monotone x ∧ x 0 ≤ m * x 1 ∧
      φ (x 0 + m * x 1 - m * x 0) > φ (x 0) + m * φ (x 1) - φ (m * x 0) := by
  refine ⟨convex_Icc 0 3, ⟨le_rfl, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    continuous_lemma1SharpCounterexamplePhi.continuousOn, mConvexOn_lemma1SharpCounterexamplePhi,
    ?_, ?_, by norm_num, ?_⟩
  · intro k
    fin_cases k <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, lemma1SharpCounterexamplePhi]
    norm_num

/-- **Sharp Repaired Three-Point Midpoint Inequality**: if $\varphi$ is $m$-convex on $I$ with
$m \ge 0$, $x_1, x_n \in I$, $x_k \le x_n$, and $x_1 \le m x_k$, then
$x_1 + m x_n - m x_k \in I$ and
$\varphi(x_1 + m x_n - m x_k) \le \varphi(x_1) + m \varphi(x_n) - \varphi(m x_k)$. -/
theorem mConvexOn_add_mul_sub_le_of_le_mul {m : ℝ} {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : MConvexOn m I φ) (hm : 0 ≤ m) {x₁ xₖ xₙ : ℝ}
    (hx₁ : x₁ ∈ I) (hxₙ : xₙ ∈ I) (hkn : xₖ ≤ xₙ) (hx₁k : x₁ ≤ m * xₖ) :
    x₁ + m * xₙ - m * xₖ ∈ I ∧
      φ (x₁ + m * xₙ - m * xₖ) ≤ φ x₁ + m * φ xₙ - φ (m * xₖ) := by
  have hmk_le : m * xₖ ≤ m * xₙ := mul_le_mul_of_nonneg_left hkn hm
  have hx₁n : x₁ ≤ m * xₙ := hx₁k.trans hmk_le
  rcases eq_or_lt_of_le hx₁n with h_eq | h_lt
  · have hmk_eq : m * xₖ = x₁ := le_antisymm (h_eq ▸ hmk_le) hx₁k
    have hy_eq : x₁ + m * xₙ - m * xₖ = x₁ := by linarith
    rw [hy_eq, hmk_eq]
    refine ⟨hx₁, ?_⟩
    have hmul := hφ.map_mul_le hxₙ
    rw [← h_eq] at hmul
    linarith
  · have hden_pos : 0 < m * xₙ - x₁ := sub_pos.mpr h_lt
    have hden_ne : m * xₙ - x₁ ≠ 0 := hden_pos.ne'
    let lam : ℝ := (m * xₙ - m * xₖ) / (m * xₙ - x₁)
    have hlam_mem : lam ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (sub_nonneg.mpr hmk_le) hden_pos.le, (div_le_one hden_pos).mpr ?_⟩
      linarith
    have hmk_id : m * xₖ = lam * x₁ + m * (1 - lam) * xₙ := by
      dsimp only [lam]
      field_simp [hden_ne]
      ring
    have hy_id : x₁ + m * xₙ - m * xₖ = m * lam * xₙ + (1 - lam) * x₁ := by
      rw [hmk_id]
      ring
    rw [hy_id]
    refine ⟨hφ.symm_combo_mem hxₙ hx₁ hlam_mem, ?_⟩
    have h1 := hφ.map_symm_combo_le hxₙ hx₁ hlam_mem
    have h2 := hφ.map_combo_le hx₁ hxₙ hlam_mem
    rw [← hmk_id] at h2
    linarith

/-- **Three-Point Midpoint Inequality for Nonpositive Lower Anchor**: if $m \in [0, 1]$,
$\varphi$ is $m$-convex on $I$, $x_1, x_n \in I$, $x_1 \le x_k \le x_n$, and $x_1 \le 0$, then
$\varphi(x_1 + m x_n - m x_k) \le \varphi(x_1) + m \varphi(x_n) - \varphi(m x_k)$. -/
theorem mConvexOn_add_mul_sub_le_of_nonpos {m : ℝ} {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : MConvexOn m I φ) (hm : m ∈ Icc (0 : ℝ) 1) {x₁ xₖ xₙ : ℝ}
    (hx₁ : x₁ ∈ I) (hxₙ : xₙ ∈ I) (h1k : x₁ ≤ xₖ) (hkn : xₖ ≤ xₙ) (hx₁_nonpos : x₁ ≤ 0) :
    φ (x₁ + m * xₙ - m * xₖ) ≤ φ x₁ + m * φ xₙ - φ (m * xₖ) := by
  have hx₁k : x₁ ≤ m * xₖ := by
    have hmx₁ : x₁ ≤ m * x₁ := by nlinarith [hm.2, hx₁_nonpos]
    exact hmx₁.trans (mul_le_mul_of_nonneg_left h1k hm.1)
  exact (mConvexOn_add_mul_sub_le_of_le_mul hφ hm.1 hx₁ hxₙ hkn hx₁k).2

/-! ### 4. Discrete Jensen–Mercer Inequalities for $m$-Convex and Convex Functions -/

private lemma convex_comb_mem_Icc {ι : Type*} {s : Finset ι} {w y : ι → ℝ} {a b : ℝ}
    (hw : ∀ k ∈ s, 0 ≤ w k) (hsum : ∑ k ∈ s, w k = 1) (hy : ∀ k ∈ s, y k ∈ Icc a b) :
    ∑ k ∈ s, w k * y k ∈ Icc a b := by
  refine ⟨?_, ?_⟩
  · calc a = (∑ k ∈ s, w k) * a := by rw [hsum, one_mul]
      _ = ∑ k ∈ s, w k * a := sum_mul s w a
      _ ≤ ∑ k ∈ s, w k * y k :=
        sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hy k hk).1 (hw k hk)
  · calc ∑ k ∈ s, w k * y k ≤ ∑ k ∈ s, w k * b :=
        sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hy k hk).2 (hw k hk)
      _ = (∑ k ∈ s, w k) * b := (sum_mul s w b).symm
      _ = b := by rw [hsum, one_mul]

/-- If $I \subseteq \mathbb{R}$ is convex with $0 \in I$, $m \in [0, 1]$, $a, b \in I$ with
$a \le b$, and $\sum_{k \in s} w_k y_k$ is a convex combination of points $y_k \in [a, b]$, then
$m a + m^2 b - m^2 \sum_{k \in s} w_k y_k \in I$. -/
theorem jensen_mercer_arg_mem_of_convex_zero_mem {ι : Type*} {I : Set ℝ}
    (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b)
    {s : Finset ι} {w y : ι → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k) (hsum : ∑ k ∈ s, w k = 1)
    (hy : ∀ k ∈ s, y k ∈ Icc a b) :
    m * a + m ^ 2 * b - m ^ 2 * ∑ k ∈ s, w k * y k ∈ I := by
  have hY : ∑ k ∈ s, w k * y k ∈ Icc a b := convex_comb_mem_Icc hw hsum hy
  have hma : m * a ∈ I := by
    have h := combo_mem_of_convex_zero_mem hI h0 hm h0 ha ⟨le_rfl, zero_le_one⟩
    simpa using h
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hY_val : ∑ k ∈ s, w k * y k = a := le_antisymm hY.2 hY.1
    rw [hY_val]
    ring_nf
    exact hma
  · have hba_pos : 0 < b - a := sub_pos.mpr hlt
    let u : ℝ := (b - ∑ k ∈ s, w k * y k) / (b - a)
    have hu : u ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hY.2) hba_pos.le,
        (div_le_one hba_pos).mpr (by linarith [hY.1])⟩
    have ht : 1 - m * u ∈ Icc (0 : ℝ) 1 := by
      refine ⟨sub_nonneg.mpr ?_, sub_le_self 1 (mul_nonneg hm.1 hu.1)⟩
      calc m * u ≤ 1 * 1 := mul_le_mul hm.2 hu.2 hu.1 zero_le_one
        _ = 1 := one_mul 1
    have hmem := combo_mem_of_convex_zero_mem hI h0 hm hma hb ht
    have hid : (1 - m * u) * (m * a) + m * (1 - (1 - m * u)) * b =
        m * a + m ^ 2 * b - m ^ 2 * ∑ k ∈ s, w k * y k := by
      dsimp only [u]
      field_simp [hba_pos.ne']
      ring
    rwa [hid] at hmem

/-- **Master Discrete Jensen–Mercer Inequality for $m$-Convex Functions** (`Finset` form): if
$m \in [0, 1]$, $\varphi$ is $m$-convex on $I$, $a, b \in I$ with $a \le b$, and
$\sum_{k \in s} w_k y_k$ is a convex combination of points $y_k \in [a, b]$, then
$m a + m^2 b - m^2 \sum_{k \in s} w_k y_k \in I$ and
$$\varphi\Big(m a + m^2 b - m^2 \sum_{k \in s} w_k y_k\Big)
  \le m \varphi(a) + m^2 \varphi(b) - m \sum_{k \in s} w_k \varphi(m y_k).$$ -/
theorem MConvexOn.map_jensen_mercer_le {ι : Type*} {m : ℝ} {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : MConvexOn m I φ) (hm : m ∈ Icc (0 : ℝ) 1)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b)
    {s : Finset ι} {w y : ι → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k) (hsum : ∑ k ∈ s, w k = 1)
    (hy : ∀ k ∈ s, y k ∈ Icc a b) :
    m * a + m ^ 2 * b - m ^ 2 * ∑ k ∈ s, w k * y k ∈ I ∧
      φ (m * a + m ^ 2 * b - m ^ 2 * ∑ k ∈ s, w k * y k) ≤
        m * φ a + m ^ 2 * φ b - m * ∑ k ∈ s, w k * φ (m * y k) := by
  have hma : m * a ∈ I := hφ.mul_mem ha
  have hφ_ma : φ (m * a) ≤ m * φ a := hφ.map_mul_le ha
  have hY : ∑ k ∈ s, w k * y k ∈ Icc a b := convex_comb_mem_Icc hw hsum hy
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hy_eq : ∀ k ∈ s, y k = a := fun k hk ↦ le_antisymm (hy k hk).2 (hy k hk).1
    have hsum_y : ∑ k ∈ s, w k * y k = a := by
      rw [sum_congr rfl fun k hk ↦ by rw [hy_eq k hk], ← sum_mul, hsum, one_mul]
    have hsum_φ : ∑ k ∈ s, w k * φ (m * y k) = φ (m * a) := by
      rw [sum_congr rfl fun k hk ↦ by rw [hy_eq k hk], ← sum_mul, hsum, one_mul]
    rw [hsum_y, hsum_φ, show m * a + m ^ 2 * a - m ^ 2 * a = m * a by ring]
    refine ⟨hma, ?_⟩
    have hgap : 0 ≤ (1 + m) * (m * φ a - φ (m * a)) :=
      mul_nonneg (by linarith [hm.1]) (sub_nonneg.mpr hφ_ma)
    linarith
  · have hba_pos : 0 < b - a := sub_pos.mpr hlt
    have hba_ne : b - a ≠ 0 := hba_pos.ne'
    let u : ℝ := (b - ∑ k ∈ s, w k * y k) / (b - a)
    have hu : u ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hY.2) hba_pos.le,
        (div_le_one hba_pos).mpr (by linarith [hY.1])⟩
    let t : ℝ := 1 - m * u
    have ht : t ∈ Icc (0 : ℝ) 1 := by
      refine ⟨sub_nonneg.mpr ?_, sub_le_self 1 (mul_nonneg hm.1 hu.1)⟩
      calc m * u ≤ 1 * 1 := mul_le_mul hm.2 hu.2 hu.1 zero_le_one
        _ = 1 := one_mul 1
    have harg_id : m * a + m ^ 2 * b - m ^ 2 * ∑ k ∈ s, w k * y k =
        t * (m * a) + m * (1 - t) * b := by
      dsimp only [t, u]
      field_simp [hba_ne]
      ring
    have hmem : m * a + m ^ 2 * b - m ^ 2 * ∑ k ∈ s, w k * y k ∈ I := by
      rw [harg_id]
      exact hφ.combo_mem hma hb ht
    have hbound1 : φ (m * a + m ^ 2 * b - m ^ 2 * ∑ k ∈ s, w k * y k) ≤
        (1 - m * u) * φ (m * a) + m ^ 2 * u * φ b := by
      rw [harg_id]
      have h := hφ.map_combo_le hma hb ht
      dsimp only [t] at h
      linarith
    have hterm : ∀ k ∈ s, w k * φ (m * y k) ≤
        w k * (((b - y k) / (b - a)) * φ (m * a) +
          m * (1 - (b - y k) / (b - a)) * φ b) := by
      intro k hk
      let uk : ℝ := (b - y k) / (b - a)
      have huk : uk ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr (hy k hk).2) hba_pos.le,
          (div_le_one hba_pos).mpr (by linarith [(hy k hk).1])⟩
      have hmyk : m * y k = uk * (m * a) + m * (1 - uk) * b := by
        dsimp only [uk]
        field_simp [hba_ne]
        ring
      have hle := hφ.map_combo_le hma hb huk
      rw [← hmyk] at hle
      exact mul_le_mul_of_nonneg_left hle (hw k hk)
    have hsum_uk : ∑ k ∈ s, w k * ((b - y k) / (b - a)) = u := by
      dsimp only [u]
      have h1 : ∑ k ∈ s, w k * ((b - y k) / (b - a)) =
          (∑ k ∈ s, (w k * b - w k * y k)) / (b - a) := by
        rw [div_eq_mul_inv, sum_mul]
        refine sum_congr rfl fun k _ ↦ ?_
        ring
      rw [h1, sum_sub_distrib, ← sum_mul, hsum, one_mul]
    have hsum_1uk : ∑ k ∈ s, w k * (1 - (b - y k) / (b - a)) = 1 - u := by
      have h1 : ∑ k ∈ s, w k * (1 - (b - y k) / (b - a)) =
          ∑ k ∈ s, w k - ∑ k ∈ s, w k * ((b - y k) / (b - a)) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun k _ ↦ ?_
        ring
      rw [h1, hsum, hsum_uk]
    have hsum_le : ∑ k ∈ s, w k * φ (m * y k) ≤
        u * φ (m * a) + m * (1 - u) * φ b := by
      calc ∑ k ∈ s, w k * φ (m * y k)
          ≤ ∑ k ∈ s, w k * (((b - y k) / (b - a)) * φ (m * a) +
              m * (1 - (b - y k) / (b - a)) * φ b) := sum_le_sum hterm
        _ = (∑ k ∈ s, w k * ((b - y k) / (b - a))) * φ (m * a) +
            m * (∑ k ∈ s, w k * (1 - (b - y k) / (b - a))) * φ b := by
          rw [sum_mul, mul_sum, sum_mul, ← sum_add_distrib]
          refine sum_congr rfl fun k _ ↦ ?_
          ring
        _ = u * φ (m * a) + m * (1 - u) * φ b := by rw [hsum_uk, hsum_1uk]
    have hbound2 : m * ∑ k ∈ s, w k * φ (m * y k) ≤
        m * u * φ (m * a) + m ^ 2 * (1 - u) * φ b := by
      have h := mul_le_mul_of_nonneg_left hsum_le hm.1
      linarith
    exact ⟨hmem, by linarith⟩

/-- **Unconditional $m$-Scaled Three-Point Inequality**: for every $m \in [0, 1]$, every $m$-convex
function $\varphi$ on $I$, and every $x_1 \le x_k \le x_n$ with $x_1, x_n \in I$, one has
$m x_1 + m^2 x_n - m^2 x_k \in I$ and
$\varphi(m x_1 + m^2 x_n - m^2 x_k) \le m \varphi(x_1) + m^2 \varphi(x_n) - m \varphi(m x_k)$. -/
theorem mConvexOn_mul_add_sq_mul_sub_le {m : ℝ} {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : MConvexOn m I φ) (hm : m ∈ Icc (0 : ℝ) 1) {x₁ xₖ xₙ : ℝ}
    (hx₁ : x₁ ∈ I) (hxₙ : xₙ ∈ I) (h1k : x₁ ≤ xₖ) (hkn : xₖ ≤ xₙ) :
    m * x₁ + m ^ 2 * xₙ - m ^ 2 * xₖ ∈ I ∧
      φ (m * x₁ + m ^ 2 * xₙ - m ^ 2 * xₖ) ≤ m * φ x₁ + m ^ 2 * φ xₙ - m * φ (m * xₖ) := by
  have h := hφ.map_jensen_mercer_le hm hx₁ hxₙ (h1k.trans hkn)
    (s := ({0} : Finset (Fin 1))) (w := fun _ ↦ 1) (y := fun _ ↦ xₖ)
    (fun _ _ ↦ zero_le_one) (by simp) (fun _ _ ↦ ⟨h1k, hkn⟩)
  simpa using h

/-- **Mercer's Discrete Inequality for Convex Functions** (`Fin n` form with positive weights): for
$n > 0$, monotone $x : \mathrm{Fin}\, n \to \mathbb{R}$, positive weights summing to $1$, and
$\varphi$ convex on $[x_1, x_n]$,
$$\varphi\Big(x_1 + x_n - \sum_k w_k x_k\Big) \le \varphi(x_1) + \varphi(x_n) -
  \sum_k w_k \varphi(x_k).$$ -/
theorem mercer_jensen_fin {n : ℕ} (hn : 0 < n) {x w : Fin n → ℝ} (hx : Monotone x)
    (hw : ∀ k, 0 < w k) (hsum : ∑ k, w k = 1) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ (Icc (x ⟨0, hn⟩) (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) φ) :
    φ (x ⟨0, hn⟩ + x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ - ∑ k, w k * x k) ≤
      φ (x ⟨0, hn⟩) + φ (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) - ∑ k, w k * φ (x k) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let i₁ : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hi₀_le : ∀ k : Fin n, i₀ ≤ k := fun k ↦ Fin.le_def.mpr (Nat.zero_le k.1)
  have hle_i₁ : ∀ k : Fin n, k ≤ i₁ := fun k ↦ Fin.le_def.mpr (Nat.le_sub_one_of_lt k.2)
  have hab : x i₀ ≤ x i₁ := hx (hi₀_le i₁)
  have hm1 : MConvexOn 1 (Icc (x i₀) (x i₁)) φ := mConvexOn_one_iff_convexOn.mpr hφ
  have h := (hm1.map_jensen_mercer_le ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    (s := univ) (fun k _ ↦ (hw k).le) hsum (fun k _ ↦ ⟨hx (hi₀_le k), hx (hle_i₁ k)⟩)).2
  simpa only [one_mul, one_pow] using h

/-- **Mercer's Discrete Inequality for Convex Functions** (`Fin (n + 1)` form with positive
weights). -/
theorem mercer_jensen_fin_succ {n : ℕ} {x w : Fin (n + 1) → ℝ} (hx : Monotone x)
    (hw : ∀ k, 0 < w k) (hsum : ∑ k, w k = 1) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ (Icc (x 0) (x (Fin.last n))) φ) :
    φ (x 0 + x (Fin.last n) - ∑ k, w k * x k) ≤
      φ (x 0) + φ (x (Fin.last n)) - ∑ k, w k * φ (x k) :=
  mercer_jensen_fin (Nat.succ_pos n) hx hw hsum hφ

/-- **Mercer's Discrete Inequality for Convex Functions** (`Fin n` form with nonnegative
weights). -/
theorem mercer_jensen_fin_of_nonneg {n : ℕ} (hn : 0 < n) {x w : Fin n → ℝ} (hx : Monotone x)
    (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ (Icc (x ⟨0, hn⟩) (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) φ) :
    φ (x ⟨0, hn⟩ + x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ - ∑ k, w k * x k) ≤
      φ (x ⟨0, hn⟩) + φ (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) - ∑ k, w k * φ (x k) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let i₁ : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hab : x i₀ ≤ x i₁ := hx (Fin.le_def.mpr (Nat.zero_le i₁.1))
  have hm1 : MConvexOn 1 (Icc (x i₀) (x i₁)) φ := mConvexOn_one_iff_convexOn.mpr hφ
  have h := (hm1.map_jensen_mercer_le ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    (s := univ) (fun k _ ↦ hw k) hsum
    (fun k _ ↦ ⟨hx (Fin.le_def.mpr (Nat.zero_le k.1)),
      hx (Fin.le_def.mpr (Nat.le_sub_one_of_lt k.2))⟩)).2
  simpa only [one_mul, one_pow] using h

/-- **Discrete Jensen–Mercer Inequality for Sorted Points and $m$-Convex Functions** (`Fin n` form
with positive weights): for $n > 0$, $m \in (0, 1]$, an $m$-convex function $\varphi$ on $I$,
monotone points $x_k \in I$, and positive weights summing to $1$,
$$\varphi\Big(m x_1 + m^2 x_n - m^2 \sum_k w_k x_k\Big)
  \le m \varphi(x_1) + m^2 \varphi(x_n) - m \sum_k w_k \varphi(m x_k).$$ -/
theorem mConvexOn_jensen_mercer_sorted_fin {n : ℕ} (hn : 0 < n) {m : ℝ}
    (hm : m ∈ Ioc (0 : ℝ) 1) {I : Set ℝ} {φ : ℝ → ℝ} (hφ : MConvexOn m I φ)
    {x w : Fin n → ℝ} (hx_mem : ∀ k, x k ∈ I) (hx_mono : Monotone x)
    (hw : ∀ k, 0 < w k) (hsum : ∑ k, w k = 1) :
    φ (m * x ⟨0, hn⟩ + m ^ 2 * x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ - m ^ 2 * ∑ k, w k * x k) ≤
      m * φ (x ⟨0, hn⟩) + m ^ 2 * φ (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) -
        m * ∑ k, w k * φ (m * x k) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let i₁ : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  exact (hφ.map_jensen_mercer_le ⟨hm.1.le, hm.2⟩ (hx_mem i₀) (hx_mem i₁)
    (hx_mono (Fin.le_def.mpr (Nat.zero_le i₁.1))) (s := univ) (fun k _ ↦ (hw k).le) hsum
    (fun k _ ↦ ⟨hx_mono (Fin.le_def.mpr (Nat.zero_le k.1)),
      hx_mono (Fin.le_def.mpr (Nat.le_sub_one_of_lt k.2))⟩)).2

/-- **Discrete Jensen–Mercer Inequality for Sorted Points and $m$-Convex Functions**
(`Fin (n + 1)` form with positive weights). -/
theorem mConvexOn_jensen_mercer_sorted_fin_succ {n : ℕ} {m : ℝ}
    (hm : m ∈ Ioc (0 : ℝ) 1) {I : Set ℝ} {φ : ℝ → ℝ} (hφ : MConvexOn m I φ)
    {x w : Fin (n + 1) → ℝ} (hx_mem : ∀ k, x k ∈ I) (hx_mono : Monotone x)
    (hw : ∀ k, 0 < w k) (hsum : ∑ k, w k = 1) :
    φ (m * x 0 + m ^ 2 * x (Fin.last n) - m ^ 2 * ∑ k, w k * x k) ≤
      m * φ (x 0) + m ^ 2 * φ (x (Fin.last n)) - m * ∑ k, w k * φ (m * x k) :=
  mConvexOn_jensen_mercer_sorted_fin (Nat.succ_pos n) hm hφ hx_mem hx_mono hw hsum

/-- **Discrete Jensen–Mercer Inequality for Sorted Points and $m$-Convex Functions** (`Fin n` form
with nonnegative weights). -/
theorem mConvexOn_jensen_mercer_sorted_fin_of_nonneg {n : ℕ} (hn : 0 < n) {m : ℝ}
    (hm : m ∈ Ioc (0 : ℝ) 1) {I : Set ℝ} {φ : ℝ → ℝ} (hφ : MConvexOn m I φ)
    {x w : Fin n → ℝ} (hx_mem : ∀ k, x k ∈ I) (hx_mono : Monotone x)
    (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1) :
    φ (m * x ⟨0, hn⟩ + m ^ 2 * x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ - m ^ 2 * ∑ k, w k * x k) ≤
      m * φ (x ⟨0, hn⟩) + m ^ 2 * φ (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) -
        m * ∑ k, w k * φ (m * x k) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let i₁ : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  exact (hφ.map_jensen_mercer_le ⟨hm.1.le, hm.2⟩ (hx_mem i₀) (hx_mem i₁)
    (hx_mono (Fin.le_def.mpr (Nat.zero_le i₁.1))) (s := univ) (fun k _ ↦ hw k) hsum
    (fun k _ ↦ ⟨hx_mono (Fin.le_def.mpr (Nat.zero_le k.1)),
      hx_mono (Fin.le_def.mpr (Nat.le_sub_one_of_lt k.2))⟩)).2

/-- **Sorted Discrete Jensen–Mercer Inequality at $m = 1$ Without $0 \in I$** (`Fin n` form): on
any convex set $I \subseteq \mathbb{R}$ (not necessarily containing $0$), if $\varphi$ is convex on
$I$, $x_k \in I$ is monotone, and $w_k > 0$ sums to $1$, then
$\varphi(x_1 + x_n - \sum_k w_k x_k) \le \varphi(x_1) + \varphi(x_n) - \sum_k w_k \varphi(x_k)$. -/
theorem convexOn_jensen_mercer_sorted_fin {n : ℕ} (hn : 0 < n) {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ I φ) {x w : Fin n → ℝ} (hx_mem : ∀ k, x k ∈ I) (hx_mono : Monotone x)
    (hw : ∀ k, 0 < w k) (hsum : ∑ k, w k = 1) :
    φ (x ⟨0, hn⟩ + x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ - ∑ k, w k * x k) ≤
      φ (x ⟨0, hn⟩) + φ (x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) - ∑ k, w k * φ (x k) := by
  have h := mConvexOn_jensen_mercer_sorted_fin hn ⟨zero_lt_one, le_rfl⟩
    (mConvexOn_one_iff_convexOn.mpr hφ) hx_mem hx_mono hw hsum
  simpa only [one_mul, one_pow] using h

/-- **Sorted Discrete Jensen–Mercer Inequality at $m = 1$ Without $0 \in I$** (`Fin (n + 1)`
form). -/
theorem convexOn_jensen_mercer_sorted_fin_succ {n : ℕ} {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ I φ) {x w : Fin (n + 1) → ℝ} (hx_mem : ∀ k, x k ∈ I) (hx_mono : Monotone x)
    (hw : ∀ k, 0 < w k) (hsum : ∑ k, w k = 1) :
    φ (x 0 + x (Fin.last n) - ∑ k, w k * x k) ≤
      φ (x 0) + φ (x (Fin.last n)) - ∑ k, w k * φ (x k) :=
  convexOn_jensen_mercer_sorted_fin (Nat.succ_pos n) hφ hx_mem hx_mono hw hsum

/-- **Endpoint Discrete Jensen–Mercer Inequality for $m$-Convex Functions on $[a, b]$** (`Finset`
form with nonnegative weights, without continuity or sorting): for $a \le b$, $m \in (0, 1]$,
$\varphi$ $m$-convex on $[a, b]$, and any convex combination of points $y_k \in [a, b]$,
$$\varphi\Big(m a + m^2 b - m^2 \sum_{k \in s} w_k y_k\Big)
  \le m \varphi(a) + m^2 \varphi(b) - m \sum_{k \in s} w_k \varphi(m y_k).$$ -/
theorem mConvexOn_jensen_mercer_finset_Icc {ι : Type*} {a b m : ℝ} (hab : a ≤ b)
    (hm : m ∈ Ioc (0 : ℝ) 1) {φ : ℝ → ℝ} (hφ : MConvexOn m (Icc a b) φ)
    {s : Finset ι} {w y : ι → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k) (hsum : ∑ k ∈ s, w k = 1)
    (hy : ∀ k ∈ s, y k ∈ Icc a b) :
    m * a + m ^ 2 * b - m ^ 2 * ∑ k ∈ s, w k * y k ∈ Icc a b ∧
      φ (m * a + m ^ 2 * b - m ^ 2 * ∑ k ∈ s, w k * y k) ≤
        m * φ a + m ^ 2 * φ b - m * ∑ k ∈ s, w k * φ (m * y k) :=
  hφ.map_jensen_mercer_le ⟨hm.1.le, hm.2⟩ ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab hw hsum hy

/-- **Endpoint Discrete Jensen–Mercer Inequality for $m$-Convex Functions on $[a, b]$** (`Fin n`
form with $a \le 0 \le b$ and positive weights, generalizing the continuous case by dropping
continuity of $\varphi$). -/
theorem mConvexOn_jensen_mercer_Icc_fin {n : ℕ} {a b m : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hm : m ∈ Ioc (0 : ℝ) 1) {φ : ℝ → ℝ} (hφ : MConvexOn m (Icc a b) φ)
    {y w : Fin n → ℝ} (hy : ∀ k, y k ∈ Icc a b) (hw : ∀ k, 0 < w k) (hsum : ∑ k, w k = 1) :
    φ (m * a + m ^ 2 * b - m ^ 2 * ∑ k, w k * y k) ≤
      m * φ a + m ^ 2 * φ b - m * ∑ k, w k * φ (m * y k) :=
  (mConvexOn_jensen_mercer_finset_Icc (ha.trans hb) hm hφ
    (fun k _ ↦ (hw k).le) hsum (fun k _ ↦ hy k)).2

/-- **Endpoint Discrete Jensen–Mercer Inequality for $m$-Convex Functions on $[a, b]$**
(`Fin (n + 1)` form with $a \le 0 \le b$ and positive weights). -/
theorem mConvexOn_jensen_mercer_Icc_fin_succ {n : ℕ} {a b m : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hm : m ∈ Ioc (0 : ℝ) 1) {φ : ℝ → ℝ} (hφ : MConvexOn m (Icc a b) φ)
    {y w : Fin (n + 1) → ℝ} (hy : ∀ k, y k ∈ Icc a b) (hw : ∀ k, 0 < w k) (hsum : ∑ k, w k = 1) :
    φ (m * a + m ^ 2 * b - m ^ 2 * ∑ k, w k * y k) ≤
      m * φ a + m ^ 2 * φ b - m * ∑ k, w k * φ (m * y k) :=
  mConvexOn_jensen_mercer_Icc_fin ha hb hm hφ hy hw hsum

/-- **Endpoint Discrete Jensen–Mercer Inequality for Convex Functions on $[a, b]$** (`Finset` form
with nonnegative weights): for $a \le b$, $\varphi$ convex on $[a, b]$, and any convex combination
of points $y_k \in [a, b]$,
$$\varphi\Big(a + b - \sum_{k \in s} w_k y_k\Big)
  \le \varphi(a) + \varphi(b) - \sum_{k \in s} w_k \varphi(y_k).$$ -/
theorem convexOn_jensen_mercer_finset_Icc {ι : Type*} {a b : ℝ} (hab : a ≤ b)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Icc a b) φ)
    {s : Finset ι} {w y : ι → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k) (hsum : ∑ k ∈ s, w k = 1)
    (hy : ∀ k ∈ s, y k ∈ Icc a b) :
    a + b - ∑ k ∈ s, w k * y k ∈ Icc a b ∧
      φ (a + b - ∑ k ∈ s, w k * y k) ≤ φ a + φ b - ∑ k ∈ s, w k * φ (y k) := by
  have h := mConvexOn_jensen_mercer_finset_Icc hab ⟨zero_lt_one, le_rfl⟩
    (mConvexOn_one_iff_convexOn.mpr hφ) hw hsum hy
  simpa only [one_mul, one_pow] using h

/-- **Endpoint Discrete Jensen–Mercer Inequality for Convex Functions on $[a, b]$** (`Fin n` form
with positive weights): for $a \le b$, points $y_k \in [a, b]$, positive weights summing to $1$,
and $\varphi$ convex on $[a, b]$,
$\varphi(a + b - \sum_k w_k y_k) \le \varphi(a) + \varphi(b) - \sum_k w_k \varphi(y_k)$. -/
theorem convexOn_jensen_mercer_Icc_fin {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Icc a b) φ)
    {y w : Fin n → ℝ} (hy : ∀ k, y k ∈ Icc a b) (hw : ∀ k, 0 < w k) (hsum : ∑ k, w k = 1) :
    φ (a + b - ∑ k, w k * y k) ≤ φ a + φ b - ∑ k, w k * φ (y k) :=
  (convexOn_jensen_mercer_finset_Icc hab hφ (fun k _ ↦ (hw k).le) hsum (fun k _ ↦ hy k)).2

/-- **Endpoint Discrete Jensen–Mercer Inequality for Convex Functions on $[a, b]$** (`Fin (n + 1)`
form with positive weights). -/
theorem convexOn_jensen_mercer_Icc_fin_succ {n : ℕ} {a b : ℝ} (hab : a ≤ b)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Icc a b) φ)
    {y w : Fin (n + 1) → ℝ} (hy : ∀ k, y k ∈ Icc a b) (hw : ∀ k, 0 < w k) (hsum : ∑ k, w k = 1) :
    φ (a + b - ∑ k, w k * y k) ≤ φ a + φ b - ∑ k, w k * φ (y k) :=
  convexOn_jensen_mercer_Icc_fin hab hφ hy hw hsum

/-- **Concrete Intended-Domain Non-Vacuity Benchmark**: on $[-1, 2]$ with $m = 1/2$, the quadratic
function $\varphi(z) = z^2 - z$ is continuous and $(1/2)$-convex, and for the strictly increasing
points $x = (-1, 0, 2)$ and positive weights $w = (1/4, 1/2, 1/4)$ all hypotheses of the discrete
$m$-convex Jensen and Jensen–Mercer theorems hold jointly with strict inequality. -/
theorem mConvexOn_jensen_mercer_quadratic_benchmark :
    let I := Icc (-1 : ℝ) 2
    let m : ℝ := 1 / 2
    let φ : ℝ → ℝ := fun z ↦ z ^ 2 - z
    let x : Fin 3 → ℝ := ![-1, 0, 2]
    let w : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
    Convex ℝ I ∧ (0 : ℝ) ∈ I ∧ m ∈ Ioc (0 : ℝ) 1 ∧
      ContinuousOn φ I ∧ MConvexOn m I φ ∧
      (∀ k, x k ∈ I) ∧ StrictMono x ∧ (∀ k, 0 < w k) ∧ ∑ k, w k = 1 ∧
      φ (m * (x 0) + m ^ 2 * (x 2) - m ^ 2 * ∑ k, w k * x k) <
        m * φ (x 0) + m ^ 2 * φ (x 2) - m * ∑ k, w k * φ (m * x k) := by
  have hconv_φ : ConvexOn ℝ (Icc (-1 : ℝ) 2) (fun z : ℝ ↦ z ^ 2 - z) := by
    refine ⟨convex_Icc (-1) 2, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hsq : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : a * (x ^ 2 - x) + b * (y ^ 2 - y) -
        ((a * x + b * y) ^ 2 - (a * x + b * y)) = a * b * (x - y) ^ 2 := by
      rw [show b = 1 - a by linarith]
      ring
    linarith
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hm_cc : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmConvex : MConvexOn (1 / 2) (Icc (-1 : ℝ) 2) (fun z : ℝ ↦ z ^ 2 - z) :=
    mConvexOn_of_convexOn_map_zero_nonpos hconv_φ h0 (by norm_num) hm_cc
  refine ⟨convex_Icc (-1) 2, h0, ⟨by norm_num, by norm_num⟩,
    (by fun_prop : Continuous fun z : ℝ ↦ z ^ 2 - z).continuousOn, hmConvex,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
  · intro k
    fin_cases k <;> norm_num
  · simp [Fin.sum_univ_three]
    norm_num
  · simp [Fin.sum_univ_three]
    norm_num

end Papers.arxiv_2202_03145
