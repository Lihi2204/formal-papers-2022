module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Massit, Mohamed Rossafi,
   "$\varphi-$fixed point theorems in $C^{\ast}-$algebra valued partial metric spaces",
   arXiv:2204.08934, https://arxiv.org/abs/2204.08934. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricLike.CStarValued
public import Mathlib.Analysis.Complex.Order

import Mathlib.Tactic

/-!
# Preliminaries and $\varphi$-Fixed Point Operator Classes (`arXiv:2204.08934v1`, §§2–3)

This module formalizes Section 2 (`main.tex`, lines 65–160) and the core definitions and shared
structural lemmas of Section 3 (`main.tex`, lines 161–211, 310–316, 398–407, 528–530, 601–605,
680–683) of Hafida Massit and Mohamed Rossafi, *$\varphi$-fixed point theorems in
$C^{\ast}$-algebra valued partial metric spaces* (`arXiv:2204.08934v1`), under standard Lean
axioms.

## Main declarations

- **Section 2 (Preliminaries)**:
  - `remark_2_1_le_one_iff_norm_le_one`: Remark 2.1 (`main.tex`, lines 75–79).
  - `example_2_3_partialMetric`, `isCStarPartialMetric_example_2_3`: Example 2.3 (`main.tex`,
    lines 91–94).
  - `example_2_4_partialMetric`, `isCStarPartialMetric_example_2_4`,
    `isPartialComplete_example_2_4`: Example 2.4 (`main.tex`, lines 95–102), modeled on the
    2-dimensional commutative C⋆-algebra $\mathbb{C} \times \mathbb{C}$ containing $\mathbb{R}^2$.
  - `erratum_def_2_5_conv_add_self`: Counterexample showing the typo $\|p(x_n, x) + p(x, x)\| \le
    \varepsilon$ in Definition 2.5(1) (`main.tex`, line 108) fails for constant sequences when
    $p(x, x) \ne 0$, whereas $\lim_{n \to \infty} (p(x_n, x) - p(x, x)) = 0$ (`main.tex`, line 112,
    `CStarValuedMetric.PartialConvergesTo`) holds.
  - `lemma_2_6_part1`, `lemma_2_6_part2`, `lemma_2_6_symm_conv_iff`, `lemma_2_7_left`,
    `lemma_2_7_right`, `erratum_lemma_2_7_partial_conv_insufficient`: Lemmas 2.6 and 2.7
    (`main.tex`, lines 132–160).
- **Section 3 (Core definitions and shared lemmas)**:
  - `fixedPointSet`, `zeroSet`, `IsPhiFixedPoint`, `IsPhiPicard`, `IsWeaklyPhiPicard`:
    Definitions 3.1–3.3 (`main.tex`, lines 162–190).
  - `IsControlFunction`, `sumControl`, `isControlFunction_sumControl`: Definition 3.4 and
    Example 3.5 (`main.tex`, lines 191–201).
  - `IsMetricContinuous`, `IsSeqLowerSemicontinuous`: metric sequential continuity and sequential
    lower semicontinuity with respect to $d$.
  - `IsFPhiContraction`, `IsGraphicFPhiContraction`, `IsFPhiWeakContraction`,
    `IsKannanFPhiContraction`, `IsReichFPhiContraction`, `IsChatterjeaFPhiContraction`:
    contractive operator classes (`main.tex`, lines 202–211, 310–316, 398–407, 528–530, 601–605,
    680–683).
  - `exists_orbit_limit_and_zero_of_step`: shared orbit-convergence, $\varphi(z) = 0$, and
    geometric error-bound engine used across Theorems 3.7, 3.11, 3.13, 3.15, 3.17, and 3.19.

## Source correspondence

- `main.tex`:
  - Remark 2.1 (lines 75–79), Definition 2.2 (lines 80–89), Example 2.3 (lines 91–94),
    Example 2.4 (lines 95–102), Definition 2.5 (lines 103–131), Lemma 2.6 (lines 132–148),
    Lemma 2.7 (lines 149–160).
  - Definition 3.1 (lines 162–177), Definition 3.2 (lines 178–184), Definition 3.3 (lines 185–190),
    Definition 3.4 (lines 191–197), Example 3.5 (lines 198–201), Definition 3.6 (lines 202–211),
    Definition 3.10 (lines 310–316), Definition 3.12 (lines 398–407).

## Source discrepancies

- Definition 2.5(1) (`main.tex`, line 108 vs. line 112): line 108 prints a `+` sign in
  $\|p(x_n, x) + p(x, x)\| \le \varepsilon$, whereas line 112 immediately defines the limit as
  $\lim_{n \to \infty} (p(x_n, x) - p(x, x)) = \theta$. See `erratum_def_2_5_conv_add_self` and
  `Papers/arxiv_2204_08934/README.md`.
- Lemma 2.7 (`main.tex`, lines 149–160): requires convergence with respect to the symmetrized
  metric $p^s$ (Lemma 2.6(2)); under Definition 2.5(1) convergence (`PartialConvergesTo`) alone,
  both limit identities fail. See `erratum_lemma_2_7_partial_conv_insufficient` and
  `Papers/arxiv_2204_08934/README.md`.
-/

public section

namespace Papers.arxiv_2204_08934

open CStarValuedMetric Filter Set
open scoped Topology ComplexOrder
open scoped Papers.arxiv_2204_08934

/-! ### 1. Product Star-Ordered Ring Instance for $\mathbb{C} \times \mathbb{C}$ -/

/-- Coordinatewise `StarOrderedRing` structure on a product of two star-ordered rings, used to
equip the commutative unital C⋆-algebra $\mathbb{C} \times \mathbb{C}$ (whose self-adjoint part is
$\mathbb{R}^2$ with the supremum norm and coordinatewise cone $\mathbb{R}_+^2$) in Examples 2.4,
3.5, and 3.8. -/
scoped instance instProdStarOrderedRing {R S : Type*}
    [NonUnitalRing R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [NonUnitalRing S]
    [PartialOrder S] [StarRing S] [StarOrderedRing S] : StarOrderedRing (R × S) :=
  StarOrderedRing.of_nonneg_iff
    (fun {_ _} hxy z ↦ add_le_add_right hxy z)
    (fun x : R × S ↦ by
      constructor
      · intro hx
        rw [Prod.le_def, Prod.fst_zero, Prod.snd_zero,
          StarOrderedRing.nonneg_iff, StarOrderedRing.nonneg_iff] at hx
        rcases hx with ⟨hx1, hx2⟩
        have hmem1 : (x.1, (0 : S)) ∈
            AddSubmonoid.closure (Set.range fun s : R × S ↦ star s * s) := by
          refine AddSubmonoid.closure_induction
            (fun a ha ↦ ?_) (by rw [Prod.mk_zero_zero]; exact zero_mem _)
            (fun a b _ _ ha hb ↦ by simpa [Prod.mk_add_mk] using add_mem ha hb) hx1
          obtain ⟨r, rfl⟩ := ha
          exact AddSubmonoid.subset_closure ⟨(r, 0), by ext <;> simp⟩
        have hmem2 : ((0 : R), x.2) ∈
            AddSubmonoid.closure (Set.range fun s : R × S ↦ star s * s) := by
          refine AddSubmonoid.closure_induction
            (fun b hb ↦ ?_) (by rw [Prod.mk_zero_zero]; exact zero_mem _)
            (fun a b _ _ ha hb ↦ by simpa [Prod.mk_add_mk] using add_mem ha hb) hx2
          obtain ⟨s, rfl⟩ := hb
          exact AddSubmonoid.subset_closure ⟨(0, s), by ext <;> simp⟩
        simpa using add_mem hmem1 hmem2
      · intro hx
        refine AddSubmonoid.closure_induction
          (fun p hp ↦ ?_) le_rfl
          (fun a b _ _ ha hb ↦ add_nonneg ha hb) hx
        obtain ⟨s, rfl⟩ := hp
        rw [Prod.le_def, Prod.fst_zero, Prod.snd_zero]
        exact ⟨star_mul_self_nonneg s.1, star_mul_self_nonneg s.2⟩)

/-! ### 2. Section 2 Preliminaries, Examples 2.3–2.4, and Lemmas 2.6–2.7 -/

section Preliminaries

variable {X A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Remark 2.1** (`main.tex`, lines 75–79): in a unital C⋆-algebra $A$, for any positive element
$x \in A_+$, $x \le 1 \iff \|x\| \le 1$. -/
theorem remark_2_1_le_one_iff_norm_le_one {x : A} (hx : 0 ≤ x) :
    x ≤ 1 ↔ ‖x‖ ≤ 1 :=
  le_one_iff_norm_le_one hx

/-- **Example 2.3** (`main.tex`, lines 91–94): on $X = [0, 1]$, for a nonzero element $x \in A$,
$p(s, t) = \max\{1 + s, 1 + t\}\, x x^\ast$. -/
noncomputable abbrev example_2_3_partialMetric (x : A) (s t : Set.Icc (0 : ℝ) 1) : A :=
  maxOneAddMulStar x s t

/-- **Example 2.3** (`main.tex`, lines 91–94): $p(s, t) = \max\{1 + s, 1 + t\}\, x x^\ast$ is a
C⋆-algebra valued partial metric on $[0, 1]$ whenever $x \ne 0$. -/
theorem isCStarPartialMetric_example_2_3 {x : A} (hx : x ≠ 0) :
    IsCStarPartialMetric (example_2_3_partialMetric x) :=
  isCStarPartialMetric_maxOneAddMulStar hx

/-- **Example 2.4** (`main.tex`, lines 95–102): on $X = [0, 1]$ with C⋆-algebra
$\mathbb{C} \times \mathbb{C}$ (whose real self-adjoint part is $\mathbb{R}^2$ with coordinatewise
cone $\mathbb{R}_+^2$), $p(x, y) = (|x - y|, |x - y|)$. -/
noncomputable def example_2_4_partialMetric (x y : Set.Icc (0 : ℝ) 1) : ℂ × ℂ :=
  (Complex.ofReal |(x : ℝ) - (y : ℝ)|, Complex.ofReal |(x : ℝ) - (y : ℝ)|)

lemma example_2_4_partialMetric_def :
    example_2_4_partialMetric = fun x y : Set.Icc (0 : ℝ) 1 ↦
      (Complex.ofReal |(x : ℝ) - (y : ℝ)|, Complex.ofReal |(x : ℝ) - (y : ℝ)|) := by
  rfl

@[simp]
lemma example_2_4_partialMetric_apply (x y : Set.Icc (0 : ℝ) 1) :
    example_2_4_partialMetric x y =
      (Complex.ofReal |(x : ℝ) - (y : ℝ)|, Complex.ofReal |(x : ℝ) - (y : ℝ)|) := by
  rfl

/-- **Example 2.4** (`main.tex`, lines 95–102): $p(x, y) = (|x - y|, |x - y|)$ is a C⋆-algebra
valued metric (and hence partial metric) on $[0, 1]$ valued in $\mathbb{C} \times \mathbb{C}$. -/
theorem isCStarPartialMetric_example_2_4 :
    IsCStarPartialMetric example_2_4_partialMetric := by
  have hd : IsCStarMetric example_2_4_partialMetric := by
    rw [isCStarMetric_iff]
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
    · simp only [example_2_4_partialMetric_apply, Prod.le_def, Prod.fst_zero, Prod.snd_zero]
      exact ⟨by exact_mod_cast abs_nonneg _, by exact_mod_cast abs_nonneg _⟩
    · simp only [example_2_4_partialMetric_apply, Prod.mk_eq_zero, Complex.ofReal_eq_zero,
        and_self, abs_eq_zero, sub_eq_zero, Subtype.ext_iff]
    · simp only [example_2_4_partialMetric_apply, abs_sub_comm]
    · simp only [example_2_4_partialMetric_apply, Prod.mk_add_mk, Prod.le_def,
        ← Complex.ofReal_add, Complex.real_le_real, and_self]
      exact abs_sub_le (x : ℝ) (z : ℝ) (y : ℝ)
  exact hd.isCStarPartialMetric

/-- **Example 2.4** (`main.tex`, lines 95–102): completeness of $([0, 1], \mathbb{C} \times
\mathbb{C}, p)$. -/
theorem isPartialComplete_example_2_4 :
    IsPartialComplete example_2_4_partialMetric := by
  rw [isCStarPartialMetric_example_2_4.isPartialComplete_iff_isComplete_symmMetric,
    isComplete_iff]
  intro u hu
  rw [isCauchySeq_iff] at hu
  have hreal_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hnm := hN n hn m hm
    have hsymm : symmMetric example_2_4_partialMetric (u n) (u m) =
        (Complex.ofReal (2 * |(u n : ℝ) - (u m : ℝ)|),
          Complex.ofReal (2 * |(u n : ℝ) - (u m : ℝ)|)) := by
      ext <;> simp [symmMetric_apply, example_2_4_partialMetric_apply, two_mul]
    rw [hsymm, Prod.norm_def, Complex.norm_real, max_self,
      Real.norm_of_nonneg (by positivity)] at hnm
    have hdist : dist (u n) (u m) = |(u n : ℝ) - (u m : ℝ)| := rfl
    rw [hdist]
    linarith
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hreal_cauchy
  refine ⟨x, ?_⟩
  rw [convergesTo_iff_norm]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsymm : symmMetric example_2_4_partialMetric (u n) x =
      (Complex.ofReal (2 * |(u n : ℝ) - (x : ℝ)|),
        Complex.ofReal (2 * |(u n : ℝ) - (x : ℝ)|)) := by
    ext <;> simp [symmMetric_apply, example_2_4_partialMetric_apply, two_mul]
  rw [hsymm, Prod.norm_def, Complex.norm_real, max_self,
    Real.norm_of_nonneg (by positivity)]
  have hlt : |(u n : ℝ) - (x : ℝ)| < ε / 2 := hN n hn
  linarith

/-- Discrepancy witness for the typographical `+` sign in Definition 2.5(1) (`main.tex`, line 108
vs. line 112): in Example 2.3 on $[0, 1]$ with $A = \mathbb{C}$ and $a = 1$, the constant sequence
$u_n = 0$ satisfies $\lim_{n \to \infty} (p(u_n, 0) - p(0, 0)) = 0$ (`PartialConvergesTo`), whereas
$\|p(u_n, 0) + p(0, 0)\| = 2$ does not converge to $0$. -/
theorem erratum_def_2_5_conv_add_self :
    let p := example_2_3_partialMetric (1 : ℂ)
    let x0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
    IsCStarPartialMetric p ∧
      PartialConvergesTo p (fun _ ↦ x0) x0 ∧
      ¬ (∀ ε > 0, ∃ N : ℕ, ∀ n > N, ‖p x0 x0 + p x0 x0‖ ≤ ε) := by
  refine ⟨isCStarPartialMetric_example_2_3 one_ne_zero, ?_, ?_⟩
  · simp [partialConvergesTo_iff]
  · push Not
    refine ⟨1, zero_lt_one, fun N ↦ ⟨N + 1, Nat.lt_succ_self N, ?_⟩⟩
    simp [example_2_3_partialMetric, maxOneAddMulStar_apply]
    norm_num

/-- **Lemma 2.6(1)** (`main.tex`, lines 135–136): $(x_n)$ is a partial Cauchy sequence with
respect to $p$ if and only if it is Cauchy with respect to $p^s$ (generalizing to arbitrary
$p : X \times X \to A$). -/
theorem lemma_2_6_part1 {p : X → X → A} (u : ℕ → X) :
    IsPartialCauchySeq p u ↔ IsCauchySeq (symmMetric p) u :=
  isPartialCauchySeq_iff_isCauchySeq_symmMetric

/-- **Lemma 2.6(2)** (`main.tex`, lines 137–138): $(X, A, p)$ is complete if and only if
$(X, A, p^s)$ is complete. -/
theorem lemma_2_6_part2 {p : X → X → A} (hp : IsCStarPartialMetric p) :
    IsPartialComplete p ↔ IsComplete (symmMetric p) :=
  hp.isPartialComplete_iff_isComplete_symmMetric

/-- **Lemma 2.6(2) limit equivalence** (`main.tex`, lines 139–146):
$\lim_{n \to \infty} p^s(x_n, x) = 0$ holds if and only if both
$\lim_{n \to \infty} (p(x_n, x) - p(x_n, x_n)) = 0$ and
$\lim_{n \to \infty} (p(x_n, x) - p(x, x)) = 0$. -/
theorem lemma_2_6_symm_conv_iff {p : X → X → A} (hp : IsCStarPartialMetric p) (u : ℕ → X)
    (x : X) :
    ConvergesTo (symmMetric p) u x ↔
      Tendsto (fun n ↦ p (u n) x - p (u n) (u n)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ p (u n) x - p x x) atTop (𝓝 0) :=
  hp.convergesTo_symmMetric_iff

/-- **Lemma 2.7 (first identity)** (`main.tex`, lines 149–155): if $x_n \to x$ and $y_n \to y$ with
respect to $p^s$ in a C⋆-algebra valued partial metric space $(X, A, p)$, then
$\lim_{n \to \infty} (p(x_n, y_n) - p(x_n, x_n)) = p(x, y) - p(x, x)$. -/
theorem lemma_2_7_left {p : X → X → A} (hp : IsCStarPartialMetric p) {u v : ℕ → X} {x y : X}
    (hu : ConvergesTo (symmMetric p) u x) (hv : ConvergesTo (symmMetric p) v y) :
    Tendsto (fun n ↦ p (u n) (v n) - p (u n) (u n)) atTop (𝓝 (p x y - p x x)) :=
  hp.tendsto_sub_self_left_of_convergesTo_symmMetric hu hv

/-- **Lemma 2.7 (second identity)** (`main.tex`, lines 149–160): if $x_n \to x$ and $y_n \to y$
with respect to $p^s$ in a C⋆-algebra valued partial metric space $(X, A, p)$, then
$\lim_{n \to \infty} (p(x_n, y_n) - p(y_n, y_n)) = p(x, y) - p(y, y)$. -/
theorem lemma_2_7_right {p : X → X → A} (hp : IsCStarPartialMetric p) {u v : ℕ → X} {x y : X}
    (hu : ConvergesTo (symmMetric p) u x) (hv : ConvergesTo (symmMetric p) v y) :
    Tendsto (fun n ↦ p (u n) (v n) - p (v n) (v n)) atTop (𝓝 (p x y - p y y)) :=
  hp.tendsto_sub_self_right_of_convergesTo_symmMetric hu hv

/-- Discrepancy witness for Lemma 2.7 (`main.tex`, lines 149–160): if $x_n \to x$ and $y_n \to y$
are interpreted in the sense of Definition 2.5(1) (`PartialConvergesTo`, i.e.,
$p(x_n, x) - p(x, x) \to 0$) rather than convergence in the symmetrized metric $p^s$ (Lemma
2.6(2)), both limit identities of Lemma 2.7 fail on Example 2.3 with $A = \mathbb{C}$ and
$a = 1$: constant sequences at $0$ satisfy `PartialConvergesTo` to $1$ (since
$\max(1 + 0, 1 + 1) - (1 + 1) = 0$), yet $p(0, 0) - p(0, 0) = 0 \ne 1 = p(0, 1) - p(0, 0) =
p(1, 0) - p(0, 0)$. -/
theorem erratum_lemma_2_7_partial_conv_insufficient :
    let p := example_2_3_partialMetric (1 : ℂ)
    let x0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
    let x1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num, by norm_num⟩
    IsCStarPartialMetric p ∧
      PartialConvergesTo p (fun _ ↦ x0) x0 ∧
      PartialConvergesTo p (fun _ ↦ x0) x1 ∧
      ¬ Tendsto (fun _ : ℕ ↦ p x0 x0 - p x0 x0) atTop (𝓝 (p x0 x1 - p x0 x0)) ∧
      ¬ Tendsto (fun _ : ℕ ↦ p x0 x0 - p x0 x0) atTop (𝓝 (p x1 x0 - p x0 x0)) := by
  intro p x0 x1
  have h10 : p x1 x0 - p x0 x0 = (1 : ℂ) := by
    simp [p, maxOneAddMulStar_apply, x0, x1]
  have h01 : p x0 x1 - p x0 x0 = (1 : ℂ) := by
    simp [p, maxOneAddMulStar_apply, x0, x1]
  have h01_self : p x0 x1 - p x1 x1 = (0 : ℂ) := by
    simp [p, maxOneAddMulStar_apply, x0, x1]
  refine ⟨isCStarPartialMetric_example_2_3 one_ne_zero, by simp [partialConvergesTo_iff],
    by simp [partialConvergesTo_iff, h01_self], ?_, ?_⟩
  · intro ht
    have h0 : (0 : ℂ) = p x0 x1 - p x0 x0 :=
      tendsto_nhds_unique (by simp) ht
    rw [h01] at h0
    exact zero_ne_one h0
  · intro ht
    have h0 : (0 : ℂ) = p x1 x0 - p x0 x0 :=
      tendsto_nhds_unique (by simp) ht
    rw [h10] at h0
    exact zero_ne_one h0

end Preliminaries

/-! ### 3. Section 3 Core Definitions: $\varphi$-Fixed Points and Class $\mathcal{F}$ -/

section CoreDefs

/-- **Definition 3.1** (`main.tex`, line 172): the set $F_T = \{x \in X \mid T x = x\}$ of fixed
points of an operator $T : X \to X$. -/
def fixedPointSet {X : Type*} (T : X → X) : Set X :=
  {x : X | T x = x}

lemma fixedPointSet_def {X : Type*} (T : X → X) :
    fixedPointSet T = {x : X | T x = x} := by
  rfl

@[simp, grind =]
lemma mem_fixedPointSet_iff {X : Type*} {T : X → X} {x : X} :
    x ∈ fixedPointSet T ↔ T x = x := Iff.rfl

/-- **Definition 3.1** (`main.tex`, line 174): the set $Z_\varphi = \{x \in X \mid \varphi(x) = 0\}$
of zeros of $\varphi : X \to A$. -/
def zeroSet {X A : Type*} [Zero A] (φ : X → A) : Set X :=
  {x : X | φ x = 0}

lemma zeroSet_def {X A : Type*} [Zero A] (φ : X → A) :
    zeroSet φ = {x : X | φ x = 0} := by
  rfl

@[simp, grind =]
lemma mem_zeroSet_iff {X A : Type*} [Zero A] {φ : X → A} {x : X} :
    x ∈ zeroSet φ ↔ φ x = 0 := Iff.rfl

/-- **Definition 3.1** (`main.tex`, line 176): $z \in X$ is a *$\varphi$-fixed point* of $T$ if
$z \in F_T \cap Z_\varphi$, i.e., $T z = z$ and $\varphi(z) = 0$. -/
def IsPhiFixedPoint {X A : Type*} [Zero A] (T : X → X) (φ : X → A) (z : X) : Prop :=
  z ∈ fixedPointSet T ∩ zeroSet φ

lemma isPhiFixedPoint_def {X A : Type*} [Zero A] (T : X → X) (φ : X → A) (z : X) :
    IsPhiFixedPoint T φ z = (z ∈ fixedPointSet T ∩ zeroSet φ) := by
  rfl

@[simp, grind =]
lemma isPhiFixedPoint_iff {X A : Type*} [Zero A] {T : X → X} {φ : X → A} {z : X} :
    IsPhiFixedPoint T φ z ↔ T z = z ∧ φ z = 0 := Iff.rfl

/-- **Definition 3.2** (`main.tex`, lines 178–184): $T : X \to X$ is a *$\varphi$-Picard operator*
with respect to a C⋆-algebra valued metric $d$ if there exists $z \in X$ such that
$F_T \cap Z_\varphi = \{z\}$ and $T^n x \to z$ with respect to $d$ for every $x \in X$. -/
def IsPhiPicard {X A : Type*} [CStarAlgebra A] (d : X → X → A) (φ : X → A) (T : X → X) : Prop :=
  ∃ z : X, fixedPointSet T ∩ zeroSet φ = {z} ∧
    ∀ x : X, ConvergesTo d (fun n ↦ T^[n] x) z

lemma isPhiPicard_def {X A : Type*} [CStarAlgebra A] (d : X → X → A) (φ : X → A) (T : X → X) :
    IsPhiPicard d φ T =
      (∃ z : X, fixedPointSet T ∩ zeroSet φ = {z} ∧
        ∀ x : X, ConvergesTo d (fun n ↦ T^[n] x) z) := by
  rfl

@[simp, grind =]
lemma isPhiPicard_iff {X A : Type*} [CStarAlgebra A] {d : X → X → A} {φ : X → A} {T : X → X} :
    IsPhiPicard d φ T ↔
      ∃ z : X, fixedPointSet T ∩ zeroSet φ = {z} ∧
        ∀ x : X, ConvergesTo d (fun n ↦ T^[n] x) z := Iff.rfl

/-- **Definition 3.3** (`main.tex`, lines 185–190): $T : X \to X$ is a *weakly $\varphi$-Picard
operator* with respect to $d$ if $F_T \cap Z_\varphi \ne \emptyset$ and for every $x \in X$ the
orbit $(T^n x)$ converges with respect to $d$ to a $\varphi$-fixed point of $T$. -/
def IsWeaklyPhiPicard {X A : Type*} [CStarAlgebra A] (d : X → X → A) (φ : X → A)
    (T : X → X) : Prop :=
  (fixedPointSet T ∩ zeroSet φ).Nonempty ∧
    ∀ x : X, ∃ z : X, IsPhiFixedPoint T φ z ∧ ConvergesTo d (fun n ↦ T^[n] x) z

lemma isWeaklyPhiPicard_def {X A : Type*} [CStarAlgebra A] (d : X → X → A) (φ : X → A)
    (T : X → X) :
    IsWeaklyPhiPicard d φ T =
      ((fixedPointSet T ∩ zeroSet φ).Nonempty ∧
        ∀ x : X, ∃ z : X, IsPhiFixedPoint T φ z ∧ ConvergesTo d (fun n ↦ T^[n] x) z) := by
  rfl

@[simp, grind =]
lemma isWeaklyPhiPicard_iff {X A : Type*} [CStarAlgebra A] {d : X → X → A} {φ : X → A}
    {T : X → X} :
    IsWeaklyPhiPicard d φ T ↔
      (fixedPointSet T ∩ zeroSet φ).Nonempty ∧
        ∀ x : X, ∃ z : X, IsPhiFixedPoint T φ z ∧ ConvergesTo d (fun n ↦ T^[n] x) z := Iff.rfl

/-- Every $\varphi$-Picard operator is a weakly $\varphi$-Picard operator. -/
theorem IsPhiPicard.isWeaklyPhiPicard {X A : Type*} [CStarAlgebra A] {d : X → X → A} {φ : X → A}
    {T : X → X} (h : IsPhiPicard d φ T) : IsWeaklyPhiPicard d φ T := by
  obtain ⟨z, hz, hconv⟩ := isPhiPicard_iff.mp h
  have hmem : z ∈ fixedPointSet T ∩ zeroSet φ := by simp [hz]
  exact isWeaklyPhiPicard_iff.mpr ⟨⟨z, hmem⟩, fun x ↦ ⟨z, hmem, hconv x⟩⟩

/-- **Definition 3.4** (`main.tex`, lines 191–197): a function $F : A \times A \times A \to A$
belongs to the control class $\mathcal{F}$ on the positive cone $A_+$ if:
- `(F0)` $F$ maps $A_+^3$ into $A_+$: $0 \le x, y, z \implies 0 \le F(x, y, z)$;
- `(F1)` $x \le F(x, y, z)$ and $y \le F(x, y, z)$ for all $x, y, z \in A_+$ (the cone formulation
  of $\max\{x, y\} \preceq F(x, y, z)$, valid in every possibly noncommutative C⋆-algebra without
  requiring $A_+$ to be a lattice);
- `(F2)` $F(0, 0, 0) = 0$;
- `(F3)` $F$ is continuous on $A_+^3$ (`ContinuousOn` on $\{p \mid 0 \le p.1 \land 0 \le p.2.1
  \land 0 \le p.2.2\}$). -/
def IsControlFunction {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (F : A → A → A → A) : Prop :=
  (∀ ⦃x y z : A⦄, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ F x y z) ∧
    (∀ ⦃x y z : A⦄, 0 ≤ x → 0 ≤ y → 0 ≤ z → x ≤ F x y z ∧ y ≤ F x y z) ∧
    F 0 0 0 = 0 ∧
    ContinuousOn (fun p : A × A × A ↦ F p.1 p.2.1 p.2.2)
      {p : A × A × A | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2}

lemma isControlFunction_def {A : Type*} [CStarAlgebra A] [PartialOrder A]
    (F : A → A → A → A) :
    IsControlFunction F =
      ((∀ ⦃x y z : A⦄, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ F x y z) ∧
        (∀ ⦃x y z : A⦄, 0 ≤ x → 0 ≤ y → 0 ≤ z → x ≤ F x y z ∧ y ≤ F x y z) ∧
        F 0 0 0 = 0 ∧
        ContinuousOn (fun p : A × A × A ↦ F p.1 p.2.1 p.2.2)
          {p : A × A × A | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2}) := by
  rfl

@[simp, grind =]
lemma isControlFunction_iff {A : Type*} [CStarAlgebra A] [PartialOrder A]
    {F : A → A → A → A} :
    IsControlFunction F ↔
      (∀ ⦃x y z : A⦄, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ F x y z) ∧
        (∀ ⦃x y z : A⦄, 0 ≤ x → 0 ≤ y → 0 ≤ z → x ≤ F x y z ∧ y ≤ F x y z) ∧
        F 0 0 0 = 0 ∧
        ContinuousOn (fun p : A × A × A ↦ F p.1 p.2.1 p.2.2)
          {p : A × A × A | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2} := Iff.rfl

lemma IsControlFunction.nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A] {F : A → A → A → A}
    (hF : IsControlFunction F) {x y z : A} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ F x y z :=
  (isControlFunction_iff.mp hF).1 hx hy hz

lemma IsControlFunction.le_first {A : Type*} [CStarAlgebra A] [PartialOrder A] {F : A → A → A → A}
    (hF : IsControlFunction F) {x y z : A} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x ≤ F x y z :=
  ((isControlFunction_iff.mp hF).2.1 hx hy hz).1

lemma IsControlFunction.le_second {A : Type*} [CStarAlgebra A] [PartialOrder A] {F : A → A → A → A}
    (hF : IsControlFunction F) {x y z : A} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    y ≤ F x y z :=
  ((isControlFunction_iff.mp hF).2.1 hx hy hz).2

lemma IsControlFunction.zero {A : Type*} [CStarAlgebra A] [PartialOrder A] {F : A → A → A → A}
    (hF : IsControlFunction F) : F 0 0 0 = 0 :=
  (isControlFunction_iff.mp hF).2.2.1

lemma IsControlFunction.continuousOn {A : Type*} [CStarAlgebra A] [PartialOrder A]
    {F : A → A → A → A} (hF : IsControlFunction F) :
    ContinuousOn (fun p : A × A × A ↦ F p.1 p.2.1 p.2.2)
      {p : A × A × A | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2} :=
  (isControlFunction_iff.mp hF).2.2.2

/-- **Example 3.5** (`main.tex`, lines 198–201) and Section 4 (`main.tex`, line 759): the additive
control function $F(x, y, z) = x + y + z$ on any C⋆-algebra $A$. -/
def sumControl {A : Type*} [Add A] (x y z : A) : A :=
  x + y + z

lemma sumControl_def {A : Type*} [Add A] :
    sumControl = fun x y z : A ↦ x + y + z := by
  rfl

@[simp, grind =]
lemma sumControl_apply {A : Type*} [Add A] (x y z : A) :
    sumControl x y z = x + y + z := by
  rfl

/-- **Example 3.5** (`main.tex`, lines 198–201): $F(x, y, z) = x + y + z$ belongs to $\mathcal{F}$
for every unital C⋆-algebra $A$ (including $A = \mathbb{C} \times \mathbb{C}$, whose positive cone
is $\mathbb{R}_+^2$). -/
theorem isControlFunction_sumControl {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : IsControlFunction (sumControl : A → A → A → A) := by
  rw [isControlFunction_iff]
  refine ⟨fun x y z hx hy hz ↦ ?_, fun x y z hx hy hz ↦ ⟨?_, ?_⟩, by simp, ?_⟩
  · simp only [sumControl_apply]
    exact add_nonneg (add_nonneg hx hy) hz
  · simp only [sumControl_apply, add_assoc]
    exact le_add_of_nonneg_right (add_nonneg hy hz)
  · simp only [sumControl_apply]
    calc
      y ≤ x + y := le_add_of_nonneg_left hx
      _ ≤ x + y + z := le_add_of_nonneg_right hz
  · simp only [sumControl_apply]
    refine Continuous.continuousOn ?_
    fun_prop

/-- **Example 3.5 specialization** (`main.tex`, lines 198–201): $F(x, y, z) = x + y + z$ belongs to
$\mathcal{F}$ on $\mathbb{C} \times \mathbb{C}$. -/
theorem isControlFunction_sumControl_prod_complex :
    IsControlFunction (sumControl : (ℂ × ℂ) → (ℂ × ℂ) → (ℂ × ℂ) → (ℂ × ℂ)) :=
  isControlFunction_sumControl

/-- Sequential continuity of an operator $T : X \to X$ with respect to a C⋆-algebra valued metric
$d$: whenever $u_n \to x$ with respect to $d$, $T(u_n) \to T x$ with respect to $d$. -/
def IsMetricContinuous {X A : Type*} [CStarAlgebra A] (d : X → X → A) (T : X → X) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, ConvergesTo d u x → ConvergesTo d (fun n ↦ T (u n)) (T x)

lemma isMetricContinuous_def {X A : Type*} [CStarAlgebra A] (d : X → X → A) (T : X → X) :
    IsMetricContinuous d T =
      (∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, ConvergesTo d u x → ConvergesTo d (fun n ↦ T (u n)) (T x)) := by
  rfl

@[simp, grind =]
lemma isMetricContinuous_iff {X A : Type*} [CStarAlgebra A] {d : X → X → A} {T : X → X} :
    IsMetricContinuous d T ↔
      ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, ConvergesTo d u x → ConvergesTo d (fun n ↦ T (u n)) (T x) := Iff.rfl

/-- Sequential lower semicontinuity of $\varphi : X \to A$ with respect to a C⋆-algebra valued
metric $d$ (matching the order-sublevel characterization used in Jleli–Samet–Vetro and Section 3:
every sublevel set $\{x \in X \mid \varphi(x) \le a\}$ is sequentially closed with respect to $d$,
so if $u_n \to z$ with respect to $d$ and $\varphi(u_n) \to l$ in norm, then $\varphi(z) \le l$). -/
def IsSeqLowerSemicontinuous {X A : Type*} [CStarAlgebra A] [PartialOrder A]
    (d : X → X → A) (φ : X → A) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃z : X⦄ ⦃l : A⦄,
    ConvergesTo d u z → Tendsto (fun n ↦ φ (u n)) atTop (𝓝 l) → φ z ≤ l

lemma isSeqLowerSemicontinuous_def {X A : Type*} [CStarAlgebra A] [PartialOrder A]
    (d : X → X → A) (φ : X → A) :
    IsSeqLowerSemicontinuous d φ =
      (∀ ⦃u : ℕ → X⦄ ⦃z : X⦄ ⦃l : A⦄,
        ConvergesTo d u z → Tendsto (fun n ↦ φ (u n)) atTop (𝓝 l) → φ z ≤ l) := by
  rfl

@[simp, grind =]
lemma isSeqLowerSemicontinuous_iff {X A : Type*} [CStarAlgebra A] [PartialOrder A]
    {d : X → X → A} {φ : X → A} :
    IsSeqLowerSemicontinuous d φ ↔
      ∀ ⦃u : ℕ → X⦄ ⦃z : X⦄ ⦃l : A⦄,
        ConvergesTo d u z → Tendsto (fun n ↦ φ (u n)) atTop (𝓝 l) → φ z ≤ l := Iff.rfl

/-- Constant maps $\varphi(x) = c$ are sequentially lower semicontinuous with respect to any $d$. -/
theorem isSeqLowerSemicontinuous_const {X A : Type*} [CStarAlgebra A] [PartialOrder A]
    (d : X → X → A) (c : A) :
    IsSeqLowerSemicontinuous d (fun _ : X ↦ c) := by
  rw [isSeqLowerSemicontinuous_iff]
  intro u z l _ hl
  have heq : c = l := tendsto_nhds_unique tendsto_const_nhds hl
  exact heq.le

/-- For any C⋆-algebra valued partial metric $p$, the self-distance map $\varphi(x) = p(x, x)$ is
sequentially lower semicontinuous with respect to the symmetrized metric $p^s$ (in fact,
$p^s(u_n, z) \to 0$ and $p(u_n, u_n) \to l$ imply $p(z, z) \le l$, since
$p(z, z) - p(u_n, u_n) = (p(u_n, z) - p(u_n, u_n)) - (p(u_n, z) - p(z, z)) \to 0$). -/
theorem isSeqLowerSemicontinuous_partialSelf {X A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {p : X → X → A} (hp : IsCStarPartialMetric p) :
    IsSeqLowerSemicontinuous (symmMetric p) (fun x ↦ p x x) := by
  rw [isSeqLowerSemicontinuous_iff]
  intro u z l hu hl
  obtain ⟨h1, h2⟩ := hp.convergesTo_symmMetric_iff.mp hu
  have hdiff : Tendsto (fun n ↦ p (u n) (u n) - p z z) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ (p (u n) z - p z z) - (p (u n) z - p (u n) (u n)))
        atTop (𝓝 0) := by
      simpa using h2.sub h1
    exact hsub.congr fun n ↦ by abel
  have hconv : Tendsto (fun n ↦ p (u n) (u n)) atTop (𝓝 (p z z)) := by
    simpa using hdiff.add (tendsto_const_nhds (x := p z z))
  exact (tendsto_nhds_unique hconv hl).le

end CoreDefs

/-! ### 4. Contractive Operator Classes and Shared Orbit Engine -/

section ContractiveClasses

variable {X A : Type*} [CStarAlgebra A] [PartialOrder A]

/-- **Definition 3.6** (`main.tex`, lines 202–211, eq. (1)): $T : X \to X$ is an
*$(F, \varphi)$-contraction* with constant $k$ if
$F(d(Tx, Ty), \varphi(Tx), \varphi(Ty)) \le k \cdot F(d(x, y), \varphi(x), \varphi(y))$ for all
$x, y \in X$. -/
def IsFPhiContraction (d : X → X → A) (φ : X → A) (F : A → A → A → A) (k : ℝ)
    (T : X → X) : Prop :=
  ∀ x y : X, F (d (T x) (T y)) (φ (T x)) (φ (T y)) ≤ k • F (d x y) (φ x) (φ y)

lemma isFPhiContraction_def (d : X → X → A) (φ : X → A) (F : A → A → A → A) (k : ℝ)
    (T : X → X) :
    IsFPhiContraction d φ F k T =
      (∀ x y : X, F (d (T x) (T y)) (φ (T x)) (φ (T y)) ≤ k • F (d x y) (φ x) (φ y)) := by
  rfl

@[simp, grind =]
lemma isFPhiContraction_iff {d : X → X → A} {φ : X → A} {F : A → A → A → A} {k : ℝ}
    {T : X → X} :
    IsFPhiContraction d φ F k T ↔
      ∀ x y : X, F (d (T x) (T y)) (φ (T x)) (φ (T y)) ≤ k • F (d x y) (φ x) (φ y) := Iff.rfl

/-- **Definition 3.10** (`main.tex`, lines 310–316): $T : X \to X$ is a *graphic
$(F, \varphi)$-contraction* with constant $k$ if
$F(d(T^2 x, T x), \varphi(T^2 x), \varphi(T x)) \le k \cdot F(d(T x, x), \varphi(T x),
\varphi(x))$ for all $x \in X$. -/
def IsGraphicFPhiContraction (d : X → X → A) (φ : X → A) (F : A → A → A → A) (k : ℝ)
    (T : X → X) : Prop :=
  ∀ x : X, F (d (T (T x)) (T x)) (φ (T (T x))) (φ (T x)) ≤ k • F (d (T x) x) (φ (T x)) (φ x)

lemma isGraphicFPhiContraction_def (d : X → X → A) (φ : X → A) (F : A → A → A → A) (k : ℝ)
    (T : X → X) :
    IsGraphicFPhiContraction d φ F k T =
      (∀ x : X,
        F (d (T (T x)) (T x)) (φ (T (T x))) (φ (T x)) ≤ k • F (d (T x) x) (φ (T x)) (φ x)) := by
  rfl

@[simp, grind =]
lemma isGraphicFPhiContraction_iff {d : X → X → A} {φ : X → A} {F : A → A → A → A} {k : ℝ}
    {T : X → X} :
    IsGraphicFPhiContraction d φ F k T ↔
      ∀ x : X,
        F (d (T (T x)) (T x)) (φ (T (T x))) (φ (T x)) ≤ k • F (d (T x) x) (φ (T x)) (φ x) :=
  Iff.rfl

/-- **Definition 3.12** (`main.tex`, lines 398–407, eq. (15)): $T : X \to X$ is an
*$(F, \varphi)$-weak contraction* with parameters $(k, \alpha)$ if
$F(d(Tx, Ty), \varphi(Tx), \varphi(Ty)) \le k \cdot F(d(x, y), \varphi(x), \varphi(y)) +
\alpha \cdot (F(d(y, Tx), \varphi(y), \varphi(Tx)) - F(0, \varphi(y), \varphi(Tx)))$ for all
$x, y \in X$. -/
def IsFPhiWeakContraction (d : X → X → A) (φ : X → A) (F : A → A → A → A) (k α : ℝ)
    (T : X → X) : Prop :=
  ∀ x y : X,
    F (d (T x) (T y)) (φ (T x)) (φ (T y)) ≤
      k • F (d x y) (φ x) (φ y) +
        α • (F (d y (T x)) (φ y) (φ (T x)) - F 0 (φ y) (φ (T x)))

lemma isFPhiWeakContraction_def (d : X → X → A) (φ : X → A) (F : A → A → A → A) (k α : ℝ)
    (T : X → X) :
    IsFPhiWeakContraction d φ F k α T =
      (∀ x y : X,
        F (d (T x) (T y)) (φ (T x)) (φ (T y)) ≤
          k • F (d x y) (φ x) (φ y) +
            α • (F (d y (T x)) (φ y) (φ (T x)) - F 0 (φ y) (φ (T x)))) := by
  rfl

@[simp, grind =]
lemma isFPhiWeakContraction_iff {d : X → X → A} {φ : X → A} {F : A → A → A → A} {k α : ℝ}
    {T : X → X} :
    IsFPhiWeakContraction d φ F k α T ↔
      ∀ x y : X,
        F (d (T x) (T y)) (φ (T x)) (φ (T y)) ≤
          k • F (d x y) (φ x) (φ y) +
            α • (F (d y (T x)) (φ y) (φ (T x)) - F 0 (φ y) (φ (T x))) := Iff.rfl

/-- **Theorem 3.15 condition (21)** (`main.tex`, lines 527–530): Kannan-type $(F, \varphi)$
contractive condition
$F(d(Tx, Ty), \varphi(Tx), \varphi(Ty)) \le k [F(d(Tx, x), \varphi(Tx), \varphi(x)) +
F(d(Ty, y), \varphi(Ty), \varphi(y))]$. -/
def IsKannanFPhiContraction (d : X → X → A) (φ : X → A) (F : A → A → A → A) (k : ℝ)
    (T : X → X) : Prop :=
  ∀ x y : X,
    F (d (T x) (T y)) (φ (T x)) (φ (T y)) ≤
      k • (F (d (T x) x) (φ (T x)) (φ x) + F (d (T y) y) (φ (T y)) (φ y))

lemma isKannanFPhiContraction_def (d : X → X → A) (φ : X → A) (F : A → A → A → A) (k : ℝ)
    (T : X → X) :
    IsKannanFPhiContraction d φ F k T =
      (∀ x y : X,
        F (d (T x) (T y)) (φ (T x)) (φ (T y)) ≤
          k • (F (d (T x) x) (φ (T x)) (φ x) + F (d (T y) y) (φ (T y)) (φ y))) := by
  rfl

@[simp, grind =]
lemma isKannanFPhiContraction_iff {d : X → X → A} {φ : X → A} {F : A → A → A → A} {k : ℝ}
    {T : X → X} :
    IsKannanFPhiContraction d φ F k T ↔
      ∀ x y : X,
        F (d (T x) (T y)) (φ (T x)) (φ (T y)) ≤
          k • (F (d (T x) x) (φ (T x)) (φ x) + F (d (T y) y) (φ (T y)) (φ y)) := Iff.rfl

/-- **Theorem 3.17 condition (26)** (`main.tex`, lines 601–605): Reich-type $(F, \varphi)$
contractive condition
$F(d(Tx, Ty), \varphi(Tx), \varphi(Ty)) \le \alpha F(d(x, y), \varphi(x), \varphi(y)) +
\beta F(d(x, Tx), \varphi(x), \varphi(Tx)) + \gamma F(d(y, Ty), \varphi(y), \varphi(Ty))$. -/
def IsReichFPhiContraction (d : X → X → A) (φ : X → A) (F : A → A → A → A) (α β γ : ℝ)
    (T : X → X) : Prop :=
  ∀ x y : X,
    F (d (T x) (T y)) (φ (T x)) (φ (T y)) ≤
      α • F (d x y) (φ x) (φ y) +
        β • F (d x (T x)) (φ x) (φ (T x)) +
        γ • F (d y (T y)) (φ y) (φ (T y))

lemma isReichFPhiContraction_def (d : X → X → A) (φ : X → A) (F : A → A → A → A) (α β γ : ℝ)
    (T : X → X) :
    IsReichFPhiContraction d φ F α β γ T =
      (∀ x y : X,
        F (d (T x) (T y)) (φ (T x)) (φ (T y)) ≤
          α • F (d x y) (φ x) (φ y) +
            β • F (d x (T x)) (φ x) (φ (T x)) +
            γ • F (d y (T y)) (φ y) (φ (T y))) := by
  rfl

@[simp, grind =]
lemma isReichFPhiContraction_iff {d : X → X → A} {φ : X → A} {F : A → A → A → A} {α β γ : ℝ}
    {T : X → X} :
    IsReichFPhiContraction d φ F α β γ T ↔
      ∀ x y : X,
        F (d (T x) (T y)) (φ (T x)) (φ (T y)) ≤
          α • F (d x y) (φ x) (φ y) +
            β • F (d x (T x)) (φ x) (φ (T x)) +
            γ • F (d y (T y)) (φ y) (φ (T y)) := Iff.rfl

/-- **Theorem 3.19 condition (33)** (`main.tex`, lines 680–683): Chatterjea-type $(F, \varphi)$
contractive condition
$F(d(Tx, Ty), \varphi(Tx), \varphi(Ty)) \le k [F(d(x, Ty), \varphi(x), \varphi(Ty)) -
F(0, \varphi(x), \varphi(Ty)) + F(d(y, Tx), \varphi(y), \varphi(Tx))]$. -/
def IsChatterjeaFPhiContraction (d : X → X → A) (φ : X → A) (F : A → A → A → A) (k : ℝ)
    (T : X → X) : Prop :=
  ∀ x y : X,
    F (d (T x) (T y)) (φ (T x)) (φ (T y)) ≤
      k • (F (d x (T y)) (φ x) (φ (T y)) - F 0 (φ x) (φ (T y)) +
        F (d y (T x)) (φ y) (φ (T x)))

lemma isChatterjeaFPhiContraction_def (d : X → X → A) (φ : X → A) (F : A → A → A → A) (k : ℝ)
    (T : X → X) :
    IsChatterjeaFPhiContraction d φ F k T =
      (∀ x y : X,
        F (d (T x) (T y)) (φ (T x)) (φ (T y)) ≤
          k • (F (d x (T y)) (φ x) (φ (T y)) - F 0 (φ x) (φ (T y)) +
            F (d y (T x)) (φ y) (φ (T x)))) := by
  rfl

@[simp, grind =]
lemma isChatterjeaFPhiContraction_iff {d : X → X → A} {φ : X → A} {F : A → A → A → A} {k : ℝ}
    {T : X → X} :
    IsChatterjeaFPhiContraction d φ F k T ↔
      ∀ x y : X,
        F (d (T x) (T y)) (φ (T x)) (φ (T y)) ≤
          k • (F (d x (T y)) (φ x) (φ (T y)) - F 0 (φ x) (φ (T y)) +
            F (d y (T x)) (φ y) (φ (T x))) := Iff.rfl

end ContractiveClasses

section SharedOrbitEngine

variable {X A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- If $F \in \mathcal{F}$, $\varphi : X \to A_+$, and $F(0, \varphi(u), \varphi(u)) \le r \cdot
F(0, \varphi(u), \varphi(u))$ with $r < 1$, then $\varphi(u) = 0$. Used to establish
$F_T \subseteq Z_\varphi$ in all six theorems of Section 3. -/
theorem phi_eq_zero_of_self_le_smul {φ : X → A} {F : A → A → A → A} {u : X} {r : ℝ}
    (hφ : ∀ x, 0 ≤ φ x) (hF : IsControlFunction F) (hr : r < 1)
    (hle : F 0 (φ u) (φ u) ≤ r • F 0 (φ u) (φ u)) :
    φ u = 0 := by
  have hF0 : F 0 (φ u) (φ u) = 0 :=
    eq_zero_of_nonneg_of_le_smul (hF.nonneg le_rfl (hφ u) (hφ u)) hr hle
  have hle_phi : φ u ≤ F 0 (φ u) (φ u) := hF.le_second le_rfl (hφ u) (hφ u)
  exact le_antisymm (hle_phi.trans_eq hF0) (hφ u)

/-- Shared Picard-orbit convergence and $\varphi$-vanishing lemma: if $(X, A, d)$ is complete,
$\varphi : X \to A_+$ is sequentially lower semicontinuous with respect to $d$, and the orbit
$(T^n x)$ satisfies both $d(T^{n+1} x, T^n x) \le q^n b$ and $\varphi(T^{n+1} x) \le q^n b$ for
all $n \in \mathbb{N}$ with $b \ge 0$ and $q \in [0, 1)$, then there exists $z \in X$ such that
$T^n x \to z$, $\varphi(T^{n+1} x) \to 0$, $\varphi(z) = 0$, and
$d(T^n x, z) \le \frac{q^n}{1 - q} b$ for all $n \in \mathbb{N}$. -/
theorem exists_orbit_limit_and_zero_of_step {d : X → X → A} {φ : X → A} {T : X → X}
    (hd : IsCStarMetric d) (hcomp : IsComplete d) (hφ : ∀ y, 0 ≤ φ y)
    (hlsc : IsSeqLowerSemicontinuous d φ) {x : X} {b : A} {q : ℝ}
    (hb : 0 ≤ b) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hdist_step : ∀ n : ℕ, d (T^[n + 1] x) (T^[n] x) ≤ (q ^ n) • b)
    (hphi_step : ∀ n : ℕ, φ (T^[n + 1] x) ≤ (q ^ n) • b) :
    ∃ z : X, ConvergesTo d (fun n ↦ T^[n] x) z ∧
      Tendsto (fun n ↦ φ (T^[n + 1] x)) atTop (𝓝 0) ∧
      φ z = 0 ∧
      ∀ n : ℕ, d (T^[n] x) z ≤ (q ^ n / (1 - q)) • b := by
  have hcauchy : IsCauchySeq d (fun n ↦ T^[n] x) :=
    hd.isCauchySeq_of_geometric_le hb hq0 hq1 hdist_step
  obtain ⟨z, hz⟩ := isComplete_iff.mp hcomp (fun n ↦ T^[n] x) hcauchy
  have hphi_tendsto : Tendsto (fun n ↦ φ (T^[n + 1] x)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun n : ℕ ↦ (q ^ n) * ‖b‖) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖b‖
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
    calc
      ‖φ (T^[n + 1] x)‖ ≤ ‖(q ^ n) • b‖ :=
        norm_le_norm_of_nonneg_of_le (hφ _) (hphi_step n)
      _ = (q ^ n) * ‖b‖ := by rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hq0 n)]
  have hz_shift : ConvergesTo d (fun n ↦ T^[n + 1] x) z :=
    (convergesTo_add_iff (u := fun n ↦ T^[n] x) 1).mpr hz
  have hphi_z_le : φ z ≤ 0 := (isSeqLowerSemicontinuous_iff.mp hlsc) hz_shift hphi_tendsto
  have hphi_z : φ z = 0 := le_antisymm hphi_z_le (hφ z)
  have herr : ∀ n : ℕ, d (T^[n] x) z ≤ (q ^ n / (1 - q)) • b :=
    hd.dist_limit_le_geometric hq0 hq1 hdist_step hz
  exact ⟨z, hz, hphi_tendsto, hphi_z, herr⟩

/-- Continuity convergence helper for $F \in \mathcal{F}$: if $a_n, b_n, c_n \ge 0$ converge to
$a, b, c$ respectively, then $F(a_n, b_n, c_n) \to F(a, b, c)$. -/
theorem IsControlFunction.tendsto_apply {F : A → A → A → A} (hF : IsControlFunction F)
    {a b c : ℕ → A} {la lb lc : A}
    (ha0 : ∀ n, 0 ≤ a n) (hb0 : ∀ n, 0 ≤ b n) (hc0 : ∀ n, 0 ≤ c n)
    (ha : Tendsto a atTop (𝓝 la)) (hb : Tendsto b atTop (𝓝 lb)) (hc : Tendsto c atTop (𝓝 lc)) :
    Tendsto (fun n ↦ F (a n) (b n) (c n)) atTop (𝓝 (F la lb lc)) := by
  have hla0 : 0 ≤ la := le_of_tendsto_of_tendsto tendsto_const_nhds ha
    (Filter.Eventually.of_forall ha0)
  have hlb0 : 0 ≤ lb := le_of_tendsto_of_tendsto tendsto_const_nhds hb
    (Filter.Eventually.of_forall hb0)
  have hlc0 : 0 ≤ lc := le_of_tendsto_of_tendsto tendsto_const_nhds hc
    (Filter.Eventually.of_forall hc0)
  let S : Set (A × A × A) := {p : A × A × A | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2}
  have hcont : ContinuousWithinAt (fun p : A × A × A ↦ F p.1 p.2.1 p.2.2) S (la, lb, lc) :=
    hF.continuousOn (la, lb, lc) ⟨hla0, hlb0, hlc0⟩
  have hprod : Tendsto (fun n ↦ (a n, b n, c n)) atTop (𝓝[S] (la, lb, lc)) :=
    tendsto_inf.mpr ⟨ha.prodMk_nhds (hb.prodMk_nhds hc),
      tendsto_principal.mpr (Filter.Eventually.of_forall fun n ↦ ⟨ha0 n, hb0 n, hc0 n⟩)⟩
  exact hcont.tendsto.comp hprod

end SharedOrbitEngine

end Papers.arxiv_2204_08934
