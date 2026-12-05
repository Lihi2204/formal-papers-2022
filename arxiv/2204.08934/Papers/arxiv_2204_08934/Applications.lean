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

public import Papers.arxiv_2204_08934.Defs
public import Papers.arxiv_2204_08934.KannanReichChatterjea
public import Mathlib.Analysis.Matrix.Order

import Papers.arxiv_2204_08934.Contractions
import Mathlib.Tactic

/-!
# Applications to C⋆-Algebra Valued Partial Metric Spaces (`arXiv:2204.08934`, §4)

This module formalizes Section 4 (`main.tex`, lines 752–802) of Hafida Massit and Mohamed Rossafi,
*$\varphi$-fixed point theorems in $C^{\ast}$-algebra valued partial metric spaces*
(`arXiv:2204.08934`), under standard Lean axioms. Corollaries 4.1–4.5 are deduced directly from
Theorems 3.7, 3.11, 3.13, 3.15, and 3.17 via the Section 4 reduction
$d = p^s$, $\varphi(x) = p(x, x)$, and $F(a, b, c) = a + b + c$; Corollary 4.6 is proved both
unconditionally as stated via partial-metric triangle cancellation and in its sharpened
Theorem 3.19 form.

## Main declarations

- **Symmetrized partial-metric reduction** (`main.tex`, lines 755–760):
  - `sumControl_symmMetric_self`: the algebraic identity
    $F(p^s(x, y), p(x, x), p(y, y)) = 2\, p(x, y)$ for $F(a, b, c) = a + b + c$.
- **Corollaries 4.1–4.6** (`main.tex`, lines 761–802):
  - `corollary_4_1`: Banach contraction theorem on a complete C⋆-algebra valued partial metric
    space (`main.tex`, lines 762–767), deduced from `theorem_3_7`.
  - `erratum_corollary_4_2_not_unique`, `erratum_corollary_4_2_no_fixedPoint_without_continuity`,
    `refutation_corollary_4_2`, `refutation_corollary_4_2_continuous`, and
    `corollary_4_2_repaired`: counterexamples, literal refutations (both without continuity and
    for uniqueness under $p^s$-continuity), and repaired existence theorem for Corollary 4.2
    (`main.tex`, lines 769–774), deduced from `theorem_3_11`.
  - `corollary_4_3_exists`, `erratum_corollary_4_3_not_unique`, `refutation_corollary_4_3`, and
    `corollary_4_3_repaired_unique`: unconditional existence (deduced from `theorem_3_13`), sharp
    uniqueness counterexample and literal refutation at $k + \alpha \ge 1$, and uniqueness theorem
    under $k + \alpha < 1$ (deduced from `isPhiPicard_of_isFPhiWeakContraction_of_add_lt_one`) for
    Corollary 4.3 (`main.tex`, lines 776–781).
  - `corollary_4_4`: Kannan's fixed point theorem on complete C⋆-algebra valued partial metric
    spaces (`main.tex`, lines 783–788), deduced from `theorem_3_15`.
  - `corollary_4_5`: Reich's fixed point theorem on complete C⋆-algebra valued partial metric
    spaces (`main.tex`, lines 790–795), deduced from `theorem_3_17`.
  - `corollary_4_6` and `corollary_4_6_of_theorem_3_19`: Chatterjea's fixed point theorem on
    complete C⋆-algebra valued partial metric spaces (`main.tex`, lines 797–802), proved
    unconditionally via partial-metric triangle cancellation alongside the direct reduction from
    `theorem_3_19_repaired`.
- **Intended-domain noncommutative witnesses**:
  - `matrixMaxPartialMetric`, `isCStarPartialMetric_matrixMaxPartialMetric`,
    `isPartialComplete_matrixMaxPartialMetric`, `noncommutative_matrix_partial_metric_witness`,
    `noncommutative_matrix_metric_and_partial_metric_witness`: non-metric partial metric
    $p(s, t) = \max(s, t)\, M M^\ast$ and symmetrized metric $d = p^s$ on $[0, 1]$ valued in the
    noncommutative C⋆-algebra $M_2(\mathbb{C})$ jointly instantiating all Section 3 and Section 4
    theorems and corollaries.

## Source correspondence

- `main.tex`:
  - Section 4 reduction (lines 752–760), Corollary 4.1 (lines 762–767), Corollary 4.2
    (lines 769–774), Corollary 4.3 (lines 776–781), Corollary 4.4 (lines 783–788),
    Corollary 4.5 (lines 790–795), Corollary 4.6 (lines 797–802).

## Source discrepancies

- Corollary 4.2 (`main.tex`, lines 769–774): omits the $p^s$-continuity assumption of
  Theorem 3.11(c) and claims uniqueness of the fixed point; on $([0, 1], \mathbb{C}, |x - y|)$,
  the discontinuous map $T(0) = 1 / 2$, $T(x) = x / 2$ ($x > 0$) satisfies the graphic
  inequality without any fixed point (`erratum_corollary_4_2_no_fixedPoint_without_continuity`,
  `refutation_corollary_4_2`), while $T = \mathrm{id}$ is $p^s$-continuous and satisfies the
  inequality with distinct fixed points $0$ and $1$ (`erratum_corollary_4_2_not_unique`,
  `refutation_corollary_4_2_continuous`). Existence and orbit convergence hold once
  $p^s$-continuity is restored (`corollary_4_2_repaired`). See `Papers/arxiv_2204_08934/README.md`.
- Corollary 4.3 (`main.tex`, lines 776–781): claims uniqueness for all $k \in (0, 1)$ and
  $\alpha \ge 0$, whereas $T = \mathrm{id}$ satisfies the weak contraction inequality for
  $k = \alpha = 1 / 2$ (and every $k + \alpha \ge 1$) with distinct fixed points $0$ and $1$
  (`erratum_corollary_4_3_not_unique`, `refutation_corollary_4_3`); uniqueness holds once
  $k + \alpha < 1$ (`corollary_4_3_repaired_unique`). See `Papers/arxiv_2204_08934/README.md`.
-/

public section

namespace Papers.arxiv_2204_08934

open CStarValuedMetric Filter Set
open scoped Topology ComplexOrder

/-! ### 1. Symmetrized Partial-Metric Identities and Shared Helpers -/

section PartialMetricReduction

/-- Section 4 reduction identity (`main.tex`, lines 755–760): with $p^s(x, y) = 2 p(x, y) -
p(x, x) - p(y, y)$, $\varphi(x) = p(x, x)$, and $F(a, b, c) = a + b + c$, we have
$F(p^s(x, y), p(x, x), p(y, y)) = 2\, p(x, y)$. -/
lemma sumControl_symmMetric_self {X A : Type*} [CStarAlgebra A] (p : X → X → A) (x y : X) :
    sumControl (symmMetric p x y) (p x x) (p y y) = (2 : ℝ) • p x y := by
  rw [sumControl_apply, symmMetric_apply]
  abel

variable {X A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma partialConvergesTo_of_convergesTo_symmMetric {p : X → X → A}
    (hp : IsCStarPartialMetric p) {u : ℕ → X} {z : X}
    (hconv : ConvergesTo (symmMetric p) u z) :
    PartialConvergesTo p u z :=
  partialConvergesTo_iff.mpr (hp.convergesTo_symmMetric_iff.mp hconv).2

private lemma exists_unique_partial_of_isPhiPicard {p : X → X → A} {T : X → X}
    (hp : IsCStarPartialMetric p)
    (hsub : fixedPointSet T ⊆ zeroSet (fun x ↦ p x x))
    (hpic : IsPhiPicard (symmMetric p) (fun x ↦ p x x) T) :
    ∃ u : X, T u = u ∧ p u u = 0 ∧ (∀ v : X, T v = v → v = u) ∧
      ∀ x : X, ConvergesTo (symmMetric p) (fun n ↦ T^[n] x) u ∧
        PartialConvergesTo p (fun n ↦ T^[n] x) u := by
  obtain ⟨u, hset, hconv⟩ := isPhiPicard_iff.mp hpic
  have hu_mem : u ∈ fixedPointSet T ∩ zeroSet (fun x ↦ p x x) := by simp [hset]
  refine ⟨u, mem_fixedPointSet_iff.mp hu_mem.1,
    (mem_zeroSet_iff (φ := fun x ↦ p x x)).mp hu_mem.2, fun v hv ↦ ?_,
    fun x ↦ ⟨hconv x, partialConvergesTo_of_convergesTo_symmMetric hp (hconv x)⟩⟩
  have hv_mem : v ∈ fixedPointSet T ∩ zeroSet (fun x ↦ p x x) :=
    ⟨mem_fixedPointSet_iff.mpr hv, hsub (mem_fixedPointSet_iff.mpr hv)⟩
  rw [hset] at hv_mem
  exact Set.mem_singleton_iff.mp hv_mem

private lemma exists_weak_partial_of_isWeaklyPhiPicard {p : X → X → A} {T : X → X}
    (hp : IsCStarPartialMetric p)
    (hsub : fixedPointSet T ⊆ zeroSet (fun x ↦ p x x))
    (hweak : IsWeaklyPhiPicard (symmMetric p) (fun x ↦ p x x) T) :
    (∀ u : X, T u = u → p u u = 0) ∧
      (∀ x : X, ∃ u : X, T u = u ∧ p u u = 0 ∧
        ConvergesTo (symmMetric p) (fun n ↦ T^[n] x) u ∧
        PartialConvergesTo p (fun n ↦ T^[n] x) u) ∧
      ∃ u : X, T u = u ∧ p u u = 0 := by
  obtain ⟨⟨u0, hu0⟩, horbit⟩ := isWeaklyPhiPicard_iff.mp hweak
  refine ⟨fun u hu ↦
      (mem_zeroSet_iff (φ := fun x ↦ p x x)).mp (hsub (mem_fixedPointSet_iff.mpr hu)),
    fun x ↦ ?_, u0, mem_fixedPointSet_iff.mp hu0.1,
    (mem_zeroSet_iff (φ := fun x ↦ p x x)).mp hu0.2⟩
  obtain ⟨z, hz_fix, hz_conv⟩ := horbit x
  obtain ⟨hTz, hzz⟩ := isPhiFixedPoint_iff.mp hz_fix
  exact ⟨z, hTz, hzz, hz_conv, partialConvergesTo_of_convergesTo_symmMetric hp hz_conv⟩

private lemma tendsto_partial_of_convergesTo_symmMetric_of_self_zero {p : X → X → A}
    (hp : IsCStarPartialMetric p) {u : ℕ → X} {z : X}
    (hconv : ConvergesTo (symmMetric p) u z) (hself : p z z = 0) (y : X) :
    Tendsto (fun n ↦ p (u n) y) atTop (𝓝 (p z y)) := by
  have h1 := hp.tendsto_sub_self_left_of_convergesTo_symmMetric hconv
    (hp.isCStarMetric_symmMetric.convergesTo_const y)
  have hself_u : Tendsto (fun n ↦ p (u n) (u n)) atTop (𝓝 0) := by
    obtain ⟨hleft, hright⟩ := hp.convergesTo_symmMetric_iff.mp hconv
    have hdiff : Tendsto (fun n ↦ (p (u n) z - p z z) - (p (u n) z - p (u n) (u n)))
        atTop (𝓝 0) := by
      simpa using hright.sub hleft
    have hsub : Tendsto (fun n ↦ p (u n) (u n) - p z z) atTop (𝓝 0) :=
      hdiff.congr fun n ↦ by abel
    simpa [hself] using hsub
  simpa [hself] using h1.add hself_u

private lemma isPartialComplete_Icc_of_symmMetric_norm
    {p : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → A}
    (hp : IsCStarPartialMetric p) {c : ℝ} (hc : 0 < c)
    (hnorm : ∀ x y : Set.Icc (0 : ℝ) 1, ‖symmMetric p x y‖ = |(x : ℝ) - (y : ℝ)| * c) :
    IsPartialComplete p := by
  rw [hp.isPartialComplete_iff_isComplete_symmMetric, isComplete_iff]
  intro u hu
  rw [isCauchySeq_iff] at hu
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε * c / 2) (by positivity)
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hnm := hN n hn m hm
    rw [hnorm] at hnm
    have hprod : 0 < ε * c := mul_pos hε hc
    exact lt_of_mul_lt_mul_right (by linarith : |(u n : ℝ) - (u m : ℝ)| * c < ε * c) hc.le
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨x, ?_⟩
  rw [convergesTo_iff_norm]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx (ε / c) (div_pos hε hc)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [hnorm]
  have hmul := mul_le_mul_of_nonneg_right (hN n hn).le hc.le
  rwa [div_mul_cancel₀ ε hc.ne'] at hmul

private lemma isCStarPartialMetric_complex_abs_Icc :
    IsCStarPartialMetric (fun x y : Set.Icc (0 : ℝ) 1 ↦
      Complex.ofReal |(x : ℝ) - (y : ℝ)|) := by
  have hd : IsCStarMetric (fun x y : Set.Icc (0 : ℝ) 1 ↦
      Complex.ofReal |(x : ℝ) - (y : ℝ)|) := by
    rw [isCStarMetric_iff]
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
    · exact_mod_cast abs_nonneg ((x : ℝ) - (y : ℝ))
    · simp [Complex.ofReal_eq_zero, abs_eq_zero, sub_eq_zero, Subtype.ext_iff]
    · simp [abs_sub_comm]
    · rw [← Complex.ofReal_add, Complex.real_le_real]
      exact abs_sub_le (x : ℝ) (z : ℝ) (y : ℝ)
  exact hd.isCStarPartialMetric

private lemma isPartialComplete_complex_abs_Icc :
    IsPartialComplete (fun x y : Set.Icc (0 : ℝ) 1 ↦
      Complex.ofReal |(x : ℝ) - (y : ℝ)|) := by
  refine isPartialComplete_Icc_of_symmMetric_norm isCStarPartialMetric_complex_abs_Icc
    (c := 2) (by norm_num) fun x y ↦ ?_
  have hsymm : symmMetric (fun a b : Set.Icc (0 : ℝ) 1 ↦ Complex.ofReal |(a : ℝ) - (b : ℝ)|) x y =
      Complex.ofReal (|(x : ℝ) - (y : ℝ)| * 2) := by
    simp only [symmMetric_apply, sub_self, abs_zero, Complex.ofReal_zero, sub_zero,
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_comm]
  rw [hsymm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

end PartialMetricReduction

/-! ### 2. Corollaries 4.1–4.6 (`main.tex`, lines 761–802) -/

section Corollaries

variable {X A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Corollary 4.1** (`main.tex`, lines 762–767): Banach contraction principle on a complete
C⋆-algebra valued partial metric space $(X, A, p)$, deduced from Theorem 3.7 (`theorem_3_7`) with
$d = p^s$, $\varphi(x) = p(x, x)$, and $F(a, b, c) = a + b + c$. If $p(Tx, Ty) \le k\, p(x, y)$
for all $x, y \in X$ with $k \in (0, 1)$, then $T$ has a unique fixed point $u \in X$,
$p(u, u) = 0$, and every Picard orbit $(T^n x)$ converges to $u$ in both $p^s$ and $p$. -/
theorem corollary_4_1 [Nonempty X] {p : X → X → A} {T : X → X} {k : ℝ}
    (hp : IsCStarPartialMetric p) (hcomp : IsPartialComplete p)
    (hk0 : 0 < k) (hk1 : k < 1)
    (hT : ∀ x y : X, p (T x) (T y) ≤ k • p x y) :
    ∃ u : X, T u = u ∧ p u u = 0 ∧ (∀ v : X, T v = v → v = u) ∧
      ∀ x : X, ConvergesTo (symmMetric p) (fun n ↦ T^[n] x) u ∧
        PartialConvergesTo p (fun n ↦ T^[n] x) u := by
  have hcontr : IsFPhiContraction (symmMetric p) (fun x ↦ p x x) sumControl k T := by
    rw [isFPhiContraction_iff]
    intro x y
    rw [sumControl_symmMetric_self, sumControl_symmMetric_self, smul_comm]
    exact smul_le_smul_of_nonneg_left (hT x y) (by norm_num)
  obtain ⟨hsub, _, hpic, _⟩ := theorem_3_7 hp.isCStarMetric_symmMetric
    (hp.isPartialComplete_iff_isComplete_symmMetric.mp hcomp) (fun x ↦ hp.nonneg x x)
    isControlFunction_sumControl (isSeqLowerSemicontinuous_partialSelf hp) hk0 hk1 hcontr
  exact exists_unique_partial_of_isPhiPicard hp hsub hpic

/-- **Erratum witness 1 for Corollary 4.2** (`main.tex`, lines 769–774): the identity map on
$([0, 1], \mathbb{C}, p(x, y) = |x - y|)$ satisfies $p(T^2 x, Tx) \le \frac{1}{2} p(Tx, x)$ for
all $x \in [0, 1]$ (and is continuous), yet has two distinct fixed points $0$ and $1$. Thus
uniqueness in Corollary 4.2 does not hold without additional hypotheses. -/
theorem erratum_corollary_4_2_not_unique :
    let p : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℂ :=
      fun x y ↦ Complex.ofReal |(x : ℝ) - (y : ℝ)|
    let T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := id
    IsCStarPartialMetric p ∧ IsPartialComplete p ∧ IsMetricContinuous (symmMetric p) T ∧
      (∀ x : Set.Icc (0 : ℝ) 1, p (T (T x)) (T x) ≤ (1 / 2 : ℝ) • p (T x) x) ∧
      ∃ u v : Set.Icc (0 : ℝ) 1, T u = u ∧ T v = v ∧ u ≠ v := by
  refine ⟨isCStarPartialMetric_complex_abs_Icc, isPartialComplete_complex_abs_Icc,
    isMetricContinuous_iff.mpr fun _ _ hu ↦ hu, fun _ ↦ by simp,
    ⟨0, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩, rfl, rfl, fun h ↦ ?_⟩
  have h01 : (0 : ℝ) = 1 := congrArg Subtype.val h
  norm_num at h01

/-- **Erratum witness 2 for Corollary 4.2** (`main.tex`, lines 769–774): on
$([0, 1], \mathbb{C}, p(x, y) = |x - y|)$, the discontinuous map $T(0) = \frac{1}{2}$ and
$T(x) = \frac{x}{2}$ for $x > 0$ satisfies $p(T^2 x, Tx) \le \frac{1}{2} p(Tx, x)$ for all
$x \in [0, 1]$, yet has no fixed point. Thus the continuity hypothesis of Theorem 3.11(c) cannot
be omitted in Corollary 4.2. -/
theorem erratum_corollary_4_2_no_fixedPoint_without_continuity :
    let p : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℂ :=
      fun x y ↦ Complex.ofReal |(x : ℝ) - (y : ℝ)|
    let T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun x ↦
      if (x : ℝ) = 0 then ⟨1 / 2, by norm_num, by norm_num⟩
      else ⟨(x : ℝ) / 2, by linarith [x.2.1], by linarith [x.2.2]⟩
    IsCStarPartialMetric p ∧ IsPartialComplete p ∧
      (∀ x : Set.Icc (0 : ℝ) 1, p (T (T x)) (T x) ≤ (1 / 2 : ℝ) • p (T x) x) ∧
      ∀ u : Set.Icc (0 : ℝ) 1, T u ≠ u := by
  classical
  refine ⟨isCStarPartialMetric_complex_abs_Icc, isPartialComplete_complex_abs_Icc, ?_, ?_⟩
  · intro x
    by_cases hx : (x : ℝ) = 0
    · simp only [hx, ↓reduceIte, Complex.real_smul, ← Complex.ofReal_mul, Complex.real_le_real]
      have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
      simp only [hne, ↓reduceIte]; norm_num
    · have hx_pos : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (Ne.symm hx)
      have hx2_ne : (x : ℝ) / 2 ≠ 0 := by linarith
      simp only [hx, hx2_ne, ↓reduceIte, Complex.real_smul, ← Complex.ofReal_mul,
        Complex.real_le_real]
      rw [abs_of_neg (by linarith : (x : ℝ) / 2 / 2 - (x : ℝ) / 2 < 0),
        abs_of_neg (by linarith : (x : ℝ) / 2 - (x : ℝ) < 0)]
      linarith
  · intro u hu
    have hval := congrArg Subtype.val hu
    by_cases h0 : (u : ℝ) = 0
    · simp only [h0, ↓reduceIte] at hval; norm_num at hval
    · simp only [h0, ↓reduceIte] at hval; exact h0 (by linarith)

/-- Literal refutation of **Corollary 4.2** (`main.tex`, lines 769–774, `arXiv:2204.08934v1`)
under all standing and local hypotheses of the paper: without continuity of $T$, the
inequality $p(T^2 x, Tx) \le k\, p(Tx, x)$ ($k \in (0, 1)$) does not guarantee the existence of
a fixed point. -/
theorem refutation_corollary_4_2 :
    ¬ (∀ {X A : Type} [Nonempty X] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
        {p : X → X → A} {T : X → X} {k : ℝ},
        IsCStarPartialMetric p → IsPartialComplete p →
        k ∈ Set.Ioo (0 : ℝ) 1 →
        (∀ x : X, p (T (T x)) (T x) ≤ k • p (T x) x) →
        ∃! u : X, T u = u ∧ p u u = 0) := by
  intro h
  obtain ⟨hp, hcomp, hT, hnofix⟩ := erratum_corollary_4_2_no_fixedPoint_without_continuity
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  let T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun x ↦
    if (x : ℝ) = 0 then ⟨1 / 2, by norm_num, by norm_num⟩
    else ⟨(x : ℝ) / 2, by linarith [x.2.1], by linarith [x.2.2]⟩
  obtain ⟨u, ⟨hu, _⟩, _⟩ := h (T := T) (k := 1 / 2) hp hcomp ⟨by norm_num, by norm_num⟩ hT
  exact hnofix u hu

/-- Literal refutation of uniqueness in **Corollary 4.2** (`main.tex`, lines 769–774,
`arXiv:2204.08934v1`) even when $p^s$-continuity of $T$ is assumed. -/
theorem refutation_corollary_4_2_continuous :
    ¬ (∀ {X A : Type} [Nonempty X] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
        {p : X → X → A} {T : X → X} {k : ℝ},
        IsCStarPartialMetric p → IsPartialComplete p →
        IsMetricContinuous (symmMetric p) T →
        k ∈ Set.Ioo (0 : ℝ) 1 →
        (∀ x : X, p (T (T x)) (T x) ≤ k • p (T x) x) →
        ∃! u : X, T u = u ∧ p u u = 0) := by
  intro h
  obtain ⟨hp, hcomp, hcont, hT, u, v, hu, hv, huv⟩ := erratum_corollary_4_2_not_unique
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  obtain ⟨_, _, huniq⟩ := h (k := 1 / 2) hp hcomp hcont ⟨by norm_num, by norm_num⟩ hT
  exact huv ((huniq u ⟨hu, by simp⟩).trans (huniq v ⟨hv, by simp⟩).symm)

/-- **Repaired Corollary 4.2** (`main.tex`, lines 769–774, deduced from Theorem 3.11
`theorem_3_11`, restoring continuity from Theorem 3.11(c) and weakening uniqueness to existence):
on a complete C⋆-algebra valued partial metric space $(X, A, p)$, if $T : X \to X$ is sequentially
continuous with respect to $p^s$ and satisfies $p(T^2 x, Tx) \le k\, p(Tx, x)$ for all $x \in X$
with $k \in (0, 1)$, then every fixed point $u$ satisfies $p(u, u) = 0$, every orbit $(T^n x)$
converges to a fixed point $u$ with $p(u, u) = 0$, and in particular $T$ admits a fixed point
$u \in X$ with $p(u, u) = 0$. -/
theorem corollary_4_2_repaired [Nonempty X] {p : X → X → A} {T : X → X} {k : ℝ}
    (hp : IsCStarPartialMetric p) (hcomp : IsPartialComplete p)
    (hcont : IsMetricContinuous (symmMetric p) T)
    (hk0 : 0 < k) (hk1 : k < 1)
    (hT : ∀ x : X, p (T (T x)) (T x) ≤ k • p (T x) x) :
    (∀ u : X, T u = u → p u u = 0) ∧
      (∀ x : X, ∃ u : X, T u = u ∧ p u u = 0 ∧
        ConvergesTo (symmMetric p) (fun n ↦ T^[n] x) u ∧
        PartialConvergesTo p (fun n ↦ T^[n] x) u) ∧
      ∃ u : X, T u = u ∧ p u u = 0 := by
  have hgraph : IsGraphicFPhiContraction (symmMetric p) (fun x ↦ p x x) sumControl k T := by
    rw [isGraphicFPhiContraction_iff]
    intro x
    rw [sumControl_symmMetric_self, sumControl_symmMetric_self, smul_comm]
    exact smul_le_smul_of_nonneg_left (hT x) (by norm_num)
  obtain ⟨hsub, hweak, _⟩ := theorem_3_11 hp.isCStarMetric_symmMetric
    (hp.isPartialComplete_iff_isComplete_symmMetric.mp hcomp) (fun x ↦ hp.nonneg x x)
    isControlFunction_sumControl (isSeqLowerSemicontinuous_partialSelf hp) hk0 hk1 hgraph hcont
  exact exists_weak_partial_of_isWeaklyPhiPicard hp hsub hweak

private lemma isFPhiWeakContraction_of_partial_weak {p : X → X → A} {T : X → X} {k α : ℝ}
    (hT : ∀ x y : X,
      p (T x) (T y) ≤ k • p x y + α • (p y (T x) - (1 / 2 : ℝ) • (p y y + p (T x) (T x)))) :
    IsFPhiWeakContraction (symmMetric p) (fun x ↦ p x x) sumControl k α T := by
  rw [isFPhiWeakContraction_iff]
  intro x y
  have hmul := smul_le_smul_of_nonneg_left (hT x y) (by norm_num : (0 : ℝ) ≤ 2)
  rw [smul_add, smul_comm (2 : ℝ) k, smul_comm (2 : ℝ) α] at hmul
  have hdiff : (2 : ℝ) • (p y (T x) - (1 / 2 : ℝ) • (p y y + p (T x) (T x))) =
      sumControl (symmMetric p y (T x)) (p y y) (p (T x) (T x)) -
        sumControl 0 (p y y) (p (T x) (T x)) := by
    rw [sumControl_symmMetric_self, sumControl_apply, zero_add, smul_sub, smul_smul]
    norm_num
  rwa [sumControl_symmMetric_self, sumControl_symmMetric_self, ← hdiff]

/-- **Corollary 4.3 (existence part)** (`main.tex`, lines 776–781): deduced from Theorem 3.13
(`theorem_3_13`) on a complete C⋆-algebra valued partial metric space $(X, A, p)$. If $T : X \to X$
satisfies $p(Tx, Ty) \le k\, p(x, y) + \alpha \left(p(y, Tx) - \frac{1}{2}(p(y, y) + p(Tx,
Tx))\right)$ for all $x, y \in X$ with $k \in (0, 1)$ (and arbitrary $\alpha \in \mathbb{R}$,
generalizing the paper's $\alpha \ge 0$), then every fixed point $u$ satisfies $p(u, u) = 0$,
every orbit $(T^n x)$ converges to a fixed point $u$ with $p(u, u) = 0$, and $T$ has a fixed point
$u \in X$ with $p(u, u) = 0$. -/
theorem corollary_4_3_exists [Nonempty X] {p : X → X → A} {T : X → X} {k α : ℝ}
    (hp : IsCStarPartialMetric p) (hcomp : IsPartialComplete p)
    (hk0 : 0 < k) (hk1 : k < 1)
    (hT : ∀ x y : X,
      p (T x) (T y) ≤ k • p x y + α • (p y (T x) - (1 / 2 : ℝ) • (p y y + p (T x) (T x)))) :
    (∀ u : X, T u = u → p u u = 0) ∧
      (∀ x : X, ∃ u : X, T u = u ∧ p u u = 0 ∧
        ConvergesTo (symmMetric p) (fun n ↦ T^[n] x) u ∧
        PartialConvergesTo p (fun n ↦ T^[n] x) u) ∧
      ∃ u : X, T u = u ∧ p u u = 0 := by
  obtain ⟨hsub, hweak, _⟩ := theorem_3_13 hp.isCStarMetric_symmMetric
    (hp.isPartialComplete_iff_isComplete_symmMetric.mp hcomp) (fun x ↦ hp.nonneg x x)
    isControlFunction_sumControl (isSeqLowerSemicontinuous_partialSelf hp) hk0 hk1
    (isFPhiWeakContraction_of_partial_weak hT)
  exact exists_weak_partial_of_isWeaklyPhiPicard hp hsub hweak

/-- **Erratum witness for Corollary 4.3** (`main.tex`, lines 776–781): on
$([0, 1], \mathbb{C}, p(x, y) = |x - y|)$, the identity map $T = \mathrm{id}$ satisfies the weak
contraction inequality of Corollary 4.3 with $k = \frac{1}{2} \in (0, 1)$ and
$\alpha = \frac{1}{2} \ge 0$ (showing that $k + \alpha < 1$ is sharp), yet has two distinct fixed
points $0$ and $1$. -/
theorem erratum_corollary_4_3_not_unique :
    let p : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℂ :=
      fun x y ↦ Complex.ofReal |(x : ℝ) - (y : ℝ)|
    let T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := id
    IsCStarPartialMetric p ∧ IsPartialComplete p ∧
      (∀ x y : Set.Icc (0 : ℝ) 1,
        p (T x) (T y) ≤ (1 / 2 : ℝ) • p x y +
          (1 / 2 : ℝ) • (p y (T x) - (1 / 2 : ℝ) • (p y y + p (T x) (T x)))) ∧
      ∃ u v : Set.Icc (0 : ℝ) 1, T u = u ∧ T v = v ∧ u ≠ v := by
  refine ⟨isCStarPartialMetric_complex_abs_Icc, isPartialComplete_complex_abs_Icc, ?_, ?_⟩
  · intro x y
    simp only [id_eq, sub_self, abs_zero, Complex.ofReal_zero, add_zero, smul_zero, sub_zero,
      abs_sub_comm (y : ℝ) (x : ℝ), Complex.real_smul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, Complex.real_le_real]
    linarith [abs_nonneg ((x : ℝ) - (y : ℝ))]
  · refine ⟨⟨0, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩, rfl, rfl, ?_⟩
    intro h; have h01 : (0 : ℝ) = 1 := congrArg Subtype.val h; norm_num at h01

/-- Literal refutation of **Corollary 4.3** (`main.tex`, lines 776–781, `arXiv:2204.08934v1`)
under all standing and local hypotheses of the paper: for $k \in (0, 1)$ and $\alpha \ge 0$
with $k + \alpha \ge 1$, the weak contraction inequality does not guarantee uniqueness of the
fixed point. -/
theorem refutation_corollary_4_3 :
    ¬ (∀ {X A : Type} [Nonempty X] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
        {p : X → X → A} {T : X → X} {k α : ℝ},
        IsCStarPartialMetric p → IsPartialComplete p →
        k ∈ Set.Ioo (0 : ℝ) 1 → 0 ≤ α →
        (∀ x y : X,
          p (T x) (T y) ≤
            k • p x y + α • (p y (T x) - (1 / 2 : ℝ) • (p y y + p (T x) (T x)))) →
        ∃! u : X, T u = u ∧ p u u = 0) := by
  intro h
  obtain ⟨hp, hcomp, hT, u, v, hu, hv, huv⟩ := erratum_corollary_4_3_not_unique
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  obtain ⟨_, _, huniq⟩ := h (k := 1 / 2) (α := 1 / 2) hp hcomp ⟨by norm_num, by norm_num⟩
    (by norm_num) hT
  exact huv ((huniq u ⟨hu, by simp⟩).trans (huniq v ⟨hv, by simp⟩).symm)

/-- **Repaired Corollary 4.3 (uniqueness under $k \in (0, 1)$ and $k + \alpha < 1$)**
(`main.tex`, lines 776–781): deduced from `isPhiPicard_of_isFPhiWeakContraction_of_add_lt_one`;
adding the sharp condition $k + \alpha < 1$ restores uniqueness of the fixed point in
Corollary 4.3 (for arbitrary $\alpha \in \mathbb{R}$, generalizing $\alpha \ge 0$). -/
theorem corollary_4_3_repaired_unique [Nonempty X] {p : X → X → A} {T : X → X} {k α : ℝ}
    (hp : IsCStarPartialMetric p) (hcomp : IsPartialComplete p)
    (hk0 : 0 < k) (hk1 : k < 1) (hsum : k + α < 1)
    (hT : ∀ x y : X,
      p (T x) (T y) ≤ k • p x y + α • (p y (T x) - (1 / 2 : ℝ) • (p y y + p (T x) (T x)))) :
    ∃ u : X, T u = u ∧ p u u = 0 ∧ (∀ v : X, T v = v → v = u) ∧
      ∀ x : X, ConvergesTo (symmMetric p) (fun n ↦ T^[n] x) u ∧
        PartialConvergesTo p (fun n ↦ T^[n] x) u := by
  have hweak := isFPhiWeakContraction_of_partial_weak hT
  have hsub := theorem_3_13_subset hp.isCStarMetric_symmMetric (fun x ↦ hp.nonneg x x)
    isControlFunction_sumControl hk1 hweak
  have hpic := isPhiPicard_of_isFPhiWeakContraction_of_add_lt_one hp.isCStarMetric_symmMetric
    (hp.isPartialComplete_iff_isComplete_symmMetric.mp hcomp) (fun x ↦ hp.nonneg x x)
    isControlFunction_sumControl (isSeqLowerSemicontinuous_partialSelf hp) hk0 hk1 hsum hweak
  exact exists_unique_partial_of_isPhiPicard hp hsub hpic

/-- **Corollary 4.4** (`main.tex`, lines 783–788): Kannan's fixed point theorem on a complete
C⋆-algebra valued partial metric space $(X, A, p)$, deduced from Theorem 3.15 (`theorem_3_15`).
If $p(Tx, Ty) \le k [p(x, Tx) + p(y, Ty)]$ for all $x, y \in X$ with $k \in (0, \frac{1}{2})$,
then $T$ has a unique fixed point $u \in X$, $p(u, u) = 0$, and every Picard orbit $(T^n x)$
converges to $u$ in both $p^s$ and $p$. -/
theorem corollary_4_4 [Nonempty X] {p : X → X → A} {T : X → X} {k : ℝ}
    (hp : IsCStarPartialMetric p) (hcomp : IsPartialComplete p)
    (hk0 : 0 < k) (hk1 : k < 1 / 2)
    (hT : ∀ x y : X, p (T x) (T y) ≤ k • (p x (T x) + p y (T y))) :
    ∃ u : X, T u = u ∧ p u u = 0 ∧ (∀ v : X, T v = v → v = u) ∧
      ∀ x : X, ConvergesTo (symmMetric p) (fun n ↦ T^[n] x) u ∧
        PartialConvergesTo p (fun n ↦ T^[n] x) u := by
  have hKannan : IsKannanFPhiContraction (symmMetric p) (fun x ↦ p x x) sumControl k T := by
    rw [isKannanFPhiContraction_iff]
    intro x y
    rw [sumControl_symmMetric_self, sumControl_symmMetric_self, sumControl_symmMetric_self,
      hp.symm (T x) x, hp.symm (T y) y, ← smul_add, smul_comm]
    exact smul_le_smul_of_nonneg_left (hT x y) (by norm_num)
  obtain ⟨hsub, hpic⟩ := theorem_3_15 hp.isCStarMetric_symmMetric
    (hp.isPartialComplete_iff_isComplete_symmMetric.mp hcomp) (fun x ↦ hp.nonneg x x)
    (isSeqLowerSemicontinuous_partialSelf hp) isControlFunction_sumControl ⟨hk0, hk1⟩ hKannan
  exact exists_unique_partial_of_isPhiPicard hp hsub hpic

/-- **Corollary 4.5** (`main.tex`, lines 790–795): Reich's fixed point theorem on a complete
C⋆-algebra valued partial metric space $(X, A, p)$, deduced from Theorem 3.17 (`theorem_3_17`).
If $p(Tx, Ty) \le \alpha\, p(x, y) + \beta\, p(x, Tx) + \gamma\, p(y, Ty)$ for all $x, y \in X$
with $\alpha, \beta, \gamma \ge 0$ and $\alpha + \beta + \gamma < 1$, then $T$ has a unique fixed
point $u \in X$, $p(u, u) = 0$, and every Picard orbit $(T^n x)$ converges to $u$ in both $p^s$
and $p$. -/
theorem corollary_4_5 [Nonempty X] {p : X → X → A} {T : X → X} {α β γ : ℝ}
    (hp : IsCStarPartialMetric p) (hcomp : IsPartialComplete p)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ < 1)
    (hT : ∀ x y : X, p (T x) (T y) ≤ α • p x y + β • p x (T x) + γ • p y (T y)) :
    ∃ u : X, T u = u ∧ p u u = 0 ∧ (∀ v : X, T v = v → v = u) ∧
      ∀ x : X, ConvergesTo (symmMetric p) (fun n ↦ T^[n] x) u ∧
        PartialConvergesTo p (fun n ↦ T^[n] x) u := by
  have hReich : IsReichFPhiContraction (symmMetric p) (fun x ↦ p x x) sumControl α β γ T := by
    rw [isReichFPhiContraction_iff]
    intro x y
    rw [sumControl_symmMetric_self, sumControl_symmMetric_self, sumControl_symmMetric_self,
      sumControl_symmMetric_self]
    have hmul := smul_le_smul_of_nonneg_left (hT x y) (by norm_num : (0 : ℝ) ≤ 2)
    simpa only [smul_add, smul_comm (2 : ℝ)] using hmul
  obtain ⟨hsub, hpic⟩ := theorem_3_17 hp.isCStarMetric_symmMetric
    (hp.isPartialComplete_iff_isComplete_symmMetric.mp hcomp) (fun x ↦ hp.nonneg x x)
    (isSeqLowerSemicontinuous_partialSelf hp) isControlFunction_sumControl hα hβ hγ hsum hReich
  exact exists_unique_partial_of_isPhiPicard hp hsub hpic

/-- Direct reduction from repaired Theorem 3.19 (`theorem_3_19_repaired`) under the stronger
subtracted-self-distance Chatterjea inequality
$p(Tx, Ty) \le k \left[p(x, Ty) - \frac{1}{2}(p(x, x) + p(Ty, Ty)) + p(y, Tx)\right]$. -/
theorem corollary_4_6_of_theorem_3_19 [Nonempty X] {p : X → X → A} {T : X → X} {k : ℝ}
    (hp : IsCStarPartialMetric p) (hcomp : IsPartialComplete p)
    (hk0 : 0 < k) (hk1 : k < 1 / 2)
    (hT : ∀ x y : X,
      p (T x) (T y) ≤ k • (p x (T y) - (1 / 2 : ℝ) • (p x x + p (T y) (T y)) + p y (T x))) :
    ∃ u : X, T u = u ∧ p u u = 0 ∧ (∀ v : X, T v = v → v = u) ∧
      ∀ x : X, ConvergesTo (symmMetric p) (fun n ↦ T^[n] x) u ∧
        PartialConvergesTo p (fun n ↦ T^[n] x) u := by
  have hChat : IsChatterjeaFPhiContraction (symmMetric p) (fun x ↦ p x x) sumControl k T := by
    rw [isChatterjeaFPhiContraction_iff]
    intro x y
    have hmul := smul_le_smul_of_nonneg_left (hT x y) (by norm_num : (0 : ℝ) ≤ 2)
    rw [smul_comm (2 : ℝ) k] at hmul
    have hrhs : (2 : ℝ) • (p x (T y) - (1 / 2 : ℝ) • (p x x + p (T y) (T y)) + p y (T x)) =
        sumControl (symmMetric p x (T y)) (p x x) (p (T y) (T y)) -
          sumControl 0 (p x x) (p (T y) (T y)) +
          sumControl (symmMetric p y (T x)) (p y y) (p (T x) (T x)) := by
      rw [sumControl_symmMetric_self, sumControl_symmMetric_self, sumControl_apply, zero_add,
        smul_add, smul_sub, smul_smul]
      norm_num
    rwa [sumControl_symmMetric_self, ← hrhs]
  obtain ⟨hsub, hpic⟩ := theorem_3_19_repaired hp.isCStarMetric_symmMetric
    (hp.isPartialComplete_iff_isComplete_symmMetric.mp hcomp) (fun x ↦ hp.nonneg x x)
    (isSeqLowerSemicontinuous_partialSelf hp) isControlFunction_sumControl
    isSubadditiveSymmetricControl_sumControl ⟨hk0, hk1⟩ hChat
  exact exists_unique_partial_of_isPhiPicard hp hsub hpic

/-- **Corollary 4.6** (`main.tex`, lines 797–802): Chatterjea's fixed point theorem on a complete
C⋆-algebra valued partial metric space $(X, A, p)$. If $p(Tx, Ty) \le k [p(x, Ty) + p(y, Tx)]$
for all $x, y \in X$ with $k \in (0, \frac{1}{2})$, then $T$ has a unique fixed point $u \in X$,
$p(u, u) = 0$, and every Picard orbit $(T^n x)$ converges to $u$ in both $p^s$ and $p$.

Although the literal substitution $d = p^s$, $\varphi(x) = p(x, x)$, $F = \mathrm{sumControl}$ in
Theorem 3.19 carries the extra subtracted term $-\frac{1}{2}(p(x, x) + p(Ty, Ty))$ (see
`corollary_4_6_of_theorem_3_19`), Corollary 4.6 holds unconditionally as stated because
$p(T^n x, T^n x)$ cancels directly against the partial-metric triangle inequality
$p(T^{n-1} x, T^{n+1} x) \le p(T^{n-1} x, T^n x) + p(T^n x, T^{n+1} x) - p(T^n x, T^n x)$. -/
theorem corollary_4_6 [Nonempty X] {p : X → X → A} {T : X → X} {k : ℝ}
    (hp : IsCStarPartialMetric p) (hcomp : IsPartialComplete p)
    (hk0 : 0 < k) (hk1 : k < 1 / 2)
    (hT : ∀ x y : X, p (T x) (T y) ≤ k • (p x (T y) + p y (T x))) :
    ∃ u : X, T u = u ∧ p u u = 0 ∧ (∀ v : X, T v = v → v = u) ∧
      ∀ x : X, ConvergesTo (symmMetric p) (fun n ↦ T^[n] x) u ∧
        PartialConvergesTo p (fun n ↦ T^[n] x) u := by
  let q : ℝ := k / (1 - k)
  have h1k_pos : 0 < 1 - k := by linarith
  have hq0 : 0 ≤ q := div_nonneg hk0.le h1k_pos.le
  have hq1 : q < 1 := (div_lt_one h1k_pos).mpr (by linarith)
  have hstep1 : ∀ y : X, p (T (T y)) (T y) ≤ q • p (T y) y := by
    intro y
    have htri : p (T y) (T y) + p y (T (T y)) ≤ p y (T y) + p (T y) (T (T y)) := by
      have hadd := add_le_add_right (hp.triangle y (T (T y)) (T y)) (p (T y) (T y))
      have heq_r : p (T y) (T y) + (p y (T y) + p (T y) (T (T y)) - p (T y) (T y)) =
          p y (T y) + p (T y) (T (T y)) := by abel
      rwa [heq_r] at hadd
    have h0 : p (T (T y)) (T y) ≤ k • p (T (T y)) (T y) + k • p (T y) y := by
      calc
        p (T (T y)) (T y) ≤ k • (p (T y) (T y) + p y (T (T y))) := hT (T y) y
        _ ≤ k • (p y (T y) + p (T y) (T (T y))) := smul_le_smul_of_nonneg_left htri hk0.le
        _ = k • p (T (T y)) (T y) + k • p (T y) y := by
          rw [smul_add, hp.symm y (T y), hp.symm (T y) (T (T y)), add_comm]
    have hsub : (1 - k) • p (T (T y)) (T y) ≤ k • p (T y) y := by
      rw [sub_smul, one_smul]
      exact sub_le_iff_le_add'.mpr h0
    have hmul := smul_le_smul_of_nonneg_left hsub (inv_nonneg.mpr h1k_pos.le)
    rw [smul_smul, inv_mul_cancel₀ h1k_pos.ne', one_smul, smul_smul] at hmul
    simpa only [q, div_eq_inv_mul] using hmul
  have huniq : ∀ u v : X, T u = u → T v = v → u = v := fun u v hu hv ↦ by
    have h0 := hT u v
    rw [hu, hv, hp.symm v u, ← two_smul ℝ (p u v), smul_smul, mul_comm] at h0
    exact hp.eq_of_eq_zero (eq_zero_of_nonneg_of_le_smul (hp.nonneg u v) (by linarith) h0)
  have hex : ∀ x : X, ∃ z : X, T z = z ∧ p z z = 0 ∧
      ConvergesTo (symmMetric p) (fun n ↦ T^[n] x) z ∧
      PartialConvergesTo p (fun n ↦ T^[n] x) z := by
    intro x
    have hstep : ∀ n : ℕ, p (T^[n + 1] x) (T^[n] x) ≤ (q ^ n) • p (T x) x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        calc
          p (T^[n + 2] x) (T^[n + 1] x) = p (T (T (T^[n] x))) (T (T^[n] x)) := by
            simp only [Function.iterate_succ_apply']
          _ ≤ q • p (T (T^[n] x)) (T^[n] x) := hstep1 (T^[n] x)
          _ = q • p (T^[n + 1] x) (T^[n] x) := by simp only [Function.iterate_succ_apply']
          _ ≤ q • ((q ^ n) • p (T x) x) := smul_le_smul_of_nonneg_left ih hq0
          _ = (q ^ (n + 1)) • p (T x) x := by rw [smul_smul, pow_succ']
    have hd := hp.isCStarMetric_symmMetric
    have hF := isControlFunction_sumControl (A := A)
    have hsum : ∀ n : ℕ,
        sumControl (symmMetric p (T^[n + 1] x) (T^[n] x))
          (p (T^[n + 1] x) (T^[n + 1] x)) (p (T^[n] x) (T^[n] x)) ≤
          (q ^ n) • ((2 : ℝ) • p (T x) x) := fun n ↦ by
      rw [sumControl_symmMetric_self, smul_comm]
      exact smul_le_smul_of_nonneg_left (hstep n) (by norm_num)
    obtain ⟨z, hconv, _, hzz, _⟩ := exists_orbit_limit_and_zero_of_step
      hd (hp.isPartialComplete_iff_isComplete_symmMetric.mp hcomp)
      (fun y ↦ hp.nonneg y y) (isSeqLowerSemicontinuous_partialSelf hp)
      (smul_nonneg (by norm_num) (hp.nonneg _ _)) hq0 hq1
      (fun n ↦ (hF.le_first (hd.nonneg _ _) (hp.nonneg _ _) (hp.nonneg _ _)).trans (hsum n))
      (fun n ↦ (hF.le_second (hd.nonneg _ _) (hp.nonneg _ _) (hp.nonneg _ _)).trans (hsum n))
    have hpconv := partialConvergesTo_of_convergesTo_symmMetric hp hconv
    have htend_lhs := tendsto_partial_of_convergesTo_symmMetric_of_self_zero hp
      ((convergesTo_add_iff 1).mpr hconv) hzz (T z)
    have htend_xTz := tendsto_partial_of_convergesTo_symmMetric_of_self_zero hp hconv hzz (T z)
    have htend_zx1 : Tendsto (fun n ↦ p z (T^[n + 1] x)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ p (T^[n] x) z) atTop (𝓝 0) := by
        simpa [hzz] using partialConvergesTo_iff.mp hpconv
      exact (h0.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ hp.symm _ _
    have htend_rhs : Tendsto (fun n ↦ k • (p (T^[n] x) (T z) + p z (T^[n + 1] x)))
        atTop (𝓝 (k • p z (T z))) := by
      simpa using (htend_xTz.add htend_zx1).const_smul k
    have hle_z : p z (T z) ≤ k • p z (T z) := by
      refine le_of_tendsto_of_tendsto htend_lhs htend_rhs (Filter.Eventually.of_forall fun n ↦ ?_)
      simpa only [Function.iterate_succ_apply'] using hT (T^[n] x) z
    have hTz : T z = z :=
      (hp.eq_of_eq_zero (eq_zero_of_nonneg_of_le_smul (hp.nonneg z (T z)) (by linarith) hle_z)).symm
    exact ⟨z, hTz, hzz, hconv, hpconv⟩
  obtain ⟨x0⟩ := ‹Nonempty X›
  obtain ⟨u, hTu, huu, _, _⟩ := hex x0
  refine ⟨u, hTu, huu, fun v hv ↦ huniq v u hv hTu, fun x ↦ ?_⟩
  obtain ⟨z, hTz, _, hconv, hpconv⟩ := hex x
  exact (huniq z u hTz hTu) ▸ ⟨hconv, hpconv⟩

end Corollaries

/-! ### 3. Noncommutative $M_2(\mathbb{C})$ Partial Metric Witness -/

section NoncommutativeWitness

open scoped MatrixOrder Matrix.Norms.L2Operator

/-- Partial metric $p(s, t) = \max(s, t)\, M M^\ast$ on $[0, 1]$ valued in the noncommutative
unital C⋆-algebra $M_2(\mathbb{C})$. For $M \ne 0$, $p$ has nonzero self-distances $p(s, s) =
s\, M M^\ast$ for $s > 0$ (so it is not a metric) while $p(0, 0) = 0$. -/
noncomputable def matrixMaxPartialMetric (M : Matrix (Fin 2) (Fin 2) ℂ)
    (s t : Set.Icc (0 : ℝ) 1) : Matrix (Fin 2) (Fin 2) ℂ :=
  max (s : ℝ) (t : ℝ) • (M * star M)

lemma matrixMaxPartialMetric_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixMaxPartialMetric M = fun s t : Set.Icc (0 : ℝ) 1 ↦
      max (s : ℝ) (t : ℝ) • (M * star M) := by
  rfl

@[simp]
lemma matrixMaxPartialMetric_apply (M : Matrix (Fin 2) (Fin 2) ℂ)
    (s t : Set.Icc (0 : ℝ) 1) :
    matrixMaxPartialMetric M s t = max (s : ℝ) (t : ℝ) • (M * star M) := by
  rfl

private lemma mul_star_ne_zero_of_ne_zero {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M ≠ 0) :
    M * star M ≠ 0 := by
  intro h0
  have hn : ‖M‖ * ‖M‖ = 0 := by
    rw [← CStarRing.norm_self_mul_star, h0, norm_zero]
  exact hM (norm_eq_zero.mp (mul_self_eq_zero.mp hn))

private lemma symmMetric_matrixMaxPartialMetric (M : Matrix (Fin 2) (Fin 2) ℂ)
    (s t : Set.Icc (0 : ℝ) 1) :
    symmMetric (matrixMaxPartialMetric M) s t = |(s : ℝ) - (t : ℝ)| • (M * star M) := by
  simp only [symmMetric_apply, matrixMaxPartialMetric_apply, max_self, ← smul_assoc,
    smul_eq_mul, ← sub_smul]
  congr 1
  rcases le_total (s : ℝ) (t : ℝ) with hst | hts
  · rw [max_eq_right hst, abs_of_nonpos (sub_nonpos.mpr hst)]; ring
  · rw [max_eq_left hts, abs_of_nonneg (sub_nonneg.mpr hts)]; ring

/-- For every nonzero $M \in M_2(\mathbb{C})$, `matrixMaxPartialMetric M` is a C⋆-algebra valued
partial metric on $[0, 1]$. -/
theorem isCStarPartialMetric_matrixMaxPartialMetric {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M ≠ 0) :
    IsCStarPartialMetric (matrixMaxPartialMetric M) := by
  have hpos : (0 : Matrix (Fin 2) (Fin 2) ℂ) ≤ M * star M := mul_star_self_nonneg M
  have hne := mul_star_ne_zero_of_ne_zero hM
  rw [isCStarPartialMetric_iff]
  refine ⟨fun s t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_, fun s t u ↦ ?_⟩
  · rw [matrixMaxPartialMetric_apply]
    exact smul_nonneg (le_trans s.2.1 (le_max_left _ _)) hpos
  · simp only [matrixMaxPartialMetric_apply, max_self]
    constructor
    · rintro ⟨hst, _⟩
      have hsub : ((s : ℝ) - (t : ℝ)) • (M * star M) = 0 := by rw [sub_smul, hst, sub_self]
      rcases smul_eq_zero.mp hsub with hscalar | hzero
      · ext; linarith
      · exact False.elim (hne hzero)
    · rintro rfl; simp
  · simp only [matrixMaxPartialMetric_apply, max_comm]
  · simp only [matrixMaxPartialMetric_apply, max_self]
    exact smul_le_smul_of_nonneg_right (le_max_left _ _) hpos
  · simp only [matrixMaxPartialMetric_apply, max_self, ← add_smul, ← sub_smul]
    refine smul_le_smul_of_nonneg_right ?_ hpos
    rcases le_total (s : ℝ) (t : ℝ) with hst | hts
    · rw [max_eq_right hst]
      linarith [le_max_right (s : ℝ) (u : ℝ), le_max_right (u : ℝ) (t : ℝ)]
    · rw [max_eq_left hts]
      linarith [le_max_left (s : ℝ) (u : ℝ), le_max_left (u : ℝ) (t : ℝ)]

/-- For every nonzero $M \in M_2(\mathbb{C})$, the C⋆-algebra valued partial metric space
$([0, 1], M_2(\mathbb{C}), \mathrm{matrixMaxPartialMetric}\, M)$ is complete. -/
theorem isPartialComplete_matrixMaxPartialMetric {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M ≠ 0) :
    IsPartialComplete (matrixMaxPartialMetric M) :=
  isPartialComplete_Icc_of_symmMetric_norm (isCStarPartialMetric_matrixMaxPartialMetric hM)
    (norm_pos_iff.mpr (mul_star_ne_zero_of_ne_zero hM)) fun s t ↦ by
      rw [symmMetric_matrixMaxPartialMetric, norm_smul, Real.norm_of_nonneg (abs_nonneg _)]

/-- Non-degenerate intended-domain witness on the noncommutative C⋆-algebra $M_2(\mathbb{C})$:
with $M = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, the non-metric partial metric
$p(s, t) = \max(s, t)\, M M^\ast$ on $[0, 1]$ is complete, has nonzero self-distances
$p(1, 1) \ne 0$, takes values in a noncommutative C⋆-algebra, and the contraction $T(s) = s / 5$
jointly satisfies the hypotheses of Corollaries 4.1, 4.2 (repaired), 4.3, 4.4, 4.5, and 4.6 with
unique fixed point $0$. -/
theorem noncommutative_matrix_partial_metric_witness :
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 0 ∨ j = 1 then 1 else 0
    let p := matrixMaxPartialMetric M
    let T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
      fun s ↦ ⟨(s : ℝ) / 5, by linarith [s.2.1], by linarith [s.2.2]⟩
    let s1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num, by norm_num⟩
    (∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A) ∧
      IsCStarPartialMetric p ∧ IsPartialComplete p ∧ p s1 s1 ≠ 0 ∧
      IsMetricContinuous (symmMetric p) T ∧
      (∀ x y, p (T x) (T y) ≤ (1 / 5 : ℝ) • p x y) ∧
      (∀ x, p (T (T x)) (T x) ≤ (1 / 5 : ℝ) • p (T x) x) ∧
      (∀ x y, p (T x) (T y) ≤ (1 / 5 : ℝ) • p x y +
        (1 / 5 : ℝ) • (p y (T x) - (1 / 2 : ℝ) • (p y y + p (T x) (T x)))) ∧
      (∀ x y, p (T x) (T y) ≤ (1 / 3 : ℝ) • (p x (T x) + p y (T y))) ∧
      (∀ x y, p (T x) (T y) ≤ (1 / 5 : ℝ) • p x y + (0 : ℝ) • p x (T x) + (0 : ℝ) • p y (T y)) ∧
      (∀ x y, p (T x) (T y) ≤ (1 / 3 : ℝ) • (p x (T y) + p y (T x))) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∨ j = 1 then 1 else 0
  have hM : M ≠ 0 := by
    intro h0
    have h00 : M 0 0 = 0 := congrFun (congrFun h0 0) 0
    simp [M] at h00
  have hpos : (0 : Matrix (Fin 2) (Fin 2) ℂ) ≤ M * star M := mul_star_self_nonneg M
  have hp := isCStarPartialMetric_matrixMaxPartialMetric hM
  have hcomp := isPartialComplete_matrixMaxPartialMetric hM
  have hnoncomm : ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
    refine ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0,
      Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0, ?_⟩
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [Matrix.mul_apply] at h00
  let T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
    fun s ↦ ⟨(s : ℝ) / 5, by linarith [s.2.1], by linarith [s.2.2]⟩
  have hT_banach : ∀ x y : Set.Icc (0 : ℝ) 1,
      matrixMaxPartialMetric M (T x) (T y) ≤ (1 / 5 : ℝ) • matrixMaxPartialMetric M x y := by
    intro x y
    simp only [matrixMaxPartialMetric_apply, T, smul_smul]
    refine smul_le_smul_of_nonneg_right ?_ hpos
    rw [max_le_iff]
    exact ⟨by linarith [le_max_left (x : ℝ) (y : ℝ)], by linarith [le_max_right (x : ℝ) (y : ℝ)]⟩
  refine ⟨hnoncomm, hp, hcomp, ?_, ?_, hT_banach, fun x ↦ hT_banach (T x) x, ?_, ?_,
    fun x y ↦ by simpa using hT_banach x y, ?_⟩
  · simpa [matrixMaxPartialMetric_apply] using mul_star_ne_zero_of_ne_zero hM
  · rw [isMetricContinuous_iff]
    intro u x hu
    rw [convergesTo_iff_norm] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn' := hN n hn
    rw [symmMetric_matrixMaxPartialMetric] at hn' ⊢
    have hdiv : |(T (u n) : ℝ) - (T x : ℝ)| = |(u n : ℝ) - (x : ℝ)| / 5 := by
      simp only [T]
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    rw [hdiv, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [norm_smul, Real.norm_of_nonneg (abs_nonneg _)] at hn'
    have hnorm0 : 0 ≤ |(u n : ℝ) - (x : ℝ)| * ‖M * star M‖ := by positivity
    linarith
  · intro x y
    have hnonneg : 0 ≤ (1 / 5 : ℝ) • (matrixMaxPartialMetric M y (T x) -
        (1 / 2 : ℝ) • (matrixMaxPartialMetric M y y + matrixMaxPartialMetric M (T x) (T x))) := by
      have heq : matrixMaxPartialMetric M y (T x) -
          (1 / 2 : ℝ) • (matrixMaxPartialMetric M y y + matrixMaxPartialMetric M (T x) (T x)) =
          (1 / 2 : ℝ) • symmMetric (matrixMaxPartialMetric M) y (T x) := by
        rw [← half_symmMetric_eq, smul_add]; abel
      rw [heq]
      exact smul_nonneg (by norm_num) (smul_nonneg (by norm_num)
        (hp.isCStarMetric_symmMetric.nonneg _ _))
    exact (hT_banach x y).trans (le_add_of_nonneg_right hnonneg)
  · intro x y
    simp only [matrixMaxPartialMetric_apply, ← add_smul, smul_smul]
    refine smul_le_smul_of_nonneg_right (max_le ?_ ?_) hpos <;>
      linarith [x.2.1, y.2.1, le_max_left (x : ℝ) ((x : ℝ) / 5),
        le_max_left (y : ℝ) ((y : ℝ) / 5)]
  · intro x y
    simp only [matrixMaxPartialMetric_apply, ← add_smul, smul_smul]
    refine smul_le_smul_of_nonneg_right (max_le ?_ ?_) hpos <;>
      linarith [x.2.1, y.2.1, le_max_left (x : ℝ) ((y : ℝ) / 5),
        le_max_left (y : ℝ) ((x : ℝ) / 5)]

/-- Non-degenerate standing-hypothesis witness on the noncommutative C⋆-algebra
$M_2(\mathbb{C})$: with $M = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, the non-metric partial
metric $p(s, t) = \max(s, t)\, M M^\ast$, its symmetrized metric $d = p^s$, the self-distance map
$\varphi(s) = s\, M M^\ast$, the additive control function $F = \mathrm{sumControl}$, and the
contraction $T(s) = s / 7$ on $[0, 1]$ jointly satisfy all standing metric, partial-metric,
completeness, positivity, lower semicontinuity, control-function, continuity, and $(F, \varphi)$-
contractive hypotheses of Sections 3 and 4. -/
theorem noncommutative_matrix_metric_and_partial_metric_witness :
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 0 ∨ j = 1 then 1 else 0
    let p := matrixMaxPartialMetric M
    let d := symmMetric p
    let φ : Set.Icc (0 : ℝ) 1 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun s ↦ (s : ℝ) • (M * star M)
    let T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
      fun s ↦ ⟨(s : ℝ) / 7, by linarith [s.2.1], by linarith [s.2.2]⟩
    let s1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num, by norm_num⟩
    (∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A) ∧
      IsCStarPartialMetric p ∧ IsPartialComplete p ∧ p s1 s1 ≠ 0 ∧
      IsCStarMetric d ∧ IsComplete d ∧ φ s1 ≠ 0 ∧ (∀ s, 0 ≤ φ s) ∧
      IsSeqLowerSemicontinuous d φ ∧
      IsControlFunction (sumControl : Matrix (Fin 2) (Fin 2) ℂ → _) ∧
      IsSubadditiveSymmetricControl (sumControl : Matrix (Fin 2) (Fin 2) ℂ → _) ∧
      IsMetricContinuous d T ∧
      IsFPhiContraction d φ sumControl (1 / 7 : ℝ) T ∧
      IsGraphicFPhiContraction d φ sumControl (1 / 7 : ℝ) T ∧
      IsFPhiWeakContraction d φ sumControl (1 / 7 : ℝ) (1 / 7 : ℝ) T ∧
      IsKannanFPhiContraction d φ sumControl (1 / 3 : ℝ) T ∧
      IsReichFPhiContraction d φ sumControl (1 / 7 : ℝ) (1 / 7 : ℝ) (1 / 7 : ℝ) T ∧
      IsChatterjeaFPhiContraction d φ sumControl (1 / 3 : ℝ) T := by
  intro M p d φ T s1
  have hM : M ≠ 0 := by
    intro h0
    have h00 : M 0 0 = 0 := congrFun (congrFun h0 0) 0
    simp [M] at h00
  have hpos : (0 : Matrix (Fin 2) (Fin 2) ℂ) ≤ M * star M := mul_star_self_nonneg M
  have hne : M * star M ≠ 0 := mul_star_ne_zero_of_ne_zero hM
  have hp := isCStarPartialMetric_matrixMaxPartialMetric hM
  have hcomp := isPartialComplete_matrixMaxPartialMetric hM
  have hd := hp.isCStarMetric_symmMetric
  have hd_comp : IsComplete d := hp.isPartialComplete_iff_isComplete_symmMetric.mp hcomp
  have hnoncomm : ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
    refine ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0,
      Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0, ?_⟩
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [Matrix.mul_apply] at h00
  have hφ_eq : φ = fun s ↦ p s s := funext fun s ↦ by simp [φ, p]
  have hφ_nonneg : ∀ s, 0 ≤ φ s := fun s ↦ smul_nonneg s.2.1 hpos
  have hp_banach : ∀ x y : Set.Icc (0 : ℝ) 1, p (T x) (T y) ≤ (1 / 7 : ℝ) • p x y := by
    intro x y
    simp only [p, matrixMaxPartialMetric_apply, T, smul_smul]
    refine smul_le_smul_of_nonneg_right ?_ hpos
    rw [max_le_iff]
    exact ⟨by linarith [le_max_left (x : ℝ) (y : ℝ)], by linarith [le_max_right (x : ℝ) (y : ℝ)]⟩
  have hφ_lsc : IsSeqLowerSemicontinuous d φ := by
    rw [hφ_eq]
    exact isSeqLowerSemicontinuous_partialSelf hp
  have hT_fphi : IsFPhiContraction d φ sumControl (1 / 7 : ℝ) T := by
    rw [isFPhiContraction_iff]
    intro x y
    rw [hφ_eq, sumControl_symmMetric_self, sumControl_symmMetric_self, smul_comm]
    exact smul_le_smul_of_nonneg_left (hp_banach x y) (by norm_num)
  have hT_kannan : IsKannanFPhiContraction d φ sumControl (1 / 3 : ℝ) T := by
    rw [isKannanFPhiContraction_iff]
    intro x y
    rw [hφ_eq, sumControl_symmMetric_self, sumControl_symmMetric_self, sumControl_symmMetric_self]
    simp only [p, matrixMaxPartialMetric_apply, T, smul_smul, ← add_smul]
    refine smul_le_smul_of_nonneg_right ?_ hpos
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    refine max_le ?_ ?_ <;>
      linarith [x.2.1, y.2.1, le_max_right ((x : ℝ) / 7) (x : ℝ),
        le_max_right ((y : ℝ) / 7) (y : ℝ)]
  have hT_chat : IsChatterjeaFPhiContraction d φ sumControl (1 / 3 : ℝ) T := by
    rw [isChatterjeaFPhiContraction_iff]
    intro x y
    have hsub : sumControl (d x (T y)) (φ x) (φ (T y)) - sumControl 0 (φ x) (φ (T y)) +
        sumControl (d y (T x)) (φ y) (φ (T x)) =
        d x (T y) + d y (T x) + φ y + φ (T x) := by
      simp only [sumControl_apply, zero_add]
      abel
    rw [hsub, hφ_eq, sumControl_symmMetric_self]
    simp only [d, p, symmMetric_matrixMaxPartialMetric, matrixMaxPartialMetric_apply, T,
      max_self, ← add_smul, smul_smul]
    refine smul_le_smul_of_nonneg_right ?_ hpos
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : (x : ℝ) - (y : ℝ) / 7 ≤ |(x : ℝ) - (y : ℝ) / 7| := le_abs_self _
    have h2 : 0 ≤ |(x : ℝ) - (y : ℝ) / 7| := abs_nonneg _
    have h3 : (y : ℝ) - (x : ℝ) / 7 ≤ |(y : ℝ) - (x : ℝ) / 7| := le_abs_self _
    have h4 : 0 ≤ |(y : ℝ) - (x : ℝ) / 7| := abs_nonneg _
    refine max_le ?_ ?_ <;> linarith [x.2.1, y.2.1, h1, h2, h3, h4]
  refine ⟨hnoncomm, hp, hcomp, ?_, hd, hd_comp, ?_, hφ_nonneg, hφ_lsc,
    isControlFunction_sumControl, isSubadditiveSymmetricControl_sumControl, ?_, hT_fphi,
    hT_fphi.isGraphicFPhiContraction, ?_, hT_kannan, ?_, hT_chat⟩
  · simpa [p, matrixMaxPartialMetric_apply, s1] using hne
  · simpa [φ, s1] using hne
  · rw [isMetricContinuous_iff]
    intro u x hu
    rw [convergesTo_iff_norm] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn' := hN n hn
    dsimp only [d, p] at hn' ⊢
    rw [symmMetric_matrixMaxPartialMetric] at hn' ⊢
    have hdiv : |(T (u n) : ℝ) - (T x : ℝ)| = |(u n : ℝ) - (x : ℝ)| / 7 := by
      simp only [T]
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 7)]
    rw [hdiv, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [norm_smul, Real.norm_of_nonneg (abs_nonneg _)] at hn'
    have hnorm0 : 0 ≤ |(u n : ℝ) - (x : ℝ)| * ‖M * star M‖ := by positivity
    linarith
  · rw [isFPhiWeakContraction_iff]
    intro x y
    have hnonneg : 0 ≤ (1 / 7 : ℝ) •
        (sumControl (d y (T x)) (φ y) (φ (T x)) - sumControl 0 (φ y) (φ (T x))) := by
      have hsub : sumControl (d y (T x)) (φ y) (φ (T x)) - sumControl 0 (φ y) (φ (T x)) =
          d y (T x) := by
        simp only [sumControl_apply, zero_add]
        abel
      rw [hsub]
      exact smul_nonneg (by norm_num) (hd.nonneg y (T x))
    exact ((isFPhiContraction_iff.mp hT_fphi) x y).trans (le_add_of_nonneg_right hnonneg)
  · rw [isReichFPhiContraction_iff]
    intro x y
    have h1 : 0 ≤ (1 / 7 : ℝ) • sumControl (d x (T x)) (φ x) (φ (T x)) :=
      smul_nonneg (by norm_num)
        (isControlFunction_sumControl.nonneg (hd.nonneg x (T x)) (hφ_nonneg x) (hφ_nonneg (T x)))
    have h2 : 0 ≤ (1 / 7 : ℝ) • sumControl (d y (T y)) (φ y) (φ (T y)) :=
      smul_nonneg (by norm_num)
        (isControlFunction_sumControl.nonneg (hd.nonneg y (T y)) (hφ_nonneg y) (hφ_nonneg (T y)))
    exact le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg ((isFPhiContraction_iff.mp hT_fphi) x y) h1) h2

end NoncommutativeWitness

end Papers.arxiv_2204_08934
