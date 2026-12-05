module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Khandani, "Some extensions of
   Krasnoselskii's fixed point result for real functions", arXiv:2209.03247,
   https://arxiv.org/abs/2209.03247. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.BrowderGohdeKirk
public import PaperLib.Analysis.FixedPoint.RealKrasnoselskii

/-!
# Extensions of Krasnoselskii's Fixed Point Result for Real Functions: Sections 1–2

This module formalizes Sections 1 and 2 of Hassan Khandani, *"Some extensions of Krasnoselskii's
fixed point result for real functions"* (`arXiv:2209.03247v1`), under standard Lean axioms,
building on the averaged-operator and one-dimensional Krasnoselskii theory in
`PaperLib.Analysis.FixedPoint`.

## Main declarations

- `IsRealLipschitzOnIcc`, `isRealLipschitzOnIcc_def`, `isRealLipschitzOnIcc_iff`,
  `isRealLipschitzOnIcc_iff_lipschitzOnWith`, `IsRealLipschitzOnIcc.lipschitzOnWith`,
  `IsRealLipschitzOnIcc.isLowerLipschitzOn`
- `IsKrasnoselskiiSeq`, `isKrasnoselskiiSeq_def`, `isKrasnoselskiiSeq_iff`,
  `isKrasnoselskiiSeq_eq_iterate`
- `IsKrasnoselskiiMeanSeq`, `isKrasnoselskiiMeanSeq_def`, `isKrasnoselskiiMeanSeq_iff`,
  `isKrasnoselskiiMeanSeq_eq_iterate`
- `krasnoselskii_thm_compact_convex`
- `khandani_khojasteh_th1`, `khandani_khojasteh_th2`
- `lemma_2_1_lower_lipschitz`, `lemma_2_1_lipschitz`, `lemma_2_2_lower_lipschitz`,
  `lemma_2_2_lipschitz`
- `thm_2_3_real_dichotomy_lower_lipschitz`, `thm_2_3_real_dichotomy_lipschitz`
- `cor_2_1_Icc_dichotomy_lower_lipschitz`, `cor_2_1_Icc_dichotomy_lipschitz`
- `hillam_thm_lower_lipschitz`, `hillam_thm_lipschitz`
- `witness_lemma_2_1_non_self`, `witness_thm_2_3_oscillating`, `witness_cor_2_1_exit`

## Source correspondence

- Section 1, Definition 1.1: `IsRealLipschitzOnIcc`, `isRealLipschitzOnIcc_def`,
  `isRealLipschitzOnIcc_iff`, `isRealLipschitzOnIcc_iff_lipschitzOnWith`,
  `IsRealLipschitzOnIcc.isLowerLipschitzOn`
- Section 1, Definition 1.2 (Equation (1)): `IsKrasnoselskiiSeq`,
  `isKrasnoselskiiSeq_def`, `isKrasnoselskiiSeq_iff`, `isKrasnoselskiiSeq_eq_iterate`
- Section 1, Theorem 1.1 (Krasnoselskii's theorem): `krasnoselskii_thm_compact_convex`
- Section 1, Theorem 1.2 & Section 2, Theorem 2.2 (Hillam's theorem):
  `hillam_thm_lower_lipschitz`, `hillam_thm_lipschitz`
- Section 1, Theorem 1.3: `khandani_khojasteh_th1`
- Section 1, Theorem 1.4: `khandani_khojasteh_th2`
- Section 2, Lemma 2.1 (Equation (4)) & Remark 2.1:
  `IsKrasnoselskiiMeanSeq`, `lemma_2_1_lower_lipschitz`, `lemma_2_1_lipschitz`
- Section 2, Lemma 2.2 (Equation (6)) & Remark 2.1:
  `lemma_2_2_lower_lipschitz`, `lemma_2_2_lipschitz`
- Section 2, Theorem 2.1 (Equation (7)) & Remark 2.1:
  `thm_2_3_real_dichotomy_lower_lipschitz`, `thm_2_3_real_dichotomy_lipschitz`
- Section 2, Corollary 2.1 (Equation (8)) & Remark 2.1:
  `cor_2_1_Icc_dichotomy_lower_lipschitz`, `cor_2_1_Icc_dichotomy_lipschitz`

## Formalization notes

All statements below are formalized from `arXiv:2209.03247v1` (Sections 1–2) with minimal repairs
where the compiled source statements omit required hypotheses or mix conventions:

1. **Theorem 1.1 (Krasnoselskii's theorem)**: The source asks for a "uniformly convex compact
   subset" of a Banach space and inherits $t \in (0, 1]$ from Definition 1.2; formalized as a
   compact convex subset $A$ of a uniformly convex real Banach space $E$ with $x_0 \in A$ and
   $t \in (0, 1)$ (at $t = 1$, $x_{n+1} = x_n$ remains constant at $x_0$ even if $h(x_0) \ne x_0$,
   and without convexity $h(x) = -x$ on $\{-1, 1\}$ has no fixed point).
2. **Theorem 1.2 & Theorem 2.2 (Hillam's theorem)**: Both cite Equation (1)
   ($x_{n+1} = t x_n + (1 - t) h(x_n)$) with $0 < t \le \frac{1}{1 + L}$,
   which can oscillate when $t$ is small (e.g. $h(x) = -2x$ on $[-1, 1]$ with $L = 2$ and
   $t = 1/3$ gives $x_{n+1} = -x_n$); formalized with `IsKrasnoselskiiMeanSeq`
   ($x_{n+1} = (1 - t) x_n + t h(x_n)$), matching Lemma 2.1–Corollary 2.1 and the proof of
   Theorem 2.2.
3. **Theorem 2.1**: Omits the step-size bound $0 < t \le \frac{1}{1 + L}$
   (e.g. $h(x) = -x$, $L = 1$, $t = 1$ oscillates) and writes $n \ge 1$ instead of $n \ge 0$ in
   Equation (7).
4. **Corollary 2.1**: Omits $0 < t \le \frac{1}{1 + L}$, writes $n \ge 1$ instead of $n \ge 0$ in
   Equation (8), places $e \in \mathbb{R}$ outside $[a, b]$, evaluates $h(x_n)$ unconditionally
   once $x_n$ leaves $[a, b]$, and adds superfluous $a, b > 0$; formalized with $a < b$,
   $e \in [a, b]$, $0 < t \le \frac{1}{1 + L}$, and guarded recurrence step
   $x_n \in [a, b] \to \dots$.
5. **Remark 2.1**: Claims all results extend to the lower-Lipschitz condition
   $\frac{h(x) - h(y)}{x - y} \ge -L$ without assuming continuity; formalized in the continuous
   lower-Lipschitz generalization (`ContinuousOn`/`Continuous`), as discontinuous monotone maps
   can converge to a non-fixed point (`not_tendsto_fixedPt_of_not_continuousOn`).
-/

@[expose] public section

namespace Papers.arxiv_2209_03247

open Filter Set
open scoped Topology NNReal

section Definitions

/-- A real-valued function $h : \mathbb{R} \to \mathbb{R}$ is $L$-Lipschitz on $[a, b]$ if
$L > 0$ and $|h(x) - h(y)| \le L |x - y|$ for all $x, y \in [a, b]$. -/
def IsRealLipschitzOnIcc (L a b : ℝ) (h : ℝ → ℝ) : Prop :=
  0 < L ∧ ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |h x - h y| ≤ L * |x - y|

/-- Definitional equality for `IsRealLipschitzOnIcc`. -/
theorem isRealLipschitzOnIcc_def (L a b : ℝ) (h : ℝ → ℝ) :
    IsRealLipschitzOnIcc L a b h =
      (0 < L ∧ ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |h x - h y| ≤ L * |x - y|) := rfl

/-- Characterization of `IsRealLipschitzOnIcc` in terms of positivity of $L$ and the Lipschitz
bound $|h(x) - h(y)| \le L |x - y|$ on $[a, b]$. -/
@[simp, grind =]
theorem isRealLipschitzOnIcc_iff {L a b : ℝ} {h : ℝ → ℝ} :
    IsRealLipschitzOnIcc L a b h ↔
      0 < L ∧ ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |h x - h y| ≤ L * |x - y| := Iff.rfl

/-- Equivalence between `IsRealLipschitzOnIcc` and `LipschitzOnWith` on $[a, b]$ with a positive
real Lipschitz constant. -/
theorem isRealLipschitzOnIcc_iff_lipschitzOnWith {L a b : ℝ} {h : ℝ → ℝ} :
    IsRealLipschitzOnIcc L a b h ↔ 0 < L ∧ LipschitzOnWith (Real.toNNReal L) h (Set.Icc a b) := by
  refine ⟨fun ⟨hL, hlip⟩ ↦ ⟨hL, ?_⟩, fun ⟨hL, hlip⟩ ↦ ⟨hL, ?_⟩⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    simpa [Real.dist_eq, Real.coe_toNNReal L hL.le] using hlip x hx y hy
  · intro x hx y hy
    simpa [Real.dist_eq, Real.coe_toNNReal L hL.le] using hlip.dist_le_mul x hx y hy

/-- Extract `LipschitzOnWith` on $[a, b]$ from `IsRealLipschitzOnIcc`. -/
theorem IsRealLipschitzOnIcc.lipschitzOnWith {L a b : ℝ} {h : ℝ → ℝ}
    (hh : IsRealLipschitzOnIcc L a b h) : LipschitzOnWith (Real.toNNReal L) h (Set.Icc a b) :=
  (isRealLipschitzOnIcc_iff_lipschitzOnWith.mp hh).2

/-- Every $L$-Lipschitz real function on $[a, b]$ is $L$-lower Lipschitz on $[a, b]$. -/
theorem IsRealLipschitzOnIcc.isLowerLipschitzOn {L a b : ℝ} {h : ℝ → ℝ}
    (hh : IsRealLipschitzOnIcc L a b h) : IsLowerLipschitzOn L (Set.Icc a b) h := by
  have hll := hh.lipschitzOnWith.isLowerLipschitzOn
  rwa [Real.coe_toNNReal L hh.1.le] at hll

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ in a real vector space is a Krasnoselskii sequence for
$h : E \to E$ and weight $t \in \mathbb{R}$ if $x_{n + 1} = t x_n + (1 - t) h(x_n)$ for all
$n \in \mathbb{N}$. -/
def IsKrasnoselskiiSeq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : E → E) (t : ℝ) (x : ℕ → E) : Prop :=
  ∀ n, x (n + 1) = t • x n + (1 - t) • h (x n)

/-- Definitional equality for `IsKrasnoselskiiSeq`. -/
theorem isKrasnoselskiiSeq_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : E → E) (t : ℝ) (x : ℕ → E) :
    IsKrasnoselskiiSeq h t x = (∀ n, x (n + 1) = t • x n + (1 - t) • h (x n)) := rfl

/-- Pointwise recurrence characterization of `IsKrasnoselskiiSeq`. -/
@[simp, grind =]
theorem isKrasnoselskiiSeq_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → E} {t : ℝ} {x : ℕ → E} :
    IsKrasnoselskiiSeq h t x ↔ ∀ n, x (n + 1) = t • x n + (1 - t) • h (x n) := Iff.rfl

/-- Any Krasnoselskii sequence $x_{n+1} = t x_n + (1 - t) h(x_n)$ equals the $n$-th Picard iterate
of `krasnoselskiiAvg (1 - t) h` starting at $x_0$. -/
theorem isKrasnoselskiiSeq_eq_iterate {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → E} {t : ℝ} {x : ℕ → E} (hx : IsKrasnoselskiiSeq h t x) (n : ℕ) :
    x n = (krasnoselskiiAvg (1 - t) h)^[n] (x 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hx n, Function.iterate_succ_apply', krasnoselskiiAvg_apply, sub_sub_cancel, ih]

/-- A real sequence $(x_n)_{n \in \mathbb{N}}$ is a Krasnoselskii mean sequence for
$h : \mathbb{R} \to \mathbb{R}$ and step size $t \in \mathbb{R}$ if
$x_{n + 1} = (1 - t) x_n + t h(x_n)$ for all $n \in \mathbb{N}$. -/
def IsKrasnoselskiiMeanSeq (h : ℝ → ℝ) (t : ℝ) (x : ℕ → ℝ) : Prop :=
  ∀ n, x (n + 1) = (1 - t) * x n + t * h (x n)

/-- Definitional equality for `IsKrasnoselskiiMeanSeq`. -/
theorem isKrasnoselskiiMeanSeq_def (h : ℝ → ℝ) (t : ℝ) (x : ℕ → ℝ) :
    IsKrasnoselskiiMeanSeq h t x = (∀ n, x (n + 1) = (1 - t) * x n + t * h (x n)) := rfl

/-- Pointwise recurrence characterization of `IsKrasnoselskiiMeanSeq`. -/
@[simp, grind =]
theorem isKrasnoselskiiMeanSeq_iff {h : ℝ → ℝ} {t : ℝ} {x : ℕ → ℝ} :
    IsKrasnoselskiiMeanSeq h t x ↔ ∀ n, x (n + 1) = (1 - t) * x n + t * h (x n) := Iff.rfl

/-- Any Krasnoselskii mean sequence $x_{n+1} = (1 - t) x_n + t h(x_n)$ equals the $n$-th Picard
iterate of `krasnoselskiiAvg t h` starting at $x_0$. -/
theorem isKrasnoselskiiMeanSeq_eq_iterate {h : ℝ → ℝ} {t : ℝ} {x : ℕ → ℝ}
    (hx : IsKrasnoselskiiMeanSeq h t x) (n : ℕ) :
    x n = (krasnoselskiiAvg t h)^[n] (x 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [hx n, Function.iterate_succ_apply', krasnoselskiiAvg_apply, smul_eq_mul, ih]

end Definitions

section Section1

/-- Krasnoselskii's fixed-point theorem on a compact convex subset $A$ of a uniformly convex real
Banach space $E$: for any nonexpansive self-map $h : A \to A$, $t \in (0, 1)$, and $x_0 \in A$,
the Krasnoselskii sequence $x_{n + 1} = t x_n + (1 - t) h(x_n)$ converges strongly to a fixed
point of $h$ in $A$. -/
theorem krasnoselskii_thm_compact_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] [CompleteSpace E] {A : Set E} (hAcomp : IsCompact A)
    (hAconv : Convex ℝ A) {h : E → E} (hmaps : Set.MapsTo h A A)
    (hnonexp : IsNonexpansiveOn A h) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {x : ℕ → E}
    (hx0 : x 0 ∈ A) (hx : IsKrasnoselskiiSeq h t x) :
    ∃ p ∈ fixedPointsOn A h, Filter.Tendsto x Filter.atTop (nhds p) := by
  have ht' : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩
  obtain ⟨p, hp, htend⟩ :=
    hnonexp.exists_fixedPoint_tendsto_krasnoselskiiAvg_of_isDemicompactOn
      hAcomp.isBounded hAcomp.isClosed hAconv hmaps (hAcomp.isDemicompactOn h) ht' hx0
  exact ⟨p, hp, htend.congr fun n ↦ (isKrasnoselskiiSeq_eq_iterate hx n).symm⟩

/-- Midpoint Krasnoselskii convergence on $[a, c]$ for a function continuous on $[a, c]$ and
differentiable on $(a, c)$ with $h'(x) \ge -1$, $h(x) > x$ on $[a, c)$, and fixed point $h(c) = c$
(necessarily unique in $[a, c]$). -/
theorem khandani_khojasteh_th1 {a c : ℝ} {h : ℝ → ℝ} (hac : a < c)
    (hc : ContinuousOn h (Set.Icc a c)) (hd : DifferentiableOn ℝ h (Set.Ioo a c))
    (hderiv : ∀ x ∈ Set.Ioo a c, -1 ≤ deriv h x) (hgt : ∀ x ∈ Set.Ico a c, x < h x)
    (hfc : h c = c) {x : ℕ → ℝ} (hx0 : x 0 ∈ Set.Ico a c)
    (hx : ∀ n, x (n + 1) = (x n + h (x n)) / 2) :
    Filter.Tendsto x Filter.atTop (nhds c) := by
  have hseq : IsKrasnoselskiiMeanSeq h (1 / 2) x := fun n ↦ by rw [hx n]; ring
  have htend := (tendsto_krasnoselskiiAvg_half_Icc_left hac hc hd hderiv hgt hfc
    (Ico_subset_Icc_self hx0)).2
  exact htend.congr fun n ↦ (isKrasnoselskiiMeanSeq_eq_iterate hseq n).symm

/-- Midpoint Krasnoselskii convergence on $[c, b]$ for a function continuous on $[c, b]$ and
differentiable on $(c, b)$ with $h'(x) \ge -1$, $h(x) < x$ on $(c, b]$, and fixed point $h(c) = c$
(necessarily unique in $[c, b]$). -/
theorem khandani_khojasteh_th2 {c b : ℝ} {h : ℝ → ℝ} (hcb : c < b)
    (hc : ContinuousOn h (Set.Icc c b)) (hd : DifferentiableOn ℝ h (Set.Ioo c b))
    (hderiv : ∀ x ∈ Set.Ioo c b, -1 ≤ deriv h x) (hlt : ∀ x ∈ Set.Ioc c b, h x < x)
    (hfc : h c = c) {x : ℕ → ℝ} (hx0 : x 0 ∈ Set.Ioc c b)
    (hx : ∀ n, x (n + 1) = (x n + h (x n)) / 2) :
    Filter.Tendsto x Filter.atTop (nhds c) := by
  have hseq : IsKrasnoselskiiMeanSeq h (1 / 2) x := fun n ↦ by rw [hx n]; ring
  have htend := (tendsto_krasnoselskiiAvg_half_Icc_right hcb hc hd hderiv hlt hfc
    (Ioc_subset_Icc_self hx0)).2
  exact htend.congr fun n ↦ (isKrasnoselskiiMeanSeq_eq_iterate hseq n).symm

end Section1

section Section2

/-- Continuous lower-Lipschitz left-endpoint convergence on $[a, c]$: if $h$ is continuous and
$L$-lower Lipschitz on $[a, c]$ ($L \ge 0$), satisfies $x < h(x)$ on $[a, c)$ and $h(c) = c$
(necessarily the unique fixed point in $[a, c]$), then for every $0 < t \le \frac{1}{1 + L}$ and
$x_0 \in [a, c]$, the Krasnoselskii mean sequence $(x_n)$ increases monotonically to $c$. -/
theorem lemma_2_1_lower_lipschitz {L a c t : ℝ} {h : ℝ → ℝ} (hL : 0 ≤ L) (hac : a < c)
    (hc : ContinuousOn h (Set.Icc a c)) (hll : IsLowerLipschitzOn L (Set.Icc a c) h)
    (hgt : ∀ x ∈ Set.Ico a c, x < h x) (hfc : h c = c) (ht0 : 0 < t) (htL : t ≤ 1 / (1 + L))
    {x : ℕ → ℝ} (hx0 : x 0 ∈ Set.Icc a c) (hx : IsKrasnoselskiiMeanSeq h t x) :
    Monotone x ∧ Filter.Tendsto x Filter.atTop (nhds c) := by
  obtain ⟨hmono, htend⟩ := tendsto_krasnoselskiiAvg_Icc_left_of_isLowerLipschitzOn hL hac hc hll
    hgt hfc ht0 htL hx0
  have heq : x = fun n ↦ (krasnoselskiiAvg t h)^[n] (x 0) :=
    funext (isKrasnoselskiiMeanSeq_eq_iterate hx)
  exact heq ▸ ⟨hmono, htend⟩

/-- Lipschitz left-endpoint convergence on $[a, c]$: if $h$ is $L$-Lipschitz on $[a, c]$, satisfies
$x < h(x)$ on $[a, c)$, and $h(c) = c$, then for every $0 < t \le \frac{1}{1 + L}$ and
$x_0 \in [a, c]$, the Krasnoselskii mean sequence $(x_n)$ increases monotonically to $c$. -/
theorem lemma_2_1_lipschitz {L a c t : ℝ} {h : ℝ → ℝ} (hac : a < c)
    (hlip : IsRealLipschitzOnIcc L a c h) (hgt : ∀ x ∈ Set.Ico a c, x < h x) (hfc : h c = c)
    (ht0 : 0 < t) (htL : t ≤ 1 / (1 + L)) {x : ℕ → ℝ} (hx0 : x 0 ∈ Set.Icc a c)
    (hx : IsKrasnoselskiiMeanSeq h t x) :
    Monotone x ∧ Filter.Tendsto x Filter.atTop (nhds c) :=
  lemma_2_1_lower_lipschitz hlip.1.le hac hlip.lipschitzOnWith.continuousOn
    hlip.isLowerLipschitzOn hgt hfc ht0 htL hx0 hx

/-- Continuous lower-Lipschitz right-endpoint convergence on $[c, b]$: if $h$ is continuous and
$L$-lower Lipschitz on $[c, b]$ ($L \ge 0$), satisfies $h(x) < x$ on $(c, b]$ and $h(c) = c$
(necessarily the unique fixed point in $[c, b]$), then for every $0 < t \le \frac{1}{1 + L}$ and
$x_0 \in [c, b]$, the Krasnoselskii mean sequence $(x_n)$ decreases monotonically to $c$. -/
theorem lemma_2_2_lower_lipschitz {L c b t : ℝ} {h : ℝ → ℝ} (hL : 0 ≤ L) (hcb : c < b)
    (hc : ContinuousOn h (Set.Icc c b)) (hll : IsLowerLipschitzOn L (Set.Icc c b) h)
    (hlt : ∀ x ∈ Set.Ioc c b, h x < x) (hfc : h c = c) (ht0 : 0 < t) (htL : t ≤ 1 / (1 + L))
    {x : ℕ → ℝ} (hx0 : x 0 ∈ Set.Icc c b) (hx : IsKrasnoselskiiMeanSeq h t x) :
    Antitone x ∧ Filter.Tendsto x Filter.atTop (nhds c) := by
  obtain ⟨hanti, htend⟩ := tendsto_krasnoselskiiAvg_Icc_right_of_isLowerLipschitzOn hL hcb hc hll
    hlt hfc ht0 htL hx0
  have heq : x = fun n ↦ (krasnoselskiiAvg t h)^[n] (x 0) :=
    funext (isKrasnoselskiiMeanSeq_eq_iterate hx)
  exact heq ▸ ⟨hanti, htend⟩

/-- Lipschitz right-endpoint convergence on $[c, b]$: if $h$ is $L$-Lipschitz on $[c, b]$,
satisfies $h(x) < x$ on $(c, b]$, and $h(c) = c$, then for every $0 < t \le \frac{1}{1 + L}$ and
$x_0 \in [c, b]$, the Krasnoselskii mean sequence $(x_n)$ decreases monotonically to $c$. -/
theorem lemma_2_2_lipschitz {L c b t : ℝ} {h : ℝ → ℝ} (hcb : c < b)
    (hlip : IsRealLipschitzOnIcc L c b h) (hlt : ∀ x ∈ Set.Ioc c b, h x < x) (hfc : h c = c)
    (ht0 : 0 < t) (htL : t ≤ 1 / (1 + L)) {x : ℕ → ℝ} (hx0 : x 0 ∈ Set.Icc c b)
    (hx : IsKrasnoselskiiMeanSeq h t x) :
    Antitone x ∧ Filter.Tendsto x Filter.atTop (nhds c) :=
  lemma_2_2_lower_lipschitz hlip.1.le hcb hlip.lipschitzOnWith.continuousOn
    hlip.isLowerLipschitzOn hlt hfc ht0 htL hx0 hx

/-- Global dichotomy on $\mathbb{R}$ (continuous lower-Lipschitz form): for a continuous
$L$-lower Lipschitz self-map $h : \mathbb{R} \to \mathbb{R}$ ($L \ge 0$), $0 < t \le \frac{1}{1+L}$,
and $e \in \mathbb{R}$, the Krasnoselskii mean sequence from $x_0 = e$ is monotone or antitone
and either converges to a fixed point of $h$ or diverges to $+\infty$ or $-\infty$. -/
theorem thm_2_3_real_dichotomy_lower_lipschitz {L t : ℝ} {h : ℝ → ℝ} (hL : 0 ≤ L)
    (hc : Continuous h) (hll : IsLowerLipschitzOn L Set.univ h) (ht0 : 0 < t)
    (htL : t ≤ 1 / (1 + L)) (e : ℝ) {x : ℕ → ℝ} (hx0 : x 0 = e)
    (hx : IsKrasnoselskiiMeanSeq h t x) :
    (Monotone x ∨ Antitone x) ∧
      ((∃ c, h c = c ∧ Filter.Tendsto x Filter.atTop (nhds c)) ∨
        Filter.Tendsto x Filter.atTop Filter.atTop ∨
        Filter.Tendsto x Filter.atTop Filter.atBot) := by
  have heq : x = fun n ↦ (krasnoselskiiAvg t h)^[n] e := by
    ext n; rw [isKrasnoselskiiMeanSeq_eq_iterate hx n, hx0]
  rw [heq]
  exact krasnoselskiiAvg_real_dichotomy_of_isLowerLipschitzOn hL hc hll ht0 htL e

/-- Global dichotomy on $\mathbb{R}$ (Lipschitz form): for an $L$-Lipschitz self-map
$h : \mathbb{R} \to \mathbb{R}$ ($L > 0$), $0 < t \le \frac{1}{1 + L}$, and $e \in \mathbb{R}$,
the Krasnoselskii mean sequence from $x_0 = e$ is monotone or antitone and either converges to a
fixed point of $h$ or diverges to $+\infty$ or $-\infty$. -/
theorem thm_2_3_real_dichotomy_lipschitz {L t : ℝ} {h : ℝ → ℝ} (hL : 0 < L)
    (hlip : ∀ u v : ℝ, |h u - h v| ≤ L * |u - v|) (ht0 : 0 < t) (htL : t ≤ 1 / (1 + L))
    (e : ℝ) {x : ℕ → ℝ} (hx0 : x 0 = e) (hx : IsKrasnoselskiiMeanSeq h t x) :
    (Monotone x ∨ Antitone x) ∧
      ((∃ c, h c = c ∧ Filter.Tendsto x Filter.atTop (nhds c)) ∨
        Filter.Tendsto x Filter.atTop Filter.atTop ∨
        Filter.Tendsto x Filter.atTop Filter.atBot) := by
  have hLip : LipschitzWith (Real.toNNReal L) h :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa [Real.dist_eq, Real.coe_toNNReal L hL.le] using hlip u v
  have hll := (lipschitzOnWith_univ.mpr hLip).isLowerLipschitzOn
  rw [Real.coe_toNNReal L hL.le] at hll
  exact thm_2_3_real_dichotomy_lower_lipschitz hL.le hLip.continuous hll ht0 htL e hx0 hx

/-- Compact-interval dichotomy on $[a, b]$ (continuous lower-Lipschitz form): any partial
Krasnoselskii mean trajectory starting at $e \in [a, b]$ either remains in $[a, b]$ and converges
monotonically to a fixed point $c \in [a, b]$, or exits $[a, b]$ at some step $N + 1$ along a
strictly monotone or strictly antitone prefix. -/
theorem cor_2_1_Icc_dichotomy_lower_lipschitz {L a b t e : ℝ} {h : ℝ → ℝ} (hL : 0 ≤ L)
    (hc : ContinuousOn h (Set.Icc a b))
    (hll : IsLowerLipschitzOn L (Set.Icc a b) h) (ht0 : 0 < t) (htL : t ≤ 1 / (1 + L))
    (he : e ∈ Set.Icc a b) (x : ℕ → ℝ) (hx0 : x 0 = e)
    (hxstep : ∀ n, x n ∈ Set.Icc a b → x (n + 1) = (1 - t) * x n + t * h (x n)) :
    ((∀ n, x n ∈ Set.Icc a b) ∧ (Monotone x ∨ Antitone x) ∧
        ∃ c ∈ Set.Icc a b, h c = c ∧ Filter.Tendsto x Filter.atTop (nhds c)) ∨
      (∃ N : ℕ, (∀ k ≤ N, x k ∈ Set.Icc a b) ∧ x (N + 1) ∉ Set.Icc a b ∧
        (StrictMonoOn x (Set.Iic (N + 1)) ∨ StrictAntiOn x (Set.Iic (N + 1)))) := by
  refine krasnoselskiiAvg_Icc_dichotomy_of_isLowerLipschitzOn hL hc hll ht0 htL he x hx0
      fun n hn ↦ ?_
  rw [krasnoselskiiAvg_apply, smul_eq_mul]
  exact hxstep n hn

/-- Compact-interval dichotomy on $[a, b]$ (Lipschitz form): any partial Krasnoselskii mean
trajectory of an $L$-Lipschitz map $h$ on $[a, b]$ ($0 < t \le \frac{1}{1 + L}$) starting at
$e \in [a, b]$ either remains in $[a, b]$ and converges monotonically to a fixed point in $[a, b]$,
or exits $[a, b]$ at some step $N + 1$ along a strictly monotone or strictly antitone prefix. -/
theorem cor_2_1_Icc_dichotomy_lipschitz {L a b t e : ℝ} {h : ℝ → ℝ}
    (hlip : IsRealLipschitzOnIcc L a b h) (ht0 : 0 < t) (htL : t ≤ 1 / (1 + L))
    (he : e ∈ Set.Icc a b) (x : ℕ → ℝ) (hx0 : x 0 = e)
    (hxstep : ∀ n, x n ∈ Set.Icc a b → x (n + 1) = (1 - t) * x n + t * h (x n)) :
    ((∀ n, x n ∈ Set.Icc a b) ∧ (Monotone x ∨ Antitone x) ∧
        ∃ c ∈ Set.Icc a b, h c = c ∧ Filter.Tendsto x Filter.atTop (nhds c)) ∨
      (∃ N : ℕ, (∀ k ≤ N, x k ∈ Set.Icc a b) ∧ x (N + 1) ∉ Set.Icc a b ∧
        (StrictMonoOn x (Set.Iic (N + 1)) ∨ StrictAntiOn x (Set.Iic (N + 1)))) :=
  cor_2_1_Icc_dichotomy_lower_lipschitz hlip.1.le hlip.lipschitzOnWith.continuousOn
    hlip.isLowerLipschitzOn ht0 htL he x hx0 hxstep

/-- Hillam's fixed-point theorem (continuous lower-Lipschitz form): if $h$ maps $[a, b]$ into
$[a, b]$, is continuous and $L$-lower Lipschitz on $[a, b]$ ($L \ge 0$), and
$0 < t \le \frac{1}{1 + L}$, then every Krasnoselskii mean sequence starting in $[a, b]$ converges
monotonically to a fixed point of $h$ in $[a, b]$. -/
theorem hillam_thm_lower_lipschitz {L a b t : ℝ} {h : ℝ → ℝ} (hL : 0 ≤ L)
    (hmaps : Set.MapsTo h (Set.Icc a b) (Set.Icc a b)) (hc : ContinuousOn h (Set.Icc a b))
    (hll : IsLowerLipschitzOn L (Set.Icc a b) h) (ht0 : 0 < t) (htL : t ≤ 1 / (1 + L))
    {x : ℕ → ℝ} (hx0 : x 0 ∈ Set.Icc a b) (hx : IsKrasnoselskiiMeanSeq h t x) :
    (Monotone x ∨ Antitone x) ∧
      ∃ c ∈ Set.Icc a b, h c = c ∧ Filter.Tendsto x Filter.atTop (nhds c) := by
  have heq : x = fun n ↦ (krasnoselskiiAvg t h)^[n] (x 0) :=
    funext (isKrasnoselskiiMeanSeq_eq_iterate hx)
  rw [heq]
  exact hillam_tendsto_krasnoselskiiAvg_of_isLowerLipschitzOn hL hmaps hc hll ht0 htL hx0

/-- Hillam's fixed-point theorem (Lipschitz form): if $h$ maps $[a, b]$ into $[a, b]$ and is
$L$-Lipschitz on $[a, b]$, then for every $0 < t \le \frac{1}{1 + L}$, every Krasnoselskii mean
sequence starting in $[a, b]$ converges monotonically to a fixed point of $h$ in $[a, b]$. -/
theorem hillam_thm_lipschitz {L a b t : ℝ} {h : ℝ → ℝ}
    (hmaps : Set.MapsTo h (Set.Icc a b) (Set.Icc a b)) (hlip : IsRealLipschitzOnIcc L a b h)
    (ht0 : 0 < t) (htL : t ≤ 1 / (1 + L)) {x : ℕ → ℝ} (hx0 : x 0 ∈ Set.Icc a b)
    (hx : IsKrasnoselskiiMeanSeq h t x) :
    (Monotone x ∨ Antitone x) ∧
      ∃ c ∈ Set.Icc a b, h c = c ∧ Filter.Tendsto x Filter.atTop (nhds c) :=
  hillam_thm_lower_lipschitz hlip.1.le hmaps hlip.lipschitzOnWith.continuousOn
    hlip.isLowerLipschitzOn ht0 htL hx0 hx

end Section2

section Witnesses

/-- Intended-domain witness for non-self interval convergence: $h(x) = 6 - 2x$ is $2$-Lipschitz
on $[0, 2]$ and fails self-mapping ($h(0) = 6 > 2$), yet its Krasnoselskii mean sequence with
$t = 1/3$ starting at $x_0 = 0$ increases monotonically to the unique fixed point $2$. -/
theorem witness_lemma_2_1_non_self :
    let h : ℝ → ℝ := fun x ↦ 6 - 2 * x
    let x : ℕ → ℝ := fun n ↦ (krasnoselskiiAvg (1 / 3 : ℝ) h)^[n] 0
    IsRealLipschitzOnIcc 2 0 2 h ∧ ¬ Set.MapsTo h (Set.Icc 0 2) (Set.Icc 0 2) ∧
      IsKrasnoselskiiMeanSeq h (1 / 3) x ∧ Monotone x ∧
      Filter.Tendsto x Filter.atTop (nhds 2) := by
  intro h x
  have hlip : IsRealLipschitzOnIcc 2 0 2 h := by
    refine ⟨by norm_num, fun u _ v _ ↦ ?_⟩
    rw [show h u - h v = -2 * (u - v) by dsimp [h]; ring, abs_mul]
    norm_num
  have hnmaps : ¬ Set.MapsTo h (Set.Icc 0 2) (Set.Icc 0 2) := by
    intro hm
    have h0 := hm (by norm_num : (0 : ℝ) ∈ Set.Icc 0 2)
    norm_num [h] at h0
  have hxseq : IsKrasnoselskiiMeanSeq h (1 / 3) x := fun n ↦ by
    change (krasnoselskiiAvg (1 / 3 : ℝ) h)^[n + 1] 0 =
      (1 - 1 / 3 : ℝ) * (krasnoselskiiAvg (1 / 3 : ℝ) h)^[n] 0 +
        (1 / 3 : ℝ) * h ((krasnoselskiiAvg (1 / 3 : ℝ) h)^[n] 0)
    rw [Function.iterate_succ_apply', krasnoselskiiAvg_apply, smul_eq_mul, smul_eq_mul]
  have hx0_mem : x 0 ∈ Set.Icc 0 2 := by
    change (krasnoselskiiAvg (1 / 3 : ℝ) h)^[0] 0 ∈ Set.Icc 0 2
    rw [Function.iterate_zero_apply]
    norm_num
  have hconv : Monotone x ∧ Filter.Tendsto x Filter.atTop (nhds 2) :=
    lemma_2_1_lipschitz (a := 0) (c := 2) (t := 1 / 3) (by norm_num) hlip
      (fun u hu ↦ by dsimp [h]; linarith [hu.2]) (by norm_num [h])
      (by norm_num) (by norm_num) hx0_mem hxseq
  exact ⟨hlip, hnmaps, hxseq, hconv.1, hconv.2⟩

/-- Intended-domain witness for the global dichotomy on $\mathbb{R}$: $h(x) = -2x$ is
$2$-Lipschitz on $\mathbb{R}$ (and not nonexpansive), and its Krasnoselskii mean sequence with
$t = 1/3$ from $e = 1$ decreases monotonically to the fixed point $0$. -/
theorem witness_thm_2_3_oscillating :
    let h : ℝ → ℝ := fun x ↦ -2 * x
    let x : ℕ → ℝ := fun n ↦ (krasnoselskiiAvg (1 / 3 : ℝ) h)^[n] 1
    (∀ u v : ℝ, |h u - h v| ≤ 2 * |u - v|) ∧
      IsKrasnoselskiiMeanSeq h (1 / 3) x ∧ x 0 = 1 ∧ Antitone x ∧
      h 0 = 0 ∧ Filter.Tendsto x Filter.atTop (nhds 0) := by
  intro h x
  have hlip : ∀ u v : ℝ, |h u - h v| ≤ 2 * |u - v| := fun u v ↦ by
    rw [show h u - h v = -2 * (u - v) by dsimp [h]; ring, abs_mul]
    norm_num
  have hxseq : IsKrasnoselskiiMeanSeq h (1 / 3) x := fun n ↦ by
    change (krasnoselskiiAvg (1 / 3 : ℝ) h)^[n + 1] 1 =
      (1 - 1 / 3 : ℝ) * (krasnoselskiiAvg (1 / 3 : ℝ) h)^[n] 1 +
        (1 / 3 : ℝ) * h ((krasnoselskiiAvg (1 / 3 : ℝ) h)^[n] 1)
    rw [Function.iterate_succ_apply', krasnoselskiiAvg_apply, smul_eq_mul, smul_eq_mul]
  have hx0 : x 0 = 1 := Function.iterate_zero_apply _ 1
  have hx1 : x 1 = 0 := by
    rw [hxseq 0, hx0]
    norm_num [h]
  have hdich := thm_2_3_real_dichotomy_lipschitz (L := 2) (t := 1 / 3) (by norm_num) hlip
    (by norm_num) (by norm_num) 1 hx0 hxseq
  have hanti : Antitone x := hdich.1.resolve_left fun hm ↦ by
    have hle := hm (Nat.zero_le 1)
    rw [hx0, hx1] at hle
    norm_num at hle
  have htend0 : Filter.Tendsto x Filter.atTop (nhds 0) := by
    have h0 : ∀ n, x (n + 1) = 0 := fun n ↦ by
      induction n with
      | zero => exact hx1
      | succ k ih => rw [hxseq (k + 1), ih]; norm_num [h]
    rcases hdich.2 with ⟨c, hfc, htend⟩ | htop | hbot
    · have hc0 : c = 0 := by dsimp [h] at hfc; linarith
      exact hc0 ▸ htend
    · obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp htop) 1
      have hge := hN (N + 1) (Nat.le_succ N)
      rw [h0 N] at hge
      norm_num at hge
    · obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atBot.mp hbot) (-1)
      have hle := hN (N + 1) (Nat.le_succ N)
      rw [h0 N] at hle
      norm_num at hle
  exact ⟨hlip, hxseq, hx0, hanti, by norm_num [h], htend0⟩

/-- Intended-domain witness for the exit branch on $[1, 2]$: for $h(x) = x + 1$, $t = 1/2$, and
$e = 1$, the Krasnoselskii mean sequence stays in $[1, 2]$ through $N = 2$ and strictly increases
until exiting $[1, 2]$ at step $3$ ($x_3 = 5/2$). -/
theorem witness_cor_2_1_exit :
    let h : ℝ → ℝ := fun x ↦ x + 1
    let x : ℕ → ℝ := fun n ↦ (krasnoselskiiAvg (1 / 2 : ℝ) h)^[n] 1
    IsRealLipschitzOnIcc 1 1 2 h ∧ IsKrasnoselskiiMeanSeq h (1 / 2) x ∧
      (∀ k ≤ 2, x k ∈ Set.Icc 1 2) ∧ x (2 + 1) ∉ Set.Icc 1 2 ∧
      StrictMonoOn x (Set.Iic (2 + 1)) := by
  intro h x
  have hlip : IsRealLipschitzOnIcc 1 1 2 h := by
    refine ⟨by norm_num, fun u _ v _ ↦ ?_⟩
    rw [show h u - h v = u - v by dsimp [h]; ring, one_mul]
  have hxseq : IsKrasnoselskiiMeanSeq h (1 / 2) x := fun n ↦ by
    change (krasnoselskiiAvg (1 / 2 : ℝ) h)^[n + 1] 1 =
      (1 - 1 / 2 : ℝ) * (krasnoselskiiAvg (1 / 2 : ℝ) h)^[n] 1 +
        (1 / 2 : ℝ) * h ((krasnoselskiiAvg (1 / 2 : ℝ) h)^[n] 1)
    rw [Function.iterate_succ_apply', krasnoselskiiAvg_apply, smul_eq_mul, smul_eq_mul]
  have hx0 : x 0 = 1 := Function.iterate_zero_apply _ 1
  have hx1 : x 1 = 3 / 2 := by rw [hxseq 0, hx0]; norm_num [h]
  have hx2 : x 2 = 2 := by rw [hxseq 1, hx1]; norm_num [h]
  have hx3 : x 3 = 5 / 2 := by rw [hxseq 2, hx2]; norm_num [h]
  have hk2 : ∀ k ≤ 2, x k ∈ Set.Icc 1 2 := fun k hk ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · rw [hx0]; norm_num
    · rw [hx1]; norm_num
    · rw [hx2]; norm_num
  have hx3_out : x (2 + 1) ∉ Set.Icc 1 2 := by rw [hx3]; norm_num
  have hdich := cor_2_1_Icc_dichotomy_lipschitz (a := 1) (b := 2) (t := 1 / 2) (e := 1)
    hlip (by norm_num) (by norm_num) (by norm_num) x hx0 fun n _ ↦ hxseq n
  have hstrict : StrictMonoOn x (Set.Iic (2 + 1)) := by
    rcases hdich with ⟨hall, _⟩ | ⟨N, hleN, hN1, hmono | hanti⟩
    · exact absurd (hall 3) hx3_out
    · have hN2 : N = 2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hN1 (hk2 (N + 1) (by omega))
        · exact hx3_out (hleN 3 (by omega))
      subst hN2
      exact hmono
    · have h01 := hanti (by norm_num : (0 : ℕ) ∈ Set.Iic (N + 1))
        (by norm_num : (1 : ℕ) ∈ Set.Iic (N + 1)) (by norm_num)
      rw [hx0, hx1] at h01
      norm_num at h01
  exact ⟨hlip, hxseq, hk2, hx3_out, hstrict⟩

end Witnesses

end Papers.arxiv_2209_03247
