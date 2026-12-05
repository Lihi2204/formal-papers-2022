module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Gamal, Fu-Gui Shi, "Existence and
   uniqueness of fixed point on closed ball in multiplicative $\mathbf{G}_\mathcal{M}-$metric
   space", arXiv:2206.06345 (v1), https://arxiv.org/abs/2206.06345. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.MultiplicativeMetric
public import PaperLib.Topology.MetricSpace.MultiplicativeGMetric

import Mathlib.Tactic

/-!
# Preliminaries on Multiplicative Metric and Multiplicative $G_{\mathcal{M}}$-Metric Spaces

This module formalizes Section 2 ("Preliminary") of Mohamed Gamal and Fu-Gui Shi,
*"Existence and uniqueness of fixed point on closed ball in multiplicative
$\mathbf{G}_{\mathcal{M}}$-metric space"*, `arXiv:2206.06345v1`, under standard Lean axioms, by
recalling the paper-independent multiplicative metric and multiplicative $G_{\mathcal{M}}$-metric
foundations from `PaperLib.Topology.MetricSpace.MultiplicativeMetric` and
`PaperLib.Topology.MetricSpace.MultiplicativeGMetric`, and defining order comparability
(Definition 2.7).

## Source correspondence

- **Definition 2.1** (fixed point, line 76): represented directly by Mathlib's
  `Function.IsFixedPt` (`Function.IsFixedPt F x ↔ F x = x`).
- **Definition 2.2** (multiplicative metric space, lines 83–98):
  `IsMultiplicativeMetric`, `closedMulBall`, `MulConvergesTo`, `IsMulCauchySeq`, `IsMulComplete`,
  `mulMetricOfMetric`.
- **Definition 2.3** (multiplicative $G_{\mathcal{M}}$-metric space, lines 101–118):
  `IsMultiplicativeGMetric`, `isMustafaSimsGMetric_log`,
  `isMultiplicativeGMetric_exp_of_isMustafaSims`, `asymMulGMetric`.
- **Definition 2.4** (closed $G_{\mathcal{M}}$-ball, lines 121–124): `closedGBall`,
  `center_mem_closedGBall`, `closedGBall_eq_empty_of_lt_one`, `closedGBall_mono`.
- **Example 2.5** (lines 128–132): `mulGMetricOfMulMetric`,
  `isMultiplicativeGMetric_mulGMetricOfMulMetric`.
- **Example 2.6** (lines 135–139) and multiplicative-metric bridges (line 425):
  `mulGMetricOfMetric`, `isMultiplicativeGMetric_mulGMetricOfMetric`, `maxMulGMetric`,
  `isMultiplicativeGMetric_maxMulGMetric`, `inducedMulMetric`,
  `isMultiplicativeMetric_inducedMulMetric`.
- **Definition 2.7** (comparable elements in a poset, lines 143–145):
  `AreComparable`, `PairwiseComparableTriple`.
- **Proposition 2.8** (lines 149–160):
  (1) `eq_one_of_all_eq`, (2) `le_mul_three_same`, (3) `le_mul_pair`, (4) `pair_le_sq_swap`.
- **Lemma 2.9** (lines 163–167): `isGCauchySeq_of_gConvergesTo`.
- **Lemma 2.10** (lines 170–172): `gConvergesTo_iff_tendsto`, `gConvergesTo_iff_tendsto_right`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_06345

open Filter Set Metric GMetric
open scoped Topology

/-! ### Section 2 Recalls: Multiplicative Metric and $G_{\mathcal{M}}$-Metric Spaces -/

section Recalls

variable {X : Type*}

/-- Bashirov–Kurpinar–Özyapıcı multiplicative metric axioms (Definition 2.2). -/
abbrev IsMultiplicativeMetric {X : Type*} := Metric.IsMultiplicativeMetric (X := X)

/-- Closed multiplicative metric ball $\{x \in X \mid d(x_0, x) \le \gamma\}$. -/
abbrev closedMulBall {X : Type*} := Metric.closedMulBall (X := X)

/-- Sequential convergence in a multiplicative metric space. -/
abbrev MulConvergesTo {X : Type*} := Metric.MulConvergesTo (X := X)

/-- Multiplicative Cauchy sequence predicate. -/
abbrev IsMulCauchySeq {X : Type*} := Metric.IsMulCauchySeq (X := X)

/-- Sequential completeness of a multiplicative metric space. -/
abbrev IsMulComplete {X : Type*} := Metric.IsMulComplete (X := X)

/-- Canonical exponential multiplicative metric $\exp(\mathrm{dist}(x, y))$ on a metric space. -/
noncomputable abbrev mulMetricOfMetric {X : Type*} [MetricSpace X] :=
  Metric.mulMetricOfMetric (X := X)

/-- Nagpal–Kumar–Garg multiplicative $G_{\mathcal{M}}$-metric axioms (Definition 2.3). -/
abbrev IsMultiplicativeGMetric {X : Type*} := GMetric.IsMultiplicativeGMetric (X := X)

/-- Closed $G_{\mathcal{M}}$-ball $\{x \in X \mid G(x_0, x, x) \le \gamma\}$ (Definition 2.4). -/
abbrev closedGBall {X : Type*} := GMetric.closedMulGBall (X := X)

/-- Sequential convergence in a multiplicative $G_{\mathcal{M}}$-metric space. -/
abbrev GConvergesTo {X : Type*} := GMetric.MulGConvergesTo (X := X)

/-- Multiplicative $G_{\mathcal{M}}$-Cauchy sequence predicate. -/
abbrev IsGCauchySeq {X : Type*} := GMetric.IsMulGCauchySeq (X := X)

/-- Sequential completeness of a multiplicative $G_{\mathcal{M}}$-metric space. -/
abbrev IsGComplete {X : Type*} := GMetric.IsMulGComplete (X := X)

/-- Asymmetric multiplicative $G_{\mathcal{M}}$-metric witness on `Bool`. -/
noncomputable abbrev asymMulGMetric := GMetric.asymMulGMetric

/-- Product multiplicative $G_{\mathcal{M}}$-metric (Example 2.5). -/
abbrev mulGMetricOfMulMetric {X : Type*} := GMetric.mulGMetricOfMulMetric (X := X)

/-- Perimeter exponential multiplicative $G_{\mathcal{M}}$-metric (Example 2.6). -/
noncomputable abbrev mulGMetricOfMetric {X : Type*} [MetricSpace X] :=
  GMetric.mulGMetricOfMetric (X := X)

/-- Maximum multiplicative $G_{\mathcal{M}}$-metric induced by a multiplicative metric. -/
abbrev maxMulGMetric {X : Type*} := GMetric.maxMulGMetric (X := X)

/-- Multiplicative metric $d_G(x, y) = G(x, y, y) \cdot G(y, x, x)$ generated by $G$. -/
abbrev inducedMulMetric {X : Type*} := GMetric.inducedMulMetric (X := X)

/-- Example 2.5: every multiplicative metric induces a multiplicative $G_{\mathcal{M}}$-metric
via the triple product $d(x, y) \cdot d(y, z) \cdot d(z, x)$. -/
theorem isMultiplicativeGMetric_mulGMetricOfMulMetric {d : X → X → ℝ}
    (hd : IsMultiplicativeMetric d) : IsMultiplicativeGMetric (mulGMetricOfMulMetric d) :=
  GMetric.isMultiplicativeGMetric_mulGMetricOfMulMetric hd

/-- Example 2.6: every metric space induces a multiplicative $G_{\mathcal{M}}$-metric via
$\exp(\mathrm{dist}(x, y) + \mathrm{dist}(y, z) + \mathrm{dist}(z, x))$. -/
theorem isMultiplicativeGMetric_mulGMetricOfMetric [MetricSpace X] :
    IsMultiplicativeGMetric (mulGMetricOfMetric (X := X)) :=
  GMetric.isMultiplicativeGMetric_mulGMetricOfMetric

/-- Every multiplicative $G_{\mathcal{M}}$-metric generates a multiplicative metric (line 425). -/
theorem isMultiplicativeMetric_inducedMulMetric {G : X → X → X → ℝ}
    (hG : IsMultiplicativeGMetric G) : IsMultiplicativeMetric (inducedMulMetric G) :=
  hG.isMultiplicativeMetric_inducedMulMetric

/-- Every multiplicative metric induces a multiplicative $G_{\mathcal{M}}$-metric via
`maxMulGMetric`. -/
theorem isMultiplicativeGMetric_maxMulGMetric {d : X → X → ℝ}
    (hd : IsMultiplicativeMetric d) : IsMultiplicativeGMetric (maxMulGMetric d) :=
  GMetric.isMultiplicativeGMetric_maxMulGMetric hd

/-- Proposition 2.8(1): $G(x, y, z) = 1$ whenever $x = y = z$. -/
theorem eq_one_of_all_eq {G : X → X → X → ℝ} (hG : IsMultiplicativeGMetric G)
    {x y z : X} (hxy : x = y) (hyz : y = z) : G x y z = 1 :=
  hG.eq_one_of_all_eq hxy hyz

/-- Proposition 2.8(2): $G(x, y, z) \le G(x, \tau, \tau) \cdot G(y, \tau, \tau) \cdot
G(z, \tau, \tau)$. -/
theorem le_mul_three_same {G : X → X → X → ℝ} (hG : IsMultiplicativeGMetric G)
    (x y z τ : X) : G x y z ≤ G x τ τ * G y τ τ * G z τ τ :=
  hG.le_mul_three_same x y z τ

/-- Proposition 2.8(3): $G(x, y, z) \le G(x, x, y) \cdot G(x, x, z)$. -/
theorem le_mul_pair {G : X → X → X → ℝ} (hG : IsMultiplicativeGMetric G)
    (x y z : X) : G x y z ≤ G x x y * G x x z :=
  hG.le_mul_pair x y z

/-- Proposition 2.8(4): $G(x, y, y) \le G(y, x, x)^2$. -/
theorem pair_le_sq_swap {G : X → X → X → ℝ} (hG : IsMultiplicativeGMetric G)
    (x y : X) : G x y y ≤ G y x x ^ 2 :=
  hG.pair_le_sq_swap x y

/-- Lemma 2.9: every multiplicative $G_{\mathcal{M}}$-convergent sequence is multiplicative
$G_{\mathcal{M}}$-Cauchy. -/
theorem isGCauchySeq_of_gConvergesTo {G : X → X → X → ℝ} (hG : IsMultiplicativeGMetric G)
    {xseq : ℕ → X} {p : X} (hp : GConvergesTo G xseq p) : IsGCauchySeq G xseq :=
  hG.isMulGCauchySeq_of_mulGConvergesTo hp

/-- Lemma 2.10: a sequence $G_{\mathcal{M}}$-converges to $p$ iff $G(x_k, p, p) \to 1$. -/
theorem gConvergesTo_iff_tendsto {G : X → X → X → ℝ} (hG : IsMultiplicativeGMetric G)
    {xseq : ℕ → X} {p : X} :
    GConvergesTo G xseq p ↔ Filter.Tendsto (fun k ↦ G (xseq k) p p) Filter.atTop (nhds 1) :=
  hG.mulGConvergesTo_iff_tendsto

/-- Companion to Lemma 2.10: a sequence $G_{\mathcal{M}}$-converges to $p$ iff
$G(p, x_k, x_k) \to 1$. -/
theorem gConvergesTo_iff_tendsto_right {G : X → X → X → ℝ} (hG : IsMultiplicativeGMetric G)
    {xseq : ℕ → X} {p : X} :
    GConvergesTo G xseq p ↔ Filter.Tendsto (fun k ↦ G p (xseq k) (xseq k)) Filter.atTop (nhds 1) :=
  hG.mulGConvergesTo_iff_tendsto_right

end Recalls

/-! ### Order Comparability in Preorders and Posets (Definition 2.7) -/

section Comparability

variable {X : Type*}

/-- Two elements $x, y$ in a type with `≤` are *comparable* if $x \le y$ or $y \le x$
(Definition 2.7). -/
def AreComparable [LE X] (x y : X) : Prop := x ≤ y ∨ y ≤ x

/-- Definitional unfolding of `AreComparable`. -/
lemma areComparable_def [LE X] (x y : X) : AreComparable x y = (x ≤ y ∨ y ≤ x) := by rfl

/-- Unfolding characterization of `AreComparable`. -/
@[simp, grind =]
lemma areComparable_iff [LE X] {x y : X} : AreComparable x y ↔ x ≤ y ∨ y ≤ x := by rfl

/-- Reflexivity of `AreComparable` in a preorder. -/
lemma areComparable_refl [Preorder X] (x : X) : AreComparable x x := by
  exact Or.inl le_rfl

/-- Symmetry of `AreComparable`. -/
lemma AreComparable.symm [LE X] {x y : X} (h : AreComparable x y) : AreComparable y x := by
  exact Or.symm h

/-- Left-to-right comparability from $x \le y$. -/
lemma AreComparable.of_le [LE X] {x y : X} (h : x ≤ y) : AreComparable x y := by
  exact Or.inl h

/-- Right-to-left comparability from $y \le x$. -/
lemma AreComparable.of_ge [LE X] {x y : X} (h : y ≤ x) : AreComparable x y := by
  exact Or.inr h

/-- Three elements $(x, y, z)$ are *pairwise comparable* if each pair among $x, y, z$ satisfies
`AreComparable`. -/
def PairwiseComparableTriple [LE X] (x y z : X) : Prop :=
  AreComparable x y ∧ AreComparable y z ∧ AreComparable x z

/-- Definitional unfolding of `PairwiseComparableTriple`. -/
lemma pairwiseComparableTriple_def [LE X] (x y z : X) :
    PairwiseComparableTriple x y z =
      (AreComparable x y ∧ AreComparable y z ∧ AreComparable x z) := by rfl

/-- Unfolding characterization of `PairwiseComparableTriple`. -/
@[simp, grind =]
lemma pairwiseComparableTriple_iff [LE X] {x y z : X} :
    PairwiseComparableTriple x y z ↔
      AreComparable x y ∧ AreComparable y z ∧ AreComparable x z := by rfl

/-- Every constant triple $(x, x, x)$ in a preorder is pairwise comparable. -/
lemma PairwiseComparableTriple.self [Preorder X] (x : X) : PairwiseComparableTriple x x x := by
  exact ⟨areComparable_refl x, areComparable_refl x, areComparable_refl x⟩

/-- Pairwise comparability of $(x, y, y)$ when `AreComparable x y`. -/
lemma PairwiseComparableTriple.pair_right_of_areComparable [Preorder X] {x y : X}
    (h : AreComparable x y) : PairwiseComparableTriple x y y := by
  exact ⟨h, areComparable_refl y, h⟩

/-- Pairwise comparability of $(x, y, y)$ from $x \le y$. -/
lemma PairwiseComparableTriple.pair_right_of_le [Preorder X] {x y : X} (h : x ≤ y) :
    PairwiseComparableTriple x y y := .pair_right_of_areComparable (.of_le h)

/-- Pairwise comparability of $(x, y, y)$ from $y \le x$. -/
lemma PairwiseComparableTriple.pair_right_of_ge [Preorder X] {x y : X} (h : y ≤ x) :
    PairwiseComparableTriple x y y := .pair_right_of_areComparable (.of_ge h)

/-- Pairwise comparability of $(y, x, y)$ when `AreComparable x y`. -/
lemma PairwiseComparableTriple.mid_of_areComparable [Preorder X] {x y : X}
    (h : AreComparable x y) : PairwiseComparableTriple y x y := by
  exact ⟨h.symm, h, areComparable_refl y⟩

/-- Pairwise comparability of $(y, x, y)$ from $x \le y$. -/
lemma PairwiseComparableTriple.mid_of_le [Preorder X] {x y : X} (h : x ≤ y) :
    PairwiseComparableTriple y x y := .mid_of_areComparable (.of_le h)

/-- Pairwise comparability of $(y, x, y)$ from $y \le x$. -/
lemma PairwiseComparableTriple.mid_of_ge [Preorder X] {x y : X} (h : y ≤ x) :
    PairwiseComparableTriple y x y := .mid_of_areComparable (.of_ge h)

/-- Pairwise comparability of $(x, x, y)$ from $x \le y$. -/
lemma PairwiseComparableTriple.pair_left_of_le [Preorder X] {x y : X} (h : x ≤ y) :
    PairwiseComparableTriple x x y := by
  exact ⟨areComparable_refl x, .of_le h, .of_le h⟩

/-- Pairwise comparability of $(x, x, y)$ from $y \le x$. -/
lemma PairwiseComparableTriple.pair_left_of_ge [Preorder X] {x y : X} (h : y ≤ x) :
    PairwiseComparableTriple x x y := by
  exact ⟨areComparable_refl x, .of_ge h, .of_ge h⟩

end Comparability

end Papers.arxiv_2206_06345
