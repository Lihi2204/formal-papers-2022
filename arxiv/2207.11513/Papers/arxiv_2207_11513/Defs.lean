module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olesia Zavarzina, "On expand-contract
   plasticity in quasi-metric spaces", arXiv:2207.11513, https://arxiv.org/abs/2207.11513.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.PlasticityExt
public import PaperLib.Topology.MetricSpace.WeakPrecompact

/-!
# Definitions and Background Theorems for Expand-Contract Plasticity in Quasi-Metric Spaces

This module formalizes the definitions and cited background theorems from Section 1 (Introduction)
of Olesia Zavarzina, *"On expand-contract plasticity in quasi-metric spaces"* (`arXiv:2207.11513`,
`Zavarzina_changed.tex`), instantiated on canonical
`PaperLib` weak-metric and metric-plasticity carriers.

## Main declarations

* `Papers.arxiv_2207_11513.IsQuasiMetric`: quasi-metric on $X$, bridging to
  `Metric.IsWeakMetric`.
* `Papers.arxiv_2207_11513.conjugateQuasiMetric`: conjugate quasi-metric $d^{-1}(x, y) = d(y, x)$,
  bridging to `QuasiUniformity.dualPremetric`.
* `Papers.arxiv_2207_11513.quasiBall`: forward $d$-ball $B(x, \varepsilon) = \{y \mid d(x, y) <
  \varepsilon\}$, bridging to `QuasiUniformity.forwardOpenBall`.
* `Papers.arxiv_2207_11513.IsNonexpansive`,
  `Papers.arxiv_2207_11513.IsNoncontractive`,
  `Papers.arxiv_2207_11513.IsQuasiIsometry`,
  `Papers.arxiv_2207_11513.IsECSpace`: non-expansive, non-contractive, and isometric self-maps
  and expand-contract plasticity (`Metric.IsExpandContractPlasticOn`).
* `Papers.arxiv_2207_11513.naimpally_piotrowski_wingler_theorem_1_1`,
  `Papers.arxiv_2207_11513.naimpally_piotrowski_wingler_corollary_1_2`,
  `Papers.arxiv_2207_11513.precompact_metric_isECSpace`: Naimpally--Piotrowski--Wingler
  Theorem 1.1 and Corollary 1.2 for totally bounded metric spaces.
* `Papers.arxiv_2207_11513.IsPrecompact`,
  `Papers.arxiv_2207_11513.IsHereditarilyPrecompact`,
  `Papers.arxiv_2207_11513.IsLeftKCauchy`,
  `Papers.arxiv_2207_11513.IsRightKCauchy`,
  `Papers.arxiv_2207_11513.kunzi_mrsevic_reilly_vamanamurthy_theorem_3`: precompactness,
  hereditary precompactness, left/right $K$-Cauchy sequences, and Künzi--Mršević--Reilly--
  Vamanamurthy Theorem 3.

## Source correspondence

* `Zavarzina_changed.tex`:
  - Introduction (lines 79--96): `IsQuasiMetric`, `conjugateQuasiMetric`, `quasiBall`,
    `IsNonexpansive`, `IsNoncontractive`, `IsQuasiIsometry`.
  - Definition 1 (lines 97--99): `IsECSpace`.
  - Theorem 1 (, lines 102--107): `naimpally_piotrowski_wingler_theorem_1_1`,
    `naimpally_piotrowski_wingler_corollary_1_2`, `precompact_metric_isECSpace`.
  - Definition 2 (lines 114--119): `IsPrecompact`, `IsHereditarilyPrecompact`.
  - Definition 3 & KMRV Theorem 3 (lines 120--125): `IsLeftKCauchy`, `IsRightKCauchy`,
    `kunzi_mrsevic_reilly_vamanamurthy_theorem_3`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_11513

section QuasiMetricBasics

variable {X : Type*}

/-- A real-valued function $d : X \to X \to \mathbb{R}$ is a *quasi-metric* on $X$ if
$0 \le d(x, y)$, $d(x, x) = 0$, $d(x, z) \le d(x, y) + d(y, z)$, and $d(x, y) = 0 \implies x = y$
for all $x, y, z \in X$. This coincides with `Metric.IsWeakMetric`. -/
abbrev IsQuasiMetric (d : X → X → ℝ) : Prop :=
  Metric.IsWeakMetric d

/-- Equational characterization of `IsQuasiMetric`. -/
theorem isQuasiMetric_iff {d : X → X → ℝ} :
    IsQuasiMetric d ↔
      (∀ x y : X, 0 ≤ d x y) ∧ (∀ x : X, d x x = 0) ∧
      (∀ x y z : X, d x z ≤ d x y + d y z) ∧ (∀ ⦃x y : X⦄, d x y = 0 → x = y) := by
  simp only [Metric.isWeakMetric_iff, QuasiUniformity.isQuasiPseudometric_iff,
    QuasiUniformity.isPremetric_iff]
  tauto

/-- The *conjugate quasi-metric* $d^{-1}(x, y) = d(y, x)$ of $d : X \to X \to \mathbb{R}$. -/
abbrev conjugateQuasiMetric (d : X → X → ℝ) : X → X → ℝ :=
  QuasiUniformity.dualPremetric d

/-- The conjugate $d^{-1}$ is a quasi-metric on $X$ if and only if $d$ is. -/
theorem isQuasiMetric_conjugate_iff {d : X → X → ℝ} :
    IsQuasiMetric (conjugateQuasiMetric d) ↔ IsQuasiMetric d :=
  Metric.isWeakMetric_dualPremetric_iff

/-- The forward $d$-ball $B(x, \varepsilon) = \{y \in X : d(x, y) < \varepsilon\}$. -/
abbrev quasiBall (d : X → X → ℝ) (x : X) (ε : ℝ) : Set X :=
  QuasiUniformity.forwardOpenBall d x ε

/-- A map $F : X \to X$ is *non-expansive* with respect to $d$ if $d(F(x), F(y)) \le d(x, y)$
for all $x, y \in X$. -/
def IsNonexpansive (d : X → X → ℝ) (F : X → X) : Prop :=
  ∀ x y : X, d (F x) (F y) ≤ d x y

/-- Definitional unfolding of `IsNonexpansive`. -/
lemma isNonexpansive_def (d : X → X → ℝ) (F : X → X) :
    IsNonexpansive d F = (∀ x y : X, d (F x) (F y) ≤ d x y) := rfl

/-- Equational characterization of `IsNonexpansive`. -/
@[simp, grind =]
lemma isNonexpansive_iff {d : X → X → ℝ} {F : X → X} :
    IsNonexpansive d F ↔ ∀ x y : X, d (F x) (F y) ≤ d x y := Iff.rfl

/-- A map $F : X \to X$ is *non-contractive* with respect to $d$ if $d(x, y) \le d(F(x), F(y))$
for all $x, y \in X$. -/
def IsNoncontractive (d : X → X → ℝ) (F : X → X) : Prop :=
  ∀ x y : X, d x y ≤ d (F x) (F y)

/-- Definitional unfolding of `IsNoncontractive`. -/
lemma isNoncontractive_def (d : X → X → ℝ) (F : X → X) :
    IsNoncontractive d F = (∀ x y : X, d x y ≤ d (F x) (F y)) := rfl

/-- Equational characterization of `IsNoncontractive`. -/
@[simp, grind =]
lemma isNoncontractive_iff {d : X → X → ℝ} {F : X → X} :
    IsNoncontractive d F ↔ ∀ x y : X, d x y ≤ d (F x) (F y) := Iff.rfl

/-- A map $F : X \to X$ is an *isometry* with respect to $d$ if $d(F(x), F(y)) = d(x, y)$ for all
$x, y \in X$. -/
def IsQuasiIsometry (d : X → X → ℝ) (F : X → X) : Prop :=
  ∀ x y : X, d (F x) (F y) = d x y

/-- Definitional unfolding of `IsQuasiIsometry`. -/
lemma isQuasiIsometry_def (d : X → X → ℝ) (F : X → X) :
    IsQuasiIsometry d F = (∀ x y : X, d (F x) (F y) = d x y) := rfl

/-- Equational characterization of `IsQuasiIsometry`. -/
@[simp, grind =]
lemma isQuasiIsometry_iff {d : X → X → ℝ} {F : X → X} :
    IsQuasiIsometry d F ↔ ∀ x y : X, d (F x) (F y) = d x y := Iff.rfl

/-- **Definition 1**: A quasi-metric space $(X, d)$ is *expand-contract plastic* (an *EC-space*)
if every non-expansive bijection from $X$ onto itself is an isometry. -/
abbrev IsECSpace (d : X → X → ℝ) : Prop :=
  Metric.IsExpandContractPlasticOn d

/-- $(X, d)$ is an EC-space if and only if every bijective non-contractive self-map of $X$ is an
isometry. -/
theorem isECSpace_iff_bijective_noncontractive {d : X → X → ℝ} :
    IsECSpace d ↔
      ∀ F : X → X, Function.Bijective F → IsNoncontractive d F → IsQuasiIsometry d F :=
  Metric.isExpandContractPlasticOn_iff_noncontractive

end QuasiMetricBasics

section BackgroundTheorems

variable {X : Type*}

/-- **Naimpally--Piotrowski--Wingler Theorem 1.1**: Let $(X, d)$ be a totally
bounded metric space and $f : X \to X$. If there exist $p, q \in X$ with $d(f(p), f(q)) > d(p, q)$,
then there exist $r, s \in X$ with $d(f(r), f(s)) < d(r, s)$. -/
theorem naimpally_piotrowski_wingler_theorem_1_1 [MetricSpace X]
    (htb : TotallyBounded (Set.univ : Set X)) (f : X → X)
    (hex : ∃ p q : X, dist p q < dist (f p) (f q)) :
    ∃ r s : X, dist (f r) (f s) < dist r s :=
  Metric.exists_dist_lt_of_totallyBounded_of_exists_dist_gt htb hex

/-- **Naimpally--Piotrowski--Wingler Corollary 1.2**: Every non-contractive self-map of a totally
bounded metric space is an isometry. -/
theorem naimpally_piotrowski_wingler_corollary_1_2 [MetricSpace X]
    (htb : TotallyBounded (Set.univ : Set X)) (f : X → X)
    (hnc : ∀ x y : X, dist x y ≤ dist (f x) (f y)) :
    Isometry f :=
  Metric.isometry_of_totallyBounded_of_forall_dist_le htb hnc

/-- Every precompact (totally bounded) metric space is expand-contract plastic. -/
theorem precompact_metric_isECSpace [MetricSpace X]
    (htb : TotallyBounded (Set.univ : Set X)) :
    IsECSpace (dist : X → X → ℝ) :=
  Metric.isExpandContractPlasticOn_dist_of_totallyBounded htb

/-- A quasi-metric space $(X, d)$ is *precompact* if for every $\varepsilon > 0$ there exists a
finite subset $Y \subseteq X$ such that $X \subseteq \bigcup_{x \in Y} B(x, \varepsilon)$. -/
abbrev IsPrecompact (d : X → X → ℝ) : Prop :=
  Metric.IsWeakPrecompact d

/-- **Definition 2**: A quasi-metric space $(X, d)$ is *hereditarily precompact* if every subspace
of $(X, d)$ is precompact. -/
abbrev IsHereditarilyPrecompact (d : X → X → ℝ) : Prop :=
  Metric.IsHereditarilyWeakPrecompact d

/-- Hereditary precompactness implies precompactness. -/
theorem isPrecompact_of_isHereditarilyPrecompact {d : X → X → ℝ}
    (h : IsHereditarilyPrecompact d) : IsPrecompact d :=
  h.isWeakPrecompact

/-- **Definition 3 (left $K$-Cauchy)**: A sequence $(x_n)_{n \in \mathbb{N}}$ in $(X, d)$ is
*left $K$-Cauchy* if for every $\varepsilon > 0$ there exists $N \in \mathbb{N}$ such that
$d(x_n, x_m) < \varepsilon$ for all $m \ge n \ge N$. -/
abbrev IsLeftKCauchy (d : X → X → ℝ) (x : ℕ → X) : Prop :=
  Metric.IsWeakCauchy d x

/-- **Definition 3 (right $K$-Cauchy)**: A sequence $(x_n)_{n \in \mathbb{N}}$ in $(X, d)$ is
*right $K$-Cauchy* if for every $\varepsilon > 0$ there exists $N \in \mathbb{N}$ such that
$d(x_m, x_n) < \varepsilon$ for all $m \ge n \ge N$. -/
def IsRightKCauchy (d : X → X → ℝ) (x : ℕ → X) : Prop :=
  Metric.IsWeakCauchy (conjugateQuasiMetric d) x

/-- Definitional unfolding of `IsRightKCauchy`. -/
lemma isRightKCauchy_def (d : X → X → ℝ) (x : ℕ → X) :
    IsRightKCauchy d x =
      (∀ ε > 0, ∃ N : ℕ, ∀ ⦃m n : ℕ⦄, N ≤ m → m ≤ n → d (x n) (x m) < ε) := rfl

/-- Equational characterization of `IsRightKCauchy`. -/
@[simp, grind =]
lemma isRightKCauchy_iff {d : X → X → ℝ} {x : ℕ → X} :
    IsRightKCauchy d x ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ ⦃m n : ℕ⦄, N ≤ m → m ≤ n → d (x n) (x m) < ε := Iff.rfl

/-- **Künzi--Mršević--Reilly--Vamanamurthy Theorem 3**: A quasi-metric space $(X, d)$ is
hereditarily precompact if and only if every sequence in $X$ has a left $K$-Cauchy subsequence. -/
theorem kunzi_mrsevic_reilly_vamanamurthy_theorem_3 {d : X → X → ℝ} (hd : IsQuasiMetric d) :
    IsHereditarilyPrecompact d ↔
      ∀ x : ℕ → X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsLeftKCauchy d (x ∘ φ) :=
  Metric.isHereditarilyWeakPrecompact_iff_forall_seq_exists_isWeakCauchy hd.1.1

end BackgroundTheorems

end Papers.arxiv_2207_11513
