module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talat Nazir, Mujahid Abbas, Sergei
   Silvestrov, "Perov type T-contractive Mappings on Cone b-Metric Spaces with Generalized
   c-Distance", arXiv:2208.12575 (v1), https://arxiv.org/abs/2208.12575. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.ConeMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.ConeMetricSpace.ConeBMetric
public import PaperLib.Topology.MetricSpace.ConeMetricSpace.GeneralizedCDistance
public import Mathlib.Topology.Order.Real

/-!
# Perov $THR_1$ and $THR_2$ Contractions and Planar Unit-Interval Models

This module formalizes the Perov $THR_1$-contractive and $THR_2$-contractive mapping predicates
and their $T = \mathrm{id}$ specializations ($HR_1$ and $HR_2$), together with the planar
$\ell^\infty(\mathrm{Fin}\ 2)$ cone $b$-metric and generalized $c$-distance models on the compact
unit interval $[0, 1]$, following Nazir, Abbas, and Silvestrov (`arXiv:2208.12575v1`):

1. **Perov $THR_1$ and $HR_1$ contractions**: `IsPerovTHR1ContractionWith`,
   `IsPerovTHR1Contraction`, set-membership reformulation
   `isPerovTHR1ContractionWith_iff_mem_insert`, and $T = \mathrm{id}$ specializations
   `IsPerovHR1ContractionWith` and `IsPerovHR1Contraction`.
2. **Perov $THR_2$ and $HR_2$ contractions**: raw operator-invertibility form
   `IsPerovTHR2ContractionRawWith` / `IsPerovTHR2ContractionRaw` (requiring only `IsUnit (1 - A₃)`),
   spectral-radius guarded form `IsPerovTHR2ContractionWith` / `IsPerovTHR2Contraction` (requiring
   `gelfandRadius A₃ < 1`), implication `IsPerovTHR2ContractionWith.toRaw`, and $T = \mathrm{id}$
   specializations `IsPerovHR2ContractionWith` and `IsPerovHR2Contraction`.
3. **Unit-interval planar cone $b$-metric and generalized $c$-distance models**:
   `unitIntervalPhiRpowDist_isConeBMetric` (valid cone $b$-metric for arbitrary metric $\varphi$
   and $b \ge 2^{p - 1}$), `unitIntervalRpowDist`
   ($d_{\alpha, p}(x, y) = (|x - y|^p, \alpha |x - y|^p)$) as a complete cone $b$-metric with
   constant $b \ge 2^{p - 1}$ (`unitIntervalRpowDist_isConeBMetric`,
   `unitIntervalRpowDist_isConeBMetric_of_le`, `unitIntervalRpowDist_isComplete`), and
   `unitIntervalCDist` ($q_{a, \eta, p}(x, y) = (a y^p, \eta a y^p)$) as a continuous generalized
   $c$-distance for every $b \ge 2^{p - 1}$ (`unitIntervalCDist_isGeneralizedCDistance`,
   `unitIntervalCDist_continuous`, `unitIntervalCDist_seqContinuous`).

## Main declarations

- `Papers.arxiv_2208_12575.IsPerovTHR1ContractionWith`,
  `Papers.arxiv_2208_12575.IsPerovTHR1Contraction`,
  `Papers.arxiv_2208_12575.isPerovTHR1ContractionWith_iff_mem_insert`,
  `Papers.arxiv_2208_12575.IsPerovHR1ContractionWith`,
  `Papers.arxiv_2208_12575.IsPerovHR1Contraction`.
- `Papers.arxiv_2208_12575.IsPerovTHR2ContractionRawWith`,
  `Papers.arxiv_2208_12575.IsPerovTHR2ContractionRaw`,
  `Papers.arxiv_2208_12575.IsPerovTHR2ContractionWith`,
  `Papers.arxiv_2208_12575.IsPerovTHR2Contraction`,
  `Papers.arxiv_2208_12575.IsPerovTHR2ContractionWith.toRaw`,
  `Papers.arxiv_2208_12575.IsPerovHR2ContractionWith`,
  `Papers.arxiv_2208_12575.IsPerovHR2Contraction`.
- `Papers.arxiv_2208_12575.unitIntervalPhiRpowDist_isConeBMetric`,
  `Papers.arxiv_2208_12575.unitIntervalRpowDist`,
  `Papers.arxiv_2208_12575.unitIntervalRpowDist_isConeBMetric`,
  `Papers.arxiv_2208_12575.unitIntervalRpowDist_isConeBMetric_of_le`,
  `Papers.arxiv_2208_12575.unitIntervalRpowDist_isComplete`.
- `Papers.arxiv_2208_12575.unitIntervalCDist`,
  `Papers.arxiv_2208_12575.unitIntervalCDist_isGeneralizedCDistance`,
  `Papers.arxiv_2208_12575.unitIntervalCDist_continuous`,
  `Papers.arxiv_2208_12575.unitIntervalCDist_seqContinuous`.

## Source correspondence

- `main.tex` (`arXiv:2208.12575v1`):
  - Definition 2.11 (Perov $THR_1$ and $THR_2$ contraction conditions):
    `IsPerovTHR1ContractionWith`,
    `IsPerovTHR1Contraction`, `IsPerovTHR2ContractionRawWith`, `IsPerovTHR2ContractionRaw`,
    `IsPerovTHR2ContractionWith`, `IsPerovTHR2Contraction`.
  - Example 2.2 (unit-interval planar cone $b$-metric model):
    `unitIntervalPhiRpowDist_isConeBMetric`, `unitIntervalRpowDist`,
    `unitIntervalRpowDist_isConeBMetric`, `unitIntervalRpowDist_isConeBMetric_of_le`,
    `unitIntervalRpowDist_isComplete`.
  - Example 2.5 and Example 3.8 (unit-interval planar generalized $c$-distance model):
    `unitIntervalCDist`, `unitIntervalCDist_isGeneralizedCDistance`,
    `unitIntervalCDist_continuous`, `unitIntervalCDist_seqContinuous`.
-/

public section

open Filter PaperLib
open scoped Topology

namespace Papers.arxiv_2208_12575

/-! ### Perov $THR_1$ and $HR_1$ Contractive Mappings -/

section PerovTHR1

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A self-map $f : X \to X$ is a *Perov $THR_1$-contraction* with operator $A : E \to_L E$
relative to $T : X \to X$, cone $P \subseteq E$, parameter $b \in \mathbb{R}$, and
$q : X \times X \to E$ if $r(b \cdot A) < 1$, $A(P) \subseteq P$, and for all $x_1, x_2 \in X$,
$q(T(f x_1), T(f x_2)) \le_P A u$ for at least one
$u \in \{q(T x_1, T x_2), q(T x_1, T(f x_1)), q(T x_2, T(f x_2))\}$. -/
@[expose] def IsPerovTHR1ContractionWith (P : Set E) (b : ℝ) (q : X → X → E) (T f : X → X)
    (A : E →L[ℝ] E) : Prop :=
  gelfandRadius (b • A) < 1 ∧ (∀ x ∈ P, A x ∈ P) ∧
    ∀ x₁ x₂ : X,
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₁) (T x₂))) ∨
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₁) (T (f x₁)))) ∨
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₂) (T (f x₂))))

/-- Definitional unfolding of `IsPerovTHR1ContractionWith`. -/
lemma isPerovTHR1ContractionWith_def (P : Set E) (b : ℝ) (q : X → X → E) (T f : X → X)
    (A : E →L[ℝ] E) :
    IsPerovTHR1ContractionWith P b q T f A =
      (gelfandRadius (b • A) < 1 ∧ (∀ x ∈ P, A x ∈ P) ∧
        ∀ x₁ x₂ : X,
          ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₁) (T x₂))) ∨
          ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₁) (T (f x₁)))) ∨
          ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₂) (T (f x₂))))) := rfl

/-- Characterization of `IsPerovTHR1ContractionWith`. -/
@[grind =]
lemma isPerovTHR1ContractionWith_iff {P : Set E} {b : ℝ} {q : X → X → E} {T f : X → X}
    {A : E →L[ℝ] E} :
    IsPerovTHR1ContractionWith P b q T f A ↔
      gelfandRadius (b • A) < 1 ∧ (∀ x ∈ P, A x ∈ P) ∧
        ∀ x₁ x₂ : X,
          ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₁) (T x₂))) ∨
          ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₁) (T (f x₁)))) ∨
          ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A (q (T x₂) (T (f x₂)))) := Iff.rfl

/-- A self-map $f : X \to X$ is a *Perov $THR_1$-contraction* relative to $T : X \to X$,
cone $P \subseteq E$, parameter $b \in \mathbb{R}$, and $q : X \times X \to E$ if there exists a
continuous linear operator $A : E \to_L E$ satisfying `IsPerovTHR1ContractionWith P b q T f A`. -/
@[expose] def IsPerovTHR1Contraction (P : Set E) (b : ℝ) (q : X → X → E) (T f : X → X) : Prop :=
  ∃ A : E →L[ℝ] E, IsPerovTHR1ContractionWith P b q T f A

/-- Definitional unfolding of `IsPerovTHR1Contraction`. -/
lemma isPerovTHR1Contraction_def (P : Set E) (b : ℝ) (q : X → X → E) (T f : X → X) :
    IsPerovTHR1Contraction P b q T f =
      (∃ A : E →L[ℝ] E, IsPerovTHR1ContractionWith P b q T f A) := rfl

/-- Characterization of `IsPerovTHR1Contraction`. -/
@[grind =]
lemma isPerovTHR1Contraction_iff {P : Set E} {b : ℝ} {q : X → X → E} {T f : X → X} :
    IsPerovTHR1Contraction P b q T f ↔
      ∃ A : E →L[ℝ] E, IsPerovTHR1ContractionWith P b q T f A := Iff.rfl

/-- Set-membership reformulation of `IsPerovTHR1ContractionWith`, expressing the three-way
disjunction as existence in the three-element set
$\{q(T x_1, T x_2), q(T x_1, T(f x_1)), q(T x_2, T(f x_2))\}$. -/
theorem isPerovTHR1ContractionWith_iff_mem_insert {P : Set E} {b : ℝ} {q : X → X → E}
    {T f : X → X} {A : E →L[ℝ] E} :
    IsPerovTHR1ContractionWith P b q T f A ↔
      gelfandRadius (b • A) < 1 ∧ (∀ x ∈ P, A x ∈ P) ∧
        ∀ x₁ x₂ : X,
          ∃ u ∈ ({q (T x₁) (T x₂), q (T x₁) (T (f x₁)), q (T x₂) (T (f x₂))} : Set E),
            ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂))) (A u) := by
  simp only [isPerovTHR1ContractionWith_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    exists_eq_or_imp, exists_eq_left]

/-- A self-map $f : X \to X$ is a *Perov $HR_1$-contraction* with operator $A : E \to_L E$ if it
satisfies `IsPerovTHR1ContractionWith` with $T = \mathrm{id}$. -/
abbrev IsPerovHR1ContractionWith (P : Set E) (b : ℝ) (q : X → X → E) (f : X → X)
    (A : E →L[ℝ] E) : Prop :=
  IsPerovTHR1ContractionWith P b q id f A

/-- Definitional unfolding of `IsPerovHR1ContractionWith`. -/
lemma isPerovHR1ContractionWith_def (P : Set E) (b : ℝ) (q : X → X → E) (f : X → X)
    (A : E →L[ℝ] E) :
    IsPerovHR1ContractionWith P b q f A =
      IsPerovTHR1ContractionWith P b q id f A := rfl

/-- Characterization of `IsPerovHR1ContractionWith`. -/
@[grind =]
lemma isPerovHR1ContractionWith_iff {P : Set E} {b : ℝ} {q : X → X → E} {f : X → X}
    {A : E →L[ℝ] E} :
    IsPerovHR1ContractionWith P b q f A ↔
      gelfandRadius (b • A) < 1 ∧ (∀ x ∈ P, A x ∈ P) ∧
        ∀ x₁ x₂ : X,
          ConeMetric.coneLe P (q (f x₁) (f x₂)) (A (q x₁ x₂)) ∨
          ConeMetric.coneLe P (q (f x₁) (f x₂)) (A (q x₁ (f x₁))) ∨
          ConeMetric.coneLe P (q (f x₁) (f x₂)) (A (q x₂ (f x₂))) := Iff.rfl

/-- A self-map $f : X \to X$ is a *Perov $HR_1$-contraction* if it satisfies
`IsPerovTHR1Contraction` with $T = \mathrm{id}$. -/
abbrev IsPerovHR1Contraction (P : Set E) (b : ℝ) (q : X → X → E) (f : X → X) : Prop :=
  IsPerovTHR1Contraction P b q id f

/-- Definitional unfolding of `IsPerovHR1Contraction`. -/
lemma isPerovHR1Contraction_def (P : Set E) (b : ℝ) (q : X → X → E) (f : X → X) :
    IsPerovHR1Contraction P b q f = IsPerovTHR1Contraction P b q id f := rfl

/-- Characterization of `IsPerovHR1Contraction`. -/
@[grind =]
lemma isPerovHR1Contraction_iff {P : Set E} {b : ℝ} {q : X → X → E} {f : X → X} :
    IsPerovHR1Contraction P b q f ↔
      ∃ A : E →L[ℝ] E, IsPerovHR1ContractionWith P b q f A := Iff.rfl

end PerovTHR1

/-! ### Perov $THR_2$ and $HR_2$ Contractive Mappings -/

section PerovTHR2

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Raw Perov $THR_2$-contraction predicate with operators $A_1, A_2, A_3 : E \to_L E$,
requiring cone invariance $A_k(P) \subseteq P$, invertibility `IsUnit (1 - A₃)`, spectral radius
$r(b (1 - A_3)^{-1} (A_1 + A_2)) < 1$, and
$q(T(f x_1), T(f x_2)) \le_P A_1 q(T x_1, T x_2) + A_2 q(T x_1, T(f x_1)) +
A_3 q(T x_2, T(f x_2))$ for all $x_1, x_2 \in X$. -/
@[expose] def IsPerovTHR2ContractionRawWith (P : Set E) (b : ℝ) (q : X → X → E) (T f : X → X)
    (A₁ A₂ A₃ : E →L[ℝ] E) : Prop :=
  (∀ x ∈ P, A₁ x ∈ P) ∧ (∀ x ∈ P, A₂ x ∈ P) ∧ (∀ x ∈ P, A₃ x ∈ P) ∧
    IsUnit (1 - A₃) ∧ gelfandRadius (b • (Ring.inverse (1 - A₃) * (A₁ + A₂))) < 1 ∧
    ∀ x₁ x₂ : X,
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂)))
        (A₁ (q (T x₁) (T x₂)) + A₂ (q (T x₁) (T (f x₁))) + A₃ (q (T x₂) (T (f x₂))))

/-- Definitional unfolding of `IsPerovTHR2ContractionRawWith`. -/
lemma isPerovTHR2ContractionRawWith_def (P : Set E) (b : ℝ) (q : X → X → E) (T f : X → X)
    (A₁ A₂ A₃ : E →L[ℝ] E) :
    IsPerovTHR2ContractionRawWith P b q T f A₁ A₂ A₃ =
      ((∀ x ∈ P, A₁ x ∈ P) ∧ (∀ x ∈ P, A₂ x ∈ P) ∧ (∀ x ∈ P, A₃ x ∈ P) ∧
        IsUnit (1 - A₃) ∧ gelfandRadius (b • (Ring.inverse (1 - A₃) * (A₁ + A₂))) < 1 ∧
        ∀ x₁ x₂ : X,
          ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂)))
            (A₁ (q (T x₁) (T x₂)) + A₂ (q (T x₁) (T (f x₁))) + A₃ (q (T x₂) (T (f x₂))))) := rfl

/-- Characterization of `IsPerovTHR2ContractionRawWith`. -/
@[grind =]
lemma isPerovTHR2ContractionRawWith_iff {P : Set E} {b : ℝ} {q : X → X → E} {T f : X → X}
    {A₁ A₂ A₃ : E →L[ℝ] E} :
    IsPerovTHR2ContractionRawWith P b q T f A₁ A₂ A₃ ↔
      (∀ x ∈ P, A₁ x ∈ P) ∧ (∀ x ∈ P, A₂ x ∈ P) ∧ (∀ x ∈ P, A₃ x ∈ P) ∧
        IsUnit (1 - A₃) ∧ gelfandRadius (b • (Ring.inverse (1 - A₃) * (A₁ + A₂))) < 1 ∧
        ∀ x₁ x₂ : X,
          ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂)))
            (A₁ (q (T x₁) (T x₂)) + A₂ (q (T x₁) (T (f x₁))) + A₃ (q (T x₂) (T (f x₂)))) :=
  Iff.rfl

/-- Existential raw Perov $THR_2$-contraction predicate without the spectral-radius guard
$r(A_3) < 1$. -/
@[expose] def IsPerovTHR2ContractionRaw (P : Set E) (b : ℝ) (q : X → X → E) (T f : X → X) : Prop :=
  ∃ A₁ A₂ A₃ : E →L[ℝ] E, IsPerovTHR2ContractionRawWith P b q T f A₁ A₂ A₃

/-- Definitional unfolding of `IsPerovTHR2ContractionRaw`. -/
lemma isPerovTHR2ContractionRaw_def (P : Set E) (b : ℝ) (q : X → X → E) (T f : X → X) :
    IsPerovTHR2ContractionRaw P b q T f =
      (∃ A₁ A₂ A₃ : E →L[ℝ] E, IsPerovTHR2ContractionRawWith P b q T f A₁ A₂ A₃) := rfl

/-- Characterization of `IsPerovTHR2ContractionRaw`. -/
@[grind =]
lemma isPerovTHR2ContractionRaw_iff {P : Set E} {b : ℝ} {q : X → X → E} {T f : X → X} :
    IsPerovTHR2ContractionRaw P b q T f ↔
      ∃ A₁ A₂ A₃ : E →L[ℝ] E, IsPerovTHR2ContractionRawWith P b q T f A₁ A₂ A₃ := Iff.rfl

/-- A self-map $f : X \to X$ is a *Perov $THR_2$-contraction* with operators
$A_1, A_2, A_3 : E \to_L E$ if $A_k(P) \subseteq P$ for $k = 1, 2, 3$, $r(A_3) < 1$,
$r(b (1 - A_3)^{-1} (A_1 + A_2)) < 1$, and
$q(T(f x_1), T(f x_2)) \le_P A_1 q(T x_1, T x_2) + A_2 q(T x_1, T(f x_1)) +
A_3 q(T x_2, T(f x_2))$ for all $x_1, x_2 \in X$. -/
@[expose] def IsPerovTHR2ContractionWith (P : Set E) (b : ℝ) (q : X → X → E) (T f : X → X)
    (A₁ A₂ A₃ : E →L[ℝ] E) : Prop :=
  (∀ x ∈ P, A₁ x ∈ P) ∧ (∀ x ∈ P, A₂ x ∈ P) ∧ (∀ x ∈ P, A₃ x ∈ P) ∧
    gelfandRadius A₃ < 1 ∧ gelfandRadius (b • (Ring.inverse (1 - A₃) * (A₁ + A₂))) < 1 ∧
    ∀ x₁ x₂ : X,
      ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂)))
        (A₁ (q (T x₁) (T x₂)) + A₂ (q (T x₁) (T (f x₁))) + A₃ (q (T x₂) (T (f x₂))))

/-- Definitional unfolding of `IsPerovTHR2ContractionWith`. -/
lemma isPerovTHR2ContractionWith_def (P : Set E) (b : ℝ) (q : X → X → E) (T f : X → X)
    (A₁ A₂ A₃ : E →L[ℝ] E) :
    IsPerovTHR2ContractionWith P b q T f A₁ A₂ A₃ =
      ((∀ x ∈ P, A₁ x ∈ P) ∧ (∀ x ∈ P, A₂ x ∈ P) ∧ (∀ x ∈ P, A₃ x ∈ P) ∧
        gelfandRadius A₃ < 1 ∧ gelfandRadius (b • (Ring.inverse (1 - A₃) * (A₁ + A₂))) < 1 ∧
        ∀ x₁ x₂ : X,
          ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂)))
            (A₁ (q (T x₁) (T x₂)) + A₂ (q (T x₁) (T (f x₁))) + A₃ (q (T x₂) (T (f x₂))))) := rfl

/-- Characterization of `IsPerovTHR2ContractionWith`. -/
@[grind =]
lemma isPerovTHR2ContractionWith_iff {P : Set E} {b : ℝ} {q : X → X → E} {T f : X → X}
    {A₁ A₂ A₃ : E →L[ℝ] E} :
    IsPerovTHR2ContractionWith P b q T f A₁ A₂ A₃ ↔
      (∀ x ∈ P, A₁ x ∈ P) ∧ (∀ x ∈ P, A₂ x ∈ P) ∧ (∀ x ∈ P, A₃ x ∈ P) ∧
        gelfandRadius A₃ < 1 ∧ gelfandRadius (b • (Ring.inverse (1 - A₃) * (A₁ + A₂))) < 1 ∧
        ∀ x₁ x₂ : X,
          ConeMetric.coneLe P (q (T (f x₁)) (T (f x₂)))
            (A₁ (q (T x₁) (T x₂)) + A₂ (q (T x₁) (T (f x₁))) + A₃ (q (T x₂) (T (f x₂)))) :=
  Iff.rfl

/-- A self-map $f : X \to X$ is a *Perov $THR_2$-contraction* if there exist continuous linear
operators $A_1, A_2, A_3 : E \to_L E$ satisfying `IsPerovTHR2ContractionWith P b q T f A₁ A₂ A₃`. -/
@[expose] def IsPerovTHR2Contraction (P : Set E) (b : ℝ) (q : X → X → E) (T f : X → X) : Prop :=
  ∃ A₁ A₂ A₃ : E →L[ℝ] E, IsPerovTHR2ContractionWith P b q T f A₁ A₂ A₃

/-- Definitional unfolding of `IsPerovTHR2Contraction`. -/
lemma isPerovTHR2Contraction_def (P : Set E) (b : ℝ) (q : X → X → E) (T f : X → X) :
    IsPerovTHR2Contraction P b q T f =
      (∃ A₁ A₂ A₃ : E →L[ℝ] E, IsPerovTHR2ContractionWith P b q T f A₁ A₂ A₃) := rfl

/-- Characterization of `IsPerovTHR2Contraction`. -/
@[grind =]
lemma isPerovTHR2Contraction_iff {P : Set E} {b : ℝ} {q : X → X → E} {T f : X → X} :
    IsPerovTHR2Contraction P b q T f ↔
      ∃ A₁ A₂ A₃ : E →L[ℝ] E, IsPerovTHR2ContractionWith P b q T f A₁ A₂ A₃ := Iff.rfl

/-- Over a Banach space $E$, `gelfandRadius A₃ < 1` implies `IsUnit (1 - A₃)` by Neumann-series
invertibility, so `IsPerovTHR2ContractionWith` implies `IsPerovTHR2ContractionRawWith`. -/
theorem IsPerovTHR2ContractionWith.toRaw [CompleteSpace E] {P : Set E} {b : ℝ} {q : X → X → E}
    {T f : X → X} {A₁ A₂ A₃ : E →L[ℝ] E}
    (h : IsPerovTHR2ContractionWith P b q T f A₁ A₂ A₃) :
    IsPerovTHR2ContractionRawWith P b q T f A₁ A₂ A₃ :=
  ⟨h.1, h.2.1, h.2.2.1, ConeMetric.isUnit_one_sub_of_gelfandRadius_lt_one h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Over a Banach space $E$, any Perov $THR_2$-contraction satisfies
`IsPerovTHR2ContractionRaw`. -/
theorem IsPerovTHR2Contraction.toRaw [CompleteSpace E] {P : Set E} {b : ℝ} {q : X → X → E}
    {T f : X → X} (h : IsPerovTHR2Contraction P b q T f) :
    IsPerovTHR2ContractionRaw P b q T f :=
  let ⟨A₁, A₂, A₃, hA⟩ := h
  ⟨A₁, A₂, A₃, hA.toRaw⟩

/-- A self-map $f : X \to X$ is a *Perov $HR_2$-contraction* with operators
$A_1, A_2, A_3 : E \to_L E$ if it satisfies `IsPerovTHR2ContractionWith` with $T = \mathrm{id}$. -/
abbrev IsPerovHR2ContractionWith (P : Set E) (b : ℝ) (q : X → X → E) (f : X → X)
    (A₁ A₂ A₃ : E →L[ℝ] E) : Prop :=
  IsPerovTHR2ContractionWith P b q id f A₁ A₂ A₃

/-- Definitional unfolding of `IsPerovHR2ContractionWith`. -/
lemma isPerovHR2ContractionWith_def (P : Set E) (b : ℝ) (q : X → X → E) (f : X → X)
    (A₁ A₂ A₃ : E →L[ℝ] E) :
    IsPerovHR2ContractionWith P b q f A₁ A₂ A₃ =
      IsPerovTHR2ContractionWith P b q id f A₁ A₂ A₃ := rfl

/-- Characterization of `IsPerovHR2ContractionWith`. -/
@[grind =]
lemma isPerovHR2ContractionWith_iff {P : Set E} {b : ℝ} {q : X → X → E} {f : X → X}
    {A₁ A₂ A₃ : E →L[ℝ] E} :
    IsPerovHR2ContractionWith P b q f A₁ A₂ A₃ ↔
      (∀ x ∈ P, A₁ x ∈ P) ∧ (∀ x ∈ P, A₂ x ∈ P) ∧ (∀ x ∈ P, A₃ x ∈ P) ∧
        gelfandRadius A₃ < 1 ∧ gelfandRadius (b • (Ring.inverse (1 - A₃) * (A₁ + A₂))) < 1 ∧
        ∀ x₁ x₂ : X,
          ConeMetric.coneLe P (q (f x₁) (f x₂))
            (A₁ (q x₁ x₂) + A₂ (q x₁ (f x₁)) + A₃ (q x₂ (f x₂))) := Iff.rfl

/-- A self-map $f : X \to X$ is a *Perov $HR_2$-contraction* if it satisfies
`IsPerovTHR2Contraction` with $T = \mathrm{id}$. -/
abbrev IsPerovHR2Contraction (P : Set E) (b : ℝ) (q : X → X → E) (f : X → X) : Prop :=
  IsPerovTHR2Contraction P b q id f

/-- Definitional unfolding of `IsPerovHR2Contraction`. -/
lemma isPerovHR2Contraction_def (P : Set E) (b : ℝ) (q : X → X → E) (f : X → X) :
    IsPerovHR2Contraction P b q f = IsPerovTHR2Contraction P b q id f := rfl

/-- Characterization of `IsPerovHR2Contraction`. -/
@[grind =]
lemma isPerovHR2Contraction_iff {P : Set E} {b : ℝ} {q : X → X → E} {f : X → X} :
    IsPerovHR2Contraction P b q f ↔
      ∃ A₁ A₂ A₃ : E →L[ℝ] E, IsPerovHR2ContractionWith P b q f A₁ A₂ A₃ := Iff.rfl

end PerovTHR2

/-! ### Unit-Interval Planar Cone $b$-Metric and Generalized $c$-Distance Models -/

section UnitIntervalModels

/-- Power-rescaled planar cone distance $d_{\alpha, p}(x, y) = (|x - y|^p, \alpha |x - y|^p)$
on $[0, 1]$ valued in $\ell^\infty(\mathrm{Fin}\ 2)$. -/
@[expose] noncomputable def unitIntervalRpowDist (α p : ℝ) (x y : Set.Icc (0 : ℝ) 1) :
    PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp ⊤ ![|(x : ℝ) - y| ^ p, α * |(x : ℝ) - y| ^ p]

/-- Definitional unfolding of `unitIntervalRpowDist`. -/
lemma unitIntervalRpowDist_def (α p : ℝ) (x y : Set.Icc (0 : ℝ) 1) :
    unitIntervalRpowDist α p x y =
      WithLp.toLp ⊤ ![|(x : ℝ) - y| ^ p, α * |(x : ℝ) - y| ^ p] := rfl

/-- Zeroth coordinate of `unitIntervalRpowDist α p x y`. -/
@[simp]
lemma unitIntervalRpowDist_apply_zero (α p : ℝ) (x y : Set.Icc (0 : ℝ) 1) :
    unitIntervalRpowDist α p x y 0 = |(x : ℝ) - y| ^ p := rfl

/-- First coordinate of `unitIntervalRpowDist α p x y`. -/
@[simp]
lemma unitIntervalRpowDist_apply_one (α p : ℝ) (x y : Set.Icc (0 : ℝ) 1) :
    unitIntervalRpowDist α p x y 1 = α * |(x : ℝ) - y| ^ p := rfl

private lemma unitIntervalRpowDist_eq_rpowConeDist (α p : ℝ) :
    unitIntervalRpowDist α p = ConeMetric.rpowConeDist (WithLp.toLp ⊤ ![1, α]) dist p := by
  ext x y i
  fin_cases i <;> simp [unitIntervalRpowDist, Subtype.dist_eq, Real.dist_eq, mul_comm]

private lemma dirVec_mem_posConePiLpTwo {α : ℝ} (hα : 0 ≤ α) :
    WithLp.toLp ⊤ ![1, α] ∈ ConeMetric.posConePiLpTwo := by
  rw [ConeMetric.mem_posConePiLpTwo_iff]
  intro i
  fin_cases i
  · exact zero_le_one
  · exact hα

/-- For any metric-like function $\varphi : [0, 1] \times [0, 1] \to \mathbb{R}$, $\alpha \ge 0$,
$p \ge 1$, and $b \ge 2^{p - 1}$, the map
$(x, y) \mapsto (\varphi(x, y)^p, \alpha \varphi(x, y)^p)$ is a cone $b$-metric on $[0, 1]$ over
`ConeMetric.posConePiLpTwo`. -/
theorem unitIntervalPhiRpowDist_isConeBMetric {α p b : ℝ} (hα : 0 ≤ α) (hp : 1 ≤ p)
    (hb : (2 : ℝ) ^ (p - 1) ≤ b) {φ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ}
    (hφ_nonneg : ∀ x y, 0 ≤ φ x y) (hφ_zero : ∀ x y, φ x y = 0 ↔ x = y)
    (hφ_symm : ∀ x y, φ x y = φ y x) (hφ_tri : ∀ x y z, φ x z ≤ φ x y + φ y z) :
    ConeMetric.IsConeBMetric ConeMetric.posConePiLpTwo b
      (ConeMetric.rpowConeDist (WithLp.toLp ⊤ ![1, α]) φ p) :=
  (ConeMetric.isConeBMetric_rpowConeDist ConeMetric.isCone_posConePiLpTwo
    (dirVec_mem_posConePiLpTwo hα) (fun h ↦ by
      have h0 : (WithLp.toLp ⊤ ![1, α]) 0 = (0 : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) 0 := by rw [h]
      norm_num at h0)
    hp hφ_nonneg hφ_zero hφ_symm hφ_tri).mono_const ConeMetric.isCone_posConePiLpTwo hb

/-- For $\alpha \ge 0$ and $p \ge 1$, `unitIntervalRpowDist α p` is a cone $b$-metric on $[0, 1]$
over `ConeMetric.posConePiLpTwo` with constant $b = 2^{p - 1}$. -/
theorem unitIntervalRpowDist_isConeBMetric {α p : ℝ} (hα : 0 ≤ α) (hp : 1 ≤ p) :
    ConeMetric.IsConeBMetric ConeMetric.posConePiLpTwo (2 ^ (p - 1))
      (unitIntervalRpowDist α p) := by
  rw [unitIntervalRpowDist_eq_rpowConeDist]
  exact unitIntervalPhiRpowDist_isConeBMetric hα hp le_rfl
    (fun _ _ ↦ dist_nonneg) (fun _ _ ↦ dist_eq_zero) dist_comm dist_triangle

/-- For $\alpha \ge 0$, $p \ge 1$, and any constant $b \ge 2^{p - 1}$, `unitIntervalRpowDist α p`
is a cone $b$-metric on $[0, 1]$ over `ConeMetric.posConePiLpTwo`. -/
theorem unitIntervalRpowDist_isConeBMetric_of_le {α p b : ℝ} (hα : 0 ≤ α) (hp : 1 ≤ p)
    (hb : 2 ^ (p - 1) ≤ b) :
    ConeMetric.IsConeBMetric ConeMetric.posConePiLpTwo b (unitIntervalRpowDist α p) :=
  (unitIntervalRpowDist_isConeBMetric hα hp).mono_const ConeMetric.isCone_posConePiLpTwo hb

/-- For $\alpha \ge 0$ and $p \ge 1$, $([0, 1], \mathrm{unitIntervalRpowDist}\ \alpha\ p)$ is a
complete cone $b$-metric space over `ConeMetric.posConePiLpTwo`. -/
theorem unitIntervalRpowDist_isComplete {α p : ℝ} (hα : 0 ≤ α) (hp : 1 ≤ p) :
    ConeMetric.IsComplete ConeMetric.posConePiLpTwo (unitIntervalRpowDist α p) := by
  rw [unitIntervalRpowDist_eq_rpowConeDist]
  have hcomp : CompleteSpace (Set.Icc (0 : ℝ) 1) := isClosed_Icc.completeSpace_coe
  exact ConeMetric.isComplete_rpowConeDist_dist ConeMetric.isCone_posConePiLpTwo
    ConeMetric.interior_posConePiLpTwo_nonempty (dirVec_mem_posConePiLpTwo hα) hp

/-- Planar generalized $c$-distance $q_{a, \eta, p}(x, y) = (a y^p, \eta a y^p)$ on $[0, 1]$
valued in $\ell^\infty(\mathrm{Fin}\ 2)$. -/
@[expose] noncomputable def unitIntervalCDist (a η p : ℝ) (_x y : Set.Icc (0 : ℝ) 1) :
    PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp ⊤ ![a * (y : ℝ) ^ p, η * a * (y : ℝ) ^ p]

/-- Definitional unfolding of `unitIntervalCDist`. -/
lemma unitIntervalCDist_def (a η p : ℝ) (_x y : Set.Icc (0 : ℝ) 1) :
    unitIntervalCDist a η p _x y =
      WithLp.toLp ⊤ ![a * (y : ℝ) ^ p, η * a * (y : ℝ) ^ p] := rfl

/-- Zeroth coordinate of `unitIntervalCDist a η p x y`. -/
@[simp]
lemma unitIntervalCDist_apply_zero (a η p : ℝ) (_x y : Set.Icc (0 : ℝ) 1) :
    unitIntervalCDist a η p _x y 0 = a * (y : ℝ) ^ p := rfl

/-- First coordinate of `unitIntervalCDist a η p x y`. -/
@[simp]
lemma unitIntervalCDist_apply_one (a η p : ℝ) (_x y : Set.Icc (0 : ℝ) 1) :
    unitIntervalCDist a η p _x y 1 = η * a * (y : ℝ) ^ p := rfl

/-- For $p > 0$, `unitIntervalCDist a η p` is jointly continuous on $[0, 1] \times [0, 1]$. -/
theorem unitIntervalCDist_continuous {a η p : ℝ} (hp : 0 < p) :
    Continuous (fun z : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
      unitIntervalCDist a η p z.1 z.2) := by
  have hcoord : Continuous (fun z : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
      ![a * (z.2 : ℝ) ^ p, η * a * (z.2 : ℝ) ^ p]) := by
    rw [continuous_pi_iff]
    intro i
    have hrpow : Continuous (fun z : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦
        (z.2 : ℝ) ^ p) :=
      (Real.continuous_rpow_const hp.le).comp (continuous_subtype_val.comp continuous_snd)
    fin_cases i
    · dsimp only
      exact hrpow.const_mul a
    · dsimp only
      exact hrpow.const_mul (η * a)
  exact (PiLp.continuous_toLp ⊤ (fun _ : Fin 2 ↦ ℝ)).comp hcoord

/-- Sequential continuity of `unitIntervalCDist a η p` with respect to cone convergence under
`unitIntervalRpowDist α p` for $\alpha \ge 0$ and $p \ge 1$. -/
theorem unitIntervalCDist_seqContinuous {α a η p : ℝ} (hα : 0 ≤ α) (hp : 1 ≤ p)
    {u v : ℕ → Set.Icc (0 : ℝ) 1} {x y : Set.Icc (0 : ℝ) 1}
    (hu : ConeMetric.ConvergesTo ConeMetric.posConePiLpTwo (unitIntervalRpowDist α p) u x)
    (hv : ConeMetric.ConvergesTo ConeMetric.posConePiLpTwo (unitIntervalRpowDist α p) v y) :
    Tendsto (fun n ↦ unitIntervalCDist a η p (u n) (v n)) atTop
      (𝓝 (unitIntervalCDist a η p x y)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have htend_metric : ∀ {w : ℕ → Set.Icc (0 : ℝ) 1} {z : Set.Icc (0 : ℝ) 1},
      ConeMetric.ConvergesTo ConeMetric.posConePiLpTwo (unitIntervalRpowDist α p) w z →
      Tendsto w atTop (𝓝 z) := by
    intro w z hw
    rw [Metric.tendsto_atTop]
    intro ε hε
    let c : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ ![ε ^ p, (α + 1) * ε ^ p]
    have hc : ConeMetric.coneLl ConeMetric.posConePiLpTwo 0 c := by
      rw [ConeMetric.coneLl_posConePiLpTwo_iff]
      intro i
      fin_cases i
      · simpa [c] using Real.rpow_pos_of_pos hε p
      · simpa [c] using mul_pos (by linarith) (Real.rpow_pos_of_pos hε p)
    obtain ⟨k, hk⟩ := hw c hc
    refine ⟨k + 1, fun n hn ↦ ?_⟩
    have hll := ConeMetric.coneLl_posConePiLpTwo_iff.mp (hk n (by omega)) 0
    simp only [unitIntervalRpowDist_apply_zero, c, Matrix.cons_val_zero] at hll
    rw [Subtype.dist_eq, Real.dist_eq]
    by_contra! hle
    exact absurd (Real.rpow_le_rpow hε.le hle hp_pos.le) (not_le.mpr hll)
  exact ((unitIntervalCDist_continuous hp_pos).tendsto (x, y)).comp
    ((htend_metric hu).prodMk_nhds (htend_metric hv))

/-- For $\alpha \ge 1$, $a > 0$, $\eta \ge 1$, $p > 1$, and any $b \ge 2^{p - 1}$,
`unitIntervalCDist a η p` is a generalized $c$-distance on
$([0, 1], \mathrm{unitIntervalRpowDist}\ \alpha\ p)$ over `ConeMetric.posConePiLpTwo` with
parameter $b$. -/
theorem unitIntervalCDist_isGeneralizedCDistance {α a η p b : ℝ}
    (hα : 1 ≤ α) (ha : 0 < a) (hη : 1 ≤ η) (hp : 1 < p) (hb : (2 : ℝ) ^ (p - 1) ≤ b) :
    ConeMetric.IsGeneralizedCDistance ConeMetric.posConePiLpTwo b
      (unitIntervalRpowDist α p) (unitIntervalCDist a η p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hη_pos : 0 < η := zero_lt_one.trans_le hη
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have hb_ge : 1 ≤ b := (Real.one_le_rpow one_le_two (by linarith)).trans hb
  have hq1 : ∀ x y : Set.Icc (0 : ℝ) 1,
      ConeMetric.coneLe ConeMetric.posConePiLpTwo 0 (unitIntervalCDist a η p x y) := by
    intro x y
    rw [ConeMetric.coneLe_posConePiLpTwo_iff]
    intro i
    fin_cases i
    · simpa using mul_nonneg ha.le (Real.rpow_nonneg y.2.1 p)
    · simpa using mul_nonneg (mul_nonneg hη_pos.le ha.le) (Real.rpow_nonneg y.2.1 p)
  refine ⟨hq1, ?_, ?_, ?_⟩
  · intro x y z
    rw [ConeMetric.coneLe_posConePiLpTwo_iff]
    have hxy := ConeMetric.coneLe_posConePiLpTwo_iff.mp (hq1 x y)
    have hyz := ConeMetric.coneLe_posConePiLpTwo_iff.mp (hq1 y z)
    intro i
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    have h0_xy : 0 ≤ unitIntervalCDist a η p x y i := by simpa using hxy i
    have h0_yz : 0 ≤ unitIntervalCDist a η p y z i := by simpa using hyz i
    calc unitIntervalCDist a η p x z i
        = unitIntervalCDist a η p y z i := by
          fin_cases i <;> simp
      _ ≤ unitIntervalCDist a η p x y i + unitIntervalCDist a η p y z i :=
          le_add_of_nonneg_left h0_xy
      _ ≤ b * (unitIntervalCDist a η p x y i + unitIntervalCDist a η p y z i) :=
          le_mul_of_one_le_left (add_nonneg h0_xy h0_yz) hb_ge
  · intro u v v₀ e he hv huv
    have hconst : ConeMetric.ConvergesTo ConeMetric.posConePiLpTwo
        (unitIntervalRpowDist α p) (fun _ ↦ u) u := by
      intro c hc
      refine ⟨0, fun _ _ ↦ ?_⟩
      have hself : unitIntervalRpowDist α p u u = 0 := by
        ext i
        fin_cases i <;> simp [Real.zero_rpow hp_pos.ne']
      rwa [hself]
    have htend := unitIntervalCDist_seqContinuous (a := a) (η := η) hα_pos.le hp.le hconst hv
    rw [ConeMetric.coneLe_posConePiLpTwo_iff]
    intro i
    have htend_i : Tendsto (fun n ↦ unitIntervalCDist a η p u (v n) i) atTop
        (𝓝 (unitIntervalCDist a η p u v₀ i)) :=
      (PiLp.continuous_apply ⊤ (fun _ : Fin 2 ↦ ℝ) i).continuousAt.tendsto.comp htend
    have hle_e : unitIntervalCDist a η p u v₀ i ≤ e i :=
      le_of_tendsto htend_i (Eventually.of_forall fun n ↦
        ConeMetric.coneLe_posConePiLpTwo_iff.mp (huv n) i)
    have he_nonneg : 0 ≤ e i := ConeMetric.mem_posConePiLpTwo_iff.mp he i
    simpa only [PiLp.smul_apply, smul_eq_mul] using
      hle_e.trans (le_mul_of_one_le_left he_nonneg hb_ge)
  · intro eStar heStar
    rw [ConeMetric.mem_interior_posConePiLpTwo_iff] at heStar
    have heStar0 : 0 < eStar 0 := heStar 0
    have heStar1 : 0 < eStar 1 := heStar 1
    let m : ℝ := min (eStar 0) (eStar 1 / α)
    have hm_pos : 0 < m := lt_min heStar0 (div_pos heStar1 hα_pos)
    let e : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ⊤ ![a * m, η * a * m]
    refine ⟨e, ConeMetric.mem_interior_posConePiLpTwo_iff.mpr fun i ↦ ?_, fun x y z hzx hzy ↦ ?_⟩
    · fin_cases i
      · exact mul_pos ha hm_pos
      · exact mul_pos (mul_pos hη_pos ha) hm_pos
    · have hzx0 := ConeMetric.coneLl_posConePiLpTwo_iff.mp hzx 0
      have hzy0 := ConeMetric.coneLl_posConePiLpTwo_iff.mp hzy 0
      simp only [unitIntervalCDist_apply_zero, e, Matrix.cons_val_zero] at hzx0 hzy0
      have hxp : (x : ℝ) ^ p < m := lt_of_mul_lt_mul_left hzx0 ha.le
      have hyp : (y : ℝ) ^ p < m := lt_of_mul_lt_mul_left hzy0 ha.le
      have habs_le : |(x : ℝ) - y| ≤ max (x : ℝ) (y : ℝ) :=
        abs_sub_le_iff.mpr
          ⟨by linarith [le_max_left (x : ℝ) (y : ℝ), y.2.1],
           by linarith [le_max_right (x : ℝ) (y : ℝ), x.2.1]⟩
      have hrpow_lt : |(x : ℝ) - y| ^ p < m := by
        have h1 : |(x : ℝ) - y| ^ p ≤ max (x : ℝ) (y : ℝ) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) habs_le hp_pos.le
        rcases le_total (x : ℝ) (y : ℝ) with hxy | hyx
        · rw [max_eq_right hxy] at h1
          exact h1.trans_lt hyp
        · rw [max_eq_left hyx] at h1
          exact h1.trans_lt hxp
      rw [ConeMetric.coneLl_posConePiLpTwo_iff, Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · rw [unitIntervalRpowDist_apply_zero]
        exact hrpow_lt.trans_le (min_le_left _ _)
      · rw [unitIntervalRpowDist_apply_one]
        have hdiv : |(x : ℝ) - y| ^ p < eStar 1 / α := hrpow_lt.trans_le (min_le_right _ _)
        exact (lt_div_iff₀' hα_pos).mp hdiv

end UnitIntervalModels

end Papers.arxiv_2208_12575
