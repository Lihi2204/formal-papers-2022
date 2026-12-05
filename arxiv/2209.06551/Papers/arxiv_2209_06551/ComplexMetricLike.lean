module

public import PaperLib.Topology.MetricLike.ComplexValued

import Mathlib.Tactic

/-!
# Section 2: Complex Valued Metric-Like Spaces

Formalization of Section 2 ("Results and proofs") of A. Hosseini and M. Mohammadzadeh Karizaki,
*On the complex valued metric-like spaces* (`arXiv:2209.06551v1`,
`main.tex`, lines 101–302):

1. **Complex partial order and complex absolute value (`main.tex:103–150`)**: four-case
   decomposition of $\precsim$, three-case decomposition of $\precnsim$, modulus monotonicity
   $0 \precsim z_1 \precnsim z_2 \implies |z_1| < |z_2|$, mixed transitivity
   $z_1 \precsim z_2 \prec z_3 \implies z_1 \prec z_3$, Example 2.2
   $d(z_1, z_2) = e^{i\theta}(|z_1| + |z_2|)$ ($0 \le \theta \le \pi/2$), and nonnegativity of
   $|\cdot|_c$.
2. **Open balls, complex partial metrics, and completeness (`main.tex:152–189`)**: Definition 2.3
   (open balls), Definition 2.4 (complex valued partial metrics), Definition 2.5 (convergence,
   Cauchy sequences, and completeness vs. weak completeness), together with the Section 2 erratum
   counterexample (`erratum_weaklyComplete_not_isComplete_counterexample`) and zero-self-distance
   equivalence (`repaired_completeness_equiv_when_self_zero`).
3. **Quasi-equal and completely separate points (`main.tex:202–225`)**: Remark 2.6 non-uniqueness
   of limits on $(\mathbb{C}, i\max\{|x|, |y|\})$, Definition 2.7 (`QuasiEqual`), Definition 2.8
   (`CompletelySeparate`), Theorem 2.9 (`theorem_2_9_no_convergesTo_completelySeparate`), and its
   corollary (`corollary_completelySeparate_not_quasiEqual`).
4. **Cluster points, convergence criterion, limit points, and closed sets (`main.tex:227–288`)**:
   Definition 2.10 (`closure`), ball-intersection characterization and $A \subseteq \overline{A}$,
   Theorem `\ref{1}` (`theorem_2_11_convergesTo_iff_tendsto_norm`), Theorem `\ref{2*}`
   (`theorem_2_12_mem_closure_iff_seq`), Definition 2.13 (`derivedSet`, `IsClosedSet`), and
   Theorem 2.14 (`theorem_2_14_closure_eq_union_derivedSet`).
5. **Complex diameter and boundedness (`main.tex:291–301`)**: Definition 2.15 (`ediam`,
   `IsBoundedSet`, `diam`), Example 2.16 ($\mathrm{diam}_c(\{3 < |z| < 5\}) = 2(1 + i)$ under
   $d(z_1, z_2) = (1 + i)(|z_1| + |z_2|)$), and a joint intended-domain inhabitation witness.

## Main declarations

- **Section 2 definitions (`public abbrev` recalls of `ComplexMetric.*`)**:
  `Papers.arxiv_2209_06551.complexLe`, `Papers.arxiv_2209_06551.complexLt`,
  `Papers.arxiv_2209_06551.complexStrictLt`, `Papers.arxiv_2209_06551.IsPositiveComplex`,
  `Papers.arxiv_2209_06551.IsComplexMetricLike`, `Papers.arxiv_2209_06551.complexAbs`,
  `Papers.arxiv_2209_06551.complexBall`, `Papers.arxiv_2209_06551.IsComplexPartialMetric`,
  `Papers.arxiv_2209_06551.ConvergesTo`, `Papers.arxiv_2209_06551.IsCauchySeq`,
  `Papers.arxiv_2209_06551.IsComplete`, `Papers.arxiv_2209_06551.IsWeaklyComplete`,
  `Papers.arxiv_2209_06551.QuasiEqual`, `Papers.arxiv_2209_06551.CompletelySeparate`,
  `Papers.arxiv_2209_06551.IsClusterPoint`, `Papers.arxiv_2209_06551.closure`,
  `Papers.arxiv_2209_06551.IsLimitPoint`, `Papers.arxiv_2209_06551.derivedSet`,
  `Papers.arxiv_2209_06551.IsClosedSet`, `Papers.arxiv_2209_06551.ediam`,
  `Papers.arxiv_2209_06551.IsBoundedSet`, `Papers.arxiv_2209_06551.diam`.
- `Papers.arxiv_2209_06551.complexOrder_le_iff_cases`,
  `Papers.arxiv_2209_06551.complexOrder_lt_iff_cases`,
  `Papers.arxiv_2209_06551.complexOrder_norm_lt_of_nonneg_of_lt`,
  `Papers.arxiv_2209_06551.complexOrder_strictLt_of_le_of_strictLt`,
  `Papers.arxiv_2209_06551.example_2_2_phaseNormSumDist`,
  `Papers.arxiv_2209_06551.complexAbs_nonneg`.
- `Papers.arxiv_2209_06551.erratum_completeness_implies_weaklyComplete`,
  `Papers.arxiv_2209_06551.erratum_weaklyComplete_not_isComplete_counterexample`,
  `Papers.arxiv_2209_06551.repaired_completeness_equiv_when_self_zero`.
- `Papers.arxiv_2209_06551.remark_2_6_nonunique_limits`,
  `Papers.arxiv_2209_06551.example_2_7_quasiEqual`,
  `Papers.arxiv_2209_06551.theorem_2_9_no_convergesTo_completelySeparate`,
  `Papers.arxiv_2209_06551.corollary_completelySeparate_not_quasiEqual`.
- `Papers.arxiv_2209_06551.closure_iff_ball_inter_nonempty`,
  `Papers.arxiv_2209_06551.subset_closure_cvml`,
  `Papers.arxiv_2209_06551.theorem_2_11_convergesTo_iff_tendsto_norm`,
  `Papers.arxiv_2209_06551.theorem_2_12_mem_closure_iff_seq`,
  `Papers.arxiv_2209_06551.theorem_2_14_closure_eq_union_derivedSet`,
  `Papers.arxiv_2209_06551.isClosedSet_iff_closure_eq`.
- `Papers.arxiv_2209_06551.example_2_16_complex_diam`,
  `Papers.arxiv_2209_06551.intendedDomain_shiftedNormDist_witness`.

## Source correspondence

- `main.tex` (`arXiv:2209.06551v1`), Section 2:
  - Lines 103–120 (Complex partial order):
    `Papers.arxiv_2209_06551.complexLe` (`ComplexMetric.le`),
    `Papers.arxiv_2209_06551.complexLt` (`ComplexMetric.lt`),
    `Papers.arxiv_2209_06551.complexStrictLt` (`ComplexMetric.strictLt`),
    `Papers.arxiv_2209_06551.IsPositiveComplex` (`ComplexMetric.IsPositive`),
    `Papers.arxiv_2209_06551.complexOrder_le_iff_cases`,
    `Papers.arxiv_2209_06551.complexOrder_lt_iff_cases`,
    `Papers.arxiv_2209_06551.complexOrder_norm_lt_of_nonneg_of_lt`,
    `Papers.arxiv_2209_06551.complexOrder_strictLt_of_le_of_strictLt`.
  - Lines 128–137 (Definition 2.1, CVML):
    `Papers.arxiv_2209_06551.IsComplexMetricLike` (`ComplexMetric.IsComplexMetricLike`).
  - Lines 141–146 (Example 2.2): `Papers.arxiv_2209_06551.example_2_2_phaseNormSumDist`.
  - Lines 148–150 ($|\cdot|_c$):
    `Papers.arxiv_2209_06551.complexAbs` (`ComplexMetric.abs`),
    `Papers.arxiv_2209_06551.complexAbs_nonneg`.
  - Lines 152–156 (Definition 2.3, open balls):
    `Papers.arxiv_2209_06551.complexBall` (`ComplexMetric.ball`).
  - Lines 165–174 (Definition 2.4, complex valued partial metric):
    `Papers.arxiv_2209_06551.IsComplexPartialMetric` (`ComplexMetric.IsComplexPartialMetric`).
  - Lines 176–189 (Definition 2.5, convergence, Cauchy, completeness):
    `Papers.arxiv_2209_06551.ConvergesTo` (`ComplexMetric.ConvergesTo`),
    `Papers.arxiv_2209_06551.IsCauchySeq` (`ComplexMetric.IsCauchySeq`),
    `Papers.arxiv_2209_06551.IsComplete` (`ComplexMetric.IsComplexMetricLikeComplete`),
    `Papers.arxiv_2209_06551.IsWeaklyComplete` (`ComplexMetric.IsWeaklyComplete`),
    `Papers.arxiv_2209_06551.erratum_completeness_implies_weaklyComplete`,
    `Papers.arxiv_2209_06551.erratum_weaklyComplete_not_isComplete_counterexample`,
    `Papers.arxiv_2209_06551.repaired_completeness_equiv_when_self_zero`.
  - Lines 202–203 (Remark 2.6): `Papers.arxiv_2209_06551.remark_2_6_nonunique_limits`.
  - Lines 207–209 (Definition 2.7, quasi-equal):
    `Papers.arxiv_2209_06551.QuasiEqual` (`ComplexMetric.QuasiEqual`),
    `Papers.arxiv_2209_06551.example_2_7_quasiEqual`.
  - Lines 211–213 (Definition 2.8, completely separate):
    `Papers.arxiv_2209_06551.CompletelySeparate` (`ComplexMetric.CompletelySeparate`).
  - Lines 215–225 (Theorem 2.9 and corollary):
    `Papers.arxiv_2209_06551.theorem_2_9_no_convergesTo_completelySeparate`,
    `Papers.arxiv_2209_06551.corollary_completelySeparate_not_quasiEqual`.
  - Lines 227–236 (Definition 2.10, cluster points and closure):
    `Papers.arxiv_2209_06551.IsClusterPoint` (`ComplexMetric.IsClusterPoint`),
    `Papers.arxiv_2209_06551.closure` (`ComplexMetric.closure`),
    `Papers.arxiv_2209_06551.closure_iff_ball_inter_nonempty`,
    `Papers.arxiv_2209_06551.subset_closure_cvml`.
  - Lines 238–273 (Theorem `\label{1}`):
    `Papers.arxiv_2209_06551.theorem_2_11_convergesTo_iff_tendsto_norm`.
  - Lines 275–279 (Theorem `\label{2*}`):
    `Papers.arxiv_2209_06551.theorem_2_12_mem_closure_iff_seq`.
  - Lines 282–288 (Definition 2.13 and Theorem 2.14):
    `Papers.arxiv_2209_06551.IsLimitPoint` (`ComplexMetric.IsLimitPoint`),
    `Papers.arxiv_2209_06551.derivedSet` (`ComplexMetric.derivedSet`),
    `Papers.arxiv_2209_06551.IsClosedSet` (`ComplexMetric.IsClosedSet`),
    `Papers.arxiv_2209_06551.theorem_2_14_closure_eq_union_derivedSet`,
    `Papers.arxiv_2209_06551.isClosedSet_iff_closure_eq`.
  - Lines 291–301 (Definition 2.15 and Example 2.16):
    `Papers.arxiv_2209_06551.ediam` (`ComplexMetric.ediam`),
    `Papers.arxiv_2209_06551.IsBoundedSet` (`ComplexMetric.IsBoundedSet`),
    `Papers.arxiv_2209_06551.diam` (`ComplexMetric.diam`),
    `Papers.arxiv_2209_06551.example_2_16_complex_diam`.
-/

@[expose] public section

open Filter Set
open scoped Topology ENNReal

namespace Papers.arxiv_2209_06551

/-! ### Section 2 Definitions (Transparent Recalls) -/

section Definitions

/-- Coordinatewise partial order $z_1 \precsim z_2$ on $\mathbb{C}$ (`main.tex:103–120`). -/
public abbrev complexLe := ComplexMetric.le

/-- Strict coordinatewise partial order $z_1 \precnsim z_2$ on $\mathbb{C}$
(`main.tex:103–120`). -/
public abbrev complexLt := ComplexMetric.lt

/-- Strong coordinatewise strict relation $z_1 \prec z_2$ on $\mathbb{C}$
(`main.tex:103–120`). -/
public abbrev complexStrictLt := ComplexMetric.strictLt

/-- Positive complex number predicate $0 \prec z$ (`main.tex:103–120`). -/
public abbrev IsPositiveComplex := ComplexMetric.IsPositive

/-- Complex valued metric-like (CVML) space predicate (Definition 2.1, `main.tex:128–135`). -/
public abbrev IsComplexMetricLike := @ComplexMetric.IsComplexMetricLike

/-- Coordinatewise complex absolute value $|z|_c = |\mathrm{Re}(z)| + i|\mathrm{Im}(z)|$
(`main.tex:148–150`). -/
public abbrev complexAbs := ComplexMetric.abs

/-- Open ball $N(x_0, r)$ in a CVML space (Definition 2.3, `main.tex:152–156`). -/
public abbrev complexBall := @ComplexMetric.ball

/-- Complex valued partial metric space predicate (Definition 2.4, `main.tex:165–174`). -/
public abbrev IsComplexPartialMetric := @ComplexMetric.IsComplexPartialMetric

/-- Sequential convergence $x_n \to x_0$ in a CVML space (Definition 2.5,
`main.tex:176–189`). -/
public abbrev ConvergesTo := @ComplexMetric.ConvergesTo

/-- Cauchy sequence predicate in a CVML space (Definition 2.5, `main.tex:176–189`). -/
public abbrev IsCauchySeq := @ComplexMetric.IsCauchySeq

/-- Diagonal-limit completeness of a CVML space (Definition 2.5, `main.tex:176–189`). -/
public abbrev IsComplete := @ComplexMetric.IsComplexMetricLikeComplete

/-- Weak completeness (convergence of every Cauchy sequence) of a CVML space (Definition 2.5,
`main.tex:176–189`). -/
public abbrev IsWeaklyComplete := @ComplexMetric.IsWeaklyComplete

/-- Quasi-equal points in a CVML space (Definition 2.7, `main.tex:207–208`). -/
public abbrev QuasiEqual := @ComplexMetric.QuasiEqual

/-- Completely separate points $d(x, x) + d(y, y) \prec d(x, y)$ (Definition 2.8,
`main.tex:211–213`). -/
public abbrev CompletelySeparate := @ComplexMetric.CompletelySeparate

/-- Cluster point of a subset in a CVML space (Definition 2.10, `main.tex:227–233`). -/
public abbrev IsClusterPoint := @ComplexMetric.IsClusterPoint

/-- Closure $\overline{A}$ of a subset in a CVML space (Definition 2.10, `main.tex:227–233`). -/
public abbrev closure := @ComplexMetric.closure

/-- Limit point of a subset in a CVML space (Definition 2.13, `main.tex:282–285`). -/
public abbrev IsLimitPoint := @ComplexMetric.IsLimitPoint

/-- Derived set $A'$ of all limit points of a subset (Definition 2.13, `main.tex:282–285`). -/
public abbrev derivedSet := @ComplexMetric.derivedSet

/-- Closed subset predicate $A' \subseteq A$ in a CVML space (Definition 2.13,
`main.tex:282–285`). -/
public abbrev IsClosedSet := @ComplexMetric.IsClosedSet

/-- Extended complex diameter $\mathrm{ediam}_c(A)$ in $[0, \infty] \times [0, \infty]$
(Definition 2.15, `main.tex:291–294`). -/
public noncomputable abbrev ediam := @ComplexMetric.ediam

/-- Bounded subset predicate in a CVML space (Definition 2.15, `main.tex:291–294`). -/
public abbrev IsBoundedSet := @ComplexMetric.IsBoundedSet

/-- Complex diameter $\mathrm{diam}_c(A)$ of a subset (Definition 2.15, `main.tex:291–294`). -/
public noncomputable abbrev diam := @ComplexMetric.diam

end Definitions

/-! ### Complex Order, Example 2.2, and Complex Absolute Value -/

section OrderAndBasic

/-- Four-case coordinate decomposition of the complex partial order $z_1 \precsim z_2$. -/
theorem complexOrder_le_iff_cases {z₁ z₂ : ℂ} :
    ComplexMetric.le z₁ z₂ ↔
      (z₁.re = z₂.re ∧ z₁.im < z₂.im) ∨
        (z₁.re < z₂.re ∧ z₁.im = z₂.im) ∨
        (z₁.re < z₂.re ∧ z₁.im < z₂.im) ∨
        (z₁.re = z₂.re ∧ z₁.im = z₂.im) :=
  ComplexMetric.le_iff_cases

/-- Three-case coordinate decomposition of the strict complex partial order
$z_1 \precnsim z_2$. -/
theorem complexOrder_lt_iff_cases {z₁ z₂ : ℂ} :
    ComplexMetric.lt z₁ z₂ ↔
      (z₁.re = z₂.re ∧ z₁.im < z₂.im) ∨
        (z₁.re < z₂.re ∧ z₁.im = z₂.im) ∨
        (z₁.re < z₂.re ∧ z₁.im < z₂.im) :=
  ComplexMetric.lt_iff_cases

/-- Modulus strict monotonicity on $\mathbb{C}_{\succsim 0}$:
$0 \precsim z_1 \precnsim z_2 \implies |z_1| < |z_2|$. -/
theorem complexOrder_norm_lt_of_nonneg_of_lt {z₁ z₂ : ℂ} (hz₁ : ComplexMetric.le 0 z₁)
    (h : ComplexMetric.lt z₁ z₂) : ‖z₁‖ < ‖z₂‖ :=
  ComplexMetric.norm_lt_norm_of_nonneg_of_lt hz₁ h

/-- Mixed transitivity for the complex order:
$z_1 \precsim z_2 \prec z_3 \implies z_1 \prec z_3$. -/
theorem complexOrder_strictLt_of_le_of_strictLt {z₁ z₂ z₃ : ℂ} (h₁₂ : ComplexMetric.le z₁ z₂)
    (h₂₃ : ComplexMetric.strictLt z₂ z₃) : ComplexMetric.strictLt z₁ z₃ :=
  ComplexMetric.strictLt_of_le_of_strictLt h₁₂ h₂₃

/-- For $0 \le \theta \le \pi/2$, $d(z_1, z_2) = e^{i\theta}(|z_1| + |z_2|)$ is a CVML on
$\mathbb{C}$ with strictly positive self-distance at $z = 1$. -/
theorem example_2_2_phaseNormSumDist {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2) :
    ComplexMetric.IsComplexMetricLike (ComplexMetric.phaseNormSumDist θ) ∧
      ComplexMetric.lt 0 (ComplexMetric.phaseNormSumDist θ 1 1) := by
  refine ⟨ComplexMetric.isComplexMetricLike_phaseNormSumDist hθ0 hθpi, ?_⟩
  rw [ComplexMetric.lt_iff]
  refine ⟨(ComplexMetric.isComplexMetricLike_phaseNormSumDist hθ0 hθpi).nonneg 1 1, ?_⟩
  intro h0
  rw [ComplexMetric.phaseNormSumDist_apply, eq_comm, mul_eq_zero] at h0
  rcases h0 with hexp | hsum
  · exact Complex.exp_ne_zero _ hexp
  · norm_num at hsum

/-- Complex absolute value nonnegativity: $0 \precsim |z|_c$ for all $z \in \mathbb{C}$. -/
theorem complexAbs_nonneg (z : ℂ) : ComplexMetric.le 0 (ComplexMetric.abs z) :=
  ComplexMetric.abs_nonneg z

end OrderAndBasic

/-! ### Completeness Discrepancy and Repair (`main.tex:187`) -/

section Completeness

/-- Diagonal-limit CVML completeness always implies convergence of every Cauchy sequence. -/
theorem erratum_completeness_implies_weaklyComplete {X : Type*} {d : X → X → ℂ}
    (hd : ComplexMetric.IsComplexMetricLike d)
    (hc : ComplexMetric.IsComplexMetricLikeComplete d) :
    ComplexMetric.IsWeaklyComplete d :=
  hc.isWeaklyComplete hd

/-- `(Set.Ioc (0 : ℝ) 1, ComplexMetric.onePlusIMaxDist)` is a nonempty complex valued partial
metric space (and hence a CVML space) in which every Cauchy sequence converges (`IsWeaklyComplete`),
yet fails the diagonal-limit completeness condition (`¬ IsComplete`). -/
theorem erratum_weaklyComplete_not_isComplete_counterexample :
    ComplexMetric.IsComplexPartialMetric ComplexMetric.onePlusIMaxDist ∧
      ComplexMetric.IsComplexMetricLike ComplexMetric.onePlusIMaxDist ∧
      ComplexMetric.IsWeaklyComplete ComplexMetric.onePlusIMaxDist ∧
      ¬ ComplexMetric.IsComplexMetricLikeComplete ComplexMetric.onePlusIMaxDist :=
  ⟨ComplexMetric.isComplexPartialMetric_onePlusIMaxDist,
    ComplexMetric.isComplexPartialMetric_onePlusIMaxDist.isComplexMetricLike,
    ComplexMetric.isWeaklyComplete_onePlusIMaxDist,
    ComplexMetric.not_isComplete_onePlusIMaxDist⟩

/-- When self-distances vanish everywhere ($d(x, x) = 0$ for all $x$), convergence of every Cauchy
sequence is equivalent to diagonal-limit CVML completeness. -/
theorem repaired_completeness_equiv_when_self_zero {X : Type*} {d : X → X → ℂ}
    (hd : ComplexMetric.IsComplexMetricLike d) (hself : ∀ x : X, d x x = 0) :
    ComplexMetric.IsWeaklyComplete d ↔ ComplexMetric.IsComplexMetricLikeComplete d :=
  hd.isWeaklyComplete_iff_isComplete_of_self_eq_zero hself

end Completeness

/-! ### Quasi-Equal Points, Completely Separate Points, and Main Theorems -/

section MainTheorems

/-- In $(\mathbb{C}, i\max\{|\cdot|, |\cdot|\})$, the sequence $x_n = i/(n + 1)$ converges to both
$i$ and $2i$ ($i \ne 2i$). -/
theorem remark_2_6_nonunique_limits :
    ComplexMetric.IsComplexMetricLike ComplexMetric.iMaxNormDist ∧
      ComplexMetric.ConvergesTo ComplexMetric.iMaxNormDist
        (fun n : ℕ ↦ Complex.I / ((n : ℂ) + 1)) Complex.I ∧
      ComplexMetric.ConvergesTo ComplexMetric.iMaxNormDist
        (fun n : ℕ ↦ Complex.I / ((n : ℂ) + 1)) (2 * Complex.I) ∧
      (Complex.I : ℂ) ≠ 2 * Complex.I :=
  ⟨ComplexMetric.isComplexMetricLike_iMaxNormDist,
    ComplexMetric.quasiEqual_iMaxNormDist_I_two_I.1,
    ComplexMetric.quasiEqual_iMaxNormDist_I_two_I.2.1,
    ComplexMetric.quasiEqual_iMaxNormDist_I_two_I.2.2.2⟩

/-- In $(\mathbb{C}, i\max\{|x|, |y|\})$, $i$ and $2i$ are quasi-equal points. -/
theorem example_2_7_quasiEqual :
    ComplexMetric.QuasiEqual ComplexMetric.iMaxNormDist Complex.I (2 * Complex.I) :=
  ComplexMetric.quasiEqual_iMaxNormDist_I_two_I.2.2.1

/-- In a CVML space $(X, d)$, there is no sequence converging to two completely separate points. -/
theorem theorem_2_9_no_convergesTo_completelySeparate {X : Type*} {d : X → X → ℂ}
    (hd : ComplexMetric.IsComplexMetricLike d) {x y : X}
    (hsep : ComplexMetric.CompletelySeparate d x y) (seq : ℕ → X) :
    ¬ (ComplexMetric.ConvergesTo d seq x ∧ ComplexMetric.ConvergesTo d seq y) :=
  hd.not_convergesTo_both_of_completelySeparate hsep seq

/-- Completely separate points in a CVML space are not quasi-equal. -/
theorem corollary_completelySeparate_not_quasiEqual {X : Type*} {d : X → X → ℂ}
    (hd : ComplexMetric.IsComplexMetricLike d) {x y : X}
    (hsep : ComplexMetric.CompletelySeparate d x y) :
    ¬ ComplexMetric.QuasiEqual d x y :=
  hd.not_quasiEqual_of_completelySeparate hsep

/-- Closure ball-intersection characterization:
$x_0 \in \overline{A} \iff \forall 0 \prec r,\ (N(x_0, r) \cap A).\mathrm{Nonempty}$. -/
theorem closure_iff_ball_inter_nonempty {X : Type*} {d : X → X → ℂ}
    (hd : ComplexMetric.IsComplexMetricLike d) {A : Set X} {x₀ : X} :
    x₀ ∈ ComplexMetric.closure d A ↔
      ∀ r : ℂ, ComplexMetric.strictLt 0 r → (ComplexMetric.ball d x₀ r ∩ A).Nonempty :=
  hd.mem_closure_iff_ball_inter_nonempty

/-- Subset inclusion into closure: $A \subseteq \overline{A}$. -/
theorem subset_closure_cvml {X : Type*} (d : X → X → ℂ) (A : Set X) :
    A ⊆ ComplexMetric.closure d A :=
  ComplexMetric.subset_closure d A

/-- A sequence $\{x_n\}$ in a CVML space $(X, d)$ converges to $x_0$ iff
$\lim_{n \to +\infty} |d(x_n, x_0) - d(x_0, x_0)| = 0$. -/
theorem theorem_2_11_convergesTo_iff_tendsto_norm {X : Type*} {d : X → X → ℂ}
    (hd : ComplexMetric.IsComplexMetricLike d) {x : ℕ → X} {x₀ : X} :
    ComplexMetric.ConvergesTo d x x₀ ↔
      Tendsto (fun n ↦ ‖d (x n) x₀ - d x₀ x₀‖) atTop (nhds 0) :=
  hd.convergesTo_iff_tendsto_norm

/-- In a CVML space $(X, d)$, $x_0 \in \overline{A}$ iff there exists a sequence
$\{a_n\} \subseteq A$ converging to $x_0$. -/
theorem theorem_2_12_mem_closure_iff_seq {X : Type*} {d : X → X → ℂ}
    (hd : ComplexMetric.IsComplexMetricLike d) {A : Set X} {x₀ : X} :
    x₀ ∈ ComplexMetric.closure d A ↔
      ∃ a : ℕ → X, (∀ n, a n ∈ A) ∧ ComplexMetric.ConvergesTo d a x₀ :=
  hd.mem_closure_iff_exists_seq_convergesTo

/-- In a CVML space $(X, d)$, $\overline{A} = A \cup A'$. -/
theorem theorem_2_14_closure_eq_union_derivedSet {X : Type*} {d : X → X → ℂ}
    (hd : ComplexMetric.IsComplexMetricLike d) (A : Set X) :
    ComplexMetric.closure d A = A ∪ ComplexMetric.derivedSet d A :=
  hd.closure_eq_union_derivedSet A

/-- Closedness equivalence: $A$ is closed ($A' \subseteq A$) iff $\overline{A} = A$. -/
theorem isClosedSet_iff_closure_eq {X : Type*} {d : X → X → ℂ}
    (hd : ComplexMetric.IsComplexMetricLike d) {A : Set X} :
    ComplexMetric.IsClosedSet d A ↔ ComplexMetric.closure d A = A :=
  hd.isClosedSet_iff_closure_eq

end MainTheorems

/-! ### Example 2.16 and Intended-Domain Joint Non-Vacuity Witness -/

section ExamplesAndWitnesses

/-- On $X = \mathbb{C}$ equipped with $d(z_1, z_2) = (1 + i)(|z_1| + |z_2|)$, the annulus
$A = \{z \in \mathbb{C} : 3 < |z| < 5\}$ is bounded with complex diameter
$\mathrm{diam}_c(A) = 2(1 + i)$ (and extended complex diameter $(2, 2)$). -/
theorem example_2_16_complex_diam :
    let d : ℂ → ℂ → ℂ := fun z₁ z₂ ↦ (1 + Complex.I) * ((‖z₁‖ + ‖z₂‖ : ℝ) : ℂ)
    let A : Set ℂ := {z : ℂ | 3 < ‖z‖ ∧ ‖z‖ < 5}
    ComplexMetric.IsComplexMetricLike d ∧
      ComplexMetric.IsBoundedSet d A ∧
      ComplexMetric.diam d A = 2 * (1 + Complex.I) ∧
      ComplexMetric.ediam d A = (2, 2) := by
  intro d A
  have hd_eq : d = fun z₁ z₂ ↦
      ((Real.sqrt 2 : ℝ) : ℂ) * ComplexMetric.phaseNormSumDist (Real.pi / 4) z₁ z₂ := by
    funext z₁ z₂
    have hexp : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
    simp only [d, ComplexMetric.phaseNormSumDist_apply, hexp]
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_one]
      exact congrArg ((↑) : ℝ → ℂ)
        (by rw [mul_div_assoc', Real.mul_self_sqrt (by positivity), div_self two_ne_zero])
    calc
      (1 + Complex.I) * ↑(‖z₁‖ + ‖z₂‖)
        = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) +
            ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I) *
            ↑(‖z₁‖ + ‖z₂‖) := by rw [hsq, one_mul]
      _ = ↑(Real.sqrt 2) * ((↑(Real.sqrt 2 / 2) + ↑(Real.sqrt 2 / 2) * Complex.I) *
            ↑(‖z₁‖ + ‖z₂‖)) := by ring
  have hd_cvml : ComplexMetric.IsComplexMetricLike d := by
    have hbase := ComplexMetric.isComplexMetricLike_phaseNormSumDist
      (by positivity : 0 ≤ Real.pi / 4) (by linarith [Real.pi_pos])
    rw [hd_eq]
    refine ⟨fun x y ↦ ?_, fun x y h ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
    · simpa [mul_assoc] using ComplexMetric.mul_le_mul_of_nonneg_left_ofReal
        (Real.sqrt_nonneg 2) (hbase.nonneg x y)
    · rw [mul_eq_zero] at h
      rcases h with h2 | h0
      · have : Real.sqrt 2 = 0 := Complex.ofReal_eq_zero.mp h2
        linarith [Real.sqrt_pos.mpr zero_lt_two]
      · exact hbase.eq_of_eq_zero h0
    · exact congrArg (fun w ↦ ((Real.sqrt 2 : ℝ) : ℂ) * w) (hbase.symm x y)
    · have htri := ComplexMetric.mul_le_mul_of_nonneg_left_ofReal
        (Real.sqrt_nonneg 2) (hbase.triangle x y z)
      simpa [mul_add] using htri
  have hdiff_abs : ∀ z₁ z₂ : ℂ,
      ComplexMetric.abs (d z₁ z₂ - d z₁ z₁) =
        ((|‖z₂‖ - ‖z₁‖| : ℝ) : ℂ) * (1 + Complex.I) := by
    intro z₁ z₂
    have heq : d z₁ z₂ - d z₁ z₁ = ((‖z₂‖ - ‖z₁‖ : ℝ) : ℂ) * (1 + Complex.I) := by
      simp only [d]
      push_cast
      ring
    rw [heq]
    apply Complex.ext
    · simp [ComplexMetric.abs_re, Complex.mul_re]
    · simp [ComplexMetric.abs_im, Complex.mul_im]
  have hAne : A.Nonempty := ⟨4, by norm_num [A]⟩
  have hdiam := ComplexMetric.diam_eq_of_le_of_forall_lt hAne
    (z := 2 * (1 + Complex.I))
    (by rw [ComplexMetric.le_iff]; norm_num)
    (fun z₁ hz₁ z₂ hz₂ ↦ by
      have h12 : |‖z₂‖ - ‖z₁‖| ≤ 2 := abs_sub_le_iff.mpr
        ⟨by linarith [hz₁.1, hz₁.2, hz₂.1, hz₂.2],
         by linarith [hz₁.1, hz₁.2, hz₂.1, hz₂.2]⟩
      have h21 : |‖z₁‖ - ‖z₂‖| ≤ 2 := by rwa [abs_sub_comm]
      rw [hdiff_abs z₁ z₂, hd_cvml.symm z₁ z₂, hdiff_abs z₂ z₁]
      refine ⟨?_, ?_⟩
      · rw [ComplexMetric.le_iff]
        simp [Complex.mul_re, Complex.mul_im, h12]
      · rw [ComplexMetric.le_iff]
        simp [Complex.mul_re, Complex.mul_im, h21])
    (fun ε hε ↦ by
      let δ := min (ε / 2) (1 / 2)
      have hδpos : 0 < δ := lt_min (half_pos hε) (by norm_num)
      have hδle : δ ≤ 1 / 2 := min_le_right _ _
      have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
      refine ⟨((3 + δ / 2 : ℝ) : ℂ), ?_, ((5 - δ / 2 : ℝ) : ℂ), ?_, ?_, ?_⟩
      · simp only [A, Set.mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith : 0 < 3 + δ / 2)]
        exact ⟨by linarith, by linarith⟩
      · simp only [A, Set.mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith : 0 < 5 - δ / 2)]
        exact ⟨by linarith, by linarith⟩
      · have hnorm1 : ‖((3 + δ / 2 : ℝ) : ℂ)‖ = 3 + δ / 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have hnorm2 : ‖((5 - δ / 2 : ℝ) : ℂ)‖ = 5 - δ / 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have him_eq : (d ((3 + δ / 2 : ℝ) : ℂ) ((5 - δ / 2 : ℝ) : ℂ) -
            d ((3 + δ / 2 : ℝ) : ℂ) ((3 + δ / 2 : ℝ) : ℂ)).re = 2 - δ := by
          simp only [d, hnorm1, hnorm2, Complex.sub_re, Complex.mul_re, Complex.add_re,
            Complex.one_re, Complex.I_re, add_zero, Complex.ofReal_re, one_mul,
            Complex.add_im, Complex.one_im, Complex.I_im, zero_add, Complex.ofReal_im,
            mul_zero, sub_zero]
          ring
        rw [him_eq, abs_of_pos (by linarith)]
        norm_num
        linarith
      · have hnorm1 : ‖((3 + δ / 2 : ℝ) : ℂ)‖ = 3 + δ / 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have hnorm2 : ‖((5 - δ / 2 : ℝ) : ℂ)‖ = 5 - δ / 2 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        have him_eq : (d ((3 + δ / 2 : ℝ) : ℂ) ((5 - δ / 2 : ℝ) : ℂ) -
            d ((3 + δ / 2 : ℝ) : ℂ) ((3 + δ / 2 : ℝ) : ℂ)).im = 2 - δ := by
          simp only [d, hnorm1, hnorm2, Complex.sub_im, Complex.mul_im, Complex.add_re,
            Complex.one_re, Complex.I_re, add_zero, Complex.ofReal_im, mul_zero,
            Complex.add_im, Complex.one_im, Complex.I_im, zero_add, Complex.ofReal_re,
            one_mul, add_zero]
          ring
        rw [him_eq, abs_of_pos (by linarith)]
        norm_num
        linarith)
  refine ⟨hd_cvml, hdiam.1, hdiam.2.1, ?_⟩
  simpa [Complex.mul_re, Complex.mul_im] using hdiam.2.2

/-- **Intended-domain joint non-vacuity witness**: on $\mathbb{C}$, the shifted complex Euclidean
distance $d(x, y) = (1 + i)(\|x - y\| + 1)$ is a genuine non-real CVML space with nonzero
self-distances, completely separate points (`0` and `2`), convergent sequences in the open unit
disc (`1 / (n + 2) → 0`), and unboundedness of `Set.univ`. -/
theorem intendedDomain_shiftedNormDist_witness :
    let d : ℂ → ℂ → ℂ := fun x y ↦ (1 + Complex.I) * ((‖x - y‖ + 1 : ℝ) : ℂ)
    ComplexMetric.IsComplexMetricLike d ∧
      ComplexMetric.lt 0 (d 0 0) ∧
      ComplexMetric.CompletelySeparate d 0 2 ∧
      ComplexMetric.ConvergesTo d (fun n : ℕ ↦ ((1 / ((n : ℝ) + 2) : ℝ) : ℂ)) 0 ∧
      0 ∈ ComplexMetric.closure d {z : ℂ | ‖z‖ < 1} ∧
      ¬ ComplexMetric.IsBoundedSet d Set.univ := by
  intro d
  have hd_cvml : ComplexMetric.IsComplexMetricLike d := by
    refine ⟨fun x y ↦ ?_, fun x y h ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
    · rw [ComplexMetric.le_iff]
      simp only [d, Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.add_re,
        Complex.one_re, Complex.I_re, add_zero, Complex.ofReal_re, one_mul, Complex.add_im,
        Complex.one_im, Complex.I_im, zero_add, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.mul_im]
      exact ⟨by positivity, by positivity⟩
    · rw [mul_eq_zero] at h
      rcases h with h1I | hpos
      · have hre := congrArg Complex.re h1I
        norm_num at hre
      · have hre := congrArg Complex.re hpos
        simp only [Complex.ofReal_re, Complex.zero_re] at hre
        linarith [norm_nonneg (x - y)]
    · simp only [d, norm_sub_rev]
    · rw [ComplexMetric.le_iff]
      have htri : ‖x - y‖ + 1 ≤ (‖x - z‖ + 1) + (‖z - y‖ + 1) := by
        linarith [norm_sub_le_norm_sub_add_norm_sub x z y]
      simp only [d, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.one_re, Complex.I_re, Complex.one_im, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, add_zero, zero_add, mul_zero, sub_zero, one_mul]
      exact ⟨htri, htri⟩
  have hlt0 : ComplexMetric.lt 0 (d 0 0) := by
    rw [ComplexMetric.lt_iff]
    refine ⟨hd_cvml.nonneg 0 0, ?_⟩
    intro h0
    have hre := congrArg Complex.re h0
    norm_num [d] at hre
  have hsep : ComplexMetric.CompletelySeparate d 0 2 := by
    rw [ComplexMetric.completelySeparate_iff, ComplexMetric.strictLt_iff]
    simp only [d, sub_self, norm_zero, zero_sub, norm_neg, Complex.norm_ofNat, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.I_re,
      Complex.one_im, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  have hconv : ComplexMetric.ConvergesTo d (fun n : ℕ ↦ ((1 / ((n : ℝ) + 2) : ℝ) : ℂ)) 0 := by
    rw [hd_cvml.convergesTo_iff_tendsto_norm]
    have heq : (fun n : ℕ ↦ ‖d ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) 0 - d 0 0‖) =
        fun n : ℕ ↦ Real.sqrt 2 * (1 / ((n : ℝ) + 2)) := by
      funext n
      have hsub : d ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) 0 - d 0 0 =
          (1 + Complex.I) * ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) := by
        simp only [d, sub_zero, sub_self, norm_zero, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity : 0 < 1 / ((n : ℝ) + 2))]
        push_cast
        ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 1 / ((n : ℝ) + 2))]
      have h1I : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
        rw [Complex.norm_def, Complex.normSq_apply]
        norm_num
      rw [h1I]
    rw [heq]
    have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (nhds 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two, one_div] using h
    have hlim : Tendsto (fun n : ℕ ↦ Real.sqrt 2 * (1 / ((n : ℝ) + 2))) atTop
        (nhds (Real.sqrt 2 * 0)) := tendsto_const_nhds.mul hdiv
    simpa [mul_zero] using hlim
  have hmem_clos : 0 ∈ ComplexMetric.closure d {z : ℂ | ‖z‖ < 1} := by
    rw [hd_cvml.mem_closure_iff_exists_seq_convergesTo]
    refine ⟨fun n : ℕ ↦ ((1 / ((n : ℝ) + 2) : ℝ) : ℂ), fun n ↦ ?_, hconv⟩
    rw [Set.mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 1 / ((n : ℝ) + 2))]
    have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact (div_lt_one (by positivity)).mpr hn
  have hunb : ¬ ComplexMetric.IsBoundedSet d Set.univ := by
    intro hbdd
    rcases ComplexMetric.isBoundedSet_iff_bddAbove.mp hbdd with ⟨M, _, hM⟩
    have hle := (hM (((M.re + 2 : ℝ) : ℂ)) trivial 0 trivial).1.1
    have hval : |(d (((M.re + 2 : ℝ) : ℂ)) 0 - d (((M.re + 2 : ℝ) : ℂ))
        (((M.re + 2 : ℝ) : ℂ))).re| = |M.re + 2| := by
      simp only [d, sub_zero, sub_self, norm_zero, Complex.norm_real, Real.norm_eq_abs,
        Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.one_re, Complex.I_re,
        add_zero, Complex.ofReal_re, one_mul, Complex.add_im, Complex.one_im,
        Complex.I_im, zero_add, Complex.ofReal_im, mul_zero, sub_zero]
      ring_nf
      exact abs_abs (2 + M.re)
    rw [ComplexMetric.abs_re, hval] at hle
    linarith [le_abs_self (M.re + 2)]
  exact ⟨hd_cvml, hlt0, hsep, hconv, hmem_clos, hunb⟩

end ExamplesAndWitnesses

end Papers.arxiv_2209_06551
