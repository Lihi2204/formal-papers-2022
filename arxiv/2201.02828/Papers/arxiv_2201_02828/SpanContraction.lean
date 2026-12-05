module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Pitera, Łukasz Stettner,
   "Discrete-time risk sensitive portfolio optimization with proportional transaction costs",
   arXiv:2201.02828 (v1), https://arxiv.org/abs/2201.02828. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2201_02828.ControlObjective

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Group.Quotient
import TauCeti.Probability.Quantile

/-!
# Span-Contraction Approach for Risk-Averse Portfolio Optimization

This module formalizes Section 5 (, `main.tex:559-703`) of Marcin
Pitera and Łukasz Stettner, *"Discrete-time risk sensitive portfolio optimization with
proportional transaction costs"* (`arXiv:2201.02828v1`), establishing existence of continuous
bounded solutions to the stationary Bellman equations `\eqref{eq:Bellman0.2}` and
`\eqref{eq:Bellman0}` in the risk-averse regime $\gamma < 0$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_02828.spanSeminorm`,
  `Papers.arxiv_2201_02828.iInf_norm_add_const_eq_spanSeminorm`: span seminorm
  $\|v\|_{\mathrm{sp}} = \sup_{\pi, \pi' \in \mathcal{S}} (v(\pi) - v(\pi')) / 2$ on
  $C(\mathcal{S}, \mathbb{R})$ and centering identity `\eqref{eq:constant}`.
- `Papers.arxiv_2201_02828.SatisfiesMixingCondition`,
  `Papers.arxiv_2201_02828.satisfiesMixingCondition_of_posDensity`,
  `Papers.arxiv_2201_02828.exists_fullSupport_not_satisfiesMixingCondition`: ergodicity/mixing
  hypothesis `\eqref{A.2}`, Remark 5.1 under a continuous strictly positive Lebesgue density, and
  counterexample to the literal full-support statement.
- `Papers.arxiv_2201_02828.restrictedBellmanOp`,
  `Papers.arxiv_2201_02828.spanSeminorm_restrictedBellmanOp_le`: restricted Bellman operator
  $T_\delta$ on $\mathcal{S}_\delta$, $C$-Feller continuity, and uniform span bound
  `\eqref{eq:span.contr.bounded}`.
- `Papers.arxiv_2201_02828.projectionMeasure`,
  `Papers.arxiv_2201_02828.projectionMeasure_real_ge_of_prob_gt`,
  `Papers.arxiv_2201_02828.exists_restrictedBellmanOp_local_contraction`: tilted projection
  measure $\bar{\mu}_{(\pi', v)}$, quantile tail lower bound `\eqref{eq:loc.contr3c}`, and
  Proposition 5.2 (local span-contraction of $T_\delta$).

## Source correspondence

- `\eqref{eq:constant}` (`main.tex:565`): `spanSeminorm`, `iInf_norm_add_const_eq_spanSeminorm`
- `\eqref{A.2}` (`main.tex:570`) & Remark 5.1 (`main.tex:574-576`): `SatisfiesMixingCondition`,
  `satisfiesMixingCondition_of_posDensity`, `exists_fullSupport_not_satisfiesMixingCondition`
- `\eqref{eq:span.contr.bounded}` (`main.tex:579-585`): `restrictedBellmanOp`,
  `spanSeminorm_restrictedBellmanOp_le`
- Proposition 5.2 (`main.tex:588-673`): `projectionMeasure`,
  `projectionMeasure_real_ge_of_prob_gt`, `exists_restrictedBellmanOp_local_contraction`

## Formalization Notes

- In Remark 5.1 (`main.tex:575`), the text states that if $r(1)$ has full support on
  $\mathbb{R}^d$ then `\eqref{A.2}` holds; however, a probability law supported on the dense
  countable set $(\ln \mathbb{Q}_{>0})^2$ has full topological support in $\mathbb{R}^2$ yet
  yields mutually singular pushforwards under $G(\pi, e^{r(1)})$ when the weight ratios
  $\pi_1 / \pi_2$ and $\pi'_1 / \pi'_2$ differ by an irrational factor
  (`exists_fullSupport_not_satisfiesMixingCondition`). Assuming a continuous strictly positive
  Lebesgue density on $\mathbb{R}^d$ suffices (`satisfiesMixingCondition_of_posDensity`).
- In `main.tex:579` and `main.tex:604`, the factor $\gamma < 0$ is printed inside
  $\sup_{\pi' \in \mathcal{S}_\delta}[\gamma \mu^\gamma(\dots)]$, whereas `\eqref{eq:final1}`
  (`main.tex:688`) and `\eqref{eq:Bellman0.2}` (`main.tex:679`) place $\gamma$ outside the
  supremum: $T_\delta v(\pi) = \gamma \sup_{\pi' \in \mathcal{S}_\delta} \mu^\gamma(\dots) =
  \inf_{\pi' \in \mathcal{S}_\delta}[\gamma \mu^\gamma(\dots)]$, with minimizing selectors
  $\pi_v$ matching $\bar{\mu}_{(\pi_{v_2}, v_1)} - \bar{\mu}_{(\pi'_{v_1}, v_2)}$ in
  `main.tex:610`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2201_02828

/-! ### 1. Span seminorm and centering identity `\eqref{eq:constant}` -/

section SpanSeminorm

variable {d : ℕ}

/-- Compactness instance for the portfolio simplex subtype `PortfolioSimplex d`. -/
scoped instance instCompactSpacePortfolioSimplex (d : ℕ) : CompactSpace (PortfolioSimplex d) :=
  isCompact_iff_compactSpace.mp (isCompact_portfolioSimplex d)

lemma nonempty_portfolioSimplex (d : ℕ) [NeZero d] : Nonempty (PortfolioSimplex d) :=
  (portfolioSimplex_nonempty d).to_subtype

/-- Span seminorm $\|v\|_{\mathrm{sp}} = \sup_{\pi, \pi' \in \mathcal{S}} (v(\pi) - v(\pi')) / 2$
on $C(\mathcal{S}, \mathbb{R})$, expressed via the range extrema of $v$. -/
noncomputable def spanSeminorm (v : C(PortfolioSimplex d, ℝ)) : ℝ :=
  (sSup (Set.range v) - sInf (Set.range v)) / 2

lemma spanSeminorm_def (v : C(PortfolioSimplex d, ℝ)) :
    spanSeminorm v = (sSup (Set.range v) - sInf (Set.range v)) / 2 := rfl

private lemma isGreatest_range [NeZero d] (v : C(PortfolioSimplex d, ℝ)) :
    IsGreatest (Set.range v) (sSup (Set.range v)) :=
  have := nonempty_portfolioSimplex d
  (isCompact_range v.continuous).isGreatest_sSup (Set.range_nonempty v)

private lemma isLeast_range [NeZero d] (v : C(PortfolioSimplex d, ℝ)) :
    IsLeast (Set.range v) (sInf (Set.range v)) :=
  have := nonempty_portfolioSimplex d
  (isCompact_range v.continuous).isLeast_sInf (Set.range_nonempty v)

lemma spanSeminorm_nonneg [NeZero d] (v : C(PortfolioSimplex d, ℝ)) : 0 ≤ spanSeminorm v := by
  rw [spanSeminorm_def]; linarith [(isGreatest_range v).2 (isLeast_range v).1]

lemma sub_div_two_le_spanSeminorm [NeZero d] (v : C(PortfolioSimplex d, ℝ))
    (π π' : PortfolioSimplex d) : (v π - v π') / 2 ≤ spanSeminorm v := by
  rw [spanSeminorm_def]
  linarith [(isGreatest_range v).2 (Set.mem_range_self π),
    (isLeast_range v).2 (Set.mem_range_self π')]

lemma abs_sub_le_two_mul_spanSeminorm [NeZero d] (v : C(PortfolioSimplex d, ℝ))
    (π π' : PortfolioSimplex d) : |v π - v π'| ≤ 2 * spanSeminorm v :=
  abs_le.mpr ⟨by linarith [sub_div_two_le_spanSeminorm v π' π],
    by linarith [sub_div_two_le_spanSeminorm v π π']⟩

/-- Equivalence with the two-point supremum definition
$\|v\|_{\mathrm{sp}} = \sup_{\pi, \pi' \in \mathcal{S}} (v(\pi) - v(\pi')) / 2$. -/
theorem spanSeminorm_eq_iSup_sub [NeZero d] (v : C(PortfolioSimplex d, ℝ)) :
    spanSeminorm v = ⨆ (π : PortfolioSimplex d) (π' : PortfolioSimplex d), (v π - v π') / 2 := by
  have := nonempty_portfolioSimplex d
  refine le_antisymm ?_ (ciSup_le fun π ↦ ciSup_le fun π' ↦ sub_div_two_le_spanSeminorm v π π')
  rcases (isGreatest_range v).1 with ⟨π₁, hπ₁⟩; rcases (isLeast_range v).1 with ⟨π₂, hπ₂⟩
  calc spanSeminorm v = (v π₁ - v π₂) / 2 := by rw [spanSeminorm_def, hπ₁, hπ₂]
    _ ≤ ⨆ π', (v π₁ - v π') / 2 :=
      le_ciSup ⟨spanSeminorm v, fun _ ⟨π', h⟩ ↦ h ▸ sub_div_two_le_spanSeminorm v π₁ π'⟩ π₂
    _ ≤ ⨆ π, ⨆ π', (v π - v π') / 2 := le_ciSup ⟨spanSeminorm v, fun _ ⟨π, h⟩ ↦
      h ▸ ciSup_le fun π' ↦ sub_div_two_le_spanSeminorm v π π'⟩ π₁

lemma spanSeminorm_le_norm [NeZero d] (v : C(PortfolioSimplex d, ℝ)) : spanSeminorm v ≤ ‖v‖ := by
  rcases (isGreatest_range v).1 with ⟨π₁, hπ₁⟩; rcases (isLeast_range v).1 with ⟨π₂, hπ₂⟩
  rw [spanSeminorm_def, ← hπ₁, ← hπ₂]; linarith [v.apply_le_norm π₁, v.neg_norm_le_apply π₂]

@[simp]
lemma spanSeminorm_add_const [NeZero d] (v : C(PortfolioSimplex d, ℝ)) (c : ℝ) :
    spanSeminorm (v + ContinuousMap.const (PortfolioSimplex d) c) = spanSeminorm v := by
  have := nonempty_portfolioSimplex d
  simp only [spanSeminorm_eq_iSup_sub, ContinuousMap.add_apply, ContinuousMap.const_apply]
  congr 1 with π; congr 1 with π'; ring

/-- Optimal centering shift $c^*(v) = -(\sup v + \inf v) / 2$ achieving
$\|v + c^*(v)\| = \|v\|_{\mathrm{sp}}$. -/
noncomputable def centeringConst (v : C(PortfolioSimplex d, ℝ)) : ℝ :=
  -(sSup (Set.range v) + sInf (Set.range v)) / 2

lemma norm_add_centeringConst_eq_spanSeminorm [NeZero d] (v : C(PortfolioSimplex d, ℝ)) :
    ‖v + ContinuousMap.const (PortfolioSimplex d) (centeringConst v)‖ = spanSeminorm v := by
  have := nonempty_portfolioSimplex d
  have hmax := isGreatest_range v; have hmin := isLeast_range v
  have h_pt : ∀ π : PortfolioSimplex d,
      ‖(v + ContinuousMap.const (PortfolioSimplex d) (centeringConst v)) π‖ ≤ spanSeminorm v :=
    fun π ↦ by
      simp only [Real.norm_eq_abs, ContinuousMap.add_apply, ContinuousMap.const_apply,
        centeringConst, spanSeminorm_def, abs_le]
      constructor <;> linarith [hmax.2 (Set.mem_range_self π), hmin.2 (Set.mem_range_self π)]
  rcases hmax.1 with ⟨π₁, hπ₁⟩
  have h_le := (v + ContinuousMap.const (PortfolioSimplex d) (centeringConst v)).norm_coe_le_norm π₁
  rw [Real.norm_eq_abs, ContinuousMap.add_apply, ContinuousMap.const_apply, hπ₁,
    show |sSup (Set.range v) + centeringConst v| = spanSeminorm v by
      rw [centeringConst, abs_of_nonneg (by linarith [hmax.2 hmin.1]), spanSeminorm_def]; ring]
    at h_le
  exact le_antisymm ((ContinuousMap.norm_le _ (spanSeminorm_nonneg v)).mpr h_pt) h_le

lemma spanSeminorm_le_norm_add_const [NeZero d] (v : C(PortfolioSimplex d, ℝ)) (c : ℝ) :
    spanSeminorm v ≤ ‖v + ContinuousMap.const (PortfolioSimplex d) c‖ := by
  rw [← spanSeminorm_add_const v c]; exact spanSeminorm_le_norm _

/-- Centering identity `\eqref{eq:constant}` (`main.tex:565`):
$\inf_{c \in \mathbb{R}} \|v + c\| = \|v\|_{\mathrm{sp}}$. -/
theorem iInf_norm_add_const_eq_spanSeminorm [NeZero d] (v : C(PortfolioSimplex d, ℝ)) :
    (⨅ c : ℝ, ‖v + ContinuousMap.const (PortfolioSimplex d) c‖) = spanSeminorm v := by
  refine le_antisymm ?_ (le_ciInf fun c ↦ spanSeminorm_le_norm_add_const v c)
  exact (ciInf_le ⟨spanSeminorm v, fun _ ⟨c, hc⟩ ↦ hc ▸ spanSeminorm_le_norm_add_const v c⟩
    (centeringConst v)).trans_eq (norm_add_centeringConst_eq_spanSeminorm v)

/-- The 1-dimensional subspace of constant functions in $C(\mathcal{S}, \mathbb{R})$. -/
noncomputable def constSubmodule (d : ℕ) : Submodule ℝ C(PortfolioSimplex d, ℝ) :=
  Submodule.span ℝ {(1 : C(PortfolioSimplex d, ℝ))}

/-- The quotient Banach space $C(\mathcal{S}, \mathbb{R}) / \mathbb{R}\mathbf{1}$ whose
quotient norm coincides with `spanSeminorm`. -/
abbrev SpanQuotient (d : ℕ) := C(PortfolioSimplex d, ℝ) ⧸ constSubmodule d

instance instIsClosedConstSubmodule (d : ℕ) :
    IsClosed (constSubmodule d : Set C(PortfolioSimplex d, ℝ)) :=
  have : FiniteDimensional ℝ (constSubmodule d) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
  (constSubmodule d).isClosed_of_finiteDimensional

lemma mem_constSubmodule_iff {d : ℕ} {w : C(PortfolioSimplex d, ℝ)} :
    w ∈ constSubmodule d ↔ ∃ c : ℝ, w = ContinuousMap.const (PortfolioSimplex d) c := by
  rw [constSubmodule, Submodule.mem_span_singleton]
  constructor <;> (rintro ⟨c, rfl⟩; exact ⟨c, by ext π; simp⟩)

/-- The quotient norm on `SpanQuotient d` equals `spanSeminorm`. -/
theorem norm_quotientMk_eq_spanSeminorm [NeZero d] (v : C(PortfolioSimplex d, ℝ)) :
    ‖(Submodule.Quotient.mk v : SpanQuotient d)‖ = spanSeminorm v := by
  have hs : ContinuousMap.const (PortfolioSimplex d) (-centeringConst v) ∈ constSubmodule d :=
    mem_constSubmodule_iff.mpr ⟨-centeringConst v, rfl⟩
  have h_sub_eq : v - ContinuousMap.const (PortfolioSimplex d) (-centeringConst v) =
      v + ContinuousMap.const (PortfolioSimplex d) (centeringConst v) := by
    ext π; simp [sub_eq_add_neg]
  have h_min : ∀ s' ∈ constSubmodule d,
      ‖v - ContinuousMap.const (PortfolioSimplex d) (-centeringConst v)‖ ≤ ‖v - s'‖ := by
    intro s' hs'; rcases mem_constSubmodule_iff.mp hs' with ⟨c, rfl⟩
    rw [h_sub_eq, norm_add_centeringConst_eq_spanSeminorm,
      show v - ContinuousMap.const (PortfolioSimplex d) c =
        v + ContinuousMap.const (PortfolioSimplex d) (-c) by ext π; simp [sub_eq_add_neg]]
    exact spanSeminorm_le_norm_add_const v (-c)
  rw [← (Submodule.Quotient.norm_sub_eq_norm_mk_iff hs).mpr h_min, h_sub_eq,
    norm_add_centeringConst_eq_spanSeminorm]

/-- Every equivalence class in `SpanQuotient d` admits a representative $v \in C(\mathcal{S},
\mathbb{R})$ with $\|v\| = \|[v]\|$. -/
lemma exists_rep_norm_eq_quotientNorm [NeZero d] (q : SpanQuotient d) :
    ∃ v : C(PortfolioSimplex d, ℝ), (Submodule.Quotient.mk v : SpanQuotient d) = q ∧ ‖v‖ = ‖q‖ := by
  rcases Submodule.Quotient.mk_surjective _ q with ⟨v, rfl⟩
  exact ⟨v + ContinuousMap.const (PortfolioSimplex d) (centeringConst v), by
      rw [Submodule.Quotient.eq]
      exact mem_constSubmodule_iff.mpr ⟨centeringConst v, by ext; simp⟩,
    (norm_add_centeringConst_eq_spanSeminorm v).trans (norm_quotientMk_eq_spanSeminorm v).symm⟩

end SpanSeminorm

/-! ### 2. Ergodicity/mixing assumption `\eqref{A.2}` and Remark 5.1 -/

section MixingAssumption

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq (by simp [measureReal_def])

/-- Ergodicity/mixing assumption `\eqref{A.2}` (`main.tex:570`): for every $\delta \in (0, 1/d)$,
$\sup_{A \in \mathcal{B}(\mathcal{S})} \sup_{\pi, \pi' \in \mathcal{S}_\delta}
(\mathbb{P}[G(\pi, w(1)) \in A] - \mathbb{P}[G(\pi', w(1)) \in A]) < 1$. -/
def SatisfiesMixingCondition (P : Measure Ω) {d : ℕ} (r₁ : Ω → Fin d → ℝ) : Prop :=
  ∀ δ ∈ Set.Ioo (0 : ℝ) (d : ℝ)⁻¹, ∃ η : ℝ, η < 1 ∧
    ∀ (A : Set (Fin d → ℝ)), MeasurableSet A →
      ∀ π ∈ PortfolioSimplexDelta d δ, ∀ π' ∈ PortfolioSimplexDelta d δ,
        P.real {ω | relativeShift π (expVec (r₁ ω)) ∈ A} -
          P.real {ω | relativeShift π' (expVec (r₁ ω)) ∈ A} ≤ η

private lemma relativeShift_expVec_eq_uniformWeight {d : ℕ} [NeZero d] {δ : ℝ} (hδ : 0 < δ)
    {π : Fin d → ℝ} (hπ : π ∈ PortfolioSimplexDelta d δ) (r : Fin d → ℝ) :
    relativeShift π (expVec r) =
      relativeShift (uniformWeight d) (expVec (r + fun i ↦ Real.log ((d : ℝ) * π i))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h_term : ∀ i, π i * expVec r i =
      uniformWeight d i * expVec (r + fun j ↦ Real.log ((d : ℝ) * π j)) i := fun i ↦ by
    simp only [expVec_apply, Pi.add_apply, Real.exp_add, Real.exp_log (mul_pos hd_pos
      (lt_of_lt_of_le hδ ((mem_portfolioSimplexDelta_iff.mp hπ).2 i))), uniformWeight_apply]
    field_simp [ne_of_gt hd_pos]
  ext i; simp only [relativeShift_apply, dotProduct, h_term]

/-- **Remark 5.1 (`main.tex:575`)**: if the law of $r(1)$ admits a continuous strictly positive
Lebesgue density $f : \mathbb{R}^d \to (0, \infty)$, then `\eqref{A.2}` holds. -/
theorem satisfiesMixingCondition_of_posDensity (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} {r₁ : Ω → Fin d → ℝ} (hr₁ : Measurable r₁)
    {f : (Fin d → ℝ) → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ x, 0 < f x)
    (hmap : P.map r₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    SatisfiesMixingCondition P r₁ := by
  intro δ hδ
  have hd_ne : d ≠ 0 := by rintro rfl; simp at hδ
  have : NeZero d := ⟨hd_ne⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd_ne)
  let u : (Fin d → ℝ) → Fin d → ℝ := fun π i ↦ Real.log ((d : ℝ) * π i)
  set a₀ := Real.log ((d : ℝ) * δ); set b₀ := Real.log (d : ℝ); let L : ℝ := max (|a₀|) (|b₀|)
  have hu_norm : ∀ π ∈ PortfolioSimplexDelta d δ, ‖u π‖ ≤ L := fun π hπ ↦ by
    rw [pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))]; intro i
    have hπ_ge : δ ≤ π i := (mem_portfolioSimplexDelta_iff.mp hπ).2 i
    have h1 : a₀ ≤ u π i :=
      Real.log_le_log (mul_pos hd_pos hδ.1) (mul_le_mul_of_nonneg_left hπ_ge hd_pos.le)
    have h2 : u π i ≤ b₀ := Real.log_le_log (mul_pos hd_pos (lt_of_lt_of_le hδ.1 hπ_ge))
      ((mul_le_mul_of_nonneg_left (apply_le_one_of_mem_portfolioSimplex
        (portfolioSimplexDelta_subset d δ hπ) i) hd_pos.le).trans_eq (mul_one _))
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le a₀, le_max_left (|a₀|) (|b₀|)],
      by linarith [le_abs_self b₀, le_max_right (|a₀|) (|b₀|)]⟩
  let B₁ : Set (Fin d → ℝ) := Metric.closedBall 0 1
  let K₀ : Set (Fin d → ℝ) := Metric.closedBall 0 (1 + 2 * L)
  have hK₀_compact : IsCompact K₀ := isCompact_closedBall 0 (1 + 2 * L)
  have h0_mem : (0 : Fin d → ℝ) ∈ K₀ :=
    Metric.mem_closedBall_self (by linarith [abs_nonneg a₀, le_max_left (|a₀|) (|b₀|)])
  rcases hK₀_compact.exists_isMinOn ⟨0, h0_mem⟩ hf_cont.continuousOn with ⟨x_min, hx_min_m, hx_min⟩
  rcases hK₀_compact.exists_isMaxOn ⟨0, h0_mem⟩ hf_cont.continuousOn with ⟨x_max, _, hx_max⟩
  set m := f x_min; set M := f x_max
  have hm_pos : 0 < m := hf_pos x_min; have hM_pos : 0 < M := hf_pos x_max
  have hB₁_meas : MeasurableSet B₁ := Metric.isClosed_closedBall.measurableSet
  have hB₁_sub_K₀ : B₁ ⊆ K₀ :=
    Metric.closedBall_subset_closedBall (by linarith [abs_nonneg a₀, le_max_left (|a₀|) (|b₀|)])
  have hB₁_vol_pos : 0 < volume B₁ := lt_of_lt_of_le
    (Metric.measure_ball_pos volume 0 zero_lt_one) (measure_mono Metric.ball_subset_closedBall)
  have hB₁_vol_lt_top : volume B₁ < ⊤ :=
    lt_of_le_of_lt (measure_mono hB₁_sub_K₀) hK₀_compact.measure_lt_top
  let q : ℝ := (P.map r₁).real B₁
  have hq_pos : 0 < q := by
    dsimp [q]; rw [hmap, measureReal_def, withDensity_apply _ hB₁_meas]
    have h_le : ENNReal.ofReal m * volume B₁ ≤ ∫⁻ x in B₁, ENNReal.ofReal (f x) ∂volume :=
      (setLIntegral_const B₁ (ENNReal.ofReal m)).symm.trans_le
        (setLIntegral_mono' hB₁_meas fun x hx ↦ ENNReal.ofReal_le_ofReal (hx_min (hB₁_sub_K₀ hx)))
    have h_lt_top : (∫⁻ x in B₁, ENNReal.ofReal (f x) ∂volume) < ⊤ := by
      rw [← withDensity_apply _ hB₁_meas, ← hmap]; exact measure_lt_top _ _
    exact ENNReal.toReal_pos (lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hm_pos).ne'
      hB₁_vol_pos.ne') h_le).ne' h_lt_top.ne
  set α := m / M; have hα_pos : 0 < α := div_pos hm_pos hM_pos
  have hα_le_one : α ≤ 1 := (div_le_one hM_pos).mpr (hx_max hx_min_m)
  refine ⟨1 - α * q, by linarith [mul_pos hα_pos hq_pos], fun A hA π hπ π' hπ' ↦ ?_⟩
  let E : Set (Fin d → ℝ) := B₁ ∩ {r | relativeShift π (expVec r) ∈ A}
  have hE_meas : MeasurableSet E := hB₁_meas.inter
    (hA.preimage (measurable_relativeShift_expVec.comp (measurable_const.prodMk measurable_id)))
  let v : Fin d → ℝ := u π - u π'
  have hv_norm : ‖v‖ ≤ 2 * L := (norm_sub_le _ _).trans (by linarith [hu_norm π hπ, hu_norm π' hπ'])
  let E' : Set (Fin d → ℝ) := (fun z ↦ z - v) ⁻¹' E
  have hE'_meas : MeasurableSet E' := (measurable_id.sub measurable_const) hE_meas
  have hE'_sub_K₀ : E' ⊆ K₀ := fun z hz ↦ by
    have hzB : z - v ∈ B₁ := hz.1; rw [Metric.mem_closedBall, dist_zero_right] at hzB ⊢
    exact (sub_add_cancel z v ▸ norm_add_le (z - v) v).trans (add_le_add hzB hv_norm)
  have hE'_sub_target : E' ⊆ {z | relativeShift π' (expVec z) ∈ A} := fun z hz ↦ by
    have h_shift : relativeShift π' (expVec z) = relativeShift π (expVec (z - v)) := by
      rw [relativeShift_expVec_eq_uniformWeight hδ.1 hπ',
        relativeShift_expVec_eq_uniformWeight hδ.1 hπ]; congr 2; ext i; simp [v, u]; ring
    change relativeShift π' (expVec z) ∈ A; rw [h_shift]; exact hz.2
  have h_vol_E' : volume E' = volume E := by
    rw [show E' = (fun z ↦ -v + z) ⁻¹' E by ext z; simp [E', sub_eq_neg_add]]
    exact measure_preimage_add volume (-v) E
  have hE_vol_ne_top : volume E ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hB₁_vol_lt_top).ne
  have h_p2_ge : α * (P.map r₁).real E ≤ P.real {ω | relativeShift π' (expVec (r₁ ω)) ∈ A} := by
    have h_meas_t : MeasurableSet {z | relativeShift π' (expVec z) ∈ A} :=
      hA.preimage (measurable_relativeShift_expVec.comp (measurable_const.prodMk measurable_id))
    rw [show P.real {ω | relativeShift π' (expVec (r₁ ω)) ∈ A} =
      (P.map r₁).real {z | relativeShift π' (expVec z) ∈ A} by
      rw [measureReal_def, measureReal_def, Measure.map_apply hr₁ h_meas_t]; rfl]
    have h1 : (P.map r₁).real E ≤ M * volume.real E := by
      rw [hmap, measureReal_def, withDensity_apply _ hE_meas]
      have h_int_le : ∫⁻ x in E, ENNReal.ofReal (f x) ∂volume ≤ ENNReal.ofReal M * volume E :=
        (setLIntegral_const E (ENNReal.ofReal M)).symm ▸ setLIntegral_mono' hE_meas fun x hx ↦
          ENNReal.ofReal_le_ofReal (hx_max (hB₁_sub_K₀ hx.1))
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := M))
        hE_vol_ne_top) h_int_le).trans_eq
        (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_pos.le, measureReal_def])
    have h2 : m * volume.real E ≤ (P.map r₁).real E' := by
      rw [hmap, measureReal_def (μ := volume.withDensity _), withDensity_apply _ hE'_meas]
      have h_int_ge : ENNReal.ofReal m * volume E' ≤ ∫⁻ x in E', ENNReal.ofReal (f x) ∂volume :=
        (setLIntegral_const E' (ENNReal.ofReal m)).symm ▸ setLIntegral_mono' hE'_meas fun x hx ↦
          ENNReal.ofReal_le_ofReal (hx_min (hE'_sub_K₀ hx))
      have h_fin : (∫⁻ x in E', ENNReal.ofReal (f x) ∂volume) ≠ ⊤ := by
        rw [← withDensity_apply _ hE'_meas, ← hmap]; exact measure_ne_top _ _
      exact (show m * volume.real E = (ENNReal.ofReal m * volume E').toReal by
        rw [h_vol_E', ENNReal.toReal_mul, ENNReal.toReal_ofReal hm_pos.le,
          measureReal_def]).trans_le (ENNReal.toReal_mono h_fin h_int_ge)
    have hα_mul : α * (P.map r₁).real E ≤ m * volume.real E :=
      (mul_le_mul_of_nonneg_left h1 hα_pos.le).trans_eq (by dsimp [α]; field_simp [ne_of_gt hM_pos])
    linarith [measureReal_mono (μ := P.map r₁) hE'_sub_target]
  have h_p1_inter : P.real {ω | relativeShift π (expVec (r₁ ω)) ∈ A} + q - 1 ≤
      (P.map r₁).real E := by
    let S₁ : Set (Fin d → ℝ) := {z | relativeShift π (expVec z) ∈ A}
    have hS₁_meas : MeasurableSet S₁ :=
      hA.preimage (measurable_relativeShift_expVec.comp (measurable_const.prodMk measurable_id))
    rw [show P.real {ω | relativeShift π (expVec (r₁ ω)) ∈ A} = (P.map r₁).real S₁ by
      rw [measureReal_def, measureReal_def, Measure.map_apply hr₁ hS₁_meas]; rfl]
    have := isProbabilityMeasure_map_of_measurable P hr₁
    change (P.map r₁).real S₁ + (P.map r₁).real B₁ - 1 ≤ (P.map r₁).real (B₁ ∩ S₁)
    linarith [measureReal_union_add_inter (μ := P.map r₁) hS₁_meas (s := B₁),
      measureReal_le_one_of_prob (P.map r₁) (B₁ ∪ S₁)]
  set p₁ := P.real {ω | relativeShift π (expVec (r₁ ω)) ∈ A}
  set p₂ := P.real {ω | relativeShift π' (expVec (r₁ ω)) ∈ A}
  have hp₁_le_one : p₁ ≤ 1 := measureReal_le_one_of_prob P _
  have hp₂_nonneg : 0 ≤ p₂ := measureReal_nonneg
  rcases le_total (p₁ + q - 1) 0 with h_neg | h_pos
  · linarith [mul_le_of_le_one_left hq_pos.le hα_le_one]
  · nlinarith [le_trans (mul_le_mul_of_nonneg_left h_p1_inter hα_pos.le) h_p2_ge]

/-- **Counterexample to literal Remark 5.1 (`main.tex:575`)**: for $d = 2$ and any $\gamma \in
\mathbb{R}$ (in particular any $\gamma \ne 0$), there exists an i.i.d. log-return model satisfying
`\eqref{A.1}` whose step law has full topological support on $\mathbb{R}^2$ (`IsOpenPosMeasure`),
yet violates `\eqref{A.2}` (`¬ SatisfiesMixingCondition`). -/
theorem exists_fullSupport_not_satisfiesMixingCondition (γ : ℝ) :
    ∃ (P : Measure (ℕ → Fin 2 → ℝ)) (_ : IsProbabilityMeasure P),
      IsValidLogReturnModel P 2 γ (fun t ω ↦ ω t) ∧
      (P.map (fun ω : ℕ → Fin 2 → ℝ ↦ ω 0)).IsOpenPosMeasure ∧
      ¬ SatisfiesMixingCondition P (fun ω : ℕ → Fin 2 → ℝ ↦ ω 0) := by
  let PosRat := {q : ℚ // (0 : ℚ) < q}
  have : Nonempty (PosRat × PosRat) := ⟨(⟨1, by norm_num⟩, ⟨1, by norm_num⟩)⟩
  rcases exists_surjective_nat (PosRat × PosRat) with ⟨e, he⟩
  let pt : ℕ → Fin 2 → ℝ := fun n ↦ ![Real.log ((e n).1.1 : ℝ), Real.log ((e n).2.1 : ℝ)]
  let w : ℕ → ℝ := fun n ↦
    1 + |pt n 0| + |pt n 1| + Real.exp (γ * pt n 0) + Real.exp (γ * pt n 1)
  have hw_ge : ∀ n, 1 ≤ w n := fun n ↦ by
    dsimp [w]; linarith [abs_nonneg (pt n 0), abs_nonneg (pt n 1),
      Real.exp_pos (γ * pt n 0), Real.exp_pos (γ * pt n 1)]
  have hw_pos : ∀ n, 0 < w n := fun n ↦ lt_of_lt_of_le zero_lt_one (hw_ge n)
  let u : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ n / w n
  have hu_pos : ∀ n, 0 < u n := fun n ↦ div_pos (pow_pos (by norm_num) n) (hw_pos n)
  have hgeom : Summable (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hu_sum : Summable u := Summable.of_nonneg_of_le (fun n ↦ (hu_pos n).le)
    (fun n ↦ div_le_self (pow_nonneg (by norm_num) n) (hw_ge n)) hgeom
  let S : ℝ := ∑' n, u n
  have hS_pos : 0 < S := hu_sum.tsum_pos (fun n ↦ (hu_pos n).le) 0 (hu_pos 0)
  let p : ℕ → ℝ := fun n ↦ u n / S
  have hp_pos : ∀ n, 0 < p n := fun n ↦ div_pos (hu_pos n) hS_pos
  have hp_sum : Summable p := hu_sum.div_const S
  have hp_tsum : ∑' n, p n = 1 := by simp only [p, tsum_div_const]; exact div_self hS_pos.ne'
  let μ : Measure (Fin 2 → ℝ) :=
    Measure.sum (fun n : ℕ ↦ ENNReal.ofReal (p n) • Measure.dirac (pt n))
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (hp_pos n).le) hp_sum, hp_tsum,
      ENNReal.ofReal_one]⟩
  have hμ_openPos : μ.IsOpenPosMeasure := ⟨fun U hU ⟨x, hx⟩ ↦ by
    rcases Metric.isOpen_iff.mp hU x hx with ⟨ε, hε, hball⟩
    have hq_ex : ∀ a : ℝ, ∃ q : PosRat, |Real.log (q.1 : ℝ) - a| < ε := fun a ↦ by
      rcases exists_rat_btwn (Real.exp_lt_exp.mpr (by linarith : a - ε < a + ε)) with ⟨q, h1, h2⟩
      have hq_pos : (0 : ℝ) < (q : ℝ) := lt_trans (Real.exp_pos _) h1
      refine ⟨⟨q, Rat.cast_pos.mp hq_pos⟩, abs_sub_lt_iff.mpr ⟨?_, ?_⟩⟩
      · have := Real.log_lt_log hq_pos h2; rw [Real.log_exp] at this; linarith
      · have := Real.log_lt_log (Real.exp_pos _) h1; rw [Real.log_exp] at this; linarith
    rcases hq_ex (x 0) with ⟨q₀, hq₀⟩; rcases hq_ex (x 1) with ⟨q₁, hq₁⟩
    rcases he (q₀, q₁) with ⟨n, hn⟩
    have hpt_mem : pt n ∈ U := hball <| by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro i; fin_cases i
      · simpa [pt, hn, Real.dist_eq] using hq₀
      · simpa [pt, hn, Real.dist_eq] using hq₁
    have hle : ENNReal.ofReal (p n) ≤ μ U := by
      rw [Measure.sum_apply _ hU.measurableSet]
      exact le_trans (by simp [Measure.dirac_apply' _ hU.measurableSet, hpt_mem]) (le_tsum _ n)
    exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (hp_pos n)) hle).ne'⟩
  have h_int_μ : ∀ f : (Fin 2 → ℝ) → ℝ, (∀ n, ‖f (pt n)‖ ≤ w n) → Integrable f μ := fun f hf ↦ by
    refine integrable_sum_measure (fun n ↦ (integrable_dirac (by simp)).smul_measure
      ENNReal.ofReal_ne_top) ?_
    have h_eq : (fun n ↦ ∫ x, ‖f x‖ ∂(ENNReal.ofReal (p n) • Measure.dirac (pt n))) =
        fun n ↦ p n * ‖f (pt n)‖ := funext fun n ↦ by
      simp [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp_pos n).le]
    rw [h_eq]
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hp_pos n).le (norm_nonneg _)) (fun n ↦ ?_)
      (hgeom.div_const S)
    have h1 : u n * ‖f (pt n)‖ ≤ ((2 : ℝ)⁻¹) ^ n := by
      dsimp [u]; rw [div_mul_eq_mul_div, div_le_iff₀ (hw_pos n)]
      exact mul_le_mul_of_nonneg_left (hf n) (pow_nonneg (by norm_num) n)
    simpa [p, div_mul_eq_mul_div] using div_le_div_of_nonneg_right h1 hS_pos.le
  let P : Measure (ℕ → Fin 2 → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hP_map : ∀ t, P.map (fun ω : ℕ → Fin 2 → ℝ ↦ ω t) = μ :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ)
  have hP_valid : IsValidLogReturnModel P 2 γ (fun t ω ↦ ω t) :=
    { measurable := measurable_pi_apply
      indep := iIndepFun_infinitePi fun _ ↦ measurable_id
      identDistrib := fun t ↦
        { aemeasurable_fst := (measurable_pi_apply t).aemeasurable
          aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
          map_eq := by rw [hP_map t, hP_map 0] }
      integrable_return := fun i ↦ by
        have hstep : Integrable (fun z : Fin 2 → ℝ ↦ z i) μ := h_int_μ _ fun n ↦ by
          fin_cases i <;> dsimp [w] <;>
            linarith [abs_nonneg (pt n 0), abs_nonneg (pt n 1),
              Real.exp_pos (γ * pt n 0), Real.exp_pos (γ * pt n 1)]
        rw [← hP_map 0] at hstep; exact hstep.comp_measurable (measurable_pi_apply 0)
      integrable_exp_return := fun i ↦ by
        have hstep : Integrable (fun z : Fin 2 → ℝ ↦ Real.exp (γ * z i)) μ := h_int_μ _ fun n ↦ by
          fin_cases i <;> dsimp [w] <;> rw [abs_of_pos (Real.exp_pos _)] <;>
            linarith [abs_nonneg (pt n 0), abs_nonneg (pt n 1),
              Real.exp_pos (γ * pt n 0), Real.exp_pos (γ * pt n 1)]
        rw [← hP_map 0] at hstep; exact hstep.comp_measurable (measurable_pi_apply 0) }
  refine ⟨P, hP_prob, hP_valid, by rw [hP_map 0]; exact hμ_openPos, fun hmix ↦ ?_⟩
  rcases hmix (1 / 4) (by norm_num) with ⟨η, hη_lt, hη⟩
  have hsq : (1 : ℝ) < √2 ∧ √2 < 2 :=
    ⟨by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2],
     by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]⟩
  have hden : (0 : ℝ) < 1 + √2 := by linarith
  let π₁ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let π₂ : Fin 2 → ℝ := ![1 / (1 + √2), √2 / (1 + √2)]
  have hπ₁ : π₁ ∈ PortfolioSimplexDelta 2 (1 / 4) := by
    rw [mem_portfolioSimplexDelta_iff, mem_portfolioSimplex_iff, Fin.sum_univ_two,
      Fin.forall_fin_two, Fin.forall_fin_two]; norm_num [π₁]
  have hπ₂ : π₂ ∈ PortfolioSimplexDelta 2 (1 / 4) := by
    rw [mem_portfolioSimplexDelta_iff, mem_portfolioSimplex_iff, Fin.sum_univ_two,
      Fin.forall_fin_two, Fin.forall_fin_two]
    simp only [π₂, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : (1 / 4 : ℝ) ≤ 1 / (1 + √2) := by rw [div_le_div_iff₀ (by norm_num) hden]; linarith
    have h1 : (1 / 4 : ℝ) ≤ √2 / (1 + √2) := by rw [div_le_div_iff₀ (by norm_num) hden]; linarith
    exact ⟨⟨⟨by linarith, by linarith⟩, by field_simp [hden.ne']⟩, h0, h1⟩
  let A : Set (Fin 2 → ℝ) := {y | y 0 ∈ Set.range ((↑) : ℚ → ℝ)}
  have hA : MeasurableSet A :=
    (Set.countable_range ((↑) : ℚ → ℝ)).measurableSet.preimage (measurable_pi_apply 0)
  have hSm : ∀ π : Fin 2 → ℝ, MeasurableSet {z : Fin 2 → ℝ | relativeShift π (expVec z) ∈ A} :=
    fun _ ↦ hA.preimage <|
      measurable_relativeShift_expVec.comp (measurable_const.prodMk measurable_id)
  have h_push : ∀ π : Fin 2 → ℝ,
      P.real {ω | relativeShift π (expVec (ω 0)) ∈ A} =
        μ.real {z | relativeShift π (expVec z) ∈ A} := fun π ↦ by
    rw [measureReal_def, measureReal_def, ← hP_map 0,
      Measure.map_apply (measurable_pi_apply 0) (hSm π)]; rfl
  have h_p1 : P.real {ω | relativeShift π₁ (expVec (ω 0)) ∈ A} = 1 := by
    rw [h_push π₁, measureReal_def, Measure.sum_apply _ (hSm π₁)]
    have hmem : ∀ n, pt n ∈ {z : Fin 2 → ℝ | relativeShift π₁ (expVec z) ∈ A} := fun n ↦ by
      have ha : (0 : ℝ) < ((e n).1.1 : ℝ) := Rat.cast_pos.mpr (e n).1.2
      have hb : (0 : ℝ) < ((e n).2.1 : ℝ) := Rat.cast_pos.mpr (e n).2.2
      refine ⟨(e n).1.1 / ((e n).1.1 + (e n).2.1), ?_⟩
      simp only [relativeShift_apply, expVec_apply, pt, π₁, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_log ha, Real.exp_log hb]
      push_cast; field_simp [(add_pos ha hb).ne']
    simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hSm π₁),
      Set.indicator_of_mem (hmem _), Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (hp_pos n).le) hp_sum, hp_tsum,
      ENNReal.ofReal_one, ENNReal.toReal_one]
  have h_p2 : P.real {ω | relativeShift π₂ (expVec (ω 0)) ∈ A} = 0 := by
    rw [h_push π₂, measureReal_def, Measure.sum_apply _ (hSm π₂)]
    have hnmem : ∀ n, pt n ∉ {z : Fin 2 → ℝ | relativeShift π₂ (expVec z) ∈ A} := by
      rintro n ⟨q, hq⟩
      have ha : (0 : ℝ) < ((e n).1.1 : ℝ) := Rat.cast_pos.mpr (e n).1.2
      have hb : (0 : ℝ) < ((e n).2.1 : ℝ) := Rat.cast_pos.mpr (e n).2.2
      have hab_pos : (0 : ℝ) < ((e n).1.1 : ℝ) + √2 * ((e n).2.1 : ℝ) :=
        add_pos ha (mul_pos (by linarith) hb)
      have hval : relativeShift π₂ (expVec (pt n)) 0 =
          ((e n).1.1 : ℝ) / (((e n).1.1 : ℝ) + √2 * ((e n).2.1 : ℝ)) := by
        simp only [relativeShift_apply, expVec_apply, pt, π₂, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_log ha, Real.exp_log hb]
        field_simp [hden.ne', hab_pos.ne']
      rw [hval] at hq
      have hq_pos : (0 : ℝ) < (q : ℝ) := hq ▸ div_pos ha hab_pos
      have hmul : (q : ℝ) * (((e n).1.1 : ℝ) + √2 * ((e n).2.1 : ℝ)) = ((e n).1.1 : ℝ) :=
        (eq_div_iff hab_pos.ne').mp hq
      refine irrational_sqrt_two ⟨((e n).1.1 - q * (e n).1.1) / (q * (e n).2.1), ?_⟩
      push_cast; rw [div_eq_iff (mul_pos hq_pos hb).ne']; linarith
    simp [Measure.dirac_apply' _ (hSm π₂), hnmem]
  linarith [hη A hA π₁ hπ₁ π₂ hπ₂]

end MixingAssumption

/-! ### 3. Restricted Bellman operator $T_\delta$ and span bound `\eqref{eq:span.contr.bounded}` -/

section RestrictedBellman

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Post-return rebalanced portfolio point $G(\pi', e^r) \in \mathcal{S}$. -/
noncomputable def shiftPt {d : ℕ} (π' : Fin d → ℝ) (hπ' : π' ∈ PortfolioSimplex d)
    (r : Fin d → ℝ) : PortfolioSimplex d :=
  ⟨relativeShift π' (expVec r), relativeShift_expVec_mem_portfolioSimplex hπ' r⟩

lemma shiftPt_def {d : ℕ} (π' : Fin d → ℝ) (hπ' : π' ∈ PortfolioSimplex d) (r : Fin d → ℝ) :
    shiftPt π' hπ' r =
      ⟨relativeShift π' (expVec r), relativeShift_expVec_mem_portfolioSimplex hπ' r⟩ := rfl

/-- One-step logarithmic objective inside $\mu^\gamma(\cdot)$ for action $\pi' \in \mathcal{S}$. -/
noncomputable def bellmanStepArg {d : ℕ} (c h : Fin d → ℝ) (γ : ℝ) (r₁ : Ω → Fin d → ℝ)
    (v : C(PortfolioSimplex d, ℝ)) (π π' : Fin d → ℝ) (hπ' : π' ∈ PortfolioSimplex d)
    (ω : Ω) : ℝ :=
  Real.log (π' ⬝ᵥ expVec (r₁ ω)) + Real.log (capitalDecay c h π π') +
    γ⁻¹ * v (shiftPt π' hπ' (r₁ ω))

omit [MeasurableSpace Ω] in
lemma bellmanStepArg_def {d : ℕ} (c h : Fin d → ℝ) (γ : ℝ) (r₁ : Ω → Fin d → ℝ)
    (v : C(PortfolioSimplex d, ℝ)) (π π' : Fin d → ℝ) (hπ' : π' ∈ PortfolioSimplex d)
    (ω : Ω) :
    bellmanStepArg c h γ r₁ v π π' hπ' ω =
      Real.log (π' ⬝ᵥ expVec (r₁ ω)) + Real.log (capitalDecay c h π π') +
        γ⁻¹ * v (shiftPt π' hπ' (r₁ ω)) := rfl

/-- Single-action objective inside $T_\delta v(\pi)$ (`main.tex:688`):
$\gamma \mu^\gamma(\ln \langle \pi', w(1)\rangle + \ln s(\pi, \pi') +
\gamma^{-1} v(G(\pi', w(1))))$. -/
noncomputable def restrictedBellmanInner (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ)
    (γ : ℝ) (r₁ : Ω → Fin d → ℝ) (v : C(PortfolioSimplex d, ℝ))
    (π π' : Fin d → ℝ) (hπ' : π' ∈ PortfolioSimplex d) : ℝ :=
  γ * entropicUtility P γ (bellmanStepArg c h γ r₁ v π π' hπ')

lemma restrictedBellmanInner_def (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ)
    (γ : ℝ) (r₁ : Ω → Fin d → ℝ) (v : C(PortfolioSimplex d, ℝ))
    (π π' : Fin d → ℝ) (hπ' : π' ∈ PortfolioSimplex d) :
    restrictedBellmanInner P c h γ r₁ v π π' hπ' =
      γ * entropicUtility P γ (bellmanStepArg c h γ r₁ v π π' hπ') := rfl

/-- Pointwise restricted Bellman operator (`\eqref{eq:final1}`, `main.tex:688`):
$T_\delta v(\pi) = \gamma \sup_{\pi' \in \mathcal{S}_\delta}
\mu^\gamma(\ln \langle \pi', w(1)\rangle + \ln s(\pi, \pi') +
\gamma^{-1} v(G(\pi', w(1))))$. -/
noncomputable def restrictedBellmanFun (P : Measure Ω) {d : ℕ} (c h : Fin d → ℝ)
    (γ : ℝ) (r₁ : Ω → Fin d → ℝ) (δ : ℝ) (v : C(PortfolioSimplex d, ℝ)) (π : Fin d → ℝ) : ℝ :=
  γ * ⨆ (π' : PortfolioSimplexDelta d δ),
    entropicUtility P γ (bellmanStepArg c h γ r₁ v π π'.1 (portfolioSimplexDelta_subset d δ π'.2))

/-- Exponential tilt log-weight $f_{(\pi', v)}(\omega) = \gamma \ln \langle \pi', e^{r_1(\omega)}
\rangle + v(G(\pi', e^{r_1(\omega)}))$ defining the projection measure (`main.tex:600`). -/
noncomputable def tiltLogWeight {d : ℕ} (γ : ℝ) (r₁ : Ω → Fin d → ℝ)
    (v : C(PortfolioSimplex d, ℝ)) (π' : Fin d → ℝ) (hπ' : π' ∈ PortfolioSimplex d)
    (ω : Ω) : ℝ :=
  γ * Real.log (π' ⬝ᵥ expVec (r₁ ω)) + v (shiftPt π' hπ' (r₁ ω))

private lemma measurable_shiftEval {d : ℕ} (r₁ : Ω → Fin d → ℝ) (hr₁ : Measurable r₁)
    (v : C(PortfolioSimplex d, ℝ)) (π' : Fin d → ℝ) (hπ' : π' ∈ PortfolioSimplex d) :
    Measurable (fun ω ↦ v (shiftPt π' hπ' (r₁ ω))) :=
  v.continuous.measurable.comp
    ((measurable_relativeShift_expVec.comp (measurable_const.prodMk hr₁)).subtype_mk)

private lemma integrable_exp_restrictedBellman {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) (v : C(PortfolioSimplex d, ℝ))
    {π π' : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d) (hπ' : π' ∈ PortfolioSimplex d) :
    Integrable (fun ω ↦ Real.exp (γ * bellmanStepArg c h γ (r 0) v π π' hπ' ω)) P := by
  have h_min := hr.integrable_exp_minLogReturn (δ := γ) ⟨min_le_right 0 γ, le_max_right 0 γ⟩
  refine (h_min.const_mul (Real.exp (γ * Real.log (capitalDecayLowerBound c h) + ‖v‖))).mono' ?_ ?_
  · refine (Real.continuous_exp.measurable.comp (measurable_const.mul ?_)).aestronglyMeasurable
    refine ((Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (Real.continuous_exp.measurable.comp
        ((measurable_pi_apply i).comp (hr.measurable 0))))).add measurable_const).add ?_
    exact measurable_const.mul (measurable_shiftEval (r 0) (hr.measurable 0) v π' hπ')
  · filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_; dsimp [bellmanStepArg]
    have h2 : γ * (γ⁻¹ * v (shiftPt π' hπ' (r 0 ω))) = v (shiftPt π' hπ' (r 0 ω)) := by
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_lt hγ), one_mul]
    linarith [mul_le_mul_of_nonpos_left (minLogReturn_add_log_lower_le_step hch hπ hπ' (r 0 ω))
      hγ.le, v.apply_le_norm (shiftPt π' hπ' (r 0 ω))]

private lemma integrable_exp_tiltLogWeight {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) (v : C(PortfolioSimplex d, ℝ))
    (π' : Fin d → ℝ) (hπ' : π' ∈ PortfolioSimplex d) :
    Integrable (fun ω ↦ Real.exp (tiltLogWeight γ (r 0) v π' hπ' ω)) P := by
  have h_eq : (fun ω ↦ Real.exp (tiltLogWeight γ (r 0) v π' hπ' ω)) =
      fun ω ↦ Real.exp (γ * bellmanStepArg c h γ (r 0) v π' π' hπ' ω) := by
    ext ω; dsimp [tiltLogWeight, bellmanStepArg]
    rw [capitalDecay_self hch hπ', Real.log_one, add_zero, mul_add, ← mul_assoc,
      mul_inv_cancel₀ (ne_of_lt hγ), one_mul]
  exact h_eq ▸ integrable_exp_restrictedBellman hch hγ hr v hπ' hπ'

private lemma restrictedBellmanInner_eq_log_decay_add_log_integral
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [NeZero d] {c h : Fin d → ℝ}
    (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0) {r : ℕ → Ω → Fin d → ℝ}
    (hr : IsValidLogReturnModel P d γ r) (v : C(PortfolioSimplex d, ℝ))
    (π π' : Fin d → ℝ) (hπ' : π' ∈ PortfolioSimplex d) :
    restrictedBellmanInner P c h γ (r 0) v π π' hπ' = γ * Real.log (capitalDecay c h π π') +
      Real.log (∫ ω, Real.exp (tiltLogWeight γ (r 0) v π' hπ' ω) ∂P) := by
  have hγ_ne : γ ≠ 0 := ne_of_lt hγ
  rw [restrictedBellmanInner, entropicUtility_eq_inv_mul_log P hγ_ne, ← mul_assoc,
    mul_inv_cancel₀ hγ_ne, one_mul, show (fun ω ↦ Real.exp (γ * bellmanStepArg c h γ (r 0) v π π'
      hπ' ω)) = fun ω ↦ Real.exp (γ * Real.log (capitalDecay c h π π')) *
      Real.exp (tiltLogWeight γ (r 0) v π' hπ' ω) by
    ext ω; dsimp [bellmanStepArg, tiltLogWeight]; rw [← Real.exp_add]; congr 1
    field_simp [hγ_ne]; ring,
    integral_const_mul, Real.log_mul (ne_of_gt (Real.exp_pos _))
      (ne_of_gt (integral_exp_pos (integrable_exp_tiltLogWeight hch hγ hr v π' hπ'))), Real.log_exp]

lemma restrictedBellmanInner_eq_log_decay_add {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) (v : C(PortfolioSimplex d, ℝ))
    {π π' : Fin d → ℝ} (hπ' : π' ∈ PortfolioSimplex d) :
    restrictedBellmanInner P c h γ (r 0) v π π' hπ' =
      γ * Real.log (capitalDecay c h π π') + restrictedBellmanInner P c h γ (r 0) v π' π' hπ' := by
  rw [restrictedBellmanInner_eq_log_decay_add_log_integral hch hγ hr v π π' hπ',
    restrictedBellmanInner_eq_log_decay_add_log_integral hch hγ hr v π' π' hπ',
    capitalDecay_self hch hπ', Real.log_one, mul_zero, zero_add]

lemma restrictedBellmanInner_bounded {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) (v : C(PortfolioSimplex d, ℝ))
    {π π' : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d) (hπ' : π' ∈ PortfolioSimplex d) :
    |restrictedBellmanInner P c h γ (r 0) v π π' hπ'| ≤
      |γ| * (|Real.log (capitalDecayLowerBound c h)| +
        |entropicUtility P γ (fun ω ↦ minLogReturn (r 0 ω))| +
        |entropicUtility P γ (fun ω ↦ maxLogReturn (r 0 ω))|) + ‖v‖ := by
  have hγ_ne : γ ≠ 0 := ne_of_lt hγ
  have hγ_mem : γ ∈ Set.Icc (min 0 γ) (max 0 γ) := ⟨min_le_right 0 γ, le_max_right 0 γ⟩
  have h_int_mid := integrable_exp_restrictedBellman hch hγ hr v hπ hπ'
  have h_int_lo := hr.integrable_exp_minLogReturn (δ := γ) hγ_mem
  have h_int_hi := hr.integrable_exp_maxLogReturn (δ := γ) hγ_mem
  have hv_abs : ∀ ω, |v (shiftPt π' hπ' (r 0 ω))| ≤ ‖v‖ := fun ω ↦ by
    simpa [Real.norm_eq_abs] using v.norm_coe_le_norm (shiftPt π' hπ' (r 0 ω))
  have h_pt_lo : ∀ ω, minLogReturn (r 0 ω) + (Real.log (capitalDecayLowerBound c h) -
      |γ|⁻¹ * ‖v‖) ≤ bellmanStepArg c h γ (r 0) v π π' hπ' ω := fun ω ↦ by
    dsimp [bellmanStepArg]; rw [abs_of_neg hγ]
    have h2 : (-γ)⁻¹ * (-‖v‖) ≤ γ⁻¹ * v (shiftPt π' hπ' (r 0 ω)) := by
      rw [inv_neg, neg_mul_neg]; nlinarith [(abs_le.mp (hv_abs ω)).2, inv_nonpos.mpr hγ.le]
    linarith [minLogReturn_add_log_lower_le_step hch hπ hπ' (r 0 ω)]
  have h_pt_hi : ∀ ω, bellmanStepArg c h γ (r 0) v π π' hπ' ω ≤
      maxLogReturn (r 0 ω) + |γ|⁻¹ * ‖v‖ := fun ω ↦ by
    dsimp [bellmanStepArg]; rw [abs_of_neg hγ, inv_neg]
    have h2 : γ⁻¹ * v (shiftPt π' hπ' (r 0 ω)) ≤ (-γ⁻¹) * ‖v‖ := by
      nlinarith [(abs_le.mp (hv_abs ω)).1, inv_nonpos.mpr hγ.le]
    linarith [step_le_maxLogReturn hch hπ hπ' (r 0 ω)]
  have h_int_lo_s : Integrable (fun ω ↦ Real.exp (γ * (minLogReturn (r 0 ω) +
      (Real.log (capitalDecayLowerBound c h) - |γ|⁻¹ * ‖v‖)))) P :=
    (show (fun ω ↦ Real.exp (γ * (minLogReturn (r 0 ω) +
        (Real.log (capitalDecayLowerBound c h) - |γ|⁻¹ * ‖v‖)))) =
      fun ω ↦ Real.exp (γ * (Real.log (capitalDecayLowerBound c h) - |γ|⁻¹ * ‖v‖)) *
        Real.exp (γ * minLogReturn (r 0 ω)) by ext ω; rw [← Real.exp_add]; congr 1; ring) ▸
      h_int_lo.const_mul _
  have h_int_hi_s : Integrable (fun ω ↦ Real.exp (γ * (maxLogReturn (r 0 ω) + |γ|⁻¹ * ‖v‖))) P :=
    (show (fun ω ↦ Real.exp (γ * (maxLogReturn (r 0 ω) + |γ|⁻¹ * ‖v‖))) =
      fun ω ↦ Real.exp (γ * (|γ|⁻¹ * ‖v‖)) * Real.exp (γ * maxLogReturn (r 0 ω)) by
      ext ω; rw [← Real.exp_add]; congr 1; ring) ▸ h_int_hi.const_mul _
  have h_mu_lo := entropicUtility_mono P hγ_ne h_int_lo_s h_int_mid h_pt_lo
  have h_mu_hi := entropicUtility_mono P hγ_ne h_int_mid h_int_hi_s h_pt_hi
  rw [entropicUtility_add_const P hγ_ne h_int_lo _] at h_mu_lo
  rw [entropicUtility_add_const P hγ_ne h_int_hi _] at h_mu_hi
  have h_val_hi := mul_le_mul_of_nonpos_left h_mu_lo hγ.le
  have h_val_lo := mul_le_mul_of_nonpos_left h_mu_hi hγ.le
  have h_cancel : γ * (|γ|⁻¹ * ‖v‖) = -‖v‖ := by rw [abs_of_neg hγ]; field_simp [hγ_ne]
  have h1 := neg_abs_le (γ * entropicUtility P γ (fun ω ↦ maxLogReturn (r 0 ω)))
  have h2 := le_abs_self (γ * entropicUtility P γ (fun ω ↦ minLogReturn (r 0 ω)))
  have h3 := le_abs_self (γ * Real.log (capitalDecayLowerBound c h))
  simp only [abs_mul] at h1 h2 h3; rw [abs_le]; dsimp [restrictedBellmanInner]
  constructor <;> linarith [mul_nonneg (abs_nonneg γ) (abs_nonneg (Real.log
    (capitalDecayLowerBound c h))), mul_nonneg (abs_nonneg γ) (abs_nonneg (entropicUtility P γ
    fun ω ↦ minLogReturn (r 0 ω))), mul_nonneg (abs_nonneg γ) (abs_nonneg (entropicUtility P γ
    fun ω ↦ maxLogReturn (r 0 ω)))]

private lemma continuous_integral_exp_tiltLogWeight {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) (v : C(PortfolioSimplex d, ℝ)) :
    Continuous (fun π' : PortfolioSimplex d ↦
      ∫ ω, Real.exp (tiltLogWeight γ (r 0) v π'.1 π'.2 ω) ∂P) := by
  rw [continuous_iff_seqContinuous]; intro u π₀ hu
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ Real.exp ‖v‖ *
    Real.exp (γ * minLogReturn (r 0 ω)))
    (fun n ↦ (integrable_exp_tiltLogWeight hch hγ hr v (u n).1 (u n).2).aestronglyMeasurable)
    ((hr.integrable_exp_minLogReturn (δ := γ)
      ⟨min_le_right 0 γ, le_max_right 0 γ⟩).const_mul (Real.exp ‖v‖)) ?_ ?_
  · intro n; filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      dsimp [tiltLogWeight]
      linarith [mul_le_mul_of_nonpos_left (minLogReturn_le_log_dotProduct_expVec (u n).2 (r 0 ω))
        hγ.le, v.apply_le_norm (shiftPt (u n).1 (u n).2 (r 0 ω))])
  · filter_upwards with ω
    have hu_val := continuous_subtype_val.continuousAt.tendsto.comp hu
    have h_dot_cont : Continuous (fun π : Fin d → ℝ ↦ π ⬝ᵥ expVec (r 0 ω)) :=
      continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).mul continuous_const
    have h_log : Tendsto (fun n ↦ γ * Real.log ((u n).1 ⬝ᵥ expVec (r 0 ω)))
        atTop (nhds (γ * Real.log (π₀.1 ⬝ᵥ expVec (r 0 ω)))) :=
      tendsto_const_nhds.mul ((Real.continuousAt_log
        (ne_of_gt (dotProduct_expVec_pos π₀.2 (r 0 ω)))).tendsto.comp
        (h_dot_cont.continuousAt.tendsto.comp hu_val))
    have h_shift : Tendsto (fun n ↦ shiftPt (u n).1 (u n).2 (r 0 ω))
        atTop (nhds (shiftPt π₀.1 π₀.2 (r 0 ω))) :=
      tendsto_subtype_rng.mpr (((continuousOn_relativeShift_expVec (r 0 ω)).continuousWithinAt
        π₀.2).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_val
        (Eventually.of_forall fun n ↦ (u n).2)))
    exact Real.continuous_exp.continuousAt.tendsto.comp
      (h_log.add (v.continuous.continuousAt.tendsto.comp h_shift))

/-- Continuity in $\pi'$ of `restrictedBellmanInner` on $\mathcal{S}$. -/
lemma continuousOn_restrictedBellmanInner {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) (v : C(PortfolioSimplex d, ℝ))
    {π : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d) :
    ContinuousOn
      (fun π' : PortfolioSimplex d ↦ restrictedBellmanInner P c h γ (r 0) v π π'.1 π'.2)
      Set.univ := by
  rw [continuousOn_iff_continuous_domRestrict, show (Set.univ.domRestrict
      (fun π' : PortfolioSimplex d ↦ restrictedBellmanInner P c h γ (r 0) v π π'.1 π'.2)) =
      fun x : (Set.univ : Set (PortfolioSimplex d)) ↦ γ * Real.log (capitalDecay c h π x.1.1) +
        Real.log (∫ ω, Real.exp (tiltLogWeight γ (r 0) v x.1.1 x.1.2 ω) ∂P) by
    ext x; exact restrictedBellmanInner_eq_log_decay_add_log_integral hch hγ hr v π x.1.1 x.1.2]
  exact (continuous_const.mul ((continuousOn_log_capitalDecay hch).comp_continuous
    (continuous_const.prodMk (continuous_subtype_val.comp continuous_subtype_val))
    fun x ↦ ⟨hπ, x.1.2⟩)).add
    (((continuous_integral_exp_tiltLogWeight hch hγ hr v).comp continuous_subtype_val).log
      fun x ↦ ne_of_gt (integral_exp_pos (integrable_exp_tiltLogWeight hch hγ hr v x.1.1 x.1.2)))

private lemma exists_min_restrictedBellmanInner {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (d : ℝ)⁻¹)
    (v : C(PortfolioSimplex d, ℝ)) {π : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d) :
    ∃ (π_star : Fin d → ℝ) (hπ_star : π_star ∈ PortfolioSimplexDelta d δ),
      ∀ (π' : Fin d → ℝ) (hπ' : π' ∈ PortfolioSimplexDelta d δ),
        restrictedBellmanInner P c h γ (r 0) v π π_star
            (portfolioSimplexDelta_subset d δ hπ_star) ≤
          restrictedBellmanInner P c h γ (r 0) v π π' (portfolioSimplexDelta_subset d δ hπ') := by
  rcases portfolioSimplexDelta_nonempty d hδ.2.le with ⟨π₀, hπ₀⟩
  rcases (((isCompact_portfolioSimplexDelta d δ).isClosed.preimage continuous_subtype_val).isCompact
    (s := {x : PortfolioSimplex d | x.1 ∈ PortfolioSimplexDelta d δ})).exists_isMinOn
    ⟨⟨π₀, portfolioSimplexDelta_subset d δ hπ₀⟩, hπ₀⟩
    ((continuousOn_restrictedBellmanInner hch hγ hr v hπ).mono (Set.subset_univ _)) with
    ⟨x_min, hx_mem, hx_min⟩
  exact ⟨x_min.1, hx_mem, fun π' hπ' ↦
    hx_min (a := ⟨π', portfolioSimplexDelta_subset d δ hπ'⟩) hπ'⟩

private lemma bddBelow_restrictedBellmanInner_delta {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (d : ℝ)⁻¹)
    (v : C(PortfolioSimplex d, ℝ)) {π : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d) :
    BddBelow (Set.range fun π' : PortfolioSimplexDelta d δ ↦
      restrictedBellmanInner P c h γ (r 0) v π π'.1 (portfolioSimplexDelta_subset d δ π'.2)) := by
  rcases exists_min_restrictedBellmanInner hch hγ hr hδ v hπ with ⟨π_s, hπ_s, h_min⟩
  exact ⟨_, fun _ ⟨π', hπ'⟩ ↦ by rw [← hπ']; exact h_min π'.1 π'.2⟩

/-- Attainment of the infimum in $T_\delta v(\pi)$ over the compact restricted simplex
$\mathcal{S}_\delta$ (`main.tex:603`). -/
theorem exists_restrictedBellmanOp_selector {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (d : ℝ)⁻¹)
    (v : C(PortfolioSimplex d, ℝ)) {π : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d) :
    ∃ (π_star : Fin d → ℝ) (hπ_star : π_star ∈ PortfolioSimplexDelta d δ),
      (∀ (π' : Fin d → ℝ) (hπ' : π' ∈ PortfolioSimplexDelta d δ),
        restrictedBellmanInner P c h γ (r 0) v π π_star
            (portfolioSimplexDelta_subset d δ hπ_star) ≤
          restrictedBellmanInner P c h γ (r 0) v π π' (portfolioSimplexDelta_subset d δ hπ')) ∧
      restrictedBellmanInner P c h γ (r 0) v π π_star
        (portfolioSimplexDelta_subset d δ hπ_star) = restrictedBellmanFun P c h γ (r 0) δ v π := by
  have hγ_ne : γ ≠ 0 := ne_of_lt hγ
  rcases exists_min_restrictedBellmanInner hch hγ hr hδ v hπ with ⟨π_s, hπ_s, h_min⟩
  have : Nonempty (PortfolioSimplexDelta d δ) := ⟨⟨π_s, hπ_s⟩⟩
  let u : PortfolioSimplexDelta d δ → ℝ := fun q ↦
    entropicUtility P γ (bellmanStepArg c h γ (r 0) v π q.1 (portfolioSimplexDelta_subset d δ q.2))
  have hu_le : ∀ q : PortfolioSimplexDelta d δ, u q ≤ u ⟨π_s, hπ_s⟩ := fun q ↦ by
    have hm := mul_le_mul_of_nonpos_left (h_min q.1 q.2) (inv_nonpos.mpr hγ.le)
    dsimp [restrictedBellmanInner] at hm
    rwa [← mul_assoc, inv_mul_cancel₀ hγ_ne, one_mul, ← mul_assoc, inv_mul_cancel₀ hγ_ne,
      one_mul] at hm
  refine ⟨π_s, hπ_s, h_min, ?_⟩
  change γ * u ⟨π_s, hπ_s⟩ = γ * ⨆ q, u q
  rw [le_antisymm (ciSup_le hu_le) (le_ciSup ⟨u ⟨π_s, hπ_s⟩, fun _ ⟨q, hq⟩ ↦ hq ▸ hu_le q⟩ _)]

/-- Infimum representation $T_\delta v(\pi) = \inf_{\pi' \in \mathcal{S}_\delta}
\text{restrictedBellmanInner}(\pi, \pi')$ for $\gamma < 0$. -/
lemma restrictedBellmanFun_eq_iInf {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (d : ℝ)⁻¹)
    (v : C(PortfolioSimplex d, ℝ)) {π : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d) :
    restrictedBellmanFun P c h γ (r 0) δ v π = ⨅ (π' : PortfolioSimplexDelta d δ),
      restrictedBellmanInner P c h γ (r 0) v π π'.1 (portfolioSimplexDelta_subset d δ π'.2) := by
  rcases exists_restrictedBellmanOp_selector hch hγ hr hδ v hπ with ⟨π_s, hπ_s, h_min, h_eq⟩
  have : Nonempty (PortfolioSimplexDelta d δ) := ⟨⟨π_s, hπ_s⟩⟩; rw [← h_eq]
  exact le_antisymm (le_ciInf fun q ↦ h_min q.1 q.2)
    (ciInf_le (bddBelow_restrictedBellmanInner_delta hch hγ hr hδ v hπ) ⟨π_s, hπ_s⟩)

lemma sup_decay_osc_le_half_eps {d : ℕ} [NeZero d]
    {s : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {γ : ℝ} (hγ : γ < 0)
    {π₁ π₂ : Fin d → ℝ} (hπ₁ : π₁ ∈ PortfolioSimplex d) (hπ₂ : π₂ ∈ PortfolioSimplex d)
    {ε η : ℝ} (hη_pos : 0 < η) (h_dist : dist π₁ π₂ < η)
    (hη : ∀ x ∈ PortfolioSimplex d ×ˢ PortfolioSimplex d,
      ∀ y ∈ PortfolioSimplex d ×ˢ PortfolioSimplex d, dist x y < η →
        dist (Real.log (s x.1 x.2)) (Real.log (s y.1 y.2)) < ε / (2 * |γ|)) :
    (⨆ π' : PortfolioSimplex d, |γ| * |Real.log (s π₁ π'.1) - Real.log (s π₂ π'.1)|) ≤ ε / 2 := by
  have := (portfolioSimplex_nonempty d).to_subtype
  have hγ_pos : 0 < |γ| := abs_pos.mpr (ne_of_lt hγ)
  refine ciSup_le fun π' ↦ ?_
  have h_log := hη (π₁, π'.1) ⟨hπ₁, π'.2⟩ (π₂, π'.1) ⟨hπ₂, π'.2⟩
    (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨h_dist, by simpa using hη_pos⟩)
  rw [Real.dist_eq] at h_log
  exact (mul_le_mul_of_nonneg_left h_log.le hγ_pos.le).trans_eq (by field_simp [ne_of_gt hγ_pos])

private lemma abs_log_capitalDecay_sub_le {d : ℕ} [NeZero d] {c h : Fin d → ℝ}
    (hch : IsValidCostRates c h) {x y z : Fin d → ℝ} (hx : x ∈ PortfolioSimplex d)
    (hy : y ∈ PortfolioSimplex d) (hz : z ∈ PortfolioSimplex d) :
    |Real.log (capitalDecay c h x z) - Real.log (capitalDecay c h y z)| ≤
      -Real.log (capitalDecayLowerBound c h) := by
  have hx_s := capitalDecay_mem_Icc hch hx hz; have hy_s := capitalDecay_mem_Icc hch hy hz
  rw [abs_le]; constructor <;> linarith [Real.log_le_log (capitalDecayLowerBound_pos hch) hx_s.1,
    Real.log_nonpos (capitalDecay_pos hch hx hz).le hx_s.2,
    Real.log_le_log (capitalDecayLowerBound_pos hch) hy_s.1,
    Real.log_nonpos (capitalDecay_pos hch hy hz).le hy_s.2]

/-- Equicontinuity / oscillation bound of $T_\delta v$ on $\mathcal{S}$ driven by the
uniform continuity of $\ln s(\pi, \pi')$. -/
lemma abs_restrictedBellmanFun_sub_le {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (d : ℝ)⁻¹)
    (v : C(PortfolioSimplex d, ℝ)) {π₁ π₂ : Fin d → ℝ}
    (hπ₁ : π₁ ∈ PortfolioSimplex d) (hπ₂ : π₂ ∈ PortfolioSimplex d) :
    |restrictedBellmanFun P c h γ (r 0) δ v π₁ - restrictedBellmanFun P c h γ (r 0) δ v π₂| ≤
      ⨆ π' : PortfolioSimplex d,
        |γ| * |Real.log (capitalDecay c h π₁ π'.1) - Real.log (capitalDecay c h π₂ π'.1)| := by
  have := (portfolioSimplex_nonempty d).to_subtype
  have h_one_side : ∀ {x y : Fin d → ℝ} (hx : x ∈ PortfolioSimplex d)
      (hy : y ∈ PortfolioSimplex d),
      restrictedBellmanFun P c h γ (r 0) δ v x - restrictedBellmanFun P c h γ (r 0) δ v y ≤
        ⨆ π' : PortfolioSimplex d,
          |γ| * |Real.log (capitalDecay c h x π'.1) - Real.log (capitalDecay c h y π'.1)| := by
    intro x y hx hy
    rcases exists_restrictedBellmanOp_selector hch hγ hr hδ v hx with ⟨_, _, hπ_x_min, h_x_eq⟩
    rcases exists_restrictedBellmanOp_selector hch hγ hr hδ v hy with ⟨π_star, hπ_star, _, h_eq⟩
    have hπ_star_S := portfolioSimplexDelta_subset d δ hπ_star
    have h1 := restrictedBellmanInner_eq_log_decay_add hch hγ hr v (π := x) hπ_star_S
    have h2 := restrictedBellmanInner_eq_log_decay_add hch hγ hr v (π := y) hπ_star_S
    have h3 : restrictedBellmanFun P c h γ (r 0) δ v x ≤
        restrictedBellmanInner P c h γ (r 0) v x π_star hπ_star_S :=
      h_x_eq ▸ hπ_x_min π_star hπ_star
    have h_le_sup : |γ| * |Real.log (capitalDecay c h x π_star) -
        Real.log (capitalDecay c h y π_star)| ≤
        ⨆ π' : PortfolioSimplex d,
          |γ| * |Real.log (capitalDecay c h x π'.1) - Real.log (capitalDecay c h y π'.1)| :=
      le_ciSup
        (f := fun π' : PortfolioSimplex d ↦
          |γ| * |Real.log (capitalDecay c h x π'.1) - Real.log (capitalDecay c h y π'.1)|)
        ⟨|γ| * (-Real.log (capitalDecayLowerBound c h)), fun _ ⟨π', hπ'⟩ ↦ hπ' ▸
          mul_le_mul_of_nonneg_left (abs_log_capitalDecay_sub_le hch hx hy π'.2) (abs_nonneg γ)⟩
        ⟨π_star, hπ_star_S⟩
    refine (?_ : _ ≤ |γ| * |Real.log (capitalDecay c h x π_star) -
        Real.log (capitalDecay c h y π_star)|).trans h_le_sup
    rw [← h_eq, h2]
    have h_sub : γ * Real.log (capitalDecay c h x π_star) -
        γ * Real.log (capitalDecay c h y π_star) ≤
        |γ| * |Real.log (capitalDecay c h x π_star) - Real.log (capitalDecay c h y π_star)| := by
      rw [← mul_sub, ← abs_mul]; exact le_abs_self _
    linarith
  have h_symm : (⨆ π' : PortfolioSimplex d,
      |γ| * |Real.log (capitalDecay c h π₂ π'.1) - Real.log (capitalDecay c h π₁ π'.1)|) =
      ⨆ π' : PortfolioSimplex d,
      |γ| * |Real.log (capitalDecay c h π₁ π'.1) - Real.log (capitalDecay c h π₂ π'.1)| := by
    congr 1 with π'; rw [abs_sub_comm]
  exact abs_le.mpr ⟨by linarith [h_one_side hπ₂ hπ₁], h_one_side hπ₁ hπ₂⟩

/-- $C$-Feller continuity of $\pi \mapsto T_\delta v(\pi)$ on $\mathcal{S}$. -/
lemma continuousOn_restrictedBellmanFun {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (d : ℝ)⁻¹) (v : C(PortfolioSimplex d, ℝ)) :
    ContinuousOn (restrictedBellmanFun P c h γ (r 0) δ v) (PortfolioSimplex d) := by
  rw [Metric.continuousOn_iff]; intro π₀ hπ₀ ε hε
  rcases Metric.uniformContinuousOn_iff.mp (uniformContinuousOn_log_capitalDecay hch)
    (ε / (2 * |γ|)) (div_pos hε (by positivity [abs_pos.mpr (ne_of_lt hγ)])) with ⟨η, hη_pos, hη⟩
  refine ⟨η, hη_pos, fun π hπ h_dist ↦ ?_⟩; rw [Real.dist_eq]
  linarith [abs_restrictedBellmanFun_sub_le hch hγ hr hδ v hπ hπ₀,
    sup_decay_osc_le_half_eps hγ hπ hπ₀ hη_pos h_dist hη]

/-- Restricted Bellman operator $T_\delta : C(\mathcal{S}, \mathbb{R}) \to
C(\mathcal{S}, \mathbb{R})$ on the restricted simplex $\mathcal{S}_\delta$ (`main.tex:688`). -/
noncomputable def restrictedBellmanOp (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (d : ℝ)⁻¹)
    (v : C(PortfolioSimplex d, ℝ)) : C(PortfolioSimplex d, ℝ) where
  toFun π := restrictedBellmanFun P c h γ (r 0) δ v π.1
  continuous_toFun :=
    (continuousOn_restrictedBellmanFun hch hγ hr hδ v).comp_continuous
      continuous_subtype_val fun π ↦ π.2

@[simp]
lemma restrictedBellmanOp_apply {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (d : ℝ)⁻¹)
    (v : C(PortfolioSimplex d, ℝ)) (π : PortfolioSimplex d) :
    restrictedBellmanOp P hch hγ hr hδ v π = restrictedBellmanFun P c h γ (r 0) δ v π.1 := rfl

/-- Cash-translation equivariance $T_\delta(v + a) = T_\delta v + a$. -/
lemma restrictedBellmanOp_add_const {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (d : ℝ)⁻¹) (v : C(PortfolioSimplex d, ℝ)) (a : ℝ) :
    restrictedBellmanOp P hch hγ hr hδ (v + ContinuousMap.const (PortfolioSimplex d) a) =
      restrictedBellmanOp P hch hγ hr hδ v + ContinuousMap.const (PortfolioSimplex d) a := by
  have hγ_ne : γ ≠ 0 := ne_of_lt hγ
  ext π; simp only [restrictedBellmanOp_apply, ContinuousMap.add_apply, ContinuousMap.const_apply]
  rw [restrictedBellmanFun_eq_iInf hch hγ hr hδ _ π.2,
    restrictedBellmanFun_eq_iInf hch hγ hr hδ _ π.2]
  rcases portfolioSimplexDelta_nonempty d hδ.2.le with ⟨π₀, hπ₀⟩
  have : Nonempty (PortfolioSimplexDelta d δ) := ⟨⟨π₀, hπ₀⟩⟩
  have h_shift : ∀ (π' : Fin d → ℝ) (hπ' : π' ∈ PortfolioSimplex d),
      restrictedBellmanInner P c h γ (r 0)
        (v + ContinuousMap.const (PortfolioSimplex d) a) π.1 π' hπ' =
      restrictedBellmanInner P c h γ (r 0) v π.1 π' hπ' + a := fun π' hπ' ↦ by
    have h_fn : bellmanStepArg c h γ (r 0) (v + ContinuousMap.const (PortfolioSimplex d) a)
        π.1 π' hπ' = fun ω ↦ bellmanStepArg c h γ (r 0) v π.1 π' hπ' ω + γ⁻¹ * a := by
      ext ω; simp only [bellmanStepArg, ContinuousMap.add_apply, ContinuousMap.const_apply]; ring
    rw [restrictedBellmanInner, restrictedBellmanInner, h_fn,
      entropicUtility_add_const P hγ_ne (integrable_exp_restrictedBellman hch hγ hr v π.2 hπ')
        (γ⁻¹ * a), mul_add, ← mul_assoc, mul_inv_cancel₀ hγ_ne, one_mul]
  refine le_antisymm ?_ (le_ciInf fun π' ↦ ?_)
  · rw [← sub_le_iff_le_add]; refine le_ciInf fun π' ↦ ?_
    rw [sub_le_iff_le_add, ← h_shift π'.1 (portfolioSimplexDelta_subset d δ π'.2)]
    exact ciInf_le (bddBelow_restrictedBellmanInner_delta hch hγ hr hδ _ π.2) π'
  · rw [h_shift π'.1 (portfolioSimplexDelta_subset d δ π'.2)]
    exact add_le_add_left (ciInf_le (bddBelow_restrictedBellmanInner_delta hch hγ hr hδ v π.2) π') a

/-- Order monotonicity of $T_\delta$ ($v_1 \le v_2 \implies T_\delta v_1 \le T_\delta v_2$). -/
lemma restrictedBellmanOp_mono {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (d : ℝ)⁻¹)
    {v₁ v₂ : C(PortfolioSimplex d, ℝ)} (hv : v₁ ≤ v₂) :
    restrictedBellmanOp P hch hγ hr hδ v₁ ≤ restrictedBellmanOp P hch hγ hr hδ v₂ := by
  have hγ_ne : γ ≠ 0 := ne_of_lt hγ
  rcases portfolioSimplexDelta_nonempty d hδ.2.le with ⟨π₀, hπ₀⟩
  have : Nonempty (PortfolioSimplexDelta d δ) := ⟨⟨π₀, hπ₀⟩⟩
  intro π; change restrictedBellmanOp P hch hγ hr hδ v₁ π ≤ restrictedBellmanOp P hch hγ hr hδ v₂ π
  simp only [restrictedBellmanOp_apply]
  rw [restrictedBellmanFun_eq_iInf hch hγ hr hδ v₁ π.2,
    restrictedBellmanFun_eq_iInf hch hγ hr hδ v₂ π.2]
  refine le_ciInf fun π' ↦ ?_
  have hπ'_S := portfolioSimplexDelta_subset d δ π'.2
  have h_pt : ∀ ω, bellmanStepArg c h γ (r 0) v₂ π.1 π'.1 hπ'_S ω ≤
      bellmanStepArg c h γ (r 0) v₁ π.1 π'.1 hπ'_S ω := fun ω ↦ by
    dsimp [bellmanStepArg]
    linarith [mul_le_mul_of_nonpos_left
      (ContinuousMap.le_def.mp hv (shiftPt π'.1 hπ'_S (r 0 ω))) (inv_nonpos.mpr hγ.le)]
  exact (ciInf_le (bddBelow_restrictedBellmanInner_delta hch hγ hr hδ v₁ π.2) π').trans
    (mul_le_mul_of_nonpos_left (entropicUtility_mono P hγ_ne
      (integrable_exp_restrictedBellman hch hγ hr v₂ π.2 hπ'_S)
      (integrable_exp_restrictedBellman hch hγ hr v₁ π.2 hπ'_S) h_pt) hγ.le)

/-- Non-expansiveness $\|T_\delta v_1 - T_\delta v_2\| \le \|v_1 - v_2\|$ in the sup norm. -/
lemma norm_restrictedBellmanOp_sub_le {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (d : ℝ)⁻¹) (v₁ v₂ : C(PortfolioSimplex d, ℝ)) :
    ‖restrictedBellmanOp P hch hγ hr hδ v₁ - restrictedBellmanOp P hch hγ hr hδ v₂‖ ≤
      ‖v₁ - v₂‖ := by
  have h_pt : ∀ w₁ w₂ : C(PortfolioSimplex d, ℝ),
      w₁ ≤ w₂ + ContinuousMap.const (PortfolioSimplex d) ‖w₁ - w₂‖ := fun w₁ w₂ π ↦ by
    have h_abs : w₁ π - w₂ π ≤ ‖w₁ - w₂‖ := (w₁ - w₂).apply_le_norm π
    change w₁ π ≤ w₂ π + ‖w₁ - w₂‖; linarith
  have h1 := (restrictedBellmanOp_mono hch hγ hr hδ (h_pt v₁ v₂)).trans_eq
    (restrictedBellmanOp_add_const hch hγ hr hδ v₂ ‖v₁ - v₂‖)
  have h2 := (restrictedBellmanOp_mono hch hγ hr hδ (h_pt v₂ v₁)).trans_eq
    (restrictedBellmanOp_add_const hch hγ hr hδ v₁ ‖v₂ - v₁‖)
  have h1π := fun π ↦ ContinuousMap.le_def.mp h1 π
  have h2π := fun π ↦ ContinuousMap.le_def.mp h2 π
  rw [norm_sub_rev] at h2π; rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro π; have h1' := h1π π; have h2' := h2π π
  simp only [ContinuousMap.add_apply, ContinuousMap.const_apply] at h1' h2'
  rw [Real.norm_eq_abs, abs_le, ContinuousMap.sub_apply]
  exact ⟨by linarith, by linarith⟩

/-- Uniform span bound `\eqref{eq:span.contr.bounded}` (`main.tex:583`):
$\|T_\delta v\|_{\mathrm{sp}} \le -|\gamma| \ln \tilde{s}$ for every $v \in C(\mathcal{S},
\mathbb{R})$. -/
theorem spanSeminorm_restrictedBellmanOp_le {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (d : ℝ)⁻¹) (v : C(PortfolioSimplex d, ℝ)) :
    spanSeminorm (restrictedBellmanOp P hch hγ hr hδ v) ≤
      -|γ| * Real.log (capitalDecayLowerBound c h) := by
  have := (portfolioSimplex_nonempty d).to_subtype
  rw [spanSeminorm_eq_iSup_sub]; refine ciSup_le fun π ↦ ciSup_le fun π' ↦ ?_
  have h_osc := abs_restrictedBellmanFun_sub_le hch hγ hr hδ v π.2 π'.2
  have h_sup : (⨆ π'' : PortfolioSimplex d,
      |γ| * |Real.log (capitalDecay c h π.1 π''.1) - Real.log (capitalDecay c h π'.1 π''.1)|) ≤
      -|γ| * Real.log (capitalDecayLowerBound c h) :=
    ciSup_le fun π'' ↦ by
      linarith [mul_le_mul_of_nonneg_left
        (abs_log_capitalDecay_sub_le hch π.2 π'.2 π''.2) (abs_nonneg γ)]
  have h_nonneg : 0 ≤ -|γ| * Real.log (capitalDecayLowerBound c h) := by
    linarith [mul_nonpos_of_nonneg_of_nonpos (abs_nonneg γ)
      (Real.log_nonpos (capitalDecayLowerBound_pos hch).le (capitalDecayLowerBound_lt_one hch).le)]
  simp only [restrictedBellmanOp_apply]; linarith [(abs_le.mp h_osc).2, h_sup, h_nonneg]

end RestrictedBellman

/-! ### 4. Projection measure $\bar{\mu}_{(\pi', v)}$ and Proposition 5.2 -/

section LocalContraction

variable {Ω : Type*} [MeasurableSpace Ω]

private noncomputable def simplexExt {d : ℕ} (w : C(PortfolioSimplex d, ℝ))
    (x : Fin d → ℝ) : ℝ := by
  classical exact if hx : x ∈ PortfolioSimplex d then w ⟨x, hx⟩ else 0

private lemma simplexExt_of_mem {d : ℕ} (w : C(PortfolioSimplex d, ℝ)) {x : Fin d → ℝ}
    (hx : x ∈ PortfolioSimplex d) : simplexExt w x = w ⟨x, hx⟩ := by
  classical simp [simplexExt, hx]

private lemma measurable_simplexExt {d : ℕ} (w : C(PortfolioSimplex d, ℝ)) :
    Measurable (simplexExt w) := by
  classical
  exact w.continuous.measurable.dite measurable_const (isClosed_portfolioSimplex d).measurableSet

/-- Projection probability measure $\bar{\mu}_{(\pi', v)}$ on $\mathbb{R}^d$ (`main.tex:600`),
constructed as the pushforward of `P.tilted (tiltLogWeight γ r₁ v π' hπ')` under
$\omega \mapsto G(\pi', e^{r_1(\omega)})$. -/
noncomputable def projectionMeasure (P : Measure Ω) {d : ℕ} (γ : ℝ) (r₁ : Ω → Fin d → ℝ)
    (v : C(PortfolioSimplex d, ℝ)) (π' : Fin d → ℝ) (hπ' : π' ∈ PortfolioSimplex d) :
    Measure (Fin d → ℝ) :=
  (P.tilted (tiltLogWeight γ r₁ v π' hπ')).map (fun ω ↦ relativeShift π' (expVec (r₁ ω)))

private lemma isProbabilityMeasure_projectionMeasure {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h)
    {γ : ℝ} (hγ : γ < 0) {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (v : C(PortfolioSimplex d, ℝ)) (π' : Fin d → ℝ) (hπ' : π' ∈ PortfolioSimplex d) :
    IsProbabilityMeasure (projectionMeasure P γ (r 0) v π' hπ') := by
  have := isProbabilityMeasure_tilted (integrable_exp_tiltLogWeight hch hγ hr v π' hπ')
  exact isProbabilityMeasure_map_of_measurable _
    (measurable_relativeShift_expVec.comp (measurable_const (a := π') |>.prodMk (hr.measurable 0)))

private lemma projectionMeasure_compl_portfolioSimplex_eq_zero
    {P : Measure Ω} {d : ℕ} {γ : ℝ} {r₁ : Ω → Fin d → ℝ} (hr₁ : Measurable r₁)
    (v : C(PortfolioSimplex d, ℝ)) (π' : Fin d → ℝ) (hπ' : π' ∈ PortfolioSimplex d) :
    projectionMeasure P γ r₁ v π' hπ' (PortfolioSimplex d)ᶜ = 0 := by
  have h_meas : Measurable (fun ω ↦ relativeShift π' (expVec (r₁ ω))) :=
    measurable_relativeShift_expVec.comp (measurable_const (a := π') |>.prodMk hr₁)
  rw [projectionMeasure, Measure.map_apply h_meas (isClosed_portfolioSimplex d).measurableSet.compl,
    show (fun ω ↦ relativeShift π' (expVec (r₁ ω))) ⁻¹' (PortfolioSimplex d)ᶜ = ∅ by
      ext ω; simp [relativeShift_expVec_mem_portfolioSimplex hπ' (r₁ ω)], measure_empty]

private lemma log_integral_exp_sub_le_integral_projectionMeasure {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h)
    {γ : ℝ} (hγ : γ < 0) {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (v₁ v₂ : C(PortfolioSimplex d, ℝ)) (π' : Fin d → ℝ) (hπ' : π' ∈ PortfolioSimplex d) :
    Real.log (∫ ω, Real.exp (tiltLogWeight γ (r 0) v₁ π' hπ' ω) ∂P) -
      Real.log (∫ ω, Real.exp (tiltLogWeight γ (r 0) v₂ π' hπ' ω) ∂P) ≤
      ∫ x, simplexExt (v₁ - v₂) x ∂(projectionMeasure P γ (r 0) v₁ π' hπ') := by
  set f₁ := tiltLogWeight γ (r 0) v₁ π' hπ'; set f₂ := tiltLogWeight γ (r 0) v₂ π' hπ'
  have hf₁ := integrable_exp_tiltLogWeight hch hγ hr v₁ π' hπ'
  have hf₂ := integrable_exp_tiltLogWeight hch hγ hr v₂ π' hπ'
  let Q := P.tilted f₁; have : IsProbabilityMeasure Q := isProbabilityMeasure_tilted hf₁
  set Z₁ := ∫ ω, Real.exp (f₁ ω) ∂P; set Z₂ := ∫ ω, Real.exp (f₂ ω) ∂P
  let g : Ω → ℝ := fun ω ↦ v₂ (shiftPt π' hπ' (r 0 ω)) - v₁ (shiftPt π' hπ' (r 0 ω))
  have hg_meas : Measurable g := (measurable_shiftEval (r 0) (hr.measurable 0) v₂ π' hπ').sub
    (measurable_shiftEval (r 0) (hr.measurable 0) v₁ π' hπ')
  have hg_bdd : ∀ ω, |g ω| ≤ ‖v₂ - v₁‖ := fun ω ↦ by
    simpa [g, Real.norm_eq_abs] using (v₂ - v₁).norm_coe_le_norm _
  have hg_int : Integrable g Q :=
    Integrable.of_bound hg_meas.aestronglyMeasurable ‖v₂ - v₁‖ (Eventually.of_forall hg_bdd)
  have hexp_g_int : Integrable (fun ω ↦ Real.exp (g ω)) Q :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp hg_meas).aestronglyMeasurable
      (Real.exp ‖v₂ - v₁‖) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hg_bdd ω)))
  have h_jensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ Set.mem_univ _) hg_int hexp_g_int
  have h_tilt_int : ∫ ω, Real.exp (g ω) ∂Q = Z₂ / Z₁ := by
    dsimp [Q]; rw [integral_tilted f₁ (fun ω ↦ Real.exp (g ω)),
      show (fun ω ↦ (Real.exp (f₁ ω) / ∫ x, Real.exp (f₁ x) ∂P) • Real.exp (g ω)) =
        fun ω ↦ Real.exp (f₂ ω) / Z₁ from funext fun ω ↦ by
          have hg_f : f₁ ω + g ω = f₂ ω := by dsimp [g, f₁, f₂, tiltLogWeight, shiftPt]; ring
          rw [smul_eq_mul, div_mul_eq_mul_div, ← Real.exp_add, hg_f],
      integral_div]
  rw [h_tilt_int] at h_jensen
  have h_log := Real.log_le_log (Real.exp_pos _) h_jensen
  rw [Real.log_exp, Real.log_div (ne_of_gt (integral_exp_pos hf₂))
    (ne_of_gt (integral_exp_pos hf₁))] at h_log
  have h_shift_meas : Measurable (fun ω ↦ relativeShift π' (expVec (r 0 ω))) :=
    measurable_relativeShift_expVec.comp (measurable_const (a := π') |>.prodMk (hr.measurable 0))
  rw [projectionMeasure,
    integral_map h_shift_meas.aemeasurable (measurable_simplexExt _).aestronglyMeasurable,
    show (fun ω ↦ simplexExt (v₁ - v₂) (relativeShift π' (expVec (r 0 ω)))) = fun ω ↦ -g ω from
      funext fun ω ↦ by
        rw [simplexExt_of_mem _ (relativeShift_expVec_mem_portfolioSimplex hπ' (r 0 ω))]
        simp [g, shiftPt],
    integral_neg]
  linarith

private noncomputable def tvDist {d : ℕ} (μ₁ μ₂ : Measure (Fin d → ℝ)) : ℝ :=
  ⨆ (B : {B : Set (Fin d → ℝ) // MeasurableSet B}), |μ₁.real B.1 - μ₂.real B.1|

private lemma tvDist_bddAbove {d : ℕ} (μ₁ μ₂ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    BddAbove (Set.range fun B : {B : Set (Fin d → ℝ) // MeasurableSet B} ↦
      |μ₁.real B.1 - μ₂.real B.1|) := by
  refine ⟨1, fun _ ⟨B, hB⟩ ↦ ?_⟩; rw [← hB, abs_le]
  constructor <;> linarith [measureReal_nonneg (μ := μ₁) (s := B.1),
    measureReal_le_one_of_prob μ₁ B.1, measureReal_nonneg (μ := μ₂) (s := B.1),
    measureReal_le_one_of_prob μ₂ B.1]

private lemma integral_sub_integral_le_two_mul_spanSeminorm_mul_tv {d : ℕ} [NeZero d]
    {μ₁ μ₂ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁_supp : μ₁ (PortfolioSimplex d)ᶜ = 0) (hμ₂_supp : μ₂ (PortfolioSimplex d)ᶜ = 0)
    (w : C(PortfolioSimplex d, ℝ)) :
    (∫ x, simplexExt w x ∂μ₁) - (∫ x, simplexExt w x ∂μ₂) ≤ 2 * spanSeminorm w * tvDist μ₁ μ₂ := by
  set K := spanSeminorm w; set c := centeringConst w
  have hK_nonneg : 0 ≤ K := spanSeminorm_nonneg w
  let wc := w + ContinuousMap.const (PortfolioSimplex d) c
  let g : (Fin d → ℝ) → ℝ := simplexExt wc
  have hg_meas : Measurable g := measurable_simplexExt wc
  have hg_abs : ∀ x, |g x| ≤ K := fun x ↦ by
    dsimp [g]; by_cases hx : x ∈ PortfolioSimplex d
    · rw [simplexExt_of_mem wc hx]
      have h_le := wc.norm_coe_le_norm ⟨x, hx⟩
      rwa [Real.norm_eq_abs, norm_add_centeringConst_eq_spanSeminorm w] at h_le
    · classical simp [simplexExt, hx, hK_nonneg]
  let h : (Fin d → ℝ) → ℝ := fun x ↦ g x + K
  have hh_meas : Measurable h := hg_meas.add measurable_const
  have hh_nonneg : ∀ x, 0 ≤ h x := fun x ↦ by dsimp [h]; linarith [(abs_le.mp (hg_abs x)).1]
  have hh_le : ∀ x, h x ≤ 2 * K := fun x ↦ by dsimp [h]; linarith [(abs_le.mp (hg_abs x)).2]
  have hg_int₁ :=
    Integrable.of_bound (μ := μ₁) hg_meas.aestronglyMeasurable K (Eventually.of_forall hg_abs)
  have hg_int₂ :=
    Integrable.of_bound (μ := μ₂) hg_meas.aestronglyMeasurable K (Eventually.of_forall hg_abs)
  have h_ae : ∀ (μ : Measure (Fin d → ℝ)), μ (PortfolioSimplex d)ᶜ = 0 →
      simplexExt w =ᵐ[μ] fun x ↦ g x - c := fun μ hsupp ↦ by
    filter_upwards [compl_mem_ae_iff.mpr hsupp] with x hx
    have hx' : x ∈ PortfolioSimplex d := by simpa using hx
    rw [simplexExt_of_mem w hx', show g x = wc ⟨x, hx'⟩ from simplexExt_of_mem wc hx']; simp [wc]
  rw [show (∫ x, simplexExt w x ∂μ₁) - (∫ x, simplexExt w x ∂μ₂) =
      (∫ x, h x ∂μ₁) - (∫ x, h x ∂μ₂) by
    rw [integral_congr_ae (h_ae μ₁ hμ₁_supp), integral_congr_ae (h_ae μ₂ hμ₂_supp),
      integral_sub hg_int₁ (integrable_const c), integral_sub hg_int₂ (integrable_const c),
      integral_add hg_int₁ (integrable_const K), integral_add hg_int₂ (integrable_const K),
      integral_const, integral_const, integral_const, integral_const]; simp [measureReal_def]]
  have htv_bdd := tvDist_bddAbove μ₁ μ₂
  have htv_nonneg : 0 ≤ tvDist μ₁ μ₂ :=
    (abs_nonneg _).trans (le_ciSup htv_bdd ⟨Set.univ, MeasurableSet.univ⟩)
  have h_split : ∀ (ν : Measure (Fin d → ℝ)),
      (∫⁻ t in Set.Ioi (0 : ℝ), ν {a | t < h a}) =
        ∫⁻ t in Set.Ioc (0 : ℝ) (2 * K), ν {a | t < h a} := fun ν ↦ by
    have h_union_eq : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) (2 * K) ∪ Set.Ioi (2 * K) := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun ht ↦ (le_or_gt t (2 * K)).imp (fun hle ↦ ⟨ht, hle⟩) id,
        fun h0 ↦ h0.elim And.left (fun hgt ↦ by linarith)⟩
    have h_disj : Disjoint (Set.Ioc (0 : ℝ) (2 * K)) (Set.Ioi (2 * K)) :=
      Set.disjoint_left.mpr fun _ ht1 ht2 ↦ by
        simp only [Set.mem_Ioc, Set.mem_Ioi] at ht1 ht2; linarith
    have h_zero : ∫⁻ t in Set.Ioi (2 * K), ν {a | t < h a} = 0 := by
      rw [setLIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Ioi fun t ht ↦ by
        simp [show {a | t < h a} = ∅ by ext a; simp [not_lt.mpr ((hh_le a).trans ht.le)]],
        lintegral_zero]
    rw [h_union_eq, lintegral_union measurableSet_Ioi h_disj, h_zero, add_zero]
  have h_pt_enn : ∀ t : ℝ, μ₁ {a | t < h a} ≤ μ₂ {a | t < h a} + ENNReal.ofReal (tvDist μ₁ μ₂) :=
    fun t ↦ by
      have h_abs : |μ₁.real {a | t < h a} - μ₂.real {a | t < h a}| ≤ tvDist μ₁ μ₂ :=
        le_ciSup htv_bdd ⟨{a | t < h a}, measurableSet_lt measurable_const hh_meas⟩
      have h_enn := ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp h_abs).2] :
        μ₁.real {a | t < h a} ≤ μ₂.real {a | t < h a} + tvDist μ₁ μ₂)
      rwa [ENNReal.ofReal_add measureReal_nonneg htv_nonneg,
        ofReal_measureReal, ofReal_measureReal] at h_enn
  have h_lint_le : (∫⁻ t in Set.Ioc (0 : ℝ) (2 * K), μ₁ {a | t < h a}) ≤
      (∫⁻ t in Set.Ioc (0 : ℝ) (2 * K), μ₂ {a | t < h a}) +
        ENNReal.ofReal (tvDist μ₁ μ₂) * ENNReal.ofReal (2 * K) :=
    (setLIntegral_mono' measurableSet_Ioc fun t _ ↦ h_pt_enn t).trans_eq
      ((lintegral_add_right _ measurable_const).trans
        (by rw [setLIntegral_const, Real.volume_Ioc, sub_zero]))
  have hh_int₂ : Integrable h μ₂ :=
    Integrable.of_bound hh_meas.aestronglyMeasurable (2 * K) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hh_nonneg x)]; exact hh_le x)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hh_nonneg)
      hh_meas.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hh_nonneg)
      hh_meas.aestronglyMeasurable,
    lintegral_eq_lintegral_meas_lt μ₁ (Eventually.of_forall hh_nonneg) hh_meas.aemeasurable,
    lintegral_eq_lintegral_meas_lt μ₂ (Eventually.of_forall hh_nonneg) hh_meas.aemeasurable,
    h_split μ₁, h_split μ₂]
  have h_fin₂ : (∫⁻ t in Set.Ioc (0 : ℝ) (2 * K), μ₂ {a | t < h a}) ≠ ⊤ := by
    rw [← h_split μ₂, ← lintegral_eq_lintegral_meas_lt μ₂
      (Eventually.of_forall hh_nonneg) hh_meas.aemeasurable]
    exact (lintegral_ofReal_ne_top_iff_integrable hh_meas.aestronglyMeasurable
      (Eventually.of_forall hh_nonneg)).mpr hh_int₂
  have h_fin_tv := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := tvDist μ₁ μ₂))
    (ENNReal.ofReal_ne_top (r := 2 * K))
  have h_toReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h_fin₂, h_fin_tv⟩) h_lint_le
  rw [ENNReal.toReal_add h_fin₂ h_fin_tv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal htv_nonneg, ENNReal.toReal_ofReal (by linarith)] at h_toReal
  linarith

/-- Quantile tail lower bound `\eqref{eq:loc.contr3}` – `\eqref{eq:loc.contr3c}`
(`main.tex:645-666`) for the projection measure $\bar{\mu}_{(\pi, v)}$, proved via
`Measure.le_cdf_quantile` at $1 - \epsilon / 2$ for $r_+(1)$. -/
theorem projectionMeasure_real_ge_of_prob_gt {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r) (v : C(PortfolioSimplex d, ℝ))
    {π : Fin d → ℝ} (hπ : π ∈ PortfolioSimplex d) {B : Set (Fin d → ℝ)} (hB : MeasurableSet B)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt_one : ε < 1)
    (hprob : ε < P.real {ω | relativeShift π (expVec (r 0 ω)) ∈ B}) :
    Real.exp (-2 * spanSeminorm v) *
      (((ε / 2) * Real.exp (γ * (P.map (fun ω ↦ maxLogReturn (r 0 ω))).quantile (1 - ε / 2))) /
        Real.exp (γ * entropicUtility P γ (fun ω ↦ minLogReturn (r 0 ω)))) ≤
      (projectionMeasure P γ (r 0) v π hπ).real B := by
  have hγ_ne : γ ≠ 0 := ne_of_lt hγ
  have h_shift_meas : Measurable (fun ω ↦ relativeShift π (expVec (r 0 ω))) :=
    measurable_relativeShift_expVec.comp (measurable_const (a := π) |>.prodMk (hr.measurable 0))
  have h_rmax_meas : Measurable (fun ω ↦ maxLogReturn (r 0 ω)) :=
    measurable_maxLogReturn.comp (hr.measurable 0)
  let ν : Measure ℝ := P.map (fun ω ↦ maxLogReturn (r 0 ω))
  have := isProbabilityMeasure_map_of_measurable P h_rmax_meas
  set R₀ := ν.quantile (1 - ε / 2)
  let E_B : Set Ω := {ω | relativeShift π (expVec (r 0 ω)) ∈ B}
  let E_R : Set Ω := {ω | maxLogReturn (r 0 ω) ≤ R₀}
  have hEB_meas : MeasurableSet E_B := hB.preimage h_shift_meas
  have hER_meas : MeasurableSet E_R := measurableSet_le h_rmax_meas measurable_const
  have h_cdf := Measure.le_cdf_quantile ν (t := 1 - ε / 2) (by linarith)
  rw [ProbabilityTheory.cdf_eq_real] at h_cdf
  have h_ER_ge : 1 - ε / 2 ≤ P.real E_R := by
    linarith [show ν.real (Set.Iic R₀) = P.real E_R by
      rw [measureReal_def, measureReal_def, Measure.map_apply h_rmax_meas measurableSet_Iic]; rfl]
  have h_inter_ge : ε / 2 ≤ P.real (E_B ∩ E_R) := by
    linarith [measureReal_union_add_inter (μ := P) hER_meas (s := E_B),
      measureReal_le_one_of_prob P (E_B ∪ E_R)]
  set v_min := sInf (Set.range v); set v_max := sSup (Set.range v)
  have h_int_tilt := integrable_exp_tiltLogWeight hch hγ hr v π hπ
  have h_num_ge : ((ε / 2) * Real.exp (γ * R₀)) * Real.exp v_min ≤
      ∫ ω in E_B, Real.exp (tiltLogWeight γ (r 0) v π hπ ω) ∂P := by
    have h_pt : ∀ ω ∈ E_B ∩ E_R,
        Real.exp (γ * R₀) * Real.exp v_min ≤ Real.exp (tiltLogWeight γ (r 0) v π hπ ω) :=
      fun ω hω ↦ by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; dsimp [tiltLogWeight]
        nlinarith [mul_le_mul_of_nonpos_left
          ((log_dotProduct_expVec_le_maxLogReturn hπ (r 0 ω)).trans hω.2) hγ.le,
          (isLeast_range v).2 (Set.mem_range_self (shiftPt π hπ (r 0 ω)))]
    have h_set_mono := setIntegral_mono_set h_int_tilt.integrableOn
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun _ (hω : _ ∈ E_B ∩ E_R) ↦ hω.1)
    have h_lower := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P _))
      h_int_tilt.integrableOn (hEB_meas.inter hER_meas) h_pt
    rw [setIntegral_const, smul_eq_mul] at h_lower
    have : 0 < Real.exp (γ * R₀) * Real.exp v_min := by positivity
    nlinarith
  have h_min_exp := hr.integrable_exp_minLogReturn (δ := γ) ⟨min_le_right 0 γ, le_max_right 0 γ⟩
  have h_den_le : (∫ ω, Real.exp (tiltLogWeight γ (r 0) v π hπ ω) ∂P) ≤
      Real.exp v_max * Real.exp (γ * entropicUtility P γ (fun ω ↦ minLogReturn (r 0 ω))) := by
    have h_int_mono := integral_mono h_int_tilt (h_min_exp.const_mul (Real.exp v_max)) fun ω ↦ by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; dsimp [tiltLogWeight]
      nlinarith [mul_le_mul_of_nonpos_left (minLogReturn_le_log_dotProduct_expVec hπ (r 0 ω))
        hγ.le, (isGreatest_range v).2 (Set.mem_range_self (shiftPt π hπ (r 0 ω)))]
    rw [integral_const_mul] at h_int_mono
    rwa [entropicUtility_eq_inv_mul_log P hγ_ne, ← mul_assoc, mul_inv_cancel₀ hγ_ne, one_mul,
      Real.exp_log (integral_exp_pos h_min_exp)]
  have h_nonneg : 0 ≤ ∫ ω in E_B, Real.exp (tiltLogWeight γ (r 0) v π hπ ω) /
      ∫ x, Real.exp (tiltLogWeight γ (r 0) v π hπ x) ∂P ∂P :=
    setIntegral_nonneg hEB_meas fun _ _ ↦
      div_nonneg (Real.exp_pos _).le (integral_exp_pos h_int_tilt).le
  rw [projectionMeasure, measureReal_def, Measure.map_apply h_shift_meas hB,
    show (fun ω ↦ relativeShift π (expVec (r 0 ω))) ⁻¹' B = E_B from rfl,
    tilted_apply_eq_ofReal_integral' (tiltLogWeight γ (r 0) v π hπ) hEB_meas,
    ENNReal.toReal_ofReal h_nonneg, integral_div]
  have h_div1 := div_le_div₀ (by positivity) h_num_ge (integral_exp_pos h_int_tilt) h_den_le
  have h_exp_span : Real.exp v_min / Real.exp v_max = Real.exp (-2 * spanSeminorm v) := by
    rw [← Real.exp_sub, show v_min - v_max = -2 * spanSeminorm v by rw [spanSeminorm_def]; ring]
  have h_alg : Real.exp (-2 * spanSeminorm v) * (((ε / 2) * Real.exp (γ * R₀)) /
        Real.exp (γ * entropicUtility P γ (fun ω ↦ minLogReturn (r 0 ω)))) =
      ((ε / 2) * Real.exp (γ * R₀) * Real.exp v_min) /
        (Real.exp v_max * Real.exp (γ * entropicUtility P γ (fun ω ↦ minLogReturn (r 0 ω)))) := by
    rw [← h_exp_span]; ring
  linarith

/-- **Proposition 5.2 (`main.tex:588`)**: for $\gamma < 0$ under standing assumptions
`\eqref{A.1}` and `\eqref{A.2}`, for each $\delta \in (0, 1/d)$ there exists a contraction
modulus $L_\delta : \mathbb{R}_+ \to (0, 1)$ such that
$\|T_\delta v_1 - T_\delta v_2\|_{\mathrm{sp}} \le L_\delta(M) \|v_1 - v_2\|_{\mathrm{sp}}$
whenever $\|v_1\| \le M$ and $\|v_2\| \le M$. -/
theorem exists_restrictedBellmanOp_local_contraction {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {c h : Fin d → ℝ} (hch : IsValidCostRates c h) {γ : ℝ} (hγ : γ < 0)
    {r : ℕ → Ω → Fin d → ℝ} (hr : IsValidLogReturnModel P d γ r)
    (hmix : SatisfiesMixingCondition P (r 0)) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (d : ℝ)⁻¹) :
    ∃ L : ℝ → ℝ, (∀ M : ℝ, 0 ≤ M → L M ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ (M : ℝ) (v₁ v₂ : C(PortfolioSimplex d, ℝ)), ‖v₁‖ ≤ M → ‖v₂‖ ≤ M →
        spanSeminorm (restrictedBellmanOp P hch hγ hr hδ v₁ -
          restrictedBellmanOp P hch hγ hr hδ v₂) ≤ L M * spanSeminorm (v₁ - v₂) := by
  classical
  have := (portfolioSimplex_nonempty d).to_subtype
  let proj : C(PortfolioSimplex d, ℝ) → PortfolioSimplexDelta d δ → Measure (Fin d → ℝ) :=
    fun v σ ↦ projectionMeasure P γ (r 0) v σ.1 (portfolioSimplexDelta_subset d δ σ.2)
  have h_unif_tv : ∀ M : ℝ, 0 ≤ M → ∃ θ : ℝ, θ < 1 ∧
      ∀ (v₁ v₂ : C(PortfolioSimplex d, ℝ)), ‖v₁‖ ≤ M → ‖v₂‖ ≤ M →
        ∀ (σ₁ σ₂ : PortfolioSimplexDelta d δ), tvDist (proj v₁ σ₁) (proj v₂ σ₂) ≤ θ := by
    intro M hM; by_contra h_not; push Not at h_not
    rcases hmix δ hδ with ⟨η, hη_lt_one, hη⟩
    have h_seq : ∀ n : ℕ, ∃ (v₁ v₂ : C(PortfolioSimplex d, ℝ))
        (σ₁ σ₂ : PortfolioSimplexDelta d δ) (A : Set (Fin d → ℝ)),
        MeasurableSet A ∧ ‖v₁‖ ≤ M ∧ ‖v₂‖ ≤ M ∧
        1 - ((n : ℝ) + 2)⁻¹ < (proj v₁ σ₁).real A - (proj v₂ σ₂).real A := fun n ↦ by
      rcases h_not (1 - ((n : ℝ) + 2)⁻¹) (sub_lt_self _ (inv_pos.mpr (by positivity))) with
        ⟨v₁, v₂, hv₁, hv₂, σ₁, σ₂, h_gt⟩
      have := isProbabilityMeasure_projectionMeasure hch hγ hr v₁ σ₁.1
        (portfolioSimplexDelta_subset d δ σ₁.2)
      have := isProbabilityMeasure_projectionMeasure hch hγ hr v₂ σ₂.1
        (portfolioSimplexDelta_subset d δ σ₂.2)
      rcases lt_ciSup_iff (tvDist_bddAbove (proj v₁ σ₁) (proj v₂ σ₂)) |>.mp h_gt with ⟨B, hB_gt⟩
      rcases le_total ((proj v₂ σ₂).real B.1) ((proj v₁ σ₁).real B.1) with h_le | h_ge
      · rw [abs_of_nonneg (sub_nonneg.mpr h_le)] at hB_gt
        exact ⟨v₁, v₂, σ₁, σ₂, B.1, B.2, hv₁, hv₂, hB_gt⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr h_ge), neg_sub] at hB_gt
        refine ⟨v₁, v₂, σ₁, σ₂, B.1ᶜ, B.2.compl, hv₁, hv₂, ?_⟩
        rw [probReal_compl_eq_one_sub B.2, probReal_compl_eq_one_sub B.2]; linarith
    choose v₁ v₂ σ₁ σ₂ A hA hv₁ hv₂ hA_diff using h_seq
    let ε : ℝ := (1 - η) / 3; have hε_pos : 0 < ε := by dsimp [ε]; linarith
    have hε_lt_one : ε < 1 := by
      have h0 := hη ∅ MeasurableSet.empty (uniformWeight d)
        (uniformWeight_mem_portfolioSimplexDelta d hδ.2.le)
        (uniformWeight d) (uniformWeight_mem_portfolioSimplexDelta d hδ.2.le)
      simp at h0; dsimp [ε]; linarith
    set c_ε := Real.exp (-2 * M) *
      (((ε / 2) * Real.exp (γ * (P.map (fun ω ↦ maxLogReturn (r 0 ω))).quantile (1 - ε / 2))) /
        Real.exp (γ * entropicUtility P γ (fun ω ↦ minLogReturn (r 0 ω))))
    have hc_pos : 0 < c_ε := by dsimp [c_ε]; positivity
    obtain ⟨N, hN⟩ := exists_nat_gt c_ε⁻¹
    have hN_inv : ((N : ℝ) + 2)⁻¹ < c_ε := (inv_lt_comm₀ hc_pos (by positivity)).mp (by linarith)
    have := isProbabilityMeasure_projectionMeasure hch hγ hr (v₁ N) (σ₁ N).1
      (portfolioSimplexDelta_subset d δ (σ₁ N).2)
    have := isProbabilityMeasure_projectionMeasure hch hγ hr (v₂ N) (σ₂ N).1
      (portfolioSimplexDelta_subset d δ (σ₂ N).2)
    have h_m1_compl : (proj (v₁ N) (σ₁ N)).real (A N)ᶜ < c_ε := by
      rw [probReal_compl_eq_one_sub (hA N)]
      linarith [hA_diff N, measureReal_le_one_of_prob (proj (v₁ N) (σ₁ N)) (A N),
        measureReal_nonneg (μ := proj (v₂ N) (σ₂ N)) (s := A N)]
    have h_prob_bound : ∀ (w : C(PortfolioSimplex d, ℝ)) (σ : PortfolioSimplexDelta d δ)
        (E : Set (Fin d → ℝ)), MeasurableSet E → ‖w‖ ≤ M → (proj w σ).real E < c_ε →
        P.real {ω | relativeShift σ.1 (expVec (r 0 ω)) ∈ E} ≤ ε := by
      intro w σ E hE hw h_lt; by_contra h_gt; push Not at h_gt
      have h_lb := projectionMeasure_real_ge_of_prob_gt hch hγ hr w
        (portfolioSimplexDelta_subset d δ σ.2) hE hε_pos hε_lt_one h_gt
      have h_c_le : c_ε ≤ Real.exp (-2 * spanSeminorm w) *
          (((ε / 2) * Real.exp (γ * (P.map (fun ω ↦ maxLogReturn (r 0 ω))).quantile (1 - ε / 2))) /
            Real.exp (γ * entropicUtility P γ (fun ω ↦ minLogReturn (r 0 ω)))) :=
        mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by linarith [(spanSeminorm_le_norm w).trans hw])) (by positivity)
      change (projectionMeasure P γ (r 0) w σ.1 (portfolioSimplexDelta_subset d δ σ.2)).real E <
        c_ε at h_lt
      linarith
    have h_prob1_compl := h_prob_bound (v₁ N) (σ₁ N) (A N)ᶜ (hA N).compl (hv₁ N) h_m1_compl
    have h_prob2 := h_prob_bound (v₂ N) (σ₂ N) (A N) (hA N) (hv₂ N)
      (by linarith [hA_diff N, measureReal_le_one_of_prob (proj (v₁ N) (σ₁ N)) (A N)])
    have h_prob1 : 1 - ε ≤ P.real {ω | relativeShift (σ₁ N).1 (expVec (r 0 ω)) ∈ A N} := by
      have h_meas_pre : MeasurableSet {ω | relativeShift (σ₁ N).1 (expVec (r 0 ω)) ∈ A N} :=
        (hA N).preimage (measurable_relativeShift_expVec.comp
          (measurable_const (a := (σ₁ N).1) |>.prodMk (hr.measurable 0)))
      change P.real {ω | relativeShift (σ₁ N).1 (expVec (r 0 ω)) ∈ A N}ᶜ ≤ ε at h_prob1_compl
      rw [probReal_compl_eq_one_sub h_meas_pre] at h_prob1_compl; linarith
    dsimp [ε] at h_prob1 h_prob2
    linarith [hη (A N) (hA N) (σ₁ N).1 (σ₁ N).2 (σ₂ N).1 (σ₂ N).2]
  choose θ_raw hθ_lt_one hθ_bound using fun M : ℝ ↦
    if hM : 0 ≤ M then h_unif_tv M hM else ⟨0, zero_lt_one, fun _ _ h1 _ ↦
      False.elim (hM (le_trans (norm_nonneg _) h1))⟩
  refine ⟨fun M ↦ max (1 / 2 : ℝ) (θ_raw M), fun M _ ↦
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (hθ_lt_one M)⟩,
    fun M v₁ v₂ hv₁ hv₂ ↦ ?_⟩
  rw [spanSeminorm_eq_iSup_sub]; refine ciSup_le fun π ↦ ciSup_le fun π' ↦ ?_
  rcases exists_restrictedBellmanOp_selector hch hγ hr hδ v₁ π.2 with ⟨_, _, h_min1, h_eq1⟩
  rcases exists_restrictedBellmanOp_selector hch hγ hr hδ v₂ π.2 with ⟨σ₂, hσ₂, _, h_eq2⟩
  rcases exists_restrictedBellmanOp_selector hch hγ hr hδ v₂ π'.2 with ⟨_, _, h_min2', h_eq2'⟩
  rcases exists_restrictedBellmanOp_selector hch hγ hr hδ v₁ π'.2 with ⟨σ₁', hσ₁', _, h_eq1'⟩
  have hσ₂_S := portfolioSimplexDelta_subset d δ hσ₂
  have hσ₁'_S := portfolioSimplexDelta_subset d δ hσ₁'
  have h_step_π : restrictedBellmanOp P hch hγ hr hδ v₁ π -
      restrictedBellmanOp P hch hγ hr hδ v₂ π ≤
      Real.log (∫ ω, Real.exp (tiltLogWeight γ (r 0) v₁ σ₂ hσ₂_S ω) ∂P) -
        Real.log (∫ ω, Real.exp (tiltLogWeight γ (r 0) v₂ σ₂ hσ₂_S ω) ∂P) := by
    simp only [restrictedBellmanOp_apply]; rw [← h_eq2]
    linarith [h_eq1 ▸ h_min1 σ₂ hσ₂,
      restrictedBellmanInner_eq_log_decay_add_log_integral hch hγ hr v₁ π.1 σ₂ hσ₂_S,
      restrictedBellmanInner_eq_log_decay_add_log_integral hch hγ hr v₂ π.1 σ₂ hσ₂_S]
  have h_step_π' : restrictedBellmanOp P hch hγ hr hδ v₂ π' -
      restrictedBellmanOp P hch hγ hr hδ v₁ π' ≤
      Real.log (∫ ω, Real.exp (tiltLogWeight γ (r 0) v₂ σ₁' hσ₁'_S ω) ∂P) -
        Real.log (∫ ω, Real.exp (tiltLogWeight γ (r 0) v₁ σ₁' hσ₁'_S ω) ∂P) := by
    simp only [restrictedBellmanOp_apply]; rw [← h_eq1']
    linarith [h_eq2' ▸ h_min2' σ₁' hσ₁',
      restrictedBellmanInner_eq_log_decay_add_log_integral hch hγ hr v₁ π'.1 σ₁' hσ₁'_S,
      restrictedBellmanInner_eq_log_decay_add_log_integral hch hγ hr v₂ π'.1 σ₁' hσ₁'_S]
  have h_neg_int : (∫ x, simplexExt (v₂ - v₁) x ∂(projectionMeasure P γ (r 0) v₂ σ₁' hσ₁'_S)) =
      -(∫ x, simplexExt (v₁ - v₂) x ∂(projectionMeasure P γ (r 0) v₂ σ₁' hσ₁'_S)) := by
    rw [← integral_neg]; congr 1 with x
    classical simp only [simplexExt, ContinuousMap.sub_apply]; split_ifs <;> ring
  have h_mul_tv := mul_le_mul_of_nonneg_left
    ((hθ_bound M v₁ v₂ hv₁ hv₂ ⟨σ₂, hσ₂⟩ ⟨σ₁', hσ₁'⟩).trans (le_max_right (1 / 2 : ℝ) (θ_raw M)))
    (show 0 ≤ 2 * spanSeminorm (v₁ - v₂) by linarith [spanSeminorm_nonneg (v₁ - v₂)])
  simp only [ContinuousMap.sub_apply]
  linarith [log_integral_exp_sub_le_integral_projectionMeasure hch hγ hr v₁ v₂ σ₂ hσ₂_S,
    log_integral_exp_sub_le_integral_projectionMeasure hch hγ hr v₂ v₁ σ₁' hσ₁'_S,
    @integral_sub_integral_le_two_mul_spanSeminorm_mul_tv d _
      (projectionMeasure P γ (r 0) v₁ σ₂ hσ₂_S) (projectionMeasure P γ (r 0) v₂ σ₁' hσ₁'_S)
      (isProbabilityMeasure_projectionMeasure hch hγ hr v₁ σ₂ hσ₂_S)
      (isProbabilityMeasure_projectionMeasure hch hγ hr v₂ σ₁' hσ₁'_S)
      (projectionMeasure_compl_portfolioSimplex_eq_zero (hr.measurable 0) v₁ σ₂ hσ₂_S)
      (projectionMeasure_compl_portfolioSimplex_eq_zero (hr.measurable 0) v₂ σ₁' hσ₁'_S) (v₁ - v₂)]

end LocalContraction

end Papers.arxiv_2201_02828
