module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramzi May, "Viscosity approximation method
   for a variational problem", arXiv:2209.10202 (v1), https://arxiv.org/abs/2209.10202. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.Demiclosedness
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.MonotoneOperator.EnlargementCalculus

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Preliminaries for Viscosity Approximation of Variational Inequalities

Foundational definitions and preliminary lemmas from Sections 1–2 of Ramzi May,
*Viscosity approximation method for a variational problem* (`arXiv:2209.10202v1`):

1. **Metric projection & contraction predicates**: `projSet`, `viSolSet`, `commonSolSet`,
   `IsContractionOn`, and the basic projection properties (`projSet_mem`, `norm_sub_projSet_le`,
   `existsUnique_projSet`, `inner_projSet_le_zero`, `eq_projSet_iff`,
   `norm_projSet_sub_sq_le_inner`, `norm_projSet_sub_le`).
2. **Closedness & convexity of solution sets**: closedness and convexity of `fixedPointsOn Q S`
   for nonexpansive `S`, contraction/nonexpansiveness of `projGradientStep`, identification of
   its fixed-point locus with `viSolSet Q A`, and closedness and convexity of `viSolSet Q A` and
   `commonSolSet Q S A`.
3. **Demiclosedness & Xu's sequence lemma**: specialization of Browder's demiclosedness
   principle (`mem_fixedPointsOn_of_tendsto_weak_of_tendsto_sub_zero`) and Xu's nonnegative
   sequence convergence lemma (`tendsto_zero_of_xu_recurrence`).
4. **Unique solution of the selection variational problem `(VP)`**: existence and uniqueness of
   `q* ∈ Ω` satisfying `⟪f q* - q*, x - q*⟫_ℝ ≤ 0` for all `x ∈ Ω`, characterized as the unique
   fixed point of `P_Ω ∘ f` on `Ω` (`existsUnique_variationalProblem`, `variationalSol`,
   `variationalSol_mem`, `variationalSol_spec`, `variationalSol_unique`,
   `variationalSol_eq_projSet`, `variationalSol_eq_of_eq_projSet`,
   `existsUnique_fixedPt_projSet_comp`).

## Main declarations

- `Papers.arxiv_2209_10202.projSet`, `Papers.arxiv_2209_10202.viSolSet`,
  `Papers.arxiv_2209_10202.commonSolSet`, `Papers.arxiv_2209_10202.IsContractionOn`.
- `Papers.arxiv_2209_10202.projSet_mem`, `Papers.arxiv_2209_10202.norm_sub_projSet_le`,
  `Papers.arxiv_2209_10202.existsUnique_projSet`,
  `Papers.arxiv_2209_10202.inner_projSet_le_zero`, `Papers.arxiv_2209_10202.eq_projSet_iff`,
  `Papers.arxiv_2209_10202.norm_projSet_sub_sq_le_inner`,
  `Papers.arxiv_2209_10202.norm_projSet_sub_le`.
- `Papers.arxiv_2209_10202.isClosed_fixedPointsOn_of_nonexpansive`,
  `Papers.arxiv_2209_10202.convex_fixedPointsOn_of_nonexpansive`,
  `Papers.arxiv_2209_10202.norm_sub_smul_sq_le_of_cocoercive`,
  `Papers.arxiv_2209_10202.projGradientStep`,
  `Papers.arxiv_2209_10202.isNonexpansiveOn_projGradientStep`,
  `Papers.arxiv_2209_10202.fixedPointsOn_projGradientStep_eq_viSolSet`,
  `Papers.arxiv_2209_10202.isClosed_viSolSet`, `Papers.arxiv_2209_10202.convex_viSolSet`,
  `Papers.arxiv_2209_10202.isClosed_commonSolSet`,
  `Papers.arxiv_2209_10202.convex_commonSolSet`.
- `Papers.arxiv_2209_10202.mem_fixedPointsOn_of_tendsto_weak_of_tendsto_sub_zero`,
  `Papers.arxiv_2209_10202.tendsto_zero_of_xu_recurrence`.
- `Papers.arxiv_2209_10202.existsUnique_variationalProblem`,
  `Papers.arxiv_2209_10202.variationalSol`, `Papers.arxiv_2209_10202.variationalSol_mem`,
  `Papers.arxiv_2209_10202.variationalSol_spec`,
  `Papers.arxiv_2209_10202.variationalSol_unique`,
  `Papers.arxiv_2209_10202.variationalSol_eq_projSet`,
  `Papers.arxiv_2209_10202.variationalSol_eq_of_eq_projSet`,
  `Papers.arxiv_2209_10202.existsUnique_fixedPt_projSet_comp`.

## Source correspondence

Anchored to
`Viscosity_approximation_method_for_a_variational_prblem.tex`
(`arXiv:2209.10202v1`):
- Standing assumptions (A1)–(A5) and problem `(VP)`: `viSolSet`, `commonSolSet`,
  `IsContractionOn`.
- Lemma 2.1 and Lemma 2.2: `projSet`, `projSet_mem`,
  `norm_sub_projSet_le`, `existsUnique_projSet`, `inner_projSet_le_zero`, `eq_projSet_iff`,
  `norm_projSet_sub_sq_le_inner`, `norm_projSet_sub_le`.
- Lemma 2.3: `isClosed_fixedPointsOn_of_nonexpansive`,
  `convex_fixedPointsOn_of_nonexpansive`.
- Lemma 2.4: `norm_sub_smul_sq_le_of_cocoercive`, `projGradientStep`,
  `isNonexpansiveOn_projGradientStep`, `fixedPointsOn_projGradientStep_eq_viSolSet`,
  `isClosed_viSolSet`, `convex_viSolSet`, `isClosed_commonSolSet`, `convex_commonSolSet`.
- Lemma 2.5: `mem_fixedPointsOn_of_tendsto_weak_of_tendsto_sub_zero`.
- Lemma 2.6: `tendsto_zero_of_xu_recurrence`.
- Lemma 2.7 (unique solution of `(VP)`): `existsUnique_variationalProblem`, `variationalSol`,
  `variationalSol_mem`, `variationalSol_spec`, `variationalSol_unique`,
  `variationalSol_eq_projSet`, `variationalSol_eq_of_eq_projSet`,
  `existsUnique_fixedPt_projSet_comp`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_10202

open Filter Set Topology
open scoped InnerProductSpace NNReal

section NormedDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- A mapping `f : H → H` is a contraction on `Q` with coefficient `ρ ∈ [0, 1)` if
`‖f x - f y‖ ≤ ρ * ‖x - y‖` for all `x, y ∈ Q`. -/
@[expose] def IsContractionOn (Q : Set H) (ρ : ℝ) (f : H → H) : Prop :=
  0 ≤ ρ ∧ ρ < 1 ∧ ∀ ⦃x⦄, x ∈ Q → ∀ ⦃y⦄, y ∈ Q → ‖f x - f y‖ ≤ ρ * ‖x - y‖

/-- Definitional unfolding of `IsContractionOn`. -/
theorem isContractionOn_def (Q : Set H) (ρ : ℝ) (f : H → H) :
    IsContractionOn Q ρ f =
      (0 ≤ ρ ∧ ρ < 1 ∧ ∀ ⦃x⦄, x ∈ Q → ∀ ⦃y⦄, y ∈ Q → ‖f x - f y‖ ≤ ρ * ‖x - y‖) := rfl

/-- Logical characterization of `IsContractionOn`. -/
@[simp, grind =]
theorem isContractionOn_iff {Q : Set H} {ρ : ℝ} {f : H → H} :
    IsContractionOn Q ρ f ↔
      0 ≤ ρ ∧ ρ < 1 ∧ ∀ ⦃x⦄, x ∈ Q → ∀ ⦃y⦄, y ∈ Q → ‖f x - f y‖ ≤ ρ * ‖x - y‖ := Iff.rfl

/-- The fixed-point set `fixedPointsOn C T` of a nonexpansive operator on a closed set `C`
is closed. -/
theorem isClosed_fixedPointsOn_of_nonexpansive {C : Set H} (hCcl : IsClosed C)
    {T : H → H} (hT : IsNonexpansiveOn C T) : IsClosed (fixedPointsOn C T) :=
  hT.isClosed_fixedPointsOn hCcl

end NormedDefs

section InnerProductDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Solution set `S_{VI(A, Q)} = {q ∈ Q | ∀ x ∈ Q, 0 ≤ ⟪A q, x - q⟫_ℝ}` of the Stampacchia
variational inequality. -/
@[expose] def viSolSet (Q : Set H) (A : H → H) : Set H :=
  {q | GameTheory.IsVariationalInequalitySol Q A q}

/-- Definitional unfolding of `viSolSet`. -/
theorem viSolSet_def (Q : Set H) (A : H → H) :
    viSolSet Q A = {q | GameTheory.IsVariationalInequalitySol Q A q} := rfl

/-- Membership characterization of `viSolSet`. -/
@[simp, grind =]
theorem mem_viSolSet_iff {Q : Set H} {A : H → H} {q : H} :
    q ∈ viSolSet Q A ↔ q ∈ Q ∧ ∀ x ∈ Q, 0 ≤ ⟪A q, x - q⟫_ℝ := Iff.rfl

/-- Common solution set `Ω = Fix_Q(S) ∩ S_{VI(A, Q)}`. -/
@[expose] def commonSolSet (Q : Set H) (S A : H → H) : Set H :=
  fixedPointsOn Q S ∩ viSolSet Q A

/-- Definitional unfolding of `commonSolSet`. -/
theorem commonSolSet_def (Q : Set H) (S A : H → H) :
    commonSolSet Q S A = fixedPointsOn Q S ∩ viSolSet Q A := rfl

/-- Membership characterization of `commonSolSet`. -/
@[simp, grind =]
theorem mem_commonSolSet_iff {Q : Set H} {S A : H → H} {q : H} :
    q ∈ commonSolSet Q S A ↔ q ∈ Q ∧ S q = q ∧ ∀ x ∈ Q, 0 ≤ ⟪A q, x - q⟫_ℝ := by
  rw [commonSolSet_def, Set.mem_inter_iff, mem_fixedPointsOn_iff, Function.IsFixedPt,
    mem_viSolSet_iff]
  tauto

/-- The fixed-point set `fixedPointsOn C T` of a nonexpansive operator on a convex set `C`
is convex. -/
theorem convex_fixedPointsOn_of_nonexpansive {C : Set H} (hCconv : Convex ℝ C)
    {T : H → H} (hT : IsNonexpansiveOn C T) : Convex ℝ (fixedPointsOn C T) :=
  hT.convex_fixedPointsOn hCconv

/-- Cocoercivity descent inequality for `I - lam • A`: if `A` is `ν`-cocoercive on `Q` and
`0 ≤ lam`, then
`‖(x - lam • A x) - (y - lam • A y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 - lam * (2 * ν - lam) * ‖A x - A y‖ ^ 2`
for all `x, y ∈ Q`. -/
theorem norm_sub_smul_sq_le_of_cocoercive {Q : Set H} {ν lam : ℝ} {A : H → H}
    (hA : MonotoneOperator.IsCocoerciveOn Q ν A) (hlam0 : 0 ≤ lam)
    {x y : H} (hx : x ∈ Q) (hy : y ∈ Q) :
    ‖(x - lam • A x) - (y - lam • A y)‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - lam * (2 * ν - lam) * ‖A x - A y‖ ^ 2 := by
  have hrewrite : (x - lam • A x) - (y - lam • A y) = (x - y) - lam • (A x - A y) := by
    rw [smul_sub]; abel
  rw [hrewrite, @norm_sub_sq ℝ, inner_smul_right, norm_smul]
  simp only [RCLike.re_to_real, Real.norm_eq_abs]
  have hcoco : ν * ‖A x - A y‖ ^ 2 ≤ ⟪A x - A y, x - y⟫_ℝ := hA hx hy
  rw [real_inner_comm] at hcoco
  have hmul : 2 * lam * (ν * ‖A x - A y‖ ^ 2) ≤ 2 * lam * ⟪x - y, A x - A y⟫_ℝ :=
    mul_le_mul_of_nonneg_left hcoco (by linarith)
  nlinarith [sq_abs lam]

/-- **Browder's demiclosedness principle** on a closed convex subset `C` of a real inner product
space: if `(u n)` lies in `C`, converges weakly to `x`, and `u n - T (u n) → 0` strongly, then
`x ∈ fixedPointsOn C T`. -/
theorem mem_fixedPointsOn_of_tendsto_weak_of_tendsto_sub_zero {C : Set H} (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {T : H → H} (hT : IsNonexpansiveOn C T)
    {u : ℕ → H} {x : H} (huC : ∀ n, u n ∈ C)
    (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H x)))
    (hu_sub : Tendsto (fun n ↦ u n - T (u n)) atTop (𝓝 0)) :
    x ∈ fixedPointsOn C T :=
  IsDemiclosedAtOn.mem_fixedPointsOn
    (IsNonexpansiveOn.isDemiclosedAtOn_sub_zero hCcl hCconv hT) huC hu_weak hu_sub

end InnerProductDefs

section ProjectionsAndSets

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Metric projection `P_K : H → K` onto a nonempty closed convex subset `K` of a real Hilbert
space `H`. -/
@[expose] noncomputable def projSet (K : Set H) (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (x : H) : H :=
  GameTheory.hilbertProjection K hKne hKcl.isComplete hKconv x

/-- Definitional unfolding of `projSet`. -/
theorem projSet_def (K : Set H) (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (x : H) :
    projSet K hKne hKcl hKconv x =
      GameTheory.hilbertProjection K hKne hKcl.isComplete hKconv x := rfl

/-- The metric projection `projSet K ... x` belongs to `K`. -/
theorem projSet_mem (K : Set H) (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (x : H) : projSet K hKne hKcl hKconv x ∈ K :=
  GameTheory.hilbertProjection_mem K hKne hKcl.isComplete hKconv x

/-- Distance-minimization property of `projSet`: for every `y ∈ K`,
`‖x - projSet K ... x‖ ≤ ‖x - y‖`. -/
theorem norm_sub_projSet_le {K : Set H} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (x : H) {y : H} (hy : y ∈ K) :
    ‖x - projSet K hKne hKcl hKconv x‖ ≤ ‖x - y‖ := by
  set p := projSet K hKne hKcl hKconv x
  have hinner : ⟪x - p, y - p⟫_ℝ ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hKne hKcl.isComplete hKconv x hy
  have hdecomp : x - y = (x - p) - (y - p) := by abel
  have hsq : ‖x - p‖ ^ 2 + ‖y - p‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [hdecomp, norm_sub_sq_real (x - p) (y - p)]
    linarith
  have hsq' : ‖x - p‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith [sq_nonneg ‖y - p‖]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq')

/-- Existence and uniqueness of the metric projection (Lemma 2.1): for every nonempty closed
convex subset `K` of a real Hilbert space `H` and every `x ∈ H`, there exists a unique `p ∈ K`
minimizing `‖x - y‖` over `y ∈ K`. -/
theorem existsUnique_projSet {K : Set H} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (x : H) :
    ∃! p ∈ K, ∀ y ∈ K, ‖x - p‖ ≤ ‖x - y‖ := by
  set p := projSet K hKne hKcl hKconv x
  refine ⟨p, ⟨projSet_mem K hKne hKcl hKconv x, fun y hy ↦
    norm_sub_projSet_le hKne hKcl hKconv x hy⟩, ?_⟩
  intro y ⟨hyK, hymin⟩
  have hinner : ⟪x - p, y - p⟫_ℝ ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hKne hKcl.isComplete hKconv x hyK
  have hdecomp : x - y = (x - p) - (y - p) := by abel
  have hsq : ‖x - p‖ ^ 2 + ‖y - p‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [hdecomp, norm_sub_sq_real (x - p) (y - p)]
    linarith
  have hle : ‖x - y‖ ≤ ‖x - p‖ := hymin p (projSet_mem K hKne hKcl hKconv x)
  have hsq_le : ‖x - y‖ ^ 2 ≤ ‖x - p‖ ^ 2 := by nlinarith [norm_nonneg (x - y)]
  have hnorm0 : ‖y - p‖ = 0 := by nlinarith [norm_nonneg (y - p)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Variational characterization of `projSet`: `⟪projSet K ... x - x, projSet K ... x - y⟫_ℝ ≤ 0`
for every `y ∈ K`. -/
theorem inner_projSet_le_zero {K : Set H} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (x : H) {y : H} (hy : y ∈ K) :
    ⟪projSet K hKne hKcl hKconv x - x, projSet K hKne hKcl hKconv x - y⟫_ℝ ≤ 0 := by
  have h := GameTheory.inner_hilbertProjection_le_zero hKne hKcl.isComplete hKconv x hy
  have h1 : projSet K hKne hKcl hKconv x - x =
      -(x - GameTheory.hilbertProjection K hKne hKcl.isComplete hKconv x) := by
    rw [projSet_def]; abel
  have h2 : projSet K hKne hKcl hKconv x - y =
      -(y - GameTheory.hilbertProjection K hKne hKcl.isComplete hKconv x) := by
    rw [projSet_def]; abel
  rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg]
  exact h

/-- Unique characterization of `projSet`: `p = projSet K ... x` if and only if `p ∈ K` and
`⟪p - x, p - y⟫_ℝ ≤ 0` for all `y ∈ K`. -/
theorem eq_projSet_iff {K : Set H} (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) {x p : H} :
    p = projSet K hKne hKcl hKconv x ↔ p ∈ K ∧ ∀ y ∈ K, ⟪p - x, p - y⟫_ℝ ≤ 0 := by
  rw [projSet_def, GameTheory.eq_hilbertProjection_iff hKne hKcl.isComplete hKconv]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  have h1 : p - x = -(x - p) := by abel
  have h2 : p - y = -(y - p) := by abel
  rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg]

/-- Firm nonexpansiveness of `projSet`:
`‖projSet K ... x - projSet K ... y‖ ^ 2 ≤ ⟪projSet K ... x - projSet K ... y, x - y⟫_ℝ`. -/
theorem norm_projSet_sub_sq_le_inner (K : Set H) (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (x y : H) :
    ‖projSet K hKne hKcl hKconv x - projSet K hKne hKcl hKconv y‖ ^ 2 ≤
      ⟪projSet K hKne hKcl hKconv x - projSet K hKne hKcl hKconv y, x - y⟫_ℝ := by
  rw [real_inner_comm]
  exact GameTheory.norm_hilbertProjection_sub_sq_le_inner hKne hKcl.isComplete hKconv x y

/-- Nonexpansiveness of `projSet`: `‖projSet K ... x - projSet K ... y‖ ≤ ‖x - y‖`. -/
theorem norm_projSet_sub_le (K : Set H) (hKne : K.Nonempty) (hKcl : IsClosed K)
    (hKconv : Convex ℝ K) (x y : H) :
    ‖projSet K hKne hKcl hKconv x - projSet K hKne hKcl hKconv y‖ ≤ ‖x - y‖ := by
  have h :=
    (GameTheory.lipschitzWith_one_hilbertProjection K hKne hKcl.isComplete hKconv).dist_le_mul x y
  simpa [projSet_def, dist_eq_norm] using h

/-- Forward-backward projection step `Θ_lam(x) = P_Q(x - lam • A x)`. -/
@[expose] noncomputable def projGradientStep (Q : Set H) (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) (A : H → H) (lam : ℝ) (x : H) : H :=
  projSet Q hQ_ne hQ_cl hQ_conv (x - lam • A x)

/-- Definitional unfolding of `projGradientStep`. -/
theorem projGradientStep_def (Q : Set H) (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) (A : H → H) (lam : ℝ) (x : H) :
    projGradientStep Q hQ_ne hQ_cl hQ_conv A lam x =
      projSet Q hQ_ne hQ_cl hQ_conv (x - lam • A x) := rfl

/-- `projGradientStep` maps every point into `Q`. -/
theorem projGradientStep_mem (Q : Set H) (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) (A : H → H) (lam : ℝ) (x : H) :
    projGradientStep Q hQ_ne hQ_cl hQ_conv A lam x ∈ Q :=
  projSet_mem Q hQ_ne hQ_cl hQ_conv (x - lam • A x)

/-- For `0 ≤ lam ≤ 2 * ν`, `projGradientStep Q ... A lam` is nonexpansive on `Q`. -/
theorem isNonexpansiveOn_projGradientStep {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {ν lam : ℝ} {A : H → H}
    (hA : MonotoneOperator.IsCocoerciveOn Q ν A) (hlam0 : 0 ≤ lam) (hlam2 : lam ≤ 2 * ν) :
    IsNonexpansiveOn Q (projGradientStep Q hQ_ne hQ_cl hQ_conv A lam) := by
  intro x hx y hy
  have h1 := norm_projSet_sub_le Q hQ_ne hQ_cl hQ_conv (x - lam • A x) (y - lam • A y)
  have h2 := norm_sub_smul_sq_le_of_cocoercive hA hlam0 hx hy
  have h3 : 0 ≤ lam * (2 * ν - lam) * ‖A x - A y‖ ^ 2 := by
    have : 0 ≤ 2 * ν - lam := sub_nonneg.mpr hlam2
    positivity
  have hsq : ‖(x - lam • A x) - (y - lam • A y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by linarith
  have h4 : ‖(x - lam • A x) - (y - lam • A y)‖ ≤ ‖x - y‖ :=
    nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)
  exact h1.trans h4

/-- For `0 < lam`, the fixed-point locus of `projGradientStep Q ... A lam` on `Q` equals
`viSolSet Q A`. -/
theorem fixedPointsOn_projGradientStep_eq_viSolSet {Q : Set H} (hQ_ne : Q.Nonempty)
    (hQ_cl : IsClosed Q) (hQ_conv : Convex ℝ Q) {A : H → H} {lam : ℝ} (hlam : 0 < lam) :
    fixedPointsOn Q (projGradientStep Q hQ_ne hQ_cl hQ_conv A lam) = viSolSet Q A := by
  ext q
  simp only [mem_fixedPointsOn_iff, Function.IsFixedPt, projGradientStep_def, projSet_def,
    viSolSet_def, Set.mem_ofPred_eq]
  rw [← GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hQ_ne hQ_cl.isComplete
    hQ_conv hlam]
  exact ⟨fun ⟨_, hvi⟩ ↦ hvi, fun hvi ↦ ⟨hvi.mem, hvi⟩⟩

/-- For a `ν`-cocoercive operator `A` on `Q` with `ν > 0`, `viSolSet Q A` is closed. -/
theorem isClosed_viSolSet {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {ν : ℝ} (hν : 0 < ν) {A : H → H}
    (hA : MonotoneOperator.IsCocoerciveOn Q ν A) : IsClosed (viSolSet Q A) := by
  rw [← fixedPointsOn_projGradientStep_eq_viSolSet hQ_ne hQ_cl hQ_conv hν]
  exact isClosed_fixedPointsOn_of_nonexpansive hQ_cl
    (isNonexpansiveOn_projGradientStep hQ_ne hQ_cl hQ_conv hA hν.le (by linarith))

/-- For a `ν`-cocoercive operator `A` on `Q` with `ν > 0`, `viSolSet Q A` is convex. -/
theorem convex_viSolSet {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {ν : ℝ} (hν : 0 < ν) {A : H → H}
    (hA : MonotoneOperator.IsCocoerciveOn Q ν A) : Convex ℝ (viSolSet Q A) := by
  rw [← fixedPointsOn_projGradientStep_eq_viSolSet hQ_ne hQ_cl hQ_conv hν]
  exact convex_fixedPointsOn_of_nonexpansive hQ_conv
    (isNonexpansiveOn_projGradientStep hQ_ne hQ_cl hQ_conv hA hν.le (by linarith))

/-- Under assumptions (A1)–(A3), `commonSolSet Q S A` is closed. -/
theorem isClosed_commonSolSet {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S A : H → H} (hS : IsNonexpansiveOn Q S)
    {ν : ℝ} (hν : 0 < ν) (hA : MonotoneOperator.IsCocoerciveOn Q ν A) :
    IsClosed (commonSolSet Q S A) :=
  (isClosed_fixedPointsOn_of_nonexpansive hQ_cl hS).inter
    (isClosed_viSolSet hQ_ne hQ_cl hQ_conv hν hA)

/-- Under assumptions (A1)–(A3), `commonSolSet Q S A` is convex. -/
theorem convex_commonSolSet {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S A : H → H} (hS : IsNonexpansiveOn Q S)
    {ν : ℝ} (hν : 0 < ν) (hA : MonotoneOperator.IsCocoerciveOn Q ν A) :
    Convex ℝ (commonSolSet Q S A) :=
  (convex_fixedPointsOn_of_nonexpansive hQ_conv hS).inter
    (convex_viSolSet hQ_ne hQ_cl hQ_conv hν hA)

end ProjectionsAndSets

section XuSequenceLemma

/-- **Xu's sequence lemma** (Lemma 2.6): if `(a n)` is a sequence of nonnegative reals satisfying
`a (n + 1) ≤ (1 - γ n) * a n + γ n * r n + δ n` for all `n`, with `γ n ∈ [0, 1]`,
`∑' n, γ n = +∞` (`¬ Summable γ`), `∑' n, |δ n| < +∞` (`Summable (fun n ↦ |δ n|)`), and
`limsup_{n → ∞} r n ≤ 0`, then `a n → 0` as `n → ∞`. -/
theorem tendsto_zero_of_xu_recurrence {a γ r δ : ℕ → ℝ}
    (ha_nonneg : ∀ n, 0 ≤ a n)
    (hγ_mem : ∀ n, γ n ∈ Set.Icc (0 : ℝ) 1)
    (hγ_div : ¬ Summable γ)
    (hδ_sum : Summable (fun n ↦ |δ n|))
    (hr_bdd : IsBoundedUnder (· ≤ ·) atTop r)
    (hr_lim : Filter.limsup r atTop ≤ 0)
    (hrec : ∀ n, a (n + 1) ≤ (1 - γ n) * a n + γ n * r n + δ n) :
    Tendsto a atTop (nhds 0) := by
  have hδ : Summable δ := hδ_sum.of_abs
  let s : ℕ → ℝ := fun n ↦ ∑' k : ℕ, δ (n + k)
  have hs_eq : ∀ n, δ n = s n - s (n + 1) := fun n ↦ by
    have hshift : Summable (fun k ↦ δ (n + k)) := by
      simpa [Nat.add_comm] using (summable_nat_add_iff n).mpr hδ
    have hsplit := hshift.tsum_eq_zero_add
    dsimp [s]
    have h1 : (fun k ↦ δ (n + 1 + k)) = (fun k ↦ δ (n + (k + 1))) := by
      ext k; ring_nf
    rw [hsplit, h1]
    simp
  have hs_repr : ∀ n, s n = (∑' m, δ m) - ∑ k ∈ Finset.range n, δ k := fun n ↦ by
    have hsum := hδ.sum_add_tsum_nat_add n
    have hcomm : (∑' k : ℕ, δ (k + n)) = s n := by
      dsimp [s]; congr 1; ext k; rw [Nat.add_comm]
    linarith
  have hs_tendsto : Tendsto s atTop (nhds 0) := by
    have hpart := hδ.hasSum.tendsto_sum_nat
    have hsub : Tendsto (fun n ↦ (∑' m, δ m) - ∑ k ∈ Finset.range n, δ k) atTop
        (nhds ((∑' m, δ m) - ∑' m, δ m)) := tendsto_const_nhds.sub hpart
    rw [sub_self] at hsub
    simpa [← hs_repr] using hsub
  let e : ℕ → ℝ := fun n ↦ a n + s n
  let β : ℕ → ℝ := fun n ↦ max (r n) 0 + s n
  have he_rec : ∀ n, e (n + 1) ≤ (1 - γ n) * e n + γ n * β n := fun n ↦ by
    have h1 := hrec n
    have h2 := hs_eq n
    have hγ0 : 0 ≤ γ n := (hγ_mem n).1
    have hr_le : r n ≤ max (r n) 0 := le_max_left _ _
    have hmul : γ n * r n ≤ γ n * max (r n) 0 := mul_le_mul_of_nonneg_left hr_le hγ0
    dsimp [e, β]
    nlinarith
  have hmax_nonneg : ∀ n, 0 ≤ max (r n) 0 := fun n ↦ le_max_right _ _
  have hmax_tendsto : Tendsto (fun n ↦ max (r n) 0) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev : ∀ᶠ n in atTop, r n < ε :=
      Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt hr_lim hε) hr_bdd
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hmax_nonneg n)]
    exact max_lt (hN n hn) hε
  have hβ_tendsto : Tendsto β atTop (nhds 0) := by
    simpa [β] using hmax_tendsto.add hs_tendsto
  have he_tendsto : Tendsto e atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have hε4 : 0 < ε / 4 := by linarith
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hβ_tendsto (ε / 4) hε4
    have hβ_le : ∀ n ≥ N₀, β n ≤ ε / 4 := fun n hn ↦ by
      have hdist := hN₀ n hn
      rw [Real.dist_eq, sub_zero] at hdist
      exact (le_abs_self _).trans hdist.le
    have hex_le : ∃ n₁ ≥ N₀, e n₁ ≤ ε / 2 := by
      by_contra! hall
      have hstep : ∀ n ≥ N₀, (ε / 4) * γ n ≤ e n - e (n + 1) := fun n hn ↦ by
        have h1 := he_rec n
        have h2 : ε / 2 ≤ e n := (hall n hn).le
        have h3 : β n ≤ ε / 4 := hβ_le n hn
        have hγ0 : 0 ≤ γ n := (hγ_mem n).1
        have hdiff : ε / 4 ≤ e n - β n := by linarith
        have hmul : (ε / 4) * γ n ≤ γ n * (e n - β n) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hdiff hγ0
        linarith
      have hsum_bound : ∀ m : ℕ,
          (ε / 4) * ∑ k ∈ Finset.range m, γ (N₀ + k) ≤ e N₀ - e (N₀ + m) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, mul_add]
          have hst := hstep (N₀ + m) (Nat.le_add_right N₀ m)
          have heq : N₀ + m + 1 = N₀ + (m + 1) := by omega
          rw [heq] at hst
          linarith
      have he_lower : ∀ n, s n ≤ e n := fun n ↦ by dsimp [e]; linarith [ha_nonneg n]
      have hs_ge : ∃ C : ℝ, ∀ n, C ≤ s n := by
        obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hs_tendsto 1 zero_lt_one
        refine ⟨min (Finset.inf' (Finset.range (M + 1)) ⟨0, Finset.mem_range.mpr (by omega)⟩ s)
          (-1), fun n ↦ ?_⟩
        by_cases hn : n < M + 1
        · exact (min_le_left _ _).trans (Finset.inf'_le s (Finset.mem_range.mpr hn))
        · have hdist := hM n (by omega)
          rw [Real.dist_eq, sub_zero, abs_lt] at hdist
          exact (min_le_right _ _).trans hdist.1.le
      obtain ⟨C, hC⟩ := hs_ge
      have hsum_shift : Summable (fun k ↦ γ (N₀ + k)) := by
        refine summable_of_sum_range_le (fun k ↦ (hγ_mem (N₀ + k)).1)
          (c := (e N₀ - C) / (ε / 4)) fun m ↦ ?_
        rw [le_div_iff₀' hε4]
        exact (hsum_bound m).trans (by linarith [hC (N₀ + m), he_lower (N₀ + m)])
      have hsum_shift' : Summable (fun k ↦ γ (k + N₀)) := by
        simpa [Nat.add_comm] using hsum_shift
      exact hγ_div ((summable_nat_add_iff N₀).mp hsum_shift')
    obtain ⟨n₁, hn₁, he_n₁⟩ := hex_le
    have he_ind : ∀ k : ℕ, e (n₁ + k) ≤ ε / 2 := fun k ↦ by
      induction k with
      | zero => simpa using he_n₁
      | succ k ih =>
        have hge : n₁ + k ≥ N₀ := by omega
        have h1 := he_rec (n₁ + k)
        have hβ := hβ_le (n₁ + k) hge
        have hγ0 : 0 ≤ γ (n₁ + k) := (hγ_mem (n₁ + k)).1
        have hγ1 : γ (n₁ + k) ≤ 1 := (hγ_mem (n₁ + k)).2
        have h1m : 0 ≤ 1 - γ (n₁ + k) := sub_nonneg.mpr hγ1
        have heq : n₁ + (k + 1) = n₁ + k + 1 := by omega
        rw [heq]
        calc e (n₁ + k + 1)
            ≤ (1 - γ (n₁ + k)) * e (n₁ + k) + γ (n₁ + k) * β (n₁ + k) := h1
          _ ≤ (1 - γ (n₁ + k)) * (ε / 2) + γ (n₁ + k) * (ε / 4) := by gcongr
          _ ≤ ε / 2 := by nlinarith
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hs_tendsto (ε / 2) hε2
    refine ⟨max n₁ M, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ((le_max_left n₁ M).trans hn)
    have hupper : e (n₁ + k) ≤ ε / 2 := he_ind k
    have hlower : -(ε / 2) < e (n₁ + k) := by
      have hd := hM (n₁ + k) ((le_max_right n₁ M).trans hn)
      rw [Real.dist_eq, sub_zero, abs_lt] at hd
      dsimp [e]; linarith [ha_nonneg (n₁ + k)]
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith
  have ha_eq : a = fun n ↦ e n - s n := by ext n; dsimp [e]; ring
  rw [ha_eq]
  simpa using he_tendsto.sub hs_tendsto

end XuSequenceLemma

section VariationalSelection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Lemma 2.7**: under assumptions (A1)–(A5), there exists a unique `q* ∈ Ω = commonSolSet Q S A`
solving the variational problem `(VP)`: `⟪f q* - q*, x - q*⟫_ℝ ≤ 0` for all `x ∈ Ω`. Moreover,
`q*` is the unique fixed point of `P_Ω ∘ f` on `Ω`. -/
theorem existsUnique_variationalProblem {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S A f : H → H} (hS : IsNonexpansiveOn Q S)
    {ν : ℝ} (hν : 0 < ν) (hA : MonotoneOperator.IsCocoerciveOn Q ν A)
    {ρ : ℝ} (hf : IsContractionOn Q ρ f)
    (hΩ_ne : (commonSolSet Q S A).Nonempty) :
    ∃! qStar ∈ commonSolSet Q S A,
      ∀ x ∈ commonSolSet Q S A, ⟪f qStar - qStar, x - qStar⟫_ℝ ≤ 0 := by
  set Ω := commonSolSet Q S A
  have hΩ_cl : IsClosed Ω := isClosed_commonSolSet hQ_ne hQ_cl hQ_conv hS hν hA
  have hΩ_conv : Convex ℝ Ω := convex_commonSolSet hQ_ne hQ_cl hQ_conv hS hν hA
  have hΩ_sub : Ω ⊆ Q := fun _ hx ↦ hx.1.1
  have : Nonempty Ω := hΩ_ne.to_subtype
  have : CompleteSpace Ω := hΩ_cl.completeSpace_coe
  let Φ : Ω → Ω := fun x ↦ ⟨projSet Ω hΩ_ne hΩ_cl hΩ_conv (f x.1),
    projSet_mem Ω hΩ_ne hΩ_cl hΩ_conv (f x.1)⟩
  have hΦ_lip : LipschitzWith ⟨ρ, hf.1⟩ Φ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    change dist (projSet Ω hΩ_ne hΩ_cl hΩ_conv (f x.1)) (projSet Ω hΩ_ne hΩ_cl hΩ_conv (f y.1)) ≤
      ρ * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm]
    exact (norm_projSet_sub_le Ω hΩ_ne hΩ_cl hΩ_conv (f x.1) (f y.1)).trans
      (hf.2.2 (hΩ_sub x.2) (hΩ_sub y.2))
  have hΦ_contr : ContractingWith ⟨ρ, hf.1⟩ Φ := ⟨hf.2.1, hΦ_lip⟩
  refine ⟨(hΦ_contr.fixedPoint Φ).1, ⟨(hΦ_contr.fixedPoint Φ).2, ?_⟩, ?_⟩
  · intro x hx
    have hfix : Φ (hΦ_contr.fixedPoint Φ) = hΦ_contr.fixedPoint Φ :=
      hΦ_contr.fixedPoint_isFixedPt
    have heq : (hΦ_contr.fixedPoint Φ).1 =
        projSet Ω hΩ_ne hΩ_cl hΩ_conv (f (hΦ_contr.fixedPoint Φ).1) :=
      (congrArg Subtype.val hfix).symm
    set p := (hΦ_contr.fixedPoint Φ).1
    have hp : ⟪p - f p, p - x⟫_ℝ ≤ 0 := ((eq_projSet_iff hΩ_ne hΩ_cl hΩ_conv).mp heq).2 x hx
    have h1 : f p - p = -(p - f p) := by abel
    have h2 : x - p = -(p - x) := by abel
    rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg]
    exact hp
  · intro y ⟨hyΩ, hyVI⟩
    have hyVI' : ∀ z ∈ Ω, ⟪y - f y, y - z⟫_ℝ ≤ 0 := fun z hz ↦ by
      have h1 : y - f y = -(f y - y) := by abel
      have h2 : y - z = -(z - y) := by abel
      rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg]
      exact hyVI z hz
    have heq : y = projSet Ω hΩ_ne hΩ_cl hΩ_conv (f y) :=
      (eq_projSet_iff hΩ_ne hΩ_cl hΩ_conv).mpr ⟨hyΩ, hyVI'⟩
    have hfix : Function.IsFixedPt Φ ⟨y, hyΩ⟩ := Subtype.ext heq.symm
    exact congrArg Subtype.val (hΦ_contr.fixedPoint_unique hfix)

/-- Canonical unique solution `q* ∈ Ω` of the variational problem `(VP)`. -/
noncomputable def variationalSol {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S A f : H → H} (hS : IsNonexpansiveOn Q S)
    {ν : ℝ} (hν : 0 < ν) (hA : MonotoneOperator.IsCocoerciveOn Q ν A)
    {ρ : ℝ} (hf : IsContractionOn Q ρ f)
    (hΩ_ne : (commonSolSet Q S A).Nonempty) : H :=
  (existsUnique_variationalProblem hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne).choose

/-- `variationalSol` belongs to `commonSolSet Q S A`. -/
theorem variationalSol_mem {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S A f : H → H} (hS : IsNonexpansiveOn Q S)
    {ν : ℝ} (hν : 0 < ν) (hA : MonotoneOperator.IsCocoerciveOn Q ν A)
    {ρ : ℝ} (hf : IsContractionOn Q ρ f)
    (hΩ_ne : (commonSolSet Q S A).Nonempty) :
    variationalSol hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne ∈ commonSolSet Q S A :=
  (existsUnique_variationalProblem hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne).choose_spec.1.1

/-- `variationalSol` satisfies the variational inequality `(VP)` on `commonSolSet Q S A`. -/
theorem variationalSol_spec {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S A f : H → H} (hS : IsNonexpansiveOn Q S)
    {ν : ℝ} (hν : 0 < ν) (hA : MonotoneOperator.IsCocoerciveOn Q ν A)
    {ρ : ℝ} (hf : IsContractionOn Q ρ f)
    (hΩ_ne : (commonSolSet Q S A).Nonempty) {x : H} (hx : x ∈ commonSolSet Q S A) :
    ⟪f (variationalSol hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne) -
        variationalSol hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne,
      x - variationalSol hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne⟫_ℝ ≤ 0 :=
  (existsUnique_variationalProblem hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne).choose_spec.1.2 x hx

/-- Uniqueness of `variationalSol` among all solutions of `(VP)`. -/
theorem variationalSol_unique {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S A f : H → H} (hS : IsNonexpansiveOn Q S)
    {ν : ℝ} (hν : 0 < ν) (hA : MonotoneOperator.IsCocoerciveOn Q ν A)
    {ρ : ℝ} (hf : IsContractionOn Q ρ f)
    (hΩ_ne : (commonSolSet Q S A).Nonempty) {y : H}
    (hyΩ : y ∈ commonSolSet Q S A)
    (hyVI : ∀ x ∈ commonSolSet Q S A, ⟪f y - y, x - y⟫_ℝ ≤ 0) :
    y = variationalSol hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne :=
  (existsUnique_variationalProblem hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne).choose_spec.2 y
    ⟨hyΩ, hyVI⟩

/-- Fixed-point equation `q* = P_Ω(f q*)` for `variationalSol`. -/
theorem variationalSol_eq_projSet {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S A f : H → H} (hS : IsNonexpansiveOn Q S)
    {ν : ℝ} (hν : 0 < ν) (hA : MonotoneOperator.IsCocoerciveOn Q ν A)
    {ρ : ℝ} (hf : IsContractionOn Q ρ f)
    (hΩ_ne : (commonSolSet Q S A).Nonempty) :
    variationalSol hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne =
      projSet (commonSolSet Q S A) hΩ_ne
        (isClosed_commonSolSet hQ_ne hQ_cl hQ_conv hS hν hA)
        (convex_commonSolSet hQ_ne hQ_cl hQ_conv hS hν hA)
        (f (variationalSol hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne)) := by
  refine (eq_projSet_iff hΩ_ne
    (isClosed_commonSolSet hQ_ne hQ_cl hQ_conv hS hν hA)
    (convex_commonSolSet hQ_ne hQ_cl hQ_conv hS hν hA)).mpr
    ⟨variationalSol_mem hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne, fun x hx ↦ ?_⟩
  set qStar := variationalSol hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne
  have h1 : qStar - f qStar = -(f qStar - qStar) := by abel
  have h2 : qStar - x = -(x - qStar) := by abel
  rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg]
  exact variationalSol_spec hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne hx

/-- Any fixed point `y ∈ commonSolSet Q S A` of `P_Ω ∘ f` equals `variationalSol`. -/
theorem variationalSol_eq_of_eq_projSet {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S A f : H → H} (hS : IsNonexpansiveOn Q S)
    {ν : ℝ} (hν : 0 < ν) (hA : MonotoneOperator.IsCocoerciveOn Q ν A)
    {ρ : ℝ} (hf : IsContractionOn Q ρ f)
    (hΩ_ne : (commonSolSet Q S A).Nonempty) {y : H}
    (hyΩ : y ∈ commonSolSet Q S A)
    (hy_eq : y = projSet (commonSolSet Q S A) hΩ_ne
      (isClosed_commonSolSet hQ_ne hQ_cl hQ_conv hS hν hA)
      (convex_commonSolSet hQ_ne hQ_cl hQ_conv hS hν hA) (f y)) :
    y = variationalSol hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne := by
  refine variationalSol_unique hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne hyΩ fun x hx ↦ ?_
  have hy := ((eq_projSet_iff hΩ_ne
    (isClosed_commonSolSet hQ_ne hQ_cl hQ_conv hS hν hA)
    (convex_commonSolSet hQ_ne hQ_cl hQ_conv hS hν hA)).mp hy_eq).2 x hx
  have h1 : f y - y = -(y - f y) := by abel
  have h2 : x - y = -(y - x) := by abel
  rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg]
  exact hy

/-- Existence and uniqueness of the fixed point of `P_Ω ∘ f` on `commonSolSet Q S A`
(Lemma 2.7). -/
theorem existsUnique_fixedPt_projSet_comp {Q : Set H} (hQ_ne : Q.Nonempty) (hQ_cl : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {S A f : H → H} (hS : IsNonexpansiveOn Q S)
    {ν : ℝ} (hν : 0 < ν) (hA : MonotoneOperator.IsCocoerciveOn Q ν A)
    {ρ : ℝ} (hf : IsContractionOn Q ρ f)
    (hΩ_ne : (commonSolSet Q S A).Nonempty) :
    ∃! qStar ∈ commonSolSet Q S A,
      qStar = projSet (commonSolSet Q S A) hΩ_ne
        (isClosed_commonSolSet hQ_ne hQ_cl hQ_conv hS hν hA)
        (convex_commonSolSet hQ_ne hQ_cl hQ_conv hS hν hA) (f qStar) :=
  ⟨variationalSol hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne,
    ⟨variationalSol_mem hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne,
      variationalSol_eq_projSet hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne⟩,
    fun _ ⟨hyΩ, hy_eq⟩ ↦
      variationalSol_eq_of_eq_projSet hQ_ne hQ_cl hQ_conv hS hν hA hf hΩ_ne hyΩ hy_eq⟩

end VariationalSelection

end Papers.arxiv_2209_10202
