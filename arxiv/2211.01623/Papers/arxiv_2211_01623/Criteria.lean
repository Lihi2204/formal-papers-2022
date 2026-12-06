module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Azimi, I. Akbarbaglu, M. Asadipour,
   "Convex-Cyclic Weighted Translations On Locally Compact Groups", arXiv:2211.01623,
   https://arxiv.org/abs/2211.01623. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
public import PaperLib.Dynamics.LinearDynamics.ConvexCyclicity
public import PaperLib.MeasureTheory.Group.WeightedTranslation
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Operator-Theoretic Criteria and Diagonal Compact-Support Density

This module establishes the operator-theoretic convex-cyclicity and convex-transitivity criteria,
high-degree and shifted convex polynomial approximation lemmas, dual point spectrum density
equivalences, aperiodic compact escape, and a diagonal compact-support $L^\infty$-decay selection
lemma on $L^p(G, \vartheta)$ used in the formalization of M. R. Azimi, I. Akbarbaglu, and
M. Asadipour, *Convex-Cyclic Weighted Translations On Locally Compact Groups* (`arXiv:2211.01623`),
formalized in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2211_01623.not_bddAbove_range_iff_forall_exists_gt`: characterization of
  unboundedness above for real sequences in terms of strict upper-bound witnesses.
- `Papers.arxiv_2211_01623.hahnBanach_convexCyclic`: Bermúdez--Bonilla--Feldman Hahn--Banach
  dual characterization of convex-cyclic vectors.
- `Papers.arxiv_2211_01623.convexTransitive_criterion`: Rezaei's dense-subset criterion for
  convex-transitivity and convex-cyclicity on separable complex Banach spaces.
- `Papers.arxiv_2211_01623.exists_convexPolynomial_deg_gt_norm_sub_lt`: high-degree convex
  polynomial approximation for convex-cyclic vectors.
- `Papers.arxiv_2211_01623.not_exists_convexPolynomial_forall_norm_sub_lt`,
  `Papers.arxiv_2211_01623.not_exists_convexPolynomial_deg_gt_forall_norm_sub_lt`: disproofs on
  every nontrivial complex normed space of the reversed-quantifier statement.
- `Papers.arxiv_2211_01623.exists_convexPolynomial_shifted_norm_sub_lt`: Feldman's shifted
  convex polynomial approximation lemma.
- `Papers.arxiv_2211_01623.dense_convexCyclicVectors_of_empty_dual_pointSpectrum`,
  `Papers.arxiv_2211_01623.isConvexTransitive_iff_isConvexCyclic_of_empty_dual_pointSpectrum`:
  density of convex-cyclic vectors and equivalence between convex-transitivity and
  convex-cyclicity when the dual point spectrum is empty.
- `Papers.arxiv_2211_01623.aperiodic_compact_disjoint_pow`: Chen--Chu compact escape lemma for
  aperiodic elements in locally compact Hausdorff topological groups.
- `Papers.arxiv_2211_01623.exists_seq_dense_compactSupport_tendsto`: diagonal subsequence and
  countable dense compactly supported approximation helper on $L^p(G, \vartheta)$.

## Source correspondence

Corresponds to `main.tex` (Section 1 and Section 2):

- Hahn--Banach characterization for convex-cyclicity (Section 1): `hahnBanach_convexCyclic`,
  `not_bddAbove_range_iff_forall_exists_gt`.
- Convex-transitive criterion theorem (Section 2): `convexTransitive_criterion`.
- Lemma 2.2 (high-degree convex polynomial approximation, `main.tex:417-423`):
  `exists_convexPolynomial_deg_gt_norm_sub_lt` (sharp form), together with
  `not_exists_convexPolynomial_forall_norm_sub_lt` and
  `not_exists_convexPolynomial_deg_gt_forall_norm_sub_lt`.
- Shifted convex polynomial approximation (proof of Theorem 2.3, citing
  `[Feldman, Cor. 2.2]`): `exists_convexPolynomial_shifted_norm_sub_lt`.
- Density of convex-cyclic vectors and equivalence of convex-transitivity with convex-cyclicity
  when $\sigma_p(T^*) = \emptyset$ (Section 1 and proofs of Theorem 2.1 and Theorem 2.3, citing
  `[Re, Thm. 3.5 & Thm. 3.9]`): `dense_convexCyclicVectors_of_empty_dual_pointSpectrum`,
  `isConvexTransitive_iff_isConvexCyclic_of_empty_dual_pointSpectrum`.
- Aperiodic compact escape (proof of Theorem 2.3, citing `[Chen2, Lem. 2.1]`):
  `aperiodic_compact_disjoint_pow`.

## Formalization Notes

- **Quantifier order in Lemma 2.2 (`main.tex:417-423`)**: The statement of
  Lemma 2.2 places "for every $x \in X$" after "Then there is a convex polynomial
  $P_k(t) := a_0 + a_1 t + \cdots + a_k t^k$, $a_k > 0$ such that $k > N_0$ and
  $\Vert P_k(T)(x_0) - x \Vert < \varepsilon$", whereas the proof (`main.tex:431-443`)
  fixes $x \in X$ first and chooses $Q_m$ (and hence $P_k$) depending on $x$. Under the literal
  quantifier order ($\exists P_k,\, \forall x$), the statement fails on every nontrivial complex
  normed space for every $\varepsilon > 0$ (disproved in
  `not_exists_convexPolynomial_forall_norm_sub_lt` and
  `not_exists_convexPolynomial_deg_gt_forall_norm_sub_lt`), while the intended quantifier order
  ($\forall x,\, \exists P_k$) holds (proved in `exists_convexPolynomial_deg_gt_norm_sub_lt`).
- **Banach hypothesis in Hahn--Banach characterization (`main.tex`, lines 164--169)**: The
  Hahn--Banach characterization of convex-cyclic vectors does not require completeness of $X$ and
  holds on arbitrary complex normed spaces (`hahnBanach_convexCyclic`).
- **Group and right-invariance hypotheses in diagonal compact-support selection**: The diagonal
  compact-support $L^\infty$-decay selection helper (`exists_seq_dense_compactSupport_tendsto`)
  depends only on the second-countable locally compact Hausdorff regular $\sigma$-finite Borel
  measure structure and does not require a group law or right invariance.
-/

public section

namespace Papers.arxiv_2211_01623

open Filter MeasureTheory Polynomial
open scoped ENNReal NNReal Topology

/-! ### 1. Hahn--Banach Characterization for Convex-Cyclicity -/

section HahnBanachCharacterization

/-- A real sequence `u : ℕ → ℝ` fails to be bounded above if and only if for every real threshold
`M : ℝ`, there exists an index `n : ℕ` with `M < u n`. -/
theorem not_bddAbove_range_iff_forall_exists_gt (u : ℕ → ℝ) :
    ¬ BddAbove (Set.range u) ↔ ∀ M : ℝ, ∃ n : ℕ, M < u n := by
  simp only [BddAbove, upperBounds, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq, not_forall,
    not_le]

/-- **Hahn--Banach characterization for convex-cyclicity**: a vector `x` in a complex normed space
`X` is convex-cyclic for a continuous linear operator `T : X →L[ℂ] X` if and only if for every
nonzero continuous linear functional `Λ : StrongDual ℂ X`, the real sequence
`n ↦ Complex.re (Λ ((T ^ n) x))` is not bounded above. -/
theorem hahnBanach_convexCyclic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (x : X) :
    Dynamics.IsConvexCyclicVector T x ↔
      ∀ Λ : StrongDual ℂ X, Λ ≠ 0 →
        ¬ BddAbove (Set.range fun n : ℕ ↦ Complex.re (Λ ((T ^ n) x))) := by
  simpa using Dynamics.isConvexCyclicVector_iff_forall_re_clm_not_bddAbove T x

end HahnBanachCharacterization

/-! ### 2. Convex-Transitive Criterion -/

section ConvexTransitiveCriterion

/-- **Convex-transitive criterion**: let `X` be a separable complex Banach space, `T : X →L[ℂ] X`,
and `Y, Z ⊆ X` dense subsets such that for every `y ∈ Y` and `z ∈ Z`, there exist a sequence of
convex polynomials `P : ℕ → ℝ[X]` and maps `S : ℕ → X → X` with
`Dynamics.evalRealPoly (P k) T y → 0`, `S k z → 0`, and
`Dynamics.evalRealPoly (P k) T (S k z) → z` as `k → ∞`. Then `T` is both convex-transitive and
convex-cyclic. -/
theorem convexTransitive_criterion {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (T : X →L[ℂ] X)
    {Y Z : Set X} (hY : Dense Y) (hZ : Dense Z)
    (hcrit : ∀ y ∈ Y, ∀ z ∈ Z, ∃ (P : ℕ → ℝ[X]) (S : ℕ → X → X),
      (∀ k : ℕ, Dynamics.IsConvexPolynomial (P k)) ∧
      Tendsto (fun k : ℕ ↦ Dynamics.evalRealPoly (P k) T y) atTop (nhds 0) ∧
      Tendsto (fun k : ℕ ↦ S k z) atTop (nhds 0) ∧
      Tendsto (fun k : ℕ ↦ Dynamics.evalRealPoly (P k) T (S k z)) atTop (nhds z)) :
    Dynamics.IsConvexTransitive T ∧ Dynamics.IsConvexCyclic T := by
  have hct : Dynamics.IsConvexTransitive T := by
    rw [Dynamics.isConvexTransitive_iff]
    intro U V hU hUne hV hVne
    obtain ⟨y, hyU, hyY⟩ := hY.inter_open_nonempty U hU hUne
    obtain ⟨z, hzV, hzZ⟩ := hZ.inter_open_nonempty V hV hVne
    obtain ⟨P, S, hP, hTy, hSz, hTS⟩ := hcrit y hyY z hzZ
    have hlimU : Tendsto (fun k : ℕ ↦ y + S k z) atTop (nhds y) := by
      simpa only [add_zero] using tendsto_const_nhds.add hSz
    have hlimV : Tendsto (fun k : ℕ ↦ Dynamics.evalRealPoly (P k) T (y + S k z))
        atTop (nhds z) := by
      simpa only [zero_add] using (hTy.add hTS).congr
        fun k ↦ (map_add (Dynamics.evalRealPoly (P k) T) y (S k z)).symm
    obtain ⟨k, hkU, hkV⟩ :=
      ((hlimU.eventually (hU.mem_nhds hyU)).and (hlimV.eventually (hV.mem_nhds hzV))).exists
    exact ⟨P k, hP k, Dynamics.evalRealPoly (P k) T (y + S k z), ⟨y + S k z, hkU, rfl⟩, hkV⟩
  exact ⟨hct, hct.isConvexCyclic⟩

end ConvexTransitiveCriterion

/-! ### 3. High-Degree and Shifted Convex Polynomial Approximation -/

section ConvexPolynomialApproximation

/-- **High-degree convex polynomial approximation**: if `x₀` is a convex-cyclic vector for
`T : X →L[ℂ] X`, then for every `ε > 0`, `N₀ : ℕ`, and `x : X`, there exists a convex polynomial
`P : ℝ[X]` with `N₀ < P.natDegree` and `‖Dynamics.evalRealPoly P T x₀ - x‖ < ε`. -/
theorem exists_convexPolynomial_deg_gt_norm_sub_lt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X} {x₀ : X}
    (hx₀ : Dynamics.IsConvexCyclicVector T x₀) {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ) (x : X) :
    ∃ P : ℝ[X], Dynamics.IsConvexPolynomial P ∧ N₀ < P.natDegree ∧
      ‖Dynamics.evalRealPoly P T x₀ - x‖ < ε :=
  hx₀.exists_convexPolynomial_deg_gt_norm_sub_lt N₀ x hε

/-- **Quantifier-order disproof for uniform convex polynomial approximation**: on any nontrivial
complex normed space `X`, for any `T : X →L[ℂ] X` and `x₀ : X`, and for every `ε > 0`, there does
not exist a single convex polynomial `P : ℝ[X]` approximating every `x : X` within `ε`. -/
theorem not_exists_convexPolynomial_forall_norm_sub_lt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [Nontrivial X] (T : X →L[ℂ] X) (x₀ : X) {ε : ℝ} (hε0 : 0 < ε) :
    ¬ ∃ P : ℝ[X], Dynamics.IsConvexPolynomial P ∧
      ∀ x : X, ‖Dynamics.evalRealPoly P T x₀ - x‖ < ε := by
  rintro ⟨P, _, hx⟩
  obtain ⟨z, hz⟩ := exists_ne (0 : X)
  have hz_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  let c : ℝ := 2 * ε + 1
  have hc_pos : 0 < c := by dsimp [c]; linarith
  let x₁ : X := ((c * ‖z‖⁻¹ : ℝ) : ℂ) • z
  have hx₁_norm : ‖x₁‖ = c := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc,
      inv_mul_cancel₀ hz_ne, mul_one]
  have h0 : ‖Dynamics.evalRealPoly P T x₀‖ < ε := by
    simpa only [sub_zero] using hx 0
  have h1 : ‖Dynamics.evalRealPoly P T x₀ - x₁‖ < ε := hx x₁
  have htri : c ≤ ‖Dynamics.evalRealPoly P T x₀‖ + ‖Dynamics.evalRealPoly P T x₀ - x₁‖ := by
    calc
      c = ‖x₁‖ := hx₁_norm.symm
      _ = ‖Dynamics.evalRealPoly P T x₀ - (Dynamics.evalRealPoly P T x₀ - x₁)‖ := by
        rw [sub_sub_cancel]
      _ ≤ ‖Dynamics.evalRealPoly P T x₀‖ + ‖Dynamics.evalRealPoly P T x₀ - x₁‖ :=
        norm_sub_le _ _
  have hlt : ε + ε < c := by dsimp [c]; linarith
  linarith

/-- **Quantifier-order disproof with degree bound**: on any nontrivial complex normed space `X`,
for any `T : X →L[ℂ] X`, `x₀ : X`, and `N₀ : ℕ`, and for every `ε > 0`, there does not exist a
single convex polynomial `P : ℝ[X]` with `N₀ < P.natDegree` approximating every `x : X` within
`ε`. -/
theorem not_exists_convexPolynomial_deg_gt_forall_norm_sub_lt {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X]
    (T : X →L[ℂ] X) (x₀ : X) (N₀ : ℕ) {ε : ℝ} (hε0 : 0 < ε) :
    ¬ ∃ P : ℝ[X], Dynamics.IsConvexPolynomial P ∧ N₀ < P.natDegree ∧
      ∀ x : X, ‖Dynamics.evalRealPoly P T x₀ - x‖ < ε := by
  rintro ⟨P, hP, _, hx⟩
  exact not_exists_convexPolynomial_forall_norm_sub_lt T x₀ hε0 ⟨P, hP, hx⟩

/-- **Shifted convex polynomial approximation**: if `x₀` is a convex-cyclic vector for
`T : X →L[ℂ] X`, then for every `N₀ : ℕ`, `x : X`, and `ε > 0`, there exists a convex polynomial
`Q : ℝ[X]` such that `‖Dynamics.evalRealPoly (Polynomial.X ^ N₀ * Q) T x₀ - x‖ < ε`. -/
theorem exists_convexPolynomial_shifted_norm_sub_lt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X} {x₀ : X}
    (hx₀ : Dynamics.IsConvexCyclicVector T x₀) (N₀ : ℕ) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℝ[X], Dynamics.IsConvexPolynomial Q ∧
      ‖Dynamics.evalRealPoly (Polynomial.X ^ N₀ * Q) T x₀ - x‖ < ε :=
  hx₀.exists_convexPolynomial_X_pow_mul_norm_sub_lt N₀ x hε

end ConvexPolynomialApproximation

/-! ### 4. Empty Dual Point Spectrum and Aperiodic Compact Escape -/

section DualSpectrumAndEscape

/-- **Density of convex-cyclic vectors under empty dual point spectrum**: if `T : X →L[ℂ] X` is
convex-cyclic on a complex normed space `X` and the adjoint operator has empty point spectrum, then
`{x : X | Dynamics.IsConvexCyclicVector T x}` is dense in `X`. -/
theorem dense_convexCyclicVectors_of_empty_dual_pointSpectrum {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {T : X →L[ℂ] X}
    (hT : Dynamics.IsConvexCyclic T)
    (hspec : ∀ μ : ℂ, Function.Injective
      (μ • ContinuousLinearMap.id ℂ (StrongDual ℂ X) -
        (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X))) :
    Dense {x : X | Dynamics.IsConvexCyclicVector T x} :=
  hT.dense_convexCyclicVectors_of_empty_dual_pointSpectrum hspec

/-- **Equivalence of convex-transitivity and convex-cyclicity under empty dual point spectrum**:
on a separable complex Banach space `X`, if the adjoint of `T : X →L[ℂ] X` has empty point
spectrum, then `Dynamics.IsConvexTransitive T ↔ Dynamics.IsConvexCyclic T`. -/
theorem isConvexTransitive_iff_isConvexCyclic_of_empty_dual_pointSpectrum {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] {T : X →L[ℂ] X}
    (hspec : ∀ μ : ℂ, Function.Injective
      (μ • ContinuousLinearMap.id ℂ (StrongDual ℂ X) -
        (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X))) :
    Dynamics.IsConvexTransitive T ↔ Dynamics.IsConvexCyclic T := by
  refine ⟨fun hCT ↦ hCT.isConvexCyclic, fun hCC ↦ ?_⟩
  rw [Dynamics.isConvexTransitive_iff]
  intro U V hU hUne hV hVne
  have hdense := dense_convexCyclicVectors_of_empty_dual_pointSpectrum hCC hspec
  obtain ⟨x, hxU, hxCC⟩ := hdense.inter_open_nonempty U hU hUne
  rw [Set.mem_ofPred_eq, Dynamics.isConvexCyclicVector_iff] at hxCC
  obtain ⟨y, hyV, P, hP, rfl⟩ := hxCC.inter_open_nonempty V hV hVne
  exact ⟨P, hP, Dynamics.evalRealPoly P T x, ⟨x, hxU, rfl⟩, hyV⟩

/-- **Aperiodic compact escape**: on a locally compact Hausdorff topological group `G`, if `g` is
an aperiodic element and `K` is compact, then `K` is disjoint from both `K * {g ^ n}` and
`K * {(g ^ n)⁻¹}` for all sufficiently large `n : ℕ`. -/
theorem aperiodic_compact_disjoint_pow {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] {g : G}
    (hg : MeasureTheory.IsAperiodicElement G g) {K : Set G} (hK : IsCompact K) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ < n →
      Disjoint K ((fun x : G ↦ x * g ^ n) '' K) ∧
        Disjoint K ((fun x : G ↦ x * (g ^ n)⁻¹) '' K) :=
  MeasureTheory.exists_nat_lt_disjoint_mul_pow_and_inv_pow_of_isCompact_of_isAperiodicElement
    hg hK

end DualSpectrumAndEscape

/-! ### 5. Diagonal Compact-Support Density Helper on $L^p(G, \vartheta)$ -/

section DiagonalCompactSupport

private lemma eLpNorm_top_indicator_le_of_bound {G : Type*} [MeasurableSpace G] (ϑ : Measure G)
    {u : G → ℝ} (hu : AEStronglyMeasurable u ϑ) {F : Set G} (hF : MeasurableSet F)
    {M : ℝ} (hbound : ∀ᵐ x ∂ϑ, x ∈ F → ‖u x‖ ≤ M) :
    eLpNorm (F.indicator u) ∞ ϑ ≤ ENNReal.ofReal M := by
  rw [eLpNorm_exponent_top (hu.indicator hF)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [hbound] with x hx
  by_cases hxF : x ∈ F
  · rw [Set.indicator_of_mem hxF, Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (hx hxF)
  · rw [Set.indicator_of_notMem hxF, eNorm_zero]
    exact bot_le

private lemma exists_compact_bounded_subset {G : Type*} [TopologicalSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (ϑ : Measure G) [ϑ.Regular]
    {K : Set G} (hK : IsCompact K) {u₁ u₂ : G → ℝ}
    (hu₁ : AEStronglyMeasurable u₁ ϑ) (hu₂ : AEStronglyMeasurable u₂ ϑ)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (F : Set G) (M : ℝ), F ⊆ K ∧ IsCompact F ∧ ϑ (K \ F) < δ ∧
      (∀ᵐ x ∂ϑ, x ∈ F → ‖u₁ x‖ ≤ M) ∧ (∀ᵐ x ∂ϑ, x ∈ F → ‖u₂ x‖ ≤ M) := by
  let v₁ : G → ℝ := hu₁.mk u₁
  let v₂ : G → ℝ := hu₂.mk u₂
  have hv₁_sm : StronglyMeasurable v₁ := hu₁.stronglyMeasurable_mk
  have hv₂_sm : StronglyMeasurable v₂ := hu₂.stronglyMeasurable_mk
  let A : ℕ → Set G := fun M ↦ {x ∈ K | ‖v₁ x‖ ≤ M ∧ ‖v₂ x‖ ≤ M}
  have hA_meas : ∀ M : ℕ, MeasurableSet (A M) := fun M ↦
    hK.isClosed.measurableSet.inter
      ((measurableSet_le hv₁_sm.measurable.norm measurable_const).inter
        (measurableSet_le hv₂_sm.measurable.norm measurable_const))
  have hA_anti : Antitone fun M : ℕ ↦ K \ A M := fun M₁ M₂ hM ↦
    Set.sdiff_subset_sdiff_right fun x ⟨hxK, hx1, hx2⟩ ↦
      ⟨hxK, hx1.trans (Nat.cast_le.mpr hM), hx2.trans (Nat.cast_le.mpr hM)⟩
  have hA_inter : (⋂ M : ℕ, K \ A M) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_forall,
      not_and, not_not, A, Set.mem_ofPred_eq]
    obtain ⟨M, hM⟩ := exists_nat_ge (max ‖v₁ x‖ ‖v₂ x‖)
    exact ⟨M, fun hxK ↦ ⟨hxK, (le_max_left _ _).trans hM, (le_max_right _ _).trans hM⟩⟩
  have hA_fin : ϑ (K \ A 0) ≠ ∞ :=
    ((measure_mono Set.sdiff_subset).trans_lt hK.measure_lt_top).ne
  have hlim : Tendsto (fun M : ℕ ↦ ϑ (K \ A M)) atTop (nhds 0) := by
    have h : Tendsto (fun M : ℕ ↦ ϑ (K \ A M)) atTop (nhds (ϑ (⋂ M : ℕ, K \ A M))) :=
      tendsto_measure_iInter_atTop (fun M ↦ (hK.isClosed.measurableSet.diff
        (hA_meas M)).nullMeasurableSet) hA_anti ⟨0, hA_fin⟩
    simpa only [hA_inter, measure_empty] using h
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨M, hM_lt⟩ := (hlim.eventually (eventually_lt_nhds hδ2)).exists
  have hAM_sub : A M ⊆ K := fun _ hx ↦ hx.1
  have hAM_fin : ϑ (A M) ≠ ∞ := ((measure_mono hAM_sub).trans_lt hK.measure_lt_top).ne
  obtain ⟨F, hFA, hF_comp, _, hF_lt⟩ :=
    (hA_meas M).exists_isCompact_isClosed_sdiff_lt hAM_fin hδ2.ne'
  refine ⟨F, (M : ℝ), hFA.trans hAM_sub, hF_comp, ?_, ?_, ?_⟩
  · have hsub : K \ F ⊆ (K \ A M) ∪ (A M \ F) := fun x ⟨hxK, hxF⟩ ↦ by
      by_cases hxA : x ∈ A M
      · exact Or.inr ⟨hxA, hxF⟩
      · exact Or.inl ⟨hxK, hxA⟩
    calc
      ϑ (K \ F) ≤ ϑ ((K \ A M) ∪ (A M \ F)) := measure_mono hsub
      _ ≤ ϑ (K \ A M) + ϑ (A M \ F) := measure_union_le _ _
      _ < δ / 2 + δ / 2 := ENNReal.add_lt_add hM_lt hF_lt
      _ = δ := ENNReal.add_halves δ
  · filter_upwards [hu₁.ae_eq_mk] with x hx1 hxF
    rw [hx1]
    exact (hFA hxF).2.1
  · filter_upwards [hu₂.ae_eq_mk] with x hx2 hxF
    rw [hx2]
    exact (hFA hxF).2.2

private lemma exists_step_subset_eLpNorm_lt {G : Type*} [TopologicalSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (ϑ : Measure G) [ϑ.Regular]
    {u₁ u₂ : ℕ → G → ℝ}
    (hu₁ : ∀ n : ℕ, AEStronglyMeasurable (u₁ n) ϑ)
    (hu₂ : ∀ n : ℕ, AEStronglyMeasurable (u₂ n) ϑ)
    (hK : ∀ K : Set G, IsCompact K → 0 < ϑ K →
      ∃ (n : ℕ → ℕ) (B : ℕ → Set G),
        StrictMono n ∧ (∀ k : ℕ, B k ⊆ K ∧ MeasurableSet (B k)) ∧
        Tendsto (fun k : ℕ ↦ ϑ (K \ B k)) atTop (nhds 0) ∧
        Tendsto (fun k : ℕ ↦ eLpNorm ((B k).indicator (u₁ (n k))) ∞ ϑ) atTop (nhds 0) ∧
        Tendsto (fun k : ℕ ↦ eLpNorm ((B k).indicator (u₂ (n k))) ∞ ϑ) atTop (nhds 0))
    {K : Set G} (hK_comp : IsCompact K) {ε : ℝ} (hε : 0 < ε) (prev : ℕ) :
    ∃ p : ℕ × Set G, prev ≤ p.1 ∧ p.2 ⊆ K ∧ MeasurableSet p.2 ∧
      ϑ (K \ p.2) < ENNReal.ofReal ε ∧
      eLpNorm (p.2.indicator (u₁ p.1)) ∞ ϑ < ENNReal.ofReal ε ∧
      eLpNorm (p.2.indicator (u₂ p.1)) ∞ ϑ < ENNReal.ofReal ε := by
  classical
  have hε_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  by_cases hK_small : ϑ K < ENNReal.ofReal ε
  · refine ⟨(prev, ∅), le_rfl, Set.empty_subset K, MeasurableSet.empty, ?_, ?_, ?_⟩
    · simpa using hK_small
    · simpa using hε_pos
    · simpa using hε_pos
  · push Not at hK_small
    have hstep_m : ∀ m : ℕ, ∃ (F : Set G) (M : ℝ), F ⊆ K ∧ IsCompact F ∧
        ϑ (K \ F) < ENNReal.ofReal (ε / 4) * (1 / 2 : ℝ≥0∞) ^ m ∧
        (∀ᵐ x ∂ϑ, x ∈ F → ‖u₁ m x‖ ≤ M) ∧ (∀ᵐ x ∂ϑ, x ∈ F → ‖u₂ m x‖ ≤ M) := by
      intro m
      have hδm : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) * (1 / 2 : ℝ≥0∞) ^ m :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          (pow_ne_zero m (by norm_num))
      exact exists_compact_bounded_subset ϑ hK_comp (hu₁ m) (hu₂ m) hδm
    choose F _ hFK hF_comp hF_meas _ _ using hstep_m
    let K_good : Set G := K ∩ ⋂ m : ℕ, F m
    have hKg_comp : IsCompact K_good :=
      hK_comp.inter_right (isClosed_iInter fun m ↦ (hF_comp m).isClosed)
    have hKg_diff : ϑ (K \ K_good) ≤ ENNReal.ofReal (ε / 2) := by
      have hsub : K \ K_good ⊆ ⋃ m : ℕ, K \ F m := fun x ⟨hxK, hxKg⟩ ↦ by
        simp only [K_good, Set.mem_inter_iff, Set.mem_iInter, not_and, not_forall] at hxKg
        obtain ⟨m, hm⟩ := hxKg hxK
        exact Set.mem_iUnion.mpr ⟨m, hxK, hm⟩
      have hgeom : (∑' m : ℕ, ENNReal.ofReal (ε / 4) * (1 / 2 : ℝ≥0∞) ^ m) =
          ENNReal.ofReal (ε / 2) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
          show (1 - (1 / 2 : ℝ≥0∞))⁻¹ = ENNReal.ofReal 2 by
            rw [ENNReal.ofReal_ofNat]
            norm_num,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      calc
        ϑ (K \ K_good) ≤ ϑ (⋃ m : ℕ, K \ F m) := measure_mono hsub
        _ ≤ ∑' m : ℕ, ϑ (K \ F m) := measure_iUnion_le _
        _ ≤ ∑' m : ℕ, ENNReal.ofReal (ε / 4) * (1 / 2 : ℝ≥0∞) ^ m :=
          tsum_le_tsum fun m ↦ (hF_meas m).le
        _ = ENNReal.ofReal (ε / 2) := hgeom
    have hKg_pos : 0 < ϑ K_good := by
      have hle : ENNReal.ofReal ε ≤ ϑ K_good + ENNReal.ofReal (ε / 2) := by
        calc
          ENNReal.ofReal ε ≤ ϑ K := hK_small
          _ ≤ ϑ K_good + ϑ (K \ K_good) := by
            have hcov : K ⊆ K_good ∪ (K \ K_good) := fun x hxK ↦ by
              by_cases hx : x ∈ K_good
              · exact Or.inl hx
              · exact Or.inr ⟨hxK, hx⟩
            exact (measure_mono hcov).trans (measure_union_le _ _)
          _ ≤ ϑ K_good + ENNReal.ofReal (ε / 2) := add_le_add_right hKg_diff _
      have hlt : ENNReal.ofReal (ε / 2) < ENNReal.ofReal ε :=
        (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)
      by_contra h0
      rw [not_lt, nonpos_iff_eq_zero] at h0
      rw [h0, zero_add] at hle
      exact (hlt.trans_le hle).false
    obtain ⟨n, B, hn_mono, hB_sub, hB_meas_lim, hB_u1, hB_u2⟩ := hK K_good hKg_comp hKg_pos
    have hev_n : ∀ᶠ k : ℕ in atTop, prev ≤ n k :=
      hn_mono.tendsto_atTop.eventually (eventually_ge_atTop prev)
    have hev_m : ∀ᶠ k : ℕ in atTop, ϑ (K_good \ B k) < ENNReal.ofReal (ε / 2) :=
      hB_meas_lim.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
    have hev_1 : ∀ᶠ k : ℕ in atTop,
        eLpNorm ((B k).indicator (u₁ (n k))) ∞ ϑ < ENNReal.ofReal ε :=
      hB_u1.eventually (eventually_lt_nhds hε_pos)
    have hev_2 : ∀ᶠ k : ℕ in atTop,
        eLpNorm ((B k).indicator (u₂ (n k))) ∞ ϑ < ENNReal.ofReal ε :=
      hB_u2.eventually (eventually_lt_nhds hε_pos)
    obtain ⟨k, ⟨⟨⟨hk_prev, hk_m⟩, hk_1⟩, hk_2⟩⟩ :=
      (((hev_n.and hev_m).and hev_1).and hev_2).exists
    have hKg_diff_ne : ϑ (K \ K_good) ≠ ∞ :=
      ((measure_mono Set.sdiff_subset).trans_lt hK_comp.measure_lt_top).ne
    refine ⟨(n k, B k), hk_prev, (hB_sub k).1.trans Set.inter_subset_left, (hB_sub k).2,
      ?_, hk_1, hk_2⟩
    have hsub : K \ B k ⊆ (K \ K_good) ∪ (K_good \ B k) := fun x ⟨hxK, hxB⟩ ↦ by
      by_cases hxKg : x ∈ K_good
      · exact Or.inr ⟨hxKg, hxB⟩
      · exact Or.inl ⟨hxK, hxKg⟩
    calc
      ϑ (K \ B k) ≤ ϑ ((K \ K_good) ∪ (K_good \ B k)) := measure_mono hsub
      _ ≤ ϑ (K \ K_good) + ϑ (K_good \ B k) := measure_union_le _ _
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        ENNReal.add_lt_add_of_le_of_lt hKg_diff_ne hKg_diff hk_m
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

private lemma eLpNorm_indicator_sub_tendsto_zero {G : Type*} [MeasurableSpace G]
    (ϑ : Measure G) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {ψ : G → ℂ} (hψ_meas : AEStronglyMeasurable ψ ϑ) {K : Set G} (hK_meas : MeasurableSet K)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ x : G, ‖ψ x‖ ≤ M)
    {E : ℕ → Set G} (hE_meas : ∀ q : ℕ, MeasurableSet (E q))
    (hE_lim : Tendsto (fun q : ℕ ↦ ϑ (K \ E q)) atTop (nhds 0)) :
    Tendsto (fun q : ℕ ↦ eLpNorm ((K \ E q).indicator ψ) p ϑ) atTop (nhds 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp_pos : 0 < 1 / p.toReal := one_div_pos.mpr (ENNReal.toReal_pos hp0 hp)
  have hbound : ∀ q : ℕ, eLpNorm ((K \ E q).indicator ψ) p ϑ ≤
      ENNReal.ofReal M * ϑ (K \ E q) ^ (1 / p.toReal) := by
    intro q
    have hm : AEStronglyMeasurable ((K \ E q).indicator ψ) ϑ :=
      hψ_meas.indicator (hK_meas.diff (hE_meas q))
    have hpt : ∀ x : G, ‖(K \ E q).indicator ψ x‖ ≤
        ‖(K \ E q).indicator (fun _ : G ↦ (M : ℂ)) x‖ := by
      intro x
      by_cases hx : x ∈ K \ E q
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Complex.norm_real,
          Real.norm_of_nonneg hM_nn]
        exact hM x
      · simp [hx]
    refine (eLpNorm_mono hm hpt).trans ?_
    rw [eLpNorm_indicator_const (hK_meas.diff (hE_meas q)).nullMeasurableSet hp0 hp,
      ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hM_nn, mul_comm]
  have hpow_lim : Tendsto (fun q : ℕ ↦ ENNReal.ofReal M * ϑ (K \ E q) ^ (1 / p.toReal))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun q : ℕ ↦ ϑ (K \ E q) ^ (1 / p.toReal))
        atTop (nhds ((0 : ℝ≥0∞) ^ (1 / p.toReal))) :=
      (ENNReal.continuous_rpow_const.tendsto 0).comp hE_lim
    rw [ENNReal.zero_rpow_of_pos hp_pos] at h1
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_lim
    (fun _ ↦ bot_le) hbound

private lemma tendsto_eLpNorm_indicator_of_bound {G : Type*} [MeasurableSpace G]
    (ϑ : Measure G) {u : ℕ → G → ℝ} (hu : ∀ n : ℕ, AEStronglyMeasurable (u n) ϑ)
    {φ : ℕ → ℕ} {C : ℕ → Set G}
    (hC_u : ∀ r : ℕ, eLpNorm ((C r).indicator (u (φ r))) ∞ ϑ < ENNReal.ofReal ((1 / 2 : ℝ) ^ r))
    {B : ℕ → Set G} (hB_meas : ∀ k : ℕ, MeasurableSet (B k))
    (N : ℕ) (hBK : ∀ k : ℕ, N ≤ k → B k ⊆ C k) :
    Tendsto (fun k : ℕ ↦ eLpNorm ((B k).indicator (u (φ k))) ∞ ϑ) atTop (nhds 0) := by
  have hbound : ∀ k : ℕ, N ≤ k →
      eLpNorm ((B k).indicator (u (φ k))) ∞ ϑ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
    intro k hk
    have hm_ind : AEStronglyMeasurable ((B k).indicator (u (φ k))) ϑ :=
      (hu (φ k)).indicator (hB_meas k)
    have hpt : ∀ x : G, ‖(B k).indicator (u (φ k)) x‖ ≤ ‖(C k).indicator (u (φ k)) x‖ :=
      fun x ↦ by
        by_cases hx : x ∈ B k
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hBK k hk hx)]
        · simp [hx]
    exact (eLpNorm_mono hm_ind hpt).trans (hC_u k).le
  have hlim_rhs : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun _ ↦ bot_le) (eventually_atTop.mpr ⟨N, hbound⟩)

/-- **Diagonal compact-support density helper**: given two sequences `u₁ u₂ : ℕ → G → ℝ` of
measurable functions such that every compact set `K` of positive `ϑ`-measure admits a subsequence
and measurable subsets `B k ⊆ K` with `ϑ (K \ B k) → 0` on which `u₁` and `u₂` decay to `0` in
`L^∞(ϑ)`, there exist a single strictly increasing subsequence `φ : ℕ → ℕ` and a countable dense
subset `D ⊆ Lp ℂ p ϑ` (`1 ≤ p < ∞`) such that every `y ∈ D` is supported inside a compact set
`K_y` and measurable subsets `B_y k ⊆ K_y` along which `u₁ ∘ φ` and `u₂ ∘ φ` converge to `0` in
`L^∞(ϑ)`. -/
theorem exists_seq_dense_compactSupport_tendsto {G : Type*} [TopologicalSpace G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (ϑ : Measure G) [ϑ.Regular] [SigmaFinite ϑ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {u₁ u₂ : ℕ → G → ℝ}
    (hu₁ : ∀ n : ℕ, AEStronglyMeasurable (u₁ n) ϑ)
    (hu₂ : ∀ n : ℕ, AEStronglyMeasurable (u₂ n) ϑ)
    (hK : ∀ K : Set G, IsCompact K → 0 < ϑ K →
      ∃ (n : ℕ → ℕ) (B : ℕ → Set G),
        StrictMono n ∧ (∀ k : ℕ, B k ⊆ K ∧ MeasurableSet (B k)) ∧
        Tendsto (fun k : ℕ ↦ ϑ (K \ B k)) atTop (nhds 0) ∧
        Tendsto (fun k : ℕ ↦ eLpNorm ((B k).indicator (u₁ (n k))) ∞ ϑ) atTop (nhds 0) ∧
        Tendsto (fun k : ℕ ↦ eLpNorm ((B k).indicator (u₂ (n k))) ∞ ϑ) atTop (nhds 0)) :
    ∃ (φ : ℕ → ℕ) (D : Set (Lp ℂ p ϑ)),
      StrictMono φ ∧ D.Countable ∧ Dense D ∧
      ∀ y ∈ D, ∃ (K : Set G) (B : ℕ → Set G),
        IsCompact K ∧ (∀ k : ℕ, B k ⊆ K ∧ MeasurableSet (B k)) ∧
        (∀ᵐ x ∂ϑ, x ∉ K → (y : G → ℂ) x = 0) ∧
        (∀ k : ℕ, ∀ᵐ x ∂ϑ, x ∉ B k → (y : G → ℂ) x = 0) ∧
        Tendsto (fun k : ℕ ↦ eLpNorm ((B k).indicator (u₁ (φ k))) ∞ ϑ) atTop (nhds 0) ∧
        Tendsto (fun k : ℕ ↦ eLpNorm ((B k).indicator (u₂ (φ k))) ∞ ϑ) atTop (nhds 0) := by
  classical
  have hp_fact : Fact (p ≠ ∞) := ⟨hp⟩
  have hsc_Lp : SecondCountableTopology (Lp ℂ p ϑ) := inferInstance
  let S : Set (Lp ℂ p ϑ) :=
    {g : Lp ℂ p ϑ | ∃ ψ : G → ℂ, Continuous ψ ∧ HasCompactSupport ψ ∧ (g : G → ℂ) =ᵐ[ϑ] ψ}
  have hS_dense : Dense S := MeasureTheory.dense_compactlySupportedContinuous_Lp ϑ p hp
  have hS_ne : Nonempty S :=
    ⟨⟨0, 0, continuous_zero, HasCompactSupport.zero,
      (Lp.coeFn_zero ℂ p ϑ).trans (Eventually.of_forall fun _ ↦ rfl)⟩⟩
  have hS_sc : SecondCountableTopology S := inferInstance
  obtain ⟨s, hs_dense⟩ := TopologicalSpace.exists_dense_seq S
  let f : ℕ → Lp ℂ p ϑ := fun m ↦ (s m).1
  have hf_dense : DenseRange f :=
    hS_dense.denseRange_val.comp hs_dense continuous_subtype_val
  choose ψ hψ_cont hψ_supp hψ_ae using fun m : ℕ ↦ (s m).2
  let K : ℕ → Set G := fun m ↦ tsupport (ψ m)
  have hK_comp : ∀ m : ℕ, IsCompact (K m) := fun m ↦ (hψ_supp m).isCompact
  have hK_supp : ∀ m : ℕ, ∀ x : G, x ∉ K m → ψ m x = 0 :=
    fun m x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hψ_bound : ∀ m : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : G, ‖ψ m x‖ ≤ M := by
    intro m
    by_cases hne : (K m).Nonempty
    · obtain ⟨x₀, _, hx₀⟩ := (hK_comp m).exists_isMaxOn hne (hψ_cont m).norm.continuousOn
      exact ⟨‖ψ m x₀‖, norm_nonneg _, fun x ↦ by
        by_cases hxK : x ∈ K m
        · exact hx₀ hxK
        · rw [hK_supp m x hxK, norm_zero]
          exact norm_nonneg _⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, le_rfl, fun x ↦ by
        have hxK : x ∉ K m := by rw [hne]; exact Set.notMem_empty x
        rw [hK_supp m x hxK, norm_zero]⟩
  choose M hM_nn hM_bound using hψ_bound
  let Ktilde : ℕ → Set G := fun r ↦ ⋃ m ∈ Finset.range (r + 1), K m
  have hKt_comp : ∀ r : ℕ, IsCompact (Ktilde r) := fun r ↦
    (Finset.range (r + 1)).finite_toSet.isCompact_biUnion fun m _ ↦ hK_comp m
  have hstep : ∀ (r prev : ℕ), ∃ p : ℕ × Set G, prev ≤ p.1 ∧ p.2 ⊆ Ktilde r ∧
      MeasurableSet p.2 ∧ ϑ (Ktilde r \ p.2) < ENNReal.ofReal ((1 / 2 : ℝ) ^ r) ∧
      eLpNorm (p.2.indicator (u₁ p.1)) ∞ ϑ < ENNReal.ofReal ((1 / 2 : ℝ) ^ r) ∧
      eLpNorm (p.2.indicator (u₂ p.1)) ∞ ϑ < ENNReal.ofReal ((1 / 2 : ℝ) ^ r) :=
    fun r prev ↦ exists_step_subset_eLpNorm_lt ϑ hu₁ hu₂ hK (hKt_comp r) (by positivity) prev
  let seq : ℕ → ℕ × Set G :=
    Nat.rec (Classical.choose (hstep 0 0))
      (fun r p ↦ Classical.choose (hstep (r + 1) (p.1 + 1)))
  let φ : ℕ → ℕ := fun r ↦ (seq r).1
  let C : ℕ → Set G := fun r ↦ (seq r).2
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun r ↦ by
    have hs := (Classical.choose_spec (hstep (r + 1) ((seq r).1 + 1))).1
    change (seq r).1 < (Classical.choose (hstep (r + 1) ((seq r).1 + 1))).1
    omega
  have hC_sub : ∀ r : ℕ, C r ⊆ Ktilde r := fun r ↦ by
    cases r with
    | zero => exact (Classical.choose_spec (hstep 0 0)).2.1
    | succ r => exact (Classical.choose_spec (hstep (r + 1) ((seq r).1 + 1))).2.1
  have hC_meas : ∀ r : ℕ, MeasurableSet (C r) := fun r ↦ by
    cases r with
    | zero => exact (Classical.choose_spec (hstep 0 0)).2.2.1
    | succ r => exact (Classical.choose_spec (hstep (r + 1) ((seq r).1 + 1))).2.2.1
  have hC_diff : ∀ r : ℕ, ϑ (Ktilde r \ C r) < ENNReal.ofReal ((1 / 2 : ℝ) ^ r) := fun r ↦ by
    cases r with
    | zero => exact (Classical.choose_spec (hstep 0 0)).2.2.2.1
    | succ r => exact (Classical.choose_spec (hstep (r + 1) ((seq r).1 + 1))).2.2.2.1
  have hC_u1 : ∀ r : ℕ,
      eLpNorm ((C r).indicator (u₁ (φ r))) ∞ ϑ < ENNReal.ofReal ((1 / 2 : ℝ) ^ r) := fun r ↦ by
    cases r with
    | zero => exact (Classical.choose_spec (hstep 0 0)).2.2.2.2.1
    | succ r => exact (Classical.choose_spec (hstep (r + 1) ((seq r).1 + 1))).2.2.2.2.1
  have hC_u2 : ∀ r : ℕ,
      eLpNorm ((C r).indicator (u₂ (φ r))) ∞ ϑ < ENNReal.ofReal ((1 / 2 : ℝ) ^ r) := fun r ↦ by
    cases r with
    | zero => exact (Classical.choose_spec (hstep 0 0)).2.2.2.2.2
    | succ r => exact (Classical.choose_spec (hstep (r + 1) ((seq r).1 + 1))).2.2.2.2.2
  let E : ℕ → ℕ → Set G := fun m q ↦ K m ∩ ⋂ r : {r : ℕ // max m q ≤ r}, C r.1
  have hE_sub : ∀ m q : ℕ, E m q ⊆ K m := fun m q ↦ Set.inter_subset_left
  have hE_meas : ∀ m q : ℕ, MeasurableSet (E m q) := fun m q ↦
    (hK_comp m).isClosed.measurableSet.inter
      (MeasurableSet.iInter fun r ↦ hC_meas r.1)
  have hψ_mem : ∀ m : ℕ, MemLp (ψ m) p ϑ :=
    fun m ↦ (hψ_cont m).memLp_of_hasCompactSupport (hψ_supp m)
  let y : ℕ → ℕ → Lp ℂ p ϑ :=
    fun m q ↦ ((hψ_mem m).indicator (hE_meas m q).nullMeasurableSet).toLp
      ((E m q).indicator (ψ m))
  let D : Set (Lp ℂ p ϑ) := Set.range (fun pq : ℕ × ℕ ↦ y pq.1 pq.2)
  have hD_count : D.Countable := Set.countable_range _
  have hy_lim : ∀ m : ℕ, Tendsto (fun q : ℕ ↦ y m q) atTop (nhds (f m)) := by
    intro m
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hE_lim : Tendsto (fun q : ℕ ↦ ϑ (K m \ E m q)) atTop (nhds 0) := by
      have hbound : ∀ q : ℕ, ϑ (K m \ E m q) ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ q) := by
        intro q
        have hsub : K m \ E m q ⊆ ⋃ r : {r : ℕ // max m q ≤ r}, K m \ C r.1 :=
          fun x ⟨hxK, hxE⟩ ↦ by
            simp only [E, Set.mem_inter_iff, Set.mem_iInter, not_and, not_forall] at hxE
            obtain ⟨r, hr⟩ := hxE hxK
            exact Set.mem_iUnion.mpr ⟨r, hxK, hr⟩
        have hterm : ∀ r : {r : ℕ // max m q ≤ r},
            ϑ (K m \ C r.1) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ q) * (1 / 2 : ℝ≥0∞) ^ (r.1 - q) := by
          intro r
          have hm_le : m ≤ r.1 := (le_max_left m q).trans r.2
          have hq_le : q ≤ r.1 := (le_max_right m q).trans r.2
          have hKm_Kt : K m ⊆ Ktilde r.1 :=
            Set.subset_biUnion_of_mem (Finset.mem_range.mpr (by omega))
          have hle1 : ϑ (K m \ C r.1) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ r.1) :=
            (measure_mono (Set.sdiff_subset_sdiff_left hKm_Kt)).trans (hC_diff r.1).le
          have hpow : (1 / 2 : ℝ) ^ r.1 = (1 / 2 : ℝ) ^ q * (1 / 2 : ℝ) ^ (r.1 - q) := by
            rw [← pow_add, Nat.add_sub_of_le hq_le]
          rw [hpow, ENNReal.ofReal_mul (by positivity)] at hle1
          refine hle1.trans (mul_le_mul_of_nonneg_left ?_ bot_le)
          rw [ENNReal.ofReal_pow (by positivity),
            show ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) by
              rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]]
        have hinj : Function.Injective (fun r : {r : ℕ // max m q ≤ r} ↦ r.1 - q) := by
          rintro ⟨a, ha⟩ ⟨b, hb⟩ h
          dsimp only at h
          have h1 : q ≤ a := (le_max_right m q).trans ha
          have h2 : q ≤ b := (le_max_right m q).trans hb
          have hab : a = b := by omega
          exact Subtype.ext hab
        calc
          ϑ (K m \ E m q) ≤ ϑ (⋃ r : {r : ℕ // max m q ≤ r}, K m \ C r.1) :=
            measure_mono hsub
          _ ≤ ∑' r : {r : ℕ // max m q ≤ r}, ϑ (K m \ C r.1) := measure_iUnion_le _
          _ ≤ ∑' r : {r : ℕ // max m q ≤ r},
              ENNReal.ofReal ((1 / 2 : ℝ) ^ q) * (1 / 2 : ℝ≥0∞) ^ (r.1 - q) :=
            tsum_le_tsum hterm
          _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ q) * (1 / 2 : ℝ≥0∞) ^ k :=
            tsum_comp_le_tsum_of_injective hinj
              (fun k : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ q) * (1 / 2 : ℝ≥0∞) ^ k)
          _ = ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ q) := by
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
              show (1 - (1 / 2 : ℝ≥0∞))⁻¹ = ENNReal.ofReal 2 by
                rw [ENNReal.ofReal_ofNat]
                norm_num,
              ← ENNReal.ofReal_mul (by positivity), mul_comm]
      have hlim_rhs : Tendsto (fun q : ℕ ↦ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ q))
          atTop (nhds 0) := by
        have h1 : Tendsto (fun q : ℕ ↦ (1 / 2 : ℝ) ^ q) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have h2 : Tendsto (fun q : ℕ ↦ 2 * (1 / 2 : ℝ) ^ q) atTop (nhds 0) := by
          simpa only [mul_zero] using tendsto_const_nhds.mul h1
        convert (ENNReal.continuous_ofReal.tendsto 0).comp h2
        · rfl
        · rw [ENNReal.ofReal_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
        (fun _ ↦ bot_le) hbound
    have heLp_lim := eLpNorm_indicator_sub_tendsto_zero ϑ hp (hψ_cont m).aestronglyMeasurable
      (hK_comp m).isClosed.measurableSet (hM_nn m) (hM_bound m) (hE_meas m) hE_lim
    have hnorm_eq : ∀ q : ℕ,
        ‖y m q - f m‖ = (eLpNorm ((K m \ E m q).indicator (ψ m)) p ϑ).toReal := by
      intro q
      rw [norm_sub_rev, Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (f m) (y m q), hψ_ae m,
        ((hψ_mem m).indicator (hE_meas m q).nullMeasurableSet).coeFn_toLp]
        with x hsub hf hy
      rw [hsub, Pi.sub_apply, hf, hy]
      by_cases hxK : x ∈ K m
      · by_cases hxE : x ∈ E m q
        · simp [hxE, Set.sdiff_eq, hxK]
        · have hxKE : x ∈ K m \ E m q := ⟨hxK, hxE⟩
          rw [Set.indicator_of_notMem hxE, Set.indicator_of_mem hxKE, sub_zero]
      · have hxE : x ∉ E m q := fun h ↦ hxK (hE_sub m q h)
        have hxKE : x ∉ K m \ E m q := fun h ↦ hxK h.1
        simp [hxE, hxKE, hK_supp m x hxK]
    simp_rw [hnorm_eq]
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp heLp_lim
  have hD_dense : Dense D := by
    rw [Metric.dense_iff]
    intro g ε hε
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Metric.mem_closure_iff.mp (hf_dense.closure_eq ▸ Set.mem_univ g)
      (ε / 2) (half_pos hε)
    rw [dist_comm] at hm
    obtain ⟨q, hq⟩ := Metric.tendsto_atTop.mp (hy_lim m) (ε / 2) (half_pos hε)
    refine ⟨y m q, ?_, ⟨(m, q), rfl⟩⟩
    rw [Metric.mem_ball]
    exact (dist_triangle (y m q) (f m) g).trans_lt (by linarith [hq q le_rfl])
  refine ⟨φ, D, hφ_strict, hD_count, hD_dense, ?_⟩
  rintro z ⟨⟨m, q⟩, rfl⟩
  let Bz : ℕ → Set G := fun k ↦ if max m q ≤ k then K m ∩ C k else K m
  have hBz_sub : ∀ k : ℕ, Bz k ⊆ K m ∧ MeasurableSet (Bz k) := fun k ↦ by
    dsimp [Bz]
    split_ifs
    · exact ⟨Set.inter_subset_left, (hK_comp m).isClosed.measurableSet.inter (hC_meas k)⟩
    · exact ⟨Set.Subset.rfl, (hK_comp m).isClosed.measurableSet⟩
  have hEz_sub : ∀ k : ℕ, E m q ⊆ Bz k := fun k ↦ by
    dsimp [Bz]
    split_ifs with hk
    · exact Set.subset_inter Set.inter_subset_left
        (Set.inter_subset_right.trans
          (Set.iInter_subset (fun r : {r : ℕ // max m q ≤ r} ↦ C r.1) ⟨k, hk⟩))
    · exact Set.inter_subset_left
  have hBz_C : ∀ k : ℕ, max m q ≤ k → Bz k ⊆ C k := fun k hk ↦ by
    dsimp [Bz]
    split_ifs
    exact Set.inter_subset_right
  refine ⟨K m, Bz, hK_comp m, hBz_sub, ?_, ?_, ?_, ?_⟩
  · filter_upwards [((hψ_mem m).indicator (hE_meas m q).nullMeasurableSet).coeFn_toLp]
      with x hx hxK
    rw [hx, Set.indicator_of_notMem (fun h ↦ hxK (hE_sub m q h))]
  · intro k
    filter_upwards [((hψ_mem m).indicator (hE_meas m q).nullMeasurableSet).coeFn_toLp]
      with x hx hxB
    rw [hx, Set.indicator_of_notMem (fun h ↦ hxB (hEz_sub k h))]
  · exact tendsto_eLpNorm_indicator_of_bound ϑ hu₁ hC_u1
      (fun k ↦ (hBz_sub k).2) (max m q) hBz_C
  · exact tendsto_eLpNorm_indicator_of_bound ϑ hu₂ hC_u2
      (fun k ↦ (hBz_sub k).2) (max m q) hBz_C

end DiagonalCompactSupport

end Papers.arxiv_2211_01623
