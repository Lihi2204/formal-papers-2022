module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gulgowski, Piotr Kasprzak, Piotr
   Maćkowiak, "Compactness in Lipschitz spaces and around", arXiv:2205.04543,
   https://arxiv.org/abs/2205.04543, DOI: https://doi.org/10.4064/sm221020-16-3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Homeomorph.Defs
public import Papers.arxiv_2205_04543.ArbitraryDomainLipschitz
public import Papers.arxiv_2205_04543.LittleLipschitz

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Localized Compactness Criteria in Generalized Lipschitz Spaces on Compact Domains

This module formalizes Condition ($\Lambda$) — the diagonal-localized difference-quotient
oscillation condition on a metric space $X$ — together with the bounded real-function oscillation
supremum identity, the equivalence between open-cover Condition (L) and Condition ($\Lambda$) on
algebraic differences $A - A \subseteq \mathrm{Lip}_\varphi(X, E)$ over compact metric domains
(including automatic norm boundedness of $A$), the resulting localized precompactness and relative
compactness criteria in $\mathrm{Lip}_\varphi(X, E)$, $\mathrm{BLip}_\varphi(X, E)$, and
$\mathrm{Lip}_0(X, E)$, and the infinite-dimensional compact $\ell^\infty$ sequence example
demonstrating that Condition ($\Lambda$) and Condition (L) cannot be replaced by Condition (LDS),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_04543.diffQuotFun`, `Papers.arxiv_2205_04543.offDiagTube`: scalar
  difference-quotient function $\frac{\|f(x) - f(y)\|_E}{\varphi(d(x, y))}$ and off-diagonal
  diagonal tube $\bigl(\bigcup_{x \in X} B_X(x, r) \times B_X(x, r)\bigr) \cap \tilde{X}$.
* `Papers.arxiv_2205_04543.sSup_image_sub_sInf_image_le_iff`,
  `Papers.arxiv_2205_04543.sSup_abs_sub_image_prod_eq`: oscillation identity
  $\sup_{p, q \in U} |g(p) - g(q)| = \sup_{p \in U} g(p) - \inf_{q \in U} g(q)$ and bound
  equivalence for bounded real functions on nonempty sets.
* `Papers.arxiv_2205_04543.SatisfiesConditionLambda`,
  `Papers.arxiv_2205_04543.satisfiesConditionLambda_iff_pairwise_of_isPhiLipschitz`: localized
  diagonal Condition ($\Lambda$) and its equivalence with pairwise difference-quotient oscillation.
* `Papers.arxiv_2205_04543.isBounded_lipSpace_of_conditionLambda_sub`,
  `Papers.arxiv_2205_04543.satisfiesConditionLOpen_sub_iff_conditionLambda_sub`: automatic norm
  boundedness under Condition ($\Lambda$) on $A - A$ and equivalence of open-cover Condition (L)
  with Condition ($\Lambda$) on $A - A$ over compact metric domains.
* `Papers.arxiv_2205_04543.totallyBounded_lipSpace_compactSpace_iff`,
  `Papers.arxiv_2205_04543.isCompact_closure_lipSpace_compactSpace_iff`,
  `Papers.arxiv_2205_04543.totallyBounded_blipSpace_compactSpace_iff`,
  `Papers.arxiv_2205_04543.isCompact_closure_blipSpace_compactSpace_iff`,
  `Papers.arxiv_2205_04543.totallyBounded_lipZeroSpace_compactSpace_iff`,
  `Papers.arxiv_2205_04543.isCompact_closure_lipZeroSpace_compactSpace_iff`: localized
  compact-domain precompactness and relative compactness criteria in $\mathrm{Lip}_\varphi(X, E)$,
  $\mathrm{BLip}_\varphi(X, E)$, and $\mathrm{Lip}_0(X, E)$.
* `Papers.arxiv_2205_04543.linfSeqPoint`, `Papers.arxiv_2205_04543.LinfCompactSeq`,
  `Papers.arxiv_2205_04543.linfZeroPoint`, `Papers.arxiv_2205_04543.linfScaleLip`,
  `Papers.arxiv_2205_04543.linfScaleFamily`,
  `Papers.arxiv_2205_04543.isCompact_linfScaleFamily`,
  `Papers.arxiv_2205_04543.satisfiesConditionLambda_sub_linfScaleFamily`,
  `Papers.arxiv_2205_04543.not_satisfiesConditionLDS_linfScaleFamily`: compact $\ell^\infty$
  sequence example refuting replacement of Condition ($\Lambda$) or Condition (L) by Condition
  (LDS).

## Source correspondence

* §5.6, Condition ($\Lambda$) and oscillation identity (`main.tex` lines 621–629):
  `diffQuotFun`, `offDiagTube`, `sSup_image_sub_sInf_image_le_iff`, `sSup_abs_sub_image_prod_eq`,
  `SatisfiesConditionLambda`, `satisfiesConditionLambda_def`,
  `satisfiesConditionLambda_iff_pairwise_of_isPhiLipschitz`,
  `satisfiesConditionLambda_lipSpace_iff_pairwise`,
  `satisfiesConditionLambda_blipSpace_iff_pairwise`,
  `satisfiesConditionLambda_lipZeroSpace_iff_lipSpace`.
* §5.6, Proposition 33 (`\label{lem:GH}`, `main.tex` lines 632–704):
  `isBounded_lipSpace_of_conditionLambda_sub`,
  `satisfiesConditionLOpen_sub_iff_conditionLambda_sub`,
  `satisfiesConditionL_sub_iff_conditionLambda_sub`.
* §5.6, Compact-domain $\mathrm{BLip}_\varphi$ equivalence (`main.tex` line 564), Theorem 34
  (`\label{thm:compact_in_Lip'}`, lines 708–710), and Remark 35 (lines 712–714):
  `totallyBounded_lipSpace_compactSpace_iff`, `isCompact_closure_lipSpace_compactSpace_iff`,
  `totallyBounded_blipSpace_compactSpace_iff`,
  `totallyBounded_blipSpace_compactSpace_iff_conditionL`,
  `isCompact_closure_blipSpace_compactSpace_iff`,
  `totallyBounded_lipZeroSpace_compactSpace_iff`,
  `isCompact_closure_lipZeroSpace_compactSpace_iff`.
* §5.6, Example 36 (`main.tex` lines 718–734):
  `linfSeqPoint`, `tendsto_linfSeqPoint`, `LinfCompactSeq`, `linfZeroPoint`,
  `instCompactSpaceLinfCompactSeq`, `linfScaleLip`, `isometry_linfScaleLip`, `linfScaleFamily`,
  `nonempty_linfScaleFamily`, `infinite_linfScaleFamily`, `isCompact_linfScaleFamily`,
  `totallyBounded_linfScaleFamily`, `evalSection_linfScaleFamily_zero`,
  `homeomorphIccEvalSectionLinfScaleFamily`, `isCompact_evalSection_linfScaleFamily`,
  `diffQuotFun_linfScaleLip_sub`, `satisfiesConditionLOpen_sub_linfScaleFamily`,
  `satisfiesConditionLambda_sub_linfScaleFamily`, `exists_pair_osc_eq_one_linfScaleLip_one`,
  `not_satisfiesConditionLDS_linfScaleFamily`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise

namespace Papers.arxiv_2205_04543

/-! ### Oscillation supremum identity, off-diagonal tubes, and Condition ($\Lambda$) -/

section OscillationAndLambda

/-- Scalar difference-quotient function
$\frac{\|f(x) - f(y)\|_E}{\varphi(d(x, y))}$ on the off-diagonal space `OffDiag X`. -/
noncomputable def diffQuotFun (φ : ComparisonFunction) {X E : Type*} [MetricSpace X]
    [NormedAddCommGroup E] (f : X → E) (p : OffDiag X) : ℝ :=
  ‖f p.1.1 - f p.1.2‖ / φ (nndist p.1.1 p.1.2)

/-- Unfolding equation for `diffQuotFun`. -/
theorem diffQuotFun_def (φ : ComparisonFunction) {X E : Type*} [MetricSpace X]
    [NormedAddCommGroup E] (f : X → E) :
    diffQuotFun φ f = fun p : OffDiag X ↦ ‖f p.1.1 - f p.1.2‖ / φ (nndist p.1.1 p.1.2) :=
  rfl

/-- Pointwise evaluation formula for `diffQuotFun`. -/
@[simp, grind =]
theorem diffQuotFun_apply (φ : ComparisonFunction) {X E : Type*} [MetricSpace X]
    [NormedAddCommGroup E] (f : X → E) (p : OffDiag X) :
    diffQuotFun φ f p = ‖f p.1.1 - f p.1.2‖ / φ (nndist p.1.1 p.1.2) :=
  rfl

/-- Non-negativity of `diffQuotFun φ f p`. -/
theorem diffQuotFun_nonneg (φ : ComparisonFunction) {X E : Type*} [MetricSpace X]
    [NormedAddCommGroup E] (f : X → E) (p : OffDiag X) :
    0 ≤ diffQuotFun φ f p :=
  div_nonneg (norm_nonneg _) (φ.apply_nonneg _)

/-- Over a real normed space `E`, `diffQuotFun φ f p` equals `‖deLeeuwFun φ f p‖`. -/
theorem diffQuotFun_eq_norm_deLeeuwFun (φ : ComparisonFunction) {X E : Type*} [MetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X → E) (p : OffDiag X) :
    diffQuotFun φ f p = ‖deLeeuwFun φ f p‖ :=
  (norm_deLeeuwFun φ f p).symm

/-- Every difference quotient of a $\varphi$-Lipschitz map is bounded above by `lipSeminorm φ f`. -/
theorem IsPhiLipschitz.diffQuotFun_le_lipSeminorm {φ : ComparisonFunction} {X E : Type*}
    [MetricSpace X] [NormedAddCommGroup E] {f : X → E} (hf : IsPhiLipschitz φ f)
    (p : OffDiag X) : diffQuotFun φ f p ≤ lipSeminorm φ f :=
  hf.div_le_lipSeminorm p.2

/-- Subadditivity of `diffQuotFun` under pointwise subtraction:
`diffQuotFun φ f p ≤ diffQuotFun φ (f - g) p + diffQuotFun φ g p`. -/
theorem diffQuotFun_le_sub_add (φ : ComparisonFunction) {X E : Type*} [MetricSpace X]
    [NormedAddCommGroup E] (f g : X → E) (p : OffDiag X) :
    diffQuotFun φ f p ≤ diffQuotFun φ (f - g) p + diffQuotFun φ g p := by
  simp only [diffQuotFun_apply, Pi.sub_apply, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (φ.apply_nonneg _)
  calc
    ‖f p.1.1 - f p.1.2‖ = ‖((f p.1.1 - g p.1.1) - (f p.1.2 - g p.1.2)) + (g p.1.1 - g p.1.2)‖ := by
      abel_nf
    _ ≤ ‖(f p.1.1 - g p.1.1) - (f p.1.2 - g p.1.2)‖ + ‖g p.1.1 - g p.1.2‖ := norm_add_le _ _

/-- For any map `f : X → E`, the image of any subset `S ⊆ OffDiag X` under `diffQuotFun φ f` is
bounded below by `0`. -/
theorem bddBelow_image_diffQuotFun (φ : ComparisonFunction) {X E : Type*} [MetricSpace X]
    [NormedAddCommGroup E] (f : X → E)
    (S : Set (OffDiag X)) : BddBelow (diffQuotFun φ f '' S) :=
  ⟨0, by rintro _ ⟨p, _, rfl⟩; exact diffQuotFun_nonneg φ f p⟩

/-- For any $\varphi$-Lipschitz map `f`, the image of any subset `S ⊆ OffDiag X` under
`diffQuotFun φ f` is bounded above by `lipSeminorm φ f`. -/
theorem IsPhiLipschitz.bddAbove_image_diffQuotFun {φ : ComparisonFunction} {X E : Type*}
    [MetricSpace X] [NormedAddCommGroup E] {f : X → E} (hf : IsPhiLipschitz φ f)
    (S : Set (OffDiag X)) : BddAbove (diffQuotFun φ f '' S) :=
  ⟨lipSeminorm φ f, by rintro _ ⟨p, _, rfl⟩; exact hf.diffQuotFun_le_lipSeminorm p⟩

/-- Off-diagonal diagonal tube
$\bigl(\bigcup_{x \in X} B_X(x, r) \times B_X(x, r)\bigr) \cap \tilde{X}$ inside `OffDiag X`. -/
def offDiagTube (X : Type*) [PseudoMetricSpace X] (r : ℝ) : Set (OffDiag X) :=
  {p : OffDiag X | ∃ x : X, p.1 ∈ Metric.ball x r ×ˢ Metric.ball x r}

/-- Unfolding equation for `offDiagTube`. -/
theorem offDiagTube_def (X : Type*) [PseudoMetricSpace X] (r : ℝ) :
    offDiagTube X r = {p : OffDiag X | ∃ x : X, p.1 ∈ Metric.ball x r ×ˢ Metric.ball x r} :=
  rfl

/-- Membership characterization for `offDiagTube`. -/
@[simp, grind =]
theorem mem_offDiagTube {X : Type*} [PseudoMetricSpace X] {r : ℝ} {p : OffDiag X} :
    p ∈ offDiagTube X r ↔ ∃ x : X, dist p.1.1 x < r ∧ dist p.1.2 x < r := by
  simp [offDiagTube]

/-- Every off-diagonal tube `offDiagTube X r` is an open subset of `OffDiag X`. -/
theorem isOpen_offDiagTube (X : Type*) [PseudoMetricSpace X] (r : ℝ) :
    IsOpen (offDiagTube X r) := by
  have hopen : IsOpen (⋃ x : X, Metric.ball x r ×ˢ Metric.ball x r) :=
    isOpen_iUnion fun _ ↦ Metric.isOpen_ball.prod Metric.isOpen_ball
  convert hopen.preimage (continuous_subtype_val : Continuous (Subtype.val : OffDiag X → X × X))
  ext p
  simp [offDiagTube]

/-- Monotonicity of `offDiagTube X r` in the radius `r`. -/
theorem offDiagTube_mono {X : Type*} [PseudoMetricSpace X] {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    offDiagTube X r₁ ⊆ offDiagTube X r₂ := by
  intro p hp
  obtain ⟨x, hx₁, hx₂⟩ := mem_offDiagTube.mp hp
  exact mem_offDiagTube.mpr ⟨x, hx₁.trans_le h, hx₂.trans_le h⟩

/-- Complementarity between `offDiagStripSet X r` and `offDiagTube X r` on `OffDiag X`. -/
theorem mem_offDiagStripSet_iff_notMem_offDiagTube {X : Type*} [PseudoMetricSpace X] {r : ℝ}
    {p : OffDiag X} : p.1 ∈ offDiagStripSet X r ↔ p ∉ offDiagTube X r := by
  rw [mem_offDiagStripSet, mem_offDiagTube, not_exists]

/-- For a bounded real-valued function `g` on a nonempty set `U`, the oscillation bound
`sSup (g '' U) - sInf (g '' U) ≤ ε` holds if and only if `|g p - g q| ≤ ε` for all `p, q ∈ U`. -/
theorem sSup_image_sub_sInf_image_le_iff {α : Type*} {U : Set α} (hU : U.Nonempty) {g : α → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) {ε : ℝ} :
    sSup (g '' U) - sInf (g '' U) ≤ ε ↔ ∀ p ∈ U, ∀ q ∈ U, |g p - g q| ≤ ε := by
  constructor
  · intro hle p hp q hq
    have hgp_le : g p ≤ sSup (g '' U) := le_csSup habove (Set.mem_image_of_mem g hp)
    have hgq_le : g q ≤ sSup (g '' U) := le_csSup habove (Set.mem_image_of_mem g hq)
    have hle_gp : sInf (g '' U) ≤ g p := csInf_le hbelow (Set.mem_image_of_mem g hp)
    have hle_gq : sInf (g '' U) ≤ g q := csInf_le hbelow (Set.mem_image_of_mem g hq)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hosc
    have hsup_le : ∀ q ∈ U, sSup (g '' U) ≤ ε + g q := fun q hq ↦ by
      refine csSup_le (hU.image g) ?_
      rintro _ ⟨p, hp, rfl⟩
      linarith [(abs_le.mp (hosc p hp q hq)).2]
    have hle_inf : sSup (g '' U) - ε ≤ sInf (g '' U) := by
      refine le_csInf (hU.image g) ?_
      rintro _ ⟨q, hq, rfl⟩
      linarith [hsup_le q hq]
    linarith

/-- Oscillation supremum identity for a bounded real-valued function `g` on a nonempty set `U`:
$\sup_{(p, q) \in U \times U} |g(p) - g(q)| = \sup_{p \in U} g(p) - \inf_{q \in U} g(q)$. -/
theorem sSup_abs_sub_image_prod_eq {α : Type*} {U : Set α} (hU : U.Nonempty) {g : α → ℝ}
    (hbelow : BddBelow (g '' U)) (habove : BddAbove (g '' U)) :
    sSup ((fun q : α × α ↦ |g q.1 - g q.2|) '' (U ×ˢ U)) =
      sSup (g '' U) - sInf (g '' U) := by
  let S : Set ℝ := (fun q : α × α ↦ |g q.1 - g q.2|) '' (U ×ˢ U)
  have hS_ne : S.Nonempty := (hU.prod hU).image _
  have hpair_le : ∀ p ∈ U, ∀ q ∈ U, |g p - g q| ≤ sSup (g '' U) - sInf (g '' U) :=
    (sSup_image_sub_sInf_image_le_iff hU hbelow habove).mp le_rfl
  have hS_bdd : BddAbove S := by
    refine ⟨sSup (g '' U) - sInf (g '' U), ?_⟩
    rintro _ ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
    exact hpair_le p hp q hq
  refine le_antisymm ?_ ?_
  · refine csSup_le hS_ne ?_
    rintro _ ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
    exact hpair_le p hp q hq
  · refine (sSup_image_sub_sInf_image_le_iff hU hbelow habove).mpr fun p hp q hq ↦ ?_
    exact le_csSup hS_bdd ⟨(p, q), ⟨hp, hq⟩, rfl⟩

/-- Condition ($\Lambda$): localized version of Condition (L) near the diagonal of $X \times X$.
For every `ε > 0` and positive integer `n`, there exist `δ > 0` and a finite family of nonempty
open subsets `U₁, ..., U_N` of `OffDiag X` covering `offDiagTube X δ` and contained in
`offDiagTube X (1 / n)` such that on each `U_i` the difference-quotient oscillation
`sSup (diffQuotFun φ f '' U i) - sInf (diffQuotFun φ f '' U i)` is at most `ε` for every
`f ∈ A`. -/
def SatisfiesConditionLambda {X E F : Type*} [MetricSpace X] [NormedAddCommGroup E]
    [CoeFun F (fun _ ↦ X → E)] (φ : ComparisonFunction) (A : Set F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 0 < n →
    ∃ (δ : ℝ) (N : ℕ) (U : Fin N → Set (OffDiag X)),
      0 < δ ∧
      (∀ i, IsOpen (U i)) ∧
      (∀ i, (U i).Nonempty) ∧
      offDiagTube X δ ⊆ (⋃ i, U i) ∧
      (⋃ i, U i) ⊆ offDiagTube X (1 / (n : ℝ)) ∧
      ∀ f ∈ A, ∀ i : Fin N,
        sSup (diffQuotFun φ f '' U i) - sInf (diffQuotFun φ f '' U i) ≤ ε

/-- Unfolding characterization of `SatisfiesConditionLambda`. -/
theorem satisfiesConditionLambda_def {X E F : Type*} [MetricSpace X] [NormedAddCommGroup E]
    [CoeFun F (fun _ ↦ X → E)] (φ : ComparisonFunction) (A : Set F) :
    SatisfiesConditionLambda φ A ↔
      ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 0 < n →
        ∃ (δ : ℝ) (N : ℕ) (U : Fin N → Set (OffDiag X)),
          0 < δ ∧
          (∀ i, IsOpen (U i)) ∧
          (∀ i, (U i).Nonempty) ∧
          offDiagTube X δ ⊆ (⋃ i, U i) ∧
          (⋃ i, U i) ⊆ offDiagTube X (1 / (n : ℝ)) ∧
          ∀ f ∈ A, ∀ i : Fin N,
            sSup (diffQuotFun φ f '' U i) - sInf (diffQuotFun φ f '' U i) ≤ ε :=
  Iff.rfl

/-- For any family `A` of $\varphi$-Lipschitz mappings, `SatisfiesConditionLambda φ A` is
equivalent to the pairwise difference-quotient oscillation formulation without requiring the open
pieces `U i` to be nonempty. -/
theorem satisfiesConditionLambda_iff_pairwise_of_isPhiLipschitz
    {X E F : Type*} [MetricSpace X] [NormedAddCommGroup E] [CoeFun F (fun _ ↦ X → E)]
    {φ : ComparisonFunction} {A : Set F}
    (hA : ∀ f ∈ A, IsPhiLipschitz φ (f : X → E)) :
    SatisfiesConditionLambda φ A ↔
      ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 0 < n →
        ∃ (δ : ℝ) (N : ℕ) (U : Fin N → Set (OffDiag X)),
          0 < δ ∧
          (∀ i, IsOpen (U i)) ∧
          offDiagTube X δ ⊆ (⋃ i, U i) ∧
          (⋃ i, U i) ⊆ offDiagTube X (1 / (n : ℝ)) ∧
          ∀ i : Fin N, ∀ p ∈ U i, ∀ q ∈ U i, ∀ f ∈ A,
            |diffQuotFun φ f p - diffQuotFun φ f q| ≤ ε := by
  rw [satisfiesConditionLambda_def]
  constructor
  · intro h ε hε n hn
    obtain ⟨δ, N, U, hδ, hopen, hne, hcov₁, hcov₂, hosc⟩ := h ε hε n hn
    refine ⟨δ, N, U, hδ, hopen, hcov₁, hcov₂, fun i p hp q hq f hf ↦ ?_⟩
    have hf_lip := hA f hf
    exact (sSup_image_sub_sInf_image_le_iff (hne i)
      (bddBelow_image_diffQuotFun φ f (U i))
      (hf_lip.bddAbove_image_diffQuotFun (U i))).mp (hosc f hf i) p hp q hq
  · intro h ε hε n hn
    obtain ⟨δ, N, U, hδ, hopen, hcov₁, hcov₂, hosc⟩ := h ε hε n hn
    classical
    let S := {i : Fin N // (U i).Nonempty}
    let eqv : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
    have hiUnion_eq : (⋃ j : Fin (Fintype.card S), U (eqv.symm j).1) = ⋃ i : Fin N, U i := by
      ext p
      simp only [Set.mem_iUnion]
      refine ⟨fun ⟨j, hp⟩ ↦ ⟨(eqv.symm j).1, hp⟩, fun ⟨i, hp⟩ ↦ ?_⟩
      exact ⟨eqv ⟨i, ⟨p, hp⟩⟩, by simpa using hp⟩
    refine ⟨δ, Fintype.card S, fun j ↦ U (eqv.symm j).1, hδ,
      fun j ↦ hopen (eqv.symm j).1, fun j ↦ (eqv.symm j).2,
      hiUnion_eq.symm ▸ hcov₁, hiUnion_eq.symm ▸ hcov₂, fun f hf j ↦ ?_⟩
    have hf_lip := hA f hf
    exact (sSup_image_sub_sInf_image_le_iff (eqv.symm j).2
      (bddBelow_image_diffQuotFun φ f _)
      (hf_lip.bddAbove_image_diffQuotFun _)).mpr fun p hp q hq ↦
        hosc (eqv.symm j).1 p hp q hq f hf

/-- Pairwise oscillation characterization of `SatisfiesConditionLambda` on subsets of
`LipSpace φ X x₀ E`. -/
theorem satisfiesConditionLambda_lipSpace_iff_pairwise
    {X : Type*} [MetricSpace X] {x₀ : X} {E : Type*} [NormedAddCommGroup E]
    {φ : ComparisonFunction} (A : Set (LipSpace φ X x₀ E)) :
    SatisfiesConditionLambda φ A ↔
      ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 0 < n →
        ∃ (δ : ℝ) (N : ℕ) (U : Fin N → Set (OffDiag X)),
          0 < δ ∧
          (∀ i, IsOpen (U i)) ∧
          offDiagTube X δ ⊆ (⋃ i, U i) ∧
          (⋃ i, U i) ⊆ offDiagTube X (1 / (n : ℝ)) ∧
          ∀ i : Fin N, ∀ p ∈ U i, ∀ q ∈ U i, ∀ f ∈ A,
            |diffQuotFun φ f p - diffQuotFun φ f q| ≤ ε :=
  satisfiesConditionLambda_iff_pairwise_of_isPhiLipschitz fun f _ ↦ f.isPhiLipschitz

/-- Pairwise oscillation characterization of `SatisfiesConditionLambda` on subsets of
`BLipSpace φ X E`. -/
theorem satisfiesConditionLambda_blipSpace_iff_pairwise
    {X : Type*} [MetricSpace X] {E : Type*} [NormedAddCommGroup E]
    {φ : ComparisonFunction} (A : Set (BLipSpace φ X E)) :
    SatisfiesConditionLambda φ A ↔
      ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 0 < n →
        ∃ (δ : ℝ) (N : ℕ) (U : Fin N → Set (OffDiag X)),
          0 < δ ∧
          (∀ i, IsOpen (U i)) ∧
          offDiagTube X δ ⊆ (⋃ i, U i) ∧
          (⋃ i, U i) ⊆ offDiagTube X (1 / (n : ℝ)) ∧
          ∀ i : Fin N, ∀ p ∈ U i, ∀ q ∈ U i, ∀ f ∈ A,
            |diffQuotFun φ f p - diffQuotFun φ f q| ≤ ε :=
  satisfiesConditionLambda_iff_pairwise_of_isPhiLipschitz fun f _ ↦ f.isPhiLipschitz

/-- Condition ($\Lambda$) on `A : Set (LipZeroSpace X x₀ E)` coincides with Condition ($\Lambda$)
on its canonical image in `LipSpace idComparison X x₀ E`. -/
theorem satisfiesConditionLambda_lipZeroSpace_iff_lipSpace
    {X : Type*} [MetricSpace X] {x₀ : X} {E : Type*} [NormedAddCommGroup E]
    (A : Set (LipZeroSpace X x₀ E)) :
    SatisfiesConditionLambda idComparison A ↔
      SatisfiesConditionLambda idComparison (LipZeroSpace.toLipSpace '' A) := by
  rw [satisfiesConditionLambda_def, satisfiesConditionLambda_def]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  rfl

end OscillationAndLambda

/-! ### Equivalence of open-cover Condition (L) and Condition ($\Lambda$) on compact domains -/

section PropositionGH

private theorem exists_phi_upperBound_compact (X : Type*) [MetricSpace X] [CompactSpace X]
    (φ : ComparisonFunction) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x y : X, φ (nndist x y) ≤ D := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨0, le_rfl, fun x ↦ hX.elim x⟩
  · let z₀ : X := hX.some
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall z₀).mp isCompact_univ.isBounded
    let D₀ : ℝ≥0 := Real.toNNReal (2 * max R 0)
    refine ⟨φ D₀, φ.apply_nonneg D₀, fun x y ↦ φ.monotone ?_⟩
    have hx : dist x z₀ ≤ max R 0 :=
      (Metric.mem_closedBall.mp (hR (Set.mem_univ x))).trans (le_max_left R 0)
    have hy : dist y z₀ ≤ max R 0 :=
      (Metric.mem_closedBall.mp (hR (Set.mem_univ y))).trans (le_max_left R 0)
    exact (Real.le_toNNReal_iff_coe_le (by positivity)).mpr
      ((dist_triangle_right x y z₀).trans (by linarith))

private theorem exists_section_norm_bound {X E F : Type*} [CoeFun F (fun _ ↦ X → E)]
    [NormedAddCommGroup E] {A : Set F} {x : X} (hx : TotallyBounded (evalSection A x)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f ∈ A, ‖(f : X → E) x‖ ≤ B := by
  obtain ⟨B₀, hB₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hx.isBounded
  refine ⟨max B₀ 0, le_max_right B₀ 0, fun f hf ↦ ?_⟩
  have hmem : (f : X → E) x ∈ evalSection A x := mem_evalSection.mpr ⟨f, hf, rfl⟩
  have hle : ‖(f : X → E) x‖ ≤ B₀ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hB₀ hmem
  exact hle.trans (le_max_left B₀ 0)

private theorem exists_frequently_of_eventually_exists_fin {N : ℕ} {P : Fin N → ℕ → Prop}
    (hev : ∀ᶠ k in atTop, ∃ i : Fin N, P i k) :
    ∃ i : Fin N, ∃ᶠ k in atTop, P i k := by
  by_contra! hnot
  have hall : ∀ᶠ k in atTop, ∀ i : Fin N, ¬ P i k := Filter.eventually_all.mpr hnot
  have hfalse : ∀ᶠ _ : ℕ in atTop, False :=
    hev.mp (hall.mono fun k hk ⟨i, hpi⟩ ↦ hk i hpi)
  exact Filter.empty_notMem atTop hfalse

private theorem exists_uniform_sup_bound_of_conditionLambda_sub
    {X : Type*} [MetricSpace X] [CompactSpace X] {x₀ : X}
    {E : Type*} [NormedAddCommGroup E] {φ : ComparisonFunction}
    {A : Set (LipSpace φ X x₀ E)} (hA : A.Nonempty)
    (hsec : ∀ x : X, TotallyBounded (evalSection A x))
    (hΛ : SatisfiesConditionLambda φ (A - A)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f ∈ A, ∀ x : X, ‖f x‖ ≤ M := by
  by_contra! hunb
  have hex : ∀ m : ℕ, ∃ f ∈ A, ∃ x : X, (m : ℝ) < ‖f x‖ := fun m ↦ by
    obtain ⟨f, hf, x, hfx⟩ := hunb (m : ℝ) (Nat.cast_nonneg m)
    exact ⟨f, hf, x, hfx⟩
  choose fm hfmA xm hxm using hex
  obtain ⟨y, _, ψ, hψ, hlim⟩ := isCompact_univ.tendsto_subseq fun m ↦ Set.mem_univ (xm m)
  obtain ⟨By, hBy₀, hBy⟩ := exists_section_norm_bound (hsec y)
  by_cases hfreq_eq : ∃ᶠ k in atTop, xm (ψ k) = y
  · obtain ⟨k, hk_ge, hky⟩ := Filter.frequently_atTop.mp hfreq_eq (Nat.ceil By + 1)
    have hgt : By < (k : ℝ) := by
      calc
        By ≤ (Nat.ceil By : ℝ) := Nat.le_ceil By
        _ < (Nat.ceil By + 1 : ℝ) := lt_add_one _
        _ ≤ (k : ℝ) := by exact_mod_cast hk_ge
    have hlt : (k : ℝ) < ‖fm (ψ k) y‖ := by
      have hψk : (k : ℝ) ≤ (ψ k : ℝ) := by exact_mod_cast hψ.id_le k
      simpa [hky] using hψk.trans_lt (hxm (ψ k))
    have hle_y : ‖fm (ψ k) y‖ ≤ By := hBy (fm (ψ k)) (hfmA (ψ k))
    linarith
  · have hev_ne : ∀ᶠ k in atTop, y ≠ xm (ψ k) := by
      rw [Filter.not_frequently] at hfreq_eq
      exact hfreq_eq.mono fun k hk h ↦ hk h.symm
    obtain ⟨δ, N, U, hδ, _, hne, hcov_tube, _, hosc⟩ :=
      (satisfiesConditionLambda_def φ (A - A)).mp hΛ 1 zero_lt_one 1 zero_lt_one
    have hev_dist : ∀ᶠ k in atTop, dist (xm (ψ k)) y < δ :=
      hlim (Metric.ball_mem_nhds y hδ)
    have hev_mem : ∀ᶠ k in atTop, ∃ i : Fin N, ∃ hne' : y ≠ xm (ψ k),
        (⟨(y, xm (ψ k)), hne'⟩ : OffDiag X) ∈ U i := by
      refine (hev_ne.and hev_dist).mono fun k ⟨hne', hdk⟩ ↦ ?_
      have hpt : (⟨(y, xm (ψ k)), hne'⟩ : OffDiag X) ∈ offDiagTube X δ :=
        mem_offDiagTube.mpr ⟨y, by simpa using hδ, hdk⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov_tube hpt)
      exact ⟨i, hne', hi⟩
    obtain ⟨i, hfreq_i⟩ := exists_frequently_of_eventually_exists_fin hev_mem
    obtain ⟨f₀, hf₀A⟩ := hA
    obtain ⟨q₀, hq₀⟩ := hne i
    obtain ⟨D, hD₀, hD⟩ := exists_phi_upperBound_compact X φ
    obtain ⟨B₁, _, hB₁⟩ := exists_section_norm_bound (hsec q₀.1.1)
    obtain ⟨B₂, _, hB₂⟩ := exists_section_norm_bound (hsec q₀.1.2)
    let Bf₀ : ℝ := (1 + D) * ‖f₀‖
    have hBf₀ : ∀ z : X, ‖f₀ z‖ ≤ Bf₀ := fun z ↦
      (LipSpace.norm_apply_le_mul_norm f₀ z).trans
        (mul_le_mul_of_nonneg_right (by linarith [hD z x₀]) (norm_nonneg f₀))
    have hφq₀_pos : 0 < φ (nndist q₀.1.1 q₀.1.2) := φ.apply_pos q₀.nndist_fst_snd_pos
    let Q₀ : ℝ := (B₁ + Bf₀ + B₂ + Bf₀) / φ (nndist q₀.1.1 q₀.1.2)
    let C : ℝ := D * (1 + Q₀) + (By + Bf₀) + Bf₀
    obtain ⟨k, hk_ge, hne', hpk⟩ :=
      Filter.frequently_atTop.mp hfreq_i (Nat.ceil (max C 0) + 1)
    let pk : OffDiag X := ⟨(y, xm (ψ k)), hne'⟩
    let hk : LipSpace φ X x₀ E := fm (ψ k) - f₀
    have hhk_mem : hk ∈ A - A := Set.sub_mem_sub (hfmA (ψ k)) hf₀A
    have hhk_pair : |diffQuotFun φ hk pk - diffQuotFun φ hk q₀| ≤ 1 :=
      (sSup_image_sub_sInf_image_le_iff (hne i)
        (bddBelow_image_diffQuotFun φ hk (U i))
        (hk.isPhiLipschitz.bddAbove_image_diffQuotFun (U i))).mp
        (hosc hk hhk_mem i) pk hpk q₀ hq₀
    have hhk_q₀ : diffQuotFun φ hk q₀ ≤ Q₀ := by
      rw [diffQuotFun_apply]
      refine div_le_div_of_nonneg_right ?_ hφq₀_pos.le
      calc
        ‖hk q₀.1.1 - hk q₀.1.2‖ ≤ ‖hk q₀.1.1‖ + ‖hk q₀.1.2‖ := norm_sub_le _ _
        _ ≤ (‖fm (ψ k) q₀.1.1‖ + ‖f₀ q₀.1.1‖) + (‖fm (ψ k) q₀.1.2‖ + ‖f₀ q₀.1.2‖) :=
          add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
        _ ≤ (B₁ + Bf₀) + (B₂ + Bf₀) := add_le_add
            (add_le_add (hB₁ _ (hfmA _)) (hBf₀ _)) (add_le_add (hB₂ _ (hfmA _)) (hBf₀ _))
        _ = B₁ + Bf₀ + B₂ + Bf₀ := by ring
    have hhk_pk : diffQuotFun φ hk pk ≤ 1 + Q₀ := by
      linarith [(abs_le.mp hhk_pair).2]
    have hφpk_pos : 0 < φ (nndist y (xm (ψ k))) := φ.apply_pos pk.nndist_fst_snd_pos
    have hhk_diff : ‖hk (xm (ψ k)) - hk y‖ ≤ D * (1 + Q₀) := by
      have hdiv : ‖hk y - hk (xm (ψ k))‖ ≤ φ (nndist y (xm (ψ k))) * (1 + Q₀) := by
        have h := (div_le_iff₀ hφpk_pos).mp hhk_pk
        linarith
      rw [norm_sub_rev]
      refine hdiv.trans ?_
      have h1Q : 0 ≤ 1 + Q₀ := by
        have : 0 ≤ diffQuotFun φ hk pk := diffQuotFun_nonneg φ hk pk
        linarith
      exact mul_le_mul_of_nonneg_right (hD y (xm (ψ k))) h1Q
    have hfm_le : ‖fm (ψ k) (xm (ψ k))‖ ≤ C := by
      have hsplit : fm (ψ k) (xm (ψ k)) =
          (hk (xm (ψ k)) - hk y) + hk y + f₀ (xm (ψ k)) := by
        change fm (ψ k) (xm (ψ k)) =
          ((fm (ψ k) (xm (ψ k)) - f₀ (xm (ψ k))) - (fm (ψ k) y - f₀ y)) +
            (fm (ψ k) y - f₀ y) + f₀ (xm (ψ k))
        abel
      have hhky : ‖hk y‖ ≤ By + Bf₀ := by
        have hby_le : ‖fm (ψ k) y‖ ≤ By := hBy _ (hfmA _)
        exact (norm_sub_le (fm (ψ k) y) (f₀ y)).trans (add_le_add hby_le (hBf₀ y))
      rw [hsplit]
      linarith [norm_add_le (hk (xm (ψ k)) - hk y + hk y) (f₀ (xm (ψ k))),
        norm_add_le (hk (xm (ψ k)) - hk y) (hk y), hBf₀ (xm (ψ k))]
    have hgt : C < (k : ℝ) := by
      calc
        C ≤ max C 0 := le_max_left C 0
        _ ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
        _ < (Nat.ceil (max C 0) + 1 : ℝ) := lt_add_one _
        _ ≤ (k : ℝ) := by exact_mod_cast hk_ge
    have hψk : (k : ℝ) ≤ (ψ k : ℝ) := by exact_mod_cast hψ.id_le k
    linarith [hxm (ψ k)]

/-- On a compact metric space `X`, if a nonempty subset `A` of `LipSpace φ X x₀ E` has precompact
evaluation sections `evalSection A x` and `A - A` satisfies Condition ($\Lambda$), then `A` is
bounded in the norm of `LipSpace φ X x₀ E`. -/
theorem isBounded_lipSpace_of_conditionLambda_sub
    {X : Type*} [MetricSpace X] [CompactSpace X] {x₀ : X}
    {E : Type*} [NormedAddCommGroup E] {φ : ComparisonFunction}
    {A : Set (LipSpace φ X x₀ E)} (hA : A.Nonempty)
    (hsec : ∀ x : X, TotallyBounded (evalSection A x))
    (hΛ : SatisfiesConditionLambda φ (A - A)) :
    Bornology.IsBounded A := by
  obtain ⟨M, hM₀, hM⟩ := exists_uniform_sup_bound_of_conditionLambda_sub hA hsec hΛ
  have hsem_bdd : ∃ L : ℝ, 0 ≤ L ∧ ∀ f ∈ A, lipSeminorm φ f ≤ L := by
    by_contra! hunb
    have hex : ∀ m : ℕ, ∃ f ∈ A, ∃ p : OffDiag X, (m : ℝ) < diffQuotFun φ f p := fun m ↦ by
      obtain ⟨f, hfA, hfm⟩ := hunb (m : ℝ) (Nat.cast_nonneg m)
      by_contra! hle_all
      have hle_sem : lipSeminorm φ f ≤ (m : ℝ) := by
        refine (lipSeminorm_le_iff f.isPhiLipschitz (Nat.cast_nonneg m)).mpr fun x y ↦ ?_
        by_cases hxy : x = y
        · subst hxy; simp
        · have hnnd : 0 < nndist x y := by exact_mod_cast dist_pos.mpr hxy
          exact (div_le_iff₀ (φ.apply_pos hnnd)).mp (hle_all f hfA ⟨(x, y), hxy⟩)
      linarith
    choose fm hfmA pm hpm using hex
    obtain ⟨⟨a, b⟩, _, ψ, hψ, hlim⟩ :=
      isCompact_univ.tendsto_subseq fun m ↦ Set.mem_univ (pm m).1
    by_cases hab : a ≠ b
    · have hnnd_ab : 0 < nndist a b := by exact_mod_cast dist_pos.mpr hab
      have hφab_pos : 0 < φ (nndist a b) := φ.apply_pos hnnd_ab
      have hcont_φ : Continuous (fun q : X × X ↦ φ (nndist q.1 q.2)) :=
        φ.continuous.comp continuous_nndist
      have htend_φ : Tendsto (fun k ↦ φ (nndist (pm (ψ k)).1.1 (pm (ψ k)).1.2))
          atTop (𝓝 (φ (nndist a b))) := hcont_φ.continuousAt.tendsto.comp hlim
      have hev_φ : ∀ᶠ k in atTop,
          φ (nndist a b) / 2 < φ (nndist (pm (ψ k)).1.1 (pm (ψ k)).1.2) :=
        (tendsto_order.mp htend_φ).1 (φ (nndist a b) / 2) (half_lt_self hφab_pos)
      obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev_φ
      let C : ℝ := (2 * M) / (φ (nndist a b) / 2)
      let k : ℕ := max K₀ (Nat.ceil (max C 0) + 1)
      have hφ_gt : φ (nndist a b) / 2 < φ (nndist (pm (ψ k)).1.1 (pm (ψ k)).1.2) :=
        hK₀ k (le_max_left _ _)
      have hquot_le : diffQuotFun φ (fm (ψ k)) (pm (ψ k)) ≤ C := by
        rw [diffQuotFun_apply]
        have hnum_le : ‖fm (ψ k) (pm (ψ k)).1.1 - fm (ψ k) (pm (ψ k)).1.2‖ ≤ 2 * M :=
          (norm_sub_le _ _).trans
            (by linarith [hM (fm (ψ k)) (hfmA _) (pm (ψ k)).1.1,
              hM (fm (ψ k)) (hfmA _) (pm (ψ k)).1.2])
        exact (div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hφab_pos) hφ_gt.le).trans
          (div_le_div_of_nonneg_right hnum_le (half_pos hφab_pos).le)
      have hgt : C < (k : ℝ) := by
        calc
          C ≤ max C 0 := le_max_left C 0
          _ ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
          _ < (Nat.ceil (max C 0) + 1 : ℝ) := lt_add_one _
          _ ≤ (k : ℝ) := by exact_mod_cast le_max_right K₀ _
      have hψk : (k : ℝ) ≤ (ψ k : ℝ) := by exact_mod_cast hψ.id_le k
      linarith [hpm (ψ k)]
    · push Not at hab
      subst hab
      obtain ⟨δ, N, U, hδ, _, hne, hcov_tube, _, hosc⟩ :=
        (satisfiesConditionLambda_def φ (A - A)).mp hΛ 1 zero_lt_one 1 zero_lt_one
      have hlim_fst : Tendsto (fun k ↦ (pm (ψ k)).1.1) atTop (𝓝 a) :=
        continuous_fst.continuousAt.tendsto.comp hlim
      have hlim_snd : Tendsto (fun k ↦ (pm (ψ k)).1.2) atTop (𝓝 a) :=
        continuous_snd.continuousAt.tendsto.comp hlim
      have hev_mem : ∀ᶠ k in atTop, ∃ i : Fin N, pm (ψ k) ∈ U i := by
        refine ((hlim_fst.eventually (Metric.ball_mem_nhds a hδ)).and
          (hlim_snd.eventually (Metric.ball_mem_nhds a hδ))).mono fun k ⟨hd₁, hd₂⟩ ↦ ?_
        have hpt : pm (ψ k) ∈ offDiagTube X δ := mem_offDiagTube.mpr ⟨a, hd₁, hd₂⟩
        exact Set.mem_iUnion.mp (hcov_tube hpt)
      obtain ⟨i, hfreq_i⟩ := exists_frequently_of_eventually_exists_fin hev_mem
      obtain ⟨f₀, hf₀A⟩ := hA
      obtain ⟨q₀, hq₀⟩ := hne i
      have hφq₀_pos : 0 < φ (nndist q₀.1.1 q₀.1.2) := φ.apply_pos q₀.nndist_fst_snd_pos
      let C : ℝ := 1 + (4 * M) / φ (nndist q₀.1.1 q₀.1.2) + lipSeminorm φ f₀
      obtain ⟨k, hk_ge, hpk⟩ :=
        Filter.frequently_atTop.mp hfreq_i (Nat.ceil (max C 0) + 1)
      let hk : LipSpace φ X x₀ E := fm (ψ k) - f₀
      have hhk_mem : hk ∈ A - A := Set.sub_mem_sub (hfmA (ψ k)) hf₀A
      have hhk_pair : |diffQuotFun φ hk (pm (ψ k)) - diffQuotFun φ hk q₀| ≤ 1 :=
        (sSup_image_sub_sInf_image_le_iff (hne i)
          (bddBelow_image_diffQuotFun φ hk (U i))
          (hk.isPhiLipschitz.bddAbove_image_diffQuotFun (U i))).mp
          (hosc hk hhk_mem i) (pm (ψ k)) hpk q₀ hq₀
      have hhk_q₀ : diffQuotFun φ hk q₀ ≤ (4 * M) / φ (nndist q₀.1.1 q₀.1.2) := by
        rw [diffQuotFun_apply]
        refine div_le_div_of_nonneg_right ?_ hφq₀_pos.le
        calc
          ‖hk q₀.1.1 - hk q₀.1.2‖ ≤ ‖hk q₀.1.1‖ + ‖hk q₀.1.2‖ := norm_sub_le _ _
          _ ≤ (‖fm (ψ k) q₀.1.1‖ + ‖f₀ q₀.1.1‖) + (‖fm (ψ k) q₀.1.2‖ + ‖f₀ q₀.1.2‖) :=
            add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
          _ ≤ (M + M) + (M + M) := add_le_add
              (add_le_add (hM _ (hfmA _) _) (hM _ hf₀A _))
              (add_le_add (hM _ (hfmA _) _) (hM _ hf₀A _))
          _ = 4 * M := by ring
      have hquot_le : diffQuotFun φ (fm (ψ k)) (pm (ψ k)) ≤ C := by
        have hstep1 := diffQuotFun_le_sub_add φ (fm (ψ k)) f₀ (pm (ψ k))
        have hstep2 : diffQuotFun φ hk (pm (ψ k)) ≤ 1 + diffQuotFun φ hk q₀ := by
          linarith [(abs_le.mp hhk_pair).2]
        have hstep3 := f₀.isPhiLipschitz.diffQuotFun_le_lipSeminorm (pm (ψ k))
        change diffQuotFun φ (fm (ψ k)) (pm (ψ k)) ≤ diffQuotFun φ hk (pm (ψ k)) +
          diffQuotFun φ f₀ (pm (ψ k)) at hstep1
        linarith
      have hgt : C < (k : ℝ) := by
        calc
          C ≤ max C 0 := le_max_left C 0
          _ ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
          _ < (Nat.ceil (max C 0) + 1 : ℝ) := lt_add_one _
          _ ≤ (k : ℝ) := by exact_mod_cast hk_ge
      have hψk : (k : ℝ) ≤ (ψ k : ℝ) := by exact_mod_cast hψ.id_le k
      linarith [hpm (ψ k)]
  obtain ⟨L, _, hL⟩ := hsem_bdd
  refine (Metric.isBounded_iff_subset_closedBall (0 : LipSpace φ X x₀ E)).mpr ⟨M + L, fun f hf ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, LipSpace.norm_def]
  exact add_le_add (hM f hf x₀) (hL f hf)

/-- On a compact metric space `X`, for any nonempty subset `A` of `LipSpace φ X x₀ E` whose
pointwise evaluation sections `evalSection A x` are precompact, `A - A` satisfies the open-cover
Condition (L) if and only if `A - A` satisfies the localized diagonal Condition ($\Lambda$). -/
theorem satisfiesConditionLOpen_sub_iff_conditionLambda_sub
    {X : Type*} [MetricSpace X] [CompactSpace X] {x₀ : X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ComparisonFunction}
    {A : Set (LipSpace φ X x₀ E)} (hA : A.Nonempty)
    (hsec : ∀ x : X, TotallyBounded (evalSection A x)) :
    SatisfiesConditionLOpen φ (A - A) ↔ SatisfiesConditionLambda φ (A - A) := by
  constructor
  · intro hL
    rw [satisfiesConditionLambda_lipSpace_iff_pairwise]
    intro ε hε n hn
    obtain ⟨N, U, hU_open, hU_cov, hU_osc⟩ :=
      (satisfiesConditionLOpen_def φ (A - A)).mp hL ε hε
    have hr_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
      (fun x : X ↦ Metric.ball x (1 / (n : ℝ))) (fun _ ↦ Metric.isOpen_ball)
      (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr_pos⟩)
    classical
    let eqs : s ≃ Fin s.card := s.equivFin
    let c : Fin s.card → X := fun j ↦ (eqs.symm j).1
    have hdiag_cov : {p : X × X | p.1 = p.2} ⊆
        ⋃ j : Fin s.card, Metric.ball (c j) (1 / (n : ℝ)) ×ˢ Metric.ball (c j) (1 / (n : ℝ)) := by
      intro p hp
      obtain ⟨x, hxs, hpx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ p.1))
      have hp2 : p.2 ∈ Metric.ball x (1 / (n : ℝ)) := hp ▸ hpx
      exact Set.mem_iUnion.mpr ⟨eqs ⟨x, hxs⟩, by simpa [c] using And.intro hpx hp2⟩
    obtain ⟨δ, hδ, htube_sub⟩ := exists_uniform_tube_of_diagonal_cover_one_div c hn hdiag_cov
    let V : Fin (N * s.card) → Set (OffDiag X) := fun m ↦
      let ij := finProdFinEquiv.symm m
      {p : OffDiag X |
        p.1 ∈ Metric.ball (c ij.2) (1 / (n : ℝ)) ×ˢ Metric.ball (c ij.2) (1 / (n : ℝ))} ∩ U ij.1
    refine ⟨δ, N * s.card, V, hδ, ?_, ?_, ?_, ?_⟩
    · intro m
      exact ((Metric.isOpen_ball.prod Metric.isOpen_ball).preimage continuous_subtype_val).inter
        (hU_open (finProdFinEquiv.symm m).1)
    · intro p hp
      obtain ⟨x, hx₁, hx₂⟩ := mem_offDiagTube.mp hp
      have hp_tube : p.1 ∈ ⋃ z : X, Metric.ball z δ ×ˢ Metric.ball z δ :=
        Set.mem_iUnion.mpr ⟨x, hx₁, hx₂⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (htube_sub hp_tube)
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU_cov ▸ Set.mem_univ p)
      refine Set.mem_iUnion.mpr ⟨finProdFinEquiv (i, j), ?_⟩
      dsimp only [V]
      rw [Equiv.symm_apply_apply]
      exact ⟨hj, hi⟩
    · refine Set.iUnion_subset fun m p hp ↦ ?_
      exact mem_offDiagTube.mpr ⟨c (finProdFinEquiv.symm m).2, hp.1.1, hp.1.2⟩
    · intro m p hp q hq h hh
      exact hU_osc (finProdFinEquiv.symm m).1 p hp.2 q hq.2 h hh
  · intro hΛ
    have hbdd : Bornology.IsBounded A := isBounded_lipSpace_of_conditionLambda_sub hA hsec hΛ
    rw [satisfiesConditionLOpen_def]
    intro ε hε
    obtain ⟨δ, k, U₁, hδ, hU₁_open, hU₁_cov, _, hU₁_osc⟩ :=
      (satisfiesConditionLambda_lipSpace_iff_pairwise (A - A)).mp hΛ ε hε 1 zero_lt_one
    have hδ₄ : 0 < δ / 4 := by positivity
    obtain ⟨M, W, hW_open, _, hW_cov, hW_osc⟩ :=
      exists_open_cover_offDiagStrip hA hbdd hsec hδ₄ (half_pos hε)
    choose G hG_open hG_pre using fun j : Fin M ↦ isOpen_induced_iff.mp (hW_open j)
    let S : Set ((X × X) × X) := {q | dist q.1.1 q.2 ≤ δ / 2 ∧ dist q.1.2 q.2 ≤ δ / 2}
    have hS_closed : IsClosed S :=
      (isClosed_le ((continuous_fst.comp continuous_fst).dist continuous_snd)
        continuous_const).inter
        (isClosed_le ((continuous_snd.comp continuous_fst).dist continuous_snd) continuous_const)
    let C : Set (X × X) := Prod.fst '' S
    have hC_closed : IsClosed C := (hS_closed.isCompact.image continuous_fst).isClosed
    have hCc_strip : Cᶜ ⊆ offDiagStripSet X (δ / 4) := by
      intro p hp
      rw [mem_offDiagStripSet]
      intro z ⟨hz₁, hz₂⟩
      exact hp ⟨(p, z), ⟨by linarith, by linarith⟩, rfl⟩
    let U₂ : Fin M → Set (OffDiag X) := fun j ↦ {p : OffDiag X | p.1 ∈ G j ∩ Cᶜ}
    have hU₂_open : ∀ j : Fin M, IsOpen (U₂ j) := fun j ↦
      ((hG_open j).inter hC_closed.isOpen_compl).preimage continuous_subtype_val
    let U_all : Fin (k + M) → Set (OffDiag X) := fun m ↦ Sum.elim U₁ U₂ (finSumFinEquiv.symm m)
    refine ⟨k + M, U_all, ?_, ?_, ?_⟩
    · intro m
      dsimp only [U_all]
      rcases finSumFinEquiv.symm m with i | j
      · exact hU₁_open i
      · exact hU₂_open j
    · refine Set.eq_univ_iff_forall.mpr fun p ↦ ?_
      by_cases hpC : p.1 ∈ C
      · obtain ⟨⟨_, z⟩, ⟨hz₁, hz₂⟩, rfl⟩ := hpC
        have hp_tube : p ∈ offDiagTube X δ :=
          mem_offDiagTube.mpr ⟨z, by linarith, by linarith⟩
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU₁_cov hp_tube)
        refine Set.mem_iUnion.mpr ⟨finSumFinEquiv (Sum.inl i), ?_⟩
        dsimp only [U_all]
        rw [Equiv.symm_apply_apply]
        exact hi
      · have hp_strip : p.1 ∈ offDiagStripSet X (δ / 4) := hCc_strip hpC
        let p' : OffDiagStrip X (δ / 4) := ⟨p.1, hp_strip⟩
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hW_cov ▸ Set.mem_univ p')
        have hpG : p.1 ∈ G j := by
          rw [← hG_pre j] at hj
          exact hj
        refine Set.mem_iUnion.mpr ⟨finSumFinEquiv (Sum.inr j), ?_⟩
        dsimp only [U_all]
        rw [Equiv.symm_apply_apply]
        exact ⟨hpG, hpC⟩
    · intro m p hp q hq h hh
      dsimp only [U_all] at hp hq
      rcases hsum : finSumFinEquiv.symm m with i | j
      · rw [hsum] at hp hq
        exact hU₁_osc i p hp q hq h hh
      · rw [hsum] at hp hq
        dsimp only [Sum.elim_inr, U₂, Set.mem_ofPred_eq] at hp hq
        rcases Set.mem_sub.mp hh with ⟨f, hfA, g, hgA, rfl⟩
        let p' : OffDiagStrip X (δ / 4) := ⟨p.1, hCc_strip hp.2⟩
        let q' : OffDiagStrip X (δ / 4) := ⟨q.1, hCc_strip hq.2⟩
        have hp'W : p' ∈ W j := by rw [← hG_pre j]; exact hp.1
        have hq'W : q' ∈ W j := by rw [← hG_pre j]; exact hq.1
        have hp_eq : offDiagStripToOffDiag hδ₄ p' = p := Subtype.ext rfl
        have hq_eq : offDiagStripToOffDiag hδ₄ q' = q := Subtype.ext rfl
        have hnorm_p : ‖deLeeuwStripBCF φ hδ₄ (f - g) p'‖ = diffQuotFun φ (f - g) p := by
          rw [deLeeuwStripBCF_eq_deLeeuwMap, hp_eq, deLeeuwMap_apply, ← deLeeuwFun_apply,
            norm_deLeeuwFun]
          rfl
        have hnorm_q : ‖deLeeuwStripBCF φ hδ₄ (f - g) q'‖ = diffQuotFun φ (f - g) q := by
          rw [deLeeuwStripBCF_eq_deLeeuwMap, hq_eq, deLeeuwMap_apply, ← deLeeuwFun_apply,
            norm_deLeeuwFun]
          rfl
        change |diffQuotFun φ (f - g) p - diffQuotFun φ (f - g) q| ≤ ε
        rw [← hnorm_p, ← hnorm_q]
        refine (abs_norm_sub_norm_le _ _).trans ?_
        rw [deLeeuwStripBCF_sub]
        calc
          ‖(deLeeuwStripBCF φ hδ₄ f - deLeeuwStripBCF φ hδ₄ g) p' -
              (deLeeuwStripBCF φ hδ₄ f - deLeeuwStripBCF φ hδ₄ g) q'‖
            = ‖(deLeeuwStripBCF φ hδ₄ f p' - deLeeuwStripBCF φ hδ₄ f q') -
                (deLeeuwStripBCF φ hδ₄ g p' - deLeeuwStripBCF φ hδ₄ g q')‖ := by
              simp only [sub_apply]
              abel_nf
          _ ≤ ‖deLeeuwStripBCF φ hδ₄ f p' - deLeeuwStripBCF φ hδ₄ f q'‖ +
                ‖deLeeuwStripBCF φ hδ₄ g p' - deLeeuwStripBCF φ hδ₄ g q'‖ := norm_sub_le _ _
          _ ≤ ε / 2 + ε / 2 :=
              add_le_add (hW_osc j p' hp'W q' hq'W f hfA) (hW_osc j p' hp'W q' hq'W g hgA)
          _ = ε := add_halves ε

/-- Equivalence between Condition (L) (with arbitrary covers) and Condition ($\Lambda$) on `A - A`
over a compact metric space `X` whenever `A` is nonempty with precompact sections. -/
theorem satisfiesConditionL_sub_iff_conditionLambda_sub
    {X : Type*} [MetricSpace X] [CompactSpace X] {x₀ : X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ComparisonFunction}
    {A : Set (LipSpace φ X x₀ E)} (hA : A.Nonempty)
    (hsec : ∀ x : X, TotallyBounded (evalSection A x)) :
    SatisfiesConditionL φ (A - A) ↔ SatisfiesConditionLambda φ (A - A) :=
  (satisfiesConditionL_lipSpace_iff_open (A - A)).trans
    (satisfiesConditionLOpen_sub_iff_conditionLambda_sub hA hsec)

end PropositionGH

/-! ### Localized compact-domain precompactness criteria in $\mathrm{Lip}_\varphi$,
$\mathrm{BLip}_\varphi$, and $\mathrm{Lip}_0$ -/

section CompactDomainCriteria

/-- Localized precompactness criterion in $\mathrm{Lip}_\varphi(X, E)$ on a compact metric space
$X$: a nonempty subset $A$ is precompact if and only if $A - A$ satisfies Condition ($\Lambda$) and
every pointwise evaluation section $A(x)$ is precompact in $E$. -/
theorem totallyBounded_lipSpace_compactSpace_iff
    {X : Type*} [MetricSpace X] [CompactSpace X] {x₀ : X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ComparisonFunction} {A : Set (LipSpace φ X x₀ E)} (hA : A.Nonempty) :
    TotallyBounded A ↔
      SatisfiesConditionLambda φ (A - A) ∧ ∀ x : X, TotallyBounded (evalSection A x) := by
  rw [totallyBounded_lipSpace_iff hA]
  exact and_congr_left fun hsec ↦ satisfiesConditionL_sub_iff_conditionLambda_sub hA hsec

/-- Localized relative compactness criterion in $\mathrm{Lip}_\varphi(X, E)$ on a compact metric
space $X$ when $E$ is a Banach space. -/
theorem isCompact_closure_lipSpace_compactSpace_iff
    {X : Type*} [MetricSpace X] [CompactSpace X] {x₀ : X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : ComparisonFunction} {A : Set (LipSpace φ X x₀ E)} (hA : A.Nonempty) :
    IsCompact (closure A) ↔
      SatisfiesConditionLambda φ (A - A) ∧ ∀ x : X, TotallyBounded (evalSection A x) := by
  rw [← totallyBounded_iff_isCompact_closure, totallyBounded_lipSpace_compactSpace_iff hA]

/-- Localized precompactness criterion in $\mathrm{BLip}_\varphi(X, E)$ on a compact metric space
$X$: because $\mathrm{BLip}_\varphi(X, E)$ and $\mathrm{Lip}_\varphi(X, E)$ carry equivalent norms
on compact domains, Condition (B) is redundant and precompactness is characterized by Condition
($\Lambda$) on $A - A$ together with precompactness of every pointwise evaluation section $A(x)$. -/
theorem totallyBounded_blipSpace_compactSpace_iff
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ComparisonFunction} {A : Set (BLipSpace φ X E)} (hA : A.Nonempty) :
    TotallyBounded A ↔
      SatisfiesConditionLambda φ (A - A) ∧ ∀ x : X, TotallyBounded (evalSection A x) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have hsub : Subsingleton (BLipSpace φ X E) :=
      ⟨fun f g ↦ BLipSpace.ext (BoundedContinuousFunction.ext fun x ↦ hX.elim x)⟩
    have htb : TotallyBounded A :=
      (Set.Subsingleton.finite A.subsingleton_of_subsingleton).totallyBounded
    have hΛ : SatisfiesConditionLambda φ (A - A) := by
      rw [satisfiesConditionLambda_def]
      refine fun _ _ _ _ ↦ ⟨1, 0, Fin.elim0, zero_lt_one, fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun p _ ↦ hX.elim p.1.1, Set.iUnion_subset fun i ↦ i.elim0, fun _ _ i ↦ i.elim0⟩
    exact ⟨fun _ ↦ ⟨hΛ, fun x ↦ hX.elim x⟩, fun _ ↦ htb⟩
  · let x₀ : X := hX.some
    let e := BLipSpace.equivLipSpaceOfCompactCLE ℝ φ X E x₀
    have htb_equiv : TotallyBounded A ↔ TotallyBounded (e '' A) := by
      refine ⟨fun h ↦ h.image e.toContinuousLinearMap.uniformContinuous, fun h ↦ ?_⟩
      have h' := h.image e.symm.toContinuousLinearMap.uniformContinuous
      rw [Set.image_image] at h'
      simpa using h'
    have hsub_eq : e '' A - e '' A = e '' (A - A) :=
      (Set.image_sub e.toLinearEquiv.toAddEquiv.toAddMonoidHom).symm
    have hΛ_equiv : SatisfiesConditionLambda φ (e '' (A - A)) ↔
        SatisfiesConditionLambda φ (A - A) := by
      rw [satisfiesConditionLambda_def, satisfiesConditionLambda_def]
      simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      rfl
    have hsec_eq : ∀ x : X, evalSection (e '' A) x = evalSection A x := fun x ↦ by
      ext v
      simp only [mem_evalSection, Set.mem_image, exists_exists_and_eq_and]
      rfl
    rw [htb_equiv, totallyBounded_lipSpace_compactSpace_iff (hA.image e), hsub_eq, hΛ_equiv]
    simp_rw [hsec_eq]

/-- Compact-domain precompactness criterion in $\mathrm{BLip}_\varphi(X, E)$ formulated with
Condition (L) on $A - A$ (confirming redundancy of Condition (B) when $X$ is compact). -/
theorem totallyBounded_blipSpace_compactSpace_iff_conditionL
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ComparisonFunction} {A : Set (BLipSpace φ X E)} (hA : A.Nonempty) :
    TotallyBounded A ↔
      SatisfiesConditionL φ (A - A) ∧ ∀ x : X, TotallyBounded (evalSection A x) := by
  refine ⟨fun h ↦ ?_, fun ⟨hL, hsec⟩ ↦ ?_⟩
  · obtain ⟨hL, _, hsec⟩ := (totallyBounded_blipSpace_iff hA).mp h
    exact ⟨hL, hsec⟩
  · rcases isEmpty_or_nonempty X with hX | hX
    · have _ : Subsingleton (BLipSpace φ X E) :=
        ⟨fun f g ↦ BLipSpace.ext (BoundedContinuousFunction.ext fun x ↦ hX.elim x)⟩
      exact (Set.Subsingleton.finite A.subsingleton_of_subsingleton).totallyBounded
    · let x₀ : X := hX.some
      let e := BLipSpace.equivLipSpaceOfCompactCLE ℝ φ X E x₀
      have hL_img : SatisfiesConditionL φ (e '' A - e '' A) := by
        have hsub_eq : e '' A - e '' A = e '' (A - A) :=
          (Set.image_sub e.toLinearEquiv.toAddEquiv.toAddMonoidHom).symm
        rw [hsub_eq, satisfiesConditionL_def]
        intro ε hε
        obtain ⟨N, U, hcov, hosc⟩ := (satisfiesConditionL_def φ (A - A)).mp hL ε hε
        refine ⟨N, U, hcov, fun i p hp q hq g hg ↦ ?_⟩
        rcases hg with ⟨f, hf, rfl⟩
        exact hosc i p hp q hq f hf
      have hsec_img : ∀ x : X, TotallyBounded (evalSection (e '' A) x) := fun x ↦ by
        convert hsec x using 1
        ext v
        simp only [mem_evalSection, Set.mem_image, exists_exists_and_eq_and]
        rfl
      have htb_img := (totallyBounded_lipSpace_iff (hA.image e)).mpr ⟨hL_img, hsec_img⟩
      have h' := htb_img.image e.symm.toContinuousLinearMap.uniformContinuous
      rw [Set.image_image] at h'
      simpa using h'

/-- Localized relative compactness criterion in $\mathrm{BLip}_\varphi(X, E)$ on a compact metric
space $X$ when $E$ is a Banach space. -/
theorem isCompact_closure_blipSpace_compactSpace_iff
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : ComparisonFunction} {A : Set (BLipSpace φ X E)} (hA : A.Nonempty) :
    IsCompact (closure A) ↔
      SatisfiesConditionLambda φ (A - A) ∧ ∀ x : X, TotallyBounded (evalSection A x) := by
  rw [← totallyBounded_iff_isCompact_closure, totallyBounded_blipSpace_compactSpace_iff hA]

/-- Localized precompactness criterion in the basepoint-vanishing Lipschitz space
$\mathrm{Lip}_0(X, E)$ on a compact metric space $X$. -/
theorem totallyBounded_lipZeroSpace_compactSpace_iff
    {X : Type*} [MetricSpace X] [CompactSpace X] {x₀ : X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set (LipZeroSpace X x₀ E)} (hA : A.Nonempty) :
    TotallyBounded A ↔
      SatisfiesConditionLambda idComparison (A - A) ∧
        ∀ x : X, TotallyBounded (evalSection A x) := by
  let ι := LipZeroSpace.toLipSpaceLIE ℝ X x₀ E
  rw [← totallyBounded_image_iff ι.isometry.isUniformInducing,
    totallyBounded_lipSpace_compactSpace_iff (hA.image ι)]
  have hsub : (ι '' A) - (ι '' A) = LipZeroSpace.toLipSpace '' (A - A) :=
    (Set.image_sub ι.toLinearMap.toAddMonoidHom).symm
  have hsec : ∀ x : X, evalSection (ι '' A) x = evalSection A x := fun x ↦ by
    ext e
    simp only [mem_evalSection, Set.mem_image, exists_exists_and_eq_and]
    rfl
  rw [hsub, ← satisfiesConditionLambda_lipZeroSpace_iff_lipSpace]
  simp_rw [hsec]

/-- Localized relative compactness criterion in $\mathrm{Lip}_0(X, E)$ on a compact metric space
$X$ when $E$ is a Banach space. -/
theorem isCompact_closure_lipZeroSpace_compactSpace_iff
    {X : Type*} [MetricSpace X] [CompactSpace X] {x₀ : X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : Set (LipZeroSpace X x₀ E)} (hA : A.Nonempty) :
    IsCompact (closure A) ↔
      SatisfiesConditionLambda idComparison (A - A) ∧
        ∀ x : X, TotallyBounded (evalSection A x) := by
  rw [← totallyBounded_iff_isCompact_closure, totallyBounded_lipZeroSpace_compactSpace_iff hA]

end CompactDomainCriteria

/-! ### Compact $\ell^\infty$ sequence example refuting replacement of ($\Lambda$)/(L) by (LDS) -/

section LinfCompactSeqExample

/-- Sequence of points in $\ell^\infty(\mathbb{N}, \mathbb{R})$ with `linfSeqPoint 0 = 0` and, for
`n : ℕ`, `linfSeqPoint (n + 1)` equal to `1 / (n + 1)` in coordinate `n` and `0` elsewhere. -/
noncomputable def linfSeqPoint : ℕ → lp (fun _ : ℕ ↦ ℝ) ∞
  | 0 => 0
  | n + 1 => lp.single ∞ n (1 / (n + 1 : ℝ))

/-- Evaluation of `linfSeqPoint` at `0`. -/
@[simp, grind =]
theorem linfSeqPoint_zero : linfSeqPoint 0 = 0 := rfl

/-- Evaluation of `linfSeqPoint` at `n + 1`. -/
@[simp, grind =]
theorem linfSeqPoint_succ (n : ℕ) :
    linfSeqPoint (n + 1) = lp.single ∞ n (1 / (n + 1 : ℝ)) := rfl

/-- Norm formula `‖linfSeqPoint (n + 1)‖ = 1 / (n + 1)` in $\ell^\infty(\mathbb{N}, \mathbb{R})$. -/
@[grind =]
theorem norm_linfSeqPoint_succ (n : ℕ) :
    ‖linfSeqPoint (n + 1)‖ = 1 / (n + 1 : ℝ) := by
  rw [linfSeqPoint_succ, lp.norm_single ENNReal.zero_lt_top, Real.norm_of_nonneg (by positivity)]

/-- For every `n : ℕ`, `linfSeqPoint (n + 1)` is nonzero. -/
theorem linfSeqPoint_succ_ne_zero (n : ℕ) : linfSeqPoint (n + 1) ≠ 0 := by
  intro h
  have hnorm : ‖linfSeqPoint (n + 1)‖ = 0 := by rw [h, norm_zero]
  rw [norm_linfSeqPoint_succ] at hnorm
  linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]

/-- The sequence `linfSeqPoint` converges to `0` in $\ell^\infty(\mathbb{N}, \mathbb{R})$. -/
theorem tendsto_linfSeqPoint : Tendsto linfSeqPoint atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, ← tendsto_add_atTop_iff_nat 1]
  have hfun : (fun n : ℕ ↦ ‖linfSeqPoint (n + 1)‖) = fun n : ℕ ↦ 1 / (n + 1 : ℝ) :=
    funext norm_linfSeqPoint_succ
  rw [hfun]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- Compact metric subspace $X = \{x_n \mid n \in \mathbb{N}\}$ of
$\ell^\infty(\mathbb{N}, \mathbb{R})$ consisting of `linfSeqPoint` and its limit `0`. -/
abbrev LinfCompactSeq : Type := ↥(Set.range linfSeqPoint)

/-- Distinguished zero basepoint `x_0 = 0` in `LinfCompactSeq`. -/
noncomputable def linfZeroPoint : LinfCompactSeq := ⟨0, ⟨0, rfl⟩⟩

/-- Underlying $\ell^\infty$ vector of `linfZeroPoint`. -/
@[simp, grind =]
theorem coe_linfZeroPoint : (linfZeroPoint : lp (fun _ : ℕ ↦ ℝ) ∞) = 0 := rfl

/-- Nonzero sequence points `x_{n+1}` bundled as elements of `LinfCompactSeq`. -/
noncomputable def linfPosPoint (n : ℕ) : LinfCompactSeq :=
  ⟨linfSeqPoint (n + 1), ⟨n + 1, rfl⟩⟩

/-- Underlying $\ell^\infty$ vector of `linfPosPoint n`. -/
@[simp, grind =]
theorem coe_linfPosPoint (n : ℕ) :
    (linfPosPoint n : lp (fun _ : ℕ ↦ ℝ) ∞) = linfSeqPoint (n + 1) := rfl

/-- Every `linfPosPoint n` is distinct from the basepoint `linfZeroPoint`. -/
theorem linfPosPoint_ne_zero (n : ℕ) : linfPosPoint n ≠ linfZeroPoint := by
  intro h
  exact linfSeqPoint_succ_ne_zero n (congrArg Subtype.val h)

/-- Compactness of `Set.range linfSeqPoint` in $\ell^\infty(\mathbb{N}, \mathbb{R})$. -/
theorem isCompact_range_linfSeqPoint : IsCompact (Set.range linfSeqPoint) := by
  have hrange : Set.range linfSeqPoint =
      insert (0 : lp (fun _ : ℕ ↦ ℝ) ∞) (Set.range fun n : ℕ ↦ linfSeqPoint (n + 1)) := by
    ext y
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨_ | n, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨n, rfl⟩
    · rintro (rfl | ⟨n, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨n + 1, rfl⟩
  have htend : Tendsto (fun n : ℕ ↦ linfSeqPoint (n + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr tendsto_linfSeqPoint
  rw [hrange]
  exact htend.isCompact_insert_range

/-- Compactness instance for the metric space `LinfCompactSeq`. -/
instance instCompactSpaceLinfCompactSeq : CompactSpace LinfCompactSeq :=
  isCompact_iff_compactSpace.mp isCompact_range_linfSeqPoint

/-- Linear-scaling Lipschitz map $f_a \colon X \to \ell^\infty(\mathbb{N}, \mathbb{R})$ given by
$f_a(x) = a x$ for $a \in \mathbb{R}$. -/
noncomputable def linfScaleLip (a : ℝ) :
    LipSpace idComparison LinfCompactSeq linfZeroPoint (lp (fun _ : ℕ ↦ ℝ) ∞) where
  toFun x := a • (x : lp (fun _ : ℕ ↦ ℝ) ∞)
  isPhiLipschitz' := by
    refine isPhiLipschitz_of_le (C := |a|) fun x y ↦ ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, idComparison_apply, coe_nndist, Subtype.dist_eq,
      dist_eq_norm]

/-- Pointwise evaluation formula for `linfScaleLip a`. -/
@[simp, grind =]
theorem linfScaleLip_apply (a : ℝ) (x : LinfCompactSeq) :
    linfScaleLip a x = a • (x : lp (fun _ : ℕ ↦ ℝ) ∞) := rfl

/-- For every off-diagonal pair `p : OffDiag LinfCompactSeq` and scalars `a, b : ℝ`, the scalar
difference quotient of `linfScaleLip a - linfScaleLip b` at `p` equals `|a - b|`. -/
theorem diffQuotFun_linfScaleLip_sub (a b : ℝ) (p : OffDiag LinfCompactSeq) :
    diffQuotFun idComparison (linfScaleLip a - linfScaleLip b) p = |a - b| := by
  have hd_pos : 0 < ‖(p.1.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - (p.1.2 : lp (fun _ : ℕ ↦ ℝ) ∞)‖ := by
    rw [← dist_eq_norm, ← Subtype.dist_eq]
    exact p.dist_fst_snd_pos
  rw [diffQuotFun_apply, idComparison_apply, coe_nndist, Subtype.dist_eq, dist_eq_norm]
  have hsub : (linfScaleLip a - linfScaleLip b) p.1.1 -
      (linfScaleLip a - linfScaleLip b) p.1.2 =
      (a - b) • ((p.1.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - (p.1.2 : lp (fun _ : ℕ ↦ ℝ) ∞)) := by
    change (a • (p.1.1 : lp (fun _ : ℕ ↦ ℝ) ∞) - b • (p.1.1 : lp (fun _ : ℕ ↦ ℝ) ∞)) -
        (a • (p.1.2 : lp (fun _ : ℕ ↦ ℝ) ∞) - b • (p.1.2 : lp (fun _ : ℕ ↦ ℝ) ∞)) = _
    rw [← sub_smul, ← sub_smul, ← smul_sub]
  rw [hsub, norm_smul, Real.norm_eq_abs, mul_div_cancel_right₀ _ hd_pos.ne']

/-- The parameterization `linfScaleLip : ℝ → LipSpace ...` is an isometry. -/
theorem isometry_linfScaleLip : Isometry linfScaleLip := by
  refine Isometry.of_dist_eq fun a b ↦ ?_
  rw [dist_eq_norm, Real.dist_eq, LipSpace.norm_def]
  have hbase : ‖(linfScaleLip a - linfScaleLip b) linfZeroPoint‖ = 0 := by
    change ‖linfScaleLip a linfZeroPoint - linfScaleLip b linfZeroPoint‖ = 0
    simp
  have hsem : lipSeminorm idComparison (linfScaleLip a - linfScaleLip b) = |a - b| := by
    refine le_antisymm ?_ ?_
    · refine (lipSeminorm_le_iff (linfScaleLip a - linfScaleLip b).isPhiLipschitz
        (abs_nonneg _)).mpr fun x y ↦ ?_
      by_cases hxy : x = y
      · subst hxy; simp
      · have hnnd : 0 < nndist x y := by exact_mod_cast dist_pos.mpr hxy
        exact (div_le_iff₀ (idComparison.apply_pos hnnd)).mp
          (diffQuotFun_linfScaleLip_sub a b ⟨(x, y), hxy⟩).le
    · let p₀ : OffDiag LinfCompactSeq := ⟨(linfPosPoint 0, linfZeroPoint), linfPosPoint_ne_zero 0⟩
      exact (diffQuotFun_linfScaleLip_sub a b p₀).symm.trans_le
        ((linfScaleLip a - linfScaleLip b).isPhiLipschitz.diffQuotFun_le_lipSeminorm p₀)
  rw [hbase, zero_add, hsem]

/-- The compact scaling family $A = \{f_a \mid a \in [0, 1]\} \subseteq
\mathrm{Lip}(X, \ell^\infty(\mathbb{N}, \mathbb{R}))$. -/
noncomputable def linfScaleFamily :
    Set (LipSpace idComparison LinfCompactSeq linfZeroPoint (lp (fun _ : ℕ ↦ ℝ) ∞)) :=
  linfScaleLip '' Set.Icc (0 : ℝ) 1

/-- Unfolding equation for `linfScaleFamily`. -/
theorem linfScaleFamily_def :
    linfScaleFamily = linfScaleLip '' Set.Icc (0 : ℝ) 1 := rfl

/-- `linfScaleFamily` is nonempty. -/
theorem nonempty_linfScaleFamily : linfScaleFamily.Nonempty :=
  (Set.nonempty_Icc.mpr zero_le_one).image linfScaleLip

/-- `linfScaleFamily` is infinite. -/
theorem infinite_linfScaleFamily : linfScaleFamily.Infinite :=
  (Set.Icc_infinite zero_lt_one).image isometry_linfScaleLip.injective.injOn

/-- `linfScaleFamily` is a compact subset of
`LipSpace idComparison LinfCompactSeq linfZeroPoint (lp (fun _ : ℕ ↦ ℝ) ∞)`. -/
theorem isCompact_linfScaleFamily : IsCompact linfScaleFamily :=
  isCompact_Icc.image isometry_linfScaleLip.continuous

/-- `linfScaleFamily` is precompact (totally bounded) in
`LipSpace idComparison LinfCompactSeq linfZeroPoint (lp (fun _ : ℕ ↦ ℝ) ∞)`. -/
theorem totallyBounded_linfScaleFamily : TotallyBounded linfScaleFamily :=
  isCompact_linfScaleFamily.totallyBounded

/-- At the zero basepoint `linfZeroPoint`, the evaluation section of `linfScaleFamily` is the
singleton `{0}`. -/
theorem evalSection_linfScaleFamily_zero :
    evalSection linfScaleFamily linfZeroPoint = {0} := by
  ext v
  simp only [mem_evalSection, linfScaleFamily_def, Set.mem_image, exists_exists_and_eq_and,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, _, rfl⟩
    change linfScaleLip a linfZeroPoint = 0
    simp
  · rintro rfl
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    change linfScaleLip 0 linfZeroPoint = 0
    simp

/-- For each `n : ℕ`, the evaluation section `evalSection linfScaleFamily (linfPosPoint n)` is
homeomorphic to the unit interval `[0, 1]`. -/
noncomputable def homeomorphIccEvalSectionLinfScaleFamily (n : ℕ) :
    Set.Icc (0 : ℝ) 1 ≃ₜ evalSection linfScaleFamily (linfPosPoint n) := by
  let φfun : Set.Icc (0 : ℝ) 1 → evalSection linfScaleFamily (linfPosPoint n) :=
    fun a ↦ ⟨(a : ℝ) • linfSeqPoint (n + 1),
      mem_evalSection.mpr ⟨linfScaleLip a.1, ⟨a.1, a.2, rfl⟩, by
        change linfScaleLip a.1 (linfPosPoint n) = (a : ℝ) • linfSeqPoint (n + 1)
        simp⟩⟩
  have hφ_cont : Continuous φfun :=
    (continuous_subtype_val.smul continuous_const).subtype_mk _
  have hφ_bij : Function.Bijective φfun := by
    refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
    · have hval : (a : ℝ) • linfSeqPoint (n + 1) = (b : ℝ) • linfSeqPoint (n + 1) :=
        congrArg Subtype.val hab
      have hsub : ((a : ℝ) - (b : ℝ)) • linfSeqPoint (n + 1) = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact hval
      rcases smul_eq_zero.mp hsub with h_eq | h_zero
      · exact Subtype.ext (sub_eq_zero.mp h_eq)
      · exact False.elim (linfSeqPoint_succ_ne_zero n h_zero)
    · obtain ⟨_, ⟨a, ha, rfl⟩, hy⟩ := mem_evalSection.mp y.2
      refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
      have hy' : linfScaleLip a (linfPosPoint n) = y.1 := hy
      simpa [φfun] using hy'
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φfun hφ_bij) hφ_cont

/-- Every pointwise evaluation section `evalSection linfScaleFamily x` (`x : LinfCompactSeq`) is
compact in $\ell^\infty(\mathbb{N}, \mathbb{R})$. -/
theorem isCompact_evalSection_linfScaleFamily (x : LinfCompactSeq) :
    IsCompact (evalSection linfScaleFamily x) := by
  have heq : evalSection linfScaleFamily x =
      (fun a : ℝ ↦ a • (x : lp (fun _ : ℕ ↦ ℝ) ∞)) '' Set.Icc (0 : ℝ) 1 := by
    ext v
    simp only [mem_evalSection, linfScaleFamily_def, Set.mem_image, exists_exists_and_eq_and]
    rfl
  rw [heq]
  exact isCompact_Icc.image (continuous_id.smul continuous_const)

/-- Every pointwise evaluation section `evalSection linfScaleFamily x` (`x : LinfCompactSeq`) is
precompact in $\ell^\infty(\mathbb{N}, \mathbb{R})$. -/
theorem totallyBounded_evalSection_linfScaleFamily (x : LinfCompactSeq) :
    TotallyBounded (evalSection linfScaleFamily x) :=
  (isCompact_evalSection_linfScaleFamily x).totallyBounded

/-- The algebraic difference `linfScaleFamily - linfScaleFamily` satisfies the open-cover
Condition (L) via the single open cover piece `Set.univ` (`\tilde{X}`). -/
theorem satisfiesConditionLOpen_sub_linfScaleFamily :
    SatisfiesConditionLOpen idComparison (linfScaleFamily - linfScaleFamily) := by
  rw [satisfiesConditionLOpen_def]
  intro ε hε
  refine ⟨1, fun _ ↦ Set.univ, fun _ ↦ isOpen_univ,
    Set.eq_univ_iff_forall.mpr fun _ ↦ Set.mem_iUnion.mpr ⟨0, trivial⟩,
    fun _ p _ q _ h hh ↦ ?_⟩
  rcases Set.mem_sub.mp hh with ⟨_, ⟨a, _, rfl⟩, _, ⟨b, _, rfl⟩, rfl⟩
  change |diffQuotFun idComparison (linfScaleLip a - linfScaleLip b) p -
    diffQuotFun idComparison (linfScaleLip a - linfScaleLip b) q| ≤ ε
  rw [diffQuotFun_linfScaleLip_sub, diffQuotFun_linfScaleLip_sub, sub_self, abs_zero]
  exact hε.le

/-- The algebraic difference `linfScaleFamily - linfScaleFamily` satisfies the localized diagonal
Condition ($\Lambda$). -/
theorem satisfiesConditionLambda_sub_linfScaleFamily :
    SatisfiesConditionLambda idComparison (linfScaleFamily - linfScaleFamily) :=
  (satisfiesConditionLOpen_sub_iff_conditionLambda_sub nonempty_linfScaleFamily
    totallyBounded_evalSection_linfScaleFamily).mp satisfiesConditionLOpen_sub_linfScaleFamily

private noncomputable def linfPosZeroOffDiag (n : ℕ) : OffDiag LinfCompactSeq :=
  ⟨(linfPosPoint n, linfZeroPoint), linfPosPoint_ne_zero n⟩

private theorem deLeeuwFun_linfScaleLip_one_posZero (n : ℕ) :
    deLeeuwFun idComparison (linfScaleLip 1) (linfPosZeroOffDiag n) =
      lp.single ∞ n (1 : ℝ) := by
  rw [deLeeuwFun_apply, linfScaleLip_apply, linfScaleLip_apply, one_smul, one_smul]
  change (idComparison (nndist (linfPosPoint n) linfZeroPoint))⁻¹ •
    (linfSeqPoint (n + 1) - 0) = lp.single ∞ n (1 : ℝ)
  have hdist : idComparison (nndist (linfPosPoint n) linfZeroPoint) = 1 / (n + 1 : ℝ) := by
    rw [idComparison_apply, coe_nndist, Subtype.dist_eq, coe_linfPosPoint, coe_linfZeroPoint,
      dist_zero_right, norm_linfSeqPoint_succ]
  rw [hdist, sub_zero, linfSeqPoint_succ]
  ext k
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
  by_cases hkn : k = n
  · subst hkn
    rw [Pi.single_eq_same, Pi.single_eq_same]
    have hpos : (1 / (k + 1 : ℝ)) ≠ 0 := by positivity
    exact inv_mul_cancel₀ hpos
  · rw [Pi.single_eq_of_ne hkn, Pi.single_eq_of_ne hkn, mul_zero]

private theorem norm_single_sub_single_eq_one {n m : ℕ} (hnm : n ≠ m) :
    ‖(lp.single ∞ n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) ∞) - lp.single ∞ m (1 : ℝ)‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
    change ‖(lp.single ∞ n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) ∞) k -
      (lp.single ∞ m (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) ∞) k‖ ≤ 1
    simp only [lp.single_apply]
    by_cases hkn : k = n
    · subst hkn
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hnm]
      norm_num
    · rw [Pi.single_eq_of_ne hkn]
      by_cases hkm : k = m
      · subst hkm
        rw [Pi.single_eq_same]
        norm_num
      · rw [Pi.single_eq_of_ne hkm]
        norm_num
  · let diff : lp (fun _ : ℕ ↦ ℝ) ∞ := lp.single ∞ n (1 : ℝ) - lp.single ∞ m (1 : ℝ)
    have hval : ‖diff n‖ = 1 := by
      change ‖(lp.single ∞ n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) ∞) n -
        (lp.single ∞ m (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) ∞) n‖ = 1
      simp only [lp.single_apply, Pi.single_eq_same, Pi.single_eq_of_ne hnm]
      norm_num
    exact hval.symm.trans_le (lp.norm_apply_le_norm ENNReal.top_ne_zero diff n)

/-- For every finite cover `W₁, ..., W_N` of `OffDiag LinfCompactSeq`, some member `W i` contains
two off-diagonal pairs `(x_{n+1}, x_0)` and `(x_{m+1}, x_0)` (`n ≠ m`) between which
`deLeeuwFun idComparison (linfScaleLip 1)` oscillates in $\ell^\infty$ norm by `1`. -/
theorem exists_pair_osc_eq_one_linfScaleLip_one {N : ℕ}
    (W : Fin N → Set (OffDiag LinfCompactSeq)) (hcov : (⋃ i, W i) = Set.univ) :
    ∃ (i : Fin N) (n m : ℕ), n ≠ m ∧
      (⟨(linfPosPoint n, linfZeroPoint), linfPosPoint_ne_zero n⟩ : OffDiag LinfCompactSeq) ∈ W i ∧
      (⟨(linfPosPoint m, linfZeroPoint), linfPosPoint_ne_zero m⟩ : OffDiag LinfCompactSeq) ∈ W i ∧
      ‖deLeeuwFun idComparison (linfScaleLip 1)
          ⟨(linfPosPoint n, linfZeroPoint), linfPosPoint_ne_zero n⟩ -
        deLeeuwFun idComparison (linfScaleLip 1)
          ⟨(linfPosPoint m, linfZeroPoint), linfPosPoint_ne_zero m⟩‖ = 1 := by
  have hmem : ∀ n : ℕ, ∃ i : Fin N, linfPosZeroOffDiag n ∈ W i := fun n ↦
    Set.mem_iUnion.mp (hcov ▸ Set.mem_univ (linfPosZeroOffDiag n))
  choose idx hidx using hmem
  obtain ⟨n, m, hnm, h_eq⟩ := Finite.exists_ne_map_eq_of_infinite idx
  refine ⟨idx n, n, m, hnm, hidx n, h_eq ▸ hidx m, ?_⟩
  change ‖deLeeuwFun idComparison (linfScaleLip 1) (linfPosZeroOffDiag n) -
    deLeeuwFun idComparison (linfScaleLip 1) (linfPosZeroOffDiag m)‖ = 1
  rw [deLeeuwFun_linfScaleLip_one_posZero n, deLeeuwFun_linfScaleLip_one_posZero m]
  exact norm_single_sub_single_eq_one hnm

/-- Despite `linfScaleFamily` being compact in `Lip(X, ℓ^∞)` over the compact metric space `X`,
`linfScaleFamily` fails Condition (LDS): in the compact-domain precompactness criterion for
infinite-dimensional targets, Condition ($\Lambda$) (and Condition (L)) cannot be replaced by
Condition (LDS). -/
theorem not_satisfiesConditionLDS_linfScaleFamily :
    ¬ SatisfiesConditionLDS idComparison linfScaleFamily := by
  intro hLDS
  obtain ⟨N, W, hcov, hosc⟩ :=
    (satisfiesConditionLDS_def idComparison linfScaleFamily).mp hLDS (1 / 2) (by norm_num)
  obtain ⟨i, n, m, _, hpn, hpm, heq⟩ := exists_pair_osc_eq_one_linfScaleLip_one W hcov
  have hf₁_mem : linfScaleLip 1 ∈ linfScaleFamily := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hle : ‖deLeeuwFun idComparison (linfScaleLip 1)
      ⟨(linfPosPoint n, linfZeroPoint), linfPosPoint_ne_zero n⟩ -
    deLeeuwFun idComparison (linfScaleLip 1)
      ⟨(linfPosPoint m, linfZeroPoint), linfPosPoint_ne_zero m⟩‖ ≤ 1 / 2 :=
    hosc i _ hpn _ hpm (linfScaleLip 1) hf₁_mem
  linarith

end LinfCompactSeqExample

end Papers.arxiv_2205_04543
