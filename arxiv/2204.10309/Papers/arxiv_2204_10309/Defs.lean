module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyoung Park, Huy Tuan Pham, "On a
   conjecture of Talagrand on selector processes and a consequence on positive empirical
   processes", arXiv:2204.10309, https://arxiv.org/abs/2204.10309. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Foundational Cover, Measure, and Multiset Infrastructure for Selector and Empirical Processes

This module develops the foundational probabilistic and combinatorial definitions and lemmas for
Jinyoung Park and Huy Tuan Pham, *On a conjecture of Talagrand on selector processes and a
consequence on positive empirical processes* (`main.tex`), all inside
`namespace Papers.arxiv_2204_10309` without `[DecidableEq X]` assumptions in public signatures:

1. **Measurability and uniform $w$-subset measures on `Set X`**: cylinder proof of singleton
   measurability `Papers.arxiv_2204_10309.measurableSet_singleton_set` (complementing Mathlib's
   global `Set.instMeasurableSingletonClass`), the uniform measure
   `Papers.arxiv_2204_10309.uniformSubsetMeasure X w` on $\{W \subseteq X \mid |W| = w\}$, support
   nonemptiness and $\binom{|X|}{w}$ cardinality identities, singleton mass, event probability, and
   finite-sum expectation formulas.
2. **Set covers and $p$-small families**: upward-set covers `Papers.arxiv_2204_10309.IsSetCover`,
   $p$-smallness `Papers.arxiv_2204_10309.IsPSmall`, equivalence with arbitrary `Set (Set X)`
   covers and `setBer(Set.univ, p)` cylinder sums, upward spread permanence, and the
   singleton-cover lower bound $1/2 < |X| p$ for non-$p$-small families not containing $\emptyset$.
3. **Multiset covers, factorial term weights, pruning, and tail-shell bounds**: coordinatewise
   covers `Papers.arxiv_2204_10309.IsMultisetCover` on `X → ℕ`, factorial product weights
   `Papers.arxiv_2204_10309.multisetTermWeight`, bounded-cost multiset cover existence
   `Papers.arxiv_2204_10309.HasMultisetCoverOfCostLe` (with summable, `Finset`, union, and upward
   spread APIs), coordinate-pruning monotonicity
   (`Papers.arxiv_2204_10309.one_le_pow_div_factorial_of_le`,
   `Papers.arxiv_2204_10309.div_pow_le_pow_div_factorial`,
   `Papers.arxiv_2204_10309.multisetTermWeight_le_of_eq_or_zero`,
   `Papers.arxiv_2204_10309.exists_pruned_multisetCover_of_hasMultisetCoverOfCostLe`), and the
   `Papers.arxiv_2204_10309.multisetSphere` size-$(10N)$ antidiagonal tail cover of cost
   $(eN)^{10N}/(10N)! \le 1/8$.
4. **Symmetric tuple sets and `[Nontrivial]` witnesses**: coordinate-permutation invariance
   `Papers.arxiv_2204_10309.IsSymmetricTupleSet` on `Fin k → 𝕋`, closure properties, and concrete
   positive and negative witnesses on `Fin 2`.

## Main declarations

- `Papers.arxiv_2204_10309.measurableSet_singleton_set`,
  `Papers.arxiv_2204_10309.uniformSubsetMeasure`,
  `Papers.arxiv_2204_10309.nonempty_setOf_ncard_eq_iff`,
  `Papers.arxiv_2204_10309.natCard_setOf_ncard_eq`,
  `Papers.arxiv_2204_10309.ncard_setOf_ncard_eq`,
  `Papers.arxiv_2204_10309.uniformSubsetMeasure_singleton`,
  `Papers.arxiv_2204_10309.isProbabilityMeasure_uniformSubsetMeasure`,
  `Papers.arxiv_2204_10309.uniformSubsetMeasure_real_singleton`,
  `Papers.arxiv_2204_10309.uniformSubsetMeasure_real_apply`,
  `Papers.arxiv_2204_10309.integral_uniformSubsetMeasure`.
- `Papers.arxiv_2204_10309.IsSetCover`,
  `Papers.arxiv_2204_10309.isSetCover_iff_subset_biUnion_Ici`,
  `Papers.arxiv_2204_10309.IsPSmall`, `Papers.arxiv_2204_10309.isPSmall_iff_exists_set`,
  `Papers.arxiv_2204_10309.setBernoulli_real_subset_univ`,
  `Papers.arxiv_2204_10309.isPSmall_iff_setBernoulli`,
  `Papers.arxiv_2204_10309.not_isPSmall_of_empty_mem`,
  `Papers.arxiv_2204_10309.IsPSmall.of_forall_exists_subset`,
  `Papers.arxiv_2204_10309.one_half_lt_card_mul_of_not_isPSmall`.
- `Papers.arxiv_2204_10309.IsMultisetCover`,
  `Papers.arxiv_2204_10309.isMultisetCover_iff_subset_biUnion_Ici`,
  `Papers.arxiv_2204_10309.multisetTermWeight`,
  `Papers.arxiv_2204_10309.one_le_pow_div_factorial_of_le`,
  `Papers.arxiv_2204_10309.div_pow_le_pow_div_factorial`,
  `Papers.arxiv_2204_10309.multisetTermWeight_le_of_eq_or_zero`,
  `Papers.arxiv_2204_10309.HasMultisetCoverOfCostLe`,
  `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_iff_summable`,
  `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_iff_exists_finset_of_finite`,
  `Papers.arxiv_2204_10309.exists_pruned_multisetCover_of_hasMultisetCoverOfCostLe`,
  `Papers.arxiv_2204_10309.multisetSphere`,
  `Papers.arxiv_2204_10309.isMultisetCover_multisetSphere`,
  `Papers.arxiv_2204_10309.sum_multisetSphere_multisetTermWeight_const_mul`,
  `Papers.arxiv_2204_10309.sum_multisetSphere_multisetTermWeight_exp_mul`,
  `Papers.arxiv_2204_10309.exp_mul_pow_ten_mul_div_factorial_le_one_eighth`,
  `Papers.arxiv_2204_10309.sum_multisetSphere_multisetTermWeight_exp_mul_le_one_eighth`,
  `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_tail_ten_mul`.
- `Papers.arxiv_2204_10309.IsSymmetricTupleSet`,
  `Papers.arxiv_2204_10309.uniformSubsetMeasure_real_singleton_fin_two`,
  `Papers.arxiv_2204_10309.isPSmall_pair_singletons_one_fourth`,
  `Papers.arxiv_2204_10309.not_isPSmall_pair_singletons_one_half`,
  `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_pair_single_one_fourth`,
  `Papers.arxiv_2204_10309.not_hasMultisetCoverOfCostLe_pair_single_one_half`,
  `Papers.arxiv_2204_10309.isSymmetricTupleSet_ne_pair_fin_two`,
  `Papers.arxiv_2204_10309.not_isSymmetricTupleSet_singleton_id_fin_two`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`lines 251–257, 323–332`, `\eqref{cover1}`, `\eqref{p-small}`):
  `Papers.arxiv_2204_10309.measurableSet_singleton_set`,
  `Papers.arxiv_2204_10309.uniformSubsetMeasure`,
  `Papers.arxiv_2204_10309.nonempty_setOf_ncard_eq_iff`,
  `Papers.arxiv_2204_10309.natCard_setOf_ncard_eq`,
  `Papers.arxiv_2204_10309.isProbabilityMeasure_uniformSubsetMeasure`,
  `Papers.arxiv_2204_10309.uniformSubsetMeasure_real_singleton`,
  `Papers.arxiv_2204_10309.integral_uniformSubsetMeasure`, `Papers.arxiv_2204_10309.IsSetCover`,
  `Papers.arxiv_2204_10309.IsPSmall`, `Papers.arxiv_2204_10309.isPSmall_iff_exists_set`,
  `Papers.arxiv_2204_10309.isPSmall_iff_setBernoulli`,
  `Papers.arxiv_2204_10309.not_isPSmall_of_empty_mem`.
- Section 2 (`lines 374, 427`, `\eqref{obs.spread}`):
  `Papers.arxiv_2204_10309.IsPSmall.of_forall_exists_subset`,
  `Papers.arxiv_2204_10309.one_half_lt_card_mul_of_not_isPSmall`.
- Section 3.1 (`lines 605–624`, `\eqref{eq.multi-w-cost}`):
  `Papers.arxiv_2204_10309.IsMultisetCover`, `Papers.arxiv_2204_10309.multisetTermWeight`,
  `Papers.arxiv_2204_10309.HasMultisetCoverOfCostLe`,
  `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_iff_summable`,
  `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_iff_exists_finset_of_finite`,
  `Papers.arxiv_2204_10309.multisetSphere`,
  `Papers.arxiv_2204_10309.isMultisetCover_multisetSphere`,
  `Papers.arxiv_2204_10309.sum_multisetSphere_multisetTermWeight_const_mul`,
  `Papers.arxiv_2204_10309.sum_multisetSphere_multisetTermWeight_exp_mul`,
  `Papers.arxiv_2204_10309.sum_multisetSphere_multisetTermWeight_exp_mul_le_one_eighth`,
  `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_tail_ten_mul`.
- Section 3.2 (`lines 668–700, 723–729`, `\eqref{le-1}`):
  `Papers.arxiv_2204_10309.one_le_pow_div_factorial_of_le`,
  `Papers.arxiv_2204_10309.div_pow_le_pow_div_factorial`,
  `Papers.arxiv_2204_10309.multisetTermWeight_le_of_eq_or_zero`,
  `Papers.arxiv_2204_10309.exists_pruned_multisetCover_of_hasMultisetCoverOfCostLe`,
  `Papers.arxiv_2204_10309.IsSymmetricTupleSet`.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2204_10309

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset NNReal

/-! ### 1. Measurability and Uniform $w$-Subset Infrastructure on `Set X` -/

section SingletonMeasurability

/-- On a finite type $X$, every singleton $\{A\} \subseteq \mathrm{Set}\;X$ is measurable as the
intersection of the finite inclusion cylinder for $A$ and the finite disjointness cylinder for $A^c$
(Mathlib also synthesizes `MeasurableSingletonClass (Set X)` globally via
`Set.instMeasurableSingletonClass`). -/
theorem measurableSet_singleton_set {X : Type*} [Finite X] (A : Set X) :
    MeasurableSet ({A} : Set (Set X)) := by
  have heq : ({A} : Set (Set X)) =
      {S : Set X | (A.toFinite.toFinset : Set X) ⊆ S} ∩
        {S : Set X | Disjoint (Aᶜ.toFinite.toFinset : Set X) S} := by
    ext S
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.Finite.coe_toFinset, Set.disjoint_compl_left_iff_subset]
    exact ⟨fun h ↦ ⟨h.ge, h.le⟩, fun ⟨h1, h2⟩ ↦ Set.Subset.antisymm h2 h1⟩
  rw [heq]
  exact (measurableSet_subset_finset _).inter (measurableSet_disjoint_finset _)

end SingletonMeasurability

section UniformSubsetMeasure

/-- The uniform measure on $\{W \subseteq X \mid |W| = w\}$, modeling a uniformly random $w$-subset
$\mathbf{W} \sim \mathrm{Unif}\binom{X}{w}$ without `[DecidableEq X]`. -/
def uniformSubsetMeasure (X : Type*) (w : ℕ) : Measure (Set X) :=
  uniformOn {W : Set X | W.ncard = w}
deriving IsZeroOrProbabilityMeasure
/-- Definitional expansion of `uniformSubsetMeasure`. -/
lemma uniformSubsetMeasure_def (X : Type*) (w : ℕ) :
    uniformSubsetMeasure X w = uniformOn {W : Set X | W.ncard = w} := by rfl

/-- The `Nat.card` of the subtype of $w$-element subsets of $X$ equals $\binom{|X|}{w}$. -/
theorem natCard_setOf_ncard_eq (X : Type*) [Fintype X] (w : ℕ) :
    Nat.card {W : Set X | W.ncard = w} = (Fintype.card X).choose w := by
  classical
  let e : {W : Set X | W.ncard = w} ≃ Finset.powersetCard w (Finset.univ : Finset X) :=
    { toFun := fun W ↦ ⟨W.1.toFinset, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [← Set.ncard_coe_finset, Set.coe_toFinset]; exact W.2⟩⟩
      invFun := fun s ↦ ⟨(s.1 : Set X), by
        simp only [Set.mem_ofPred_eq, Set.ncard_coe_finset]
        exact (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun W ↦ Subtype.ext (Set.coe_toFinset W.1)
      right_inv := fun s ↦ Subtype.ext (by ext x; simp) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ]
/-- The `Set.ncard` of $\{W \subseteq X \mid |W| = w\}$ equals $\binom{|X|}{w}$. -/
theorem ncard_setOf_ncard_eq (X : Type*) [Fintype X] (w : ℕ) :
    {W : Set X | W.ncard = w}.ncard = (Fintype.card X).choose w :=
  natCard_setOf_ncard_eq X w

variable {X : Type*} [Fintype X]

/-- The family of $w$-element subsets of a finite type $X$ is nonempty if and only if
$w \le |X|$. -/
theorem nonempty_setOf_ncard_eq_iff {w : ℕ} :
    {W : Set X | W.ncard = w}.Nonempty ↔ w ≤ Fintype.card X := by
  refine ⟨fun ⟨W, hW⟩ ↦ ?_, fun hw ↦ ?_⟩
  · rw [Set.mem_ofPred_eq] at hW
    have hle : W.ncard ≤ (Set.univ : Set X).ncard := Set.ncard_le_ncard (Set.subset_univ W)
    simpa [hW, Set.ncard_univ, Nat.card_eq_fintype_card] using hle
  · obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset X))
      (by simpa using hw)
    exact ⟨(s : Set X), by simp [Set.ncard_coe_finset, hs]⟩
/-- When $w \le |X|$, `uniformSubsetMeasure X w` is a probability measure on `Set X`. -/
theorem isProbabilityMeasure_uniformSubsetMeasure {w : ℕ} (hw : w ≤ Fintype.card X) :
    IsProbabilityMeasure (uniformSubsetMeasure X w) :=
  isProbabilityMeasure_uniformOn (Set.toFinite _) (nonempty_setOf_ncard_eq_iff.mpr hw)

/-- When $|X| < w$, `uniformSubsetMeasure X w` is the zero measure. -/
theorem uniformSubsetMeasure_eq_zero_of_lt {w : ℕ} (hw : Fintype.card X < w) :
    uniformSubsetMeasure X w = 0 := by
  have hempty : {W : Set X | W.ncard = w} = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp (mt nonempty_setOf_ncard_eq_iff.mp hw.not_ge)
  rw [uniformSubsetMeasure_def, hempty, uniformOn_empty_meas]

/-- Exact `ℝ≥0∞` mass assigned to a singleton `{W}` by `uniformSubsetMeasure X w`. -/
@[simp, grind =]
theorem uniformSubsetMeasure_singleton (w : ℕ) (W : Set X) :
    uniformSubsetMeasure X w {W} =
      if W.ncard = w then ((Fintype.card X).choose w : ℝ≥0∞)⁻¹ else 0 := by
  set Ωw : Set (Set X) := {S : Set X | S.ncard = w}
  have hfin : Ωw.Finite := Set.toFinite Ωw
  split_ifs with hW
  · rw [uniformSubsetMeasure_def, uniformOn, cond_apply hfin.measurableSet]
    have hinter : Ωw ∩ {W} = {W} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hW)
    rw [hinter, Measure.count_singleton, mul_one, Measure.count_apply_finite _ hfin,
      ← Set.ncard_eq_toFinset_card Ωw hfin, ncard_setOf_ncard_eq]
  · rw [uniformSubsetMeasure_def, (uniformOn_eq_zero_iff hfin).mpr]
    ext S
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
      not_and, Ωw, Set.mem_ofPred_eq]
    rintro hSw rfl; exact hW hSw
/-- Exact real probability assigned to a singleton `{W}` by `uniformSubsetMeasure X w`. -/
@[simp, grind =]
theorem uniformSubsetMeasure_real_singleton (w : ℕ) (W : Set X) :
    (uniformSubsetMeasure X w).real {W} =
      if W.ncard = w then ((Fintype.card X).choose w : ℝ)⁻¹ else 0 := by
  rw [measureReal_def, uniformSubsetMeasure_singleton]
  split_ifs with hW
  · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · simp

/-- Exact real probability of an arbitrary event $E \subseteq \mathrm{Set}\;X$ under
`uniformSubsetMeasure X w`. -/
theorem uniformSubsetMeasure_real_apply (w : ℕ) (E : Set (Set X)) :
    (uniformSubsetMeasure X w).real E =
      (({W : Set X | W.ncard = w} ∩ E).ncard : ℝ) / ((Fintype.card X).choose w : ℝ) := by
  set Ωw : Set (Set X) := {S : Set X | S.ncard = w}
  by_cases hw : w ≤ Fintype.card X
  · have hfin : Ωw.Finite := Set.toFinite Ωw
    have hfinE : (Ωw ∩ E).Finite := Set.toFinite (Ωw ∩ E)
    rw [measureReal_def, uniformSubsetMeasure_def, uniformOn, cond_apply hfin.measurableSet,
      Measure.count_apply_finite _ hfin, Measure.count_apply_finite _ hfinE,
      ← Set.ncard_eq_toFinset_card Ωw hfin, ← Set.ncard_eq_toFinset_card (Ωw ∩ E) hfinE,
      ncard_setOf_ncard_eq, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, div_eq_inv_mul]
  · have hlt : Fintype.card X < w := Nat.lt_of_not_ge hw
    have hempty : Ωw = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp (mt nonempty_setOf_ncard_eq_iff.mp hw)
    simp [uniformSubsetMeasure_eq_zero_of_lt hlt, hempty, Nat.choose_eq_zero_of_lt hlt]
/-- Finite-sum expectation formula for `uniformSubsetMeasure X w`. -/
theorem integral_uniformSubsetMeasure (w : ℕ) (f : Set X → ℝ) :
    ∫ W, f W ∂uniformSubsetMeasure X w =
      ((Fintype.card X).choose w : ℝ)⁻¹ * ∑ W ∈ {W : Set X | W.ncard = w}.toFinset, f W := by
  rw [integral_fintype Integrable.of_finite]
  simp only [uniformSubsetMeasure_real_singleton, smul_eq_mul, ite_mul, zero_mul,
    ← Finset.sum_filter, Finset.mul_sum]
  exact Finset.sum_congr (by ext W; simp) fun _ _ ↦ rfl

end UniformSubsetMeasure

/-! ### 2. Set Covers and $p$-Small Families -/

section SetCover
variable {X : Type*}

/-- A family $\mathcal{G} \subseteq \mathcal{P}(X)$ covers $\mathcal{F} \subseteq \mathcal{P}(X)$
if every $S \in \mathcal{F}$ contains some $G \in \mathcal{G}$. -/
def IsSetCover (𝒢 ℱ : Set (Set X)) : Prop := ∀ S ∈ ℱ, ∃ G ∈ 𝒢, G ⊆ S
/-- Definitional expansion of `IsSetCover`. -/
lemma isSetCover_def (𝒢 ℱ : Set (Set X)) :
    IsSetCover 𝒢 ℱ ↔ ∀ S ∈ ℱ, ∃ G ∈ 𝒢, G ⊆ S := Iff.rfl
/-- Characterization of `IsSetCover` via the union of principal upsets `Set.Ici G`. -/
@[simp, grind =]
theorem isSetCover_iff_subset_biUnion_Ici {𝒢 ℱ : Set (Set X)} :
    IsSetCover 𝒢 ℱ ↔ ℱ ⊆ ⋃ G ∈ 𝒢, Set.Ici G := by
  simp [isSetCover_def, Set.subset_def]
/-- Every set family covers itself. -/
theorem IsSetCover.refl (ℱ : Set (Set X)) : IsSetCover ℱ ℱ :=
  fun S hS ↦ ⟨S, hS, Subset.rfl⟩

/-- Transitivity of `IsSetCover`. -/
theorem IsSetCover.trans {ℋ 𝒢 ℱ : Set (Set X)} (h₁ : IsSetCover ℋ 𝒢) (h₂ : IsSetCover 𝒢 ℱ) :
    IsSetCover ℋ ℱ := by
  intro S hS
  obtain ⟨G, hG, hGS⟩ := h₂ S hS
  obtain ⟨H, hH, hHG⟩ := h₁ G hG
  exact ⟨H, hH, hHG.trans hGS⟩

/-- Enlarging the covering family preserves `IsSetCover`. -/
theorem IsSetCover.mono_left {𝒢 𝒢' ℱ : Set (Set X)} (hsub : 𝒢 ⊆ 𝒢') (h : IsSetCover 𝒢 ℱ) :
    IsSetCover 𝒢' ℱ :=
  fun S hS ↦ let ⟨G, hG, hGS⟩ := h S hS; ⟨G, hsub hG, hGS⟩
/-- Shrinking the covered family preserves `IsSetCover`. -/
theorem IsSetCover.mono_right {𝒢 ℱ ℱ' : Set (Set X)} (h : IsSetCover 𝒢 ℱ') (hsub : ℱ ⊆ ℱ') :
    IsSetCover 𝒢 ℱ :=
  fun S hS ↦ h S (hsub hS)
/-- Every family covers the empty family. -/
theorem isSetCover_empty_right (𝒢 : Set (Set X)) : IsSetCover 𝒢 ∅ :=
  fun _ hS ↦ False.elim hS

/-- The empty family cannot cover any nonempty family. -/
theorem not_isSetCover_empty_left_of_nonempty {ℱ : Set (Set X)} (hℱ : ℱ.Nonempty) :
    ¬ IsSetCover ∅ ℱ := by
  obtain ⟨S, hS⟩ := hℱ
  rintro h
  obtain ⟨G, hG, -⟩ := h S hS
  exact hG

/-- Upward-spread transfer for `IsSetCover`: if $\mathcal{G}$ covers $\mathcal{F}'$ and every set in
$\mathcal{F}$ contains a set in $\mathcal{F}'$, then $\mathcal{G}$ covers $\mathcal{F}$. -/
theorem IsSetCover.of_forall_exists_subset {𝒢 ℱ ℱ' : Set (Set X)} (h : IsSetCover 𝒢 ℱ')
    (hsub : ∀ S ∈ ℱ, ∃ S' ∈ ℱ', S' ⊆ S) : IsSetCover 𝒢 ℱ :=
  h.trans hsub

end SetCover

section PSmallGeneral
variable {X : Type*}

/-- A set family $\mathcal{F} \subseteq \mathcal{P}(X)$ is $p$-small if there exists a finite cover
$\mathcal{G}$ of $\mathcal{F}$ with $\sum_{G \in \mathcal{G}} p^{|G|} \le 1/2$. -/
def IsPSmall (p : ℝ) (ℱ : Set (Set X)) : Prop :=
  ∃ 𝒢 : Finset (Set X), IsSetCover (𝒢 : Set (Set X)) ℱ ∧ ∑ G ∈ 𝒢, p ^ G.ncard ≤ 1 / 2
/-- Definitional expansion of `IsPSmall`. -/
lemma isPSmall_def (p : ℝ) (ℱ : Set (Set X)) :
    IsPSmall p ℱ ↔
      ∃ 𝒢 : Finset (Set X), IsSetCover (𝒢 : Set (Set X)) ℱ ∧ ∑ G ∈ 𝒢, p ^ G.ncard ≤ 1 / 2 :=
  Iff.rfl
/-- The empty family is unconditionally $p$-small for every $p \in \mathbb{R}$. -/
@[simp]
theorem isPSmall_empty (p : ℝ) : IsPSmall p (∅ : Set (Set X)) :=
  ⟨∅, isSetCover_empty_right _, by norm_num⟩

/-- For $p \ge 0$, no family containing $\emptyset$ can be $p$-small. -/
theorem not_isPSmall_of_empty_mem {p : ℝ} {ℱ : Set (Set X)} (hp : 0 ≤ p) (hempty : ∅ ∈ ℱ) :
    ¬ IsPSmall p ℱ := by
  rintro ⟨𝒢, hcov, hcost⟩
  obtain ⟨G, hG, hG0⟩ := hcov ∅ hempty
  have hG_eq : G = ∅ := Set.subset_empty_iff.mp hG0
  subst hG_eq
  have hle : (1 : ℝ) ≤ ∑ H ∈ 𝒢, p ^ H.ncard := by
    have h1 : p ^ (∅ : Set X).ncard = 1 := by simp
    rw [← h1]
    exact Finset.single_le_sum (fun H _ ↦ pow_nonneg hp H.ncard) hG
  linarith

/-- Upward-spread permanence for `IsPSmall`: if $\mathcal{F}'$ is $p$-small and every $S \in
\mathcal{F}$ contains some $S' \in \mathcal{F}'$, then $\mathcal{F}$ is $p$-small. -/
theorem IsPSmall.of_forall_exists_subset {p : ℝ} {ℱ ℱ' : Set (Set X)} (h : IsPSmall p ℱ')
    (hsub : ∀ S ∈ ℱ, ∃ S' ∈ ℱ', S' ⊆ S) : IsPSmall p ℱ := by
  rcases h with ⟨𝒢, hcov, hcost⟩
  exact ⟨𝒢, hcov.of_forall_exists_subset hsub, hcost⟩
/-- Subset monotonicity of `IsPSmall`. -/
theorem IsPSmall.mono {p : ℝ} {ℱ ℱ' : Set (Set X)} (h : IsPSmall p ℱ') (hsub : ℱ ⊆ ℱ') :
    IsPSmall p ℱ :=
  h.of_forall_exists_subset fun S hS ↦ ⟨S, hsub hS, Subset.rfl⟩

end PSmallGeneral

section PSmallFinite

variable {X : Type*} [Finite X]

/-- Equivalence of `IsPSmall` with existence of a `Set (Set X)` cover on finite $X$. -/
theorem isPSmall_iff_exists_set {p : ℝ} {ℱ : Set (Set X)} :
    IsPSmall p ℱ ↔
      ∃ 𝒢 : Set (Set X), IsSetCover 𝒢 ℱ ∧ ∑ G ∈ 𝒢.toFinite.toFinset, p ^ G.ncard ≤ 1 / 2 := by
  refine ⟨fun ⟨𝒢, hcov, hcost⟩ ↦ ⟨(𝒢 : Set (Set X)), hcov, ?_⟩,
    fun ⟨𝒢, hcov, hcost⟩ ↦ ⟨𝒢.toFinite.toFinset, ?_, hcost⟩⟩
  · have hEq : ((𝒢 : Set (Set X)).toFinite).toFinset = 𝒢 :=
      Finset.coe_inj.mp (Set.Finite.coe_toFinset _)
    rwa [hEq]
  · rwa [Set.Finite.coe_toFinset]

/-- On a finite ground type $X$, the `setBer(Set.univ, p)` real probability of the principal upset
$\{T \subseteq X \mid G \subseteq T\}$ equals $p^{|G|}$. -/
theorem setBernoulli_real_subset_univ (p : unitInterval) (G : Set X) :
    (setBer((Set.univ : Set X), p)).real {T : Set X | G ⊆ T} = (p : ℝ) ^ G.ncard := by
  let B : Finset X := G.toFinite.toFinset
  have hB : (B : Set X) = G := Set.Finite.coe_toFinset _
  have hcard : #B = G.ncard := by rw [← Set.ncard_coe_finset, hB]
  simpa only [hB, hcard] using setBernoulli_real_subset_finset p (Set.subset_univ (B : Set X))

/-- Probabilistic characterization of `IsPSmall` for $p \in [0, 1]$ on finite $X$ via
`setBer(Set.univ, p)` upset probabilities. -/
theorem isPSmall_iff_setBernoulli (p : unitInterval) (ℱ : Set (Set X)) :
    IsPSmall (p : ℝ) ℱ ↔
      ∃ 𝒢 : Finset (Set X), IsSetCover (𝒢 : Set (Set X)) ℱ ∧
        ∑ G ∈ 𝒢, (setBer((Set.univ : Set X), p)).real {T : Set X | G ⊆ T} ≤ 1 / 2 := by
  simp_rw [setBernoulli_real_subset_univ, isPSmall_def]

end PSmallFinite

section PSmallFintype

/-- Singleton-cover lower bound: if $\emptyset \notin \mathcal{F}$ and $\mathcal{F}$ is not
$p$-small, then $1 / 2 < |X| \cdot p$. -/
theorem one_half_lt_card_mul_of_not_isPSmall {X : Type*} [Fintype X] {p : ℝ} {ℱ : Set (Set X)}
    (hempty : ∅ ∉ ℱ) (hnot : ¬ IsPSmall p ℱ) :
    1 / 2 < (Fintype.card X : ℝ) * p := by
  classical
  let 𝒢 : Finset (Set X) := Finset.univ.image fun x : X ↦ ({x} : Set X)
  have hcov : IsSetCover (𝒢 : Set (Set X)) ℱ := by
    intro S hS
    have hSne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hEq ↦ hempty (hEq ▸ hS)
    obtain ⟨x, hx⟩ := hSne
    exact ⟨{x}, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ x)),
      Set.singleton_subset_iff.mpr hx⟩
  have hsum : ∑ G ∈ 𝒢, p ^ G.ncard = (Fintype.card X : ℝ) * p := by
    rw [Finset.sum_image fun x _ y _ hxy ↦ Set.singleton_injective hxy]
    simp [Set.ncard_singleton]
  by_contra hle
  exact hnot ⟨𝒢, hcov, hsum.le.trans (not_lt.mp hle)⟩

end PSmallFintype

/-! ### 3. Multiset Covers, Weighted Cover Cost, Pruning, and Tail-Shell Bounds -/

section MultisetCover
variable {X : Type*}

/-- A family of multisets $\mathcal{G} \subseteq (X \to \mathbb{N})$ covers
$\mathcal{F} \subseteq (X \to \mathbb{N})$ if every $S \in \mathcal{F}$ dominates some
$G \in \mathcal{G}$ coordinatewise. -/
def IsMultisetCover (𝒢 ℱ : Set (X → ℕ)) : Prop := ∀ S ∈ ℱ, ∃ G ∈ 𝒢, G ≤ S
/-- Definitional expansion of `IsMultisetCover`. -/
lemma isMultisetCover_def (𝒢 ℱ : Set (X → ℕ)) :
    IsMultisetCover 𝒢 ℱ ↔ ∀ S ∈ ℱ, ∃ G ∈ 𝒢, G ≤ S := Iff.rfl
/-- Characterization of `IsMultisetCover` via the union of principal upper sets `Set.Ici G`. -/
@[simp, grind =]
theorem isMultisetCover_iff_subset_biUnion_Ici {𝒢 ℱ : Set (X → ℕ)} :
    IsMultisetCover 𝒢 ℱ ↔ ℱ ⊆ ⋃ G ∈ 𝒢, Set.Ici G := by
  simp [isMultisetCover_def, Set.subset_def]
/-- Every multiset family covers itself. -/
theorem IsMultisetCover.refl (ℱ : Set (X → ℕ)) : IsMultisetCover ℱ ℱ :=
  fun S hS ↦ ⟨S, hS, le_rfl⟩

/-- Transitivity of `IsMultisetCover`. -/
theorem IsMultisetCover.trans {ℋ 𝒢 ℱ : Set (X → ℕ)} (h₁ : IsMultisetCover ℋ 𝒢)
    (h₂ : IsMultisetCover 𝒢 ℱ) : IsMultisetCover ℋ ℱ := by
  intro S hS
  obtain ⟨G, hG, hGS⟩ := h₂ S hS
  obtain ⟨H, hH, hHG⟩ := h₁ G hG
  exact ⟨H, hH, hHG.trans hGS⟩

/-- Enlarging the covering family preserves `IsMultisetCover`. -/
theorem IsMultisetCover.mono_left {𝒢 𝒢' ℱ : Set (X → ℕ)} (hsub : 𝒢 ⊆ 𝒢')
    (h : IsMultisetCover 𝒢 ℱ) : IsMultisetCover 𝒢' ℱ :=
  fun S hS ↦ let ⟨G, hG, hGS⟩ := h S hS; ⟨G, hsub hG, hGS⟩
/-- Shrinking the covered family preserves `IsMultisetCover`. -/
theorem IsMultisetCover.mono_right {𝒢 ℱ ℱ' : Set (X → ℕ)} (h : IsMultisetCover 𝒢 ℱ')
    (hsub : ℱ ⊆ ℱ') : IsMultisetCover 𝒢 ℱ :=
  fun S hS ↦ h S (hsub hS)
/-- Every multiset family covers the empty family. -/
theorem isMultisetCover_empty_right (𝒢 : Set (X → ℕ)) : IsMultisetCover 𝒢 ∅ :=
  fun _ hS ↦ False.elim hS

/-- The empty multiset family cannot cover any nonempty multiset family. -/
theorem not_isMultisetCover_empty_left_of_nonempty {ℱ : Set (X → ℕ)} (hℱ : ℱ.Nonempty) :
    ¬ IsMultisetCover ∅ ℱ := by
  obtain ⟨S, hS⟩ := hℱ; rintro h; obtain ⟨G, hG, -⟩ := h S hS; exact hG
/-- Upward-spread transfer for `IsMultisetCover`. -/
theorem IsMultisetCover.of_forall_exists_le {𝒢 ℱ ℱ' : Set (X → ℕ)} (h : IsMultisetCover 𝒢 ℱ')
    (hle : ∀ S ∈ ℱ, ∃ S' ∈ ℱ', S' ≤ S) : IsMultisetCover 𝒢 ℱ := h.trans hle
end MultisetCover

section MultisetCost
/-- When $(k : \mathbb{R}) \le a$, we have $1 \le a^k / k!$ via $k! \le k^k$. -/
theorem one_le_pow_div_factorial_of_le {a : ℝ} {k : ℕ} (hk : (k : ℝ) ≤ a) :
    1 ≤ a ^ k / (k.factorial : ℝ) := by
  cases k with
  | zero => simp
  | succ n =>
    rw [one_le_div (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1)))]
    have hfac : ((n + 1).factorial : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by
      exact_mod_cast Nat.factorial_le_pow (n + 1)
    exact hfac.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hk (n + 1))
/-- For $a \ge 0$ and $k \in \mathbb{N}$, $(a / k)^k \le a^k / k!$ (evaluating to $1 \le 1$ at
$k = 0$). -/
theorem div_pow_le_pow_div_factorial {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    (a / (k : ℝ)) ^ k ≤ a ^ k / (k.factorial : ℝ) := by
  cases k with
  | zero => simp
  | succ n =>
    rw [div_pow]
    refine div_le_div_of_nonneg_left (pow_nonneg ha (n + 1))
      (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))) ?_
    exact_mod_cast Nat.factorial_le_pow (n + 1)
variable {X : Type*} [Fintype X]

/-- Factorial product weight $\prod_{x \in X} \frac{\nu(x)^{G(x)}}{G(x)!}$ of a multiset
$G : X \to \mathbb{N}$ with respect to coordinate weights $\nu : X \to \mathbb{R}$. -/
def multisetTermWeight (ν : X → ℝ) (G : X → ℕ) : ℝ :=
  ∏ x : X, ν x ^ G x / (G x).factorial
/-- Definitional expansion of `multisetTermWeight`. -/
lemma multisetTermWeight_def (ν : X → ℝ) (G : X → ℕ) :
    multisetTermWeight ν G = ∏ x : X, ν x ^ G x / (G x).factorial := by rfl
/-- The zero multiset has `multisetTermWeight` equal to `1`. -/
@[simp, grind =]
theorem multisetTermWeight_zero (ν : X → ℝ) : multisetTermWeight ν 0 = 1 := by
  simp [multisetTermWeight_def]
/-- When $\nu \ge 0$ coordinatewise, `multisetTermWeight ν G` is nonnegative. -/
theorem multisetTermWeight_nonneg {ν : X → ℝ} (hν : ∀ x, 0 ≤ ν x) (G : X → ℕ) :
    0 ≤ multisetTermWeight ν G :=
  Finset.prod_nonneg fun x _ ↦ div_nonneg (pow_nonneg (hν x) (G x)) (Nat.cast_nonneg _)
/-- Scaling $\nu$ by $c \in \mathbb{R}$ scales `multisetTermWeight` by $c^{\sum_x G(x)}$. -/
theorem multisetTermWeight_const_mul (c : ℝ) (ν : X → ℝ) (G : X → ℕ) :
    multisetTermWeight (fun x ↦ c * ν x) G = c ^ (∑ x, G x) * multisetTermWeight ν G := by
  simp_rw [multisetTermWeight_def, mul_pow, mul_div_assoc, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

/-- Relation between `TauCeti.Probability.multinomialWeightReal` and `multisetTermWeight`. -/
theorem multinomialWeightReal_eq_factorial_mul_multisetTermWeight (w : X → ℝ≥0) (G : X → ℕ) :
    TauCeti.Probability.multinomialWeightReal w G =
      ((∑ x, G x).factorial : ℝ) * multisetTermWeight (fun x ↦ (w x : ℝ)) G := by
  rw [TauCeti.Probability.multinomialWeightReal_def, multisetTermWeight_def,
    Finset.prod_div_distrib]
  have hprod_ne : (∏ x : X, ((G x).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (G x))
  have hspec : (∏ x : X, ((G x).factorial : ℝ)) * (Nat.multinomial Finset.univ G : ℝ) =
      ((∑ x, G x).factorial : ℝ) := by
    exact_mod_cast Nat.multinomial_spec Finset.univ G
  rw [← hspec]
  field_simp

/-- Coordinate pruning monotonicity: zeroing any subset of coordinates $x$ where $G(x) \le \nu(x)$
does not increase `multisetTermWeight ν` when $\nu \ge 0$. -/
theorem multisetTermWeight_le_of_eq_or_zero {ν : X → ℝ} (hν : ∀ x, 0 ≤ ν x) {G' G : X → ℕ}
    (hG' : ∀ x, G' x = G x ∨ (G' x = 0 ∧ (G x : ℝ) ≤ ν x)) :
    multisetTermWeight ν G' ≤ multisetTermWeight ν G := by
  rw [multisetTermWeight_def, multisetTermWeight_def]
  refine Finset.prod_le_prod₀
    (fun x _ ↦ div_nonneg (pow_nonneg (hν x) (G' x)) (Nat.cast_nonneg _))
    fun x _ ↦ ?_
  rcases hG' x with hEq | ⟨h0, hle⟩
  · rw [hEq]
  · rw [h0]
    simpa using one_le_pow_div_factorial_of_le hle

/-- Existence of a multiset cover $\mathcal{G}$ of $\mathcal{F}$ whose total `ℝ≥0∞` cost
$\sum_{G \in \mathcal{G}} \mathrm{ofReal}(\mathrm{multisetTermWeight}\,\nu\,G)$ is at most
$\mathrm{ofReal}(c)$. -/
def HasMultisetCoverOfCostLe (ν : X → ℝ) (c : ℝ) (ℱ : Set (X → ℕ)) : Prop :=
  ∃ 𝒢 : Set (X → ℕ), IsMultisetCover 𝒢 ℱ ∧
    (∑' G : 𝒢, ENNReal.ofReal (multisetTermWeight ν G)) ≤ ENNReal.ofReal c
/-- Definitional expansion of `HasMultisetCoverOfCostLe`. -/
lemma hasMultisetCoverOfCostLe_def (ν : X → ℝ) (c : ℝ) (ℱ : Set (X → ℕ)) :
    HasMultisetCoverOfCostLe ν c ℱ ↔
      ∃ 𝒢 : Set (X → ℕ), IsMultisetCover 𝒢 ℱ ∧
        (∑' G : 𝒢, ENNReal.ofReal (multisetTermWeight ν G)) ≤ ENNReal.ofReal c := Iff.rfl

/-- Real-summability characterization of `HasMultisetCoverOfCostLe` when $\nu \ge 0$ and
$c \ge 0$. -/
theorem hasMultisetCoverOfCostLe_iff_summable {ν : X → ℝ} (hν : ∀ x, 0 ≤ ν x) {c : ℝ} (hc : 0 ≤ c)
    {ℱ : Set (X → ℕ)} :
    HasMultisetCoverOfCostLe ν c ℱ ↔
      ∃ 𝒢 : Set (X → ℕ), IsMultisetCover 𝒢 ℱ ∧
        Summable (fun G : 𝒢 ↦ multisetTermWeight ν G) ∧
        (∑' G : 𝒢, multisetTermWeight ν G) ≤ c := by
  refine ⟨fun ⟨𝒢, hcov, hcost⟩ ↦ ⟨𝒢, hcov, ?_⟩, fun ⟨𝒢, hcov, hsum, hcost⟩ ↦ ⟨𝒢, hcov, ?_⟩⟩
  · have hnn : ∀ G : 𝒢, 0 ≤ multisetTermWeight ν G := fun G ↦ multisetTermWeight_nonneg hν G
    have hlt_top : (∑' G : 𝒢, ENNReal.ofReal (multisetTermWeight ν G)) ≠ ⊤ :=
      (hcost.trans_lt ENNReal.ofReal_lt_top).ne
    have hsum : Summable (fun G : 𝒢 ↦ multisetTermWeight ν G) := by
      have hnn_sum : Summable (fun G : 𝒢 ↦ (multisetTermWeight ν G).toNNReal) :=
        ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [ENNReal.ofReal] using hlt_top)
      exact (NNReal.summable_coe.mpr hnn_sum).congr fun G ↦ Real.coe_toNNReal _ (hnn G)
    refine ⟨hsum, (ENNReal.ofReal_le_ofReal_iff hc).mp ?_⟩
    rwa [ENNReal.ofReal_tsum_of_nonneg (f := fun G : 𝒢 ↦ multisetTermWeight ν G) hnn hsum]
  · rw [← ENNReal.ofReal_tsum_of_nonneg (f := fun G : 𝒢 ↦ multisetTermWeight ν G)
      (fun G ↦ multisetTermWeight_nonneg hν G) hsum]
    exact ENNReal.ofReal_le_ofReal hcost

private lemma tsum_coe_finset_eq_sum {α : Type*} (s : Finset α) (f : α → ℝ≥0∞) :
    (∑' x : (s : Set α), f x) = ∑ x ∈ s, f x := by
  rw [tsum_subtype (s : Set α) f, tsum_eq_sum (s := s)]
  · exact Finset.sum_congr rfl fun x hx ↦ by simp [hx]
  · intro x hx; simp [hx]

/-- Constructing `HasMultisetCoverOfCostLe` from a finite multiset cover when $\nu \ge 0$. -/
theorem HasMultisetCoverOfCostLe.of_finset {ν : X → ℝ} (hν : ∀ x, 0 ≤ ν x) {c : ℝ}
    {ℱ : Set (X → ℕ)} (𝒢 : Finset (X → ℕ)) (hcov : IsMultisetCover (𝒢 : Set (X → ℕ)) ℱ)
    (hcost : ∑ G ∈ 𝒢, multisetTermWeight ν G ≤ c) :
    HasMultisetCoverOfCostLe ν c ℱ := by
  refine ⟨(𝒢 : Set (X → ℕ)), hcov, ?_⟩
  rw [tsum_coe_finset_eq_sum 𝒢 (fun G ↦ ENNReal.ofReal (multisetTermWeight ν G)),
    ← ENNReal.ofReal_sum_of_nonneg fun G _ ↦ multisetTermWeight_nonneg hν G]
  exact ENNReal.ofReal_le_ofReal hcost

/-- For a finite family $\mathcal{F}$ with $\nu \ge 0$ and $c \ge 0$, `HasMultisetCoverOfCostLe` is
equivalent to the existence of a `Finset` cover of real cost at most $c$. -/
theorem hasMultisetCoverOfCostLe_iff_exists_finset_of_finite {ν : X → ℝ} {c : ℝ} {ℱ : Set (X → ℕ)}
    (hℱ : ℱ.Finite) (hν : ∀ x, 0 ≤ ν x) (hc : 0 ≤ c) :
    HasMultisetCoverOfCostLe ν c ℱ ↔
      ∃ 𝒢 : Finset (X → ℕ), IsMultisetCover (𝒢 : Set (X → ℕ)) ℱ ∧
        ∑ G ∈ 𝒢, multisetTermWeight ν G ≤ c := by
  refine ⟨fun ⟨𝒢₀, hcov₀, hcost₀⟩ ↦ ?_,
    fun ⟨𝒢, hcov, hcost⟩ ↦ HasMultisetCoverOfCostLe.of_finset hν 𝒢 hcov hcost⟩
  classical
  choose g hg_mem hg_le using fun S (hS : S ∈ ℱ) ↦ hcov₀ S hS
  let 𝒢 : Finset (X → ℕ) :=
    hℱ.toFinset.attach.image fun S ↦ g S.1 (hℱ.mem_toFinset.mp S.2)
  have hsub : (𝒢 : Set (X → ℕ)) ⊆ 𝒢₀ := by
    rintro G hG
    obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hG)
    exact hg_mem S.1 (hℱ.mem_toFinset.mp S.2)
  have hcov : IsMultisetCover (𝒢 : Set (X → ℕ)) ℱ := by
    intro S hS
    have hSt : S ∈ hℱ.toFinset := hℱ.mem_toFinset.mpr hS
    refine ⟨g S hS,
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨S, hSt⟩, Finset.mem_attach _ _, rfl⟩), hg_le S hS⟩
  refine ⟨𝒢, hcov, (ENNReal.ofReal_le_ofReal_iff hc).mp ?_⟩
  rw [ENNReal.ofReal_sum_of_nonneg fun G _ ↦ multisetTermWeight_nonneg hν G,
    ← tsum_coe_finset_eq_sum 𝒢 (fun G ↦ ENNReal.ofReal (multisetTermWeight ν G))]
  exact (tsum_comp_le_tsum_of_injective (Set.inclusion_injective hsub)
    (fun G : 𝒢₀ ↦ ENNReal.ofReal (multisetTermWeight ν G))).trans hcost₀

/-- The empty multiset family admits a cover of cost at most $c$ for every $c \in \mathbb{R}$. -/
@[simp]
theorem hasMultisetCoverOfCostLe_empty (ν : X → ℝ) (c : ℝ) :
    HasMultisetCoverOfCostLe ν c (∅ : Set (X → ℕ)) :=
  ⟨∅, isMultisetCover_empty_right _, by simp⟩

/-- If $c < 1$ and $0 \in \mathcal{F}$, then $\mathcal{F}$ has no multiset cover of cost at most
$c$. -/
theorem not_hasMultisetCoverOfCostLe_of_zero_mem {ν : X → ℝ} {c : ℝ} {ℱ : Set (X → ℕ)}
    (hc : c < 1) (h0 : (0 : X → ℕ) ∈ ℱ) :
    ¬ HasMultisetCoverOfCostLe ν c ℱ := by
  rintro ⟨𝒢, hcov, hcost⟩
  obtain ⟨G, hG, hG0⟩ := hcov 0 h0
  have hG_eq : G = 0 := funext fun x ↦ Nat.eq_zero_of_le_zero (hG0 x)
  subst hG_eq
  have hle : (1 : ℝ≥0∞) ≤ ∑' H : 𝒢, ENNReal.ofReal (multisetTermWeight ν H) := by
    have h1 : ENNReal.ofReal (multisetTermWeight ν (⟨0, hG⟩ : 𝒢)) = 1 := by simp
    rw [← h1]
    exact le_tsum (fun H : 𝒢 ↦ ENNReal.ofReal (multisetTermWeight ν H)) (⟨0, hG⟩ : 𝒢)
  exact not_lt_of_ge (hle.trans hcost) (ENNReal.ofReal_lt_one.mpr hc)

/-- Upward-spread permanence for `HasMultisetCoverOfCostLe`. -/
theorem HasMultisetCoverOfCostLe.of_forall_exists_le {ν : X → ℝ} {c : ℝ} {ℱ ℱ' : Set (X → ℕ)}
    (h : HasMultisetCoverOfCostLe ν c ℱ') (hle : ∀ S ∈ ℱ, ∃ S' ∈ ℱ', S' ≤ S) :
    HasMultisetCoverOfCostLe ν c ℱ := by
  rcases h with ⟨𝒢, hcov, hcost⟩
  exact ⟨𝒢, hcov.of_forall_exists_le hle, hcost⟩
/-- Subset monotonicity of `HasMultisetCoverOfCostLe`. -/
theorem HasMultisetCoverOfCostLe.mono {ν : X → ℝ} {c : ℝ} {ℱ ℱ' : Set (X → ℕ)}
    (h : HasMultisetCoverOfCostLe ν c ℱ') (hsub : ℱ ⊆ ℱ') :
    HasMultisetCoverOfCostLe ν c ℱ :=
  h.of_forall_exists_le fun S hS ↦ ⟨S, hsub hS, le_rfl⟩
/-- Cost-threshold monotonicity of `HasMultisetCoverOfCostLe`. -/
theorem HasMultisetCoverOfCostLe.mono_cost {ν : X → ℝ} {c c' : ℝ} {ℱ : Set (X → ℕ)}
    (h : HasMultisetCoverOfCostLe ν c ℱ) (hc : c ≤ c') :
    HasMultisetCoverOfCostLe ν c' ℱ := by
  rcases h with ⟨𝒢, hcov, hcost⟩
  exact ⟨𝒢, hcov, hcost.trans (ENNReal.ofReal_le_ofReal hc)⟩

/-- Subadditivity of `HasMultisetCoverOfCostLe` across binary unions for $c_1, c_2 \ge 0$. -/
theorem HasMultisetCoverOfCostLe.union {ν : X → ℝ} {c₁ c₂ : ℝ} {ℱ₁ ℱ₂ : Set (X → ℕ)}
    (h₁ : HasMultisetCoverOfCostLe ν c₁ ℱ₁) (h₂ : HasMultisetCoverOfCostLe ν c₂ ℱ₂)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    HasMultisetCoverOfCostLe ν (c₁ + c₂) (ℱ₁ ∪ ℱ₂) := by
  rcases h₁ with ⟨𝒢₁, hcov₁, hcost₁⟩
  rcases h₂ with ⟨𝒢₂, hcov₂, hcost₂⟩
  refine ⟨𝒢₁ ∪ 𝒢₂, ?_, ?_⟩
  · rintro S (hS | hS)
    · obtain ⟨G, hG, hle⟩ := hcov₁ S hS
      exact ⟨G, Or.inl hG, hle⟩
    · obtain ⟨G, hG, hle⟩ := hcov₂ S hS
      exact ⟨G, Or.inr hG, hle⟩
  · let f : (X → ℕ) → ℝ≥0∞ := fun G ↦ ENNReal.ofReal (multisetTermWeight ν G)
    calc (∑' G : ↥(𝒢₁ ∪ 𝒢₂), f G)
        = ∑' G : X → ℕ, (𝒢₁ ∪ 𝒢₂).indicator f G := tsum_subtype (𝒢₁ ∪ 𝒢₂) f
      _ ≤ ∑' G : X → ℕ, (𝒢₁.indicator f G + 𝒢₂.indicator f G) := by
          refine tsum_le_tsum fun G ↦ ?_
          by_cases hG₁ : G ∈ 𝒢₁ <;> by_cases hG₂ : G ∈ 𝒢₂ <;> simp [hG₁, hG₂]
      _ = (∑' G : 𝒢₁, f G) + (∑' G : 𝒢₂, f G) := by
          rw [tsum_add, tsum_subtype 𝒢₁ f, tsum_subtype 𝒢₂ f]
      _ ≤ ENNReal.ofReal c₁ + ENNReal.ofReal c₂ := add_le_add hcost₁ hcost₂
      _ = ENNReal.ofReal (c₁ + c₂) := (ENNReal.ofReal_add hc₁ hc₂).symm

/-- Pruning lemma for multiset covers: if $0 \le \nu$ and $m \le \nu$ coordinatewise, any cover of
$\mathcal{F}$ of cost at most $c$ can be pruned by zeroing coordinates with $G(x) < m(x)$ so that
every $G$ in the cover satisfies $m(x) \le G(x)$ whenever $G(x) \ne 0$, without increasing cost. -/
theorem exists_pruned_multisetCover_of_hasMultisetCoverOfCostLe {ν m : X → ℝ}
    (hν : ∀ x, 0 ≤ ν x) (hm : ∀ x, m x ≤ ν x) {c : ℝ} {ℱ : Set (X → ℕ)}
    (h : HasMultisetCoverOfCostLe ν c ℱ) :
    ∃ 𝒢 : Set (X → ℕ), IsMultisetCover 𝒢 ℱ ∧
      (∑' G : 𝒢, ENNReal.ofReal (multisetTermWeight ν G)) ≤ ENNReal.ofReal c ∧
      ∀ G ∈ 𝒢, ∀ x, G x ≠ 0 → m x ≤ (G x : ℝ) := by
  classical
  rcases h with ⟨𝒢₀, hcov₀, hcost₀⟩
  let prune : (X → ℕ) → (X → ℕ) := fun G x ↦ if (G x : ℝ) < m x then 0 else G x
  have hprune_le : ∀ G, prune G ≤ G := fun G x ↦ by
    dsimp [prune]; split_ifs <;> omega
  have hprune_wt : ∀ G, multisetTermWeight ν (prune G) ≤ multisetTermWeight ν G := fun G ↦
    multisetTermWeight_le_of_eq_or_zero hν fun x ↦ by
      dsimp [prune]
      split_ifs with hlt
      · exact Or.inr ⟨rfl, hlt.le.trans (hm x)⟩
      · exact Or.inl rfl
  let 𝒢 : Set (X → ℕ) := prune '' 𝒢₀
  refine ⟨𝒢, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨G, hG, hGS⟩ := hcov₀ S hS
    exact ⟨prune G, ⟨G, hG, rfl⟩, (hprune_le G).trans hGS⟩
  · let sec : 𝒢 → 𝒢₀ := fun H ↦ ⟨H.2.choose, H.2.choose_spec.1⟩
    have hsec_eq : ∀ H : 𝒢, prune (sec H).1 = H.1 := fun H ↦ H.2.choose_spec.2
    have hsec_inj : Function.Injective sec := fun H₁ H₂ hEq ↦
      Subtype.ext (by rw [← hsec_eq H₁, ← hsec_eq H₂, hEq])
    let g : 𝒢₀ → ℝ≥0∞ := fun G ↦ ENNReal.ofReal (multisetTermWeight ν G)
    calc (∑' H : 𝒢, ENNReal.ofReal (multisetTermWeight ν H))
        ≤ ∑' H : 𝒢, g (sec H) := by
          refine tsum_le_tsum fun H ↦ ENNReal.ofReal_le_ofReal ?_
          rw [← hsec_eq H]
          exact hprune_wt (sec H).1
      _ ≤ ∑' G : 𝒢₀, g G := tsum_comp_le_tsum_of_injective hsec_inj g
      _ ≤ ENNReal.ofReal c := hcost₀
  · rintro _ ⟨G, -, rfl⟩ x hx
    dsimp [prune] at hx ⊢
    by_cases hlt : (G x : ℝ) < m x
    · simp [hlt] at hx
    · simpa [hlt] using not_lt.mp hlt

end MultisetCost

section MultisetSphere

/-- The finite set of multisets $G : X \to \mathbb{N}$ of exact total size $\sum_{x \in X} G(x) = m$
(`Finset.piAntidiag Finset.univ m` without `[DecidableEq X]` in its signature). -/
def multisetSphere (X : Type*) [Fintype X] (m : ℕ) : Finset (X → ℕ) := by
  classical exact Finset.piAntidiag Finset.univ m
/-- Membership in `multisetSphere X m` holds iff $\sum_x G(x) = m$. -/
@[simp, grind =]
theorem mem_multisetSphere_iff {X : Type*} [Fintype X] {m : ℕ} {G : X → ℕ} :
    G ∈ multisetSphere X m ↔ ∑ x, G x = m := by
  classical simp [multisetSphere, Finset.mem_piAntidiag]
/-- Coercion of `multisetSphere X m` to `Set (X → ℕ)`. -/
@[simp]
theorem coe_multisetSphere (X : Type*) [Fintype X] (m : ℕ) :
    (multisetSphere X m : Set (X → ℕ)) = {G : X → ℕ | ∑ x, G x = m} := by
  ext G; simp

/-- The sphere `multisetSphere X m` of multisets of exact size $m$ covers the tail
$\{S : X \to \mathbb{N} \mid m \le \sum_x S(x)\}$. -/
theorem isMultisetCover_multisetSphere (X : Type*) [Fintype X] (m : ℕ) :
    IsMultisetCover (multisetSphere X m : Set (X → ℕ)) {S : X → ℕ | m ≤ ∑ x, S x} := by
  classical
  intro S hS
  suffices ∀ k : ℕ, k ≤ ∑ x, S x → ∃ G : X → ℕ, (∑ x, G x = k) ∧ G ≤ S by
    obtain ⟨G, hsum, hle⟩ := this m hS
    exact ⟨G, by simp [hsum], hle⟩
  intro k
  induction k with
  | zero => exact fun _ ↦ ⟨0, by simp, fun _ ↦ Nat.zero_le _⟩
  | succ k ih =>
    intro hk
    obtain ⟨G₀, hsum₀, hle₀⟩ := ih (Nat.le_of_succ_le hk)
    have hex : ∃ x₀ : X, G₀ x₀ < S x₀ := by
      by_contra hnot
      push Not at hnot
      have hle_sum : ∑ x, S x ≤ ∑ x, G₀ x := Finset.sum_le_sum fun x _ ↦ hnot x
      omega
    obtain ⟨x₀, hx₀⟩ := hex
    let G₁ : X → ℕ := Function.update G₀ x₀ (G₀ x₀ + 1)
    refine ⟨G₁, ?_, fun x ↦ ?_⟩
    · have h1 := Finset.add_sum_erase Finset.univ G₁ (Finset.mem_univ x₀)
      have h2 := Finset.add_sum_erase Finset.univ G₀ (Finset.mem_univ x₀)
      have herase : ∑ x ∈ Finset.univ.erase x₀, G₁ x = ∑ x ∈ Finset.univ.erase x₀, G₀ x :=
        Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.ne_of_mem_erase hx) _ G₀
      have hx0_val : G₁ x₀ = G₀ x₀ + 1 := Function.update_self x₀ (G₀ x₀ + 1) G₀
      omega
    · by_cases hx : x = x₀
      · subst hx; simp [G₁]; omega
      · simpa [G₁, hx] using hle₀ x

/-- Numerical tail bound: for $N \ge 1$, $(e N)^{10 N} / (10 N)! \le 1 / 8$. -/
theorem exp_mul_pow_ten_mul_div_factorial_le_one_eighth {N : ℕ} (hN : 1 ≤ N) :
    (Real.exp 1 * (N : ℝ)) ^ (10 * N) / ((10 * N).factorial : ℝ) ≤ 1 / 8 := by
  set m : ℕ := 10 * N
  have hm_ge : 10 ≤ m := by omega
  have hm_real : Real.exp 1 * (N : ℝ) = (Real.exp 1 / 10) * (m : ℝ) := by simp [m]; ring
  have hexp_pow : Real.exp (m : ℝ) = Real.exp 1 ^ m := by rw [← Real.exp_nat_mul, mul_one]
  have hstep1 : (Real.exp 1 * (N : ℝ)) ^ m / (m.factorial : ℝ) ≤ (Real.exp 1 ^ 2 / 10) ^ m := by
    rw [hm_real, mul_pow, mul_div_assoc]
    calc (Real.exp 1 / 10) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ))
        ≤ (Real.exp 1 / 10) ^ m * Real.exp (m : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m) (by positivity)
      _ = (Real.exp 1 ^ 2 / 10) ^ m := by rw [hexp_pow, ← mul_pow]; congr 1; ring
  have hexp_bound : Real.exp 1 ^ 2 / 10 ≤ 4 / 5 := by
    have hlt : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have hnn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    nlinarith
  calc (Real.exp 1 * (N : ℝ)) ^ m / (m.factorial : ℝ)
      ≤ (Real.exp 1 ^ 2 / 10) ^ m := hstep1
    _ ≤ (4 / 5 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hexp_bound m
    _ ≤ (4 / 5 : ℝ) ^ 10 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_ge
    _ ≤ 1 / 8 := by norm_num

variable {X : Type*} [Fintype X]

/-- Multinomial identity on `multisetSphere X m`: for any probability simplex element $\mu$ on $X$
and $c \in \mathbb{R}$, the sum of `multisetTermWeight (fun x ↦ c * μ.weights x)` over size-$m$
multisets equals $c^m / m!$. -/
theorem sum_multisetSphere_multisetTermWeight_const_mul (c : ℝ) (m : ℕ)
    (μ : Convexity.StdSimplex ℝ≥0 X) :
    ∑ G ∈ multisetSphere X m, multisetTermWeight (fun x ↦ c * (μ.weights x : ℝ)) G =
      c ^ m / (m.factorial : ℝ) := by
  classical
  have hEq : multisetSphere X m = Finset.piAntidiag Finset.univ m := by
    ext G; simp [Finset.mem_piAntidiag]
  rw [hEq]
  have hterm : ∀ G ∈ Finset.piAntidiag Finset.univ m,
      multisetTermWeight (fun x ↦ c * (μ.weights x : ℝ)) G =
        (c ^ m / (m.factorial : ℝ)) * TauCeti.Probability.multinomialWeightReal μ.weights G := by
    intro G hG
    have hsum : ∑ x, G x = m := (Finset.mem_piAntidiag.mp hG).1
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [multisetTermWeight_const_mul,
      multinomialWeightReal_eq_factorial_mul_multisetTermWeight, hsum, div_mul_eq_mul_div,
      mul_left_comm, mul_div_cancel_left₀ _ hfac_ne]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    TauCeti.Probability.sum_multinomialWeightReal_eq_one m μ, mul_one]

/-- Exact sum of `multisetTermWeight` at $\nu(x) = e N \mu(x)$ over `multisetSphere X (10 * N)`. -/
theorem sum_multisetSphere_multisetTermWeight_exp_mul (N : ℕ) (μ : Convexity.StdSimplex ℝ≥0 X) :
    ∑ G ∈ multisetSphere X (10 * N),
        multisetTermWeight (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) G =
      (Real.exp 1 * (N : ℝ)) ^ (10 * N) / ((10 * N).factorial : ℝ) :=
  sum_multisetSphere_multisetTermWeight_const_mul (Real.exp 1 * (N : ℝ)) (10 * N) μ
/-- Upper bound $\le 1 / 8$ on the size-$(10N)$ multiset sphere cover cost for $N \ge 1$. -/
theorem sum_multisetSphere_multisetTermWeight_exp_mul_le_one_eighth {N : ℕ} (hN : 1 ≤ N)
    (μ : Convexity.StdSimplex ℝ≥0 X) :
    ∑ G ∈ multisetSphere X (10 * N),
        multisetTermWeight (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) G ≤ 1 / 8 := by
  rw [sum_multisetSphere_multisetTermWeight_exp_mul N μ]
  exact exp_mul_pow_ten_mul_div_factorial_le_one_eighth hN
/-- For $N \ge 1$ and any probability vector $\mu$ on $X$, the large-multiset tail
$\{S : X \to \mathbb{N} \mid 10 N \le \sum_x S(x)\}$ admits a finite multiset cover of cost at most
$1 / 8$ with respect to $\nu(x) = e N \mu(x)$. -/
theorem hasMultisetCoverOfCostLe_tail_ten_mul {N : ℕ} (hN : 1 ≤ N)
    (μ : Convexity.StdSimplex ℝ≥0 X) :
    HasMultisetCoverOfCostLe (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 8)
      {S : X → ℕ | 10 * N ≤ ∑ x, S x} :=
  HasMultisetCoverOfCostLe.of_finset
    (fun x ↦ mul_nonneg (mul_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg N)) (μ.weights x).2)
    (multisetSphere X (10 * N)) (isMultisetCover_multisetSphere X (10 * N))
    (sum_multisetSphere_multisetTermWeight_exp_mul_le_one_eighth hN μ)
end MultisetSphere

/-! ### 4. Symmetric Tuple Sets on `Fin k → 𝕋` -/

section SymmetricTupleSet
variable {𝕋 : Type*} {k : ℕ}

/-- A set of $k$-tuples $V \subseteq (\mathrm{Fin}\;k \to \mathbb{T})$ is symmetric if membership in
$V$ is invariant under all coordinate permutations $\sigma \in \mathfrak{S}_k$. -/
def IsSymmetricTupleSet (V : Set (Fin k → 𝕋)) : Prop :=
  ∀ σ : Equiv.Perm (Fin k), ∀ y : Fin k → 𝕋, y ∘ σ ∈ V ↔ y ∈ V
/-- Definitional expansion of `IsSymmetricTupleSet`. -/
lemma isSymmetricTupleSet_def (V : Set (Fin k → 𝕋)) :
    IsSymmetricTupleSet V ↔ ∀ σ : Equiv.Perm (Fin k), ∀ y : Fin k → 𝕋, y ∘ σ ∈ V ↔ y ∈ V :=
  Iff.rfl

/-- One-sided permutation closure suffices for `IsSymmetricTupleSet`. -/
theorem IsSymmetricTupleSet.of_imp {V : Set (Fin k → 𝕋)}
    (h : ∀ σ : Equiv.Perm (Fin k), ∀ y ∈ V, y ∘ σ ∈ V) :
    IsSymmetricTupleSet V := by
  intro σ y
  refine ⟨fun hy ↦ ?_, h σ y⟩
  have hinv := h σ.symm (y ∘ σ) hy
  have hcomp : (y ∘ σ) ∘ σ.symm = y := by ext i; simp
  rwa [hcomp] at hinv

/-- The empty tuple set is symmetric. -/
@[simp]
theorem isSymmetricTupleSet_empty : IsSymmetricTupleSet (∅ : Set (Fin k → 𝕋)) :=
  fun _ _ ↦ Iff.rfl
/-- The universal tuple set is symmetric. -/
@[simp]
theorem isSymmetricTupleSet_univ : IsSymmetricTupleSet (Set.univ : Set (Fin k → 𝕋)) :=
  fun _ _ ↦ Iff.rfl
/-- Binary unions preserve `IsSymmetricTupleSet`. -/
theorem IsSymmetricTupleSet.union {U V : Set (Fin k → 𝕋)} (hU : IsSymmetricTupleSet U)
    (hV : IsSymmetricTupleSet V) : IsSymmetricTupleSet (U ∪ V) :=
  fun σ y ↦ (hU σ y).or (hV σ y)
/-- Arbitrary indexed unions preserve `IsSymmetricTupleSet`. -/
theorem IsSymmetricTupleSet.iUnion {ι : Type*} {V : ι → Set (Fin k → 𝕋)}
    (hV : ∀ i, IsSymmetricTupleSet (V i)) : IsSymmetricTupleSet (⋃ i, V i) := by
  intro σ y
  simp only [Set.mem_iUnion]
  exact exists_congr fun i ↦ hV i σ y
/-- Bounded indexed unions preserve `IsSymmetricTupleSet`. -/
theorem IsSymmetricTupleSet.biUnion {ι : Type*} {s : Set ι} {V : ι → Set (Fin k → 𝕋)}
    (hV : ∀ i ∈ s, IsSymmetricTupleSet (V i)) : IsSymmetricTupleSet (⋃ i ∈ s, V i) := by
  intro σ y
  simp only [Set.mem_iUnion, exists_prop]
  exact exists_congr fun i ↦ and_congr_right fun hi ↦ hV i hi σ y

end SymmetricTupleSet

/-! ### 5. Concrete `[Nontrivial]` Positive and Negative Witnesses on `Fin 2` -/

section Witnesses

/-- Concrete evaluation of `uniformSubsetMeasure (Fin 2) 1` on the singleton `{{0}}`. -/
theorem uniformSubsetMeasure_real_singleton_fin_two :
    (uniformSubsetMeasure (Fin 2) 1).real {{(0 : Fin 2)}} = 1 / 2 := by
  simp [uniformSubsetMeasure_real_singleton, Set.ncard_singleton]

/-- Positive `[Nontrivial]` witness for `IsPSmall` on `Fin 2`: the pair of singletons
`{{0}, {1}}` is $(1/4)$-small ($1/4 + 1/4 = 1/2$). -/
theorem isPSmall_pair_singletons_one_fourth :
    IsPSmall (1 / 4) ({{(0 : Fin 2)}, {(1 : Fin 2)}} : Set (Set (Fin 2))) := by
  classical
  refine ⟨Finset.univ.image (fun x : Fin 2 ↦ ({x} : Set (Fin 2))), ?_, ?_⟩
  · rintro S (rfl | rfl)
    · exact ⟨{0}, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ 0)), Subset.rfl⟩
    · exact ⟨{1}, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ 1)), Subset.rfl⟩
  · rw [Finset.sum_image fun x _ y _ hxy ↦ Set.singleton_injective hxy]
    simp only [Set.ncard_singleton, pow_one, Fin.sum_univ_two]
    norm_num

/-- Negative `[Nontrivial]` witness for `IsPSmall` on `Fin 2`: the pair of singletons
`{{0}, {1}}` is not $(1/2)$-small. -/
theorem not_isPSmall_pair_singletons_one_half :
    ¬ IsPSmall (1 / 2) ({{(0 : Fin 2)}, {(1 : Fin 2)}} : Set (Set (Fin 2))) := by
  rintro ⟨𝒢, hcov, hcost⟩
  obtain ⟨G₀, hG₀, hsub₀⟩ := hcov {0} (Or.inl rfl)
  obtain ⟨G₁, hG₁, hsub₁⟩ := hcov {1} (Or.inr rfl)
  have hnn : ∀ G ∈ 𝒢, (0 : ℝ) ≤ (1 / 2 : ℝ) ^ G.ncard := fun G _ ↦ by positivity
  rcases Set.subset_singleton_iff_eq.mp hsub₀ with rfl | rfl
  · linarith [show (1 : ℝ) ≤ ∑ G ∈ 𝒢, (1 / 2 : ℝ) ^ G.ncard by
      simpa using Finset.single_le_sum hnn hG₀]
  · rcases Set.subset_singleton_iff_eq.mp hsub₁ with rfl | rfl
    · linarith [show (1 : ℝ) ≤ ∑ G ∈ 𝒢, (1 / 2 : ℝ) ^ G.ncard by
        simpa using Finset.single_le_sum hnn hG₁]
    · have hne : ({(0 : Fin 2)} : Set (Fin 2)) ≠ {(1 : Fin 2)} :=
        fun hEq ↦ by have h01 := Set.singleton_injective hEq; omega
      have hpair := Finset.add_le_sum hnn hG₀ hG₁ hne
      simp only [Set.ncard_singleton, pow_one] at hpair
      linarith

private lemma multisetTermWeight_const_single_fin_two (p : ℝ) (i : Fin 2) :
    multisetTermWeight (fun _ : Fin 2 ↦ p) (Pi.single i 1) = p := by
  rw [multisetTermWeight_def, Fin.prod_univ_two]; fin_cases i <;> simp
private lemma eq_zero_or_eq_single_of_le_fin_two {i : Fin 2} {G : Fin 2 → ℕ}
    (hG : G ≤ Pi.single i 1) : G = 0 ∨ G = Pi.single i 1 := by
  by_cases hGi : G i = 0
  · exact Or.inl <| funext fun j ↦ by have hj := hG j; fin_cases i <;> fin_cases j <;> simp_all
  · have hGi1 : G i = 1 := by have hi := hG i; simp only [Pi.single_eq_same] at hi; omega
    exact Or.inr <| funext fun j ↦ by have hj := hG j; fin_cases i <;> fin_cases j <;> simp_all
private lemma single_zero_ne_single_one_fin_two :
    (Pi.single (0 : Fin 2) 1 : Fin 2 → ℕ) ≠ Pi.single 1 1 :=
  fun hEq ↦ by have h0 := congr_fun hEq 0; simp at h0

/-- Positive `[Nontrivial]` witness for `HasMultisetCoverOfCostLe` on `Fin 2`. -/
theorem hasMultisetCoverOfCostLe_pair_single_one_fourth :
    HasMultisetCoverOfCostLe (fun _ : Fin 2 ↦ (1 / 4 : ℝ)) (1 / 2)
      ({Pi.single 0 1, Pi.single 1 1} : Set (Fin 2 → ℕ)) := by
  refine HasMultisetCoverOfCostLe.of_finset (fun _ ↦ by norm_num)
    {Pi.single 0 1, Pi.single 1 1} ?_ ?_
  · rintro S (rfl | rfl) <;> [exact ⟨_, by simp, le_rfl⟩; exact ⟨_, by simp, le_rfl⟩]
  · rw [Finset.sum_pair single_zero_ne_single_one_fin_two, multisetTermWeight_const_single_fin_two,
      multisetTermWeight_const_single_fin_two]; norm_num

/-- Negative `[Nontrivial]` witness for `HasMultisetCoverOfCostLe` on `Fin 2`. -/
theorem not_hasMultisetCoverOfCostLe_pair_single_one_half :
    ¬ HasMultisetCoverOfCostLe (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 2)
      ({Pi.single 0 1, Pi.single 1 1} : Set (Fin 2 → ℕ)) := by
  intro h
  have hfin : ({Pi.single 0 1, Pi.single 1 1} : Set (Fin 2 → ℕ)).Finite :=
    (Set.finite_singleton _).insert _
  obtain ⟨𝒢, hcov, hcost⟩ := (hasMultisetCoverOfCostLe_iff_exists_finset_of_finite hfin
    (fun _ ↦ by norm_num) (by norm_num)).mp h
  obtain ⟨G₀, hG₀, hle₀⟩ := hcov (Pi.single 0 1) (Or.inl rfl)
  obtain ⟨G₁, hG₁, hle₁⟩ := hcov (Pi.single 1 1) (Or.inr rfl)
  have hnn : ∀ G ∈ 𝒢, 0 ≤ multisetTermWeight (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) G :=
    fun G _ ↦ multisetTermWeight_nonneg (fun _ ↦ by norm_num) G
  rcases eq_zero_or_eq_single_of_le_fin_two hle₀ with rfl | rfl
  · linarith [show (1 : ℝ) ≤ ∑ G ∈ 𝒢, multisetTermWeight (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) G by
      simpa using Finset.single_le_sum hnn hG₀]
  · rcases eq_zero_or_eq_single_of_le_fin_two hle₁ with rfl | rfl
    · linarith [show (1 : ℝ) ≤ ∑ G ∈ 𝒢, multisetTermWeight (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) G by
        simpa using Finset.single_le_sum hnn hG₁]
    · have hpair := Finset.add_le_sum hnn hG₀ hG₁ single_zero_ne_single_one_fin_two
      rw [multisetTermWeight_const_single_fin_two, multisetTermWeight_const_single_fin_two] at hpair
      linarith

/-- Positive `[Nontrivial]` witness for `IsSymmetricTupleSet` on `Fin 2 → Fin 2`: the off-diagonal
pair set $\{y \mid y_0 \ne y_1\}$ is symmetric. -/
theorem isSymmetricTupleSet_ne_pair_fin_two :
    IsSymmetricTupleSet {y : Fin 2 → Fin 2 | y 0 ≠ y 1} := by
  refine IsSymmetricTupleSet.of_imp fun σ y hy hEq ↦ ?_
  simp only [Set.mem_ofPred_eq, Function.comp_apply] at hy hEq
  have hinj : ∀ a b : Fin 2, y a = y b → a = b := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all
  have h01 : (0 : Fin 2) = 1 := σ.injective (hinj (σ 0) (σ 1) hEq)
  omega

/-- Negative `[Nontrivial]` witness for `IsSymmetricTupleSet` on `Fin 2 → Fin 2`: the singleton
`{id}` is not invariant under swapping coordinates. -/
theorem not_isSymmetricTupleSet_singleton_id_fin_two :
    ¬ IsSymmetricTupleSet ({id} : Set (Fin 2 → Fin 2)) := by
  intro h
  have h0 : (id ∘ Equiv.swap (0 : Fin 2) 1) 0 = id 0 :=
    congr_fun ((h (Equiv.swap 0 1) id).mpr rfl) 0
  simp at h0

end Witnesses

end Papers.arxiv_2204_10309
