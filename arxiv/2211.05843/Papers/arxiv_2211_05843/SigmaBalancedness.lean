module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Bartl and Miklós Pintér,
   "The κ-core and the κ-balancedness of TU games", arXiv:2211.05843 (v1),
   https://arxiv.org/abs/2211.05843. Original paper copyright (c) 2022 David Bartl and
   Miklós Pintér, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05843.SigmaAdditiveCase

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Countably Supported $\sigma$-Schmeidler Balancedness and Weak-vs-Pointwise Convergence

This module formalizes Remark 21 (, `main.tex:1346-1377`) in Subsection 5.1 of
David Bartl and Miklós Pintér, *"The $\kappa$-core and the $\kappa$-balancedness of TU games"*
(`arXiv:2211.05843v1`), proving under standard Lean axioms that:

1. For any non-negative weight system on an arbitrary coalition family $\mathcal{A}'$, pointwise
   convergence of partial coalitional indicator sums $\sum_{S \in F_n} w_S \chi_S \to \chi_N$ is
   equivalent to weak convergence in $\Lambda(\mathcal{A})$ with respect to
   $\mathrm{ca}(\mathcal{A})$ (`tendsto_coalitionalLinearMap_finset_iff_forall_tendsto`,
   `hasSum_indicator_iff_tendsto_coalitionalLinearMap`), without assuming $\mathcal{A}$ is a
   $\sigma$-algebra.
2. Under the extended-real series convention `sigmaExtendedSum` (assigning $+\infty$ to every
   conditionally convergent series, `sigmaExtendedSum_eq_top_of_conditionallyConvergent`), the
   countably supported $\sigma$-extension `TUGame.IsSigmaSchmeidlerBalanced`—together with its
   right-directed net generalization—is covered by Schmeidler $\aleph_0$-balancedness for every
   transferable utility game
   (`TUGame.isSchmeidlerKappaBalanced_aleph0_iff_forall_countablySupported_net`,
   `TUGame.IsSchmeidlerKappaBalanced.isSigmaSchmeidlerBalanced`).
3. Consequently, `coOneGame` satisfies `TUGame.IsSigmaSchmeidlerBalanced` even though
   `coOneGame.caCore = ∅` (`isSigmaSchmeidlerBalanced_coOneGame`).

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2211_05843`:

- `IsCountablySupportedNonneg`, `sigmaExtendedSum`, `sigmaExtendedSum_of_summable`,
  `sigmaExtendedSum_of_not_summable_posPart`,
  `sigmaExtendedSum_of_summable_posPart_of_not_summable`,
  `sigmaExtendedSum_eq_top_of_conditionallyConvergent`: countably supported non-negative weight
  systems $\mathbb{R}_+^{[\mathcal{A}']}$ and the extended-real series convention.
- `tendsto_coalitionalLinearMap_finset_iff_forall_tendsto`,
  `hasSum_indicator_iff_tendsto_coalitionalLinearMap`, `HasCoalitionalSum`: equivalence between
  pointwise convergence on `N` and weak convergence in $\Lambda(\mathcal{A})$ with respect to
  $\mathrm{ca}(\mathcal{A})$.
- `TUGame.IsSigmaSchmeidlerBalanced`, `TUGame.sigmaSchmeidlerValue`,
  `TUGame.sigmaSchmeidlerValue_le_iff_isSigmaSchmeidlerBalanced`,
  `TUGame.exists_finsupp_seq_tendsto_of_isCountablySupportedNonneg`,
  `TUGame.isSchmeidlerKappaBalanced_aleph0_iff_forall_countablySupported_net`,
  `TUGame.IsSchmeidlerKappaBalanced.isSigmaSchmeidlerBalanced`,
  `isSigmaSchmeidlerBalanced_coOneGame`: $\sigma$-Schmeidler balancedness, sequential and net
  coverage by Schmeidler $\aleph_0$-balancedness, and satisfaction by `coOneGame`.

## Source correspondence

- `main.tex` (`arXiv:2211.05843v1`, Subsection 5.1):
  - Lines 1346–1377 (Remark 21, , ):
    `IsCountablySupportedNonneg`, `sigmaExtendedSum`,
    `sigmaExtendedSum_eq_top_of_conditionallyConvergent`,
    `tendsto_coalitionalLinearMap_finset_iff_forall_tendsto`,
    `hasSum_indicator_iff_tendsto_coalitionalLinearMap`, `TUGame.IsSigmaSchmeidlerBalanced`,
    `TUGame.sigmaSchmeidlerValue`,
    `TUGame.isSchmeidlerKappaBalanced_aleph0_iff_forall_countablySupported_net`,
    `TUGame.IsSchmeidlerKappaBalanced.isSigmaSchmeidlerBalanced`,
    `isSigmaSchmeidlerBalanced_coOneGame`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_05843

open Filter Function MeasureTheory Set
open scoped Cardinal ENNReal NNReal Topology

universe u v

section SigmaBalancedness

variable {N : Type u}

private lemma finsupp_sum_apply {ι α : Type*} (s : Finset ι) (f : ι → (α →₀ ℝ)) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  simp

private lemma simpleSetFun_coe_sum {𝒜 : Set (Set N)} {ι : Type*} (s : Finset ι)
    (f : ι → SimpleSetFun 𝒜) (x : N) :
    (∑ i ∈ s, f i).1 x = ∑ i ∈ s, (f i).1 x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j t hjt ih =>
    rw [Finset.sum_insert hjt, Submodule.coe_add, lp.coeFn_add, Pi.add_apply, ih,
      Finset.sum_insert hjt]

/-- A weight function `w : 𝒜' → ℝ` belongs to $\mathbb{R}_+^{[\mathcal{A}']}$ if its support is
countable and all its values are non-negative. -/
def IsCountablySupportedNonneg {𝒜' : Set (Set N)} (w : 𝒜' → ℝ) : Prop :=
  (Function.support w).Countable ∧ ∀ S : 𝒜', 0 ≤ w S

/-- Definitional unfolding of `IsCountablySupportedNonneg`. -/
lemma isCountablySupportedNonneg_def {𝒜' : Set (Set N)} (w : 𝒜' → ℝ) :
    IsCountablySupportedNonneg w = ((Function.support w).Countable ∧ ∀ S : 𝒜', 0 ≤ w S) := by rfl

/-- Pointwise characterization of `IsCountablySupportedNonneg`. -/
@[simp, grind =]
theorem isCountablySupportedNonneg_iff {𝒜' : Set (Set N)} {w : 𝒜' → ℝ} :
    IsCountablySupportedNonneg w ↔ (Function.support w).Countable ∧ ∀ S : 𝒜', 0 ≤ w S := by rfl

/-- Extended-real unordered series value assigning `((∑' s, a s : ℝ) : EReal)` when `a` is
unconditionally (equivalently, absolutely) summable, `⊥` when `max (a ·) 0` is summable while `a`
is not summable, and `⊤` whenever `max (a ·) 0` is not summable (in particular for every
conditionally convergent series). -/
noncomputable def sigmaExtendedSum {α : Type*} (a : α → ℝ) : EReal :=
  @ite EReal (Summable (fun s ↦ max (a s) 0)) (Classical.propDecidable _)
    (@ite EReal (Summable a) (Classical.propDecidable _) ((∑' s, a s : ℝ) : EReal) ⊥)
    ⊤

/-- Definitional unfolding of `sigmaExtendedSum`. -/
lemma sigmaExtendedSum_def {α : Type*} (a : α → ℝ) :
    sigmaExtendedSum a =
      @ite EReal (Summable (fun s ↦ max (a s) 0)) (Classical.propDecidable _)
        (@ite EReal (Summable a) (Classical.propDecidable _) ((∑' s, a s : ℝ) : EReal) ⊥)
        ⊤ := by rfl

/-- On unconditionally (absolutely) summable families, `sigmaExtendedSum` agrees with
`((∑' s, a s : ℝ) : EReal)`. -/
@[simp]
theorem sigmaExtendedSum_of_summable {α : Type*} {a : α → ℝ} (ha : Summable a) :
    sigmaExtendedSum a = ((∑' s, a s : ℝ) : EReal) := by
  have hp : Summable (fun s ↦ max (a s) 0) :=
    Summable.of_nonneg_of_le (fun s ↦ le_max_right (a s) 0)
      (fun s ↦ max_le (le_abs_self (a s)) (abs_nonneg (a s))) ha.abs
  simp [sigmaExtendedSum_def, hp, ha]

/-- Whenever the positive part `fun s ↦ max (a s) 0` is not summable, `sigmaExtendedSum a = ⊤`. -/
@[simp]
theorem sigmaExtendedSum_of_not_summable_posPart {α : Type*} {a : α → ℝ}
    (h : ¬ Summable (fun s ↦ max (a s) 0)) :
    sigmaExtendedSum a = ⊤ := by
  simp [sigmaExtendedSum_def, h]

/-- When `fun s ↦ max (a s) 0` is summable and `a` is not summable, `sigmaExtendedSum a = ⊥`. -/
theorem sigmaExtendedSum_of_summable_posPart_of_not_summable {α : Type*} {a : α → ℝ}
    (hp : Summable (fun s ↦ max (a s) 0)) (ha : ¬ Summable a) :
    sigmaExtendedSum a = ⊥ := by
  simp [sigmaExtendedSum_def, hp, ha]

private lemma summable_equiv_iff {α β : Type*} (e : α ≃ β) {f : β → ℝ} :
    Summable (fun x ↦ f (e x)) ↔ Summable f :=
  e.summable_iff

/-- Any conditionally convergent series (ordered partial sums along an enumeration `e : ℕ ≃ α`
converge in `ℝ` while `a` is not unconditionally/absolutely summable) evaluates to `⊤` under
`sigmaExtendedSum`. -/
theorem sigmaExtendedSum_eq_top_of_conditionallyConvergent {α : Type*} {a : α → ℝ} (e : ℕ ≃ α)
    (hconv : ∃ l : ℝ, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, a (e k)) atTop (𝓝 l))
    (hnsum : ¬ Summable a) :
    sigmaExtendedSum a = ⊤ := by
  apply sigmaExtendedSum_of_not_summable_posPart
  intro hp
  obtain ⟨l, hl⟩ := hconv
  have hp_nat : Summable (fun k : ℕ ↦ max (a (e k)) 0) := (summable_equiv_iff e).mpr hp
  have hneg_lim : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, max (-a (e k)) 0) atTop
      (𝓝 ((∑' k : ℕ, max (a (e k)) 0) - l)) := by
    have hident : ∀ k : ℕ, max (-a (e k)) 0 = max (a (e k)) 0 - a (e k) := by
      intro k
      by_cases hk : 0 ≤ a (e k)
      · rw [max_eq_right (neg_nonpos.mpr hk), max_eq_left hk, sub_self]
      · push Not at hk
        rw [max_eq_left (neg_nonneg.mpr hk.le), max_eq_right hk.le, zero_sub]
    simp_rw [hident, Finset.sum_sub_distrib]
    exact hp_nat.hasSum.tendsto_sum_nat.sub hl
  have hneg_mono : Monotone (fun n ↦ ∑ k ∈ Finset.range n, max (-a (e k)) 0) :=
    fun _ _ hle ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
      fun _ _ _ ↦ le_max_right _ _
  have hneg_nat : Summable (fun k : ℕ ↦ max (-a (e k)) 0) :=
    summable_of_sum_range_le (fun _ ↦ le_max_right _ _) fun n ↦
      le_of_tendsto_of_tendsto tendsto_const_nhds hneg_lim
        (Filter.eventually_atTop.mpr ⟨n, fun _ hm ↦ hneg_mono hm⟩)
  have ha_nat : Summable (fun k : ℕ ↦ a (e k)) := by
    have hsub := hp_nat.sub hneg_nat
    refine hsub.congr fun k ↦ ?_
    by_cases hk : 0 ≤ a (e k)
    · rw [max_eq_left hk, max_eq_right (neg_nonpos.mpr hk), sub_zero]
    · push Not at hk
      rw [max_eq_right hk.le, max_eq_left (neg_nonneg.mpr hk.le), zero_sub, neg_neg]
  exact hnsum ((summable_equiv_iff e).mp ha_nat)

/-! ### Algebra-of-sets weak convergence for monotone bounded simple-function sequences -/

private lemma preimage_mem_setAlgebra_of_finset_sum {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜)
    (G : Finset 𝒜) (c : 𝒜 → ℝ) :
    ∀ P : Set ℝ, {x : N | (∑ S ∈ G, c S * S.1.indicator (fun _ ↦ (1 : ℝ)) x) ∈ P} ∈ 𝒜 := by
  classical
  induction G using Finset.induction with
  | empty =>
    intro P
    by_cases h0 : (0 : ℝ) ∈ P
    · have heq : {x : N | (∑ S ∈ (∅ : Finset 𝒜), c S * S.1.indicator (fun _ ↦ (1 : ℝ)) x) ∈ P} =
          Set.univ := by ext x; simp [h0]
      rw [heq]; exact h𝒜.univ_mem
    · have heq : {x : N | (∑ S ∈ (∅ : Finset 𝒜), c S * S.1.indicator (fun _ ↦ (1 : ℝ)) x) ∈ P} =
          ∅ := by ext x; simp [h0]
      rw [heq]; exact h𝒜.empty_mem
  | insert T G hTG ih =>
    intro P
    have heq : {x : N | (∑ S ∈ insert T G, c S * S.1.indicator (fun _ ↦ (1 : ℝ)) x) ∈ P} =
        (T.1 ∩ {x : N | (∑ S ∈ G, c S * S.1.indicator (fun _ ↦ (1 : ℝ)) x) ∈
          (fun y ↦ c T + y) ⁻¹' P}) ∪
        (T.1ᶜ ∩ {x : N | (∑ S ∈ G, c S * S.1.indicator (fun _ ↦ (1 : ℝ)) x) ∈ P}) := by
      ext x
      change (∑ S ∈ insert T G, c S * S.1.indicator (fun _ ↦ (1 : ℝ)) x) ∈ P ↔
        x ∈ (T.1 ∩ {y : N | (∑ S ∈ G, c S * S.1.indicator (fun _ ↦ (1 : ℝ)) y) ∈
            (fun r ↦ c T + r) ⁻¹' P}) ∪
          (T.1ᶜ ∩ {y : N | (∑ S ∈ G, c S * S.1.indicator (fun _ ↦ (1 : ℝ)) y) ∈ P})
      rw [Finset.sum_insert hTG]
      by_cases hxT : x ∈ T.1 <;> simp [hxT]
    rw [heq]
    exact h𝒜.union_mem (h𝒜.inter_mem T.2 (ih _)) (h𝒜.inter_mem (h𝒜.compl_mem T.2) (ih P))

private lemma preimage_mem_setAlgebra_of_simpleSetFun {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜)
    (g : SimpleSetFun 𝒜) (P : Set ℝ) :
    {x : N | g.1 x ∈ P} ∈ 𝒜 := by
  obtain ⟨u, hu⟩ := SimpleSetFun.surjective_ofFinsupp 𝒜 g
  have hset : {x : N | g.1 x ∈ P} =
      {x : N | (∑ S ∈ u.support, u S * S.1.indicator (fun _ ↦ (1 : ℝ)) x) ∈ P} := by
    ext x
    change g.1 x ∈ P ↔ (∑ S ∈ u.support, u S * S.1.indicator (fun _ ↦ (1 : ℝ)) x) ∈ P
    rw [← hu, SimpleSetFun.coe_ofFinsupp, finsuppToLp_apply, Finsupp.sum]
  rw [hset]
  exact preimage_mem_setAlgebra_of_finset_sum h𝒜 u.support (⇑u) P

private noncomputable def restrictSimpleSetFun {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜) (E : 𝒜)
    (u : 𝒜 →₀ ℝ) : SimpleSetFun 𝒜 :=
  u.sum (fun S r ↦ r • SimpleSetFun.indicator 𝒜 ⟨S.1 ∩ E.1, h𝒜.inter_mem S.2 E.2⟩)

private lemma restrictSimpleSetFun_apply {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜) (E : 𝒜)
    (u : 𝒜 →₀ ℝ) (x : N) :
    (restrictSimpleSetFun h𝒜 E u).1 x =
      E.1.indicator (fun y ↦ (SimpleSetFun.ofFinsupp 𝒜 u).1 y) x := by
  rw [restrictSimpleSetFun, Finsupp.sum, simpleSetFun_coe_sum]
  by_cases hxE : x ∈ E.1
  · rw [Set.indicator_of_mem hxE, SimpleSetFun.coe_ofFinsupp, finsuppToLp_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, SimpleSetFun.indicator_apply]
    by_cases hxS : x ∈ S.1 <;> simp [hxS, hxE]
  · rw [Set.indicator_of_notMem hxE]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    rw [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, SimpleSetFun.indicator_apply]
    simp [hxE]

private lemma ofFinsupp_eq_add_restrictSimpleSetFun {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜)
    (E : 𝒜) (u : 𝒜 →₀ ℝ) :
    SimpleSetFun.ofFinsupp 𝒜 u =
      restrictSimpleSetFun h𝒜 E u +
        restrictSimpleSetFun h𝒜 ⟨E.1ᶜ, h𝒜.compl_mem E.2⟩ u := by
  apply Subtype.ext; apply lp.ext; ext x
  rw [Submodule.coe_add, lp.coeFn_add, Pi.add_apply, restrictSimpleSetFun_apply,
    restrictSimpleSetFun_apply]
  by_cases hxE : x ∈ E.1 <;> simp [hxE]

private lemma exists_subsets_bound_toStrongDual_restrict {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜)
    (μ : BoundedCharge 𝒜) (E : 𝒜) (u : 𝒜 →₀ ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ E.1, |(SimpleSetFun.ofFinsupp 𝒜 u).1 x| ≤ M) :
    ∃ A₁ A₂ : 𝒜, A₁.1 ⊆ E.1 ∧ A₂.1 ⊆ E.1 ∧
      |BoundedCharge.toStrongDual h𝒜 μ (restrictSimpleSetFun h𝒜 E u)| ≤
        M * (|μ A₁| + |μ A₂|) := by
  classical
  let F : Finset 𝒜 := u.support
  let P : Finset (Finset 𝒜) := F.powerset
  let minterm : Finset 𝒜 → Set N := fun σ ↦ E.1 ∩ ⋂ S ∈ F, if S ∈ σ then S.1 else S.1ᶜ
  have hmin_mem : ∀ σ, minterm σ ∈ 𝒜 := fun σ ↦
    h𝒜.inter_mem E.2 (h𝒜.biInter_mem F fun S _ ↦ by
      by_cases h : S ∈ σ
      · simp [h, S.2]
      · simp [h, h𝒜.compl_mem S.2])
  let B : Finset 𝒜 → 𝒜 := fun σ ↦ ⟨minterm σ, hmin_mem σ⟩
  have hdisj_all : (P : Set (Finset 𝒜)).PairwiseDisjoint minterm := by
    intro σ₁ h₁ σ₂ h₂ hne
    rw [Finset.mem_coe, Finset.mem_powerset] at h₁ h₂
    have hex : ∃ S ∈ F, (S ∈ σ₁) ≠ (S ∈ σ₂) := by
      by_contra hall; push Not at hall; apply hne; ext S
      by_cases hSF : S ∈ F
      · exact (hall S hSF).to_iff
      · exact ⟨fun h ↦ (hSF (h₁ h)).elim, fun h ↦ (hSF (h₂ h)).elim⟩
    obtain ⟨S, hSF, hS⟩ := hex
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have p1 := Set.mem_iInter₂.mp hx₁.2 S hSF
    have p2 := Set.mem_iInter₂.mp hx₂.2 S hSF
    by_cases hm₁ : S ∈ σ₁ <;> by_cases hm₂ : S ∈ σ₂ <;> simp_all
  have hadd := μ.isAdditiveSetFun h𝒜
  have hμ_inter : ∀ S ∈ F, μ ⟨S.1 ∩ E.1, h𝒜.inter_mem S.2 E.2⟩ =
      ∑ σ ∈ P.filter (S ∈ ·), μ (B σ) := by
    intro S hSF
    have hdisj_S : ((P.filter (S ∈ ·) : Set (Finset 𝒜))).PairwiseDisjoint
        (fun σ ↦ (B σ : Set N)) :=
      hdisj_all.subset (Finset.coe_subset.mpr (Finset.filter_subset _ P))
    have hu := hadd.apply_biUnion_finset_coe (P.filter (S ∈ ·)) B hdisj_S
    have hset : (⋃ σ ∈ P.filter (S ∈ ·), minterm σ) = S.1 ∩ E.1 := by
      ext x
      simp only [minterm, P, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
        Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨σ, ⟨_, hSσ⟩, hxE, hxF⟩
        exact ⟨by simpa [hSσ] using hxF S hSF, hxE⟩
      · rintro ⟨hxS, hxE⟩
        refine ⟨F.filter (fun T ↦ x ∈ T.1), ⟨Finset.filter_subset _ F,
          Finset.mem_filter.mpr ⟨hSF, hxS⟩⟩, hxE, fun T hTF ↦ ?_⟩
        by_cases hxT : x ∈ T.1 <;> simp [Finset.mem_filter, hTF, hxT]
    have heq : (⟨⋃ σ ∈ P.filter (S ∈ ·), (B σ : Set N),
        h𝒜.biUnion_mem _ (fun σ _ ↦ (B σ).2)⟩ : 𝒜) = ⟨S.1 ∩ E.1, h𝒜.inter_mem S.2 E.2⟩ :=
      Subtype.ext hset
    rwa [heq] at hu
  have heval : BoundedCharge.toStrongDual h𝒜 μ (restrictSimpleSetFun h𝒜 E u) =
      ∑ σ ∈ P, (∑ S ∈ F, if S ∈ σ then u S else 0) * μ (B σ) := by
    rw [restrictSimpleSetFun, Finsupp.sum, map_sum]
    have step1 : ∑ S ∈ F, BoundedCharge.toStrongDual h𝒜 μ
        (u S • SimpleSetFun.indicator 𝒜 ⟨S.1 ∩ E.1, h𝒜.inter_mem S.2 E.2⟩) =
        ∑ S ∈ F, ∑ σ ∈ P, (if S ∈ σ then u S else 0) * μ (B σ) := by
      refine Finset.sum_congr rfl fun S hSF ↦ ?_
      rw [map_smul, smul_eq_mul, BoundedCharge.toStrongDual_indicator, hμ_inter S hSF,
        Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      split_ifs <;> ring
    rw [step1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ ↦ (Finset.sum_mul _ _ _).symm
  have hterm : ∀ σ ∈ P, |(∑ S ∈ F, if S ∈ σ then u S else 0) * μ (B σ)| ≤ M * |μ (B σ)| := by
    intro σ _; rw [abs_mul]
    by_cases hne : (B σ : Set N).Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hval_x : (SimpleSetFun.ofFinsupp 𝒜 u).1 x = ∑ S ∈ F, if S ∈ σ then u S else 0 := by
        rw [SimpleSetFun.coe_ofFinsupp, finsuppToLp_apply, Finsupp.sum]
        refine Finset.sum_congr rfl fun S hSF ↦ ?_
        have hxS := Set.mem_iInter₂.mp hx.2 S hSF
        by_cases hσ : S ∈ σ <;> simp_all
      rw [← hval_x]
      exact mul_le_mul_of_nonneg_right (hbound x hx.1) (abs_nonneg _)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have heq0 : B σ = ⟨∅, h𝒜.empty_mem⟩ := Subtype.ext hne
      rw [heq0, μ.apply_empty h𝒜.empty_mem, abs_zero, mul_zero, mul_zero]
  let Ppos := P.filter (fun σ ↦ 0 ≤ μ (B σ))
  let Pneg := P.filter (fun σ ↦ μ (B σ) < 0)
  let A₁ : 𝒜 := ⟨⋃ σ ∈ Ppos, (B σ : Set N), h𝒜.biUnion_mem Ppos (fun σ _ ↦ (B σ).2)⟩
  let A₂ : 𝒜 := ⟨⋃ σ ∈ Pneg, (B σ : Set N), h𝒜.biUnion_mem Pneg (fun σ _ ↦ (B σ).2)⟩
  have hA₁_sub : A₁.1 ⊆ E.1 := Set.iUnion₂_subset fun σ _ x hx ↦ hx.1
  have hA₂_sub : A₂.1 ⊆ E.1 := Set.iUnion₂_subset fun σ _ x hx ↦ hx.1
  have hA₁_eq : μ A₁ = ∑ σ ∈ Ppos, μ (B σ) :=
    hadd.apply_biUnion_finset_coe Ppos B
      (hdisj_all.subset (Finset.coe_subset.mpr (Finset.filter_subset _ P)))
  have hA₂_eq : μ A₂ = ∑ σ ∈ Pneg, μ (B σ) :=
    hadd.apply_biUnion_finset_coe Pneg B
      (hdisj_all.subset (Finset.coe_subset.mpr (Finset.filter_subset _ P)))
  have hsum_abs : ∑ σ ∈ P, |μ (B σ)| ≤ |μ A₁| + |μ A₂| := by
    have hunion : P = Ppos ∪ Pneg := by
      ext σ; simp only [Ppos, Pneg, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hσ ↦ (le_or_gt 0 (μ (B σ))).elim (fun h ↦ Or.inl ⟨hσ, h⟩)
        (fun h ↦ Or.inr ⟨hσ, h⟩), by rintro (⟨hσ, _⟩ | ⟨hσ, _⟩) <;> exact hσ⟩
    have hdisj_pn : Disjoint Ppos Pneg := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; linarith
    conv_lhs => rw [hunion, Finset.sum_union hdisj_pn]
    have hp : ∑ σ ∈ Ppos, |μ (B σ)| = μ A₁ := by
      rw [hA₁_eq]
      exact Finset.sum_congr rfl fun σ hσ ↦ abs_of_nonneg (Finset.mem_filter.mp hσ).2
    have hn : ∑ σ ∈ Pneg, |μ (B σ)| = -μ A₂ := by
      rw [hA₂_eq, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun σ hσ ↦ abs_of_neg (Finset.mem_filter.mp hσ).2
    linarith [le_abs_self (μ A₁), neg_le_abs (μ A₂)]
  refine ⟨A₁, A₂, hA₁_sub, hA₂_sub, ?_⟩
  calc |BoundedCharge.toStrongDual h𝒜 μ (restrictSimpleSetFun h𝒜 E u)|
    _ = |∑ σ ∈ P, (∑ S ∈ F, if S ∈ σ then u S else 0) * μ (B σ)| := by rw [heval]
    _ ≤ ∑ σ ∈ P, |(∑ S ∈ F, if S ∈ σ then u S else 0) * μ (B σ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ σ ∈ P, M * |μ (B σ)| := Finset.sum_le_sum hterm
    _ = M * ∑ σ ∈ P, |μ (B σ)| := (Finset.mul_sum _ _ _).symm
    _ ≤ M * (|μ A₁| + |μ A₂|) := mul_le_mul_of_nonneg_left hsum_abs hM

private lemma tendsto_apply_zero_of_subset_antitone_empty {𝒜 : Set (Set N)} (h𝒜 : IsSetAlgebra 𝒜)
    {μ : BoundedCharge 𝒜} (hμ : μ ∈ countablyAdditiveSubmodule h𝒜)
    {E A : ℕ → 𝒜} (hE_anti : Antitone (fun n ↦ (E n : Set N)))
    (hE_inter : (⋂ n : ℕ, (E n : Set N)) = ∅)
    (hAE : ∀ n : ℕ, (A n : Set N) ⊆ (E n : Set N)) :
    Tendsto (fun n ↦ μ (A n)) atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot; push Not at hnot
  obtain ⟨η, hη, hfreq⟩ := hnot
  have hadd := μ.isAdditiveSetFun h𝒜
  have hκ0 : IsKappaContinuous (ℵ₀ : Cardinal.{0}) 𝒜 ⇑μ :=
    (hadd.isKappaContinuous_aleph0_iff_isSigmaAdditiveSetFun.{u, 0}).mpr
      ((mem_countablyAdditiveSubmodule_iff h𝒜 μ).mp hμ)
  have hex_sdiff : ∀ n : ℕ, η ≤ |μ (A n)| →
      ∃ m : ℕ, n < m ∧
        η / 2 ≤ |μ ⟨(A n : Set N) \ (E m : Set N), h𝒜.sdiff_mem (A n).2 (E m).2⟩| := by
    intro n hn
    let G : ℕ → 𝒜 := fun m ↦ ⟨(A n : Set N) ∩ (E m : Set N), h𝒜.inter_mem (A n).2 (E m).2⟩
    have hG_inter : (⋂ m : ℕ, (G m : Set N)) = ∅ := by
      ext x; simp only [G, Set.mem_iInter, Set.mem_inter_iff]
      constructor
      · intro hx
        have hxE : x ∈ ⋂ m : ℕ, (E m : Set N) := Set.mem_iInter.mpr fun m ↦ (hx m).2
        rwa [hE_inter] at hxE
      · exact False.elim
    have ht0 := hκ0.1 ⟨∅, h𝒜.empty_mem⟩ ℕ (by simp) G
      (fun _ _ hle ↦ Set.inter_subset_inter_right _ (hE_anti hle)) hG_inter
    rw [μ.apply_empty h𝒜.empty_mem] at ht0
    have hval : ∀ m : ℕ, μ ⟨(A n : Set N) \ (E m : Set N), h𝒜.sdiff_mem (A n).2 (E m).2⟩ =
        μ (A n) - μ (G m) := by
      intro m
      have hs := hadd.apply_sdiff_eq_sub (A n).2 (G m).2 Set.inter_subset_left
      have heq : (⟨(A n : Set N) \ (G m : Set N), h𝒜.sdiff_mem (A n).2 (G m).2⟩ : 𝒜) =
          ⟨(A n : Set N) \ (E m : Set N), h𝒜.sdiff_mem (A n).2 (E m).2⟩ := by
        ext x; simp [G]
      rwa [heq] at hs
    have ht_sdiff : Tendsto (fun m : ℕ ↦
        μ ⟨(A n : Set N) \ (E m : Set N), h𝒜.sdiff_mem (A n).2 (E m).2⟩)
        atTop (𝓝 (μ (A n))) := by
      simp_rw [hval]
      simpa using (tendsto_const_nhds (x := μ (A n))).sub ht0
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp ht_sdiff (η / 2) (half_pos hη)
    let m := max (n + 1) M
    have hdist := hM m (le_max_right _ _)
    rw [Real.dist_eq, abs_sub_comm] at hdist
    refine ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _), ?_⟩
    have habs := abs_sub_abs_le_abs_sub (μ (A n))
      (μ ⟨(A n : Set N) \ (E m : Set N), h𝒜.sdiff_mem (A n).2 (E m).2⟩)
    linarith
  have hex_freq : ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ η ≤ |μ (A n)| := fun N₀ ↦ by
    obtain ⟨n, hn, hd⟩ := Filter.frequently_atTop.mp hfreq N₀
    rw [Real.dist_eq, sub_zero] at hd
    exact ⟨n, hn, hd⟩
  let step : ℕ → ℕ × ℕ := fun r ↦
    Nat.rec
      (let n₀ := (hex_freq 0).choose
       let m₀ := (hex_sdiff n₀ (hex_freq 0).choose_spec.2).choose
       (n₀, m₀))
      (fun _ prev ↦
        let nr := (hex_freq prev.2).choose
        let mr := (hex_sdiff nr (hex_freq prev.2).choose_spec.2).choose
        (nr, mr)) r
  have hstep_lt : ∀ r, (step r).1 < (step r).2 := by
    intro r; cases r <;> exact (hex_sdiff _ (hex_freq _).choose_spec.2).choose_spec.1
  have hstep_le : ∀ r, (step r).2 ≤ (step (r + 1)).1 :=
    fun r ↦ (hex_freq (step r).2).choose_spec.1
  have hstep_mono : StrictMono (fun r ↦ (step r).1) :=
    strictMono_nat_of_lt_succ fun r ↦ lt_of_lt_of_le (hstep_lt r) (hstep_le r)
  let D : ℕ → 𝒜 := fun r ↦
    ⟨(A (step r).1 : Set N) \ (E (step r).2 : Set N),
      h𝒜.sdiff_mem (A (step r).1).2 (E (step r).2).2⟩
  have hD_big : ∀ r, η / 2 ≤ |μ (D r)| := by
    intro r; cases r <;> exact (hex_sdiff _ (hex_freq _).choose_spec.2).choose_spec.2
  have hD_disj : Pairwise (Disjoint on fun r : ℕ ↦ (D r : Set N)) := by
    intro r₁ r₂ hne
    wlog hlt : r₁ < r₂ generalizing r₁ r₂
    · exact (this hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)).symm
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hx₁.2 ?_
    have hm_le : (step r₁).2 ≤ (step r₂).1 :=
      (hstep_le r₁).trans (hstep_mono.monotone (Nat.succ_le_of_lt hlt))
    exact hE_anti hm_le (hAE (step r₂).1 hx₂.1)
  have hD_inj : Injective D := by
    intro r₁ r₂ hEq
    by_contra hne
    have hdisj : Disjoint (D r₁ : Set N) (D r₂ : Set N) := hD_disj hne
    rw [hEq] at hdisj
    have heq0 : D r₂ = ⟨∅, h𝒜.empty_mem⟩ :=
      Subtype.ext (Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ Set.disjoint_left.mp hdisj hx hx)
    have h0 : |μ (D r₂)| = 0 := by rw [heq0, μ.apply_empty h𝒜.empty_mem, abs_zero]
    linarith [hD_big r₂]
  obtain ⟨R, hR⟩ := exists_nat_gt (μ.variationNorm / (η / 2))
  let G : Finset 𝒜 := (Finset.range R).image D
  have hG_disj : (G : Set 𝒜).Pairwise (Disjoint on Subtype.val) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨r₁, _, rfl⟩ := hx; obtain ⟨r₂, _, rfl⟩ := hy
    exact hD_disj fun h ↦ hxy (congrArg D h)
  have hsum_le := BoundedCharge.sum_abs_le_variationNorm h𝒜 μ G hG_disj
  have hsum_ge : (R : ℝ) * (η / 2) ≤ ∑ S ∈ G, |μ S| := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hD_inj h)]
    calc (R : ℝ) * (η / 2)
      _ = ∑ _r ∈ Finset.range R, (η / 2) := by simp
      _ ≤ ∑ r ∈ Finset.range R, |μ (D r)| := Finset.sum_le_sum fun r _ ↦ hD_big r
  have hgt : μ.variationNorm < (R : ℝ) * (η / 2) := (div_lt_iff₀ (half_pos hη)).mp hR
  linarith

private lemma tendsto_weak_of_monotone_pointwise {𝒜' : Set (Set N)}
    {g : ℕ → SimpleSetFun (generateSetAlgebra 𝒜')} {f : SimpleSetFun (generateSetAlgebra 𝒜')}
    (hg_nn : ∀ n x, 0 ≤ (g n).1 x) (hg_mono : ∀ x, Monotone (fun n ↦ (g n).1 x))
    (hpt : ∀ x : N, Tendsto (fun n ↦ (g n).1 x) atTop (𝓝 (f.1 x))) :
    Tendsto (fun n ↦ toWeakDualPair
        (kappaDualSubmodule (ℵ₀ : Cardinal.{v}) (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
        (g n))
      atTop
      (𝓝 (toWeakDualPair
        (kappaDualSubmodule (ℵ₀ : Cardinal.{v}) (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
        f)) := by
  let 𝒜 := generateSetAlgebra 𝒜'
  let h𝒜 := isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')
  let Y_star := kappaDualSubmodule (ℵ₀ : Cardinal.{v}) h𝒜
  have hdp : IsDualPair Y_star :=
    isDualPair_iff_separatingLeft.mpr (separatingLeft_kappaDualSubmodule (ℵ₀ : Cardinal.{v}) h𝒜)
  rw [tendsto_toWeakDualPair_iff_forall_mem hdp]
  intro y hy
  obtain ⟨μ, hμ, rfl⟩ := (mem_kappaDualSubmodule_iff (ℵ₀ : Cardinal.{v}) h𝒜 y).mp hy
  have hμ_ca : μ ∈ countablyAdditiveSubmodule h𝒜 := by
    rw [mem_countablyAdditiveSubmodule_iff,
      ← (μ.isAdditiveSetFun h𝒜).isKappaContinuous_aleph0_iff_isSigmaAdditiveSetFun.{u, 0},
      ← isKappaContinuous_lift_iff.{u, 0, v}, Cardinal.lift_aleph0]
    exact ((mem_kappaAdditiveSubmodule_iff (ℵ₀ : Cardinal.{v}) h𝒜 μ).mp hμ).2
  have hg_le_f : ∀ n x, (g n).1 x ≤ f.1 x := fun n x ↦
    le_of_tendsto_of_tendsto tendsto_const_nhds (hpt x)
      (Filter.eventually_atTop.mpr ⟨n, fun _ hm ↦ hg_mono x hm⟩)
  let d : ℕ → SimpleSetFun 𝒜 := fun n ↦ f - g n
  have hd_apply : ∀ n x, (d n).1 x = f.1 x - (g n).1 x := fun n x ↦ by
    dsimp only [d]
    rw [Submodule.coe_sub, lp.coeFn_sub, Pi.sub_apply]
  have hd_nn : ∀ n x, 0 ≤ (d n).1 x := fun n x ↦ by
    rw [hd_apply]
    linarith [hg_le_f n x]
  let M : ℝ := ‖f‖ + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg f) zero_lt_one
  have hd_le_M : ∀ n x, |(d n).1 x| ≤ M := by
    intro n x
    rw [abs_of_nonneg (hd_nn n x), hd_apply]
    have hfx : f.1 x ≤ ‖f‖ := (le_abs_self _).trans (SimpleSetFun.abs_apply_le_norm f x)
    linarith [hg_nn n x]
  suffices hzero : Tendsto (fun n ↦ BoundedCharge.toStrongDual h𝒜 μ (d n)) atTop (𝓝 0) by
    have heq : (fun n ↦ (BoundedCharge.toStrongDual h𝒜 μ : Module.Dual ℝ _) (g n)) =
        fun n ↦ BoundedCharge.toStrongDual h𝒜 μ f - BoundedCharge.toStrongDual h𝒜 μ (d n) := by
      ext n
      change BoundedCharge.toStrongDual h𝒜 μ (g n) =
        BoundedCharge.toStrongDual h𝒜 μ f - BoundedCharge.toStrongDual h𝒜 μ (f - g n)
      rw [map_sub]; ring
    rw [heq]
    simpa using (tendsto_const_nhds (x := BoundedCharge.toStrongDual h𝒜 μ f)).sub hzero
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * (‖BoundedCharge.toStrongDual h𝒜 μ‖ + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  let E : ℕ → 𝒜 := fun n ↦ ⟨{x : N | δ ≤ (d n).1 x},
    preimage_mem_setAlgebra_of_simpleSetFun h𝒜 (d n) (Set.Ici δ)⟩
  have hE_anti : Antitone (fun n ↦ (E n : Set N)) := by
    intro n₁ n₂ hle x hx
    simp only [E, Set.mem_ofPred_eq, hd_apply] at hx ⊢
    linarith [hg_mono x hle]
  have hE_inter : (⋂ n : ℕ, (E n : Set N)) = ∅ := by
    ext x; simp only [E, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      not_forall, not_le, hd_apply]
    have ht_d : Tendsto (fun n ↦ f.1 x - (g n).1 x) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := f.1 x)).sub (hpt x)
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp ht_d δ hδ
    refine ⟨n, ?_⟩
    have hd := hn n le_rfl
    have hnn : 0 ≤ f.1 x - (g n).1 x := by linarith [hg_le_f n x]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
    exact hd
  choose u hu using fun n ↦ SimpleSetFun.surjective_ofFinsupp 𝒜 (d n)
  have hex_A : ∀ n : ℕ, ∃ A₁ A₂ : 𝒜, A₁.1 ⊆ (E n).1 ∧ A₂.1 ⊆ (E n).1 ∧
      |BoundedCharge.toStrongDual h𝒜 μ (restrictSimpleSetFun h𝒜 (E n) (u n))| ≤
        M * (|μ A₁| + |μ A₂|) := fun n ↦
    exists_subsets_bound_toStrongDual_restrict h𝒜 μ (E n) (u n) hM_pos.le
      (fun x _ ↦ by rw [hu n]; exact hd_le_M n x)
  choose A₁ A₂ hA₁_sub hA₂_sub hA_bound using hex_A
  have ht₁ := tendsto_apply_zero_of_subset_antitone_empty h𝒜 hμ_ca hE_anti hE_inter hA₁_sub
  have ht₂ := tendsto_apply_zero_of_subset_antitone_empty h𝒜 hμ_ca hE_anti hE_inter hA₂_sub
  have ht_comb : Tendsto (fun n ↦ M * (|μ (A₁ n)| + |μ (A₂ n)|)) atTop (𝓝 0) := by
    simpa using (ht₁.abs.add ht₂.abs).const_mul M
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht_comb (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hsplit : d n = restrictSimpleSetFun h𝒜 (E n) (u n) +
      restrictSimpleSetFun h𝒜 ⟨(E n).1ᶜ, h𝒜.compl_mem (E n).2⟩ (u n) := by
    rw [← hu n]; exact ofFinsupp_eq_add_restrictSimpleSetFun h𝒜 (E n) (u n)
  have hcompl_norm : ‖restrictSimpleSetFun h𝒜 ⟨(E n).1ᶜ, h𝒜.compl_mem (E n).2⟩ (u n)‖ ≤ δ := by
    change ‖(restrictSimpleSetFun h𝒜 ⟨(E n).1ᶜ, h𝒜.compl_mem (E n).2⟩ (u n)).1‖ ≤ δ
    refine lp.norm_le_of_forall_le hδ.le fun x ↦ ?_
    rw [Real.norm_eq_abs, restrictSimpleSetFun_apply, hu n]
    by_cases hxE : x ∈ (E n).1
    · simp [hxE, hδ.le]
    · have hnot : ¬ δ ≤ (d n).1 x := hxE
      rw [Set.indicator_of_mem hxE, abs_of_nonneg (hd_nn n x)]
      linarith
  have hcompl_le : |BoundedCharge.toStrongDual h𝒜 μ
      (restrictSimpleSetFun h𝒜 ⟨(E n).1ᶜ, h𝒜.compl_mem (E n).2⟩ (u n))| < ε / 2 := by
    calc |BoundedCharge.toStrongDual h𝒜 μ
          (restrictSimpleSetFun h𝒜 ⟨(E n).1ᶜ, h𝒜.compl_mem (E n).2⟩ (u n))|
      _ = ‖BoundedCharge.toStrongDual h𝒜 μ
          (restrictSimpleSetFun h𝒜 ⟨(E n).1ᶜ, h𝒜.compl_mem (E n).2⟩ (u n))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖BoundedCharge.toStrongDual h𝒜 μ‖ *
          ‖restrictSimpleSetFun h𝒜 ⟨(E n).1ᶜ, h𝒜.compl_mem (E n).2⟩ (u n)‖ :=
          (BoundedCharge.toStrongDual h𝒜 μ).le_opNorm _
      _ ≤ ‖BoundedCharge.toStrongDual h𝒜 μ‖ * δ :=
          mul_le_mul_of_nonneg_left hcompl_norm (norm_nonneg _)
      _ < (‖BoundedCharge.toStrongDual h𝒜 μ‖ + 1) * δ :=
          mul_lt_mul_of_pos_right (lt_add_one _) hδ
      _ = ε / 2 := by
          dsimp only [δ]
          have hpos : 0 < ‖BoundedCharge.toStrongDual h𝒜 μ‖ + 1 := by positivity
          field_simp [hpos.ne']
  have hrest_lt : M * (|μ (A₁ n)| + |μ (A₂ n)|) < ε / 2 := by
    have hd_n := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd_n
    exact hd_n
  rw [hsplit, map_add]
  linarith [abs_add_le
    (BoundedCharge.toStrongDual h𝒜 μ (restrictSimpleSetFun h𝒜 (E n) (u n)))
    (BoundedCharge.toStrongDual h𝒜 μ
      (restrictSimpleSetFun h𝒜 ⟨(E n).1ᶜ, h𝒜.compl_mem (E n).2⟩ (u n))),
    hA_bound n]

private lemma coe_coalitionalLinearMap_finset_sum {𝒜' : Set (Set N)} (w : 𝒜' → ℝ)
    (G : Finset 𝒜') (x : N) :
    (coalitionalLinearMap 𝒜' (∑ S ∈ G, Finsupp.single S (w S))).1 x =
      ∑ S ∈ G, w S * S.1.indicator (fun _ ↦ (1 : ℝ)) x := by
  rw [map_sum, simpleSetFun_coe_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [coalitionalLinearMap_single, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    SimpleSetFun.indicator_apply, coe_toFieldHull]

/-- Pointwise-versus-weak convergence equivalence on an arbitrary coalition family `𝒜'`: for any
non-negative weight `w : 𝒜' → ℝ` and any monotone sequence of finite subsets `F : ℕ → Finset 𝒜'`,
the partial coalitional sums $\sum_{S \in F_n} w_S \chi_S$ converge pointwise on `N` to `1` if and
only if their images in $\Lambda(\mathcal{A})$ converge weakly to `grandIndicator 𝒜'` with respect
to $\mathrm{ca}(\mathcal{A})$. -/
theorem tendsto_coalitionalLinearMap_finset_iff_forall_tendsto {𝒜' : Set (Set N)} {w : 𝒜' → ℝ}
    (hw : ∀ S : 𝒜', 0 ≤ w S) {F : ℕ → Finset 𝒜'} (hF : Monotone F) :
    (∀ x : N, Tendsto (fun n ↦ ∑ S ∈ F n, w S * S.1.indicator (fun _ ↦ (1 : ℝ)) x)
      atTop (𝓝 1)) ↔
      Tendsto (fun n ↦ toWeakDualPair
          (kappaDualSubmodule (ℵ₀ : Cardinal.{v})
            (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
          (coalitionalLinearMap 𝒜' (∑ S ∈ F n, Finsupp.single S (w S))))
        atTop
        (𝓝 (toWeakDualPair
          (kappaDualSubmodule (ℵ₀ : Cardinal.{v})
            (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
          (grandIndicator 𝒜'))) := by
  constructor
  · intro hpt
    refine tendsto_weak_of_monotone_pointwise ?_ ?_ ?_
    · intro n x
      rw [coe_coalitionalLinearMap_finset_sum]
      exact Finset.sum_nonneg fun S _ ↦
        mul_nonneg (hw S) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    · intro x n₁ n₂ hle
      dsimp only
      rw [coe_coalitionalLinearMap_finset_sum, coe_coalitionalLinearMap_finset_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (hF hle) fun S _ _ ↦
        mul_nonneg (hw S) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    · intro x
      have hfn : (fun n ↦ (coalitionalLinearMap 𝒜' (∑ S ∈ F n, Finsupp.single S (w S))).1 x) =
          fun n ↦ ∑ S ∈ F n, w S * S.1.indicator (fun _ ↦ (1 : ℝ)) x :=
        funext fun n ↦ coe_coalitionalLinearMap_finset_sum w (F n) x
      rw [hfn, coe_grandIndicator_apply]
      exact hpt x
  · intro hweak x
    let h𝒜 := isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')
    let Y_star := kappaDualSubmodule (ℵ₀ : Cardinal.{v}) h𝒜
    have hdp : IsDualPair Y_star :=
      isDualPair_iff_separatingLeft.mpr (separatingLeft_kappaDualSubmodule (ℵ₀ : Cardinal.{v}) h𝒜)
    have hy_mem : (BoundedCharge.toStrongDual h𝒜
        (BoundedCharge.dirac (generateSetAlgebra 𝒜') x) : Module.Dual ℝ _) ∈ Y_star :=
      (mem_kappaDualSubmodule_iff (ℵ₀ : Cardinal.{v}) h𝒜 _).mpr
        ⟨BoundedCharge.dirac (generateSetAlgebra 𝒜') x,
          BoundedCharge.dirac_mem_kappaAdditiveSubmodule (ℵ₀ : Cardinal.{v}) h𝒜 x, rfl⟩
    have hlim := (tendsto_toWeakDualPair_iff_forall_mem hdp).mp hweak _ hy_mem
    simpa only [ContinuousLinearMap.coe_coe, BoundedCharge.toStrongDual_dirac,
      coe_coalitionalLinearMap_finset_sum, coe_grandIndicator_apply] using hlim

private lemma exists_finset_exhaustion_of_countable {α : Type*} {s : Set α} (hs : s.Countable) :
    ∃ F : ℕ → Finset α, Monotone F ∧ s ⊆ ⋃ n : ℕ, (F n : Set α) := by
  classical
  by_cases hne : s.Nonempty
  · obtain ⟨e, he⟩ := hs.exists_eq_range hne
    refine ⟨fun n ↦ (Finset.range n).image e,
      fun _ _ hle ↦ Finset.image_subset_image (Finset.range_mono hle), ?_⟩
    rw [he]
    rintro _ ⟨k, rfl⟩
    exact Set.mem_iUnion.mpr ⟨k + 1, Finset.mem_coe.mpr
      (Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.lt_succ_self k)))⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨fun _ ↦ ∅, monotone_const, by simp [hne]⟩

private lemma tendsto_exhaustion_of_hasSum {α : Type*} {g : α → ℝ} {l : ℝ} (hg : HasSum g l)
    {F : ℕ → Finset α} (hF_mono : Monotone F)
    (hF_supp : Function.support g ⊆ ⋃ n : ℕ, (F n : Set α)) :
    Tendsto (fun n ↦ ∑ s ∈ F n, g s) atTop (𝓝 l) := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter] at hg
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨G₀, hG₀⟩ := Metric.tendsto_atTop.mp hg ε hε
  let G₁ := G₀.filter (fun s ↦ g s ≠ 0)
  have hcov : ∀ s ∈ G₁, ∃ n : ℕ, s ∈ F n := fun s hs ↦ by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hF_supp (Finset.mem_filter.mp hs).2)
    exact ⟨n, Finset.mem_coe.mp hn⟩
  choose idx hidx using hcov
  let N₀ := G₁.attach.sup (fun s ↦ idx s.1 s.2)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hG₁_sub : G₁ ⊆ F n := fun s hs ↦
    hF_mono ((Finset.le_sup (f := fun t : {x // x ∈ G₁} ↦ idx t.1 t.2)
      (Finset.mem_attach G₁ ⟨s, hs⟩)).trans hn) (hidx s hs)
  have heq : ∑ s ∈ F n, g s = ∑ s ∈ F n ∪ G₀, g s := by
    refine Finset.sum_subset Finset.subset_union_left fun s hs hnot ↦ ?_
    rcases Finset.mem_union.mp hs with hFn | hG₀s
    · exact (hnot hFn).elim
    · by_contra hne
      exact hnot (hG₁_sub (Finset.mem_filter.mpr ⟨hG₀s, hne⟩))
  rw [heq]
  exact hG₀ (F n ∪ G₀) Finset.subset_union_right

private lemma hasSum_of_nonneg_tendsto_exhaustion {α : Type*} {g : α → ℝ} (hg_nn : ∀ s, 0 ≤ g s)
    {F : ℕ → Finset α} (hF_mono : Monotone F)
    (hF_supp : Function.support g ⊆ ⋃ n : ℕ, (F n : Set α))
    {l : ℝ} (hlim : Tendsto (fun n ↦ ∑ s ∈ F n, g s) atTop (𝓝 l)) :
    HasSum g l := by
  classical
  have hFn_le : ∀ n : ℕ, ∑ s ∈ F n, g s ≤ l := fun n ↦
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (Filter.eventually_atTop.mpr ⟨n, fun _ hm ↦
        Finset.sum_le_sum_of_subset_of_nonneg (hF_mono hm) fun _ _ _ ↦ hg_nn _⟩)
  have hsum : Summable g := by
    refine summable_of_sum_le (c := l) hg_nn fun u ↦ ?_
    let u₁ := u.filter (fun s ↦ g s ≠ 0)
    have hcov : ∀ s ∈ u₁, ∃ n : ℕ, s ∈ F n := fun s hs ↦ by
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hF_supp (Finset.mem_filter.mp hs).2)
      exact ⟨n, Finset.mem_coe.mp hn⟩
    choose idx hidx using hcov
    let N₀ := u₁.attach.sup (fun s ↦ idx s.1 s.2)
    have hu₁_sub : u₁ ⊆ F N₀ := fun s hs ↦
      hF_mono (Finset.le_sup (f := fun t : {x // x ∈ u₁} ↦ idx t.1 t.2)
        (Finset.mem_attach u₁ ⟨s, hs⟩)) (hidx s hs)
    have heq : ∑ s ∈ u, g s = ∑ s ∈ u₁, g s := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hs : g s ≠ 0 <;> simp_all
    rw [heq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hu₁_sub fun _ _ _ ↦ hg_nn _).trans (hFn_le N₀)
  have hlim' := tendsto_exhaustion_of_hasSum hsum.hasSum hF_mono hF_supp
  rw [tendsto_nhds_unique hlim hlim']
  exact hsum.hasSum

/-- For any non-negative weight `w : 𝒜' → ℝ` and any monotone finite exhaustion `F : ℕ → Finset 𝒜'`
covering `Function.support w`, pointwise unordered convergence $\sum_{S \in \mathcal{A}'} w_S
\chi_S(x) = 1$ holds for every `x : N` if and only if the finite truncations
`coalitionalLinearMap 𝒜' (∑ S ∈ F n, Finsupp.single S (w S))` converge weakly to
`grandIndicator 𝒜'` with respect to $\mathrm{ca}(\mathcal{A})$. -/
theorem hasSum_indicator_iff_tendsto_coalitionalLinearMap {𝒜' : Set (Set N)} {w : 𝒜' → ℝ}
    (hw : ∀ S : 𝒜', 0 ≤ w S) {F : ℕ → Finset 𝒜'} (hF_mono : Monotone F)
    (hF_supp : Function.support w ⊆ ⋃ n : ℕ, (F n : Set 𝒜')) :
    (∀ x : N, HasSum (fun S : 𝒜' ↦ w S * S.1.indicator (fun _ ↦ (1 : ℝ)) x) 1) ↔
      Tendsto (fun n ↦ toWeakDualPair
          (kappaDualSubmodule (ℵ₀ : Cardinal.{v})
            (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
          (coalitionalLinearMap 𝒜' (∑ S ∈ F n, Finsupp.single S (w S))))
        atTop
        (𝓝 (toWeakDualPair
          (kappaDualSubmodule (ℵ₀ : Cardinal.{v})
            (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
          (grandIndicator 𝒜'))) := by
  rw [← tendsto_coalitionalLinearMap_finset_iff_forall_tendsto hw hF_mono]
  refine forall_congr' fun x ↦ ?_
  have hsupp_x : Function.support (fun S : 𝒜' ↦ w S * S.1.indicator (fun _ ↦ (1 : ℝ)) x) ⊆
      ⋃ n : ℕ, (F n : Set 𝒜') :=
    (Function.support_mul_subset_left _ _).trans hF_supp
  exact ⟨fun hx ↦ tendsto_exhaustion_of_hasSum hx hF_mono hsupp_x,
    fun hx ↦ hasSum_of_nonneg_tendsto_exhaustion
      (fun S ↦ mul_nonneg (hw S) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x))
      hF_mono hsupp_x hx⟩

/-- `HasCoalitionalSum 𝒜' w f` means that the coalitional indicator series
$\sum_{S \in \mathcal{A}'} w_S \chi_S$ converges pointwise on `N` to the simple function
`f ∈ SimpleSetFun (generateSetAlgebra 𝒜')`. -/
def HasCoalitionalSum (𝒜' : Set (Set N)) (w : 𝒜' → ℝ)
    (f : SimpleSetFun (generateSetAlgebra 𝒜')) : Prop :=
  ∀ x : N, HasSum (fun S : 𝒜' ↦ w S * S.1.indicator (fun _ ↦ (1 : ℝ)) x) (f.1 x)

/-- Definitional unfolding of `HasCoalitionalSum`. -/
lemma hasCoalitionalSum_def (𝒜' : Set (Set N)) (w : 𝒜' → ℝ)
    (f : SimpleSetFun (generateSetAlgebra 𝒜')) :
    HasCoalitionalSum 𝒜' w f =
      (∀ x : N, HasSum (fun S : 𝒜' ↦ w S * S.1.indicator (fun _ ↦ (1 : ℝ)) x) (f.1 x)) := by rfl

/-- Pointwise characterization of `HasCoalitionalSum`. -/
@[simp, grind =]
theorem hasCoalitionalSum_iff {𝒜' : Set (Set N)} {w : 𝒜' → ℝ}
    {f : SimpleSetFun (generateSetAlgebra 𝒜')} :
    HasCoalitionalSum 𝒜' w f ↔
      ∀ x : N, HasSum (fun S : 𝒜' ↦ w S * S.1.indicator (fun _ ↦ (1 : ℝ)) x) (f.1 x) := by rfl

namespace TUGame

variable {𝒜' : Set (Set N)}

/-- Countably supported $\sigma$-extension of Schmeidler balancedness: for every countably
supported non-negative weight system `w : 𝒜' → ℝ` balancing each player (`∀ x : N,
HasSum (fun S ↦ w S * χ_S(x)) 1`), the extended-real series `sigmaExtendedSum (fun S ↦ w S * v S)`
is at most `v(N)`. -/
def IsSigmaSchmeidlerBalanced (v : TUGame 𝒜') : Prop :=
  ∀ w : 𝒜' → ℝ, IsCountablySupportedNonneg w →
    (∀ x : N, HasSum (fun S : 𝒜' ↦ w S * S.1.indicator (fun _ ↦ (1 : ℝ)) x) 1) →
    sigmaExtendedSum (fun S : 𝒜' ↦ w S * v S) ≤ (v.grandValue : EReal)

/-- Definitional unfolding of `TUGame.IsSigmaSchmeidlerBalanced`. -/
lemma isSigmaSchmeidlerBalanced_def (v : TUGame 𝒜') :
    v.IsSigmaSchmeidlerBalanced =
      (∀ w : 𝒜' → ℝ, IsCountablySupportedNonneg w →
        (∀ x : N, HasSum (fun S : 𝒜' ↦ w S * S.1.indicator (fun _ ↦ (1 : ℝ)) x) 1) →
        sigmaExtendedSum (fun S : 𝒜' ↦ w S * v S) ≤ (v.grandValue : EReal)) := by rfl

/-- Quantifier characterization of `TUGame.IsSigmaSchmeidlerBalanced`. -/
@[simp, grind =]
theorem isSigmaSchmeidlerBalanced_iff (v : TUGame 𝒜') :
    v.IsSigmaSchmeidlerBalanced ↔
      ∀ w : 𝒜' → ℝ, IsCountablySupportedNonneg w →
        (∀ x : N, HasSum (fun S : 𝒜' ↦ w S * S.1.indicator (fun _ ↦ (1 : ℝ)) x) 1) →
        sigmaExtendedSum (fun S : 𝒜' ↦ w S * v S) ≤ (v.grandValue : EReal) := by rfl

/-- Extended-real supremum
$\sup \{\sum_{S \in \mathcal{A}'} \lambda_S v(S) : \sum_{S \in \mathcal{A}'} \lambda_S \chi_S =
\chi_N,\ \lambda \in \mathbb{R}_+^{[\mathcal{A}']}\}$ governing `IsSigmaSchmeidlerBalanced`. -/
noncomputable def sigmaSchmeidlerValue (v : TUGame 𝒜') : EReal :=
  sSup ((fun w : 𝒜' → ℝ ↦ sigmaExtendedSum (fun S : 𝒜' ↦ w S * v S)) ''
    {w | IsCountablySupportedNonneg w ∧
      ∀ x : N, HasSum (fun S : 𝒜' ↦ w S * S.1.indicator (fun _ ↦ (1 : ℝ)) x) 1})

/-- Definitional unfolding of `TUGame.sigmaSchmeidlerValue`. -/
lemma sigmaSchmeidlerValue_def (v : TUGame 𝒜') :
    v.sigmaSchmeidlerValue =
      sSup ((fun w : 𝒜' → ℝ ↦ sigmaExtendedSum (fun S : 𝒜' ↦ w S * v S)) ''
        {w | IsCountablySupportedNonneg w ∧
          ∀ x : N, HasSum (fun S : 𝒜' ↦ w S * S.1.indicator (fun _ ↦ (1 : ℝ)) x) 1}) := by rfl

/-- `v.sigmaSchmeidlerValue ≤ v(N)` if and only if `v.IsSigmaSchmeidlerBalanced`. -/
theorem sigmaSchmeidlerValue_le_iff_isSigmaSchmeidlerBalanced (v : TUGame 𝒜') :
    v.sigmaSchmeidlerValue ≤ (v.grandValue : EReal) ↔ v.IsSigmaSchmeidlerBalanced := by
  rw [sigmaSchmeidlerValue_def, isSigmaSchmeidlerBalanced_iff, sSup_le_iff]
  exact ⟨fun h w hw hbal ↦ h _ ⟨w, ⟨hw, hbal⟩, rfl⟩,
    by rintro h _ ⟨w, ⟨hw, hbal⟩, rfl⟩; exact h w hw hbal⟩

/-- Every countably supported non-negative weight `w` with coalitional sum
`f ∈ SimpleSetFun (generateSetAlgebra 𝒜')` and summable worth series `fun S ↦ w S * v S` can be
approximated sequentially by finitely supported non-negative weights `seq : ℕ → (𝒜' →₀ ℝ)` whose
coalitional images converge weakly to `f` (with respect to $\mathrm{ca}(\mathcal{A})$) and whose
objectives converge to `∑' S, w S * v S`. -/
theorem exists_finsupp_seq_tendsto_of_isCountablySupportedNonneg (v : TUGame 𝒜') {w : 𝒜' → ℝ}
    (hw : IsCountablySupportedNonneg w) {f : SimpleSetFun (generateSetAlgebra 𝒜')}
    (hf : HasCoalitionalSum 𝒜' w f) (hsum : Summable (fun S : 𝒜' ↦ w S * v S)) :
    ∃ seq : ℕ → (𝒜' →₀ ℝ), (∀ n, 0 ≤ seq n) ∧
      Tendsto (fun n ↦ toWeakDualPair
          (kappaDualSubmodule (ℵ₀ : Cardinal.{v})
            (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
          (coalitionalLinearMap 𝒜' (seq n)))
        atTop
        (𝓝 (toWeakDualPair
          (kappaDualSubmodule (ℵ₀ : Cardinal.{v})
            (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
          f)) ∧
      Tendsto (fun n ↦ v.objectiveLinearMap (seq n)) atTop (𝓝 (∑' S : 𝒜', w S * v S)) := by
  classical
  obtain ⟨F, hF_mono, hF_supp⟩ := exists_finset_exhaustion_of_countable hw.1
  let seq : ℕ → (𝒜' →₀ ℝ) := fun n ↦ ∑ S ∈ F n, Finsupp.single S (w S)
  refine ⟨seq, fun n S ↦ ?_, ?_, ?_⟩
  · dsimp only [seq]
    rw [finsupp_sum_apply]
    exact Finset.sum_nonneg fun T _ ↦ Finsupp.single_nonneg.mpr (hw.2 T) _
  · refine tendsto_weak_of_monotone_pointwise ?_ ?_ ?_
    · intro n x
      dsimp only [seq]
      rw [coe_coalitionalLinearMap_finset_sum]
      exact Finset.sum_nonneg fun S _ ↦
        mul_nonneg (hw.2 S) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    · intro x n₁ n₂ hle
      dsimp only [seq]
      rw [coe_coalitionalLinearMap_finset_sum, coe_coalitionalLinearMap_finset_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (hF_mono hle) fun S _ _ ↦
        mul_nonneg (hw.2 S) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    · intro x
      have hfn : (fun n ↦ (coalitionalLinearMap 𝒜' (seq n)).1 x) =
          fun n ↦ ∑ S ∈ F n, w S * S.1.indicator (fun _ ↦ (1 : ℝ)) x :=
        funext fun n ↦ coe_coalitionalLinearMap_finset_sum w (F n) x
      rw [hfn]
      exact tendsto_exhaustion_of_hasSum (hf x) hF_mono
        ((Function.support_mul_subset_left _ _).trans hF_supp)
  · have hobj : ∀ n, v.objectiveLinearMap (seq n) = ∑ S ∈ F n, w S * v S := by
      intro n
      dsimp only [seq]
      rw [map_sum]
      exact Finset.sum_congr rfl fun S _ ↦ v.objectiveLinearMap_single S (w S)
    simp_rw [hobj]
    exact tendsto_exhaustion_of_hasSum hsum.hasSum hF_mono
      ((Function.support_mul_subset_left _ _).trans hF_supp)

/-- Net coverage of Schmeidler $\aleph_0$-balancedness: `v.IsSchmeidlerKappaBalanced ℵ₀` holds if
and only if `z ≤ v.grandValue` for every right-directed net `(w_i)_{i ∈ I}` of countably supported
non-negative weights with coalitional sums `f_i ∈ SimpleSetFun (generateSetAlgebra 𝒜')` and
summable worth series `fun S ↦ w_i S * v S` satisfying $f_i \xrightarrow{w} \chi_N$ (with respect
to $\mathrm{ca}(\mathcal{A})$) and $\sum'_{S \in \mathcal{A}'} w_i(S) v(S) \to z$. -/
theorem isSchmeidlerKappaBalanced_aleph0_iff_forall_countablySupported_net (v : TUGame 𝒜') :
    v.IsSchmeidlerKappaBalanced (ℵ₀ : Cardinal.{v}) ↔
      ∀ (I : Type u) [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
        (w : I → (𝒜' → ℝ)) (f : I → SimpleSetFun (generateSetAlgebra 𝒜')) (z : ℝ),
        (∀ i, IsCountablySupportedNonneg (w i)) →
        (∀ i, HasCoalitionalSum 𝒜' (w i) (f i)) →
        (∀ i, Summable (fun S : 𝒜' ↦ w i S * v S)) →
        Tendsto (fun i ↦ toWeakDualPair
            (kappaDualSubmodule (ℵ₀ : Cardinal.{v})
              (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
            (f i))
          atTop
          (𝓝 (toWeakDualPair
            (kappaDualSubmodule (ℵ₀ : Cardinal.{v})
              (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
            (grandIndicator 𝒜'))) →
        Tendsto (fun i ↦ ∑' S : 𝒜', w i S * v S) atTop (𝓝 z) →
        z ≤ v.grandValue := by
  let Y_star := kappaDualSubmodule (ℵ₀ : Cardinal.{v})
    (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜'))
  constructor
  · intro hbal I _ _ _ w f z hw hf hsum hA hc
    have hi_cl : ∀ i : I, (toWeakDualPair Y_star (f i), ∑' S : 𝒜', w i S * v S) ∈
        closure (v.posGameCone (ℵ₀ : Cardinal.{v})) := by
      intro i
      obtain ⟨seq, hnn, hseqA, hseqc⟩ :=
        v.exists_finsupp_seq_tendsto_of_isCountablySupportedNonneg (hw i) (hf i) (hsum i)
      exact mem_closure_of_tendsto (hseqA.prodMk_nhds hseqc)
        (Filter.Eventually.of_forall fun n ↦
          (v.mem_posGameCone_iff _).mpr ⟨seq n, hnn n, rfl⟩)
    have hz_cl : (toWeakDualPair Y_star (grandIndicator 𝒜'), z) ∈
        closure (v.posGameCone (ℵ₀ : Cardinal.{v})) :=
      isClosed_closure.mem_of_tendsto (hA.prodMk_nhds hc) (Filter.Eventually.of_forall hi_cl)
    exact (v.isSchmeidlerKappaBalanced_iff _).mp hbal z hz_cl
  · intro hnet
    rw [TUGame.isSchmeidlerKappaBalanced_iff]
    intro z hz
    rw [← v.mem_schmeidlerKappaNetFiber_iff, TUGame.schmeidlerKappaNetFiber_def] at hz
    rcases hz with ⟨I, instPre, instDir, instNe, lam, hnn, hA, hc⟩
    refine @hnet I instPre instDir instNe (fun i ↦ ⇑(lam i))
      (fun i ↦ coalitionalLinearMap 𝒜' (lam i)) z ?_ ?_ ?_ hA ?_
    · intro i
      refine ⟨(lam i).support.finite_toSet.countable.mono fun S hS ↦
        (lam i).mem_support_iff.mpr hS, hnn i⟩
    · intro i x
      rw [coe_coalitionalLinearMap_apply, Finsupp.sum]
      exact hasSum_sum_of_ne_finset_zero fun S hS ↦ by
        rw [(lam i).notMem_support_iff.mp hS, zero_mul]
    · intro i
      exact ⟨v.objectiveLinearMap (lam i), by
        rw [v.objectiveLinearMap_apply, Finsupp.sum]
        exact hasSum_sum_of_ne_finset_zero fun S hS ↦ by
          rw [(lam i).notMem_support_iff.mp hS, zero_mul]⟩
    · have heq : (fun i : I ↦ ∑' S : 𝒜', lam i S * v S) =
          fun i : I ↦ v.objectiveLinearMap (lam i) := by
        ext i
        rw [v.objectiveLinearMap_apply, Finsupp.sum]
        exact (hasSum_sum_of_ne_finset_zero fun S hS ↦ by
          rw [(lam i).notMem_support_iff.mp hS, zero_mul]).tsum_eq
      rwa [heq]

/-- Every Schmeidler $\aleph_0$-balanced TU game is $\sigma$-Schmeidler balanced. -/
theorem IsSchmeidlerKappaBalanced.isSigmaSchmeidlerBalanced {v : TUGame 𝒜'}
    (hv : v.IsSchmeidlerKappaBalanced (ℵ₀ : Cardinal.{v})) :
    v.IsSigmaSchmeidlerBalanced := by
  classical
  rw [isSigmaSchmeidlerBalanced_iff]
  intro w hw hbal
  let a : 𝒜' → ℝ := fun S ↦ w S * v S
  let Y_star := kappaDualSubmodule (ℵ₀ : Cardinal.{v})
    (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜'))
  by_cases hp : Summable (fun S : 𝒜' ↦ max (a S) 0)
  · by_cases ha : Summable a
    · rw [sigmaExtendedSum_of_summable ha, EReal.coe_le_coe_iff]
      obtain ⟨seq, hnn, hseqA, hseqc⟩ :=
        v.exists_finsupp_seq_tendsto_of_isCountablySupportedNonneg hw
          (f := grandIndicator 𝒜') (fun x ↦ by simpa [coe_grandIndicator_apply] using hbal x) ha
      have hcl : (toWeakDualPair Y_star (grandIndicator 𝒜'), ∑' S : 𝒜', a S) ∈
          closure (v.posGameCone (ℵ₀ : Cardinal.{v})) :=
        mem_closure_of_tendsto (hseqA.prodMk_nhds hseqc)
          (Filter.Eventually.of_forall fun n ↦ (v.mem_posGameCone_iff _).mpr ⟨seq n, hnn n, rfl⟩)
      exact (v.isSchmeidlerKappaBalanced_iff _).mp hv _ hcl
    · rw [sigmaExtendedSum_of_summable_posPart_of_not_summable hp ha]
      exact bot_le
  · exfalso
    have hs_ne : (Function.support w).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      refine hp ⟨0, ?_⟩
      convert hasSum_zero with S
      have hw0 : w S = 0 := by
        by_contra hne
        have hmem : S ∈ (∅ : Set 𝒜') := hemp ▸ hne
        exact hmem
      simp [a, hw0]
    obtain ⟨e, he⟩ := hw.1.exists_eq_range hs_ne
    have hunbdd : ∀ C : ℝ, ∃ L : ℕ, C ≤ ∑ S ∈ (Finset.range L).image e, max (a S) 0 := by
      intro C
      by_contra! hall
      refine hp (summable_of_sum_le (c := C) (fun _ ↦ le_max_right _ _) fun u ↦ ?_)
      let u₁ := u.filter (fun S ↦ max (a S) 0 ≠ 0)
      have hcov : ∀ S ∈ u₁, ∃ k : ℕ, e k = S := fun S hS ↦ by
        have hwS : w S ≠ 0 := fun h0 ↦ (Finset.mem_filter.mp hS).2 (by simp [a, h0])
        have hmem : S ∈ Set.range e := he ▸ hwS
        exact hmem
      choose idx hidx using hcov
      let L := u₁.attach.sup (fun S ↦ idx S.1 S.2 + 1)
      have hu₁_sub : u₁ ⊆ (Finset.range L).image e := fun S hS ↦ by
        refine Finset.mem_image.mpr ⟨idx S hS, Finset.mem_range.mpr ?_, hidx S hS⟩
        exact Finset.le_sup (f := fun T : {x // x ∈ u₁} ↦ idx T.1 T.2 + 1)
          (Finset.mem_attach u₁ ⟨S, hS⟩)
      have heq : ∑ S ∈ u, max (a S) 0 = ∑ S ∈ u₁, max (a S) 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        by_cases hS : max (a S) 0 ≠ 0 <;> simp_all
      rw [heq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hu₁_sub fun _ _ _ ↦ le_max_right _ _).trans
        (hall L).le
    have hex_next : ∀ (G : Finset 𝒜') (n : ℕ),
        ∃ G' : Finset 𝒜', insert (e n) G ⊆ G' ∧ v.grandValue + 1 ≤ ∑ S ∈ G', a S := by
      intro G n
      let H := insert (e n) G
      obtain ⟨L, hL⟩ := hunbdd (v.grandValue + 1 - (∑ S ∈ H, a S) + ∑ S ∈ H, max (a S) 0)
      let P := ((Finset.range L).image e \ H).filter (fun S ↦ 0 ≤ a S)
      have hdisj : Disjoint H P :=
        Finset.disjoint_left.mpr fun _ hH hP ↦
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP).1).2 hH
      have hP_sum : ∑ S ∈ P, a S = ∑ S ∈ (Finset.range L).image e \ H, max (a S) 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        by_cases hS : 0 ≤ a S
        · simp [hS]
        · push Not at hS; simp [not_le.mpr hS, max_eq_right hS.le]
      have hsdiff_ge : ∑ S ∈ (Finset.range L).image e, max (a S) 0 ≤
          (∑ S ∈ (Finset.range L).image e \ H, max (a S) 0) + ∑ S ∈ H, max (a S) 0 := by
        rw [← Finset.sum_union Finset.disjoint_sdiff.symm]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun _ _ _ ↦ le_max_right _ _
        by_cases hxH : x ∈ H
        · exact Finset.mem_union_right _ hxH
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxH⟩)
      refine ⟨H ∪ P, Finset.subset_union_left, ?_⟩
      rw [Finset.sum_union hdisj, hP_sum]
      linarith
    let F : ℕ → Finset 𝒜' := fun n ↦
      Nat.rec ∅ (fun m prev ↦ (hex_next prev m).choose) n
    have hF_step : ∀ m, insert (e m) (F m) ⊆ F (m + 1) ∧
        v.grandValue + 1 ≤ ∑ S ∈ F (m + 1), a S :=
      fun m ↦ (hex_next (F m) m).choose_spec
    have hF_mono : Monotone F :=
      monotone_nat_of_le_succ fun m ↦ (Finset.subset_insert _ _).trans (hF_step m).1
    have hF_supp : Function.support w ⊆ ⋃ n : ℕ, SetLike.coe (F n) := by
      rw [he]
      rintro _ ⟨m, rfl⟩
      exact Set.mem_iUnion.mpr ⟨m + 1, Finset.mem_coe.mpr
        ((hF_step m).1 (Finset.mem_insert_self _ _))⟩
    have hweak := (hasSum_indicator_iff_tendsto_coalitionalLinearMap.{u, v} hw.2 hF_mono
      hF_supp).mp hbal
    let wn : ℕ → (𝒜' →₀ ℝ) := fun m ↦ ∑ S ∈ F (m + 1), Finsupp.single S (w S)
    have hwn_nn : ∀ m, 0 ≤ wn m := fun m S ↦ by
      dsimp only [wn]
      rw [finsupp_sum_apply]
      exact Finset.sum_nonneg fun T _ ↦ Finsupp.single_nonneg.mpr (hw.2 T) _
    have hc_ge : ∀ m, v.grandValue + 1 ≤ v.objectiveLinearMap (wn m) := by
      intro m
      dsimp only [wn]
      rw [map_sum]
      have heq : ∑ S ∈ F (m + 1), v.objectiveLinearMap (Finsupp.single S (w S)) =
          ∑ S ∈ F (m + 1), a S :=
        Finset.sum_congr rfl fun S _ ↦ v.objectiveLinearMap_single S (w S)
      rw [heq]
      exact (hF_step m).2
    let t : ℕ → ℝ := fun m ↦ (v.objectiveLinearMap (wn m) - v.grandValue)⁻¹
    have ht_pos : ∀ m, 0 < t m := fun m ↦ inv_pos.mpr (by linarith [hc_ge m])
    have ht_le_one : ∀ m, t m ≤ 1 := fun m ↦ inv_le_one_of_one_le₀ (by linarith [hc_ge m])
    let u : ℕ → (𝒜' →₀ ℝ) := fun m ↦
      (1 - t m) • Finsupp.single v.grandCoalition 1 + t m • wn m
    have hu_nn : ∀ m, 0 ≤ u m := fun m ↦
      add_nonneg (smul_nonneg (by linarith [ht_le_one m]) (Finsupp.single_nonneg.mpr zero_le_one))
        (smul_nonneg (ht_pos m).le (hwn_nn m))
    have hu_obj : ∀ m, v.objectiveLinearMap (u m) = v.grandValue + 1 := by
      intro m
      dsimp only [u, t]
      rw [map_add, map_smul, map_smul, v.objectiveLinearMap_single, one_mul, ← v.grandValue_def,
        smul_eq_mul, smul_eq_mul]
      have hne : v.objectiveLinearMap (wn m) - v.grandValue ≠ 0 := by linarith [hc_ge m]
      field_simp [hne]
      ring
    have hu_weak : Tendsto (fun m ↦ toWeakDualPair Y_star (coalitionalLinearMap 𝒜' (u m)))
        atTop (𝓝 (toWeakDualPair Y_star (grandIndicator 𝒜'))) := by
      have hdp : IsDualPair Y_star :=
        isDualPair_iff_separatingLeft.mpr
          (separatingLeft_kappaDualSubmodule (ℵ₀ : Cardinal.{v}) isSetAlgebra_generateSetAlgebra)
      rw [tendsto_toWeakDualPair_iff_forall_mem hdp]
      intro y hy
      have hy_wn : Tendsto (fun m ↦ y (coalitionalLinearMap 𝒜' (wn m)))
          atTop (𝓝 (y (grandIndicator 𝒜'))) :=
        ((tendsto_toWeakDualPair_iff_forall_mem hdp).mp hweak y hy).comp
          (tendsto_add_atTop_nat 1)
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hy_wn ε hε
      refine ⟨M, fun m hm ↦ ?_⟩
      have hexp : y (coalitionalLinearMap 𝒜' (u m)) - y (grandIndicator 𝒜') =
          t m * (y (coalitionalLinearMap 𝒜' (wn m)) - y (grandIndicator 𝒜')) := by
        dsimp only [u]
        rw [map_add, map_smul, map_smul, v.coalitionalLinearMap_single_grandCoalition,
          map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        ring
      rw [Real.dist_eq, hexp, abs_mul, abs_of_pos (ht_pos m)]
      calc t m * |y (coalitionalLinearMap 𝒜' (wn m)) - y (grandIndicator 𝒜')|
        _ ≤ 1 * |y (coalitionalLinearMap 𝒜' (wn m)) - y (grandIndicator 𝒜')| :=
            mul_le_mul_of_nonneg_right (ht_le_one m) (abs_nonneg _)
        _ = dist (y (coalitionalLinearMap 𝒜' (wn m))) (y (grandIndicator 𝒜')) := by
            rw [one_mul, Real.dist_eq]
        _ < ε := hM m hm
    have hcl : (toWeakDualPair Y_star (grandIndicator 𝒜'), v.grandValue + 1) ∈
        closure (v.posGameCone (ℵ₀ : Cardinal.{v})) := by
      refine mem_closure_of_tendsto (hu_weak.prodMk_nhds ?_)
        (Filter.Eventually.of_forall fun m ↦ (v.mem_posGameCone_iff _).mpr ⟨u m, hu_nn m, rfl⟩)
      simp_rw [hu_obj]
      exact tendsto_const_nhds
    have hle := (v.isSchmeidlerKappaBalanced_iff _).mp hv (v.grandValue + 1) hcl
    linarith

end TUGame

/-- `coOneGame` satisfies the countably supported $\sigma$-extension
`TUGame.IsSigmaSchmeidlerBalanced`, even though `coOneGame.caCore = ∅`. -/
theorem isSigmaSchmeidlerBalanced_coOneGame : coOneGame.IsSigmaSchmeidlerBalanced :=
  (isSchmeidlerKappaBalanced_coOneGame (ℵ₀ : Cardinal.{0})).isSigmaSchmeidlerBalanced

end SigmaBalancedness

end Papers.arxiv_2211_05843
