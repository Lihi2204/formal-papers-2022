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

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2211_05843.KappaAdditive

/-!
# Counterexamples and Concrete $\kappa$-Additive Measure Examples

This module formalizes the finite-cofinite `{0, 1}` charge counterexample showing that lower
$\kappa$-continuity at $\emptyset$ does not imply $\kappa$-continuity, the Cantor-space clopen
counterexample showing that $\kappa$-additivity on a general field of sets does not imply
boundedness, Lebesgue measure on $\mathcal{B}([0, 1])$ (which is $\aleph_0$-additive yet fails
$\kappa$-additivity for every $\kappa \ge \mathfrak{c}$), and $\ell^1$-weighted countable
combinations of Dirac measures (which are $\kappa$-additive for every cardinal $\kappa$ and embed
$\mathrm{ca}(\mathbb{N}, \mathcal{P}(\mathbb{N}))$ whenever $\#X \ge \aleph_0$) from Section 3 of
David Bartl and Miklós Pintér, *"The $\kappa$-core and the $\kappa$-balancedness of TU games"*
(`arXiv:2211.05843v1`).

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2211_05843`:

- `finCofinAlgebra`, `finCofinZeroOneCharge`,
  `isLowerKappaContinuousAt_empty_finCofinZeroOneCharge`,
  `not_isKappaContinuous_finCofinZeroOneCharge`:
  the `{0, 1}` finite-cofinite charge witnessing that lower $\kappa$-continuity at $\emptyset$
  does not imply $\kappa$-continuity.
- `cantorClopenAlgebra`, `isSetAlgebra_cantorClopenAlgebra`, `cantorUnboundedCharge`,
  `isKappaAdditive_cantorUnboundedCharge`, `not_isBoundedSetFun_cantorUnboundedCharge`:
  an unbounded real-valued charge on the clopen algebra of `ℕ → Bool` that is $\kappa$-additive for
  every cardinal $\kappa$.
- `UnitInterval01`, `borelUnitInterval`, `isSetAlgebra_borelUnitInterval`,
  `lebesgueUnitIntervalCharge`, `lebesgueUnitIntervalCharge_mem_kappaAdditiveSubmodule_aleph0`,
  `lebesgueUnitIntervalCharge_notMem_kappaAdditiveSubmodule_of_continuum_le`:
  Lebesgue measure on the Borel $\sigma$-field $\mathcal{B}([0, 1])$.
- `BoundedCharge.l1DiracSeries`, `BoundedCharge.l1DiracSeries_mem_kappaAdditiveSubmodule`,
  `l1DiracDeltaSet`, `l1DiracDeltaSet_subset_kappaAdditiveSubmodule`,
  `lift_card_countablyAdditiveSubmodule_nat_le_l1DiracDeltaSet`:
  $\ell^1$-combinations of Dirac point masses.

## Source correspondence

- `main.tex` (`arXiv:2211.05843v1`, ):
  - Lines 238–244 (Definition 4, ): `cantorClopenAlgebra` and `cantorUnboundedCharge`.
  - Lines 246–259 (Proposition 5, second bullet, line 253): `finCofinAlgebra` and
    `finCofinZeroOneCharge`.
  - Lines 265–270 (Example 6): `UnitInterval01`, `borelUnitInterval`, and
    `lebesgueUnitIntervalCharge`.
  - Lines 281–296 (Example 7, ): `BoundedCharge.l1DiracSeries`, `l1DiracDeltaSet`,
    `l1DiracDeltaSet_subset_kappaAdditiveSubmodule`, and
    `lift_card_countablyAdditiveSubmodule_nat_le_l1DiracDeltaSet`.

## Formalization Notes

Provides the compiling counterexamples for the two Section 3 statement discrepancies documented in
`README.md#formalization-notes`:
1. `finCofinZeroOneCharge` on `(ℕ, finCofinAlgebra)` is bounded, finitely additive, and lower
   $\kappa$-continuous at $\emptyset$, yet not $\kappa$-continuous for any $\kappa \ge \aleph_0$
   (Proposition 5, second bullet, line 253 of `arXiv:2211.05843v1`).
2. `cantorUnboundedCharge` on `(ℕ → Bool, cantorClopenAlgebra)` is finitely additive and
   $\kappa$-continuous for every cardinal $\kappa$, yet unbounded (Definition 4, line 239 vs
   line 244 of `arXiv:2211.05843v1`).
-/

@[expose] public section

namespace Papers.arxiv_2211_05843

open Filter Function MeasureTheory Set
open scoped Cardinal ENNReal NNReal Topology

universe u v

/-! ### Finite-cofinite `{0, 1}` charge counterexample -/

section FinCofinCounterexample

/-- The finite-cofinite algebra of sets on `ℕ`, consisting of subsets that are either finite or
have finite complement. -/
def finCofinAlgebra : Set (Set ℕ) :=
  {S : Set ℕ | S.Finite ∨ Sᶜ.Finite}

/-- Definitional unfolding of `finCofinAlgebra`. -/
@[simp, grind =]
theorem mem_finCofinAlgebra_iff {S : Set ℕ} :
    S ∈ finCofinAlgebra ↔ S.Finite ∨ Sᶜ.Finite :=
  Iff.rfl

/-- `finCofinAlgebra` is an algebra (field) of sets on `ℕ`. -/
theorem isSetAlgebra_finCofinAlgebra : IsSetAlgebra finCofinAlgebra where
  empty_mem := Or.inl Set.finite_empty
  compl_mem _ hs := hs.elim (fun hfin ↦ Or.inr (by simpa using hfin)) Or.inl
  union_mem _ _ hs ht :=
    hs.elim
      (fun hsfin ↦ ht.elim (fun htfin ↦ Or.inl (hsfin.union htfin))
        (fun htcfin ↦ Or.inr (htcfin.subset fun _ hx ht' ↦ hx (Or.inr ht'))))
      (fun hscfin ↦ Or.inr (hscfin.subset fun _ hx hs' ↦ hx (Or.inl hs')))

/-- The `{0, 1}`-valued finitely additive charge on `finCofinAlgebra` assigning `0` to finite sets
and `1` to cofinite sets. -/
noncomputable def finCofinZeroOneCharge : finCofinAlgebra → ℝ :=
  fun S ↦ {T : finCofinAlgebra | T.1.Infinite}.indicator (fun _ ↦ (1 : ℝ)) S

/-- Definitional unfolding of `finCofinZeroOneCharge`. -/
theorem finCofinZeroOneCharge_def (S : finCofinAlgebra) :
    finCofinZeroOneCharge S =
      {T : finCofinAlgebra | T.1.Infinite}.indicator (fun _ ↦ (1 : ℝ)) S :=
  rfl

/-- `finCofinZeroOneCharge` vanishes on every finite subset of `ℕ`. -/
@[simp, grind =]
theorem finCofinZeroOneCharge_of_finite {S : finCofinAlgebra} (hS : S.1.Finite) :
    finCofinZeroOneCharge S = 0 :=
  Set.indicator_of_notMem (fun h : S.1.Infinite ↦ h hS) _

/-- `finCofinZeroOneCharge` takes value `1` on every infinite (cofinite) subset in
`finCofinAlgebra`. -/
@[simp, grind =]
theorem finCofinZeroOneCharge_of_infinite {S : finCofinAlgebra} (hS : S.1.Infinite) :
    finCofinZeroOneCharge S = 1 :=
  Set.indicator_of_mem hS _

/-- `finCofinZeroOneCharge` is finitely additive on `finCofinAlgebra`. -/
theorem isAdditiveSetFun_finCofinZeroOneCharge :
    IsAdditiveSetFun isSetAlgebra_finCofinAlgebra finCofinZeroOneCharge := by
  intro S T hS _ hdisj
  by_cases hSf : S.Finite
  · by_cases hTf : T.Finite
    · simp [hSf, hTf, hSf.union hTf]
    · have hTinf : T.Infinite := hTf
      have hSTinf : (S ∪ T).Infinite := fun h ↦ hTf (h.subset Set.subset_union_right)
      simp [hSf, hTinf, hSTinf]
  · have hSinf : S.Infinite := hSf
    have hTf : T.Finite :=
      (hS.resolve_left hSf).subset fun _ hxT hxS ↦ Set.disjoint_left.mp hdisj hxS hxT
    have hSTinf : (S ∪ T).Infinite := fun h ↦ hSf (h.subset Set.subset_union_left)
    simp [hSinf, hTf, hSTinf]

/-- `finCofinZeroOneCharge` is bounded (by `1`). -/
theorem isBoundedSetFun_finCofinZeroOneCharge :
    IsBoundedSetFun finCofinZeroOneCharge := by
  refine ⟨1, fun S ↦ ?_⟩
  by_cases hS : S.1.Finite
  · simp [hS]
  · have hSinf : S.1.Infinite := hS
    simp [hSinf]

/-- `finCofinZeroOneCharge` is lower `κ`-continuous at `∅` for every cardinal `κ`. -/
theorem isLowerKappaContinuousAt_empty_finCofinZeroOneCharge (κ : Cardinal.{v}) :
    IsLowerKappaContinuousAt κ finCofinAlgebra finCofinZeroOneCharge
      ⟨∅, isSetAlgebra_finCofinAlgebra.empty_mem⟩ :=
  isLowerKappaContinuousAt_empty κ finCofinAlgebra finCofinZeroOneCharge
    isSetAlgebra_finCofinAlgebra.empty_mem

/-- For every infinite cardinal `κ ≥ ℵ₀`, `finCofinZeroOneCharge` is not `κ`-continuous, showing
that lower `κ`-continuity at `∅` does not imply `κ`-continuity for bounded additive charges. -/
theorem not_isKappaContinuous_finCofinZeroOneCharge {κ : Cardinal.{v}} (hκ : ℵ₀ ≤ κ) :
    ¬ IsKappaContinuous κ finCofinAlgebra finCofinZeroOneCharge := by
  intro hcont
  have hlift : IsKappaContinuous (Cardinal.lift.{v} (ℵ₀ : Cardinal.{0}))
      finCofinAlgebra finCofinZeroOneCharge := by
    rw [Cardinal.lift_aleph0]; exact hcont.anti hκ
  have hcont0 : IsKappaContinuous (ℵ₀ : Cardinal.{0}) finCofinAlgebra finCofinZeroOneCharge :=
    (isKappaContinuous_lift_iff.{0, 0, v} (ℵ₀ : Cardinal.{0})
      finCofinAlgebra finCofinZeroOneCharge).mp hlift
  have htail_mem : ∀ n : ℕ, Set.Ici n ∈ finCofinAlgebra := fun n ↦
    Or.inr ((@Set.compl_Ici ℕ _ n).symm ▸ Set.finite_Iio n)
  let F : ℕ → finCofinAlgebra := fun n ↦ ⟨Set.Ici n, htail_mem n⟩
  have hanti : Antitone (fun n ↦ (F n : Set ℕ)) := fun _ _ hmn ↦ Set.Ici_subset_Ici.mpr hmn
  have hinter : (⋂ n : ℕ, (F n : Set ℕ)) = ∅ := by
    ext x
    simp only [F, Set.mem_iInter, Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_forall,
      not_le]
    exact ⟨x + 1, Nat.lt_succ_self x⟩
  have ht := hcont0.1 ⟨∅, isSetAlgebra_finCofinAlgebra.empty_mem⟩ ℕ Cardinal.mk_le_aleph0
    F hanti hinter
  have hF_one : ∀ n : ℕ, finCofinZeroOneCharge (F n) = 1 :=
    fun n ↦ finCofinZeroOneCharge_of_infinite (Set.Ici_infinite n)
  have hemp_zero : finCofinZeroOneCharge ⟨∅, isSetAlgebra_finCofinAlgebra.empty_mem⟩ = 0 :=
    finCofinZeroOneCharge_of_finite Set.finite_empty
  simp_rw [hF_one, hemp_zero] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

end FinCofinCounterexample

/-! ### Unbounded $\kappa$-additive charge on the clopen algebra of the Cantor space -/

section CantorClopenCounterexample

/-- The algebra of clopen subsets of the compact Cantor space `ℕ → Bool`. -/
def cantorClopenAlgebra : Set (Set (ℕ → Bool)) :=
  {S : Set (ℕ → Bool) | IsClopen S}

/-- Membership in `cantorClopenAlgebra`. -/
@[simp, grind =]
theorem mem_cantorClopenAlgebra_iff {S : Set (ℕ → Bool)} :
    S ∈ cantorClopenAlgebra ↔ IsClopen S :=
  Iff.rfl

/-- Clopen subsets of `ℕ → Bool` form an algebra of sets. -/
theorem isSetAlgebra_cantorClopenAlgebra : IsSetAlgebra cantorClopenAlgebra where
  empty_mem := isClopen_empty
  compl_mem _ hs := hs.compl
  union_mem _ _ hs ht := hs.union ht

/-- Sequence of points `p_n : ℕ → Bool` (`k ↦ decide (k < n)`) converging to `cantorLimPoint`. -/
def cantorSeqPoint (n : ℕ) : ℕ → Bool :=
  fun k ↦ decide (k < n)

/-- Limit point `fun _ ↦ true` of `cantorSeqPoint` in `ℕ → Bool`. -/
def cantorLimPoint : ℕ → Bool :=
  fun _ ↦ true

private lemma tendsto_cantorSeqPoint :
    Tendsto cantorSeqPoint atTop (𝓝 cantorLimPoint) := by
  rw [tendsto_pi_nhds]
  intro k
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [Filter.eventually_gt_atTop k] with n hn
  simp [cantorSeqPoint, cantorLimPoint, hn]

/-- For any clopen subset `S` of `ℕ → Bool` not containing `cantorLimPoint`, only finitely many
terms of `cantorSeqPoint` belong to `S`. -/
theorem finite_cantorSeqPoint_mem_of_notMem {S : Set (ℕ → Bool)} (hS : IsClopen S)
    (hlim : cantorLimPoint ∉ S) : {n : ℕ | cantorSeqPoint n ∈ S}.Finite := by
  have hev := tendsto_cantorSeqPoint.eventually (hS.1.isOpen_compl.mem_nhds hlim)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  exact (Set.finite_Iio N).subset fun n hn ↦
    lt_of_not_ge fun hge ↦ hN n hge hn

/-- For any clopen subset `S` of `ℕ → Bool` containing `cantorLimPoint`, only finitely many
terms of `cantorSeqPoint` lie outside `S`. -/
theorem finite_cantorSeqPoint_notMem_of_mem {S : Set (ℕ → Bool)} (hS : IsClopen S)
    (hlim : cantorLimPoint ∈ S) : {n : ℕ | cantorSeqPoint n ∉ S}.Finite :=
  finite_cantorSeqPoint_mem_of_notMem hS.compl (by simpa using hlim)

/-- Unbounded real-valued set function on `cantorClopenAlgebra` that is `κ`-additive for every
cardinal `κ`, witnessing that `κ`-additivity on a general field of sets does not imply
boundedness. -/
noncomputable def cantorUnboundedCharge (S : cantorClopenAlgebra) : ℝ :=
  @dite ℝ (cantorLimPoint ∈ S.1) (Classical.propDecidable _)
    (fun h ↦ -((finite_cantorSeqPoint_notMem_of_mem S.2 h).toFinset.card : ℝ))
    (fun h ↦ ((finite_cantorSeqPoint_mem_of_notMem S.2 h).toFinset.card : ℝ))

/-- Evaluation of `cantorUnboundedCharge` when `cantorLimPoint ∈ S.1`. -/
@[simp, grind =]
theorem cantorUnboundedCharge_of_mem {S : cantorClopenAlgebra} (h : cantorLimPoint ∈ S.1) :
    cantorUnboundedCharge S = -((finite_cantorSeqPoint_notMem_of_mem S.2 h).toFinset.card : ℝ) :=
  dite_eq_left h

/-- Evaluation of `cantorUnboundedCharge` when `cantorLimPoint ∉ S.1`. -/
@[simp, grind =]
theorem cantorUnboundedCharge_of_notMem {S : cantorClopenAlgebra} (h : cantorLimPoint ∉ S.1) :
    cantorUnboundedCharge S = ((finite_cantorSeqPoint_mem_of_notMem S.2 h).toFinset.card : ℝ) :=
  dite_eq_right h

/-- `cantorUnboundedCharge` is finitely additive on `cantorClopenAlgebra`. -/
theorem isAdditiveSetFun_cantorUnboundedCharge :
    IsAdditiveSetFun isSetAlgebra_cantorClopenAlgebra cantorUnboundedCharge := by
  intro S T hS hT hdisj
  classical
  have hST : IsClopen (S ∪ T) := hS.union hT
  have not_both : ¬ (cantorLimPoint ∈ S ∧ cantorLimPoint ∈ T) :=
    fun ⟨hs, ht⟩ ↦ Set.disjoint_left.mp hdisj hs ht
  by_cases hs : cantorLimPoint ∈ S
  · have ht : cantorLimPoint ∉ T := fun h ↦ not_both ⟨hs, h⟩
    have hst : cantorLimPoint ∈ S ∪ T := Or.inl hs
    have hfinS := finite_cantorSeqPoint_notMem_of_mem hS hs
    have hfinT := finite_cantorSeqPoint_mem_of_notMem hT ht
    have hfinST := finite_cantorSeqPoint_notMem_of_mem hST hst
    have hpart : hfinS.toFinset = hfinST.toFinset ∪ hfinT.toFinset := by
      ext n
      simp only [Set.Finite.mem_toFinset, Finset.mem_union, Set.mem_ofPred_eq, Set.mem_union,
        not_or]
      exact ⟨fun hns ↦ (em (cantorSeqPoint n ∈ T)).elim Or.inr (fun hnt ↦ Or.inl ⟨hns, hnt⟩),
        by
          rintro (⟨hns, _⟩ | hnt)
          · exact hns
          · exact Set.disjoint_right.mp hdisj hnt⟩
    have hdisj_fin : Disjoint hfinST.toFinset hfinT.toFinset := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_union, not_or] at hn1
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn2
      exact hn1.2 hn2
    have hcardR : (hfinS.toFinset.card : ℝ) =
        (hfinST.toFinset.card : ℝ) + (hfinT.toFinset.card : ℝ) := by
      exact_mod_cast hpart ▸ Finset.card_union_of_disjoint hdisj_fin
    change cantorUnboundedCharge ⟨S ∪ T, hST⟩ =
      cantorUnboundedCharge ⟨S, hS⟩ + cantorUnboundedCharge ⟨T, hT⟩
    rw [cantorUnboundedCharge_of_mem hst, cantorUnboundedCharge_of_mem hs,
      cantorUnboundedCharge_of_notMem ht]
    linarith
  · by_cases ht : cantorLimPoint ∈ T
    · have hst : cantorLimPoint ∈ S ∪ T := Or.inr ht
      have hfinS := finite_cantorSeqPoint_mem_of_notMem hS hs
      have hfinT := finite_cantorSeqPoint_notMem_of_mem hT ht
      have hfinST := finite_cantorSeqPoint_notMem_of_mem hST hst
      have hpart : hfinT.toFinset = hfinST.toFinset ∪ hfinS.toFinset := by
        ext n
        simp only [Set.Finite.mem_toFinset, Finset.mem_union, Set.mem_ofPred_eq, Set.mem_union,
          not_or]
        exact ⟨fun hnt ↦ (em (cantorSeqPoint n ∈ S)).elim Or.inr (fun hns ↦ Or.inl ⟨hns, hnt⟩),
          by
            rintro (⟨_, hnt⟩ | hns)
            · exact hnt
            · exact Set.disjoint_left.mp hdisj hns⟩
      have hdisj_fin : Disjoint hfinST.toFinset hfinS.toFinset := by
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_union, not_or] at hn1
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn2
        exact hn1.1 hn2
      have hcardR : (hfinT.toFinset.card : ℝ) =
          (hfinST.toFinset.card : ℝ) + (hfinS.toFinset.card : ℝ) := by
        exact_mod_cast hpart ▸ Finset.card_union_of_disjoint hdisj_fin
      change cantorUnboundedCharge ⟨S ∪ T, hST⟩ =
        cantorUnboundedCharge ⟨S, hS⟩ + cantorUnboundedCharge ⟨T, hT⟩
      rw [cantorUnboundedCharge_of_mem hst, cantorUnboundedCharge_of_notMem hs,
        cantorUnboundedCharge_of_mem ht]
      linarith
    · have hst : cantorLimPoint ∉ S ∪ T := by simp [hs, ht]
      have hfinS := finite_cantorSeqPoint_mem_of_notMem hS hs
      have hfinT := finite_cantorSeqPoint_mem_of_notMem hT ht
      have hfinST := finite_cantorSeqPoint_mem_of_notMem hST hst
      have hpart : hfinST.toFinset = hfinS.toFinset ∪ hfinT.toFinset := by
        ext n; simp [Set.Finite.mem_toFinset]
      have hdisj_fin : Disjoint hfinS.toFinset hfinT.toFinset := by
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn1 hn2
        exact Set.disjoint_left.mp hdisj hn1 hn2
      change cantorUnboundedCharge ⟨S ∪ T, hST⟩ =
        cantorUnboundedCharge ⟨S, hS⟩ + cantorUnboundedCharge ⟨T, hT⟩
      rw [cantorUnboundedCharge_of_notMem hst, cantorUnboundedCharge_of_notMem hs,
        cantorUnboundedCharge_of_notMem ht]
      exact_mod_cast hpart ▸ Finset.card_union_of_disjoint hdisj_fin

/-- Every additive real-valued set function on `cantorClopenAlgebra` is `κ`-additive for every
cardinal `κ`, by compactness of `ℕ → Bool`. -/
theorem isKappaAdditive_of_cantorClopenAlgebra (κ : Cardinal.{v}) {μ : cantorClopenAlgebra → ℝ}
    (hμ : IsAdditiveSetFun isSetAlgebra_cantorClopenAlgebra μ) :
    IsKappaAdditive isSetAlgebra_cantorClopenAlgebra κ μ := by
  refine ⟨hμ, (hμ.isKappaContinuous_iff_isUpperKappaContinuousAt_empty κ).mpr ?_⟩
  intro I _ _ _ _ F hanti hinter
  rw [hμ.apply_empty_eq_zero]
  by_cases hne_all : ∀ i : I, ((F i : Set (ℕ → Bool))).Nonempty
  · exfalso
    have hdir : Directed (· ⊇ ·) (fun i : I ↦ (F i : Set (ℕ → Bool))) := fun i j ↦
      let ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
      ⟨k, hanti hik, hanti hjk⟩
    have hne_inter : (⋂ i : I, (F i : Set (ℕ → Bool))).Nonempty :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun i : I ↦ (F i : Set (ℕ → Bool))) hdir hne_all
        (fun i ↦ (F i).2.1.isCompact) (fun i ↦ (F i).2.1)
    rw [hinter] at hne_inter
    exact Set.not_nonempty_empty hne_inter
  · push Not at hne_all
    obtain ⟨i₀, hi₀⟩ := hne_all
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [Filter.eventually_ge_atTop i₀] with i hi
    have hFi : (F i : Set (ℕ → Bool)) = ∅ := Set.subset_empty_iff.mp (hi₀ ▸ hanti hi)
    have heq : F i = ⟨∅, isSetAlgebra_cantorClopenAlgebra.empty_mem⟩ := Subtype.ext hFi
    rw [heq, hμ.apply_empty_eq_zero]

/-- `cantorUnboundedCharge` is `κ`-additive on `cantorClopenAlgebra` for every cardinal `κ`. -/
theorem isKappaAdditive_cantorUnboundedCharge (κ : Cardinal.{v}) :
    IsKappaAdditive isSetAlgebra_cantorClopenAlgebra κ cantorUnboundedCharge :=
  isKappaAdditive_of_cantorClopenAlgebra κ isAdditiveSetFun_cantorUnboundedCharge

/-- `cantorUnboundedCharge` is unbounded (`¬ IsBoundedSetFun cantorUnboundedCharge`). -/
theorem not_isBoundedSetFun_cantorUnboundedCharge :
    ¬ IsBoundedSetFun cantorUnboundedCharge := by
  rintro ⟨M, hM⟩
  obtain ⟨m, hm⟩ := exists_nat_gt M
  let C : Set (ℕ → Bool) := {x | x m = false}
  have hC : IsClopen C :=
    (isClopen_discrete ({false} : Set Bool)).preimage (continuous_apply m)
  have hlim : cantorLimPoint ∉ C := by simp [C, cantorLimPoint]
  have hval : (m + 1 : ℝ) ≤ cantorUnboundedCharge ⟨C, hC⟩ := by
    classical
    simp only [cantorUnboundedCharge, hlim, ↓reduceDIte]
    have hsub : Finset.range (m + 1) ⊆ (finite_cantorSeqPoint_mem_of_notMem hC hlim).toFinset := by
      intro n hn
      rw [Finset.mem_range] at hn
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      simp [C, cantorSeqPoint, Nat.not_lt.mpr (Nat.le_of_lt_succ hn)]
    exact_mod_cast Finset.card_range (m + 1) ▸ Finset.card_le_card hsub
  have hle : cantorUnboundedCharge ⟨C, hC⟩ ≤ M := (le_abs_self _).trans (hM ⟨C, hC⟩)
  linarith

end CantorClopenCounterexample

/-! ### Lebesgue measure on $\mathcal{B}([0, 1])$ -/

section LebesgueUnitIntervalExample

/-- The closed unit interval `[0, 1]` in `ℝ`. -/
abbrev UnitInterval01 : Type := Set.Icc (0 : ℝ) 1

/-- The Borel `σ`-field on `[0, 1]`. -/
def borelUnitInterval : Set (Set UnitInterval01) :=
  {S : Set UnitInterval01 | MeasurableSet S}

/-- Membership in `borelUnitInterval`. -/
@[simp, grind =]
theorem mem_borelUnitInterval_iff {S : Set UnitInterval01} :
    S ∈ borelUnitInterval ↔ MeasurableSet S :=
  Iff.rfl

/-- `borelUnitInterval` is an algebra of sets on `UnitInterval01`. -/
theorem isSetAlgebra_borelUnitInterval : IsSetAlgebra borelUnitInterval where
  empty_mem := (mem_borelUnitInterval_iff (S := ∅)).mpr MeasurableSet.empty
  compl_mem s hs :=
    (mem_borelUnitInterval_iff (S := sᶜ)).mpr (mem_borelUnitInterval_iff.mp hs).compl
  union_mem s t hs ht :=
    (mem_borelUnitInterval_iff (S := s ∪ t)).mpr
      ((mem_borelUnitInterval_iff.mp hs).union (mem_borelUnitInterval_iff.mp ht))

/-- Lebesgue measure on `borelUnitInterval` as a `BoundedCharge`, obtained via
`(Measure.comap Subtype.val volume).real`. -/
noncomputable def lebesgueUnitIntervalCharge : BoundedCharge borelUnitInterval where
  toFun S := (Measure.comap (Subtype.val : UnitInterval01 → ℝ) volume).real S.1
  map_empty' _ := measureReal_empty
  map_union_disjoint' S T _ hT _ hdisj := by
    change (volume : Measure UnitInterval01).real (S ∪ T) =
      (volume : Measure UnitInterval01).real S + (volume : Measure UnitInterval01).real T
    exact measureReal_union hdisj hT
  bdd' := ⟨1, fun S ↦ by
    change |(volume : Measure UnitInterval01).real S.1| ≤ 1
    rw [abs_of_nonneg measureReal_nonneg]
    have hle : (volume : Measure UnitInterval01).real S.1 ≤
        (volume : Measure UnitInterval01).real Set.univ :=
      measureReal_mono (Set.subset_univ S.1)
    have huniv : (volume : Measure UnitInterval01).real Set.univ = 1 := by simp [Measure.real]
    linarith⟩

/-- Pointwise evaluation of `lebesgueUnitIntervalCharge`. -/
@[simp, grind =]
theorem lebesgueUnitIntervalCharge_apply (S : borelUnitInterval) :
    lebesgueUnitIntervalCharge S =
      (Measure.comap (Subtype.val : UnitInterval01 → ℝ) volume).real S.1 :=
  rfl

/-- Total Lebesgue mass on `[0, 1]` is `1`. -/
@[grind =]
theorem lebesgueUnitIntervalCharge_univ :
    lebesgueUnitIntervalCharge ⟨Set.univ, isSetAlgebra_borelUnitInterval.univ_mem⟩ = 1 := by
  change (volume : Measure UnitInterval01).real Set.univ = 1
  simp [Measure.real]

/-- Every finite subset of `[0, 1]` has Lebesgue measure `0`. -/
theorem lebesgueUnitIntervalCharge_of_finite {S : borelUnitInterval} (hS : S.1.Finite) :
    lebesgueUnitIntervalCharge S = 0 := by
  change (volume : Measure UnitInterval01).real S.1 = 0
  rw [measureReal_eq_zero_iff]
  exact Set.Finite.measure_zero hS volume

/-- Lebesgue measure on `borelUnitInterval` is `ℵ₀`-additive. -/
theorem lebesgueUnitIntervalCharge_mem_kappaAdditiveSubmodule_aleph0 :
    lebesgueUnitIntervalCharge ∈
      kappaAdditiveSubmodule (ℵ₀ : Cardinal.{v}) isSetAlgebra_borelUnitInterval := by
  rw [kappaAdditiveSubmodule_aleph0_eq, mem_countablyAdditiveSubmodule_iff]
  refine ⟨lebesgueUnitIntervalCharge.isAdditiveSetFun isSetAlgebra_borelUnitInterval, ?_⟩
  intro f hf hdisj hU
  let ν : Measure UnitInterval01 := volume
  have hsum_ne_top : (∑' n, ν (f n)) ≠ ∞ := by
    rw [← measure_iUnion hdisj hf]; exact measure_ne_top ν _
  have hhasSum : HasSum (fun n ↦ (ν (f n)).toReal) (∑' n, (ν (f n)).toReal) :=
    ENNReal.hasSum_toReal hsum_ne_top
  have hU_eq : (∑' n, (ν (f n)).toReal) = lebesgueUnitIntervalCharge ⟨⋃ n, f n, hU⟩ := by
    rw [← ENNReal.tsum_toReal_eq fun n ↦ measure_ne_top ν (f n), ← measure_iUnion hdisj hf]
    rfl
  rwa [hU_eq] at hhasSum

/-- For every cardinal `κ ≥ 𝔠` (`Cardinal.continuum`), Lebesgue measure on `borelUnitInterval` is
not `κ`-additive. -/
theorem lebesgueUnitIntervalCharge_notMem_kappaAdditiveSubmodule_of_continuum_le
    {κ : Cardinal.{v}} (hκ : Cardinal.continuum ≤ κ) :
    lebesgueUnitIntervalCharge ∉
      kappaAdditiveSubmodule κ isSetAlgebra_borelUnitInterval := by
  intro hmem
  rw [mem_kappaAdditiveSubmodule_iff] at hmem
  have hlift : IsKappaContinuous (Cardinal.lift.{v} (Cardinal.continuum : Cardinal.{0}))
      borelUnitInterval ⇑lebesgueUnitIntervalCharge := by
    rw [Cardinal.lift_continuum]; exact hmem.2.anti hκ
  have hcont0 : IsKappaContinuous (Cardinal.continuum : Cardinal.{0})
      borelUnitInterval ⇑lebesgueUnitIntervalCharge :=
    (isKappaContinuous_lift_iff.{0, 0, v} (Cardinal.continuum : Cardinal.{0})
      borelUnitInterval ⇑lebesgueUnitIntervalCharge).mp hlift
  have hcard_I : #UnitInterval01 = Cardinal.continuum := Cardinal.mk_Icc_real zero_lt_one
  have hinf_I : Infinite UnitInterval01 := by
    rw [← Cardinal.aleph0_le_mk_iff, hcard_I]; exact Cardinal.aleph0_le_continuum
  have hcard_fin : #(Finset UnitInterval01) ≤ Cardinal.continuum := by
    rw [Cardinal.mk_finset_of_infinite, hcard_I]
  let F : Finset UnitInterval01 → borelUnitInterval :=
    fun s ↦ ⟨(s : Set UnitInterval01), s.measurableSet⟩
  have hmono : Monotone (fun s : Finset UnitInterval01 ↦ (F s : Set UnitInterval01)) :=
    fun _ _ hab ↦ hab
  have hunion : (⋃ s : Finset UnitInterval01, (F s : Set UnitInterval01)) = Set.univ := by
    ext x
    simp only [F, Set.mem_iUnion, Finset.mem_coe, Set.mem_univ, iff_true]
    exact ⟨{x}, Finset.mem_singleton_self x⟩
  have ht := hcont0.2 ⟨Set.univ, isSetAlgebra_borelUnitInterval.univ_mem⟩
    (Finset UnitInterval01) hcard_fin F hmono hunion
  have hF_zero : ∀ s : Finset UnitInterval01, lebesgueUnitIntervalCharge (F s) = 0 :=
    fun s ↦ lebesgueUnitIntervalCharge_of_finite s.finite_toSet
  simp_rw [hF_zero, lebesgueUnitIntervalCharge_univ] at ht
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht)

end LebesgueUnitIntervalExample

/-! ### $\ell^1$-combinations of Dirac measures -/

section L1DiracExample

namespace BoundedCharge

/-- Countably infinite $\ell^1$-weighted combination $\sum_{n=0}^\infty \alpha_n \delta_{x_n}$ of
Dirac charges on the full power set `Set.univ : Set (Set X)`, for `Summable α` (recall `Summable`
in `ℝ` is absolute summability). -/
noncomputable def l1DiracSeries {X : Type u} (α : ℕ → ℝ) (hα : Summable α) (x : ℕ → X) :
    BoundedCharge (Set.univ : Set (Set X)) where
  toFun S := ∑' n, α n * dirac Set.univ (x n) S
  map_empty' _ := by simp
  map_union_disjoint' S T hS hT hST hdisj := by
    have hsumS : Summable (fun n ↦ α n * dirac Set.univ (x n) ⟨S, hS⟩) :=
      Summable.of_norm_bounded hα.norm fun n ↦ by
        rw [norm_mul, Real.norm_eq_abs (dirac _ _ _)]
        simpa using mul_le_mul_of_nonneg_left (abs_dirac_le_one (x n) ⟨S, hS⟩) (norm_nonneg (α n))
    have hsumT : Summable (fun n ↦ α n * dirac Set.univ (x n) ⟨T, hT⟩) :=
      Summable.of_norm_bounded hα.norm fun n ↦ by
        rw [norm_mul, Real.norm_eq_abs (dirac _ _ _)]
        simpa using mul_le_mul_of_nonneg_left (abs_dirac_le_one (x n) ⟨T, hT⟩) (norm_nonneg (α n))
    rw [← hsumS.tsum_add hsumT]
    refine tsum_congr fun n ↦ ?_
    rw [(dirac Set.univ (x n)).apply_union_disjoint hS hT hST hdisj, mul_add]
  bdd' := ⟨∑' n, ‖α n‖, fun S ↦ by
    rw [← Real.norm_eq_abs]
    refine tsum_of_norm_bounded hα.norm.hasSum fun n ↦ ?_
    rw [norm_mul, Real.norm_eq_abs (dirac _ _ _)]
    simpa using mul_le_mul_of_nonneg_left (abs_dirac_le_one (x n) S) (norm_nonneg (α n))⟩

/-- Pointwise evaluation of `BoundedCharge.l1DiracSeries`. -/
@[simp, grind =]
theorem l1DiracSeries_apply {X : Type u} (α : ℕ → ℝ) (hα : Summable α) (x : ℕ → X)
    (S : (Set.univ : Set (Set X))) :
    l1DiracSeries α hα x S = ∑' n, α n * dirac Set.univ (x n) S :=
  rfl

private lemma exists_ub_lt {I : Type v} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (idx : ℕ → I) : ∀ m : ℕ, ∃ i₀ : I, ∀ n < m, idx n ≤ i₀
  | 0 => ⟨Classical.arbitrary I, fun _ hn ↦ (Nat.not_lt_zero _ hn).elim⟩
  | m + 1 => by
    obtain ⟨i₁, hi₁⟩ := exists_ub_lt idx m
    obtain ⟨i₂, hi₁₂, hm₂⟩ := directed_of (· ≤ ·) i₁ (idx m)
    refine ⟨i₂, fun n hn ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · exact (hi₁ n hlt).trans hi₁₂
    · exact hm₂

/-- Every $\ell^1$-weighted Dirac series `BoundedCharge.l1DiracSeries α hα x` is `κ`-additive on
`Set.univ` for every cardinal `κ`. -/
theorem l1DiracSeries_mem_kappaAdditiveSubmodule (κ : Cardinal.{v}) {X : Type u}
    (α : ℕ → ℝ) (hα : Summable α) (x : ℕ → X) :
    l1DiracSeries α hα x ∈ kappaAdditiveSubmodule κ (isSetAlgebra_univ (N := X)) := by
  rw [mem_kappaAdditiveSubmodule_iff]
  have hadd := (l1DiracSeries α hα x).isAdditiveSetFun isSetAlgebra_univ
  refine ⟨hadd, (hadd.isKappaContinuous_iff_isUpperKappaContinuousAt_empty κ).mpr ?_⟩
  intro I _ _ _ _ F hanti hinter
  rw [hadd.apply_empty_eq_zero, Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_atTop]
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hα.norm.hasSum.tendsto_sum_nat (ε / 2) (half_pos hε)
  have hrem_lt : ∑' k, ‖α (k + K)‖ < ε / 2 := by
    have hsplit := Summable.sum_add_tsum_nat_add K hα.norm
    have hdist := hK K le_rfl
    rw [Real.dist_eq] at hdist
    have hnn : 0 ≤ ∑' k, ‖α (k + K)‖ := tsum_nonneg fun _ ↦ norm_nonneg _
    have hsub : ∑ n ∈ Finset.range K, ‖α n‖ - ∑' n, ‖α n‖ = -(∑' k, ‖α (k + K)‖) := by linarith
    rw [hsub, abs_neg, abs_of_nonneg hnn] at hdist
    exact hdist
  have hex_i : ∀ n : ℕ, ∃ i : I, x n ∉ (F i : Set X) := fun n ↦ by
    have hxn : x n ∉ ⋂ i : I, (F i : Set X) := by simp [hinter]
    rwa [Set.mem_iInter, not_forall] at hxn
  choose idx hidx using hex_i
  obtain ⟨i₀, hi₀⟩ := exists_ub_lt idx K
  refine ⟨i₀, fun i hii₀ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hsum_fi : Summable (fun n ↦ α n * dirac Set.univ (x n) (F i)) :=
    Summable.of_norm_bounded hα.norm fun n ↦ by
      rw [norm_mul, Real.norm_eq_abs (dirac _ _ _)]
      simpa using mul_le_mul_of_nonneg_left (abs_dirac_le_one (x n) (F i)) (norm_nonneg (α n))
  have hsplit_i := (Summable.sum_add_tsum_nat_add K hsum_fi).symm
  have hzero_head : ∑ n ∈ Finset.range K, α n * dirac Set.univ (x n) (F i) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [Finset.mem_range] at hn
      have hxnot : x n ∉ (F i : Set X) := fun hxi ↦
        hidx n (hanti ((hi₀ n hn).trans hii₀) hxi)
      rw [dirac_apply_of_notMem hxnot, mul_zero]
  rw [l1DiracSeries_apply, hsplit_i, hzero_head, zero_add, ← Real.norm_eq_abs]
  have htail_sum : Summable (fun k ↦ ‖α (k + K)‖) := (summable_nat_add_iff K).mpr hα.norm
  have hle_tail : ‖∑' k, α (k + K) * dirac Set.univ (x (k + K)) (F i)‖ ≤
      ∑' k, ‖α (k + K)‖ :=
    tsum_of_norm_bounded htail_sum.hasSum fun k ↦ by
      rw [norm_mul, Real.norm_eq_abs (dirac _ _ _)]
      simpa using
        mul_le_mul_of_nonneg_left (abs_dirac_le_one (x (k + K)) (F i)) (norm_nonneg (α (k + K)))
  linarith

end BoundedCharge

/-- The set $\Delta$ of countably infinite $\ell^1$-weighted combinations of Dirac charges on
$\mathcal{P}(X)$ (`Set.univ : Set (Set X)`). -/
def l1DiracDeltaSet (X : Type u) : Set (BoundedCharge (Set.univ : Set (Set X))) :=
  {μ | ∃ (α : ℕ → ℝ) (hα : Summable α) (x : ℕ → X), μ = BoundedCharge.l1DiracSeries α hα x}

/-- Membership in `l1DiracDeltaSet X`. -/
@[simp, grind =]
theorem mem_l1DiracDeltaSet_iff {X : Type u} (μ : BoundedCharge (Set.univ : Set (Set X))) :
    μ ∈ l1DiracDeltaSet X ↔
      ∃ (α : ℕ → ℝ) (hα : Summable α) (x : ℕ → X), μ = BoundedCharge.l1DiracSeries α hα x :=
  Iff.rfl

/-- Every element of `l1DiracDeltaSet X` belongs to `kappaAdditiveSubmodule κ isSetAlgebra_univ`
for every cardinal `κ`. -/
theorem l1DiracDeltaSet_subset_kappaAdditiveSubmodule (κ : Cardinal.{v}) (X : Type u) :
    l1DiracDeltaSet X ⊆ (kappaAdditiveSubmodule κ (isSetAlgebra_univ (N := X)) : Set _) := by
  rintro _ ⟨α, hα, x, rfl⟩
  exact BoundedCharge.l1DiracSeries_mem_kappaAdditiveSubmodule κ α hα x

/-- When `ℵ₀ ≤ #X` (i.e. `X` is infinite), the cardinality of `l1DiracDeltaSet X` is at least the
(universe-lifted) cardinality of $\mathrm{ca}(\mathbb{N}, \mathcal{P}(\mathbb{N}))$. -/
theorem lift_card_countablyAdditiveSubmodule_nat_le_l1DiracDeltaSet {X : Type u}
    (hX : ℵ₀ ≤ #X) :
    Cardinal.lift.{u} #(countablyAdditiveSubmodule (isSetAlgebra_univ (N := ℕ))) ≤
      #(l1DiracDeltaSet X) := by
  have hinf : Infinite X := Cardinal.aleph0_le_mk_iff.mp hX
  let emb : ℕ ↪ X := Infinite.natEmbedding X
  have hν_summable : ∀ ν : countablyAdditiveSubmodule (isSetAlgebra_univ (N := ℕ)),
      Summable (fun n : ℕ ↦ ν.1 ⟨{n}, Set.mem_univ _⟩) := fun ν ↦
    (ν.2.2 (fun n ↦ {n}) (fun _ ↦ Set.mem_univ _)
      (fun _ _ hij ↦ Set.disjoint_singleton.mpr hij) (Set.mem_univ _)).summable
  let Φ : countablyAdditiveSubmodule (isSetAlgebra_univ (N := ℕ)) → l1DiracDeltaSet X :=
    fun ν ↦ ⟨BoundedCharge.l1DiracSeries (fun n ↦ ν.1 ⟨{n}, Set.mem_univ _⟩) (hν_summable ν) emb,
      ⟨fun n ↦ ν.1 ⟨{n}, Set.mem_univ _⟩, hν_summable ν, emb, rfl⟩⟩
  have hΦ_inj : Injective Φ := by
    intro ν₁ ν₂ hEq
    have hEq' : (Φ ν₁).1 = (Φ ν₂).1 := congrArg Subtype.val hEq
    have hsing : ∀ m : ℕ, ν₁.1 ⟨{m}, Set.mem_univ _⟩ = ν₂.1 ⟨{m}, Set.mem_univ _⟩ := by
      intro m
      have heval : (Φ ν₁).1 ⟨{emb m}, Set.mem_univ _⟩ = (Φ ν₂).1 ⟨{emb m}, Set.mem_univ _⟩ :=
        DFunLike.congr_fun hEq' ⟨{emb m}, Set.mem_univ _⟩
      simp only [Φ, BoundedCharge.l1DiracSeries_apply] at heval
      have hterm : ∀ (ν : countablyAdditiveSubmodule (isSetAlgebra_univ (N := ℕ))) (n : ℕ),
          ν.1 ⟨{n}, Set.mem_univ _⟩ *
              BoundedCharge.dirac Set.univ (emb n) ⟨{emb m}, Set.mem_univ _⟩ =
            if n = m then ν.1 ⟨{m}, Set.mem_univ _⟩ else 0 := by
        intro ν n
        by_cases hnm : n = m
        · subst hnm
          rw [BoundedCharge.dirac_apply_of_mem (Set.mem_singleton _), mul_one, ite_eq_left rfl]
        · have hnot : emb n ∉ ({emb m} : Set X) := by simp [emb.injective.ne hnm]
          rw [BoundedCharge.dirac_apply_of_notMem hnot, mul_zero, ite_eq_right hnm]
      simp_rw [hterm, tsum_ite_eq] at heval
      exact heval
    ext ⟨S, _⟩
    classical
    let fS : ℕ → Set ℕ := fun n ↦ if n ∈ S then {n} else ∅
    have hfS_disj : Pairwise (Disjoint on fS) := by
      intro i j hij; dsimp [Function.onFun, fS]
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj, hij]
    have hfS_union : (⋃ n, fS n) = S := by
      ext m; simp only [fS, Set.mem_iUnion]
      exact ⟨by rintro ⟨n, hn⟩; split_ifs at hn with h <;> simp_all,
        fun hm ↦ ⟨m, by simp [hm]⟩⟩
    have h1 := ν₁.2.2 fS (fun _ ↦ Set.mem_univ _) hfS_disj (Set.mem_univ _)
    have h2 := ν₂.2.2 fS (fun _ ↦ Set.mem_univ _) hfS_disj (Set.mem_univ _)
    have hfg : (fun n ↦ ν₁.1 ⟨fS n, Set.mem_univ _⟩) =
        (fun n ↦ ν₂.1 ⟨fS n, Set.mem_univ _⟩) := funext fun n ↦ by
      by_cases hn : n ∈ S <;> simp [fS, hn, hsing n]
    have hU1 : (⟨⋃ n, fS n, Set.mem_univ _⟩ : (Set.univ : Set (Set ℕ))) = ⟨S, Set.mem_univ _⟩ :=
      Subtype.ext hfS_union
    rw [hU1] at h1 h2
    rw [hfg] at h1
    exact h1.unique h2
  have hle : Cardinal.lift.{u} #(countablyAdditiveSubmodule (isSetAlgebra_univ (N := ℕ))) ≤
      Cardinal.lift.{0} #(l1DiracDeltaSet X) :=
    Cardinal.lift_mk_le'.mpr ⟨⟨Φ, hΦ_inj⟩⟩
  simpa using hle

end L1DiracExample

end Papers.arxiv_2211_05843
