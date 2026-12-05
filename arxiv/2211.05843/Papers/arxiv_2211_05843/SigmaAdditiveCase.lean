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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2211_05843.BalancednessLemma

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The $\sigma$-Additive Case: Co-One Counterexample and Unbounded Grand Weights

This module formalizes Example 19 (, `main.tex:1206-1314`) and Remark 20
(`main.tex:1316-1342`) in Subsection 5.1 ("The $\sigma$-additive case") of David Bartl and Miklós
Pintér, *"The $\kappa$-core and the $\kappa$-balancedness of TU games"* (`arXiv:2211.05843v1`),
proving under standard Lean axioms that:

1. The `{0, 1}`-valued game `coOneGame` on `(ℕ, Set.univ)` assigning `1` to coalitions whose
   complement has at most one player and `0` otherwise is non-negative and without restricted
   cooperation, has empty $\sigma$-additive core (`caCore_coOneGame_eq_empty`) and empty
   $\kappa$-core for all $\kappa \ge \aleph_0$, yet is Schmeidler $\kappa$-balanced for every
   cardinal $\kappa$ (`isSchmeidlerKappaBalanced_coOneGame`).
2. `coOneGame` fails $\aleph_0$-balancedness (`not_isKappaBalanced_aleph0_coOneGame`), witnessed by
   the explicit sign-unrestricted sequence `coOneUnboundedWeightSeq` whose grand-coalition weights
   `2 - i` diverge to $-\infty$; moreover, any balancing net in `starWeightCone` exceeding the
   grand worth must have grand-coalition weights unbounded below (`liminf = ⊥`).

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2211_05843`:

- `coOneGame`, `coOneGame_of_encard_compl_le_one`, `coOneGame_of_one_lt_encard_compl`,
  `coOneGame_univ`, `coOneGame_grandValue`, `coOneGame_compl_singleton`, `isNonneg_coOneGame`,
  `withoutRestrictedCooperation_coOneGame`, `caCore_coOneGame_eq_empty`,
  `kappaCore_coOneGame_eq_empty_of_aleph0_le`, `isSchmeidlerKappaBalanced_coOneGame`,
  `isSchmeidlerBalanced_coOneGame`: the co-at-most-one TU game on `ℕ`, its empty $\sigma$-additive
  core, and its Schmeidler $\kappa$-balancedness for every cardinal $\kappa$.
- `coOneUnboundedWeightSeq`, `coOneUnboundedWeightSeq_mem_starWeightCone`,
  `coOneUnboundedWeightSeq_grandCoalition`, `liminf_coOneUnboundedWeightSeq_grandCoalition`,
  `coalitionalLinearMap_coOneUnboundedWeightSeq`,
  `tendsto_coalitionalLinearMap_coOneUnboundedWeightSeq`,
  `objectiveLinearMap_coOneUnboundedWeightSeq`,
  `grandPair_two_mem_closure_gameCone_coOneGame`, `not_isKappaBalanced_aleph0_coOneGame`,
  `TUGame.liminf_grandCoalition_eq_bot_of_gt_grandValue`,
  `liminf_grandCoalition_eq_bot_coOneGame`: the explicit witness refuting $\aleph_0$-balancedness
  of `coOneGame` and necessity of unbounded-below grand-coalition weights.

## Source correspondence

- `main.tex` (`arXiv:2211.05843v1`, Subsection 5.1):
  - Lines 1206–1314 (Example 19, , , ,
    ): `coOneGame`, `caCore_coOneGame_eq_empty`,
    `kappaCore_coOneGame_eq_empty_of_aleph0_le`, `isSchmeidlerKappaBalanced_coOneGame`,
    `isSchmeidlerBalanced_coOneGame`.
  - Lines 1316–1342 (Remark 20): `coOneUnboundedWeightSeq`,
    `coalitionalLinearMap_coOneUnboundedWeightSeq`,
    `tendsto_coalitionalLinearMap_coOneUnboundedWeightSeq`,
    `objectiveLinearMap_coOneUnboundedWeightSeq`,
    `grandPair_two_mem_closure_gameCone_coOneGame`, `not_isKappaBalanced_aleph0_coOneGame`,
    `TUGame.liminf_grandCoalition_eq_bot_of_gt_grandValue`,
    `liminf_grandCoalition_eq_bot_coOneGame`.

## Formalization Notes

None. (In Example 19 and Remark 20, `main.tex` indexes $\mathbb{N} = \{1, 2, \ldots\}$ starting at
`1`; our formalization uses Lean's canonical `0`-indexed `ℕ` and `Finset.range i = {0, …, i - 1}`
of the same cardinality `i`.)
-/

public section

namespace Papers.arxiv_2211_05843

open Filter Function MeasureTheory Set
open scoped Cardinal ENNReal NNReal Topology

universe u v

/-! ### 1. Co-at-most-one game on `ℕ`: empty `ca`-core yet Schmeidler `κ`-balanced -/

section CoOneGame

/-- The `{0, 1}`-valued TU game on `(ℕ, Set.univ)` assigning worth `1` to coalitions `S ⊆ ℕ` whose
complement contains at most one player (`Sᶜ.encard ≤ 1`) and `0` otherwise. -/
noncomputable def coOneGame : TUGame (Set.univ : Set (Set ℕ)) where
  toFun S := @ite ℝ (S.1ᶜ.encard ≤ 1) (Classical.propDecidable _) 1 0
  empty_mem := Set.mem_univ _
  univ_mem := Set.mem_univ _
  map_empty' := by
    simp [Set.encard_eq_top_iff.mpr Set.infinite_univ]

/-- Evaluation formula for `coOneGame`. -/
lemma coOneGame_apply (S : (Set.univ : Set (Set ℕ))) :
    coOneGame S = @ite ℝ (S.1ᶜ.encard ≤ 1) (Classical.propDecidable _) 1 0 := by rfl

/-- `coOneGame` assigns `1` to every coalition whose complement has `encard` at most `1`. -/
theorem coOneGame_of_encard_compl_le_one {S : (Set.univ : Set (Set ℕ))}
    (hS : S.1ᶜ.encard ≤ 1) : coOneGame S = 1 := by
  simp [coOneGame_apply, hS]

/-- `coOneGame` assigns `0` to every coalition whose complement has `encard` strictly greater than
`1`. -/
theorem coOneGame_of_one_lt_encard_compl {S : (Set.univ : Set (Set ℕ))}
    (hS : 1 < S.1ᶜ.encard) : coOneGame S = 0 := by
  simp [coOneGame_apply, not_le_of_gt hS]

/-- Evaluation of `coOneGame` on `Set.univ`. -/
@[simp]
theorem coOneGame_univ : coOneGame ⟨Set.univ, Set.mem_univ _⟩ = 1 :=
  coOneGame_of_encard_compl_le_one (by simp)

/-- The grand coalition `ℕ` has worth `1` in `coOneGame`. -/
theorem coOneGame_grandValue : coOneGame.grandValue = 1 := by
  simp

/-- Every co-singleton coalition `ℕ \ {n}` has worth `1` in `coOneGame`. -/
@[simp]
theorem coOneGame_compl_singleton (n : ℕ) : coOneGame ⟨{n}ᶜ, Set.mem_univ _⟩ = 1 :=
  coOneGame_of_encard_compl_le_one (by simp)

/-- `coOneGame` is a non-negative TU game. -/
theorem isNonneg_coOneGame : coOneGame.IsNonneg := by
  rw [TUGame.isNonneg_iff]
  intro S
  rw [coOneGame_apply]
  split_ifs <;> norm_num

/-- `coOneGame` is a game without restricted cooperation (`Set.univ` is an algebra of sets). -/
theorem withoutRestrictedCooperation_coOneGame : coOneGame.WithoutRestrictedCooperation :=
  coOneGame.withoutRestrictedCooperation_iff.mpr isSetAlgebra_univ

/-- The $\sigma$-additive core of `coOneGame` is empty: efficiency $\mu(\mathbb{N}) = 1$ and
coalitional rationality $\mu(\mathbb{N} \setminus \{n\}) \ge 1$ force $\mu(\{n\}) \le 0$ for all
$n \in \mathbb{N}$, contradicting countable additivity on $\mathbb{N} = \bigcup_{n \in \mathbb{N}}
\{n\}$. -/
theorem caCore_coOneGame_eq_empty : coOneGame.caCore = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro μ hμ
  rw [TUGame.mem_caCore_iff] at hμ
  rcases hμ with ⟨hσ, hN, hrat⟩
  let h𝒜 := isSetAlgebra_generateSetAlgebra (𝒜 := (Set.univ : Set (Set ℕ)))
  rw [coOneGame_grandValue] at hN
  rw [mem_countablyAdditiveSubmodule_iff, isSigmaAdditiveSetFun_def] at hσ
  have hsing_mem : ∀ n : ℕ, ({n} : Set ℕ) ∈ generateSetAlgebra (Set.univ : Set (Set ℕ)) :=
    fun n ↦ self_subset_generateSetAlgebra (Set.mem_univ _)
  have hsing_nonpos : ∀ n : ℕ, μ ⟨{n}, hsing_mem n⟩ ≤ 0 := by
    intro n
    have hle := hrat ⟨{n}ᶜ, Set.mem_univ _⟩
    rw [coOneGame_compl_singleton] at hle
    have hcompl := hσ.1.apply_compl_eq_sub (hsing_mem n)
    have heq : toFieldHull (⟨{n}ᶜ, Set.mem_univ _⟩ : (Set.univ : Set (Set ℕ))) =
        ⟨({n} : Set ℕ)ᶜ, h𝒜.compl_mem (hsing_mem n)⟩ :=
      Subtype.ext (coe_toFieldHull _)
    rw [heq, hcompl, hN] at hle
    linarith
  have hdisj : Pairwise (Disjoint on fun n : ℕ ↦ ({n} : Set ℕ)) :=
    fun _ _ hmn ↦ Set.disjoint_singleton.mpr hmn
  have hunion_eq : (⋃ n : ℕ, ({n} : Set ℕ)) = Set.univ := by ext x; simp
  have hU_mem : (⋃ n : ℕ, ({n} : Set ℕ)) ∈ generateSetAlgebra (Set.univ : Set (Set ℕ)) :=
    hunion_eq.symm ▸ h𝒜.univ_mem
  have hsum := hσ.2 (fun n ↦ {n}) hsing_mem hdisj hU_mem
  have heqU : (⟨⋃ n : ℕ, ({n} : Set ℕ), hU_mem⟩ :
      generateSetAlgebra (Set.univ : Set (Set ℕ))) = ⟨Set.univ, h𝒜.univ_mem⟩ :=
    Subtype.ext hunion_eq
  rw [heqU, hN] at hsum
  have hnonpos : (1 : ℝ) ≤ 0 := hsum.tsum_eq ▸ tsum_nonpos hsing_nonpos
  linarith

/-- For every cardinal $\kappa \ge \aleph_0$, the $\kappa$-core of `coOneGame` is empty. -/
theorem kappaCore_coOneGame_eq_empty_of_aleph0_le {κ : Cardinal.{v}} (hκ : ℵ₀ ≤ κ) :
    coOneGame.kappaCore κ = ∅ :=
  Set.eq_empty_of_subset (coOneGame.kappaCore_anti hκ)
    (by rw [coOneGame.kappaCore_aleph0_eq_caCore, caCore_coOneGame_eq_empty])

private lemma sum_range_indicator_ge_of_encard_compl_le_one {S : Set ℕ} (hS : Sᶜ.encard ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) - 1 ≤ ∑ i ∈ Finset.range m, S.indicator (fun _ ↦ (1 : ℝ)) i := by
  classical
  let A := (Finset.range m).filter (· ∈ S)
  let B := (Finset.range m).filter (· ∉ S)
  have hB_sub : (B : Set ℕ) ⊆ Sᶜ := fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hB_encard : (B.card : ℕ∞) ≤ 1 := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    exact (Set.encard_le_encard hB_sub).trans hS
  have hB_card : B.card ≤ 1 := WithTop.coe_le_coe.mp hB_encard
  have hdisjAB : Disjoint A B :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunionAB : A ∪ B = Finset.range m := by
    ext i
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    exact ⟨by rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi,
      fun hi ↦ if h : i ∈ S then Or.inl ⟨hi, h⟩ else Or.inr ⟨hi, h⟩⟩
  have hcard_eq : A.card + B.card = m := by
    rw [← Finset.card_union_of_disjoint hdisjAB, hunionAB, Finset.card_range]
  have hA_card : m - 1 ≤ A.card := by omega
  have hsum_eq : ∑ i ∈ Finset.range m, S.indicator (fun _ ↦ (1 : ℝ)) i = (A.card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ S <;> simp [hi]
  rw [hsum_eq]
  have hcast : ((m - 1 : ℕ) : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr hA_card
  rwa [Nat.cast_sub hm, Nat.cast_one] at hcast

private lemma coOneGame_closure_bound {κ : Cardinal.{v}} {z : ℝ}
    (hz : (toWeakDualPair
        (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := (Set.univ : Set (Set ℕ)))))
        (grandIndicator Set.univ), z) ∈ closure (coOneGame.posGameCone κ))
    {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    z < ((m : ℝ) / ((m : ℝ) - 1)) * (1 + ε) + ε := by
  classical
  let 𝒜' : Set (Set ℕ) := Set.univ
  let h𝒜 := isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')
  let Y_star := kappaDualSubmodule κ h𝒜
  let y : ℕ → Y_star := fun i ↦
    ⟨(BoundedCharge.toStrongDual h𝒜 (BoundedCharge.dirac (generateSetAlgebra 𝒜') i) :
        Module.Dual ℝ (SimpleSetFun (generateSetAlgebra 𝒜'))),
      (mem_kappaDualSubmodule_iff κ h𝒜 _).mpr
        ⟨BoundedCharge.dirac (generateSetAlgebra 𝒜') i,
          BoundedCharge.dirac_mem_kappaAdditiveSubmodule κ h𝒜 i, rfl⟩⟩
  let U : Set (WeakBilin (dualPairPairing Y_star) × ℝ) :=
    (⋂ i ∈ Finset.range m,
      {p | |(y i).1 ((toWeakDualPair Y_star).symm p.1) - 1| < ε}) ∩
      {p | |p.2 - z| < ε}
  have hU_nhds : U ∈ 𝓝 (toWeakDualPair Y_star (grandIndicator 𝒜'), z) := by
    refine Filter.inter_mem (Filter.biInter_finset_mem (Finset.range m) |>.mpr fun i _ ↦ ?_) ?_
    · have hcont : Continuous (fun p : WeakBilin (dualPairPairing Y_star) × ℝ ↦
          |(y i).1 ((toWeakDualPair Y_star).symm p.1) - 1|) :=
        continuous_abs.comp
          (((continuous_eval_weakDualPair Y_star (y i)).comp continuous_fst).sub continuous_const)
      refine (hcont.isOpen_preimage _ isOpen_Iio).mem_nhds ?_
      change |BoundedCharge.toStrongDual h𝒜 (BoundedCharge.dirac (generateSetAlgebra 𝒜') i)
        (grandIndicator 𝒜') - 1| < ε
      rw [BoundedCharge.toStrongDual_dirac, coe_grandIndicator_apply, sub_self, abs_zero]
      exact hε
    · have hcont : Continuous (fun p : WeakBilin (dualPairPairing Y_star) × ℝ ↦ |p.2 - z|) :=
        continuous_abs.comp (continuous_snd.sub continuous_const)
      exact (hcont.isOpen_preimage _ isOpen_Iio).mem_nhds (by simp [hε])
  obtain ⟨p, ⟨hpU, hpCone⟩⟩ := mem_closure_iff_nhds.mp hz U hU_nhds
  rw [TUGame.mem_posGameCone_iff] at hpCone
  obtain ⟨w, hw_nn, rfl⟩ := hpCone
  rcases hpU with ⟨hp_dirac, hp_obj⟩
  have h_pt : ∀ i ∈ Finset.range m,
      w.sum (fun S r ↦ r * S.1.indicator (fun _ ↦ (1 : ℝ)) i) < 1 + ε := by
    intro i hi
    have hi' := Set.mem_iInter₂.mp hp_dirac i hi
    change |BoundedCharge.toStrongDual h𝒜 (BoundedCharge.dirac (generateSetAlgebra 𝒜') i)
      (coalitionalLinearMap 𝒜' w) - 1| < ε at hi'
    rw [BoundedCharge.toStrongDual_dirac, coe_coalitionalLinearMap_apply] at hi'
    linarith [(abs_lt.mp hi').2]
  have hz_lt_obj : z - ε < coOneGame.objectiveLinearMap w := by
    change |coOneGame.objectiveLinearMap w - z| < ε at hp_obj
    linarith [(abs_lt.mp hp_obj).1]
  let F := w.support.filter (fun S ↦ S.1ᶜ.encard ≤ 1)
  have hobj_eq : coOneGame.objectiveLinearMap w = ∑ S ∈ F, w S := by
    rw [TUGame.objectiveLinearMap_apply, Finsupp.sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [coOneGame_apply]
    split_ifs <;> ring
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm_cast : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    linarith
  have hdouble : ((m : ℝ) - 1) * (∑ S ∈ F, w S) < (m : ℝ) * (1 + ε) := by
    calc ((m : ℝ) - 1) * (∑ S ∈ F, w S)
      _ = ∑ S ∈ F, w S * ((m : ℝ) - 1) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun S _ ↦ mul_comm _ _
      _ ≤ ∑ S ∈ F, w S * (∑ i ∈ Finset.range m, S.1.indicator (fun _ ↦ (1 : ℝ)) i) := by
          refine Finset.sum_le_sum fun S hSF ↦ mul_le_mul_of_nonneg_left
            (sum_range_indicator_ge_of_encard_compl_le_one (Finset.mem_filter.mp hSF).2
              (by omega)) (hw_nn S)
      _ = ∑ i ∈ Finset.range m, ∑ S ∈ F, w S * S.1.indicator (fun _ ↦ (1 : ℝ)) i := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ i ∈ Finset.range m, ∑ S ∈ w.support, w S * S.1.indicator (fun _ ↦ (1 : ℝ)) i := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ w.support) fun S _ _ ↦
              mul_nonneg (hw_nn S) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) i)
      _ < ∑ _i ∈ Finset.range m, (1 + ε) := by
          refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
            fun i hi ↦ ?_
          simpa [Finsupp.sum] using h_pt i hi
      _ = (m : ℝ) * (1 + ε) := by simp; ring
  have hsum_lt : ∑ S ∈ F, w S < ((m : ℝ) / ((m : ℝ) - 1)) * (1 + ε) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hm1_pos]
    linarith
  linarith [hobj_eq]

/-- `coOneGame` is Schmeidler $\kappa$-balanced for every cardinal $\kappa$ (in particular at
$\kappa = \aleph_0$, even though `coOneGame.caCore = ∅`). -/
theorem isSchmeidlerKappaBalanced_coOneGame (κ : Cardinal.{v}) :
    coOneGame.IsSchmeidlerKappaBalanced κ := by
  rw [TUGame.isSchmeidlerKappaBalanced_iff, coOneGame_grandValue]
  intro z hz
  by_contra! hz_gt
  let δ : ℝ := z - 1
  have hδ : 0 < δ := sub_pos.mpr hz_gt
  let ε : ℝ := δ / 4
  have hε : 0 < ε := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt ((1 + ε) / (δ / 2))
  let m : ℕ := k + 2
  have hm : 2 ≤ m := Nat.le_add_left 2 k
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    linarith
  have hlt := coOneGame_closure_bound hz hm hε
  have hrem_lt : (1 + ε) / ((m : ℝ) - 1) < δ / 2 := by
    rw [div_lt_iff₀ hm1_pos]
    have hk' : 1 + ε < (k : ℝ) * (δ / 2) := (div_lt_iff₀ (half_pos hδ)).mp hk
    have hm1_eq : (m : ℝ) - 1 = (k : ℝ) + 1 := by simp [m]; ring
    rw [hm1_eq]
    nlinarith
  have hrewrite : ((m : ℝ) / ((m : ℝ) - 1)) * (1 + ε) + ε =
      1 + 2 * ε + (1 + ε) / ((m : ℝ) - 1) := by
    have hdiv : (m : ℝ) / ((m : ℝ) - 1) = 1 + 1 / ((m : ℝ) - 1) := by
      field_simp [hm1_pos.ne']
      ring
    rw [hdiv]
    ring
  rw [hrewrite] at hlt
  linarith [show 2 * ε = δ / 2 by simp [ε]; ring, show 1 + δ = z by simp [δ]]

/-- `coOneGame` is Schmeidler balanced. -/
theorem isSchmeidlerBalanced_coOneGame : coOneGame.IsSchmeidlerBalanced :=
  (isSchmeidlerKappaBalanced_coOneGame (ℵ₀ : Cardinal.{0})).isSchmeidlerBalanced

end CoOneGame

/-! ### 2. Explicit unbounded-below balancing sequence refuting `ℵ₀`-balancedness -/

section UnboundedWeightSequence

private lemma finsupp_sum_apply {ι α : Type*} (s : Finset ι) (f : ι → (α →₀ ℝ)) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  simp

private lemma simpleSetFun_coe_sum {N : Type*} {𝒜 : Set (Set N)} {ι : Type*} (s : Finset ι)
    (f : ι → SimpleSetFun 𝒜) (x : N) :
    (∑ i ∈ s, f i).1 x = ∑ i ∈ s, (f i).1 x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j t hjt ih =>
    rw [Finset.sum_insert hjt, Submodule.coe_add, lp.coeFn_add, Pi.add_apply, ih,
      Finset.sum_insert hjt]

/-- Explicit sequence of weights in $\mathbb{R}_*^{(\mathcal{P}(\mathbb{N}))}$ placing weight
`2 - i` on `ℕ` and weight `1` on each `ℕ \ {n}` for `n < i`, witnessing that `coOneGame` is not
$\aleph_0$-balanced. -/
noncomputable def coOneUnboundedWeightSeq (i : ℕ) : (Set.univ : Set (Set ℕ)) →₀ ℝ :=
  Finsupp.single coOneGame.grandCoalition (2 - (i : ℝ)) +
    ∑ n ∈ Finset.range i, Finsupp.single ⟨{n}ᶜ, Set.mem_univ _⟩ 1

/-- Definitional unfolding of `coOneUnboundedWeightSeq`. -/
lemma coOneUnboundedWeightSeq_def (i : ℕ) :
    coOneUnboundedWeightSeq i =
      Finsupp.single coOneGame.grandCoalition (2 - (i : ℝ)) +
        ∑ n ∈ Finset.range i, Finsupp.single ⟨{n}ᶜ, Set.mem_univ _⟩ 1 := by rfl

/-- Every term `coOneUnboundedWeightSeq i` belongs to `coOneGame.starWeightCone`. -/
theorem coOneUnboundedWeightSeq_mem_starWeightCone (i : ℕ) :
    coOneUnboundedWeightSeq i ∈ coOneGame.starWeightCone := by
  rw [coOneUnboundedWeightSeq_def]
  exact coOneGame.starWeightCone.add_mem
    (coOneGame.single_grandCoalition_mem_starWeightCone (2 - (i : ℝ)))
    (coOneGame.starWeightCone.toAddSubmonoid.sum_mem fun n _ ↦
      coOneGame.single_mem_starWeightCone_of_nonneg ⟨{n}ᶜ, Set.mem_univ _⟩ zero_le_one)

/-- The grand-coalition coordinate of `coOneUnboundedWeightSeq i` equals `2 - i`. -/
@[simp]
theorem coOneUnboundedWeightSeq_grandCoalition (i : ℕ) :
    coOneUnboundedWeightSeq i coOneGame.grandCoalition = 2 - (i : ℝ) := by
  rw [coOneUnboundedWeightSeq_def, Finsupp.add_apply, Finsupp.single_eq_same, finsupp_sum_apply]
  have hzero : (∑ n ∈ Finset.range i,
      (Finsupp.single (⟨{n}ᶜ, Set.mem_univ _⟩ : (Set.univ : Set (Set ℕ))) (1 : ℝ))
        coOneGame.grandCoalition) = 0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hne : (⟨{n}ᶜ, Set.mem_univ _⟩ : (Set.univ : Set (Set ℕ))) ≠ coOneGame.grandCoalition := by
      intro h
      have hset : ({n}ᶜ : Set ℕ) = Set.univ :=
        (congrArg Subtype.val h).trans coOneGame.coe_grandCoalition
      have hn : n ∈ ({n}ᶜ : Set ℕ) := hset.symm ▸ Set.mem_univ n
      exact hn (Set.mem_singleton n)
    exact Finsupp.single_apply_eq_zero.mpr fun h ↦ (hne h.symm).elim
  rw [hzero, add_zero]

/-- The grand-coalition weights of `coOneUnboundedWeightSeq` diverge to `⊥ = -∞` in `EReal`. -/
theorem liminf_coOneUnboundedWeightSeq_grandCoalition :
    Filter.liminf (fun i : ℕ ↦ (coOneUnboundedWeightSeq i coOneGame.grandCoalition : EReal))
      atTop = ⊥ := by
  simp_rw [coOneUnboundedWeightSeq_grandCoalition]
  rw [Filter.liminf_eq, eq_bot_iff, sSup_le_iff]
  intro a ha
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ha
  by_contra ha_nle
  have ha_ne_bot : a ≠ ⊥ := fun h ↦ ha_nle (h ▸ le_rfl)
  have ha_lt_top : a < ⊤ :=
    (hM M le_rfl).trans_lt (EReal.coe_lt_top (2 - (M : ℝ)))
  have ha_coe : (a.toReal : EReal) = a := EReal.coe_toReal ha_lt_top.ne ha_ne_bot
  obtain ⟨k, hk⟩ := exists_nat_gt (2 - a.toReal)
  have hle := hM (max M k) (le_max_left M k)
  rw [← ha_coe, EReal.coe_le_coe_iff] at hle
  have hk_le : (k : ℝ) ≤ ((max M k : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right M k)
  linarith

/-- Image of `coOneUnboundedWeightSeq i` under `coalitionalLinearMap`:
$A(\lambda^i) = 2\chi_{\mathbb{N}} - \chi_{\{0, \ldots, i - 1\}}$. -/
theorem coalitionalLinearMap_coOneUnboundedWeightSeq (i : ℕ) :
    coalitionalLinearMap Set.univ (coOneUnboundedWeightSeq i) =
      (2 : ℝ) • grandIndicator Set.univ -
        SimpleSetFun.indicator (generateSetAlgebra (Set.univ : Set (Set ℕ)))
          ⟨(Finset.range i : Set ℕ), self_subset_generateSetAlgebra (Set.mem_univ _)⟩ := by
  apply Subtype.ext
  apply lp.ext
  ext x
  rw [coOneUnboundedWeightSeq_def, map_add, map_sum]
  have h_lhs : ((coalitionalLinearMap Set.univ
        (Finsupp.single coOneGame.grandCoalition (2 - (i : ℝ))) +
      ∑ n ∈ Finset.range i, coalitionalLinearMap Set.univ
        (Finsupp.single ⟨{n}ᶜ, Set.mem_univ _⟩ (1 : ℝ))).1 x) =
      (2 - (i : ℝ)) + ∑ n ∈ Finset.range i, ({n}ᶜ : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) x := by
    rw [Submodule.coe_add, lp.coeFn_add, Pi.add_apply, simpleSetFun_coe_sum,
      coalitionalLinearMap_single, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      SimpleSetFun.indicator_apply]
    simp only [TUGame.toFieldHull_grandCoalition, Set.indicator_univ, mul_one,
      coalitionalLinearMap_single, one_smul]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [SimpleSetFun.indicator_apply, coe_toFieldHull]
  have h_rhs : (((2 : ℝ) • grandIndicator Set.univ -
      SimpleSetFun.indicator (generateSetAlgebra (Set.univ : Set (Set ℕ)))
        ⟨(Finset.range i : Set ℕ), self_subset_generateSetAlgebra (Set.mem_univ _)⟩).1 x) =
      2 - (Finset.range i : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) x := by
    rw [Submodule.coe_sub, lp.coeFn_sub, Pi.sub_apply, Submodule.coe_smul, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, coe_grandIndicator_apply, mul_one, SimpleSetFun.indicator_apply]
  rw [h_lhs, h_rhs]
  have h_term : ∀ n : ℕ, ({n}ᶜ : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) x =
      1 - if x = n then (1 : ℝ) else 0 := by
    intro n
    by_cases hxn : x = n <;> simp [hxn]
  simp_rw [h_term, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one,
    Finset.sum_ite_eq]
  by_cases hx : x < i <;> simp [Finset.mem_range, Set.mem_Iio, hx]

/-- Weak convergence $A(\lambda^i) \xrightarrow{w} \chi_{\mathbb{N}}$ in
`SimpleSetFun (generateSetAlgebra Set.univ)` with respect to
`kappaDualSubmodule ℵ₀ isSetAlgebra_generateSetAlgebra`. -/
theorem tendsto_coalitionalLinearMap_coOneUnboundedWeightSeq :
    Tendsto (fun i : ℕ ↦ toWeakDualPair
        (kappaDualSubmodule (ℵ₀ : Cardinal.{v})
          (isSetAlgebra_generateSetAlgebra (𝒜 := (Set.univ : Set (Set ℕ)))))
        (coalitionalLinearMap Set.univ (coOneUnboundedWeightSeq i)))
      atTop
      (𝓝 (toWeakDualPair
        (kappaDualSubmodule (ℵ₀ : Cardinal.{v})
          (isSetAlgebra_generateSetAlgebra (𝒜 := (Set.univ : Set (Set ℕ)))))
        (grandIndicator Set.univ))) := by
  let 𝒜' : Set (Set ℕ) := Set.univ
  let h𝒜 := isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')
  let Y_star := kappaDualSubmodule (ℵ₀ : Cardinal.{v}) h𝒜
  have hdp : IsDualPair Y_star :=
    isDualPair_iff_separatingLeft.mpr (separatingLeft_kappaDualSubmodule (ℵ₀ : Cardinal.{v}) h𝒜)
  rw [tendsto_toWeakDualPair_iff_forall_mem hdp]
  intro y hy
  obtain ⟨μ, hμ, rfl⟩ := (mem_kappaDualSubmodule_iff (ℵ₀ : Cardinal.{v}) h𝒜 y).mp hy
  rw [mem_kappaAdditiveSubmodule_iff, isKappaAdditive_iff] at hμ
  let I := ULift.{v} ℕ
  let instPreI : Preorder I := Preorder.lift ULift.down
  have hdirI : IsDirected I (· ≤ ·) :=
    ⟨fun a b ↦ ⟨ULift.up (max a.down b.down), le_max_left _ _, le_max_right _ _⟩⟩
  have hneI : Nonempty I := ⟨ULift.up 0⟩
  have hcardI : #I ≤ (ℵ₀ : Cardinal.{v}) := by rw [Cardinal.mk_uLift]; simp
  let R : ℕ → generateSetAlgebra 𝒜' := fun i ↦
    ⟨(Finset.range i : Set ℕ), self_subset_generateSetAlgebra (Set.mem_univ _)⟩
  have hunion : (⋃ k : I, (R k.down : Set ℕ)) = Set.univ := by
    ext x
    simp only [R, Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, Set.mem_univ, iff_true]
    exact ⟨ULift.up (x + 1), Nat.lt_succ_self x⟩
  have ht_lift := @hμ.2.2 ⟨Set.univ, h𝒜.univ_mem⟩ I instPreI hdirI hneI hcardI
    (fun k ↦ R k.down) (fun _ _ hle ↦ Finset.coe_subset.mpr (Finset.range_mono hle)) hunion
  have hup : Tendsto (ULift.up : ℕ → I) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b.down, fun _ ha ↦ ha⟩
  have ht_range : Tendsto (fun i : ℕ ↦ μ (R i)) atTop (𝓝 (μ ⟨Set.univ, h𝒜.univ_mem⟩)) :=
    ht_lift.comp hup
  have heval : ∀ i : ℕ,
      (BoundedCharge.toStrongDual h𝒜 μ : Module.Dual ℝ _)
        (coalitionalLinearMap Set.univ (coOneUnboundedWeightSeq i)) =
        2 * μ ⟨Set.univ, h𝒜.univ_mem⟩ - μ (R i) := by
    intro i
    change BoundedCharge.toStrongDual h𝒜 μ
      (coalitionalLinearMap Set.univ (coOneUnboundedWeightSeq i)) = _
    rw [coalitionalLinearMap_coOneUnboundedWeightSeq, map_sub, map_smul, smul_eq_mul,
      toStrongDual_grandIndicator, BoundedCharge.toStrongDual_indicator]
  simp_rw [heval]
  change Tendsto (fun i : ℕ ↦ 2 * μ ⟨Set.univ, h𝒜.univ_mem⟩ - μ (R i)) atTop
    (𝓝 (BoundedCharge.toStrongDual h𝒜 μ (grandIndicator Set.univ)))
  rw [toStrongDual_grandIndicator]
  simpa [two_mul] using (tendsto_const_nhds (x := 2 * μ ⟨Set.univ, h𝒜.univ_mem⟩)).sub ht_range

/-- Every term `coOneUnboundedWeightSeq i` achieves coalitional objective value `2 > 1`. -/
@[simp]
theorem objectiveLinearMap_coOneUnboundedWeightSeq (i : ℕ) :
    coOneGame.objectiveLinearMap (coOneUnboundedWeightSeq i) = 2 := by
  rw [coOneUnboundedWeightSeq_def, map_add, map_sum, TUGame.objectiveLinearMap_single,
    ← coOneGame.grandValue_def, coOneGame_grandValue, mul_one]
  have hsum : (∑ n ∈ Finset.range i,
      coOneGame.objectiveLinearMap (Finsupp.single ⟨{n}ᶜ, Set.mem_univ _⟩ (1 : ℝ))) = (i : ℝ) := by
    simp [TUGame.objectiveLinearMap_single]
  rw [hsum]
  ring

/-- The pair $(\chi_{\mathbb{N}}, 2)$ belongs to the closure of `coOneGame.gameCone ℵ₀`. -/
theorem grandPair_two_mem_closure_gameCone_coOneGame :
    (toWeakDualPair
        (kappaDualSubmodule (ℵ₀ : Cardinal.{v})
          (isSetAlgebra_generateSetAlgebra (𝒜 := (Set.univ : Set (Set ℕ)))))
        (grandIndicator Set.univ),
      (2 : ℝ)) ∈ closure (coOneGame.gameCone (ℵ₀ : Cardinal.{v})) := by
  refine mem_closure_of_tendsto
    (tendsto_coalitionalLinearMap_coOneUnboundedWeightSeq.prodMk_nhds ?_)
    (Filter.Eventually.of_forall fun i ↦ (coOneGame.mem_gameCone_iff _).mpr
      ⟨coOneUnboundedWeightSeq i, coOneUnboundedWeightSeq_mem_starWeightCone i, rfl, rfl⟩)
  simp_rw [objectiveLinearMap_coOneUnboundedWeightSeq]
  exact tendsto_const_nhds

/-- `coOneGame` is not $\aleph_0$-balanced (even though it is Schmeidler $\kappa$-balanced for
every cardinal $\kappa$). -/
theorem not_isKappaBalanced_aleph0_coOneGame :
    ¬ coOneGame.IsKappaBalanced (ℵ₀ : Cardinal.{v}) := by
  intro hbal
  have hle := (coOneGame.isKappaBalanced_iff (ℵ₀ : Cardinal.{v})).mp hbal 2
    grandPair_two_mem_closure_gameCone_coOneGame
  linarith [coOneGame_grandValue]

/-- For any Schmeidler $\kappa$-balanced game `v`, every nonempty right-directed net `lam` in
`v.starWeightCone` weakly balancing `grandIndicator 𝒜'` whose objective values converge to
`z > v.grandValue` must have grand-coalition weights unbounded below (`liminf = ⊥`). -/
theorem TUGame.liminf_grandCoalition_eq_bot_of_gt_grandValue {N : Type u} {𝒜' : Set (Set N)}
    {v : TUGame 𝒜'} {κ : Cardinal.{v}} (hv : v.IsSchmeidlerKappaBalanced κ)
    {J : Type*} [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J] {lam : J → (𝒜' →₀ ℝ)}
    (hstar : ∀ j, lam j ∈ v.starWeightCone)
    (hA : Tendsto (fun j ↦ toWeakDualPair
        (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
        (coalitionalLinearMap 𝒜' (lam j))) atTop
      (𝓝 (toWeakDualPair
        (kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜')))
        (grandIndicator 𝒜'))))
    {z : ℝ} (hc : Tendsto (fun j ↦ v.objectiveLinearMap (lam j)) atTop (𝓝 z))
    (hz : v.grandValue < z) :
    Filter.liminf (fun j ↦ (lam j v.grandCoalition : EReal)) atTop = ⊥ := by
  by_contra hne_bot
  have hbot_lt : (⊥ : EReal) <
      Filter.liminf (fun j ↦ (lam j v.grandCoalition : EReal)) atTop :=
    bot_lt_iff_ne_bot.mpr hne_bot
  rw [Filter.liminf_eq] at hbot_lt
  obtain ⟨a, ha_ev, ha_gt⟩ := lt_sSup_iff.mp hbot_lt
  obtain ⟨B, hB_ev⟩ : ∃ B : ℝ, ∀ᶠ j in atTop, B ≤ lam j v.grandCoalition := by
    by_cases ha_top : a = ⊤
    · refine ⟨0, ?_⟩
      filter_upwards [ha_ev] with j hj
      exact (EReal.coe_ne_top _ (top_le_iff.mp (ha_top ▸ hj))).elim
    · refine ⟨a.toReal, ?_⟩
      have ha_coe : (a.toReal : EReal) = a := EReal.coe_toReal ha_top ha_gt.ne'
      filter_upwards [ha_ev] with j hj
      exact EReal.coe_le_coe_iff.mp (ha_coe ▸ hj)
  let Y_star := kappaDualSubmodule κ (isSetAlgebra_generateSetAlgebra (𝒜 := 𝒜'))
  let p₀ : WeakBilin (dualPairPairing Y_star) × ℝ :=
    (toWeakDualPair Y_star (grandIndicator 𝒜'), z)
  let I : Type u := {U : Set (WeakBilin (dualPairPairing Y_star) × ℝ) // U ∈ 𝓝 p₀}
  let instPreI : Preorder I := Preorder.lift (fun U : I ↦ OrderDual.toDual U.1)
  have instDirI : IsDirected I instPreI.le := ⟨fun U V ↦
    ⟨⟨U.1 ∩ V.1, Filter.inter_mem U.2 V.2⟩, Set.inter_subset_left, Set.inter_subset_right⟩⟩
  have instNeI : Nonempty I := ⟨⟨Set.univ, Filter.univ_mem⟩⟩
  have hprod : Tendsto (fun j ↦
      (toWeakDualPair Y_star (coalitionalLinearMap 𝒜' (lam j)), v.objectiveLinearMap (lam j)))
      atTop (𝓝 p₀) := hA.prodMk_nhds hc
  have hex : ∀ U : I, ∃ j : J, B ≤ lam j v.grandCoalition ∧
      (toWeakDualPair Y_star (coalitionalLinearMap 𝒜' (lam j)),
        v.objectiveLinearMap (lam j)) ∈ U.1 :=
    fun U ↦ (hB_ev.and (hprod U.2)).exists
  choose idx hidx_B hidx_U using hex
  have hprod_I : Tendsto (fun U : I ↦
      (toWeakDualPair Y_star (coalitionalLinearMap 𝒜' (lam (idx U))),
        v.objectiveLinearMap (lam (idx U)))) atTop (𝓝 p₀) :=
    Filter.tendsto_def.mpr fun V hV ↦
      Filter.mem_atTop_sets.mpr ⟨⟨V, hV⟩, fun U hUV ↦ hUV (hidx_U U)⟩
  have hz_mem : z ∈ v.boundedBelowGrandNetFiber κ := by
    rw [TUGame.boundedBelowGrandNetFiber_def]
    refine ⟨I, instPreI, instDirI, instNeI, fun U ↦ lam (idx U), fun U ↦ hstar (idx U),
      (continuous_fst.tendsto p₀).comp hprod_I, (continuous_snd.tendsto p₀).comp hprod_I, ?_⟩
    have hB_le : (B : EReal) ≤
        Filter.liminf (fun U : I ↦ (lam (idx U) v.grandCoalition : EReal)) atTop := by
      rw [Filter.liminf_eq]
      exact le_sSup (Filter.Eventually.of_forall fun U ↦ EReal.coe_le_coe_iff.mpr (hidx_B U))
    exact (EReal.bot_lt_coe B).trans_le hB_le
  have hle := (v.isSchmeidlerKappaBalanced_iff_forall_boundedBelowGrandNetFiber κ).mp hv z hz_mem
  linarith

/-- Any right-directed net in `coOneGame.starWeightCone` weakly balancing `grandIndicator Set.univ`
with objective limit `z > 1` necessarily satisfies `liminf λ^j_ℕ = ⊥`. -/
theorem liminf_grandCoalition_eq_bot_coOneGame {κ : Cardinal.{v}}
    {J : Type*} [Preorder J] [IsDirected J (· ≤ ·)] [Nonempty J]
    {lam : J → ((Set.univ : Set (Set ℕ)) →₀ ℝ)}
    (hstar : ∀ j, lam j ∈ coOneGame.starWeightCone)
    (hA : Tendsto (fun j ↦ toWeakDualPair
        (kappaDualSubmodule κ
          (isSetAlgebra_generateSetAlgebra (𝒜 := (Set.univ : Set (Set ℕ)))))
        (coalitionalLinearMap Set.univ (lam j))) atTop
      (𝓝 (toWeakDualPair
        (kappaDualSubmodule κ
          (isSetAlgebra_generateSetAlgebra (𝒜 := (Set.univ : Set (Set ℕ)))))
        (grandIndicator Set.univ))))
    {z : ℝ} (hc : Tendsto (fun j ↦ coOneGame.objectiveLinearMap (lam j)) atTop (𝓝 z))
    (hz : 1 < z) :
    Filter.liminf (fun j ↦ (lam j coOneGame.grandCoalition : EReal)) atTop = ⊥ :=
  coOneGame.liminf_grandCoalition_eq_bot_of_gt_grandValue (isSchmeidlerKappaBalanced_coOneGame κ)
    hstar hA hc (coOneGame_grandValue.symm ▸ hz)

end UnboundedWeightSequence

end Papers.arxiv_2211_05843
