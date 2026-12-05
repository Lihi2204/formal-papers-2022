module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wan, Xin Yao, Hua Sun, Mingyue Ji,
   Giuseppe Caire, "On the Information Theoretic Secure Aggregation With Uncoded Groupwise
   Keys", arXiv:2204.11364, https://arxiv.org/abs/2204.11364, DOI:
   https://doi.org/10.1109/tit.2024.3422087. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11364.MonotonicityAndRates

/-!
# Converse Bounds for Secure Aggregation with Uncoded Groupwise Keys

Information-theoretic converse bounds for `(K, U, S)` secure aggregation with uncoded groupwise
keys over a finite field `F` (`arXiv:2204.11364`):
- Helpers: `condEntQ_add_comp_right`, `condEntQ_sum_inputs_erase`, `mutQ_input_round1Msg_eq_zero`,
  `condEntQ_input_round1Msg_eq`.
- Baseline converse (`1 ≤ U ≤ K - 1`): `converse_round1Rate_ge_one`,
  `converse_round2Rate_ge_inv`, `achievable_converse`, `capacityRegion_subset_converse`.
- Impossibility (`S = 1`, `1 ≤ U ≤ K - 1`): `not_isFeasible_of_s_eq_one`,
  `capacityRegion_eq_empty_of_s_eq_one`.
- Subregion converse (`1 ≤ U`, `2 ≤ S ≤ K - U`): `subregion_round1Rate_ge`,
  `capacityRegion_subset_subregion`, `capacityRegion_ssubset_of_le_sub`.

## Source correspondence

- `secure_aggregation_with_groupwise_keys_v7.tex`:
  - Section II (`\label{lem:converse}`, `\eqref{eq:converse from litterature}`): baseline converse.
  - Section III (`\label{thm:subregion}`, `\eqref{eq:converse of R1}`) and Appendices A–B:
    impossibility & subregion.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2204_11364

universe u w x y

/-! ### 1. Conditional entropy, decoding, and round-1 independence helpers -/

section Helpers

private def keyPairSplitEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → Type*)
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (β : Type*) [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {A B C : Finset ι} (hAB : Disjoint A B) (hC : ∀ i, i ∈ C ↔ i ∈ A ∨ i ∈ B) :
    ((Π i : ↥A, α i.1) × (β × (Π i : ↥B, α i.1))) ≃ᵐ (β × (Π i : ↥C, α i.1)) where
  toFun p := (p.2.1, fun i ↦
    if h : i.1 ∈ A then p.1 ⟨i.1, h⟩ else p.2.2 ⟨i.1, ((hC i.1).mp i.2).resolve_left h⟩)
  invFun q := (fun i ↦ q.2 ⟨i.1, (hC i.1).mpr (Or.inl i.2)⟩,
    (q.1, fun i ↦ q.2 ⟨i.1, (hC i.1).mpr (Or.inr i.2)⟩))
  left_inv _ := Prod.ext
    (funext fun i ↦ by dsimp; split_ifs with h <;> first | rfl | exact (h i.2).elim)
    (Prod.ext rfl (funext fun i ↦ by
      dsimp; split_ifs with h <;> first | exact (Finset.disjoint_right.mp hAB i.2 h).elim | rfl))
  right_inv _ := Prod.ext rfl (funext fun _ ↦ by dsimp; split_ifs <;> rfl)
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

private def piThreeEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → Type*)
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {A B C D : Finset ι} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hD : ∀ i, i ∈ D ↔ i ∈ A ∨ i ∈ B ∨ i ∈ C) :
    (((Π i : ↥A, α i.1) × (Π i : ↥B, α i.1)) × (Π i : ↥C, α i.1)) ≃ᵐ (Π i : ↥D, α i.1) where
  toFun p i := if h1 : i.1 ∈ A then p.1.1 ⟨i.1, h1⟩ else if h2 : i.1 ∈ B then p.1.2 ⟨i.1, h2⟩
    else p.2 ⟨i.1, (((hD i.1).mp i.2).resolve_left h1).resolve_left h2⟩
  invFun z := ((fun i ↦ z ⟨i.1, (hD i.1).mpr (Or.inl i.2)⟩,
    fun i ↦ z ⟨i.1, (hD i.1).mpr (Or.inr (Or.inl i.2))⟩),
    fun i ↦ z ⟨i.1, (hD i.1).mpr (Or.inr (Or.inr i.2))⟩)
  left_inv _ := Prod.ext (Prod.ext
    (funext fun i ↦ by dsimp; split_ifs with h1 <;> first | rfl | exact (h1 i.2).elim)
    (funext fun i ↦ by
      dsimp; split_ifs with h1 h2
      · exact (Finset.disjoint_right.mp hAB i.2 h1).elim
      · rfl
      · exact (h2 i.2).elim))
    (funext fun i ↦ by
      dsimp; split_ifs with h1 h2
      · exact (Finset.disjoint_right.mp hAC i.2 h1).elim
      · exact (Finset.disjoint_right.mp hBC i.2 h2).elim
      · rfl)
  right_inv _ := funext fun _ ↦ by dsimp; split_ifs <;> rfl
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

private def keyPairThreeEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → Type*)
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (β : Type*) [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {A B C D : Finset ι} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hD : ∀ i, i ∈ D ↔ i ∈ A ∨ i ∈ B ∨ i ∈ C) :
    (((Π i : ↥A, α i.1) × (Π i : ↥B, α i.1)) × (β × (Π i : ↥C, α i.1))) ≃ᵐ
      (β × (Π i : ↥D, α i.1)) where
  toFun p := (p.2.1, fun i ↦
    if h1 : i.1 ∈ A then p.1.1 ⟨i.1, h1⟩ else if h2 : i.1 ∈ B then p.1.2 ⟨i.1, h2⟩
    else p.2.2 ⟨i.1, (((hD i.1).mp i.2).resolve_left h1).resolve_left h2⟩)
  invFun q := ((fun i ↦ q.2 ⟨i.1, (hD i.1).mpr (Or.inl i.2)⟩,
    fun i ↦ q.2 ⟨i.1, (hD i.1).mpr (Or.inr (Or.inl i.2))⟩),
    (q.1, fun i ↦ q.2 ⟨i.1, (hD i.1).mpr (Or.inr (Or.inr i.2))⟩))
  left_inv _ := Prod.ext (Prod.ext
    (funext fun i ↦ by dsimp; split_ifs with h1 <;> first | rfl | exact (h1 i.2).elim)
    (funext fun i ↦ by
      dsimp; split_ifs with h1 h2
      · exact (Finset.disjoint_right.mp hAB i.2 h1).elim
      · rfl
      · exact (h2 i.2).elim))
    (Prod.ext rfl (funext fun i ↦ by
      dsimp; split_ifs with h1 h2
      · exact (Finset.disjoint_right.mp hAC i.2 h1).elim
      · exact (Finset.disjoint_right.mp hBC i.2 h2).elim
      · rfl))
  right_inv _ := Prod.ext rfl (funext fun _ ↦ by dsimp; split_ifs <;> rfl)
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

private def prodEmptyPiEquiv {α ι : Type*} [MeasurableSpace α]
    (β : ι → Type*) [∀ i, MeasurableSpace (β i)] :
    (α × (Π i : ↥(∅ : Finset ι), β i.1)) ≃ᵐ α where
  toFun p := p.1
  invFun a := (a, fun i ↦ False.elim (Finset.notMem_empty i.1 i.2))
  left_inv _ := Prod.ext rfl (funext fun i ↦ False.elim (Finset.notMem_empty i.1 i.2))
  right_inv _ := rfl
  measurable_toFun := measurable_fst
  measurable_invFun := measurable_id.prodMk (Measurable.of_eval fun i ↦
    False.elim (Finset.notMem_empty i.1 i.2))

private def piUnivEquiv {ι : Type*} [Fintype ι] (α : ι → Type*)
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)] :
    (Π i : ↥(Finset.univ : Finset ι), α i.1) ≃ᵐ (Π i : ι, α i) where
  toFun z i := z ⟨i, Finset.mem_univ i⟩
  invFun z i := z i.1
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

private lemma cast_round1Msg {F : Type u} {K U S L : ℕ}
    (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L)
    {j k : Fin K} (h : j = k) (ω : scheme.Ω) :
    cast (congrArg scheme.round1Space h.symm) (round1Msg scheme k ω) = round1Msg scheme j ω := by
  cases h; rfl

/-- Translation invariance of conditional entropy: shifting the target variable by a measurable
function of the conditioning variable preserves `condEntQ`. -/
theorem condEntQ_add_comp_right {F : Type u} [Fintype F]
    {Ω G Y : Type*} [MeasurableSpace Ω]
    [AddCommGroup G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → G} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (g : Y → G) :
    condEntQ F (fun ω ↦ U ω + g (V ω)) V P = condEntQ F U V P := by
  let e : G × Y ≃ᵐ G × Y :=
    { toFun := fun p ↦ (p.1 + g p.2, p.2)
      invFun := fun p ↦ (p.1 - g p.2, p.2)
      left_inv := fun ⟨x, y⟩ ↦ Prod.ext (add_sub_cancel_right x (g y)) rfl
      right_inv := fun ⟨x, y⟩ ↦ Prod.ext (sub_add_cancel x (g y)) rfl
      measurable_toFun := measurable_of_finite _
      measurable_invFun := measurable_of_finite _ }
  have hcomp : (fun ω ↦ (U ω + g (V ω), V ω)) = e ∘ fun ω ↦ (U ω, V ω) := rfl
  have h1 := entQ_prod_eq_right F
    (show AEMeasurable (fun ω ↦ U ω + g (V ω)) P from
      (measurable_fst.comp e.measurable).comp_aemeasurable (hU.prodMk hV)) hV
  have h2 := entQ_prod_eq_right F hU hV
  have h3 : entQ F (fun ω ↦ (U ω + g (V ω), V ω)) P = entQ F (fun ω ↦ (U ω, V ω)) P := by
    rw [hcomp, entQ_comp_equiv F e (hU.prodMk hV)]
  linarith

/-- Conditional entropy of `∑ j ∈ s, W_j` given a variable `V` determining `(W_j : j ∈ s \ {k})`
equals the conditional entropy of `W_k` given `V`. -/
theorem condEntQ_sum_inputs_erase {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S L : ℕ} {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hmeas : IsMeasurableScheme scheme) {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {V : scheme.Ω → Y} (hV : AEMeasurable V scheme.measure)
    {s : Finset (Fin K)} {k : Fin K} (hk : k ∈ s) (g : Y → Fin L → F)
    (hg : ∀ ω, (∑ j ∈ s.erase k, scheme.input j ω) = g (V ω)) :
    condEntQ F (fun ω ↦ ∑ j ∈ s, scheme.input j ω) V scheme.measure =
      condEntQ F (scheme.input k) V scheme.measure := by
  let _ := measurableSingletonClass_field hmeas
  let _ := isProbabilityMeasure_of_isMeasurableScheme hmeas
  have hfun : (fun ω ↦ ∑ j ∈ s, scheme.input j ω) = fun ω ↦ scheme.input k ω + g (V ω) :=
    funext fun ω ↦ by rw [← Finset.add_sum_erase s (fun j ↦ scheme.input j ω) hk, hg ω]
  rw [hfun]
  exact condEntQ_add_comp_right (aemeasurable_input hmeas k) hV g

private lemma condEntQ_input_eq_zero_of_decodable
    {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S L : ℕ} {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hmeas : IsMeasurableScheme scheme) (hdec : IsDecodable scheme)
    {U₁ : ActiveFirstRoundSets K U} {U₂ : ActiveSecondRoundSets K U U₁}
    {k : Fin K} (hkU₁ : k ∈ U₁.1) (hU₂_eq : U₁.1.erase k = U₂.1)
    {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {C : scheme.Ω → Y} (hC : AEMeasurable C scheme.measure)
    (getX : Y → scheme.round1Space k) (hgetX : ∀ ω, getX (C ω) = round1Msg scheme k ω)
    (getW : Y → ↥U₂.1 → Fin L → F) (hgetW : ∀ ω j, getW (C ω) j = scheme.input j.1 ω)
    (getZ : Y → ∀ (j : ↥U₂.1) (V : UserKeySubset K S j.1), scheme.keySpace V.1)
    (hgetZ : ∀ ω j V, getZ (C ω) j V = scheme.key V.1 ω) :
    condEntQ F (scheme.input k) C scheme.measure = 0 := by
  let _ := measurableSingletonClass_field hmeas
  let _ := isProbabilityMeasure_of_isMeasurableScheme hmeas
  let _ := measurableSingletonClass_round1Space hmeas
  let _ := measurableSingletonClass_round2Space hmeas
  let decMap : Y → ((Π j : ↥U₁.1, scheme.round1Space j.1) ×
      (Π j : ↥U₂.1, scheme.round2Space U₁ ⟨j.1, U₂.2.1 j.2⟩)) := fun y ↦
    (fun j ↦ if hj : j.1 = k then cast (congrArg scheme.round1Space hj.symm) (getX y)
      else let j' : ↥U₂.1 := ⟨j.1, hU₂_eq ▸ Finset.mem_erase.mpr ⟨hj, j.2⟩⟩
        scheme.round1Enc j.1 (getW y j') (getZ y j'),
    fun j ↦ scheme.round2Enc U₁ ⟨j.1, U₂.2.1 j.2⟩ (getW y j) (getZ y j))
  have hdec_eq : (fun ω ↦ (fun j : ↥U₁.1 ↦ round1Msg scheme j.1 ω,
      fun j : ↥U₂.1 ↦ round2Msg scheme U₁ ⟨j.1, U₂.2.1 j.2⟩ ω)) = decMap ∘ C := by
    funext ω; refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · dsimp [decMap]; split_ifs with hj
      · rw [hgetX ω, cast_round1Msg scheme hj ω]
      · rw [round1Msg_def, hgetW]
        exact congrArg (scheme.round1Enc j.1 _)
          (funext fun V ↦ (hgetZ ω ⟨j.1, hU₂_eq ▸ Finset.mem_erase.mpr ⟨hj, j.2⟩⟩ V).symm)
    · dsimp [decMap]; rw [round2Msg_def, hgetW]
      exact congrArg (scheme.round2Enc U₁ ⟨j.1, U₂.2.1 j.2⟩ _) (funext fun V ↦ (hgetZ ω j V).symm)
  have hdp := condEntQ_le_comp_right F (aemeasurable_finset_sum_input hmeas U₁.1) hC
    (measurable_of_finite decMap)
  rw [← hdec_eq, (isDecodable_iff scheme).mp hdec U₁ U₂] at hdp
  have hsum_zero : condEntQ F (fun ω ↦ ∑ j ∈ U₁.1, scheme.input j ω) C scheme.measure = 0 :=
    le_antisymm hdp (condEntQ_nonneg F _ _ _)
  have hg : ∀ ω, (∑ j ∈ U₁.1.erase k, scheme.input j ω) = ∑ j : ↥U₂.1, getW (C ω) j := fun ω ↦ by
    simp_rw [hgetW]; rw [hU₂_eq]; exact (Finset.sum_coe_sort U₂.1 (fun j ↦ scheme.input j ω)).symm
  rwa [← condEntQ_sum_inputs_erase hmeas hC hkU₁ (fun y ↦ ∑ j : ↥U₂.1, getW y j) hg]

private lemma indepFun_user_key_input_partition
    {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S L : ℕ} {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hmeas : IsMeasurableScheme scheme) (hind : HasIndependentKeys scheme) (k : Fin K) :
    (fun ω ↦ (scheme.input k ω, fun V : UserKeySubset K S k ↦ scheme.key V.1 ω)) ⟂ᵢ[scheme.measure]
      (fun ω ↦ (fun j : { j : Fin K // j ≠ k } ↦ scheme.input j.1 ω,
        fun V : { V : GroupSubset K S // k ∉ V.1 } ↦ scheme.key V.1 ω)) := by
  let _ := measurableSingletonClass_field hmeas
  let _ := measurableSingletonClass_keySpace hmeas
  let sK₁ : Finset (GroupSubset K S) := Finset.univ.filter fun V ↦ k ∈ V.1
  let sK₂ : Finset (GroupSubset K S) := Finset.univ.filter fun V ↦ k ∉ V.1
  have hdisjK : Disjoint sK₁ sK₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hblk := indepFun_user_blocks hmeas hind (sK₁ := sK₁) (sK₂ := sK₂)
    (sW₁ := {k}) (sW₂ := Finset.univ.erase k) hdisjK (by simp)
  let f1 : ((Π V : ↥sK₁, scheme.keySpace V.1) × (↥({k} : Finset (Fin K)) → Fin L → F)) →
      ((Fin L → F) × (Π V : UserKeySubset K S k, scheme.keySpace V.1)) := fun p ↦
    (p.2 ⟨k, Finset.mem_singleton_self k⟩,
      fun V ↦ p.1 ⟨V.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, V.2⟩⟩)
  let f2 : ((Π V : ↥sK₂, scheme.keySpace V.1) ×
      (↥(Finset.univ.erase k : Finset (Fin K)) → Fin L → F)) →
      (({ j : Fin K // j ≠ k } → Fin L → F) ×
        (Π V : { V : GroupSubset K S // k ∉ V.1 }, scheme.keySpace V.1)) := fun p ↦
    (fun j ↦ p.2 ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩⟩,
      fun V ↦ p.1 ⟨V.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, V.2⟩⟩)
  exact hblk.comp (measurable_of_finite f1) (measurable_of_finite f2)

/-- Under feasibility and `U ≤ K - 1`, each user's first-round message `X_k` has zero mutual
information with its own input vector `W_k`. -/
theorem mutQ_input_round1Msg_eq_zero {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S L : ℕ} {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hfeas : IsFeasible scheme) (hUK : U ≤ K - 1) (k : Fin K) :
    mutQ F (scheme.input k) (round1Msg scheme k) scheme.measure = 0 := by
  obtain ⟨hmeas, _, hind, _, hsec⟩ := (isFeasible_iff scheme).mp hfeas
  let _ := measurableSingletonClass_field hmeas
  let _ := isProbabilityMeasure_of_isMeasurableScheme hmeas
  let _ := measurableSingletonClass_keySpace hmeas
  let _ := measurableSingletonClass_round1Space hmeas
  let _ := measurableSingletonClass_round2Space hmeas
  obtain ⟨U₁', _, hk_not⟩ := exists_activeFirstRoundSet_mem_notMem hUK k
  have hsec_U₁' := (isSecure_iff scheme).mp hsec U₁'
  have haeW : AEMeasurable (fun ω (j : Fin K) ↦ scheme.input j ω) scheme.measure :=
    AEMeasurable.of_eval fun j ↦ aemeasurable_input hmeas j
  have haeXR : AEMeasurable (fun ω ↦ (fun j : Fin K ↦ round1Msg scheme j ω,
      fun j : ↥U₁'.1 ↦ round2Msg scheme U₁' j ω)) scheme.measure :=
    (AEMeasurable.of_eval fun j ↦ aemeasurable_round1Msg hmeas j).prodMk
      (AEMeasurable.of_eval fun (j : ↥U₁'.1) ↦ aemeasurable_round2Msg hmeas U₁' j)
  have haeSum := aemeasurable_finset_sum_input hmeas U₁'.1
  have hdp1 := condMutQ_le_comp_right F haeW haeXR haeSum
    (measurable_of_finite (fun p : (Π j : Fin K, scheme.round1Space j) ×
      (Π j : ↥U₁'.1, scheme.round2Space U₁' j) ↦ p.1 k))
  have hdp2 := condMutQ_le_comp_left F haeW (aemeasurable_round1Msg hmeas k) haeSum
    (measurable_of_finite (fun w : Fin K → Fin L → F ↦ w k))
  have hcond_zero : condMutQ F (scheme.input k) (round1Msg scheme k)
      (fun ω ↦ ∑ j ∈ U₁'.1, scheme.input j ω) scheme.measure = 0 := by
    have hnn := condMutQ_nonneg F (aemeasurable_input hmeas k)
      (aemeasurable_round1Msg hmeas k) haeSum
    change condMutQ F (fun ω (j : Fin K) ↦ scheme.input j ω) (round1Msg scheme k) _ _ ≤ _ at hdp1
    change condMutQ F (scheme.input k) (round1Msg scheme k) _ _ ≤ _ at hdp2
    linarith
  have hblk := indepFun_user_blocks hmeas hind (sK₁ := Finset.univ) (sK₂ := ∅)
    (sW₁ := {k}) (sW₂ := U₁'.1) (Finset.disjoint_empty_right _)
    (Finset.disjoint_singleton_left.mpr hk_not)
  let φ₁ : ((Π V : ↥(Finset.univ : Finset (GroupSubset K S)), scheme.keySpace V.1) ×
      (↥({k} : Finset (Fin K)) → Fin L → F)) → ((Fin L → F) × scheme.round1Space k) := fun p ↦
    (p.2 ⟨k, Finset.mem_singleton_self k⟩,
      scheme.round1Enc k (p.2 ⟨k, Finset.mem_singleton_self k⟩)
        fun V ↦ p.1 ⟨V.1, Finset.mem_univ V.1⟩)
  let φ₂ : ((Π V : ↥(∅ : Finset (GroupSubset K S)), scheme.keySpace V.1) ×
      (↥U₁'.1 → Fin L → F)) → (Fin L → F) := fun p ↦ ∑ j : ↥U₁'.1, p.2 j
  have hind_msg : (fun ω ↦ (scheme.input k ω, round1Msg scheme k ω)) ⟂ᵢ[scheme.measure]
      (fun ω ↦ ∑ j ∈ U₁'.1, scheme.input j ω) := by
    have hcomp := hblk.comp (measurable_of_finite φ₁) (measurable_of_finite φ₂)
    have h1 : (fun ω ↦ φ₁ (fun V ↦ scheme.key V.1 ω, fun j ↦ scheme.input j.1 ω)) =
        fun ω ↦ (scheme.input k ω, round1Msg scheme k ω) := by funext ω; simp [φ₁, round1Msg_def]
    have h2 : (fun ω ↦ φ₂ (fun V ↦ scheme.key V.1 ω, fun j ↦ scheme.input j.1 ω)) =
        fun ω ↦ ∑ j ∈ U₁'.1, scheme.input j ω :=
      funext fun ω ↦ Finset.sum_coe_sort U₁'.1 (fun j ↦ scheme.input j ω)
    rwa [← h1, ← h2]
  rw [← condMutQ_eq_mutQ_of_indepFun F (aemeasurable_input hmeas k)
    (aemeasurable_round1Msg hmeas k) haeSum hind_msg, hcond_zero]

/-- Conditional entropy of `W_k` given `X_k` equals `L` when `U ≤ K - 1`. -/
theorem condEntQ_input_round1Msg_eq {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S L : ℕ} {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hfeas : IsFeasible scheme) (hUK : U ≤ K - 1) (k : Fin K) :
    condEntQ F (scheme.input k) (round1Msg scheme k) scheme.measure = L := by
  obtain ⟨hmeas, hunif, _, _, _⟩ := (isFeasible_iff scheme).mp hfeas
  let _ := measurableSingletonClass_field hmeas
  let _ := isProbabilityMeasure_of_isMeasurableScheme hmeas
  let _ := measurableSingletonClass_round1Space hmeas k
  have hmut := mutQ_input_round1Msg_eq_zero hfeas hUK k
  have hsub := mutQ_eq_sub_condEntQ F (aemeasurable_input hmeas k) (aemeasurable_round1Msg hmeas k)
  have hent := entQ_input_eq hmeas hunif k
  linarith

private lemma condEntQ_input_given_round1Msg_keys_eq_zero_and_le
    {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S L : ℕ} {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hfeas : IsFeasible scheme) (hUK : U ≤ K - 1) (k : Fin K) :
    condEntQ F (scheme.input k)
        (fun ω ↦ (round1Msg scheme k ω, fun V : UserKeySubset K S k ↦ scheme.key V.1 ω))
        scheme.measure = 0 ∧
      (L : ℝ) ≤ condEntQ F (round1Msg scheme k)
        (fun ω (V : UserKeySubset K S k) ↦ scheme.key V.1 ω) scheme.measure := by
  obtain ⟨hmeas, hunif, hind, hdec, _⟩ := (isFeasible_iff scheme).mp hfeas
  let _ := measurableSingletonClass_field hmeas
  let _ := isProbabilityMeasure_of_isMeasurableScheme hmeas
  let _ := measurableSingletonClass_keySpace hmeas
  let _ := measurableSingletonClass_round1Space hmeas k
  have hKpos : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.isLt
  obtain ⟨U₁, U₂, hkU₁, hU₂_eq⟩ := exists_active_pair_with_k (by omega : U + 1 ≤ K) k
  let Zk : scheme.Ω → Π V : UserKeySubset K S k, scheme.keySpace V.1 :=
    fun ω V ↦ scheme.key V.1 ω
  let restU₂ : scheme.Ω → Π j : ↥U₂.1,
      (Fin L → F) × (Π V : UserKeySubset K S j.1, scheme.keySpace V.1) :=
    fun ω j ↦ (scheme.input j.1 ω, fun V ↦ scheme.key V.1 ω)
  have haeW := aemeasurable_input hmeas k
  have haeX := aemeasurable_round1Msg hmeas k
  have haeZ : AEMeasurable Zk scheme.measure :=
    (Measurable.of_eval fun (V : UserKeySubset K S k) ↦ measurable_key hmeas V.1).aemeasurable
  have haeRest : AEMeasurable restU₂ scheme.measure :=
    (Measurable.of_eval fun (j : ↥U₂.1) ↦ (measurable_input hmeas j.1).prodMk
      (Measurable.of_eval fun (V : UserKeySubset K S j.1) ↦
        measurable_key hmeas V.1)).aemeasurable
  have hWk_zero : condEntQ F (scheme.input k)
      (fun ω ↦ (round1Msg scheme k ω, (Zk ω, restU₂ ω))) scheme.measure = 0 :=
    condEntQ_input_eq_zero_of_decodable hmeas hdec hkU₁ hU₂_eq.symm
      (haeX.prodMk (haeZ.prodMk haeRest)) (fun p ↦ p.1) (fun _ ↦ rfl)
      (fun p j ↦ (p.2.2 j).1) (fun _ _ ↦ rfl) (fun p j V ↦ (p.2.2 j).2 V) (fun _ _ _ ↦ rfl)
  let projR : ((Π V : GroupSubset K S, scheme.keySpace V) ×
      ({ j : Fin K // j ≠ k } → Fin L → F)) →
      ((Π V : UserKeySubset K S k, scheme.keySpace V.1) ×
        (Π j : ↥U₂.1, (Fin L → F) × (Π V : UserKeySubset K S j.1, scheme.keySpace V.1))) :=
    fun p ↦ (fun V ↦ p.1 V.1,
      fun j ↦ (p.2 ⟨j.1, (Finset.mem_erase.mp (Eq.subset hU₂_eq j.2)).1⟩, fun V ↦ p.1 V.1))
  have hind_rest : scheme.input k ⟂ᵢ[scheme.measure] (fun ω ↦ (Zk ω, restU₂ ω)) :=
    (indepFun_input_and_rest hmeas hind k).comp measurable_id (measurable_of_finite projR)
  have hWk_given_ZR : condEntQ F (scheme.input k) (fun ω ↦ (Zk ω, restU₂ ω))
      scheme.measure = L := by
    rw [(condEntQ_eq_entQ_iff F haeW (haeZ.prodMk haeRest)).mpr hind_rest,
      entQ_input_eq hmeas hunif k]
  have hmut_le := condMutQ_le_condEntQ_right F haeW haeX (haeZ.prodMk haeRest)
  have hmut_eq := condMutQ_eq_cond_sub F haeW haeX (haeZ.prodMk haeRest)
  have hHX_Z_ge : (L : ℝ) ≤ condEntQ F (round1Msg scheme k) Zk scheme.measure :=
    (by linarith : (L : ℝ) ≤ _).trans (condEntQ_prod_right_le_left F haeX haeZ haeRest)
  have hX_det : condEntQ F (round1Msg scheme k)
      (fun ω ↦ (scheme.input k ω, Zk ω)) scheme.measure = 0 := by
    let enc : ((Fin L → F) × (Π V : UserKeySubset K S k, scheme.keySpace V.1)) →
        scheme.round1Space k := fun p ↦ scheme.round1Enc k p.1 p.2
    have hcomp : round1Msg scheme k = enc ∘ fun ω ↦ (scheme.input k ω, Zk ω) :=
      funext fun ω ↦ round1Msg_def scheme k ω
    rw [hcomp]; exact condEntQ_comp_self F (measurable_of_finite enc) (haeW.prodMk haeZ)
  have hWk_given_Z : condEntQ F (scheme.input k) Zk scheme.measure = L := by
    rw [(condEntQ_eq_entQ_iff F haeW haeZ).mpr (hind_rest.comp measurable_id measurable_fst),
      entQ_input_eq hmeas hunif k]
  have hI1 := condMutQ_eq_cond_sub_right F haeW haeX haeZ
  have hI2 := condMutQ_eq_cond_sub F haeW haeX haeZ
  exact ⟨le_antisymm (by linarith) (condEntQ_nonneg F _ _ _), hHX_Z_ge⟩

end Helpers

/-! ### 2. Baseline converse (`1 ≤ R₁`, `1 / U ≤ R₂`) -/

section BaselineConverse

/-- First-round rate converse: every feasible scheme with `1 ≤ U ≤ K - 1` and `L > 0` satisfies
`1 ≤ round1Rate F scheme`. -/
theorem converse_round1Rate_ge_one {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S : ℕ} (hU : 1 ≤ U) (hUK : U ≤ K - 1) {L : ℕ} (hL : 0 < L)
    {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L} (hfeas : IsFeasible scheme) :
    1 ≤ round1Rate F scheme := by
  have hmeas := ((isFeasible_iff scheme).mp hfeas).1
  let _ := isProbabilityMeasure_of_isMeasurableScheme hmeas
  have hK2 : 2 ≤ K := by omega
  let k : Fin K := ⟨0, by omega⟩
  let _ := measurableSingletonClass_keySpace hmeas
  let _ := measurableSingletonClass_round1Space hmeas k
  have hHX_ge := (condEntQ_input_given_round1Msg_keys_eq_zero_and_le hfeas hUK k).2
  have hHX_le := condEntQ_le_entQ F (aemeasurable_round1Msg hmeas k)
    (Measurable.of_eval fun (V : UserKeySubset K S k) ↦ measurable_key hmeas V.1).aemeasurable
  have hL_le : (L : ℝ) ≤ (L : ℝ) * round1Rate F scheme :=
    hHX_ge.trans (hHX_le.trans (entQ_round1Msg_le_rate hmeas hL k))
  exact le_of_mul_le_mul_left (by linarith : (L : ℝ) * 1 ≤ (L : ℝ) * round1Rate F scheme)
    (Nat.cast_pos.mpr hL)

/-- Second-round rate converse: every feasible scheme with `1 ≤ U ≤ K - 1` and `L > 0` satisfies
`1 / U ≤ round2Rate F scheme`. -/
theorem converse_round2Rate_ge_inv {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S : ℕ} (hU : 1 ≤ U) (hUK : U ≤ K - 1) {L : ℕ} (hL : 0 < L)
    {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L} (hfeas : IsFeasible scheme) :
    1 / (U : ℝ) ≤ round2Rate F scheme := by
  obtain ⟨hmeas, hunif, hind, hdec, hsec⟩ := (isFeasible_iff scheme).mp hfeas
  let _ := measurableSingletonClass_field hmeas
  let _ := isProbabilityMeasure_of_isMeasurableScheme hmeas
  let _ := measurableSingletonClass_round1Space hmeas
  let _ := measurableSingletonClass_round2Space hmeas
  obtain ⟨U₁, U₁', k₁, k₀, hU₁card, _, hk₁_mem, hk₀_not, _, hk₀_mem, _⟩ :=
    exists_activeFirstRoundSet_swap hU hUK
  let sumU₁ : scheme.Ω → Fin L → F := fun ω ↦ ∑ k ∈ U₁.1, scheme.input k ω
  let sumU₁' : scheme.Ω → Fin L → F := fun ω ↦ ∑ j ∈ U₁'.1, scheme.input j ω
  let X_U₁ : scheme.Ω → Π k : ↥U₁.1, scheme.round1Space k.1 := fun ω k ↦ round1Msg scheme k.1 ω
  let Y_U₁ : scheme.Ω → Π k : ↥U₁.1, scheme.round2Space U₁ k := fun ω k ↦ round2Msg scheme U₁ k ω
  have haeSum₁ := aemeasurable_finset_sum_input hmeas U₁.1
  have haeSum₁' := aemeasurable_finset_sum_input hmeas U₁'.1
  have haeX₁ : AEMeasurable X_U₁ scheme.measure :=
    AEMeasurable.of_eval fun (k : ↥U₁.1) ↦ aemeasurable_round1Msg hmeas k.1
  have haeY₁ : AEMeasurable Y_U₁ scheme.measure :=
    AEMeasurable.of_eval fun (k : ↥U₁.1) ↦ aemeasurable_round2Msg hmeas U₁ k
  have haeW_all : AEMeasurable (fun ω (k : Fin K) ↦ scheme.input k ω) scheme.measure :=
    AEMeasurable.of_eval fun k ↦ aemeasurable_input hmeas k
  have haeSecR : AEMeasurable (fun ω ↦ (fun k : Fin K ↦ round1Msg scheme k ω,
      fun k : ↥U₁'.1 ↦ round2Msg scheme U₁' k ω)) scheme.measure :=
    (AEMeasurable.of_eval fun k ↦ aemeasurable_round1Msg hmeas k).prodMk
      (AEMeasurable.of_eval fun (k : ↥U₁'.1) ↦ aemeasurable_round2Msg hmeas U₁' k)
  have hdp1 := condMutQ_le_comp_right F haeW_all haeSecR haeSum₁'
    (measurable_of_finite (fun p : (Π k : Fin K, scheme.round1Space k) ×
      (Π k : ↥U₁'.1, scheme.round2Space U₁' k) ↦ fun k : ↥U₁.1 ↦ p.1 k.1))
  have hdp2 := condMutQ_le_comp_left F haeW_all haeX₁ haeSum₁'
    (measurable_of_finite (fun w : Fin K → Fin L → F ↦ ∑ k ∈ U₁.1, w k))
  have hsec_U₁' := (isSecure_iff scheme).mp hsec U₁'
  have hcondMut_zero : condMutQ F sumU₁ X_U₁ sumU₁' scheme.measure = 0 := by
    change condMutQ F (fun ω (k : Fin K) ↦ scheme.input k ω) X_U₁ _ _ ≤ _ at hdp1
    change condMutQ F sumU₁ X_U₁ _ _ ≤ _ at hdp2
    linarith [condMutQ_nonneg F haeSum₁ haeX₁ haeSum₁']
  have hind_sums := (indepFun_sum_inputs_of_exists_notMem hmeas hunif hind U₁ U₁' hk₀_mem
    hk₀_not).symm
  have hmut_zero : mutQ F sumU₁ X_U₁ scheme.measure = 0 := by
    rw [← condMutQ_eq_mutQ_of_indepFun F haeSum₁ haeX₁ haeSum₁' hind_sums, hcondMut_zero]
  have hcond_sum_L : condEntQ F sumU₁ X_U₁ scheme.measure = L := by
    have h1 := mutQ_eq_sub_condEntQ F haeSum₁ haeX₁
    have h2 := entQ_sum_inputs_eq hmeas hunif hind ⟨k₁, hk₁_mem⟩
    linarith
  have hdec_U₁ : condEntQ F sumU₁ (fun ω ↦ (Y_U₁ ω, X_U₁ ω)) scheme.measure = 0 := by
    have hdec_raw := (isDecodable_iff scheme).mp hdec U₁ ⟨U₁.1, Finset.Subset.rfl, U₁.2⟩
    have hcomp : (fun ω ↦ (X_U₁ ω, Y_U₁ ω)) =
        MeasurableEquiv.prodComm ∘ fun ω ↦ (Y_U₁ ω, X_U₁ ω) := rfl
    rw [← hdec_raw]
    change condEntQ F sumU₁ (fun ω ↦ (Y_U₁ ω, X_U₁ ω)) scheme.measure =
      condEntQ F sumU₁ (fun ω ↦ (X_U₁ ω, Y_U₁ ω)) scheme.measure
    rw [hcomp, condEntQ_comp_equiv_right F MeasurableEquiv.prodComm haeSum₁ (haeY₁.prodMk haeX₁)]
  have hchain1 := condEntQ_prod_left F haeSum₁ haeY₁ haeX₁
  have hchain2 := condEntQ_prod_left_swap F haeSum₁ haeY₁ haeX₁
  have hHY_ge : (L : ℝ) ≤ condEntQ F Y_U₁ X_U₁ scheme.measure := by
    linarith [condEntQ_nonneg F Y_U₁ (fun ω ↦ (sumU₁ ω, X_U₁ ω)) scheme.measure]
  have hHY_le : condEntQ F Y_U₁ X_U₁ scheme.measure ≤
      (U : ℝ) * (L : ℝ) * round2Rate F scheme := calc
    condEntQ F Y_U₁ X_U₁ scheme.measure ≤ entQ F Y_U₁ scheme.measure :=
      condEntQ_le_entQ F haeY₁ haeX₁
    _ ≤ ∑ k : ↥U₁.1, entQ F (round2Msg scheme U₁ k) scheme.measure :=
      entQ_pi_le_sum F fun k ↦ aemeasurable_round2Msg hmeas U₁ k
    _ ≤ (U₁.1.card : ℝ) * (L : ℝ) * round2Rate F scheme :=
      sum_entQ_round2Msg_le_rate hmeas hL U₁
    _ = (U : ℝ) * (L : ℝ) * round2Rate F scheme := by rw [hU₁card]
  have h1_le : (1 : ℝ) ≤ (U : ℝ) * round2Rate F scheme :=
    le_of_mul_le_mul_left (by nlinarith : (L : ℝ) * 1 ≤ (L : ℝ) * ((U : ℝ) * round2Rate F scheme))
      (Nat.cast_pos.mpr hL)
  exact (div_le_iff₀ (Nat.cast_pos.mpr hU)).mpr (by simpa [mul_comm] using h1_le)

/-- Every achievable rate pair `(R₁, R₂)` for `1 ≤ U ≤ K - 1` satisfies `1 ≤ R₁` and
`1 / U ≤ R₂`. -/
theorem achievable_converse {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S : ℕ} (hU : 1 ≤ U) (hUK : U ≤ K - 1) {R₁ R₂ : ℝ}
    (h : Achievable F K U S R₁ R₂) :
    1 ≤ R₁ ∧ 1 / (U : ℝ) ≤ R₂ := by
  rcases (achievable_iff F K U S R₁ R₂).mp h with ⟨L, hL, scheme, hfeas, rfl, rfl⟩
  exact ⟨converse_round1Rate_ge_one hU hUK hL hfeas,
    converse_round2Rate_ge_inv hU hUK hL hfeas⟩

/-- The capacity region for `1 ≤ U ≤ K - 1` is contained in
`{ (R₁, R₂) | 1 ≤ R₁ ∧ 1 / U ≤ R₂ }`. -/
theorem capacityRegion_subset_converse {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S : ℕ} (hU : 1 ≤ U) (hUK : U ≤ K - 1) :
    CapacityRegion F K U S ⊆ { p : ℝ × ℝ | 1 ≤ p.1 ∧ 1 / (U : ℝ) ≤ p.2 } := by
  rw [capacityRegion_def]
  exact closure_minimal (fun _ hp ↦ achievable_converse hU hUK hp)
    ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd))

end BaselineConverse

/-! ### 3. Impossibility for `S = 1`, `1 ≤ U ≤ K - 1` -/

section ImpossibilitySEqOne

/-- When `S = 1` and `1 ≤ U ≤ K - 1`, no positive-blocklength protocol is feasible. -/
theorem not_isFeasible_of_s_eq_one {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S L : ℕ} (hU : 1 ≤ U) (hUK : U ≤ K - 1) (hS : S = 1) (hL : 0 < L)
    (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) :
    ¬ IsFeasible scheme := by
  intro hfeas
  obtain ⟨hmeas, _, hind, hdec, _⟩ := (isFeasible_iff scheme).mp hfeas
  let _ := measurableSingletonClass_field hmeas
  let _ := isProbabilityMeasure_of_isMeasurableScheme hmeas
  let _ := measurableSingletonClass_keySpace hmeas
  have hK2 : 2 ≤ K := by omega
  let k : Fin K := ⟨0, by omega⟩
  let _ := measurableSingletonClass_round1Space hmeas k
  obtain ⟨U₁, U₂, hkU₁, hU₂_eq⟩ := exists_active_pair_with_k (by omega : U + 1 ≤ K) k
  let restS1 : scheme.Ω → Π j : { j : Fin K // j ≠ k },
      (Fin L → F) × (Π V : UserKeySubset K S j.1, scheme.keySpace V.1) :=
    fun ω j ↦ (scheme.input j.1 ω, fun V ↦ scheme.key V.1 ω)
  have haeRest : AEMeasurable restS1 scheme.measure :=
    (Measurable.of_eval fun (j : { j : Fin K // j ≠ k }) ↦
      (measurable_input hmeas j.1).prodMk
        (Measurable.of_eval fun (V : UserKeySubset K S j.1) ↦
          measurable_key hmeas V.1)).aemeasurable
  have hWk_zero : condEntQ F (scheme.input k) (fun ω ↦ (round1Msg scheme k ω, restS1 ω))
      scheme.measure = 0 :=
    condEntQ_input_eq_zero_of_decodable hmeas hdec hkU₁ hU₂_eq.symm
      ((aemeasurable_round1Msg hmeas k).prodMk haeRest) (fun p ↦ p.1) (fun _ ↦ rfl)
      (fun p j ↦ (p.2 ⟨j.1, (Finset.mem_erase.mp (Eq.subset hU₂_eq j.2)).1⟩).1) (fun _ _ ↦ rfl)
      (fun p j V ↦ (p.2 ⟨j.1, (Finset.mem_erase.mp (Eq.subset hU₂_eq j.2)).1⟩).2 V)
      (fun _ _ _ ↦ rfl)
  have hdrop := condEntQ_prod_right_eq_of_indepFun F (aemeasurable_input hmeas k)
    (aemeasurable_round1Msg hmeas k) haeRest
    (indepFun_input_round1Msg_of_s_eq_one hmeas hind hS k)
  have hL_eq := condEntQ_input_round1Msg_eq hfeas hUK k
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  linarith

/-- When `S = 1` and `1 ≤ U ≤ K - 1`, the capacity region is empty. -/
theorem capacityRegion_eq_empty_of_s_eq_one {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S : ℕ} (hU : 1 ≤ U) (hUK : U ≤ K - 1) (hS : S = 1) :
    CapacityRegion F K U S = ∅ := by
  rw [capacityRegion_def]
  have hempty : { p : ℝ × ℝ | Achievable F K U S p.1 p.2 } = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro p hp
    rcases (achievable_iff F K U S p.1 p.2).mp hp with ⟨L, hL, scheme, hfeas, _⟩
    exact not_isFeasible_of_s_eq_one hU hUK hS hL scheme hfeas
  rw [hempty, closure_empty]

end ImpossibilitySEqOne

/-! ### 4. Subregion converse for `2 ≤ S ≤ K - U` -/

section SubregionConverse

private def keySub {F : Type u} {K U S L : ℕ}
    (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L)
    (k : Fin K) (T : Finset (UserKeySubset K S k)) (ω : scheme.Ω) :
    Π V : ↥T, scheme.keySpace V.1.1 :=
  fun V ↦ scheme.key V.1.1 ω

private def condEntInputGivenMsgKeys {F : Type u} [Fintype F] [MeasurableSpace F]
    {K U S L : ℕ} (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L)
    (k : Fin K) (T : Finset (UserKeySubset K S k)) : ℝ :=
  condEntQ F (scheme.input k) (fun ω ↦ (round1Msg scheme k ω, keySub scheme k T ω))
    scheme.measure

private lemma aemeasurable_keySub {F : Type u} [MeasurableSpace F] {K U S L : ℕ}
    {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hmeas : IsMeasurableScheme scheme) (k : Fin K) (T : Finset (UserKeySubset K S k)) :
    AEMeasurable (keySub scheme k T) scheme.measure :=
  (Measurable.of_eval fun (V : ↥T) ↦ measurable_key hmeas V.1.1).aemeasurable

private lemma condEntInputGivenMsgKeys_eq_of_equiv
    {F : Type u} [Fintype F] [MeasurableSpace F]
    {K U S L : ℕ} {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hmeas : IsMeasurableScheme scheme) (k : Fin K) (T : Finset (UserKeySubset K S k))
    {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    {C : scheme.Ω → Y} (hC : AEMeasurable C scheme.measure)
    (e : Y ≃ᵐ (scheme.round1Space k × (Π V : ↥T, scheme.keySpace V.1.1)))
    (hcomp : (fun ω ↦ (round1Msg scheme k ω, keySub scheme k T ω)) = e ∘ C) :
    condEntQ F (scheme.input k) C scheme.measure = condEntInputGivenMsgKeys scheme k T := by
  let _ := measurableSingletonClass_field hmeas
  let _ := measurableSingletonClass_keySpace hmeas
  let _ := measurableSingletonClass_round1Space hmeas k
  rw [condEntInputGivenMsgKeys, hcomp]
  exact (condEntQ_comp_equiv_right F e (aemeasurable_input hmeas k) hC).symm

private lemma condEntInputGivenMsgKeys_univ {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S L : ℕ} {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hfeas : IsFeasible scheme) (hUK : U ≤ K - 1) (k : Fin K) :
    condEntInputGivenMsgKeys scheme k Finset.univ = 0 := by
  have hmeas := ((isFeasible_iff scheme).mp hfeas).1
  let _ := measurableSingletonClass_keySpace hmeas
  let _ := measurableSingletonClass_round1Space hmeas k
  let e := (MeasurableEquiv.refl (scheme.round1Space k)).prodCongr
    (piUnivEquiv fun V : UserKeySubset K S k ↦ scheme.keySpace V.1).symm
  have hae := (aemeasurable_round1Msg hmeas k).prodMk
    (Measurable.of_eval fun (V : UserKeySubset K S k) ↦ measurable_key hmeas V.1).aemeasurable
  rw [← condEntInputGivenMsgKeys_eq_of_equiv hmeas k Finset.univ hae e rfl]
  exact (condEntQ_input_given_round1Msg_keys_eq_zero_and_le hfeas hUK k).1

private lemma condEntInputGivenMsgKeys_empty {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S L : ℕ} {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hfeas : IsFeasible scheme) (hUK : U ≤ K - 1) (k : Fin K) :
    condEntInputGivenMsgKeys scheme k ∅ = L := by
  have hmeas := ((isFeasible_iff scheme).mp hfeas).1
  let _ := measurableSingletonClass_keySpace hmeas
  let _ := measurableSingletonClass_round1Space hmeas k
  let e := (prodEmptyPiEquiv (α := scheme.round1Space k)
    (fun V : UserKeySubset K S k ↦ scheme.keySpace V.1)).symm
  have hcomp : (fun ω ↦ (round1Msg scheme k ω, keySub scheme k ∅ ω)) =
      e ∘ round1Msg scheme k :=
    funext fun _ ↦ Prod.ext rfl (funext fun V ↦ False.elim (Finset.notMem_empty V.1 V.2))
  rw [← condEntInputGivenMsgKeys_eq_of_equiv hmeas k ∅ (aemeasurable_round1Msg hmeas k) e hcomp]
  exact condEntQ_input_round1Msg_eq hfeas hUK k

private lemma condEntQ_round1Msg_keySub_ge {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S L : ℕ} {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hfeas : IsFeasible scheme) (hUK : U ≤ K - 1)
    (k : Fin K) (T : Finset (UserKeySubset K S k)) :
    (L : ℝ) ≤ condEntQ F (round1Msg scheme k) (keySub scheme k T) scheme.measure := by
  have hmeas := ((isFeasible_iff scheme).mp hfeas).1
  let _ := isProbabilityMeasure_of_isMeasurableScheme hmeas
  let _ := measurableSingletonClass_keySpace hmeas
  let _ := measurableSingletonClass_round1Space hmeas k
  let proj : (Π V : UserKeySubset K S k, scheme.keySpace V.1) →
      (Π V : ↥T, scheme.keySpace V.1.1) := fun z V ↦ z V.1
  have hX_univ := (condEntQ_input_given_round1Msg_keys_eq_zero_and_le hfeas hUK k).2
  have hX_dp := condEntQ_le_comp_right F (aemeasurable_round1Msg hmeas k)
    (Measurable.of_eval fun (V : UserKeySubset K S k) ↦ measurable_key hmeas V.1).aemeasurable
    (measurable_of_finite proj)
  have hproj : keySub scheme k T = proj ∘ fun ω V ↦ scheme.key V.1 ω := rfl
  rw [← hproj] at hX_dp
  exact hX_univ.trans hX_dp

private lemma condEntInputGivenMsgKeys_submodular
    {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S L : ℕ} {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hfeas : IsFeasible scheme) (hUK : U ≤ K - 1) (hL : 0 < L)
    (k : Fin K) (T₁ T₂ : Finset (UserKeySubset K S k)) :
    condEntInputGivenMsgKeys scheme k (T₁ ∪ T₂) +
        condEntInputGivenMsgKeys scheme k (T₁ ∩ T₂) -
        (round1Rate F scheme - 1) * (L : ℝ) ≤
      condEntInputGivenMsgKeys scheme k T₁ + condEntInputGivenMsgKeys scheme k T₂ := by
  obtain ⟨hmeas, _, hind, _, _⟩ := (isFeasible_iff scheme).mp hfeas
  let _ := measurableSingletonClass_field hmeas
  let _ := isProbabilityMeasure_of_isMeasurableScheme hmeas
  let _ := measurableSingletonClass_keySpace hmeas
  let _ := measurableSingletonClass_round1Space hmeas k
  let α : UserKeySubset K S k → Type y := fun V ↦ scheme.keySpace V.1
  let A := keySub scheme k (T₁ \ T₂)
  let B := keySub scheme k (T₂ \ T₁)
  let X := round1Msg scheme k
  let K₀ := keySub scheme k (T₁ ∩ T₂)
  have haeW := aemeasurable_input hmeas k
  have haeA := aemeasurable_keySub hmeas k (T₁ \ T₂)
  have haeB := aemeasurable_keySub hmeas k (T₂ \ T₁)
  have haeX := aemeasurable_round1Msg hmeas k
  have haeK₀ := aemeasurable_keySub hmeas k (T₁ ∩ T₂)
  have haeK := haeX.prodMk haeK₀
  have hsubmod := condEntQ_submodular_sub_condMutQ F haeA haeB haeW haeK
  let e1 := keyPairSplitEquiv α (scheme.round1Space k)
    (A := T₁ \ T₂) (B := T₁ ∩ T₂) (C := T₁)
    (disjoint_sdiff_self_left.mono_right Finset.inter_subset_right)
    (fun v ↦ by simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto)
  let e2 := keyPairSplitEquiv α (scheme.round1Space k)
    (A := T₂ \ T₁) (B := T₁ ∩ T₂) (C := T₂)
    (disjoint_sdiff_self_left.mono_right Finset.inter_subset_left)
    (fun v ↦ by simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto)
  let eABK := keyPairThreeEquiv α (scheme.round1Space k)
    (A := T₁ \ T₂) (B := T₂ \ T₁) (C := T₁ ∩ T₂) (D := T₁ ∪ T₂)
    disjoint_sdiff_sdiff
    (disjoint_sdiff_self_left.mono_right Finset.inter_subset_right)
    (disjoint_sdiff_self_left.mono_right Finset.inter_subset_left)
    (fun v ↦ by simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto)
  let eAKB := piThreeEquiv α
    (A := T₁ \ T₂) (B := T₁ ∩ T₂) (C := T₂ \ T₁) (D := T₁ ∪ T₂)
    (disjoint_sdiff_self_left.mono_right Finset.inter_subset_right)
    disjoint_sdiff_sdiff (disjoint_sdiff_self_left.mono_right Finset.inter_subset_left).symm
    (fun v ↦ by simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto)
  have hAK_eq := condEntInputGivenMsgKeys_eq_of_equiv hmeas k T₁ (haeA.prodMk haeK) e1 (by
    funext ω; refine Prod.ext rfl (funext fun V ↦ ?_)
    dsimp [e1, keyPairSplitEquiv, keySub, A, K₀]; split_ifs <;> rfl)
  have hBK_eq := condEntInputGivenMsgKeys_eq_of_equiv hmeas k T₂ (haeB.prodMk haeK) e2 (by
    funext ω; refine Prod.ext rfl (funext fun V ↦ ?_)
    dsimp [e2, keyPairSplitEquiv, keySub, B, K₀]; split_ifs <;> rfl)
  have hABK_eq := condEntInputGivenMsgKeys_eq_of_equiv hmeas k (T₁ ∪ T₂)
    ((haeA.prodMk haeB).prodMk haeK) eABK (by
    funext ω; refine Prod.ext rfl (funext fun V ↦ ?_)
    dsimp [eABK, keyPairThreeEquiv, keySub, A, B, K₀]; split_ifs <;> rfl)
  have hmut_le1 := condMutQ_le_condMutQ_prod_left F haeA haeB haeK₀ haeX
  have hind_AB : (fun ω ↦ (A ω, K₀ ω)) ⟂ᵢ[scheme.measure] B := by
    let emb : UserKeySubset K S k ↪ GroupSubset K S := ⟨Subtype.val, Subtype.coe_injective⟩
    have hdisjK : Disjoint (T₁.map emb) ((T₂ \ T₁).map emb) := by
      rw [Finset.disjoint_left]; rintro _ h1 h2
      rcases Finset.mem_map.mp h1 with ⟨a, ha1, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨b, hb, hab⟩
      exact (Finset.mem_sdiff.mp hb).2 (Subtype.coe_injective hab ▸ ha1)
    have hblk := indepFun_user_blocks hmeas hind (sK₁ := T₁.map emb) (sK₂ := (T₂ \ T₁).map emb)
      (sW₁ := ∅) (sW₂ := ∅) hdisjK (Finset.disjoint_empty_left _)
    let f1 : ((Π V : ↥(T₁.map emb), scheme.keySpace V.1) ×
        (↥(∅ : Finset (Fin K)) → Fin L → F)) →
        ((Π V : ↥(T₁ \ T₂), scheme.keySpace V.1.1) ×
          (Π V : ↥(T₁ ∩ T₂), scheme.keySpace V.1.1)) := fun p ↦
      (fun V ↦ p.1 ⟨V.1.1, Finset.mem_map.mpr ⟨V.1, Finset.sdiff_subset V.2, rfl⟩⟩,
        fun V ↦ p.1 ⟨V.1.1, Finset.mem_map.mpr ⟨V.1, Finset.inter_subset_left V.2, rfl⟩⟩)
    let f2 : ((Π V : ↥((T₂ \ T₁).map emb), scheme.keySpace V.1) ×
        (↥(∅ : Finset (Fin K)) → Fin L → F)) →
        (Π V : ↥(T₂ \ T₁), scheme.keySpace V.1.1) := fun p V ↦
      p.1 ⟨V.1.1, Finset.mem_map.mpr ⟨V.1, V.2, rfl⟩⟩
    exact hblk.comp (measurable_of_finite f1) (measurable_of_finite f2)
  have hmut_le2 := condMutQ_le_entQ_sub_condEntQ F (haeA.prodMk haeK₀) haeB haeX hind_AB
  have hX_AKB_eq : condEntQ F X (fun ω ↦ ((A ω, K₀ ω), B ω)) scheme.measure =
      condEntQ F X (keySub scheme k (T₁ ∪ T₂)) scheme.measure := by
    have hcomp : keySub scheme k (T₁ ∪ T₂) = eAKB ∘ fun ω ↦ ((A ω, K₀ ω), B ω) := by
      funext ω V; dsimp [eAKB, piThreeEquiv, keySub, A, K₀, B]; split_ifs <;> rfl
    rw [hcomp, condEntQ_comp_equiv_right F eAKB haeX ((haeA.prodMk haeK₀).prodMk haeB)]
  have hX_ge := condEntQ_round1Msg_keySub_ge hfeas hUK k (T₁ ∪ T₂)
  have hEntX := entQ_round1Msg_le_rate hmeas hL k
  rw [hX_AKB_eq] at hmut_le2
  have hmut_bound : condMutQ F A B (fun ω ↦ (X ω, K₀ ω)) scheme.measure ≤
      (round1Rate F scheme - 1) * (L : ℝ) := by linarith
  rw [hAK_eq, hBK_eq, hABK_eq] at hsubmod
  change condEntInputGivenMsgKeys scheme k (T₁ ∪ T₂) +
      condEntInputGivenMsgKeys scheme k (T₁ ∩ T₂) -
      condMutQ F A B (fun ω ↦ (X ω, K₀ ω)) scheme.measure ≤ _ at hsubmod
  linarith

private lemma sum_condEntInputGivenMsgKeys_erase_list
    {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S L : ℕ} {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hfeas : IsFeasible scheme) (hUK : U ≤ K - 1) (hL : 0 < L) (k : Fin K) :
    ∀ l : List (UserKeySubset K S k), l.Nodup → l ≠ [] →
      condEntInputGivenMsgKeys scheme k (Finset.univ \ l.toFinset) -
          ((l.length : ℝ) - 1) * ((round1Rate F scheme - 1) * (L : ℝ)) ≤
        (l.map fun v ↦ condEntInputGivenMsgKeys scheme k (Finset.univ.erase v)).sum
  | [], _, hne => False.elim (hne rfl)
  | [v], _, _ => by
    have hset : Finset.univ \ ({v} : Finset (UserKeySubset K S k)) = Finset.univ.erase v := by
      ext x; simp
    simp [hset]
  | v :: v' :: t, hnodup, _ => by
    have hv_not : v ∉ v' :: t := (List.nodup_cons.mp hnodup).1
    have hih := sum_condEntInputGivenMsgKeys_erase_list hfeas hUK hL k (v' :: t) hnodup.tail
      (List.cons_ne_nil v' t)
    let T₁ : Finset (UserKeySubset K S k) := Finset.univ.erase v
    let T₂ : Finset (UserKeySubset K S k) := Finset.univ \ (v' :: t).toFinset
    have hunion : T₁ ∪ T₂ = Finset.univ := by
      ext x
      simp only [T₁, T₂, Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff,
        Finset.mem_univ, List.mem_toFinset, true_and, and_true, iff_true]
      by_cases hx : x = v <;> [exact Or.inr (hx ▸ hv_not); exact Or.inl hx]
    have hinter : T₁ ∩ T₂ = Finset.univ \ (v :: v' :: t).toFinset := by
      ext x
      simp only [T₁, T₂, Finset.mem_inter, Finset.mem_erase, Finset.mem_sdiff,
        Finset.mem_univ, List.toFinset_cons, Finset.mem_insert, not_or, true_and, and_true]
    have hsub := condEntInputGivenMsgKeys_submodular hfeas hUK hL k T₁ T₂
    rw [hunion, hinter, condEntInputGivenMsgKeys_univ hfeas hUK k, zero_add] at hsub
    have hlen : (((v :: v' :: t).length : ℝ) - 1) = ((v' :: t).length : ℝ) := by simp
    rw [hlen, List.map_cons, List.sum_cons]
    linarith

private lemma condEntInputGivenMsgKeys_erase_eq_zero
    {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S L : ℕ} {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hfeas : IsFeasible scheme) (hSKU : S ≤ K - U) (k : Fin K) (v : UserKeySubset K S k) :
    condEntInputGivenMsgKeys scheme k (Finset.univ.erase v) = 0 := by
  obtain ⟨hmeas, _, hind, hdec, _⟩ := (isFeasible_iff scheme).mp hfeas
  let _ := measurableSingletonClass_field hmeas
  let _ := isProbabilityMeasure_of_isMeasurableScheme hmeas
  let _ := measurableSingletonClass_keySpace hmeas
  let _ := measurableSingletonClass_round1Space hmeas k
  obtain ⟨U₁, U₂, hU₂_eq, hU₁_eq, hkU₂⟩ :=
    exists_active_pair_of_disjoint_groupSubset hSKU v.1 k v.2
  have hkU₁ : k ∈ U₁.1 := hU₁_eq ▸ Finset.mem_insert_self k _
  have hU₁_erase : U₁.1.erase k = U₂.1 :=
    (congrArg (·.erase k) hU₁_eq).trans (Finset.erase_insert hkU₂)
  let allOtherW : scheme.Ω → ({ j : Fin K // j ≠ k } → Fin L → F) :=
    fun ω j ↦ scheme.input j.1 ω
  let allOtherZ : scheme.Ω → (Π V : { V : GroupSubset K S // V ≠ v.1 }, scheme.keySpace V.1) :=
    fun ω V ↦ scheme.key V.1 ω
  let nonUserZ : scheme.Ω → (Π V : { V : GroupSubset K S // k ∉ V.1 }, scheme.keySpace V.1) :=
    fun ω V ↦ scheme.key V.1 ω
  have haeW := aemeasurable_input hmeas k
  have haeX := aemeasurable_round1Msg hmeas k
  have haeOtherW : AEMeasurable allOtherW scheme.measure :=
    (Measurable.of_eval fun (j : { j : Fin K // j ≠ k }) ↦
      measurable_input hmeas j.1).aemeasurable
  have haeOtherZ : AEMeasurable allOtherZ scheme.measure :=
    (Measurable.of_eval fun (V : { V : GroupSubset K S // V ≠ v.1 }) ↦
      measurable_key hmeas V.1).aemeasurable
  have haeNonUserZ : AEMeasurable nonUserZ scheme.measure :=
    (Measurable.of_eval fun (V : { V : GroupSubset K S // k ∉ V.1 }) ↦
      measurable_key hmeas V.1).aemeasurable
  have hWk_all_zero : condEntQ F (scheme.input k)
      (fun ω ↦ (round1Msg scheme k ω, (allOtherW ω, allOtherZ ω))) scheme.measure = 0 :=
    condEntQ_input_eq_zero_of_decodable hmeas hdec hkU₁ hU₁_erase
      (haeX.prodMk (haeOtherW.prodMk haeOtherZ)) (fun p ↦ p.1) (fun _ ↦ rfl)
      (fun p j ↦ p.2.1 ⟨j.1, fun h ↦ hkU₂ (h ▸ j.2)⟩) (fun _ _ ↦ rfl)
      (fun p j V ↦ p.2.2 ⟨V.1, fun hV ↦
        (Finset.mem_sdiff.mp (Eq.subset hU₂_eq j.2)).2 (hV ▸ V.2)⟩)
      (fun _ _ _ ↦ rfl)
  let eSplit : ((scheme.round1Space k ×
        (Π V : ↥(Finset.univ.erase v : Finset (UserKeySubset K S k)), scheme.keySpace V.1.1)) ×
      (({ j : Fin K // j ≠ k } → Fin L → F) ×
        (Π V : { V : GroupSubset K S // k ∉ V.1 }, scheme.keySpace V.1))) ≃ᵐ
      (scheme.round1Space k × (({ j : Fin K // j ≠ k } → Fin L → F) ×
        (Π V : { V : GroupSubset K S // V ≠ v.1 }, scheme.keySpace V.1))) :=
    { toFun := fun p ↦ (p.1.1, (p.2.1, fun V ↦
        if hkV : k ∈ V.1.1 then p.1.2 ⟨⟨V.1, hkV⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ V.2 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩
        else p.2.2 ⟨V.1, hkV⟩))
      invFun := fun q ↦ ((q.1, fun V ↦ q.2.2 ⟨V.1.1,
          fun h ↦ (Finset.mem_erase.mp V.2).1 (Subtype.ext h)⟩),
        (q.2.1, fun V ↦ q.2.2 ⟨V.1, fun h ↦ V.2 (h ▸ v.2)⟩))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ Prod.ext
        (Prod.ext rfl (funext fun V ↦ by
          dsimp; split_ifs with h <;> first | rfl | exact (h V.1.2).elim))
        (Prod.ext rfl (funext fun V ↦ by
          dsimp; split_ifs with h <;> first | exact (V.2 h).elim | rfl))
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦
        Prod.ext rfl (Prod.ext rfl (funext fun _ ↦ by dsimp; split_ifs <;> rfl))
      measurable_toFun := measurable_of_finite _
      measurable_invFun := measurable_of_finite _ }
  have hcomp_split : (fun ω ↦ (round1Msg scheme k ω, (allOtherW ω, allOtherZ ω))) =
      eSplit ∘ fun ω ↦ ((round1Msg scheme k ω, keySub scheme k (Finset.univ.erase v) ω),
        (allOtherW ω, nonUserZ ω)) := by
    funext ω; refine Prod.ext rfl (Prod.ext rfl (funext fun V ↦ ?_))
    dsimp [eSplit, allOtherZ, nonUserZ, keySub]; split_ifs <;> rfl
  have hind_block : (fun ω ↦ (scheme.input k ω,
      (round1Msg scheme k ω, keySub scheme k (Finset.univ.erase v) ω))) ⟂ᵢ[scheme.measure]
      (fun ω ↦ (allOtherW ω, nonUserZ ω)) := by
    have hcomp := (indepFun_user_key_input_partition hmeas hind k).comp
      (measurable_of_finite fun p : (Fin L → F) ×
          (Π V : UserKeySubset K S k, scheme.keySpace V.1) ↦
        (p.1, (scheme.round1Enc k p.1 p.2,
          fun (V : ↥(Finset.univ.erase v : Finset (UserKeySubset K S k))) ↦ p.2 V.1)))
      measurable_id
    have h1 : (fun ω ↦ (scheme.input k ω,
          (scheme.round1Enc k (scheme.input k ω) (fun V ↦ scheme.key V.1 ω),
            fun (V : ↥(Finset.univ.erase v : Finset (UserKeySubset K S k))) ↦
              scheme.key V.1.1 ω))) =
        fun ω ↦ (scheme.input k ω,
          (round1Msg scheme k ω, keySub scheme k (Finset.univ.erase v) ω)) := by
      funext ω; exact Prod.ext rfl (Prod.ext (round1Msg_def scheme k ω).symm rfl)
    rwa [← h1]
  have haeErase := aemeasurable_keySub hmeas k (Finset.univ.erase v)
  have hdrop := condEntQ_prod_right_eq_of_indepFun F haeW (haeX.prodMk haeErase)
    (haeOtherW.prodMk haeNonUserZ) hind_block
  rw [hcomp_split, condEntQ_comp_equiv_right F eSplit haeW
    ((haeX.prodMk haeErase).prodMk (haeOtherW.prodMk haeNonUserZ)), hdrop] at hWk_all_zero
  exact hWk_all_zero

/-- Tighter first-round rate converse when `1 ≤ U` and `2 ≤ S ≤ K - U`:
`1 + 1 / (Nat.choose (K - 1) (S - 1) - 1) ≤ round1Rate F scheme`. -/
theorem subregion_round1Rate_ge {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S : ℕ} (hU : 1 ≤ U) (hS2 : 2 ≤ S) (hSKU : S ≤ K - U) {L : ℕ} (hL : 0 < L)
    {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L} (hfeas : IsFeasible scheme) :
    1 + 1 / ((Nat.choose (K - 1) (S - 1) : ℝ) - 1) ≤ round1Rate F scheme := by
  have hUK : U ≤ K - 1 := by omega
  have hK2 : 2 ≤ K := by omega
  let k : Fin K := ⟨0, by omega⟩
  let l : List (UserKeySubset K S k) := (Finset.univ : Finset (UserKeySubset K S k)).toList
  have hlen : l.length = Nat.choose (K - 1) (S - 1) := by
    dsimp [l]; rw [Finset.length_toList, Finset.card_univ, card_userKeySubset (by omega) k]
  have hchoose2 : 2 ≤ Nat.choose (K - 1) (S - 1) := card_userKeySubset_ge_two hU hS2 hSKU
  have hne : l ≠ [] := fun hnil ↦ by rw [hnil, List.length_nil] at hlen; omega
  have hiter := sum_condEntInputGivenMsgKeys_erase_list hfeas hUK hL k l (Finset.nodup_toList _) hne
  have hdiff_empty : (Finset.univ : Finset (UserKeySubset K S k)) \ l.toFinset = ∅ := by
    dsimp [l]; rw [Finset.toList_toFinset, Finset.sdiff_self]
  have hsum_zero :
      (l.map fun v ↦ condEntInputGivenMsgKeys scheme k (Finset.univ.erase v)).sum = 0 := by
    refine List.sum_eq_zero fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨v, _, rfl⟩
    exact condEntInputGivenMsgKeys_erase_eq_zero hfeas hSKU k v
  rw [hdiff_empty, condEntInputGivenMsgKeys_empty hfeas hUK k, hlen, hsum_zero] at hiter
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hcomb_pos : (0 : ℝ) < (Nat.choose (K - 1) (S - 1) : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (Nat.choose (K - 1) (S - 1) : ℝ) := by exact_mod_cast hchoose2
    linarith
  have hmul : (1 : ℝ) ≤ ((Nat.choose (K - 1) (S - 1) : ℝ) - 1) * (round1Rate F scheme - 1) := by
    nlinarith
  have hdiv : 1 / ((Nat.choose (K - 1) (S - 1) : ℝ) - 1) ≤ round1Rate F scheme - 1 :=
    (div_le_iff₀ hcomb_pos).mpr (by simpa [mul_comm] using hmul)
  linarith

/-- Containment of the capacity region in the tighter subregion bound for `1 ≤ U` and
`2 ≤ S ≤ K - U`. -/
theorem capacityRegion_subset_subregion {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S : ℕ} (hU : 1 ≤ U) (hS2 : 2 ≤ S) (hSKU : S ≤ K - U) :
    CapacityRegion F K U S ⊆
      { p : ℝ × ℝ | 1 + 1 / ((Nat.choose (K - 1) (S - 1) : ℝ) - 1) ≤ p.1 ∧ 1 / (U : ℝ) ≤ p.2 } := by
  rw [capacityRegion_def]
  refine closure_minimal (fun p hp ↦ ?_) ((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_const continuous_snd))
  rcases (achievable_iff F K U S p.1 p.2).mp hp with ⟨L, hL, scheme, hfeas, hR1, hR2⟩
  exact ⟨hR1 ▸ subregion_round1Rate_ge hU hS2 hSKU hL hfeas,
    hR2 ▸ converse_round2Rate_ge_inv hU (by omega) hL hfeas⟩

/-- Strict subregion containment when `1 ≤ U` and `1 ≤ S ≤ K - U`: the unconstrained baseline
capacity region cannot be achieved. -/
theorem capacityRegion_ssubset_of_le_sub {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S : ℕ} (hU : 1 ≤ U) (hS1 : 1 ≤ S) (hSKU : S ≤ K - U) :
    CapacityRegion F K U S ⊂ { p : ℝ × ℝ | 1 ≤ p.1 ∧ 1 / (U : ℝ) ≤ p.2 } := by
  have hUK : U ≤ K - 1 := by omega
  refine ⟨capacityRegion_subset_converse hU hUK, ?_⟩
  intro hsup
  have hmem : ((1 : ℝ), 1 / (U : ℝ)) ∈ CapacityRegion F K U S := hsup ⟨le_rfl, le_rfl⟩
  rcases eq_or_lt_of_le hS1 with hS | hS2
  · rw [capacityRegion_eq_empty_of_s_eq_one hU hUK hS.symm] at hmem
    exact hmem
  · have hsub := (capacityRegion_subset_subregion hU hS2 hSKU hmem).1
    have hchoose2 : (2 : ℝ) ≤ (Nat.choose (K - 1) (S - 1) : ℝ) := by
      exact_mod_cast card_userKeySubset_ge_two hU hS2 hSKU
    have hpos : (0 : ℝ) < 1 / ((Nat.choose (K - 1) (S - 1) : ℝ) - 1) :=
      div_pos zero_lt_one (by linarith)
    linarith

end SubregionConverse

end Papers.arxiv_2204_11364
