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

public import Papers.arxiv_2204_11364.Combinatorics

/-!
# Measurability, Independence, and Uniform-Input Laws for GroupSecAggScheme

Measurability accessors, mutual independence of keys and inputs (`iIndepFun` via
`HasIndependentKeys`), disjoint-block independence, and uniformity/entropy identities for
user inputs and surviving-user sums (`arXiv:2204.11364`).

## Main declarations

- Measurability and probability accessors: `measurableSingletonClass_field`,
  `isProbabilityMeasure_of_isMeasurableScheme`, `measurableSingletonClass_keySpace`,
  `measurableSingletonClass_round1Space`, `measurableSingletonClass_round2Space`,
  `measurable_input`, `aemeasurable_input`, `measurable_key`, `aemeasurable_key`,
  `measurable_round1Enc`, `measurable_round2Enc`, `measurable_round1Msg`,
  `aemeasurable_round1Msg`, `measurable_round2Msg`, `aemeasurable_round2Msg`,
  `measurable_finset_sum_input`, `aemeasurable_finset_sum_input`.
- Joint key-input independence: `KVFamily`, `kvFamily_def`, `kvEval`, `instFintypeKVFamily`,
  `instMeasSpaceKVFamily`, `iIndepFun_kvEval`, `indepFun_disjoint_blocks_kvEval`,
  `indepFun_user_blocks`, `indepFun_input_and_rest`, `indepFun_key_and_rest`,
  `indepFun_input_round1Msg_of_s_eq_one`.
- Uniformity and entropy of input sums: `entQ_input_eq`, `map_sum_inputs_eq_uniform`,
  `entQ_sum_inputs_eq`, `indepFun_sum_inputs_of_exists_notMem`.

## Source correspondence

- `secure_aggregation_with_groupwise_keys_v7.tex`:
  - Section II: Eq. `\eqref{eq:key constraint}` (`iIndepFun_kvEval`),
    uniform inputs (`entQ_input_eq`, `entQ_sum_inputs_eq`).
  - Section II / Appendix: `indepFun_sum_inputs_of_exists_notMem`.
  - Appendix A: `indepFun_user_blocks`,
    `indepFun_input_round1Msg_of_s_eq_one`, `indepFun_key_and_rest`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2204_11364

universe u w x y

/-! ### Measurability and Independence Accessors -/

section SchemeProps

section MeasurableAccessors

variable {F : Type u} [MeasurableSpace F] {K U S L : ℕ}

/-- `MeasurableSingletonClass` on `F` extracted from `IsMeasurableScheme`. -/
lemma measurableSingletonClass_field
    {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L} (h : IsMeasurableScheme scheme) :
    MeasurableSingletonClass F :=
  h.1

/-- Probability measure instance extracted from `IsMeasurableScheme`. -/
lemma isProbabilityMeasure_of_isMeasurableScheme
    {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L} (h : IsMeasurableScheme scheme) :
    IsProbabilityMeasure scheme.measure :=
  h.2.1

/-- `MeasurableSingletonClass` on `scheme.keySpace V` extracted from `IsMeasurableScheme`. -/
lemma measurableSingletonClass_keySpace
    {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L} (h : IsMeasurableScheme scheme)
    (V : GroupSubset K S) :
    MeasurableSingletonClass (scheme.keySpace V) :=
  h.2.2.1 V

/-- `MeasurableSingletonClass` on `scheme.round1Space k` extracted from `IsMeasurableScheme`. -/
lemma measurableSingletonClass_round1Space
    {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L} (h : IsMeasurableScheme scheme)
    (k : Fin K) :
    MeasurableSingletonClass (scheme.round1Space k) :=
  h.2.2.2.1 k

/-- `MeasurableSingletonClass` on `scheme.round2Space U₁ k` from `IsMeasurableScheme`. -/
lemma measurableSingletonClass_round2Space
    {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L} (h : IsMeasurableScheme scheme)
    (U₁ : ActiveFirstRoundSets K U) (k : ↥U₁.1) :
    MeasurableSingletonClass (scheme.round2Space U₁ k) :=
  h.2.2.2.2.1 U₁ k

/-- Measurability of user `k`'s input `scheme.input k`. -/
lemma measurable_input {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (h : IsMeasurableScheme scheme) (k : Fin K) :
    Measurable (scheme.input k) :=
  h.2.2.2.2.2.1 k

/-- AE-measurability of user `k`'s input `scheme.input k`. -/
lemma aemeasurable_input {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (h : IsMeasurableScheme scheme) (k : Fin K) :
    AEMeasurable (scheme.input k) scheme.measure :=
  (measurable_input h k).aemeasurable

/-- Measurability of the group key `scheme.key V`. -/
lemma measurable_key {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (h : IsMeasurableScheme scheme) (V : GroupSubset K S) :
    Measurable (scheme.key V) :=
  h.2.2.2.2.2.2.1 V

/-- AE-measurability of the group key `scheme.key V`. -/
lemma aemeasurable_key {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (h : IsMeasurableScheme scheme) (V : GroupSubset K S) :
    AEMeasurable (scheme.key V) scheme.measure :=
  (measurable_key h V).aemeasurable

/-- Measurability of the first-round encoder map of user `k`. -/
lemma measurable_round1Enc {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (h : IsMeasurableScheme scheme) (k : Fin K) :
    Measurable fun p : (Fin L → F) × (Π V : UserKeySubset K S k, scheme.keySpace V.1) ↦
      scheme.round1Enc k p.1 p.2 :=
  h.2.2.2.2.2.2.2.1 k

/-- Measurability of the second-round encoder map of user `k ∈ U₁`. -/
lemma measurable_round2Enc {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (h : IsMeasurableScheme scheme) (U₁ : ActiveFirstRoundSets K U) (k : ↥U₁.1) :
    Measurable fun p : (Fin L → F) × (Π V : UserKeySubset K S k.1, scheme.keySpace V.1) ↦
      scheme.round2Enc U₁ k p.1 p.2 :=
  h.2.2.2.2.2.2.2.2 U₁ k

/-- Measurability of first-round message `round1Msg scheme k`. -/
lemma measurable_round1Msg {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (h : IsMeasurableScheme scheme) (k : Fin K) :
    Measurable (round1Msg scheme k) := by
  have hk_pair : Measurable fun ω : scheme.Ω ↦
      (scheme.input k ω, fun V : UserKeySubset K S k ↦ scheme.key V.1 ω) :=
    (measurable_input h k).prodMk (Measurable.of_eval fun V ↦ measurable_key h V.1)
  exact (measurable_round1Enc h k).comp hk_pair

/-- AE-measurability of first-round message `round1Msg scheme k`. -/
lemma aemeasurable_round1Msg {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (h : IsMeasurableScheme scheme) (k : Fin K) :
    AEMeasurable (round1Msg scheme k) scheme.measure :=
  (measurable_round1Msg h k).aemeasurable

/-- Measurability of second-round message `round2Msg scheme U₁ k`. -/
lemma measurable_round2Msg {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (h : IsMeasurableScheme scheme) (U₁ : ActiveFirstRoundSets K U) (k : ↥U₁.1) :
    Measurable (round2Msg scheme U₁ k) := by
  have hk_pair : Measurable fun ω : scheme.Ω ↦
      (scheme.input k.1 ω, fun V : UserKeySubset K S k.1 ↦ scheme.key V.1 ω) :=
    (measurable_input h k.1).prodMk (Measurable.of_eval fun V ↦ measurable_key h V.1)
  exact (measurable_round2Enc h U₁ k).comp hk_pair

/-- AE-measurability of second-round message `round2Msg scheme U₁ k`. -/
lemma aemeasurable_round2Msg {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (h : IsMeasurableScheme scheme) (U₁ : ActiveFirstRoundSets K U) (k : ↥U₁.1) :
    AEMeasurable (round2Msg scheme U₁ k) scheme.measure :=
  (measurable_round2Msg h U₁ k).aemeasurable

/-- Measurability of any partial sum `∑ k ∈ s, scheme.input k ω`. -/
lemma measurable_finset_sum_input [Finite F] [AddCommMonoid F]
    {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (h : IsMeasurableScheme scheme) (s : Finset (Fin K)) :
    Measurable (fun ω ↦ ∑ k ∈ s, scheme.input k ω) := by
  let _ := measurableSingletonClass_field h
  let _ : MeasurableSpace (Fin K → Fin L → F) := inferInstance
  have hcomp : (fun ω ↦ ∑ k ∈ s, scheme.input k ω) =
      (fun w : Fin K → (Fin L → F) ↦ ∑ k ∈ s, w k) ∘ fun ω k ↦ scheme.input k ω := rfl
  rw [hcomp]
  exact (measurable_of_finite _).comp (Measurable.of_eval fun k ↦ measurable_input h k)

/-- AE-measurability of any partial sum `∑ k ∈ s, scheme.input k ω`. -/
lemma aemeasurable_finset_sum_input [Finite F] [AddCommMonoid F]
    {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (h : IsMeasurableScheme scheme) (s : Finset (Fin K)) :
    AEMeasurable (fun ω ↦ ∑ k ∈ s, scheme.input k ω) scheme.measure :=
  (measurable_finset_sum_input h s).aemeasurable

end MeasurableAccessors

section KVInfrastructure

variable {F : Type u} {K U S L : ℕ}

/-- Indexed family of types covering all group keys and all user inputs. -/
def KVFamily (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) :
    GroupSubset K S ⊕ Fin K → Type (max u y) :=
  Sum.elim (fun V ↦ ULift.{u} (scheme.keySpace V)) (fun _ ↦ ULift.{y} (Fin L → F))

/-- Unfolding formula for `KVFamily`. -/
lemma kvFamily_def (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) :
    KVFamily scheme =
      Sum.elim (fun V ↦ ULift.{u} (scheme.keySpace V)) (fun _ ↦ ULift.{y} (Fin L → F)) :=
  rfl

/-- Evaluation map from `scheme.Ω` into the combined family of group keys and user inputs. -/
def kvEval (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L)
    (i : GroupSubset K S ⊕ Fin K) (ω : scheme.Ω) : KVFamily scheme i :=
  match i with
  | Sum.inl V => ULift.up (scheme.key V ω)
  | Sum.inr k => ULift.up (scheme.input k ω)

/-- Fintype instance on `KVFamily scheme i`. -/
instance instFintypeKVFamily [Fintype F] (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) :
    ∀ i : GroupSubset K S ⊕ Fin K, Fintype (KVFamily scheme i)
  | Sum.inl V => inferInstanceAs (Fintype (ULift.{u} (scheme.keySpace V)))
  | Sum.inr _ => inferInstanceAs (Fintype (ULift.{y} (Fin L → F)))

/-- MeasurableSpace instance on `KVFamily scheme i`. -/
instance instMeasSpaceKVFamily [MeasurableSpace F]
    (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) :
    ∀ i : GroupSubset K S ⊕ Fin K, MeasurableSpace (KVFamily scheme i)
  | Sum.inl V => MeasurableSpace.comap ULift.down (scheme.instMeasKey V)
  | Sum.inr _ => MeasurableSpace.comap ULift.down inferInstance

private lemma kvFamily_measurableSingleton [MeasurableSpace F]
    {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L} (h : IsMeasurableScheme scheme)
    (i : GroupSubset K S ⊕ Fin K) : MeasurableSingletonClass (KVFamily scheme i) := by
  let _ := measurableSingletonClass_field h
  cases i with
  | inl V =>
    let _ := measurableSingletonClass_keySpace h V
    exact ⟨fun x ↦ ⟨{x.down}, measurableSet_singleton _, by ext y; exact ULift.ext_iff.symm⟩⟩
  | inr k =>
    exact ⟨fun x ↦ ⟨{x.down}, measurableSet_singleton _, by ext y; exact ULift.ext_iff.symm⟩⟩

private lemma measurable_kvEval [MeasurableSpace F]
    {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (h : IsMeasurableScheme scheme) (i : GroupSubset K S ⊕ Fin K) :
    Measurable (kvEval scheme i) := by
  cases i with
  | inl V =>
    intro s hs
    change @MeasurableSet (ULift.{u} (scheme.keySpace V))
      (MeasurableSpace.comap ULift.down (scheme.instMeasKey V)) s at hs
    rcases hs with ⟨t, ht, rfl⟩
    exact measurable_key h V ht
  | inr k =>
    intro s hs
    change @MeasurableSet (ULift.{y} (Fin L → F))
      (MeasurableSpace.comap ULift.down inferInstance) s at hs
    rcases hs with ⟨t, ht, rfl⟩
    exact measurable_input h k ht

private def kvProdEquiv [MeasurableSpace F] (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) :
    (Π i : GroupSubset K S ⊕ Fin K, KVFamily scheme i) ≃ᵐ
      ((Π V : GroupSubset K S, scheme.keySpace V) × (Π _ : Fin K, Fin L → F)) where
  toFun z := (fun V ↦ (z (Sum.inl V)).down, fun k ↦ (z (Sum.inr k)).down)
  invFun p i := match i with
    | Sum.inl V => ULift.up (p.1 V)
    | Sum.inr k => ULift.up (p.2 k)
  left_inv z := by
    funext i
    cases i <;> rfl
  right_inv p := by
    cases p
    rfl
  measurable_toFun := by
    refine Measurable.prodMk (Measurable.of_eval fun V ↦ ?_) (Measurable.of_eval fun k ↦ ?_)
    · let downL : KVFamily scheme (Sum.inl V) → scheme.keySpace V := ULift.down
      have hdownL : @Measurable (KVFamily scheme (Sum.inl V)) (scheme.keySpace V)
          (instMeasSpaceKVFamily scheme (Sum.inl V)) (scheme.instMeasKey V) downL :=
        fun s hs ↦ ⟨s, hs, rfl⟩
      exact hdownL.comp (measurable_pi_apply (Sum.inl V))
    · let downR : KVFamily scheme (Sum.inr k) → (Fin L → F) := ULift.down
      have hdownR : @Measurable (KVFamily scheme (Sum.inr k)) (Fin L → F)
          (instMeasSpaceKVFamily scheme (Sum.inr k)) inferInstance downR :=
        fun s hs ↦ ⟨s, hs, rfl⟩
      exact hdownR.comp (measurable_pi_apply (Sum.inr k))
  measurable_invFun := by
    refine Measurable.of_eval fun i ↦ ?_
    cases i with
    | inl V =>
      let upL : scheme.keySpace V → KVFamily scheme (Sum.inl V) := ULift.up
      have hupL : @Measurable (scheme.keySpace V) (KVFamily scheme (Sum.inl V))
          (scheme.instMeasKey V) (instMeasSpaceKVFamily scheme (Sum.inl V)) upL := by
        intro s hs
        change @MeasurableSet (ULift.{u} (scheme.keySpace V))
          (MeasurableSpace.comap ULift.down (scheme.instMeasKey V)) s at hs
        rcases hs with ⟨t, ht, rfl⟩
        exact ht
      exact hupL.comp ((measurable_pi_apply V).comp measurable_fst)
    | inr k =>
      let upR : (Fin L → F) → KVFamily scheme (Sum.inr k) := ULift.up
      have hupR : @Measurable (Fin L → F) (KVFamily scheme (Sum.inr k))
          inferInstance (instMeasSpaceKVFamily scheme (Sum.inr k)) upR := by
        intro s hs
        change @MeasurableSet (ULift.{y} (Fin L → F))
          (MeasurableSpace.comap ULift.down inferInstance) s at hs
        rcases hs with ⟨t, ht, rfl⟩
        exact ht
      exact hupR.comp ((measurable_pi_apply k).comp measurable_snd)

end KVInfrastructure

section IndependenceLemmas

variable {F : Type u} [Field F] [Fintype F] [MeasurableSpace F] {K U S L : ℕ}

/-- Under `IsMeasurableScheme` and `HasIndependentKeys`, the combined family of all groupwise
keys `(Z_V)` and all user input vectors `(W_k)` is mutually independent (`iIndepFun`). -/
theorem iIndepFun_kvEval {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hmeas : IsMeasurableScheme scheme) (hind : HasIndependentKeys scheme) :
    iIndepFun (kvEval scheme) scheme.measure := by
  let _ := measurableSingletonClass_field hmeas
  let _ := isProbabilityMeasure_of_isMeasurableScheme hmeas
  let _ : ∀ V : GroupSubset K S, MeasurableSingletonClass (scheme.keySpace V) :=
    fun V ↦ measurableSingletonClass_keySpace hmeas V
  let _ : ∀ i, MeasurableSingletonClass (KVFamily scheme i) :=
    fun i ↦ kvFamily_measurableSingleton hmeas i
  have hcomp : (fun ω ↦ (fun V ↦ scheme.key V ω, fun k ↦ scheme.input k ω)) =
      (kvProdEquiv scheme) ∘ fun ω i ↦ kvEval scheme i ω := by
    funext ω
    rfl
  have heq : entQ F (fun ω i ↦ kvEval scheme i ω) scheme.measure =
      ∑ i : GroupSubset K S ⊕ Fin K, entQ F (kvEval scheme i) scheme.measure := by
    have hae : AEMeasurable (fun ω i ↦ kvEval scheme i ω) scheme.measure :=
      AEMeasurable.of_eval fun i ↦ (measurable_kvEval hmeas i).aemeasurable
    rw [← entQ_comp_equiv F (kvProdEquiv scheme) hae, ← hcomp,
      (hasIndependentKeys_iff scheme).mp hind, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun V _ ↦ ?_
      let eV : scheme.keySpace V ≃ᵐ KVFamily scheme (Sum.inl V) :=
        { toFun := ULift.up
          invFun := ULift.down
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          measurable_toFun := fun s hs ↦ by
            change @MeasurableSet (ULift.{u} (scheme.keySpace V))
              (MeasurableSpace.comap ULift.down (scheme.instMeasKey V)) s at hs
            rcases hs with ⟨t, ht, rfl⟩
            exact ht
          measurable_invFun := fun s hs ↦ ⟨s, hs, rfl⟩ }
      exact (entQ_comp_equiv F eV (aemeasurable_key hmeas V)).symm
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      let eK : (Fin L → F) ≃ᵐ KVFamily scheme (Sum.inr k) :=
        { toFun := ULift.up
          invFun := ULift.down
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          measurable_toFun := fun s hs ↦ by
            change @MeasurableSet (ULift.{y} (Fin L → F))
              (MeasurableSpace.comap ULift.down inferInstance) s at hs
            rcases hs with ⟨t, ht, rfl⟩
            exact ht
          measurable_invFun := fun s hs ↦ ⟨s, hs, rfl⟩ }
      exact (entQ_comp_equiv F eK (aemeasurable_input hmeas k)).symm
  exact (entQ_pi_eq_sum_iff_iIndepFun F fun i ↦ (measurable_kvEval hmeas i).aemeasurable).mp heq

/-- Any two deterministic functions reading disjoint subsets of keys and inputs are independent. -/
theorem indepFun_disjoint_blocks_kvEval
    {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hmeas : IsMeasurableScheme scheme) (hind : HasIndependentKeys scheme)
    {s₁ s₂ : Finset (GroupSubset K S ⊕ Fin K)} (hdisj : Disjoint s₁ s₂)
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : (Π i : ↥s₁, KVFamily scheme i.1) → α} {g : (Π i : ↥s₂, KVFamily scheme i.1) → β}
    (hf : Measurable f) (hg : Measurable g) :
    IndepFun (fun ω ↦ f fun i ↦ kvEval scheme i.1 ω)
      (fun ω ↦ g fun i ↦ kvEval scheme i.1 ω) scheme.measure := by
  have hindKV := iIndepFun_kvEval hmeas hind
  have hsets : IndepFun (fun ω (i : (s₁ : Set (GroupSubset K S ⊕ Fin K))) ↦ kvEval scheme i.1 ω)
      (fun ω (i : (s₂ : Set (GroupSubset K S ⊕ Fin K))) ↦ kvEval scheme i.1 ω) scheme.measure :=
    hindKV.indepFun_set (s₁ : Set _) (s₂ : Set _) (Finset.disjoint_coe.mpr hdisj)
      (measurable_kvEval hmeas)
  exact hsets.comp hf hg

end IndependenceLemmas

section BlockIndependence

private lemma mem_kvBlock {F : Type u} [Finite F] [MeasurableSpace F] {K U S L : ℕ}
    {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hmeas : IsMeasurableScheme scheme)
    (sK : Finset (GroupSubset K S)) (sW : Finset (Fin K)) :
    Measurable (fun z : (Π i : ↥(sK.disjSum sW), KVFamily scheme i.1) ↦
      (fun V : ↥sK ↦ (z ⟨Sum.inl V.1,
          Finset.mem_disjSum.mpr (Or.inl ⟨V.1, V.2, rfl⟩)⟩).down,
        fun k : ↥sW ↦ (z ⟨Sum.inr k.1,
          Finset.mem_disjSum.mpr (Or.inr ⟨k.1, k.2, rfl⟩)⟩).down)) := by
  let _ := Fintype.ofFinite F
  let _ := measurableSingletonClass_field hmeas
  let _ : ∀ V : GroupSubset K S, MeasurableSingletonClass (scheme.keySpace V) :=
    fun V ↦ measurableSingletonClass_keySpace hmeas V
  let _ : ∀ i, MeasurableSingletonClass (KVFamily scheme i) :=
    fun i ↦ kvFamily_measurableSingleton hmeas i
  exact measurable_of_finite _

variable {F : Type u} [Field F] [Fintype F] [MeasurableSpace F] {K U S L : ℕ}

/-- Disjoint sets of keys and user inputs are mutually independent blocks. -/
theorem indepFun_user_blocks {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hmeas : IsMeasurableScheme scheme) (hind : HasIndependentKeys scheme)
    {sK₁ sK₂ : Finset (GroupSubset K S)} {sW₁ sW₂ : Finset (Fin K)}
    (hK : Disjoint sK₁ sK₂) (hW : Disjoint sW₁ sW₂) :
    IndepFun
      (fun ω ↦ (fun V : ↥sK₁ ↦ scheme.key V.1 ω, fun k : ↥sW₁ ↦ scheme.input k.1 ω))
      (fun ω ↦ (fun V : ↥sK₂ ↦ scheme.key V.1 ω, fun k : ↥sW₂ ↦ scheme.input k.1 ω))
      scheme.measure := by
  have hdisj : Disjoint (sK₁.disjSum sW₁) (sK₂.disjSum sW₂) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    cases i with
    | inl V =>
      rcases Finset.mem_disjSum.mp hi1 with ⟨a, ha, hae⟩ | ⟨_, _, hbe⟩
      · rcases Finset.mem_disjSum.mp hi2 with ⟨c, hc, hce⟩ | ⟨_, _, hde⟩
        · exact Finset.disjoint_left.mp hK (Sum.inl.inj hae ▸ ha) (Sum.inl.inj hce ▸ hc)
        · cases hde
      · cases hbe
    | inr k =>
      rcases Finset.mem_disjSum.mp hi1 with ⟨_, _, hae⟩ | ⟨b, hb, hbe⟩
      · cases hae
      · rcases Finset.mem_disjSum.mp hi2 with ⟨_, _, hce⟩ | ⟨d, hd, hde⟩
        · cases hce
        · exact Finset.disjoint_left.mp hW (Sum.inr.inj hbe ▸ hb) (Sum.inr.inj hde ▸ hd)
  exact indepFun_disjoint_blocks_kvEval hmeas hind hdisj
    (mem_kvBlock hmeas sK₁ sW₁) (mem_kvBlock hmeas sK₂ sW₂)

/-- Each input `W_k` is independent of all group keys and other inputs `W_j` (`j ≠ k`). -/
theorem indepFun_input_and_rest {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hmeas : IsMeasurableScheme scheme) (hind : HasIndependentKeys scheme) (k : Fin K) :
    IndepFun (scheme.input k)
      (fun ω ↦ (fun V : GroupSubset K S ↦ scheme.key V ω,
        fun j : { j : Fin K // j ≠ k } ↦ scheme.input j.1 ω))
      scheme.measure := by
  let _ := measurableSingletonClass_field hmeas
  have hblk := indepFun_user_blocks hmeas hind
    (sK₁ := ∅) (sK₂ := Finset.univ) (sW₁ := {k}) (sW₂ := Finset.univ.erase k)
    (Finset.disjoint_empty_left _) (by simp)
  let _ : ∀ V : GroupSubset K S, MeasurableSingletonClass (scheme.keySpace V) :=
    fun V ↦ measurableSingletonClass_keySpace hmeas V
  let φ₁ : ((Π V : ↥(∅ : Finset (GroupSubset K S)), scheme.keySpace V.1) ×
      (↥({k} : Finset (Fin K)) → Fin L → F)) → (Fin L → F) :=
    fun p ↦ p.2 ⟨k, Finset.mem_singleton_self k⟩
  let φ₂ : ((Π V : ↥(Finset.univ : Finset (GroupSubset K S)), scheme.keySpace V.1) ×
      (↥(Finset.univ.erase k : Finset (Fin K)) → Fin L → F)) →
      ((Π V : GroupSubset K S, scheme.keySpace V) × ({ j : Fin K // j ≠ k } → Fin L → F)) :=
    fun p ↦ (fun V ↦ p.1 ⟨V, Finset.mem_univ V⟩,
      fun j ↦ p.2 ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩⟩)
  exact hblk.comp (measurable_of_finite φ₁) (measurable_of_finite φ₂)

/-- Each group key `Z_V` is independent of all other group keys and all user inputs. -/
theorem indepFun_key_and_rest {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hmeas : IsMeasurableScheme scheme) (hind : HasIndependentKeys scheme)
    (V : GroupSubset K S) :
    IndepFun (scheme.key V)
      (fun ω ↦ (fun V' : { V' : GroupSubset K S // V' ≠ V } ↦ scheme.key V'.1 ω,
        fun k : Fin K ↦ scheme.input k ω))
      scheme.measure := by
  let _ := measurableSingletonClass_field hmeas
  have hblk := indepFun_user_blocks hmeas hind
    (sK₁ := {V}) (sK₂ := Finset.univ.erase V) (sW₁ := ∅) (sW₂ := Finset.univ)
    (by simp) (Finset.disjoint_empty_left _)
  let _ : ∀ V' : GroupSubset K S, MeasurableSingletonClass (scheme.keySpace V') :=
    fun V' ↦ measurableSingletonClass_keySpace hmeas V'
  let φ₁ : ((Π V' : ↥({V} : Finset (GroupSubset K S)), scheme.keySpace V'.1) ×
      (↥(∅ : Finset (Fin K)) → Fin L → F)) → scheme.keySpace V :=
    fun p ↦ p.1 ⟨V, Finset.mem_singleton_self V⟩
  let φ₂ : ((Π V' : ↥(Finset.univ.erase V : Finset (GroupSubset K S)), scheme.keySpace V'.1) ×
      (↥(Finset.univ : Finset (Fin K)) → Fin L → F)) →
      ((Π V' : { V' : GroupSubset K S // V' ≠ V }, scheme.keySpace V'.1) × (Fin K → Fin L → F)) :=
    fun p ↦ (fun V' ↦ p.1 ⟨V'.1, Finset.mem_erase.mpr ⟨V'.2, Finset.mem_univ V'.1⟩⟩,
      fun k ↦ p.2 ⟨k, Finset.mem_univ k⟩)
  exact hblk.comp (measurable_of_finite φ₁) (measurable_of_finite φ₂)

/-- When `S = 1`, `(W_k, Z_{{k}})` and `X_k` for user `k` are independent of all remaining users'
`(W_j, Z_{{j}})`. -/
theorem indepFun_input_round1Msg_of_s_eq_one
    {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hmeas : IsMeasurableScheme scheme) (hind : HasIndependentKeys scheme) (hS : S = 1)
    (k : Fin K) :
    IndepFun (fun ω ↦ (scheme.input k ω, round1Msg scheme k ω))
      (fun ω ↦ fun j : { j : Fin K // j ≠ k } ↦ (scheme.input j.1 ω,
        fun V : UserKeySubset K S j.1 ↦ scheme.key V.1 ω))
      scheme.measure := by
  let _ := measurableSingletonClass_field hmeas
  subst hS
  let sK₁ : Finset (GroupSubset K 1) := Finset.univ.filter fun V ↦ k ∈ V.1
  let sK₂ : Finset (GroupSubset K 1) := Finset.univ.filter fun V ↦ k ∉ V.1
  have hK : Disjoint sK₁ sK₂ := by
    rw [Finset.disjoint_left]
    intro V h1 h2
    simp only [sK₁, sK₂, Finset.mem_filter] at h1 h2
    exact h2.2 h1.2
  have hblk := indepFun_user_blocks hmeas hind (sK₁ := sK₁) (sK₂ := sK₂)
    (sW₁ := {k}) (sW₂ := Finset.univ.erase k) hK (by simp)
  let _ : ∀ V : GroupSubset K 1, MeasurableSingletonClass (scheme.keySpace V) :=
    fun V ↦ measurableSingletonClass_keySpace hmeas V
  let φ₁ : ((Π V : ↥sK₁, scheme.keySpace V.1) × (↥({k} : Finset (Fin K)) → Fin L → F)) →
      ((Fin L → F) × scheme.round1Space k) :=
    fun p ↦
      let w := p.2 ⟨k, Finset.mem_singleton_self k⟩
      let zk : Π V : UserKeySubset K 1 k, scheme.keySpace V.1 :=
        fun V ↦ p.1 ⟨V.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, V.2⟩⟩
      (w, scheme.round1Enc k w zk)
  let φ₂ : ((Π V : ↥sK₂, scheme.keySpace V.1) ×
      (↥(Finset.univ.erase k : Finset (Fin K)) → Fin L → F)) →
      (Π j : { j : Fin K // j ≠ k },
        (Fin L → F) × (Π V : UserKeySubset K 1 j.1, scheme.keySpace V.1)) :=
    fun p j ↦
      (p.2 ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩⟩,
        fun V ↦
          have hnotk : k ∉ V.1.1 := by
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp V.1.2
            have hjx : j.1 = x := by
              have hmem := V.2
              rw [hx, Finset.mem_singleton] at hmem
              exact hmem
            intro hkmem
            rw [hx, Finset.mem_singleton] at hkmem
            exact j.2 (hjx.trans hkmem.symm)
          p.1 ⟨V.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotk⟩⟩)
  exact hblk.comp (measurable_of_finite φ₁) (measurable_of_finite φ₂)

/-- Every user's input `W_k` has base-`q` entropy `L`. -/
theorem entQ_input_eq {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hmeas : IsMeasurableScheme scheme) (hunif : HasUniformInputs scheme) (k : Fin K) :
    entQ F (scheme.input k) scheme.measure = L := by
  let _ := measurableSingletonClass_field hmeas
  exact entQ_uniform_fin_fun F (hunif k)

/-- The sum `∑ k ∈ s, W_k` over any nonempty subset `s ⊆ [K]` is uniformly distributed on
`Fin L → F`. -/
theorem map_sum_inputs_eq_uniform {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hmeas : IsMeasurableScheme scheme) (hunif : HasUniformInputs scheme)
    (hind : HasIndependentKeys scheme) {s : Finset (Fin K)} (hs : s.Nonempty) :
    scheme.measure.map (fun ω ↦ ∑ k ∈ s, scheme.input k ω) =
      (PMF.uniformFintype (Fin L → F)).toMeasure := by
  let _ := measurableSingletonClass_field hmeas
  let _ := isProbabilityMeasure_of_isMeasurableScheme hmeas
  obtain ⟨k₀, hk₀⟩ := hs
  have hsplit : (fun ω ↦ ∑ k ∈ s, scheme.input k ω) =
      fun ω ↦ (∑ k ∈ s.erase k₀, scheme.input k ω) + scheme.input k₀ ω := by
    funext ω
    rw [← Finset.add_sum_erase s (fun k ↦ scheme.input k ω) hk₀, add_comm]
  rw [hsplit]
  have hind_rest := indepFun_input_and_rest hmeas hind k₀
  let f : ((Π V : GroupSubset K S, scheme.keySpace V) ×
      ({ j : Fin K // j ≠ k₀ } → Fin L → F)) → (Fin L → F) :=
    fun p ↦ ∑ k ∈ (s.erase k₀).attach, p.2 ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
  have hind_sum : (fun ω ↦ ∑ k ∈ s.erase k₀, scheme.input k ω) ⟂ᵢ[scheme.measure]
      (scheme.input k₀) := by
    have hcomp : (fun ω ↦ ∑ k ∈ s.erase k₀, scheme.input k ω) =
        f ∘ fun ω ↦ (fun V ↦ scheme.key V ω, fun j : { j : Fin K // j ≠ k₀ } ↦
          scheme.input j.1 ω) := by
      funext ω
      dsimp [f]
      rw [← Finset.sum_attach (s.erase k₀) fun k ↦ scheme.input k ω]
    rw [hcomp]
    let _ : ∀ V : GroupSubset K S, MeasurableSingletonClass (scheme.keySpace V) :=
      fun V ↦ measurableSingletonClass_keySpace hmeas V
    exact hind_rest.symm.comp (measurable_of_finite f) measurable_id
  have hres := indepFun_add_of_indepFun_uniform
    (aemeasurable_finset_sum_input hmeas (s.erase k₀)) (aemeasurable_input hmeas k₀)
    hind_sum (hunif k₀) (measurable_id)
  exact hres.2

/-- Base-`q` entropy of the sum `∑ k ∈ s, W_k` over any nonempty subset `s ⊆ [K]` equals `L`. -/
theorem entQ_sum_inputs_eq {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hmeas : IsMeasurableScheme scheme) (hunif : HasUniformInputs scheme)
    (hind : HasIndependentKeys scheme) {s : Finset (Fin K)} (hs : s.Nonempty) :
    entQ F (fun ω ↦ ∑ k ∈ s, scheme.input k ω) scheme.measure = L := by
  let _ := measurableSingletonClass_field hmeas
  exact entQ_uniform_fin_fun F (map_sum_inputs_eq_uniform hmeas hunif hind hs)

/-- If `k₀ ∈ U₁'.1` and `k₀ ∉ U₁.1`, then `∑ j ∈ U₁'.1, W_j` is independent of
`(∑ k ∈ U₁.1, W_k, (X_k : k ∈ U₁))` (used for the `R₂ ≥ 1/U` step in Lemma 1). -/
theorem indepFun_sum_inputs_of_exists_notMem
    {scheme : GroupSecAggScheme.{u, w, x, y} F K U S L}
    (hmeas : IsMeasurableScheme scheme) (hunif : HasUniformInputs scheme)
    (hind : HasIndependentKeys scheme) (U₁ U₁' : ActiveFirstRoundSets K U)
    {k₀ : Fin K} (hk₀_mem : k₀ ∈ U₁'.1) (hk₀_not : k₀ ∉ U₁.1) :
    IndepFun (fun ω ↦ ∑ j ∈ U₁'.1, scheme.input j ω)
      (fun ω ↦ (∑ k ∈ U₁.1, scheme.input k ω, fun k : ↥U₁.1 ↦ round1Msg scheme k.1 ω))
      scheme.measure := by
  let _ := measurableSingletonClass_field hmeas
  let _ := isProbabilityMeasure_of_isMeasurableScheme hmeas
  let _ : ∀ V : GroupSubset K S, MeasurableSingletonClass (scheme.keySpace V) :=
    fun V ↦ measurableSingletonClass_keySpace hmeas V
  let base : scheme.Ω →
      ((Π V : GroupSubset K S, scheme.keySpace V) × ({ j : Fin K // j ≠ k₀ } → Fin L → F)) :=
    fun ω ↦ (fun V ↦ scheme.key V ω, fun j ↦ scheme.input j.1 ω)
  have hbase_meas : Measurable base :=
    (Measurable.of_eval fun V ↦ measurable_key hmeas V).prodMk
      (Measurable.of_eval fun j ↦ measurable_input hmeas j.1)
  let fsum : ((Π V : GroupSubset K S, scheme.keySpace V) ×
      ({ j : Fin K // j ≠ k₀ } → Fin L → F)) → (Fin L → F) :=
    fun p ↦ ∑ j ∈ (U₁'.1.erase k₀).attach, p.2 ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
  let gpair : ((Π V : GroupSubset K S, scheme.keySpace V) ×
      ({ j : Fin K // j ≠ k₀ } → Fin L → F)) →
      ((Fin L → F) × (Π k : ↥U₁.1, scheme.round1Space k.1)) :=
    fun p ↦
      (∑ k ∈ U₁.1.attach, p.2 ⟨k.1, fun h ↦ hk₀_not (h ▸ k.2)⟩,
        fun k ↦ scheme.round1Enc k.1 (p.2 ⟨k.1, fun h ↦ hk₀_not (h ▸ k.2)⟩)
          fun V ↦ p.1 V.1)
  have hind_k₀ := (indepFun_input_and_rest hmeas hind k₀).symm
  have hotp := indepFun_add_of_indepFun_uniform hbase_meas.aemeasurable
    (aemeasurable_input hmeas k₀) hind_k₀ (hunif k₀) (measurable_of_finite fsum)
  have hpair : IndepFun (fun ω ↦ fsum (base ω) + scheme.input k₀ ω) (fun ω ↦ gpair (base ω))
      scheme.measure :=
    hotp.1.symm.comp measurable_id (measurable_of_finite gpair)
  have hsum_eq : (fun ω ↦ fsum (base ω) + scheme.input k₀ ω) =
      fun ω ↦ ∑ j ∈ U₁'.1, scheme.input j ω := by
    funext ω
    dsimp [fsum, base]
    rw [Finset.sum_attach (U₁'.1.erase k₀) fun j ↦ scheme.input j ω, add_comm,
      Finset.add_sum_erase U₁'.1 (fun j ↦ scheme.input j ω) hk₀_mem]
  have hgpair_eq : (fun ω ↦ gpair (base ω)) =
      fun ω ↦ (∑ k ∈ U₁.1, scheme.input k ω, fun k : ↥U₁.1 ↦ round1Msg scheme k.1 ω) := by
    funext ω
    dsimp [gpair, base]
    rw [Finset.sum_attach U₁.1 fun k ↦ scheme.input k ω]
    simp_rw [← round1Msg_def]
  rwa [hsum_eq, hgpair_eq] at hpair

end BlockIndependence

end SchemeProps

end Papers.arxiv_2204_11364
