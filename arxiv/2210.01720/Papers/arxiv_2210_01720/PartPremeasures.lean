module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Van Belle, "A categorical proof of
   the Carath\'eodory extension theorem", arXiv:2210.01720, https://arxiv.org/abs/2210.01720.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_01720.Premeasures

import Mathlib.Basic.Countable.Basic
import Mathlib.CategoryTheory.Limits.HasLimits

/-!
# Partial Premeasurable Representations of Outer and Inner Premeasures

Formalization of Section 6.2 (through Proposition 6.9) of `arXiv:2210.01720`, representing
outer premeasures, inner premeasures, and premeasures on `(X, ℬ)` as lax, colax, and strict
`Σ`-transformations on `CountablePartPreMble` (`PartPreMble_c`).

## Main declarations
- `partF`, `partG`, `partG_preservesSup_inj`, `partG_preservesInf_inj`.
- `OuterPremeasure.toPartLaxTrans`, `InnerPremeasure.toPartColaxTrans`,
  `Premeasure.toPartStrictTrans` (Proposition 6.6).
- `onePartObj`, `natPartObj`, `partResOne`, `partResOne_preimage`, `eval_of_sigmaTrans`,
  `empty_of_sigmaTrans`, `mono_of_sigmaTrans`, `partNatSeqHom`, `natToOnePart`,
  `sigmaTrans_le_top_part`.
- `outerPremeasureOrderIso`, `innerPremeasureOrderIso`, `premeasureOrderIsoPart` (Theorem 6.7).
- `CountablePartPreMble.hasFiniteWidePullbacks`, `CountablePartPreMble.hasPullbacks`,
  `CountablePartPreMble.forget_preservesFiniteWidePullbacks`,
  `CountablePartPreMble.forget_preservesPullbacks`, `partF_preservesWidePullback` (Lemma 6.8).
- `partG_preservesDirectedSup` (Proposition 6.9).

## Source correspondence
- Ruben Van Belle, *"A categorical proof of the Carathéodory extension theorem"*,
  `arXiv:2210.01720`, Section 6.2 (Propositions 6.6 and 6.9, Theorem 6.7, Lemma 6.8).

## Formalization Notes
- Lemma 6.8 fails on `Part_c^f` (`CountablePartFinSet`); it holds on the repaired domain category
  `CountablePartPreMble`.
- For a non-surjective injective partial map `f ∈ Σ`, `partG.map f` preserves all `sSup` and all
  nonempty `sInf` (it sends `sInf ∅ = ⊤` to `0` off the range of `f`).
-/

public section

namespace Papers.arxiv_2210_01720

open CategoryTheory Bicategory Limits Function
open scoped ENNReal

attribute [local instance] StrictPosetFunctor.instPartialOrder
attribute [local instance] CountableFinSet.countable
attribute [local instance] CountablePreMble.countable
attribute [local instance] CountablePartFinSet.countable
attribute [local instance] CountablePartPreMble.countable
universe w u

/-! ### Section 1: Partial 2-Functors `partF`, `partG` and Proposition 6.6 -/

/-- The strict 2-functor `F_ℬ : PartPreMble_c → Pos` sending `A` to `PartPreMble(X, A)`. -/
@[expose] def partF (X : PremeasurableSpace.{u}) :
    StrictPosetFunctor.{u, u, u + 1, u} CountablePartPreMble.{u} where
  obj A := PartPreMbleHom X A.toPremeasurableSpace
  instPartialOrder _ := inferInstance
  map f := ⟨fun x ↦ x.comp f, fun _ _ h ↦ PartPreMbleHom.comp_mono h le_rfl⟩
  map_id _ := OrderHom.ext _ _ (funext fun x ↦ PartPreMbleHom.comp_id x)
  map_comp _ _ := OrderHom.ext _ _ (funext fun x ↦ (PartPreMbleHom.comp_assoc x _ _).symm)
  map₂ η _ := PartPreMbleHom.comp_mono le_rfl (leOfHom η)

@[simp] lemma partF_map_apply (X : PremeasurableSpace.{u}) {A B : CountablePartPreMble.{u}}
    (f : A ⟶ B) (x : (partF X).obj A) : (partF X).map f x = x.comp f := by rfl

/-- The strict 2-functor `G : PartPreMble_c → Pos` sending `A` to `A → [0, ∞]`. -/
@[expose] noncomputable def partG :
    StrictPosetFunctor.{u, u, u + 1, u} CountablePartPreMble.{u} where
  obj A := A.carrier → ℝ≥0∞
  instPartialOrder _ := inferInstance
  map f := ⟨fun p b ↦ ∑' a : { a : _ // b ∈ f.toFun a }, p a.1,
    fun _ _ h b ↦ tsum_le_tsum fun a ↦ h a.1⟩
  map_id A := by
    ext p a
    change ∑' x : { x : A.carrier // a ∈ (PartPreMbleHom.id A.toPremeasurableSpace).toFun x },
      p x.1 = p a
    exact tsum_eq_single
      (⟨a, (PartPreMbleHom.mem_id_iff _ _ _).mpr rfl⟩ :
        { x : A.carrier // a ∈ (PartPreMbleHom.id A.toPremeasurableSpace).toFun x })
      fun ⟨_, hx⟩ hne ↦ (hne (Subtype.ext ((PartPreMbleHom.mem_id_iff _ _ _).mp hx))).elim
  map_comp {A B D} f g := by
    ext p d
    change ∑' a : { a : A.carrier // d ∈ (f.comp g).toFun a }, p a.1 =
      ∑' b : { b : B.carrier // d ∈ g.toFun b },
        ∑' a : { a : A.carrier // b.1 ∈ f.toFun a }, p a.1
    let T := Σ b : { b : B.carrier // d ∈ g.toFun b }, { a : A.carrier // b.1 ∈ f.toFun a }
    let e : { a : A.carrier // d ∈ (f.comp g).toFun a } ≃ T :=
      ⟨fun a ↦ let h := (PartPreMbleHom.mem_comp_iff f g _ _).mp a.2
         ⟨⟨h.choose, h.choose_spec.2⟩, ⟨a.1, h.choose_spec.1⟩⟩,
       fun s ↦ ⟨s.2.1, (PartPreMbleHom.mem_comp_iff f g _ _).mpr ⟨s.1.1, s.2.2, s.1.2⟩⟩,
       fun _ ↦ rfl,
       fun ⟨⟨b, hgb⟩, ⟨a, hfa⟩⟩ ↦ by
         have h := (PartPreMbleHom.mem_comp_iff f g a d).mp
           ((PartPreMbleHom.mem_comp_iff f g a d).mpr ⟨b, hfa, hgb⟩)
         cases Part.mem_unique h.choose_spec.1 hfa; rfl⟩
    exact (Equiv.tsum_eq e (fun s : T ↦ p s.2.1)).trans (tsum_sigma' (fun s : T ↦ p s.2.1))
  map₂ {A B} {f g} η p b := by
    let ι : { a : A.carrier // b ∈ f.toFun a } → { a : A.carrier // b ∈ g.toFun a } :=
      fun a ↦ ⟨a.1, (PartPreMbleHom.le_iff.mp (leOfHom η)) a.1 b a.2⟩
    have hinj : Function.Injective ι :=
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : { a : A.carrier // b ∈ g.toFun a } ↦ x.1) h)
    exact tsum_comp_le_tsum_of_injective hinj (fun a ↦ p a.1)

@[simp] lemma partG_map_apply {A B : CountablePartPreMble.{u}} (f : A ⟶ B) (p : partG.obj A)
    (b : B.carrier) :
    partG.map f p b = ∑' a : { a : A.carrier // b ∈ f.toFun a }, p a.1 := by rfl

@[instance_reducible]
noncomputable instance instCompleteLatticePartG (A : CountablePartPreMble.{u}) :
    CompleteLattice (partG.obj A) :=
  inferInstanceAs (CompleteLattice (A.carrier → ℝ≥0∞))

/-- For every injective partial map `f ∈ Σ`, `partG.map f` preserves all joins. -/
theorem partG_preservesSup_inj {A B : CountablePartPreMble.{u}} {f : A ⟶ B}
    (hf : injPartMorphism f) (S : Set (partG.obj A)) :
    partG.map f (sSup S) = sSup (partG.map f '' S) := by
  have hf' := (injPartMorphism_iff f).mp hf
  let S₀ : Set (A.carrier → ℝ≥0∞) := S
  let push : (A.carrier → ℝ≥0∞) → (B.carrier → ℝ≥0∞) :=
    fun p b ↦ ∑' a : { a : A.carrier // b ∈ f.toFun a }, p a.1
  change push (sSup S₀) = sSup (push '' S₀)
  funext b
  rw [sSup_apply]
  by_cases h : ∃ a : A.carrier, b ∈ f.toFun a
  · obtain ⟨a₀, ha₀⟩ := h
    have htsum : ∀ p : A.carrier → ℝ≥0∞, push p b = p a₀ := fun p ↦
      tsum_eq_single (⟨a₀, ha₀⟩ : { a : A.carrier // b ∈ f.toFun a })
        fun ⟨_, ha⟩ hne ↦ (hne (Subtype.ext (hf' ha ha₀))).elim
    rw [htsum, sSup_apply]
    exact le_antisymm
      (iSup_le fun ⟨p, hp⟩ ↦
        le_iSup_of_le ⟨push p, ⟨p, hp, rfl⟩⟩ (show p a₀ ≤ push p b by rw [htsum]))
      (iSup_le fun ⟨_, ⟨p, hp, rfl⟩⟩ ↦
        le_iSup_of_le ⟨p, hp⟩ (show push p b ≤ p a₀ by rw [htsum]))
  · have : IsEmpty { a : A.carrier // b ∈ f.toFun a } := ⟨fun ⟨a, ha⟩ ↦ h ⟨a, ha⟩⟩
    have htsum : ∀ p : A.carrier → ℝ≥0∞, push p b = 0 := fun _ ↦ tsum_empty
    rw [htsum]
    exact (le_antisymm (iSup_le fun ⟨_, ⟨p, _, rfl⟩⟩ ↦ show push p b ≤ 0 by rw [htsum])
      zero_le).symm

/-- For every injective partial map `f ∈ Σ`, `partG.map f` preserves all nonempty meets. -/
theorem partG_preservesInf_inj {A B : CountablePartPreMble.{u}} {f : A ⟶ B}
    (hf : injPartMorphism f) {S : Set (partG.obj A)} (hS : S.Nonempty) :
    partG.map f (sInf S) = sInf (partG.map f '' S) := by
  have hf' := (injPartMorphism_iff f).mp hf
  let S₀ : Set (A.carrier → ℝ≥0∞) := S
  let push : (A.carrier → ℝ≥0∞) → (B.carrier → ℝ≥0∞) :=
    fun p b ↦ ∑' a : { a : A.carrier // b ∈ f.toFun a }, p a.1
  change push (sInf S₀) = sInf (push '' S₀)
  funext b
  rw [sInf_apply]
  by_cases h : ∃ a : A.carrier, b ∈ f.toFun a
  · obtain ⟨a₀, ha₀⟩ := h
    have htsum : ∀ p : A.carrier → ℝ≥0∞, push p b = p a₀ := fun p ↦
      tsum_eq_single (⟨a₀, ha₀⟩ : { a : A.carrier // b ∈ f.toFun a })
        fun ⟨_, ha⟩ hne ↦ (hne (Subtype.ext (hf' ha ha₀))).elim
    rw [htsum, sInf_apply]
    exact le_antisymm
      (le_iInf fun ⟨_, ⟨p, hp, rfl⟩⟩ ↦
        iInf_le_of_le ⟨p, hp⟩ (show p a₀ ≤ push p b by rw [htsum]))
      (le_iInf fun ⟨p, hp⟩ ↦
        iInf_le_of_le ⟨push p, ⟨p, hp, rfl⟩⟩ (show push p b ≤ p a₀ by rw [htsum]))
  · have : IsEmpty { a : A.carrier // b ∈ f.toFun a } := ⟨fun ⟨a, ha⟩ ↦ h ⟨a, ha⟩⟩
    have htsum : ∀ p : A.carrier → ℝ≥0∞, push p b = 0 := fun _ ↦ tsum_empty
    rw [htsum]; obtain ⟨p₀, hp₀⟩ := hS
    exact (le_antisymm (iInf_le_of_le ⟨push p₀, ⟨p₀, hp₀, rfl⟩⟩ (htsum p₀).le) zero_le).symm

private lemma partPreimage_iUnion_fibers {X : PremeasurableSpace.{u}}
    {A B : CountablePartPreMble.{u}} (f : A ⟶ B) (x : (partF X).obj A) (b : B.carrier) :
    (⋃ a : { a : A.carrier // b ∈ f.toFun a }, x.toFun.preimage {a.1}) =
      (x.comp f).toFun.preimage {b} := by
  let x' : PartPreMbleHom X A.toPremeasurableSpace := x
  ext u
  rw [Set.mem_iUnion]
  change (∃ a : { a : A.carrier // b ∈ f.toFun a }, u ∈ x'.toFun.preimage {a.1}) ↔
    u ∈ (x'.comp f).toFun.preimage {b}
  simp only [PFun.mem_preimage, Set.mem_singleton_iff, exists_eq_left,
    PartPreMbleHom.mem_comp_iff]
  exact ⟨fun ⟨⟨a, hab⟩, hua⟩ ↦ ⟨a, hua, hab⟩, fun ⟨a, hua, hab⟩ ↦ ⟨⟨a, hab⟩, hua⟩⟩

private lemma partPreimage_pairwise_disjoint {X : PremeasurableSpace.{u}}
    {A B : CountablePartPreMble.{u}} (f : A ⟶ B) (x : (partF X).obj A) (b : B.carrier) :
    Pairwise
      (Disjoint on fun a : { a : A.carrier // b ∈ f.toFun a } ↦ x.toFun.preimage {a.1}) := by
  intro a₁ a₂ hne
  change Disjoint (x.toFun.preimage {a₁.1}) (x.toFun.preimage {a₂.1})
  rw [Set.disjoint_left]; intro u hu₁ hu₂
  simp only [PFun.mem_preimage, Set.mem_singleton_iff, exists_eq_left] at hu₁ hu₂
  exact hne (Subtype.ext (Part.mem_unique hu₁ hu₂))

private noncomputable def mkPartSigmaTrans {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    (μ : { B : Set X // B ∈ ℬ } → ℝ≥0∞) (hmono : Monotone μ) (h0 : μ ⟨∅, hℬ.empty_mem⟩ = 0) :
    SigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism where
  app A :=
    { obj := fun x a ↦ μ ⟨x.toFun.preimage {a}, x.preimage_mem (A.singleton_mem a)⟩
      map := fun hxy ↦ homOfLE fun a ↦ hmono fun u hu ↦ by
        simp only [PFun.mem_preimage, Set.mem_singleton_iff, exists_eq_left] at hu ⊢
        exact (PartPreMbleHom.le_iff.mp (leOfHom hxy)) u a hu
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  strict_mem {A B f} hf x := by
    have hf' := (injPartMorphism_iff f).mp hf
    let x' : PartPreMbleHom ⟨X, ℬ, hℬ⟩ A.toPremeasurableSpace := x
    funext b
    change ∑' a : { a : A.carrier // b ∈ f.toFun a },
      μ ⟨x'.toFun.preimage {a.1}, x'.preimage_mem (A.singleton_mem a.1)⟩ =
      μ ⟨(x'.comp f).toFun.preimage {b}, (x'.comp f).preimage_mem (B.singleton_mem b)⟩
    by_cases h : ∃ a : A.carrier, b ∈ f.toFun a
    · obtain ⟨a₀, ha₀⟩ := h
      rw [tsum_eq_single (⟨a₀, ha₀⟩ : { a : A.carrier // b ∈ f.toFun a })
        fun ⟨_, ha⟩ hne ↦ (hne (Subtype.ext (hf' ha ha₀))).elim]
      congr 1; apply Subtype.ext
      change x'.toFun.preimage {a₀} = (x'.comp f).toFun.preimage {b}
      rw [← partPreimage_iUnion_fibers f x' b]
      ext u; simp only [Set.mem_iUnion]
      exact ⟨fun hu ↦ ⟨⟨a₀, ha₀⟩, hu⟩, fun ⟨⟨_, ha⟩, hu⟩ ↦ hf' ha ha₀ ▸ hu⟩
    · have hempty : IsEmpty { a : A.carrier // b ∈ f.toFun a } := ⟨fun ⟨a, ha⟩ ↦ h ⟨a, ha⟩⟩
      rw [tsum_empty]
      have hpre : (x'.comp f).toFun.preimage {b} = ∅ := by
        rw [← partPreimage_iUnion_fibers f x' b]; ext u
        simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
        exact fun a ↦ hempty.elim a
      have hsub : (⟨(x'.comp f).toFun.preimage {b},
          (x'.comp f).preimage_mem (B.singleton_mem b)⟩ : { s : Set X // s ∈ ℬ }) =
          ⟨∅, hℬ.empty_mem⟩ := Subtype.ext hpre
      rw [hsub, h0]

private lemma mkPartSigmaTrans_app_obj {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    (μ : { B : Set X // B ∈ ℬ } → ℝ≥0∞) (hmono : Monotone μ) (h0 : μ ⟨∅, hℬ.empty_mem⟩ = 0)
    (A : CountablePartPreMble.{u}) (x : (partF ⟨X, ℬ, hℬ⟩).obj A) (a : A.carrier) :
    (((mkPartSigmaTrans μ hmono h0).app A).obj x) a =
      μ ⟨x.toFun.preimage {a}, x.preimage_mem (A.singleton_mem a)⟩ := rfl

private lemma mkPartSigmaTrans_push {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    (μ : { B : Set X // B ∈ ℬ } → ℝ≥0∞) (hmono : Monotone μ) (h0 : μ ⟨∅, hℬ.empty_mem⟩ = 0)
    {A B : CountablePartPreMble.{u}} (f : A ⟶ B)
    (x : PartPreMbleHom ⟨X, ℬ, hℬ⟩ A.toPremeasurableSpace) (b : B.carrier) :
    (partG.map f (((mkPartSigmaTrans μ hmono h0).app A).obj x)) b =
      ∑' a : { a : A.carrier // b ∈ f.toFun a },
        μ ⟨x.toFun.preimage {a.1}, x.preimage_mem (A.singleton_mem a.1)⟩ :=
  tsum_congr fun a ↦ mkPartSigmaTrans_app_obj μ hmono h0 A x a.1

/-- Proposition 6.6 (outer case): Every outer premeasure induces a lax `Σ`-transformation. -/
noncomputable def OuterPremeasure.toPartLaxTrans {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} (μ : OuterPremeasure X hℬ) :
    LaxSigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism where
  toSigmaTrans := mkPartSigmaTrans μ μ.mono μ.map_empty
  lax {A B} f x b := by
    let x' : PartPreMbleHom ⟨X, ℬ, hℬ⟩ A.toPremeasurableSpace := x
    have hU := partPreimage_iUnion_fibers f x' b
    have hsub : (⟨(x'.comp f).toFun.preimage {b},
        (x'.comp f).preimage_mem (B.singleton_mem b)⟩ : { s : Set X // s ∈ ℬ }) =
        ⟨⋃ a : { a : A.carrier // b ∈ f.toFun a }, x'.toFun.preimage {a.1},
          hU ▸ (x'.comp f).preimage_mem (B.singleton_mem b)⟩ := Subtype.ext hU.symm
    exact ((mkPartSigmaTrans_app_obj μ μ.mono μ.map_empty B (x'.comp f) b).trans
      (congrArg μ hsub)).trans_le ((μ.subadd_countable
        (fun a : { a : A.carrier // b ∈ f.toFun a } ↦
          ⟨x'.toFun.preimage {a.1}, x'.preimage_mem (A.singleton_mem a.1)⟩)
        (partPreimage_pairwise_disjoint f x' b)
        (hU ▸ (x'.comp f).preimage_mem (B.singleton_mem b))).trans_eq
      (mkPartSigmaTrans_push μ μ.mono μ.map_empty f x' b).symm)

/-- Proposition 6.6 (inner case): Every inner premeasure induces a colax `Σ`-transformation. -/
noncomputable def InnerPremeasure.toPartColaxTrans {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} (μ : InnerPremeasure X hℬ) :
    ColaxSigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism where
  toSigmaTrans := mkPartSigmaTrans μ μ.mono μ.map_empty
  colax {A B} f x b := by
    let x' : PartPreMbleHom ⟨X, ℬ, hℬ⟩ A.toPremeasurableSpace := x
    have hU := partPreimage_iUnion_fibers f x' b
    have hsub : (⟨(x'.comp f).toFun.preimage {b},
        (x'.comp f).preimage_mem (B.singleton_mem b)⟩ : { s : Set X // s ∈ ℬ }) =
        ⟨⋃ a : { a : A.carrier // b ∈ f.toFun a }, x'.toFun.preimage {a.1},
          hU ▸ (x'.comp f).preimage_mem (B.singleton_mem b)⟩ := Subtype.ext hU.symm
    exact ((mkPartSigmaTrans_push μ μ.mono μ.map_empty f x' b).trans_le
      (μ.superadd_countable
        (fun a : { a : A.carrier // b ∈ f.toFun a } ↦
          ⟨x'.toFun.preimage {a.1}, x'.preimage_mem (A.singleton_mem a.1)⟩)
        (partPreimage_pairwise_disjoint f x' b)
        (hU ▸ (x'.comp f).preimage_mem (B.singleton_mem b)))).trans_eq
      ((congrArg μ hsub).symm.trans
        (mkPartSigmaTrans_app_obj μ μ.mono μ.map_empty B (x'.comp f) b).symm)

/-- Proposition 6.6 (strict case): Every premeasure induces a strict transformation on
`PartPreMble_c`. -/
noncomputable def Premeasure.toPartStrictTrans {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} (μ : Premeasure X hℬ) :
    StrictPosetTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG where
  app := (mkPartSigmaTrans μ μ.mono μ.map_empty).app
  strict {A B} f x := funext fun b ↦ by
    let x' : PartPreMbleHom ⟨X, ℬ, hℬ⟩ A.toPremeasurableSpace := x
    have hU := partPreimage_iUnion_fibers f x' b
    have hsub : (⟨(x'.comp f).toFun.preimage {b},
        (x'.comp f).preimage_mem (B.singleton_mem b)⟩ : { s : Set X // s ∈ ℬ }) =
        ⟨⋃ a : { a : A.carrier // b ∈ f.toFun a }, x'.toFun.preimage {a.1},
          hU ▸ (x'.comp f).preimage_mem (B.singleton_mem b)⟩ := Subtype.ext hU.symm
    exact (mkPartSigmaTrans_push μ μ.mono μ.map_empty f x' b).trans
      ((μ.m_iUnion_countable
        (fun a : { a : A.carrier // b ∈ f.toFun a } ↦
          ⟨x'.toFun.preimage {a.1}, x'.preimage_mem (A.singleton_mem a.1)⟩)
        (partPreimage_pairwise_disjoint f x' b)
        (hU ▸ (x'.comp f).preimage_mem (B.singleton_mem b))).symm.trans
        ((congrArg μ hsub).symm.trans
          (mkPartSigmaTrans_app_obj μ μ.mono μ.map_empty B (x'.comp f) b).symm))

@[simp] lemma OuterPremeasure.toPartLaxTrans_app_obj {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} (μ : OuterPremeasure X hℬ)
    (A : CountablePartPreMble.{u}) (x : (partF ⟨X, ℬ, hℬ⟩).obj A) (a : A.carrier) :
    ((μ.toPartLaxTrans.app A).obj x) a =
      μ ⟨x.toFun.preimage {a}, x.preimage_mem (A.singleton_mem a)⟩ :=
  mkPartSigmaTrans_app_obj μ μ.mono μ.map_empty A x a

@[simp] lemma InnerPremeasure.toPartColaxTrans_app_obj {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} (μ : InnerPremeasure X hℬ)
    (A : CountablePartPreMble.{u}) (x : (partF ⟨X, ℬ, hℬ⟩).obj A) (a : A.carrier) :
    ((μ.toPartColaxTrans.app A).obj x) a =
      μ ⟨x.toFun.preimage {a}, x.preimage_mem (A.singleton_mem a)⟩ :=
  mkPartSigmaTrans_app_obj μ μ.mono μ.map_empty A x a

@[simp] lemma Premeasure.toPartStrictTrans_app_obj {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} (μ : Premeasure X hℬ)
    (A : CountablePartPreMble.{u}) (x : (partF ⟨X, ℬ, hℬ⟩).obj A) (a : A.carrier) :
    ((μ.toPartStrictTrans.app A).obj x) a =
      μ ⟨x.toFun.preimage {a}, x.preimage_mem (A.singleton_mem a)⟩ :=
  mkPartSigmaTrans_app_obj μ μ.mono μ.map_empty A x a

/-! ### Section 2: Test Objects, Evaluation Lemmas, and Theorem 6.7 -/

private abbrev emptyPartObj : CountablePartPreMble.{u} :=
  CountablePartPreMble.ofCofinite (ULift.{u, 0} PEmpty.{1})

/-- The one-point object `1` in `CountablePartPreMble`. -/
abbrev onePartObj : CountablePartPreMble.{u} :=
  CountablePartPreMble.ofCofinite (ULift.{u, 0} PUnit.{1})

/-- The countable discrete-cofinite object `ℕ` in `CountablePartPreMble`. -/
abbrev natPartObj : CountablePartPreMble.{u} :=
  CountablePartPreMble.ofCofinite (ULift.{u, 0} ℕ)

/-- Partial indicator map `X ⇀ 1` defined on a premeasurable subset `B ∈ X.sets`. -/
def partResOne {X : PremeasurableSpace.{u}} (B : Set X.carrier) (hB : B ∈ X.sets) :
    PartPreMbleHom X onePartObj.toPremeasurableSpace :=
  let f : X.carrier →. onePartObj.{u}.carrier := fun x ↦ ⟨x ∈ B, fun _ ↦ ⟨PUnit.unit⟩⟩
  ⟨f, fun {S} _ ↦ by
    by_cases h : (⟨PUnit.unit⟩ : onePartObj.{u}.carrier) ∈ S
    · have : f.preimage S = B := by
        ext x; rw [PFun.mem_preimage]
        refine ⟨fun ⟨_, _, hx, _⟩ ↦ hx, fun hx ↦ ⟨⟨PUnit.unit⟩, h, hx, rfl⟩⟩
      rwa [this]
    · have : f.preimage S = ∅ := by
        ext x; rw [PFun.mem_preimage]; simp only [Set.mem_empty_iff_false, iff_false, not_exists]
        rintro ⟨⟨⟩⟩ ⟨hy, _⟩
        exact h hy
      rw [this]; exact X.isSetAlgebra.empty_mem⟩

@[simp] lemma mem_partResOne_iff {X : PremeasurableSpace.{u}} (B : Set X.carrier)
    (hB : B ∈ X.sets) (x : X.carrier) (y : onePartObj.{u}.carrier) :
    y ∈ (partResOne B hB).toFun x ↔ x ∈ B := by
  cases y
  change (⟨PUnit.unit⟩ : onePartObj.{u}.carrier) ∈
    (⟨x ∈ B, fun _ ↦ ⟨PUnit.unit⟩⟩ : Part onePartObj.{u}.carrier) ↔ x ∈ B
  exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, rfl⟩⟩

/-- The preimage of the unique point under `partResOne B hB` is `B`. -/
lemma partResOne_preimage {X : PremeasurableSpace.{u}} (B : Set X.carrier)
    (hB : B ∈ X.sets) :
    (partResOne B hB).toFun.preimage {(⟨PUnit.unit⟩ : onePartObj.{u}.carrier)} = B := by
  ext x; rw [PFun.mem_preimage]
  refine ⟨fun ⟨_, _, h⟩ ↦ (mem_partResOne_iff B hB x _).mp h,
    fun hx ↦ ⟨⟨PUnit.unit⟩, rfl, (mem_partResOne_iff B hB x _).mpr hx⟩⟩

/-- Any `Σ`-transformation on `PartPreMble_c` is determined at `(A, x, a₀)` by its value on the
partial indicator `partResOne` of the fiber `x⁻¹({a₀})`. -/
lemma eval_of_sigmaTrans {X : Type u} {ℬ : Set (Set X)} {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    (τ : SigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism)
    (A : CountablePartPreMble.{u}) (x : (partF ⟨X, ℬ, hℬ⟩).obj A) (a₀ : A.carrier) :
    ((τ.app onePartObj).obj (partResOne (X := ⟨X, ℬ, hℬ⟩) (x.toFun.preimage {a₀})
      (x.preimage_mem (A.singleton_mem a₀)))) ⟨PUnit.unit⟩ = ((τ.app A).obj x) a₀ := by
  let x' : PartPreMbleHom ⟨X, ℬ, hℬ⟩ A.toPremeasurableSpace := x
  let sa : A ⟶ onePartObj.{u} :=
    partResOne (X := A.toPremeasurableSpace) {a₀} (A.singleton_mem a₀)
  have hsa : injPartMorphism sa := (injPartMorphism_iff sa).mpr fun x₁ x₂ y h₁ h₂ ↦ by
    have hx₁ : x₁ = a₀ := (mem_partResOne_iff _ _ x₁ y).mp h₁
    have hx₂ : x₂ = a₀ := (mem_partResOne_iff _ _ x₂ y).mp h₂
    exact hx₁.trans hx₂.symm
  have hcomp : (((partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor.map sa).toFunctor.obj x) =
      partResOne (X := ⟨X, ℬ, hℬ⟩) (x'.toFun.preimage {a₀})
        (x'.preimage_mem (A.singleton_mem a₀)) :=
    PartPreMbleHom.ext fun u ⟨⟨⟩⟩ ↦
      (PartPreMbleHom.mem_comp_iff x' sa u ⟨PUnit.unit⟩).trans <|
        (⟨fun ⟨a, ha, hsa'⟩ ↦ ⟨a, (mem_partResOne_iff _ _ a _).mp hsa', ha⟩,
          fun ⟨a, ha0, ha⟩ ↦ ⟨a, ha, (mem_partResOne_iff _ _ a _).mpr ha0⟩⟩ :
            (∃ a, a ∈ x'.toFun u ∧ (⟨PUnit.unit⟩ : onePartObj.{u}.carrier) ∈ sa.toFun a) ↔
              u ∈ x'.toFun.preimage {a₀}).trans
          (mem_partResOne_iff (X := ⟨X, ℬ, hℬ⟩) _ _ u _).symm
  have hst := congrFun (τ.strict_mem hsa x) ⟨PUnit.unit⟩
  rw [hcomp] at hst
  rw [← hst]
  change ∑' a : { a : A.carrier // (⟨PUnit.unit⟩ : onePartObj.{u}.carrier) ∈ sa.toFun a },
    ((τ.app A).obj x) a.1 = _
  exact tsum_eq_single
    (⟨a₀, (mem_partResOne_iff _ _ _ _).mpr rfl⟩ :
      { a : A.carrier // (⟨PUnit.unit⟩ : onePartObj.{u}.carrier) ∈ sa.toFun a })
    fun ⟨_, ha⟩ hne ↦ (hne (Subtype.ext ((mem_partResOne_iff _ _ _ _).mp ha))).elim

/-- Every `Σ`-transformation on `PartPreMble_c` vanishes on the empty partial indicator. -/
lemma empty_of_sigmaTrans {X : Type u} {ℬ : Set (Set X)} {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    (τ : SigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism) :
    ((τ.app onePartObj).obj (partResOne (X := ⟨X, ℬ, hℬ⟩) ∅ hℬ.empty_mem)) ⟨PUnit.unit⟩ = 0 := by
  let s : emptyPartObj.{u} ⟶ onePartObj.{u} :=
    ⟨fun a ↦ PEmpty.elim a.down, fun _ ↦ mem_cofiniteAlgebra_iff.mpr (Or.inl (Set.toFinite _))⟩
  let fEmpty : X →. emptyPartObj.{u}.carrier := fun _ ↦ Part.none
  let eX : PartPreMbleHom ⟨X, ℬ, hℬ⟩ emptyPartObj.toPremeasurableSpace :=
    ⟨fEmpty, fun {S} _ ↦ by
      have hpre : fEmpty.preimage S = ∅ := by
        ext; rw [PFun.mem_preimage]; simp [fEmpty]
      rw [hpre]; exact hℬ.empty_mem⟩
  have hcomp : (((partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor.map s).toFunctor.obj eX) =
      partResOne (X := ⟨X, ℬ, hℬ⟩) ∅ hℬ.empty_mem :=
    PartPreMbleHom.ext fun u ⟨⟨⟩⟩ ↦
      (PartPreMbleHom.mem_comp_iff eX s u ⟨PUnit.unit⟩).trans <|
        (⟨fun ⟨a, _, _⟩ ↦ PEmpty.elim a.down, False.elim⟩ :
            (∃ a, a ∈ eX.toFun u ∧ (⟨PUnit.unit⟩ : onePartObj.{u}.carrier) ∈ s.toFun a) ↔
              u ∈ (∅ : Set X)).trans
          (mem_partResOne_iff (X := ⟨X, ℬ, hℬ⟩) ∅ hℬ.empty_mem u _).symm
  have hs : injPartMorphism s := (injPartMorphism_iff s).mpr fun x₁ _ _ _ _ ↦ PEmpty.elim x₁.down
  have hst := congrFun (τ.strict_mem hs eX) ⟨PUnit.unit⟩
  rw [hcomp] at hst
  rw [← hst]
  change ∑' a : { a : emptyPartObj.{u}.carrier //
      (⟨PUnit.unit⟩ : onePartObj.{u}.carrier) ∈ s.toFun a },
    ((τ.app emptyPartObj).obj eX) a.1 = 0
  have : IsEmpty { a : emptyPartObj.{u}.carrier //
      (⟨PUnit.unit⟩ : onePartObj.{u}.carrier) ∈ s.toFun a } :=
    ⟨fun a ↦ PEmpty.elim a.1.down⟩
  exact tsum_empty

/-- The set function induced by a `Σ`-transformation via `partResOne` is monotone. -/
lemma mono_of_sigmaTrans {X : Type u} {ℬ : Set (Set X)} {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    (τ : SigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism) :
    Monotone (fun B : { s : Set X // s ∈ ℬ } ↦
      ((τ.app onePartObj).obj (partResOne (X := ⟨X, ℬ, hℬ⟩) B.1 B.2)) ⟨PUnit.unit⟩) :=
  fun _ _ hB ↦
    (τ.app_mono (homOfLE (X := PartPreMbleHom ⟨X, ℬ, hℬ⟩ onePartObj.toPremeasurableSpace)
      (PartPreMbleHom.le_iff.mpr fun _ _ hy ↦
        (mem_partResOne_iff _ _ _ _).mpr (hB ((mem_partResOne_iff _ _ _ _).mp hy))))) ⟨PUnit.unit⟩

/-- Every `Σ`-transformation `τ : F_ℬ → G` on `PartPreMble_c` lies below the colax
`Σ`-transformation induced by the top premeasure `⊤`. -/
lemma sigmaTrans_le_top_part {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    (τ : SigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism) :
    τ ≤ ColaxSigmaTrans.forget
      ((StrictPosetTrans.toColax injPartMorphism) (⊤ : Premeasure X hℬ).toPartStrictTrans) := by
  intro A x a
  let x' : PartPreMbleHom ⟨X, ℬ, hℬ⟩ A.toPremeasurableSpace := x
  have hR : (((ColaxSigmaTrans.forget ((StrictPosetTrans.toColax injPartMorphism)
      (⊤ : Premeasure X hℬ).toPartStrictTrans)).app A).obj x') a =
      (⊤ : Premeasure X hℬ) ⟨x'.toFun.preimage {a}, x'.preimage_mem (A.singleton_mem a)⟩ := by
    have h1 := congrFun (ColaxSigmaTrans.forget_app_obj
      ((StrictPosetTrans.toColax injPartMorphism) (⊤ : Premeasure X hℬ).toPartStrictTrans) A x) a
    have h2 := congrFun (StrictPosetTrans.toColax_app_obj (S := injPartMorphism)
      (⊤ : Premeasure X hℬ).toPartStrictTrans A x) a
    exact h1.trans (h2.trans (Premeasure.toPartStrictTrans_app_obj (⊤ : Premeasure X hℬ) A x' a))
  change ((τ.app A).obj x') a ≤ _
  rw [hR, ← eval_of_sigmaTrans τ A x' a]
  by_cases h : x'.toFun.preimage {a} = ∅
  · have hsub : partResOne (X := ⟨X, ℬ, hℬ⟩) (x'.toFun.preimage {a})
        (x'.preimage_mem (A.singleton_mem a)) =
        partResOne (X := ⟨X, ℬ, hℬ⟩) ∅ hℬ.empty_mem := by
      ext u y; simp [mem_partResOne_iff, h]
    rw [hsub, empty_of_sigmaTrans, Premeasure.top_apply_of_eq_empty h]
  · rw [Premeasure.top_apply_of_ne_empty h]
    exact le_top

/-- Partial premeasurable map `X ⇀ ℕ` sending points of a pairwise disjoint sequence `(B n)` with
premeasurable union to their unique index `n`. -/
noncomputable def partNatSeqHom {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} (B : ℕ → { s : Set X // s ∈ ℬ })
    (hdisj : Pairwise (Disjoint on fun n ↦ (B n).1)) (hU : (⋃ n, (B n).1) ∈ ℬ) :
    PartPreMbleHom ⟨X, ℬ, hℬ⟩ natPartObj.toPremeasurableSpace :=
  let f : ({ carrier := X, sets := ℬ, isSetAlgebra := hℬ } : PremeasurableSpace.{u}).carrier →.
      natPartObj.{u}.carrier :=
    fun x ↦ ⟨∃ n, x ∈ (B n).1, fun h ↦ ⟨h.choose⟩⟩
  have hsing : ∀ k : natPartObj.{u}.carrier, f.preimage {k} = (B k.down).1 := fun ⟨m⟩ ↦ by
    ext x
    change x ∈ f.preimage {⟨m⟩} ↔ x ∈ (B m).1
    rw [PFun.mem_preimage]
    refine ⟨fun ⟨y, hy, hmem⟩ ↦ ?_, fun hxm ↦ ?_⟩
    · have hy' : y = ⟨m⟩ := hy; subst hy'
      obtain ⟨hx, hEq⟩ := Part.mem_mk_iff.mp hmem
      have hc : hx.choose = m := congrArg ULift.down hEq
      exact hc ▸ hx.choose_spec
    · refine ⟨⟨m⟩, rfl, Part.mem_mk_iff.mpr ⟨⟨m, hxm⟩, congrArg ULift.up ?_⟩⟩
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) (⟨m, hxm⟩ : ∃ n, x ∈ (B n).1).choose_spec hxm
  ⟨f, fun {S} hS ↦ by
    classical
    have hfin : ∀ T : Set natPartObj.{u}.carrier, T.Finite → f.preimage T ∈ ℬ := fun T hT ↦ by
      have : f.preimage T = ⋃ k ∈ hT.toFinset, f.preimage {k} := by
        ext x; simp [PFun.mem_preimage, hT.mem_toFinset]
      rw [this]; exact hℬ.biUnion_mem hT.toFinset fun k _ ↦ hsing k ▸ (B k.down).2
    rcases mem_cofiniteAlgebra_iff.mp hS with hS | hS
    · exact hfin S hS
    · have hEq : f.preimage S = (⋃ n, (B n).1) \ f.preimage Sᶜ := by
        ext x; simp only [PFun.mem_preimage, Set.mem_sdiff, Set.mem_iUnion]
        refine ⟨fun ⟨y, hyS, hxy⟩ ↦ ⟨(Part.mem_mk_iff.mp hxy).1,
            fun ⟨z, hz, hxz⟩ ↦ hz (Part.mem_unique hxz hxy ▸ hyS)⟩,
          fun ⟨hx, hnot⟩ ↦ ⟨⟨hx.choose⟩, ?_, Part.mem_mk_iff.mpr ⟨hx, rfl⟩⟩⟩
        by_contra hmem; exact hnot ⟨⟨hx.choose⟩, hmem, Part.mem_mk_iff.mpr ⟨hx, rfl⟩⟩
      rw [hEq]; exact hℬ.sdiff_mem hU (hfin Sᶜ hS)⟩

/-- The fiber of `partNatSeqHom B hdisj hU` over `⟨n⟩` is `(B n).1`. -/
@[simp] lemma partNatSeqHom_preimage {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} (B : ℕ → { s : Set X // s ∈ ℬ })
    (hdisj : Pairwise (Disjoint on fun n ↦ (B n).1)) (hU : (⋃ n, (B n).1) ∈ ℬ) (n : ℕ) :
    (partNatSeqHom (hℬ := hℬ) B hdisj hU).toFun.preimage {⟨n⟩} = (B n).1 := by
  ext x
  change x ∈ (partNatSeqHom (hℬ := hℬ) B hdisj hU).toFun.preimage {⟨n⟩} ↔ x ∈ (B n).1
  rw [PFun.mem_preimage]
  refine ⟨fun ⟨y, hy, hmem⟩ ↦ ?_, fun hxn ↦ ?_⟩
  · have hy' : y = ⟨n⟩ := hy; subst hy'
    obtain ⟨hx, hEq⟩ := Part.mem_mk_iff.mp hmem
    have hc : hx.choose = n := congrArg ULift.down hEq
    exact hc ▸ hx.choose_spec
  · refine ⟨⟨n⟩, rfl, Part.mem_mk_iff.mpr ⟨⟨n, hxn⟩, congrArg ULift.up ?_⟩⟩
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (⟨n, hxn⟩ : ∃ m, x ∈ (B m).1).choose_spec hxn

/-- Total constant morphism `ℕ ⟶ 1` in `CountablePartPreMble`. -/
def natToOnePart : natPartObj.{u} ⟶ onePartObj.{u} :=
  let fn : natPartObj.{u}.carrier →. onePartObj.{u}.carrier := fun _ ↦ Part.some ⟨PUnit.unit⟩
  ⟨fn, fun {S} _ ↦ by
    by_cases h : (⟨PUnit.unit⟩ : onePartObj.{u}.carrier) ∈ S
    · have : fn.preimage S = Set.univ := by
        ext x; rw [PFun.mem_preimage]
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨PUnit.unit⟩, h, Part.mem_some _⟩⟩
      rw [this]
      exact mem_cofiniteAlgebra_iff.mpr (Or.inr (Set.compl_univ (α := ULift.{u, 0} ℕ) ▸
        Set.finite_empty))
    · have : fn.preimage S = ∅ := by
        ext x; rw [PFun.mem_preimage]
        exact ⟨fun ⟨⟨⟨⟩⟩, hy, _⟩ ↦ h hy, False.elim⟩
      rw [this]; exact mem_cofiniteAlgebra_iff.mpr (Or.inl Set.finite_empty)⟩

@[simp] lemma mem_natToOnePart_iff (k : natPartObj.{u}.carrier) (y : onePartObj.{u}.carrier) :
    y ∈ natToOnePart.toFun k := by
  cases y
  change (⟨PUnit.unit⟩ : onePartObj.{u}.carrier) ∈ Part.some ⟨PUnit.unit⟩
  exact Part.mem_some _

/-- Composing `partNatSeqHom` with `natToOnePart` recovers the partial indicator of the union. -/
lemma partNat_comp_natToOne {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ} (B : ℕ → { s : Set X // s ∈ ℬ })
    (hdisj : Pairwise (Disjoint on fun n ↦ (B n).1)) (hU : (⋃ n, (B n).1) ∈ ℬ) :
    (partNatSeqHom (hℬ := hℬ) B hdisj hU).comp natToOnePart =
      partResOne (X := ⟨X, ℬ, hℬ⟩) (⋃ n, (B n).1) hU :=
  PartPreMbleHom.ext fun x ⟨⟨⟩⟩ ↦
    (PartPreMbleHom.mem_comp_iff (partNatSeqHom (hℬ := hℬ) B hdisj hU) natToOnePart x
        ⟨PUnit.unit⟩).trans <|
      (⟨fun ⟨_, h, _⟩ ↦ Set.mem_iUnion.mpr (Part.mem_mk_iff.mp h).1,
        fun hx ↦ let hx' := Set.mem_iUnion.mp hx
          ⟨⟨hx'.choose⟩, Part.mem_mk_iff.mpr ⟨hx', rfl⟩, mem_natToOnePart_iff _ _⟩⟩ :
          (∃ a, a ∈ (partNatSeqHom (hℬ := hℬ) B hdisj hU).toFun x ∧
              (⟨PUnit.unit⟩ : onePartObj.{u}.carrier) ∈ natToOnePart.toFun a) ↔
            x ∈ ⋃ n, (B n).1).trans
        (mem_partResOne_iff (X := ⟨X, ℬ, hℬ⟩) (⋃ n, (B n).1) hU x _).symm

private lemma partNat_sum_eq {X : Type u} {ℬ : Set (Set X)} {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    (τ : SigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism)
    (B : ℕ → { s : Set X // s ∈ ℬ }) (hdisj : Pairwise (Disjoint on fun n ↦ (B n).1))
    (hU : (⋃ n, (B n).1) ∈ ℬ) :
    partG.map natToOnePart ((τ.app natPartObj).obj (partNatSeqHom B hdisj hU)) ⟨PUnit.unit⟩ =
      ∑' n : ℕ, ((τ.app onePartObj).obj (partResOne (X := ⟨X, ℬ, hℬ⟩) (B n).1 (B n).2))
        ⟨PUnit.unit⟩ := by
  change ∑' a : { a : natPartObj.{u}.carrier //
      (⟨PUnit.unit⟩ : onePartObj.{u}.carrier) ∈ natToOnePart.toFun a },
    ((τ.app natPartObj).obj (partNatSeqHom B hdisj hU)) a.1 = _
  let e : ℕ ≃ { a : natPartObj.{u}.carrier //
      (⟨PUnit.unit⟩ : onePartObj.{u}.carrier) ∈ natToOnePart.toFun a } :=
    ⟨fun n ↦ ⟨⟨n⟩, mem_natToOnePart_iff _ _⟩, fun a ↦ a.1.down, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Equiv.tsum_eq e]
  refine tsum_congr fun n ↦ ?_
  change ((τ.app natPartObj).obj (partNatSeqHom B hdisj hU)) ⟨n⟩ = _
  rw [← eval_of_sigmaTrans τ natPartObj (partNatSeqHom B hdisj hU) ⟨n⟩]
  have hpre := partNatSeqHom_preimage (hℬ := hℬ) B hdisj hU n
  have hEq : partResOne (X := ⟨X, ℬ, hℬ⟩)
      ((partNatSeqHom (hℬ := hℬ) B hdisj hU).toFun.preimage {⟨n⟩})
      ((partNatSeqHom (hℬ := hℬ) B hdisj hU).preimage_mem (natPartObj.singleton_mem ⟨n⟩)) =
      partResOne (X := ⟨X, ℬ, hℬ⟩) (B n).1 (B n).2 :=
    PartPreMbleHom.ext fun u ⟨⟨⟩⟩ ↦
      (mem_partResOne_iff (X := ⟨X, ℬ, hℬ⟩) _ _ u _).trans <|
        (by rw [hpre] : u ∈ (partNatSeqHom (hℬ := hℬ) B hdisj hU).toFun.preimage {⟨n⟩} ↔
            u ∈ (B n).1).trans
          (mem_partResOne_iff (X := ⟨X, ℬ, hℬ⟩) (B n).1 (B n).2 u _).symm
  exact congrFun (congrArg (τ.app onePartObj).obj hEq) ⟨PUnit.unit⟩

private noncomputable def outerPremeasureOfLax {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    (l : LaxSigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism) :
    OuterPremeasure X hℬ where
  toFun B := ((l.app onePartObj).obj (partResOne (X := ⟨X, ℬ, hℬ⟩) B.1 B.2)) ⟨PUnit.unit⟩
  mono := mono_of_sigmaTrans l.toSigmaTrans
  map_empty := empty_of_sigmaTrans l.toSigmaTrans
  subadd B hdisj hU := by
    have hlax := l.lax natToOnePart (partNatSeqHom (hℬ := hℬ) B hdisj hU) ⟨PUnit.unit⟩
    have hcomp : (((partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor.map natToOnePart).toFunctor.obj
        (partNatSeqHom (hℬ := hℬ) B hdisj hU)) =
        partResOne (X := ⟨X, ℬ, hℬ⟩) (⋃ n, (B n).1) hU :=
      partNat_comp_natToOne B hdisj hU
    rw [hcomp] at hlax
    exact hlax.trans_eq (partNat_sum_eq l.toSigmaTrans B hdisj hU)

private noncomputable def innerPremeasureOfColax {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    (σ : ColaxSigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism) :
    InnerPremeasure X hℬ where
  toFun B := ((σ.app onePartObj).obj (partResOne (X := ⟨X, ℬ, hℬ⟩) B.1 B.2)) ⟨PUnit.unit⟩
  mono := mono_of_sigmaTrans σ.toSigmaTrans
  map_empty := empty_of_sigmaTrans σ.toSigmaTrans
  superadd B hdisj hU := by
    have hcolax := σ.colax natToOnePart (partNatSeqHom (hℬ := hℬ) B hdisj hU) ⟨PUnit.unit⟩
    have hcomp : (((partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor.map natToOnePart).toFunctor.obj
        (partNatSeqHom (hℬ := hℬ) B hdisj hU)) =
        partResOne (X := ⟨X, ℬ, hℬ⟩) (⋃ n, (B n).1) hU :=
      partNat_comp_natToOne B hdisj hU
    rw [hcomp] at hcolax
    exact (partNat_sum_eq σ.toSigmaTrans B hdisj hU).symm.trans_le hcolax

private noncomputable def premeasureOfStrict {X : Type u} {ℬ : Set (Set X)}
    {hℬ : MeasureTheory.IsSetAlgebra ℬ}
    (τ : StrictPosetTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG) :
    Premeasure X hℬ where
  toFun B := ((τ.app onePartObj).obj (partResOne (X := ⟨X, ℬ, hℬ⟩) B.1 B.2)) ⟨PUnit.unit⟩
  map_empty := by
    let e0 : (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor.obj onePartObj :=
      partResOne (X := ⟨X, ℬ, hℬ⟩) ∅ hℬ.empty_mem
    have h := empty_of_sigmaTrans (StrictPosetTrans.toSigma injPartMorphism τ)
    have hEq := congrFun
      (StrictPosetTrans.toSigma_app_obj (S := injPartMorphism) τ onePartObj e0) ⟨PUnit.unit⟩
    exact hEq.symm.trans h
  m_iUnion B hdisj hU := by
    let pNat : (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor.obj natPartObj :=
      partNatSeqHom (hℬ := hℬ) B hdisj hU
    have hst := congrFun (τ.strict natToOnePart pNat) ⟨PUnit.unit⟩
    have hcomp : (((partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor.map natToOnePart).toFunctor.obj
        pNat) = partResOne (X := ⟨X, ℬ, hℬ⟩) (⋃ n, (B n).1) hU :=
      partNat_comp_natToOne B hdisj hU
    rw [hcomp] at hst
    have hsum := partNat_sum_eq (StrictPosetTrans.toSigma injPartMorphism τ) B hdisj hU
    have hL : partG.map natToOnePart (((StrictPosetTrans.toSigma injPartMorphism τ).app
        natPartObj).obj pNat) ⟨PUnit.unit⟩ =
        partG.map natToOnePart ((τ.app natPartObj).obj pNat) ⟨PUnit.unit⟩ := by
      rw [StrictPosetTrans.toSigma_app_obj]
    have hR : (∑' n : ℕ, (((StrictPosetTrans.toSigma injPartMorphism τ).app onePartObj).obj
        (partResOne (X := ⟨X, ℬ, hℬ⟩) (B n).1 (B n).2)) ⟨PUnit.unit⟩) =
        ∑' n : ℕ, ((τ.app onePartObj).obj (partResOne (X := ⟨X, ℬ, hℬ⟩) (B n).1 (B n).2))
          ⟨PUnit.unit⟩ :=
      tsum_congr fun n ↦
        let bn : (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor.obj onePartObj :=
          partResOne (X := ⟨X, ℬ, hℬ⟩) (B n).1 (B n).2
        congrFun (StrictPosetTrans.toSigma_app_obj (S := injPartMorphism) τ onePartObj bn)
          ⟨PUnit.unit⟩
    exact hst.symm.trans (hL.symm.trans (hsum.trans hR))

/-- Theorem 6.7 (outer case): Order isomorphism `M_≤(X, ℬ) ≃o [F_ℬ, G]_l^Σ`. -/
noncomputable def outerPremeasureOrderIso (X : Type u) {ℬ : Set (Set X)}
    (hℬ : MeasureTheory.IsSetAlgebra ℬ) :
    OuterPremeasure X hℬ ≃o
      LaxSigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism where
  toFun := OuterPremeasure.toPartLaxTrans
  invFun := outerPremeasureOfLax
  left_inv μ := by
    ext B
    let xB : (partF ⟨X, ℬ, hℬ⟩).obj onePartObj := partResOne (X := ⟨X, ℬ, hℬ⟩) B.1 B.2
    have h := OuterPremeasure.toPartLaxTrans_app_obj μ onePartObj xB ⟨PUnit.unit⟩
    change ((μ.toPartLaxTrans.app onePartObj).obj xB) ⟨PUnit.unit⟩ = μ B
    rw [h]; congr 1; exact Subtype.ext (partResOne_preimage (X := ⟨X, ℬ, hℬ⟩) B.1 B.2)
  right_inv l := LaxSigmaTrans.ext fun A x ↦ funext fun a₀ ↦ by
    let x' : (partF ⟨X, ℬ, hℬ⟩).obj A := x
    exact (OuterPremeasure.toPartLaxTrans_app_obj (outerPremeasureOfLax l) A x' a₀).trans
      (eval_of_sigmaTrans l.toSigmaTrans A x' a₀)
  map_rel_iff' {μ₁ μ₂} := by
    refine ⟨fun h B ↦ ?_, fun h A x a ↦ by
      let x' : (partF ⟨X, ℬ, hℬ⟩).obj A := x
      exact (OuterPremeasure.toPartLaxTrans_app_obj μ₁ A x' a).trans_le
        ((h ⟨x'.toFun.preimage {a}, x'.preimage_mem (A.singleton_mem a)⟩).trans_eq
          (OuterPremeasure.toPartLaxTrans_app_obj μ₂ A x' a).symm)⟩
    let xB : (partF ⟨X, ℬ, hℬ⟩).obj onePartObj := partResOne (X := ⟨X, ℬ, hℬ⟩) B.1 B.2
    have hsub : (⟨xB.toFun.preimage {⟨PUnit.unit⟩},
        xB.preimage_mem (onePartObj.singleton_mem ⟨PUnit.unit⟩)⟩ : { s : Set X // s ∈ ℬ }) = B :=
      Subtype.ext (partResOne_preimage (X := ⟨X, ℬ, hℬ⟩) B.1 B.2)
    have h1 : μ₁ ⟨xB.toFun.preimage {⟨PUnit.unit⟩},
        xB.preimage_mem (onePartObj.singleton_mem ⟨PUnit.unit⟩)⟩ ≤
        μ₂ ⟨xB.toFun.preimage {⟨PUnit.unit⟩},
          xB.preimage_mem (onePartObj.singleton_mem ⟨PUnit.unit⟩)⟩ :=
      (OuterPremeasure.toPartLaxTrans_app_obj μ₁ onePartObj xB ⟨PUnit.unit⟩).symm.trans_le
        ((h onePartObj xB ⟨PUnit.unit⟩).trans_eq
          (OuterPremeasure.toPartLaxTrans_app_obj μ₂ onePartObj xB ⟨PUnit.unit⟩))
    rwa [hsub] at h1

/-- Theorem 6.7 (inner case): Order isomorphism `M_≥(X, ℬ) ≃o [F_ℬ, G]_c^Σ`. -/
noncomputable def innerPremeasureOrderIso (X : Type u) {ℬ : Set (Set X)}
    (hℬ : MeasureTheory.IsSetAlgebra ℬ) :
    InnerPremeasure X hℬ ≃o
      ColaxSigmaTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG injPartMorphism where
  toFun := InnerPremeasure.toPartColaxTrans
  invFun := innerPremeasureOfColax
  left_inv μ := by
    ext B
    let xB : (partF ⟨X, ℬ, hℬ⟩).obj onePartObj := partResOne (X := ⟨X, ℬ, hℬ⟩) B.1 B.2
    have h := InnerPremeasure.toPartColaxTrans_app_obj μ onePartObj xB ⟨PUnit.unit⟩
    change ((μ.toPartColaxTrans.app onePartObj).obj xB) ⟨PUnit.unit⟩ = μ B
    rw [h]; congr 1; exact Subtype.ext (partResOne_preimage (X := ⟨X, ℬ, hℬ⟩) B.1 B.2)
  right_inv σ := ColaxSigmaTrans.ext fun A x ↦ funext fun a₀ ↦ by
    let x' : (partF ⟨X, ℬ, hℬ⟩).obj A := x
    exact (InnerPremeasure.toPartColaxTrans_app_obj (innerPremeasureOfColax σ) A x' a₀).trans
      (eval_of_sigmaTrans σ.toSigmaTrans A x' a₀)
  map_rel_iff' {μ₁ μ₂} := by
    refine ⟨fun h B ↦ ?_, fun h A x a ↦ by
      let x' : (partF ⟨X, ℬ, hℬ⟩).obj A := x
      exact (InnerPremeasure.toPartColaxTrans_app_obj μ₁ A x' a).trans_le
        ((h ⟨x'.toFun.preimage {a}, x'.preimage_mem (A.singleton_mem a)⟩).trans_eq
          (InnerPremeasure.toPartColaxTrans_app_obj μ₂ A x' a).symm)⟩
    let xB : (partF ⟨X, ℬ, hℬ⟩).obj onePartObj := partResOne (X := ⟨X, ℬ, hℬ⟩) B.1 B.2
    have hsub : (⟨xB.toFun.preimage {⟨PUnit.unit⟩},
        xB.preimage_mem (onePartObj.singleton_mem ⟨PUnit.unit⟩)⟩ : { s : Set X // s ∈ ℬ }) = B :=
      Subtype.ext (partResOne_preimage (X := ⟨X, ℬ, hℬ⟩) B.1 B.2)
    have h1 : μ₁ ⟨xB.toFun.preimage {⟨PUnit.unit⟩},
        xB.preimage_mem (onePartObj.singleton_mem ⟨PUnit.unit⟩)⟩ ≤
        μ₂ ⟨xB.toFun.preimage {⟨PUnit.unit⟩},
          xB.preimage_mem (onePartObj.singleton_mem ⟨PUnit.unit⟩)⟩ :=
      (InnerPremeasure.toPartColaxTrans_app_obj μ₁ onePartObj xB ⟨PUnit.unit⟩).symm.trans_le
        ((h onePartObj xB ⟨PUnit.unit⟩).trans_eq
          (InnerPremeasure.toPartColaxTrans_app_obj μ₂ onePartObj xB ⟨PUnit.unit⟩))
    rwa [hsub] at h1

/-- Theorem 6.7 (strict case): Order isomorphism `M(X, ℬ) ≃o [F_ℬ, G]_s` on `PartPreMble_c`. -/
noncomputable def premeasureOrderIsoPart (X : Type u) {ℬ : Set (Set X)}
    (hℬ : MeasureTheory.IsSetAlgebra ℬ) :
    Premeasure X hℬ ≃o StrictPosetTrans (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor partG where
  toFun := Premeasure.toPartStrictTrans
  invFun := premeasureOfStrict
  left_inv μ := by
    ext B
    let xB : (partF ⟨X, ℬ, hℬ⟩).obj onePartObj := partResOne (X := ⟨X, ℬ, hℬ⟩) B.1 B.2
    have h := Premeasure.toPartStrictTrans_app_obj μ onePartObj xB ⟨PUnit.unit⟩
    change ((μ.toPartStrictTrans.app onePartObj).obj xB) ⟨PUnit.unit⟩ = μ B
    rw [h]; congr 1; exact Subtype.ext (partResOne_preimage (X := ⟨X, ℬ, hℬ⟩) B.1 B.2)
  right_inv τ := StrictPosetTrans.ext fun A x ↦ funext fun a₀ ↦ by
    let x' : (partF ⟨X, ℬ, hℬ⟩).obj A := x
    rw [Premeasure.toPartStrictTrans_app_obj (x := x')]
    let xa : (partF ⟨X, ℬ, hℬ⟩).toStrictPseudofunctor.obj onePartObj :=
      partResOne (X := ⟨X, ℬ, hℬ⟩) (x'.toFun.preimage {a₀}) (x'.preimage_mem (A.singleton_mem a₀))
    have h := eval_of_sigmaTrans (StrictPosetTrans.toSigma injPartMorphism τ) A x' a₀
    have h1 := congrFun
      (StrictPosetTrans.toSigma_app_obj (S := injPartMorphism) τ onePartObj xa) ⟨PUnit.unit⟩
    have h2 := congrFun
      (StrictPosetTrans.toSigma_app_obj (S := injPartMorphism) τ A x) a₀
    exact h1.symm.trans (h.trans h2)
  map_rel_iff' {μ₁ μ₂} := by
    refine ⟨fun h B ↦ ?_, fun h A x a ↦ by
      let x' : (partF ⟨X, ℬ, hℬ⟩).obj A := x
      exact (Premeasure.toPartStrictTrans_app_obj μ₁ A x' a).trans_le
        ((h ⟨x'.toFun.preimage {a}, x'.preimage_mem (A.singleton_mem a)⟩).trans_eq
          (Premeasure.toPartStrictTrans_app_obj μ₂ A x' a).symm)⟩
    let xB : (partF ⟨X, ℬ, hℬ⟩).obj onePartObj := partResOne (X := ⟨X, ℬ, hℬ⟩) B.1 B.2
    have hsub : (⟨xB.toFun.preimage {⟨PUnit.unit⟩},
        xB.preimage_mem (onePartObj.singleton_mem ⟨PUnit.unit⟩)⟩ : { s : Set X // s ∈ ℬ }) = B :=
      Subtype.ext (partResOne_preimage (X := ⟨X, ℬ, hℬ⟩) B.1 B.2)
    have h1 : μ₁ ⟨xB.toFun.preimage {⟨PUnit.unit⟩},
        xB.preimage_mem (onePartObj.singleton_mem ⟨PUnit.unit⟩)⟩ ≤
        μ₂ ⟨xB.toFun.preimage {⟨PUnit.unit⟩},
          xB.preimage_mem (onePartObj.singleton_mem ⟨PUnit.unit⟩)⟩ :=
      (Premeasure.toPartStrictTrans_app_obj μ₁ onePartObj xB ⟨PUnit.unit⟩).symm.trans_le
        ((h onePartObj xB ⟨PUnit.unit⟩).trans_eq
          (Premeasure.toPartStrictTrans_app_obj μ₂ onePartObj xB ⟨PUnit.unit⟩))
    rwa [hsub] at h1

/-! ### Section 3: Lemma 6.8 (Repaired via Pointed Spaces) and Proposition 6.9 -/

private abbrev optionSpace (X : PremeasurableSpace.{u}) : PremeasurableSpace.{u} where
  carrier := Option X.carrier
  sets := { S | Option.some ⁻¹' S ∈ X.sets }
  isSetAlgebra :=
    ⟨by simpa using X.isSetAlgebra.empty_mem,
     fun _ hs ↦ by simpa [Set.preimage_compl] using X.isSetAlgebra.compl_mem hs,
     fun _ _ hs ht ↦ by simpa [Set.preimage_union] using X.isSetAlgebra.union_mem hs ht⟩

private abbrev optionCountableSpace (A : CountablePartPreMble.{u}) : CountablePreMble.{u} where
  toPremeasurableSpace := optionSpace A.toPremeasurableSpace
  countable := inferInstance
  singleton_mem a := by
    cases a with
    | none =>
      have : Option.some ⁻¹' ({none} : Set (Option A.carrier)) = ∅ := by ext; simp
      change Option.some ⁻¹' {none} ∈ A.sets; rw [this]; exact A.isSetAlgebra.empty_mem
    | some x =>
      have : Option.some ⁻¹' ({some x} : Set (Option A.carrier)) = {x} := by ext; simp
      change Option.some ⁻¹' {some x} ∈ A.sets; rw [this]; exact A.singleton_mem x

private noncomputable def partToOptionHom {X Y : PremeasurableSpace.{u}}
    (f : PartPreMbleHom X Y) : PremeasurableHom (optionSpace X) (optionSpace Y) :=
  let fn : Option X.carrier → Option Y.carrier := fun
    | none => none
    | some x => by classical exact (f.toFun x).toOption
  ⟨fn, fun {S} hS ↦ by
    classical
    have hnot : ∀ T : Set (Option Y.carrier), Option.some ⁻¹' T ∈ Y.sets → none ∉ T →
        Option.some ⁻¹' (fn ⁻¹' T) ∈ X.sets := fun T hT hnone ↦ by
      have hEq : Option.some ⁻¹' (fn ⁻¹' T) = f.toFun.preimage (Option.some ⁻¹' T) := by
        ext x; simp only [Set.mem_preimage, PFun.mem_preimage, fn]
        cases hopt : (f.toFun x).toOption with
        | none =>
          simp only [hnone, false_iff, not_exists]
          exact fun y hy ↦ (Part.toOption_eq_none _).mp hopt (Part.dom_iff_mem.mpr ⟨y, hy.2⟩)
        | some y =>
          have hy := Part.toOption_eq_some_iff.mp hopt
          exact ⟨fun hyT ↦ ⟨y, hyT, hy⟩, fun ⟨z, hzT, hz⟩ ↦ Part.mem_unique hz hy ▸ hzT⟩
      rw [hEq]; exact f.preimage_mem hT
    by_cases hnone : none ∈ S
    · have hc := hnot Sᶜ
        (by simpa [Set.preimage_compl] using Y.isSetAlgebra.compl_mem hS) (by simp [hnone])
      simpa [Set.preimage_compl] using X.isSetAlgebra.compl_mem hc
    · exact hnot S hS hnone⟩

private lemma partToOptionHom_none {X Y : PremeasurableSpace.{u}} (f : PartPreMbleHom X Y) :
    partToOptionHom f none = none := by rfl

private lemma partToOptionHom_comp {X Y Z : PremeasurableSpace.{u}}
    (f : PartPreMbleHom X Y) (g : PartPreMbleHom Y Z) :
    partToOptionHom (f.comp g) = (partToOptionHom f).comp (partToOptionHom g) := by
  classical
  refine PremeasurableHom.ext fun x ↦ ?_
  rw [PremeasurableHom.comp_apply]
  cases x with
  | none => rw [partToOptionHom_none, partToOptionHom_none, partToOptionHom_none]
  | some x =>
    change ((f.comp g).toFun x).toOption = partToOptionHom g ((f.toFun x).toOption)
    cases h : (f.toFun x).toOption with
    | none =>
      refine (Part.toOption_eq_none _).mpr fun hdom ↦ ?_
      obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp hdom
      obtain ⟨y, hy, _⟩ := (PartPreMbleHom.mem_comp_iff f g x z).mp hz
      exact (Part.toOption_eq_none _).mp h (Part.dom_iff_mem.mpr ⟨y, hy⟩)
    | some y =>
      have hy := Part.toOption_eq_some_iff.mp h
      change ((f.comp g).toFun x).toOption = (g.toFun y).toOption
      cases hg : (g.toFun y).toOption with
      | none =>
        refine (Part.toOption_eq_none _).mpr fun hdom ↦ ?_
        obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp hdom
        obtain ⟨y', hy', hzy'⟩ := (PartPreMbleHom.mem_comp_iff f g x z).mp hz
        exact (Part.toOption_eq_none _).mp hg
          (Part.dom_iff_mem.mpr ⟨z, Part.mem_unique hy' hy ▸ hzy'⟩)
      | some z =>
        exact Part.toOption_eq_some_iff.mpr
          ((PartPreMbleHom.mem_comp_iff f g x z).mpr ⟨y, hy, Part.toOption_eq_some_iff.mp hg⟩)

private def optionToPartHom {X Y : PremeasurableSpace.{u}}
    (g : PremeasurableHom (optionSpace X) (optionSpace Y)) : PartPreMbleHom X Y :=
  let fn : X.carrier →. Y.carrier := fun x ↦ Part.ofOption (g (some x))
  ⟨fn, fun {B} hB ↦ by
    have hS : Option.some '' B ∈ (optionSpace Y).sets := by
      change Option.some ⁻¹' (Option.some '' B) ∈ Y.sets
      simpa [Set.preimage_image_eq B (Option.some_injective Y.carrier)] using hB
    have hEq : fn.preimage B = Option.some ⁻¹' (g ⁻¹' (Option.some '' B)) := by
      ext x
      change x ∈ fn.preimage B ↔ g (some x) ∈ Option.some '' B
      rw [PFun.mem_preimage]
      simp only [Set.mem_image, fn]
      cases g (some x) <;> simp [Part.ofOption]
    rw [hEq]; exact g.preimage_mem hS⟩

private lemma optionToPartHom_partToOptionHom {X Y : PremeasurableSpace.{u}}
    (f : PartPreMbleHom X Y) : optionToPartHom (partToOptionHom f) = f := by
  classical
  refine PartPreMbleHom.ext fun x y ↦ ?_
  change y ∈ Part.ofOption ((f.toFun x).toOption) ↔ y ∈ f.toFun x
  cases h : (f.toFun x).toOption with
  | none =>
    simp only [Part.ofOption, Part.notMem_none, false_iff]
    exact fun hy ↦ (Part.toOption_eq_none _).mp h (Part.dom_iff_mem.mpr ⟨y, hy⟩)
  | some z =>
    have hz := Part.toOption_eq_some_iff.mp h
    simp only [Part.ofOption, Part.mem_some_iff]
    exact ⟨fun hEq ↦ hEq ▸ hz, fun hy ↦ Part.mem_unique hy hz⟩

private lemma partToOptionHom_injective {X Y : PremeasurableSpace.{u}}
    {f₁ f₂ : PartPreMbleHom X Y} (h : partToOptionHom f₁ = partToOptionHom f₂) : f₁ = f₂ := by
  rw [← optionToPartHom_partToOptionHom f₁, h, optionToPartHom_partToOptionHom]

private lemma partToOptionHom_optionToPartHom {X Y : PremeasurableSpace.{u}}
    (g : PremeasurableHom (optionSpace X) (optionSpace Y)) (hg : g none = none) :
    partToOptionHom (optionToPartHom g) = g := by
  classical
  refine PremeasurableHom.ext fun x ↦ ?_
  cases x with
  | none => exact hg.symm
  | some x =>
    cases hg' : g (some x) with
    | none =>
      change ((optionToPartHom g).toFun x).toOption = none
      refine (Part.toOption_eq_none _).mpr fun hdom ↦ ?_
      obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
      change y ∈ Part.ofOption (g (some x)) at hy
      rw [hg'] at hy; exact Part.notMem_none y hy
    | some y =>
      change ((optionToPartHom g).toFun x).toOption = some y
      refine Part.toOption_eq_some_iff.mpr ?_
      change y ∈ Part.ofOption (g (some x))
      rw [hg']; exact Part.mem_some y

private noncomputable def partToOptionCountableHom {A B : CountablePartPreMble.{u}}
    (f : A ⟶ B) : optionCountableSpace A ⟶ optionCountableSpace B :=
  partToOptionHom f

section PartWidePullbacks

variable {I : Type} [Finite I]

private noncomputable abbrev partWidePullbackQ (A : CountablePartPreMble.{u})
    (C : I → CountablePartPreMble.{u}) (f : ∀ i : I, C i ⟶ A) : CountablePreMble.{u} :=
  totalWidePullbackObj (optionCountableSpace A) (fun i ↦ optionCountableSpace (C i))
    (fun i ↦ partToOptionCountableHom (f i))

private noncomputable def partWidePullbackBasePt (A : CountablePartPreMble.{u})
    (C : I → CountablePartPreMble.{u}) (f : ∀ i : I, C i ⟶ A) :
    (partWidePullbackQ A C f).carrier :=
  totalWidePullbackMk (A := optionCountableSpace A) (C := fun i ↦ optionCountableSpace (C i))
    (f := fun i ↦ partToOptionCountableHom (f i)) none (fun _ ↦ none)
    fun i ↦ partToOptionHom_none (f i)

private noncomputable def partWidePullbackObj (A : CountablePartPreMble.{u})
    (C : I → CountablePartPreMble.{u}) (f : ∀ i : I, C i ⟶ A) : CountablePartPreMble.{u} :=
  let Q := partWidePullbackQ A C f
  let q0 := partWidePullbackBasePt A C f
  { carrier := { q : Q.carrier // q ≠ q0 }
    sets := { B | Subtype.val '' B ∈ Q.sets }
    isSetAlgebra :=
      ⟨by simpa using Q.isSetAlgebra.empty_mem,
       fun B hB ↦ by
         have hEq : Subtype.val '' Bᶜ = (Subtype.val '' B)ᶜ \ {q0} := by
           ext q
           simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff]
           exact ⟨fun ⟨⟨_, hq'⟩, hnot, hval⟩ ↦ hval ▸
               ⟨fun ⟨⟨_, _⟩, hmem, hv⟩ ↦ hnot (Subtype.ext hv ▸ hmem), hq'⟩,
             fun ⟨hnot, hq⟩ ↦ ⟨⟨q, hq⟩, fun hmem ↦ hnot ⟨⟨q, hq⟩, hmem, rfl⟩, rfl⟩⟩
         change Subtype.val '' Bᶜ ∈ Q.sets
         rw [hEq]
         exact Q.isSetAlgebra.sdiff_mem (Q.isSetAlgebra.compl_mem hB) (Q.singleton_mem q0),
       fun _ _ h₁ h₂ ↦ by simpa [Set.image_union] using Q.isSetAlgebra.union_mem h₁ h₂⟩
    countable := inferInstance
    singleton_mem := fun p ↦ by
      change Subtype.val '' {p} ∈ Q.sets; simpa using Q.singleton_mem p.1 }

private noncomputable def partWidePullbackIsoTo (A : CountablePartPreMble.{u})
    (C : I → CountablePartPreMble.{u}) (f : ∀ i : I, C i ⟶ A) :
    PremeasurableHom (optionSpace (partWidePullbackObj A C f).toPremeasurableSpace)
      (partWidePullbackQ A C f).toPremeasurableSpace :=
  let Q := partWidePullbackQ A C f
  let q0 := partWidePullbackBasePt A C f
  let fn : Option { q : Q.carrier // q ≠ q0 } → Q.carrier := fun | none => q0 | some p => p.1
  ⟨fn, fun {S} hS ↦ by
    have hEq : Subtype.val '' (Option.some ⁻¹' (fn ⁻¹' S)) = S \ {q0} := by
      ext q; simp only [Set.mem_image, Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff, fn]
      exact ⟨fun ⟨⟨_, hq'⟩, hqS, hval⟩ ↦ hval ▸ ⟨hqS, hq'⟩,
        fun ⟨hqS, hq'⟩ ↦ ⟨⟨q, hq'⟩, hqS, rfl⟩⟩
    change Subtype.val '' (Option.some ⁻¹' (fn ⁻¹' S)) ∈ Q.sets
    rw [hEq]; exact Q.isSetAlgebra.sdiff_mem hS (Q.singleton_mem q0)⟩

private noncomputable def partWidePullbackIsoInv (A : CountablePartPreMble.{u})
    (C : I → CountablePartPreMble.{u}) (f : ∀ i : I, C i ⟶ A) :
    PremeasurableHom (partWidePullbackQ A C f).toPremeasurableSpace
      (optionSpace (partWidePullbackObj A C f).toPremeasurableSpace) :=
  let Q := partWidePullbackQ A C f
  let q0 := partWidePullbackBasePt A C f
  let fn : (partWidePullbackQ A C f).carrier →
      (optionSpace (partWidePullbackObj A C f).toPremeasurableSpace).carrier :=
    fun q ↦ by classical exact if h : q = q0 then none else some ⟨q, h⟩
  ⟨fn, fun {T} hT ↦ by
    classical
    have hB : Subtype.val '' (Option.some ⁻¹' T) ∈ Q.sets := hT
    by_cases hnone : none ∈ T
    · have hEq : fn ⁻¹' T = (Subtype.val '' (Option.some ⁻¹' T)) ∪ {q0} := by
        ext q
        change (if h : q = q0 then none else some ⟨q, h⟩) ∈ T ↔
          q ∈ (Subtype.val '' (Option.some ⁻¹' T)) ∪ {q0}
        simp only [Set.mem_union, Set.mem_image, Set.mem_singleton_iff]
        split_ifs with hq
        · simp [hq, hnone]
        · exact ⟨fun h ↦ Or.inl ⟨⟨q, hq⟩, h, rfl⟩,
            fun h ↦ h.elim (fun ⟨⟨_, _⟩, hm, hv⟩ ↦ hv ▸ hm) (fun hv ↦ absurd hv hq)⟩
      rw [hEq]; exact Q.isSetAlgebra.union_mem hB (Q.singleton_mem q0)
    · have hEq : fn ⁻¹' T = Subtype.val '' (Option.some ⁻¹' T) := by
        ext q
        change (if h : q = q0 then none else some ⟨q, h⟩) ∈ T ↔
          q ∈ Subtype.val '' (Option.some ⁻¹' T)
        simp only [Set.mem_image]
        split_ifs with hq
        · exact ⟨fun h ↦ absurd h hnone, fun ⟨⟨_, hne⟩, _, hv⟩ ↦ absurd (hv.trans hq) hne⟩
        · exact ⟨fun h ↦ ⟨⟨q, hq⟩, h, rfl⟩, fun ⟨⟨_, _⟩, hm, hv⟩ ↦ hv ▸ hm⟩
      rw [hEq]; exact hB⟩

private lemma partWidePullbackIsoTo_none (A : CountablePartPreMble.{u})
    (C : I → CountablePartPreMble.{u}) (f : ∀ i : I, C i ⟶ A) :
    partWidePullbackIsoTo A C f none = partWidePullbackBasePt A C f := rfl

private lemma partWidePullbackIsoTo_some (A : CountablePartPreMble.{u})
    (C : I → CountablePartPreMble.{u}) (f : ∀ i : I, C i ⟶ A)
    (p : (partWidePullbackObj A C f).carrier) :
    partWidePullbackIsoTo A C f (some p) = p.1 := rfl

private lemma partWidePullbackIsoInv_base (A : CountablePartPreMble.{u})
    (C : I → CountablePartPreMble.{u}) (f : ∀ i : I, C i ⟶ A) :
    partWidePullbackIsoInv A C f (partWidePullbackBasePt A C f) = none := by
  classical
  change (if h : partWidePullbackBasePt A C f = partWidePullbackBasePt A C f then none else _) =
    none
  simp

private lemma partWidePullbackIsoInv_ne (A : CountablePartPreMble.{u})
    (C : I → CountablePartPreMble.{u}) (f : ∀ i : I, C i ⟶ A)
    {q : (partWidePullbackQ A C f).carrier} (hq : q ≠ partWidePullbackBasePt A C f) :
    partWidePullbackIsoInv A C f q = some (⟨q, hq⟩ : (partWidePullbackObj A C f).carrier) := by
  classical
  change (if h : q = partWidePullbackBasePt A C f then none
      else some (⟨q, h⟩ : (partWidePullbackObj A C f).carrier)) =
    some (⟨q, hq⟩ : (partWidePullbackObj A C f).carrier)
  split_ifs with h
  · exact absurd h hq
  · rfl

private lemma partWidePullbackIso_to_inv (A : CountablePartPreMble.{u})
    (C : I → CountablePartPreMble.{u}) (f : ∀ i : I, C i ⟶ A) :
    (partWidePullbackIsoTo A C f).comp (partWidePullbackIsoInv A C f) =
      PremeasurableHom.id _ := by
  refine PremeasurableHom.ext fun o ↦ ?_
  rw [PremeasurableHom.comp_apply, PremeasurableHom.id_apply]
  cases o with
  | none => rw [partWidePullbackIsoTo_none, partWidePullbackIsoInv_base]
  | some p => rw [partWidePullbackIsoTo_some, partWidePullbackIsoInv_ne A C f p.2]; rfl

private lemma partWidePullbackIso_inv_to (A : CountablePartPreMble.{u})
    (C : I → CountablePartPreMble.{u}) (f : ∀ i : I, C i ⟶ A) :
    (partWidePullbackIsoInv A C f).comp (partWidePullbackIsoTo A C f) =
      PremeasurableHom.id _ := by
  refine PremeasurableHom.ext fun q ↦ ?_
  rw [PremeasurableHom.comp_apply, PremeasurableHom.id_apply]
  by_cases h : q = partWidePullbackBasePt A C f
  · subst h; rw [partWidePullbackIsoInv_base, partWidePullbackIsoTo_none]
  · rw [partWidePullbackIsoInv_ne A C f h]; rfl

private noncomputable def partWidePullbackBaseQ (A : CountablePartPreMble.{u})
    (C : I → CountablePartPreMble.{u}) (f : ∀ i : I, C i ⟶ A) :
    PremeasurableHom (partWidePullbackQ A C f).toPremeasurableSpace
      (optionSpace A.toPremeasurableSpace) :=
  totalWidePullbackBase (optionCountableSpace A) (fun i ↦ optionCountableSpace (C i))
    (fun i ↦ partToOptionCountableHom (f i))

private noncomputable def partWidePullbackPiQ (A : CountablePartPreMble.{u})
    (C : I → CountablePartPreMble.{u}) (f : ∀ i : I, C i ⟶ A) (i : I) :
    PremeasurableHom (partWidePullbackQ A C f).toPremeasurableSpace
      (optionSpace (C i).toPremeasurableSpace) :=
  totalWidePullbackPi (optionCountableSpace A) (fun j ↦ optionCountableSpace (C j))
    (fun j ↦ partToOptionCountableHom (f j)) i

private lemma partWidePullbackBaseQ_basePt (A : CountablePartPreMble.{u})
    (C : I → CountablePartPreMble.{u}) (f : ∀ i : I, C i ⟶ A) :
    partWidePullbackBaseQ A C f (partWidePullbackBasePt A C f) = none :=
  totalWidePullbackBase_mk (A := optionCountableSpace A)
    (C := fun i ↦ optionCountableSpace (C i)) (f := fun i ↦ partToOptionCountableHom (f i))
    none (fun _ ↦ none) fun i ↦ partToOptionHom_none (f i)

private lemma partWidePullbackPiQ_basePt (A : CountablePartPreMble.{u})
    (C : I → CountablePartPreMble.{u}) (f : ∀ i : I, C i ⟶ A) (i : I) :
    partWidePullbackPiQ A C f i (partWidePullbackBasePt A C f) = none :=
  totalWidePullbackPi_mk (A := optionCountableSpace A)
    (C := fun j ↦ optionCountableSpace (C j)) (f := fun j ↦ partToOptionCountableHom (f j))
    none (fun _ ↦ none) (fun j ↦ partToOptionHom_none (f j)) i

private noncomputable def partWidePullbackBase (A : CountablePartPreMble.{u})
    (C : I → CountablePartPreMble.{u}) (f : ∀ i : I, C i ⟶ A) :
    partWidePullbackObj A C f ⟶ A :=
  optionToPartHom ((partWidePullbackIsoTo A C f).comp (partWidePullbackBaseQ A C f))

private noncomputable def partWidePullbackPi (A : CountablePartPreMble.{u})
    (C : I → CountablePartPreMble.{u}) (f : ∀ i : I, C i ⟶ A) (i : I) :
    partWidePullbackObj A C f ⟶ C i :=
  optionToPartHom ((partWidePullbackIsoTo A C f).comp (partWidePullbackPiQ A C f i))

private lemma partWidePullbackBase_toOption (A : CountablePartPreMble.{u})
    (C : I → CountablePartPreMble.{u}) (f : ∀ i : I, C i ⟶ A) :
    partToOptionHom (partWidePullbackBase A C f) =
      (partWidePullbackIsoTo A C f).comp (partWidePullbackBaseQ A C f) :=
  partToOptionHom_optionToPartHom _ (by
    rw [PremeasurableHom.comp_apply, partWidePullbackIsoTo_none, partWidePullbackBaseQ_basePt])

private lemma partWidePullbackPi_toOption (A : CountablePartPreMble.{u})
    (C : I → CountablePartPreMble.{u}) (f : ∀ i : I, C i ⟶ A) (i : I) :
    partToOptionHom (partWidePullbackPi A C f i) =
      (partWidePullbackIsoTo A C f).comp (partWidePullbackPiQ A C f i) :=
  partToOptionHom_optionToPartHom _ (by
    rw [PremeasurableHom.comp_apply, partWidePullbackIsoTo_none, partWidePullbackPiQ_basePt])

private noncomputable def partWidePullbackCone (A : CountablePartPreMble.{u})
    (C : I → CountablePartPreMble.{u}) (f : ∀ i : I, C i ⟶ A) : WidePullbackCone f :=
  WidePullbackCone.mk (partWidePullbackBase A C f) (partWidePullbackPi A C f) fun i ↦
    partToOptionHom_injective (by
      change partToOptionHom ((partWidePullbackPi A C f i).comp (f i)) = _
      rw [partToOptionHom_comp, partWidePullbackPi_toOption, partWidePullbackBase_toOption]
      refine PremeasurableHom.ext fun o ↦ ?_
      rw [PremeasurableHom.comp_apply, PremeasurableHom.comp_apply, PremeasurableHom.comp_apply]
      exact totalWidePullback_cond (partWidePullbackIsoTo A C f o) i)

private noncomputable def partWidePullbackLiftQ {A : CountablePartPreMble.{u}}
    {C : I → CountablePartPreMble.{u}} {f : ∀ i : I, C i ⟶ A} {W : PartPreMble.{u}}
    (b : W ⟶ ⟨A.toPremeasurableSpace⟩) (g : ∀ i : I, W ⟶ ⟨(C i).toPremeasurableSpace⟩)
    (w : ∀ i, g i ≫ f i = b) :
    PremeasurableHom (optionSpace W.toPremeasurableSpace)
      (partWidePullbackQ A C f).toPremeasurableSpace :=
  totalWidePullbackLiftPreMble (A := optionCountableSpace A)
    (C := fun i ↦ optionCountableSpace (C i)) (f := fun i ↦ partToOptionCountableHom (f i))
    (W := optionSpace W.toPremeasurableSpace) (partToOptionHom b) (fun i ↦ partToOptionHom (g i))
    (fun i ↦ (partToOptionHom_comp (g i) (f i)).symm.trans (congrArg partToOptionHom (w i)))

private lemma partWidePullbackLiftQ_comp_base {A : CountablePartPreMble.{u}}
    {C : I → CountablePartPreMble.{u}} {f : ∀ i : I, C i ⟶ A} {W : PartPreMble.{u}}
    (b : W ⟶ ⟨A.toPremeasurableSpace⟩) (g : ∀ i : I, W ⟶ ⟨(C i).toPremeasurableSpace⟩)
    (w : ∀ i, g i ≫ f i = b) :
    (partWidePullbackLiftQ (f := f) b g w).comp (partWidePullbackBaseQ A C f) =
      partToOptionHom b :=
  totalWidePullbackLiftPreMble_comp_base _ _ _

private lemma partWidePullbackLiftQ_comp_pi {A : CountablePartPreMble.{u}}
    {C : I → CountablePartPreMble.{u}} {f : ∀ i : I, C i ⟶ A} {W : PartPreMble.{u}}
    (b : W ⟶ ⟨A.toPremeasurableSpace⟩) (g : ∀ i : I, W ⟶ ⟨(C i).toPremeasurableSpace⟩)
    (w : ∀ i, g i ≫ f i = b) (i : I) :
    (partWidePullbackLiftQ (f := f) b g w).comp (partWidePullbackPiQ A C f i) =
      partToOptionHom (g i) :=
  totalWidePullbackLiftPreMble_comp_pi _ _ _ i

private noncomputable def partWidePullbackLift {A : CountablePartPreMble.{u}}
    {C : I → CountablePartPreMble.{u}} {f : ∀ i : I, C i ⟶ A} {W : PartPreMble.{u}}
    (b : W ⟶ ⟨A.toPremeasurableSpace⟩) (g : ∀ i : I, W ⟶ ⟨(C i).toPremeasurableSpace⟩)
    (w : ∀ i, g i ≫ f i = b) : W ⟶ ⟨(partWidePullbackObj A C f).toPremeasurableSpace⟩ :=
  optionToPartHom ((partWidePullbackLiftQ (f := f) b g w).comp (partWidePullbackIsoInv A C f))

private lemma partWidePullbackLift_toOption {A : CountablePartPreMble.{u}}
    {C : I → CountablePartPreMble.{u}} {f : ∀ i : I, C i ⟶ A} {W : PartPreMble.{u}}
    (b : W ⟶ ⟨A.toPremeasurableSpace⟩) (g : ∀ i : I, W ⟶ ⟨(C i).toPremeasurableSpace⟩)
    (w : ∀ i, g i ≫ f i = b) :
    partToOptionHom (partWidePullbackLift b g w) =
      (partWidePullbackLiftQ (f := f) b g w).comp (partWidePullbackIsoInv A C f) := by
  refine partToOptionHom_optionToPartHom _ ?_
  have hq : partWidePullbackLiftQ (f := f) b g w none = partWidePullbackBasePt A C f := by
    refine totalWidePullback_ext ?_ fun i ↦ ?_
    · have h1 := congrFun (congrArg DFunLike.coe (partWidePullbackLiftQ_comp_base b g w)) none
      rw [PremeasurableHom.comp_apply] at h1
      exact h1.trans ((partToOptionHom_none b).trans (partWidePullbackBaseQ_basePt A C f).symm)
    · have h1 := congrFun (congrArg DFunLike.coe (partWidePullbackLiftQ_comp_pi b g w i)) none
      rw [PremeasurableHom.comp_apply] at h1
      exact h1.trans ((partToOptionHom_none (g i)).trans (partWidePullbackPiQ_basePt A C f i).symm)
  rw [PremeasurableHom.comp_apply, hq, partWidePullbackIsoInv_base]

private noncomputable def partWidePullbackIsLimitPartPreMble (A : CountablePartPreMble.{u})
    (C : I → CountablePartPreMble.{u}) (f : ∀ i : I, C i ⟶ A) :
    IsLimit (CountablePartPreMble.forget.mapCone (partWidePullbackCone A C f)) :=
  IsLimit.mk
    (fun s ↦
      let b : s.pt ⟶ ⟨A.toPremeasurableSpace⟩ := s.π.app none
      let g : ∀ i : I, s.pt ⟶ ⟨(C i).toPremeasurableSpace⟩ := fun i ↦ s.π.app (some i)
      partWidePullbackLift (f := f) b g fun i ↦ s.w (.term i))
    (fun s j ↦
      let b : s.pt ⟶ ⟨A.toPremeasurableSpace⟩ := s.π.app none
      let g : ∀ i : I, s.pt ⟶ ⟨(C i).toPremeasurableSpace⟩ := fun i ↦ s.π.app (some i)
      let w : ∀ i, g i ≫ f i = b := fun i ↦ s.w (.term i)
      match j with
      | none => partToOptionHom_injective (by
          change partToOptionHom ((partWidePullbackLift b g w).comp
            (partWidePullbackBase A C f)) = partToOptionHom b
          rw [partToOptionHom_comp, partWidePullbackLift_toOption,
            partWidePullbackBase_toOption, PremeasurableHom.comp_assoc,
            ← PremeasurableHom.comp_assoc (partWidePullbackIsoInv A C f),
            partWidePullbackIso_inv_to, PremeasurableHom.id_comp,
            partWidePullbackLiftQ_comp_base])
      | some i => partToOptionHom_injective (by
          change partToOptionHom ((partWidePullbackLift b g w).comp
            (partWidePullbackPi A C f i)) = partToOptionHom (g i)
          rw [partToOptionHom_comp, partWidePullbackLift_toOption,
            partWidePullbackPi_toOption, PremeasurableHom.comp_assoc,
            ← PremeasurableHom.comp_assoc (partWidePullbackIsoInv A C f),
            partWidePullbackIso_inv_to, PremeasurableHom.id_comp,
            partWidePullbackLiftQ_comp_pi]))
    fun s m hm ↦
      let b : s.pt ⟶ ⟨A.toPremeasurableSpace⟩ := s.π.app none
      let g : ∀ i : I, s.pt ⟶ ⟨(C i).toPremeasurableSpace⟩ := fun i ↦ s.π.app (some i)
      let w : ∀ i, g i ≫ f i = b := fun i ↦ s.w (.term i)
      let m' : PartPreMbleHom s.pt.toPremeasurableSpace
          (partWidePullbackObj A C f).toPremeasurableSpace := m
      partToOptionHom_injective (by
        change partToOptionHom m' = partToOptionHom (partWidePullbackLift b g w)
        rw [partWidePullbackLift_toOption]
        have hQ : (partToOptionHom m').comp (partWidePullbackIsoTo A C f) =
            partWidePullbackLiftQ (f := f) b g w := by
          refine PremeasurableHom.ext fun o ↦ ?_
          refine totalWidePullback_ext ?_ fun i ↦ ?_
          · have hb := congrArg partToOptionHom (hm none)
            change partToOptionHom (m'.comp (partWidePullbackBase A C f)) = partToOptionHom b at hb
            rw [partToOptionHom_comp, partWidePullbackBase_toOption,
              ← PremeasurableHom.comp_assoc] at hb
            have h1 := congrFun (congrArg DFunLike.coe hb) o
            have h2 := congrFun (congrArg DFunLike.coe (partWidePullbackLiftQ_comp_base b g w)) o
            rw [PremeasurableHom.comp_apply] at h1 h2
            exact h1.trans h2.symm
          · have hp := congrArg partToOptionHom (hm (some i))
            change partToOptionHom (m'.comp (partWidePullbackPi A C f i)) =
              partToOptionHom (g i) at hp
            rw [partToOptionHom_comp, partWidePullbackPi_toOption,
              ← PremeasurableHom.comp_assoc] at hp
            have h1 := congrFun (congrArg DFunLike.coe hp) o
            have h2 := congrFun (congrArg DFunLike.coe (partWidePullbackLiftQ_comp_pi b g w i)) o
            rw [PremeasurableHom.comp_apply] at h1 h2
            exact h1.trans h2.symm
        rw [← hQ, PremeasurableHom.comp_assoc, partWidePullbackIso_to_inv,
          PremeasurableHom.comp_id])

private noncomputable def partWidePullbackIsLimit (A : CountablePartPreMble.{u})
    (C : I → CountablePartPreMble.{u}) (f : ∀ i : I, C i ⟶ A) :
    IsLimit (partWidePullbackCone A C f) :=
  let limP := partWidePullbackIsLimitPartPreMble A C f
  WidePullbackCone.IsLimit.mk _ (fun s ↦ limP.lift (CountablePartPreMble.forget.mapCone s))
    (fun s ↦ limP.fac (CountablePartPreMble.forget.mapCone s) none)
    (fun s i ↦ limP.fac (CountablePartPreMble.forget.mapCone s) (some i))
    fun s m hbase hpi ↦ limP.uniq (CountablePartPreMble.forget.mapCone s) m
      fun j ↦ match j with | none => hbase | some i => hpi i

private instance hasLimitsOfShape_part_type0 :
    HasLimitsOfShape (WidePullbackShape I) CountablePartPreMble.{u} where
  has_limit F := by
    have : HasLimit (WidePullbackShape.wideCospan (F.obj none) (fun i ↦ F.obj (some i))
        (fun i ↦ F.map (.term i))) :=
      ⟨⟨partWidePullbackCone _ _ _, partWidePullbackIsLimit _ _ _⟩⟩
    exact hasLimit_of_iso (WidePullbackShape.diagramIsoWideCospan F).symm

private instance preservesLimitsOfShape_part_type0 :
    PreservesLimitsOfShape (WidePullbackShape I) CountablePartPreMble.forget.{u} where
  preservesLimit {F} := by
    have : PreservesLimit (WidePullbackShape.wideCospan (F.obj none)
        (fun i ↦ F.obj (some i)) (fun i ↦ F.map (.term i))) CountablePartPreMble.forget.{u} :=
      preservesLimit_of_preserves_limit_cone (partWidePullbackIsLimit _ _ _)
        (partWidePullbackIsLimitPartPreMble _ _ _)
    exact preservesLimit_of_iso_diagram CountablePartPreMble.forget.{u}
      (WidePullbackShape.diagramIsoWideCospan F).symm

end PartWidePullbacks

/-- Lemma 6.8 (repaired on `CountablePartPreMble`): `CountablePartPreMble` has all finite wide
pullbacks. -/
instance CountablePartPreMble.hasFiniteWidePullbacks (I : Type w) [Finite I] :
    HasLimitsOfShape (WidePullbackShape I) CountablePartPreMble.{u} := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  exact hasLimitsOfShape_of_equivalence (WidePullbackShape.equivalenceOfEquiv (Fin n) e).symm

/-- Lemma 6.8 (repaired): `CountablePartPreMble` has all binary pullbacks. -/
instance CountablePartPreMble.hasPullbacks : HasPullbacks CountablePartPreMble.{u} :=
  hasLimitsOfShape_of_equivalence walkingCospanEquivWidePullbackBool.symm

/-- Lemma 6.8 (repaired): `CountablePartPreMble.forget` preserves all finite wide pullbacks. -/
instance CountablePartPreMble.forget_preservesFiniteWidePullbacks (I : Type w) [Finite I] :
    PreservesLimitsOfShape (WidePullbackShape I) CountablePartPreMble.forget.{u} := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  exact preservesLimitsOfShape_of_equiv (WidePullbackShape.equivalenceOfEquiv (Fin n) e).symm
    CountablePartPreMble.forget.{u}

/-- Lemma 6.8 (repaired): `CountablePartPreMble.forget` preserves binary pullbacks. -/
instance CountablePartPreMble.forget_preservesPullbacks :
    PreservesLimitsOfShape WalkingCospan CountablePartPreMble.forget.{u} :=
  preservesLimitsOfShape_of_equiv walkingCospanEquivWidePullbackBool.symm
    CountablePartPreMble.forget.{u}

/-- `partF X` preserves finite wide pullbacks on premeasurable partial maps. -/
lemma partF_preservesWidePullback (X : PremeasurableSpace.{u}) {I : Type w} [Finite I]
    {A : CountablePartPreMble.{u}} {C : I → CountablePartPreMble.{u}} {f : ∀ i : I, C i ⟶ A}
    {c : WidePullbackCone f} (hc : IsLimit c)
    (x : (partF X).obj A) (y : ∀ i : I, (partF X).obj (C i))
    (hxy : ∀ i, (partF X).map (f i) (y i) = x) :
    ∃! z : (partF X).obj c.pt,
      (partF X).map c.base z = x ∧ ∀ i, (partF X).map (c.π i) z = y i := by
  have hc' := isLimitOfPreserves CountablePartPreMble.forget hc
  let s : Cone (WidePullbackShape.wideCospan A C f ⋙ CountablePartPreMble.forget) :=
    WidePullbackShape.mkCone (X := (⟨X⟩ : PartPreMble.{u})) x y hxy
  refine ⟨hc'.lift s, ⟨hc'.fac s none, fun i ↦ hc'.fac s (some i)⟩, ?_⟩
  rintro z ⟨hzb, hzp⟩
  exact hc'.uniq s z fun j ↦ match j with | none => hzb | some i => hzp i

/-- Proposition 6.9: For every morphism `f` in `CountablePartPreMble`, `partG.map f` preserves
`ℵ₀`-directed joins. -/
theorem partG_preservesDirectedSup {A B : CountablePartPreMble.{u}} (f : A ⟶ B) :
    PreservesKappaDirectedSup Cardinal.aleph0.{u} (partG.map f) := by
  refine preservesKappaDirectedSup_iff.mpr fun S hS ↦ ?_
  obtain ⟨hne, hdir⟩ := isKappaDirected_aleph0_iff.mp hS
  let S₀ : Set (A.carrier → ℝ≥0∞) := S
  let push : (A.carrier → ℝ≥0∞) → (B.carrier → ℝ≥0∞) :=
    fun p b ↦ ∑' a : { a : A.carrier // b ∈ f.toFun a }, p a.1
  let T : Set (B.carrier → ℝ≥0∞) := push '' S₀
  change push (sSup S₀) = sSup T
  funext b
  rw [sSup_apply]
  let S' : Set ({ a : A.carrier // b ∈ f.toFun a } → ℝ≥0∞) := (fun p a ↦ p a.1) '' S₀
  have hdir' : DirectedOn (· ≤ ·) S' := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨r, hr, hpr, hqr⟩ := hdir p hp q hq
    exact ⟨fun a ↦ r a.1, ⟨r, hr, rfl⟩, fun a ↦ hpr a.1, fun a ↦ hqr a.1⟩
  have hSup : ∀ a : { a : A.carrier // b ∈ f.toFun a }, (sSup S₀) a.1 = (sSup S') a := fun a ↦ by
    rw [sSup_apply, sSup_apply]
    exact le_antisymm
      (iSup_le fun ⟨p, hp⟩ ↦ le_iSup_of_le ⟨fun a ↦ p a.1, ⟨p, hp, rfl⟩⟩ le_rfl)
      (iSup_le fun ⟨_, ⟨p, hp, rfl⟩⟩ ↦ le_iSup_of_le ⟨p, hp⟩ le_rfl)
  calc ∑' a : { a : A.carrier // b ∈ f.toFun a }, (sSup S₀) a.1
      = ∑' a : { a : A.carrier // b ∈ f.toFun a }, (sSup S') a := tsum_congr hSup
    _ = ⨆ q ∈ S', ∑' a : { a : A.carrier // b ∈ f.toFun a }, q a :=
        tsum_sSup_of_directedOn (hne.image _) hdir'
    _ = ⨆ p ∈ S₀, push p b := by rw [iSup_image]
    _ = ⨆ q ∈ T, q b := by rw [iSup_image]
    _ = ⨆ q : T, q.1 b := iSup_subtype'

end Papers.arxiv_2210_01720
