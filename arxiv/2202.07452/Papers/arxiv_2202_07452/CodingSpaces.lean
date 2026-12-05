module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. Laskowski, Douglas S. Ulrich, "A
   proof of the Borel completeness of torsion free abelian groups", arXiv:2202.07452,
   https://arxiv.org/abs/2202.07452. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07452.Defs

/-!
# Borel Structure-Code Classes for Tagged and Torsion-Free Abelian Groups (`arXiv:2202.07452`)

This module defines the Borel coding classes in `FirstOrder.Language.StructureCode` used in
Section 2 (, `main.tex:253-280`) and Section 3 (, `main.tex:316-326`) of
Laskowski and Ulrich (`arXiv:2202.07452v1`) and proves their Borel measurability and
isomorphism-invariance:

- `countableAbelianGroupSet`: countable Abelian Groups in `StructureCode addGroupLanguage ℕ`.
- `countableTFABSet`: countable Torsion-Free Abelian Groups ($\mathrm{TFAB}$) in
  `StructureCode addGroupLanguage ℕ`.
- `countableTaggedAbelianGroupSet` / `omegaMinusSet`: $\Omega_{\omega,\emptyset}^-$, countable
  Tagged Abelian Groups in `StructureCode taggedLanguage ℕ`.
- `countableF2TaggedAbelianGroupSet`: countable Tagged Abelian Groups of exponent $2$ (with
  universe isomorphic to $\bigoplus_\omega \mathbb{F}_2$, Theorem 3.1, `main.tex:318-320`).
- `omegaSet`: $\Omega_{\omega,\emptyset}$, Tagged Abelian Groups with universe
  $\bigoplus_\omega \mathbb{Z}$ (`main.tex:269`).
- `omegaPureSet`: $\Omega_{\omega,\emptyset}^p$, Tagged Abelian Groups with universe
  $\bigoplus_\omega \mathbb{Z}$ and pure distinguished subgroups $U_n$ (`main.tex:270-272`).
-/

public section

namespace Papers.arxiv_2202_07452

open FirstOrder FirstOrder.Language PaperLib.FirstOrder.Language Function MeasureTheory Set
  TopologicalSpace

/-! ### 1. Abelian Group and $\mathrm{TFAB}$ Borel classes in `StructureCode addGroupLanguage ℕ` -/

/-- Decoded $0$ value of a structure code in `addGroupLanguage`. -/
@[expose] def codeZeroAddGroup (x : StructureCode addGroupLanguage ℕ) : ℕ :=
  x.funCode 0 addGroupZeroSym ![]

/-- Decoded $+$ operation of a structure code in `addGroupLanguage`. -/
@[expose] def codeAddAddGroup (x : StructureCode addGroupLanguage ℕ) (a b : ℕ) : ℕ :=
  x.funCode 2 addGroupAddSym ![a, b]

/-- Iterated addition $k \cdot a$ in a structure code in `addGroupLanguage`. -/
@[expose] def codeNsmulAddGroup (x : StructureCode addGroupLanguage ℕ) : ℕ → ℕ → ℕ
  | 0, _ => codeZeroAddGroup x
  | k + 1, a => codeAddAddGroup x (codeNsmulAddGroup x k a) a

@[fun_prop]
theorem continuous_codeZeroAddGroup : Continuous codeZeroAddGroup :=
  StructureCode.continuous_funCode_apply 0 addGroupZeroSym ![]

@[fun_prop]
theorem continuous_codeAddAddGroup (a b : ℕ) :
    Continuous fun x : StructureCode addGroupLanguage ℕ ↦ codeAddAddGroup x a b :=
  StructureCode.continuous_funCode_apply 2 addGroupAddSym ![a, b]

@[fun_prop]
theorem continuous_codeNsmulAddGroup (k a : ℕ) :
    Continuous fun x : StructureCode addGroupLanguage ℕ ↦ codeNsmulAddGroup x k a := by
  induction k with
  | zero => exact continuous_codeZeroAddGroup
  | succ k ih =>
    rw [continuous_discrete_rng]
    intro m
    have heq : (fun x : StructureCode addGroupLanguage ℕ ↦
        codeNsmulAddGroup x (k + 1) a) ⁻¹' {m} =
        ⋃ v : ℕ, (((fun x ↦ codeNsmulAddGroup x k a) ⁻¹' {v}) ∩
          ((fun x ↦ codeAddAddGroup x v a) ⁻¹' {m})) := by
      ext x
      simp [codeNsmulAddGroup]
    rw [heq]
    exact isOpen_iUnion fun v ↦
      (ih.isOpen_preimage {v} (isOpen_discrete {v})).inter
        ((continuous_codeAddAddGroup v a).isOpen_preimage {m} (isOpen_discrete {m}))

/-- Predicate stating that `x : StructureCode addGroupLanguage ℕ` defines an abelian group
on `ℕ`. -/
@[expose] def IsAbelianGroupCode (x : StructureCode addGroupLanguage ℕ) : Prop :=
  (∀ a b c : ℕ, codeAddAddGroup x (codeAddAddGroup x a b) c =
    codeAddAddGroup x a (codeAddAddGroup x b c)) ∧
  (∀ a b : ℕ, codeAddAddGroup x a b = codeAddAddGroup x b a) ∧
  (∀ a : ℕ, codeAddAddGroup x (codeZeroAddGroup x) a = a) ∧
  (∀ a : ℕ, ∃ b : ℕ, codeAddAddGroup x a b = codeZeroAddGroup x)

/-- Predicate stating that `x : StructureCode addGroupLanguage ℕ` is torsion-free. -/
@[expose] def IsTorsionFreeAddGroupCode (x : StructureCode addGroupLanguage ℕ) : Prop :=
  ∀ (k : ℕ) (a : ℕ), k ≠ 0 → codeNsmulAddGroup x k a = codeZeroAddGroup x →
    a = codeZeroAddGroup x

/-- The Borel class of countable Abelian Groups in `StructureCode addGroupLanguage ℕ`
(Section 2, Theorem 2.1, `main.tex:257-259`). -/
def countableAbelianGroupSet : Set (StructureCode addGroupLanguage ℕ) :=
  {x | IsAbelianGroupCode x}

@[simp]
theorem mem_countableAbelianGroupSet_iff {x : StructureCode addGroupLanguage ℕ} :
    x ∈ countableAbelianGroupSet ↔ IsAbelianGroupCode x := by rfl

/-- The Borel class $\mathrm{TFAB}$ of countable Torsion-Free Abelian Groups in
`StructureCode addGroupLanguage ℕ` (Section 2, Theorem 2.1, `main.tex:250-259`). -/
def countableTFABSet : Set (StructureCode addGroupLanguage ℕ) :=
  {x | IsAbelianGroupCode x ∧ IsTorsionFreeAddGroupCode x}

@[simp]
theorem mem_countableTFABSet_iff {x : StructureCode addGroupLanguage ℕ} :
    x ∈ countableTFABSet ↔ IsAbelianGroupCode x ∧ IsTorsionFreeAddGroupCode x := by rfl

theorem measurableSet_countableAbelianGroupSet : MeasurableSet countableAbelianGroupSet := by
  have h1 : MeasurableSet {x : StructureCode addGroupLanguage ℕ |
      ∀ a b c : ℕ, codeAddAddGroup x (codeAddAddGroup x a b) c =
        codeAddAddGroup x a (codeAddAddGroup x b c)} := by
    have heq : {x : StructureCode addGroupLanguage ℕ |
        ∀ a b c : ℕ, codeAddAddGroup x (codeAddAddGroup x a b) c =
          codeAddAddGroup x a (codeAddAddGroup x b c)} =
        ⋂ (a : ℕ) (b : ℕ) (c : ℕ), ⋃ (u : ℕ) (v : ℕ) (w : ℕ),
          ({x | codeAddAddGroup x a b = u} ∩ {x | codeAddAddGroup x b c = v} ∩
            {x | codeAddAddGroup x u c = w} ∩ {x | codeAddAddGroup x a v = w}) := by
      ext x; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff]
      refine ⟨fun h a b c ↦ ⟨_, _, _, ⟨⟨rfl, rfl⟩, rfl⟩, (h a b c).symm⟩,
        fun h a b c ↦ ?_⟩
      obtain ⟨u, v, w, ⟨⟨rfl, rfl⟩, rfl⟩, hw⟩ := h a b c
      exact hw.symm
    rw [heq]
    refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
      MeasurableSet.iInter fun c ↦ MeasurableSet.iUnion fun u ↦
      MeasurableSet.iUnion fun v ↦ MeasurableSet.iUnion fun w ↦ ?_
    exact (((isClosed_eq (continuous_codeAddAddGroup a b) continuous_const).measurableSet.inter
      (isClosed_eq (continuous_codeAddAddGroup b c) continuous_const).measurableSet).inter
      (isClosed_eq (continuous_codeAddAddGroup u c) continuous_const).measurableSet).inter
      (isClosed_eq (continuous_codeAddAddGroup a v) continuous_const).measurableSet
  have h2 : MeasurableSet {x : StructureCode addGroupLanguage ℕ |
      ∀ a b : ℕ, codeAddAddGroup x a b = codeAddAddGroup x b a} := by
    have heq : {x : StructureCode addGroupLanguage ℕ |
        ∀ a b : ℕ, codeAddAddGroup x a b = codeAddAddGroup x b a} =
        ⋂ (a : ℕ) (b : ℕ), {x | codeAddAddGroup x a b = codeAddAddGroup x b a} := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
      (isClosed_eq (continuous_codeAddAddGroup a b) (continuous_codeAddAddGroup b a)).measurableSet
  have h3 : MeasurableSet {x : StructureCode addGroupLanguage ℕ |
      ∀ a : ℕ, codeAddAddGroup x (codeZeroAddGroup x) a = a} := by
    have heq : {x : StructureCode addGroupLanguage ℕ |
        ∀ a : ℕ, codeAddAddGroup x (codeZeroAddGroup x) a = a} =
        ⋂ a : ℕ, ⋃ z : ℕ, ({x | codeZeroAddGroup x = z} ∩ {x | codeAddAddGroup x z a = a}) := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun a ↦ MeasurableSet.iUnion fun z ↦
      (isClosed_eq continuous_codeZeroAddGroup continuous_const).measurableSet.inter
        (isClosed_eq (continuous_codeAddAddGroup z a) continuous_const).measurableSet
  have h4 : MeasurableSet {x : StructureCode addGroupLanguage ℕ |
      ∀ a : ℕ, ∃ b : ℕ, codeAddAddGroup x a b = codeZeroAddGroup x} := by
    have heq : {x : StructureCode addGroupLanguage ℕ |
        ∀ a : ℕ, ∃ b : ℕ, codeAddAddGroup x a b = codeZeroAddGroup x} =
        ⋂ a : ℕ, ⋃ b : ℕ, {x | codeAddAddGroup x a b = codeZeroAddGroup x} := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun a ↦ MeasurableSet.iUnion fun b ↦
      (isClosed_eq (continuous_codeAddAddGroup a b) continuous_codeZeroAddGroup).measurableSet
  have heq : countableAbelianGroupSet =
      {x | ∀ a b c : ℕ, codeAddAddGroup x (codeAddAddGroup x a b) c =
        codeAddAddGroup x a (codeAddAddGroup x b c)} ∩
      ({x | ∀ a b : ℕ, codeAddAddGroup x a b = codeAddAddGroup x b a} ∩
      ({x | ∀ a : ℕ, codeAddAddGroup x (codeZeroAddGroup x) a = a} ∩
      {x | ∀ a : ℕ, ∃ b : ℕ, codeAddAddGroup x a b = codeZeroAddGroup x})) := by
    ext x; rfl
  rw [heq]
  exact h1.inter (h2.inter (h3.inter h4))

theorem measurableSet_countableTFABSet : MeasurableSet countableTFABSet := by
  have htf : MeasurableSet {x : StructureCode addGroupLanguage ℕ |
      IsTorsionFreeAddGroupCode x} := by
    have heq : {x : StructureCode addGroupLanguage ℕ | IsTorsionFreeAddGroupCode x} =
        ⋂ (k : ℕ) (a : ℕ),
          ({x | k = 0} ∪ {x | codeNsmulAddGroup x k a = codeZeroAddGroup x}ᶜ ∪
            {x | a = codeZeroAddGroup x}) := by
      ext x
      simp only [IsTorsionFreeAddGroupCode, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
      refine ⟨fun h k a ↦ ?_, fun h k a hk hns ↦ ?_⟩
      · by_cases hk : k = 0
        · exact Or.inl (Or.inl hk)
        · by_cases hns : codeNsmulAddGroup x k a = codeZeroAddGroup x
          · exact Or.inr (h k a hk hns)
          · exact Or.inl (Or.inr hns)
      · rcases h k a with (hk0 | hns') | ha
        · exact (hk hk0).elim
        · exact (hns' hns).elim
        · exact ha
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun a ↦ ?_
    exact ((MeasurableSet.const (k = 0)).union
      (isClosed_eq (continuous_codeNsmulAddGroup k a)
        continuous_codeZeroAddGroup).measurableSet.compl).union
      (isClosed_eq continuous_const continuous_codeZeroAddGroup).measurableSet
  exact measurableSet_countableAbelianGroupSet.inter htf

private theorem codeZeroAddGroup_perm_smul (σ : Equiv.Perm ℕ)
    (x : StructureCode addGroupLanguage ℕ) :
    codeZeroAddGroup (σ • x) = σ (codeZeroAddGroup x) := by
  have h : (σ.symm ∘ ![] : Fin 0 → ℕ) = ![] := Subsingleton.elim _ _
  change (σ • x).funCode 0 addGroupZeroSym ![] = σ (x.funCode 0 addGroupZeroSym ![])
  rw [StructureCode.funCode_perm_smul, h]

private theorem codeAddAddGroup_perm_smul (σ : Equiv.Perm ℕ)
    (x : StructureCode addGroupLanguage ℕ) (a b : ℕ) :
    codeAddAddGroup (σ • x) a b = σ (codeAddAddGroup x (σ.symm a) (σ.symm b)) := by
  have h : (σ.symm ∘ ![a, b] : Fin 2 → ℕ) = ![σ.symm a, σ.symm b] := by
    ext i; fin_cases i <;> rfl
  change (σ • x).funCode 2 addGroupAddSym ![a, b] =
    σ (x.funCode 2 addGroupAddSym ![σ.symm a, σ.symm b])
  rw [StructureCode.funCode_perm_smul, h]

private theorem codeNsmulAddGroup_perm_smul (σ : Equiv.Perm ℕ)
    (x : StructureCode addGroupLanguage ℕ) (k a : ℕ) :
    codeNsmulAddGroup (σ • x) k a = σ (codeNsmulAddGroup x k (σ.symm a)) := by
  induction k with
  | zero => exact codeZeroAddGroup_perm_smul σ x
  | succ k ih =>
    simp [codeNsmulAddGroup, codeAddAddGroup_perm_smul, ih]

theorem isIsoInvariantSet_countableAbelianGroupSet :
    IsIsoInvariantSet countableAbelianGroupSet := by
  rw [isIsoInvariantSet_iff_forall_perm_smul]
  rintro σ x ⟨h1, h2, h3, h4⟩
  refine ⟨fun a b c ↦ ?_, fun a b ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · simp [codeAddAddGroup_perm_smul, h1]
  · simp [codeAddAddGroup_perm_smul, h2]
  · simp [codeAddAddGroup_perm_smul, codeZeroAddGroup_perm_smul, h3]
  · obtain ⟨b, hb⟩ := h4 (σ.symm a)
    exact ⟨σ b, by simp [codeAddAddGroup_perm_smul, codeZeroAddGroup_perm_smul, hb]⟩

theorem isIsoInvariantSet_countableTFABSet : IsIsoInvariantSet countableTFABSet := by
  rw [isIsoInvariantSet_iff_forall_perm_smul]
  rintro σ x ⟨hab, htf⟩
  refine ⟨isIsoInvariantSet_iff_forall_perm_smul.1
    isIsoInvariantSet_countableAbelianGroupSet σ hab, fun k a hk hns ↦ ?_⟩
  rw [codeNsmulAddGroup_perm_smul, codeZeroAddGroup_perm_smul, σ.injective.eq_iff] at hns
  have ha := htf k (σ.symm a) hk hns
  simpa [codeZeroAddGroup_perm_smul] using congrArg σ ha

/-! ### 2. Tagged Abelian Group Borel classes in `StructureCode taggedLanguage ℕ` -/

/-- Forgetful projection from `StructureCode taggedLanguage V` to
`StructureCode addGroupLanguage V`. -/
@[expose] def forgetTags {V : Type*} (x : StructureCode taggedLanguage V) :
    StructureCode addGroupLanguage V where
  funCode := x.funCode
  relCode _ R := Empty.elim R

@[simp]
theorem forgetTags_funCode {V : Type*} (x : StructureCode taggedLanguage V)
    (n : ℕ) (f : addGroupLanguage.Functions n) (a : Fin n → V) :
    (forgetTags x).funCode n f a = x.funCode n f a := by rfl

@[fun_prop]
theorem continuous_forgetTags {V : Type*} [TopologicalSpace V] :
    Continuous (forgetTags (V := V)) :=
  StructureCode.continuous_iff.2
    ⟨fun n f a ↦ StructureCode.continuous_funCode_apply (L := taggedLanguage) n f a,
      fun _ R ↦ Empty.elim R⟩

@[fun_prop]
theorem measurable_forgetTags {V : Type*} [MeasurableSpace V] :
    Measurable (forgetTags (V := V)) :=
  StructureCode.measurable_iff.2
    ⟨fun n f a ↦ StructureCode.measurable_funCode_apply (L := taggedLanguage) n f a,
      fun _ R ↦ Empty.elim R⟩

@[simp]
theorem forgetTags_perm_smul {V : Type*} (σ : Equiv.Perm V) (x : StructureCode taggedLanguage V) :
    forgetTags (σ • x) = σ • forgetTags x := by
  ext n s a
  · rfl
  · exact Empty.elim s

/-- Decoded $0$ value of `x : StructureCode taggedLanguage ℕ`. -/
@[expose] def codeZeroTagged (x : StructureCode taggedLanguage ℕ) : ℕ :=
  x.funCode 0 taggedZeroSym ![]

/-- Decoded $+$ operation of `x : StructureCode taggedLanguage ℕ`. -/
@[expose] def codeAddTagged (x : StructureCode taggedLanguage ℕ) (a b : ℕ) : ℕ :=
  x.funCode 2 taggedAddSym ![a, b]

/-- Iterated addition $k \cdot a$ in `x : StructureCode taggedLanguage ℕ`. -/
@[expose] def codeNsmulTagged (x : StructureCode taggedLanguage ℕ) (k a : ℕ) : ℕ :=
  codeNsmulAddGroup (forgetTags x) k a

/-- Decoded membership $a \in U_n$ in `x : StructureCode taggedLanguage ℕ`. -/
@[expose] def codePredTagged (x : StructureCode taggedLanguage ℕ) (n a : ℕ) : Bool :=
  x.relCode 1 (taggedPredSym n) ![a]

@[fun_prop]
theorem continuous_codeZeroTagged : Continuous codeZeroTagged :=
  StructureCode.continuous_funCode_apply 0 taggedZeroSym ![]

@[fun_prop]
theorem continuous_codeAddTagged (a b : ℕ) :
    Continuous fun x : StructureCode taggedLanguage ℕ ↦ codeAddTagged x a b :=
  StructureCode.continuous_funCode_apply 2 taggedAddSym ![a, b]

@[fun_prop]
theorem continuous_codeNsmulTagged (k a : ℕ) :
    Continuous fun x : StructureCode taggedLanguage ℕ ↦ codeNsmulTagged x k a :=
  (continuous_codeNsmulAddGroup k a).comp continuous_forgetTags

@[fun_prop]
theorem continuous_codePredTagged (n a : ℕ) :
    Continuous fun x : StructureCode taggedLanguage ℕ ↦ codePredTagged x n a :=
  StructureCode.continuous_relCode_apply 1 (taggedPredSym n) ![a]

/-- Predicate stating that `x : StructureCode taggedLanguage ℕ` is a tagged abelian group
(Definition 1.1, `main.tex:230-233`). -/
@[expose] def IsTaggedAbelianGroupCode (x : StructureCode taggedLanguage ℕ) : Prop :=
  IsAbelianGroupCode (forgetTags x) ∧
  ∀ n : ℕ,
    codePredTagged x n (codeZeroTagged x) = true ∧
    (∀ a b : ℕ, codePredTagged x n a = true → codePredTagged x n b = true →
      codePredTagged x n (codeAddTagged x a b) = true) ∧
    (∀ a b : ℕ, codePredTagged x n a = true → codeAddTagged x a b = codeZeroTagged x →
      codePredTagged x n b = true)

/-- The class $\Omega_{\omega,\emptyset}^-$ of countable Tagged Abelian Groups in
`StructureCode taggedLanguage ℕ` (`main.tex:230-233, 268, 318`). -/
def countableTaggedAbelianGroupSet : Set (StructureCode taggedLanguage ℕ) :=
  {x | IsTaggedAbelianGroupCode x}

@[simp]
theorem mem_countableTaggedAbelianGroupSet_iff {x : StructureCode taggedLanguage ℕ} :
    x ∈ countableTaggedAbelianGroupSet ↔ IsTaggedAbelianGroupCode x := by rfl

/-- Abbreviation $\Omega_{\omega,\emptyset}^-$ from Section 2 (`main.tex:268`). -/
abbrev omegaMinusSet : Set (StructureCode taggedLanguage ℕ) :=
  countableTaggedAbelianGroupSet

/-- The class of countable tagged abelian groups of exponent $2$ (whose underlying abelian group
is isomorphic to $\bigoplus_\omega \mathbb{F}_2$, Theorem 3.1, `main.tex:318-320`). -/
def countableF2TaggedAbelianGroupSet : Set (StructureCode taggedLanguage ℕ) :=
  {x | IsTaggedAbelianGroupCode x ∧ ∀ a : ℕ, codeAddTagged x a a = codeZeroTagged x}

@[simp]
theorem mem_countableF2TaggedAbelianGroupSet_iff {x : StructureCode taggedLanguage ℕ} :
    x ∈ countableF2TaggedAbelianGroupSet ↔
      IsTaggedAbelianGroupCode x ∧ ∀ a : ℕ, codeAddTagged x a a = codeZeroTagged x := by rfl

theorem countableF2TaggedAbelianGroupSet_subset_countableTaggedAbelianGroupSet :
    countableF2TaggedAbelianGroupSet ⊆ countableTaggedAbelianGroupSet :=
  fun _ hx ↦ hx.1

theorem measurableSet_countableTaggedAbelianGroupSet :
    MeasurableSet countableTaggedAbelianGroupSet := by
  have hbase : MeasurableSet {x : StructureCode taggedLanguage ℕ |
      IsAbelianGroupCode (forgetTags x)} :=
    measurableSet_countableAbelianGroupSet.preimage measurable_forgetTags
  have hsub0 : MeasurableSet {x : StructureCode taggedLanguage ℕ |
      ∀ n : ℕ, codePredTagged x n (codeZeroTagged x) = true} := by
    have heq : {x : StructureCode taggedLanguage ℕ |
        ∀ n : ℕ, codePredTagged x n (codeZeroTagged x) = true} =
        ⋂ n : ℕ, ⋃ z : ℕ, ({x | codeZeroTagged x = z} ∩ {x | codePredTagged x n z = true}) := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun z ↦
      (isClosed_eq continuous_codeZeroTagged continuous_const).measurableSet.inter
        (isClosed_eq (continuous_codePredTagged n z) continuous_const).measurableSet
  have hsubAdd : MeasurableSet {x : StructureCode taggedLanguage ℕ |
      ∀ (n a b : ℕ), codePredTagged x n a = true → codePredTagged x n b = true →
        codePredTagged x n (codeAddTagged x a b) = true} := by
    have heq : {x : StructureCode taggedLanguage ℕ |
        ∀ (n a b : ℕ), codePredTagged x n a = true → codePredTagged x n b = true →
          codePredTagged x n (codeAddTagged x a b) = true} =
        ⋂ (n : ℕ) (a : ℕ) (b : ℕ),
          ({x | codePredTagged x n a = true}ᶜ ∪ {x | codePredTagged x n b = true}ᶜ ∪
            ⋃ s : ℕ, ({x | codeAddTagged x a b = s} ∩ {x | codePredTagged x n s = true})) := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_iUnion, mem_inter_iff]
      refine ⟨fun h n a b ↦ ?_, fun h n a b ha hb ↦ ?_⟩
      · by_cases ha : codePredTagged x n a = true
        · by_cases hb : codePredTagged x n b = true
          · exact Or.inr ⟨_, rfl, h n a b ha hb⟩
          · exact Or.inl (Or.inr hb)
        · exact Or.inl (Or.inl ha)
      · rcases h n a b with (hna | hnb) | ⟨s, rfl, hs⟩
        · exact (hna ha).elim
        · exact (hnb hb).elim
        · exact hs
    rw [heq]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun a ↦
      MeasurableSet.iInter fun b ↦ ?_
    exact ((isClosed_eq (continuous_codePredTagged n a) continuous_const).measurableSet.compl.union
      (isClosed_eq (continuous_codePredTagged n b) continuous_const).measurableSet.compl).union
      (MeasurableSet.iUnion fun s ↦
        (isClosed_eq (continuous_codeAddTagged a b) continuous_const).measurableSet.inter
          (isClosed_eq (continuous_codePredTagged n s) continuous_const).measurableSet)
  have hsubNeg : MeasurableSet {x : StructureCode taggedLanguage ℕ |
      ∀ (n a b : ℕ), codePredTagged x n a = true → codeAddTagged x a b = codeZeroTagged x →
        codePredTagged x n b = true} := by
    have heq : {x : StructureCode taggedLanguage ℕ |
        ∀ (n a b : ℕ), codePredTagged x n a = true → codeAddTagged x a b = codeZeroTagged x →
          codePredTagged x n b = true} =
        ⋂ (n : ℕ) (a : ℕ) (b : ℕ),
          ({x | codePredTagged x n a = true}ᶜ ∪ {x | codeAddTagged x a b = codeZeroTagged x}ᶜ ∪
            {x | codePredTagged x n b = true}) := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
      refine ⟨fun h n a b ↦ ?_, fun h n a b ha h0 ↦ ?_⟩
      · by_cases ha : codePredTagged x n a = true
        · by_cases h0 : codeAddTagged x a b = codeZeroTagged x
          · exact Or.inr (h n a b ha h0)
          · exact Or.inl (Or.inr h0)
        · exact Or.inl (Or.inl ha)
      · rcases h n a b with (hna | hn0) | hb
        · exact (hna ha).elim
        · exact (hn0 h0).elim
        · exact hb
    rw [heq]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun a ↦
      MeasurableSet.iInter fun b ↦ ?_
    exact ((isClosed_eq (continuous_codePredTagged n a) continuous_const).measurableSet.compl.union
      (isClosed_eq (continuous_codeAddTagged a b)
        continuous_codeZeroTagged).measurableSet.compl).union
      (isClosed_eq (continuous_codePredTagged n b) continuous_const).measurableSet
  have heq : countableTaggedAbelianGroupSet =
      {x | IsAbelianGroupCode (forgetTags x)} ∩
      ({x | ∀ n : ℕ, codePredTagged x n (codeZeroTagged x) = true} ∩
      ({x | ∀ (n a b : ℕ), codePredTagged x n a = true → codePredTagged x n b = true →
        codePredTagged x n (codeAddTagged x a b) = true} ∩
      {x | ∀ (n a b : ℕ), codePredTagged x n a = true → codeAddTagged x a b = codeZeroTagged x →
        codePredTagged x n b = true})) := by
    ext x
    simp only [mem_countableTaggedAbelianGroupSet_iff, IsTaggedAbelianGroupCode, mem_inter_iff,
      mem_ofPred_eq]
    exact ⟨fun ⟨h0, h⟩ ↦ ⟨h0, fun n ↦ (h n).1, fun n ↦ (h n).2.1, fun n ↦ (h n).2.2⟩,
      fun ⟨h0, h1, h2, h3⟩ ↦ ⟨h0, fun n ↦ ⟨h1 n, h2 n, h3 n⟩⟩⟩
  rw [heq]
  exact hbase.inter (hsub0.inter (hsubAdd.inter hsubNeg))

theorem measurableSet_countableF2TaggedAbelianGroupSet :
    MeasurableSet countableF2TaggedAbelianGroupSet := by
  have hexp2 : MeasurableSet {x : StructureCode taggedLanguage ℕ |
      ∀ a : ℕ, codeAddTagged x a a = codeZeroTagged x} := by
    have heq : {x : StructureCode taggedLanguage ℕ |
        ∀ a : ℕ, codeAddTagged x a a = codeZeroTagged x} =
        ⋂ a : ℕ, {x | codeAddTagged x a a = codeZeroTagged x} := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun a ↦
      (isClosed_eq (continuous_codeAddTagged a a) continuous_codeZeroTagged).measurableSet
  exact measurableSet_countableTaggedAbelianGroupSet.inter hexp2

private theorem codeZeroTagged_perm_smul (σ : Equiv.Perm ℕ)
    (x : StructureCode taggedLanguage ℕ) :
    codeZeroTagged (σ • x) = σ (codeZeroTagged x) :=
  codeZeroAddGroup_perm_smul σ (forgetTags x)

private theorem codeAddTagged_perm_smul (σ : Equiv.Perm ℕ)
    (x : StructureCode taggedLanguage ℕ) (a b : ℕ) :
    codeAddTagged (σ • x) a b = σ (codeAddTagged x (σ.symm a) (σ.symm b)) :=
  codeAddAddGroup_perm_smul σ (forgetTags x) a b

private theorem codePredTagged_perm_smul (σ : Equiv.Perm ℕ)
    (x : StructureCode taggedLanguage ℕ) (n a : ℕ) :
    codePredTagged (σ • x) n a = codePredTagged x n (σ.symm a) := by
  have h : (σ.symm ∘ ![a] : Fin 1 → ℕ) = ![σ.symm a] := by
    ext i; fin_cases i; rfl
  change (σ • x).relCode 1 (taggedPredSym n) ![a] =
    x.relCode 1 (taggedPredSym n) ![σ.symm a]
  rw [StructureCode.relCode_perm_smul, h]

theorem isIsoInvariantSet_countableTaggedAbelianGroupSet :
    IsIsoInvariantSet countableTaggedAbelianGroupSet := by
  rw [isIsoInvariantSet_iff_forall_perm_smul]
  rintro σ x ⟨hab, hsub⟩
  have hab' : IsAbelianGroupCode (forgetTags (σ • x)) := by
    rw [forgetTags_perm_smul]
    exact isIsoInvariantSet_iff_forall_perm_smul.1
      isIsoInvariantSet_countableAbelianGroupSet σ hab
  refine ⟨hab', fun n ↦ ?_⟩
  refine ⟨?_, fun a b ha hb ↦ ?_, fun a b ha h0 ↦ ?_⟩
  · simp [codePredTagged_perm_smul, codeZeroTagged_perm_smul, (hsub n).1]
  · rw [codePredTagged_perm_smul] at ha hb
    simpa [codePredTagged_perm_smul, codeAddTagged_perm_smul] using
      (hsub n).2.1 (σ.symm a) (σ.symm b) ha hb
  · rw [codePredTagged_perm_smul] at ha
    rw [codeAddTagged_perm_smul, codeZeroTagged_perm_smul, σ.injective.eq_iff] at h0
    simpa [codePredTagged_perm_smul] using (hsub n).2.2 (σ.symm a) (σ.symm b) ha h0

theorem isIsoInvariantSet_countableF2TaggedAbelianGroupSet :
    IsIsoInvariantSet countableF2TaggedAbelianGroupSet := by
  rw [isIsoInvariantSet_iff_forall_perm_smul]
  rintro σ x ⟨htag, hexp⟩
  refine ⟨isIsoInvariantSet_iff_forall_perm_smul.1
    isIsoInvariantSet_countableTaggedAbelianGroupSet σ htag, fun a ↦ ?_⟩
  simp [codeAddTagged_perm_smul, codeZeroTagged_perm_smul, hexp]

/-- Every tagged abelian group `T : TaggedAbelianGroup M` encoded along $e : M \simeq \mathbb{N}$
lies in `countableTaggedAbelianGroupSet` ($\Omega_{\omega,\emptyset}^-$). -/
theorem TaggedAbelianGroup.encodeCode_mem_countableTaggedAbelianGroupSet
    {M : Type*} [AddCommGroup M] (T : TaggedAbelianGroup M) (e : M ≃ ℕ) :
    T.encodeCode e ∈ countableTaggedAbelianGroupSet := by
  refine ⟨⟨fun a b c ↦ ?_, fun a b ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩, fun n ↦ ⟨?_, ?_, ?_⟩⟩
  · dsimp [codeAddAddGroup]
    rw [forgetTags_funCode, forgetTags_funCode, forgetTags_funCode, forgetTags_funCode]
    simp [add_assoc]
  · dsimp [codeAddAddGroup]
    rw [forgetTags_funCode, forgetTags_funCode]
    simp [add_comm]
  · dsimp [codeAddAddGroup, codeZeroAddGroup]
    rw [forgetTags_funCode, forgetTags_funCode]
    simp
  · refine ⟨e (-e.symm a), ?_⟩
    dsimp [codeAddAddGroup, codeZeroAddGroup]
    rw [forgetTags_funCode, forgetTags_funCode]
    simp
  · simp [codePredTagged, codeZeroTagged, (T.subgroups n).zero_mem]
  · intro a b ha hb
    simp only [codePredTagged, Matrix.cons_val_zero,
      TaggedAbelianGroup.encodeCode_relCode_pred_eq_true] at ha hb ⊢
    simpa [codeAddTagged] using (T.subgroups n).add_mem ha hb
  · intro a b ha h0
    simp only [codePredTagged, Matrix.cons_val_zero,
      TaggedAbelianGroup.encodeCode_relCode_pred_eq_true] at ha ⊢
    simp only [codeAddTagged, codeZeroTagged, TaggedAbelianGroup.encodeCode_funCode_add,
      TaggedAbelianGroup.encodeCode_funCode_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0
    have hsum : e.symm a + e.symm b = 0 := e.injective h0
    have hneg : e.symm b = -e.symm a := eq_neg_of_add_eq_zero_right hsum
    rw [hneg]
    exact (T.subgroups n).neg_mem ha

/-- Every tagged abelian group `T : TaggedAbelianGroup M` of exponent $2$ ($\forall x,\, x + x = 0$)
encoded along $e : M \simeq \mathbb{N}$ lies in `countableF2TaggedAbelianGroupSet`. -/
theorem TaggedAbelianGroup.encodeCode_mem_countableF2TaggedAbelianGroupSet
    {M : Type*} [AddCommGroup M] (T : TaggedAbelianGroup M) (e : M ≃ ℕ)
    (hexp : ∀ x : M, x + x = 0) :
    T.encodeCode e ∈ countableF2TaggedAbelianGroupSet := by
  refine ⟨T.encodeCode_mem_countableTaggedAbelianGroupSet e, fun a ↦ ?_⟩
  simp [codeAddTagged, codeZeroTagged, hexp]

/-! ### 3. The Shelah–Ulrich classes $\Omega_{\omega,\emptyset}$ and $\Omega_{\omega,\emptyset}^p$
(`main.tex:269-272`) -/

/-- Canonical enumeration of the countable free abelian group $\bigoplus_\omega \mathbb{Z}$
(`ℕ →₀ ℤ`). -/
noncomputable def freeAbelianEquivNat : (ℕ →₀ ℤ) ≃ ℕ :=
  Classical.choice (nonempty_equiv_of_countable (α := ℕ →₀ ℤ) (β := ℕ))

/-- The class $\Omega_{\omega,\emptyset}$ of tagged abelian groups with universe
$\bigoplus_\omega \mathbb{Z}$ (`main.tex:269`). -/
def omegaSet : Set (StructureCode taggedLanguage ℕ) :=
  {x | IsTaggedAbelianGroupCode x ∧
    codeZeroTagged x = freeAbelianEquivNat 0 ∧
    ∀ a b : ℕ, codeAddTagged x a b =
      freeAbelianEquivNat (freeAbelianEquivNat.symm a + freeAbelianEquivNat.symm b)}

@[simp]
theorem mem_omegaSet_iff {x : StructureCode taggedLanguage ℕ} :
    x ∈ omegaSet ↔
      IsTaggedAbelianGroupCode x ∧
        codeZeroTagged x = freeAbelianEquivNat 0 ∧
        ∀ a b : ℕ, codeAddTagged x a b =
          freeAbelianEquivNat (freeAbelianEquivNat.symm a + freeAbelianEquivNat.symm b) := by rfl

/-- Predicate stating that a subgroup $U \le M$ of an abelian group $M$ is a **pure subgroup**
($k M \cap U = k U$ for every $k \neq 0$, `main.tex:271`). -/
def IsPureSubgroup {M : Type*} [AddCommGroup M] (U : AddSubgroup M) : Prop :=
  ∀ (k : ℕ) (x : M), k ≠ 0 → k • x ∈ U → ∃ u ∈ U, k • u = k • x

theorem isPureSubgroup_def {M : Type*} [AddCommGroup M] (U : AddSubgroup M) :
    IsPureSubgroup U =
      ∀ (k : ℕ) (x : M), k ≠ 0 → k • x ∈ U → ∃ u ∈ U, k • u = k • x := by rfl

@[simp]
theorem isPureSubgroup_iff {M : Type*} [AddCommGroup M] {U : AddSubgroup M} :
    IsPureSubgroup U ↔
      ∀ (k : ℕ) (x : M), k ≠ 0 → k • x ∈ U → ∃ u ∈ U, k • u = k • x := by rfl

/-- On a torsion-free abelian group $M$, a subgroup $U \le M$ is pure iff $k \cdot x \in U$ implies
$x \in U$ for every $k \neq 0$. -/
theorem isPureSubgroup_iff_of_torsionFree {M : Type*} [AddCommGroup M]
    (htf : ∀ (k : ℕ) (x : M), k ≠ 0 → k • x = 0 → x = 0) (U : AddSubgroup M) :
    IsPureSubgroup U ↔ ∀ (k : ℕ) (x : M), k ≠ 0 → k • x ∈ U → x ∈ U := by
  rw [isPureSubgroup_iff]
  refine ⟨fun h k x hk hkx ↦ ?_, fun h k x hk hkx ↦ ⟨x, h k x hk hkx, rfl⟩⟩
  obtain ⟨u, hu, hku⟩ := h k x hk hkx
  have hsub : k • (x - u) = 0 := by rw [smul_sub, hku, sub_self]
  exact (sub_eq_zero.1 (htf k (x - u) hk hsub)) ▸ hu

/-- On $\bigoplus_\iota \mathbb{Z}$ (`ι →₀ ℤ`), a subgroup $U$ is pure iff $k \cdot x \in U$
implies $x \in U$ for every $k \neq 0$. -/
theorem isPureSubgroup_finsupp_int_iff {ι : Type*} (U : AddSubgroup (ι →₀ ℤ)) :
    IsPureSubgroup U ↔ ∀ (k : ℕ) (x : ι →₀ ℤ), k ≠ 0 → k • x ∈ U → x ∈ U :=
  isPureSubgroup_iff_of_torsionFree (fun k x hk hkx ↦ by
    ext i
    have hi : (k : ℤ) * x i = 0 := by simpa [nsmul_eq_mul] using DFunLike.congr_fun hkx i
    exact (mul_eq_zero.1 hi).resolve_left (Nat.cast_ne_zero.2 hk)) U

/-- The class $\Omega_{\omega,\emptyset}^p$ of tagged abelian groups with universe
$\bigoplus_\omega \mathbb{Z}$ where each distinguished subgroup $U_n$ is a pure subgroup of
$\bigoplus_\omega \mathbb{Z}$ (`main.tex:270-272`). -/
def omegaPureSet : Set (StructureCode taggedLanguage ℕ) :=
  {x | x ∈ omegaSet ∧
    ∀ (n k a : ℕ), k ≠ 0 → codePredTagged x n (codeNsmulTagged x k a) = true →
      codePredTagged x n a = true}

@[simp]
theorem mem_omegaPureSet_iff {x : StructureCode taggedLanguage ℕ} :
    x ∈ omegaPureSet ↔
      x ∈ omegaSet ∧
        ∀ (n k a : ℕ), k ≠ 0 → codePredTagged x n (codeNsmulTagged x k a) = true →
          codePredTagged x n a = true := by rfl

theorem measurableSet_omegaSet : MeasurableSet omegaSet := by
  have hzero : MeasurableSet {x : StructureCode taggedLanguage ℕ |
      codeZeroTagged x = freeAbelianEquivNat 0} :=
    (isClosed_eq continuous_codeZeroTagged continuous_const).measurableSet
  have hadd : MeasurableSet {x : StructureCode taggedLanguage ℕ |
      ∀ a b : ℕ, codeAddTagged x a b =
        freeAbelianEquivNat (freeAbelianEquivNat.symm a + freeAbelianEquivNat.symm b)} := by
    have heq : {x : StructureCode taggedLanguage ℕ |
        ∀ a b : ℕ, codeAddTagged x a b =
          freeAbelianEquivNat (freeAbelianEquivNat.symm a + freeAbelianEquivNat.symm b)} =
        ⋂ (a : ℕ) (b : ℕ), {x | codeAddTagged x a b =
          freeAbelianEquivNat (freeAbelianEquivNat.symm a + freeAbelianEquivNat.symm b)} := by
      ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
      (isClosed_eq (continuous_codeAddTagged a b) continuous_const).measurableSet
  exact measurableSet_countableTaggedAbelianGroupSet.inter (hzero.inter hadd)

theorem measurableSet_omegaPureSet : MeasurableSet omegaPureSet := by
  have hpure : MeasurableSet {x : StructureCode taggedLanguage ℕ |
      ∀ (n k a : ℕ), k ≠ 0 → codePredTagged x n (codeNsmulTagged x k a) = true →
        codePredTagged x n a = true} := by
    have heq : {x : StructureCode taggedLanguage ℕ |
        ∀ (n k a : ℕ), k ≠ 0 → codePredTagged x n (codeNsmulTagged x k a) = true →
          codePredTagged x n a = true} =
        ⋂ (n : ℕ) (k : ℕ) (a : ℕ),
          ({x | k = 0} ∪
            (⋃ s : ℕ, ({x | codeNsmulTagged x k a = s} ∩ {x | codePredTagged x n s = true}))ᶜ ∪
            {x | codePredTagged x n a = true}) := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_iUnion, mem_inter_iff]
      refine ⟨fun h n k a ↦ ?_, fun h n k a hk hns ↦ ?_⟩
      · by_cases hk : k = 0
        · exact Or.inl (Or.inl hk)
        · by_cases hns : ∃ s, codeNsmulTagged x k a = s ∧ codePredTagged x n s = true
          · obtain ⟨s, rfl, hs⟩ := hns
            exact Or.inr (h n k a hk hs)
          · exact Or.inl (Or.inr hns)
      · rcases h n k a with (hk0 | hns') | ha
        · exact (hk hk0).elim
        · exact (hns' ⟨_, rfl, hns⟩).elim
        · exact ha
    rw [heq]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun k ↦
      MeasurableSet.iInter fun a ↦ ?_
    exact ((MeasurableSet.const (k = 0)).union
      (MeasurableSet.iUnion fun s ↦
        (isClosed_eq (continuous_codeNsmulTagged k a) continuous_const).measurableSet.inter
          (isClosed_eq (continuous_codePredTagged n s) continuous_const).measurableSet).compl).union
      (isClosed_eq (continuous_codePredTagged n a) continuous_const).measurableSet
  exact measurableSet_omegaSet.inter hpure

end Papers.arxiv_2202_07452
