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

public import Papers.arxiv_2202_07452.BorelCompleteness
public import Papers.arxiv_2202_07452.ShelahUlrich

/-!
# Section 2 Borel Reductions and Theorem 2.1 [Shelah–Ulrich] (`arXiv:2202.07452`)

This module completes the Borel-measurable reductions of Section 2 (,
`main.tex:253-280`) of Michael C. Laskowski and Douglas S. Ulrich, *A proof of the Borel
completeness of torsion free abelian groups* (`arXiv:2202.07452v1`), and combines them with
Theorem 3.1 (`isBorelCompleteClass_countableTaggedAbelianGroupSet`) to prove the unconditional
**Theorem 2.1 [Shelah–Ulrich]** (`main.tex:257-259`):

- **Theorem 22 of `[ShU]` (`borelReducible_omegaMinusSet_omegaSet`, `main.tex:275`)**:
  $\Omega_{\omega,\emptyset}^- \le_B \Omega_{\omega,\emptyset}$.
- **Lemma 17 of `[ShU]` (`borelReducible_omegaSet_omegaPureSet`, `main.tex:276`)**:
  $\Omega_{\omega,\emptyset} \le_B \Omega_{\omega,\emptyset}^p$.
- **Lemma 19 of `[ShU]` (`borelReducible_omegaPureSet_countableTFABSet`, `main.tex:277-278`)**:
  $\Omega_{\omega,\emptyset}^p \le_B \mathrm{TFAB}$.
- **Theorem 2.1 [Shelah–Ulrich] (`theorem_2_1_shelah_ulrich`, `main.tex:257-259`)**:
  Unconditional Borel completeness and mutual Borel bireducibility of countable Tagged Abelian
  Groups, Abelian Groups, and Torsion-Free Abelian Groups ($\mathrm{TFAB}$).
-/

public section

namespace Papers.arxiv_2202_07452

open FirstOrder FirstOrder.Language PaperLib.FirstOrder.Language Function MeasureTheory Set
  TopologicalSpace

/-! ### 1. Measurability helpers for discrete/countable codomains and `StructureCode` -/

private theorem measurable_discrete_iff {X α : Type*} [MeasurableSpace X] [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] {f : X → α} :
    Measurable f ↔ ∀ a : α, MeasurableSet {x : X | f x = a} := by
  refine ⟨fun hf a ↦ hf (MeasurableSingletonClass.measurableSet_singleton a),
    fun h ↦ measurable_to_countable' h⟩

private theorem measurable_bool_iff_true {X : Type*} [MeasurableSpace X] {g : X → Bool} :
    Measurable g ↔ MeasurableSet {x : X | g x = true} := by
  rw [measurable_discrete_iff]
  refine ⟨fun h ↦ h true, fun hs b ↦ ?_⟩
  cases b
  · convert hs.compl using 1
    ext x
    simp
  · exact hs

private theorem measurable_comp₂ {X α β γ : Type*} [MeasurableSpace X]
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [Countable γ] [MeasurableSingletonClass γ]
    {F : X → α → β → γ} (hF : ∀ (a : α) (b : β), Measurable fun x : X ↦ F x a b)
    {f : X → α} {g : X → β} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x : X ↦ F x (f x) (g x) := by
  rw [measurable_discrete_iff]
  intro c
  have heq : {x : X | F x (f x) (g x) = c} =
      ⋃ (a : α) (b : β),
        ({x : X | f x = a} ∩ {x : X | g x = b} ∩ {x : X | F x a b = c}) := by
    ext x
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun b ↦
    (((measurable_discrete_iff.1 hf a).inter (measurable_discrete_iff.1 hg b)).inter
      (measurable_discrete_iff.1 (hF a b) c))

/-! ### 2. Theorem 22 of `[ShU]`: $\Omega_{\omega,\emptyset}^- \le_B \Omega_{\omega,\emptyset}$
(`main.tex:275`) -/

private structure CodeCarrier (x : omegaMinusSet) where
  val : ℕ
  deriving DecidableEq

namespace CodeCarrier

variable {x : omegaMinusSet}

@[ext]
private theorem ext {a b : CodeCarrier x} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

private def equivNat (x : omegaMinusSet) : CodeCarrier x ≃ ℕ where
  toFun := CodeCarrier.val
  invFun := CodeCarrier.mk
  left_inv a := by cases a; rfl
  right_inv _ := rfl

private theorem isTagged (x : omegaMinusSet) : IsTaggedAbelianGroupCode x.1 :=
  mem_countableTaggedAbelianGroupSet_iff.1 x.2

private instance instZero (x : omegaMinusSet) : Zero (CodeCarrier x) where
  zero := ⟨codeZeroTagged x.1⟩

private instance instAdd (x : omegaMinusSet) : Add (CodeCarrier x) where
  add a b := ⟨codeAddTagged x.1 a.val b.val⟩

private noncomputable instance instNeg (x : omegaMinusSet) : Neg (CodeCarrier x) where
  neg a := ⟨Classical.choose ((isTagged x).1.2.2.2 a.val)⟩

private noncomputable instance instSub (x : omegaMinusSet) : Sub (CodeCarrier x) where
  sub a b := a + -b

private theorem zero_val (x : omegaMinusSet) : (0 : CodeCarrier x).val = codeZeroTagged x.1 := rfl

private theorem add_val (x : omegaMinusSet) (a b : CodeCarrier x) :
    (a + b).val = codeAddTagged x.1 a.val b.val := rfl

private noncomputable instance instAddCommGroup (x : omegaMinusSet) :
    AddCommGroup (CodeCarrier x) where
  add_assoc a b c := ext ((isTagged x).1.1 a.val b.val c.val)
  zero_add a := ext ((isTagged x).1.2.2.1 a.val)
  add_zero a := ext (((isTagged x).1.2.1 a.val (codeZeroTagged x.1)).trans
    ((isTagged x).1.2.2.1 a.val))
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  sub_eq_add_neg _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := ext <|
    ((isTagged x).1.2.1 (Classical.choose ((isTagged x).1.2.2.2 a.val)) a.val).trans
      (Classical.choose_spec ((isTagged x).1.2.2.2 a.val))
  add_comm a b := ext ((isTagged x).1.2.1 a.val b.val)

private theorem neg_val_eq_iff (x : omegaMinusSet) (a : CodeCarrier x) (m : ℕ) :
    (-a).val = m ↔ codeAddTagged x.1 a.val m = codeZeroTagged x.1 := by
  constructor
  · rintro rfl
    exact congrArg CodeCarrier.val (add_neg_cancel a)
  · intro h
    have heq : a + ⟨m⟩ = 0 := ext h
    exact congrArg CodeCarrier.val (neg_eq_iff_add_eq_zero.2 heq)

private def decodeTagged (x : omegaMinusSet) : TaggedAbelianGroup (CodeCarrier x) where
  subgroups n :=
    { carrier := {a : CodeCarrier x | codePredTagged x.1 n a.val = true}
      zero_mem' := ((isTagged x).2 n).1
      add_mem' := fun {a b} ha hb ↦ ((isTagged x).2 n).2.1 a.val b.val ha hb
      neg_mem' := fun {a} ha ↦
        ((isTagged x).2 n).2.2 a.val (-a).val ha (congrArg CodeCarrier.val (add_neg_cancel a)) }

private theorem mem_decodeTagged_subgroups_iff (x : omegaMinusSet) (n : ℕ) (a : CodeCarrier x) :
    a ∈ (decodeTagged x).subgroups n ↔ codePredTagged x.1 n a.val = true := Iff.rfl

private theorem encodeCode_decodeTagged (x : omegaMinusSet) :
    (decodeTagged x).encodeCode (equivNat x) = x.1 := by
  ext n s a
  · cases s with
    | zero =>
      have ha : a = ![] := Subsingleton.elim _ _
      subst ha
      rw [TaggedAbelianGroup.encodeCode_funCode_zero]
      rfl
    | add =>
      have ha : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
      rw [ha, TaggedAbelianGroup.encodeCode_funCode_add]
      rfl
  · cases s with
    | pred k =>
      have ha : a = ![a 0] := by ext i; fin_cases i; rfl
      rw [ha]
      change ((decodeTagged x).encodeCode (equivNat x)).relCode 1 (taggedPredSym k) ![a 0] =
        x.1.relCode 1 (taggedPredSym k) ![a 0]
      rw [Bool.eq_iff_iff, TaggedAbelianGroup.encodeCode_relCode_pred_eq_true]
      rfl

end CodeCarrier

private theorem measurable_codeCarrier_neg {f : omegaMinusSet → ℕ} (hf : Measurable f) :
    Measurable fun x : omegaMinusSet ↦ (-(⟨f x⟩ : CodeCarrier x)).val := by
  rw [measurable_discrete_iff]
  intro m
  have heq : {x : omegaMinusSet | (-(⟨f x⟩ : CodeCarrier x)).val = m} =
      ⋃ u : ℕ, ({x : omegaMinusSet | f x = u} ∩
        {x : omegaMinusSet | codeAddTagged x.1 u m = codeZeroTagged x.1}) := by
    ext x
    simp [CodeCarrier.neg_val_eq_iff]
  rw [heq]
  refine MeasurableSet.iUnion fun u ↦ (measurable_discrete_iff.1 hf u).inter ?_
  exact (isClosed_eq ((continuous_codeAddTagged u m).comp continuous_subtype_val)
    (continuous_codeZeroTagged.comp continuous_subtype_val)).measurableSet

private theorem measurable_codeCarrier_nsmul (k : ℕ) (i : ℕ) :
    Measurable fun x : omegaMinusSet ↦ (k • (⟨i⟩ : CodeCarrier x)).val := by
  induction k with
  | zero =>
    change Measurable fun x : omegaMinusSet ↦ codeZeroTagged x.1
    exact (continuous_codeZeroTagged.comp continuous_subtype_val).measurable
  | succ k ih =>
    have hstep (x : omegaMinusSet) :
        ((k + 1) • (⟨i⟩ : CodeCarrier x)).val =
          codeAddTagged x.1 (k • (⟨i⟩ : CodeCarrier x)).val i := by
      rw [succ_nsmul, CodeCarrier.add_val]
    simp_rw [hstep]
    exact measurable_comp₂
      (fun a b ↦ ((continuous_codeAddTagged a b).comp continuous_subtype_val).measurable)
      ih measurable_const

private theorem measurable_codeCarrier_zsmul (k : ℤ) (i : ℕ) :
    Measurable fun x : omegaMinusSet ↦ (k • (⟨i⟩ : CodeCarrier x)).val := by
  cases k with
  | ofNat m =>
    simpa [natCast_zsmul] using measurable_codeCarrier_nsmul m i
  | negSucc m =>
    have hstep (x : omegaMinusSet) :
        (Int.negSucc m • (⟨i⟩ : CodeCarrier x)).val =
          (-((m + 1) • (⟨i⟩ : CodeCarrier x))).val := by
      rw [negSucc_zsmul]
    simp_rw [hstep]
    exact measurable_codeCarrier_neg (measurable_codeCarrier_nsmul (m + 1) i)

private theorem measurable_freeCoverHom_val (v : ℕ →₀ ℤ) :
    Measurable fun x : omegaMinusSet ↦
      (freeCoverHom (CodeCarrier x) (CodeCarrier.equivNat x) v).val := by
  induction v using Finsupp.induction with
  | zero =>
    simp only [map_zero, CodeCarrier.zero_val]
    exact (continuous_codeZeroTagged.comp continuous_subtype_val).measurable
  | single_add i k w _ _ ih =>
    simp only [map_add, freeCoverHom_single, CodeCarrier.add_val]
    exact measurable_comp₂
      (fun a b ↦ ((continuous_codeAddTagged a b).comp continuous_subtype_val).measurable)
      (measurable_codeCarrier_zsmul k i) ih

/-- Encoding of any tagged abelian group on $\bigoplus_\omega \mathbb{Z}$ into `omegaSet`. -/
noncomputable def encodeOmega (T : TaggedAbelianGroup (ℕ →₀ ℤ)) : omegaSet :=
  ⟨T.encodeCode freeAbelianEquivNat,
    mem_omegaSet_iff.2
      ⟨mem_countableTaggedAbelianGroupSet_iff.1
        (T.encodeCode_mem_countableTaggedAbelianGroupSet freeAbelianEquivNat),
        T.encodeCode_funCode_zero freeAbelianEquivNat ![],
        fun a b ↦ T.encodeCode_funCode_add freeAbelianEquivNat ![a, b]⟩⟩

/-- Explicit Borel reduction from $\Omega_{\omega,\emptyset}^-$ (`omegaMinusSet`) to
$\Omega_{\omega,\emptyset}$ (`omegaSet`). -/
noncomputable def omegaMinusToOmega (x : omegaMinusSet) : omegaSet :=
  encodeOmega (freeCoverTaggedGroup (CodeCarrier.decodeTagged x) (CodeCarrier.equivNat x))

theorem measurable_omegaMinusToOmega : Measurable omegaMinusToOmega := by
  refine Measurable.subtype_mk (StructureCode.measurable_iff.2 ⟨fun n f a ↦ ?_, fun n R a ↦ ?_⟩)
  · cases f with
    | zero =>
      change Measurable fun x : omegaMinusSet ↦
        ((freeCoverTaggedGroup (CodeCarrier.decodeTagged x) (CodeCarrier.equivNat x)).encodeCode
          freeAbelianEquivNat).funCode 0 taggedZeroSym a
      simp only [TaggedAbelianGroup.encodeCode_funCode_zero]
      exact measurable_const
    | add =>
      change Measurable fun x : omegaMinusSet ↦
        ((freeCoverTaggedGroup (CodeCarrier.decodeTagged x) (CodeCarrier.equivNat x)).encodeCode
          freeAbelianEquivNat).funCode 2 taggedAddSym a
      simp only [TaggedAbelianGroup.encodeCode_funCode_add]
      exact measurable_const
  · rcases R with ⟨m⟩
    change Measurable fun x : omegaMinusSet ↦
      ((freeCoverTaggedGroup (CodeCarrier.decodeTagged x) (CodeCarrier.equivNat x)).encodeCode
        freeAbelianEquivNat).relCode 1 (taggedPredSym m) a
    rw [measurable_bool_iff_true]
    simp only [TaggedAbelianGroup.encodeCode_relCode_pred_eq_true]
    let v : ℕ →₀ ℤ := freeAbelianEquivNat.symm (a 0)
    cases m with
    | zero =>
      have heq : {x : omegaMinusSet |
          v ∈ (freeCoverTaggedGroup (CodeCarrier.decodeTagged x)
            (CodeCarrier.equivNat x)).subgroups 0} =
          ⋃ u : ℕ, ({x : omegaMinusSet |
            (freeCoverHom (CodeCarrier x) (CodeCarrier.equivNat x) v).val = u} ∩
            {x : omegaMinusSet | codeZeroTagged x.1 = u}) := by
        ext x
        simp only [mem_freeCoverTaggedGroup_zero_iff, CodeCarrier.ext_iff, CodeCarrier.zero_val,
          mem_ofPred_eq, mem_iUnion, mem_inter_iff]
        exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, h1, h2⟩ ↦ h1.trans h2.symm⟩
      rw [heq]
      exact MeasurableSet.iUnion fun u ↦
        (measurable_discrete_iff.1 (measurable_freeCoverHom_val v) u).inter
          (measurable_discrete_iff.1
            (continuous_codeZeroTagged.comp continuous_subtype_val).measurable u)
    | succ n =>
      have heq : {x : omegaMinusSet |
          v ∈ (freeCoverTaggedGroup (CodeCarrier.decodeTagged x)
            (CodeCarrier.equivNat x)).subgroups (n + 1)} =
          ⋃ u : ℕ, ({x : omegaMinusSet |
            (freeCoverHom (CodeCarrier x) (CodeCarrier.equivNat x) v).val = u} ∩
            {x : omegaMinusSet | codePredTagged x.1 n u = true}) := by
        ext x
        simp [mem_freeCoverTaggedGroup_succ_iff, CodeCarrier.mem_decodeTagged_subgroups_iff]
      rw [heq]
      exact MeasurableSet.iUnion fun u ↦
        (measurable_discrete_iff.1 (measurable_freeCoverHom_val v) u).inter
          (measurable_discrete_iff.1
            ((continuous_codePredTagged n u).comp continuous_subtype_val).measurable true)

/-- **Theorem 22 of `[ShU]` (`main.tex:275`)**: $\Omega_{\omega,\emptyset}^- \le_B
\Omega_{\omega,\emptyset}$. -/
theorem borelReducible_omegaMinusSet_omegaSet :
    (classIsoSetoid omegaMinusSet).BorelReducible (classIsoSetoid omegaSet) := by
  refine Setoid.borelReducible_iff.2 ⟨omegaMinusToOmega, measurable_omegaMinusToOmega,
    fun x y ↦ ?_⟩
  rw [classIsoSetoid_rel_iff, classIsoSetoid_rel_iff]
  dsimp [omegaMinusToOmega, encodeOmega]
  rw [TaggedAbelianGroup.structureCodeIsoSetoid_encodeCode_iff,
    nonempty_iso_freeCoverTaggedGroup_iff,
    ← TaggedAbelianGroup.structureCodeIsoSetoid_encodeCode_iff (CodeCarrier.equivNat x)
      (CodeCarrier.equivNat y),
    CodeCarrier.encodeCode_decodeTagged, CodeCarrier.encodeCode_decodeTagged]

/-! ### 3. Lemma 17 of `[ShU]`: $\Omega_{\omega,\emptyset} \le_B \Omega_{\omega,\emptyset}^p$
(`main.tex:276`) -/

/-- Decoded `TaggedAbelianGroup (ℕ →₀ ℤ)` represented by a code $x \in \Omega_{\omega,\emptyset}$
(`omegaSet`). -/
noncomputable def decodeOmega (x : omegaSet) : TaggedAbelianGroup (ℕ →₀ ℤ) where
  subgroups n :=
    have hx := mem_omegaSet_iff.1 x.2
    { carrier := {v : ℕ →₀ ℤ | codePredTagged x.1 n (freeAbelianEquivNat v) = true}
      zero_mem' := by
        dsimp
        rw [← hx.2.1]
        exact (hx.1.2 n).1
      add_mem' := fun {u v} hu hv ↦ by
        dsimp at hu hv ⊢
        have h := (hx.1.2 n).2.1 (freeAbelianEquivNat u) (freeAbelianEquivNat v) hu hv
        rwa [hx.2.2, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
      neg_mem' := fun {u} hu ↦ by
        dsimp at hu ⊢
        refine (hx.1.2 n).2.2 (freeAbelianEquivNat u) (freeAbelianEquivNat (-u)) hu ?_
        rw [hx.2.2, hx.2.1, Equiv.symm_apply_apply, Equiv.symm_apply_apply, add_neg_cancel] }

@[simp]
theorem mem_decodeOmega_subgroups_iff (x : omegaSet) (n : ℕ) (v : ℕ →₀ ℤ) :
    v ∈ (decodeOmega x).subgroups n ↔
      codePredTagged x.1 n (freeAbelianEquivNat v) = true := Iff.rfl

theorem encodeCode_decodeOmega (x : omegaSet) :
    (decodeOmega x).encodeCode freeAbelianEquivNat = x.1 := by
  have hx := mem_omegaSet_iff.1 x.2
  ext n s a
  · cases s with
    | zero =>
      have ha : a = ![] := Subsingleton.elim _ _
      subst ha
      rw [TaggedAbelianGroup.encodeCode_funCode_zero]
      exact hx.2.1.symm
    | add =>
      have ha : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
      rw [ha, TaggedAbelianGroup.encodeCode_funCode_add]
      exact (hx.2.2 (a 0) (a 1)).symm
  · cases s with
    | pred k =>
      have ha : a = ![a 0] := by ext i; fin_cases i; rfl
      rw [ha]
      change ((decodeOmega x).encodeCode freeAbelianEquivNat).relCode 1 (taggedPredSym k) ![a 0] =
        x.1.relCode 1 (taggedPredSym k) ![a 0]
      rw [Bool.eq_iff_iff, TaggedAbelianGroup.encodeCode_relCode_pred_eq_true,
        mem_decodeOmega_subgroups_iff, Equiv.apply_symm_apply]
      rfl

private theorem codeNsmulTagged_of_mem_omegaSet {x : StructureCode taggedLanguage ℕ}
    (hx : x ∈ omegaSet) (k : ℕ) (a : ℕ) :
    codeNsmulTagged x k a = freeAbelianEquivNat (k • freeAbelianEquivNat.symm a) := by
  have hx' := mem_omegaSet_iff.1 hx
  induction k with
  | zero =>
    change codeZeroTagged x = freeAbelianEquivNat (0 • freeAbelianEquivNat.symm a)
    rw [zero_nsmul, hx'.2.1]
  | succ k ih =>
    change codeAddTagged x (codeNsmulTagged x k a) a =
      freeAbelianEquivNat ((k + 1) • freeAbelianEquivNat.symm a)
    rw [ih, hx'.2.2, Equiv.symm_apply_apply, succ_nsmul]

/-- Encoding of a pure-subgroup tagged abelian group on $\bigoplus_\omega \mathbb{Z}$ into
`omegaPureSet`. -/
noncomputable def encodeOmegaPure (T : TaggedAbelianGroup (ℕ →₀ ℤ))
    (hpure : ∀ n : ℕ, IsPureSubgroup (T.subgroups n)) : omegaPureSet :=
  ⟨(encodeOmega T).1,
    mem_omegaPureSet_iff.2 ⟨(encodeOmega T).2, fun n k a hk hns ↦ by
      rw [codeNsmulTagged_of_mem_omegaSet (encodeOmega T).2 k a] at hns
      change (T.encodeCode freeAbelianEquivNat).relCode 1 (taggedPredSym n)
        ![freeAbelianEquivNat (k • freeAbelianEquivNat.symm a)] = true at hns
      change (T.encodeCode freeAbelianEquivNat).relCode 1 (taggedPredSym n) ![a] = true
      rw [TaggedAbelianGroup.encodeCode_relCode_pred_eq_true, Matrix.cons_val_zero,
        Equiv.symm_apply_apply] at hns
      rw [TaggedAbelianGroup.encodeCode_relCode_pred_eq_true, Matrix.cons_val_zero]
      exact (isPureSubgroup_finsupp_int_iff _).1 (hpure n) k (freeAbelianEquivNat.symm a) hk hns⟩⟩

/-- Explicit Borel reduction from $\Omega_{\omega,\emptyset}$ (`omegaSet`) to
$\Omega_{\omega,\emptyset}^p$ (`omegaPureSet`). -/
noncomputable def omegaToOmegaPure (x : omegaSet) : omegaPureSet :=
  encodeOmegaPure (pureCoverTaggedGroup (decodeOmega x))
    (isPureSubgroup_pureCoverTaggedGroup (decodeOmega x))

private local instance instMeasurableSpaceFinsuppInt : MeasurableSpace (ℕ →₀ ℤ) := ⊤

private local instance instDiscreteMeasurableSpaceFinsuppInt :
    DiscreteMeasurableSpace (ℕ →₀ ℤ) := ⟨fun _ ↦ trivial⟩

private theorem measurable_pureGraphHom_decodeOmega (n : ℕ)
    (g : (ℕ × (ℕ →₀ ℤ)) →₀ ℤ) :
    Measurable fun x : omegaSet ↦ pureGraphHom (decodeOmega x) n g := by
  induction g using Finsupp.induction with
  | zero =>
    simp only [map_zero]
    exact measurable_const
  | single_add p k w _ _ ih =>
    simp only [map_add]
    have hsingle : Measurable fun x : omegaSet ↦
        pureGraphHom (decodeOmega x) n (Finsupp.single p k) := by
      rw [measurable_discrete_iff]
      intro u
      rcases p with ⟨m, v⟩
      by_cases hmn : m = n
      · subst hmn
        have heq : {x : omegaSet |
            pureGraphHom (decodeOmega x) m (Finsupp.single (m, v) k) = u} =
            ({x : omegaSet | codePredTagged x.1 m (freeAbelianEquivNat v) = true} ∩
              {x : omegaSet | k • v = u}) ∪
            ({x : omegaSet | codePredTagged x.1 m (freeAbelianEquivNat v) = true}ᶜ ∩
              {x : omegaSet | (0 : ℕ →₀ ℤ) = u}) := by
          ext x
          simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]
          by_cases hv : v ∈ (decodeOmega x).subgroups m
          · rw [pureGraphHom_single_of_mem (decodeOmega x) m hv k]
            have hv' : codePredTagged x.1 m (freeAbelianEquivNat v) = true := hv
            simp [hv']
          · have hnot : ¬((m, v).1 = m ∧ (m, v).2 ∈ (decodeOmega x).subgroups m) :=
              fun h ↦ hv h.2
            rw [pureGraphHom_single_of_not (decodeOmega x) m (m, v) hnot k]
            have hv' : ¬(codePredTagged x.1 m (freeAbelianEquivNat v) = true) := hv
            simp [hv']
        rw [heq]
        have hpred : MeasurableSet
            {x : omegaSet | codePredTagged x.1 m (freeAbelianEquivNat v) = true} :=
          measurable_discrete_iff.1
            ((continuous_codePredTagged m (freeAbelianEquivNat v)).comp
              continuous_subtype_val).measurable true
        exact (hpred.inter (MeasurableSet.const _)).union
          (hpred.compl.inter (MeasurableSet.const _))
      · have hnot (x : omegaSet) :
            ¬((m, v).1 = n ∧ (m, v).2 ∈ (decodeOmega x).subgroups n) :=
          fun h ↦ hmn h.1
        have heq : {x : omegaSet |
            pureGraphHom (decodeOmega x) n (Finsupp.single (m, v) k) = u} =
            {x : omegaSet | (0 : ℕ →₀ ℤ) = u} := by
          ext x
          simp [pureGraphHom_single_of_not (decodeOmega x) n (m, v) (hnot x) k]
        rw [heq]
        exact MeasurableSet.const _
    exact measurable_comp₂ (α := ℕ →₀ ℤ) (β := ℕ →₀ ℤ) (γ := ℕ →₀ ℤ)
      (F := fun _ a b ↦ a + b) (fun _ _ ↦ measurable_const) hsingle ih

theorem measurable_omegaToOmegaPure : Measurable omegaToOmegaPure := by
  refine Measurable.subtype_mk (StructureCode.measurable_iff.2 ⟨fun n f a ↦ ?_, fun n R a ↦ ?_⟩)
  · cases f with
    | zero =>
      change Measurable fun x : omegaSet ↦
        ((pureCoverTaggedGroup (decodeOmega x)).encodeCode
          freeAbelianEquivNat).funCode 0 taggedZeroSym a
      simp only [TaggedAbelianGroup.encodeCode_funCode_zero]
      exact measurable_const
    | add =>
      change Measurable fun x : omegaSet ↦
        ((pureCoverTaggedGroup (decodeOmega x)).encodeCode
          freeAbelianEquivNat).funCode 2 taggedAddSym a
      simp only [TaggedAbelianGroup.encodeCode_funCode_add]
      exact measurable_const
  · rcases R with ⟨m⟩
    change Measurable fun x : omegaSet ↦
      ((pureCoverTaggedGroup (decodeOmega x)).encodeCode
        freeAbelianEquivNat).relCode 1 (taggedPredSym m) a
    rw [measurable_bool_iff_true]
    simp only [TaggedAbelianGroup.encodeCode_relCode_pred_eq_true,
      mem_pureCoverTaggedGroup_subgroups_iff]
    let p := pureCarrierAddEquiv.symm (freeAbelianEquivNat.symm (a 0))
    rcases m with _ | _ | n
    · simp only [mem_pureCoverOnProd_zero_iff]
      exact MeasurableSet.const _
    · simp only [Nat.zero_add, mem_pureCoverOnProd_one_iff]
      exact MeasurableSet.const _
    · simp only [mem_pureCoverOnProd_add_two_iff]
      have heq : {x : omegaSet | p.1 = pureGraphHom (decodeOmega x) n p.2} =
          {x : omegaSet | pureGraphHom (decodeOmega x) n p.2 = p.1} := by
        ext x; exact eq_comm
      rw [heq]
      exact measurable_discrete_iff.1 (measurable_pureGraphHom_decodeOmega n p.2) p.1

/-- **Lemma 17 of `[ShU]` (`main.tex:276`)**: $\Omega_{\omega,\emptyset} \le_B
\Omega_{\omega,\emptyset}^p$. -/
theorem borelReducible_omegaSet_omegaPureSet :
    (classIsoSetoid omegaSet).BorelReducible (classIsoSetoid omegaPureSet) := by
  refine Setoid.borelReducible_iff.2 ⟨omegaToOmegaPure, measurable_omegaToOmegaPure,
    fun x y ↦ ?_⟩
  rw [classIsoSetoid_rel_iff, classIsoSetoid_rel_iff]
  dsimp [omegaToOmegaPure, encodeOmegaPure, encodeOmega]
  rw [TaggedAbelianGroup.structureCodeIsoSetoid_encodeCode_iff,
    nonempty_iso_pureCoverTaggedGroup_iff,
    ← TaggedAbelianGroup.structureCodeIsoSetoid_encodeCode_iff
      freeAbelianEquivNat freeAbelianEquivNat,
    encodeCode_decodeOmega, encodeCode_decodeOmega]

/-! ### 4. Lemma 19 of `[ShU]`: $\Omega_{\omega,\emptyset}^p \le_B \mathrm{TFAB}$
(`main.tex:277-278`) -/

/-- Decoded `TaggedAbelianGroup (ℕ →₀ ℤ)` of $x \in \Omega_{\omega,\emptyset}^p$
(`omegaPureSet`). -/
noncomputable def decodeOmegaPure (x : omegaPureSet) : TaggedAbelianGroup (ℕ →₀ ℤ) :=
  decodeOmega ⟨x.1, (mem_omegaPureSet_iff.1 x.2).1⟩

theorem isPureSubgroup_decodeOmegaPure (x : omegaPureSet) (n : ℕ) :
    IsPureSubgroup ((decodeOmegaPure x).subgroups n) := by
  rw [isPureSubgroup_finsupp_int_iff]
  intro k v hk hkv
  have hx := mem_omegaPureSet_iff.1 x.2
  dsimp [decodeOmegaPure] at hkv ⊢
  rw [mem_decodeOmega_subgroups_iff] at hkv ⊢
  have hns : freeAbelianEquivNat (k • v) =
      codeNsmulTagged x.1 k (freeAbelianEquivNat v) := by
    rw [codeNsmulTagged_of_mem_omegaSet hx.1, Equiv.symm_apply_apply]
  rw [hns] at hkv
  exact hx.2 n k (freeAbelianEquivNat v) hk hkv

/-- Canonical enumeration of the countable ambient space $\mathbb{N} \to_0 (\mathbb{N} \to_0
\mathbb{Q})$. -/
noncomputable def ambientTfabEquivNat : (ℕ →₀ (ℕ →₀ ℚ)) ≃ ℕ :=
  Classical.choice (nonempty_equiv_of_countable (α := ℕ →₀ (ℕ →₀ ℚ)) (β := ℕ))

/-- Indicator predicate on $\mathbb{N}$ of the subgroup $G(T) \le \mathbb{N} \to_0 (\mathbb{N}
\to_0 \mathbb{Q})$ under `ambientTfabEquivNat`. -/
def tfabNatPred (T : TaggedAbelianGroup (ℕ →₀ ℤ)) (m : ℕ) : Prop :=
  ambientTfabEquivNat.symm m ∈ tfabSubgroup T

private noncomputable instance instDecidablePredTfabNatPred
    (T : TaggedAbelianGroup (ℕ →₀ ℤ)) : DecidablePred (tfabNatPred T) :=
  Classical.decPred _

theorem infinite_tfabNatPred (T : TaggedAbelianGroup (ℕ →₀ ℤ)) :
    (Set.ofPred (tfabNatPred T)).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ ambientTfabEquivNat ((embedLatticeTfab T (Finsupp.single k 1)).1)) ?_ ?_
  · intro k₁ k₂ h
    have h1 : embedLatticeTfab T (Finsupp.single k₁ 1) =
        embedLatticeTfab T (Finsupp.single k₂ 1) :=
      Subtype.ext (ambientTfabEquivNat.injective h)
    have h2 := embedLatticeTfab_injective T h1
    by_contra hne
    have h3 : (Finsupp.single k₁ (1 : ℤ)) k₁ = (Finsupp.single k₂ (1 : ℤ)) k₁ :=
      DFunLike.congr_fun h2 k₁
    rw [Finsupp.single_eq_same, Finsupp.single_apply,
      ite_eq_right_iff.mpr fun h0 ↦ (hne h0.symm).elim] at h3
    exact one_ne_zero h3
  · intro k
    change ambientTfabEquivNat.symm
      (ambientTfabEquivNat ((embedLatticeTfab T (Finsupp.single k 1)).1)) ∈ tfabSubgroup T
    rw [Equiv.symm_apply_apply]
    exact (embedLatticeTfab T (Finsupp.single k 1)).2

/-- Canonical enumeration `tfabSubgroup T ≃ ℕ` via `Nat.count` and `Nat.nth`. -/
noncomputable def tfabSubgroupEquivNat (T : TaggedAbelianGroup (ℕ →₀ ℤ)) :
    tfabSubgroup T ≃ ℕ where
  toFun g := Nat.count (tfabNatPred T) (ambientTfabEquivNat g.1)
  invFun k := ⟨ambientTfabEquivNat.symm (Nat.nth (tfabNatPred T) k),
    Nat.nth_mem_of_infinite (infinite_tfabNatPred T) k⟩
  left_inv g := by
    apply Subtype.ext
    have hg : tfabNatPred T (ambientTfabEquivNat g.1) := by
      dsimp [tfabNatPred]
      rw [Equiv.symm_apply_apply]
      exact g.2
    dsimp
    rw [Nat.nth_count hg, Equiv.symm_apply_apply]
  right_inv k := by
    dsimp
    rw [Equiv.apply_symm_apply]
    exact Nat.count_nth_of_infinite (infinite_tfabNatPred T) k

/-- Classical encoding of an additive abelian group `A` along $e : A \simeq \mathbb{N}$ into
`StructureCode addGroupLanguage ℕ`. -/
@[expose]
noncomputable def encodeAddGroupCode {A : Type*} [AddCommGroup A] (e : A ≃ ℕ) :
    StructureCode addGroupLanguage ℕ where
  funCode
    | 0, .zero, _ => e 0
    | 2, .add, a => e (e.symm (a 0) + e.symm (a 1))
  relCode _ R := Empty.elim R

@[simp]
theorem encodeAddGroupCode_funCode_zero {A : Type*} [AddCommGroup A] (e : A ≃ ℕ)
    (a : Fin 0 → ℕ) :
    (encodeAddGroupCode e).funCode 0 addGroupZeroSym a = e 0 := rfl

@[simp]
theorem encodeAddGroupCode_funCode_add {A : Type*} [AddCommGroup A] (e : A ≃ ℕ)
    (a : Fin 2 → ℕ) :
    (encodeAddGroupCode e).funCode 2 addGroupAddSym a =
      e (e.symm (a 0) + e.symm (a 1)) := rfl

private theorem codeNsmulAddGroup_encodeAddGroupCode {A : Type*} [AddCommGroup A] (e : A ≃ ℕ)
    (k a : ℕ) :
    codeNsmulAddGroup (encodeAddGroupCode e) k a = e (k • e.symm a) := by
  induction k with
  | zero =>
    change e 0 = e (0 • e.symm a)
    rw [zero_nsmul]
  | succ k ih =>
    change e (e.symm (codeNsmulAddGroup (encodeAddGroupCode e) k a) + e.symm a) =
      e ((k + 1) • e.symm a)
    rw [ih, Equiv.symm_apply_apply, succ_nsmul]

theorem encodeAddGroupCode_mem_countableTFABSet {A : Type*} [AddCommGroup A] (e : A ≃ ℕ)
    (htf : ∀ (k : ℕ) (x : A), k ≠ 0 → k • x = 0 → x = 0) :
    encodeAddGroupCode e ∈ countableTFABSet := by
  rw [mem_countableTFABSet_iff]
  refine ⟨⟨fun a b c ↦ ?_, fun a b ↦ ?_, fun a ↦ ?_, fun a ↦ ⟨e (-e.symm a), ?_⟩⟩,
    fun k a hk hns ↦ ?_⟩
  · change e (e.symm (e (e.symm a + e.symm b)) + e.symm c) =
      e (e.symm a + e.symm (e (e.symm b + e.symm c)))
    simp [add_assoc]
  · change e (e.symm a + e.symm b) = e (e.symm b + e.symm a)
    simp [add_comm]
  · change e (e.symm (e 0) + e.symm a) = a
    simp
  · change e (e.symm a + e.symm (e (-e.symm a))) = e 0
    simp
  · rw [codeNsmulAddGroup_encodeAddGroupCode] at hns
    have h0 : k • e.symm a = 0 := e.injective hns
    have ha : e.symm a = 0 := htf k (e.symm a) hk h0
    rw [← e.apply_symm_apply a, ha]
    rfl

theorem structureCodeIsoSetoid_encodeAddGroupCode_iff {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] (e₁ : A ≃ ℕ) (e₂ : B ≃ ℕ) :
    structureCodeIsoSetoid addGroupLanguage ℕ
      (encodeAddGroupCode e₁) (encodeAddGroupCode e₂) ↔
      Nonempty (A ≃+ B) := by
  rw [structureCodeIsoSetoid_iff_exists_perm_smul_eq]
  constructor
  · rintro ⟨σ, hσ⟩
    let φ : A ≃ B := (e₁.trans σ).trans e₂.symm
    have hadd (x y : A) : φ (x + y) = φ x + φ y := by
      have h2 := congrArg
        (fun z : StructureCode addGroupLanguage ℕ ↦
          z.funCode 2 addGroupAddSym ![σ (e₁ x), σ (e₁ y)]) hσ
      have hcomp : (σ.symm ∘ ![σ (e₁ x), σ (e₁ y)] : Fin 2 → ℕ) = ![e₁ x, e₁ y] := by
        ext i; fin_cases i <;> simp
      rw [StructureCode.funCode_perm_smul, hcomp] at h2
      simp only [encodeAddGroupCode_funCode_add, Matrix.cons_val_zero, Matrix.cons_val_one,
        Equiv.symm_apply_apply] at h2
      simpa [φ] using congrArg e₂.symm h2
    exact ⟨{ φ with map_add' := hadd }⟩
  · rintro ⟨f⟩
    let σ : Equiv.Perm ℕ := (e₁.symm.trans f.toEquiv).trans e₂
    refine ⟨σ, ?_⟩
    ext n s a
    · cases s with
      | zero =>
        change σ ((encodeAddGroupCode e₁).funCode 0 addGroupZeroSym (σ.symm ∘ a)) =
          (encodeAddGroupCode e₂).funCode 0 addGroupZeroSym a
        simp [σ, f.map_zero]
      | add =>
        change σ ((encodeAddGroupCode e₁).funCode 2 addGroupAddSym (σ.symm ∘ a)) =
          (encodeAddGroupCode e₂).funCode 2 addGroupAddSym a
        have h0 : f (f.symm (e₂.symm (a 0))) = e₂.symm (a 0) :=
          f.apply_symm_apply (e₂.symm (a 0))
        have h1 : f (f.symm (e₂.symm (a 1))) = e₂.symm (a 1) :=
          f.apply_symm_apply (e₂.symm (a 1))
        simp [σ, f.map_add, h0, h1]
    · exact Empty.elim s

private theorem tfabSubgroup_torsionFree (T : TaggedAbelianGroup (ℕ →₀ ℤ))
    (k : ℕ) (g : tfabSubgroup T) (hk : k ≠ 0) (hkg : k • g = 0) : g = 0 := by
  apply Subtype.ext
  refine Finsupp.ext fun n ↦ Finsupp.ext fun i ↦ ?_
  have h1 : (k : ℚ) * g.1 n i = 0 := by
    have h2 := DFunLike.congr_fun (DFunLike.congr_fun (congrArg Subtype.val hkg) n) i
    simpa [nsmul_eq_mul] using h2
  exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 hk)

/-- Explicit Borel reduction from $\Omega_{\omega,\emptyset}^p$ (`omegaPureSet`) to
$\mathrm{TFAB}$ (`countableTFABSet`). -/
noncomputable def omegaPureToTFAB (x : omegaPureSet) : countableTFABSet :=
  ⟨encodeAddGroupCode (tfabSubgroupEquivNat (decodeOmegaPure x)),
    encodeAddGroupCode_mem_countableTFABSet
      (tfabSubgroupEquivNat (decodeOmegaPure x))
      (tfabSubgroup_torsionFree (decodeOmegaPure x))⟩

private theorem measurableSet_tfabNatPred (m : ℕ) :
    MeasurableSet {x : omegaPureSet | tfabNatPred (decodeOmegaPure x) m} := by
  let w := ambientTfabEquivNat.symm m
  have heq : {x : omegaPureSet | tfabNatPred (decodeOmegaPure x) m} =
      ⋃ (a₀ : ℕ →₀ ℚ) (a₁ : ℕ →₀ ℚ) (c : ℕ →₀ ℚ)
        (b : ℕ →₀ (ℕ →₀ ℚ)) (d : ℕ →₀ (ℕ →₀ ℚ)),
        ({x : omegaPureSet |
          a₀ ∈ zInvPSubgroup primeP0 ⊤ ∧
          a₁ ∈ zInvPSubgroup primeP1 ⊤ ∧
          c ∈ zInvPSubgroup primeP2 ⊤ ∧
          w 0 = a₀ + c + finsuppTotalSum d ∧
          w 1 = a₁ + c ∧
          ∀ n : ℕ, w (n + 2) = b n + d n} ∩
        (⋂ n : ℕ, ⋃ (k : ℕ) (u : ℕ →₀ ℤ),
          ({x : omegaPureSet |
            codePredTagged x.1 n (freeAbelianEquivNat u) = true} ∩
            {x : omegaPureSet | (primeQ n ^ k : ℕ) • b n = intToRatFinsupp u})) ∩
        (⋂ n : ℕ, ⋃ (k : ℕ) (u : ℕ →₀ ℤ),
          ({x : omegaPureSet |
            codePredTagged x.1 n (freeAbelianEquivNat u) = true} ∩
            {x : omegaPureSet | (primeR n ^ k : ℕ) • d n = intToRatFinsupp u}))) := by
    ext x
    simp only [tfabNatPred, mem_tfabSubgroup_iff, mem_ofPred_eq, mem_iUnion, mem_inter_iff,
      mem_iInter, mem_zInvPSubgroup_iff, decodeOmegaPure, mem_decodeOmega_subgroups_iff]
    constructor
    · rintro ⟨a₀, a₁, c, b, d, ha₀, ha₁, hc, hb, hd, hw0, hw1, hwn⟩
      exact ⟨a₀, a₁, c, b, d, ⟨⟨ha₀, ha₁, hc, hw0, hw1, hwn⟩, hb⟩, hd⟩
    · rintro ⟨a₀, a₁, c, b, d, ⟨⟨ha₀, ha₁, hc, hw0, hw1, hwn⟩, hb⟩, hd⟩
      exact ⟨a₀, a₁, c, b, d, ha₀, ha₁, hc, hb, hd, hw0, hw1, hwn⟩
  rw [heq]
  refine MeasurableSet.iUnion fun a₀ ↦ MeasurableSet.iUnion fun a₁ ↦
    MeasurableSet.iUnion fun c ↦ MeasurableSet.iUnion fun b ↦
    MeasurableSet.iUnion fun d ↦ ?_
  refine ((MeasurableSet.const _).inter ?_).inter ?_
  · refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦
      MeasurableSet.iUnion fun u ↦ ?_
    exact (measurable_discrete_iff.1
      ((continuous_codePredTagged n (freeAbelianEquivNat u)).comp
        continuous_subtype_val).measurable true).inter (MeasurableSet.const _)
  · refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦
      MeasurableSet.iUnion fun u ↦ ?_
    exact (measurable_discrete_iff.1
      ((continuous_codePredTagged n (freeAbelianEquivNat u)).comp
        continuous_subtype_val).measurable true).inter (MeasurableSet.const _)

private theorem measurable_count_tfabNatPred (m : ℕ) :
    Measurable fun x : omegaPureSet ↦ Nat.count (tfabNatPred (decodeOmegaPure x)) m := by
  induction m with
  | zero =>
    simp only [Nat.count_zero]
    exact measurable_const
  | succ m ih =>
    rw [measurable_discrete_iff]
    intro k
    have heq : {x : omegaPureSet |
        Nat.count (tfabNatPred (decodeOmegaPure x)) (m + 1) = k} =
        (({x : omegaPureSet | tfabNatPred (decodeOmegaPure x) m} ∩
          ⋃ j : ℕ, ({x : omegaPureSet |
            Nat.count (tfabNatPred (decodeOmegaPure x)) m = j} ∩
            {x : omegaPureSet | j + 1 = k})) ∪
        ({x : omegaPureSet | tfabNatPred (decodeOmegaPure x) m}ᶜ ∩
          {x : omegaPureSet |
            Nat.count (tfabNatPred (decodeOmegaPure x)) m = k})) := by
      ext x
      simp only [Nat.count_succ, mem_ofPred_eq, mem_union, mem_inter_iff, mem_iUnion,
        mem_compl_iff]
      by_cases hp : tfabNatPred (decodeOmegaPure x) m
      · simp [hp]
      · simp [hp]
    rw [heq]
    exact ((measurableSet_tfabNatPred m).inter
      (MeasurableSet.iUnion fun j ↦
        (measurable_discrete_iff.1 ih j).inter (MeasurableSet.const _))).union
      ((measurableSet_tfabNatPred m).compl.inter (measurable_discrete_iff.1 ih k))

private theorem measurable_nth_tfabNatPred (k : ℕ) :
    Measurable fun x : omegaPureSet ↦ Nat.nth (tfabNatPred (decodeOmegaPure x)) k := by
  rw [measurable_discrete_iff]
  intro m
  have heq : {x : omegaPureSet | Nat.nth (tfabNatPred (decodeOmegaPure x)) k = m} =
      {x : omegaPureSet | tfabNatPred (decodeOmegaPure x) m} ∩
        {x : omegaPureSet | Nat.count (tfabNatPred (decodeOmegaPure x)) m = k} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff]
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact ⟨Nat.nth_mem_of_infinite (infinite_tfabNatPred (decodeOmegaPure x)) k,
        Nat.count_nth_of_infinite (infinite_tfabNatPred (decodeOmegaPure x)) k⟩
    · rintro ⟨hpm, rfl⟩
      exact Nat.nth_count hpm
  rw [heq]
  exact (measurableSet_tfabNatPred m).inter
    (measurable_discrete_iff.1 (measurable_count_tfabNatPred m) k)

theorem measurable_omegaPureToTFAB : Measurable omegaPureToTFAB := by
  refine Measurable.subtype_mk (StructureCode.measurable_iff.2 ⟨fun n f a ↦ ?_, fun _ R ↦ ?_⟩)
  · cases f with
    | zero =>
      change Measurable fun x : omegaPureSet ↦
        Nat.count (tfabNatPred (decodeOmegaPure x)) (ambientTfabEquivNat 0)
      exact measurable_count_tfabNatPred (ambientTfabEquivNat 0)
    | add =>
      change Measurable fun x : omegaPureSet ↦
        Nat.count (tfabNatPred (decodeOmegaPure x))
          (ambientTfabEquivNat
            (ambientTfabEquivNat.symm (Nat.nth (tfabNatPred (decodeOmegaPure x)) (a 0)) +
              ambientTfabEquivNat.symm (Nat.nth (tfabNatPred (decodeOmegaPure x)) (a 1))))
      have hsum : Measurable fun x : omegaPureSet ↦
          ambientTfabEquivNat
            (ambientTfabEquivNat.symm (Nat.nth (tfabNatPred (decodeOmegaPure x)) (a 0)) +
              ambientTfabEquivNat.symm (Nat.nth (tfabNatPred (decodeOmegaPure x)) (a 1))) :=
        measurable_comp₂ (α := ℕ) (β := ℕ) (γ := ℕ)
          (F := fun _ m₀ m₁ ↦
            ambientTfabEquivNat (ambientTfabEquivNat.symm m₀ + ambientTfabEquivNat.symm m₁))
          (fun _ _ ↦ measurable_const)
          (measurable_nth_tfabNatPred (a 0)) (measurable_nth_tfabNatPred (a 1))
      rw [measurable_discrete_iff]
      intro k
      have heq : {x : omegaPureSet |
          Nat.count (tfabNatPred (decodeOmegaPure x))
            (ambientTfabEquivNat
              (ambientTfabEquivNat.symm (Nat.nth (tfabNatPred (decodeOmegaPure x)) (a 0)) +
                ambientTfabEquivNat.symm (Nat.nth (tfabNatPred (decodeOmegaPure x)) (a 1)))) = k} =
          ⋃ m : ℕ, ({x : omegaPureSet |
            ambientTfabEquivNat
              (ambientTfabEquivNat.symm (Nat.nth (tfabNatPred (decodeOmegaPure x)) (a 0)) +
                ambientTfabEquivNat.symm (Nat.nth (tfabNatPred (decodeOmegaPure x)) (a 1))) = m} ∩
            {x : omegaPureSet |
              Nat.count (tfabNatPred (decodeOmegaPure x)) m = k}) := by
        ext x; simp
      rw [heq]
      exact MeasurableSet.iUnion fun m ↦
        (measurable_discrete_iff.1 hsum m).inter
          (measurable_discrete_iff.1 (measurable_count_tfabNatPred m) k)
  · exact Empty.elim R

/-- **Lemma 19 of `[ShU]` (`main.tex:277-278`)**: $\Omega_{\omega,\emptyset}^p \le_B
\mathrm{TFAB}$. -/
theorem borelReducible_omegaPureSet_countableTFABSet :
    (classIsoSetoid omegaPureSet).BorelReducible (classIsoSetoid countableTFABSet) := by
  refine Setoid.borelReducible_iff.2 ⟨omegaPureToTFAB, measurable_omegaPureToTFAB,
    fun x y ↦ ?_⟩
  rw [classIsoSetoid_rel_iff, classIsoSetoid_rel_iff]
  dsimp [omegaPureToTFAB]
  rw [structureCodeIsoSetoid_encodeAddGroupCode_iff,
    nonempty_addEquiv_tfabSubgroup_iff
      (isPureSubgroup_decodeOmegaPure x) (isPureSubgroup_decodeOmegaPure y),
    ← TaggedAbelianGroup.structureCodeIsoSetoid_encodeCode_iff
      freeAbelianEquivNat freeAbelianEquivNat]
  dsimp [decodeOmegaPure]
  rw [encodeCode_decodeOmega, encodeCode_decodeOmega]

/-! ### 5. Composed Shelah–Ulrich Borel Reduction and Theorem 2.1 (`main.tex:257-280`) -/

/-- **Section 2 Summary (`main.tex:253-280`)**: The class $\Omega_{\omega,\emptyset}^-$
(`countableTaggedAbelianGroupSet`) of countable tagged abelian groups is Borel reducible to
$\mathrm{TFAB}$ (`countableTFABSet`). -/
theorem borelReducible_countableTaggedAbelianGroupSet_countableTFABSet :
    (classIsoSetoid countableTaggedAbelianGroupSet).BorelReducible
      (classIsoSetoid countableTFABSet) :=
  (borelReducible_omegaMinusSet_omegaSet.trans
    borelReducible_omegaSet_omegaPureSet).trans
    borelReducible_omegaPureSet_countableTFABSet

/-- The isomorphism relation on $\Omega_{\omega,\emptyset}$ (`omegaSet`) is Borel bireducible with
countable tagged abelian groups (`countableTaggedAbelianGroupSet`). -/
theorem borelBireducible_omegaMinusSet_omegaSet :
    (classIsoSetoid countableTaggedAbelianGroupSet).BorelBireducible
      (classIsoSetoid omegaSet) :=
  Setoid.borelBireducible_iff.2
    ⟨borelReducible_omegaMinusSet_omegaSet,
      Setoid.borelReducible_iff.2
        ⟨fun x : omegaSet ↦ ⟨x.1, mem_countableTaggedAbelianGroupSet_iff.2
          (mem_omegaSet_iff.1 x.2).1⟩,
          Continuous.measurable (Continuous.subtype_mk continuous_subtype_val _),
          fun _ _ ↦ by rw [classIsoSetoid_rel_iff, classIsoSetoid_rel_iff]⟩⟩

/-- The isomorphism relation on $\Omega_{\omega,\emptyset}^p$ (`omegaPureSet`) is Borel bireducible
with $\Omega_{\omega,\emptyset}$ (`omegaSet`). -/
theorem borelBireducible_omegaSet_omegaPureSet :
    (classIsoSetoid omegaSet).BorelBireducible (classIsoSetoid omegaPureSet) :=
  Setoid.borelBireducible_iff.2
    ⟨borelReducible_omegaSet_omegaPureSet,
      Setoid.borelReducible_iff.2
        ⟨fun x : omegaPureSet ↦ ⟨x.1, (mem_omegaPureSet_iff.1 x.2).1⟩,
          Continuous.measurable (Continuous.subtype_mk continuous_subtype_val _),
          fun _ _ ↦ by rw [classIsoSetoid_rel_iff, classIsoSetoid_rel_iff]⟩⟩

/-- The isomorphism relation on $\Omega_{\omega,\emptyset}$ (`omegaSet`) is Borel complete. -/
theorem isBorelComplete_classIsoSetoid_omegaSet :
    PaperLib.Setoid.IsBorelComplete (classIsoSetoid omegaSet) :=
  isBorelCompleteClass_countableTaggedAbelianGroupSet.isBorelComplete.of_borelBireducible
    borelBireducible_omegaMinusSet_omegaSet

/-- The isomorphism relation on $\Omega_{\omega,\emptyset}^p$ (`omegaPureSet`) is Borel complete. -/
theorem isBorelComplete_classIsoSetoid_omegaPureSet :
    PaperLib.Setoid.IsBorelComplete (classIsoSetoid omegaPureSet) :=
  isBorelComplete_classIsoSetoid_omegaSet.of_borelBireducible
    borelBireducible_omegaSet_omegaPureSet

/-- **Main Theorem (`main.tex:250-251, 257-259`)**: The class $\mathrm{TFAB}$ (`countableTFABSet`)
of countable torsion-free abelian groups is Borel complete. -/
theorem isBorelCompleteClass_countableTFABSet :
    IsBorelCompleteClass countableTFABSet :=
  isBorelCompleteClass_countableTaggedAbelianGroupSet.of_borelReducible
    measurableSet_countableTFABSet isIsoInvariantSet_countableTFABSet
    borelReducible_countableTaggedAbelianGroupSet_countableTFABSet

/-- The class `countableAbelianGroupSet` of countable abelian groups is Borel complete. -/
theorem isBorelCompleteClass_countableAbelianGroupSet :
    IsBorelCompleteClass countableAbelianGroupSet :=
  (isBorelCompleteClass_countableAbelianGroupSet_of_countableTFABSet
    isBorelCompleteClass_countableTFABSet).1

/-- **Theorem 2.1 [Shelah–Ulrich] (`main.tex:257-259`)**: The classes of countable Tagged Abelian
Groups (`countableTaggedAbelianGroupSet`), Abelian Groups (`countableAbelianGroupSet`), and
Torsion-Free Abelian Groups (`countableTFABSet`) are Borel complete and have mutually Borel
bireducible isomorphism relations. -/
theorem theorem_2_1_shelah_ulrich :
    IsBorelCompleteClass countableTFABSet ∧
      IsBorelCompleteClass countableAbelianGroupSet ∧
      IsBorelCompleteClass countableTaggedAbelianGroupSet ∧
      (classIsoSetoid countableTaggedAbelianGroupSet).BorelBireducible
        (classIsoSetoid countableTFABSet) ∧
      (classIsoSetoid countableTaggedAbelianGroupSet).BorelBireducible
        (classIsoSetoid countableAbelianGroupSet) ∧
      (classIsoSetoid countableTFABSet).BorelBireducible
        (classIsoSetoid countableAbelianGroupSet) :=
  ⟨isBorelCompleteClass_countableTFABSet,
    isBorelCompleteClass_countableAbelianGroupSet,
    isBorelCompleteClass_countableTaggedAbelianGroupSet,
    isBorelCompleteClass_countableTaggedAbelianGroupSet.borelBireducible
      isBorelCompleteClass_countableTFABSet,
    isBorelCompleteClass_countableTaggedAbelianGroupSet.borelBireducible
      isBorelCompleteClass_countableAbelianGroupSet,
    isBorelCompleteClass_countableTFABSet.borelBireducible
      isBorelCompleteClass_countableAbelianGroupSet⟩

end Papers.arxiv_2202_07452
