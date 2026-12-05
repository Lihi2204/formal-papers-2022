module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "An Epistemic Interpretation of Tensor Disjunction",
arXiv:2203.13970 (v1), https://arxiv.org/abs/2203.13970. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2203_13970.S5PiSmallModel
public import Papers.arxiv_2203_13970.ProofReduction

/-!
# Fine (1970) Atomic Boolean Henkin Model Construction for $\mathsf{S5\Pi^+}$

Atomic Boolean domains, $C_0$-witnessed maximal consistent sets, capture-avoiding alpha-renaming,
and Fine's (1970) countable Henkin canonical model construction for unprovable
$\mathbf{EL\Pi}$-formulas in $\mathsf{S5\Pi^+}$ (Section 4.3, `prop.s5+` in `arXiv:2203.13970v1`),
under standard Lean axioms.

## Main declarations

- Atomic Boolean domains: `IsAtomicBoolDomain`, `IsAtomicBoolDomain.univ_mem`,
  `IsAtomicBoolDomain.inter_mem`, `IsAtomicBoolDomain.sdiff_mem`, `IsAtomicBoolDomain.finset_mem`,
  `IsAtomicBoolDomain.finset_biUnion_mem`, `IsAtomicBoolDomain.biInter_finset_mem`.
- Witnessed MCSs & alpha-renaming: `IsC0Witnessed`, `NoBoundIn`, `isFreeFor_var_of_noBoundIn`,
  `alphaRename`, `alphaRename_isELPi`, `noBoundIn_alphaRename`, `alphaRename_formulaSize`,
  `s5Pi_biimp_alphaRename`, `satisfiesD_alphaRename_iff`.
- Henkin model, truth lemma & countermodel existence: `HenkinWorld`, `henkinModel`, `henkinDomain`,
  `mem_henkinDomain_of_isELPi`, `isAtomicBoolDomain_henkinDomain`, `henkinTruthLemma`,
  `truthSetD_mem_henkinDomain`, `exists_generalCountermodel`.
-/

@[expose] public section

namespace Papers.arxiv_2203_13970

universe u w

/-! ### Atomic Boolean General-Model Domains -/

section AtomicBoolDomain

/-- An atomic Boolean domain `D : Set (Set W)` is a field of subsets of `W` containing every
singleton `{x}`. -/
structure IsAtomicBoolDomain {W : Type w} (D : Set (Set W)) : Prop where
  /-- The empty set belongs to `D`. -/
  empty_mem : (∅ : Set W) ∈ D
  /-- `D` is closed under complementation. -/
  compl_mem : ∀ U ∈ D, Uᶜ ∈ D
  /-- `D` is closed under binary unions. -/
  union_mem : ∀ U ∈ D, ∀ V ∈ D, U ∪ V ∈ D
  /-- Every singleton subset `{x}` belongs to `D`. -/
  singleton_mem : ∀ x : W, ({x} : Set W) ∈ D

namespace IsAtomicBoolDomain
variable {W : Type w} {D : Set (Set W)}

lemma univ_mem (hD : IsAtomicBoolDomain D) : (Set.univ : Set W) ∈ D :=
  Set.compl_empty ▸ hD.compl_mem ∅ hD.empty_mem

lemma inter_mem (hD : IsAtomicBoolDomain D) {U V : Set W} (hU : U ∈ D) (hV : V ∈ D) :
    U ∩ V ∈ D := by
  have h : (Uᶜ ∪ Vᶜ)ᶜ ∈ D := hD.compl_mem _ (hD.union_mem _ (hD.compl_mem U hU) _
    (hD.compl_mem V hV))
  rwa [Set.compl_union, compl_compl, compl_compl] at h

lemma sdiff_mem (hD : IsAtomicBoolDomain D) {U V : Set W} (hU : U ∈ D) (hV : V ∈ D) :
    U \ V ∈ D :=
  Set.sdiff_eq U V ▸ hD.inter_mem hU (hD.compl_mem V hV)

lemma finset_mem (hD : IsAtomicBoolDomain D) (s : Finset W) : (s : Set W) ∈ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hD.empty_mem
  | @insert a s _ ih =>
    rw [Finset.coe_insert, Set.insert_eq]
    exact hD.union_mem _ (hD.singleton_mem a) _ ih

lemma finset_biUnion_mem {ι : Type*} (hD : IsAtomicBoolDomain D) (s : Finset ι)
    {f : ι → Set W} (hf : ∀ i ∈ s, f i ∈ D) : (⋃ i ∈ s, f i) ∈ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hD.empty_mem
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact hD.union_mem _ (hf a (Finset.mem_insert_self a s)) _
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma biInter_finset_mem {ι : Type*} (hD : IsAtomicBoolDomain D) (s : Finset ι)
    {f : ι → Set W} (hf : ∀ i ∈ s, f i ∈ D) : (⋂ i ∈ s, f i) ∈ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hD.univ_mem
  | @insert a s _ ih =>
    have heq : (⋂ i ∈ insert a s, f i) = f a ∩ ⋂ i ∈ s, f i := by ext x; simp
    exact heq ▸ hD.inter_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end IsAtomicBoolDomain
end AtomicBoolDomain

/-! ### Local $\mathbf{EL\Pi}$ and $\mathsf{S5\Pi^+}$ Combinator Helpers -/

section LocalELPiHelpers
open PALKhPiFormula
variable {A : Type u}

private lemma isELPi_var' (p : A) : (var p).IsELPi ↔ True := by simp [isELPi_def]
private lemma isELPi_bot' : (bot : PALKhPiFormula A).IsELPi ↔ True := by simp [isELPi_def]
private lemma isELPi_and' (φ ψ : PALKhPiFormula A) :
    (φ.and ψ).IsELPi ↔ φ.IsELPi ∧ ψ.IsELPi := by
  simp only [isELPi_def, isKhFree_and, isAnnounceFree_and]; tauto
private lemma isELPi_or' (φ ψ : PALKhPiFormula A) :
    (φ.or ψ).IsELPi ↔ φ.IsELPi ∧ ψ.IsELPi := by
  simp only [isELPi_def, isKhFree_or, isAnnounceFree_or]; tauto
private lemma isELPi_tensor' (φ ψ : PALKhPiFormula A) :
    (φ.tensor ψ).IsELPi ↔ φ.IsELPi ∧ ψ.IsELPi := by
  simp only [isELPi_def, isKhFree_tensor, isAnnounceFree_tensor]; tauto
private lemma isELPi_imp' (φ ψ : PALKhPiFormula A) :
    (φ.imp ψ).IsELPi ↔ φ.IsELPi ∧ ψ.IsELPi := by
  simp only [isELPi_def, isKhFree_imp, isAnnounceFree_imp]; tauto
private lemma isELPi_k' (φ : PALKhPiFormula A) : (k φ).IsELPi ↔ φ.IsELPi := by
  simp [isELPi_def]
private lemma isELPi_all' (p : A) (φ : PALKhPiFormula A) : (all p φ).IsELPi ↔ φ.IsELPi := by
  simp [isELPi_def]
private lemma isELPi_neg' (φ : PALKhPiFormula A) : φ.neg.IsELPi ↔ φ.IsELPi := by
  rw [neg_def, isELPi_imp', isELPi_bot', and_true]
private lemma isELPi_top' : (top : PALKhPiFormula A).IsELPi ↔ True := by
  rw [top_def, isELPi_imp', isELPi_bot', true_and]
private lemma isELPi_biimp' (φ ψ : PALKhPiFormula A) :
    (φ.biimp ψ).IsELPi ↔ φ.IsELPi ∧ ψ.IsELPi := by
  rw [biimp_def, isELPi_and', isELPi_imp', isELPi_imp']; tauto
private lemma isELPi_hatK' (φ : PALKhPiFormula A) : φ.hatK.IsELPi ↔ φ.IsELPi := by
  rw [hatK_def, isELPi_neg', isELPi_k', isELPi_neg']
private lemma isELPi_ex' (p : A) (φ : PALKhPiFormula A) : (ex p φ).IsELPi ↔ φ.IsELPi := by
  rw [ex_def, isELPi_neg', isELPi_all', isELPi_neg']

attribute [local simp] isELPi_var' isELPi_bot' isELPi_and' isELPi_or' isELPi_tensor' isELPi_imp'
  isELPi_k' isELPi_all' isELPi_neg' isELPi_top' isELPi_biimp' isELPi_hatK' isELPi_ex'

private lemma s5Pi_taut_imp' (φ ψ : PALKhPiFormula A) (hφ : φ.IsELPi) (hψ : ψ.IsELPi)
    (ht : ∀ b, φ.evalProp b = true → ψ.evalProp b = true) : S5PiProvable A (φ.imp ψ) :=
  .taut (by simp [hφ, hψ]) fun b ↦ by
    cases h : φ.evalProp b <;> simp [evalProp_imp, h, fun h' ↦ ht b h']

private lemma s5Pi_taut_imp₂' (φ₁ φ₂ ψ : PALKhPiFormula A) (h₁ : φ₁.IsELPi) (h₂ : φ₂.IsELPi)
    (hψ : ψ.IsELPi) (ht : ∀ b, φ₁.evalProp b = true → φ₂.evalProp b = true → ψ.evalProp b = true) :
    S5PiProvable A (φ₁.imp (φ₂.imp ψ)) :=
  s5Pi_taut_imp' φ₁ (φ₂.imp ψ) h₁ (by simp [h₂, hψ]) fun b h1 ↦ by
    cases h2 : φ₂.evalProp b <;> simp [evalProp_imp, h2, fun h' ↦ ht b h1 h']

private lemma s5Pi_mp_taut' (ψ : PALKhPiFormula A) {φ : PALKhPiFormula A}
    (h : S5PiProvable A φ) (hψ : ψ.IsELPi)
    (ht : ∀ b, φ.evalProp b = true → ψ.evalProp b = true) : S5PiProvable A ψ :=
  .mp h (s5Pi_taut_imp' φ ψ h.isELPi hψ ht)

private lemma s5Pi_mp₂_taut' (ψ : PALKhPiFormula A) {φ₁ φ₂ : PALKhPiFormula A}
    (h₁ : S5PiProvable A φ₁) (h₂ : S5PiProvable A φ₂) (hψ : ψ.IsELPi)
    (ht : ∀ b, φ₁.evalProp b = true → φ₂.evalProp b = true → ψ.evalProp b = true) :
    S5PiProvable A ψ :=
  .mp h₂ (.mp h₁ (s5Pi_taut_imp₂' φ₁ φ₂ ψ h₁.isELPi h₂.isELPi hψ ht))

private lemma s5Pi_biimp_not_not (φ : PALKhPiFormula A) (hφ : φ.IsELPi) :
    S5PiProvable A (φ.biimp φ.neg.neg) :=
  .taut (by simp [hφ]) fun b ↦ by
    simp only [biimp_def, neg_def, evalProp_and, evalProp_imp, evalProp_bot]
    cases φ.evalProp b <;> rfl

private lemma s5Pi_biimp_taut' {φ ψ : PALKhPiFormula A} (hφ : φ.IsELPi) (hψ : ψ.IsELPi)
    (ht : ∀ b, φ.evalProp b = true ↔ ψ.evalProp b = true) :
    S5PiProvable A (φ.biimp ψ) :=
  .taut (by simp [hφ, hψ]) fun b ↦ by
    simp only [biimp_def, evalProp_and, evalProp_imp, Bool.and_eq_true]
    by_cases h : φ.evalProp b = true
    · simp [h, (ht b).mp h]
    · have h' : ψ.evalProp b ≠ true := fun h2 ↦ h ((ht b).mpr h2)
      simp [Bool.eq_false_iff.mpr h, Bool.eq_false_iff.mpr h']

end LocalELPiHelpers

/-! ### $C_0$-Witnessed Sets and Capture-Avoiding Alpha-Renaming -/

section C0AndAlphaRename
open PALKhPiFormula
variable {A : Type u}

attribute [local simp] isELPi_var' isELPi_bot' isELPi_and' isELPi_or' isELPi_tensor' isELPi_imp'
  isELPi_k' isELPi_all' isELPi_neg' isELPi_top' isELPi_biimp' isELPi_hatK' isELPi_ex'

/-- A formula set `w` is $C_0$-witnessed if every existential $\mathbf{EL\Pi}$-formula
`∃ p ψ` has a capture-avoiding atomic witness `(∃ p ψ → ψ[a/p]) ∈ w`. -/
def IsC0Witnessed (w : Set (PALKhPiFormula A)) : Prop :=
  ∀ (p : A) (ψ : PALKhPiFormula A), ψ.IsELPi →
    ∃ a : A, (var a).IsFreeFor p ψ ∧ ((ex p ψ).imp (ψ.substVar p (.var a))) ∈ w

/-- Predicate holding when no propositional quantifier in `φ` binds an atom from `L`. -/
def NoBoundIn (L : List A) : PALKhPiFormula A → Prop
  | .var _ | .bot | .kh _ => True
  | .and φ ψ | .or φ ψ | .tensor φ ψ | .imp φ ψ | .announce φ ψ =>
      NoBoundIn L φ ∧ NoBoundIn L ψ
  | .k φ => NoBoundIn L φ
  | .all r φ => r ∉ L ∧ NoBoundIn L φ

@[simp, grind =] lemma noBoundIn_var (L : List A) (p : A) : NoBoundIn L (var p) ↔ True := Iff.rfl
@[simp, grind =] lemma noBoundIn_bot (L : List A) : NoBoundIn L (bot : PALKhPiFormula A) ↔ True :=
  Iff.rfl
@[simp, grind =] lemma noBoundIn_kh (L : List A) (α : PLTensorFormula A) :
    NoBoundIn L (kh α) ↔ True := Iff.rfl
@[simp, grind =] lemma noBoundIn_and (L : List A) (φ ψ : PALKhPiFormula A) :
    NoBoundIn L (φ.and ψ) ↔ NoBoundIn L φ ∧ NoBoundIn L ψ := Iff.rfl
@[simp, grind =] lemma noBoundIn_or (L : List A) (φ ψ : PALKhPiFormula A) :
    NoBoundIn L (φ.or ψ) ↔ NoBoundIn L φ ∧ NoBoundIn L ψ := Iff.rfl
@[simp, grind =] lemma noBoundIn_tensor (L : List A) (φ ψ : PALKhPiFormula A) :
    NoBoundIn L (φ.tensor ψ) ↔ NoBoundIn L φ ∧ NoBoundIn L ψ := Iff.rfl
@[simp, grind =] lemma noBoundIn_imp (L : List A) (φ ψ : PALKhPiFormula A) :
    NoBoundIn L (φ.imp ψ) ↔ NoBoundIn L φ ∧ NoBoundIn L ψ := Iff.rfl
@[simp, grind =] lemma noBoundIn_announce (L : List A) (φ ψ : PALKhPiFormula A) :
    NoBoundIn L (announce φ ψ) ↔ NoBoundIn L φ ∧ NoBoundIn L ψ := Iff.rfl
@[simp, grind =] lemma noBoundIn_k (L : List A) (φ : PALKhPiFormula A) :
    NoBoundIn L (k φ) ↔ NoBoundIn L φ := Iff.rfl
@[simp, grind =] lemma noBoundIn_all (L : List A) (r : A) (φ : PALKhPiFormula A) :
    NoBoundIn L (all r φ) ↔ r ∉ L ∧ NoBoundIn L φ := Iff.rfl

lemma isFreeFor_var_of_noBoundIn {L : List A} {p q : A} {ψ : PALKhPiFormula A}
    (hq : q ∈ L) (hnb : NoBoundIn L ψ) : (var q).IsFreeFor p ψ := by
  induction ψ with
  | var _ | bot | kh _ => trivial
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
  | announce _ _ ih₁ ih₂ => exact ⟨ih₁ hnb.1, ih₂ hnb.2⟩
  | k _ ih => exact ih hnb
  | all r _ ih =>
    exact Or.inr ⟨fun _ hfree ↦ hnb.1 ((isFreeIn_var q r).mp hfree ▸ hq), ih hnb.2⟩

private lemma noBoundIn_substVar_var {L : List A} {p q : A} {φ : PALKhPiFormula A}
    (h : NoBoundIn L φ) : NoBoundIn L (φ.substVar p (.var q)) := by
  induction φ with
  | var r => by_cases hr : r = p <;> simp [hr]
  | bot => trivial
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
  | announce _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | k _ ih => exact ih h
  | kh α => dsimp only [substVar]; cases (var q : PALKhPiFormula A).toPL? <;> trivial
  | all r _ ih =>
    by_cases hr : r = p
    · subst hr; simpa using h
    · simpa [hr] using ⟨h.1, ih h.2⟩

/-- Capture-avoiding alpha-renaming replacing all bound quantifiers in `φ` with fresh atoms
disjoint from `L`. -/
noncomputable def alphaRename [Infinite A] (L : List A) : PALKhPiFormula A → PALKhPiFormula A
  | .var p => .var p
  | .bot => .bot
  | .and φ ψ => (alphaRename L φ).and (alphaRename L ψ)
  | .or φ ψ => (alphaRename L φ).or (alphaRename L ψ)
  | .tensor φ ψ => (alphaRename L φ).tensor (alphaRename L ψ)
  | .imp φ ψ => (alphaRename L φ).imp (alphaRename L ψ)
  | .k φ => .k (alphaRename L φ)
  | .kh α => .kh α
  | .all r φ =>
    let φ' := alphaRename L φ
    let r' := freshVar (L ++ φ'.allVarList)
    .all r' (φ'.substVar r (.var r'))
  | .announce φ ψ => .announce (alphaRename L φ) (alphaRename L ψ)

lemma alphaRename_isELPi [Infinite A] (L : List A) {ψ : PALKhPiFormula A} (hψ : ψ.IsELPi) :
    (alphaRename L ψ).IsELPi := by
  induction ψ with
  | var _ | bot => exact hψ
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [isELPi_and', isELPi_or', isELPi_tensor', isELPi_imp'] at hψ
    simp [alphaRename, ih₁ hψ.1, ih₂ hψ.2]
  | k _ ih => exact ih hψ
  | kh _ => exact hψ.1.elim
  | announce _ _ => exact hψ.2.elim
  | all r _ ih => exact IsELPi.substVar (by simp) (ih hψ)

lemma noBoundIn_alphaRename [Infinite A] (L : List A) (ψ : PALKhPiFormula A) :
    NoBoundIn L (alphaRename L ψ) := by
  induction ψ with
  | var _ | bot | kh _ => trivial
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
  | announce _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | k _ ih => exact ih
  | all r _ ih =>
    exact ⟨fun hm ↦ freshVar_notMem _ (List.mem_append_left _ hm), noBoundIn_substVar_var ih⟩

lemma alphaRename_formulaSize [Infinite A] (L : List A) (ψ : PALKhPiFormula A) :
    (alphaRename L ψ).formulaSize = ψ.formulaSize := by
  induction ψ with
  | var _ | bot | kh _ => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
  | announce _ _ ih₁ ih₂ => simp [alphaRename, ih₁, ih₂]
  | k _ ih => simp [alphaRename, ih]
  | all r _ ih => simp [alphaRename, formulaSize_substVar_var, ih]

lemma s5Pi_biimp_alphaRename [Infinite A] (L : List A) {ψ : PALKhPiFormula A}
    (hψ : ψ.IsELPi) : S5PiProvable A (ψ.biimp (alphaRename L ψ)) := by
  induction ψ with
  | var _ | bot => exact S5PiProvable.biimp_refl hψ
  | and _ _ ih₁ ih₂ =>
    simp only [isELPi_and'] at hψ; exact S5PiProvable.biimp_and (ih₁ hψ.1) (ih₂ hψ.2)
  | or _ _ ih₁ ih₂ =>
    simp only [isELPi_or'] at hψ; exact S5PiProvable.biimp_or (ih₁ hψ.1) (ih₂ hψ.2)
  | tensor _ _ ih₁ ih₂ =>
    simp only [isELPi_tensor'] at hψ; exact S5PiProvable.biimp_tensor (ih₁ hψ.1) (ih₂ hψ.2)
  | imp _ _ ih₁ ih₂ =>
    simp only [isELPi_imp'] at hψ; exact S5PiProvable.biimp_imp (ih₁ hψ.1) (ih₂ hψ.2)
  | k _ ih => exact S5PiProvable.biimp_k (ih hψ)
  | kh _ => exact hψ.1.elim
  | announce _ _ => exact hψ.2.elim
  | all r φ ih =>
    have hr' : freshVar (L ++ (alphaRename L φ).allVarList) ∉ (alphaRename L φ).allVarList :=
      fun hm ↦ freshVar_notMem _ (List.mem_append_right _ hm)
    exact S5PiProvable.biimp_trans (S5PiProvable.biimp_all r (ih hψ))
      (S5PiProvable.all_biimp_all_substVar (alphaRename_isELPi L hψ) hr')

/-- General-model semantic invariance of `alphaRename` over arbitrary domains `D`. -/
theorem satisfiesD_alphaRename_iff [Infinite A] (L : List A) {ψ : PALKhPiFormula A}
    (hψ : ψ.IsELPi) (M : EpistemicModel.{u, w} A) (D : Set (Set M.World)) (x : M.World) :
    (alphaRename L ψ).SatisfiesD M D x ↔ ψ.SatisfiesD M D x := by
  induction ψ generalizing M D x with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ =>
    simp only [isELPi_and'] at hψ
    exact and_congr (ih₁ hψ.1 M D x) (ih₂ hψ.2 M D x)
  | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ =>
    simp only [isELPi_or', isELPi_tensor'] at hψ
    exact or_congr (ih₁ hψ.1 M D x) (ih₂ hψ.2 M D x)
  | imp _ _ ih₁ ih₂ =>
    simp only [isELPi_imp'] at hψ
    exact imp_congr (ih₁ hψ.1 M D x) (ih₂ hψ.2 M D x)
  | k _ ih => exact forall_congr' fun v ↦ ih hψ M D v
  | kh _ => exact hψ.1.elim
  | announce _ _ => exact hψ.2.elim
  | all r φ ih =>
    simp only [alphaRename, satisfiesD_all]
    set φ' := alphaRename L φ
    set r' := freshVar (L ++ φ'.allVarList)
    have hr' : r' ∉ φ'.allVarList := fun hm ↦ freshVar_notMem _ (List.mem_append_right _ hm)
    have hφ'EL : φ'.IsELPi := alphaRename_isELPi L hψ
    have hff : (var r').IsFreeFor r φ' := isFreeFor_of_not_isFreeIn_var hr'
    refine forall_congr' fun U ↦ imp_congr_right fun _ ↦ ?_
    rw [satisfiesD_substVar_iff (by simp) hφ'EL hff (M.update r' U) D x]
    have hts : truthSetD (M.update r' U) D (var r') = U := by
      ext (v : M.World)
      change v ∈ (M.update r' U).val r' ↔ v ∈ U
      rw [EpistemicModel.mem_update_val_iff]; simp
    rw [hts]
    refine (satisfiesD_iff_of_equiv (M₁ := (M.update r' U).update r U)
      (M₂ := M.update r U) (Equiv.refl M.World) hφ'EL.2 (fun _ h ↦ h) (fun _ h ↦ h)
      (fun q hq v ↦ ?_) x).trans (ih hψ (M.update r U) D x)
    have hqr' : q ≠ r' := fun e ↦ hr' (e ▸ mem_allVarList_of_isFreeIn hq)
    by_cases hqr : q = r
    · subst hqr
      have hL : v ∈ ((M.update r' U).update q U).val q ↔ v ∈ U :=
        (EpistemicModel.mem_update_val_iff (M.update r' U) q q U v).trans
          ⟨fun h ↦ h.elim And.right (fun c ↦ absurd rfl c.1), fun h ↦ Or.inl ⟨rfl, h⟩⟩
      have hR : v ∈ (M.update q U).val q ↔ v ∈ U :=
        (EpistemicModel.mem_update_val_iff M q q U v).trans
          ⟨fun h ↦ h.elim And.right (fun c ↦ absurd rfl c.1), fun h ↦ Or.inl ⟨rfl, h⟩⟩
      exact hL.trans hR.symm
    · change v ∈ ((M.update r' U).update r U).val q ↔ v ∈ (M.update r U).val q
      rw [EpistemicModel.update_val_of_ne (M.update r' U) U hqr,
        EpistemicModel.update_val_of_ne M U hqr',
        EpistemicModel.update_val_of_ne M U hqr]
      rfl

end C0AndAlphaRename

/-! ### Henkin Worlds, Canonical Model, Domain Properties, and Truth Lemma -/

section HenkinCanonicalModel
open PALKhPiFormula
variable {A : Type u}

attribute [local simp] isELPi_var' isELPi_bot' isELPi_and' isELPi_or' isELPi_tensor' isELPi_imp'
  isELPi_k' isELPi_all' isELPi_neg' isELPi_top' isELPi_biimp' isELPi_hatK' isELPi_ex'

/-- Worlds of the Henkin canonical model around base world `w₀`: $C_0$-witnessed
$\mathsf{S5\Pi^+}$-MCSs containing all formulas `δ` with `K δ ∈ w₀`. -/
abbrev HenkinWorld (w₀ : Set (PALKhPiFormula A)) : Type u :=
  {w : Set (PALKhPiFormula A) // IsS5PiMCS w ∧ IsC0Witnessed w ∧ ∀ δ, .k δ ∈ w₀ → δ ∈ w}

private lemma k_mem_of_mem_henkinWorld {w₀ : Set (PALKhPiFormula A)} (hw₀ : IsS5PiMCS w₀)
    (w : HenkinWorld w₀) {ψ : PALKhPiFormula A} (hk : .k ψ ∈ w.1) : .k ψ ∈ w₀ := by
  have hEL : ψ.IsELPi := (isELPi_k' ψ).mp (w.2.1.2.1 _ hk)
  refine (hw₀.2.2 (.k ψ) (by simp [hEL])).resolve_right fun hneg ↦ ?_
  have hkneg : (k ψ).neg ∈ w.1 :=
    w.2.2.2 (k ψ).neg (isS5PiMCS_mp hw₀ hneg (isS5PiMCS_mem_of_provable hw₀ (.axEucK hEL)))
  exact (isS5PiMCS_neg_iff w.2.1 (by simp [hEL])).mp hkneg hk

/-- Canonical epistemic model over `HenkinWorld w₀`. -/
def henkinModel (w₀ : Set (PALKhPiFormula A)) (hw₀ : IsS5PiMCS w₀) (hc₀ : IsC0Witnessed w₀) :
    EpistemicModel.{u, u} A where
  World := HenkinWorld w₀
  nonempty := ⟨⟨w₀, hw₀, hc₀, fun δ hδ ↦
    isS5PiMCS_mp hw₀ hδ (isS5PiMCS_mem_of_provable hw₀
      (.axTK (⟨(hw₀.2.1 (.k δ) hδ).1, (hw₀.2.1 (.k δ) hδ).2⟩)))⟩⟩
  val q := {w : HenkinWorld w₀ | .var q ∈ w.1}

/-- Canonical general-model domain `D = Set.range M₀.val` of atom-definable sets. -/
def henkinDomain (w₀ : Set (PALKhPiFormula A)) (hw₀ : IsS5PiMCS w₀) (hc₀ : IsC0Witnessed w₀) :
    Set (Set (HenkinWorld w₀)) :=
  Set.range (henkinModel w₀ hw₀ hc₀).val

private lemma s5Pi_ex_k_var_biimp [Infinite A] {χ : PALKhPiFormula A} (hχ : χ.IsELPi) :
    let p := freshVar χ.allVarList
    S5PiProvable A (ex p (k ((var p).biimp χ))) := by
  intro p
  have hpχ : ¬ χ.IsFreeIn p := fun hf ↦ freshVar_notMem _ (mem_allVarList_of_isFreeIn hf)
  have hff : χ.IsFreeFor p (k ((var p).biimp χ)).neg :=
    ⟨⟨⟨trivial, isFreeFor_of_not_isFreeIn χ hpχ⟩,
      ⟨isFreeFor_of_not_isFreeIn χ hpχ, trivial⟩⟩, trivial⟩
  have hsub := S5PiProvable.subforall hχ (by simp [hχ]) hff
  rw [substVar_neg, substVar_k, substVar_biimp, substVar_var_self,
    substVar_of_not_isFreeIn hpχ] at hsub
  refine s5Pi_mp₂_taut' (ex p (k ((var p).biimp χ)))
    (S5PiProvable.necK (S5PiProvable.biimp_refl hχ)) hsub (by simp [hχ]) fun b h1 h2 ↦ ?_
  simp only [ex_def, neg_def, evalProp_imp, evalProp_bot] at h1 h2 ⊢
  cases hk : (k (χ.biimp χ)).evalProp b <;>
    cases ha : (all p (k ((var p).biimp χ)).neg).evalProp b <;> simp_all

/-- Every $\mathbf{EL\Pi}$-formula defines a subset belonging to `henkinDomain`. -/
lemma mem_henkinDomain_of_isELPi [Infinite A] {w₀ : Set (PALKhPiFormula A)}
    (hw₀ : IsS5PiMCS w₀) (hc₀ : IsC0Witnessed w₀) {χ : PALKhPiFormula A} (hχ : χ.IsELPi) :
    {w : HenkinWorld w₀ | χ ∈ w.1} ∈ henkinDomain w₀ hw₀ hc₀ := by
  let p := freshVar χ.allVarList
  have hpχ : ¬ χ.IsFreeIn p := fun hf ↦ freshVar_notMem _ (mem_allVarList_of_isFreeIn hf)
  have hex : ex p (k ((var p).biimp χ)) ∈ w₀ :=
    isS5PiMCS_mem_of_provable hw₀ (s5Pi_ex_k_var_biimp hχ)
  obtain ⟨r, _, hwr⟩ := hc₀ p (k ((var p).biimp χ)) (by simp [hχ])
  have hsub : (k ((var p).biimp χ)).substVar p (.var r) = k ((var r).biimp χ) := by
    rw [substVar_k, substVar_biimp, substVar_var_self, substVar_of_not_isFreeIn hpχ]
  rw [hsub] at hwr
  have hkmem : k ((var r).biimp χ) ∈ w₀ := isS5PiMCS_mp hw₀ hex hwr
  refine ⟨r, Set.ext fun w ↦ ?_⟩
  have hbi : (var r).biimp χ ∈ w.1 := w.2.2.2 ((var r).biimp χ) hkmem
  rw [biimp_def, isS5PiMCS_and_iff w.2.1 (by simp [hχ]) (by simp [hχ]),
    isS5PiMCS_imp_iff w.2.1 (by simp) hχ, isS5PiMCS_imp_iff w.2.1 hχ (by simp)] at hbi
  exact ⟨fun hr ↦ hbi.1 hr, fun hχw ↦ hbi.2 hχw⟩

/-- `henkinDomain` forms an atomic Boolean general-model domain. -/
theorem isAtomicBoolDomain_henkinDomain [Infinite A] {w₀ : Set (PALKhPiFormula A)}
    (hw₀ : IsS5PiMCS w₀) (hc₀ : IsC0Witnessed w₀) :
    IsAtomicBoolDomain (henkinDomain w₀ hw₀ hc₀) where
  empty_mem := by
    have heq : (∅ : Set (HenkinWorld w₀)) = {w : HenkinWorld w₀ | .bot ∈ w.1} := by
      ext w; exact ⟨False.elim, fun h ↦ isS5PiMCS_bot_notMem w.2.1 h⟩
    exact heq ▸ mem_henkinDomain_of_isELPi hw₀ hc₀ (by simp)
  compl_mem := by
    rintro U ⟨q, rfl⟩
    have heq : ((henkinModel w₀ hw₀ hc₀).val q)ᶜ =
        {w : HenkinWorld w₀ | (var q).neg ∈ w.1} := by
      ext w; exact (isS5PiMCS_neg_iff w.2.1 (by simp)).symm
    exact heq ▸ mem_henkinDomain_of_isELPi hw₀ hc₀ (by simp)
  union_mem := by
    rintro U ⟨q₁, rfl⟩ V ⟨q₂, rfl⟩
    have heq : (henkinModel w₀ hw₀ hc₀).val q₁ ∪ (henkinModel w₀ hw₀ hc₀).val q₂ =
        {w : HenkinWorld w₀ | ((var q₁).or (var q₂)) ∈ w.1} := by
      ext w; exact (isS5PiMCS_or_iff w.2.1 (by simp) (by simp)).symm
    exact heq ▸ mem_henkinDomain_of_isELPi hw₀ hc₀ (by simp)
  singleton_mem := fun w ↦ by
    let p₀ : A := Classical.arbitrary A
    let q₀ : A := freshVar [p₀]
    have hpq : p₀ ≠ q₀ := fun e ↦ freshVar_notMem [p₀] (List.mem_singleton.mpr e.symm)
    let body := (var p₀).and (all q₀ ((var q₀).imp (k ((var p₀).imp (var q₀)))))
    have hex : ex p₀ body ∈ w.1 := isS5PiMCS_mem_of_provable w.2.1 (.su hpq)
    obtain ⟨a, hff, hwit⟩ := w.2.2.1 p₀ body (by simp [body])
    have haq : a ≠ q₀ := by
      rcases hff with ⟨_, hq | ⟨himp, _⟩⟩
      · exact absurd hq hpq.symm
      · exact fun e ↦ himp (Or.inr (Or.inl rfl)) (by simp [e])
    have hmem : body.substVar p₀ (.var a) ∈ w.1 := isS5PiMCS_mp w.2.1 hex hwit
    have hsub : body.substVar p₀ (.var a) =
        (var a).and (all q₀ ((var q₀).imp (k ((var a).imp (var q₀))))) := by
      simp [body, hpq.symm]
    rw [hsub, isS5PiMCS_and_iff w.2.1 (by simp) (by simp)] at hmem
    refine ⟨a, Set.ext fun u ↦ ⟨fun hua ↦ ?_, fun hu ↦ ?_⟩⟩
    · change u = w
      apply Subtype.ext
      refine (isS5PiMCS_eq_of_subset w.2.1 u.2.1 fun χ hχw ↦ ?_).symm
      obtain ⟨r, hr⟩ := mem_henkinDomain_of_isELPi hw₀ hc₀ (w.2.1.2.1 χ hχw)
      have hffr : (var r).IsFreeFor q₀ ((var q₀).imp (k ((var a).imp (var q₀)))) :=
        isFreeFor_of_isQuantFree q₀ (by simp)
      have hinst := S5PiProvable.subforall (by simp) (by simp) hffr
      have hsubq : ((var q₀).imp (k ((var a).imp (var q₀)))).substVar q₀ (.var r) =
          (var r).imp (k ((var a).imp (var r))) := by simp [haq]
      rw [hsubq] at hinst
      have hkimpw : k ((var a).imp (var r)) ∈ w.1 :=
        isS5PiMCS_mp w.2.1 ((Set.ext_iff.mp hr w).mpr hχw)
          (isS5PiMCS_mp w.2.1 hmem.2 (isS5PiMCS_mem_of_provable w.2.1 hinst))
      have hkimpw₀ : k ((var a).imp (var r)) ∈ w₀ := k_mem_of_mem_henkinWorld hw₀ w hkimpw
      exact (Set.ext_iff.mp hr u).mp (isS5PiMCS_mp u.2.1 hua (u.2.2.2 _ hkimpw₀))
    · change u = w at hu; subst hu; exact hmem.1

/-- **Truth Lemma** for the Henkin canonical model over `henkinDomain`. -/
theorem henkinTruthLemma [Infinite A] {w₀ : Set (PALKhPiFormula A)}
    (hw₀ : IsS5PiMCS w₀) (hc₀ : IsC0Witnessed w₀)
    (hwit : ∀ η : PALKhPiFormula A, η.IsELPi → η.hatK ∈ w₀ → ∃ v : HenkinWorld w₀, η ∈ v.1)
    (φ : PALKhPiFormula A) (hEL : φ.IsELPi) (w : HenkinWorld w₀) :
    φ.SatisfiesD (henkinModel w₀ hw₀ hc₀) (henkinDomain w₀ hw₀ hc₀) w ↔ φ ∈ w.1 := by
  let M₀ := henkinModel w₀ hw₀ hc₀
  let D := henkinDomain w₀ hw₀ hc₀
  suffices ∀ (n : ℕ) (φ : PALKhPiFormula A), φ.formulaSize ≤ n → φ.IsELPi →
      ∀ w : HenkinWorld w₀, φ.SatisfiesD M₀ D w ↔ φ ∈ w.1 from
    this φ.formulaSize φ le_rfl hEL w
  intro n; induction n with
  | zero => intro φ hsz; cases φ <;> simp at hsz
  | succ n ih =>
    intro φ hsz hEL w
    cases φ with
    | var p => rfl
    | bot => exact ⟨False.elim, fun h ↦ isS5PiMCS_bot_notMem w.2.1 h⟩
    | and φ₁ φ₂ =>
      simp only [formulaSize_and, isELPi_and'] at hsz hEL
      exact (and_congr (ih φ₁ (by omega) hEL.1 w) (ih φ₂ (by omega) hEL.2 w)).trans
        (isS5PiMCS_and_iff w.2.1 hEL.1 hEL.2).symm
    | or φ₁ φ₂ =>
      simp only [formulaSize_or, isELPi_or'] at hsz hEL
      exact (or_congr (ih φ₁ (by omega) hEL.1 w) (ih φ₂ (by omega) hEL.2 w)).trans
        (isS5PiMCS_or_iff w.2.1 hEL.1 hEL.2).symm
    | tensor φ₁ φ₂ =>
      simp only [formulaSize_tensor, isELPi_tensor'] at hsz hEL
      exact (or_congr (ih φ₁ (by omega) hEL.1 w) (ih φ₂ (by omega) hEL.2 w)).trans
        (isS5PiMCS_tensor_iff w.2.1 hEL.1 hEL.2).symm
    | imp φ₁ φ₂ =>
      simp only [formulaSize_imp, isELPi_imp'] at hsz hEL
      exact (imp_congr (ih φ₁ (by omega) hEL.1 w) (ih φ₂ (by omega) hEL.2 w)).trans
        (isS5PiMCS_imp_iff w.2.1 hEL.1 hEL.2).symm
    | kh _ => exact hEL.1.elim
    | announce _ _ => exact hEL.2.elim
    | k ψ =>
      simp only [formulaSize_k, isELPi_k'] at hsz hEL
      have ihψ : ∀ v : HenkinWorld w₀, ψ.SatisfiesD M₀ D v ↔ ψ ∈ v.1 :=
        fun v ↦ ih ψ (by omega) hEL v
      change (∀ v : HenkinWorld w₀, ψ.SatisfiesD M₀ D v) ↔ .k ψ ∈ w.1
      simp_rw [ihψ]
      refine ⟨fun hall ↦ (w.2.1.2.2 (.k ψ) (by simp [hEL])).resolve_right fun hnot ↦ ?_,
        fun hk v ↦ v.2.2.2 ψ (k_mem_of_mem_henkinWorld hw₀ w hk)⟩
      have hkw₀ : .k ψ ∉ w₀ := fun hk ↦
        (isS5PiMCS_neg_iff w.2.1 (by simp [hEL])).mp hnot
          (w.2.2.2 (.k ψ) (isS5PiMCS_mp hw₀ hk (isS5PiMCS_mem_of_provable hw₀ (.axTransK hEL))))
      have hbi : S5PiProvable A ((k ψ).neg.biimp ψ.neg.hatK) :=
        S5PiProvable.biimp_neg (S5PiProvable.biimp_k (s5Pi_biimp_not_not ψ hEL))
      have hhat : ψ.neg.hatK ∈ w₀ :=
        (isS5PiMCS_mem_iff_of_biimp hw₀ hbi).mp ((isS5PiMCS_neg_iff hw₀ (by simp [hEL])).mpr hkw₀)
      obtain ⟨v, hv⟩ := hwit ψ.neg (by simp [hEL]) hhat
      exact (isS5PiMCS_neg_iff v.2.1 hEL).mp hv (hall v)
    | all p ψ =>
      simp only [formulaSize_all, isELPi_all'] at hsz hEL
      change (∀ U ∈ D, ψ.SatisfiesD (M₀.update p U) D w) ↔ all p ψ ∈ w.1
      constructor
      · intro hall
        refine (w.2.1.2.2 (.all p ψ) (by simp [hEL])).resolve_right fun hneg ↦ ?_
        have hbi : S5PiProvable A ((all p ψ).neg.biimp (ex p ψ.neg)) :=
          S5PiProvable.biimp_neg (S5PiProvable.biimp_all p (s5Pi_biimp_not_not ψ hEL))
        have hex : ex p ψ.neg ∈ w.1 := (isS5PiMCS_mem_iff_of_biimp w.2.1 hbi).mp hneg
        obtain ⟨q, hffq, hqw⟩ := w.2.2.1 p ψ.neg (by simp [hEL])
        have hmem : (ψ.substVar p (.var q)).neg ∈ w.1 :=
          substVar_neg p (.var q) ψ ▸ isS5PiMCS_mp w.2.1 hex hqw
        have hnot : ψ.substVar p (.var q) ∉ w.1 :=
          (isS5PiMCS_neg_iff w.2.1 (IsELPi.substVar (by simp) hEL)).mp hmem
        have hnsat : ¬ (ψ.substVar p (.var q)).SatisfiesD M₀ D w :=
          mt (ih (ψ.substVar p (.var q)) (by rw [formulaSize_substVar_var]; omega)
            (IsELPi.substVar (by simp) hEL) w).mp hnot
        have hts : truthSetD M₀ D (var q) = M₀.val q := rfl
        rw [satisfiesD_substVar_iff (by simp) hEL hffq.1 M₀ D w, hts] at hnsat
        exact hnsat (hall (M₀.val q) ⟨q, rfl⟩)
      · rintro hall _ ⟨q, rfl⟩
        let ψ' := alphaRename [q] ψ
        have hψ'EL : ψ'.IsELPi := alphaRename_isELPi [q] hEL
        have hall' : all p ψ' ∈ w.1 :=
          (isS5PiMCS_mem_iff_of_biimp w.2.1
            (S5PiProvable.biimp_all p (s5Pi_biimp_alphaRename [q] hEL))).mp hall
        have hff : (var q).IsFreeFor p ψ' :=
          isFreeFor_var_of_noBoundIn List.mem_cons_self (noBoundIn_alphaRename [q] ψ)
        have hsubw : ψ'.substVar p (.var q) ∈ w.1 :=
          isS5PiMCS_mp w.2.1 hall'
            (isS5PiMCS_mem_of_provable w.2.1 (S5PiProvable.subforall (by simp) hψ'EL hff))
        have hsat : (ψ'.substVar p (.var q)).SatisfiesD M₀ D w :=
          (ih (ψ'.substVar p (.var q))
            (by rw [formulaSize_substVar_var, alphaRename_formulaSize]; omega)
            (IsELPi.substVar (by simp) hψ'EL) w).mpr hsubw
        have hts : truthSetD M₀ D (var q) = M₀.val q := rfl
        rw [satisfiesD_substVar_iff (by simp) hψ'EL hff M₀ D w, hts] at hsat
        exact (satisfiesD_alphaRename_iff [q] hEL (M₀.update p (M₀.val q)) D w).mp hsat

/-- Every $\mathbf{EL\Pi}$ truth set in `(henkinModel, henkinDomain)` lies in `henkinDomain`. -/
theorem truthSetD_mem_henkinDomain [Infinite A] {w₀ : Set (PALKhPiFormula A)}
    (hw₀ : IsS5PiMCS w₀) (hc₀ : IsC0Witnessed w₀)
    (hwit : ∀ η : PALKhPiFormula A, η.IsELPi → η.hatK ∈ w₀ → ∃ v : HenkinWorld w₀, η ∈ v.1)
    {χ : PALKhPiFormula A} (hχ : χ.IsELPi) :
    truthSetD (henkinModel w₀ hw₀ hc₀) (henkinDomain w₀ hw₀ hc₀) χ ∈
      henkinDomain w₀ hw₀ hc₀ := by
  have heq : truthSetD (henkinModel w₀ hw₀ hc₀) (henkinDomain w₀ hw₀ hc₀) χ =
      {w : HenkinWorld w₀ | χ ∈ w.1} :=
    Set.ext fun w ↦ henkinTruthLemma hw₀ hc₀ hwit χ hχ w
  exact heq ▸ mem_henkinDomain_of_isELPi hw₀ hc₀ hχ

end HenkinCanonicalModel

/-! ### Countable Saturation and Countermodel Existence -/

section SaturationAndCountermodel
open PALKhPiFormula
variable {A : Type u}

attribute [local simp] isELPi_var' isELPi_bot' isELPi_and' isELPi_or' isELPi_tensor' isELPi_imp'
  isELPi_k' isELPi_all' isELPi_neg' isELPi_top' isELPi_biimp' isELPi_hatK' isELPi_ex'

private def IsStrongC0Witnessed (w : Set (PALKhPiFormula A)) : Prop :=
  ∀ (p : A) (ψ : PALKhPiFormula A), ψ.IsELPi →
    ∃ a : A, a ∉ ((ex p ψ).imp ψ).allVarList ∧ ((ex p ψ).imp (ψ.substVar p (.var a))) ∈ w

private lemma isC0Witnessed_of_strong {w : Set (PALKhPiFormula A)}
    (h : IsStrongC0Witnessed w) : IsC0Witnessed w := fun p ψ hψ ↦ by
  obtain ⟨a, ha, hmem⟩ := h p ψ hψ
  have haψ : a ∉ ψ.allVarList := fun hm ↦
    ha (by simp only [ex_def, allVarList_imp, allVarList_neg, allVarList_all, List.mem_append,
      List.mem_cons]; exact Or.inr hm)
  exact ⟨a, isFreeFor_of_not_isFreeIn_var haψ, hmem⟩

private noncomputable def enumPair [Countable A] [Infinite A] : ℕ → A × PALKhPiFormula A := by
  classical
  have : Countable (PALKhPiFormula A) := countable_palKhPiFormula
  have : Nonempty (PALKhPiFormula A) := ⟨.bot⟩
  exact (exists_surjective_nat (A × PALKhPiFormula A)).choose

private lemma enumPair_surjective [Countable A] [Infinite A] :
    Function.Surjective (enumPair (A := A)) := by
  classical
  have : Countable (PALKhPiFormula A) := countable_palKhPiFormula
  have : Nonempty (PALKhPiFormula A) := ⟨.bot⟩
  exact (exists_surjective_nat (A × PALKhPiFormula A)).choose_spec

private noncomputable def baseList [Infinite A] (enum : ℕ → A × PALKhPiFormula A)
    (φ₀ : PALKhPiFormula A) : ℕ → List (PALKhPiFormula A)
  | 0 => [φ₀.neg]
  | n + 1 => by
    classical
    let cur := baseList enum φ₀ n
    let p := (enum n).1
    let ψ := (enum n).2
    let γ := (ex p ψ).imp ψ
    let a := freshVar (cur.flatMap allVarList ++ γ.allVarList)
    exact if ψ.IsELPi then ((ex p ψ).imp (ψ.substVar p (.var a))) :: cur else cur

private lemma baseList_mono [Infinite A] (enum : ℕ → A × PALKhPiFormula A)
    (φ₀ : PALKhPiFormula A) {m n : ℕ} (h : m ≤ n) :
    ∀ θ ∈ baseList enum φ₀ m, θ ∈ baseList enum φ₀ n := by
  classical
  induction h with
  | refl => exact fun _ hθ ↦ hθ
  | step _ ih =>
    intro θ hθ; dsimp only [baseList]; split_ifs
    · exact List.mem_cons_of_mem _ (ih θ hθ)
    · exact ih θ hθ

private lemma baseList_props [Infinite A] (enum : ℕ → A × PALKhPiFormula A)
    {φ₀ : PALKhPiFormula A} (hEL₀ : φ₀.IsELPi) (hnp₀ : ¬ S5PiProvable A φ₀) (n : ℕ) :
    S5PiConsistent {θ | θ ∈ baseList enum φ₀ n} ∧ ∀ θ ∈ baseList enum φ₀ n, θ.IsELPi := by
  classical
  induction n with
  | zero =>
    refine ⟨?_, fun θ hθ ↦ (List.mem_singleton.mp hθ) ▸ (by simp [hEL₀])⟩
    simpa [baseList] using s5PiConsistent_singleton_neg hEL₀ hnp₀
  | succ n ih =>
    dsimp only [baseList]; split_ifs with hψ
    · set cur := baseList enum φ₀ n
      set p := (enum n).1
      set ψ := (enum n).2
      set γ := (ex p ψ).imp ψ
      set a := freshVar (cur.flatMap allVarList ++ γ.allVarList)
      have haΓ : ∀ θ ∈ {θ | θ ∈ cur}, ¬ θ.IsFreeIn a := fun θ hθ hfree ↦
        freshVar_notMem _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨θ, hθ, mem_allVarList_of_isFreeIn hfree⟩))
      have haγ : a ∉ γ.allVarList := fun hm ↦ freshVar_notMem _ (List.mem_append_right _ hm)
      have hsub : γ.substVar p (.var a) = (ex p ψ).imp (ψ.substVar p (.var a)) := by
        simp [γ, ex_def]
      have hcon := s5PiConsistent_insert_of_ex ih.1 (S5PiProvable.c0Form p hψ) haΓ haγ
      rw [hsub] at hcon
      refine ⟨?_, fun θ hθ ↦ (List.mem_cons.mp hθ).elim
        (fun e ↦ e ▸ (by simp [IsELPi.substVar, hψ])) (ih.2 θ)⟩
      simpa [Set.insert_def] using hcon
    · exact ih

private lemma exists_baseWorld [Countable A] [Infinite A] {φ₀ : PALKhPiFormula A}
    (hEL₀ : φ₀.IsELPi) (hnp₀ : ¬ S5PiProvable A φ₀) :
    ∃ w₀ : Set (PALKhPiFormula A), IsS5PiMCS w₀ ∧ IsStrongC0Witnessed w₀ ∧ φ₀.neg ∈ w₀ := by
  let enum := enumPair (A := A)
  let B : Set (PALKhPiFormula A) := ⋃ n : ℕ, {θ | θ ∈ baseList enum φ₀ n}
  have hcon : S5PiConsistent B := s5PiConsistent_iUnion
    (fun _ _ h θ hθ ↦ baseList_mono enum φ₀ h θ hθ)
    (fun n ↦ (baseList_props enum hEL₀ hnp₀ n).1)
  have hEL : ∀ θ ∈ B, θ.IsELPi := fun θ hθ ↦
    let ⟨n, hn⟩ := Set.mem_iUnion.mp hθ; (baseList_props enum hEL₀ hnp₀ n).2 θ hn
  obtain ⟨w₀, hsub, hmcs⟩ := exists_isS5PiMCS_of_consistent hcon hEL
  refine ⟨w₀, hmcs, fun p ψ hψ ↦ ?_, hsub (Set.mem_iUnion.mpr ⟨0, List.mem_cons_self⟩)⟩
  obtain ⟨n, hn⟩ := enumPair_surjective (p, ψ)
  let cur := baseList enum φ₀ n
  let γ := (ex p ψ).imp ψ
  let a := freshVar (cur.flatMap allVarList ++ γ.allVarList)
  refine ⟨a, fun hm ↦ freshVar_notMem _ (List.mem_append_right _ hm),
    hsub (Set.mem_iUnion.mpr ⟨n + 1, ?_⟩)⟩
  classical
  change (ex p ψ).imp (ψ.substVar p (.var a)) ∈ baseList enum φ₀ (n + 1)
  dsimp only [baseList, enum]; rw [hn]; split_ifs with h
  · exact List.mem_cons_self
  · exact absurd hψ h

private lemma substVar_substVar_var_eq {p a b : A} {ψ : PALKhPiFormula A} (hψ : ψ.IsKhFree)
    (ha : a ∉ ψ.allVarList) (hb : b ∉ (ψ.substVar p (.var a)).allVarList) :
    (ψ.substVar p (.var a)).substVar a (.var b) = ψ.substVar p (.var b) ∧
      (var b).IsFreeFor p ψ := by
  induction ψ with
  | var r =>
    by_cases hrp : r = p
    · subst hrp; exact ⟨by simp, trivial⟩
    · have hra : r ≠ a := fun e ↦ ha (by simp [e])
      exact ⟨by simp [hrp, hra], trivial⟩
  | bot => exact ⟨rfl, trivial⟩
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
  | announce _ _ ih₁ ih₂ =>
    simp only [allVarList_and, allVarList_or, allVarList_tensor, allVarList_imp,
      allVarList_announce, substVar_and, substVar_or, substVar_tensor, substVar_imp,
      substVar_announce, List.mem_append, not_or] at ha hb
    have h₁ := ih₁ hψ.1 ha.1 hb.1; have h₂ := ih₂ hψ.2 ha.2 hb.2
    exact ⟨by simp [h₁.1, h₂.1], ⟨h₁.2, h₂.2⟩⟩
  | k _ ih => have h := ih hψ ha hb; exact ⟨by simp [h.1], h.2⟩
  | kh _ => exact hψ.elim
  | all r φ ih =>
    simp only [allVarList_all, List.mem_cons, not_or] at ha
    by_cases hrp : r = p
    · subst hrp
      rw [substVar_all_self, substVar_all_self, substVar_all_of_ne (Ne.symm ha.1),
        substVar_of_not_isFreeIn fun hf ↦ ha.2 (mem_allVarList_of_isFreeIn hf)]
      exact ⟨rfl, Or.inl rfl⟩
    · rw [substVar_all_of_ne hrp] at hb ⊢
      simp only [allVarList_all, List.mem_cons, not_or] at hb
      have h := ih hψ ha.2 hb.2
      rw [substVar_all_of_ne (Ne.symm ha.1), substVar_all_of_ne hrp, h.1]
      exact ⟨rfl, Or.inr ⟨fun _ hf ↦ hb.1 ((isFreeIn_var b r).mp hf).symm, h.2⟩⟩

private noncomputable def witnessList [Infinite A] (w₀ : Set (PALKhPiFormula A))
    (enum : ℕ → A × PALKhPiFormula A) (η : PALKhPiFormula A) : ℕ → List (PALKhPiFormula A)
  | 0 => [η]
  | n + 1 => by
    classical
    let prev := witnessList w₀ enum η n
    let p := (enum n).1
    let ψ := (enum n).2
    let cur := listAnd prev
    let a := freshVar (p :: cur.allVarList ++ ψ.allVarList)
    let ψa := ψ.substVar p (.var a)
    let θ := cur.hatK.imp (cur.and ((ex a ψa).imp ψa)).hatK
    exact if h : ψ.IsELPi ∧ ∃ b : A, b ∉ ((ex a θ).imp θ).allVarList ∧
        ((ex a θ).imp (θ.substVar a (.var b))) ∈ w₀ then
      ((ex p ψ).imp (ψ.substVar p (.var h.2.choose))) :: prev
    else prev

private lemma witnessList_mono [Infinite A] (w₀ : Set (PALKhPiFormula A))
    (enum : ℕ → A × PALKhPiFormula A) (η : PALKhPiFormula A) {m n : ℕ} (h : m ≤ n) :
    ∀ γ ∈ witnessList w₀ enum η m, γ ∈ witnessList w₀ enum η n := by
  classical
  induction h with
  | refl => exact fun _ hγ ↦ hγ
  | step _ ih =>
    intro γ hγ; dsimp only [witnessList]; split_ifs
    · exact List.mem_cons_of_mem _ (ih γ hγ)
    · exact ih γ hγ

private lemma witnessList_inv [Infinite A] {w₀ : Set (PALKhPiFormula A)} (hw₀ : IsS5PiMCS w₀)
    (enum : ℕ → A × PALKhPiFormula A) {η : PALKhPiFormula A}
    (hηEL : η.IsELPi) (hηw₀ : η.hatK ∈ w₀) (n : ℕ) :
    (∀ γ ∈ witnessList w₀ enum η n, γ.IsELPi) ∧ (listAnd (witnessList w₀ enum η n)).hatK ∈ w₀ := by
  classical
  induction n with
  | zero =>
    refine ⟨fun γ hγ ↦ (List.mem_singleton.mp hγ) ▸ hηEL, ?_⟩
    have hbi : S5PiProvable A (η.hatK.biimp (listAnd [η]).hatK) :=
      S5PiProvable.biimp_hatK (s5Pi_biimp_taut' hηEL
        (listAnd_isELPi fun γ hγ ↦ (List.mem_singleton.mp hγ) ▸ hηEL) fun b ↦
          ⟨fun h ↦ (evalProp_listAnd_eq_true_iff b [η]).mpr fun _ hγ ↦
            (List.mem_singleton.mp hγ) ▸ h,
           fun h ↦ (evalProp_listAnd_eq_true_iff b [η]).mp h η List.mem_cons_self⟩)
    exact (isS5PiMCS_mem_iff_of_biimp hw₀ hbi).mp hηw₀
  | succ n ih =>
    dsimp only [witnessList]; split_ifs with h
    · set prev := witnessList w₀ enum η n
      set p := (enum n).1
      set ψ := (enum n).2
      set cur := listAnd prev
      set a := freshVar (p :: cur.allVarList ++ ψ.allVarList)
      set ψa := ψ.substVar p (.var a)
      set θ := cur.hatK.imp (cur.and ((ex a ψa).imp ψa)).hatK
      set b := h.2.choose
      have hb_not : b ∉ ((ex a θ).imp θ).allVarList := h.2.choose_spec.1
      have hb_mem : ((ex a θ).imp (θ.substVar a (.var b))) ∈ w₀ := h.2.choose_spec.2
      have hψEL : ψ.IsELPi := h.1
      have hcurEL : cur.IsELPi := listAnd_isELPi ih.1
      have hψaEL : ψa.IsELPi := IsELPi.substVar (by simp) hψEL
      have ha_not : a ∉ p :: cur.allVarList ++ ψ.allVarList := freshVar_notMem _
      have hacur : ¬ cur.IsFreeIn a := fun hf ↦
        ha_not (List.mem_cons_of_mem _ (List.mem_append_left _ (mem_allVarList_of_isFreeIn hf)))
      have haψ : a ∉ ψ.allVarList := fun hm ↦
        ha_not (List.mem_cons_of_mem _ (List.mem_append_right _ hm))
      have hbψa : b ∉ ψa.allVarList := fun hm ↦ by
        apply hb_not
        simp only [θ, ex_def, hatK_def, allVarList_imp, allVarList_neg, allVarList_all,
          allVarList_k, allVarList_and, List.mem_append, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr hm)))
      have hψeq := (substVar_substVar_var_eq hψEL.1 haψ hbψa).1
      have hc1 : ex a θ ∈ w₀ :=
        isS5PiMCS_mem_of_provable hw₀ (S5PiProvable.c1Form hcurEL hψaEL hacur)
      have hθsub : θ.substVar a (.var b) ∈ w₀ := isS5PiMCS_mp hw₀ hc1 hb_mem
      have hθeq : θ.substVar a (.var b) =
          cur.hatK.imp (cur.and ((ex a ψa).imp (ψ.substVar p (.var b)))).hatK := by
        have hcur1 : cur.hatK.substVar a (.var b) = cur.hatK :=
          substVar_of_not_isFreeIn (by simpa [hatK_def] using hacur)
        have hcur2 : cur.substVar a (.var b) = cur := substVar_of_not_isFreeIn hacur
        have hex1 : (ex a ψa).substVar a (.var b) = ex a ψa := by
          rw [ex_def, substVar_neg, substVar_all_self]
        simp only [θ, hatK_def, substVar_imp, substVar_neg, substVar_k, substVar_and] at hcur1 ⊢
        rw [hcur1, hcur2, hex1, hψeq]
      rw [hθeq] at hθsub
      have hhat₁ : (cur.and ((ex a ψa).imp (ψ.substVar p (.var b)))).hatK ∈ w₀ :=
        isS5PiMCS_mp hw₀ ih.2 hθsub
      have hbi_ex : S5PiProvable A ((ex p ψ).biimp (ex a ψa)) := by
        have hneg := S5PiProvable.all_biimp_all_substVar (p := p) (q := a) (φ := ψ.neg)
          (by simp [hψEL]) (by simpa using haψ)
        rw [substVar_neg] at hneg
        exact S5PiProvable.biimp_neg hneg
      have hψbEL : (ψ.substVar p (.var b)).IsELPi := IsELPi.substVar (by simp) hψEL
      have hnewEL : ((ex p ψ).imp (ψ.substVar p (.var b))).IsELPi := by
        simp [hψEL, hψbEL]
      have hswap : S5PiProvable A
          ((cur.and ((ex p ψ).imp (ψ.substVar p (.var b)))).biimp
            (listAnd (((ex p ψ).imp (ψ.substVar p (.var b))) :: prev))) :=
        s5Pi_biimp_taut' (by simp [cur, hcurEL, hnewEL])
          (listAnd_isELPi fun γ hγ ↦ (List.mem_cons.mp hγ).elim (fun e ↦ e ▸ hnewEL) (ih.1 γ))
          fun c ↦ by
            rw [evalProp_and, Bool.and_eq_true, evalProp_listAnd_eq_true_iff,
              evalProp_listAnd_eq_true_iff]
            exact ⟨fun ⟨hc, hn⟩ γ hγ ↦ (List.mem_cons.mp hγ).elim (fun e ↦ e ▸ hn) (hc γ),
              fun h ↦ ⟨fun γ hγ ↦ h γ (List.mem_cons_of_mem _ hγ), h _ List.mem_cons_self⟩⟩
      have hbi_inner : S5PiProvable A
          ((cur.and ((ex a ψa).imp (ψ.substVar p (.var b)))).biimp
            (listAnd (((ex p ψ).imp (ψ.substVar p (.var b))) :: prev))) :=
        S5PiProvable.biimp_trans
          (S5PiProvable.biimp_and (S5PiProvable.biimp_refl hcurEL)
            (S5PiProvable.biimp_imp (S5PiProvable.biimp_symm hbi_ex)
              (S5PiProvable.biimp_refl hψbEL)))
          hswap
      exact ⟨fun γ hγ ↦ (List.mem_cons.mp hγ).elim (fun e ↦ e ▸ hnewEL) (ih.1 γ),
        (isS5PiMCS_mem_iff_of_biimp hw₀ (S5PiProvable.biimp_hatK hbi_inner)).mp hhat₁⟩
    · exact ih

private lemma witnessList_c0_step [Infinite A] {w₀ : Set (PALKhPiFormula A)}
    (hw₀ : IsS5PiMCS w₀) (hstrong : IsStrongC0Witnessed w₀) (enum : ℕ → A × PALKhPiFormula A)
    {η : PALKhPiFormula A} (hηEL : η.IsELPi) (hηw₀ : η.hatK ∈ w₀) (n : ℕ)
    (hψ : (enum n).2.IsELPi) :
    ∃ b : A, (var b).IsFreeFor (enum n).1 (enum n).2 ∧
      ((ex (enum n).1 (enum n).2).imp ((enum n).2.substVar (enum n).1 (.var b))) ∈
        witnessList w₀ enum η (n + 1) := by
  classical
  have hinv := witnessList_inv hw₀ enum hηEL hηw₀ n
  set prev := witnessList w₀ enum η n
  set p := (enum n).1
  set ψ := (enum n).2
  set cur := listAnd prev
  set a := freshVar (p :: cur.allVarList ++ ψ.allVarList)
  set ψa := ψ.substVar p (.var a)
  set θ := cur.hatK.imp (cur.and ((ex a ψa).imp ψa)).hatK
  have hθEL : θ.IsELPi := by
    have hcurEL : cur.IsELPi := listAnd_isELPi hinv.1
    have hψaEL : ψa.IsELPi := IsELPi.substVar (by simp) hψ
    simp only [θ, isELPi_imp', isELPi_hatK', isELPi_and', isELPi_ex']
    exact ⟨hcurEL, hcurEL, hψaEL, hψaEL⟩
  have hex : ∃ b : A, b ∉ ((ex a θ).imp θ).allVarList ∧
      ((ex a θ).imp (θ.substVar a (.var b))) ∈ w₀ :=
    hstrong a θ hθEL
  have hcond : ψ.IsELPi ∧ ∃ b : A, b ∉ ((ex a θ).imp θ).allVarList ∧
      ((ex a θ).imp (θ.substVar a (.var b))) ∈ w₀ := ⟨hψ, hex⟩
  set b := hex.choose
  have haψ : a ∉ ψ.allVarList := fun hm ↦
    freshVar_notMem (p :: cur.allVarList ++ ψ.allVarList)
      (List.mem_cons_of_mem _ (List.mem_append_right _ hm))
  have hmem : ((ex p ψ).imp (ψ.substVar p (.var b))) ∈ witnessList w₀ enum η (n + 1) := by
    dsimp only [witnessList]; split_ifs with h
    · exact List.mem_cons_self
    · exact absurd hcond h
  have hb_not : b ∉ ((ex a θ).imp θ).allVarList := hex.choose_spec.1
  have hbψa : b ∉ ψa.allVarList := fun hm ↦ by
    apply hb_not
    simp only [θ, ex_def, hatK_def, allVarList_imp, allVarList_neg, allVarList_all,
      allVarList_k, allVarList_and, List.mem_append, List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (Or.inr hm)))
  exact ⟨b, (substVar_substVar_var_eq hψ.1 haψ hbψa).2, hmem⟩

private lemma exists_witnessWorld [Countable A] [Infinite A] {w₀ : Set (PALKhPiFormula A)}
    (hw₀ : IsS5PiMCS w₀) (hstrong : IsStrongC0Witnessed w₀) {η : PALKhPiFormula A}
    (hηEL : η.IsELPi) (hηw₀ : η.hatK ∈ w₀) :
    ∃ v : HenkinWorld w₀, η ∈ v.1 := by
  classical
  let enum := enumPair (A := A)
  let L := witnessList w₀ enum η
  let Γ : Set (PALKhPiFormula A) := (⋃ n : ℕ, {γ | γ ∈ L n}) ∪ {δ | .k δ ∈ w₀}
  have hEL : ∀ γ ∈ Γ, γ.IsELPi := by
    rintro γ (hγ | hγ)
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hγ
      exact (witnessList_inv hw₀ enum hηEL hηw₀ n).1 γ hn
    · exact (isELPi_k' γ).mp (hw₀.2.1 _ hγ)
  have hcon : S5PiConsistent Γ := by
    intro M hM hp
    let M₁ := M.filter fun γ ↦ γ ∈ ⋃ n : ℕ, {x | x ∈ L n}
    let M₂ := M.filter fun γ ↦ γ ∉ ⋃ n : ℕ, {x | x ∈ L n}
    have hM₁ : ∀ γ ∈ M₁, γ ∈ ⋃ n : ℕ, {x | x ∈ L n} :=
      fun γ hγ ↦ of_decide_eq_true (List.mem_filter.mp hγ).2
    have hM₂ : ∀ δ ∈ M₂, .k δ ∈ w₀ := fun δ hδ ↦
      (hM δ (List.mem_filter.mp hδ).1).resolve_left (of_decide_eq_true (List.mem_filter.mp hδ).2)
    have hM₂EL : ∀ δ ∈ M₂, δ.IsELPi := fun δ hδ ↦ (isELPi_k' δ).mp (hw₀.2.1 _ (hM₂ δ hδ))
    have hexN : ∀ K : List (PALKhPiFormula A),
        (∀ γ ∈ K, γ ∈ ⋃ n : ℕ, {x | x ∈ L n}) → ∃ N : ℕ, ∀ γ ∈ K, γ ∈ L N := fun K ↦ by
      induction K with
      | nil => exact fun _ ↦ ⟨0, fun _ h ↦ by cases h⟩
      | cons γ K ih =>
        intro hK
        obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp (hK γ List.mem_cons_self)
        obtain ⟨n₂, hn₂⟩ := ih fun δ hδ ↦ hK δ (List.mem_cons_of_mem γ hδ)
        exact ⟨max n₁ n₂, fun δ hδ ↦ (List.mem_cons.mp hδ).elim
          (fun e ↦ e ▸ witnessList_mono w₀ enum η (le_max_left _ _) γ hn₁)
          (fun h ↦ witnessList_mono w₀ enum η (le_max_right _ _) δ (hn₂ δ h))⟩
    obtain ⟨N, hN⟩ := hexN M₁ hM₁
    have hLN_inv := witnessList_inv hw₀ enum hηEL hηw₀ N
    have hLN_EL : (listAnd (L N)).IsELPi := listAnd_isELPi hLN_inv.1
    have hM_EL : ∀ γ ∈ M, γ.IsELPi := listAnd_isELPi_iff.mp ((isELPi_neg' _).mp hp.isELPi)
    have himpM := s5Pi_taut_imp' ((listAnd (L N)).and (listAnd M₂)) (listAnd M)
      (by simp [hLN_EL, listAnd_isELPi hM₂EL]) (listAnd_isELPi hM_EL) fun b hb ↦ by
        simp only [evalProp_and, Bool.and_eq_true] at hb
        refine (evalProp_listAnd_eq_true_iff b M).mpr fun γ hγ ↦ ?_
        by_cases hmem : γ ∈ ⋃ n : ℕ, {x | x ∈ L n}
        · exact (evalProp_listAnd_eq_true_iff b (L N)).mp hb.1 γ
            (hN γ (List.mem_filter.mpr ⟨hγ, decide_eq_true hmem⟩))
        · exact (evalProp_listAnd_eq_true_iff b M₂).mp hb.2 γ
            (List.mem_filter.mpr ⟨hγ, decide_eq_true hmem⟩)
    have hneg_imp := s5Pi_mp_taut' ((listAnd M₂).imp (listAnd (L N)).neg)
      (S5PiProvable.imp_trans himpM hp) (by simp [listAnd_isELPi hM₂EL, hLN_EL]) fun b hb ↦ by
        simp only [neg_def, evalProp_imp, evalProp_and, evalProp_bot] at hb ⊢
        cases h1 : (listAnd (L N)).evalProp b <;> cases h2 : (listAnd M₂).evalProp b <;> simp_all
    have hk_imp : S5PiProvable A ((k (listAnd M₂)).imp (k (listAnd (L N)).neg)) :=
      .mp (.necK hneg_imp) (.distK (listAnd_isELPi hM₂EL) (by simp [hLN_EL]))
    have hM₂k_mem : listAnd (M₂.map k) ∈ w₀ := (isS5PiMCS_listAnd_iff hw₀ fun θ hθ ↦ by
      rcases List.mem_map.mp hθ with ⟨δ, hδ, rfl⟩; simp [hM₂EL δ hδ]).mpr fun θ hθ ↦ by
        rcases List.mem_map.mp hθ with ⟨δ, hδ, rfl⟩; exact hM₂ δ hδ
    have hkM₂ : k (listAnd M₂) ∈ w₀ :=
      isS5PiMCS_mp hw₀ hM₂k_mem (isS5PiMCS_mem_of_provable hw₀ (s5Pi_k_listAnd hM₂EL))
    have hkneg : k (listAnd (L N)).neg ∈ w₀ :=
      isS5PiMCS_mp hw₀ hkM₂ (isS5PiMCS_mem_of_provable hw₀ hk_imp)
    exact (isS5PiMCS_neg_iff hw₀
      (by simpa only [isELPi_k', isELPi_neg'] using hLN_EL)).mp hLN_inv.2 hkneg
  obtain ⟨v, hvsub, hvmcs⟩ := exists_isS5PiMCS_of_consistent hcon hEL
  have hvc0 : IsC0Witnessed v := fun p ψ hψ ↦ by
    obtain ⟨n, hn⟩ := enumPair_surjective (p, ψ)
    have hψn : (enum n).2.IsELPi := by dsimp only [enum]; rw [hn]; exact hψ
    obtain ⟨b, hff, hmem⟩ := witnessList_c0_step hw₀ hstrong enum hηEL hηw₀ n hψn
    dsimp only [enum] at hff hmem; rw [hn] at hff hmem
    exact ⟨b, hff, hvsub (Or.inl (Set.mem_iUnion.mpr ⟨n + 1, hmem⟩))⟩
  exact ⟨⟨v, hvmcs, hvc0, fun δ hδ ↦ hvsub (Or.inr hδ)⟩,
    hvsub (Or.inl (Set.mem_iUnion.mpr ⟨0, List.mem_cons_self⟩))⟩

/-- **Main Theorem (`S5PiHenkinModel`)**: Every unprovable $\mathbf{EL\Pi}$-formula `φ₀` over a
countable infinite atom alphabet has a countermodel `(M, D, w)` with `IsAtomicBoolDomain D` and
every atom valuation in `D`. -/
theorem exists_generalCountermodel {A : Type u} [Countable A] [Infinite A]
    {φ₀ : PALKhPiFormula A} (hEL₀ : φ₀.IsELPi) (hnp₀ : ¬ S5PiProvable A φ₀) :
    ∃ (M : EpistemicModel.{u, u} A) (D : Set (Set M.World)) (w : M.World),
      IsAtomicBoolDomain D ∧ (∀ q : A, M.val q ∈ D) ∧ ¬ φ₀.SatisfiesD M D w := by
  obtain ⟨w₀, hw₀, hstrong, hneg⟩ := exists_baseWorld hEL₀ hnp₀
  let hc₀ := isC0Witnessed_of_strong hstrong
  let M₀ := henkinModel w₀ hw₀ hc₀
  let D := henkinDomain w₀ hw₀ hc₀
  let w₀' : M₀.World := ⟨w₀, hw₀, hc₀, fun δ hδ ↦
    isS5PiMCS_mp hw₀ hδ (isS5PiMCS_mem_of_provable hw₀ (.axTK ((isELPi_k' δ).mp (hw₀.2.1 _ hδ))))⟩
  have htruth := henkinTruthLemma hw₀ hc₀
    (fun η hηEL hηw₀ ↦ exists_witnessWorld hw₀ hstrong hηEL hηw₀) φ₀ hEL₀ w₀'
  refine ⟨M₀, D, w₀', isAtomicBoolDomain_henkinDomain hw₀ hc₀, fun q ↦ ⟨q, rfl⟩, fun hsat ↦ ?_⟩
  exact (isS5PiMCS_neg_iff hw₀ hEL₀).mp hneg (htruth.mp hsat)

end SaturationAndCountermodel

end Papers.arxiv_2203_13970
