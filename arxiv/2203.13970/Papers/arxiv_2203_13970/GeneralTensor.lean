module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "An Epistemic Interpretation of Tensor Disjunction",
arXiv:2203.13970 (v1), https://arxiv.org/abs/2203.13970. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2203_13970.ProofSystem
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card

/-!
# General Tensor Disjunction $\otimes_n^k$: Syntax, Resolutions, and Expressivity

Section 5.1 (`\label{sec.gtensor}`) of `arXiv:2203.13970v1`: $\mathbf{PL}^{\otimes_n^k}$
(`PLGenTensorFormula`), $\mathbf{PALKh\Pi G}$ (`PALKhPiGenFormula`), generalized BHK resolutions
(`def.general R`), know-how threshold (`prop.KhTeq`), pointed satisfaction (`def.gt`) and
resolution non-emptiness, schemata $\mathtt{gt}$ and $\mathtt{Khgt}$ (`prop.semantic tensor`),
and $\mathbf{PALKh\Pi G} \equiv \mathbf{PALKh\Pi}$ over infinite atoms (standard Lean axioms).
Note: `valid_kh_genTensor_biimp` makes the standing distinctness of `ps` explicit.
-/

@[expose] public section

namespace Papers.arxiv_2203_13970

universe u w w'

/-! ### Propositional Language $\mathbf{PL}^{\otimes_n^k}$ and Resolutions -/

/-- Propositional formulas with generalized $k$-of-$n$ tensor disjunctions
$\mathbf{PL}^{\otimes_n^k}$ over propositional atoms `P`. -/
inductive PLGenTensorFormula (P : Type u) : Type u where
  /-- Propositional atom `p : P`. -/ | var (p : P) : PLGenTensorFormula P
  /-- Falsum constant $\bot$. -/ | bot : PLGenTensorFormula P
  /-- Conjunction $\alpha \land \beta$. -/ | and (α β : PLGenTensorFormula P) : PLGenTensorFormula P
  /-- Inquisitive disjunction $\alpha \lor \beta$. -/
  | or (α β : PLGenTensorFormula P) : PLGenTensorFormula P
  /-- Implication $\alpha \to \beta$. -/ | imp (α β : PLGenTensorFormula P) : PLGenTensorFormula P
  /-- Generalized $k$-of-$n$ tensor $\otimes_n^k(\alpha_1, \dots, \alpha_n)$ ($n \ge 2$,
  $1 \le k \le n$). -/
  | genTensor (n k : ℕ) (hn : 2 ≤ n) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n)
      (args : Fin n → PLGenTensorFormula P) : PLGenTensorFormula P

namespace PLGenTensorFormula
section Syntax
variable {P : Type u}

/-- Syntactic negation $\neg \alpha := \alpha \to \bot$. -/
def neg (α : PLGenTensorFormula P) : PLGenTensorFormula P := α.imp .bot
/-- Syntactic verum $\top := \bot \to \bot$. -/
def top : PLGenTensorFormula P := (.bot : PLGenTensorFormula P).imp .bot
/-- Syntactic bi-implication $(\alpha \to \beta) \land (\beta \to \alpha)$. -/
def biimp (α β : PLGenTensorFormula P) : PLGenTensorFormula P := (α.imp β).and (β.imp α)
/-- Binary tensor disjunction encoded as $\otimes_2^1(\alpha, \beta)$. -/
def tensor (α β : PLGenTensorFormula P) : PLGenTensorFormula P :=
  genTensor 2 1 (Nat.le_refl 2) (Nat.le_refl 1) (Nat.le_succ 1) ![α, β]

/-- Set of propositional atoms occurring in a $\mathbf{PL}^{\otimes_n^k}$-formula. -/
def varSet : PLGenTensorFormula P → Set P
  | var p => {p} | bot => ∅ | and α β | or α β | imp α β => α.varSet ∪ β.varSet
  | genTensor n _ _ _ _ args => ⋃ i : Fin n, (args i).varSet

/-- Ordered list of propositional atom occurrences in a $\mathbf{PL}^{\otimes_n^k}$-formula. -/
def varList : PLGenTensorFormula P → List P
  | var p => [p] | bot => [] | and α β | or α β | imp α β => α.varList ++ β.varList
  | genTensor n _ _ _ _ args => (List.finRange n).flatMap fun i ↦ (args i).varList

/-- Membership in `varList` coincides with membership in `varSet`. -/
theorem mem_varList_iff {α : PLGenTensorFormula P} {p : P} : p ∈ α.varList ↔ p ∈ α.varSet := by
  induction α with
  | var _ | bot => simp [varList, varSet]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [varList, varSet, ih₁, ih₂]
  | genTensor _ _ _ _ _ _ ih => simp [varList, varSet, ih]

/-- Syntactic embedding of $\mathbf{PL}^\otimes$ into $\mathbf{PL}^{\otimes_n^k}$. -/
def ofPLTensor : PLTensorFormula P → PLGenTensorFormula P
  | .var p => .var p | .bot => .bot | .and α β => (ofPLTensor α).and (ofPLTensor β)
  | .or α β => (ofPLTensor α).or (ofPLTensor β) | .imp α β => (ofPLTensor α).imp (ofPLTensor β)
  | .tensor α β => (ofPLTensor α).tensor (ofPLTensor β)

end Syntax

section Resolutions
variable {P : Type u}

/-- Generalized BHK resolution space $\mathcal{S}(\alpha)$ (`def.general R`). -/
def ResolutionSpace : PLGenTensorFormula P → Type u
  | var _ | bot => PUnit.{u + 1} | or α β => α.ResolutionSpace ⊕ β.ResolutionSpace
  | and α β => α.ResolutionSpace × β.ResolutionSpace
  | imp α β => α.ResolutionSpace → β.ResolutionSpace
  | genTensor n _ _ _ _ args => ∀ i : Fin n, (args i).ResolutionSpace

/-- Canonical witness element in `α.ResolutionSpace`. -/
def defaultResolution : (α : PLGenTensorFormula P) → α.ResolutionSpace
  | var _ | bot => PUnit.unit | or α _ => Sum.inl α.defaultResolution
  | and α β => (α.defaultResolution, β.defaultResolution)
  | imp _ β => fun _ ↦ β.defaultResolution
  | genTensor _ _ _ _ _ args => fun i ↦ (args i).defaultResolution

/-- Every resolution space `α.ResolutionSpace` is non-empty. -/
instance instNonemptyResolutionSpace (α : PLGenTensorFormula P) : Nonempty α.ResolutionSpace :=
  ⟨α.defaultResolution⟩

/-- Actual resolutions $\mathcal{R}_{\mathcal{M}}(x, \alpha) \subseteq \mathcal{S}(\alpha)$
(`def.general R`). -/
noncomputable def resolution (M : EpistemicModel.{u, w} P) (x : M.World) :
    (α : PLGenTensorFormula P) → Set α.ResolutionSpace
  | var p => {_r | x ∈ M.val p} | bot => ∅
  | or α β => (Sum.inl '' α.resolution M x) ∪ (Sum.inr '' β.resolution M x)
  | and α β => α.resolution M x ×ˢ β.resolution M x
  | imp α β => {f | Set.MapsTo f (α.resolution M x) (β.resolution M x)}
  | genTensor n m _ _ _ args => {r | m ≤ {i : Fin n | r i ∈ (args i).resolution M x}.ncard}

@[simp] lemma resolution_or (M : EpistemicModel.{u, w} P) (x : M.World)
    (α β : PLGenTensorFormula P) :
    (α.or β).resolution M x = (Sum.inl '' α.resolution M x) ∪ (Sum.inr '' β.resolution M x) := rfl
@[simp] lemma resolution_and (M : EpistemicModel.{u, w} P) (x : M.World)
    (α β : PLGenTensorFormula P) :
    (α.and β).resolution M x = α.resolution M x ×ˢ β.resolution M x := rfl
@[simp] lemma resolution_imp (M : EpistemicModel.{u, w} P) (x : M.World)
    (α β : PLGenTensorFormula P) :
    (α.imp β).resolution M x = {f | Set.MapsTo f (α.resolution M x) (β.resolution M x)} := rfl
@[simp] lemma resolution_genTensor (M : EpistemicModel.{u, w} P) (x : M.World)
    (n m : ℕ) (hn : 2 ≤ n) (hk₁ : 1 ≤ m) (hk₂ : m ≤ n) (args : Fin n → PLGenTensorFormula P) :
    (genTensor n m hn hk₁ hk₂ args).resolution M x =
      {r | m ≤ {i : Fin n | r i ∈ (args i).resolution M x}.ncard} := rfl

private lemma ncard_le_iff_exists_finset_card {n m : ℕ} (S : Set (Fin n)) :
    m ≤ S.ncard ↔ ∃ I : Finset (Fin n), I.card = m ∧ ∀ i ∈ I, i ∈ S := by
  refine ⟨fun hm ↦ ?_, fun ⟨I, hIc, hI⟩ ↦ ?_⟩
  · have hfin : S.Finite := Set.toFinite S; rw [Set.ncard_eq_toFinset_card S hfin] at hm
    obtain ⟨I, hIS, hIc⟩ := Finset.exists_subset_card_eq hm
    exact ⟨I, hIc, fun i hi ↦ hfin.mem_toFinset.mp (hIS hi)⟩
  · rw [← hIc, ← Set.ncard_coe_finset I]; exact Set.ncard_le_ncard hI (Set.toFinite S)

/-- Characterization of `genTensor` resolution membership via an `m`-element index finset. -/
theorem mem_resolution_genTensor_iff_exists (M : EpistemicModel.{u, w} P) (x : M.World)
    {n m : ℕ} (hn : 2 ≤ n) (hk₁ : 1 ≤ m) (hk₂ : m ≤ n) (args : Fin n → PLGenTensorFormula P)
    (r : (genTensor n m hn hk₁ hk₂ args).ResolutionSpace) :
    r ∈ (genTensor n m hn hk₁ hk₂ args).resolution M x ↔
      ∃ I : Finset (Fin n), I.card = m ∧ ∀ i ∈ I, r i ∈ (args i).resolution M x :=
  ncard_le_iff_exists_finset_card {i : Fin n | r i ∈ (args i).resolution M x}

/-- Uniform resolutions $\mathcal{R}_{\mathcal{M}}(U, \alpha) = \bigcap_{x \in U}
\mathcal{R}_{\mathcal{M}}(x, \alpha)$ across a set of worlds `U`. -/
noncomputable def stateResolution (M : EpistemicModel.{u, w} P) (U : Set M.World)
    (α : PLGenTensorFormula P) : Set α.ResolutionSpace := ⋂ x ∈ U, α.resolution M x

@[simp] lemma mem_stateResolution_iff (M : EpistemicModel.{u, w} P) (U : Set M.World)
    (α : PLGenTensorFormula P) (r : α.ResolutionSpace) :
    r ∈ α.stateResolution M U ↔ ∀ x ∈ U, r ∈ α.resolution M x := by simp [stateResolution]

/-- Resolution invariance: agreement on `α.varSet` implies identical actual resolutions. -/
theorem resolution_eq_of_forall_mem_varSet {M : EpistemicModel.{u, w} P}
    {N : EpistemicModel.{u, w'} P} {x : M.World} {y : N.World} {α : PLGenTensorFormula P}
    (h : ∀ p ∈ α.varSet, x ∈ M.val p ↔ y ∈ N.val p) : α.resolution M x = α.resolution N y := by
  induction α with
  | var p => ext r; simp [resolution, h p (Set.mem_singleton p)]
  | bot => rfl
  | and _ _ ih₁ ih₂ =>
    rw [resolution_and, resolution_and, ih₁ fun p hp ↦ h p (Or.inl hp),
      ih₂ fun p hp ↦ h p (Or.inr hp)]
  | or _ _ ih₁ ih₂ =>
    rw [resolution_or, resolution_or, ih₁ fun p hp ↦ h p (Or.inl hp),
      ih₂ fun p hp ↦ h p (Or.inr hp)]
  | imp _ _ ih₁ ih₂ =>
    rw [resolution_imp, resolution_imp, ih₁ fun p hp ↦ h p (Or.inl hp),
      ih₂ fun p hp ↦ h p (Or.inr hp)]
  | genTensor n _ _ _ _ args ih =>
    have hres : ∀ i : Fin n, (args i).resolution M x = (args i).resolution N y :=
      fun i ↦ ih i fun p hp ↦ h p (Set.mem_iUnion.mpr ⟨i, hp⟩)
    ext r; simp only [resolution_genTensor, Set.mem_ofPred_eq]; simp_rw [hres]

/-- Restricting a model preserves `α.resolution` at every world of the submodel. -/
@[simp] theorem resolution_restrict (M : EpistemicModel.{u, w} P) {X : Set M.World}
    (hX : X.Nonempty) (x : (M.restrict X hX).World) (α : PLGenTensorFormula P) :
    α.resolution (M.restrict X hX) x = α.resolution M x.1 :=
  resolution_eq_of_forall_mem_varSet fun _ _ ↦ Iff.rfl

/-- Canonical equivalence between the resolution spaces of `α : PLTensorFormula P` and its
embedding `ofPLTensor α : PLGenTensorFormula P`. -/
def ofPLTensorResolutionEquiv :
    (α : PLTensorFormula P) → α.ResolutionSpace ≃ (ofPLTensor α).ResolutionSpace
  | .var _ | .bot => Equiv.refl _
  | .and α β => Equiv.prodCongr (ofPLTensorResolutionEquiv α) (ofPLTensorResolutionEquiv β)
  | .or α β => Equiv.sumCongr (ofPLTensorResolutionEquiv α) (ofPLTensorResolutionEquiv β)
  | .imp α β => Equiv.arrowCongr (ofPLTensorResolutionEquiv α) (ofPLTensorResolutionEquiv β)
  | .tensor α β =>
      let e₁ := ofPLTensorResolutionEquiv α; let e₂ := ofPLTensorResolutionEquiv β
      { toFun := fun ⟨a, b⟩ ↦ Fin.cases (e₁ a) (Fin.cases (e₂ b) finZeroElim)
        invFun := fun r ↦ (e₁.symm (r 0), e₂.symm (r 1))
        left_inv := fun ⟨a, b⟩ ↦ Prod.ext (e₁.symm_apply_apply a) (e₂.symm_apply_apply b)
        right_inv := fun r ↦ funext fun i ↦ by
          fin_cases i; exacts [e₁.apply_symm_apply (r 0), e₂.apply_symm_apply (r 1)] }

private lemma mem_inl_image_union {A B : Type*} (S : Set A) (T : Set B) (a : A) :
    Sum.inl a ∈ (Sum.inl '' S) ∪ (Sum.inr '' T) ↔ a ∈ S :=
  ⟨fun h ↦ h.elim (fun ⟨_, hu, heq⟩ ↦ Sum.inl.inj heq ▸ hu) (fun ⟨_, _, heq⟩ ↦ by cases heq),
    fun ha ↦ Or.inl ⟨a, ha, rfl⟩⟩

private lemma mem_inr_image_union {A B : Type*} (S : Set A) (T : Set B) (b : B) :
    Sum.inr b ∈ (Sum.inl '' S) ∪ (Sum.inr '' T) ↔ b ∈ T :=
  ⟨fun h ↦ h.elim (fun ⟨_, _, heq⟩ ↦ by cases heq) (fun ⟨_, hv, heq⟩ ↦ Sum.inr.inj heq ▸ hv),
    fun hb ↦ Or.inr ⟨b, hb, rfl⟩⟩

/-- `ofPLTensorResolutionEquiv` preserves actual resolution membership at every world. -/
theorem mem_resolution_ofPLTensor_iff (M : EpistemicModel.{u, w} P) (x : M.World)
    (α : PLTensorFormula P) (r : α.ResolutionSpace) :
    ofPLTensorResolutionEquiv α r ∈ (ofPLTensor α).resolution M x ↔ r ∈ α.resolution M x := by
  induction α generalizing x with
  | var _ => rfl | bot => exact Iff.rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ x r.1) (ih₂ x r.2)
  | or α β ih₁ ih₂ =>
    cases r with
    | inl a =>
      change Sum.inl (ofPLTensorResolutionEquiv α a) ∈
          (Sum.inl '' (ofPLTensor α).resolution M x) ∪
          (Sum.inr '' (ofPLTensor β).resolution M x) ↔
        Sum.inl a ∈ (Sum.inl '' α.resolution M x) ∪ (Sum.inr '' β.resolution M x)
      rw [mem_inl_image_union, mem_inl_image_union, ih₁ x a]
    | inr b =>
      change Sum.inr (ofPLTensorResolutionEquiv β b) ∈
          (Sum.inl '' (ofPLTensor α).resolution M x) ∪
          (Sum.inr '' (ofPLTensor β).resolution M x) ↔
        Sum.inr b ∈ (Sum.inl '' α.resolution M x) ∪ (Sum.inr '' β.resolution M x)
      rw [mem_inr_image_union, mem_inr_image_union, ih₂ x b]
  | imp α β ih₁ ih₂ =>
    rw [PLTensorFormula.resolution_imp]
    change Set.MapsTo (fun y ↦ ofPLTensorResolutionEquiv β
        (r ((ofPLTensorResolutionEquiv α).symm y)))
        ((ofPLTensor α).resolution M x) ((ofPLTensor β).resolution M x) ↔
      Set.MapsTo r (α.resolution M x) (β.resolution M x)
    refine ⟨fun h a ha ↦ ?_, fun h y hy ↦ ?_⟩
    · have ha' := h ((ih₁ x a).mpr ha); dsimp only at ha'
      rw [Equiv.symm_apply_apply] at ha'; exact (ih₂ x _).mp ha'
    · exact (ih₂ x _).mpr (h ((ih₁ x _).mp (by simpa only [Equiv.apply_symm_apply] using hy)))
  | tensor α β ih₁ ih₂ =>
    rcases r with ⟨a, b⟩; rw [PLTensorFormula.resolution_tensor]
    have hmem := mem_resolution_genTensor_iff_exists M x (Nat.le_refl 2) (Nat.le_refl 1)
      (Nat.le_succ 1) ![ofPLTensor α, ofPLTensor β] (ofPLTensorResolutionEquiv (α.tensor β) (a, b))
    change _ ∈ (genTensor 2 1 (Nat.le_refl 2) (Nat.le_refl 1) (Nat.le_succ 1)
        ![ofPLTensor α, ofPLTensor β]).resolution M x ↔ _
    rw [hmem]; refine ⟨fun ⟨I, hIc, hI⟩ ↦ ?_, fun h ↦ h.elim
      (fun ⟨ha, _⟩ ↦ ⟨{0}, Finset.card_singleton 0, fun _ hi ↦ by
        rw [Finset.mem_singleton.mp hi]; exact (ih₁ x a).mpr ha⟩)
      (fun ⟨_, hb⟩ ↦ ⟨{1}, Finset.card_singleton 1, fun _ hi ↦ by
        rw [Finset.mem_singleton.mp hi]; exact (ih₂ x b).mpr hb⟩)⟩
    rcases Finset.card_eq_one.mp hIc with ⟨i, rfl⟩; fin_cases i
    · exact Or.inl ⟨(ih₁ x a).mp (hI 0 (by simp)), trivial⟩
    · exact Or.inr ⟨trivial, (ih₂ x b).mp (hI 1 (by simp))⟩

end Resolutions
end PLGenTensorFormula

namespace EpistemicModel
section UpdateFin
variable {P : Type u}

/-- Recursive valuation helper for `EpistemicModel.updateFin`. -/
def updateFinVal {W : Type w} (val : P → Set W) :
    {n : ℕ} → (ps : Fin n → P) → (Us : Fin n → Set W) → P → Set W
  | 0, _, _ => val
  | _ + 1, ps, Us =>
      updateFinVal (fun q ↦ {v | (q = ps 0 ∧ v ∈ Us 0) ∨ (q ≠ ps 0 ∧ v ∈ val q)})
        (Fin.tail ps) (Fin.tail Us)

private lemma updateFinVal_of_notMem {W : Type w} (val : P → Set W) {n : ℕ}
    (ps : Fin n → P) (Us : Fin n → Set W) {q : P} (hq : ∀ i : Fin n, q ≠ ps i) :
    updateFinVal val ps Us q = val q := by
  induction n generalizing val with
  | zero => rfl
  | succ _ ih =>
    dsimp only [updateFinVal]; rw [ih _ (Fin.tail ps) (Fin.tail Us) (fun j ↦ hq j.succ)]
    ext v; simp [hq 0]

private lemma updateFinVal_apply {W : Type w} (val : P → Set W) {n : ℕ}
    {ps : Fin n → P} (hinj : Function.Injective ps) (Us : Fin n → Set W) (i : Fin n) :
    updateFinVal val ps Us (ps i) = Us i := by
  induction n generalizing val with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    dsimp only [updateFinVal]; refine Fin.cases ?_ (fun j ↦ ih _ (hinj.comp (Fin.succ_injective m))
      (Fin.tail Us) j) i
    rw [updateFinVal_of_notMem _ (Fin.tail ps) (Fin.tail Us)
      fun j h ↦ Fin.succ_ne_zero j (hinj h).symm]; ext v; simp

/-- Simultaneous valuation update $\mathcal{M}[\bar{p} \mapsto \bar{U}]$. -/
def updateFin (M : EpistemicModel.{u, w} P) {n : ℕ}
    (ps : Fin n → P) (Us : Fin n → Set M.World) : EpistemicModel.{u, w} P where
  World := M.World; nonempty := M.nonempty; val := updateFinVal M.val ps Us

lemma updateFinVal_succ (M : EpistemicModel.{u, w} P) {n : ℕ}
    (ps : Fin (n + 1) → P) (Us : Fin (n + 1) → Set M.World) :
    (M.updateFin ps Us).val =
      ((M.update (ps 0) (Us 0)).updateFin (Fin.tail ps) (Fin.tail Us)).val := rfl

/-- Updating along `ps` leaves any atom `q ∉ Set.range ps` unchanged. -/
theorem updateFin_val_of_notMem (M : EpistemicModel.{u, w} P) {n : ℕ}
    (ps : Fin n → P) (Us : Fin n → Set M.World) {q : P} (hq : ∀ i : Fin n, q ≠ ps i) :
    (M.updateFin ps Us).val q = M.val q := updateFinVal_of_notMem M.val ps Us hq

/-- For an injective tuple `ps`, `M.updateFin ps Us` assigns `Us i` to `ps i`. -/
theorem updateFin_val_apply (M : EpistemicModel.{u, w} P) {n : ℕ}
    {ps : Fin n → P} (hinj : Function.Injective ps) (Us : Fin n → Set M.World) (i : Fin n) :
    (M.updateFin ps Us).val (ps i) = Us i := updateFinVal_apply M.val hinj Us i

end UpdateFin
end EpistemicModel

/-! ### Dynamic Epistemic Language $\mathbf{PALKh\Pi G}$ and Pointed Semantics -/

/-- Formulas of Public Announcement Logic with Know-How, Propositional Quantifiers, and
Generalized Tensors $\mathbf{PALKh\Pi G}$ over propositional atoms `P`. -/
inductive PALKhPiGenFormula (P : Type u) : Type u where
  /-- Propositional atom `p : P`. -/ | var (p : P) : PALKhPiGenFormula P
  /-- Falsum constant $\bot$. -/ | bot : PALKhPiGenFormula P
  /-- Conjunction $\varphi \land \psi$. -/ | and (φ ψ : PALKhPiGenFormula P) : PALKhPiGenFormula P
  /-- Disjunction $\varphi \lor \psi$. -/ | or (φ ψ : PALKhPiGenFormula P) : PALKhPiGenFormula P
  /-- Implication $\varphi \to \psi$. -/ | imp (φ ψ : PALKhPiGenFormula P) : PALKhPiGenFormula P
  /-- Generalized tensor $\otimes_n^k(\varphi_1, \dots, \varphi_n)$ ($n \ge 2$, $1 \le k \le n$). -/
  | genTensor (n k : ℕ) (hn : 2 ≤ n) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n)
      (args : Fin n → PALKhPiGenFormula P) : PALKhPiGenFormula P
  /-- Know-that epistemic modality $\mathsf{K} \varphi$. -/
  | k (φ : PALKhPiGenFormula P) : PALKhPiGenFormula P
  /-- Know-how modality $\mathsf{Kh}\, \alpha$ ($\alpha \in \mathbf{PL}^{\otimes_n^k}$). -/
  | kh (α : PLGenTensorFormula P) : PALKhPiGenFormula P
  /-- Universal propositional quantifier $\forall p\, \varphi$. -/
  | all (p : P) (φ : PALKhPiGenFormula P) : PALKhPiGenFormula P
  /-- Public announcement modality $[\psi]\varphi$. -/
  | announce (ψ φ : PALKhPiGenFormula P) : PALKhPiGenFormula P

namespace PALKhPiGenFormula
section Syntax
variable {P : Type u}

/-- Classical negation $\neg \varphi := \varphi \to \bot$. -/
def neg (φ : PALKhPiGenFormula P) : PALKhPiGenFormula P := φ.imp .bot
/-- Classical verum $\top := \bot \to \bot$. -/
def top : PALKhPiGenFormula P := (.bot : PALKhPiGenFormula P).imp .bot
/-- Bi-implication $\varphi \leftrightarrow \psi := (\varphi \to \psi) \land (\psi \to \varphi)$. -/
def biimp (φ ψ : PALKhPiGenFormula P) : PALKhPiGenFormula P := (φ.imp ψ).and (ψ.imp φ)
/-- Existential propositional quantifier $\exists p\, \varphi := \neg \forall p\, \neg \varphi$. -/
def ex (p : P) (φ : PALKhPiGenFormula P) : PALKhPiGenFormula P := (all p φ.neg).neg
/-- Binary tensor encoded as $\otimes_2^1(\varphi, \psi)$. -/
def tensor (φ ψ : PALKhPiGenFormula P) : PALKhPiGenFormula P :=
  genTensor 2 1 (Nat.le_refl 2) (Nat.le_refl 1) (Nat.le_succ 1) ![φ, ψ]

/-- Syntactic embedding of $\mathbf{PL}^{\otimes_n^k}$ into $\mathbf{PALKh\Pi G}$. -/
def ofPL : PLGenTensorFormula P → PALKhPiGenFormula P
  | .var p => .var p | .bot => .bot | .and α β => (ofPL α).and (ofPL β)
  | .or α β => (ofPL α).or (ofPL β) | .imp α β => (ofPL α).imp (ofPL β)
  | .genTensor n m hn hk₁ hk₂ args => .genTensor n m hn hk₁ hk₂ fun i ↦ ofPL (args i)

/-- Syntactic embedding of $\mathbf{PALKh\Pi}$ into $\mathbf{PALKh\Pi G}$. -/
def ofPALKhPi : PALKhPiFormula P → PALKhPiGenFormula P
  | .var p => .var p | .bot => .bot | .and φ ψ => (ofPALKhPi φ).and (ofPALKhPi ψ)
  | .or φ ψ => (ofPALKhPi φ).or (ofPALKhPi ψ)
  | .tensor φ ψ => (ofPALKhPi φ).tensor (ofPALKhPi ψ)
  | .imp φ ψ => (ofPALKhPi φ).imp (ofPALKhPi ψ) | .k φ => .k (ofPALKhPi φ)
  | .kh α => .kh (PLGenTensorFormula.ofPLTensor α) | .all p φ => .all p (ofPALKhPi φ)
  | .announce ψ φ => .announce (ofPALKhPi ψ) (ofPALKhPi φ)

/-- Free occurrence predicate: `φ.IsFreeIn p` holds when atom `p` occurs free in `φ`. -/
def IsFreeIn : PALKhPiGenFormula P → P → Prop
  | var q, p => p = q | bot, _ => False | k φ, p => φ.IsFreeIn p | kh α, p => p ∈ α.varSet
  | all q φ, p => p ≠ q ∧ φ.IsFreeIn p
  | and φ ψ, p | or φ ψ, p | imp φ ψ, p | announce φ ψ, p => φ.IsFreeIn p ∨ ψ.IsFreeIn p
  | genTensor n _ _ _ _ args, p => ∃ i : Fin n, (args i).IsFreeIn p

/-- Finite conjunction over a list of $\mathbf{PALKh\Pi G}$-formulas. -/
def listAnd : List (PALKhPiGenFormula P) → PALKhPiGenFormula P
  | [] => top | φ :: fs => φ.and (listAnd fs)
/-- Finite disjunction over a list of $\mathbf{PALKh\Pi G}$-formulas. -/
def listOr : List (PALKhPiGenFormula P) → PALKhPiGenFormula P
  | [] => bot | φ :: fs => φ.or (listOr fs)
/-- Finite conjunction $\bigwedge_{i=1}^n \varphi_i$ indexed by `Fin n`. -/
def finAnd {n : ℕ} (fs : Fin n → PALKhPiGenFormula P) : PALKhPiGenFormula P :=
  listAnd (List.ofFn fs)
/-- Iterated existential quantification $\exists p_1 \cdots \exists p_n\,\varphi$. -/
def exFin {n : ℕ} (ps : Fin n → P) (φ : PALKhPiGenFormula P) : PALKhPiGenFormula P :=
  (List.ofFn ps).foldr ex φ
/-- Syntactic expansion $\bigvee_{I \subseteq [n], |I|=k} \bigwedge_{i \in I} \varphi_i$. -/
noncomputable def genTensorExpand {n : ℕ} (args : Fin n → PALKhPiGenFormula P) (m : ℕ) :
    PALKhPiGenFormula P :=
  listOr (((Finset.univ : Finset (Fin n)).powersetCard m).toList.map fun I ↦
    listAnd (I.toList.map args))

end Syntax

section Semantics
variable {P : Type u}

/-- Pointed satisfaction relation $\mathcal{M}, x \vDash \varphi$ for $\mathbf{PALKh\Pi G}$. -/
def Satisfies : ∀ (M : EpistemicModel.{u, w} P), M.World → PALKhPiGenFormula P → Prop
  | M, x, .var p => x ∈ M.val p | _, _, .bot => False
  | M, x, .and φ ψ => Satisfies M x φ ∧ Satisfies M x ψ
  | M, x, .or φ ψ => Satisfies M x φ ∨ Satisfies M x ψ
  | M, x, .imp φ ψ => Satisfies M x φ → Satisfies M x ψ
  | M, x, .genTensor n m _ _ _ args =>
      ∃ I : Finset (Fin n), I.card = m ∧ ∀ i ∈ I, Satisfies M x (args i)
  | M, _, .k φ => ∀ v : M.World, Satisfies M v φ
  | M, _, .kh α => ∃ r : α.ResolutionSpace, ∀ v : M.World, r ∈ α.resolution M v
  | M, x, .all p φ => ∀ U : Set M.World, Satisfies (M.update p U) x φ
  | M, x, .announce ψ φ =>
      ∀ h : Satisfies M x ψ, Satisfies (M.restrict {v | Satisfies M v ψ} ⟨x, h⟩) ⟨x, h⟩ φ

section SatisfiesSimp
variable (M : EpistemicModel.{u, w} P) (x : M.World)
@[simp] lemma satisfies_var (p : P) : (var p).Satisfies M x ↔ x ∈ M.val p := Iff.rfl
@[simp] lemma satisfies_bot : (bot : PALKhPiGenFormula P).Satisfies M x ↔ False := Iff.rfl
@[simp] lemma satisfies_and (φ ψ : PALKhPiGenFormula P) :
    (φ.and ψ).Satisfies M x ↔ φ.Satisfies M x ∧ ψ.Satisfies M x := Iff.rfl
@[simp] lemma satisfies_or (φ ψ : PALKhPiGenFormula P) :
    (φ.or ψ).Satisfies M x ↔ φ.Satisfies M x ∨ ψ.Satisfies M x := Iff.rfl
@[simp] lemma satisfies_imp (φ ψ : PALKhPiGenFormula P) :
    (φ.imp ψ).Satisfies M x ↔ (φ.Satisfies M x → ψ.Satisfies M x) := Iff.rfl
@[simp] lemma satisfies_genTensor (n m : ℕ) (hn : 2 ≤ n) (hk₁ : 1 ≤ m) (hk₂ : m ≤ n)
    (args : Fin n → PALKhPiGenFormula P) :
    (genTensor n m hn hk₁ hk₂ args).Satisfies M x ↔
      ∃ I : Finset (Fin n), I.card = m ∧ ∀ i ∈ I, (args i).Satisfies M x := Iff.rfl
@[simp] lemma satisfies_k (φ : PALKhPiGenFormula P) :
    (k φ).Satisfies M x ↔ ∀ v : M.World, φ.Satisfies M v := Iff.rfl
@[simp] lemma satisfies_kh (α : PLGenTensorFormula P) :
    (kh α).Satisfies M x ↔ ∃ r : α.ResolutionSpace, ∀ v : M.World, r ∈ α.resolution M v := Iff.rfl
@[simp] lemma satisfies_all (p : P) (φ : PALKhPiGenFormula P) :
    (all p φ).Satisfies M x ↔ ∀ U : Set M.World, φ.Satisfies (M.update p U) x := Iff.rfl
@[simp] lemma satisfies_announce (ψ φ : PALKhPiGenFormula P) :
    (announce ψ φ).Satisfies M x ↔
      ∀ h : ψ.Satisfies M x,
        φ.Satisfies (M.restrict {v | ψ.Satisfies M v} ⟨x, h⟩) ⟨x, h⟩ := Iff.rfl
@[simp] lemma satisfies_neg (φ : PALKhPiGenFormula P) :
    φ.neg.Satisfies M x ↔ ¬ φ.Satisfies M x := Iff.rfl
@[simp] lemma satisfies_top : (top : PALKhPiGenFormula P).Satisfies M x ↔ True := by simp [top]
@[simp] lemma satisfies_biimp (φ ψ : PALKhPiGenFormula P) :
    (φ.biimp ψ).Satisfies M x ↔ (φ.Satisfies M x ↔ ψ.Satisfies M x) := by
  simp [biimp, iff_iff_implies_and_implies]
/-- Pointed bi-implication satisfaction equivalence. -/
lemma Satisfies.biimp {M : EpistemicModel.{u, w} P} {x : M.World} {φ ψ : PALKhPiGenFormula P} :
    (φ.biimp ψ).Satisfies M x ↔ (φ.Satisfies M x ↔ ψ.Satisfies M x) := satisfies_biimp M x φ ψ
@[simp] lemma satisfies_ex (p : P) (φ : PALKhPiGenFormula P) :
    (ex p φ).Satisfies M x ↔ ∃ U : Set M.World, φ.Satisfies (M.update p U) x := by
  rw [ex, satisfies_neg, satisfies_all]
  exact ⟨fun h ↦ by by_contra hex; exact h fun U hφ ↦ hex ⟨U, hφ⟩, fun ⟨_, hU⟩ hall ↦ hall _ hU⟩
@[simp] lemma satisfies_tensor (φ ψ : PALKhPiGenFormula P) :
    (φ.tensor ψ).Satisfies M x ↔ φ.Satisfies M x ∨ ψ.Satisfies M x := by
  rw [tensor, satisfies_genTensor]; refine ⟨fun ⟨I, hIc, hI⟩ ↦ ?_, fun h ↦ h.elim
    (fun hφ ↦ ⟨{0}, Finset.card_singleton 0,
      fun _ hi ↦ by rw [Finset.mem_singleton.mp hi]; exact hφ⟩)
    (fun hψ ↦ ⟨{1}, Finset.card_singleton 1,
      fun _ hi ↦ by rw [Finset.mem_singleton.mp hi]; exact hψ⟩)⟩
  rcases Finset.card_eq_one.mp hIc with ⟨i, rfl⟩; fin_cases i
  · exact Or.inl (hI 0 (Finset.mem_singleton_self 0))
  · exact Or.inr (hI 1 (Finset.mem_singleton_self 1))
@[simp] lemma satisfies_listAnd (l : List (PALKhPiGenFormula P)) :
    (listAnd l).Satisfies M x ↔ ∀ φ ∈ l, φ.Satisfies M x := by
  induction l with | nil => simp [listAnd] | cons _ _ ih => simp [listAnd, ih]
@[simp] lemma satisfies_listOr (l : List (PALKhPiGenFormula P)) :
    (listOr l).Satisfies M x ↔ ∃ φ ∈ l, φ.Satisfies M x := by
  induction l with | nil => simp [listOr] | cons _ _ ih => simp [listOr, ih]
@[simp] lemma satisfies_finAnd {n : ℕ} (fs : Fin n → PALKhPiGenFormula P) :
    (finAnd fs).Satisfies M x ↔ ∀ i : Fin n, (fs i).Satisfies M x := by simp [finAnd]
@[simp] lemma satisfies_genTensorExpand {n : ℕ} (args : Fin n → PALKhPiGenFormula P) (m : ℕ) :
    (genTensorExpand args m).Satisfies M x ↔
      ∃ I : Finset (Fin n), I.card = m ∧ ∀ i ∈ I, (args i).Satisfies M x := by
  simp [genTensorExpand]
end SatisfiesSimp

/-- Global validity $\vDash \varphi$ across all pointed epistemic models of world universe `w`. -/
def Valid {P : Type u} (φ : PALKhPiGenFormula P) : Prop :=
  ∀ (M : EpistemicModel.{u, w} P) (x : M.World), φ.Satisfies M x

/-- Isomorphism and valuation-agreement invariance of `Satisfies`. -/
theorem satisfies_iff_of_equiv {M₁ : EpistemicModel.{u, w} P} {M₂ : EpistemicModel.{u, w'} P}
    (e : M₁.World ≃ M₂.World) {φ : PALKhPiGenFormula P}
    (h : ∀ p, φ.IsFreeIn p → ∀ v : M₁.World, v ∈ M₁.val p ↔ e v ∈ M₂.val p)
    (x : M₁.World) : φ.Satisfies M₁ x ↔ φ.Satisfies M₂ (e x) := by
  induction φ generalizing M₁ M₂ with
  | var p => exact h p rfl x
  | bot => rfl
  | and _ _ ih₁ ih₂ =>
    exact and_congr (ih₁ e (fun p hp ↦ h p (Or.inl hp)) x) (ih₂ e (fun p hp ↦ h p (Or.inr hp)) x)
  | or _ _ ih₁ ih₂ =>
    exact or_congr (ih₁ e (fun p hp ↦ h p (Or.inl hp)) x) (ih₂ e (fun p hp ↦ h p (Or.inr hp)) x)
  | imp _ _ ih₁ ih₂ =>
    exact imp_congr (ih₁ e (fun p hp ↦ h p (Or.inl hp)) x) (ih₂ e (fun p hp ↦ h p (Or.inr hp)) x)
  | genTensor _ _ _ _ _ _ ih =>
    simp only [satisfies_genTensor]
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦
      forall₂_congr fun i _ ↦ ih i e (fun p hp ↦ h p ⟨i, hp⟩) x
  | k _ ih => exact e.forall_congr fun v ↦ ih e h v
  | kh α =>
    refine exists_congr fun _ ↦ e.forall_congr fun v ↦ ?_
    rw [PLGenTensorFormula.resolution_eq_of_forall_mem_varSet (N := M₂) (y := e v)
      fun p hp ↦ h p hp v]
  | all q φ ih =>
    have hup : ∀ (U₁ : Set M₁.World) (U₂ : Set M₂.World), (∀ v, v ∈ U₁ ↔ e v ∈ U₂) →
        ∀ p, φ.IsFreeIn p → ∀ v : (M₁.update q U₁).World,
          v ∈ (M₁.update q U₁).val p ↔ e v ∈ (M₂.update q U₂).val p := by
      intro U₁ U₂ hU p hp v; by_cases hpq : p = q
      · subst hpq; rw [EpistemicModel.update_val_self, EpistemicModel.update_val_self]; exact hU v
      · rw [EpistemicModel.update_val_of_ne _ _ hpq, EpistemicModel.update_val_of_ne _ _ hpq]
        exact h p ⟨hpq, hp⟩ v
    simp only [satisfies_all]
    exact ⟨fun h₁ U₂ ↦ (ih (M₁ := M₁.update q (e ⁻¹' U₂)) (M₂ := M₂.update q U₂) e
        (hup _ U₂ fun _ ↦ Iff.rfl) x).mp (h₁ (e ⁻¹' U₂)),
      fun h₂ U₁ ↦ (ih (M₁ := M₁.update q U₁) (M₂ := M₂.update q (e.symm ⁻¹' U₁)) e
        (hup U₁ (e.symm ⁻¹' U₁) fun v ↦ by simp) x).mpr (h₂ (e.symm ⁻¹' U₁))⟩
  | announce ψ φ ih₁ ih₂ =>
    have hψ : ∀ v : M₁.World, ψ.Satisfies M₁ v ↔ ψ.Satisfies M₂ (e v) :=
      fun v ↦ ih₁ e (fun p hp ↦ h p (Or.inl hp)) v
    simp only [satisfies_announce]; exact ⟨fun h₁ hx₂ ↦
        have hx₁ := (hψ x).mpr hx₂
        (ih₂ (M₁ := M₁.restrict _ ⟨x, hx₁⟩) (M₂ := M₂.restrict _ ⟨e x, hx₂⟩)
          (Equiv.subtypeEquiv e hψ) (fun p hp v ↦ h p (Or.inr hp) v.1) ⟨x, hx₁⟩).mp (h₁ hx₁),
      fun h₂ hx₁ ↦
        have hx₂ := (hψ x).mp hx₁
        (ih₂ (M₁ := M₁.restrict _ ⟨x, hx₁⟩) (M₂ := M₂.restrict _ ⟨e x, hx₂⟩)
          (Equiv.subtypeEquiv e hψ) (fun p hp v ↦ h p (Or.inr hp) v.1) ⟨x, hx₁⟩).mpr (h₂ hx₂)⟩

/-- Updating an atom not occurring free in `φ` preserves satisfaction of `φ`. -/
theorem satisfies_update_of_not_isFreeIn {M : EpistemicModel.{u, w} P} {p : P}
    {U : Set M.World} {x : M.World} {φ : PALKhPiGenFormula P} (hp : ¬ φ.IsFreeIn p) :
    φ.Satisfies (M.update p U) x ↔ φ.Satisfies M x :=
  satisfies_iff_of_equiv (M₁ := M.update p U) (M₂ := M) (Equiv.refl M.World)
    (fun q hq _ ↦ by
      have hqp : q ≠ p := fun h ↦ hp (h ▸ hq)
      rw [EpistemicModel.update_val_of_ne M U hqp]; rfl) x

/-- Restricting a model to equal subsets yields the same satisfaction values. -/
theorem satisfies_restrict_congr {M : EpistemicModel.{u, w} P} {X Y : Set M.World}
    (hXY : ∀ v, v ∈ X ↔ v ∈ Y) (hX : X.Nonempty) (hY : Y.Nonempty)
    {x : M.World} (hxX : x ∈ X) (hxY : x ∈ Y) (φ : PALKhPiGenFormula P) :
    φ.Satisfies (M.restrict X hX) ⟨x, hxX⟩ ↔ φ.Satisfies (M.restrict Y hY) ⟨x, hxY⟩ :=
  satisfies_iff_of_equiv (M₁ := M.restrict X hX) (M₂ := M.restrict Y hY)
    (Equiv.subtypeEquivRight hXY) (fun _ _ _ ↦ Iff.rfl) ⟨x, hxX⟩

@[simp] lemma satisfies_exFin {n : ℕ} (M : EpistemicModel.{u, w} P) (x : M.World)
    (ps : Fin n → P) (φ : PALKhPiGenFormula P) :
    (exFin ps φ).Satisfies M x ↔
      ∃ Us : Fin n → Set M.World, φ.Satisfies (M.updateFin ps Us) x := by
  induction n generalizing M with
  | zero =>
    have hmod : ∀ Us : Fin 0 → Set M.World, φ.Satisfies (M.updateFin ps Us) x ↔ φ.Satisfies M x :=
      fun Us ↦ satisfies_iff_of_equiv (M₁ := M.updateFin ps Us) (M₂ := M) (Equiv.refl M.World)
        (fun _ _ _ ↦ Iff.rfl) x
    have hem : exFin ps φ = φ := by simp [exFin]
    rw [hem]; exact ⟨fun h ↦ ⟨Fin.elim0, (hmod Fin.elim0).mpr h⟩, fun ⟨Us, hUs⟩ ↦ (hmod Us).mp hUs⟩
  | succ _ ih =>
    have heq : exFin ps φ = ex (ps 0) (exFin (Fin.tail ps) φ) := by
      simp [exFin, List.ofFn_succ]; rfl
    have hsucc : ∀ (Us : Fin (_ + 1) → Set M.World), (φ.Satisfies (M.updateFin ps Us) x ↔
        φ.Satisfies ((M.update (ps 0) (Us 0)).updateFin (Fin.tail ps) (Fin.tail Us)) x) :=
      fun Us ↦ satisfies_iff_of_equiv (M₁ := M.updateFin ps Us)
        (M₂ := (M.update (ps 0) (Us 0)).updateFin (Fin.tail ps) (Fin.tail Us))
        (Equiv.refl M.World) (fun q _ v ↦ by
          change v ∈ (M.updateFin ps Us).val q ↔
            v ∈ ((M.update (ps 0) (Us 0)).updateFin (Fin.tail ps) (Fin.tail Us)).val q
          rw [EpistemicModel.updateFinVal_succ]; rfl) x
    rw [heq, satisfies_ex]; refine ⟨fun ⟨U₀, hU₀⟩ ↦ ?_, fun ⟨Us, hUs⟩ ↦ ?_⟩
    · obtain ⟨Us', hUs'⟩ := (ih (M.update (ps 0) U₀) x (Fin.tail ps)).mp hU₀
      exact ⟨Fin.cons U₀ Us', (hsucc (Fin.cons U₀ Us')).mpr hUs'⟩
    · exact ⟨Us 0, (ih (M.update (ps 0) (Us 0)) x (Fin.tail ps)).mpr
        ⟨Fin.tail Us, (hsucc Us).mp hUs⟩⟩

/-! ### Generalized Know-How Characterization, Resolution Non-Emptiness, and Reductions -/

/-- **Proposition (`\label{prop.KhTeq}`)**: $\mathcal{M}, x \vDash \mathsf{Kh}\,
\otimes_n^k(\alpha_1, \dots, \alpha_n)$ iff there is `r` such that at every world `v`, at least
$k$ components `r i` resolve `args i` at `v`. -/
theorem satisfies_kh_genTensor_iff (M : EpistemicModel.{u, w} P) (x : M.World)
    {n m : ℕ} (hn : 2 ≤ n) (hk₁ : 1 ≤ m) (hk₂ : m ≤ n)
    (args : Fin n → PLGenTensorFormula P) :
    (kh (.genTensor n m hn hk₁ hk₂ args)).Satisfies M x ↔
      ∃ r : ∀ i : Fin n, (args i).ResolutionSpace,
        ∀ v : M.World, m ≤ {i : Fin n | r i ∈ (args i).resolution M v}.ncard := Iff.rfl

/-- Index-subset formulation of `\label{prop.KhTeq}`. -/
theorem satisfies_kh_genTensor_iff_exists (M : EpistemicModel.{u, w} P) (x : M.World)
    {n m : ℕ} (hn : 2 ≤ n) (hk₁ : 1 ≤ m) (hk₂ : m ≤ n)
    (args : Fin n → PLGenTensorFormula P) :
    (kh (.genTensor n m hn hk₁ hk₂ args)).Satisfies M x ↔
      ∃ r : ∀ i : Fin n, (args i).ResolutionSpace, ∀ v : M.World,
        ∃ I : Finset (Fin n), I.card = m ∧ ∀ i ∈ I, r i ∈ (args i).resolution M v :=
  exists_congr fun r ↦ forall_congr' fun v ↦
    PLGenTensorFormula.mem_resolution_genTensor_iff_exists M v hn hk₁ hk₂ args r

/-- For binary tensor $\otimes_2^1(\alpha, \beta)$, $\mathsf{Kh}(\alpha \otimes \beta)$ matches
the standard binary tensor truth condition. -/
theorem satisfies_kh_tensor_iff (M : EpistemicModel.{u, w} P) (x : M.World)
    (α β : PLGenTensorFormula P) :
    (kh (α.tensor β)).Satisfies M x ↔
      ∃ (a : α.ResolutionSpace) (b : β.ResolutionSpace),
        ∀ v : M.World, a ∈ α.resolution M v ∨ b ∈ β.resolution M v := by
  rw [PLGenTensorFormula.tensor, satisfies_kh_genTensor_iff_exists]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r 0, r 1, fun v ↦ ?_⟩, fun ⟨a, b, hab⟩ ↦
      ⟨Fin.cases a (Fin.cases b finZeroElim), fun v ↦ (hab v).elim
        (fun ha ↦ ⟨{0}, Finset.card_singleton 0,
          fun _ hi ↦ by rw [Finset.mem_singleton.mp hi]; exact ha⟩)
        (fun hb ↦ ⟨{1}, Finset.card_singleton 1,
          fun _ hi ↦ by rw [Finset.mem_singleton.mp hi]; exact hb⟩)⟩⟩
  obtain ⟨I, hIc, hI⟩ := hr v; rcases Finset.card_eq_one.mp hIc with ⟨i, rfl⟩; fin_cases i
  · exact Or.inl (hI 0 (Finset.mem_singleton_self 0))
  · exact Or.inr (hI 1 (Finset.mem_singleton_self 1))

/-- **Section 5.1 Proposition**: Pointed satisfaction of a $\mathbf{PL}^{\otimes_n^k}$-formula
coincides with non-emptiness of its actual resolution set at the current world. -/
theorem satisfies_ofPL_iff_resolution_nonempty (M : EpistemicModel.{u, w} P) (x : M.World)
    (α : PLGenTensorFormula P) :
    (ofPL α).Satisfies M x ↔ (α.resolution M x).Nonempty := by
  classical
  induction α with
  | var p => simp [ofPL, PLGenTensorFormula.resolution, Set.Nonempty]
  | bot => simp [ofPL, PLGenTensorFormula.resolution]
  | and _ _ ih₁ ih₂ =>
    change (ofPL _).Satisfies M x ∧ (ofPL _).Satisfies M x ↔ _
    rw [ih₁, ih₂, PLGenTensorFormula.resolution_and]
    exact ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨(a, b), ha, hb⟩, fun ⟨⟨a, b⟩, ha, hb⟩ ↦ ⟨⟨a, ha⟩, b, hb⟩⟩
  | or _ _ ih₁ ih₂ =>
    change (ofPL _).Satisfies M x ∨ (ofPL _).Satisfies M x ↔ _
    rw [ih₁, ih₂, PLGenTensorFormula.resolution_or]
    exact ⟨fun h ↦ h.elim (fun ⟨a, ha⟩ ↦ ⟨Sum.inl a, Or.inl ⟨a, ha, rfl⟩⟩)
        (fun ⟨b, hb⟩ ↦ ⟨Sum.inr b, Or.inr ⟨b, hb, rfl⟩⟩),
      fun ⟨_, hr⟩ ↦ hr.elim (fun ⟨a, ha, _⟩ ↦ Or.inl ⟨a, ha⟩) (fun ⟨b, hb, _⟩ ↦ Or.inr ⟨b, hb⟩)⟩
  | imp α β ih₁ ih₂ =>
    change ((ofPL α).Satisfies M x → (ofPL β).Satisfies M x) ↔ _
    rw [ih₁, ih₂, PLGenTensorFormula.resolution_imp]
    refine ⟨fun h ↦ ?_, fun ⟨f, hf⟩ ⟨a, ha⟩ ↦ ⟨f a, hf ha⟩⟩
    by_cases hα : (α.resolution M x).Nonempty
    · obtain ⟨b, hb⟩ := h hα; exact ⟨fun _ ↦ b, fun _ _ ↦ hb⟩
    · exact ⟨fun _ ↦ β.defaultResolution, fun a ha ↦ absurd ⟨a, ha⟩ hα⟩
  | genTensor n m hn hk₁ hk₂ args ih =>
    change (∃ I : Finset (Fin n), I.card = m ∧ ∀ i ∈ I, (ofPL (args i)).Satisfies M x) ↔ _
    refine ⟨fun ⟨I, hIc, hI⟩ ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
    · let r : (PLGenTensorFormula.genTensor n m hn hk₁ hk₂ args).ResolutionSpace := fun i ↦
        if hi : ((args i).resolution M x).Nonempty then hi.choose else (args i).defaultResolution
      refine ⟨r, (PLGenTensorFormula.mem_resolution_genTensor_iff_exists M x hn hk₁ hk₂ args r).mpr
        ⟨I, hIc, fun i hi ↦ ?_⟩⟩
      have hne : ((args i).resolution M x).Nonempty := (ih i).mp (hI i hi)
      dsimp only [r]; rw [dite_eq_left_of_eq_true (eq_true hne)]; exact hne.choose_spec
    · obtain ⟨I, hIc, hI⟩ :=
        (PLGenTensorFormula.mem_resolution_genTensor_iff_exists M x hn hk₁ hk₂ args r).mp hr
      exact ⟨I, hIc, fun i hi ↦ (ih i).mpr ⟨r i, hI i hi⟩⟩

/-- **Proposition (`\label{prop.semantic tensor}`, schema `\gt`)**: Every generalized tensor is
globally equivalent to the disjunction over $k$-element index subsets of conjunctions. -/
theorem valid_genTensor_biimp_expand {n m : ℕ} (hn : 2 ≤ n) (hk₁ : 1 ≤ m) (hk₂ : m ≤ n)
    (args : Fin n → PALKhPiGenFormula P) :
    ((genTensor n m hn hk₁ hk₂ args).biimp (genTensorExpand args m)).Valid.{u, w} :=
  fun _ _ ↦ by simp

private lemma satisfies_kh_restrict_equiv {M M' : EpistemicModel.{u, w} P}
    (e : M'.World ≃ M.World) {X : Set M'.World} {Y : Set M.World}
    (hXY : ∀ w, w ∈ X ↔ e w ∈ Y) (hX : X.Nonempty) (hY : Y.Nonempty)
    (v : (M'.restrict X hX).World) {γ : PLGenTensorFormula P}
    (hγ : ∀ p ∈ γ.varSet, ∀ w : M'.World, w ∈ M'.val p ↔ e w ∈ M.val p) :
    (kh γ).Satisfies (M'.restrict X hX) v ↔ (γ.stateResolution M Y).Nonempty := by
  let e' : (M'.restrict X hX).World ≃ (M.restrict Y hY).World := Equiv.subtypeEquiv e hXY
  rw [satisfies_iff_of_equiv (M₁ := M'.restrict X hX) (M₂ := M.restrict Y hY) (φ := kh γ)
    e' (fun p hp w ↦ hγ p hp w.1) v]
  refine exists_congr fun r ↦ ?_
  simp only [PLGenTensorFormula.mem_stateResolution_iff, PLGenTensorFormula.resolution_restrict]
  exact ⟨fun h w hw ↦ h ⟨w, hw⟩, fun h w ↦ h w.1 w.2⟩

/-- **Proposition (`\label{prop.semantic tensor}`, schema `\Khgt`)**: Semantic reduction of
$\mathsf{Kh}\,\otimes_n^k(\alpha_1, \dots, \alpha_n)$ into $\exists p_1 \cdots \exists p_n$ over
pairwise distinct fresh atoms `ps` not occurring in any `args j`. -/
theorem valid_kh_genTensor_biimp {n m : ℕ} (hn : 2 ≤ n) (hk₁ : 1 ≤ m) (hk₂ : m ≤ n)
    (args : Fin n → PLGenTensorFormula P) (ps : Fin n → P) (hinj : Function.Injective ps)
    (hfresh : ∀ i j : Fin n, ps i ∉ (args j).varSet) :
    ((kh (.genTensor n m hn hk₁ hk₂ args)).biimp
      (exFin ps
        ((k (genTensor n m hn hk₁ hk₂ fun i ↦ var (ps i))).and
          (finAnd fun i ↦ k (announce (var (ps i)) (kh (args i))))))).Valid.{u, w} := by
  classical
  intro M x; rw [satisfies_biimp, satisfies_kh_genTensor_iff, satisfies_exFin]
  have hsub : ∀ (Us : Fin n → Set M.World) (i : Fin n) (w : (M.updateFin ps Us).World),
      (var (ps i)).Satisfies (M.updateFin ps Us) w ↔ w ∈ Us i := fun Us i w ↦ by
    change w ∈ (M.updateFin ps Us).val (ps i) ↔ w ∈ Us i
    rw [EpistemicModel.updateFin_val_apply M hinj Us i]; rfl
  have hagree : ∀ (Us : Fin n → Set M.World) (j : Fin n) (p : P),
      p ∈ (args j).varSet → ∀ w : (M.updateFin ps Us).World,
        w ∈ (M.updateFin ps Us).val p ↔ w ∈ M.val p := by
    intro Us j p hp w
    rw [EpistemicModel.updateFin_val_of_notMem M ps Us fun i heq ↦ hfresh i j (heq ▸ hp)]; rfl
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨Us, hUs⟩ ↦ ?_⟩
  · let Us : Fin n → Set M.World := fun i ↦ {v : M.World | r i ∈ (args i).resolution M v}
    let M' := M.updateFin ps Us; let x' : M'.World := x; refine ⟨Us, ?_⟩
    change ((k (genTensor n m hn hk₁ hk₂ fun i ↦ var (ps i))).and
      (finAnd fun i ↦ k (announce (var (ps i)) (kh (args i))))).Satisfies M' x'
    simp only [satisfies_and, satisfies_k, satisfies_finAnd, satisfies_announce]
    refine ⟨fun v ↦ (PLGenTensorFormula.ncard_le_iff_exists_finset_card
        {i : Fin n | (var (ps i)).Satisfies M' v}).mp ((hr v).trans
        (Set.ncard_le_ncard (fun i hi ↦ (hsub Us i v).mpr hi) (Set.toFinite _))),
      fun i v hv ↦ (satisfies_kh_restrict_equiv (M := M) (M' := M') (Equiv.refl M.World)
        (hsub Us i) ⟨v, hv⟩ ⟨v, (hsub Us i v).mp hv⟩ ⟨v, hv⟩ (γ := args i) (hagree Us i)).mpr
        ⟨r i, (PLGenTensorFormula.mem_stateResolution_iff M _ _ _).mpr fun _ hw ↦ hw⟩⟩
  · let M' := M.updateFin ps Us; let x' : M'.World := x
    change ((k (genTensor n m hn hk₁ hk₂ fun i ↦ var (ps i))).and
      (finAnd fun i ↦ k (announce (var (ps i)) (kh (args i))))).Satisfies M' x' at hUs
    simp only [satisfies_and, satisfies_k, satisfies_finAnd, satisfies_announce] at hUs
    have hne : ∀ i : Fin n, (Us i).Nonempty → ((args i).stateResolution M (Us i)).Nonempty :=
      fun i ⟨v, hv⟩ ↦ (satisfies_kh_restrict_equiv (M := M) (M' := M') (Equiv.refl M.World)
        (hsub Us i) ⟨v, (hsub Us i v).mpr hv⟩ ⟨v, hv⟩ ⟨v, (hsub Us i v).mpr hv⟩ (γ := args i)
        (hagree Us i)).mp (hUs.2 i v ((hsub Us i v).mpr hv))
    let r : ∀ i : Fin n, (args i).ResolutionSpace := fun i ↦
      if hi : (Us i).Nonempty then (hne i hi).choose else (args i).defaultResolution
    refine ⟨r, fun v ↦ ((PLGenTensorFormula.ncard_le_iff_exists_finset_card
        {i : Fin n | (var (ps i)).Satisfies M' v}).mpr
        ((satisfies_genTensor M' v n m hn hk₁ hk₂ fun i ↦ var (ps i)).mp (hUs.1 v))).trans
        (Set.ncard_le_ncard (fun i hi ↦ ?_) (Set.toFinite _))⟩
    have hU : (Us i).Nonempty := ⟨v, (hsub Us i v).mp hi⟩
    have hs : r i ∈ (args i).stateResolution M (Us i) := by
      dsimp only [r]; rw [dite_eq_left_of_eq_true (eq_true hU)]; exact (hne i hU).choose_spec
    exact (PLGenTensorFormula.mem_stateResolution_iff M (Us i) (args i) (r i)).mp hs v
      ((hsub Us i v).mp hi)

private lemma valid_khImp {α β : PLGenTensorFormula P} {p : P}
    (hpα : p ∉ α.varSet) (hpβ : p ∉ β.varSet) :
    ((kh (α.imp β)).biimp (k (all p (announce (.var p) ((kh α).imp (kh β)))))).Valid.{u, w} := by
  classical
  intro M x
  have hmem : ∀ a : α.ResolutionSpace, a ∈ α.stateResolution M {v | a ∈ α.resolution M v} :=
    fun a ↦ (PLGenTensorFormula.mem_stateResolution_iff M _ α a).mpr fun _ hv ↦ hv
  let W : α.ResolutionSpace → Set M.World := fun a ↦ {v | a ∈ α.resolution M v}
  have himp : (kh (α.imp β)).Satisfies M x ↔ ∀ U : Set M.World, U.Nonempty →
      (α.stateResolution M U).Nonempty → (β.stateResolution M U).Nonempty := by
    refine ⟨fun ⟨f, hf⟩ U _ ⟨a, ha⟩ ↦ ⟨f a, (PLGenTensorFormula.mem_stateResolution_iff M U β _).mpr
        fun v hv ↦ hf v ((PLGenTensorFormula.mem_stateResolution_iff M U α a).mp ha v hv)⟩,
      fun h ↦ ?_⟩
    let f : α.ResolutionSpace → β.ResolutionSpace := fun a ↦
      if hW : (W a).Nonempty then (h (W a) hW ⟨a, hmem a⟩).choose else β.defaultResolution
    refine ⟨f, fun v a ha ↦ ?_⟩
    have hW : (W a).Nonempty := ⟨v, ha⟩
    have hs : f a ∈ β.stateResolution M (W a) := by
      dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hW)]
      exact (h (W a) hW ⟨a, hmem a⟩).choose_spec
    exact (PLGenTensorFormula.mem_stateResolution_iff M (W a) β (f a)).mp hs v ha
  rw [satisfies_biimp, himp]
  change _ ↔ ∀ (v : M.World) (U : Set M.World),
    (announce (var p) ((kh α).imp (kh β))).Satisfies (M.update p U) v
  have hpv : ∀ (U : Set M.World) (v : (M.update p U).World),
      (var p).Satisfies (M.update p U) v ↔ v ∈ U := fun U v ↦ by
    change v ∈ (M.update p U).val p ↔ v ∈ U; rw [EpistemicModel.update_val_self]; rfl
  have hres : ∀ (U : Set M.World) (hU : U.Nonempty) (v : (M.update p U).World)
      (hv' : (var p).Satisfies (M.update p U) v) {γ : PLGenTensorFormula P}, p ∉ γ.varSet →
      ((kh γ).Satisfies ((M.update p U).restrict {w | (var p).Satisfies (M.update p U) w}
        ⟨v, hv'⟩) ⟨v, hv'⟩ ↔ (γ.stateResolution M U).Nonempty) :=
    fun U hU v hv' {γ} hpγ ↦ satisfies_kh_restrict_equiv (M := M) (M' := M.update p U)
      (Equiv.refl M.World) (hpv U) ⟨v, hv'⟩ hU ⟨v, hv'⟩ (γ := γ) fun q hq _ ↦ by
        have hqp : q ≠ p := fun h ↦ hpγ (h ▸ hq)
        rw [EpistemicModel.update_val_of_ne M U hqp]; rfl
  refine ⟨fun h v U hv' hα' ↦ ?_, fun h U ⟨v, hv⟩ hαU ↦ ?_⟩
  · have hU : U.Nonempty := ⟨v, (hpv U v).mp hv'⟩
    exact (hres U hU v hv' hpβ).mpr (h U hU ((hres U hU v hv' hpα).mp hα'))
  · have hv' : (var p).Satisfies (M.update p U) v := (hpv U v).mpr hv
    exact (hres U ⟨v, hv⟩ v hv' hpβ).mp (h v U hv' ((hres U ⟨v, hv⟩ v hv' hpα).mpr hαU))

end Semantics

/-! ### Expressive Equivalence $\mathbf{PALKh\Pi G} \equiv \mathbf{PALKh\Pi}$ -/

section ExpressivityEquiv
variable {P : Type u}

/-- Finite conjunction over a list of $\mathbf{PALKh\Pi}$-formulas. -/
def palListAnd : List (PALKhPiFormula P) → PALKhPiFormula P
  | [] => PALKhPiFormula.top | φ :: fs => φ.and (palListAnd fs)
/-- Finite disjunction over a list of $\mathbf{PALKh\Pi}$-formulas. -/
def palListOr : List (PALKhPiFormula P) → PALKhPiFormula P
  | [] => .bot | φ :: fs => φ.or (palListOr fs)
/-- Finite conjunction $\bigwedge_{i=1}^n \varphi_i$ in $\mathbf{PALKh\Pi}$. -/
def palFinAnd {n : ℕ} (fs : Fin n → PALKhPiFormula P) : PALKhPiFormula P :=
  palListAnd (List.ofFn fs)
/-- Iterated existential quantification over `ps : Fin n → P` in $\mathbf{PALKh\Pi}$. -/
def palExFin {n : ℕ} (ps : Fin n → P) (φ : PALKhPiFormula P) : PALKhPiFormula P :=
  (List.ofFn ps).foldr PALKhPiFormula.ex φ
/-- Syntactic $\bigvee_{I \subseteq [n], |I|=k} \bigwedge_{i \in I} \varphi_i$ expansion inside
$\mathbf{PALKh\Pi}$. -/
noncomputable def palGenTensorExpand {n : ℕ} (args : Fin n → PALKhPiFormula P) (m : ℕ) :
    PALKhPiFormula P :=
  palListOr (((Finset.univ : Finset (Fin n)).powersetCard m).toList.map fun I ↦
    palListAnd (I.toList.map args))

@[simp] lemma ofPALKhPi_palListAnd (l : List (PALKhPiFormula P)) :
    ofPALKhPi (palListAnd l) = listAnd (l.map ofPALKhPi) := by
  induction l with | nil => rfl | cons _ _ ih => simp [palListAnd, listAnd, ofPALKhPi, ih]
@[simp] lemma ofPALKhPi_palListOr (l : List (PALKhPiFormula P)) :
    ofPALKhPi (palListOr l) = listOr (l.map ofPALKhPi) := by
  induction l with | nil => rfl | cons _ _ ih => simp [palListOr, listOr, ofPALKhPi, ih]
@[simp] lemma ofPALKhPi_palFinAnd {n : ℕ} (fs : Fin n → PALKhPiFormula P) :
    ofPALKhPi (palFinAnd fs) = finAnd fun i ↦ ofPALKhPi (fs i) := by
  simp [palFinAnd, finAnd, List.map_ofFn, Function.comp_def]
@[simp] lemma ofPALKhPi_palExFin {n : ℕ} (ps : Fin n → P) (φ : PALKhPiFormula P) :
    ofPALKhPi (palExFin ps φ) = exFin ps (ofPALKhPi φ) := by
  change ofPALKhPi ((List.ofFn ps).foldr PALKhPiFormula.ex φ) =
    (List.ofFn ps).foldr ex (ofPALKhPi φ)
  induction (List.ofFn ps) with | nil => rfl | cons _ _ ih =>
    simp only [List.foldr_cons, PALKhPiFormula.ex_def, PALKhPiFormula.neg_def, ofPALKhPi, ex, neg,
      ih]
@[simp] lemma ofPALKhPi_palGenTensorExpand {n : ℕ} (args : Fin n → PALKhPiFormula P) (m : ℕ) :
    ofPALKhPi (palGenTensorExpand args m) = genTensorExpand (fun i ↦ ofPALKhPi (args i)) m := by
  simp [palGenTensorExpand, genTensorExpand, List.map_map, Function.comp_def]

/-- Fresh list of `n` pairwise distinct atoms disjoint from `L` under `[Infinite P]`. -/
noncomputable def freshVarList [Infinite P] (L : List P) : ℕ → List P
  | 0 => [] | n + 1 => let p := freshVar L; p :: freshVarList (p :: L) n

lemma freshVarList_prop [Infinite P] (L : List P) (n : ℕ) :
    (freshVarList L n).length = n ∧ (freshVarList L n).Nodup ∧
      ∀ p ∈ freshVarList L n, p ∉ L := by
  induction n generalizing L with
  | zero => simp [freshVarList]
  | succ _ ih =>
    obtain ⟨hlen, hnd, hmem⟩ := ih (freshVar L :: L)
    refine ⟨by simp [freshVarList, hlen], ?_, fun p hp ↦ ?_⟩
    · rw [freshVarList, List.nodup_cons]; exact ⟨fun h ↦ hmem _ h (by simp), hnd⟩
    · simp only [freshVarList, List.mem_cons] at hp
      exact hp.elim (fun h ↦ h ▸ freshVar_notMem L) fun h hL ↦ hmem p h (by simp [hL])

/-- Fresh `Fin n`-indexed tuple of pairwise distinct atoms disjoint from `L`. -/
noncomputable def freshFinVars [Infinite P] (L : List P) (n : ℕ) : Fin n → P :=
  fun i ↦ (freshVarList L n).get (Fin.cast (freshVarList_prop L n).1.symm i)

private lemma freshFinVars_injective [Infinite P] (L : List P) (n : ℕ) :
    Function.Injective (freshFinVars L n) := fun i j hij ↦
  Fin.ext (by simpa using congrArg Fin.val ((List.nodup_iff_injective_get.mp
    (freshVarList_prop L n).2.1) hij))

private lemma freshFinVars_notMem [Infinite P] (L : List P) (n : ℕ) (i : Fin n) :
    freshFinVars L n i ∉ L := (freshVarList_prop L n).2.2 _ (List.get_mem _ _)

/-- Translation of $\mathsf{Kh}\,\alpha$ ($\alpha \in \mathbf{PL}^{\otimes_n^k}$) into an
equivalent $\mathbf{PALKh\Pi}$-formula using fresh atoms under `[Infinite P]`. -/
noncomputable def khToPALKhPi [Infinite P] : PLGenTensorFormula P → PALKhPiFormula P
  | .var p => .k (.var p) | .bot => .bot
  | .and α β => (khToPALKhPi α).and (khToPALKhPi β)
  | .or α β => (khToPALKhPi α).or (khToPALKhPi β)
  | .imp α β =>
      let p := freshVar (α.varList ++ β.varList)
      .k (.all p (.announce (.var p) ((khToPALKhPi α).imp (khToPALKhPi β))))
  | .genTensor n m _ _ _ args =>
      let ps := freshFinVars ((List.finRange n).flatMap fun i ↦ (args i).varList) n
      palExFin ps
        ((PALKhPiFormula.k (palGenTensorExpand (fun i ↦ .var (ps i)) m)).and
          (palFinAnd fun i ↦ PALKhPiFormula.k (.announce (.var (ps i)) (khToPALKhPi (args i)))))

/-- Translation of any $\mathbf{PALKh\Pi G}$-formula into an equivalent $\mathbf{PALKh\Pi}$-formula
under `[Infinite P]`. -/
noncomputable def toPALKhPi [Infinite P] : PALKhPiGenFormula P → PALKhPiFormula P
  | .var p => .var p | .bot => .bot | .and φ ψ => (toPALKhPi φ).and (toPALKhPi ψ)
  | .or φ ψ => (toPALKhPi φ).or (toPALKhPi ψ) | .imp φ ψ => (toPALKhPi φ).imp (toPALKhPi ψ)
  | .genTensor _ m _ _ _ args => palGenTensorExpand (fun i ↦ toPALKhPi (args i)) m
  | .k φ => .k (toPALKhPi φ) | .kh α => khToPALKhPi α
  | .all p φ => .all p (toPALKhPi φ) | .announce ψ φ => .announce (toPALKhPi ψ) (toPALKhPi φ)

/-- Semantic soundness of `khToPALKhPi`: `ofPALKhPi (khToPALKhPi α)` is equivalent to `kh α`. -/
theorem satisfies_ofPALKhPi_khToPALKhPi_iff [Infinite P] (M : EpistemicModel.{u, w} P)
    (x : M.World) (α : PLGenTensorFormula P) :
    (ofPALKhPi (khToPALKhPi α)).Satisfies M x ↔ (kh α).Satisfies M x := by
  induction α generalizing M x with
  | var p =>
    change (∀ v : M.World, v ∈ M.val p) ↔ ∃ _ : PUnit.{u + 1}, ∀ v : M.World, v ∈ M.val p
    exact ⟨fun h ↦ ⟨PUnit.unit, h⟩, fun ⟨_, hr⟩ ↦ hr⟩
  | bot =>
    obtain ⟨v⟩ := M.nonempty; change False ↔ ∃ _ : PUnit.{u + 1}, ∀ _ : M.World, False
    exact ⟨False.elim, fun ⟨_, hr⟩ ↦ hr v⟩
  | and α β ih₁ ih₂ =>
    change ((ofPALKhPi (khToPALKhPi α)).and (ofPALKhPi (khToPALKhPi β))).Satisfies M x ↔ _
    rw [satisfies_and, ih₁, ih₂]
    exact ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨(a, b), fun v ↦ ⟨ha v, hb v⟩⟩,
      fun ⟨⟨a, b⟩, hab⟩ ↦ ⟨⟨a, fun v ↦ (hab v).1⟩, ⟨b, fun v ↦ (hab v).2⟩⟩⟩
  | or α β ih₁ ih₂ =>
    change ((ofPALKhPi (khToPALKhPi α)).or (ofPALKhPi (khToPALKhPi β))).Satisfies M x ↔ _
    rw [satisfies_or, ih₁, ih₂]; refine ⟨fun h ↦ h.elim
      (fun ⟨a, ha⟩ ↦ ⟨Sum.inl a, fun v ↦ Or.inl ⟨a, ha v, rfl⟩⟩)
      (fun ⟨b, hb⟩ ↦ ⟨Sum.inr b, fun v ↦ Or.inr ⟨b, hb v, rfl⟩⟩), fun ⟨r, hr⟩ ↦ ?_⟩
    cases r with
    | inl a => exact Or.inl ⟨a, fun v ↦ (PLGenTensorFormula.mem_inl_image_union _ _ a).mp (hr v)⟩
    | inr b => exact Or.inr ⟨b, fun v ↦ (PLGenTensorFormula.mem_inr_image_union _ _ b).mp (hr v)⟩
  | imp α β ih₁ ih₂ =>
    let p := freshVar (α.varList ++ β.varList)
    have hpL := freshVar_notMem (α.varList ++ β.varList)
    have hpα : p ∉ α.varSet := fun h ↦
      hpL (List.mem_append_left _ (PLGenTensorFormula.mem_varList_iff.mpr h))
    have hpβ : p ∉ β.varSet := fun h ↦
      hpL (List.mem_append_right _ (PLGenTensorFormula.mem_varList_iff.mpr h))
    refine Iff.trans ?_ ((satisfies_biimp M x _ _).mp (valid_khImp hpα hpβ M x)).symm
    change (k (all p (announce (.var p)
        ((ofPALKhPi (khToPALKhPi α)).imp (ofPALKhPi (khToPALKhPi β)))))).Satisfies M x ↔
      (k (all p (announce (.var p) ((kh α).imp (kh β))))).Satisfies M x
    refine forall₂_congr fun v U ↦ ?_
    let M₁ := M.update p U; let v₁ : M₁.World := v
    change (announce (.var p)
        ((ofPALKhPi (khToPALKhPi α)).imp (ofPALKhPi (khToPALKhPi β)))).Satisfies M₁ v₁ ↔
      (announce (.var p) ((kh α).imp (kh β))).Satisfies M₁ v₁
    simp only [satisfies_announce]; refine forall_congr' fun hv ↦ ?_
    let R := M₁.restrict {w | (var p).Satisfies M₁ w} ⟨v₁, hv⟩
    exact imp_congr (ih₁ R ⟨v₁, hv⟩) (ih₂ R ⟨v₁, hv⟩)
  | genTensor n m hn hk₁ hk₂ args ih =>
    let L := (List.finRange n).flatMap fun i ↦ (args i).varList; let ps := freshFinVars L n
    have hfresh : ∀ i j : Fin n, ps i ∉ (args j).varSet := fun i j hij ↦
      freshFinVars_notMem L n i
        (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, PLGenTensorFormula.mem_varList_iff.mpr hij⟩)
    refine Iff.trans ?_ ((satisfies_biimp M x _ _).mp
      (valid_kh_genTensor_biimp hn hk₁ hk₂ args ps (freshFinVars_injective L n) hfresh M x)).symm
    dsimp only [khToPALKhPi]
    simp only [ofPALKhPi, ofPALKhPi_palExFin, ofPALKhPi_palGenTensorExpand, ofPALKhPi_palFinAnd,
      satisfies_exFin]
    refine exists_congr fun Us ↦ ?_; let M' := M.updateFin ps Us; let x' : M'.World := x
    change ((genTensorExpand (fun i ↦ var (ps i)) m).k.and
        (finAnd fun i ↦ ((var (ps i)).announce (ofPALKhPi (khToPALKhPi (args i)))).k)).Satisfies
        M' x' ↔
      ((genTensor n m hn hk₁ hk₂ fun i ↦ var (ps i)).k.and
        (finAnd fun i ↦ ((var (ps i)).announce (kh (args i))).k)).Satisfies M' x'
    simp only [satisfies_and, satisfies_k, satisfies_genTensorExpand, satisfies_genTensor,
      satisfies_finAnd, satisfies_announce]
    refine and_congr Iff.rfl (forall₂_congr fun i v ↦ forall_congr' fun hv ↦ ?_)
    let R := M'.restrict {w | (var (ps i)).Satisfies M' w} ⟨v, hv⟩
    exact ih i R ⟨v, hv⟩

/-- **Expressive equivalence ($\mathbf{PALKh\Pi G} \le \mathbf{PALKh\Pi}$)**: under `[Infinite P]`,
every $\mathbf{PALKh\Pi G}$-formula `φ` is equivalent to `toPALKhPi φ : PALKhPiFormula P`. -/
theorem satisfies_ofPALKhPi_toPALKhPi_iff [Infinite P] (M : EpistemicModel.{u, w} P)
    (x : M.World) (φ : PALKhPiGenFormula P) :
    (ofPALKhPi (toPALKhPi φ)).Satisfies M x ↔ φ.Satisfies M x := by
  induction φ generalizing M x with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ M x) (ih₂ M x)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ M x) (ih₂ M x)
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ M x) (ih₂ M x)
  | genTensor _ _ _ _ _ _ ih =>
    simp only [toPALKhPi, ofPALKhPi_palGenTensorExpand, satisfies_genTensorExpand,
      satisfies_genTensor]
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun i _ ↦ ih i M x
  | k _ ih => exact forall_congr' fun v ↦ ih M v
  | kh α => exact satisfies_ofPALKhPi_khToPALKhPi_iff M x α
  | all _ _ ih => exact forall_congr' fun U ↦ ih (M.update _ U) x
  | announce ψ φ ih₁ ih₂ =>
    have hψ : ∀ v : M.World, (ofPALKhPi (toPALKhPi ψ)).Satisfies M v ↔ ψ.Satisfies M v :=
      fun v ↦ ih₁ M v
    simp only [toPALKhPi, ofPALKhPi, satisfies_announce]; refine ⟨fun h hx ↦ ?_, fun h hx' ↦ ?_⟩
    · have hx' := (hψ x).mpr hx; let M₂ := M.restrict {v | ψ.Satisfies M v} ⟨x, hx⟩
      exact (ih₂ M₂ ⟨x, hx⟩).mp ((satisfies_restrict_congr hψ ⟨x, hx'⟩ ⟨x, hx⟩ hx' hx _).mp
        (h hx'))
    · have hx := (hψ x).mp hx'; let M₂ := M.restrict {v | ψ.Satisfies M v} ⟨x, hx⟩
      exact (satisfies_restrict_congr hψ ⟨x, hx'⟩ ⟨x, hx⟩ hx' hx _).mpr
        ((ih₂ M₂ ⟨x, hx⟩).mpr (h hx))

/-- Global equivalence form of $\mathbf{PALKh\Pi G} \le \mathbf{PALKh\Pi}$ under `[Infinite P]`. -/
theorem valid_biimp_ofPALKhPi_toPALKhPi [Infinite P] (φ : PALKhPiGenFormula P) :
    (φ.biimp (ofPALKhPi (toPALKhPi φ))).Valid.{u, w} :=
  fun M x ↦ (satisfies_biimp M x _ _).mpr (satisfies_ofPALKhPi_toPALKhPi_iff M x φ).symm

/-- **Expressive equivalence ($\mathbf{PALKh\Pi} \le \mathbf{PALKh\Pi G}$)**: every
$\mathbf{PALKh\Pi}$-formula `ψ` is semantically equivalent to its embedding `ofPALKhPi ψ`. -/
theorem satisfies_ofPALKhPi_iff (M : EpistemicModel.{u, w} P) (x : M.World)
    (ψ : PALKhPiFormula P) : (ofPALKhPi ψ).Satisfies M x ↔ ψ.Satisfies M x := by
  induction ψ generalizing M x with
  | var _ => rfl | bot => exact Iff.rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ M x) (ih₂ M x)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ M x) (ih₂ M x)
  | tensor _ _ ih₁ ih₂ =>
    change ((ofPALKhPi _).tensor (ofPALKhPi _)).Satisfies M x ↔ _
    rw [satisfies_tensor, PALKhPiFormula.satisfies_tensor, ih₁ M x, ih₂ M x]
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ M x) (ih₂ M x)
  | k _ ih => exact forall_congr' fun v ↦ ih M v
  | kh α =>
    change (∃ r, ∀ v, r ∈ (PLGenTensorFormula.ofPLTensor α).resolution M v) ↔ _
    rw [PALKhPiFormula.satisfies_kh]; let e := PLGenTensorFormula.ofPLTensorResolutionEquiv α
    refine ⟨fun ⟨r, hr⟩ ↦ ⟨e.symm r, fun v ↦ ?_⟩, fun ⟨r, hr⟩ ↦ ⟨e r, fun v ↦ ?_⟩⟩
    · have h := (PLGenTensorFormula.mem_resolution_ofPLTensor_iff M v α (e.symm r)).mp
      dsimp only [e] at h; rw [Equiv.apply_symm_apply] at h; exact h (hr v)
    · exact (PLGenTensorFormula.mem_resolution_ofPLTensor_iff M v α r).mpr (hr v)
  | all _ _ ih => exact forall_congr' fun U ↦ ih (M.update _ U) x
  | announce ψ φ ih₁ ih₂ =>
    have hψ : ∀ v : M.World, (ofPALKhPi ψ).Satisfies M v ↔ ψ.Satisfies M v := fun v ↦ ih₁ M v
    rw [PALKhPiFormula.satisfies_announce]
    change (∀ h : (ofPALKhPi ψ).Satisfies M x, (ofPALKhPi φ).Satisfies
        (M.restrict {v | (ofPALKhPi ψ).Satisfies M v} ⟨x, h⟩) ⟨x, h⟩) ↔ _
    refine ⟨fun h hx ↦ ?_, fun h hx' ↦ ?_⟩
    · have hx' := (hψ x).mpr hx; let M₂ := M.restrict {v | ψ.Satisfies M v} ⟨x, hx⟩
      exact (ih₂ M₂ ⟨x, hx⟩).mp ((satisfies_restrict_congr hψ ⟨x, hx'⟩ ⟨x, hx⟩ hx' hx _).mp
        (h hx'))
    · have hx := (hψ x).mp hx'; let M₂ := M.restrict {v | ψ.Satisfies M v} ⟨x, hx⟩
      exact (satisfies_restrict_congr hψ ⟨x, hx'⟩ ⟨x, hx⟩ hx' hx _).mpr
        ((ih₂ M₂ ⟨x, hx⟩).mpr (h hx))

end ExpressivityEquiv
end PALKhPiGenFormula
end Papers.arxiv_2203_13970
