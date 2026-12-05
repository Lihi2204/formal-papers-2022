module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "An Epistemic Interpretation of Tensor Disjunction",
arXiv:2203.13970 (v1), https://arxiv.org/abs/2203.13970. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2203_13970.GeneralTensor

/-!
# Tautologies, Substitution, and Replacement for $\mathbf{PALKh\Pi G}$

Substitution (`PLGenTensorFormula.substSingle`, `PALKhPiGenFormula.substVar`), propositional
tautology soundness (`PALKhPiGenFormula.IsPropTaut`), admissibility (`AdmissibleSubst`) and
Semantic Substitution Lemma (`satisfies_substVar_iff`), and replacement outside $\mathsf{Kh}$
(`ReplacesOutsideKh`, `valid_biimp_of_replacesOutsideKh`) over `PALKhPiGenFormula`, proved under
standard Lean axioms.

## Main declarations

- Substitution on $\mathbf{PL}^{\otimes_n^k}$: `PLGenTensorFormula.substSingle`,
  `PLGenTensorFormula.substSingle_of_notMem_varSet`, `PLGenTensorFormula.substSingle_ofPLTensor`.
- Substitution, tautology, and replacement on $\mathbf{PALKh\Pi G}$: `sequenceFin`,
  `PALKhPiGenFormula.allVarList`, `PALKhPiGenFormula.IsClassicalProp`,
  `PALKhPiGenFormula.toPLGen?`, `PALKhPiGenFormula.evalProp`, `PALKhPiGenFormula.IsPropTaut`,
  `PALKhPiGenFormula.IsPropTaut.valid`, `PALKhPiGenFormula.substVar`,
  `PALKhPiGenFormula.IsFreeFor`, `PALKhPiGenFormula.OccursFreeInKh`,
  `PALKhPiGenFormula.OccursFreeInAnnounceBody`, `PALKhPiGenFormula.AdmissibleSubst`,
  `PALKhPiGenFormula.truthSet`, `PALKhPiGenFormula.satisfies_substVar_iff`,
  `PALKhPiGenFormula.ReplacesOutsideKh`, `PALKhPiGenFormula.valid_biimp_of_replacesOutsideKh`.
-/

@[expose] public section

namespace Papers.arxiv_2203_13970

universe u w

/-! ### Substitution on $\mathbf{PL}^{\otimes_n^k}$ -/

namespace PLGenTensorFormula
section SubstSingle
variable {P : Type u}

/-- Single-atom substitution replacing every occurrence of `p` by `ψ` in a
$\mathbf{PL}^{\otimes_n^k}$-formula. -/
noncomputable def substSingle (p : P) (ψ : PLGenTensorFormula P) :
    PLGenTensorFormula P → PLGenTensorFormula P
  | var q => @ite _ (q = p) (Classical.propDecidable _) ψ (var q)
  | bot => bot
  | and α β => (substSingle p ψ α).and (substSingle p ψ β)
  | or α β => (substSingle p ψ α).or (substSingle p ψ β)
  | imp α β => (substSingle p ψ α).imp (substSingle p ψ β)
  | genTensor n m hn hk₁ hk₂ args =>
      genTensor n m hn hk₁ hk₂ fun i ↦ substSingle p ψ (args i)

@[simp] lemma substSingle_var_self (p : P) (ψ : PLGenTensorFormula P) :
    substSingle p ψ (var p) = ψ := by simp [substSingle]
@[simp] lemma substSingle_var_of_ne {p q : P} (h : q ≠ p) (ψ : PLGenTensorFormula P) :
    substSingle p ψ (var q) = var q := by simp [substSingle, h]
@[simp] lemma substSingle_bot (p : P) (ψ : PLGenTensorFormula P) :
    substSingle p ψ bot = bot := rfl
@[simp] lemma substSingle_and (p : P) (ψ α β : PLGenTensorFormula P) :
    substSingle p ψ (α.and β) = (substSingle p ψ α).and (substSingle p ψ β) := rfl
@[simp] lemma substSingle_or (p : P) (ψ α β : PLGenTensorFormula P) :
    substSingle p ψ (α.or β) = (substSingle p ψ α).or (substSingle p ψ β) := rfl
@[simp] lemma substSingle_imp (p : P) (ψ α β : PLGenTensorFormula P) :
    substSingle p ψ (α.imp β) = (substSingle p ψ α).imp (substSingle p ψ β) := rfl
@[simp] lemma substSingle_genTensor (p : P) (ψ : PLGenTensorFormula P) {n m : ℕ}
    (hn : 2 ≤ n) (hk₁ : 1 ≤ m) (hk₂ : m ≤ n) (args : Fin n → PLGenTensorFormula P) :
    substSingle p ψ (genTensor n m hn hk₁ hk₂ args) =
      genTensor n m hn hk₁ hk₂ fun i ↦ substSingle p ψ (args i) := rfl

lemma substSingle_tensor (p : P) (ψ α β : PLGenTensorFormula P) :
    substSingle p ψ (α.tensor β) = (substSingle p ψ α).tensor (substSingle p ψ β) := by
  change substSingle p ψ (genTensor 2 1 _ _ _ ![α, β]) = genTensor 2 1 _ _ _ _
  rw [substSingle_genTensor]
  congr 1; funext i; fin_cases i <;> rfl

/-- Substituting for an atom not occurring in `α` leaves `α` unchanged. -/
theorem substSingle_of_notMem_varSet {p : P} {ψ α : PLGenTensorFormula P} (hp : p ∉ α.varSet) :
    substSingle p ψ α = α := by
  induction α with
  | var q =>
    exact substSingle_var_of_ne (fun h ↦ hp (by change p ∈ ({q} : Set P); rw [h]; rfl)) ψ
  | bot => rfl
  | and α β ih₁ ih₂ =>
    change p ∉ α.varSet ∪ β.varSet at hp
    rw [Set.mem_union, not_or] at hp
    simp [ih₁ hp.1, ih₂ hp.2]
  | or α β ih₁ ih₂ =>
    change p ∉ α.varSet ∪ β.varSet at hp
    rw [Set.mem_union, not_or] at hp
    simp [ih₁ hp.1, ih₂ hp.2]
  | imp α β ih₁ ih₂ =>
    change p ∉ α.varSet ∪ β.varSet at hp
    rw [Set.mem_union, not_or] at hp
    simp [ih₁ hp.1, ih₂ hp.2]
  | genTensor _ _ _ _ _ args ih =>
    rw [substSingle_genTensor]; congr 1; funext i
    exact ih i fun hmem ↦ hp (Set.mem_iUnion.mpr ⟨i, hmem⟩)

/-- `ofPLTensor` commutes with `substSingle`. -/
theorem substSingle_ofPLTensor (p : P) (β α : PLTensorFormula P) :
    substSingle p (ofPLTensor β) (ofPLTensor α) =
      ofPLTensor (PLTensorFormula.substSingle p β α) := by
  induction α with
  | var q =>
    by_cases h : q = p
    · subst h
      change substSingle q (ofPLTensor β) (var q) =
        ofPLTensor (PLTensorFormula.substSingle q β (.var q))
      rw [substSingle_var_self, PLTensorFormula.substSingle_var_self]
    · change substSingle p (ofPLTensor β) (var q) =
        ofPLTensor (PLTensorFormula.substSingle p β (.var q))
      rw [substSingle_var_of_ne h, PLTensorFormula.substSingle_var_of_ne h]; rfl
  | bot => rfl
  | and _ _ ih₁ ih₂ =>
    change (substSingle p (ofPLTensor β) (ofPLTensor _)).and _ = _
    rw [ih₁, ih₂, PLTensorFormula.substSingle_and]; rfl
  | or _ _ ih₁ ih₂ =>
    change (substSingle p (ofPLTensor β) (ofPLTensor _)).or _ = _
    rw [ih₁, ih₂, PLTensorFormula.substSingle_or]; rfl
  | imp _ _ ih₁ ih₂ =>
    change (substSingle p (ofPLTensor β) (ofPLTensor _)).imp _ = _
    rw [ih₁, ih₂, PLTensorFormula.substSingle_imp]; rfl
  | tensor α₁ α₂ ih₁ ih₂ =>
    change substSingle p (ofPLTensor β) ((ofPLTensor α₁).tensor (ofPLTensor α₂)) = _
    rw [substSingle_tensor, ih₁, ih₂, PLTensorFormula.substSingle_tensor]; rfl

private noncomputable def substAtomEquiv (p q : P) :
    (α : PLGenTensorFormula P) →
      (substSingle p (.var q) α).ResolutionSpace ≃ α.ResolutionSpace
  | .var r => by
    dsimp only [substSingle, ResolutionSpace]
    split_ifs <;> exact Equiv.refl _
  | .bot => Equiv.refl _
  | .and α β => Equiv.prodCongr (substAtomEquiv p q α) (substAtomEquiv p q β)
  | .or α β => Equiv.sumCongr (substAtomEquiv p q α) (substAtomEquiv p q β)
  | .imp α β => Equiv.arrowCongr (substAtomEquiv p q α) (substAtomEquiv p q β)
  | .genTensor _ _ _ _ _ args => Equiv.piCongrRight fun i ↦ substAtomEquiv p q (args i)

private lemma mem_resolution_var_cast (M : EpistemicModel.{u, w} P) (x : M.World)
    {α : PLGenTensorFormula P} {p : P} (h : α = .var p) (r : α.ResolutionSpace) :
    r ∈ α.resolution M x ↔ x ∈ M.val p := by
  subst h; rfl

private lemma mem_resolution_substSingle_var_iff (M : EpistemicModel.{u, w} P) (p q : P)
    (x : M.World) (α : PLGenTensorFormula P) :
    ∀ r : (substSingle p (.var q) α).ResolutionSpace,
      r ∈ (substSingle p (.var q) α).resolution M x ↔
        substAtomEquiv p q α r ∈ α.resolution (M.update p (M.val q)) x := by
  induction α with
  | var s =>
    intro r
    by_cases h : s = p
    · subst h
      have hL := mem_resolution_var_cast M x (substSingle_var_self s (.var q)) r
      have hR : (substAtomEquiv s q (.var s) r ∈
          (var s).resolution (M.update s (M.val q)) x) ↔ x ∈ M.val q := by
        change x ∈ (M.update s (M.val q)).val s ↔ x ∈ M.val q
        rw [EpistemicModel.update_val_self]; rfl
      exact hL.trans hR.symm
    · have hL := mem_resolution_var_cast M x (substSingle_var_of_ne h (.var q)) r
      have hR : (substAtomEquiv p q (.var s) r ∈
          (var s).resolution (M.update p (M.val q)) x) ↔ x ∈ M.val s := by
        change x ∈ (M.update p (M.val q)).val s ↔ x ∈ M.val s
        rw [EpistemicModel.update_val_of_ne _ _ h]; rfl
      exact hL.trans hR.symm
  | bot => intro r; exact ⟨False.elim, False.elim⟩
  | and _ _ ih₁ ih₂ => intro r; exact and_congr (ih₁ r.1) (ih₂ r.2)
  | or α β ih₁ ih₂ =>
    intro r
    let r' : (substSingle p (.var q) α).ResolutionSpace ⊕
        (substSingle p (.var q) β).ResolutionSpace := r
    have hL : (r ∈ (substSingle p (.var q) (α.or β)).resolution M x) ↔
        (∃ a, a ∈ (substSingle p (.var q) α).resolution M x ∧ Sum.inl a = r') ∨
          (∃ b, b ∈ (substSingle p (.var q) β).resolution M x ∧ Sum.inr b = r') := Iff.rfl
    have hR : (substAtomEquiv p q (α.or β) r ∈ (α.or β).resolution (M.update p (M.val q)) x) ↔
        (∃ a, a ∈ α.resolution (M.update p (M.val q)) x ∧
          Sum.inl a = Equiv.sumCongr (substAtomEquiv p q α) (substAtomEquiv p q β) r') ∨
          (∃ b, b ∈ β.resolution (M.update p (M.val q)) x ∧
          Sum.inr b = Equiv.sumCongr (substAtomEquiv p q α) (substAtomEquiv p q β) r') := Iff.rfl
    rw [hL, hR]
    cases r' with
    | inl a => simp [ih₁ a]
    | inr b => simp [ih₂ b]
  | imp α β ih₁ ih₂ =>
    intro f
    let f' : (substSingle p (.var q) α).ResolutionSpace →
        (substSingle p (.var q) β).ResolutionSpace := f
    have hL : (f ∈ (substSingle p (.var q) (α.imp β)).resolution M x) ↔
        ∀ a, a ∈ (substSingle p (.var q) α).resolution M x →
          f' a ∈ (substSingle p (.var q) β).resolution M x := Iff.rfl
    have hR : (substAtomEquiv p q (α.imp β) f ∈ (α.imp β).resolution (M.update p (M.val q)) x) ↔
        ∀ y, y ∈ α.resolution (M.update p (M.val q)) x →
          substAtomEquiv p q β (f' ((substAtomEquiv p q α).symm y)) ∈
            β.resolution (M.update p (M.val q)) x := Iff.rfl
    rw [hL, hR]
    refine ⟨fun h y hy ↦ ?_, fun h a ha ↦ ?_⟩
    · have hy' := (ih₁ ((substAtomEquiv p q α).symm y)).mpr
        (by simpa only [Equiv.apply_symm_apply] using hy)
      simpa only [Equiv.apply_symm_apply] using (ih₂ _).mp (h _ hy')
    · have ha' := (ih₁ a).mp ha
      simpa only [Equiv.symm_apply_apply] using (ih₂ _).mpr (h _ ha')
  | genTensor n m hn hk₁ hk₂ args ih =>
    intro r
    have hset : {i : Fin n | r i ∈ (substSingle p (.var q) (args i)).resolution M x} =
        {i : Fin n | (substAtomEquiv p q (.genTensor n m hn hk₁ hk₂ args) r) i ∈
          (args i).resolution (M.update p (M.val q)) x} := by
      ext i
      exact ih i (r i)
    change m ≤ {i : Fin n | r i ∈ (substSingle p (.var q) (args i)).resolution M x}.ncard ↔
      m ≤ {i : Fin n | (substAtomEquiv p q (.genTensor n m hn hk₁ hk₂ args) r) i ∈
        (args i).resolution (M.update p (M.val q)) x}.ncard
    rw [hset]

end SubstSingle
end PLGenTensorFormula

/-! ### Tautologies, Substitution, and Replacement for $\mathbf{PALKh\Pi G}$ -/

/-- Sequence a `Fin n`-indexed family of `Option β` values into `Option (Fin n → β)`. -/
def sequenceFin {β : Type*} : {n : ℕ} → (Fin n → Option β) → Option (Fin n → β)
  | 0, _ => some Fin.elim0
  | _ + 1, f =>
      Option.bind (f 0) fun b₀ ↦ Option.map (Fin.cons b₀) (sequenceFin (Fin.tail f))

lemma sequenceFin_eq_some_iff {β : Type*} :
    ∀ {n : ℕ} (f : Fin n → Option β) (g : Fin n → β),
      sequenceFin f = some g ↔ ∀ i : Fin n, f i = some (g i)
  | 0, _, g => by
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; dsimp only [sequenceFin]; congr 1; funext i; exact Fin.elim0 i
  | n + 1, f, g => by
    dsimp only [sequenceFin]
    constructor
    · intro h
      cases hf0 : f 0 with
      | none => simp [hf0] at h
      | some b₀ =>
        simp only [hf0, Option.bind_some, Option.map_eq_some_iff] at h
        rcases h with ⟨tl, htl, rfl⟩
        have hih := (sequenceFin_eq_some_iff (Fin.tail f) tl).mp htl
        intro i; refine Fin.cases ?_ (fun j ↦ hih j) i
        exact hf0
    · intro hg
      have hf0 : f 0 = some (g 0) := hg 0
      have htl : sequenceFin (Fin.tail f) = some (Fin.tail g) :=
        (sequenceFin_eq_some_iff (Fin.tail f) (Fin.tail g)).mpr fun j ↦ hg j.succ
      simp [hf0, htl, Fin.cons_self_tail]

private lemma sequenceFin_eq_none_of {β : Type*} :
    ∀ {n : ℕ} {f : Fin n → Option β} {i : Fin n}, f i = none → sequenceFin f = none
  | 0, _, i, _ => Fin.elim0 i
  | _ + 1, f, i, hi => by
    refine Fin.cases (fun h0 ↦ by simp [sequenceFin, h0]) (fun j hj ↦ ?_) i hi
    dsimp only [sequenceFin]
    rw [sequenceFin_eq_none_of (f := Fin.tail f) hj]
    cases f 0 <;> rfl

namespace PALKhPiGenFormula
section SubstAndTaut
variable {P : Type u}

/-- List of all propositional atoms occurring (free or bound) in a `PALKhPiGenFormula`. -/
def allVarList : PALKhPiGenFormula P → List P
  | var q => [q] | bot => []
  | and φ ψ | or φ ψ | imp φ ψ | announce φ ψ => φ.allVarList ++ ψ.allVarList
  | genTensor n _ _ _ _ args => (List.finRange n).flatMap fun i ↦ (args i).allVarList
  | k φ => φ.allVarList | kh α => α.varList | all q φ => q :: φ.allVarList

lemma mem_allVarList_of_isFreeIn {φ : PALKhPiGenFormula P} {p : P} (h : φ.IsFreeIn p) :
    p ∈ φ.allVarList := by
  induction φ with
  | var q => exact List.mem_singleton.mpr (by change p = q at h; exact h)
  | bot => exact h.elim
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | announce _ _ ih₁ ih₂ =>
    rcases h with h₁ | h₂
    · exact List.mem_append_left _ (ih₁ h₁)
    · exact List.mem_append_right _ (ih₂ h₂)
  | genTensor _ _ _ _ _ _ ih =>
    rcases h with ⟨i, hi⟩
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ih i hi⟩
  | k _ ih => exact ih h
  | kh α => exact PLGenTensorFormula.mem_varList_iff.mpr h
  | all _ _ ih => exact List.mem_cons_of_mem _ (ih h.2)

/-- Purely classical propositional $\mathbf{PALKh\Pi G}$-formulas (free of $\mathsf{K}$,
$\mathsf{Kh}$, $\forall$, and $[\cdot]$). -/
def IsClassicalProp : PALKhPiGenFormula P → Prop
  | var _ | bot => True
  | and φ ψ | or φ ψ | imp φ ψ => φ.IsClassicalProp ∧ ψ.IsClassicalProp
  | genTensor n _ _ _ _ args => ∀ i : Fin n, (args i).IsClassicalProp
  | k _ | kh _ | all _ _ | announce _ _ => False

/-- Classical propositional formulas are invariant under model restriction. -/
theorem satisfies_restrict_of_isClassicalProp {M : EpistemicModel.{u, w} P} {X : Set M.World}
    (hX : X.Nonempty) (x : (M.restrict X hX).World) {ψ : PALKhPiGenFormula P}
    (hψ : ψ.IsClassicalProp) :
    ψ.Satisfies (M.restrict X hX) x ↔ ψ.Satisfies M x.1 := by
  induction ψ with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ hψ.1) (ih₂ hψ.2)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ hψ.1) (ih₂ hψ.2)
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ hψ.1) (ih₂ hψ.2)
  | genTensor _ _ _ _ _ _ ih =>
    simp only [satisfies_genTensor]
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun i _ ↦ ih i (hψ i)
  | k _ | kh _ | all _ _ | announce _ _ => exact hψ.elim

/-- Partial extraction of a `PLGenTensorFormula P` from a classical propositional
`PALKhPiGenFormula P`. -/
def toPLGen? : PALKhPiGenFormula P → Option (PLGenTensorFormula P)
  | var p => some (.var p)
  | bot => some .bot
  | and φ ψ => Option.bind φ.toPLGen? fun α ↦ Option.map (PLGenTensorFormula.and α) ψ.toPLGen?
  | or φ ψ => Option.bind φ.toPLGen? fun α ↦ Option.map (PLGenTensorFormula.or α) ψ.toPLGen?
  | imp φ ψ => Option.bind φ.toPLGen? fun α ↦ Option.map (PLGenTensorFormula.imp α) ψ.toPLGen?
  | genTensor n m hn hk₁ hk₂ args =>
      Option.map (PLGenTensorFormula.genTensor n m hn hk₁ hk₂)
        (sequenceFin fun i ↦ (args i).toPLGen?)
  | k _ | kh _ | all _ _ | announce _ _ => none

@[simp] lemma toPLGen?_var (p : P) : (var p).toPLGen? = some (.var p) := rfl
@[simp] lemma toPLGen?_bot : (bot : PALKhPiGenFormula P).toPLGen? = some .bot := rfl

lemma toPLGen?_ofPALKhPi (ψ : PALKhPiFormula P) :
    (ofPALKhPi ψ).toPLGen? = ψ.toPL?.map PLGenTensorFormula.ofPLTensor := by
  induction ψ with
  | var _ | bot => rfl
  | and φ₁ φ₂ ih₁ ih₂ =>
    change Option.bind (ofPALKhPi φ₁).toPLGen?
        (fun α ↦ Option.map (PLGenTensorFormula.and α) (ofPALKhPi φ₂).toPLGen?) =
      Option.map PLGenTensorFormula.ofPLTensor
        (Option.bind φ₁.toPL? fun α ↦ Option.map (PLTensorFormula.and α) φ₂.toPL?)
    rw [ih₁, ih₂]
    cases φ₁.toPL? <;> cases φ₂.toPL? <;> rfl
  | or φ₁ φ₂ ih₁ ih₂ =>
    change Option.bind (ofPALKhPi φ₁).toPLGen?
        (fun α ↦ Option.map (PLGenTensorFormula.or α) (ofPALKhPi φ₂).toPLGen?) =
      Option.map PLGenTensorFormula.ofPLTensor
        (Option.bind φ₁.toPL? fun α ↦ Option.map (PLTensorFormula.or α) φ₂.toPL?)
    rw [ih₁, ih₂]
    cases φ₁.toPL? <;> cases φ₂.toPL? <;> rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    change Option.bind (ofPALKhPi φ₁).toPLGen?
        (fun α ↦ Option.map (PLGenTensorFormula.imp α) (ofPALKhPi φ₂).toPLGen?) =
      Option.map PLGenTensorFormula.ofPLTensor
        (Option.bind φ₁.toPL? fun α ↦ Option.map (PLTensorFormula.imp α) φ₂.toPL?)
    rw [ih₁, ih₂]
    cases φ₁.toPL? <;> cases φ₂.toPL? <;> rfl
  | tensor φ₁ φ₂ ih₁ ih₂ =>
    change Option.map (PLGenTensorFormula.genTensor 2 1 _ _ _)
        (sequenceFin fun i ↦ (![ofPALKhPi φ₁, ofPALKhPi φ₂] i).toPLGen?) =
      Option.map PLGenTensorFormula.ofPLTensor
        (Option.bind φ₁.toPL? fun α ↦ Option.map (PLTensorFormula.tensor α) φ₂.toPL?)
    cases h₁ : φ₁.toPL? with
    | none =>
      have ha : (ofPALKhPi φ₁).toPLGen? = none := by rw [ih₁, h₁]; rfl
      have hseq : sequenceFin (fun i : Fin 2 ↦ (![ofPALKhPi φ₁, ofPALKhPi φ₂] i).toPLGen?) =
          none := sequenceFin_eq_none_of (i := (0 : Fin 2)) ha
      rw [hseq]; rfl
    | some α =>
      cases h₂ : φ₂.toPL? with
      | none =>
        have hb : (ofPALKhPi φ₂).toPLGen? = none := by rw [ih₂, h₂]; rfl
        have hseq : sequenceFin (fun i : Fin 2 ↦ (![ofPALKhPi φ₁, ofPALKhPi φ₂] i).toPLGen?) =
            none := sequenceFin_eq_none_of (i := (1 : Fin 2)) hb
        rw [hseq]; rfl
      | some β =>
        have hseq : sequenceFin (fun i : Fin 2 ↦ (![ofPALKhPi φ₁, ofPALKhPi φ₂] i).toPLGen?) =
            some ![PLGenTensorFormula.ofPLTensor α, PLGenTensorFormula.ofPLTensor β] := by
          rw [sequenceFin_eq_some_iff]
          intro i; fin_cases i
          · exact ih₁.trans (by rw [h₁]; rfl)
          · exact ih₂.trans (by rw [h₂]; rfl)
        rw [hseq]; rfl
  | k _ | kh _ | all _ _ | announce _ _ => rfl

/-- Boolean evaluation of a $\mathbf{PALKh\Pi G}$-formula treating non-Boolean components
(`var`, `genTensor`, `k`, `kh`, `all`, `announce`) as propositional atoms. -/
def evalProp (b : PALKhPiGenFormula P → Bool) : PALKhPiGenFormula P → Bool
  | bot => false
  | and φ ψ => evalProp b φ && evalProp b ψ
  | or φ ψ => evalProp b φ || evalProp b ψ
  | imp φ ψ => !(evalProp b φ) || evalProp b ψ
  | φ => b φ

@[simp] lemma evalProp_bot (b : PALKhPiGenFormula P → Bool) :
    (bot : PALKhPiGenFormula P).evalProp b = false := rfl
@[simp] lemma evalProp_and (b : PALKhPiGenFormula P → Bool) (φ ψ : PALKhPiGenFormula P) :
    (φ.and ψ).evalProp b = (φ.evalProp b && ψ.evalProp b) := rfl
@[simp] lemma evalProp_or (b : PALKhPiGenFormula P → Bool) (φ ψ : PALKhPiGenFormula P) :
    (φ.or ψ).evalProp b = (φ.evalProp b || ψ.evalProp b) := rfl
@[simp] lemma evalProp_imp (b : PALKhPiGenFormula P → Bool) (φ ψ : PALKhPiGenFormula P) :
    (φ.imp ψ).evalProp b = (!(φ.evalProp b) || ψ.evalProp b) := rfl
@[simp] lemma evalProp_neg (b : PALKhPiGenFormula P → Bool) (φ : PALKhPiGenFormula P) :
    φ.neg.evalProp b = !(φ.evalProp b) := by
  change (φ.imp .bot).evalProp b = _; simp [evalProp]
@[simp] lemma evalProp_top (b : PALKhPiGenFormula P → Bool) :
    (top : PALKhPiGenFormula P).evalProp b = true := by
  change ((.bot : PALKhPiGenFormula P).imp .bot).evalProp b = true; simp [evalProp]

/-- Propositional tautology predicate on `PALKhPiGenFormula P`. -/
def IsPropTaut (φ : PALKhPiGenFormula P) : Prop :=
  ∀ b : PALKhPiGenFormula P → Bool, φ.evalProp b = true

/-- Every propositional tautology in `PALKhPiGenFormula P` is globally valid. -/
theorem IsPropTaut.valid {φ : PALKhPiGenFormula P} (h : φ.IsPropTaut) : φ.Valid.{u, w} := by
  classical
  intro M x
  have hdec : ∀ θ : PALKhPiGenFormula P,
      θ.evalProp (fun χ ↦ decide (χ.Satisfies M x)) = decide (θ.Satisfies M x) := by
    intro θ
    induction θ with
    | bot => simp [evalProp]
    | and _ _ ih₁ ih₂ => simp [evalProp, ih₁, ih₂]
    | or _ _ ih₁ ih₂ => simp [evalProp, ih₁, ih₂]
    | imp _ _ ih₁ ih₂ => simp [evalProp, ih₁, ih₂, imp_iff_not_or]
    | var _ | genTensor _ _ _ _ _ _ | k _ | kh _ | all _ _ | announce _ _ => rfl
  exact of_decide_eq_true ((hdec φ).symm.trans (h _))

/-- Substitution `φ.substVar p ψ` ($\varphi[\psi / p]$) replacing free occurrences of `p` in `φ`
by `ψ` in $\mathbf{PALKh\Pi G}$. -/
noncomputable def substVar : PALKhPiGenFormula P → P → PALKhPiGenFormula P → PALKhPiGenFormula P
  | var q, p, ψ => @ite _ (q = p) (Classical.propDecidable _) ψ (var q)
  | bot, _, _ => bot
  | and φ₁ φ₂, p, ψ => (φ₁.substVar p ψ).and (φ₂.substVar p ψ)
  | or φ₁ φ₂, p, ψ => (φ₁.substVar p ψ).or (φ₂.substVar p ψ)
  | imp φ₁ φ₂, p, ψ => (φ₁.substVar p ψ).imp (φ₂.substVar p ψ)
  | genTensor n m hn hk₁ hk₂ args, p, ψ =>
      genTensor n m hn hk₁ hk₂ fun i ↦ (args i).substVar p ψ
  | k φ, p, ψ => k (φ.substVar p ψ)
  | kh α, p, ψ =>
      match ψ.toPLGen? with
      | some β => kh (PLGenTensorFormula.substSingle p β α)
      | none => kh α
  | all q φ, p, ψ =>
      @ite _ (q = p) (Classical.propDecidable _) (all q φ) (all q (φ.substVar p ψ))
  | announce φ₁ φ₂, p, ψ => announce (φ₁.substVar p ψ) (φ₂.substVar p ψ)

@[simp] lemma substVar_var_self (p : P) (ψ : PALKhPiGenFormula P) :
    (var p).substVar p ψ = ψ := by simp [substVar]
@[simp] lemma substVar_var_of_ne {p q : P} (h : q ≠ p) (ψ : PALKhPiGenFormula P) :
    (var q).substVar p ψ = var q := by simp [substVar, h]
@[simp] lemma substVar_bot (p : P) (ψ : PALKhPiGenFormula P) :
    (bot : PALKhPiGenFormula P).substVar p ψ = bot := rfl
@[simp] lemma substVar_and (p : P) (ψ φ₁ φ₂ : PALKhPiGenFormula P) :
    (φ₁.and φ₂).substVar p ψ = (φ₁.substVar p ψ).and (φ₂.substVar p ψ) := rfl
@[simp] lemma substVar_or (p : P) (ψ φ₁ φ₂ : PALKhPiGenFormula P) :
    (φ₁.or φ₂).substVar p ψ = (φ₁.substVar p ψ).or (φ₂.substVar p ψ) := rfl
@[simp] lemma substVar_imp (p : P) (ψ φ₁ φ₂ : PALKhPiGenFormula P) :
    (φ₁.imp φ₂).substVar p ψ = (φ₁.substVar p ψ).imp (φ₂.substVar p ψ) := rfl
@[simp] lemma substVar_genTensor (p : P) (ψ : PALKhPiGenFormula P) {n m : ℕ}
    (hn : 2 ≤ n) (hk₁ : 1 ≤ m) (hk₂ : m ≤ n) (args : Fin n → PALKhPiGenFormula P) :
    (genTensor n m hn hk₁ hk₂ args).substVar p ψ =
      genTensor n m hn hk₁ hk₂ fun i ↦ (args i).substVar p ψ := rfl
@[simp] lemma substVar_k (p : P) (ψ φ : PALKhPiGenFormula P) :
    (k φ).substVar p ψ = k (φ.substVar p ψ) := rfl
@[simp] lemma substVar_all_self (p : P) (ψ φ : PALKhPiGenFormula P) :
    (all p φ).substVar p ψ = all p φ := by simp [substVar]
@[simp] lemma substVar_all_of_ne {p q : P} (h : q ≠ p) (ψ φ : PALKhPiGenFormula P) :
    (all q φ).substVar p ψ = all q (φ.substVar p ψ) := by simp [substVar, h]
@[simp] lemma substVar_announce (p : P) (ψ φ₁ φ₂ : PALKhPiGenFormula P) :
    (announce φ₁ φ₂).substVar p ψ = announce (φ₁.substVar p ψ) (φ₂.substVar p ψ) := rfl

lemma substVar_of_not_isFreeIn {p : P} {ψ φ : PALKhPiGenFormula P} (hp : ¬ φ.IsFreeIn p) :
    φ.substVar p ψ = φ := by
  induction φ with
  | var q => exact substVar_var_of_ne (fun h ↦ hp h.symm) ψ
  | bot => rfl
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ | imp φ₁ φ₂ ih₁ ih₂ | announce φ₁ φ₂ ih₁ ih₂ =>
    have h₁ : ¬ φ₁.IsFreeIn p := fun h ↦ hp (Or.inl h)
    have h₂ : ¬ φ₂.IsFreeIn p := fun h ↦ hp (Or.inr h)
    simp [ih₁ h₁, ih₂ h₂]
  | genTensor _ _ _ _ _ args ih =>
    rw [substVar_genTensor]; congr 1; funext i
    exact ih i fun hmem ↦ hp ⟨i, hmem⟩
  | k _ ih => exact congrArg k (ih hp)
  | kh α =>
    dsimp only [substVar]
    cases hpl : ψ.toPLGen? with
    | none => rfl
    | some β => exact congrArg kh (PLGenTensorFormula.substSingle_of_notMem_varSet hp)
  | all q φ ih =>
    by_cases hqp : q = p
    · subst hqp; exact substVar_all_self q ψ φ
    · have hp' : ¬ φ.IsFreeIn p := fun h ↦ hp ⟨Ne.symm hqp, h⟩
      rw [substVar_all_of_ne hqp, ih hp']

/-- Capture-avoidance predicate `ψ.IsFreeFor p φ` for `PALKhPiGenFormula`. -/
def IsFreeFor (ψ : PALKhPiGenFormula P) (p : P) : PALKhPiGenFormula P → Prop
  | var _ | bot | kh _ => True
  | and φ₁ φ₂ | or φ₁ φ₂ | imp φ₁ φ₂ | announce φ₁ φ₂ =>
      ψ.IsFreeFor p φ₁ ∧ ψ.IsFreeFor p φ₂
  | genTensor n _ _ _ _ args => ∀ i : Fin n, ψ.IsFreeFor p (args i)
  | k φ => ψ.IsFreeFor p φ
  | all q φ => q = p ∨ ((φ.IsFreeIn p → ¬ ψ.IsFreeIn q) ∧ ψ.IsFreeFor p φ)

/-- Predicate holding when `p` occurs free inside some $\mathsf{Kh}$ modality in `φ`. -/
def OccursFreeInKh (p : P) : PALKhPiGenFormula P → Prop
  | var _ | bot => False
  | and φ₁ φ₂ | or φ₁ φ₂ | imp φ₁ φ₂ | announce φ₁ φ₂ =>
      OccursFreeInKh p φ₁ ∨ OccursFreeInKh p φ₂
  | genTensor n _ _ _ _ args => ∃ i : Fin n, OccursFreeInKh p (args i)
  | k φ => OccursFreeInKh p φ
  | kh α => p ∈ α.varSet
  | all q φ => p ≠ q ∧ OccursFreeInKh p φ

/-- Predicate holding when `p` occurs free inside some post-announcement body $[\chi]\varphi$. -/
def OccursFreeInAnnounceBody (p : P) : PALKhPiGenFormula P → Prop
  | var _ | bot | kh _ => False
  | and φ₁ φ₂ | or φ₁ φ₂ | imp φ₁ φ₂ =>
      OccursFreeInAnnounceBody p φ₁ ∨ OccursFreeInAnnounceBody p φ₂
  | genTensor n _ _ _ _ args => ∃ i : Fin n, OccursFreeInAnnounceBody p (args i)
  | k φ => OccursFreeInAnnounceBody p φ
  | all q φ => p ≠ q ∧ OccursFreeInAnnounceBody p φ
  | announce χ φ => OccursFreeInAnnounceBody p χ ∨ φ.IsFreeIn p

/-- Sharp soundness admissibility condition for $\mathtt{SUB_\forall}$ in $\mathbf{PALKh\Pi G}$. -/
def AdmissibleSubst (p : P) (ψ φ : PALKhPiGenFormula P) : Prop :=
  ψ.IsFreeFor p φ ∧
    ((∃ q, ψ = var q) ∨
      (¬ φ.OccursFreeInKh p ∧ (¬ φ.OccursFreeInAnnounceBody p ∨ ψ.IsClassicalProp)))

/-- Truth set $\{v \in W_{\mathcal{M}} \mid \mathcal{M}, v \vDash \varphi\}$ of a
$\mathbf{PALKh\Pi G}$-formula. -/
noncomputable def truthSet (M : EpistemicModel.{u, w} P)
    (φ : PALKhPiGenFormula P) : Set M.World :=
  {v : M.World | φ.Satisfies M v}

private lemma mem_truthSet_iff (M : EpistemicModel.{u, w} P) (φ : PALKhPiGenFormula P)
    (v : M.World) : v ∈ truthSet M φ ↔ φ.Satisfies M v := Iff.rfl

private lemma update_val_var_truthSet_eq (M : EpistemicModel.{u, w} P) (p q : P) :
    (M.update p (truthSet M (.var q))).val = (M.update p (M.val q)).val := rfl

private lemma substCond_left {p : P} {ψ φ₁ φ₂ : PALKhPiGenFormula P}
    (h : (∃ q, ψ = var q) ∨
      (¬ (φ₁.OccursFreeInKh p ∨ φ₂.OccursFreeInKh p) ∧
        (¬ (φ₁.OccursFreeInAnnounceBody p ∨ φ₂.OccursFreeInAnnounceBody p) ∨ ψ.IsClassicalProp))) :
    (∃ q, ψ = var q) ∨
      (¬ φ₁.OccursFreeInKh p ∧ (¬ φ₁.OccursFreeInAnnounceBody p ∨ ψ.IsClassicalProp)) :=
  h.imp id fun ⟨hk, ha⟩ ↦
    ⟨fun h' ↦ hk (Or.inl h'), ha.imp (fun h' h'' ↦ h' (Or.inl h'')) id⟩

private lemma substCond_right {p : P} {ψ φ₁ φ₂ : PALKhPiGenFormula P}
    (h : (∃ q, ψ = var q) ∨
      (¬ (φ₁.OccursFreeInKh p ∨ φ₂.OccursFreeInKh p) ∧
        (¬ (φ₁.OccursFreeInAnnounceBody p ∨ φ₂.OccursFreeInAnnounceBody p) ∨ ψ.IsClassicalProp))) :
    (∃ q, ψ = var q) ∨
      (¬ φ₂.OccursFreeInKh p ∧ (¬ φ₂.OccursFreeInAnnounceBody p ∨ ψ.IsClassicalProp)) :=
  h.imp id fun ⟨hk, ha⟩ ↦
    ⟨fun h' ↦ hk (Or.inr h'), ha.imp (fun h' h'' ↦ h' (Or.inr h'')) id⟩

/-- Semantic Substitution Lemma for $\mathbf{PALKh\Pi G}$ under `AdmissibleSubst`. -/
theorem satisfies_substVar_iff {p : P} {ψ φ : PALKhPiGenFormula P}
    (hadm : AdmissibleSubst p ψ φ) (M : EpistemicModel.{u, w} P) (x : M.World) :
    (φ.substVar p ψ).Satisfies M x ↔ φ.Satisfies (M.update p (truthSet M ψ)) x := by
  rcases hadm with ⟨hff, hcond⟩
  revert M x hff hcond
  induction φ with
  | var q =>
    intro M x _ _
    by_cases h : q = p
    · subst h; rw [substVar_var_self]
      change ψ.Satisfies M x ↔ x ∈ (M.update q (truthSet M ψ)).val q
      rw [EpistemicModel.update_val_self]; rfl
    · rw [substVar_var_of_ne h]
      change x ∈ M.val q ↔ x ∈ (M.update p (truthSet M ψ)).val q
      rw [EpistemicModel.update_val_of_ne _ _ h]
      exact Iff.rfl
  | bot => intro _ _ _ _; rfl
  | and _ _ ih₁ ih₂ =>
    intro M x hff hcond
    exact and_congr (ih₁ M x hff.1 (substCond_left hcond)) (ih₂ M x hff.2 (substCond_right hcond))
  | or _ _ ih₁ ih₂ =>
    intro M x hff hcond
    exact or_congr (ih₁ M x hff.1 (substCond_left hcond)) (ih₂ M x hff.2 (substCond_right hcond))
  | imp _ _ ih₁ ih₂ =>
    intro M x hff hcond
    exact imp_congr (ih₁ M x hff.1 (substCond_left hcond)) (ih₂ M x hff.2 (substCond_right hcond))
  | genTensor n m hn hk₁ hk₂ args ih =>
    intro M x hff hcond
    simp only [substVar_genTensor, satisfies_genTensor]
    refine exists_congr fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun i _ ↦ ?_
    have hci : (∃ q, ψ = var q) ∨
        (¬ (args i).OccursFreeInKh p ∧
          (¬ (args i).OccursFreeInAnnounceBody p ∨ ψ.IsClassicalProp)) :=
      hcond.imp id fun ⟨hk, ha⟩ ↦
        ⟨fun h' ↦ hk ⟨i, h'⟩, ha.imp (fun h' h'' ↦ h' ⟨i, h''⟩) id⟩
    exact ih i M x (hff i) hci
  | k _ ih => intro M x hff hcond; exact forall_congr' fun v ↦ ih M v hff hcond
  | kh α =>
    intro M x _ hcond
    rcases hcond with ⟨q, rfl⟩ | ⟨hk, _⟩
    · simp only [substVar, toPLGen?_var, satisfies_kh]
      refine ⟨fun ⟨r, hr⟩ ↦ ⟨PLGenTensorFormula.substAtomEquiv p q α r, fun v ↦
          (PLGenTensorFormula.mem_resolution_substSingle_var_iff M p q v α r).mp (hr v)⟩,
        fun ⟨s, hs⟩ ↦ ⟨(PLGenTensorFormula.substAtomEquiv p q α).symm s, fun v ↦
          (PLGenTensorFormula.mem_resolution_substSingle_var_iff M p q v α _).mpr ?_⟩⟩
      rw [Equiv.apply_symm_apply]; exact hs v
    · rw [substVar_of_not_isFreeIn (φ := kh α) hk]
      exact (satisfies_update_of_not_isFreeIn (φ := kh α) hk).symm
  | all q φ ih =>
    intro M x hff hcond
    by_cases hqp : q = p
    · subst hqp; rw [substVar_all_self]; simp only [satisfies_all]
      refine forall_congr' fun U ↦ satisfies_iff_of_equiv
        (M₁ := M.update q U) (M₂ := (M.update q (truthSet M ψ)).update q U)
        (Equiv.refl M.World) (fun r _ v ↦ ?_) x
      let w : M.World := v
      have hL : v ∈ (M.update q U).val r ↔
          (r = q ∧ w ∈ U) ∨ (r ≠ q ∧ w ∈ M.val r) := Iff.rfl
      have hR : ((Equiv.refl M.World) v) ∈ ((M.update q (truthSet M ψ)).update q U).val r ↔
          (r = q ∧ w ∈ U) ∨
            (r ≠ q ∧ ((r = q ∧ w ∈ truthSet M ψ) ∨ (r ≠ q ∧ w ∈ M.val r))) := Iff.rfl
      refine (hL.trans ?_).trans hR.symm
      by_cases hrq : r = q <;> simp [hrq]
    · rcases hff with rfl | ⟨hqfree, hffφ⟩
      · exact absurd rfl hqp
      · by_cases hpφ : φ.IsFreeIn p
        · have hψq : ¬ ψ.IsFreeIn q := hqfree hpφ
          have hcond' : (∃ r, ψ = var r) ∨
              (¬ φ.OccursFreeInKh p ∧
                (¬ φ.OccursFreeInAnnounceBody p ∨ ψ.IsClassicalProp)) :=
            hcond.imp id fun ⟨hk, ha⟩ ↦
              ⟨fun h ↦ hk ⟨Ne.symm hqp, h⟩, ha.imp (fun h' h ↦ h' ⟨Ne.symm hqp, h⟩) id⟩
          rw [substVar_all_of_ne hqp]
          refine forall_congr' fun U ↦ ?_
          rw [ih (M.update q U) x hffφ hcond']
          have htruth : ∀ v : M.World,
              ψ.Satisfies (M.update q U) v ↔ ψ.Satisfies M v :=
            fun _ ↦ satisfies_update_of_not_isFreeIn hψq
          refine satisfies_iff_of_equiv
            (M₁ := (M.update q U).update p (truthSet (M.update q U) ψ))
            (M₂ := (M.update p (truthSet M ψ)).update q U)
            (Equiv.refl M.World) (fun r _ v ↦ ?_) x
          let w : M.World := v
          have hL : v ∈ ((M.update q U).update p (truthSet (M.update q U) ψ)).val r ↔
              (r = p ∧ ψ.Satisfies (M.update q U) w) ∨
                (r ≠ p ∧ ((r = q ∧ w ∈ U) ∨ (r ≠ q ∧ w ∈ M.val r))) := Iff.rfl
          have hR : ((Equiv.refl M.World) v) ∈ ((M.update p (truthSet M ψ)).update q U).val r ↔
              (r = q ∧ w ∈ U) ∨
                (r ≠ q ∧ ((r = p ∧ ψ.Satisfies M w) ∨ (r ≠ p ∧ w ∈ M.val r))) := Iff.rfl
          refine (hL.trans ?_).trans hR.symm
          by_cases hrq : r = q
          · simp [hrq, hqp]
          · by_cases hrp : r = p
            · simp [hrp, Ne.symm hqp, htruth w]
            · simp [hrq, hrp]
        · have hpall : ¬ (all q φ).IsFreeIn p := fun h ↦ hpφ h.2
          rw [substVar_of_not_isFreeIn hpall]
          exact (satisfies_update_of_not_isFreeIn hpall).symm
  | announce χ φ ih₁ ih₂ =>
    intro M x hff hcond
    have hcond₁ : (∃ q, ψ = var q) ∨
        (¬ χ.OccursFreeInKh p ∧ (¬ χ.OccursFreeInAnnounceBody p ∨ ψ.IsClassicalProp)) :=
      hcond.imp id fun ⟨hk, ha⟩ ↦
        ⟨fun h ↦ hk (Or.inl h), ha.imp (fun h' h ↦ h' (Or.inl h)) id⟩
    have hχ : ∀ v : M.World,
        (χ.substVar p ψ).Satisfies M v ↔ χ.Satisfies (M.update p (truthSet M ψ)) v :=
      fun v ↦ ih₁ M v hff.1 hcond₁
    simp only [substVar_announce, satisfies_announce]
    have hstep_branch : ∀ (hx : (χ.substVar p ψ).Satisfies M x)
        (hx' : χ.Satisfies (M.update p (truthSet M ψ)) x),
        ((φ.substVar p ψ).Satisfies (M.restrict {v | (χ.substVar p ψ).Satisfies M v} ⟨x, hx⟩)
          ⟨x, hx⟩ ↔
        φ.Satisfies ((M.update p (truthSet M ψ)).restrict
          {v | χ.Satisfies (M.update p (truthSet M ψ)) v} ⟨x, hx'⟩) ⟨x, hx'⟩) := by
      intro hx hx'
      let M₁ := M.restrict {v | (χ.substVar p ψ).Satisfies M v} ⟨x, hx⟩
      let M₂ := (M.update p (truthSet M ψ)).restrict
        {v | χ.Satisfies (M.update p (truthSet M ψ)) v} ⟨x, hx'⟩
      let e : M₁.World ≃ M₂.World := Equiv.subtypeEquivRight hχ
      rcases hcond with ⟨q, hψq⟩ | ⟨hk, ha⟩
      · subst hψq
        have hcond₂ : (∃ r, var q = var r) ∨
            (¬ φ.OccursFreeInKh p ∧
              (¬ φ.OccursFreeInAnnounceBody p ∨ (var q).IsClassicalProp)) := Or.inl ⟨q, rfl⟩
        have hagree : ∀ r, φ.IsFreeIn r → ∀ v : (M₁.update p (truthSet M₁ (var q))).World,
            v ∈ (M₁.update p (truthSet M₁ (var q))).val r ↔ e v ∈ M₂.val r := by
          intro r _ v; by_cases hrp : r = p
          · subst hrp; rw [EpistemicModel.update_val_self]
            change v.1 ∈ M.val q ↔ v.1 ∈ (M.update r (truthSet M (.var q))).val r
            rw [EpistemicModel.update_val_self]; rfl
          · change v ∈ (M₁.update p _).val r ↔ v.1 ∈ (M.update p _).val r
            rw [EpistemicModel.update_val_of_ne _ _ hrp, EpistemicModel.update_val_of_ne _ _ hrp]
            rfl
        exact (ih₂ M₁ ⟨x, hx⟩ hff.2 hcond₂).trans
          (satisfies_iff_of_equiv (M₁ := M₁.update p (truthSet M₁ (var q))) (M₂ := M₂)
            e hagree ⟨x, hx⟩)
      · have hk₂ : ¬ φ.OccursFreeInKh p := fun h' ↦ hk (Or.inr h')
        rcases ha with ha_not | hψcl
        · have hpφ : ¬ φ.IsFreeIn p := fun h' ↦ ha_not (Or.inr h')
          rw [substVar_of_not_isFreeIn hpφ]
          have hagree : ∀ r, φ.IsFreeIn r → ∀ v : M₁.World, v ∈ M₁.val r ↔ e v ∈ M₂.val r := by
            intro r hr v; have hrp : r ≠ p := fun heq ↦ hpφ (heq ▸ hr)
            change v.1 ∈ M.val r ↔ v.1 ∈ (M.update p _).val r
            rw [EpistemicModel.update_val_of_ne _ _ hrp]; rfl
          exact satisfies_iff_of_equiv e hagree ⟨x, hx⟩
        · have hcond₂ : (∃ r, ψ = var r) ∨
              (¬ φ.OccursFreeInKh p ∧ (¬ φ.OccursFreeInAnnounceBody p ∨ ψ.IsClassicalProp)) :=
            Or.inr ⟨hk₂, Or.inr hψcl⟩
          have hagree : ∀ r, φ.IsFreeIn r → ∀ v : (M₁.update p (truthSet M₁ ψ)).World,
              v ∈ (M₁.update p (truthSet M₁ ψ)).val r ↔ e v ∈ M₂.val r := by
            intro r _ v; by_cases hrp : r = p
            · subst hrp; rw [EpistemicModel.update_val_self]
              change ψ.Satisfies M₁ v ↔ v.1 ∈ (M.update r (truthSet M ψ)).val r
              rw [EpistemicModel.update_val_self]
              exact satisfies_restrict_of_isClassicalProp ⟨x, hx⟩ v hψcl
            · change v ∈ (M₁.update p _).val r ↔ v.1 ∈ (M.update p _).val r
              rw [EpistemicModel.update_val_of_ne _ _ hrp, EpistemicModel.update_val_of_ne _ _ hrp]
              rfl
          exact (ih₂ M₁ ⟨x, hx⟩ hff.2 hcond₂).trans
            (satisfies_iff_of_equiv (M₁ := M₁.update p (truthSet M₁ ψ)) (M₂ := M₂)
              e hagree ⟨x, hx⟩)
    exact ⟨fun h hx' ↦ (hstep_branch ((hχ x).mpr hx') hx').mp (h ((hχ x).mpr hx')),
      fun h hx ↦ (hstep_branch hx ((hχ x).mp hx)).mpr (h ((hχ x).mp hx))⟩

/-- Context-replacement relation allowing occurrences of `φ` outside $\mathsf{Kh}$ to be
replaced by `ψ` in `PALKhPiGenFormula`. -/
inductive ReplacesOutsideKh (φ ψ : PALKhPiGenFormula P) :
    PALKhPiGenFormula P → PALKhPiGenFormula P → Prop where
  | refl (χ : PALKhPiGenFormula P) : ReplacesOutsideKh φ ψ χ χ
  | hit : ReplacesOutsideKh φ ψ φ ψ
  | and {χ₁ χ₁' χ₂ χ₂' : PALKhPiGenFormula P} :
      ReplacesOutsideKh φ ψ χ₁ χ₁' → ReplacesOutsideKh φ ψ χ₂ χ₂' →
      ReplacesOutsideKh φ ψ (χ₁.and χ₂) (χ₁'.and χ₂')
  | or {χ₁ χ₁' χ₂ χ₂' : PALKhPiGenFormula P} :
      ReplacesOutsideKh φ ψ χ₁ χ₁' → ReplacesOutsideKh φ ψ χ₂ χ₂' →
      ReplacesOutsideKh φ ψ (χ₁.or χ₂) (χ₁'.or χ₂')
  | imp {χ₁ χ₁' χ₂ χ₂' : PALKhPiGenFormula P} :
      ReplacesOutsideKh φ ψ χ₁ χ₁' → ReplacesOutsideKh φ ψ χ₂ χ₂' →
      ReplacesOutsideKh φ ψ (χ₁.imp χ₂) (χ₁'.imp χ₂')
  | genTensor {n m : ℕ} (hn : 2 ≤ n) (hk₁ : 1 ≤ m) (hk₂ : m ≤ n)
      {args args' : Fin n → PALKhPiGenFormula P} :
      (∀ i : Fin n, ReplacesOutsideKh φ ψ (args i) (args' i)) →
      ReplacesOutsideKh φ ψ (genTensor n m hn hk₁ hk₂ args)
        (genTensor n m hn hk₁ hk₂ args')
  | k {χ₁ χ₁' : PALKhPiGenFormula P} :
      ReplacesOutsideKh φ ψ χ₁ χ₁' → ReplacesOutsideKh φ ψ (k χ₁) (k χ₁')
  | all (p : P) {χ₁ χ₁' : PALKhPiGenFormula P} :
      ReplacesOutsideKh φ ψ χ₁ χ₁' → ReplacesOutsideKh φ ψ (all p χ₁) (all p χ₁')
  | announce {χ₁ χ₁' χ₂ χ₂' : PALKhPiGenFormula P} :
      ReplacesOutsideKh φ ψ χ₁ χ₁' → ReplacesOutsideKh φ ψ χ₂ χ₂' →
      ReplacesOutsideKh φ ψ (announce χ₁ χ₂) (announce χ₁' χ₂')

/-- Restricted replacement of equivalents outside $\mathsf{Kh}$ preserves validity in
$\mathbf{PALKh\Pi G}$. -/
theorem valid_biimp_of_replacesOutsideKh {φ ψ χ χ' : PALKhPiGenFormula P}
    (h : (φ.biimp ψ).Valid.{u, w}) (hr : ReplacesOutsideKh φ ψ χ χ') :
    (χ'.biimp χ).Valid.{u, w} := by
  induction hr with
  | refl _ => intro M x; simp
  | hit =>
    intro M x
    exact (satisfies_biimp M x ψ φ).mpr ((satisfies_biimp M x φ ψ).mp (h M x)).symm
  | and _ _ ih₁ ih₂ =>
    intro M x
    exact (satisfies_biimp M x _ _).mpr
      (and_congr ((satisfies_biimp M x _ _).mp (ih₁ M x)) ((satisfies_biimp M x _ _).mp (ih₂ M x)))
  | or _ _ ih₁ ih₂ =>
    intro M x
    exact (satisfies_biimp M x _ _).mpr
      (or_congr ((satisfies_biimp M x _ _).mp (ih₁ M x)) ((satisfies_biimp M x _ _).mp (ih₂ M x)))
  | imp _ _ ih₁ ih₂ =>
    intro M x
    exact (satisfies_biimp M x _ _).mpr
      (imp_congr ((satisfies_biimp M x _ _).mp (ih₁ M x)) ((satisfies_biimp M x _ _).mp (ih₂ M x)))
  | genTensor hn hk₁ hk₂ _ ih =>
    intro M x
    rw [satisfies_biimp, satisfies_genTensor, satisfies_genTensor]
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦
      forall₂_congr fun i _ ↦ (satisfies_biimp M x _ _).mp (ih i M x)
  | k _ ih =>
    intro M x
    exact (satisfies_biimp M x _ _).mpr
      (forall_congr' fun v ↦ (satisfies_biimp M v _ _).mp (ih M v))
  | all p _ ih =>
    intro M x
    exact (satisfies_biimp M x _ _).mpr
      (forall_congr' fun U ↦ (satisfies_biimp (M.update p U) x _ _).mp (ih (M.update p U) x))
  | announce _ _ ih₁ ih₂ =>
    intro M x
    rename_i χ₁ χ₁' χ₂ χ₂' _ _
    have h₁ : ∀ v : M.World, χ₁'.Satisfies M v ↔ χ₁.Satisfies M v :=
      fun v ↦ (satisfies_biimp M v χ₁' χ₁).mp (ih₁ M v)
    rw [satisfies_biimp, satisfies_announce, satisfies_announce]
    refine ⟨fun h' hx ↦ ?_, fun h' hx' ↦ ?_⟩
    · have hx' : χ₁'.Satisfies M x := (h₁ x).mpr hx
      let M' := M.restrict {v | χ₁'.Satisfies M v} ⟨x, hx'⟩
      have hres := (satisfies_biimp M' ⟨x, hx'⟩ χ₂' χ₂).mp (ih₂ M' ⟨x, hx'⟩)
      exact (satisfies_restrict_congr h₁ ⟨x, hx'⟩ ⟨x, hx⟩ hx' hx χ₂).mp (hres.mp (h' hx'))
    · have hx : χ₁.Satisfies M x := (h₁ x).mp hx'
      let M' := M.restrict {v | χ₁'.Satisfies M v} ⟨x, hx'⟩
      have hres := (satisfies_biimp M' ⟨x, hx'⟩ χ₂' χ₂).mp (ih₂ M' ⟨x, hx'⟩)
      exact hres.mpr ((satisfies_restrict_congr h₁ ⟨x, hx'⟩ ⟨x, hx⟩ hx' hx χ₂).mpr (h' hx))

end SubstAndTaut
end PALKhPiGenFormula

end Papers.arxiv_2203_13970
