module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "An Epistemic Interpretation of Tensor Disjunction",
arXiv:2203.13970 (v1), https://arxiv.org/abs/2203.13970. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2203_13970.ProofSystem

/-!
# Fine (1970) Countable Atomic Boolean Henkin Model for $\mathsf{S5\Pi^+}$

Countable Henkin model existence for unprovable $\mathbf{EL\Pi}$-formulas in $\mathsf{S5\Pi^+}$
(Section 4.3, `prop.s5+` in `arXiv:2203.13970v1`), proved under standard Lean axioms.

## Main declarations

- Countable atom extraction: `SmallAtom`, `smallAtomEmb`, `pullbackFormula`,
  `pullbackFormula_isELPi`, `mapVar_smallAtomEmb_pullbackFormula`,
  `not_s5PiProvable_pullbackFormula`.
- General-model semantics & soundness: `PALKhPiFormula.SatisfiesD`, `PALKhPiFormula.truthSetD`,
  `PALKhPiFormula.satisfiesD_univ_iff`, `PALKhPiFormula.satisfiesD_iff_of_equiv`,
  `PALKhPiFormula.satisfiesD_substVar_iff`, `S5PiProvable.validD`.
- Consistency, MCSs & Fine model: `S5PiConsistent`, `IsS5PiMCS`, `S5PiProvable.c0Form`,
  `S5PiProvable.c1Form`, `exists_isS5PiMCS_of_consistent`, `S5PiSmallModel.exists_countermodel`.
-/

@[expose] public section

namespace Papers.arxiv_2203_13970

universe u w w'

/-! ### Countable Atom Extraction -/

section SmallAtomExtraction
variable {P : Type u}

/-- Deduplicated list of propositional atoms occurring in `φ`. -/
noncomputable def dedupVars (φ : PALKhPiFormula P) : List P := by
  classical exact φ.allVarList.dedup

lemma mem_dedupVars_iff (φ : PALKhPiFormula P) (p : P) :
    p ∈ dedupVars φ ↔ p ∈ φ.allVarList := by classical exact List.mem_dedup

lemma nodup_dedupVars (φ : PALKhPiFormula P) : (dedupVars φ).Nodup := by
  classical exact List.nodup_dedup φ.allVarList

/-- Prefix of the first `n` fresh atoms disjoint from `L`. -/
noncomputable def freshPrefix [Infinite P] (L : List P) : ℕ → List P
  | 0 => []
  | n + 1 => freshVar (L ++ freshPrefix L n) :: freshPrefix L n

/-- Sequence of pairwise distinct fresh atoms in `P` disjoint from `L`. -/
noncomputable def freshSeq [Infinite P] (L : List P) (n : ℕ) : P := freshVar (L ++ freshPrefix L n)

private lemma freshSeq_mem_prefix [Infinite P] (L : List P) {m n : ℕ} (h : m < n) :
    freshSeq L m ∈ freshPrefix L n := by
  induction n with
  | zero => exact (Nat.not_lt_zero m h).elim
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact List.mem_cons_of_mem _ (ih hlt)
    · exact List.mem_cons_self

lemma freshSeq_injective [Infinite P] (L : List P) : Function.Injective (freshSeq L) := by
  intro m n h; wlog hlt : m < n generalizing m n
  · exact (lt_or_eq_of_le (Nat.le_of_not_lt hlt)).elim (fun hgt ↦ (this h.symm hgt).symm) Eq.symm
  exact absurd (h ▸ freshSeq_mem_prefix L hlt)
    fun hm ↦ freshVar_notMem _ (List.mem_append_right _ hm)

/-- Countable `Type 0` atom alphabet for `φ₀`, pairing `φ₀`'s distinct atoms with `ℕ`. -/
abbrev SmallAtom (φ₀ : PALKhPiFormula P) : Type 0 := Fin (dedupVars φ₀).length ⊕ ℕ

/-- Explicit embedding `SmallAtom φ₀ ↪ P` sending left atoms to `φ₀`'s atoms and right atoms
to pairwise distinct fresh atoms disjoint from `φ₀`. -/
noncomputable def smallAtomEmb [Infinite P] (φ₀ : PALKhPiFormula P) : SmallAtom φ₀ ↪ P where
  toFun := Sum.elim (fun i ↦ (dedupVars φ₀)[i]) (freshSeq (dedupVars φ₀))
  inj' := by
    have hnb : ∀ n, freshSeq (dedupVars φ₀) n ∉ dedupVars φ₀ :=
      fun n hm ↦ freshVar_notMem _ (List.mem_append_left _ hm)
    rintro (i | m) (j | n) hab
    · exact congrArg Sum.inl ((nodup_dedupVars φ₀).get_inj_iff.mp hab)
    · change (dedupVars φ₀)[i] = freshSeq (dedupVars φ₀) n at hab
      exact absurd (hab ▸ List.getElem_mem i.isLt) (hnb n)
    · change freshSeq (dedupVars φ₀) m = (dedupVars φ₀)[j] at hab
      exact absurd (hab ▸ List.getElem_mem j.isLt) (hnb m)
    · exact congrArg Sum.inr (freshSeq_injective _ hab)

/-- Pullback atom map sending atoms occurring in `φ₀` to their left index in `SmallAtom φ₀`. -/
noncomputable def pullAtom (φ₀ : PALKhPiFormula P) (p : P) : SmallAtom φ₀ := by
  classical
  exact if h : ∃ i : Fin (dedupVars φ₀).length, (dedupVars φ₀)[i] = p then
    Sum.inl h.choose else Sum.inr 0

private lemma pullAtom_eq_of_mem {φ₀ : PALKhPiFormula P} {p : P} (hp : p ∈ φ₀.allVarList) :
    ∃ i : Fin (dedupVars φ₀).length, pullAtom φ₀ p = Sum.inl i ∧ (dedupVars φ₀)[i] = p := by
  classical
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp ((mem_dedupVars_iff φ₀ p).mpr hp)
  have hex : ∃ i : Fin (dedupVars φ₀).length, (dedupVars φ₀)[i] = p := ⟨⟨k, hk⟩, hget⟩
  exact ⟨hex.choose, by dsimp only [pullAtom]; rw [dite_eq_left_of_eq_true (eq_true hex)],
    hex.choose_spec⟩

/-- Pullback of `φ₀ : PALKhPiFormula P` to the countable atom alphabet `SmallAtom φ₀`. -/
noncomputable def pullbackFormula (φ₀ : PALKhPiFormula P) : PALKhPiFormula (SmallAtom φ₀) :=
  φ₀.mapVar (pullAtom φ₀)

lemma isELPi_mapVar_any {Q : Type*} (f : P → Q) {φ : PALKhPiFormula P} (h : φ.IsELPi) :
    (φ.mapVar f).IsELPi := by
  induction φ with
  | var _ | bot => exact h
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    have a := ih₁ ⟨h.1.1, h.2.1⟩; have b := ih₂ ⟨h.1.2, h.2.2⟩
    exact ⟨⟨a.1, b.1⟩, ⟨a.2, b.2⟩⟩
  | k _ ih | all _ _ ih => exact ih h
  | kh _ => exact h.1.elim
  | announce _ _ => exact h.2.elim

lemma pullbackFormula_isELPi {φ₀ : PALKhPiFormula P} (h : φ₀.IsELPi) :
    (pullbackFormula φ₀).IsELPi := isELPi_mapVar_any _ h

/-- Renaming the pullback `pullbackFormula φ₀` along `smallAtomEmb φ₀` recovers `φ₀`. -/
theorem mapVar_smallAtomEmb_pullbackFormula [Infinite P] (φ₀ : PALKhPiFormula P) :
    (pullbackFormula φ₀).mapVar (smallAtomEmb φ₀) = φ₀ := by
  suffices ∀ {f : SmallAtom φ₀ → P} {g : P → SmallAtom φ₀} {φ : PALKhPiFormula P},
      (∀ p ∈ φ.allVarList, f (g p) = p) → (φ.mapVar g).mapVar f = φ from
    this fun _ hp ↦ let ⟨_, hi, hget⟩ := pullAtom_eq_of_mem hp
      by dsimp only [smallAtomEmb, Function.Embedding.coeFn_mk]; rw [hi]; exact hget
  intro f g φ; induction φ with
  | var _ | bot => simp_all
  | and _ _ _ _ | or _ _ _ _ | tensor _ _ _ _ | imp _ _ _ _
  | announce _ _ _ _ | all _ _ _ => simp_all [List.mem_append]
  | k _ ih => exact fun h ↦ congrArg PALKhPiFormula.k (ih h)
  | kh α => intro h; refine congrArg PALKhPiFormula.kh ?_; induction α <;> simp_all

lemma allVarList_mapVar {Q : Type*} (f : P → Q) (φ : PALKhPiFormula P) :
    (φ.mapVar f).allVarList = φ.allVarList.map f := by
  induction φ with
  | var _ | bot => rfl
  | and _ _ _ _ | or _ _ _ _ | tensor _ _ _ _ | imp _ _ _ _ | announce _ _ _ _
  | all _ _ _ => simp [*]
  | k _ ih => exact ih
  | kh α =>
    simp only [PALKhPiFormula.mapVar_kh, PALKhPiFormula.allVarList_kh]
    induction α <;> simp [*]

/-- No fresh right-summand atom `Sum.inr n` occurs in `pullbackFormula φ₀`. -/
theorem inr_notMem_pullbackFormula_allVarList (φ₀ : PALKhPiFormula P) (n : ℕ) :
    Sum.inr n ∉ (pullbackFormula φ₀).allVarList := by
  dsimp only [pullbackFormula]; rw [allVarList_mapVar, List.mem_map]
  rintro ⟨p, hp, hsum⟩
  obtain ⟨_, hi, _⟩ := pullAtom_eq_of_mem hp; rw [hi] at hsum; cases hsum

/-- If `φ₀` is unprovable in $\mathsf{S5\Pi^+}$, so is `pullbackFormula φ₀`. -/
theorem not_s5PiProvable_pullbackFormula [Infinite P] {φ₀ : PALKhPiFormula P}
    (hnp : ¬ S5PiProvable P φ₀) : ¬ S5PiProvable (SmallAtom φ₀) (pullbackFormula φ₀) :=
  fun hp ↦ hnp ((mapVar_smallAtomEmb_pullbackFormula φ₀) ▸
    S5PiProvable.mapVar_of_injective (smallAtomEmb φ₀).injective hp)

end SmallAtomExtraction

/-! ### General Model Semantics and Soundness -/

namespace PALKhPiFormula
section GeneralSemantics
variable {P : Type u}

/-- General-model satisfaction $\mathcal{M}, D, x \vDash \varphi$ restricting propositional
quantifiers $\forall p$ to subsets $U \in D$. -/
def SatisfiesD : ∀ (M : EpistemicModel.{u, w} P),
    Set (Set M.World) → M.World → PALKhPiFormula P → Prop
  | M, _, x, .var p => x ∈ M.val p
  | _, _, _, .bot => False
  | M, D, x, .and φ ψ => SatisfiesD M D x φ ∧ SatisfiesD M D x ψ
  | M, D, x, .or φ ψ => SatisfiesD M D x φ ∨ SatisfiesD M D x ψ
  | M, D, x, .tensor φ ψ => SatisfiesD M D x φ ∨ SatisfiesD M D x ψ
  | M, D, x, .imp φ ψ => SatisfiesD M D x φ → SatisfiesD M D x ψ
  | M, D, _, .k φ => ∀ v : M.World, SatisfiesD M D v φ
  | M, _, _, .kh α => ∃ r : α.ResolutionSpace, ∀ v : M.World, r ∈ α.resolution M v
  | M, D, x, .all p φ => ∀ U ∈ D, SatisfiesD (M.update p U) D x φ
  | M, D, x, .announce ψ φ => ∀ h : SatisfiesD M D x ψ,
      SatisfiesD (M.restrict {v | SatisfiesD M D v ψ} ⟨x, h⟩)
        {U' | ∃ U ∈ D, U' = {v | v.1 ∈ U}} ⟨x, h⟩ φ

section SatisfiesDSimp
variable (M : EpistemicModel.{u, w} P) (D : Set (Set M.World)) (x : M.World)
@[simp, grind =] lemma satisfiesD_var (p : P) : (var p).SatisfiesD M D x ↔ x ∈ M.val p := Iff.rfl
@[simp, grind =] lemma satisfiesD_bot : (bot : PALKhPiFormula P).SatisfiesD M D x ↔ False := Iff.rfl
@[simp, grind =] lemma satisfiesD_and (φ ψ : PALKhPiFormula P) :
    (φ.and ψ).SatisfiesD M D x ↔ φ.SatisfiesD M D x ∧ ψ.SatisfiesD M D x := Iff.rfl
@[simp, grind =] lemma satisfiesD_or (φ ψ : PALKhPiFormula P) :
    (φ.or ψ).SatisfiesD M D x ↔ φ.SatisfiesD M D x ∨ ψ.SatisfiesD M D x := Iff.rfl
@[simp, grind =] lemma satisfiesD_tensor (φ ψ : PALKhPiFormula P) :
    (φ.tensor ψ).SatisfiesD M D x ↔ φ.SatisfiesD M D x ∨ ψ.SatisfiesD M D x := Iff.rfl
@[simp, grind =] lemma satisfiesD_imp (φ ψ : PALKhPiFormula P) :
    (φ.imp ψ).SatisfiesD M D x ↔ (φ.SatisfiesD M D x → ψ.SatisfiesD M D x) := Iff.rfl
@[simp, grind =] lemma satisfiesD_k (φ : PALKhPiFormula P) :
    (k φ).SatisfiesD M D x ↔ ∀ v : M.World, φ.SatisfiesD M D v := Iff.rfl
@[simp, grind =] lemma satisfiesD_all (p : P) (φ : PALKhPiFormula P) :
    (all p φ).SatisfiesD M D x ↔ ∀ U ∈ D, φ.SatisfiesD (M.update p U) D x := Iff.rfl
@[simp, grind =] lemma satisfiesD_neg (φ : PALKhPiFormula P) :
    φ.neg.SatisfiesD M D x ↔ ¬ φ.SatisfiesD M D x := Iff.rfl
@[simp, grind =] lemma satisfiesD_top : (top : PALKhPiFormula P).SatisfiesD M D x ↔ True := by
  simp [top_def]
@[simp, grind =] lemma satisfiesD_biimp (φ ψ : PALKhPiFormula P) :
    (φ.biimp ψ).SatisfiesD M D x ↔ (φ.SatisfiesD M D x ↔ ψ.SatisfiesD M D x) := by
  simp [biimp_def, iff_iff_implies_and_implies]
@[simp, grind =] lemma satisfiesD_hatK (φ : PALKhPiFormula P) :
    φ.hatK.SatisfiesD M D x ↔ ∃ v : M.World, φ.SatisfiesD M D v := by simp [hatK_def]
@[simp, grind =] lemma satisfiesD_ex (p : P) (φ : PALKhPiFormula P) :
    (ex p φ).SatisfiesD M D x ↔ ∃ U ∈ D, φ.SatisfiesD (M.update p U) D x := by
  rw [ex_def, satisfiesD_neg, satisfiesD_all]
  exact ⟨fun h ↦ by by_contra hex; exact h fun U hU hφ ↦ hex ⟨U, hU, hφ⟩,
    fun ⟨U, hU, hφ⟩ hall ↦ hall U hU hφ⟩
end SatisfiesDSimp

/-- Truth set of `φ` in general model `(M, D)`. -/
def truthSetD (M : EpistemicModel.{u, w} P) (D : Set (Set M.World))
    (φ : PALKhPiFormula P) : Set M.World := {x : M.World | φ.SatisfiesD M D x}

@[simp, grind =] lemma mem_truthSetD_iff (M : EpistemicModel.{u, w} P)
    (D : Set (Set M.World)) (φ : PALKhPiFormula P) (x : M.World) :
    x ∈ truthSetD M D φ ↔ φ.SatisfiesD M D x := Iff.rfl

/-- General-model satisfaction over `D = Set.univ` coincides with `Satisfies`. -/
theorem satisfiesD_univ_iff (M : EpistemicModel.{u, w} P) (x : M.World)
    (φ : PALKhPiFormula P) : φ.SatisfiesD M Set.univ x ↔ φ.Satisfies M x := by
  induction φ generalizing M with
  | var _ | bot | kh _ => rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ M x) (ih₂ M x)
  | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ => exact or_congr (ih₁ M x) (ih₂ M x)
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ M x) (ih₂ M x)
  | k _ ih => exact forall_congr' fun v ↦ ih M v
  | all p _ ih =>
    simp only [satisfiesD_all, Set.mem_univ, forall_true_left, satisfies_all]
    exact forall_congr' fun U ↦ ih (M.update p U) x
  | announce ψ φ ih₁ ih₂ =>
    have hψ : ∀ v : M.World, ψ.SatisfiesD M Set.univ v ↔ ψ.Satisfies M v := fun v ↦ ih₁ M v
    have huniv : ∀ (X : Set M.World) (hX : X.Nonempty),
        ({U' : Set (M.restrict X hX).World |
            ∃ U ∈ (Set.univ : Set (Set M.World)), U' = {v | v.1 ∈ U}}) = Set.univ := fun X _ ↦ by
      ext U'; simp only [Set.mem_univ, Set.mem_ofPred_eq, true_and, iff_true]
      exact ⟨Subtype.val '' U', by ext v; exact Subtype.val_injective.mem_set_image.symm⟩
    simp only [SatisfiesD, satisfies_announce]
    refine ⟨fun h hx₂ ↦ ?_, fun h hx₁ ↦ ?_⟩
    · have hx₁ := (hψ x).mpr hx₂; have hres := h hx₁; rw [huniv _ ⟨x, hx₁⟩] at hres
      exact (satisfies_restrict_congr hψ ⟨x, hx₁⟩ ⟨x, hx₂⟩ hx₁ hx₂ φ).mp
        ((ih₂ (M.restrict _ ⟨x, hx₁⟩) ⟨x, hx₁⟩).mp hres)
    · have hx₂ := (hψ x).mp hx₁; rw [huniv _ ⟨x, hx₁⟩]
      exact (ih₂ (M.restrict _ ⟨x, hx₁⟩) ⟨x, hx₁⟩).mpr
        ((satisfies_restrict_congr hψ ⟨x, hx₁⟩ ⟨x, hx₂⟩ hx₁ hx₂ φ).mpr (h hx₂))

/-- Isomorphism and valuation-agreement invariance of `SatisfiesD` for announcement-free
formulas. -/
theorem satisfiesD_iff_of_equiv {M₁ : EpistemicModel.{u, w} P}
    {M₂ : EpistemicModel.{u, w'} P} {D₁ : Set (Set M₁.World)}
    {D₂ : Set (Set M₂.World)} (e : M₁.World ≃ M₂.World) {φ : PALKhPiFormula P}
    (hφ : φ.IsAnnounceFree)
    (hD₁ : ∀ U₂ ∈ D₂, e ⁻¹' U₂ ∈ D₁) (hD₂ : ∀ U₁ ∈ D₁, e.symm ⁻¹' U₁ ∈ D₂)
    (h : ∀ p, φ.IsFreeIn p → ∀ v : M₁.World, v ∈ M₁.val p ↔ e v ∈ M₂.val p)
    (x : M₁.World) : φ.SatisfiesD M₁ D₁ x ↔ φ.SatisfiesD M₂ D₂ (e x) := by
  suffices ∀ {W₁ : Type w} {W₂ : Type w'} [Nonempty W₁] [Nonempty W₂]
      {D₁ : Set (Set W₁)} {D₂ : Set (Set W₂)} (e : W₁ ≃ W₂)
      (hD₁ : ∀ U₂ ∈ D₂, e ⁻¹' U₂ ∈ D₁) (hD₂ : ∀ U₁ ∈ D₁, e.symm ⁻¹' U₁ ∈ D₂)
      {φ : PALKhPiFormula P}, φ.IsAnnounceFree → ∀ (val₁ : P → Set W₁) (val₂ : P → Set W₂),
        (∀ p, φ.IsFreeIn p → ∀ v : W₁, v ∈ val₁ p ↔ e v ∈ val₂ p) →
        ∀ x : W₁, φ.SatisfiesD ⟨W₁, val₁⟩ D₁ x ↔ φ.SatisfiesD ⟨W₂, val₂⟩ D₂ (e x) from
    this e hD₁ hD₂ hφ M₁.val M₂.val h x
  intro W₁ W₂ _ _ D₁ D₂ e hD₁ hD₂ φ hφ val₁ val₂ h x; revert val₁ val₂ h x
  induction φ with
  | var p => exact fun _ _ h x ↦ h p rfl x
  | bot => exact fun _ _ _ _ ↦ Iff.rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    intro _ _ h x
    have l := ih₁ hφ.1 _ _ (fun p hp ↦ h p (Or.inl hp)) x
    have r := ih₂ hφ.2 _ _ (fun p hp ↦ h p (Or.inr hp)) x
    first | exact and_congr l r | exact or_congr l r | exact imp_congr l r
  | k _ ih => exact fun _ _ h _ ↦ e.forall_congr fun v ↦ ih hφ _ _ h v
  | kh α =>
    intro _ _ h _; refine exists_congr fun r ↦ e.forall_congr fun v ↦ ?_
    rw [PLTensorFormula.resolution_eq_of_forall_mem_varSet
      (M := ⟨W₁, _⟩) (N := ⟨W₂, _⟩) (y := e v) (fun p hp ↦ h p hp v)]
  | all q _ ih =>
    intro val₁ val₂ h x
    let M₁ : EpistemicModel.{u, w} P := ⟨W₁, val₁⟩; let M₂ : EpistemicModel.{u, w'} P := ⟨W₂, val₂⟩
    simp only [satisfiesD_all]
    refine ⟨fun h₁ U₂ hU₂ ↦ (ih hφ (M₁.update q (e ⁻¹' U₂)).val (M₂.update q U₂).val
        (fun p hp v ↦ ?_) x).mp (h₁ _ (hD₁ U₂ hU₂)),
      fun h₂ U₁ hU₁ ↦ (ih hφ (M₁.update q U₁).val (M₂.update q (e.symm ⁻¹' U₁)).val
        (fun p hp v ↦ ?_) x).mpr (h₂ _ (hD₂ U₁ hU₁))⟩
    · by_cases hpq : p = q
      · subst hpq; simp only [EpistemicModel.update_val_self]; rfl
      · simp only [EpistemicModel.update_val_of_ne _ _ hpq]; exact h p ⟨hpq, hp⟩ v
    · by_cases hpq : p = q
      · subst hpq; simp only [EpistemicModel.update_val_self]
        change v ∈ U₁ ↔ e.symm (e v) ∈ U₁; simp
      · simp only [EpistemicModel.update_val_of_ne _ _ hpq]; exact h p ⟨hpq, hp⟩ v
  | announce _ _ => exact hφ.elim

/-- Updating an atom not occurring free in an announcement-free formula preserves `SatisfiesD`. -/
theorem satisfiesD_update_of_not_isFreeIn {M : EpistemicModel.{u, w} P}
    {D : Set (Set M.World)} {p : P} {U : Set M.World} {x : M.World}
    {φ : PALKhPiFormula P} (hφ : φ.IsAnnounceFree) (hp : ¬ φ.IsFreeIn p) :
    φ.SatisfiesD (M.update p U) D x ↔ φ.SatisfiesD M D x :=
  satisfiesD_iff_of_equiv (M₁ := M.update p U) (M₂ := M) (D₁ := D) (D₂ := D)
    (Equiv.refl M.World) hφ (fun _ h ↦ h) (fun _ h ↦ h) (fun q hq v ↦ by
      have hqp : q ≠ p := fun h ↦ hp (h ▸ hq)
      change v ∈ (M.update p U).val q ↔ v ∈ M.val q
      rw [EpistemicModel.update_val_of_ne M U hqp]; rfl) x

private lemma satisfiesD_congr_eq {M₁ M₂ : EpistemicModel.{u, w} P} (h : M₁ = M₂)
    {D₁ : Set (Set M₁.World)} {D₂ : Set (Set M₂.World)} (hD : HEq D₁ D₂)
    {x₁ : M₁.World} {x₂ : M₂.World} (hx : HEq x₁ x₂) (φ : PALKhPiFormula P) :
    φ.SatisfiesD M₁ D₁ x₁ ↔ φ.SatisfiesD M₂ D₂ x₂ := by subst h; cases hD; cases hx; rfl

/-- General-model substitution lemma for $\mathbf{EL\Pi}$-formulas. -/
theorem satisfiesD_substVar_iff {p : P} {ψ φ : PALKhPiFormula P}
    (hψ : ψ.IsELPi) (hφ : φ.IsELPi) (hff : ψ.IsFreeFor p φ)
    (M : EpistemicModel.{u, w} P) (D : Set (Set M.World)) (x : M.World) :
    (φ.substVar p ψ).SatisfiesD M D x ↔ φ.SatisfiesD (M.update p (truthSetD M D ψ)) D x := by
  suffices ∀ (W : Type w) [Nonempty W] (φ : PALKhPiFormula P), φ.IsELPi → ψ.IsFreeFor p φ →
      ∀ (D : Set (Set W)) (val : P → Set W) (x : W), (φ.substVar p ψ).SatisfiesD ⟨W, val⟩ D x ↔
        φ.SatisfiesD ((⟨W, val⟩ : EpistemicModel.{u, w} P).update p
          (truthSetD ⟨W, val⟩ D ψ)) D x from
    this M.World φ hφ hff D M.val x
  intro W _ φ hφ hff D val x; revert hff val x
  induction φ with
  | var q =>
    intro _ val x; let M : EpistemicModel.{u, w} P := ⟨W, val⟩; by_cases h : q = p
    · subst h; rw [substVar_var_self]
      change ψ.SatisfiesD M D x ↔ x ∈ (M.update q (truthSetD M D ψ)).val q
      rw [EpistemicModel.update_val_self]; rfl
    · rw [substVar_var_of_ne h]; change x ∈ M.val q ↔ x ∈ (M.update p (truthSetD M D ψ)).val q
      rw [EpistemicModel.update_val_of_ne _ _ h]; rfl
  | bot => exact fun _ _ _ ↦ Iff.rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    intro hff val x
    have l := ih₁ ⟨hφ.1.1, hφ.2.1⟩ hff.1 val x; have r := ih₂ ⟨hφ.1.2, hφ.2.2⟩ hff.2 val x
    first | exact and_congr l r | exact or_congr l r | exact imp_congr l r
  | k _ ih => exact fun hff val _ ↦ forall_congr' fun v ↦ ih hφ hff val v
  | kh _ => exact hφ.1.elim
  | announce _ _ => exact hφ.2.elim
  | all q φ ih =>
    intro hff val x; let M : EpistemicModel.{u, w} P := ⟨W, val⟩
    by_cases hqp : q = p
    · subst hqp; rw [substVar_all_self]; simp only [satisfiesD_all]
      refine forall_congr' fun U ↦ imp_congr_right fun _ ↦ satisfiesD_congr_eq
        (EpistemicModel.update_idem M q (truthSetD M D ψ) U).symm HEq.rfl HEq.rfl φ
    · rcases hff with hcontra | ⟨hqfree, hffφ⟩
      · exact absurd hcontra hqp
      · by_cases hpφ : φ.IsFreeIn p
        · rw [substVar_all_of_ne hqp]; simp only [satisfiesD_all]
          refine forall_congr' fun U ↦ imp_congr_right fun _ ↦ (ih hφ hffφ _ x).trans ?_
          have hts : truthSetD (M.update q U) D ψ = (truthSetD M D ψ : Set (M.update q U).World) :=
            Set.ext fun _ ↦ satisfiesD_update_of_not_isFreeIn hψ.2 (hqfree hpφ)
          exact satisfiesD_congr_eq ((congrArg ((M.update q U).update p) hts).trans
            (EpistemicModel.update_comm M hqp U (truthSetD M D ψ))) HEq.rfl HEq.rfl φ
        · have hpall : ¬ (all q φ).IsFreeIn p := fun h ↦ hpφ h.2
          rw [substVar_of_not_isFreeIn hpall]
          exact (satisfiesD_update_of_not_isFreeIn (φ := all q φ) hφ.2 hpall).symm

end GeneralSemantics
end PALKhPiFormula

section GeneralSoundness
variable {P : Type u}

/-- Soundness of $\mathsf{S5\Pi^+}$ over any general model `(M, D)` whose domain `D` contains
all singletons, all atom valuations, and is closed under $\mathbf{EL\Pi}$-truth sets. -/
theorem S5PiProvable.validD {W : Type w} [Nonempty W] (D : Set (Set W))
    (hsing : ∀ x : W, {x} ∈ D)
    (htruth : ∀ (val : P → Set W) (ψ : PALKhPiFormula P),
      (∀ q, val q ∈ D) → ψ.IsELPi → PALKhPiFormula.truthSetD ⟨W, val⟩ D ψ ∈ D)
    {φ : PALKhPiFormula P} (h : S5PiProvable P φ) :
    ∀ (val : P → Set W), (∀ q, val q ∈ D) → ∀ x : W, φ.SatisfiesD ⟨W, val⟩ D x := by
  classical
  induction h with
  | taut _ ht =>
    intro val _ x
    have hdec : ∀ θ : PALKhPiFormula P,
        θ.evalProp (fun χ ↦ decide (χ.SatisfiesD ⟨W, val⟩ D x)) =
          decide (θ.SatisfiesD ⟨W, val⟩ D x) := fun θ ↦ by
      induction θ with
      | bot => simp
      | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ => simp [ih₁, ih₂]
      | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂, imp_iff_not_or]
      | var _ | k _ | kh _ | all _ _ | announce _ _ => rfl
    exact of_decide_eq_true ((hdec _).symm.trans (ht _))
  | tensoror _ _ => intro _ _ _; simp [PALKhPiFormula.biimp_def]
  | distK _ _ => exact fun _ _ _ h₁ h₂ v ↦ h₁ v (h₂ v)
  | axTK _ => exact fun _ _ x h ↦ h x
  | axTransK _ => exact fun _ _ _ h _ v ↦ h v
  | axEucK _ => exact fun _ _ _ h _ ↦ h
  | distA _ _ _ => exact fun _ _ _ h₁ h₂ U hU ↦ h₁ U hU (h₂ U hU)
  | @subforall p ψ φ hψ hφ hff =>
    intro val hval x hall; rw [PALKhPiFormula.satisfiesD_substVar_iff hψ hφ hff]
    exact hall _ (htruth val ψ hval hψ)
  | @su p q hpq =>
    intro val _ x; rw [PALKhPiFormula.satisfiesD_ex]
    refine ⟨{x}, hsing x, ?_, fun U _ hv v hvp ↦ ?_⟩
    · change x ∈ ((⟨W, val⟩ : EpistemicModel P).update p {x}).val p
      rw [EpistemicModel.update_val_self]; rfl
    · have hvp' : v ∈ (((⟨W, val⟩ : EpistemicModel P).update p {x}).update q U).val p := hvp
      rw [EpistemicModel.update_val_of_ne _ U hpq, EpistemicModel.update_val_self] at hvp'
      have hv' : x ∈ (((⟨W, val⟩ : EpistemicModel P).update p {x}).update q U).val q := hv
      rw [EpistemicModel.update_val_self] at hv'
      change v ∈ (((⟨W, val⟩ : EpistemicModel P).update p {x}).update q U).val q
      rw [EpistemicModel.update_val_self]; exact (Set.mem_singleton_iff.mp hvp').symm ▸ hv'
  | barcan _ _ => exact fun _ _ _ h v U hU ↦ h U hU v
  | mp _ _ ih₁ ih₂ => exact fun val hval x ↦ ih₂ val hval x (ih₁ val hval x)
  | necK _ ih => exact fun val hval _ v ↦ ih val hval v
  | @gen p φ ψ hp hprov ih =>
    intro val hval x hφ U hU
    refine ih _ (fun r ↦ by by_cases hr : r = p <;> simp [hr, hU, hval]) x ?_
    change φ.SatisfiesD ((⟨W, val⟩ : EpistemicModel P).update p U) D x
    rw [PALKhPiFormula.satisfiesD_update_of_not_isFreeIn (hp := hp)]
    exacts [hφ, (S5PiProvable.isELPi hprov).2.1]

end GeneralSoundness

/-! ### Derived $\mathsf{S5\Pi^+}$ Combinators, Consistency, and Maximal Consistent Sets -/

section DerivedS5PiAndMCS
open PALKhPiFormula
variable {P : Type u}

private lemma isELPi_var (p : P) : (var p).IsELPi ↔ True := by simp [isELPi_def]
private lemma isELPi_bot : (bot : PALKhPiFormula P).IsELPi ↔ True := by simp [isELPi_def]
private lemma isELPi_and (φ ψ : PALKhPiFormula P) :
    (φ.and ψ).IsELPi ↔ φ.IsELPi ∧ ψ.IsELPi := by
  simp only [isELPi_def, isKhFree_and, isAnnounceFree_and]; tauto
private lemma isELPi_or (φ ψ : PALKhPiFormula P) :
    (φ.or ψ).IsELPi ↔ φ.IsELPi ∧ ψ.IsELPi := by
  simp only [isELPi_def, isKhFree_or, isAnnounceFree_or]; tauto
private lemma isELPi_tensor (φ ψ : PALKhPiFormula P) :
    (φ.tensor ψ).IsELPi ↔ φ.IsELPi ∧ ψ.IsELPi := by
  simp only [isELPi_def, isKhFree_tensor, isAnnounceFree_tensor]; tauto
private lemma isELPi_imp (φ ψ : PALKhPiFormula P) :
    (φ.imp ψ).IsELPi ↔ φ.IsELPi ∧ ψ.IsELPi := by
  simp only [isELPi_def, isKhFree_imp, isAnnounceFree_imp]; tauto
private lemma isELPi_k (φ : PALKhPiFormula P) : (k φ).IsELPi ↔ φ.IsELPi := by simp [isELPi_def]
private lemma isELPi_all (p : P) (φ : PALKhPiFormula P) : (all p φ).IsELPi ↔ φ.IsELPi := by
  simp [isELPi_def]
private lemma isELPi_neg (φ : PALKhPiFormula P) : φ.neg.IsELPi ↔ φ.IsELPi := by
  rw [neg_def, isELPi_imp, isELPi_bot, and_true]
private lemma isELPi_top : (top : PALKhPiFormula P).IsELPi ↔ True := by
  rw [top_def, isELPi_imp, isELPi_bot, true_and]
private lemma isELPi_biimp (φ ψ : PALKhPiFormula P) :
    (φ.biimp ψ).IsELPi ↔ φ.IsELPi ∧ ψ.IsELPi := by
  rw [biimp_def, isELPi_and, isELPi_imp, isELPi_imp]; tauto
private lemma isELPi_hatK (φ : PALKhPiFormula P) : φ.hatK.IsELPi ↔ φ.IsELPi := by
  rw [hatK_def, isELPi_neg, isELPi_k, isELPi_neg]
private lemma isELPi_ex (p : P) (φ : PALKhPiFormula P) : (ex p φ).IsELPi ↔ φ.IsELPi := by
  rw [ex_def, isELPi_neg, isELPi_all, isELPi_neg]

attribute [local simp] isELPi_var isELPi_bot isELPi_and isELPi_or isELPi_tensor isELPi_imp
  isELPi_k isELPi_all isELPi_neg isELPi_top isELPi_biimp isELPi_hatK isELPi_ex

private lemma s5Pi_taut_imp (φ ψ : PALKhPiFormula P) (hφ : φ.IsELPi) (hψ : ψ.IsELPi)
    (ht : ∀ b, φ.evalProp b = true → ψ.evalProp b = true) : S5PiProvable P (φ.imp ψ) :=
  .taut (by simp [hφ, hψ]) fun b ↦ by
    cases h : φ.evalProp b <;> simp [evalProp_imp, h, fun h' ↦ ht b h']

private lemma s5Pi_taut_imp₂ (φ₁ φ₂ ψ : PALKhPiFormula P) (h₁ : φ₁.IsELPi) (h₂ : φ₂.IsELPi)
    (hψ : ψ.IsELPi) (ht : ∀ b, φ₁.evalProp b = true → φ₂.evalProp b = true → ψ.evalProp b = true) :
    S5PiProvable P (φ₁.imp (φ₂.imp ψ)) :=
  s5Pi_taut_imp φ₁ (φ₂.imp ψ) h₁ (by simp [h₂, hψ]) fun b h1 ↦ by
    cases h2 : φ₂.evalProp b <;> simp [evalProp_imp, h2, fun h' ↦ ht b h1 h']

private lemma s5Pi_mp_taut (ψ : PALKhPiFormula P) {φ : PALKhPiFormula P}
    (h : S5PiProvable P φ) (hψ : ψ.IsELPi)
    (ht : ∀ b, φ.evalProp b = true → ψ.evalProp b = true) : S5PiProvable P ψ :=
  .mp h (s5Pi_taut_imp φ ψ h.isELPi hψ ht)

private lemma s5Pi_mp₂_taut (ψ : PALKhPiFormula P) {φ₁ φ₂ : PALKhPiFormula P}
    (h₁ : S5PiProvable P φ₁) (h₂ : S5PiProvable P φ₂) (hψ : ψ.IsELPi)
    (ht : ∀ b, φ₁.evalProp b = true → φ₂.evalProp b = true → ψ.evalProp b = true) :
    S5PiProvable P ψ :=
  .mp h₂ (.mp h₁ (s5Pi_taut_imp₂ φ₁ φ₂ ψ h₁.isELPi h₂.isELPi hψ ht))

private lemma s5Pi_biimp_mp₁ {φ ψ : PALKhPiFormula P} (h : S5PiProvable P (φ.biimp ψ)) :
    S5PiProvable P (φ.imp ψ) :=
  s5Pi_mp_taut (φ.imp ψ) h (by have := h.isELPi; simp_all) fun b hb ↦ by
    simp only [biimp_def, evalProp_and, Bool.and_eq_true] at hb; exact hb.1

private lemma s5Pi_biimp_mp₂ {φ ψ : PALKhPiFormula P} (h : S5PiProvable P (φ.biimp ψ)) :
    S5PiProvable P (ψ.imp φ) :=
  s5Pi_mp_taut (ψ.imp φ) h (by have := h.isELPi; simp_all) fun b hb ↦ by
    simp only [biimp_def, evalProp_and, Bool.and_eq_true] at hb; exact hb.2

private lemma s5Pi_biimp_of_imps {φ ψ : PALKhPiFormula P}
    (h₁ : S5PiProvable P (φ.imp ψ)) (h₂ : S5PiProvable P (ψ.imp φ)) :
    S5PiProvable P (φ.biimp ψ) :=
  s5Pi_mp₂_taut (φ.biimp ψ) h₁ h₂ (by have := h₁.isELPi; simp_all) fun b a c ↦ by
    simp [biimp_def, a, c]

lemma S5PiProvable.imp_trans {φ ψ χ : PALKhPiFormula P}
    (h₁ : S5PiProvable P (φ.imp ψ)) (h₂ : S5PiProvable P (ψ.imp χ)) :
    S5PiProvable P (φ.imp χ) :=
  s5Pi_mp₂_taut (φ.imp χ) h₁ h₂ (by have e₁ := h₁.isELPi; have e₂ := h₂.isELPi; simp_all)
    fun b h1 h2 ↦ by
      simp only [evalProp_imp] at h1 h2 ⊢
      cases hφ : φ.evalProp b <;> cases hψ : ψ.evalProp b <;>
        cases hχ : χ.evalProp b <;> simp_all

lemma S5PiProvable.biimp_refl {φ : PALKhPiFormula P} (h : φ.IsELPi) :
    S5PiProvable P (φ.biimp φ) := .taut (by simp [h]) fun b ↦ by simp [biimp_def]

lemma S5PiProvable.biimp_symm {φ ψ : PALKhPiFormula P} (h : S5PiProvable P (φ.biimp ψ)) :
    S5PiProvable P (ψ.biimp φ) := s5Pi_biimp_of_imps (s5Pi_biimp_mp₂ h) (s5Pi_biimp_mp₁ h)

lemma S5PiProvable.biimp_trans {φ ψ χ : PALKhPiFormula P}
    (h₁ : S5PiProvable P (φ.biimp ψ)) (h₂ : S5PiProvable P (ψ.biimp χ)) :
    S5PiProvable P (φ.biimp χ) :=
  s5Pi_biimp_of_imps (imp_trans (s5Pi_biimp_mp₁ h₁) (s5Pi_biimp_mp₁ h₂))
    (imp_trans (s5Pi_biimp_mp₂ h₂) (s5Pi_biimp_mp₂ h₁))

private lemma s5Pi_biimp_bin {f : PALKhPiFormula P → PALKhPiFormula P → PALKhPiFormula P}
    (op : Bool → Bool → Bool) (hEL : ∀ a b, a.IsELPi → b.IsELPi → (f a b).IsELPi)
    (heval : ∀ b a₁ a₂, (f a₁ a₂).evalProp b = op (a₁.evalProp b) (a₂.evalProp b))
    {φ₁ φ₂ ψ₁ ψ₂ : PALKhPiFormula P} (h₁ : S5PiProvable P (φ₁.biimp φ₂))
    (h₂ : S5PiProvable P (ψ₁.biimp ψ₂)) : S5PiProvable P ((f φ₁ ψ₁).biimp (f φ₂ ψ₂)) := by
  have e₁ := h₁.isELPi; have e₂ := h₂.isELPi; simp only [isELPi_biimp] at e₁ e₂
  refine s5Pi_mp₂_taut ((f φ₁ ψ₁).biimp (f φ₂ ψ₂)) h₁ h₂
    (by simp [hEL _ _ e₁.1 e₂.1, hEL _ _ e₁.2 e₂.2]) fun b h1 h2 ↦ ?_
  simp only [biimp_def, evalProp_and, evalProp_imp, heval] at h1 h2 ⊢
  cases hφ1 : φ₁.evalProp b <;> cases hφ2 : φ₂.evalProp b <;>
    cases hψ1 : ψ₁.evalProp b <;> cases hψ2 : ψ₂.evalProp b <;> simp_all

lemma S5PiProvable.biimp_and {φ₁ φ₂ ψ₁ ψ₂ : PALKhPiFormula P}
    (h₁ : S5PiProvable P (φ₁.biimp φ₂)) (h₂ : S5PiProvable P (ψ₁.biimp ψ₂)) :
    S5PiProvable P ((φ₁.and ψ₁).biimp (φ₂.and ψ₂)) :=
  s5Pi_biimp_bin (· && ·) (fun _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ↦ rfl) h₁ h₂

lemma S5PiProvable.biimp_or {φ₁ φ₂ ψ₁ ψ₂ : PALKhPiFormula P}
    (h₁ : S5PiProvable P (φ₁.biimp φ₂)) (h₂ : S5PiProvable P (ψ₁.biimp ψ₂)) :
    S5PiProvable P ((φ₁.or ψ₁).biimp (φ₂.or ψ₂)) :=
  s5Pi_biimp_bin (· || ·) (fun _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ↦ rfl) h₁ h₂

lemma S5PiProvable.biimp_tensor {φ₁ φ₂ ψ₁ ψ₂ : PALKhPiFormula P}
    (h₁ : S5PiProvable P (φ₁.biimp φ₂)) (h₂ : S5PiProvable P (ψ₁.biimp ψ₂)) :
    S5PiProvable P ((φ₁.tensor ψ₁).biimp (φ₂.tensor ψ₂)) :=
  s5Pi_biimp_bin (· || ·) (fun _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ↦ rfl) h₁ h₂

lemma S5PiProvable.biimp_imp {φ₁ φ₂ ψ₁ ψ₂ : PALKhPiFormula P}
    (h₁ : S5PiProvable P (φ₁.biimp φ₂)) (h₂ : S5PiProvable P (ψ₁.biimp ψ₂)) :
    S5PiProvable P ((φ₁.imp ψ₁).biimp (φ₂.imp ψ₂)) :=
  s5Pi_biimp_bin (fun x y ↦ !x || y) (fun _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ↦ rfl) h₁ h₂

lemma S5PiProvable.biimp_neg {φ ψ : PALKhPiFormula P} (h : S5PiProvable P (φ.biimp ψ)) :
    S5PiProvable P (φ.neg.biimp ψ.neg) := biimp_imp h (biimp_refl (by simp))

lemma S5PiProvable.biimp_k {φ ψ : PALKhPiFormula P} (h : S5PiProvable P (φ.biimp ψ)) :
    S5PiProvable P ((k φ).biimp (k ψ)) := by
  have he := h.isELPi; simp only [isELPi_biimp] at he
  exact s5Pi_biimp_of_imps (.mp (.necK (s5Pi_biimp_mp₁ h)) (.distK he.1 he.2))
    (.mp (.necK (s5Pi_biimp_mp₂ h)) (.distK he.2 he.1))

lemma S5PiProvable.biimp_hatK {φ ψ : PALKhPiFormula P} (h : S5PiProvable P (φ.biimp ψ)) :
    S5PiProvable P (φ.hatK.biimp ψ.hatK) := biimp_neg (biimp_k (biimp_neg h))

private lemma s5Pi_gen_top {p : P} {φ : PALKhPiFormula P} (h : S5PiProvable P φ) :
    S5PiProvable P (all p φ) :=
  s5Pi_mp_taut (all p φ) (.gen (p := p) (by simp) (s5Pi_mp_taut (top.imp φ) h
    (by simp [h.isELPi]) fun _ h1 ↦ by simp [evalProp_imp, h1]))
    (by simp [h.isELPi]) fun b hb ↦ by simpa [evalProp_imp, evalProp_top] using hb

lemma S5PiProvable.all_imp_all (p : P) {φ ψ : PALKhPiFormula P} (h : S5PiProvable P (φ.imp ψ)) :
    S5PiProvable P ((all p φ).imp (all p ψ)) := by
  have he := h.isELPi; simp only [isELPi_imp] at he; exact .mp (s5Pi_gen_top h) (.distA p he.1 he.2)

lemma S5PiProvable.biimp_all (p : P) {φ ψ : PALKhPiFormula P} (h : S5PiProvable P (φ.biimp ψ)) :
    S5PiProvable P ((all p φ).biimp (all p ψ)) :=
  s5Pi_biimp_of_imps (all_imp_all p (s5Pi_biimp_mp₁ h)) (all_imp_all p (s5Pi_biimp_mp₂ h))

lemma S5PiProvable.substVar_biimp {p : P} {χ φ₁ φ₂ : PALKhPiFormula P} (hχ : χ.IsELPi)
    (hff₁ : χ.IsFreeFor p φ₁) (hff₂ : χ.IsFreeFor p φ₂) (h : S5PiProvable P (φ₁.biimp φ₂)) :
    S5PiProvable P ((φ₁.substVar p χ).biimp (φ₂.substVar p χ)) := by
  have he := h.isELPi; simp only [isELPi_biimp] at he
  exact .mp (s5Pi_gen_top h) (.subforall hχ (by simp [he]) ⟨⟨hff₁, hff₂⟩, ⟨hff₂, hff₁⟩⟩)

/-- Alpha-renaming equivalence in $\mathsf{S5\Pi^+}$. -/
theorem S5PiProvable.all_biimp_all_substVar {p q : P} {φ : PALKhPiFormula P}
    (hφ : φ.IsELPi) (hq : q ∉ φ.allVarList) :
    S5PiProvable P ((all p φ).biimp (all q (φ.substVar p (.var q)))) := by
  have hswap : ∀ (ψ : PALKhPiFormula P), ψ.IsKhFree → q ∉ ψ.allVarList →
      (ψ.substVar p (.var q)).substVar q (.var p) = ψ := fun ψ hψ hqψ ↦ by
    induction ψ with
    | var r =>
      have hrq : r ≠ q := fun e ↦ hqψ (by simp [e])
      by_cases hrp : r = p <;> simp [hrp, hrq]
    | bot => rfl
    | and _ _ _ _ | or _ _ _ _ | tensor _ _ _ _ | imp _ _ _ _
    | announce _ _ _ _ => simp_all [List.mem_append, not_or]
    | k _ ih => exact congrArg k (ih hψ hqψ)
    | kh _ => exact hψ.elim
    | all r _ ih =>
      simp only [allVarList_all, List.mem_cons, not_or] at hqψ
      by_cases hrp : r = p
      · subst hrp; rw [substVar_all_self]
        exact substVar_of_not_isFreeIn fun hf ↦ hqψ.2 (mem_allVarList_of_isFreeIn hf.2)
      · simp [hrp, Ne.symm hqψ.1, ih hψ hqψ.2]
  have hff : ∀ (ψ : PALKhPiFormula P), q ∉ ψ.allVarList →
      (var p).IsFreeFor q (ψ.substVar p (.var q)) := fun ψ hqψ ↦ by
    induction ψ with
    | var r =>
      by_cases h : r = p
      · subst h; rw [substVar_var_self]; trivial
      · rw [substVar_var_of_ne h]; trivial
    | bot | kh _ => trivial
    | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
    | announce _ _ ih₁ ih₂ =>
      simp only [allVarList_and, allVarList_or, allVarList_tensor, allVarList_imp,
        allVarList_announce, List.mem_append, not_or] at hqψ
      exact ⟨ih₁ hqψ.1, ih₂ hqψ.2⟩
    | k _ ih => exact ih hqψ
    | all r _ ih =>
      simp only [allVarList_all, List.mem_cons, not_or] at hqψ
      by_cases hrp : r = p
      · subst hrp; rw [substVar_all_self]
        exact isFreeFor_of_not_isFreeIn (.var r) fun hc ↦ hqψ.2 (mem_allVarList_of_isFreeIn hc.2)
      · rw [substVar_all_of_ne hrp]; exact Or.inr ⟨fun _ hf ↦ hrp hf, ih hqψ.2⟩
  have hnf : p ≠ q → ∀ (ψ : PALKhPiFormula P), ψ.IsKhFree →
      ¬ (ψ.substVar p (.var q)).IsFreeIn p := fun hpq ψ hψ ↦ by
    induction ψ with
    | var r => by_cases hrp : r = p <;> simp [hrp, hpq, Ne.symm]
    | bot => simp
    | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
    | announce _ _ ih₁ ih₂ => simp [ih₁ hψ.1, ih₂ hψ.2]
    | k _ ih => exact ih hψ
    | kh _ => exact hψ.elim
    | all r _ ih =>
      by_cases hrp : r = p
      · subst hrp; simp
      · rw [substVar_all_of_ne hrp]; simp [Ne.symm hrp, ih hψ]
  have h1 : S5PiProvable P ((all p φ).imp (all q (φ.substVar p (.var q)))) :=
    .gen (fun hf ↦ hq (mem_allVarList_of_isFreeIn hf.2))
      (.subforall (by simp) hφ (isFreeFor_of_not_isFreeIn_var hq))
  have h2 : S5PiProvable P ((all q (φ.substVar p (.var q))).imp
      (all p ((φ.substVar p (.var q)).substVar q (.var p)))) :=
    .gen (fun hf ↦ by
        by_cases hpq : p = q
        · subst hpq; simp at hf
        · exact hnf hpq φ hφ.1 hf.2)
      (.subforall (by simp) (IsELPi.substVar (by simp) hφ) (hff φ hq))
  rw [hswap φ hφ.1 hq] at h2; exact s5Pi_biimp_of_imps h1 h2

/-- Vacuous quantification equivalence in $\mathsf{S5\Pi^+}$. -/
theorem S5PiProvable.not_isFreeIn_biimp_all {p : P} {χ : PALKhPiFormula P}
    (hχ : χ.IsELPi) (hp : ¬ χ.IsFreeIn p) : S5PiProvable P (χ.biimp (all p χ)) := by
  have h1 : S5PiProvable P (χ.imp (all p χ)) :=
    .gen hp (.taut (by simp [hχ]) fun b ↦ by simp [evalProp_imp])
  have h2 : S5PiProvable P ((all p χ).imp (χ.substVar p (.var p))) :=
    .subforall (by simp) hχ (isFreeFor_of_not_isFreeIn (.var p) hp)
  rw [substVar_var_self_eq] at h2; exact s5Pi_biimp_of_imps h1 h2

private lemma s5Pi_sub_self {p : P} {φ : PALKhPiFormula P} (hφ : φ.IsELPi) :
    S5PiProvable P ((all p φ).imp φ) := by
  have hff : ∀ ψ : PALKhPiFormula P, (var p).IsFreeFor p ψ := fun ψ ↦ by
    induction ψ with
    | var _ | bot | kh _ => trivial
    | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂
    | imp _ _ ih₁ ih₂ | announce _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
    | k _ ih => exact ih
    | all q _ ih =>
      by_cases h : q = p
      · exact Or.inl h
      · exact Or.inr ⟨fun _ hf ↦ h hf, ih⟩
  simpa only [substVar_var_self_eq] using
    S5PiProvable.subforall (p := p) (ψ := .var p) (φ := φ) (by simp) hφ (hff φ)

/-- Derived $C_0$-form theorem in $\mathsf{S5\Pi^+}$:
$\vdash \exists p\,((\exists p\,\psi) \to \psi)$. -/
theorem S5PiProvable.c0Form (p : P) {ψ : PALKhPiFormula P} (hψ : ψ.IsELPi) :
    S5PiProvable P (ex p ((ex p ψ).imp ψ)) := by
  let exψ := ex p ψ; let γ := exψ.imp ψ
  have h1 := imp_trans (all_imp_all p (s5Pi_taut_imp γ.neg exψ (by simp [γ, exψ, hψ])
    (by simp [exψ, hψ]) fun b hb ↦ by
      simp only [γ, neg_def, evalProp_imp, evalProp_bot] at hb
      cases h1 : exψ.evalProp b <;> cases h2 : ψ.evalProp b <;> simp_all))
    (s5Pi_sub_self (by simp [exψ, hψ]))
  have h2 := all_imp_all p (s5Pi_taut_imp γ.neg ψ.neg (by simp [γ, exψ, hψ]) (by simp [hψ])
    fun b hb ↦ by
      simp only [γ, neg_def, evalProp_imp, evalProp_bot] at hb ⊢
      cases h1 : exψ.evalProp b <;> cases h2 : ψ.evalProp b <;> simp_all)
  exact s5Pi_mp₂_taut (ex p γ) h1 h2 (by simp [γ, exψ, hψ]) fun b ha hb ↦ by
    simp only [exψ, ex_def, neg_def, evalProp_imp, evalProp_bot] at ha hb ⊢
    cases h1 : (all p (γ.imp .bot)).evalProp b <;>
      cases h2 : (all p (ψ.imp .bot)).evalProp b <;> simp_all

/-- Derived $C_1$-form theorem in $\mathsf{S5\Pi^+}$:
$\vdash \exists p\,(\widehat{\mathsf{K}}\eta \to
\widehat{\mathsf{K}}(\eta \land ((\exists p\,\psi)\to \psi)))$
whenever `p` is not free in `η`. -/
theorem S5PiProvable.c1Form {p : P} {η ψ : PALKhPiFormula P}
    (hη : η.IsELPi) (hψ : ψ.IsELPi) (hp : ¬ η.IsFreeIn p) :
    S5PiProvable P (ex p (η.hatK.imp (η.and ((ex p ψ).imp ψ)).hatK)) := by
  let γ := (ex p ψ).imp ψ; let θ := η.hatK.imp (η.and γ).hatK
  have hγ : γ.IsELPi := by simp [γ, hψ]
  have h1 := imp_trans (all_imp_all p (s5Pi_taut_imp θ.neg η.hatK (by simp [θ, hη, hγ])
    (by simp [hη]) fun b hb ↦ by
      simp only [θ, neg_def, evalProp_imp, evalProp_bot] at hb
      cases h1 : η.hatK.evalProp b <;> cases h2 : (η.and γ).hatK.evalProp b <;> simp_all))
    (s5Pi_sub_self (by simp [hη]))
  have h3 := all_imp_all p (s5Pi_taut_imp θ.neg (k (η.and γ).neg) (by simp [θ, hη, hγ])
    (by simp [hη, hγ]) fun b hb ↦ by
      simp only [θ, hatK_def, neg_def, evalProp_imp, evalProp_bot] at hb ⊢
      cases h1 : (k η.neg).evalProp b <;> cases h2 : (k (η.and γ).neg).evalProp b <;> simp_all)
  have h4 := all_imp_all p (s5Pi_taut_imp (η.and γ).neg (η.imp γ.neg) (by simp [hη, hγ])
    (by simp [hη, hγ]) fun b hb ↦ by
      simp only [neg_def, evalProp_imp, evalProp_and, evalProp_bot] at hb ⊢
      cases h1 : η.evalProp b <;> cases h2 : γ.evalProp b <;> simp_all)
  have h7a := s5Pi_mp₂_taut ((all p (η.and γ).neg).imp (η.imp (all p γ.neg)))
    (imp_trans h4 (.distA p hη (by simp [hγ])))
    (s5Pi_biimp_mp₁ (not_isFreeIn_biimp_all hη hp)) (by simp [hη, hγ]) fun b ha hb ↦ by
      simp only [evalProp_imp] at ha hb ⊢
      cases h1 : (all p (η.and γ).neg).evalProp b <;> cases h2 : (all p η).evalProp b <;>
        cases h3 : (all p γ.neg).evalProp b <;> cases h4 : η.evalProp b <;> simp_all
  have h7 := s5Pi_mp₂_taut ((all p (η.and γ).neg).imp η.neg) h7a (c0Form p hψ) (by simp [hη, hγ])
    fun b ha hc ↦ by
      simp only [γ, ex_def, neg_def, evalProp_imp, evalProp_bot] at ha hc ⊢
      cases h1 : (all p ((η.and (((all p (ψ.imp .bot)).imp .bot).imp ψ)).imp .bot)).evalProp b <;>
        cases h2 : (all p ((((all p (ψ.imp .bot)).imp .bot).imp ψ).imp .bot)).evalProp b <;>
        cases h3 : η.evalProp b <;> simp_all
  have h8 := S5PiProvable.mp (.necK h7) (.distK (by simp [hη, hγ]) (by simp [hη]))
  exact s5Pi_mp₂_taut (ex p θ) h1 (imp_trans (imp_trans h3 (.barcan p (by simp [hη, hγ]))) h8)
    (by simp [θ, hη, hγ]) fun b ha hb ↦ by
      simp only [ex_def, hatK_def, neg_def, evalProp_imp, evalProp_bot] at ha hb ⊢
      cases h1 : (all p (θ.imp .bot)).evalProp b <;>
        cases h2 : (k (η.imp .bot)).evalProp b <;> simp_all

/-- Conjunction of a list of formulas, defaulting to `top` on `[]`. -/
def listAnd : List (PALKhPiFormula P) → PALKhPiFormula P
  | [] => top
  | φ :: L => φ.and (listAnd L)

lemma listAnd_isELPi {L : List (PALKhPiFormula P)} (h : ∀ φ ∈ L, φ.IsELPi) :
    (listAnd L).IsELPi := by
  induction L with
  | nil => simp [listAnd]
  | cons φ L ih =>
    simp [listAnd, h φ List.mem_cons_self, ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ)]

lemma listAnd_isELPi_iff {L : List (PALKhPiFormula P)} :
    (listAnd L).IsELPi ↔ ∀ φ ∈ L, φ.IsELPi := by
  refine ⟨fun h φ hφ ↦ ?_, listAnd_isELPi⟩
  induction L with
  | nil => cases hφ
  | cons ψ L ih =>
    simp only [listAnd, isELPi_and] at h
    exact (List.mem_cons.mp hφ).elim (fun e ↦ e ▸ h.1) (ih h.2)

lemma evalProp_listAnd_eq_true_iff (b : PALKhPiFormula P → Bool) (L : List (PALKhPiFormula P)) :
    (listAnd L).evalProp b = true ↔ ∀ φ ∈ L, φ.evalProp b = true := by
  induction L <;> simp [listAnd, *]

private lemma not_isFreeIn_listAnd {a : P} {L : List (PALKhPiFormula P)}
    (h : ∀ γ ∈ L, ¬ γ.IsFreeIn a) : ¬ (listAnd L).IsFreeIn a := by
  induction L with
  | nil => simp [listAnd]
  | cons γ L ih =>
    simp only [listAnd, isFreeIn_and, not_or]
    exact ⟨h γ List.mem_cons_self, ih fun δ hδ ↦ h δ (List.mem_cons_of_mem γ hδ)⟩

lemma s5Pi_listAnd_imp_listAnd {L₁ L₂ : List (PALKhPiFormula P)}
    (h₁ : ∀ γ ∈ L₁, γ.IsELPi) (h₂ : ∀ γ ∈ L₂, γ.IsELPi) (hsub : ∀ γ ∈ L₁, γ ∈ L₂) :
    S5PiProvable P ((listAnd L₂).imp (listAnd L₁)) :=
  s5Pi_taut_imp (listAnd L₂) (listAnd L₁) (listAnd_isELPi h₂) (listAnd_isELPi h₁) fun b h ↦
    (evalProp_listAnd_eq_true_iff b L₁).mpr fun γ hγ ↦
      (evalProp_listAnd_eq_true_iff b L₂).mp h γ (hsub γ hγ)

lemma s5Pi_k_listAnd {L : List (PALKhPiFormula P)} (hL : ∀ γ ∈ L, γ.IsELPi) :
    S5PiProvable P ((listAnd (L.map k)).imp (k (listAnd L))) := by
  induction L with
  | nil =>
    exact s5Pi_mp_taut ((listAnd (([] : List (PALKhPiFormula P)).map k)).imp (k (listAnd [])))
      (S5PiProvable.necK (.taut (φ := top) (by simp) fun _ ↦ by simp))
      (by simp [listAnd]) fun b h ↦ by simp [listAnd, h]
  | cons φ L ih =>
    have hφ := hL φ List.mem_cons_self
    have hL' : ∀ γ ∈ L, γ.IsELPi := fun γ hγ ↦ hL γ (List.mem_cons_of_mem φ hγ)
    have hEL := listAnd_isELPi hL'
    have hnec := S5PiProvable.necK (s5Pi_taut_imp₂ φ (listAnd L) (φ.and (listAnd L)) hφ hEL
      (by simp [hφ, hEL]) fun b ha hb ↦ by simp [ha, hb])
    have hcomb := S5PiProvable.imp_trans
      (.mp hnec (.distK hφ (by simp [hφ, hEL]))) (.distK hEL (by simp [hφ, hEL]))
    have hML : (listAnd (L.map k)).IsELPi := listAnd_isELPi fun _ hm ↦ by
      rcases List.mem_map.mp hm with ⟨γ, hγ, rfl⟩; simpa using hL' γ hγ
    exact s5Pi_mp₂_taut ((listAnd ((φ :: L).map k)).imp (k (listAnd (φ :: L)))) hcomb (ih hL')
      (by rw [List.map_cons]; simp [listAnd, hφ, hEL, hML]) fun b ha hb ↦ by
        rw [List.map_cons]; simp only [listAnd, evalProp_and, evalProp_imp] at ha hb ⊢
        cases h1 : (k φ).evalProp b <;> cases h2 : (listAnd (L.map k)).evalProp b <;>
          cases h3 : (k (listAnd L)).evalProp b <;>
          cases h4 : (k (φ.and (listAnd L))).evalProp b <;> simp_all

/-- Consistency of a formula set with respect to $\mathsf{S5\Pi^+}$. -/
def S5PiConsistent (Γ : Set (PALKhPiFormula P)) : Prop :=
  ∀ L : List (PALKhPiFormula P), (∀ γ ∈ L, γ ∈ Γ) → ¬ S5PiProvable P (listAnd L).neg

/-- Maximal $\mathsf{S5\Pi^+}$-consistent set inside the $\mathbf{EL\Pi}$ fragment. -/
def IsS5PiMCS (Γ : Set (PALKhPiFormula P)) : Prop :=
  S5PiConsistent Γ ∧ (∀ φ ∈ Γ, φ.IsELPi) ∧
    (∀ φ : PALKhPiFormula P, φ.IsELPi → φ ∈ Γ ∨ φ.neg ∈ Γ)

lemma s5PiConsistent_singleton_neg {φ : PALKhPiFormula P} (hEL : φ.IsELPi)
    (hnp : ¬ S5PiProvable P φ) : S5PiConsistent {φ.neg} := by
  intro L hL hp
  have himp := s5Pi_taut_imp φ.neg (listAnd L) (by simp [hEL])
    (listAnd_isELPi fun γ hγ ↦ by rw [hL γ hγ]; simp [hEL])
    fun b h ↦ (evalProp_listAnd_eq_true_iff b L).mpr fun γ hγ ↦ (hL γ hγ) ▸ h
  exact hnp (s5Pi_mp₂_taut φ hp himp hEL fun b h1 h2 ↦ by
    simp only [neg_def, evalProp_imp, evalProp_bot] at h1 h2
    cases hφ : φ.evalProp b <;> cases hL' : (listAnd L).evalProp b <;> simp_all)

private lemma s5PiConsistent_filter_step {Γ : Set (PALKhPiFormula P)}
    {χ : PALKhPiFormula P} (hχ : χ.IsELPi) {L : List (PALKhPiFormula P)}
    (hL : ∀ γ ∈ L, γ ∈ insert χ Γ) (hp : S5PiProvable P (listAnd L).neg) :
    ∃ L' : List (PALKhPiFormula P), (∀ γ ∈ L', γ ∈ Γ) ∧ (∀ γ ∈ L', γ.IsELPi) ∧
      S5PiProvable P ((listAnd L').imp χ.neg) := by
  classical
  let L' := L.filter (· ≠ χ)
  have hL'_mem : ∀ γ ∈ L', γ ∈ Γ := fun γ hγ ↦
    (hL γ (List.mem_filter.mp hγ).1).resolve_left (of_decide_eq_true (List.mem_filter.mp hγ).2)
  have hL_EL := listAnd_isELPi_iff.mp ((isELPi_neg _).mp hp.isELPi)
  have hL'_EL : ∀ γ ∈ L', γ.IsELPi := fun γ hγ ↦ hL_EL γ (List.mem_filter.mp hγ).1
  have hL_imp := s5Pi_taut_imp (χ.and (listAnd L')) (listAnd L)
    (by simp [hχ, listAnd_isELPi hL'_EL]) (listAnd_isELPi hL_EL) fun b h ↦ by
      simp only [evalProp_and, Bool.and_eq_true] at h
      exact (evalProp_listAnd_eq_true_iff b L).mpr fun γ hγ ↦
        if heq : γ = χ then heq ▸ h.1 else (evalProp_listAnd_eq_true_iff b L').mp h.2 γ
          (List.mem_filter.mpr ⟨hγ, decide_eq_true heq⟩)
  exact ⟨L', hL'_mem, hL'_EL, s5Pi_mp_taut ((listAnd L').imp χ.neg)
    (S5PiProvable.imp_trans hL_imp hp) (by simp [hχ, listAnd_isELPi hL'_EL]) fun b h ↦ by
      simp only [neg_def, evalProp_imp, evalProp_and, evalProp_bot] at h ⊢
      cases h1 : χ.evalProp b <;> cases h2 : (listAnd L').evalProp b <;> simp_all⟩

lemma s5PiConsistent_insert_of_ex {Γ : Set (PALKhPiFormula P)} (hcon : S5PiConsistent Γ)
    {p a : P} {ψ : PALKhPiFormula P} (hex : S5PiProvable P (ex p ψ))
    (haΓ : ∀ γ ∈ Γ, ¬ γ.IsFreeIn a) (haψ : a ∉ ψ.allVarList) :
    S5PiConsistent (insert (ψ.substVar p (.var a)) Γ) := by
  intro L hL hp
  have hψEL := (isELPi_ex p ψ).mp hex.isELPi
  obtain ⟨L', hL'_mem, hL'_EL, hL'_imp⟩ :=
    s5PiConsistent_filter_step (IsELPi.substVar (by simp) hψEL) hL hp
  rw [← substVar_neg] at hL'_imp
  have hgen := S5PiProvable.gen (not_isFreeIn_listAnd fun γ hγ ↦ haΓ γ (hL'_mem γ hγ)) hL'_imp
  have hbi := S5PiProvable.all_biimp_all_substVar (p := p) (q := a)
    (φ := ψ.neg) (by simp [hψEL]) (by simpa using haψ)
  exact hcon L' hL'_mem (s5Pi_mp₂_taut (listAnd L').neg hex
    (S5PiProvable.imp_trans hgen (s5Pi_biimp_mp₂ hbi)) (by simp [listAnd_isELPi hL'_EL])
    fun b ha hb ↦ by
      simp only [ex_def, neg_def, evalProp_imp, evalProp_bot] at ha hb ⊢
      cases h1 : (listAnd L').evalProp b <;>
        cases h2 : (all p (ψ.imp .bot)).evalProp b <;> simp_all)

private def encPL (e : P → ℕ) : PLTensorFormula P → ℕ
  | .var p => Nat.pair 0 (e p) | .bot => Nat.pair 1 0
  | .and α β => Nat.pair 2 (Nat.pair (encPL e α) (encPL e β))
  | .or α β => Nat.pair 3 (Nat.pair (encPL e α) (encPL e β))
  | .imp α β => Nat.pair 4 (Nat.pair (encPL e α) (encPL e β))
  | .tensor α β => Nat.pair 5 (Nat.pair (encPL e α) (encPL e β))

private def encFormula (e : P → ℕ) : PALKhPiFormula P → ℕ
  | .var p => Nat.pair 0 (e p) | .bot => Nat.pair 1 0
  | .and φ ψ => Nat.pair 2 (Nat.pair (encFormula e φ) (encFormula e ψ))
  | .or φ ψ => Nat.pair 3 (Nat.pair (encFormula e φ) (encFormula e ψ))
  | .tensor φ ψ => Nat.pair 4 (Nat.pair (encFormula e φ) (encFormula e ψ))
  | .imp φ ψ => Nat.pair 5 (Nat.pair (encFormula e φ) (encFormula e ψ))
  | .k φ => Nat.pair 6 (encFormula e φ) | .kh α => Nat.pair 7 (encPL e α)
  | .all p φ => Nat.pair 8 (Nat.pair (e p) (encFormula e φ))
  | .announce φ ψ => Nat.pair 9 (Nat.pair (encFormula e φ) (encFormula e ψ))

lemma countable_palKhPiFormula [Countable P] : Countable (PALKhPiFormula P) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat P
  have hPL : Function.Injective (encPL e) := fun α ↦ by
    induction α with
    | var p => intro β h; cases β <;> simp_all [encPL, Nat.pair_eq_pair, he.eq_iff]
    | bot => intro β h; cases β <;> simp_all [encPL, Nat.pair_eq_pair]
    | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ =>
      intro β h; cases β <;> simp only [encPL, Nat.pair_eq_pair] at h <;>
        first | exact absurd h.1 (by decide) | exact congrArg₂ _ (ih₁ h.2.1) (ih₂ h.2.2)
  refine Function.Injective.countable (f := encFormula e) fun φ ↦ ?_
  induction φ with
  | var p => intro ψ h; cases ψ <;> simp_all [encFormula, Nat.pair_eq_pair, he.eq_iff]
  | bot => intro ψ h; cases ψ <;> simp_all [encFormula, Nat.pair_eq_pair]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | tensor _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂
  | announce _ _ ih₁ ih₂ =>
    intro ψ h; cases ψ <;> simp only [encFormula, Nat.pair_eq_pair] at h <;>
      first | exact absurd h.1 (by decide) | exact congrArg₂ _ (ih₁ h.2.1) (ih₂ h.2.2)
  | k _ ih =>
    intro ψ h; cases ψ <;> simp only [encFormula, Nat.pair_eq_pair] at h <;>
      first | exact absurd h.1 (by decide) | exact congrArg _ (ih h.2)
  | kh α => intro ψ h; cases ψ <;> simp_all [encFormula, Nat.pair_eq_pair, hPL.eq_iff]
  | all p _ ih =>
    intro ψ h; cases ψ <;> simp only [encFormula, Nat.pair_eq_pair] at h <;>
      first | exact absurd h.1 (by decide) | exact congrArg₂ _ (he h.2.1) (ih h.2.2)

lemma s5PiConsistent_iUnion {C : ℕ → Set (PALKhPiFormula P)}
    (hmono : ∀ m n, m ≤ n → C m ⊆ C n) (hcon : ∀ n, S5PiConsistent (C n)) :
    S5PiConsistent (⋃ n : ℕ, C n) := by
  intro L hL hp
  suffices ∀ L₀ : List (PALKhPiFormula P),
      (∀ γ ∈ L₀, γ ∈ ⋃ n, C n) → ∃ N, ∀ γ ∈ L₀, γ ∈ C N by
    obtain ⟨N, hN⟩ := this L hL; exact hcon N L hN hp
  intro L₀; induction L₀ with
  | nil => exact fun _ ↦ ⟨0, fun _ h ↦ by cases h⟩
  | cons γ L₀ ih =>
    intro hL₀; obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp (hL₀ γ List.mem_cons_self)
    obtain ⟨n₂, hn₂⟩ := ih fun δ hδ ↦ hL₀ δ (List.mem_cons_of_mem γ hδ)
    exact ⟨max n₁ n₂, fun δ hδ ↦ (List.mem_cons.mp hδ).elim
      (fun h ↦ h ▸ hmono _ _ (le_max_left _ _) hn₁)
      (fun h ↦ hmono _ _ (le_max_right _ _) (hn₂ δ h))⟩

private lemma s5PiConsistent_insert_or_neg {Γ : Set (PALKhPiFormula P)}
    (hcon : S5PiConsistent Γ) {φ : PALKhPiFormula P} (hEL : φ.IsELPi) :
    S5PiConsistent (insert φ Γ) ∨ S5PiConsistent (insert φ.neg Γ) := by
  by_contra h; simp only [not_or, S5PiConsistent, not_forall, not_not] at h
  rcases h with ⟨⟨L₁, hL₁, hp₁⟩, ⟨L₂, hL₂, hp₂⟩⟩
  obtain ⟨L₁', hL₁'m, hL₁'E, hq₁⟩ := s5PiConsistent_filter_step hEL hL₁ hp₁
  obtain ⟨L₂', hL₂'m, hL₂'E, hq₂⟩ := s5PiConsistent_filter_step (by simp [hEL]) hL₂ hp₂
  have hA₁₂ := listAnd_isELPi fun γ hγ ↦ (List.mem_append.mp hγ).elim (hL₁'E γ) (hL₂'E γ)
  refine hcon (L₁' ++ L₂') (fun γ hγ ↦ (List.mem_append.mp hγ).elim (hL₁'m γ) (hL₂'m γ))
    (s5Pi_mp₂_taut (listAnd (L₁' ++ L₂')).neg hq₁ hq₂ (by simp [hA₁₂]) fun b ha hb ↦ ?_)
  simp only [neg_def, evalProp_imp, evalProp_bot] at ha hb ⊢
  by_cases h12 : (listAnd (L₁' ++ L₂')).evalProp b = true
  · have hm1 := (evalProp_listAnd_eq_true_iff b L₁').mpr fun γ hγ ↦
      (evalProp_listAnd_eq_true_iff b (L₁' ++ L₂')).mp h12 γ (List.mem_append_left _ hγ)
    have hm2 := (evalProp_listAnd_eq_true_iff b L₂').mpr fun γ hγ ↦
      (evalProp_listAnd_eq_true_iff b (L₁' ++ L₂')).mp h12 γ (List.mem_append_right _ hγ)
    cases hφ : φ.evalProp b <;> simp_all
  · simp [Bool.eq_false_iff.mpr h12]

private noncomputable def mcsChain (Γ : Set (PALKhPiFormula P))
    (enum : ℕ → PALKhPiFormula P) : ℕ → Set (PALKhPiFormula P)
  | 0 => Γ
  | n + 1 => let S := mcsChain Γ enum n
    @ite _ ((enum n).IsELPi ∧ S5PiConsistent (insert (enum n) S))
      (Classical.propDecidable _) (insert (enum n) S) S

private lemma mcsChain_mono (Γ : Set (PALKhPiFormula P)) (enum : ℕ → PALKhPiFormula P)
    {m n : ℕ} (h : m ≤ n) : mcsChain Γ enum m ⊆ mcsChain Γ enum n := by
  classical
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => intro x hx; dsimp only [mcsChain]; split_ifs; exacts [Or.inr (ih hx), ih hx]

private lemma mcsChain_props {Γ : Set (PALKhPiFormula P)} (hcon : S5PiConsistent Γ)
    (hEL : ∀ γ ∈ Γ, γ.IsELPi) (enum : ℕ → PALKhPiFormula P) (n : ℕ) :
    S5PiConsistent (mcsChain Γ enum n) ∧ ∀ γ ∈ mcsChain Γ enum n, γ.IsELPi := by
  classical
  induction n with
  | zero => exact ⟨hcon, hEL⟩
  | succ n ih =>
    dsimp only [mcsChain]; split_ifs with h
    · exact ⟨h.2, fun γ hγ ↦ hγ.elim (fun e ↦ e ▸ h.1) (ih.2 γ)⟩
    · exact ih

/-- Lindenbaum extension lemma: over a countable atom alphabet `P`, every
$\mathsf{S5\Pi^+}$-consistent $\mathbf{EL\Pi}$ formula set extends to an `IsS5PiMCS`. -/
theorem exists_isS5PiMCS_of_consistent [Countable P] {Γ : Set (PALKhPiFormula P)}
    (hcon : S5PiConsistent Γ) (hEL : ∀ γ ∈ Γ, γ.IsELPi) :
    ∃ M : Set (PALKhPiFormula P), Γ ⊆ M ∧ IsS5PiMCS M := by
  classical
  have : Countable (PALKhPiFormula P) := countable_palKhPiFormula
  have : Nonempty (PALKhPiFormula P) := ⟨.bot⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (PALKhPiFormula P)
  refine ⟨⋃ n : ℕ, mcsChain Γ enum n, fun γ hγ ↦ Set.mem_iUnion.mpr ⟨0, hγ⟩,
    s5PiConsistent_iUnion (fun _ _ h ↦ mcsChain_mono Γ enum h)
      (fun n ↦ (mcsChain_props hcon hEL enum n).1),
    fun φ hφ ↦ let ⟨n, hn⟩ := Set.mem_iUnion.mp hφ; (mcsChain_props hcon hEL enum n).2 φ hn, ?_⟩
  intro φ hφEL; obtain ⟨n, rfl⟩ := henum φ
  by_cases hc : S5PiConsistent (insert (enum n) (mcsChain Γ enum n))
  · left; refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩; dsimp only [mcsChain]; split_ifs with h
    · exact Set.mem_insert _ _
    · exact absurd ⟨hφEL, hc⟩ h
  · right; obtain ⟨m, hm⟩ := henum (enum n).neg
    have hc' : S5PiConsistent (insert (enum n).neg (mcsChain Γ enum (max n m))) :=
      (s5PiConsistent_insert_or_neg (mcsChain_props hcon hEL enum (max n m)).1 hφEL).resolve_left
        fun hpos ↦ hc fun L hL hp ↦ hpos L (fun γ hγ ↦ (hL γ hγ).elim Or.inl
          fun hγ' ↦ Or.inr (mcsChain_mono Γ enum (le_max_left _ _) hγ')) hp
    have hc'' : S5PiConsistent (insert (enum m) (mcsChain Γ enum m)) :=
      hm ▸ fun L hL hp ↦ hc' L (fun γ hγ ↦ (hL γ hγ).elim Or.inl
        fun hγ' ↦ Or.inr (mcsChain_mono Γ enum (le_max_right _ _) hγ')) hp
    refine Set.mem_iUnion.mpr ⟨m + 1, ?_⟩; dsimp only [mcsChain]; split_ifs with h
    · rw [hm]; exact Set.mem_insert _ _
    · exact absurd ⟨hm.symm ▸ (by simp [hφEL]), hc''⟩ h

lemma isS5PiMCS_mem_of_provable {M : Set (PALKhPiFormula P)} (hM : IsS5PiMCS M)
    {φ : PALKhPiFormula P} (hp : S5PiProvable P φ) : φ ∈ M :=
  (hM.2.2 φ hp.isELPi).resolve_right fun hn ↦
    hM.1 [φ.neg] (fun γ hγ ↦ (List.mem_singleton.mp hγ) ▸ hn)
      (s5Pi_mp_taut (listAnd [φ.neg]).neg hp (by simp [listAnd, hp.isELPi])
        fun b h ↦ by simp [listAnd, neg_def, h])

lemma isS5PiMCS_bot_notMem {M : Set (PALKhPiFormula P)} (hM : IsS5PiMCS M) :
    (bot : PALKhPiFormula P) ∉ M := fun h ↦
  hM.1 [.bot] (fun γ hγ ↦ (List.mem_singleton.mp hγ) ▸ h)
    (.taut (by simp [listAnd]) fun b ↦ by simp [listAnd, neg_def])

lemma isS5PiMCS_neg_iff {M : Set (PALKhPiFormula P)} (hM : IsS5PiMCS M)
    {φ : PALKhPiFormula P} (hEL : φ.IsELPi) : φ.neg ∈ M ↔ φ ∉ M := by
  refine ⟨fun hn h ↦ hM.1 [φ, φ.neg] (fun γ hγ ↦ ?_) ?_,
    fun hnot ↦ (hM.2.2 φ hEL).resolve_left hnot⟩
  · exact (List.mem_cons.mp hγ).elim (fun e ↦ e ▸ h) fun hγ' ↦ (List.mem_singleton.mp hγ') ▸ hn
  · exact .taut (by simp [listAnd, hEL]) fun b ↦ by
      simp only [listAnd, neg_def, evalProp_imp, evalProp_and, evalProp_top, evalProp_bot]
      cases φ.evalProp b <;> rfl

lemma isS5PiMCS_eq_of_subset {M₁ M₂ : Set (PALKhPiFormula P)} (h₁ : IsS5PiMCS M₁)
    (h₂ : IsS5PiMCS M₂) (hsub : M₁ ⊆ M₂) : M₁ = M₂ :=
  Set.Subset.antisymm hsub fun φ hφ ↦ (h₁.2.2 φ (h₂.2.1 φ hφ)).resolve_right
    fun hn ↦ (isS5PiMCS_neg_iff h₂ (h₂.2.1 φ hφ)).mp (hsub hn) hφ

lemma isS5PiMCS_mp {M : Set (PALKhPiFormula P)} (hM : IsS5PiMCS M)
    {φ ψ : PALKhPiFormula P} (hφ : φ ∈ M) (himp : φ.imp ψ ∈ M) : ψ ∈ M := by
  have hEL := hM.2.1 _ himp; simp only [isELPi_imp] at hEL
  refine (hM.2.2 ψ hEL.2).resolve_right fun hn ↦ hM.1 [φ, φ.imp ψ, ψ.neg] (fun γ hγ ↦ ?_) ?_
  · rcases List.mem_cons.mp hγ with rfl | hγ'
    · exact hφ
    · exact (List.mem_cons.mp hγ').elim (fun e ↦ e ▸ himp) fun hγ'' ↦
        (List.mem_singleton.mp hγ'') ▸ hn
  · exact .taut (by simp [listAnd, hEL.1, hEL.2]) fun b ↦ by
      simp only [listAnd, neg_def, evalProp_imp, evalProp_and, evalProp_top, evalProp_bot]
      cases φ.evalProp b <;> cases ψ.evalProp b <;> rfl

private lemma isS5PiMCS_mp_taut {M : Set (PALKhPiFormula P)} (hM : IsS5PiMCS M)
    {φ ψ : PALKhPiFormula P} (hφ : φ ∈ M)
    (ht : ∀ b, φ.evalProp b = true → ψ.evalProp b = true) (hψ : ψ.IsELPi) : ψ ∈ M :=
  isS5PiMCS_mp hM hφ (isS5PiMCS_mem_of_provable hM (s5Pi_taut_imp φ ψ (hM.2.1 _ hφ) hψ ht))

private lemma isS5PiMCS_mp₂_taut {M : Set (PALKhPiFormula P)} (hM : IsS5PiMCS M)
    {φ₁ φ₂ ψ : PALKhPiFormula P} (h₁ : φ₁ ∈ M) (h₂ : φ₂ ∈ M)
    (ht : ∀ b, φ₁.evalProp b = true → φ₂.evalProp b = true → ψ.evalProp b = true)
    (hψ : ψ.IsELPi) : ψ ∈ M :=
  isS5PiMCS_mp hM h₂ (isS5PiMCS_mp hM h₁
    (isS5PiMCS_mem_of_provable hM (s5Pi_taut_imp₂ φ₁ φ₂ ψ (hM.2.1 _ h₁) (hM.2.1 _ h₂) hψ ht)))

lemma isS5PiMCS_imp_iff {M : Set (PALKhPiFormula P)} (hM : IsS5PiMCS M)
    {φ ψ : PALKhPiFormula P} (hφ : φ.IsELPi) (hψ : ψ.IsELPi) :
    φ.imp ψ ∈ M ↔ (φ ∈ M → ψ ∈ M) := by
  refine ⟨fun himp hφM ↦ isS5PiMCS_mp hM hφM himp, fun h ↦ ?_⟩
  by_cases hφM : φ ∈ M
  · exact isS5PiMCS_mp_taut hM (h hφM) (fun b h1 ↦ by simp [h1]) (by simp [hφ, hψ])
  · exact isS5PiMCS_mp_taut hM ((isS5PiMCS_neg_iff hM hφ).mpr hφM) (fun b h1 ↦ by
      simp only [neg_def, evalProp_imp, evalProp_bot] at h1; cases φ.evalProp b <;> simp_all)
      (by simp [hφ, hψ])

lemma isS5PiMCS_and_iff {M : Set (PALKhPiFormula P)} (hM : IsS5PiMCS M)
    {φ ψ : PALKhPiFormula P} (hφ : φ.IsELPi) (hψ : ψ.IsELPi) :
    φ.and ψ ∈ M ↔ φ ∈ M ∧ ψ ∈ M := by
  refine ⟨fun h ↦ ⟨isS5PiMCS_mp_taut hM h (fun b hb ↦ (Bool.and_eq_true _ _ ▸ hb).1) hφ,
      isS5PiMCS_mp_taut hM h (fun b hb ↦ (Bool.and_eq_true _ _ ▸ hb).2) hψ⟩,
    fun ⟨h₁, h₂⟩ ↦ isS5PiMCS_mp₂_taut hM h₁ h₂ (fun b ha hb ↦ by simp [ha, hb]) (by simp [hφ, hψ])⟩

lemma isS5PiMCS_or_iff {M : Set (PALKhPiFormula P)} (hM : IsS5PiMCS M)
    {φ ψ : PALKhPiFormula P} (hφ : φ.IsELPi) (hψ : ψ.IsELPi) :
    φ.or ψ ∈ M ↔ φ ∈ M ∨ ψ ∈ M := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim
    (fun h₁ ↦ isS5PiMCS_mp_taut hM h₁ (fun b ha ↦ by simp [ha]) (by simp [hφ, hψ]))
    (fun h₂ ↦ isS5PiMCS_mp_taut hM h₂ (fun b hb ↦ by simp [hb]) (by simp [hφ, hψ]))⟩
  by_cases hφM : φ ∈ M
  · exact Or.inl hφM
  · exact Or.inr (isS5PiMCS_mp₂_taut hM h ((isS5PiMCS_neg_iff hM hφ).mpr hφM) (fun b ha hb ↦ by
      simp only [evalProp_or, neg_def, evalProp_imp, evalProp_bot] at ha hb
      cases h1 : φ.evalProp b <;> cases h2 : ψ.evalProp b <;> simp_all) hψ)

lemma isS5PiMCS_mem_iff_of_biimp {M : Set (PALKhPiFormula P)} (hM : IsS5PiMCS M)
    {φ ψ : PALKhPiFormula P} (h : S5PiProvable P (φ.biimp ψ)) : φ ∈ M ↔ ψ ∈ M :=
  ⟨fun hφ ↦ isS5PiMCS_mp hM hφ (isS5PiMCS_mem_of_provable hM (s5Pi_biimp_mp₁ h)),
    fun hψ ↦ isS5PiMCS_mp hM hψ (isS5PiMCS_mem_of_provable hM (s5Pi_biimp_mp₂ h))⟩

lemma isS5PiMCS_tensor_iff {M : Set (PALKhPiFormula P)} (hM : IsS5PiMCS M)
    {φ ψ : PALKhPiFormula P} (hφ : φ.IsELPi) (hψ : ψ.IsELPi) :
    φ.tensor ψ ∈ M ↔ φ ∈ M ∨ ψ ∈ M :=
  (isS5PiMCS_mem_iff_of_biimp hM (.tensoror hφ hψ)).trans (isS5PiMCS_or_iff hM hφ hψ)

lemma isS5PiMCS_listAnd_iff {M : Set (PALKhPiFormula P)} (hM : IsS5PiMCS M)
    {L : List (PALKhPiFormula P)} (hL : ∀ γ ∈ L, γ.IsELPi) :
    listAnd L ∈ M ↔ ∀ γ ∈ L, γ ∈ M := by
  induction L with
  | nil =>
    simp only [listAnd, List.not_mem_nil, false_implies, implies_true, iff_true]
    exact isS5PiMCS_mem_of_provable hM (.taut (by simp) fun _ ↦ by simp)
  | cons φ L ih =>
    have hL' : ∀ γ ∈ L, γ.IsELPi := fun γ hγ ↦ hL γ (List.mem_cons_of_mem φ hγ)
    simp only [listAnd, isS5PiMCS_and_iff hM (hL φ List.mem_cons_self) (listAnd_isELPi hL'),
      ih hL', List.mem_cons, forall_eq_or_imp]

end DerivedS5PiAndMCS

end Papers.arxiv_2203_13970
