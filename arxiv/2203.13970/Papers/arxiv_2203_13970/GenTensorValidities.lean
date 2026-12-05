module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "An Epistemic Interpretation of Tensor Disjunction",
arXiv:2203.13970 (v1), https://arxiv.org/abs/2203.13970. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2203_13970.GenTensorSubstitution

/-!
# Soundness Validities for $\mathbf{PALKh\Pi G}$ Reduction Schemata

Global validity theorems for the public-announcement and know-how reduction schemata of
$\mathsf{S5KhPAL\Pi^+ G}$ over `PALKhPiGenFormula`, proved under standard Lean axioms.

## Main declarations

- Public announcement validities: `PALKhPiGenFormula.valid_anVar`, `PALKhPiGenFormula.valid_anBot`,
  `PALKhPiGenFormula.valid_anAnd`, `PALKhPiGenFormula.valid_anOr`,
  `PALKhPiGenFormula.valid_anTensor`, `PALKhPiGenFormula.valid_anImp`,
  `PALKhPiGenFormula.valid_anK`, `PALKhPiGenFormula.valid_anAll`.
- Know-how validities: `PALKhPiGenFormula.valid_khK`, `PALKhPiGenFormula.valid_kKhp`,
  `PALKhPiGenFormula.valid_khBot`, `PALKhPiGenFormula.valid_khOr`,
  `PALKhPiGenFormula.valid_khAnd`, `PALKhPiGenFormula.valid_khImp`,
  `PALKhPiGenFormula.valid_khTensor`.
-/

@[expose] public section

namespace Papers.arxiv_2203_13970

universe u w

namespace PALKhPiGenFormula
section Validities
variable {P : Type u}

/-! ### Public Announcement Reduction Validities -/

/-- Announcement reduction schema for atoms: $\vDash [\chi] p \leftrightarrow (\chi \to p)$. -/
theorem valid_anVar (χ : PALKhPiGenFormula P) (p : P) :
    ((announce χ (var p)).biimp (χ.imp (var p))).Valid.{u, w} :=
  fun M x ↦ (satisfies_biimp M x _ _).mpr Iff.rfl

/-- Announcement reduction schema for falsum:
$\vDash [\chi] \bot \leftrightarrow (\chi \to \bot)$. -/
theorem valid_anBot (χ : PALKhPiGenFormula P) :
    ((announce χ bot).biimp (χ.imp bot)).Valid.{u, w} :=
  fun M x ↦ (satisfies_biimp M x _ _).mpr Iff.rfl

/-- Announcement reduction schema for conjunction:
$\vDash [\chi](\varphi \land \psi) \leftrightarrow ([\chi]\varphi \land [\chi]\psi)$. -/
theorem valid_anAnd (χ φ ψ : PALKhPiGenFormula P) :
    ((announce χ (φ.and ψ)).biimp ((announce χ φ).and (announce χ ψ))).Valid.{u, w} := by
  intro M x
  simp only [satisfies_biimp, satisfies_announce, satisfies_and]
  exact ⟨fun h ↦ ⟨fun hx ↦ (h hx).1, fun hx ↦ (h hx).2⟩, fun ⟨h₁, h₂⟩ hx ↦ ⟨h₁ hx, h₂ hx⟩⟩

/-- Announcement reduction schema for disjunction:
$\vDash [\chi](\varphi \lor \psi) \leftrightarrow ([\chi]\varphi \lor [\chi]\psi)$. -/
theorem valid_anOr (χ φ ψ : PALKhPiGenFormula P) :
    ((announce χ (φ.or ψ)).biimp ((announce χ φ).or (announce χ ψ))).Valid.{u, w} := by
  intro M x
  simp only [satisfies_biimp, satisfies_announce, satisfies_or]
  refine ⟨fun h ↦ ?_, fun h hx ↦ h.elim (fun h₁ ↦ Or.inl (h₁ hx)) (fun h₂ ↦ Or.inr (h₂ hx))⟩
  by_cases hx : χ.Satisfies M x
  · exact (h hx).elim (fun h₁ ↦ Or.inl fun _ ↦ h₁) (fun h₂ ↦ Or.inr fun _ ↦ h₂)
  · exact Or.inl fun hx' ↦ absurd hx' hx

/-- Announcement reduction schema for binary tensor outside $\mathsf{Kh}$:
$\vDash [\chi](\varphi \otimes \psi) \leftrightarrow ([\chi]\varphi \otimes [\chi]\psi)$. -/
theorem valid_anTensor (χ φ ψ : PALKhPiGenFormula P) :
    ((announce χ (φ.tensor ψ)).biimp ((announce χ φ).tensor (announce χ ψ))).Valid.{u, w} := by
  intro M x
  rw [satisfies_biimp, satisfies_tensor, satisfies_announce, satisfies_announce, satisfies_announce]
  refine ⟨fun h ↦ ?_, fun h hx ↦ (satisfies_tensor _ _ _ _).mpr
    (h.elim (fun h₁ ↦ Or.inl (h₁ hx)) (fun h₂ ↦ Or.inr (h₂ hx)))⟩
  by_cases hx : χ.Satisfies M x
  · exact ((satisfies_tensor _ _ _ _).mp (h hx)).elim
      (fun h₁ ↦ Or.inl fun _ ↦ h₁) (fun h₂ ↦ Or.inr fun _ ↦ h₂)
  · exact Or.inl fun hx' ↦ absurd hx' hx

/-- Announcement reduction schema for implication:
$\vDash [\chi](\varphi \to \psi) \leftrightarrow ([\chi]\varphi \to [\chi]\psi)$. -/
theorem valid_anImp (χ φ ψ : PALKhPiGenFormula P) :
    ((announce χ (φ.imp ψ)).biimp ((announce χ φ).imp (announce χ ψ))).Valid.{u, w} := by
  intro M x
  simp only [satisfies_biimp, satisfies_announce, satisfies_imp]
  exact ⟨fun h hφ hx ↦ h hx (hφ hx), fun h hx hφ ↦ h (fun _ ↦ hφ) hx⟩

/-- Announcement reduction schema for know-that:
$\vDash [\chi]\mathsf{K}\varphi \leftrightarrow (\chi \to \mathsf{K}[\chi]\varphi)$. -/
theorem valid_anK (χ φ : PALKhPiGenFormula P) :
    ((announce χ (k φ)).biimp (χ.imp (k (announce χ φ)))).Valid.{u, w} := by
  intro M x
  simp only [satisfies_biimp, satisfies_announce, satisfies_imp, satisfies_k]
  refine ⟨fun h hx v hv ↦ ?_, fun h hx ⟨v, hv⟩ ↦ ?_⟩
  · exact (satisfies_restrict_congr (fun _ ↦ Iff.rfl) ⟨x, hx⟩ ⟨v, hv⟩ hv hv φ).mp (h hx ⟨v, hv⟩)
  · exact (satisfies_restrict_congr (fun _ ↦ Iff.rfl) ⟨x, hx⟩ ⟨v, hv⟩ hv hv φ).mpr (h hx v hv)

/-- Announcement reduction schema for propositional quantifiers:
$\vDash [\chi]\forall p\,\varphi \leftrightarrow \forall p\,[\chi]\varphi$ when `p` is not free
in `χ`. -/
theorem valid_anAll {χ φ : PALKhPiGenFormula P} {p : P} (hp : ¬ χ.IsFreeIn p) :
    ((announce χ (all p φ)).biimp (all p (announce χ φ))).Valid.{u, w} := by
  intro M x
  simp only [satisfies_biimp, satisfies_announce, satisfies_all]
  have hχ : ∀ (V : Set M.World) (v : M.World),
      χ.Satisfies (M.update p V) v ↔ χ.Satisfies M v :=
    fun V v ↦ satisfies_update_of_not_isFreeIn hp
  refine ⟨fun h V hx' ↦ ?_, fun h hx U ↦ ?_⟩
  · have hx : χ.Satisfies M x := (hχ V x).mp hx'
    let M₁ := (M.restrict {v | χ.Satisfies M v} ⟨x, hx⟩).update p {w | w.1 ∈ V}
    let M₂ := (M.update p V).restrict {v | χ.Satisfies (M.update p V) v} ⟨x, hx'⟩
    let e : M₁.World ≃ M₂.World := Equiv.subtypeEquivRight fun v ↦ (hχ V v).symm
    have hagree : ∀ q, φ.IsFreeIn q → ∀ v : M₁.World, v ∈ M₁.val q ↔ e v ∈ M₂.val q := by
      intro q _ v
      change v ∈ ((M.restrict {v | χ.Satisfies M v} ⟨x, hx⟩).update p {w | w.1 ∈ V}).val q ↔
        v.1 ∈ (M.update p V).val q
      by_cases hqp : q = p
      · subst hqp; rw [EpistemicModel.update_val_self, EpistemicModel.update_val_self]; rfl
      · rw [EpistemicModel.update_val_of_ne _ _ hqp, EpistemicModel.update_val_of_ne _ _ hqp]; rfl
    exact (satisfies_iff_of_equiv e hagree ⟨x, hx⟩).mp (h hx {w | w.1 ∈ V})
  · let V : Set M.World := Subtype.val '' U
    have hx' : χ.Satisfies (M.update p V) x := (hχ V x).mpr hx
    let M₁ := (M.restrict {v | χ.Satisfies M v} ⟨x, hx⟩).update p U
    let M₂ := (M.update p V).restrict {v | χ.Satisfies (M.update p V) v} ⟨x, hx'⟩
    let e : M₁.World ≃ M₂.World := Equiv.subtypeEquivRight fun v ↦ (hχ V v).symm
    have hagree : ∀ q, φ.IsFreeIn q → ∀ v : M₁.World, v ∈ M₁.val q ↔ e v ∈ M₂.val q := by
      intro q _ v
      change v ∈ ((M.restrict {v | χ.Satisfies M v} ⟨x, hx⟩).update p U).val q ↔
        v.1 ∈ (M.update p V).val q
      by_cases hqp : q = p
      · subst hqp
        rw [EpistemicModel.update_val_self, EpistemicModel.update_val_self]
        exact (Subtype.val_injective.mem_set_image (s := U) (a := v)).symm
      · rw [EpistemicModel.update_val_of_ne _ _ hqp, EpistemicModel.update_val_of_ne _ _ hqp]; rfl
    exact (satisfies_iff_of_equiv e hagree ⟨x, hx⟩).mpr (h V hx')

/-! ### Know-How Reduction Validities -/

/-- Schema $\mathtt{KhK}$: $\vDash \mathsf{Kh}\,\alpha \to \mathsf{K}\alpha$. -/
theorem valid_khK (α : PLGenTensorFormula P) :
    ((kh α).imp (k (ofPL α))).Valid.{u, w} :=
  fun M _ ⟨r, hr⟩ v ↦ (satisfies_ofPL_iff_resolution_nonempty M v α).mpr ⟨r, hr v⟩

/-- Schema $\mathtt{KKhp}$: $\vDash \mathsf{K} p \to \mathsf{Kh}\, p$. -/
theorem valid_kKhp (p : P) : ((k (var p)).imp (kh (PLGenTensorFormula.var p))).Valid.{u, w} :=
  fun _ _ h ↦ ⟨PUnit.unit, h⟩

/-- Schema $\mathtt{Khbot}$: $\vDash \mathsf{Kh}\,\bot \leftrightarrow \bot$. -/
theorem valid_khBot : (((kh .bot).biimp .bot) : PALKhPiGenFormula P).Valid.{u, w} := by
  intro M x
  obtain ⟨v⟩ := M.nonempty
  rw [satisfies_biimp, satisfies_kh, satisfies_bot]
  exact ⟨fun ⟨_, hr⟩ ↦ hr v, False.elim⟩

/-- Schema $\mathtt{KhD}$: $\vDash \mathsf{Kh}(\alpha \lor \beta) \leftrightarrow
\mathsf{Kh}\,\alpha \lor \mathsf{Kh}\,\beta$. -/
theorem valid_khOr (α β : PLGenTensorFormula P) :
    ((kh (α.or β)).biimp ((kh α).or (kh β))).Valid.{u, w} := by
  intro M x
  simp only [satisfies_biimp, satisfies_kh, PLGenTensorFormula.resolution_or, satisfies_or]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun h ↦ h.elim
    (fun ⟨a, ha⟩ ↦ ⟨Sum.inl a, fun v ↦ Or.inl ⟨a, ha v, rfl⟩⟩)
    (fun ⟨b, hb⟩ ↦ ⟨Sum.inr b, fun v ↦ Or.inr ⟨b, hb v, rfl⟩⟩)⟩
  cases r with
  | inl a =>
    left; refine ⟨a, fun v ↦ ?_⟩
    rcases hr v with ⟨a', ha', heq⟩ | ⟨_, _, heq⟩
    · cases Sum.inl.inj heq; exact ha'
    · cases heq
  | inr b =>
    right; refine ⟨b, fun v ↦ ?_⟩
    rcases hr v with ⟨_, _, heq⟩ | ⟨b', hb', heq⟩
    · cases heq
    · cases Sum.inr.inj heq; exact hb'

/-- Schema $\mathtt{KhC}$: $\vDash \mathsf{Kh}(\alpha \land \beta) \leftrightarrow
\mathsf{Kh}\,\alpha \land \mathsf{Kh}\,\beta$. -/
theorem valid_khAnd (α β : PLGenTensorFormula P) :
    ((kh (α.and β)).biimp ((kh α).and (kh β))).Valid.{u, w} := by
  intro M x
  simp only [satisfies_biimp, satisfies_kh, PLGenTensorFormula.resolution_and, satisfies_and]
  exact ⟨fun ⟨⟨a, b⟩, hab⟩ ↦ ⟨⟨a, fun v ↦ (hab v).1⟩, ⟨b, fun v ↦ (hab v).2⟩⟩,
    fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨(a, b), fun v ↦ ⟨ha v, hb v⟩⟩⟩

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

/-- Schema $\mathtt{KhI}$: $\vDash \mathsf{Kh}(\alpha \to \beta) \leftrightarrow
\mathsf{K}\forall p\,[p](\mathsf{Kh}\,\alpha \to \mathsf{Kh}\,\beta)$ whenever `p` does not
occur in `α` or `β`. -/
theorem valid_khImp {α β : PLGenTensorFormula P} {p : P}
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

/-- Schema $\mathtt{Kht}$: $\vDash \mathsf{Kh}(\alpha \otimes \beta) \leftrightarrow
\exists p\,\mathsf{K}([p]\mathsf{Kh}\,\alpha \land [\neg p]\mathsf{Kh}\,\beta)$ whenever `p`
does not occur in `α` or `β`. -/
theorem valid_khTensor {α β : PLGenTensorFormula P} {p : P}
    (hpα : p ∉ α.varSet) (hpβ : p ∉ β.varSet) :
    ((kh (α.tensor β)).biimp
      (ex p (k ((announce (var p) (kh α)).and (announce (var p).neg (kh β)))))).Valid.{u, w} := by
  classical
  intro M x
  have hkh : (kh (α.tensor β)).Satisfies M x ↔
      ∃ U : Set M.World, (U.Nonempty → (α.stateResolution M U).Nonempty) ∧
        (Uᶜ.Nonempty → (β.stateResolution M Uᶜ).Nonempty) := by
    rw [satisfies_kh_tensor_iff]
    refine ⟨fun ⟨a, b, hab⟩ ↦ ⟨{v | a ∈ α.resolution M v}, ?_, ?_⟩, fun ⟨U, hU, hUc⟩ ↦ ?_⟩
    · intro _; exact ⟨a, (PLGenTensorFormula.mem_stateResolution_iff M _ α a).mpr fun _ hv ↦ hv⟩
    · intro _
      refine ⟨b, (PLGenTensorFormula.mem_stateResolution_iff M _ β b).mpr fun v hv ↦ ?_⟩
      exact (hab v).elim (fun ha ↦ absurd ha hv) id
    · let a := if hne : U.Nonempty then (hU hne).choose else α.defaultResolution
      let b := if hne : Uᶜ.Nonempty then (hUc hne).choose else β.defaultResolution
      refine ⟨a, b, fun v ↦ ?_⟩
      by_cases hv : v ∈ U
      · left
        have hne : U.Nonempty := ⟨v, hv⟩
        have ha : a ∈ α.stateResolution M U := by
          dsimp only [a]; rw [dite_eq_left_of_eq_true (eq_true hne)]; exact (hU hne).choose_spec
        exact (PLGenTensorFormula.mem_stateResolution_iff M U α a).mp ha v hv
      · right
        have hne : Uᶜ.Nonempty := ⟨v, hv⟩
        have hb : b ∈ β.stateResolution M Uᶜ := by
          dsimp only [b]; rw [dite_eq_left_of_eq_true (eq_true hne)]; exact (hUc hne).choose_spec
        exact (PLGenTensorFormula.mem_stateResolution_iff M Uᶜ β b).mp hb v hv
  have hpv : ∀ (U : Set M.World) (v : (M.update p U).World),
      (var p).Satisfies (M.update p U) v ↔ v ∈ U := fun U v ↦ by
    change v ∈ (M.update p U).val p ↔ v ∈ U; rw [EpistemicModel.update_val_self]; rfl
  have hnpv : ∀ (U : Set M.World) (v : (M.update p U).World),
      (var p).neg.Satisfies (M.update p U) v ↔ v ∈ Uᶜ := fun U v ↦ by
    change ¬ (var p).Satisfies (M.update p U) v ↔ v ∉ U; rw [hpv U v]
  have hresα : ∀ (U : Set M.World) (hU : U.Nonempty) (v : (M.update p U).World)
      (hv' : (var p).Satisfies (M.update p U) v),
      (kh α).Satisfies ((M.update p U).restrict {w | (var p).Satisfies (M.update p U) w}
        ⟨v, hv'⟩) ⟨v, hv'⟩ ↔ (α.stateResolution M U).Nonempty :=
    fun U hU v hv' ↦ satisfies_kh_restrict_equiv (M := M) (M' := M.update p U)
      (Equiv.refl M.World) (hpv U) ⟨v, hv'⟩ hU ⟨v, hv'⟩ (γ := α) fun q hq _ ↦ by
        have hqp : q ≠ p := fun h ↦ hpα (h ▸ hq)
        rw [EpistemicModel.update_val_of_ne M U hqp]; rfl
  have hresβ : ∀ (U : Set M.World) (hUc : Uᶜ.Nonempty) (v : (M.update p U).World)
      (hv' : (var p).neg.Satisfies (M.update p U) v),
      (kh β).Satisfies ((M.update p U).restrict {w | (var p).neg.Satisfies (M.update p U) w}
        ⟨v, hv'⟩) ⟨v, hv'⟩ ↔ (β.stateResolution M Uᶜ).Nonempty :=
    fun U hUc v hv' ↦ satisfies_kh_restrict_equiv (M := M) (M' := M.update p U)
      (Equiv.refl M.World) (hnpv U) ⟨v, hv'⟩ hUc ⟨v, hv'⟩ (γ := β) fun q hq _ ↦ by
        have hqp : q ≠ p := fun h ↦ hpβ (h ▸ hq)
        rw [EpistemicModel.update_val_of_ne M U hqp]; rfl
  rw [satisfies_biimp, hkh, satisfies_ex]
  refine exists_congr fun U ↦ ?_
  change _ ↔ ∀ v : M.World,
    (announce (var p) (kh α)).Satisfies (M.update p U) v ∧
    (announce (var p).neg (kh β)).Satisfies (M.update p U) v
  rw [forall_and]
  refine and_congr ?_ ?_
  · refine ⟨fun h v hv' ↦ (hresα U ⟨v, (hpv U v).mp hv'⟩ v hv').mpr (h ⟨v, (hpv U v).mp hv'⟩),
      fun h ⟨v, hv⟩ ↦ (hresα U ⟨v, hv⟩ v ((hpv U v).mpr hv)).mp (h v ((hpv U v).mpr hv))⟩
  · refine ⟨fun h v hv' ↦ (hresβ U ⟨v, (hnpv U v).mp hv'⟩ v hv').mpr (h ⟨v, (hnpv U v).mp hv'⟩),
      fun h ⟨v, hv⟩ ↦ (hresβ U ⟨v, hv⟩ v ((hnpv U v).mpr hv)).mp (h v ((hnpv U v).mpr hv))⟩

end Validities
end PALKhPiGenFormula

end Papers.arxiv_2203_13970
