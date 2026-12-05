module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "An Epistemic Interpretation of Tensor Disjunction",
arXiv:2203.13970 (v1), https://arxiv.org/abs/2203.13970. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2203_13970.PALKhPi

/-!
# Expressivity, Semantic Reductions, and $\mathbf{KhL} = \mathbf{InqL}^\otimes$

Semantic reduction schemata eliminating the know-how modality $\mathsf{Kh}$ and public
announcements $[\cdot]$ in $\mathbf{PALKh\Pi}$, the correspondence between pointed know-how
satisfaction and state-based support semantics of $\mathbf{PL}^\otimes$, and the exact
entailment and validity equivalence $\mathbf{KhL} = \mathbf{InqL}^\otimes$, proved in Lean with
standard axioms.

## Main declarations

- Know-how reduction schemata: `PALKhPiFormula.satisfies_ex_k_announce_kh_and_neg_iff`,
  `PALKhPiFormula.satisfies_kh_imp_iff`, `PALKhPiFormula.satisfies_kh_tensor_iff`,
  `PALKhPiFormula.valid_kkhp`, `PALKhPiFormula.valid_khBot`, `PALKhPiFormula.valid_khOr`,
  `PALKhPiFormula.valid_khAnd`, `PALKhPiFormula.valid_khImp`, `PALKhPiFormula.valid_khTensor`,
  `PALKhPiFormula.valid_kh_neg_biimp_k_neg`, `PALKhPiFormula.valid_kh_decided_biimp`.
- Public announcement reduction schemata: `PALKhPiFormula.valid_anVar`,
  `PALKhPiFormula.valid_anBot`, `PALKhPiFormula.valid_anAnd`, `PALKhPiFormula.valid_anOr`,
  `PALKhPiFormula.valid_anTensor`, `PALKhPiFormula.valid_anImp`, `PALKhPiFormula.valid_anK`,
  `PALKhPiFormula.valid_anAll`.
- Correspondence between $\mathbf{KhL}$ and $\mathbf{InqL}^\otimes$:
  `PALKhPiFormula.satisfies_kh_iff_supports_univ`,
  `PALKhPiFormula.modelSatisfies_kh_iff_supports_univ`,
  `PALKhPiFormula.supports_iff_restrict_modelSatisfies_kh`,
  `PALKhPiFormula.supportsEntails_iff_khEntails`,
  `PALKhPiFormula.inqLTensor_eq_khLogic`.

## Source correspondence

Corresponds to Section 3 (`\label{sec.exp}`, Subsections `\label{sec.reduction}` and
`\label{sec.=}`) of `arXiv:2203.13970v1` (`arxivtensor.tex`):
- `\label{prop.khtensor}`: `PALKhPiFormula.satisfies_ex_k_announce_kh_and_neg_iff`.
- `\label{prop.khreduction}`: `PALKhPiFormula.valid_kkhp`, `PALKhPiFormula.valid_khBot`,
  `PALKhPiFormula.valid_khOr`, `PALKhPiFormula.valid_khAnd`, `PALKhPiFormula.valid_khImp`,
  `PALKhPiFormula.valid_khTensor`.
- Section 1 epistemic reductions: `PALKhPiFormula.valid_kh_neg_biimp_k_neg`,
  `PALKhPiFormula.valid_kh_decided_biimp`.
- `\label{prop.anreduction}`: `PALKhPiFormula.valid_anVar`, `PALKhPiFormula.valid_anBot`,
  `PALKhPiFormula.valid_anAnd`, `PALKhPiFormula.valid_anOr`, `PALKhPiFormula.valid_anTensor`,
  `PALKhPiFormula.valid_anImp`, `PALKhPiFormula.valid_anK`, `PALKhPiFormula.valid_anAll`.
- `\label{lem.modelstate}`: `PALKhPiFormula.satisfies_kh_iff_supports_univ`,
  `PALKhPiFormula.modelSatisfies_kh_iff_supports_univ`,
  `PALKhPiFormula.supports_iff_restrict_modelSatisfies_kh`.
- `\label{ent}`: `PALKhPiFormula.supportsEntails_iff_khEntails`,
  `PALKhPiFormula.inqLTensor_eq_khLogic`.
-/

@[expose] public section

namespace Papers.arxiv_2203_13970

universe u w

namespace PALKhPiFormula
section Reductions
variable {P : Type u}

private lemma satisfies_kh_restrict_update_iff {M : EpistemicModel.{u, w} P} {p : P}
    {U X : Set M.World} (hX : X.Nonempty) (v : ((M.update p U).restrict X hX).World)
    {α : PLTensorFormula P} (hp : p ∉ α.varSet) :
    (kh α).Satisfies ((M.update p U).restrict X hX) v ↔
      (α.stateResolution M X).Nonempty := by
  have h1 := PLTensorFormula.stateResolution_restrict_univ (M.update p U) (X := X) hX α
  have h2 := PLTensorFormula.stateResolution_update_of_notMem_varSet (M := M) (U := U) (V := X) hp
  rw [satisfies_kh_iff_stateResolution_univ_nonempty, h1, h2]

/-- Semantic characterization of the existential announcement pattern
$\exists p\,\mathsf{K}([p]\mathsf{Kh}\,\alpha \land [\neg p]\mathsf{Kh}\,\beta)$ when `p` does
not occur in `α` or `β`. -/
theorem satisfies_ex_k_announce_kh_and_neg_iff {α β : PLTensorFormula P} {p : P}
    (hpα : p ∉ α.varSet) (hpβ : p ∉ β.varSet)
    (M : EpistemicModel.{u, w} P) (x : M.World) :
    (ex p (k ((announce (var p) (kh α)).and (announce (var p).neg (kh β))))).Satisfies M x ↔
      ∃ U : Set M.World,
        (U.Nonempty → (α.stateResolution M U).Nonempty) ∧
        (Uᶜ.Nonempty → (β.stateResolution M Uᶜ).Nonempty) := by
  rw [satisfies_ex]
  refine exists_congr fun U ↦ ?_
  have hpv : ∀ v : (M.update p U).World, (var p).Satisfies (M.update p U) v ↔ v ∈ U := fun v ↦ by
    change v ∈ (M.update p U).val p ↔ v ∈ U
    rw [EpistemicModel.update_val_self]; rfl
  have hnpv : ∀ v : (M.update p U).World,
      (var p).neg.Satisfies (M.update p U) v ↔ v ∈ Uᶜ := fun v ↦ by
    change ¬ (var p).Satisfies (M.update p U) v ↔ v ∉ U
    rw [hpv v]
  change (∀ v : M.World,
      (announce (var p) (kh α)).Satisfies (M.update p U) v ∧
      (announce (var p).neg (kh β)).Satisfies (M.update p U) v) ↔ _
  rw [forall_and]
  refine and_congr ?_ ?_
  · constructor
    · rintro h ⟨v, hv⟩
      have hv' : (var p).Satisfies (M.update p U) v := (hpv v).mpr hv
      have hres := (satisfies_restrict_congr (M := M.update p U) hpv
        ⟨v, hv'⟩ ⟨v, hv⟩ hv' hv (kh α)).mp (h v hv')
      exact (satisfies_kh_restrict_update_iff (U := U) ⟨v, hv⟩ ⟨v, hv⟩ hpα).mp hres
    · intro h v hv'
      have hv : v ∈ U := (hpv v).mp hv'
      have hres := (satisfies_kh_restrict_update_iff (U := U) ⟨v, hv⟩ ⟨v, hv⟩ hpα).mpr (h ⟨v, hv⟩)
      exact (satisfies_restrict_congr (M := M.update p U) hpv
        ⟨v, hv'⟩ ⟨v, hv⟩ hv' hv (kh α)).mpr hres
  · constructor
    · rintro h ⟨v, hv⟩
      have hv' : (var p).neg.Satisfies (M.update p U) v := (hnpv v).mpr hv
      have hres := (satisfies_restrict_congr (M := M.update p U) hnpv
        ⟨v, hv'⟩ ⟨v, hv⟩ hv' hv (kh β)).mp (h v hv')
      exact (satisfies_kh_restrict_update_iff (U := U) (X := Uᶜ) ⟨v, hv⟩ ⟨v, hv⟩ hpβ).mp hres
    · intro h v hv'
      have hv : v ∈ Uᶜ := (hnpv v).mp hv'
      have hres := (satisfies_kh_restrict_update_iff (U := U) (X := Uᶜ) ⟨v, hv⟩ ⟨v, hv⟩ hpβ).mpr
        (h ⟨v, hv⟩)
      exact (satisfies_restrict_congr (M := M.update p U) hnpv
        ⟨v, hv'⟩ ⟨v, hv⟩ hv' hv (kh β)).mpr hres

/-- Purely semantic characterization of $\mathsf{Kh}(\alpha \to \beta)$ in terms of uniform
resolutions over non-empty subsets of `M.World`, requiring no fresh atom. -/
theorem satisfies_kh_imp_iff (M : EpistemicModel.{u, w} P) (x : M.World)
    (α β : PLTensorFormula P) :
    (kh (α.imp β)).Satisfies M x ↔
      ∀ U : Set M.World, U.Nonempty →
        (α.stateResolution M U).Nonempty → (β.stateResolution M U).Nonempty := by
  classical
  constructor
  · rintro ⟨f, hf⟩ U _ ⟨a, ha⟩
    exact ⟨f a, (PLTensorFormula.mem_stateResolution_iff M U β (f a)).mpr fun v hv ↦
      hf v ((PLTensorFormula.mem_stateResolution_iff M U α a).mp ha v hv)⟩
  · intro h
    let W : α.ResolutionSpace → Set M.World := fun a ↦ {v : M.World | a ∈ α.resolution M v}
    let f : α.ResolutionSpace → β.ResolutionSpace := fun a ↦
      if hW : (W a).Nonempty then
        (h (W a) hW ⟨a, (PLTensorFormula.mem_stateResolution_iff M (W a) α a).mpr
          fun _ hv ↦ hv⟩).choose
      else β.defaultResolution
    refine ⟨f, fun v a ha ↦ ?_⟩
    have hW : (W a).Nonempty := ⟨v, ha⟩
    have hfspec : f a ∈ β.stateResolution M (W a) := by
      dsimp only [f]
      rw [dite_eq_left_of_eq_true (eq_true hW)]
      exact (h (W a) hW ⟨a, (PLTensorFormula.mem_stateResolution_iff M (W a) α a).mpr
        fun _ hv ↦ hv⟩).choose_spec
    exact (PLTensorFormula.mem_stateResolution_iff M (W a) β (f a)).mp hfspec v ha

/-- Purely semantic characterization of $\mathsf{Kh}(\alpha \otimes \beta)$ in terms of a
partition $(U, U^c)$ of `M.World`, requiring no fresh atom. -/
theorem satisfies_kh_tensor_iff (M : EpistemicModel.{u, w} P) (x : M.World)
    (α β : PLTensorFormula P) :
    (kh (α.tensor β)).Satisfies M x ↔
      ∃ U : Set M.World,
        (U.Nonempty → (α.stateResolution M U).Nonempty) ∧
        (Uᶜ.Nonempty → (β.stateResolution M Uᶜ).Nonempty) := by
  classical
  constructor
  · rintro ⟨⟨a, b⟩, hab⟩
    refine ⟨{v : M.World | a ∈ α.resolution M v}, ?_, ?_⟩
    · intro _
      exact ⟨a, (PLTensorFormula.mem_stateResolution_iff M _ α a).mpr fun _ hv ↦ hv⟩
    · intro _
      refine ⟨b, (PLTensorFormula.mem_stateResolution_iff M _ β b).mpr fun v hv ↦ ?_⟩
      rcases hab v with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact absurd ha hv
      · exact hb
  · rintro ⟨U, hU, hUc⟩
    let a : α.ResolutionSpace :=
      if hne : U.Nonempty then (hU hne).choose else α.defaultResolution
    let b : β.ResolutionSpace :=
      if hne : Uᶜ.Nonempty then (hUc hne).choose else β.defaultResolution
    refine ⟨(a, b), fun v ↦ ?_⟩
    by_cases hv : v ∈ U
    · left
      have hne : U.Nonempty := ⟨v, hv⟩
      have ha : a ∈ α.stateResolution M U := by
        dsimp only [a]
        rw [dite_eq_left_of_eq_true (eq_true hne)]
        exact (hU hne).choose_spec
      exact ⟨(PLTensorFormula.mem_stateResolution_iff M U α a).mp ha v hv, trivial⟩
    · right
      have hne : Uᶜ.Nonempty := ⟨v, hv⟩
      have hb : b ∈ β.stateResolution M Uᶜ := by
        dsimp only [b]
        rw [dite_eq_left_of_eq_true (eq_true hne)]
        exact (hUc hne).choose_spec
      exact ⟨trivial, (PLTensorFormula.mem_stateResolution_iff M Uᶜ β b).mp hb v hv⟩

/-- Reduction schema `KKhp`: $\vDash \mathsf{K} p \to \mathsf{Kh}\, p$. -/
theorem valid_kkhp (p : P) : ((k (.var p)).imp (kh (.var p))).Valid.{u, w} :=
  fun M x h ↦ ((satisfies_biimp M x _ _).mp (valid_kh_var_biimp_k p M x)).mpr h

/-- Reduction schema `Khbot`: $\vDash \mathsf{Kh}\,\bot \leftrightarrow \bot$. -/
theorem valid_khBot : (((kh .bot).biimp .bot) : PALKhPiFormula P).Valid.{u, w} := by
  intro M x
  obtain ⟨v⟩ := M.nonempty
  simp only [satisfies_biimp, satisfies_kh, PLTensorFormula.resolution_bot, Set.mem_empty_iff_false,
    satisfies_bot, iff_false, not_exists, not_forall]
  exact fun _ ↦ ⟨v, id⟩

/-- Reduction schema `KhD`: $\vDash \mathsf{Kh}(\alpha \lor \beta) \leftrightarrow
\mathsf{Kh}\,\alpha \lor \mathsf{Kh}\,\beta$. -/
theorem valid_khOr (α β : PLTensorFormula P) :
    ((kh (α.or β)).biimp ((kh α).or (kh β))).Valid.{u, w} := by
  intro M x
  simp only [satisfies_biimp, satisfies_kh, PLTensorFormula.resolution_or, satisfies_or]
  constructor
  · rintro ⟨r, hr⟩
    cases r with
    | inl a =>
      left
      refine ⟨a, fun v ↦ ?_⟩
      rcases hr v with ⟨a', ha', heq⟩ | ⟨_, _, heq⟩
      · cases Sum.inl.inj heq; exact ha'
      · cases heq
    | inr b =>
      right
      refine ⟨b, fun v ↦ ?_⟩
      rcases hr v with ⟨_, _, heq⟩ | ⟨b', hb', heq⟩
      · cases heq
      · cases Sum.inr.inj heq; exact hb'
  · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
    · exact ⟨Sum.inl a, fun v ↦ Or.inl ⟨a, ha v, rfl⟩⟩
    · exact ⟨Sum.inr b, fun v ↦ Or.inr ⟨b, hb v, rfl⟩⟩

/-- Reduction schema `KhC`: $\vDash \mathsf{Kh}(\alpha \land \beta) \leftrightarrow
\mathsf{Kh}\,\alpha \land \mathsf{Kh}\,\beta$. -/
theorem valid_khAnd (α β : PLTensorFormula P) :
    ((kh (α.and β)).biimp ((kh α).and (kh β))).Valid.{u, w} := by
  intro M x
  simp only [satisfies_biimp, satisfies_kh, PLTensorFormula.resolution_and, satisfies_and]
  exact ⟨fun ⟨⟨a, b⟩, hab⟩ ↦ ⟨⟨a, fun v ↦ (hab v).1⟩, ⟨b, fun v ↦ (hab v).2⟩⟩,
    fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨(a, b), fun v ↦ ⟨ha v, hb v⟩⟩⟩

/-- Reduction schema `KhI`: $\vDash \mathsf{Kh}(\alpha \to \beta) \leftrightarrow
\mathsf{K}\forall p\,[p](\mathsf{Kh}\,\alpha \to \mathsf{Kh}\,\beta)$ whenever `p` does not
occur in `α` or `β`. -/
theorem valid_khImp {α β : PLTensorFormula P} {p : P}
    (hpα : p ∉ α.varSet) (hpβ : p ∉ β.varSet) :
    ((kh (α.imp β)).biimp (k (all p (announce (.var p) ((kh α).imp (kh β)))))).Valid.{u, w} := by
  intro M x
  rw [satisfies_biimp, satisfies_kh_imp_iff]
  change _ ↔ ∀ (v : M.World) (U : Set M.World),
    (announce (var p) ((kh α).imp (kh β))).Satisfies (M.update p U) v
  have hpv : ∀ (U : Set M.World) (v : M.World),
      (var p).Satisfies (M.update p U) v ↔ v ∈ U := fun U v ↦ by
    change v ∈ (M.update p U).val p ↔ v ∈ U
    rw [EpistemicModel.update_val_self]; rfl
  constructor
  · intro h v U hv' hα'
    have hv : v ∈ U := (hpv U v).mp hv'
    have hα : (kh α).Satisfies ((M.update p U).restrict U ⟨v, hv⟩) ⟨v, hv⟩ :=
      (satisfies_restrict_congr (M := M.update p U) (hpv U)
        ⟨v, hv'⟩ ⟨v, hv⟩ hv' hv (kh α)).mp hα'
    have hβ : (kh β).Satisfies ((M.update p U).restrict U ⟨v, hv⟩) ⟨v, hv⟩ :=
      (satisfies_kh_restrict_update_iff ⟨v, hv⟩ ⟨v, hv⟩ hpβ).mpr
        (h U ⟨v, hv⟩ ((satisfies_kh_restrict_update_iff ⟨v, hv⟩ ⟨v, hv⟩ hpα).mp hα))
    exact (satisfies_restrict_congr (M := M.update p U) (hpv U)
      ⟨v, hv'⟩ ⟨v, hv⟩ hv' hv (kh β)).mpr hβ
  · rintro h U ⟨v, hv⟩ hαU
    have hv' : (var p).Satisfies (M.update p U) v := (hpv U v).mpr hv
    have hα : (kh α).Satisfies ((M.update p U).restrict U ⟨v, hv⟩) ⟨v, hv⟩ :=
      (satisfies_kh_restrict_update_iff ⟨v, hv⟩ ⟨v, hv⟩ hpα).mpr hαU
    have hα' := (satisfies_restrict_congr (M := M.update p U) (hpv U)
      ⟨v, hv'⟩ ⟨v, hv⟩ hv' hv (kh α)).mpr hα
    have hβ' := h v U hv' hα'
    have hβ := (satisfies_restrict_congr (M := M.update p U) (hpv U)
      ⟨v, hv'⟩ ⟨v, hv⟩ hv' hv (kh β)).mp hβ'
    exact (satisfies_kh_restrict_update_iff ⟨v, hv⟩ ⟨v, hv⟩ hpβ).mp hβ

/-- Reduction schema `Kht`: $\vDash \mathsf{Kh}(\alpha \otimes \beta) \leftrightarrow
\exists p\,\mathsf{K}([p]\mathsf{Kh}\,\alpha \land [\neg p]\mathsf{Kh}\,\beta)$ whenever `p`
does not occur in `α` or `β`. -/
theorem valid_khTensor {α β : PLTensorFormula P} {p : P}
    (hpα : p ∉ α.varSet) (hpβ : p ∉ β.varSet) :
    ((kh (α.tensor β)).biimp
      (ex p (k ((announce (var p) (kh α)).and (announce (var p).neg (kh β)))))).Valid.{u, w} := by
  intro M x
  rw [satisfies_biimp, satisfies_kh_tensor_iff,
    satisfies_ex_k_announce_kh_and_neg_iff hpα hpβ]

/-- Epistemic reduction of negation under know-how:
$\vDash \mathsf{Kh}(\neg \alpha) \leftrightarrow \mathsf{K}(\neg \alpha)$. -/
theorem valid_kh_neg_biimp_k_neg (α : PLTensorFormula P) :
    ((kh α.neg).biimp (k (ofPL α).neg)).Valid.{u, w} := by
  intro M x
  simp only [satisfies_biimp, satisfies_kh, satisfies_k, satisfies_neg,
    satisfies_ofPL_iff_resolution_nonempty, PLTensorFormula.mem_resolution_neg_iff,
    Set.not_nonempty_iff_eq_empty]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨PLTensorFormula.negResolution α, h⟩⟩

/-- Epistemic reduction of decided atoms under know-how:
$\vDash \mathsf{Kh}(p \lor \neg p) \leftrightarrow \mathsf{K} p \lor \mathsf{K}\neg p$. -/
theorem valid_kh_decided_biimp (p : P) :
    ((kh (.decided p)).biimp ((k (var p)).or (k (var p).neg))).Valid.{u, w} := by
  intro M x
  have hor := (satisfies_biimp M x _ _).mp
    (valid_khOr (PLTensorFormula.var p) (PLTensorFormula.var p).neg M x)
  have hvar := (satisfies_biimp M x _ _).mp (valid_kh_var_biimp_k p M x)
  have hneg := (satisfies_biimp M x _ _).mp (valid_kh_neg_biimp_k_neg (PLTensorFormula.var p) M x)
  rw [satisfies_biimp, PLTensorFormula.decided_def]
  exact hor.trans (or_congr hvar hneg)

/-- Announcement reduction schema for atoms: $\vDash [\chi] p \leftrightarrow (\chi \to p)$. -/
theorem valid_anVar (χ : PALKhPiFormula P) (p : P) :
    ((announce χ (var p)).biimp (χ.imp (var p))).Valid.{u, w} :=
  fun M x ↦ (satisfies_biimp M x _ _).mpr Iff.rfl

/-- Announcement reduction schema for falsum:
$\vDash [\chi] \bot \leftrightarrow (\chi \to \bot)$. -/
theorem valid_anBot (χ : PALKhPiFormula P) :
    ((announce χ bot).biimp (χ.imp bot)).Valid.{u, w} :=
  fun M x ↦ (satisfies_biimp M x _ _).mpr Iff.rfl

/-- Announcement reduction schema for conjunction:
$\vDash [\chi](\varphi \land \psi) \leftrightarrow ([\chi]\varphi \land [\chi]\psi)$. -/
theorem valid_anAnd (χ φ ψ : PALKhPiFormula P) :
    ((announce χ (φ.and ψ)).biimp ((announce χ φ).and (announce χ ψ))).Valid.{u, w} := by
  intro M x
  simp only [satisfies_biimp, satisfies_announce, satisfies_and]
  exact ⟨fun h ↦ ⟨fun hx ↦ (h hx).1, fun hx ↦ (h hx).2⟩, fun ⟨h₁, h₂⟩ hx ↦ ⟨h₁ hx, h₂ hx⟩⟩

/-- Announcement reduction schema for disjunction:
$\vDash [\chi](\varphi \lor \psi) \leftrightarrow ([\chi]\varphi \lor [\chi]\psi)$. -/
theorem valid_anOr (χ φ ψ : PALKhPiFormula P) :
    ((announce χ (φ.or ψ)).biimp ((announce χ φ).or (announce χ ψ))).Valid.{u, w} := by
  intro M x
  simp only [satisfies_biimp, satisfies_announce, satisfies_or]
  constructor
  · intro h
    by_cases hx : χ.Satisfies M x
    · exact (h hx).elim (fun h₁ ↦ Or.inl fun _ ↦ h₁) (fun h₂ ↦ Or.inr fun _ ↦ h₂)
    · exact Or.inl fun hx' ↦ absurd hx' hx
  · rintro (h₁ | h₂) hx
    · exact Or.inl (h₁ hx)
    · exact Or.inr (h₂ hx)

/-- Announcement reduction schema for tensor outside $\mathsf{Kh}$:
$\vDash [\chi](\varphi \otimes \psi) \leftrightarrow ([\chi]\varphi \otimes [\chi]\psi)$. -/
theorem valid_anTensor (χ φ ψ : PALKhPiFormula P) :
    ((announce χ (φ.tensor ψ)).biimp ((announce χ φ).tensor (announce χ ψ))).Valid.{u, w} := by
  intro M x
  simp only [satisfies_biimp, satisfies_announce, satisfies_tensor]
  constructor
  · intro h
    by_cases hx : χ.Satisfies M x
    · exact (h hx).elim (fun h₁ ↦ Or.inl fun _ ↦ h₁) (fun h₂ ↦ Or.inr fun _ ↦ h₂)
    · exact Or.inl fun hx' ↦ absurd hx' hx
  · rintro (h₁ | h₂) hx
    · exact Or.inl (h₁ hx)
    · exact Or.inr (h₂ hx)

/-- Announcement reduction schema for implication:
$\vDash [\chi](\varphi \to \psi) \leftrightarrow ([\chi]\varphi \to [\chi]\psi)$. -/
theorem valid_anImp (χ φ ψ : PALKhPiFormula P) :
    ((announce χ (φ.imp ψ)).biimp ((announce χ φ).imp (announce χ ψ))).Valid.{u, w} := by
  intro M x
  simp only [satisfies_biimp, satisfies_announce, satisfies_imp]
  exact ⟨fun h hφ hx ↦ h hx (hφ hx), fun h hx hφ ↦ h (fun _ ↦ hφ) hx⟩

/-- Announcement reduction schema for know-that:
$\vDash [\chi]\mathsf{K}\varphi \leftrightarrow (\chi \to \mathsf{K}[\chi]\varphi)$. -/
theorem valid_anK (χ φ : PALKhPiFormula P) :
    ((announce χ (k φ)).biimp (χ.imp (k (announce χ φ)))).Valid.{u, w} := by
  intro M x
  simp only [satisfies_biimp, satisfies_announce, satisfies_imp, satisfies_k]
  constructor
  · intro h hx v hv
    exact (satisfies_restrict_congr (fun _ ↦ Iff.rfl) ⟨x, hx⟩ ⟨v, hv⟩ hv hv φ).mp
      (h hx ⟨v, hv⟩)
  · intro h hx ⟨v, hv⟩
    exact (satisfies_restrict_congr (fun _ ↦ Iff.rfl) ⟨x, hx⟩ ⟨v, hv⟩ hv hv φ).mpr
      (h hx v hv)

/-- Announcement reduction schema for propositional quantifiers:
$\vDash [\chi]\forall p\,\varphi \leftrightarrow \forall p\,[\chi]\varphi$ whenever `p` is not
free in `χ`. -/
theorem valid_anAll {χ φ : PALKhPiFormula P} {p : P} (hp : ¬ χ.IsFreeIn p) :
    ((announce χ (all p φ)).biimp (all p (announce χ φ))).Valid.{u, w} := by
  intro M x
  simp only [satisfies_biimp, satisfies_announce, satisfies_all]
  have hχ : ∀ (V : Set M.World) (v : M.World),
      χ.Satisfies (M.update p V) v ↔ χ.Satisfies M v :=
    fun V v ↦ satisfies_update_of_not_isFreeIn hp
  constructor
  · intro h V hx'
    have hx : χ.Satisfies M x := (hχ V x).mp hx'
    let M₁ := (M.restrict {v | χ.Satisfies M v} ⟨x, hx⟩).update p {w | w.1 ∈ V}
    let M₂ := (M.update p V).restrict {v | χ.Satisfies (M.update p V) v} ⟨x, hx'⟩
    let e : M₁.World ≃ M₂.World := Equiv.subtypeEquivRight fun v ↦ (hχ V v).symm
    have hagree : ∀ q, φ.IsFreeIn q → ∀ v : M₁.World, v ∈ M₁.val q ↔ e v ∈ M₂.val q := by
      intro q _ v
      change v ∈ ((M.restrict {v | χ.Satisfies M v} ⟨x, hx⟩).update p {w | w.1 ∈ V}).val q ↔
        v.1 ∈ (M.update p V).val q
      by_cases hqp : q = p
      · subst hqp
        rw [EpistemicModel.update_val_self, EpistemicModel.update_val_self]; rfl
      · rw [EpistemicModel.update_val_of_ne _ _ hqp, EpistemicModel.update_val_of_ne _ _ hqp]; rfl
    exact (satisfies_iff_of_equiv e hagree ⟨x, hx⟩).mp (h hx {w | w.1 ∈ V})
  · intro h hx U
    let V : Set M.World := Subtype.val '' U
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

end Reductions

/-! ### Correspondence Between $\mathbf{KhL}$ and $\mathbf{InqL}^\otimes$ -/

section KhLogicEquivInqLTensor
variable {P : Type u}

/-- Pointed know-how satisfaction on a model coincides with support on its full world set:
$\mathcal{M}, x \vDash \mathsf{Kh}\,\alpha \iff \mathcal{M}, W_{\mathcal{M}} \Vdash \alpha$. -/
theorem satisfies_kh_iff_supports_univ (M : EpistemicModel.{u, w} P) (x : M.World)
    (α : PLTensorFormula P) :
    (kh α).Satisfies M x ↔ α.Supports M Set.univ := by
  induction α generalizing M with
  | var p =>
    simp only [satisfies_kh, PLTensorFormula.resolution_var, Set.mem_ofPred_eq,
      PLTensorFormula.supports_var, Set.mem_univ, forall_true_left]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨PUnit.unit, h⟩⟩
  | bot =>
    obtain ⟨v⟩ := M.nonempty
    simp only [satisfies_kh, PLTensorFormula.resolution_bot, Set.mem_empty_iff_false,
      PLTensorFormula.supports_bot]
    refine ⟨fun ⟨_, h⟩ ↦ (h v).elim, fun h ↦ ?_⟩
    have hv : v ∈ (∅ : Set M.World) := h ▸ Set.mem_univ v
    exact hv.elim
  | and α β ih₁ ih₂ =>
    rw [(satisfies_biimp M x _ _).mp (valid_khAnd α β M x), satisfies_and,
      PLTensorFormula.supports_and, ih₁ M x, ih₂ M x]
  | or α β ih₁ ih₂ =>
    rw [(satisfies_biimp M x _ _).mp (valid_khOr α β M x), satisfies_or,
      PLTensorFormula.supports_or, ih₁ M x, ih₂ M x]
  | imp α β ih₁ ih₂ =>
    have hresα : ∀ (U : Set M.World) (hU : U.Nonempty),
        (α.stateResolution M U).Nonempty ↔ α.Supports M U := fun U hU ↦ by
      rcases hU with ⟨u, hu⟩
      rw [← PLTensorFormula.stateResolution_restrict_univ M ⟨u, hu⟩ α,
        ← satisfies_kh_iff_stateResolution_univ_nonempty (M.restrict U ⟨u, hu⟩) ⟨u, hu⟩ α,
        ih₁ (M.restrict U ⟨u, hu⟩) ⟨u, hu⟩,
        PLTensorFormula.supports_restrict_univ_iff M ⟨u, hu⟩ α]
    have hresβ : ∀ (U : Set M.World) (hU : U.Nonempty),
        (β.stateResolution M U).Nonempty ↔ β.Supports M U := fun U hU ↦ by
      rcases hU with ⟨u, hu⟩
      rw [← PLTensorFormula.stateResolution_restrict_univ M ⟨u, hu⟩ β,
        ← satisfies_kh_iff_stateResolution_univ_nonempty (M.restrict U ⟨u, hu⟩) ⟨u, hu⟩ β,
        ih₂ (M.restrict U ⟨u, hu⟩) ⟨u, hu⟩,
        PLTensorFormula.supports_restrict_univ_iff M ⟨u, hu⟩ β]
    rw [satisfies_kh_imp_iff, PLTensorFormula.supports_imp]
    constructor
    · intro h U _ hUα
      rcases Set.eq_empty_or_nonempty U with rfl | hU
      · exact PLTensorFormula.Supports.empty M β
      · exact (hresβ U hU).mp (h U hU ((hresα U hU).mpr hUα))
    · intro h U hU hα'
      exact (hresβ U hU).mpr (h U (Set.subset_univ U) ((hresα U hU).mp hα'))
  | tensor α β ih₁ ih₂ =>
    have hsuppα : ∀ U : Set M.World,
        (U.Nonempty → (α.stateResolution M U).Nonempty) ↔ α.Supports M U := fun U ↦ by
      rcases Set.eq_empty_or_nonempty U with rfl | hU
      · simp
      · have heq : (α.stateResolution M U).Nonempty ↔ α.Supports M U := by
          rcases hU with ⟨u, hu⟩
          rw [← PLTensorFormula.stateResolution_restrict_univ M ⟨u, hu⟩ α,
            ← satisfies_kh_iff_stateResolution_univ_nonempty (M.restrict U ⟨u, hu⟩) ⟨u, hu⟩ α,
            ih₁ (M.restrict U ⟨u, hu⟩) ⟨u, hu⟩,
            PLTensorFormula.supports_restrict_univ_iff M ⟨u, hu⟩ α]
        exact ⟨fun h ↦ heq.mp (h hU), fun h _ ↦ heq.mpr h⟩
    have hsuppβ : ∀ U : Set M.World,
        (U.Nonempty → (β.stateResolution M U).Nonempty) ↔ β.Supports M U := fun U ↦ by
      rcases Set.eq_empty_or_nonempty U with rfl | hU
      · simp
      · have heq : (β.stateResolution M U).Nonempty ↔ β.Supports M U := by
          rcases hU with ⟨u, hu⟩
          rw [← PLTensorFormula.stateResolution_restrict_univ M ⟨u, hu⟩ β,
            ← satisfies_kh_iff_stateResolution_univ_nonempty (M.restrict U ⟨u, hu⟩) ⟨u, hu⟩ β,
            ih₂ (M.restrict U ⟨u, hu⟩) ⟨u, hu⟩,
            PLTensorFormula.supports_restrict_univ_iff M ⟨u, hu⟩ β]
        exact ⟨fun h ↦ heq.mp (h hU), fun h _ ↦ heq.mpr h⟩
    rw [satisfies_kh_tensor_iff, PLTensorFormula.supports_tensor_iff_union]
    simp only [hsuppα, hsuppβ]
    constructor
    · rintro ⟨U, hα, hβ⟩
      exact ⟨U, Uᶜ, Set.union_compl_self U, hα, hβ⟩
    · rintro ⟨t, t', htt', ht, ht'⟩
      refine ⟨t, ht, ht'.anti fun v hv ↦ ?_⟩
      have hmem : v ∈ t ∪ t' := htt'.symm ▸ Set.mem_univ v
      exact hmem.elim (fun hvt ↦ absurd hvt hv) id

/-- Model-level know-how satisfaction coincides with support on the full world set:
$\mathcal{M} \vDash \mathsf{Kh}\,\alpha \iff \mathcal{M}, W_{\mathcal{M}} \Vdash \alpha$. -/
theorem modelSatisfies_kh_iff_supports_univ (M : EpistemicModel.{u, w} P)
    (α : PLTensorFormula P) :
    (kh α).ModelSatisfies M ↔ α.Supports M Set.univ := by
  obtain ⟨x⟩ := M.nonempty
  rw [modelSatisfies_kh_iff_satisfies M x α, satisfies_kh_iff_supports_univ]

/-- For any non-empty state `s` in `M`, support of `α` at `s` coincides with model-level
satisfaction of `Kh α` on the submodel `M.restrict s hs`. -/
theorem supports_iff_restrict_modelSatisfies_kh (M : EpistemicModel.{u, w} P)
    {s : Set M.World} (hs : s.Nonempty) (α : PLTensorFormula P) :
    α.Supports M s ↔ (kh α).ModelSatisfies (M.restrict s hs) := by
  rw [modelSatisfies_kh_iff_supports_univ, PLTensorFormula.supports_restrict_univ_iff]

/-- Exact entailment equivalence between inquisitive support entailment and know-how entailment:
$\Gamma \Vdash \alpha \iff \mathsf{Kh}\,\Gamma \vDash \mathsf{Kh}\,\alpha$. -/
theorem supportsEntails_iff_khEntails (Γ : Set (PLTensorFormula P)) (α : PLTensorFormula P) :
    PLTensorFormula.SupportsEntails.{u, w} Γ α ↔
      PALKhPiFormula.Entails.{u, w} (PALKhPiFormula.kh '' Γ) (.kh α) := by
  constructor
  · intro hEnt M x hΓ
    rw [satisfies_kh_iff_supports_univ]
    exact hEnt M Set.univ fun γ hγ ↦
      (satisfies_kh_iff_supports_univ M x γ).mp (hΓ (.kh γ) ⟨γ, hγ, rfl⟩)
  · intro hEnt M s hΓ
    rcases Set.eq_empty_or_nonempty s with rfl | hs
    · exact PLTensorFormula.Supports.empty M α
    · rcases hs with ⟨x, hx⟩
      rw [supports_iff_restrict_modelSatisfies_kh M ⟨x, hx⟩ α,
        modelSatisfies_kh_iff_satisfies (M.restrict s ⟨x, hx⟩) ⟨x, hx⟩ α]
      refine hEnt (M.restrict s ⟨x, hx⟩) ⟨x, hx⟩ ?_
      rintro _ ⟨γ, hγ, rfl⟩
      rw [← modelSatisfies_kh_iff_satisfies (M.restrict s ⟨x, hx⟩) ⟨x, hx⟩ γ,
        ← supports_iff_restrict_modelSatisfies_kh M ⟨x, hx⟩ γ]
      exact hΓ γ hγ

/-- Exact coincidence of inquisitive logic with tensor disjunction and the know-how logic:
$\mathbf{InqL}^\otimes = \mathbf{KhL}$. -/
theorem inqLTensor_eq_khLogic :
    PLTensorFormula.inqLTensor.{u, w} P = PALKhPiFormula.khLogic.{u, w} P := by
  ext α
  have h := supportsEntails_iff_khEntails.{u, w} (∅ : Set (PLTensorFormula P)) α
  simp only [Set.image_empty, PLTensorFormula.mem_inqLTensor_iff, mem_khLogic_iff] at h ⊢
  simpa [PLTensorFormula.supportsEntails_def, PLTensorFormula.supportValid_def,
    PALKhPiFormula.entails_def, PALKhPiFormula.valid_def] using h

end KhLogicEquivInqLTensor
end PALKhPiFormula
end Papers.arxiv_2203_13970
