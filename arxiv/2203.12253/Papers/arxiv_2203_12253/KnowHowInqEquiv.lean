module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "Inquisitive Logic as an Epistemic Logic of Knowing
How", arXiv:2203.12253 (https://arxiv.org/abs/2203.12253; DOI: 10.1016/j.apal.2022.103145).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2203_12253.KnowHowReduction
public import Papers.arxiv_2203_12253.InquisitiveAxiomatics

/-!
# Deduction Theorem, Schema Validities, and Equivalence $\mathbf{InqKh} = \mathbf{InqB}$
(Sections 3.2–3.3)

Knowing-how entailment lifting, the knowing-how deduction theorem, dynamic persistence and
veridicality-update duality, the disjunction property,
validity of $\mathsf{DN}_{\mathsf{Kh}}$, atomic Peirce's law, $\mathsf{KP}_{\mathsf{Kh}}$, and
$\mathsf{ND}_k^{\mathsf{Kh}}$ alongside the full-model counterexample
to general Peirce's schema (L1120), and the model-state equivalence establishing
$\mathbf{InqKh} = \mathbf{InqB}$.

## Main declarations

- Submodel persistence & deduction theorem:
  `Papers.arxiv_2203_12253.modelRes_subset_of_isSubmodel`,
  `Papers.arxiv_2203_12253.entails_kh_imp_iff_kh_imp_kh`,
  `Papers.arxiv_2203_12253.valid_kh_imp_iff_valid_kh_imp_kh`,
  `Papers.arxiv_2203_12253.deduction_thm_list`,
  `Papers.arxiv_2203_12253.deduction_thm`.
- Persistence, update duality, & disjunction property:
  `Papers.arxiv_2203_12253.satisfies_kh_of_isSubmodel`,
  `Papers.arxiv_2203_12253.valid_kh_biimp_box_kh`,
  `Papers.arxiv_2203_12253.valid_ofIntFormula_biimp_dia_kh`,
  `Papers.arxiv_2203_12253.valid_kh_or_iff`.
- Axiom validities & Peirce counterexample: `Papers.arxiv_2203_12253.valid_kh_dn`,
  `Papers.arxiv_2203_12253.valid_kh_peirce_atom`,
  `Papers.arxiv_2203_12253.valid_kh_kp`, `Papers.arxiv_2203_12253.valid_kh_nd`,
  `Papers.arxiv_2203_12253.not_validInModel_fullModel_kh_peirce`,
  `Papers.arxiv_2203_12253.not_valid_kh_peirce`.
- Equivalence $\mathbf{InqKh} = \mathbf{InqB}$:
  `Papers.arxiv_2203_12253.satisfies_kh_iff_supports_worlds`,
  `Papers.arxiv_2203_12253.validInModel_kh_iff_supports_worlds`,
  `Papers.arxiv_2203_12253.supports_iff_validInModel_restrict_kh`,
  `Papers.arxiv_2203_12253.inqEntails_iff_entails_kh`,
  `Papers.arxiv_2203_12253.inqL_eq_inqKhL`.

## Source correspondence

Corresponds to Sections 3.2 and 3.3 of `main.tex` (L1011–1328):
- Valid implication lifting (, L1012–1014):
  `entails_kh_imp_iff_kh_imp_kh`, `valid_kh_imp_iff_valid_kh_imp_kh`.
- Deduction theorem for `Kh` (, L1024–1028):
  `deduction_thm_list`, `deduction_thm`.
- Persistence (, L1044–1047):
  `satisfies_kh_of_isSubmodel`, `valid_kh_biimp_box_kh`.
- Classical truth via `◇ Kh` (, L1056–1058):
  `valid_ofIntFormula_biimp_dia_kh`.
- Disjunction property (, L1068–1070): `valid_kh_or_iff`.
- Axiom validities (, L1084–1096):
  `valid_kh_dn`, `valid_kh_peirce_atom`, `valid_kh_kp`, `valid_kh_nd`.
- Full-model Peirce counterexample (L1120):
  `not_validInModel_fullModel_kh_peirce`, `not_valid_kh_peirce`.
- Model-state equivalence (, L1279–1283):
  `satisfies_kh_iff_supports_worlds`, `validInModel_kh_iff_supports_worlds`.
- State restriction correspondence (, L1307–1309):
  `supports_iff_validInModel_restrict_kh`.
- Entailment equivalence (, L1312–1315): `inqEntails_iff_entails_kh`.
- Logic equality (, L1324–1326): `inqL_eq_inqKhL`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_12253

universe u w

/-! ### Implication Entailment, Deduction Theorem, Persistence, and Disjunction Property -/

section DeductionPersistenceDisjunction

variable {P : Type u} {W : Type w}

/-- Model resolutions persist downward along submodels: `M.modelRes α ⊆ M'.modelRes α`. -/
lemma modelRes_subset_of_isSubmodel {M M' : InfoModel P W} (hsub : M'.IsSubmodel M)
    (α : IntFormula P) : M.modelRes α ⊆ M'.modelRes α := by
  intro x hx
  refine (InfoModel.mem_modelRes_iff M' α x).mpr fun v hv' ↦ ?_
  have hsub' := InfoModel.isSubmodel_iff.mp hsub
  rw [actualRes_eq_of_val_eq (hsub'.2 v hv') α]
  exact (InfoModel.mem_modelRes_iff M α x).mp hx v (hsub'.1 hv')

/-- Satisfaction of `Kh (intListAnd l)` holds iff `Kh γ` holds for every member `γ ∈ l`. -/
lemma satisfies_kh_intListAnd_iff (M : InfoModel P W) (w : W) (l : List (IntFormula P)) :
    (DELKhFormula.kh (intListAnd l)).Satisfies M w ↔
      ∀ γ ∈ l, (DELKhFormula.kh γ).Satisfies M w := by
  induction l with
  | nil =>
    simp only [intListAnd_nil, List.not_mem_nil, false_implies, implies_true, iff_true]
    rw [DELKhFormula.satisfies_kh, IntFormula.top_def]
    let f : ResSpace P (IntFormula.bot.imp .bot) := id
    refine ⟨f, (InfoModel.mem_modelRes_iff M (IntFormula.bot.imp .bot) f).mpr fun v _ ↦ ?_⟩
    exact (InfoModel.mem_actualRes_imp M v IntFormula.bot .bot f).mpr fun x hx ↦ by
      rw [InfoModel.actualRes_bot] at hx
      exact hx.elim
  | cons a l ih =>
    rw [intListAnd_cons, satisfies_kh_and_iff, ih]
    simp

/-- **Proposition**: Under `Kh '' Γ` premises, `Kh (α → β)` is entailed
iff `Kh α → Kh β` is entailed. -/
theorem entails_kh_imp_iff_kh_imp_kh (Γ : Set (IntFormula P)) (α β : IntFormula P) :
    DELKhFormula.Entails (DELKhFormula.kh '' Γ) (.kh (α.imp β)) ↔
      DELKhFormula.Entails (DELKhFormula.kh '' Γ) ((DELKhFormula.kh α).imp (.kh β)) := by
  rw [DELKhFormula.entails_iff, DELKhFormula.entails_iff]
  refine ⟨fun h W M w hw hΓ ↦ ?_, fun h W M w hw hΓ ↦ ?_⟩
  · have hkh := h W M w hw hΓ
    rw [satisfies_kh_imp_iff_forall_isSubmodel] at hkh
    rw [DELKhFormula.satisfies_imp]
    intro hα
    exact (satisfies_kh_iff_validInModel hw β).mpr
      (hkh M (InfoModel.IsSubmodel.refl M) ((satisfies_kh_iff_validInModel hw α).mp hα))
  · rw [satisfies_kh_imp_iff_forall_isSubmodel]
    intro M' hsub hα v hv'
    have hΓ' : ∀ θ ∈ DELKhFormula.kh '' Γ, θ.Satisfies M' v := by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨x, hx⟩ := hΓ (.kh γ) ⟨γ, hγ, rfl⟩
      exact ⟨x, modelRes_subset_of_isSubmodel hsub γ hx⟩
    have himp := h W M' v hv' hΓ'
    rw [DELKhFormula.satisfies_imp] at himp
    exact himp (hα v hv')

/-- **Proposition (, validity)**: `⊨ Kh (α → β)` iff `⊨ Kh α → Kh β`. -/
theorem valid_kh_imp_iff_valid_kh_imp_kh (α β : IntFormula P) :
    (DELKhFormula.kh (α.imp β)).Valid ↔ ((DELKhFormula.kh α).imp (.kh β)).Valid := by
  simpa [DELKhFormula.valid_def] using entails_kh_imp_iff_kh_imp_kh ∅ α β

/-- **Theorem (, list form)**: Deduction theorem for `Kh` over finite
list contexts. -/
theorem deduction_thm_list (Γ' : Set (IntFormula P)) (l : List (IntFormula P))
    (α : IntFormula P) :
    DELKhFormula.Entails (DELKhFormula.kh '' (Γ' ∪ {γ | γ ∈ l})) (.kh α) ↔
      DELKhFormula.Entails (DELKhFormula.kh '' Γ') (.kh ((intListAnd l).imp α)) := by
  rw [entails_kh_imp_iff_kh_imp_kh, DELKhFormula.entails_iff, DELKhFormula.entails_iff]
  refine ⟨fun h W M w hw hΓ' ↦ ?_, fun h W M w hw hΓl ↦ ?_⟩
  · rw [DELKhFormula.satisfies_imp]
    intro hlist
    refine h W M w hw ?_
    rintro _ ⟨γ, hγ | hγl, rfl⟩
    · exact hΓ' (.kh γ) ⟨γ, hγ, rfl⟩
    · exact (satisfies_kh_intListAnd_iff M w l).mp hlist γ hγl
  · have himp := h W M w hw fun _ ⟨γ, hγ, heq⟩ ↦ heq ▸ hΓl (.kh γ) ⟨γ, Or.inl hγ, rfl⟩
    rw [DELKhFormula.satisfies_imp] at himp
    refine himp ((satisfies_kh_intListAnd_iff M w l).mpr fun γ hγl ↦ ?_)
    exact hΓl (.kh γ) ⟨γ, Or.inr hγl, rfl⟩

/-- **Theorem**: Deduction theorem for `Kh`:
`Kh (Γ' ∪ Γ) ⊨ Kh α` iff `Kh Γ' ⊨ Kh (⋀ Γ → α)` for any finite `Γ`. -/
theorem deduction_thm (Γ' Γ : Set (IntFormula P)) (hΓ : Γ.Finite) (α : IntFormula P) :
    DELKhFormula.Entails (DELKhFormula.kh '' (Γ' ∪ Γ)) (.kh α) ↔
      DELKhFormula.Entails (DELKhFormula.kh '' Γ')
        (.kh ((intListAnd hΓ.toFinset.toList).imp α)) := by
  have heq : {γ | γ ∈ hΓ.toFinset.toList} = Γ := by
    ext γ
    simp [Set.Finite.mem_toFinset]
  simpa [heq] using deduction_thm_list Γ' hΓ.toFinset.toList α

/-- **Proposition (, submodel form)**: Satisfaction of `Kh α` persists from `M`
to any submodel `M'` of `M`. -/
theorem satisfies_kh_of_isSubmodel {M M' : InfoModel P W} (hsub : M'.IsSubmodel M)
    {w v : W} {α : IntFormula P} (h : (DELKhFormula.kh α).Satisfies M w) :
    (DELKhFormula.kh α).Satisfies M' v := by
  rw [DELKhFormula.satisfies_kh] at h ⊢
  obtain ⟨x, hx⟩ := h
  exact ⟨x, modelRes_subset_of_isSubmodel hsub α hx⟩

/-- **Proposition**: `Kh α ↔ □ Kh α` is valid for every `α`. -/
theorem valid_kh_biimp_box_kh (α : IntFormula P) :
    ((DELKhFormula.kh α).biimp (.box (.kh α))).Valid := by
  rw [DELKhFormula.valid_iff]
  intro W M w hw
  rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_box]
  exact ⟨fun h _ hsub _ ↦ satisfies_kh_of_isSubmodel hsub h,
    fun h ↦ h M (InfoModel.IsSubmodel.refl M) hw⟩

/-- **Proposition**: `α ↔ ◇ Kh α` is valid for every `α : IntFormula P`.
-/
theorem valid_ofIntFormula_biimp_dia_kh (α : IntFormula P) :
    ((DELKhFormula.ofIntFormula α).biimp (.dia (.kh α))).Valid := by
  rw [DELKhFormula.valid_iff]
  intro W M w hw
  rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_dia,
    satisfies_ofIntFormula_iff_nonempty_actualRes]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨M', hsub, hw', hkh⟩ ↦ ?_⟩
  · have hne : ({w} : Set W).Nonempty := ⟨w, rfl⟩
    let M' : InfoModel P W := M.restrict {w} hne
    refine ⟨M', InfoModel.isSubmodel_restrict (Set.singleton_subset_iff.mpr hw) hne, rfl, ?_⟩
    rw [DELKhFormula.satisfies_kh]
    refine ⟨x, (InfoModel.mem_modelRes_iff M' α x).mpr fun v hv ↦ ?_⟩
    rw [InfoModel.restrict_worlds, Set.mem_singleton_iff] at hv
    subst hv
    have heq : M'.val v = M.val v := rfl
    rwa [actualRes_eq_of_val_eq heq α]
  · rw [DELKhFormula.satisfies_kh] at hkh
    obtain ⟨x, hx⟩ := hkh
    have hxw := (InfoModel.mem_modelRes_iff M' α x).mp hx w hw'
    have hval := (InfoModel.isSubmodel_iff.mp hsub).2 w hw'
    rw [actualRes_eq_of_val_eq hval α] at hxw
    exact ⟨x, hxw⟩

/-- **Proposition (, Disjunction Property)**:
`⊨ Kh (α ∨ β)` if and only if `⊨ Kh α` or `⊨ Kh β`. -/
theorem valid_kh_or_iff (α β : IntFormula P) :
    (DELKhFormula.kh (α.or β)).Valid ↔
      (DELKhFormula.kh α).Valid ∨ (DELKhFormula.kh β).Valid := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot
    rw [not_or, DELKhFormula.valid_iff, DELKhFormula.valid_iff] at hnot
    push Not at hnot
    obtain ⟨⟨W₁, M₁, w₁, hw₁, hnα⟩, ⟨W₂, M₂, w₂, hw₂, hnβ⟩⟩ := hnot
    let M : InfoModel P (W₁ ⊕ W₂) := M₁.disjUnion M₂
    have hw : Sum.inl w₁ ∈ M.worlds := InfoModel.inl_mem_disjUnion_worlds.mpr hw₁
    have hαβ := DELKhFormula.valid_iff.mp h (W₁ ⊕ W₂) M (Sum.inl w₁) hw
    rw [satisfies_kh_or_iff] at hαβ
    rcases hαβ with ⟨x, hx⟩ | ⟨y, hy⟩
    · apply hnα
      refine ⟨x, (InfoModel.mem_modelRes_iff M₁ α x).mpr fun v hv ↦ ?_⟩
      have hvx := (InfoModel.mem_modelRes_iff M α x).mp hx (Sum.inl v)
        (InfoModel.inl_mem_disjUnion_worlds.mpr hv)
      have heq : M₁.val v = M.val (Sum.inl v) := (InfoModel.disjUnion_val_inl M₁ M₂ v).symm
      rwa [actualRes_eq_of_val_eq heq α]
    · apply hnβ
      refine ⟨y, (InfoModel.mem_modelRes_iff M₂ β y).mpr fun v hv ↦ ?_⟩
      have hvy := (InfoModel.mem_modelRes_iff M β y).mp hy (Sum.inr v)
        (InfoModel.inr_mem_disjUnion_worlds.mpr hv)
      have heq : M₂.val v = M.val (Sum.inr v) := (InfoModel.disjUnion_val_inr M₁ M₂ v).symm
      rwa [actualRes_eq_of_val_eq heq β]
  · rcases h with hα | hβ
    · rw [DELKhFormula.valid_iff]
      intro W M w hw
      rw [satisfies_kh_or_iff]
      exact Or.inl (DELKhFormula.valid_univ hα W M w hw)
    · rw [DELKhFormula.valid_iff]
      intro W M w hw
      rw [satisfies_kh_or_iff]
      exact Or.inr (DELKhFormula.valid_univ hβ W M w hw)

end DeductionPersistenceDisjunction

/-! ### Axiom Validities and Peirce Counterexample -/

section AxiomValidities

variable {P : Type u} {W : Type w}

/-- **Proposition (, $\mathsf{DN}_{\mathsf{Kh}}$)**:
`Kh (¬¬p → p)` is valid for every atom `p : P`. -/
theorem valid_kh_dn (p : P) :
    (DELKhFormula.kh ((IntFormula.var p).neg.neg.imp (.var p))).Valid := by
  rw [valid_kh_imp_iff_valid_kh_imp_kh, DELKhFormula.valid_iff]
  intro W M w hw
  rw [DELKhFormula.satisfies_imp]
  intro hnn
  have h1 := DELKhFormula.valid_univ (valid_kh_neg_neg_biimp_k (.var p)) W M w hw
  have h2 := DELKhFormula.valid_univ (valid_kh_var_biimp_k_var p) W M w hw
  rw [DELKhFormula.satisfies_biimp] at h1 h2
  exact h2.mpr (h1.mp hnn)

/-- **Proposition (, atomic Peirce's law)**:
`Kh (((p → q) → p) → p)` is valid for all atoms `p, q : P`. -/
theorem valid_kh_peirce_atom (p q : P) :
    (DELKhFormula.kh ((((IntFormula.var p).imp (.var q)).imp (.var p)).imp (.var p))).Valid := by
  rw [valid_kh_imp_iff_valid_kh_imp_kh, DELKhFormula.valid_iff]
  intro W M w _
  rw [DELKhFormula.satisfies_imp]
  intro h1
  by_contra hnp
  rw [satisfies_kh_var_iff] at hnp
  push Not at hnp
  obtain ⟨v, hv, hnv⟩ := hnp
  have hne : ({v} : Set W).Nonempty := ⟨v, rfl⟩
  let M' : InfoModel P W := M.restrict {v} hne
  have hsub : M'.IsSubmodel M := InfoModel.isSubmodel_restrict (Set.singleton_subset_iff.mpr hv) hne
  have hsub_imp := (satisfies_kh_imp_iff_forall_isSubmodel M w _ _).mp h1 M' hsub
  have hpq : (DELKhFormula.kh ((IntFormula.var p).imp (.var q))).ValidInModel M' := by
    intro u _
    rw [DELKhFormula.satisfies_kh]
    let f : ResSpace P ((IntFormula.var p).imp (.var q)) := fun _ ↦ default
    refine ⟨f, (InfoModel.mem_modelRes_iff M' _ f).mpr fun z hz ↦ ?_⟩
    dsimp only [M'] at hz
    rw [InfoModel.restrict_worlds, Set.mem_singleton_iff] at hz
    subst hz
    exact (InfoModel.mem_actualRes_imp M' z (.var p) (.var q) f).mpr fun x hx ↦ by
      rw [InfoModel.mem_actualRes_var] at hx
      exact absurd hx hnv
  have hvp := hsub_imp hpq v rfl
  rw [satisfies_kh_var_iff] at hvp
  exact hnv (hvp v rfl)

/-- **Proposition (, $\mathsf{KP}_{\mathsf{Kh}}$)**:
`Kh ((¬α → β ∨ γ) → (¬α → β) ∨ (¬α → γ))` is valid. -/
theorem valid_kh_kp (α β γ : IntFormula P) :
    (DELKhFormula.kh ((α.neg.imp (β.or γ)).imp ((α.neg.imp β).or (α.neg.imp γ)))).Valid := by
  rw [valid_kh_imp_iff_valid_kh_imp_kh, DELKhFormula.valid_iff]
  intro W M w _
  rw [DELKhFormula.satisfies_imp]
  intro hante
  by_contra hcon
  rw [satisfies_kh_or_iff, not_or] at hcon
  have himp₁ := (satisfies_kh_imp_iff_forall_isSubmodel M w α.neg β).not.mp hcon.1
  have himp₂ := (satisfies_kh_imp_iff_forall_isSubmodel M w α.neg γ).not.mp hcon.2
  push Not at himp₁ himp₂
  obtain ⟨M₁, hsub₁, hα₁, hnβ⟩ := himp₁
  obtain ⟨M₂, hsub₂, hα₂, hnγ⟩ := himp₂
  let U : Set W := M₁.worlds ∪ M₂.worlds
  have hUne : U.Nonempty :=
    let ⟨v, hv⟩ := M₁.nonempty
    ⟨v, Or.inl hv⟩
  have hUM : U ⊆ M.worlds :=
    Set.union_subset (InfoModel.isSubmodel_iff.mp hsub₁).1 (InfoModel.isSubmodel_iff.mp hsub₂).1
  let M' : InfoModel P W := M.restrict U hUne
  have hsubM' : M'.IsSubmodel M := InfoModel.isSubmodel_restrict hUM hUne
  have hsub₁' : M₁.IsSubmodel M' :=
    InfoModel.isSubmodel_iff.mpr ⟨Set.subset_union_left, (InfoModel.isSubmodel_iff.mp hsub₁).2⟩
  have hsub₂' : M₂.IsSubmodel M' :=
    InfoModel.isSubmodel_iff.mpr ⟨Set.subset_union_right, (InfoModel.isSubmodel_iff.mp hsub₂).2⟩
  have hα' : (DELKhFormula.kh α.neg).ValidInModel M' := by
    intro v _
    rw [satisfies_kh_neg_iff]
    rintro u (hu₁ | hu₂)
    · have hsat := (satisfies_kh_neg_iff M₁ u α).mp (hα₁ u hu₁) u hu₁
      rwa [← actualRes_eq_of_val_eq ((InfoModel.isSubmodel_iff.mp hsub₁').2 u hu₁) α]
    · have hsat := (satisfies_kh_neg_iff M₂ u α).mp (hα₂ u hu₂) u hu₂
      rwa [← actualRes_eq_of_val_eq ((InfoModel.isSubmodel_iff.mp hsub₂').2 u hu₂) α]
  have hβγ := (satisfies_kh_imp_iff_forall_isSubmodel M w _ _).mp hante M' hsubM' hα'
  have hv₀ := M'.nonempty.some_mem
  have hdisj := hβγ M'.nonempty.some hv₀
  rw [satisfies_kh_or_iff] at hdisj
  rcases hdisj with hβ | hγ
  · exact hnβ fun v _ ↦ satisfies_kh_of_isSubmodel hsub₁' hβ
  · exact hnγ fun v _ ↦ satisfies_kh_of_isSubmodel hsub₂' hγ

private lemma satisfies_kh_bigOrFin_iff (M : InfoModel P W) (w : W) {n : ℕ}
    (f : Fin (n + 1) → IntFormula P) :
    (DELKhFormula.kh (bigOrFin f)).Satisfies M w ↔
      ∃ i : Fin (n + 1), (DELKhFormula.kh (f i)).Satisfies M w := by
  induction n with
  | zero =>
    rw [bigOrFin_zero]
    exact ⟨fun h ↦ ⟨0, h⟩, fun ⟨i, hi⟩ ↦ Fin.eq_zero i ▸ hi⟩
  | succ n ih =>
    rw [bigOrFin_succ, satisfies_kh_or_iff, ih]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) (fun ⟨i, hi⟩ ↦ ⟨i.succ, hi⟩),
      fun ⟨i, hi⟩ ↦ (Fin.eq_zero_or_eq_succ i).elim
        (fun h0 ↦ Or.inl (h0 ▸ hi)) (fun ⟨j, hj⟩ ↦ Or.inr ⟨j, hj ▸ hi⟩)⟩

/-- **Proposition (, $\mathsf{ND}_k^{\mathsf{Kh}}$)**:
`Kh ((¬α → ⋁_{i} ¬β_i) → ⋁_{i} (¬α → ¬β_i))` is valid. -/
theorem valid_kh_nd (n : ℕ) (α : IntFormula P) (β : Fin (n + 1) → IntFormula P) :
    (DELKhFormula.kh ((α.neg.imp (bigOrFin fun i ↦ (β i).neg)).imp
      (bigOrFin fun i ↦ α.neg.imp (β i).neg))).Valid := by
  classical
  rw [valid_kh_imp_iff_valid_kh_imp_kh, DELKhFormula.valid_iff]
  intro W M w _
  rw [DELKhFormula.satisfies_imp]
  intro hante
  by_contra hcon
  rw [satisfies_kh_bigOrFin_iff] at hcon
  push Not at hcon
  have hex : ∀ i : Fin (n + 1), ∃ Mᵢ : InfoModel P W,
      Mᵢ.IsSubmodel M ∧ (DELKhFormula.kh α.neg).ValidInModel Mᵢ ∧
        ¬ (DELKhFormula.kh (β i).neg).ValidInModel Mᵢ := by
    intro i
    have hi := (satisfies_kh_imp_iff_forall_isSubmodel M w α.neg (β i).neg).not.mp (hcon i)
    push Not at hi
    exact hi
  let Mᵢ : Fin (n + 1) → InfoModel P W := fun i ↦ Classical.choose (hex i)
  have hsubᵢ : ∀ i, (Mᵢ i).IsSubmodel M := fun i ↦ (Classical.choose_spec (hex i)).1
  have hαᵢ : ∀ i, (DELKhFormula.kh α.neg).ValidInModel (Mᵢ i) :=
    fun i ↦ (Classical.choose_spec (hex i)).2.1
  have hnβᵢ : ∀ i, ¬ (DELKhFormula.kh (β i).neg).ValidInModel (Mᵢ i) :=
    fun i ↦ (Classical.choose_spec (hex i)).2.2
  let U : Set W := ⋃ i : Fin (n + 1), (Mᵢ i).worlds
  have hUne : U.Nonempty :=
    let ⟨v, hv⟩ := (Mᵢ 0).nonempty
    ⟨v, Set.mem_iUnion.mpr ⟨0, hv⟩⟩
  have hUM : U ⊆ M.worlds := Set.iUnion_subset fun i ↦ (InfoModel.isSubmodel_iff.mp (hsubᵢ i)).1
  let M' : InfoModel P W := M.restrict U hUne
  have hsubM' : M'.IsSubmodel M := InfoModel.isSubmodel_restrict hUM hUne
  have hsubᵢ' : ∀ i, (Mᵢ i).IsSubmodel M' := fun i ↦
    InfoModel.isSubmodel_iff.mpr
      ⟨Set.subset_iUnion (fun j ↦ (Mᵢ j).worlds) i, (InfoModel.isSubmodel_iff.mp (hsubᵢ i)).2⟩
  have hα' : (DELKhFormula.kh α.neg).ValidInModel M' := by
    intro v _
    rw [satisfies_kh_neg_iff]
    intro u hu
    obtain ⟨i, hui⟩ := Set.mem_iUnion.mp hu
    have hsat := (satisfies_kh_neg_iff (Mᵢ i) u α).mp (hαᵢ i u hui) u hui
    rwa [← actualRes_eq_of_val_eq ((InfoModel.isSubmodel_iff.mp (hsubᵢ' i)).2 u hui) α]
  have hβs := (satisfies_kh_imp_iff_forall_isSubmodel M w _ _).mp hante M' hsubM' hα'
  have hv₀ := M'.nonempty.some_mem
  obtain ⟨i, hi⟩ := (satisfies_kh_bigOrFin_iff M' M'.nonempty.some _).mp (hβs M'.nonempty.some hv₀)
  exact hnβᵢ i fun v _ ↦ satisfies_kh_of_isSubmodel (hsubᵢ' i) hi

/-- **Counterexample to general Peirce schema (L1120)**: On `InfoModel.fullModel P`, taking
`α = p ∨ ¬p` and `β = p` falsifies `Kh (((α → β) → α) → α)`. -/
theorem not_validInModel_fullModel_kh_peirce (p : P) :
    let α : IntFormula P := (IntFormula.var p).or (IntFormula.var p).neg
    let β : IntFormula P := .var p
    ¬ (DELKhFormula.kh (((α.imp β).imp α).imp α)).ValidInModel (InfoModel.fullModel P) := by
  intro α β h
  have hsat := h ({p} : Set P) trivial
  have hante : (DELKhFormula.kh ((α.imp β).imp α)).ValidInModel (InfoModel.fullModel P) := by
    intro S _
    rw [satisfies_kh_imp_iff_forall_isSubmodel]
    intro M' _ himp
    by_cases hp : ∀ v ∈ M'.worlds, p ∈ M'.val v
    · intro v _
      rw [DELKhFormula.satisfies_kh]
      refine ⟨Sum.inl default, (InfoModel.mem_modelRes_iff M' α _).mpr fun u hu ↦ ?_⟩
      exact (InfoModel.mem_actualRes_or M' u (IntFormula.var p) (IntFormula.var p).neg _).mpr
        (Or.inl ⟨default, (InfoModel.mem_actualRes_var M' u p default).mpr (hp u hu), rfl⟩)
    · push Not at hp
      obtain ⟨v₀, hv₀, hnv₀⟩ := hp
      have hne : ({v₀} : Set (Set P)).Nonempty := ⟨v₀, rfl⟩
      let M'' : InfoModel P (Set P) := M'.restrict {v₀} hne
      have hsub'' : M''.IsSubmodel M' :=
        InfoModel.isSubmodel_restrict (Set.singleton_subset_iff.mpr hv₀) hne
      have hα'' : (DELKhFormula.kh α).ValidInModel M'' := by
        intro u _
        rw [DELKhFormula.satisfies_kh]
        refine ⟨Sum.inr (fBot P (.var p)),
          (InfoModel.mem_modelRes_iff M'' α _).mpr fun z hz ↦ ?_⟩
        dsimp only [M''] at hz
        rw [InfoModel.restrict_worlds, Set.mem_singleton_iff] at hz
        subst hz
        have hemp : M''.actualRes z (.var p) = ∅ := by
          ext a
          rw [InfoModel.mem_actualRes_var]
          simp only [M'', InfoModel.restrict_val, Set.mem_empty_iff_false, iff_false]
          exact hnv₀
        refine (InfoModel.mem_actualRes_or M'' z (IntFormula.var p) (IntFormula.var p).neg _).mpr
          (Or.inr ⟨fBot P (.var p), ?_, rfl⟩)
        rw [actualRes_neg_of_eq_empty M'' z (.var p) hemp]
        exact rfl
      have hβ'' := (satisfies_kh_imp_iff_forall_isSubmodel M' v₀ α β).mp
        (himp v₀ hv₀) M'' hsub'' hα''
      have hpv₀ := hβ'' v₀ rfl
      rw [DELKhFormula.satisfies_kh] at hpv₀
      obtain ⟨x, hx⟩ := hpv₀
      have hmem := (InfoModel.mem_modelRes_iff M'' (.var p) x).mp hx v₀ rfl
      rw [InfoModel.mem_actualRes_var, InfoModel.restrict_val] at hmem
      exact absurd hmem hnv₀
  have hconc := (satisfies_kh_imp_iff_forall_isSubmodel (InfoModel.fullModel P) {p} _ _).mp
    hsat (InfoModel.fullModel P) (InfoModel.IsSubmodel.refl _) hante ({p} : Set P) trivial
  rw [satisfies_kh_or_iff] at hconc
  rcases hconc with hp | hnp
  · rw [satisfies_kh_var_iff] at hp
    exact hp (∅ : Set P) trivial
  · rw [satisfies_kh_neg_iff] at hnp
    have hemp := hnp ({p} : Set P) trivial
    have hmem : (default : ResSpace P (.var p)) ∈ (InfoModel.fullModel P).actualRes {p} (.var p) :=
      (InfoModel.mem_actualRes_var _ _ _ _).mpr rfl
    rw [hemp] at hmem
    exact hmem

/-- **Counterexample to general Peirce schema (L1120)**: `Kh (((α → β) → α) → α)` is not valid
for `α = p ∨ ¬p` and `β = p`. -/
theorem not_valid_kh_peirce (p : P) :
    let α : IntFormula P := (IntFormula.var p).or (IntFormula.var p).neg
    let β : IntFormula P := .var p
    ¬ (DELKhFormula.kh (((α.imp β).imp α).imp α)).Valid := by
  intro α β h
  exact not_validInModel_fullModel_kh_peirce p fun S _ ↦
    DELKhFormula.valid_iff.mp h (Set P) (InfoModel.fullModel P) S trivial

end AxiomValidities

/-! ### Equivalence $\mathbf{InqKh} = \mathbf{InqB}$ -/

section InqKhEquivInqB

variable {P : Type u} {W : Type w}

/-- **Lemma (, satisfaction form)**: `M, w ⊨ Kh α` if and only if
`M, M.worlds ⊩ α`. -/
theorem satisfies_kh_iff_supports_worlds (M : InfoModel P W) (w : W) (α : IntFormula P) :
    (DELKhFormula.kh α).Satisfies M w ↔ M.Supports M.worlds α := by
  induction α generalizing M w with
  | var p => rw [satisfies_kh_var_iff, InfoModel.supports_var]
  | bot =>
    have hbot := DELKhFormula.valid_univ valid_kh_bot_biimp_bot W M M.nonempty.some
      M.nonempty.some_mem
    rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_bot] at hbot
    rw [satisfies_kh_iff_satisfies_kh M w M.nonempty.some .bot, hbot, InfoModel.supports_bot]
    exact ⟨False.elim, fun h ↦ M.nonempty.ne_empty h⟩
  | or α β ihα ihβ => rw [satisfies_kh_or_iff, ihα M w, ihβ M w, InfoModel.supports_or]
  | and α β ihα ihβ => rw [satisfies_kh_and_iff, ihα M w, ihβ M w, InfoModel.supports_and]
  | imp α β ihα ihβ =>
    rw [satisfies_kh_imp_iff_forall_isSubmodel, InfoModel.supports_imp]
    have hsub_eq : ∀ M' : InfoModel P W, M'.IsSubmodel M →
        ((DELKhFormula.kh α).ValidInModel M' ↔ M.Supports M'.worlds α) ∧
          ((DELKhFormula.kh β).ValidInModel M' ↔ M.Supports M'.worlds β) := by
      intro M' hsub
      have hw' : M'.nonempty.some ∈ M'.worlds := M'.nonempty.some_mem
      have heqOn := (InfoModel.isSubmodel_iff.mp hsub).2
      constructor
      · rw [← satisfies_kh_iff_validInModel hw', ihα M' M'.nonempty.some]
        exact InfoModel.supports_eq_of_eqOn heqOn α
      · rw [← satisfies_kh_iff_validInModel hw', ihβ M' M'.nonempty.some]
        exact InfoModel.supports_eq_of_eqOn heqOn β
    refine ⟨fun h s hs hα ↦ ?_, fun h M' hsub hα ↦ ?_⟩
    · rcases s.eq_empty_or_nonempty with rfl | hsne
      · exact InfoModel.Supports.empty M β
      · let M' : InfoModel P W := M.restrict s hsne
        have hsub : M'.IsSubmodel M := InfoModel.isSubmodel_restrict hs hsne
        exact (hsub_eq M' hsub).2.mp (h M' hsub ((hsub_eq M' hsub).1.mpr hα))
    · have hsub' := InfoModel.isSubmodel_iff.mp hsub
      exact (hsub_eq M' hsub).2.mpr (h M'.worlds hsub'.1 ((hsub_eq M' hsub).1.mp hα))

/-- **Lemma (, model-validity form)**: `M ⊨ Kh α` if and only if
`M, M.worlds ⊩ α`. -/
theorem validInModel_kh_iff_supports_worlds (M : InfoModel P W) (α : IntFormula P) :
    (DELKhFormula.kh α).ValidInModel M ↔ M.Supports M.worlds α := by
  rw [← satisfies_kh_iff_validInModel M.nonempty.some_mem,
    satisfies_kh_iff_supports_worlds M M.nonempty.some α]

/-- **Proposition**: For any nonempty state `s ⊆ M.worlds`,
`M, s ⊩ α` if and only if `M_s ⊨ Kh α`. -/
theorem supports_iff_validInModel_restrict_kh (M : InfoModel P W) (s : Set W)
    (hs : s.Nonempty) (hsM : s ⊆ M.worlds) (α : IntFormula P) :
    M.Supports s α ↔ (DELKhFormula.kh α).ValidInModel (M.restrict s hs) := by
  have hsub := InfoModel.isSubmodel_restrict hsM hs
  rw [validInModel_kh_iff_supports_worlds, InfoModel.restrict_worlds]
  exact (InfoModel.supports_eq_of_eqOn (InfoModel.isSubmodel_iff.mp hsub).2 α).symm

/-- **Theorem**: Inquisitive entailment coincides with knowing-how entailment:
`Γ ⊩ α` if and only if `Kh '' Γ ⊨ Kh α`. -/
theorem inqEntails_iff_entails_kh (Γ : Set (IntFormula P)) (α : IntFormula P) :
    InqEntails Γ α ↔ DELKhFormula.Entails (DELKhFormula.kh '' Γ) (.kh α) := by
  rw [inqEntails_iff, DELKhFormula.entails_iff]
  refine ⟨fun h W M w _ hΓ ↦ ?_, fun h W M s hs hΓ ↦ ?_⟩
  · refine (satisfies_kh_iff_supports_worlds M w α).mpr (h W M M.worlds Set.Subset.rfl ?_)
    intro γ hγ
    exact (satisfies_kh_iff_supports_worlds M w γ).mp (hΓ (.kh γ) ⟨γ, hγ, rfl⟩)
  · rcases s.eq_empty_or_nonempty with rfl | hsne
    · exact InfoModel.Supports.empty M α
    · let M' : InfoModel P W := M.restrict s hsne
      have hw' : hsne.some ∈ M'.worlds := hsne.some_mem
      have hΓ' : ∀ θ ∈ DELKhFormula.kh '' Γ, θ.Satisfies M' hsne.some := by
        rintro _ ⟨γ, hγ, rfl⟩
        have hsup := (supports_iff_validInModel_restrict_kh M s hsne hs γ).mp (hΓ γ hγ)
        exact (satisfies_kh_iff_validInModel hw' γ).mpr hsup
      have hα := h W M' hsne.some hw' hΓ'
      exact (supports_iff_validInModel_restrict_kh M s hsne hs α).mpr
        ((satisfies_kh_iff_validInModel hw' α).mp hα)

/-- **Corollary**: Propositional inquisitive logic coincides with the
valid knowing-how fragment: `InqL P = InqKhL P`. -/
theorem inqL_eq_inqKhL (P : Type u) : InqL P = InqKhL P := by
  ext α
  rw [mem_inqL_iff, mem_inqKhL_iff, inqEntails_iff_entails_kh, Set.image_empty,
    DELKhFormula.valid_def]

end InqKhEquivInqB

end Papers.arxiv_2203_12253
