module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, Rosalie
   Iemhoff, and Raheleh Jalali, "Uniform Lyndon interpolation for intuitionistic monotone modal
   logic", arXiv:2208.04607, https://arxiv.org/abs/2208.04607. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04607.ExistsInterpProof
public import Papers.arxiv_2208_04607.ForallInterpProof

/-!
# Uniform Lyndon Interpolation for $\mathbf{G4iM}$ and $\mathsf{iM}$

Closure of the simultaneous well-founded induction establishing Theorem `ThmULIPG4iM` (uniform
Lyndon interpolation for $\mathbf{G4iM}$ over `P : Type u`), Corollary `corULIP` (ULIP, UIP, LIP,
and CIP for the intuitionistic monotone modal logic $\mathsf{iM}$), consistency of $\mathsf{iM}$,
and concrete modal non-vacuity checks under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_04607.G4iMHasULIP`: uniform Lyndon interpolation property for
  $\mathbf{G4iM}$.
- `Papers.arxiv_2208_04607.existsInterp_exists1`, `existsInterp_exists2`,
  `forallInterp_forall1`, `forallInterp_forall2`: conditions $(exists1)$, $(exists2)$,
  $(forall1)$, and $(forall2)$ for `existsInterp` and `forallInterp`.
- `Papers.arxiv_2208_04607.g4iM_hasULIP`: Theorem `ThmULIPG4iM` ($\mathbf{G4iM}$ has ULIP).
- `Papers.arxiv_2208_04607.imLogic_hasULIP`, `imLogic_hasUIP`, `imLogic_hasLIP`,
  `imLogic_hasCIP`: Corollary `corULIP` ($\mathsf{iM}$ has ULIP, UIP, LIP, and CIP).
- `Papers.arxiv_2208_04607.bot_not_mem_imLogic`, `imLogic_box_and_mem`,
  `imLogic_ulip_witness_bool`, `top_weight_ne_one_and_impR_descent`,
  `lemstrict_same_principal_witness`: consistency, modal non-vacuity, and errata witnesses.

## Source correspondence

- `aiml22.tex` (`\label{ThmULIPG4iM}`, lines 590–607, 689–695):
  `G4iMHasULIP`, `existsInterp_exists1`, `existsInterp_exists2`, `forallInterp_forall1`,
  `forallInterp_forall2`, `g4iM_hasULIP`.
- `aiml22.tex` (`\label{corULIP}`, lines 609–617):
  `imLogic_hasULIP`, `imLogic_hasUIP`, `imLogic_hasLIP`, `imLogic_hasCIP`.

## Formalization Notes

None in the ULIP closure theorems (see `AxiomULIP.lean` and `InterpolantDef.lean` for the line
680 $\bigwedge$ vs $\bigvee$ repair, `G3iMwMeta.lean` for the line 432 $M^{\mathrm{seq}}_\Box$
invertibility and line 460 `lemstrict` notes, and `top_weight_ne_one_and_impR_descent` /
`lemstrict_same_principal_witness` below).
-/

namespace Papers.arxiv_2208_04607

public section

universe u

section UniformLyndon
variable {P : Type u}

/-! ### 1. Well-Founded Closure of `ExistsInterpProp` and `ForallInterpProp` -/

private def ULIPPack (p : P) (w : Multiset (IntModalFormula P)) : Prop :=
  (∀ (c : Polarity) (Γ : Multiset (IntModalFormula P)), Γ = w → ExistsInterpProp c p Γ) ∧
    (∀ (c : Polarity) (S : ModalSequent P),
      S.formMultiset = w → S.IsSingleConclusion → ForallInterpProp c p S)

private theorem ulipPack_wf (p : P) (w : Multiset (IntModalFormula P)) : ULIPPack p w := by
  refine Multiset.wellFounded_isDershowitzMannaLT.induction w fun w ih ↦ ?_
  have ihEx : ∀ (c' : Polarity) (Γ' : Multiset (IntModalFormula P)),
      Multiset.IsDershowitzMannaLT Γ' w → ExistsInterpProp c' p Γ' :=
    fun c' Γ' hlt ↦ (ih Γ' hlt).1 c' Γ' rfl
  have ihFa : ∀ (c' : Polarity) (T : ModalSequent P),
      Multiset.IsDershowitzMannaLT T.formMultiset w →
      T.IsSingleConclusion → ForallInterpProp c' p T :=
    fun c' T hlt hT ↦ (ih T.formMultiset hlt).2 c' T rfl hT
  have hEx : ∀ (c : Polarity) (Γ : Multiset (IntModalFormula P)),
      Γ = w → ExistsInterpProp c p Γ :=
    fun c Γ hΓ ↦ existsInterp_step w ihEx ihFa c Γ hΓ
  have hFa : ∀ (c : Polarity) (S : ModalSequent P),
      S.formMultiset = w → S.IsSingleConclusion → ForallInterpProp c p S :=
    fun c S hSw hS ↦
      forallInterp_step ihEx (fun c' ↦ hEx c' w rfl) ihFa c S hSw hS
  exact ⟨hEx, hFa⟩

/-! ### 2. Theorem `ThmULIPG4iM` (`aiml22.tex:590-607`) -/

/-- Condition $(exists1)$: $\Gamma \Rightarrow \exists^\circ p \Gamma$ is
$\mathbf{G4iM}$-derivable. -/
theorem existsInterp_exists1 (c : Polarity) (p : P) (Γ : Multiset (IntModalFormula P)) :
    G4iMProves ⟨Γ, {existsInterp c p Γ}⟩ := by
  have h := (ulipPack_wf p Γ).1 c Γ rfl
  rw [existsInterpProp_def] at h
  exact h.1

/-- Condition $(exists2)$: if $p \notin V^\circ(\bar{C} \Rightarrow \bar{D})$, $|\bar{D}| \le 1$,
and $\Gamma, \bar{C} \Rightarrow \bar{D}$ is $\mathbf{G4iM}$-derivable, then
$\exists^\circ p \Gamma, \bar{C} \Rightarrow \bar{D}$ is $\mathbf{G4iM}$-derivable. -/
theorem existsInterp_exists2 (c : Polarity) (p : P) (Γ C D : Multiset (IntModalFormula P))
    (hD : D.card ≤ 1) (hfree : p ∉ (⟨C, D⟩ : ModalSequent P).signedVars c)
    (hprov : G4iMProves ⟨Γ + C, D⟩) :
    G4iMProves ⟨existsInterp c p Γ ::ₘ C, D⟩ := by
  have h := (ulipPack_wf p Γ).1 c Γ rfl
  rw [existsInterpProp_def] at h
  exact h.2 C D hD hfree hprov

/-- Condition $(forall1)$: for any single-conclusion sequent $S$, $S \cdot (\forall^\circ p S
\Rightarrow)$ is $\mathbf{G4iM}$-derivable. -/
theorem forallInterp_forall1 (c : Polarity) (p : P) (S : ModalSequent P)
    (hS : S.IsSingleConclusion) :
    G4iMProves ⟨forallInterp c p S ::ₘ S.ant, S.succ⟩ := by
  have h := (ulipPack_wf p S.formMultiset).2 c S rfl hS
  rw [forallInterpProp_def] at h
  exact h.1

/-- Condition $(forall2)$: for any single-conclusion sequent $S$ and multiset $\bar{C}$ with
$p \notin V^\circ(\bar{C})$, if $S \cdot (\bar{C} \Rightarrow)$ is $\mathbf{G4iM}$-derivable,
then $\bar{C}, \exists^\diamond p S^a \Rightarrow \forall^\circ p S$ is
$\mathbf{G4iM}$-derivable. -/
theorem forallInterp_forall2 (c : Polarity) (p : P) (S : ModalSequent P)
    (hS : S.IsSingleConclusion) (C : Multiset (IntModalFormula P))
    (hfree : p ∉ IntModalFormula.multisetSignedVars c C)
    (hprov : G4iMProves ⟨S.ant + C, S.succ⟩) :
    G4iMProves ⟨existsInterp c.dual p S.ant ::ₘ C, {forallInterp c p S}⟩ := by
  have h := (ulipPack_wf p S.formMultiset).2 c S rfl hS
  rw [forallInterpProp_def] at h
  exact h.2 C hfree hprov

/-- Uniform Lyndon interpolation property for single-conclusion sequents in $\mathbf{G4iM}$
(Theorem `ThmULIPG4iM`, `aiml22.tex:590-607`). -/
def G4iMHasULIP (P : Type u) : Prop :=
  ∀ p : P,
    ∃ (ex : Polarity → Multiset (IntModalFormula P) → IntModalFormula P)
      (fa : Polarity → ModalSequent P → IntModalFormula P),
      (∀ (c : Polarity) (Γ : Multiset (IntModalFormula P)),
        IntModalFormula.IsSignedFree c p (ex c Γ) ∧
        (∀ d : Polarity, (ex c Γ).signedVars d ⊆ IntModalFormula.multisetSignedVars d Γ) ∧
        G4iMProves ⟨Γ, {ex c Γ}⟩ ∧
        (∀ C D : Multiset (IntModalFormula P), D.card ≤ 1 →
          p ∉ (⟨C, D⟩ : ModalSequent P).signedVars c →
          G4iMProves ⟨Γ + C, D⟩ → G4iMProves ⟨ex c Γ ::ₘ C, D⟩)) ∧
      (∀ (c : Polarity) (S : ModalSequent P), S.IsSingleConclusion →
        IntModalFormula.IsSignedFree c p (fa c S) ∧
        (∀ d : Polarity, (fa c S).signedVars d ⊆ S.signedVars d) ∧
        G4iMProves ⟨fa c S ::ₘ S.ant, S.succ⟩ ∧
        (∀ C : Multiset (IntModalFormula P),
          p ∉ IntModalFormula.multisetSignedVars c C →
          G4iMProves ⟨S.ant + C, S.succ⟩ →
          G4iMProves ⟨ex c.dual S.ant ::ₘ C, {fa c S}⟩))

lemma g4iMHasULIP_def (P : Type u) :
    G4iMHasULIP P =
      (∀ p : P,
        ∃ (ex : Polarity → Multiset (IntModalFormula P) → IntModalFormula P)
          (fa : Polarity → ModalSequent P → IntModalFormula P),
          (∀ (c : Polarity) (Γ : Multiset (IntModalFormula P)),
            IntModalFormula.IsSignedFree c p (ex c Γ) ∧
            (∀ d : Polarity, (ex c Γ).signedVars d ⊆ IntModalFormula.multisetSignedVars d Γ) ∧
            G4iMProves ⟨Γ, {ex c Γ}⟩ ∧
            (∀ C D : Multiset (IntModalFormula P), D.card ≤ 1 →
              p ∉ (⟨C, D⟩ : ModalSequent P).signedVars c →
              G4iMProves ⟨Γ + C, D⟩ → G4iMProves ⟨ex c Γ ::ₘ C, D⟩)) ∧
          (∀ (c : Polarity) (S : ModalSequent P), S.IsSingleConclusion →
            IntModalFormula.IsSignedFree c p (fa c S) ∧
            (∀ d : Polarity, (fa c S).signedVars d ⊆ S.signedVars d) ∧
            G4iMProves ⟨fa c S ::ₘ S.ant, S.succ⟩ ∧
            (∀ C : Multiset (IntModalFormula P),
              p ∉ IntModalFormula.multisetSignedVars c C →
              G4iMProves ⟨S.ant + C, S.succ⟩ →
              G4iMProves ⟨ex c.dual S.ant ::ₘ C, {fa c S}⟩))) := by
  rfl

/-- Theorem `ThmULIPG4iM`: $\mathbf{G4iM}$ enjoys the uniform Lyndon interpolation property. -/
theorem g4iM_hasULIP (P : Type u) : G4iMHasULIP P := fun p ↦ by
  refine ⟨fun c Γ ↦ existsInterp c p Γ, fun c S ↦ forallInterp c p S,
    fun c Γ ↦ ⟨existsInterp_isSignedFree c p Γ, fun d ↦ existsInterp_signedVars_subset c d p Γ,
      existsInterp_exists1 c p Γ, fun C D hD hfree hprov ↦
        existsInterp_exists2 c p Γ C D hD hfree hprov⟩,
    fun c S hS ↦ ⟨forallInterp_isSignedFree c p S, fun d ↦ forallInterp_signedVars_subset c d p S,
      forallInterp_forall1 c p S hS, fun C hfree hprov ↦
        forallInterp_forall2 c p S hS C hfree hprov⟩⟩

/-! ### 3. Corollary `corULIP`: ULIP, UIP, LIP, and CIP for $\mathsf{iM}$ (`aiml22.tex:609-617`) -/

/-- Corollary `corULIP` (part 1): intuitionistic monotone modal logic $\mathsf{iM}$ has the
uniform Lyndon interpolation property (`HasULIP`). -/
theorem imLogic_hasULIP (P : Type u) : IntModalFormula.HasULIP (imLogic P) := by
  rw [IntModalFormula.hasULIP_iff]
  intro φ p c
  refine ⟨existsInterp c p {φ}, forallInterp c p ⟨0, {φ}⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact IntModalFormula.isSignedFree_iff.mp (existsInterp_isSignedFree c p {φ})
  · intro d
    simpa only [IntModalFormula.multisetSignedVars_singleton] using
      existsInterp_signedVars_subset c d p {φ}
  · rw [imLogic_iff_g4iMProves]
    exact G4iMProves.impR_intro (existsInterp_exists1 c p {φ})
  · intro ψ hfree hφψ
    rw [imLogic_iff_g4iMProves] at hφψ ⊢
    have hprov : G4iMProves ⟨{φ} + 0, {ψ}⟩ := by
      simpa only [add_zero, Multiset.cons_zero] using hφψ.impR_inv
    have hCD : p ∉ (⟨0, {ψ}⟩ : ModalSequent P).signedVars c := by
      simpa only [ModalSequent.signedVars_def, IntModalFormula.multisetSignedVars_zero,
        IntModalFormula.multisetSignedVars_singleton, Set.empty_union] using hfree
    exact G4iMProves.impR_intro (existsInterp_exists2 c p {φ} 0 {ψ} (by simp) hCD hprov)
  · exact IntModalFormula.isSignedFree_iff.mp (forallInterp_isSignedFree c p ⟨0, {φ}⟩)
  · intro d
    simpa only [ModalSequent.signedVars_def, IntModalFormula.multisetSignedVars_zero,
      IntModalFormula.multisetSignedVars_singleton, Set.empty_union] using
      forallInterp_signedVars_subset c d p ⟨0, {φ}⟩
  · rw [imLogic_iff_g4iMProves]
    exact G4iMProves.impR_intro (by
      simpa using forallInterp_forall1 c p ⟨0, {φ}⟩ (by simp))
  · intro ψ hfree hψφ
    rw [imLogic_iff_g4iMProves] at hψφ ⊢
    have hprov : G4iMProves ⟨(0 : Multiset (IntModalFormula P)) + {ψ}, {φ}⟩ := by
      simpa only [zero_add, Multiset.cons_zero] using hψφ.impR_inv
    have hC : p ∉ IntModalFormula.multisetSignedVars c {ψ} := by
      simpa only [IntModalFormula.multisetSignedVars_singleton] using hfree
    have hfa := forallInterp_forall2 c p ⟨0, {φ}⟩ (by simp) {ψ} hC hprov
    rw [existsInterp_zero] at hfa
    exact G4iMProves.impR_intro (G4iMProves.cut_topL (by simpa [Multiset.cons_swap] using hfa))

/-- Corollary `corULIP` (part 2): $\mathsf{iM}$ has the uniform interpolation property
(`HasUIP`). -/
theorem imLogic_hasUIP (P : Type u) : IntModalFormula.HasUIP (imLogic P) :=
  (@imLogic_isLogic P).hasUIP_of_hasULIP (imLogic_hasULIP P)

/-- Corollary `corULIP` (part 3): $\mathsf{iM}$ has the Lyndon interpolation property
(`HasLIP`). -/
theorem imLogic_hasLIP (P : Type u) : IntModalFormula.HasLIP (imLogic P) :=
  (@imLogic_isLogic P).hasLIP_of_hasULIP (imLogic_hasULIP P)

/-- Corollary `corULIP` (part 4): $\mathsf{iM}$ has the Craig interpolation property (`HasCIP`). -/
theorem imLogic_hasCIP (P : Type u) : IntModalFormula.HasCIP (imLogic P) :=
  (imLogic_hasLIP P).hasCIP

/-! ### 4. Consistency and Non-Degenerate Modal Non-Vacuity Checks -/

/-- Consistency of $\mathsf{iM}$: $\bot \notin \mathsf{iM}$. -/
theorem bot_not_mem_imLogic : (IntModalFormula.bot : IntModalFormula P) ∉ imLogic P := by
  rw [imLogic_iff_g4iMProves, g4iMProves_iff]
  rintro ⟨d⟩
  have hcases : ∀ {S : ModalSequent P}, G4iMDeriv S →
      S.ant = 0 → S.succ = 0 ∨ S.succ = {.bot} → False := by
    intro S d hA hSc
    induction d with
    | ax _ _ | botL _ _ _ | andL _ | orL _ _ | impAtomL _ _ | impAndL _ | impOrL _
    | impImpL _ _ | weakL _ _ | modal _ | impModalL _ _ =>
      simp at hA
    | andR _ _ | orR₀ _ _ _ | orR₁ _ _ _ | impR _ =>
      rcases hSc with h0 | h1
      · simp at h0
      · cases Multiset.singleton_inj.mp h1
    | weakR _ _ ih => exact ih hA (Or.inl rfl)
  exact hcases d rfl (Or.inr rfl)

/-- Every non-single-conclusion sequent is unprovable in $\mathbf{G4iM}$, illustrating why
`S.IsSingleConclusion` is necessary in `G4iMHasULIP`. -/
theorem not_g4iMProves_double_var_bool :
    ¬ G4iMProves (⟨0, {.var false, .var true}⟩ : ModalSequent Bool) := fun h ↦ by
  have hSc := h.isSingleConclusion
  rw [ModalSequent.isSingleConclusion_iff] at hSc
  simp at hSc

/-- Non-trivial modal theoremhood in $\mathsf{iM}$: $\Box(p \land q) \to \Box p \in \mathsf{iM}$.
-/
theorem imLogic_box_and_mem (p q : P) :
    ((IntModalFormula.box ((IntModalFormula.var p).and (.var q))).imp
        (IntModalFormula.box (.var p))) ∈ imLogic P := by
  rw [imLogic_iff_g4iMProves]
  refine G4iMProves.impR_intro (G4iMProves.modal_intro ?_)
  exact G4iMProves.andL_left (G4iMProves.id_formula (.var p) 0)

/-- Non-vacuity witness on `P := Bool`: explicit $\exists^+_{\mathrm{true}}$ and
$\forall^+_{\mathrm{true}}$ interpolants of $\Box\,\mathrm{true} \land \mathrm{false}$, together
with a concrete Lyndon interpolant for $\Box(\mathrm{true} \land \mathrm{false}) \to
\Box\,\mathrm{false}$ in $\mathsf{iM}$. -/
theorem imLogic_ulip_witness_bool :
    let φ : IntModalFormula Bool := (IntModalFormula.box (.var true)).and (.var false)
    let θE := existsInterp .pos true {φ}
    let θA := forallInterp .pos true ⟨0, {φ}⟩
    true ∉ θE.signedVars .pos ∧
    true ∉ θA.signedVars .pos ∧
    φ.imp θE ∈ imLogic Bool ∧
    θA.imp φ ∈ imLogic Bool ∧
    (∃ θ : IntModalFormula Bool,
      (∀ c : Polarity,
        θ.signedVars c ⊆
          ((IntModalFormula.box ((IntModalFormula.var true).and (.var false))).signedVars c ∩
            (IntModalFormula.box (.var false)).signedVars c)) ∧
      ((IntModalFormula.box ((IntModalFormula.var true).and (.var false))).imp θ) ∈ imLogic Bool ∧
      (θ.imp (.box (.var false))) ∈ imLogic Bool) := by
  intro φ θE θA
  refine ⟨IntModalFormula.isSignedFree_iff.mp (existsInterp_isSignedFree .pos true {φ}),
    IntModalFormula.isSignedFree_iff.mp (forallInterp_isSignedFree .pos true ⟨0, {φ}⟩), ?_, ?_,
    ?_⟩
  · rw [imLogic_iff_g4iMProves]
    exact G4iMProves.impR_intro (existsInterp_exists1 .pos true {φ})
  · rw [imLogic_iff_g4iMProves]
    exact G4iMProves.impR_intro (by
      simpa using forallInterp_forall1 .pos true ⟨0, {φ}⟩ (by simp))
  · refine (IntModalFormula.hasLIP_iff.mp (imLogic_hasLIP Bool))
      (.box ((IntModalFormula.var true).and (.var false))) (.box (.var false)) ?_
    rw [imLogic_iff_g4iMProves]
    exact G4iMProves.impR_intro (G4iMProves.modal_intro
      (G4iMProves.andL_right (G4iMProves.id_formula (.var false) 0)))

/-- Witness showing that under $\top \coloneqq \bot \to \bot$, `top.weight = 3 ≠ 1` (contra
`aiml22.tex:142`), and that the `R→` premise `(⊥ ⇒ ⊥)` of `(⇒ ⊤)` strictly descends in `WeightLT`
only because `bot.weight < top.weight` (`1 < 3`, whereas `1 < 1` fails). -/
theorem top_weight_ne_one_and_impR_descent :
    (IntModalFormula.top : IntModalFormula P).weight = 3 ∧
      (IntModalFormula.top : IntModalFormula P).weight ≠ 1 ∧
      ¬ (IntModalFormula.bot : IntModalFormula P).weight < 1 ∧
      ModalSequent.WeightLT ⟨{.bot}, {.bot}⟩ (⟨0, {.top}⟩ : ModalSequent P) := by
  refine ⟨IntModalFormula.weight_top, by simp, by simp, ?_⟩
  rw [ModalSequent.weightLT_iff, ModalSequent.formMultiset_mk, ModalSequent.formMultiset_mk,
    zero_add]
  have h := IntModalFormula.isDershowitzMannaLT_cons₂_of_lt (0 : Multiset (IntModalFormula P))
    (ψ₁ := .bot) (ψ₂ := .bot) (φ := .top) (by simp) (by simp)
  simpa [Multiset.cons_zero, Multiset.singleton_add] using h

/-- Concrete witness for the `lemstrict` step (`aiml22.tex:460`): the irreducible sequent
`□true, □true → ⊥ ⇒ false` admits a `G3iMwDeriv` ending in `L→` on `φ → ψ = □true → ⊥` whose
left premise `d₁` is sensible and strict and also ends in `L→` with the *same* principal formula
`□true → ⊥ ∉ {□true} = Γ`. -/
theorem lemstrict_same_principal_witness :
    let φ : IntModalFormula Bool := .box (.var true)
    let ψ : IntModalFormula Bool := .bot
    let Γ : Multiset (IntModalFormula Bool) := {.box (.var true)}
    ∃ (d₁ : G3iMwDeriv ⟨φ.imp ψ ::ₘ Γ, {φ}⟩)
      (d : G3iMwDeriv ⟨φ.imp ψ ::ₘ Γ, {.var false}⟩),
      ModalSequent.IsIrreducible ⟨φ.imp ψ ::ₘ Γ, {.var false}⟩ ∧
      d₁.IsSensible ∧ d₁.IsStrict ∧ φ.imp ψ ∉ Γ ∧
      d = G3iMwDeriv.impL d₁ (G3iMwDeriv.botL Γ {.var false} (by simp)) := by
  intro φ ψ Γ
  have hsw : (φ ::ₘ ({φ.imp ψ} : Multiset (IntModalFormula Bool))) = φ.imp ψ ::ₘ Γ :=
    Multiset.cons_swap (.box (.var true)) (φ.imp ψ) 0
  let d₀ : G3iMwDeriv ⟨φ.imp ψ ::ₘ Γ, {φ}⟩ :=
    hsw ▸ G3iMwDeriv.modalSeq {φ.imp ψ} (G3iMwDeriv.ax true 0)
  have hd₀Ax : d₀.IsAxOrModal := by
    have htr : ∀ {Γ' : Multiset (IntModalFormula Bool)} (h : Γ' = φ.imp ψ ::ₘ Γ)
        (d' : G3iMwDeriv ⟨Γ', {φ}⟩), d'.IsAxOrModal → (h ▸ d').IsAxOrModal := by
      rintro Γ' rfl d' hd'; exact hd'
    exact htr hsw (G3iMwDeriv.modalSeq {φ.imp ψ} (G3iMwDeriv.ax true 0))
      (G3iMwDeriv.isAxOrModal_modalSeq {φ.imp ψ} (G3iMwDeriv.ax true 0))
  let d₁ : G3iMwDeriv ⟨φ.imp ψ ::ₘ Γ, {φ}⟩ :=
    G3iMwDeriv.impL d₀ (G3iMwDeriv.botL Γ {φ} (by simp))
  let d : G3iMwDeriv ⟨φ.imp ψ ::ₘ Γ, {.var false}⟩ :=
    G3iMwDeriv.impL d₁ (G3iMwDeriv.botL Γ {.var false} (by simp))
  refine ⟨d₁, d, ?_, ?_, ?_, ?_, rfl⟩
  · simp [ModalSequent.isIrreducible_iff, φ, ψ, Γ]
  · rw [G3iMwDeriv.isSensible_impL]
    intro p hp
    simp [φ] at hp
  · rw [G3iMwDeriv.isStrict_impL_box]
    exact hd₀Ax
  · simp [φ, ψ, Γ]

end UniformLyndon

end

end Papers.arxiv_2208_04607
