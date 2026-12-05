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

public import Papers.arxiv_2208_04607.AxiomULIP

/-!
# Inductive Step Proofs for the Existential Uniform Lyndon Interpolant

Well-founded inductive step proofs of conditions $(exists1)$ (`existsInterp_step_one`) and
$(exists2)$ (`existsInterp_step_two`) for $\exists^\circ p \Gamma$ in $\mathbf{G4iM}$ over
`P : Type u` (`aiml22.tex:696-843`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_04607.existsInterp_step_one`: inductive step proof of $(exists1)$,
  $\Gamma \Rightarrow \exists^\circ p \Gamma$.
- `Papers.arxiv_2208_04607.existsInterp_step_two`: inductive step proof of $(exists2)$,
  preserving $\exists^\circ p \Gamma, \bar{C} \Rightarrow \bar{D}$ from
  $\Gamma, \bar{C} \Rightarrow \bar{D}$ when $p \notin V^\circ(\bar{C} \Rightarrow \bar{D})$.
- `Papers.arxiv_2208_04607.existsInterp_step`: combined `ExistsInterpProp c p Γ` for `Γ = w`.
- `Papers.arxiv_2208_04607.existsInterp_step_le`: combined `ExistsInterpProp c p Γ` for
  `Γ ≤ w`.

## Source correspondence

- `aiml22.tex` (Section 4, lines 696–723):
  `existsInterp_step_one` (proof of $(exists1)$).
- `aiml22.tex` (Section 4, lines 725–843):
  `existsInterp_step_two` (proof of $(exists2)$).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2208_04607

public section

universe u

section ExistsInterpProof
variable {P : Type u}

/-! ### 1. Multiset, Signed-Variable, and Projection Helpers -/

private lemma cons_swap₂ (a b c : IntModalFormula P) (Γ : Multiset (IntModalFormula P)) :
    a ::ₘ b ::ₘ c ::ₘ Γ = b ::ₘ c ::ₘ a ::ₘ Γ := by
  rw [Multiset.cons_swap a b]
  congr 1
  exact Multiset.cons_swap a c Γ

private lemma signedVars_cons_ant_left {χ : IntModalFormula P}
    {C D : Multiset (IntModalFormula P)} {c : Polarity} {p : P}
    (h : p ∉ (⟨χ ::ₘ C, D⟩ : ModalSequent P).signedVars c) :
    p ∉ χ.signedVars c.dual := by
  intro hp
  exact h (ModalSequent.mem_signedVars.mpr (Or.inl ⟨χ, Multiset.mem_cons_self _ _, hp⟩))

private lemma signedVars_cons_ant_right {χ : IntModalFormula P}
    {C D : Multiset (IntModalFormula P)} {c : Polarity} {p : P}
    (h : p ∉ (⟨χ ::ₘ C, D⟩ : ModalSequent P).signedVars c) :
    p ∉ (⟨C, D⟩ : ModalSequent P).signedVars c := by
  intro hp
  rw [ModalSequent.mem_signedVars] at hp
  rcases hp with ⟨φ, hφ, hp'⟩ | ⟨φ, hφ, hp'⟩
  · exact h (ModalSequent.mem_signedVars.mpr (Or.inl ⟨φ, Multiset.mem_cons_of_mem hφ, hp'⟩))
  · exact h (ModalSequent.mem_signedVars.mpr (Or.inr ⟨φ, hφ, hp'⟩))

private lemma signedVars_add_ant {χ : IntModalFormula P}
    {C D : Multiset (IntModalFormula P)} {c : Polarity} {p : P}
    (hχ : p ∉ χ.signedVars c.dual) (hCD : p ∉ (⟨C, D⟩ : ModalSequent P).signedVars c) :
    p ∉ (⟨χ ::ₘ C, D⟩ : ModalSequent P).signedVars c := by
  intro hp
  rw [ModalSequent.mem_signedVars] at hp
  rcases hp with ⟨φ, hφ, hp'⟩ | ⟨φ, hφ, hp'⟩
  · rcases Multiset.mem_cons.mp hφ with rfl | hφC
    · exact hχ hp'
    · exact hCD (ModalSequent.mem_signedVars.mpr (Or.inl ⟨φ, hφC, hp'⟩))
  · exact hCD (ModalSequent.mem_signedVars.mpr (Or.inr ⟨φ, hφ, hp'⟩))

private lemma signedVars_singleton_succ_mem {φ : IntModalFormula P}
    {C : Multiset (IntModalFormula P)} {c : Polarity} {p : P}
    (h : p ∉ (⟨C, {φ}⟩ : ModalSequent P).signedVars c) : p ∉ φ.signedVars c := by
  intro hp
  exact h (ModalSequent.mem_signedVars.mpr (Or.inr ⟨φ, Multiset.mem_singleton_self _, hp⟩))

private lemma signedVars_singleton_succ_empty {φ : IntModalFormula P}
    {C : Multiset (IntModalFormula P)} {c : Polarity} {p : P}
    (h : p ∉ (⟨C, {φ}⟩ : ModalSequent P).signedVars c) :
    p ∉ (⟨C, 0⟩ : ModalSequent P).signedVars c := by
  intro hp
  rw [ModalSequent.mem_signedVars] at hp
  rcases hp with ⟨χ, hχ, hp'⟩ | ⟨χ, hχ, _⟩
  · exact h (ModalSequent.mem_signedVars.mpr (Or.inl ⟨χ, hχ, hp'⟩))
  · simp at hχ

private lemma signedVars_replace_succ {φ ψ : IntModalFormula P}
    {C : Multiset (IntModalFormula P)} {c : Polarity} {p : P}
    (h : p ∉ (⟨C, {φ}⟩ : ModalSequent P).signedVars c) (hψ : p ∉ ψ.signedVars c) :
    p ∉ (⟨C, {ψ}⟩ : ModalSequent P).signedVars c := by
  intro hp
  rw [ModalSequent.mem_signedVars] at hp
  rcases hp with ⟨χ, hχ, hp'⟩ | ⟨χ, hχ, hp'⟩
  · exact h (ModalSequent.mem_signedVars.mpr (Or.inl ⟨χ, hχ, hp'⟩))
  · rw [Multiset.mem_singleton.mp hχ] at hp'
    exact hψ hp'

private lemma signedVars_ant_of_free {C D : Multiset (IntModalFormula P)}
    {c : Polarity} {p : P} (h : p ∉ (⟨C, D⟩ : ModalSequent P).signedVars c) :
    p ∉ IntModalFormula.multisetSignedVars c.dual C := by
  intro hp
  rw [IntModalFormula.mem_multisetSignedVars] at hp
  rcases hp with ⟨φ, hφ, hp'⟩
  exact h (ModalSequent.mem_signedVars.mpr (Or.inl ⟨φ, hφ, hp'⟩))

private lemma signedVars_zero_singleton {ψ : IntModalFormula P} {c : Polarity} {p : P}
    (h : p ∉ ψ.signedVars c) : p ∉ (⟨0, {ψ}⟩ : ModalSequent P).signedVars c := by
  intro hp
  rw [ModalSequent.mem_signedVars] at hp
  rcases hp with ⟨χ, hχ0, _⟩ | ⟨χ, hχψ, hp'⟩
  · simp at hχ0
  · rw [Multiset.mem_singleton.mp hχψ] at hp'
    exact h hp'

private lemma existsInterp_of_ruleApp {c : Polarity} {p : P}
    {Γ C D : Multiset (IntModalFormula P)} (hΓ : Γ ≠ 0) {r : G4wLeftApp P}
    (hr : r ∈ g4wLeftApps Γ) (hD : D.card ≤ 1)
    (hnon : ∀ T ∈ r.nonCtx,
      G4iMProves ⟨existsInterp c p T.ant ::ₘ C, {forallInterp c.dual p T}⟩)
    (hctx : ∀ Γ' ∈ r.ctx, G4iMProves ⟨existsInterp c p Γ' ::ₘ C, D⟩) :
    G4iMProves ⟨existsInterp c p Γ ::ₘ C, D⟩ := by
  rw [existsInterp_ne_zero_parts hΓ]
  refine G4iMProves.and4_left₁ ?_
  rw [existsRulePart_def]
  refine G4iMProves.conjListL_mem (List.mem_map_of_mem hr) ?_
  refine G4iMProves.impL_cut ?_ ?_
  · refine G4iMProves.conjListR fun φ hφ ↦ ?_
    rcases List.mem_map.mp hφ with ⟨T, hT, rfl⟩
    exact G4iMProves.impR_intro (hnon T hT)
  · refine G4iMProves.disjListL hD fun φ hφ ↦ ?_
    rcases List.mem_map.mp hφ with ⟨Γ', hΓ', rfl⟩
    exact hctx Γ' hΓ'

private lemma existsInterp_of_ax {c : Polarity} {p : P}
    {Γ C D : Multiset (IntModalFormula P)} (hΓ : Γ ≠ 0)
    (h : G4iMProves ⟨existsAx c p Γ ::ₘ C, D⟩) :
    G4iMProves ⟨existsInterp c p Γ ::ₘ C, D⟩ := by
  rw [existsInterp_ne_zero_parts hΓ]
  exact G4iMProves.and4_left₂ h

private lemma existsInterp_of_atImp {c : Polarity} {p : P}
    {Γ C D : Multiset (IntModalFormula P)} (hΓ : Γ ≠ 0) {q : P} {ψ : IntModalFormula P}
    (hmem : (q, ψ) ∈ impAtomPairs c.dual p Γ)
    (h : G4iMProves
      ⟨(IntModalFormula.var q).imp
        (existsInterp c p (replaceFormula Γ ((IntModalFormula.var q).imp ψ) ψ)) ::ₘ C, D⟩) :
    G4iMProves ⟨existsInterp c p Γ ::ₘ C, D⟩ := by
  rw [existsInterp_ne_zero_parts hΓ]
  refine G4iMProves.and4_left₃ ?_
  rw [existsAtPart_def]
  exact G4iMProves.conjListL_mem (List.mem_map_of_mem hmem) h

private lemma existsInterp_of_modalBox {c : Polarity} {p : P}
    {Γ C D : Multiset (IntModalFormula P)} (hΓ : Γ ≠ 0) {φ : IntModalFormula P}
    (hmem : IntModalFormula.box φ ∈ Γ)
    (h : G4iMProves ⟨IntModalFormula.box (existsInterp c p {φ}) ::ₘ C, D⟩) :
    G4iMProves ⟨existsInterp c p Γ ::ₘ C, D⟩ := by
  rw [existsInterp_ne_zero_parts hΓ]
  refine G4iMProves.and4_left₄ ?_
  rw [existsModPart_def]
  exact G4iMProves.and3_left₁
    (G4iMProves.conjListL_mem (List.mem_map_of_mem (mem_modalBoxList_iff.mpr hmem)) h)

private lemma existsInterp_of_boxImp {c : Polarity} {p : P}
    {Γ C D : Multiset (IntModalFormula P)} (hΓ : Γ ≠ 0) {ψ θ : IntModalFormula P}
    (hmem : (IntModalFormula.box ψ).imp θ ∈ Γ)
    (h : G4iMProves
      ⟨(IntModalFormula.box (forallInterp c.dual p (seqOfFormula ψ))).imp
        (existsInterp c p (replaceFormula Γ ((IntModalFormula.box ψ).imp θ) θ)) ::ₘ C, D⟩) :
    G4iMProves ⟨existsInterp c p Γ ::ₘ C, D⟩ := by
  rw [existsInterp_ne_zero_parts hΓ]
  refine G4iMProves.and4_left₄ ?_
  rw [existsModPart_def]
  exact G4iMProves.and3_left₂
    (G4iMProves.conjListL_mem (List.mem_map_of_mem (mem_boxImpList_iff.mpr hmem)) h)

private lemma existsInterp_of_impBoxTriple {c : Polarity} {p : P}
    {Γ C D : Multiset (IntModalFormula P)} (hΓ : Γ ≠ 0) {φ ψ θ : IntModalFormula P}
    (hmem : (φ, ψ, θ) ∈ impBoxTriples Γ)
    (h : G4iMProves
      ⟨existsInterp c p (replaceFormula Γ ((IntModalFormula.box ψ).imp θ) θ) ::ₘ C, D⟩) :
    G4iMProves ⟨existsInterp c p Γ ::ₘ C, D⟩ := by
  rw [existsInterp_ne_zero_parts hΓ]
  refine G4iMProves.and4_left₄ ?_
  rw [existsModPart_def]
  exact G4iMProves.and3_left₃ (G4iMProves.conjListL_mem (List.mem_map_of_mem hmem) h)

/-! ### 2. Inductive Step Proof of $(exists1)$ (`existsInterp_step_one`) -/

/-- Inductive step proof of $(exists1)$ (`aiml22.tex:696-723`):
$\Gamma \Rightarrow \exists^\circ p \Gamma$ holds in $\mathbf{G4iM}$ for `Γ = w` given the
well-founded induction hypotheses on strictly smaller multisets and sequents. -/
theorem existsInterp_step_one {p : P} (w : Multiset (IntModalFormula P))
    (ihEx : ∀ c' Γ', Multiset.IsDershowitzMannaLT Γ' w → ExistsInterpProp c' p Γ')
    (ihFa : ∀ c' T, Multiset.IsDershowitzMannaLT T.formMultiset w →
      T.IsSingleConclusion → ForallInterpProp c' p T) :
    ∀ (c : Polarity) (Γ : Multiset (IntModalFormula P)),
      Γ = w → G4iMProves ⟨Γ, {existsInterp c p Γ}⟩ := by
  rintro c Γ rfl
  by_cases h0 : Γ = 0
  · subst h0
    rw [existsInterp_zero]
    exact G4iMProves.topR 0
  · rw [existsInterp_ne_zero_parts h0]
    refine G4iMProves.and4_right ?_ (existsAx_exists1 c p Γ) ?_ ?_
    · rw [existsRulePart_def]
      refine G4iMProves.conjListR fun φ hφ ↦ ?_
      rcases List.mem_map.mp hφ with ⟨r, hr, rfl⟩
      refine G4iMProves.impR_intro ?_
      set A : IntModalFormula P := IntModalFormula.conjList
        (r.nonCtx.map fun T ↦ (existsInterp c p T.ant).imp (forallInterp c.dual p T))
      set B : IntModalFormula P :=
        IntModalFormula.disjList (r.ctx.map fun Γ' ↦ existsInterp c p Γ')
      rw [← Multiset.singleton_add A, add_comm {A} Γ]
      refine G4wLeftApp.free_context hr {A} {B} (fun T hT ↦ ?_) (fun Γ' hΓ' ↦ ?_)
      · rw [add_comm T.ant {A}, Multiset.singleton_add]
        refine G4iMProves.conjListL_mem (List.mem_map_of_mem hT) ?_
        have hExT := ((existsInterpProp_def c p T.ant).mp
          (ihEx c T.ant (G4wLeftApp.weightLT_nonCtx_ant hr T hT))).1
        have hFaT := ((forallInterpProp_def c.dual p T).mp
          (ihFa c.dual T (G4wLeftApp.weightLT_nonCtx hr T hT)
            (G4wLeftApp.nonCtx_isSingleConclusion hr T hT))).1
        exact G4iMProves.impL_cut hExT hFaT
      · rw [add_comm Γ' {A}, Multiset.singleton_add]
        have hEx' := ((existsInterpProp_def c p Γ').mp
          (ihEx c Γ' (G4wLeftApp.weightLT_ctx hr Γ' hΓ'))).1
        exact (G4iMProves.disjListR_mem (List.mem_map_of_mem hΓ') hEx').weakL A
    · rw [existsAtPart_def]
      refine G4iMProves.conjListR fun φ hφ ↦ ?_
      rcases List.mem_map.mp hφ with ⟨⟨q, ψ⟩, hmem, rfl⟩
      refine G4iMProves.impR_intro ?_
      have himp : (IntModalFormula.var q).imp ψ ∈ Γ := impAtomPairs_mem_imp hmem
      let Γrep := replaceFormula Γ ((IntModalFormula.var q).imp ψ) ψ
      have hlt : Multiset.IsDershowitzMannaLT Γrep Γ :=
        weightLT_replaceFormula himp (by simp; omega)
      have hEx' := ((existsInterpProp_def c p Γrep).mp (ihEx c Γrep hlt)).1
      obtain ⟨Γ₀, hΓ₀⟩ := Multiset.exists_cons_of_mem himp
      have hrep : Γrep = ψ ::ₘ Γ₀ := by
        dsimp only [Γrep]
        rw [hΓ₀, replaceFormula_cons_self]
      have hEx₀ : G4iMProves ⟨ψ ::ₘ Γ₀, {existsInterp c p Γrep}⟩ := by
        rwa [← hrep]
      have hw : G4iMProves ⟨.var q ::ₘ ψ ::ₘ Γ₀, {existsInterp c p Γrep}⟩ :=
        hEx₀.weakL (.var q)
      have himpL := G4iMProves.impAtomL_intro hw
      rwa [← hΓ₀] at himpL
    · rw [existsModPart_def]
      refine G4iMProves.and3_right ?_ ?_ ?_
      · refine G4iMProves.conjListR fun φ hφ ↦ ?_
        rcases List.mem_map.mp hφ with ⟨φ₀, hφ₀, rfl⟩
        have hmem : IntModalFormula.box φ₀ ∈ Γ := mem_modalBoxList_iff.mp hφ₀
        have hEx' := ((existsInterpProp_def c p {φ₀}).mp
          (ihEx c {φ₀} (weightLT_singleton_box hmem))).1
        have hbox : G4iMProves ⟨{.box φ₀}, {.box (existsInterp c p {φ₀})}⟩ :=
          G4iMProves.modal_intro hEx'
        obtain ⟨Γ₀, rfl⟩ := Multiset.exists_cons_of_mem hmem
        have hw := hbox.weakL_add Γ₀
        rwa [add_comm Γ₀ {.box φ₀}, Multiset.singleton_add] at hw
      · refine G4iMProves.conjListR fun φ hφ ↦ ?_
        rcases List.mem_map.mp hφ with ⟨⟨ψ, θ⟩, hmem, rfl⟩
        dsimp only
        refine G4iMProves.impR_intro ?_
        have himp : (IntModalFormula.box ψ).imp θ ∈ Γ := mem_boxImpList_iff.mp hmem
        have hψ := IntModalFormula.weight_pos ψ
        let Γrep := replaceFormula Γ ((IntModalFormula.box ψ).imp θ) θ
        have hlt : Multiset.IsDershowitzMannaLT Γrep Γ :=
          weightLT_replaceFormula himp (by simp; omega)
        have hEx' := ((existsInterpProp_def c p Γrep).mp (ihEx c Γrep hlt)).1
        have hFa' := ((forallInterpProp_def c.dual p (seqOfFormula ψ)).mp
          (ihFa c.dual (seqOfFormula ψ) (seqOfFormula_weightLT_ant himp)
            (seqOfFormula_isSingleConclusion ψ))).1
        rw [seqOfFormula_ant, seqOfFormula_succ] at hFa'
        obtain ⟨Γ₀, hΓ₀⟩ := Multiset.exists_cons_of_mem himp
        have hrep : Γrep = θ ::ₘ Γ₀ := by
          dsimp only [Γrep]
          rw [hΓ₀, replaceFormula_cons_self]
        have hEx₀ : G4iMProves ⟨θ ::ₘ Γ₀, {existsInterp c p Γrep}⟩ := by
          rwa [← hrep]
        have h2 : G4iMProves
            ⟨.box (forallInterp c.dual p (seqOfFormula ψ)) ::ₘ θ ::ₘ Γ₀,
              {existsInterp c p Γrep}⟩ :=
          hEx₀.weakL (.box (forallInterp c.dual p (seqOfFormula ψ)))
        have himpL := G4iMProves.impModalL_intro hFa' h2
        rwa [← hΓ₀] at himpL
      · refine G4iMProves.conjListR fun φ hφ ↦ ?_
        rcases List.mem_map.mp hφ with ⟨⟨φ₀, ψ, θ⟩, hmem, rfl⟩
        dsimp only
        obtain ⟨hφmem, himpmem, hprov⟩ := mem_impBoxTriples_iff.mp hmem
        have hψ := IntModalFormula.weight_pos ψ
        let Γrep := replaceFormula Γ ((IntModalFormula.box ψ).imp θ) θ
        have hlt : Multiset.IsDershowitzMannaLT Γrep Γ :=
          weightLT_replaceFormula himpmem (by simp; omega)
        have hEx' := ((existsInterpProp_def c p Γrep).mp (ihEx c Γrep hlt)).1
        obtain ⟨Γ₀, hΓ₀⟩ := Multiset.exists_cons_of_mem himpmem
        have hφΓ₀ : IntModalFormula.box φ₀ ∈ Γ₀ := by
          have hne : IntModalFormula.box φ₀ ≠ (IntModalFormula.box ψ).imp θ := nofun
          rw [hΓ₀] at hφmem
          exact (Multiset.mem_cons.mp hφmem).resolve_left hne
        obtain ⟨Γ₁, rfl⟩ := Multiset.exists_cons_of_mem hφΓ₀
        have hrep : Γrep = .box φ₀ ::ₘ θ ::ₘ Γ₁ := by
          dsimp only [Γrep]
          rw [hΓ₀, replaceFormula_cons_self, Multiset.cons_swap]
        have hEx₀ : G4iMProves ⟨.box φ₀ ::ₘ θ ::ₘ Γ₁, {existsInterp c p Γrep}⟩ := by
          rwa [← hrep]
        have himpL := G4iMProves.impModalL_intro hprov hEx₀
        rwa [Multiset.cons_swap, ← hΓ₀] at himpL

/-! ### 3. Inductive Step Proof of $(exists2)$ (`existsInterp_step_two`) -/

/-- Inductive step proof of $(exists2)$ (`aiml22.tex:725-843`):
for `Γ = w`, if `D.card ≤ 1`, $p \notin V^\circ(\bar{C} \Rightarrow \bar{D})$, and
$\Gamma, \bar{C} \Rightarrow \bar{D}$ is $\mathbf{G4iM}$-derivable, then so is
$\exists^\circ p \Gamma, \bar{C} \Rightarrow \bar{D}$. -/
theorem existsInterp_step_two {p : P} (w : Multiset (IntModalFormula P))
    (ihEx : ∀ c' Γ', Multiset.IsDershowitzMannaLT Γ' w → ExistsInterpProp c' p Γ')
    (ihFa : ∀ c' T, Multiset.IsDershowitzMannaLT T.formMultiset w →
      T.IsSingleConclusion → ForallInterpProp c' p T) :
    ∀ (c : Polarity) (Γ : Multiset (IntModalFormula P)), Γ = w →
      ∀ C D : Multiset (IntModalFormula P), D.card ≤ 1 →
      p ∉ (⟨C, D⟩ : ModalSequent P).signedVars c →
      G4iMProves ⟨Γ + C, D⟩ → G4iMProves ⟨existsInterp c p Γ ::ₘ C, D⟩ := by
  rintro c Γ rfl C D hD hfree hprov
  by_cases h0 : Γ = 0
  · subst h0
    rw [existsInterp_zero]
    rw [zero_add] at hprov
    exact hprov.weakL .top
  · obtain ⟨d⟩ := g4iMProves_iff.mp hprov
    have hmain : ∀ {S : ModalSequent P}, G4iMDeriv S →
        ∀ C D : Multiset (IntModalFormula P), S = ⟨Γ + C, D⟩ →
          D.card ≤ 1 → p ∉ (⟨C, D⟩ : ModalSequent P).signedVars c →
          G4iMProves ⟨existsInterp c p Γ ::ₘ C, D⟩ := by
      intro S d
      induction d with
      | ax q Γ₀ =>
        intro C D hEq _ hfree
        refine existsInterp_of_ax h0 (existsAx_exists2 c p Γ C D hfree ?_)
        rw [← hEq]
        exact ModalSequent.isG4iMAxiom_ax q Γ₀
      | botL Γ₀ Δ hΔ =>
        intro C D hEq _ hfree
        refine existsInterp_of_ax h0 (existsAx_exists2 c p Γ C D hfree ?_)
        rw [← hEq]
        exact ModalSequent.isG4iMAxiom_botL Γ₀ Δ hΔ
      | @andL Γ₀ Δ φ ψ d₀ ih =>
        intro C D hEq hD hfree
        have hAnt : Γ + C = φ.and ψ ::ₘ Γ₀ := (congrArg ModalSequent.ant hEq).symm
        have hSucc : Δ = D := congrArg ModalSequent.succ hEq
        subst hSucc
        have hmem : φ.and ψ ∈ Γ + C := hAnt ▸ Multiset.mem_cons_self _ _
        rcases Multiset.mem_add.mp hmem with hΓmem | hCmem
        · obtain ⟨Γ', hΓ'⟩ := Multiset.exists_cons_of_mem hΓmem
          have hΓ₀ : Γ₀ = Γ' + C := by
            rw [hΓ', Multiset.cons_add] at hAnt
            exact ((Multiset.cons_inj_right (φ.and ψ)).mp hAnt).symm
          have hr : (⟨[], [φ ::ₘ ψ ::ₘ Γ']⟩ : G4wLeftApp P) ∈ g4wLeftApps Γ := by
            rw [hΓ']
            exact mem_g4wLeftApps_andL φ ψ Γ'
          refine existsInterp_of_ruleApp h0 hr hD (by simp) fun Γ₁ hΓ₁ ↦ ?_
          rw [List.mem_singleton.mp hΓ₁]
          have hlt := G4wLeftApp.weightLT_ctx hr (φ ::ₘ ψ ::ₘ Γ') (by simp)
          have hd₀ : G4iMProves ⟨(φ ::ₘ ψ ::ₘ Γ') + C, Δ⟩ := by
            rw [Multiset.cons_add, Multiset.cons_add, ← hΓ₀]
            exact g4iMProves_iff.mpr ⟨d₀⟩
          exact ((existsInterpProp_def c p _).mp (ihEx c _ hlt)).2 C Δ hD hfree hd₀
        · obtain ⟨C', rfl⟩ := Multiset.exists_cons_of_mem hCmem
          have hΓ₀ : Γ₀ = Γ + C' := by
            rw [Multiset.add_cons] at hAnt
            exact ((Multiset.cons_inj_right (φ.and ψ)).mp hAnt).symm
          have hfreeχ := signedVars_cons_ant_left hfree
          have hfreeCD := signedVars_cons_ant_right hfree
          rw [IntModalFormula.signedVars_and, Set.mem_union, not_or] at hfreeχ
          have hfree' := signedVars_add_ant hfreeχ.1 (signedVars_add_ant hfreeχ.2 hfreeCD)
          have hEq' : (⟨φ ::ₘ ψ ::ₘ Γ₀, Δ⟩ : ModalSequent P) = ⟨Γ + (φ ::ₘ ψ ::ₘ C'), Δ⟩ := by
            rw [hΓ₀, Multiset.add_cons, Multiset.add_cons]
          have hih := ih (φ ::ₘ ψ ::ₘ C') Δ hEq' hD hfree'
          obtain ⟨d'⟩ := g4iMProves_iff.mp hih
          rw [cons_swap₂ (existsInterp c p Γ) φ ψ C'] at d'
          rw [Multiset.cons_swap]
          exact g4iMProves_iff.mpr ⟨.andL d'⟩
      | @orL Γ₀ Δ φ ψ d₁ d₂ ih₁ ih₂ =>
        intro C D hEq hD hfree
        have hAnt : Γ + C = φ.or ψ ::ₘ Γ₀ := (congrArg ModalSequent.ant hEq).symm
        have hSucc : Δ = D := congrArg ModalSequent.succ hEq
        subst hSucc
        have hmem : φ.or ψ ∈ Γ + C := hAnt ▸ Multiset.mem_cons_self _ _
        rcases Multiset.mem_add.mp hmem with hΓmem | hCmem
        · obtain ⟨Γ', hΓ'⟩ := Multiset.exists_cons_of_mem hΓmem
          have hΓ₀ : Γ₀ = Γ' + C := by
            rw [hΓ', Multiset.cons_add] at hAnt
            exact ((Multiset.cons_inj_right (φ.or ψ)).mp hAnt).symm
          have hr : (⟨[], [φ ::ₘ Γ', ψ ::ₘ Γ']⟩ : G4wLeftApp P) ∈ g4wLeftApps Γ := by
            rw [hΓ']
            exact mem_g4wLeftApps_orL φ ψ Γ'
          refine existsInterp_of_ruleApp h0 hr hD (by simp) fun Γ₁ hΓ₁ ↦ ?_
          rcases List.mem_cons.mp hΓ₁ with rfl | hΓ₁'
          · have hlt := G4wLeftApp.weightLT_ctx hr (φ ::ₘ Γ') (by simp)
            have hd₁ : G4iMProves ⟨(φ ::ₘ Γ') + C, Δ⟩ := by
              rw [Multiset.cons_add, ← hΓ₀]
              exact g4iMProves_iff.mpr ⟨d₁⟩
            exact ((existsInterpProp_def c p _).mp (ihEx c _ hlt)).2 C Δ hD hfree hd₁
          · rw [List.mem_singleton.mp hΓ₁']
            have hlt := G4wLeftApp.weightLT_ctx hr (ψ ::ₘ Γ') (by simp)
            have hd₂ : G4iMProves ⟨(ψ ::ₘ Γ') + C, Δ⟩ := by
              rw [Multiset.cons_add, ← hΓ₀]
              exact g4iMProves_iff.mpr ⟨d₂⟩
            exact ((existsInterpProp_def c p _).mp (ihEx c _ hlt)).2 C Δ hD hfree hd₂
        · obtain ⟨C', rfl⟩ := Multiset.exists_cons_of_mem hCmem
          have hΓ₀ : Γ₀ = Γ + C' := by
            rw [Multiset.add_cons] at hAnt
            exact ((Multiset.cons_inj_right (φ.or ψ)).mp hAnt).symm
          have hfreeχ := signedVars_cons_ant_left hfree
          have hfreeCD := signedVars_cons_ant_right hfree
          rw [IntModalFormula.signedVars_or, Set.mem_union, not_or] at hfreeχ
          have hih₁ := ih₁ (φ ::ₘ C') Δ (by rw [hΓ₀, Multiset.add_cons]) hD
            (signedVars_add_ant hfreeχ.1 hfreeCD)
          have hih₂ := ih₂ (ψ ::ₘ C') Δ (by rw [hΓ₀, Multiset.add_cons]) hD
            (signedVars_add_ant hfreeχ.2 hfreeCD)
          rw [Multiset.cons_swap]
          exact G4iMProves.orL_elim (Multiset.cons_swap (existsInterp c p Γ) φ C' ▸ hih₁)
            (Multiset.cons_swap (existsInterp c p Γ) ψ C' ▸ hih₂)
      | @impAndL Γ₀ Δ φ₁ φ₂ ψ d₀ ih =>
        intro C D hEq hD hfree
        have hAnt : Γ + C = (φ₁.and φ₂).imp ψ ::ₘ Γ₀ := (congrArg ModalSequent.ant hEq).symm
        have hSucc : Δ = D := congrArg ModalSequent.succ hEq
        subst hSucc
        have hmem : (φ₁.and φ₂).imp ψ ∈ Γ + C := hAnt ▸ Multiset.mem_cons_self _ _
        rcases Multiset.mem_add.mp hmem with hΓmem | hCmem
        · obtain ⟨Γ', hΓ'⟩ := Multiset.exists_cons_of_mem hΓmem
          have hΓ₀ : Γ₀ = Γ' + C := by
            rw [hΓ', Multiset.cons_add] at hAnt
            exact ((Multiset.cons_inj_right ((φ₁.and φ₂).imp ψ)).mp hAnt).symm
          have hr : (⟨[], [φ₁.imp (φ₂.imp ψ) ::ₘ Γ']⟩ : G4wLeftApp P) ∈ g4wLeftApps Γ := by
            rw [hΓ']
            exact mem_g4wLeftApps_impAndL φ₁ φ₂ ψ Γ'
          refine existsInterp_of_ruleApp h0 hr hD (by simp) fun Γ₁ hΓ₁ ↦ ?_
          rw [List.mem_singleton.mp hΓ₁]
          have hlt := G4wLeftApp.weightLT_ctx hr (φ₁.imp (φ₂.imp ψ) ::ₘ Γ') (by simp)
          have hd₀ : G4iMProves ⟨(φ₁.imp (φ₂.imp ψ) ::ₘ Γ') + C, Δ⟩ := by
            rw [Multiset.cons_add, ← hΓ₀]
            exact g4iMProves_iff.mpr ⟨d₀⟩
          exact ((existsInterpProp_def c p _).mp (ihEx c _ hlt)).2 C Δ hD hfree hd₀
        · obtain ⟨C', rfl⟩ := Multiset.exists_cons_of_mem hCmem
          have hΓ₀ : Γ₀ = Γ + C' := by
            rw [Multiset.add_cons] at hAnt
            exact ((Multiset.cons_inj_right ((φ₁.and φ₂).imp ψ)).mp hAnt).symm
          have hfreeχ := signedVars_cons_ant_left hfree
          have hfreeCD := signedVars_cons_ant_right hfree
          have hfreeNew : p ∉ (φ₁.imp (φ₂.imp ψ)).signedVars c.dual := by
            simpa [IntModalFormula.signedVars_imp, IntModalFormula.signedVars_and,
              or_assoc] using hfreeχ
          have hih := ih (φ₁.imp (φ₂.imp ψ) ::ₘ C') Δ (by rw [hΓ₀, Multiset.add_cons]) hD
            (signedVars_add_ant hfreeNew hfreeCD)
          obtain ⟨d'⟩ := g4iMProves_iff.mp hih
          rw [Multiset.cons_swap] at d'
          rw [Multiset.cons_swap]
          exact g4iMProves_iff.mpr ⟨.impAndL d'⟩
      | @impOrL Γ₀ Δ φ₁ φ₂ ψ d₀ ih =>
        intro C D hEq hD hfree
        have hAnt : Γ + C = (φ₁.or φ₂).imp ψ ::ₘ Γ₀ := (congrArg ModalSequent.ant hEq).symm
        have hSucc : Δ = D := congrArg ModalSequent.succ hEq
        subst hSucc
        have hmem : (φ₁.or φ₂).imp ψ ∈ Γ + C := hAnt ▸ Multiset.mem_cons_self _ _
        rcases Multiset.mem_add.mp hmem with hΓmem | hCmem
        · obtain ⟨Γ', hΓ'⟩ := Multiset.exists_cons_of_mem hΓmem
          have hΓ₀ : Γ₀ = Γ' + C := by
            rw [hΓ', Multiset.cons_add] at hAnt
            exact ((Multiset.cons_inj_right ((φ₁.or φ₂).imp ψ)).mp hAnt).symm
          have hr : (⟨[], [φ₁.imp ψ ::ₘ φ₂.imp ψ ::ₘ Γ']⟩ : G4wLeftApp P) ∈ g4wLeftApps Γ := by
            rw [hΓ']
            exact mem_g4wLeftApps_impOrL φ₁ φ₂ ψ Γ'
          refine existsInterp_of_ruleApp h0 hr hD (by simp) fun Γ₁ hΓ₁ ↦ ?_
          rw [List.mem_singleton.mp hΓ₁]
          have hlt := G4wLeftApp.weightLT_ctx hr (φ₁.imp ψ ::ₘ φ₂.imp ψ ::ₘ Γ') (by simp)
          have hd₀ : G4iMProves ⟨(φ₁.imp ψ ::ₘ φ₂.imp ψ ::ₘ Γ') + C, Δ⟩ := by
            rw [Multiset.cons_add, Multiset.cons_add, ← hΓ₀]
            exact g4iMProves_iff.mpr ⟨d₀⟩
          exact ((existsInterpProp_def c p _).mp (ihEx c _ hlt)).2 C Δ hD hfree hd₀
        · obtain ⟨C', rfl⟩ := Multiset.exists_cons_of_mem hCmem
          have hΓ₀ : Γ₀ = Γ + C' := by
            rw [Multiset.add_cons] at hAnt
            exact ((Multiset.cons_inj_right ((φ₁.or φ₂).imp ψ)).mp hAnt).symm
          have hfreeχ := signedVars_cons_ant_left hfree
          have hfreeCD := signedVars_cons_ant_right hfree
          simp only [IntModalFormula.signedVars_imp, IntModalFormula.signedVars_or,
            Polarity.dual_dual, Set.mem_union, not_or] at hfreeχ
          have hfree₁ : p ∉ (φ₁.imp ψ).signedVars c.dual := by
            simp [IntModalFormula.signedVars_imp, hfreeχ.1.1, hfreeχ.2]
          have hfree₂ : p ∉ (φ₂.imp ψ).signedVars c.dual := by
            simp [IntModalFormula.signedVars_imp, hfreeχ.1.2, hfreeχ.2]
          have hih := ih (φ₁.imp ψ ::ₘ φ₂.imp ψ ::ₘ C') Δ
            (by rw [hΓ₀, Multiset.add_cons, Multiset.add_cons]) hD
            (signedVars_add_ant hfree₁ (signedVars_add_ant hfree₂ hfreeCD))
          obtain ⟨d'⟩ := g4iMProves_iff.mp hih
          rw [cons_swap₂ (existsInterp c p Γ) (φ₁.imp ψ) (φ₂.imp ψ) C'] at d'
          rw [Multiset.cons_swap]
          exact g4iMProves_iff.mpr ⟨.impOrL d'⟩
      | @impImpL Γ₀ Δ φ₁ φ₂ ψ d₁ d₂ ih₁ ih₂ =>
        intro C D hEq hD hfree
        have hAnt : Γ + C = (φ₁.imp φ₂).imp ψ ::ₘ Γ₀ := (congrArg ModalSequent.ant hEq).symm
        have hSucc : Δ = D := congrArg ModalSequent.succ hEq
        subst hSucc
        have hmem : (φ₁.imp φ₂).imp ψ ∈ Γ + C := hAnt ▸ Multiset.mem_cons_self _ _
        rcases Multiset.mem_add.mp hmem with hΓmem | hCmem
        · obtain ⟨Γ', hΓ'⟩ := Multiset.exists_cons_of_mem hΓmem
          have hΓ₀ : Γ₀ = Γ' + C := by
            rw [hΓ', Multiset.cons_add] at hAnt
            exact ((Multiset.cons_inj_right ((φ₁.imp φ₂).imp ψ)).mp hAnt).symm
          have hr : (⟨[⟨φ₂.imp ψ ::ₘ Γ', {φ₁.imp φ₂}⟩], [ψ ::ₘ Γ']⟩ : G4wLeftApp P) ∈
              g4wLeftApps Γ := by
            rw [hΓ']
            exact mem_g4wLeftApps_impImpL φ₁ φ₂ ψ Γ'
          refine existsInterp_of_ruleApp h0 hr hD (fun T hT ↦ ?_) (fun Γ₁ hΓ₁ ↦ ?_)
          · rw [List.mem_singleton.mp hT]
            have hlt := G4wLeftApp.weightLT_nonCtx hr ⟨φ₂.imp ψ ::ₘ Γ', {φ₁.imp φ₂}⟩ (by simp)
            have hsc : (⟨φ₂.imp ψ ::ₘ Γ', {φ₁.imp φ₂}⟩ : ModalSequent P).IsSingleConclusion := by
              simp
            have hFa₂ := ((forallInterpProp_def c.dual p _).mp (ihFa c.dual _ hlt hsc)).2
            have hd₁ : G4iMProves ⟨(φ₂.imp ψ ::ₘ Γ') + C, {φ₁.imp φ₂}⟩ := by
              rw [Multiset.cons_add, ← hΓ₀]
              exact g4iMProves_iff.mpr ⟨d₁⟩
            have hres := hFa₂ C (signedVars_ant_of_free hfree) hd₁
            rwa [Polarity.dual_dual] at hres
          · rw [List.mem_singleton.mp hΓ₁]
            have hlt := G4wLeftApp.weightLT_ctx hr (ψ ::ₘ Γ') (by simp)
            have hd₂ : G4iMProves ⟨(ψ ::ₘ Γ') + C, Δ⟩ := by
              rw [Multiset.cons_add, ← hΓ₀]
              exact g4iMProves_iff.mpr ⟨d₂⟩
            exact ((existsInterpProp_def c p _).mp (ihEx c _ hlt)).2 C Δ hD hfree hd₂
        · obtain ⟨C', rfl⟩ := Multiset.exists_cons_of_mem hCmem
          have hΓ₀ : Γ₀ = Γ + C' := by
            rw [Multiset.add_cons] at hAnt
            exact ((Multiset.cons_inj_right ((φ₁.imp φ₂).imp ψ)).mp hAnt).symm
          have hfreeχ := signedVars_cons_ant_left hfree
          have hfreeCD := signedVars_cons_ant_right hfree
          simp only [IntModalFormula.signedVars_imp, Polarity.dual_dual, Set.mem_union,
            not_or] at hfreeχ
          have hfreeAnt₁ : p ∉ (φ₂.imp ψ).signedVars c.dual := by
            simp [IntModalFormula.signedVars_imp, hfreeχ.1.2, hfreeχ.2]
          have hfreeSucc₁ : p ∉ (φ₁.imp φ₂).signedVars c := by
            simp [IntModalFormula.signedVars_imp, hfreeχ.1.1, hfreeχ.1.2]
          have hfree₁ : p ∉ (⟨φ₂.imp ψ ::ₘ C', {φ₁.imp φ₂}⟩ : ModalSequent P).signedVars c := by
            intro hp
            rw [ModalSequent.mem_signedVars] at hp
            rcases hp with ⟨χ, hχ, hp'⟩ | ⟨χ, hχ, hp'⟩
            · rcases Multiset.mem_cons.mp hχ with rfl | hχC'
              · exact hfreeAnt₁ hp'
              · exact hfreeCD (ModalSequent.mem_signedVars.mpr (Or.inl ⟨χ, hχC', hp'⟩))
            · rw [Multiset.mem_singleton.mp hχ] at hp'
              exact hfreeSucc₁ hp'
          have hih₁ := ih₁ (φ₂.imp ψ ::ₘ C') {φ₁.imp φ₂} (by rw [hΓ₀, Multiset.add_cons])
            (by simp) hfree₁
          have hih₂ := ih₂ (ψ ::ₘ C') Δ (by rw [hΓ₀, Multiset.add_cons]) hD
            (signedVars_add_ant hfreeχ.2 hfreeCD)
          obtain ⟨d₁'⟩ := g4iMProves_iff.mp hih₁
          obtain ⟨d₂'⟩ := g4iMProves_iff.mp hih₂
          rw [Multiset.cons_swap] at d₁' d₂'
          rw [Multiset.cons_swap]
          exact g4iMProves_iff.mpr ⟨.impImpL d₁' d₂'⟩
      | @weakL Γ₀ Δ χ d₀ ih =>
        intro C D hEq hD hfree
        have hAnt : Γ + C = χ ::ₘ Γ₀ := (congrArg ModalSequent.ant hEq).symm
        have hSucc : Δ = D := congrArg ModalSequent.succ hEq
        subst hSucc
        have hmem : χ ∈ Γ + C := hAnt ▸ Multiset.mem_cons_self _ _
        rcases Multiset.mem_add.mp hmem with hΓmem | hCmem
        · obtain ⟨Γ', hΓ'⟩ := Multiset.exists_cons_of_mem hΓmem
          have hΓ₀ : Γ₀ = Γ' + C := by
            rw [hΓ', Multiset.cons_add] at hAnt
            exact ((Multiset.cons_inj_right χ).mp hAnt).symm
          have hr : (⟨[], [Γ']⟩ : G4wLeftApp P) ∈ g4wLeftApps Γ := by
            rw [hΓ']
            exact mem_g4wLeftApps_weakL χ Γ'
          refine existsInterp_of_ruleApp h0 hr hD (by simp) fun Γ₁ hΓ₁ ↦ ?_
          rw [List.mem_singleton.mp hΓ₁]
          have hlt := G4wLeftApp.weightLT_ctx hr Γ' (by simp)
          have hd₀ : G4iMProves ⟨Γ' + C, Δ⟩ := by
            rw [← hΓ₀]
            exact g4iMProves_iff.mpr ⟨d₀⟩
          exact ((existsInterpProp_def c p _).mp (ihEx c _ hlt)).2 C Δ hD hfree hd₀
        · obtain ⟨C', rfl⟩ := Multiset.exists_cons_of_mem hCmem
          have hΓ₀ : Γ₀ = Γ + C' := by
            rw [Multiset.add_cons] at hAnt
            exact ((Multiset.cons_inj_right χ).mp hAnt).symm
          have hih := ih C' Δ (by rw [hΓ₀]) hD (signedVars_cons_ant_right hfree)
          rw [Multiset.cons_swap]
          exact hih.weakL χ
      | @andR Γ₀ φ ψ d₁ d₂ ih₁ ih₂ =>
        intro C D hEq _ hfree
        have hAnt : Γ₀ = Γ + C := congrArg ModalSequent.ant hEq
        have hSucc : ({φ.and ψ} : Multiset (IntModalFormula P)) = D :=
          congrArg ModalSequent.succ hEq
        subst hSucc
        have hfreeφψ := signedVars_singleton_succ_mem hfree
        rw [IntModalFormula.signedVars_and, Set.mem_union, not_or] at hfreeφψ
        exact G4iMProves.andR_intro
          (ih₁ C {φ} (by rw [hAnt]) (by simp) (signedVars_replace_succ hfree hfreeφψ.1))
          (ih₂ C {ψ} (by rw [hAnt]) (by simp) (signedVars_replace_succ hfree hfreeφψ.2))
      | @orR₀ Γ₀ φ ψ d₀ ih =>
        intro C D hEq _ hfree
        have hAnt : Γ₀ = Γ + C := congrArg ModalSequent.ant hEq
        have hSucc : ({φ.or ψ} : Multiset (IntModalFormula P)) = D :=
          congrArg ModalSequent.succ hEq
        subst hSucc
        have hfreeφψ := signedVars_singleton_succ_mem hfree
        rw [IntModalFormula.signedVars_or, Set.mem_union, not_or] at hfreeφψ
        exact G4iMProves.orR₀_intro
          (ih C {φ} (by rw [hAnt]) (by simp) (signedVars_replace_succ hfree hfreeφψ.1))
      | @orR₁ Γ₀ φ ψ d₀ ih =>
        intro C D hEq _ hfree
        have hAnt : Γ₀ = Γ + C := congrArg ModalSequent.ant hEq
        have hSucc : ({φ.or ψ} : Multiset (IntModalFormula P)) = D :=
          congrArg ModalSequent.succ hEq
        subst hSucc
        have hfreeφψ := signedVars_singleton_succ_mem hfree
        rw [IntModalFormula.signedVars_or, Set.mem_union, not_or] at hfreeφψ
        exact G4iMProves.orR₁_intro
          (ih C {ψ} (by rw [hAnt]) (by simp) (signedVars_replace_succ hfree hfreeφψ.2))
      | @impR Γ₀ φ ψ d₀ ih =>
        intro C D hEq _ hfree
        have hAnt : Γ₀ = Γ + C := congrArg ModalSequent.ant hEq
        have hSucc : ({φ.imp ψ} : Multiset (IntModalFormula P)) = D :=
          congrArg ModalSequent.succ hEq
        subst hSucc
        have hfreeφψ := signedVars_singleton_succ_mem hfree
        rw [IntModalFormula.signedVars_imp, Set.mem_union, not_or] at hfreeφψ
        have hfree' := signedVars_add_ant hfreeφψ.1 (signedVars_replace_succ hfree hfreeφψ.2)
        have hih := ih (φ ::ₘ C) {ψ} (by rw [hAnt, Multiset.add_cons]) (by simp) hfree'
        rw [Multiset.cons_swap] at hih
        exact G4iMProves.impR_intro hih
      | @weakR Γ₀ φ d₀ ih =>
        intro C D hEq _ hfree
        have hAnt : Γ₀ = Γ + C := congrArg ModalSequent.ant hEq
        have hSucc : ({φ} : Multiset (IntModalFormula P)) = D := congrArg ModalSequent.succ hEq
        subst hSucc
        exact G4iMProves.weakR φ
          (ih C 0 (by rw [hAnt]) (by simp) (signedVars_singleton_succ_empty hfree))
      | @impAtomL q Γ₀ Δ ψ d₀ ih =>
        intro C D hEq hD hfree
        have hAnt : Γ + C = .var q ::ₘ (IntModalFormula.var q).imp ψ ::ₘ Γ₀ :=
          (congrArg ModalSequent.ant hEq).symm
        have hSucc : Δ = D := congrArg ModalSequent.succ hEq
        subst hSucc
        have hqMem : IntModalFormula.var q ∈ Γ + C := hAnt ▸ Multiset.mem_cons_self _ _
        rcases Multiset.mem_add.mp hqMem with hqΓ | hqC
        · obtain ⟨Γ₁, hΓ₁⟩ := Multiset.exists_cons_of_mem hqΓ
          have hAnt₁ : Γ₁ + C = (IntModalFormula.var q).imp ψ ::ₘ Γ₀ := by
            rw [hΓ₁, Multiset.cons_add] at hAnt
            exact (Multiset.cons_inj_right (.var q)).mp hAnt
          have himpMem : (IntModalFormula.var q).imp ψ ∈ Γ₁ + C :=
            hAnt₁ ▸ Multiset.mem_cons_self _ _
          rcases Multiset.mem_add.mp himpMem with himpΓ₁ | himpC
          · obtain ⟨Γ₂, hΓ₂⟩ := Multiset.exists_cons_of_mem himpΓ₁
            have hΓ₀ : Γ₀ = Γ₂ + C := by
              rw [hΓ₂, Multiset.cons_add] at hAnt₁
              exact ((Multiset.cons_inj_right ((IntModalFormula.var q).imp ψ)).mp hAnt₁).symm
            have hΓ₁₂ : Γ = .var q ::ₘ (IntModalFormula.var q).imp ψ ::ₘ Γ₂ := by
              rw [hΓ₁, hΓ₂]
            have himpΓ : (IntModalFormula.var q).imp ψ ∈ Γ := by
              rw [hΓ₁₂]
              exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
            have hr := mem_g4wLeftApps_impAtomL hqΓ himpΓ
            refine existsInterp_of_ruleApp h0 hr hD (by simp) fun Γ' hΓ' ↦ ?_
            rw [List.mem_singleton.mp hΓ']
            have hlt := G4wLeftApp.weightLT_ctx hr
              (replaceFormula Γ ((IntModalFormula.var q).imp ψ) ψ) (by simp)
            have hrep : replaceFormula Γ ((IntModalFormula.var q).imp ψ) ψ =
                ψ ::ₘ .var q ::ₘ Γ₂ := by
              rw [hΓ₁₂, Multiset.cons_swap, replaceFormula_cons_self]
            have hd₀ :
                G4iMProves ⟨replaceFormula Γ ((IntModalFormula.var q).imp ψ) ψ + C, Δ⟩ := by
              rw [hrep, Multiset.cons_add, Multiset.cons_add,
                Multiset.cons_swap ψ (.var q), ← hΓ₀]
              exact g4iMProves_iff.mpr ⟨d₀⟩
            exact ((existsInterpProp_def c p _).mp (ihEx c _ hlt)).2 C Δ hD hfree hd₀
          · obtain ⟨C₁, rfl⟩ := Multiset.exists_cons_of_mem himpC
            have hΓ₀ : Γ₀ = Γ₁ + C₁ := by
              rw [Multiset.add_cons] at hAnt₁
              exact ((Multiset.cons_inj_right ((IntModalFormula.var q).imp ψ)).mp hAnt₁).symm
            have hfreeχ := signedVars_cons_ant_left hfree
            have hfreeCD := signedVars_cons_ant_right hfree
            rw [IntModalFormula.signedVars_imp, Polarity.dual_dual, Set.mem_union,
              not_or] at hfreeχ
            have hEq' : (⟨.var q ::ₘ ψ ::ₘ Γ₀, Δ⟩ : ModalSequent P) = ⟨Γ + (ψ ::ₘ C₁), Δ⟩ := by
              rw [hΓ₀, hΓ₁, Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap (.var q) ψ]
            have hih := ih (ψ ::ₘ C₁) Δ hEq' hD (signedVars_add_ant hfreeχ.2 hfreeCD)
            obtain ⟨l, hl, hmem⟩ := existsAx_eq_conjList c p Γ
            have hqAx : G4iMProves ⟨existsAx c p Γ ::ₘ C₁, {.var q}⟩ := by
              rw [hl]
              exact G4iMProves.conjListL_of_mem ((hmem (.var q)).mpr ⟨hqΓ, hfreeχ.1⟩)
            have hqEx := existsInterp_of_ax h0 hqAx
            have himpCut := G4iMProves.impL_cut hqEx (Multiset.cons_swap _ _ _ ▸ hih)
            rwa [Multiset.cons_swap] at himpCut
        · obtain ⟨C₁, rfl⟩ := Multiset.exists_cons_of_mem hqC
          have hAnt₁ : Γ + C₁ = (IntModalFormula.var q).imp ψ ::ₘ Γ₀ := by
            rw [Multiset.add_cons] at hAnt
            exact (Multiset.cons_inj_right (.var q)).mp hAnt
          have himpMem : (IntModalFormula.var q).imp ψ ∈ Γ + C₁ :=
            hAnt₁ ▸ Multiset.mem_cons_self _ _
          rcases Multiset.mem_add.mp himpMem with himpΓ | himpC₁
          · obtain ⟨Γ₁, hΓ₁⟩ := Multiset.exists_cons_of_mem himpΓ
            have hΓ₀ : Γ₀ = Γ₁ + C₁ := by
              rw [hΓ₁, Multiset.cons_add] at hAnt₁
              exact ((Multiset.cons_inj_right ((IntModalFormula.var q).imp ψ)).mp hAnt₁).symm
            have hrep : replaceFormula Γ ((IntModalFormula.var q).imp ψ) ψ = ψ ::ₘ Γ₁ := by
              rw [hΓ₁, replaceFormula_cons_self]
            have hqfree : p ∉ (IntModalFormula.var q).signedVars c.dual :=
              signedVars_cons_ant_left hfree
            have himpPair : (q, ψ) ∈ impAtomPairs c.dual p Γ :=
              mem_impAtomPairs_iff.mpr ⟨himpΓ, hqfree⟩
            have hlt : Multiset.IsDershowitzMannaLT
                (replaceFormula Γ ((IntModalFormula.var q).imp ψ) ψ) Γ :=
              weightLT_replaceFormula himpΓ (by simp; omega)
            have hd₀ : G4iMProves
                ⟨replaceFormula Γ ((IntModalFormula.var q).imp ψ) ψ + (.var q ::ₘ C₁), Δ⟩ := by
              rw [hrep, Multiset.cons_add, Multiset.add_cons,
                Multiset.cons_swap ψ (.var q), ← hΓ₀]
              exact g4iMProves_iff.mpr ⟨d₀⟩
            have hEx' := ((existsInterpProp_def c p _).mp (ihEx c _ hlt)).2
              (.var q ::ₘ C₁) Δ hD
              (signedVars_add_ant hqfree (signedVars_cons_ant_right hfree)) hd₀
            rw [Multiset.cons_swap] at hEx'
            have himpAt := G4iMProves.impAtomL_intro hEx'
            rw [Multiset.cons_swap] at himpAt
            exact existsInterp_of_atImp h0 himpPair himpAt
          · obtain ⟨C₂, rfl⟩ := Multiset.exists_cons_of_mem himpC₁
            have hΓ₀ : Γ₀ = Γ + C₂ := by
              rw [Multiset.add_cons] at hAnt₁
              exact ((Multiset.cons_inj_right ((IntModalFormula.var q).imp ψ)).mp hAnt₁).symm
            have hqfree := signedVars_cons_ant_left hfree
            have hfree' := signedVars_cons_ant_right hfree
            have himpfree := signedVars_cons_ant_left hfree'
            have hC₂free := signedVars_cons_ant_right hfree'
            rw [IntModalFormula.signedVars_imp, Polarity.dual_dual, Set.mem_union,
              not_or] at himpfree
            have hEq' : (⟨.var q ::ₘ ψ ::ₘ Γ₀, Δ⟩ : ModalSequent P) =
                ⟨Γ + (.var q ::ₘ ψ ::ₘ C₂), Δ⟩ := by
              rw [hΓ₀, Multiset.add_cons, Multiset.add_cons]
            have hih := ih (.var q ::ₘ ψ ::ₘ C₂) Δ hEq' hD
              (signedVars_add_ant hqfree (signedVars_add_ant himpfree.2 hC₂free))
            obtain ⟨d'⟩ := g4iMProves_iff.mp hih
            rw [cons_swap₂ (existsInterp c p Γ) (.var q) ψ C₂] at d'
            have himpAt := G4iMDeriv.impAtomL q d'
            rw [← cons_swap₂ (existsInterp c p Γ) (.var q) ((IntModalFormula.var q).imp ψ) C₂]
              at himpAt
            exact g4iMProves_iff.mpr ⟨himpAt⟩
      | @modal φ ψ d₀ =>
        intro C D hEq _ hfree
        have hAnt : Γ + C = {.box φ} := (congrArg ModalSequent.ant hEq).symm
        have hSucc : ({.box ψ} : Multiset (IntModalFormula P)) = D :=
          congrArg ModalSequent.succ hEq
        subst hSucc
        obtain ⟨χ, hχ⟩ := Multiset.exists_mem_of_ne_zero h0
        have hχmem : χ ∈ ({.box φ} : Multiset (IntModalFormula P)) :=
          hAnt ▸ Multiset.mem_add.mpr (Or.inl hχ)
        rw [Multiset.mem_singleton.mp hχmem] at hχ
        obtain ⟨Γ', hΓ'⟩ := Multiset.exists_cons_of_mem hχ
        have hrest : Γ' + C = 0 := by
          rw [hΓ', Multiset.cons_add] at hAnt
          exact (Multiset.cons_inj_right (IntModalFormula.box φ)).mp hAnt
        have hC0 : C = 0 := Multiset.card_eq_zero.mp (by
          have hc := congrArg Multiset.card hrest
          simp only [Multiset.card_add, Multiset.card_zero] at hc
          omega)
        subst hC0
        have hfreeψ : p ∉ ψ.signedVars c := by
          simpa using signedVars_singleton_succ_mem hfree
        have hEx' := ((existsInterpProp_def c p {φ}).mp
          (ihEx c {φ} (weightLT_singleton_box hχ))).2 0 {ψ} (by simp)
          (signedVars_zero_singleton hfreeψ) (g4iMProves_iff.mpr ⟨d₀⟩)
        exact existsInterp_of_modalBox h0 hχ (G4iMProves.modal_intro hEx')
      | @impModalL Γ₀ Δ φ ψ θ d₁ d₂ _ ih₂ =>
        intro C D hEq hD hfree
        have hAnt : Γ + C = .box φ ::ₘ (IntModalFormula.box ψ).imp θ ::ₘ Γ₀ :=
          (congrArg ModalSequent.ant hEq).symm
        have hSucc : Δ = D := congrArg ModalSequent.succ hEq
        subst hSucc
        have hφMem : IntModalFormula.box φ ∈ Γ + C := hAnt ▸ Multiset.mem_cons_self _ _
        rcases Multiset.mem_add.mp hφMem with hφΓ | hφC
        · obtain ⟨Γ₁, hΓ₁⟩ := Multiset.exists_cons_of_mem hφΓ
          have hAnt₁ : Γ₁ + C = (IntModalFormula.box ψ).imp θ ::ₘ Γ₀ := by
            rw [hΓ₁, Multiset.cons_add] at hAnt
            exact (Multiset.cons_inj_right (.box φ)).mp hAnt
          have himpMem : (IntModalFormula.box ψ).imp θ ∈ Γ₁ + C :=
            hAnt₁ ▸ Multiset.mem_cons_self _ _
          rcases Multiset.mem_add.mp himpMem with himpΓ₁ | himpC
          · obtain ⟨Γ₂, hΓ₂⟩ := Multiset.exists_cons_of_mem himpΓ₁
            have hΓ₀ : Γ₀ = Γ₂ + C := by
              rw [hΓ₂, Multiset.cons_add] at hAnt₁
              exact ((Multiset.cons_inj_right ((IntModalFormula.box ψ).imp θ)).mp hAnt₁).symm
            have hΓ₁₂ : Γ = .box φ ::ₘ (IntModalFormula.box ψ).imp θ ::ₘ Γ₂ := by
              rw [hΓ₁, hΓ₂]
            have himpΓ : (IntModalFormula.box ψ).imp θ ∈ Γ := by
              rw [hΓ₁₂]
              exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
            have htrip : (φ, ψ, θ) ∈ impBoxTriples Γ :=
              mem_impBoxTriples_iff.mpr ⟨hφΓ, himpΓ, g4iMProves_iff.mpr ⟨d₁⟩⟩
            have hψ := IntModalFormula.weight_pos ψ
            have hlt : Multiset.IsDershowitzMannaLT
                (replaceFormula Γ ((IntModalFormula.box ψ).imp θ) θ) Γ :=
              weightLT_replaceFormula himpΓ (by simp; omega)
            have hrep : replaceFormula Γ ((IntModalFormula.box ψ).imp θ) θ =
                θ ::ₘ .box φ ::ₘ Γ₂ := by
              rw [hΓ₁₂, Multiset.cons_swap, replaceFormula_cons_self]
            have hd₂ : G4iMProves
                ⟨replaceFormula Γ ((IntModalFormula.box ψ).imp θ) θ + C, Δ⟩ := by
              rw [hrep, Multiset.cons_add, Multiset.cons_add,
                Multiset.cons_swap θ (.box φ), ← hΓ₀]
              exact g4iMProves_iff.mpr ⟨d₂⟩
            have hEx' := ((existsInterpProp_def c p _).mp (ihEx c _ hlt)).2 C Δ hD hfree hd₂
            exact existsInterp_of_impBoxTriple h0 htrip hEx'
          · obtain ⟨C₁, rfl⟩ := Multiset.exists_cons_of_mem himpC
            have hΓ₀ : Γ₀ = Γ₁ + C₁ := by
              rw [Multiset.add_cons] at hAnt₁
              exact ((Multiset.cons_inj_right ((IntModalFormula.box ψ).imp θ)).mp hAnt₁).symm
            have hfreeχ := signedVars_cons_ant_left hfree
            have hfreeCD := signedVars_cons_ant_right hfree
            simp only [IntModalFormula.signedVars_imp, IntModalFormula.signedVars_box,
              Polarity.dual_dual, Set.mem_union, not_or] at hfreeχ
            have hEq' : (⟨.box φ ::ₘ θ ::ₘ Γ₀, Δ⟩ : ModalSequent P) = ⟨Γ + (θ ::ₘ C₁), Δ⟩ := by
              rw [hΓ₀, hΓ₁, Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap (.box φ) θ]
            have hright := ih₂ (θ ::ₘ C₁) Δ hEq' hD (signedVars_add_ant hfreeχ.2 hfreeCD)
            have hleft := ((existsInterpProp_def c p {φ}).mp
              (ihEx c {φ} (weightLT_singleton_box hφΓ))).2 0 {ψ} (by simp)
              (signedVars_zero_singleton hfreeχ.1) (g4iMProves_iff.mpr ⟨d₁⟩)
            have hright' : G4iMProves
                ⟨.box (existsInterp c p {φ}) ::ₘ θ ::ₘ existsInterp c p Γ ::ₘ C₁, Δ⟩ := by
              rw [Multiset.cons_swap (existsInterp c p Γ) θ C₁] at hright
              exact hright.weakL (.box (existsInterp c p {φ}))
            have himpM := G4iMProves.impModalL_intro hleft hright'
            have hboxEx := existsInterp_of_modalBox h0 hφΓ himpM
            have hswap : G4iMProves ⟨existsInterp c p Γ ::ₘ existsInterp c p Γ ::ₘ
                (IntModalFormula.box ψ).imp θ ::ₘ C₁, Δ⟩ := by
              rw [congrArg (existsInterp c p Γ ::ₘ ·)
                (Multiset.cons_swap (existsInterp c p Γ) ((IntModalFormula.box ψ).imp θ) C₁)]
              exact hboxEx
            exact G4iMProves.contrL (existsInterp c p Γ) hswap
        · obtain ⟨C₁, rfl⟩ := Multiset.exists_cons_of_mem hφC
          have hAnt₁ : Γ + C₁ = (IntModalFormula.box ψ).imp θ ::ₘ Γ₀ := by
            rw [Multiset.add_cons] at hAnt
            exact (Multiset.cons_inj_right (.box φ)).mp hAnt
          have himpMem : (IntModalFormula.box ψ).imp θ ∈ Γ + C₁ :=
            hAnt₁ ▸ Multiset.mem_cons_self _ _
          rcases Multiset.mem_add.mp himpMem with himpΓ | himpC₁
          · obtain ⟨Γ₁, hΓ₁⟩ := Multiset.exists_cons_of_mem himpΓ
            have hΓ₀ : Γ₀ = Γ₁ + C₁ := by
              rw [hΓ₁, Multiset.cons_add] at hAnt₁
              exact ((Multiset.cons_inj_right ((IntModalFormula.box ψ).imp θ)).mp hAnt₁).symm
            have hrep : replaceFormula Γ ((IntModalFormula.box ψ).imp θ) θ = θ ::ₘ Γ₁ := by
              rw [hΓ₁, replaceFormula_cons_self]
            have hφfree := signedVars_cons_ant_left hfree
            have hψ := IntModalFormula.weight_pos ψ
            have hltEx : Multiset.IsDershowitzMannaLT
                (replaceFormula Γ ((IntModalFormula.box ψ).imp θ) θ) Γ :=
              weightLT_replaceFormula himpΓ (by simp; omega)
            have hd₂ : G4iMProves
                ⟨replaceFormula Γ ((IntModalFormula.box ψ).imp θ) θ + (.box φ ::ₘ C₁), Δ⟩ := by
              rw [hrep, Multiset.cons_add, Multiset.add_cons,
                Multiset.cons_swap θ (.box φ), ← hΓ₀]
              exact g4iMProves_iff.mpr ⟨d₂⟩
            have hright := ((existsInterpProp_def c p _).mp (ihEx c _ hltEx)).2
              (.box φ ::ₘ C₁) Δ hD hfree hd₂
            have hFa₂ := ((forallInterpProp_def c.dual p (seqOfFormula ψ)).mp
              (ihFa c.dual (seqOfFormula ψ) (seqOfFormula_weightLT_ant himpΓ)
                (seqOfFormula_isSingleConclusion ψ))).2
            have hφfreeSing : p ∉ IntModalFormula.multisetSignedVars c.dual {φ} := by
              simpa [IntModalFormula.signedVars_box] using hφfree
            have hd₁ : G4iMProves ⟨(seqOfFormula ψ).ant + {φ}, (seqOfFormula ψ).succ⟩ := by
              rw [seqOfFormula_ant, seqOfFormula_succ, zero_add]
              exact g4iMProves_iff.mpr ⟨d₁⟩
            have hleftTop := hFa₂ {φ} hφfreeSing hd₁
            rw [Polarity.dual_dual, seqOfFormula_ant, existsInterp_zero] at hleftTop
            have hleft : G4iMProves ⟨{φ}, {forallInterp c.dual p (seqOfFormula ψ)}⟩ :=
              G4iMProves.cut_topL hleftTop
            rw [Multiset.cons_swap] at hright
            have himpM := G4iMProves.impModalL_intro hleft hright
            rw [Multiset.cons_swap] at himpM
            exact existsInterp_of_boxImp h0 himpΓ himpM
          · obtain ⟨C₂, rfl⟩ := Multiset.exists_cons_of_mem himpC₁
            have hΓ₀ : Γ₀ = Γ + C₂ := by
              rw [Multiset.add_cons] at hAnt₁
              exact ((Multiset.cons_inj_right ((IntModalFormula.box ψ).imp θ)).mp hAnt₁).symm
            have hφfree := signedVars_cons_ant_left hfree
            have hfree' := signedVars_cons_ant_right hfree
            have himpfree := signedVars_cons_ant_left hfree'
            have hC₂free := signedVars_cons_ant_right hfree'
            rw [IntModalFormula.signedVars_imp, Polarity.dual_dual, Set.mem_union,
              not_or] at himpfree
            have hEq' : (⟨.box φ ::ₘ θ ::ₘ Γ₀, Δ⟩ : ModalSequent P) =
                ⟨Γ + (.box φ ::ₘ θ ::ₘ C₂), Δ⟩ := by
              rw [hΓ₀, Multiset.add_cons, Multiset.add_cons]
            have hih := ih₂ (.box φ ::ₘ θ ::ₘ C₂) Δ hEq' hD
              (signedVars_add_ant hφfree (signedVars_add_ant himpfree.2 hC₂free))
            obtain ⟨d'⟩ := g4iMProves_iff.mp hih
            rw [cons_swap₂ (existsInterp c p Γ) (.box φ) θ C₂] at d'
            have himpM := G4iMDeriv.impModalL d₁ d'
            rw [← cons_swap₂ (existsInterp c p Γ) (.box φ) ((IntModalFormula.box ψ).imp θ) C₂]
              at himpM
            exact g4iMProves_iff.mpr ⟨himpM⟩
    exact hmain d C D rfl hD hfree

/-! ### 4. Combined Step Lemmas (`existsInterp_step`, `existsInterp_step_le`) -/

/-- Combined inductive step proving `ExistsInterpProp c p Γ` (`exists1` and `exists2`) for
`Γ = w`. -/
theorem existsInterp_step {p : P} (w : Multiset (IntModalFormula P))
    (ihEx : ∀ c' Γ', Multiset.IsDershowitzMannaLT Γ' w → ExistsInterpProp c' p Γ')
    (ihFa : ∀ c' T, Multiset.IsDershowitzMannaLT T.formMultiset w →
      T.IsSingleConclusion → ForallInterpProp c' p T)
    (c : Polarity) (Γ : Multiset (IntModalFormula P)) (hΓ : Γ = w) :
    ExistsInterpProp c p Γ :=
  (existsInterpProp_def c p Γ).mpr
    ⟨existsInterp_step_one w ihEx ihFa c Γ hΓ, existsInterp_step_two w ihEx ihFa c Γ hΓ⟩

/-- Convenience wrapper proving `ExistsInterpProp c p Γ` for any `Γ ≤ w` from the inductive
step at `w` and the well-founded hypothesis `ihEx` below `w`. -/
theorem existsInterp_step_le {p : P} (w : Multiset (IntModalFormula P))
    (ihEx : ∀ c' Γ', Multiset.IsDershowitzMannaLT Γ' w → ExistsInterpProp c' p Γ')
    (ihFa : ∀ c' T, Multiset.IsDershowitzMannaLT T.formMultiset w →
      T.IsSingleConclusion → ForallInterpProp c' p T)
    (c : Polarity) (Γ : Multiset (IntModalFormula P)) (hΓ : Γ ≤ w) :
    ExistsInterpProp c p Γ := by
  by_cases heq : Γ = w
  · exact existsInterp_step w ihEx ihFa c Γ heq
  · exact ihEx c Γ (IntModalFormula.isDershowitzMannaLT_of_le_of_ne hΓ heq)

end ExistsInterpProof

end

end Papers.arxiv_2208_04607
