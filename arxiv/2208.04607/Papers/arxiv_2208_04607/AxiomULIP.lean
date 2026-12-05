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

public import Papers.arxiv_2208_04607.Equivalence
public import Papers.arxiv_2208_04607.InterpolantDef

/-!
# Axiom Uniform Lyndon Interpolation (`LemAxiom`) and Sequent Proof Helpers

Proof of Lemma `LemAxiom` (`aiml22.tex:622-642`) establishing conditions $(i)$, $(ii')$, $(iii)$,
and $(iv')$ for the axiom uniform interpolants `existsAx` and `forallAx` in $\mathbf{G4iM}$,
together with `G4iMProves` derivation combinators used in the inductive proofs of $(1)$–$(4)$ and
a concrete counterexample demonstrating the conjunction/disjunction typo in `aiml22.tex:680`.

## Main declarations

- `Papers.arxiv_2208_04607.ModalSequent.IsG4iMAxiom`: predicate characterizing $\mathbf{G4iM}$
  axiom sequents (`Ax` and `L⊥`).
- `Papers.arxiv_2208_04607.existsAx_exists1`, `existsAx_exists2`, `forallAx_forall1`,
  `forallAx_forall2`: Lemma `LemAxiom`.
- `Papers.arxiv_2208_04607.G4iMProves.topR`, `G4iMProves.cut_topL`, `G4iMProves.impL_cut`,
  `G4iMProves.andL_left`, `G4iMProves.andL_right`: derived `G4iM` proof combinators.
- `Papers.arxiv_2208_04607.forallAtConj_not_forall1`: counterexample showing why `aiml22.tex`
  line 680 requires `\bigvee` rather than `\bigwedge` in $\forall^\circ_{\mathrm{at}} p S$.

## Source correspondence

- `aiml22.tex` (`\label{LemAxiom}`, lines 622–642):
  `ModalSequent.IsG4iMAxiom`, `existsAx_exists1`, `existsAx_exists2`, `forallAx_forall1`,
  `forallAx_forall2`.

## Formalization Notes

- In `aiml22.tex` (Section 4, line 680), $\forall^\circ_{\mathrm{at}}
  p S$ is printed with an outer $\bigwedge$ instead of $\bigvee$; `forallAtConj_not_forall1`
  verifies on `S = ⟨0, {.var false}⟩` (`P := Bool`) that $\bigwedge$ violates $(forall1)$.
-/

namespace Papers.arxiv_2208_04607

public section

universe u

section AxiomULIP
variable {P : Type u}

/-! ### 1. $\mathbf{G4iM}$ Axiom Sequents and Combinators -/

/-- A sequent `S` is an axiom of $\mathbf{G4iM}$ if it is an instance of `Ax` or `L⊥`. -/
def ModalSequent.IsG4iMAxiom (S : ModalSequent P) : Prop :=
  (∃ (q : P) (Γ : Multiset (IntModalFormula P)), S = ⟨.var q ::ₘ Γ, {.var q}⟩) ∨
    (∃ (Γ Δ : Multiset (IntModalFormula P)), Δ.card ≤ 1 ∧ S = ⟨.bot ::ₘ Γ, Δ⟩)

lemma ModalSequent.isG4iMAxiom_def (S : ModalSequent P) :
    S.IsG4iMAxiom =
      ((∃ (q : P) (Γ : Multiset (IntModalFormula P)), S = ⟨.var q ::ₘ Γ, {.var q}⟩) ∨
        (∃ (Γ Δ : Multiset (IntModalFormula P)), Δ.card ≤ 1 ∧ S = ⟨.bot ::ₘ Γ, Δ⟩)) := by
  rfl

@[simp, grind =] lemma ModalSequent.isG4iMAxiom_iff {S : ModalSequent P} :
    S.IsG4iMAxiom ↔
      (∃ (q : P) (Γ : Multiset (IntModalFormula P)), S = ⟨.var q ::ₘ Γ, {.var q}⟩) ∨
        (∃ (Γ Δ : Multiset (IntModalFormula P)), Δ.card ≤ 1 ∧ S = ⟨.bot ::ₘ Γ, Δ⟩) := by
  rfl

theorem ModalSequent.isG4iMAxiom_ax (q : P) (Γ : Multiset (IntModalFormula P)) :
    (⟨.var q ::ₘ Γ, {.var q}⟩ : ModalSequent P).IsG4iMAxiom :=
  Or.inl ⟨q, Γ, rfl⟩

theorem ModalSequent.isG4iMAxiom_botL (Γ Δ : Multiset (IntModalFormula P)) (hΔ : Δ.card ≤ 1) :
    (⟨.bot ::ₘ Γ, Δ⟩ : ModalSequent P).IsG4iMAxiom :=
  Or.inr ⟨Γ, Δ, hΔ, rfl⟩

theorem ModalSequent.IsG4iMAxiom.g4iMProves {S : ModalSequent P} (h : S.IsG4iMAxiom) :
    G4iMProves S := by
  rw [ModalSequent.isG4iMAxiom_iff] at h
  rcases h with ⟨q, Γ, rfl⟩ | ⟨Γ, Δ, hΔ, rfl⟩
  · exact g4iMProves_iff.mpr ⟨.ax q Γ⟩
  · exact g4iMProves_iff.mpr ⟨.botL Γ Δ hΔ⟩

theorem G4iMProves.topR (Γ : Multiset (IntModalFormula P)) : G4iMProves ⟨Γ, {.top}⟩ := by
  rw [IntModalFormula.top_def]
  exact g4iMProves_iff.mpr ⟨.impR (.botL Γ _ (by simp))⟩

theorem G4iMProves.cut_topL {Γ Δ : Multiset (IntModalFormula P)}
    (h : G4iMProves ⟨.top ::ₘ Γ, Δ⟩) : G4iMProves ⟨Γ, Δ⟩ :=
  G4iMProves.cut (G4iMProves.topR Γ) h

theorem G4iMProves.andL_left {Γ Δ : Multiset (IntModalFormula P)} {φ ψ : IntModalFormula P}
    (h : G4iMProves ⟨φ ::ₘ Γ, Δ⟩) : G4iMProves ⟨φ.and ψ ::ₘ Γ, Δ⟩ := by
  obtain ⟨d⟩ := g4iMProves_iff.mp (h.weakL ψ)
  rw [Multiset.cons_swap] at d
  exact g4iMProves_iff.mpr ⟨.andL d⟩

theorem G4iMProves.andL_right {Γ Δ : Multiset (IntModalFormula P)} {φ ψ : IntModalFormula P}
    (h : G4iMProves ⟨ψ ::ₘ Γ, Δ⟩) : G4iMProves ⟨φ.and ψ ::ₘ Γ, Δ⟩ := by
  obtain ⟨d⟩ := g4iMProves_iff.mp (h.weakL φ)
  exact g4iMProves_iff.mpr ⟨.andL d⟩

theorem G4iMProves.andR_intro {Γ : Multiset (IntModalFormula P)} {φ ψ : IntModalFormula P}
    (h₁ : G4iMProves ⟨Γ, {φ}⟩) (h₂ : G4iMProves ⟨Γ, {ψ}⟩) : G4iMProves ⟨Γ, {φ.and ψ}⟩ := by
  obtain ⟨d₁⟩ := g4iMProves_iff.mp h₁
  obtain ⟨d₂⟩ := g4iMProves_iff.mp h₂
  exact g4iMProves_iff.mpr ⟨.andR d₁ d₂⟩

theorem G4iMProves.orR₀_intro {Γ : Multiset (IntModalFormula P)} {φ ψ : IntModalFormula P}
    (h : G4iMProves ⟨Γ, {φ}⟩) : G4iMProves ⟨Γ, {φ.or ψ}⟩ := by
  obtain ⟨d⟩ := g4iMProves_iff.mp h
  exact g4iMProves_iff.mpr ⟨.orR₀ φ ψ d⟩

theorem G4iMProves.orR₁_intro {Γ : Multiset (IntModalFormula P)} {φ ψ : IntModalFormula P}
    (h : G4iMProves ⟨Γ, {ψ}⟩) : G4iMProves ⟨Γ, {φ.or ψ}⟩ := by
  obtain ⟨d⟩ := g4iMProves_iff.mp h
  exact g4iMProves_iff.mpr ⟨.orR₁ φ ψ d⟩

theorem G4iMProves.orL_elim {Γ Δ : Multiset (IntModalFormula P)} {φ ψ : IntModalFormula P}
    (h₁ : G4iMProves ⟨φ ::ₘ Γ, Δ⟩) (h₂ : G4iMProves ⟨ψ ::ₘ Γ, Δ⟩) :
    G4iMProves ⟨φ.or ψ ::ₘ Γ, Δ⟩ := by
  obtain ⟨d₁⟩ := g4iMProves_iff.mp h₁
  obtain ⟨d₂⟩ := g4iMProves_iff.mp h₂
  exact g4iMProves_iff.mpr ⟨.orL d₁ d₂⟩

theorem G4iMProves.impR_intro {Γ : Multiset (IntModalFormula P)} {φ ψ : IntModalFormula P}
    (h : G4iMProves ⟨φ ::ₘ Γ, {ψ}⟩) : G4iMProves ⟨Γ, {φ.imp ψ}⟩ := by
  obtain ⟨d⟩ := g4iMProves_iff.mp h
  exact g4iMProves_iff.mpr ⟨.impR d⟩

theorem G4iMProves.impL_cut {Γ Δ : Multiset (IntModalFormula P)} {φ ψ : IntModalFormula P}
    (h₁ : G4iMProves ⟨Γ, {φ}⟩) (h₂ : G4iMProves ⟨ψ ::ₘ Γ, Δ⟩) :
    G4iMProves ⟨φ.imp ψ ::ₘ Γ, Δ⟩ := by
  have h₁' := (g3iMwProves_iff_g4iMProves _).mpr (h₁.weakL (φ.imp ψ))
  have h₂' := (g3iMwProves_iff_g4iMProves _).mpr h₂
  obtain ⟨d₁⟩ := g3iMwProves_iff.mp h₁'
  obtain ⟨d₂⟩ := g3iMwProves_iff.mp h₂'
  exact (g3iMwProves_iff_g4iMProves _).mp (g3iMwProves_iff.mpr ⟨.impL d₁ d₂⟩)

theorem G4iMProves.modal_intro {φ ψ : IntModalFormula P} (h : G4iMProves ⟨{φ}, {ψ}⟩) :
    G4iMProves ⟨{.box φ}, {.box ψ}⟩ := by
  obtain ⟨d⟩ := g4iMProves_iff.mp h
  exact g4iMProves_iff.mpr ⟨.modal d⟩

theorem G4iMProves.impModalL_intro {Γ Δ : Multiset (IntModalFormula P)}
    {φ ψ θ : IntModalFormula P} (h₁ : G4iMProves ⟨{φ}, {ψ}⟩)
    (h₂ : G4iMProves ⟨.box φ ::ₘ θ ::ₘ Γ, Δ⟩) :
    G4iMProves ⟨.box φ ::ₘ (IntModalFormula.box ψ).imp θ ::ₘ Γ, Δ⟩ := by
  obtain ⟨d₁⟩ := g4iMProves_iff.mp h₁
  obtain ⟨d₂⟩ := g4iMProves_iff.mp h₂
  exact g4iMProves_iff.mpr ⟨.impModalL d₁ d₂⟩

theorem G4iMProves.impAtomL_intro {Γ Δ : Multiset (IntModalFormula P)} {q : P}
    {ψ : IntModalFormula P} (h : G4iMProves ⟨.var q ::ₘ ψ ::ₘ Γ, Δ⟩) :
    G4iMProves ⟨.var q ::ₘ (IntModalFormula.var q).imp ψ ::ₘ Γ, Δ⟩ := by
  obtain ⟨d⟩ := g4iMProves_iff.mp h
  exact g4iMProves_iff.mpr ⟨.impAtomL q d⟩

theorem G4iMProves.and3_right {Γ : Multiset (IntModalFormula P)} {a b c : IntModalFormula P}
    (ha : G4iMProves ⟨Γ, {a}⟩) (hb : G4iMProves ⟨Γ, {b}⟩) (hc : G4iMProves ⟨Γ, {c}⟩) :
    G4iMProves ⟨Γ, {a.and (b.and c)}⟩ :=
  G4iMProves.andR_intro ha (G4iMProves.andR_intro hb hc)

theorem G4iMProves.and3_left₁ {Γ Δ : Multiset (IntModalFormula P)} {a b c : IntModalFormula P}
    (h : G4iMProves ⟨a ::ₘ Γ, Δ⟩) : G4iMProves ⟨a.and (b.and c) ::ₘ Γ, Δ⟩ :=
  G4iMProves.andL_left h

theorem G4iMProves.and3_left₂ {Γ Δ : Multiset (IntModalFormula P)} {a b c : IntModalFormula P}
    (h : G4iMProves ⟨b ::ₘ Γ, Δ⟩) : G4iMProves ⟨a.and (b.and c) ::ₘ Γ, Δ⟩ :=
  G4iMProves.andL_right (G4iMProves.andL_left h)

theorem G4iMProves.and3_left₃ {Γ Δ : Multiset (IntModalFormula P)} {a b c : IntModalFormula P}
    (h : G4iMProves ⟨c ::ₘ Γ, Δ⟩) : G4iMProves ⟨a.and (b.and c) ::ₘ Γ, Δ⟩ :=
  G4iMProves.andL_right (G4iMProves.andL_right h)

theorem G4iMProves.and4_right {Γ : Multiset (IntModalFormula P)}
    {a b c d : IntModalFormula P} (ha : G4iMProves ⟨Γ, {a}⟩) (hb : G4iMProves ⟨Γ, {b}⟩)
    (hc : G4iMProves ⟨Γ, {c}⟩) (hd : G4iMProves ⟨Γ, {d}⟩) :
    G4iMProves ⟨Γ, {a.and (b.and (c.and d))}⟩ :=
  G4iMProves.andR_intro ha (G4iMProves.and3_right hb hc hd)

theorem G4iMProves.and4_left₁ {Γ Δ : Multiset (IntModalFormula P)}
    {a b c d : IntModalFormula P} (h : G4iMProves ⟨a ::ₘ Γ, Δ⟩) :
    G4iMProves ⟨a.and (b.and (c.and d)) ::ₘ Γ, Δ⟩ :=
  G4iMProves.andL_left h

theorem G4iMProves.and4_left₂ {Γ Δ : Multiset (IntModalFormula P)}
    {a b c d : IntModalFormula P} (h : G4iMProves ⟨b ::ₘ Γ, Δ⟩) :
    G4iMProves ⟨a.and (b.and (c.and d)) ::ₘ Γ, Δ⟩ :=
  G4iMProves.andL_right (G4iMProves.andL_left h)

theorem G4iMProves.and4_left₃ {Γ Δ : Multiset (IntModalFormula P)}
    {a b c d : IntModalFormula P} (h : G4iMProves ⟨c ::ₘ Γ, Δ⟩) :
    G4iMProves ⟨a.and (b.and (c.and d)) ::ₘ Γ, Δ⟩ :=
  G4iMProves.andL_right (G4iMProves.andL_right (G4iMProves.andL_left h))

theorem G4iMProves.and4_left₄ {Γ Δ : Multiset (IntModalFormula P)}
    {a b c d : IntModalFormula P} (h : G4iMProves ⟨d ::ₘ Γ, Δ⟩) :
    G4iMProves ⟨a.and (b.and (c.and d)) ::ₘ Γ, Δ⟩ :=
  G4iMProves.andL_right (G4iMProves.andL_right (G4iMProves.andL_right h))

theorem G4iMProves.or4_left {Γ Δ : Multiset (IntModalFormula P)}
    {a b c d : IntModalFormula P} (ha : G4iMProves ⟨a ::ₘ Γ, Δ⟩)
    (hb : G4iMProves ⟨b ::ₘ Γ, Δ⟩) (hc : G4iMProves ⟨c ::ₘ Γ, Δ⟩)
    (hd : G4iMProves ⟨d ::ₘ Γ, Δ⟩) :
    G4iMProves ⟨a.or (b.or (c.or d)) ::ₘ Γ, Δ⟩ :=
  G4iMProves.orL_elim ha (G4iMProves.orL_elim hb (G4iMProves.orL_elim hc hd))

theorem G4iMProves.or4_right₁ {Γ : Multiset (IntModalFormula P)}
    {a b c d : IntModalFormula P} (h : G4iMProves ⟨Γ, {a}⟩) :
    G4iMProves ⟨Γ, {a.or (b.or (c.or d))}⟩ :=
  G4iMProves.orR₀_intro h

theorem G4iMProves.or4_right₂ {Γ : Multiset (IntModalFormula P)}
    {a b c d : IntModalFormula P} (h : G4iMProves ⟨Γ, {b}⟩) :
    G4iMProves ⟨Γ, {a.or (b.or (c.or d))}⟩ :=
  G4iMProves.orR₁_intro (G4iMProves.orR₀_intro h)

theorem G4iMProves.or4_right₃ {Γ : Multiset (IntModalFormula P)}
    {a b c d : IntModalFormula P} (h : G4iMProves ⟨Γ, {c}⟩) :
    G4iMProves ⟨Γ, {a.or (b.or (c.or d))}⟩ :=
  G4iMProves.orR₁_intro (G4iMProves.orR₁_intro (G4iMProves.orR₀_intro h))

theorem G4iMProves.or4_right₄ {Γ : Multiset (IntModalFormula P)}
    {a b c d : IntModalFormula P} (h : G4iMProves ⟨Γ, {d}⟩) :
    G4iMProves ⟨Γ, {a.or (b.or (c.or d))}⟩ :=
  G4iMProves.orR₁_intro (G4iMProves.orR₁_intro (G4iMProves.orR₁_intro h))

/-- Combined existential ULIP properties `(exists1)` and `(exists2)` for a multiset `Γ`. -/
def ExistsInterpProp (c : Polarity) (p : P) (Γ : Multiset (IntModalFormula P)) : Prop :=
  G4iMProves ⟨Γ, {existsInterp c p Γ}⟩ ∧
    ∀ C D : Multiset (IntModalFormula P), D.card ≤ 1 →
      p ∉ (⟨C, D⟩ : ModalSequent P).signedVars c →
      G4iMProves ⟨Γ + C, D⟩ → G4iMProves ⟨existsInterp c p Γ ::ₘ C, D⟩

lemma existsInterpProp_def (c : Polarity) (p : P) (Γ : Multiset (IntModalFormula P)) :
    ExistsInterpProp c p Γ =
      (G4iMProves ⟨Γ, {existsInterp c p Γ}⟩ ∧
        ∀ C D : Multiset (IntModalFormula P), D.card ≤ 1 →
          p ∉ (⟨C, D⟩ : ModalSequent P).signedVars c →
          G4iMProves ⟨Γ + C, D⟩ → G4iMProves ⟨existsInterp c p Γ ::ₘ C, D⟩) := by
  rfl

/-- Combined universal ULIP properties `(forall1)` and `(forall2)` for a sequent `S`. -/
def ForallInterpProp (c : Polarity) (p : P) (S : ModalSequent P) : Prop :=
  G4iMProves ⟨forallInterp c p S ::ₘ S.ant, S.succ⟩ ∧
    ∀ C : Multiset (IntModalFormula P),
      p ∉ IntModalFormula.multisetSignedVars c C →
      G4iMProves ⟨S.ant + C, S.succ⟩ →
      G4iMProves ⟨existsInterp c.dual p S.ant ::ₘ C, {forallInterp c p S}⟩

lemma forallInterpProp_def (c : Polarity) (p : P) (S : ModalSequent P) :
    ForallInterpProp c p S =
      (G4iMProves ⟨forallInterp c p S ::ₘ S.ant, S.succ⟩ ∧
        ∀ C : Multiset (IntModalFormula P),
          p ∉ IntModalFormula.multisetSignedVars c C →
          G4iMProves ⟨S.ant + C, S.succ⟩ →
          G4iMProves ⟨existsInterp c.dual p S.ant ::ₘ C, {forallInterp c p S}⟩) := by
  rfl

/-! ### 2. Lemma `LemAxiom` (`aiml22.tex:622-642`) -/

/-- Lemma `LemAxiom` $(i)$: $\Gamma \Rightarrow \exists^\circ_{ax} p \Gamma$ is $\mathbf{G4iM}$-
derivable. -/
theorem existsAx_exists1 (c : Polarity) (p : P) (Γ : Multiset (IntModalFormula P)) :
    G4iMProves ⟨Γ, {existsAx c p Γ}⟩ := by
  obtain ⟨l, hl, hmem⟩ := existsAx_eq_conjList c p Γ
  rw [hl]
  refine G4iMProves.conjListR fun φ hφ ↦ ?_
  obtain ⟨Γ', hΓ'⟩ := Multiset.exists_cons_of_mem ((hmem φ).mp hφ).1
  rw [hΓ']
  exact G4iMProves.id_formula φ Γ'

/-- Lemma `LemAxiom` $(ii')$: if $\Gamma, \bar{C} \Rightarrow \bar{D}$ is a $\mathbf{G4iM}$
axiom with $|\bar{D}| \le 1$ and $p \notin V^\circ(\bar{C} \Rightarrow \bar{D})$, then
$\exists^\circ_{ax} p \Gamma, \bar{C} \Rightarrow \bar{D}$ is $\mathbf{G4iM}$-derivable. -/
theorem existsAx_exists2 (c : Polarity) (p : P)
    (Γ C D : Multiset (IntModalFormula P))
    (hfree : p ∉ (⟨C, D⟩ : ModalSequent P).signedVars c)
    (hax : (⟨Γ + C, D⟩ : ModalSequent P).IsG4iMAxiom) :
    G4iMProves ⟨existsAx c p Γ ::ₘ C, D⟩ := by
  obtain ⟨l, hl, hmem⟩ := existsAx_eq_conjList c p Γ
  rw [hl]
  rw [ModalSequent.isG4iMAxiom_iff] at hax
  rcases hax with ⟨q, Γ', hEq⟩ | ⟨Γ', Δ', hΔ, hEq⟩
  · have hA : Γ + C = .var q ::ₘ Γ' := congrArg ModalSequent.ant hEq
    have hD : D = {.var q} := congrArg ModalSequent.succ hEq
    subst hD
    have hqFree : p ∉ (IntModalFormula.var q).signedVars c := fun hq ↦
      hfree (ModalSequent.mem_signedVars.mpr (Or.inr ⟨.var q, by simp, hq⟩))
    have hmemAdd : IntModalFormula.var q ∈ Γ + C := hA ▸ Multiset.mem_cons_self _ _
    rcases Multiset.mem_add.mp hmemAdd with hΓ | hC
    · exact G4iMProves.conjListL_mem ((hmem (.var q)).mpr ⟨hΓ, hqFree⟩)
        (g4iMProves_iff.mpr ⟨.ax q C⟩)
    · obtain ⟨C', rfl⟩ := Multiset.exists_cons_of_mem hC
      rw [Multiset.cons_swap]
      exact g4iMProves_iff.mpr ⟨.ax q _⟩
  · have hA : Γ + C = .bot ::ₘ Γ' := congrArg ModalSequent.ant hEq
    have hD : D = Δ' := congrArg ModalSequent.succ hEq
    subst hD
    have hmemAdd : IntModalFormula.bot ∈ Γ + C := hA ▸ Multiset.mem_cons_self _ _
    rcases Multiset.mem_add.mp hmemAdd with hΓ | hC
    · have hbotFree : p ∉ (IntModalFormula.bot : IntModalFormula P).signedVars c := by simp
      exact G4iMProves.conjListL_mem ((hmem .bot).mpr ⟨hΓ, hbotFree⟩)
        (g4iMProves_iff.mpr ⟨.botL C D hΔ⟩)
    · obtain ⟨C', rfl⟩ := Multiset.exists_cons_of_mem hC
      rw [Multiset.cons_swap]
      exact g4iMProves_iff.mpr ⟨.botL _ D hΔ⟩

/-- Lemma `LemAxiom` $(iii)$: for any single-conclusion sequent $S$, $S \cdot (\forall^\circ_{ax}
p S \Rightarrow)$ is $\mathbf{G4iM}$-derivable. -/
theorem forallAx_forall1 (c : Polarity) (p : P) (S : ModalSequent P)
    (hS : S.IsSingleConclusion) :
    G4iMProves ⟨forallAx c p S ::ₘ S.ant, S.succ⟩ := by
  classical
  by_cases hprov : G4iMProves S
  · rw [forallAx_of_proves c p hprov]
    exact hprov.weakL .top
  · obtain ⟨l, hl, hmem⟩ := forallAx_of_not_proves_eq_disjList c p hprov
    rw [hl]
    refine G4iMProves.disjListL (ModalSequent.isSingleConclusion_iff.mp hS) fun φ hφ ↦ ?_
    have hφS : φ ∈ S.succ := ((hmem φ).mp hφ).1
    have hcard : S.succ.card ≤ 1 := ModalSequent.isSingleConclusion_iff.mp hS
    obtain ⟨Γ', hΓ'⟩ := Multiset.exists_cons_of_mem hφS
    have hcard0 : Γ'.card = 0 := by
      have hc := congrArg Multiset.card hΓ'
      rw [Multiset.card_cons] at hc
      omega
    obtain rfl := Multiset.card_eq_zero.mp hcard0
    rw [hΓ', Multiset.cons_zero]
    exact G4iMProves.id_formula φ S.ant

/-- Lemma `LemAxiom` $(iv')$: if $S \cdot (\bar{C} \Rightarrow)$ is a $\mathbf{G4iM}$ axiom with
$p \notin V^\circ(\bar{C})$, then $\bar{C} \Rightarrow \forall^\circ_{ax} p S$ is
$\mathbf{G4iM}$-derivable. -/
theorem forallAx_forall2 (c : Polarity) (p : P) (S : ModalSequent P)
    (C : Multiset (IntModalFormula P))
    (hfree : p ∉ IntModalFormula.multisetSignedVars c C)
    (hax : (⟨S.ant + C, S.succ⟩ : ModalSequent P).IsG4iMAxiom) :
    G4iMProves ⟨C, {forallAx c p S}⟩ := by
  classical
  by_cases hprov : G4iMProves S
  · rw [forallAx_of_proves c p hprov]
    exact G4iMProves.topR C
  · obtain ⟨l, hl, hmem⟩ := forallAx_of_not_proves_eq_disjList c p hprov
    rw [hl]
    rcases S with ⟨S_ant, S_succ⟩
    dsimp only at hax hprov hl hmem ⊢
    rw [ModalSequent.isG4iMAxiom_iff] at hax
    rcases hax with ⟨q, Γ', hEq⟩ | ⟨Γ', Δ', hΔ, hEq⟩
    · have hA : S_ant + C = .var q ::ₘ Γ' := congrArg ModalSequent.ant hEq
      have hSc : S_succ = {.var q} := congrArg ModalSequent.succ hEq
      have hmemAdd : IntModalFormula.var q ∈ S_ant + C := hA ▸ Multiset.mem_cons_self _ _
      rcases Multiset.mem_add.mp hmemAdd with hS | hC
      · exfalso
        obtain ⟨A', hA'⟩ := Multiset.exists_cons_of_mem hS
        exact hprov (g4iMProves_iff.mpr ⟨by rw [hA', hSc]; exact .ax q A'⟩)
      · have hqFree : p ∉ (IntModalFormula.var q).signedVars c := fun hq ↦
          hfree (IntModalFormula.mem_multisetSignedVars.mpr ⟨.var q, hC, hq⟩)
        have hqMem : IntModalFormula.var q ∈ l :=
          (hmem (.var q)).mpr ⟨hSc ▸ Multiset.mem_singleton_self _, hqFree⟩
        obtain ⟨C', rfl⟩ := Multiset.exists_cons_of_mem hC
        exact G4iMProves.disjListR_mem hqMem (g4iMProves_iff.mpr ⟨.ax q C'⟩)
    · have hA : S_ant + C = .bot ::ₘ Γ' := congrArg ModalSequent.ant hEq
      have hSc : S_succ = Δ' := congrArg ModalSequent.succ hEq
      have hmemAdd : IntModalFormula.bot ∈ S_ant + C := hA ▸ Multiset.mem_cons_self _ _
      rcases Multiset.mem_add.mp hmemAdd with hS | hC
      · exfalso
        obtain ⟨A', hA'⟩ := Multiset.exists_cons_of_mem hS
        exact hprov (g4iMProves_iff.mpr ⟨by rw [hA', hSc]; exact .botL A' Δ' hΔ⟩)
      · obtain ⟨C', rfl⟩ := Multiset.exists_cons_of_mem hC
        exact g4iMProves_iff.mpr ⟨.botL C' _ (by simp)⟩

/-! ### 3. Counterexample to the Conjunction Typo in `aiml22.tex:680` -/

/-- Literal transcription of `aiml22.tex:680` using `conjList` instead of `disjList` for
$\forall^\circ_{\mathrm{at}} p S$. -/
noncomputable def forallAtConj (c : Polarity) (p : P) (S : ModalSequent P) :
    IntModalFormula P :=
  IntModalFormula.conjList
    ((impAtomPairs c p S.ant).map fun ⟨q, ψ⟩ ↦
      (IntModalFormula.var q).and
        ((existsInterp c.dual p (replaceFormula S.ant ((IntModalFormula.var q).imp ψ) ψ)).imp
          (forallInterp c p (seqReplaceAnt S ((IntModalFormula.var q).imp ψ) ψ))))

/-- Counterexample showing that defining $\forall^\circ_{\mathrm{at}} p S$ with `conjList`
(`aiml22.tex:680`) violates condition $(forall1)$ on `S = ⟨0, {.var false}⟩` (`P := Bool`). -/
theorem forallAtConj_not_forall1 :
    ¬ G4iMProves ⟨forallAtConj .pos true (⟨0, {.var false}⟩ : ModalSequent Bool) ::ₘ 0,
        {.var false}⟩ := by
  have himp : impAtomPairs .pos true (0 : Multiset (IntModalFormula Bool)) = [] := by
    rw [impAtomPairs_def]; simp
  have hAt : forallAtConj .pos true (⟨0, {.var false}⟩ : ModalSequent Bool) = .top := by
    simp [forallAtConj, himp]
  rw [hAt]
  intro hprov
  have hcontra : G4iMProves (⟨0, {.var false}⟩ : ModalSequent Bool) :=
    G4iMProves.cut_topL hprov
  obtain ⟨d⟩ := g4iMProves_iff.mp hcontra
  have hcases : ∀ {S : ModalSequent Bool}, G4iMDeriv S →
      S.ant = 0 → S.succ = 0 ∨ S.succ = {.var false} → False := by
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

end AxiomULIP

end

end Papers.arxiv_2208_04607
