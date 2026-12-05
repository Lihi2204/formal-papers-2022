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

public import Papers.arxiv_2208_04607.G3iMwMeta

/-!
# Equivalence Between $\mathbf{G3iM^w}$, $\mathbf{G4iM^w}$, and $\mathbf{G4iM}$

Weakening admissibility for $\mathbf{G4iM^w}$, equivalence between $\mathbf{G3iM^w}$ and
$\mathbf{G4iM^w}$ (`g3iMwProves_iff_g4iMwProves`), structural and cut rules for $\mathbf{G4iM^w}$,
equivalence between $\mathbf{G3iM^w}$ and $\mathbf{G4iM}$ (`g3iMwProves_iff_g4iMProves`,
`imLogic_iff_g4iMProves`), and the structural, invertibility, cut, identity, and list-connective
API for `G4iMProves` under standard Lean axioms over `P : Type u`.

## Main declarations

- `Papers.arxiv_2208_04607.G4iMwDeriv.weakLAux`, `G4iMwDeriv.weakL`, `G4iMwProves.weakL`,
  `G4iMwDeriv.weakRAux`, `G4iMwDeriv.weakR`, `G4iMwProves.weakR`: weakening in
  $\mathbf{G4iM^w}$.
- `Papers.arxiv_2208_04607.g3iMwProves_of_g4iMwProves`, `g4iMwProves_of_g3iMwProves`,
  `g3iMwProves_iff_g4iMwProves`: equivalence $\mathbf{G3iM^w} \leftrightarrow \mathbf{G4iM^w}$.
- `Papers.arxiv_2208_04607.G4iMwProves.weakL_add`, `weakL_mono`, `weakR_of_le`, `contrL`, `cut`,
  `cut_add`, `id_formula`: admissible structural and cut rules in $\mathbf{G4iM^w}$.
- `Papers.arxiv_2208_04607.g4iMwProves_iff_g4iMProves`, `g3iMwProves_iff_g4iMProves`,
  `imLogic_iff_g4iMProves`: equivalence between $\mathbf{G3iM^w}$, $\mathbf{G4iM^w}$,
  $\mathbf{G4iM}$, and $\mathsf{iM}$.
- `Papers.arxiv_2208_04607.G4iMProves.weakL`, `weakLList`, `weakL_add`, `weakL_mono`, `weakR`,
  `weakR_of_le`, `contrL`, `cut`, `cut_add`, `id_formula`, `andL_inv`, `andR_inv_left`,
  `andR_inv_right`, `orL_inv_left`, `orL_inv_right`, `impR_inv`, `impInv`, `conjListR`,
  `conjListL_mem`, `conjListL_of_mem`, `conjListL_add`, `disjListR_mem`, `disjListL`: complete
  API for `G4iMProves`.

## Source correspondence

- `aiml22.tex` (`\label{thmequivalence}`, lines 481–545):
  `g3iMwProves_of_g4iMwProves`, `g4iMwProves_of_g3iMwProves`, and `g3iMwProves_iff_g4iMwProves`.
- `aiml22.tex` (Section 3.1, lines 547–556):
  structural rules and cut for $\mathbf{G4iM^w}$ (`G4iMwProves.contrL`, `cut`, `cut_add`,
  `id_formula`), `g4iMwProves_iff_g4iMProves`, `g3iMwProves_iff_g4iMProves`, and
  `imLogic_iff_g4iMProves`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2208_04607

public section

universe u

section Equivalence
variable {P : Type u}

section Helpers

private def castG3Ant {Γ₁ Γ₂ Δ : Multiset (IntModalFormula P)} (h : Γ₁ = Γ₂)
    (d : G3iMwDeriv ⟨Γ₁, Δ⟩) : G3iMwDeriv ⟨Γ₂, Δ⟩ := h ▸ d

private lemma g3_map {S₁ S₂ : ModalSequent P} (f : G3iMwDeriv S₁ → G3iMwDeriv S₂)
    (h : G3iMwProves S₁) : G3iMwProves S₂ :=
  let ⟨d⟩ := g3iMwProves_iff.mp h; g3iMwProves_iff.mpr ⟨f d⟩

private lemma g3_map₂ {S₁ S₂ S₃ : ModalSequent P}
    (f : G3iMwDeriv S₁ → G3iMwDeriv S₂ → G3iMwDeriv S₃)
    (h₁ : G3iMwProves S₁) (h₂ : G3iMwProves S₂) : G3iMwProves S₃ :=
  let ⟨d₁⟩ := g3iMwProves_iff.mp h₁; let ⟨d₂⟩ := g3iMwProves_iff.mp h₂
  g3iMwProves_iff.mpr ⟨f d₁ d₂⟩

private lemma g4w_map {S₁ S₂ : ModalSequent P} (f : G4iMwDeriv S₁ → G4iMwDeriv S₂)
    (h : G4iMwProves S₁) : G4iMwProves S₂ :=
  let ⟨d⟩ := g4iMwProves_iff.mp h; g4iMwProves_iff.mpr ⟨f d⟩

private lemma g4w_map₂ {S₁ S₂ S₃ : ModalSequent P}
    (f : G4iMwDeriv S₁ → G4iMwDeriv S₂ → G4iMwDeriv S₃)
    (h₁ : G4iMwProves S₁) (h₂ : G4iMwProves S₂) : G4iMwProves S₃ :=
  let ⟨d₁⟩ := g4iMwProves_iff.mp h₁; let ⟨d₂⟩ := g4iMwProves_iff.mp h₂
  g4iMwProves_iff.mpr ⟨f d₁ d₂⟩

private lemma g4_map {S₁ S₂ : ModalSequent P} (f : G4iMDeriv S₁ → G4iMDeriv S₂)
    (h : G4iMProves S₁) : G4iMProves S₂ :=
  let ⟨d⟩ := g4iMProves_iff.mp h; g4iMProves_iff.mpr ⟨f d⟩

private lemma g4_map₂ {S₁ S₂ S₃ : ModalSequent P}
    (f : G4iMDeriv S₁ → G4iMDeriv S₂ → G4iMDeriv S₃)
    (h₁ : G4iMProves S₁) (h₂ : G4iMProves S₂) : G4iMProves S₃ :=
  let ⟨d₁⟩ := g4iMProves_iff.mp h₁; let ⟨d₂⟩ := g4iMProves_iff.mp h₂
  g4iMProves_iff.mpr ⟨f d₁ d₂⟩

private lemma cons_swap₂ (a b c : IntModalFormula P) (Γ : Multiset (IntModalFormula P)) :
    a ::ₘ b ::ₘ c ::ₘ Γ = b ::ₘ c ::ₘ a ::ₘ Γ := by
  rw [Multiset.cons_swap a b]; congr 1; exact Multiset.cons_swap a c Γ

private lemma multiset_cons_eq_cons_ne {α : Type*} {a b : α} {s t : Multiset α}
    (hne : a ≠ b) (h : a ::ₘ s = b ::ₘ t) :
    ∃ s' : Multiset α, s = b ::ₘ s' ∧ t = a ::ₘ s' := by
  have hbs : b ∈ s := by
    rcases Multiset.mem_cons.mp (h ▸ Multiset.mem_cons_self b t) with rfl | hb'
    exacts [(hne rfl).elim, hb']
  obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hbs
  rw [Multiset.cons_swap] at h; exact ⟨s', rfl, (Multiset.cons_inj_right b).mp h.symm⟩

private lemma weightLT_mk {Γ₁ Δ₁ Γ₂ Δ₂ : Multiset (IntModalFormula P)}
    (h : Multiset.IsDershowitzMannaLT (Γ₁ + Δ₁) (Γ₂ + Δ₂)) :
    ModalSequent.WeightLT ⟨Γ₁, Δ₁⟩ ⟨Γ₂, Δ₂⟩ := by
  rw [ModalSequent.weightLT_iff, ModalSequent.formMultiset_mk, ModalSequent.formMultiset_mk]
  exact h

private lemma weightLT_ant_drop (χ : IntModalFormula P) (Γ Δ : Multiset (IntModalFormula P)) :
    ModalSequent.WeightLT ⟨Γ, Δ⟩ ⟨χ ::ₘ Γ, Δ⟩ := by
  refine weightLT_mk ?_
  simpa [Multiset.cons_add] using IntModalFormula.isDershowitzMannaLT_self_cons χ (Γ + Δ)

private lemma weightLT_ant_cons₁ {ψ φ : IntModalFormula P} (Γ Δ : Multiset (IntModalFormula P))
    (h : ψ.weight < φ.weight) : ModalSequent.WeightLT ⟨ψ ::ₘ Γ, Δ⟩ ⟨φ ::ₘ Γ, Δ⟩ := by
  refine weightLT_mk ?_
  simpa [Multiset.cons_add] using IntModalFormula.isDershowitzMannaLT_cons_of_lt (Γ + Δ) h

private lemma weightLT_ant_cons₂ {ψ₁ ψ₂ φ : IntModalFormula P}
    (Γ Δ : Multiset (IntModalFormula P))
    (h₁ : ψ₁.weight < φ.weight) (h₂ : ψ₂.weight < φ.weight) :
    ModalSequent.WeightLT ⟨ψ₁ ::ₘ ψ₂ ::ₘ Γ, Δ⟩ ⟨φ ::ₘ Γ, Δ⟩ := by
  refine weightLT_mk ?_
  simpa [Multiset.cons_add] using IntModalFormula.isDershowitzMannaLT_cons₂_of_lt (Γ + Δ) h₁ h₂

private lemma weightLT_succ_cons₁ {ψ φ : IntModalFormula P} (Γ : Multiset (IntModalFormula P))
    (h : ψ.weight < φ.weight) : ModalSequent.WeightLT ⟨Γ, {ψ}⟩ ⟨Γ, {φ}⟩ := by
  refine weightLT_mk ?_
  rw [add_comm Γ {ψ}, add_comm Γ {φ}, Multiset.singleton_add, Multiset.singleton_add]
  exact IntModalFormula.isDershowitzMannaLT_cons_of_lt Γ h

private lemma weightLT_impR (Γ : Multiset (IntModalFormula P)) (φ ψ : IntModalFormula P) :
    ModalSequent.WeightLT ⟨φ ::ₘ Γ, {ψ}⟩ ⟨Γ, {φ.imp ψ}⟩ := by
  have := IntModalFormula.weight_pos φ; have := IntModalFormula.weight_pos ψ
  refine weightLT_mk ?_
  have hlt := IntModalFormula.isDershowitzMannaLT_cons₂_of_lt Γ (ψ₁ := φ) (ψ₂ := ψ)
    (φ := φ.imp ψ) (by simp; omega) (by simp; omega)
  rwa [add_comm (φ ::ₘ Γ) {ψ}, Multiset.singleton_add, Multiset.cons_swap,
    add_comm Γ {φ.imp ψ}, Multiset.singleton_add]

private lemma weightLT_modalSeq (Γ : Multiset (IntModalFormula P)) (φ ψ : IntModalFormula P) :
    ModalSequent.WeightLT ⟨{φ}, {ψ}⟩ ⟨.box φ ::ₘ Γ, {.box ψ}⟩ := by
  refine weightLT_mk ?_
  have hrep := IntModalFormula.isDershowitzMannaLT_of_replace (X := 0) (Y := φ ::ₘ {ψ})
    (Z := IntModalFormula.box φ ::ₘ IntModalFormula.box ψ ::ₘ Γ) (by simp)
    (fun y hy ↦ by
      rcases Multiset.mem_cons.mp hy with rfl | hy'
      · exact ⟨IntModalFormula.box y, by simp, by simp⟩
      · rw [Multiset.mem_singleton.mp hy']; exact ⟨IntModalFormula.box ψ, by simp, by simp⟩)
  have hL : ({φ} : Multiset (IntModalFormula P)) + {ψ} = 0 + (φ ::ₘ {ψ}) := by
    simp [Multiset.singleton_add]
  have hR : (IntModalFormula.box φ ::ₘ Γ) + {IntModalFormula.box ψ} =
      0 + (IntModalFormula.box φ ::ₘ IntModalFormula.box ψ ::ₘ Γ) := by
    simp only [Multiset.zero_add, Multiset.cons_add]
    rw [add_comm Γ {IntModalFormula.box ψ}, Multiset.singleton_add]
  rwa [hL, hR]

private lemma weightLT_impImpL_left (Γ Δ : Multiset (IntModalFormula P))
    (φ₁ φ₂ ψ : IntModalFormula P) :
    ModalSequent.WeightLT ⟨φ₂.imp ψ ::ₘ Γ, {φ₁.imp φ₂}⟩ ⟨(φ₁.imp φ₂).imp ψ ::ₘ Γ, Δ⟩ := by
  have := IntModalFormula.weight_pos φ₁; have := IntModalFormula.weight_pos φ₂
  have := IntModalFormula.weight_pos ψ
  refine weightLT_mk ?_
  have hrep := IntModalFormula.isDershowitzMannaLT_of_replace (X := Γ)
    (Y := φ₂.imp ψ ::ₘ {φ₁.imp φ₂}) (Z := {(φ₁.imp φ₂).imp ψ} + Δ) (by simp)
    (fun y hy ↦ ⟨(φ₁.imp φ₂).imp ψ, by simp, by
      rcases Multiset.mem_cons.mp hy with rfl | hy'
      · simp; omega
      · rw [Multiset.mem_singleton.mp hy']; simp; omega⟩)
  have hL : (φ₂.imp ψ ::ₘ Γ) + {φ₁.imp φ₂} = Γ + (φ₂.imp ψ ::ₘ {φ₁.imp φ₂}) := by
    rw [Multiset.cons_add, add_comm Γ (φ₂.imp ψ ::ₘ {φ₁.imp φ₂}), Multiset.cons_add,
      add_comm Γ {φ₁.imp φ₂}]
  have hR : ((φ₁.imp φ₂).imp ψ ::ₘ Γ) + Δ = Γ + ({(φ₁.imp φ₂).imp ψ} + Δ) := by
    rw [Multiset.singleton_add, Multiset.cons_add, Multiset.add_cons, add_comm Γ Δ]
  rwa [hL, hR]

private lemma weightLT_impModalL_left (Γ₀ Δ : Multiset (IntModalFormula P))
    (χ φ ψ : IntModalFormula P) :
    ModalSequent.WeightLT ⟨{χ}, {φ}⟩ ⟨.box χ ::ₘ (IntModalFormula.box φ).imp ψ ::ₘ Γ₀, Δ⟩ := by
  have := IntModalFormula.weight_pos φ; have := IntModalFormula.weight_pos ψ
  refine weightLT_mk ?_
  have hrep := IntModalFormula.isDershowitzMannaLT_of_replace (X := 0) (Y := χ ::ₘ {φ})
    (Z := IntModalFormula.box χ ::ₘ (IntModalFormula.box φ).imp ψ ::ₘ (Γ₀ + Δ)) (by simp)
    (fun y hy ↦ by
      rcases Multiset.mem_cons.mp hy with rfl | hy'
      · exact ⟨IntModalFormula.box y, by simp, by simp⟩
      · rw [Multiset.mem_singleton.mp hy']
        exact ⟨(IntModalFormula.box φ).imp ψ, by simp, by simp; omega⟩)
  have hL : ({χ} : Multiset (IntModalFormula P)) + {φ} = 0 + (χ ::ₘ {φ}) := by
    simp [Multiset.singleton_add]
  have hR : (IntModalFormula.box χ ::ₘ (IntModalFormula.box φ).imp ψ ::ₘ Γ₀) + Δ =
      0 + (IntModalFormula.box χ ::ₘ (IntModalFormula.box φ).imp ψ ::ₘ (Γ₀ + Δ)) := by
    simp [Multiset.cons_add]
  rwa [hL, hR]

end Helpers

/-! ### 1. Weakening Admissibility in $\mathbf{G4iM^w}$ -/

/-- Left weakening helper on arbitrary sequents `S` for $\mathbf{G4iM^w}$ derivations. -/
def G4iMwDeriv.weakLAux (χ : IntModalFormula P) :
    {S : ModalSequent P} → G4iMwDeriv S → G4iMwDeriv ⟨χ ::ₘ S.ant, S.succ⟩
  | _, .ax p Γ' => Multiset.cons_swap χ (.var p) Γ' ▸ .ax p (χ ::ₘ Γ')
  | _, .botL Γ' Δ' hΔ => Multiset.cons_swap χ .bot Γ' ▸ .botL (χ ::ₘ Γ') Δ' hΔ
  | _, .andL (φ := φ) (ψ := ψ) d =>
    Multiset.cons_swap χ (φ.and ψ) _ ▸ .andL (cons_swap₂ χ φ ψ _ ▸ G4iMwDeriv.weakLAux χ d)
  | _, .andR d₁ d₂ => .andR (G4iMwDeriv.weakLAux χ d₁) (G4iMwDeriv.weakLAux χ d₂)
  | _, .orL (φ := φ) (ψ := ψ) d₁ d₂ =>
    Multiset.cons_swap χ (φ.or ψ) _ ▸
      .orL (Multiset.cons_swap χ φ _ ▸ G4iMwDeriv.weakLAux χ d₁)
        (Multiset.cons_swap χ ψ _ ▸ G4iMwDeriv.weakLAux χ d₂)
  | _, .orR₀ φ ψ d => .orR₀ φ ψ (G4iMwDeriv.weakLAux χ d)
  | _, .orR₁ φ ψ d => .orR₁ φ ψ (G4iMwDeriv.weakLAux χ d)
  | _, .impAtomL p (ψ := ψ) d =>
    (cons_swap₂ χ (.var p) ((IntModalFormula.var p).imp ψ) _).symm ▸
      .impAtomL p (cons_swap₂ χ (.var p) ψ _ ▸ G4iMwDeriv.weakLAux χ d)
  | _, .impAndL (φ₁ := φ₁) (φ₂ := φ₂) (ψ := ψ) d =>
    Multiset.cons_swap χ ((φ₁.and φ₂).imp ψ) _ ▸
      .impAndL (Multiset.cons_swap χ (φ₁.imp (φ₂.imp ψ)) _ ▸ G4iMwDeriv.weakLAux χ d)
  | _, .impOrL (φ₁ := φ₁) (φ₂ := φ₂) (ψ := ψ) d =>
    Multiset.cons_swap χ ((φ₁.or φ₂).imp ψ) _ ▸
      .impOrL (cons_swap₂ χ (φ₁.imp ψ) (φ₂.imp ψ) _ ▸ G4iMwDeriv.weakLAux χ d)
  | _, .impR (φ := φ) d => .impR (Multiset.cons_swap χ φ _ ▸ G4iMwDeriv.weakLAux χ d)
  | _, .impImpL (φ₁ := φ₁) (φ₂ := φ₂) (ψ := ψ) d₁ d₂ =>
    Multiset.cons_swap χ ((φ₁.imp φ₂).imp ψ) _ ▸
      .impImpL (Multiset.cons_swap χ (φ₂.imp ψ) _ ▸ G4iMwDeriv.weakLAux χ d₁)
        (Multiset.cons_swap χ ψ _ ▸ G4iMwDeriv.weakLAux χ d₂)
  | _, .modalSeq Γ' (φ := φ) d =>
    Multiset.cons_swap χ (.box φ) Γ' ▸ .modalSeq (χ ::ₘ Γ') d
  | _, .impModalL (φ := φ) (ψ := ψ) (θ := θ) d₁ d₂ =>
    (cons_swap₂ χ (.box φ) ((IntModalFormula.box ψ).imp θ) _).symm ▸
      .impModalL d₁ (cons_swap₂ χ (.box φ) θ _ ▸ G4iMwDeriv.weakLAux χ d₂)

/-- Explicit left weakening transformation on $\mathbf{G4iM^w}$ derivations. -/
def G4iMwDeriv.weakL {Γ Δ : Multiset (IntModalFormula P)} (χ : IntModalFormula P)
    (d : G4iMwDeriv ⟨Γ, Δ⟩) : G4iMwDeriv ⟨χ ::ₘ Γ, Δ⟩ := d.weakLAux χ

/-- Left weakening admissibility for $\mathbf{G4iM^w}$ provability. -/
theorem G4iMwProves.weakL {Γ Δ : Multiset (IntModalFormula P)} (χ : IntModalFormula P)
    (h : G4iMwProves ⟨Γ, Δ⟩) : G4iMwProves ⟨χ ::ₘ Γ, Δ⟩ := g4w_map (.weakL χ) h

/-- Right weakening helper from any $\mathbf{G4iM^w}$ derivation with empty succedent. -/
def G4iMwDeriv.weakRAux (χ : IntModalFormula P) :
    {S : ModalSequent P} → G4iMwDeriv S → S.succ = 0 → G4iMwDeriv ⟨S.ant, {χ}⟩
  | _, .ax _ _, h0 | _, .andR _ _, h0 | _, .orR₀ _ _ _, h0 | _, .orR₁ _ _ _, h0
  | _, .impR _, h0 | _, .modalSeq _ _, h0 => False.elim (by simp at h0)
  | _, .botL Γ' _ _, _ => .botL Γ' {χ} (by simp)
  | _, .andL d, h0 => .andL (G4iMwDeriv.weakRAux χ d h0)
  | _, .orL d₁ d₂, h0 => .orL (G4iMwDeriv.weakRAux χ d₁ h0) (G4iMwDeriv.weakRAux χ d₂ h0)
  | _, .impAtomL p d, h0 => .impAtomL p (G4iMwDeriv.weakRAux χ d h0)
  | _, .impAndL d, h0 => .impAndL (G4iMwDeriv.weakRAux χ d h0)
  | _, .impOrL d, h0 => .impOrL (G4iMwDeriv.weakRAux χ d h0)
  | _, .impImpL d₁ d₂, h0 => .impImpL d₁ (G4iMwDeriv.weakRAux χ d₂ h0)
  | _, .impModalL d₁ d₂, h0 => .impModalL d₁ (G4iMwDeriv.weakRAux χ d₂ h0)

/-- Explicit right weakening transformation on $\mathbf{G4iM^w}$ derivations. -/
def G4iMwDeriv.weakR {Γ : Multiset (IntModalFormula P)} (χ : IntModalFormula P)
    (d : G4iMwDeriv ⟨Γ, 0⟩) : G4iMwDeriv ⟨Γ, {χ}⟩ := d.weakRAux χ rfl

/-- Right weakening admissibility for $\mathbf{G4iM^w}$ provability. -/
theorem G4iMwProves.weakR {Γ : Multiset (IntModalFormula P)} (χ : IntModalFormula P)
    (h : G4iMwProves ⟨Γ, 0⟩) : G4iMwProves ⟨Γ, {χ}⟩ := g4w_map (.weakR χ) h

/-- Additive multiset left weakening in $\mathbf{G4iM^w}$. -/
theorem G4iMwProves.weakL_add (Γ₁ : Multiset (IntModalFormula P))
    {Γ₂ Δ : Multiset (IntModalFormula P)} (h : G4iMwProves ⟨Γ₂, Δ⟩) :
    G4iMwProves ⟨Γ₁ + Γ₂, Δ⟩ := by
  induction Γ₁ using Multiset.induction_on with
  | empty => simpa using h
  | @cons χ Γ₁ ih => rw [Multiset.cons_add]; exact ih.weakL χ

/-- Monotonicity of $\mathbf{G4iM^w}$ provability under antecedent inclusion. -/
theorem G4iMwProves.weakL_mono {Γ₁ Γ₂ Δ : Multiset (IntModalFormula P)} (hle : Γ₁ ≤ Γ₂)
    (h : G4iMwProves ⟨Γ₁, Δ⟩) : G4iMwProves ⟨Γ₂, Δ⟩ := by
  obtain ⟨Γ', rfl⟩ := Multiset.le_iff_exists_add.mp hle
  rw [add_comm]
  exact h.weakL_add Γ'

/-- Monotonicity of $\mathbf{G4iM^w}$ provability under single-conclusion succedent inclusion. -/
theorem G4iMwProves.weakR_of_le {Γ Δ₁ Δ₂ : Multiset (IntModalFormula P)} (hle : Δ₁ ≤ Δ₂)
    (hcard : Δ₂.card ≤ 1) (h : G4iMwProves ⟨Γ, Δ₁⟩) : G4iMwProves ⟨Γ, Δ₂⟩ := by
  obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.mp hle
  rw [Multiset.card_add] at hcard
  rcases Nat.eq_zero_or_pos R.card with hR0 | hRpos
  · obtain rfl := Multiset.card_eq_zero.mp hR0; simpa using h
  · have hΔ1 : Δ₁.card = 0 := by omega
    obtain rfl := Multiset.card_eq_zero.mp hΔ1
    have hR1 : R.card = 1 := by omega
    obtain ⟨χ, rfl⟩ := Multiset.card_eq_one.mp hR1
    simpa using h.weakR χ

/-! ### 2. Equivalence $\mathbf{G3iM^w} \leftrightarrow \mathbf{G4iM^w}$ -/

private def g3iMwDeriv_impAnd_bridge (Γ : Multiset (IntModalFormula P))
    (φ₁ φ₂ ψ : IntModalFormula P) :
    G3iMwDeriv ⟨(φ₁.and φ₂).imp ψ ::ₘ Γ, {φ₁.imp (φ₂.imp ψ)}⟩ :=
  .impR (.impR (castG3Ant (cons_swap₂ ((φ₁.and φ₂).imp ψ) φ₂ φ₁ Γ)
    (.impL
      (.andR (castG3Ant (cons_swap₂ φ₁ ((φ₁.and φ₂).imp ψ) φ₂ Γ) (G3iMwDeriv.idFormula φ₁ _))
        (castG3Ant (Multiset.cons_swap φ₂ ((φ₁.and φ₂).imp ψ) _) (G3iMwDeriv.idFormula φ₂ _)))
      (G3iMwDeriv.idFormula ψ _))))

private def g3iMwDeriv_impOr_left_bridge (Γ : Multiset (IntModalFormula P))
    (φ₁ φ₂ ψ : IntModalFormula P) :
    G3iMwDeriv ⟨(φ₁.or φ₂).imp ψ ::ₘ Γ, {φ₁.imp ψ}⟩ :=
  .impR (castG3Ant (Multiset.cons_swap ((φ₁.or φ₂).imp ψ) φ₁ Γ)
    (.impL (castG3Ant (Multiset.cons_swap φ₁ ((φ₁.or φ₂).imp ψ) Γ)
      (.orR₀ φ₁ φ₂ (G3iMwDeriv.idFormula φ₁ _)))
      (G3iMwDeriv.idFormula ψ _)))

private def g3iMwDeriv_impOr_right_bridge (Γ : Multiset (IntModalFormula P))
    (φ₁ φ₂ ψ : IntModalFormula P) :
    G3iMwDeriv ⟨(φ₁.or φ₂).imp ψ ::ₘ Γ, {φ₂.imp ψ}⟩ :=
  .impR (castG3Ant (Multiset.cons_swap ((φ₁.or φ₂).imp ψ) φ₂ Γ)
    (.impL (castG3Ant (Multiset.cons_swap φ₂ ((φ₁.or φ₂).imp ψ) Γ)
      (.orR₁ φ₁ φ₂ (G3iMwDeriv.idFormula φ₂ _)))
      (G3iMwDeriv.idFormula ψ _)))

private def g3iMwDeriv_impImp_bridge (Γ : Multiset (IntModalFormula P))
    (φ₁ φ₂ ψ : IntModalFormula P) :
    G3iMwDeriv ⟨(φ₁.imp φ₂).imp ψ ::ₘ Γ, {φ₂.imp ψ}⟩ :=
  .impR (castG3Ant (Multiset.cons_swap ((φ₁.imp φ₂).imp ψ) φ₂ Γ)
    (.impL (castG3Ant (Multiset.cons_swap φ₂ ((φ₁.imp φ₂).imp ψ) Γ)
      (.impR (castG3Ant (Multiset.cons_swap φ₂ φ₁ _) (G3iMwDeriv.idFormula φ₂ _))))
      (G3iMwDeriv.idFormula ψ _)))

/-- Soundness of $\mathbf{G4iM^w}$ in $\mathbf{G3iM^w}$ (structural recursion on
`G4iMwDeriv`). -/
theorem g3iMwProves_of_g4iMwProves {S : ModalSequent P} (h : G4iMwProves S) :
    G3iMwProves S := by
  obtain ⟨d⟩ := g4iMwProves_iff.mp h
  clear h
  induction d with
  | ax p Γ => exact g3iMwProves_iff.mpr ⟨.ax p Γ⟩
  | botL Γ Δ hΔ => exact g3iMwProves_iff.mpr ⟨.botL Γ Δ hΔ⟩
  | andL _ ih => exact g3_map .andL ih
  | andR _ _ ih₁ ih₂ => exact g3_map₂ .andR ih₁ ih₂
  | orL _ _ ih₁ ih₂ => exact g3_map₂ .orL ih₁ ih₂
  | orR₀ φ ψ _ ih => exact g3_map (.orR₀ φ ψ) ih
  | orR₁ φ ψ _ ih => exact g3_map (.orR₁ φ ψ) ih
  | @impAtomL p Γ Δ ψ _ ih =>
    rw [Multiset.cons_swap (.var p) ((IntModalFormula.var p).imp ψ) Γ]
    exact g3_map₂ .impL
      (g3iMwProves_iff.mpr ⟨castG3Ant (Multiset.cons_swap _ _ Γ) (.ax p _)⟩)
      (by rwa [Multiset.cons_swap])
  | @impAndL Γ Δ φ₁ φ₂ ψ _ ih =>
    have h₁ : G3iMwProves ⟨(φ₁.and φ₂).imp ψ ::ₘ Γ, {φ₁.imp (φ₂.imp ψ)}⟩ :=
      g3iMwProves_iff.mpr ⟨g3iMwDeriv_impAnd_bridge Γ φ₁ φ₂ ψ⟩
    have h₂ : G3iMwProves ⟨φ₁.imp (φ₂.imp ψ) ::ₘ (φ₁.and φ₂).imp ψ ::ₘ Γ, Δ⟩ := by
      rw [Multiset.cons_swap]; exact ih.weakL ((φ₁.and φ₂).imp ψ)
    exact G3iMwProves.cut h₁ h₂
  | @impOrL Γ Δ φ₁ φ₂ ψ _ ih =>
    have h₁ : G3iMwProves ⟨φ₂.imp ψ ::ₘ (φ₁.or φ₂).imp ψ ::ₘ Γ, {φ₁.imp ψ}⟩ :=
      (g3iMwProves_iff.mpr ⟨g3iMwDeriv_impOr_left_bridge Γ φ₁ φ₂ ψ⟩).weakL (φ₂.imp ψ)
    have h₂ : G3iMwProves ⟨(φ₁.or φ₂).imp ψ ::ₘ Γ, {φ₂.imp ψ}⟩ :=
      g3iMwProves_iff.mpr ⟨g3iMwDeriv_impOr_right_bridge Γ φ₁ φ₂ ψ⟩
    have h₃ : G3iMwProves ⟨φ₁.imp ψ ::ₘ φ₂.imp ψ ::ₘ (φ₁.or φ₂).imp ψ ::ₘ Γ, Δ⟩ := by
      rw [← cons_swap₂]; exact ih.weakL ((φ₁.or φ₂).imp ψ)
    exact G3iMwProves.cut h₂ (G3iMwProves.cut h₁ h₃)
  | impR _ ih => exact g3_map .impR ih
  | @impImpL Γ Δ φ₁ φ₂ ψ _ _ ih₁ ih₂ =>
    have hL₁ : G3iMwProves ⟨(φ₁.imp φ₂).imp ψ ::ₘ Γ, {φ₂.imp ψ}⟩ :=
      g3iMwProves_iff.mpr ⟨g3iMwDeriv_impImp_bridge Γ φ₁ φ₂ ψ⟩
    have hL₂ : G3iMwProves ⟨φ₂.imp ψ ::ₘ (φ₁.imp φ₂).imp ψ ::ₘ Γ, {φ₁.imp φ₂}⟩ := by
      rw [Multiset.cons_swap]; exact ih₁.weakL ((φ₁.imp φ₂).imp ψ)
    exact g3_map₂ .impL (G3iMwProves.cut hL₁ hL₂) ih₂
  | modalSeq Γ _ ih => exact g3_map (.modalSeq Γ) ih
  | @impModalL Γ Δ φ ψ θ _ _ ih₁ ih₂ =>
    rw [Multiset.cons_swap (.box φ) ((IntModalFormula.box ψ).imp θ) Γ]
    have hL : G3iMwProves ⟨(IntModalFormula.box ψ).imp θ ::ₘ .box φ ::ₘ Γ, {.box ψ}⟩ := by
      rw [Multiset.cons_swap]; exact g3_map (.modalSeq _) ih₁
    exact g3_map₂ .impL hL (by rwa [Multiset.cons_swap])

private def g3iMwDeriv_curry_bridge (Γ : Multiset (IntModalFormula P))
    (φ₁ φ₂ ψ : IntModalFormula P) :
    G3iMwDeriv ⟨φ₁.imp (φ₂.imp ψ) ::ₘ Γ, {(φ₁.and φ₂).imp ψ}⟩ :=
  .impR (.andL (castG3Ant (cons_swap₂ (φ₁.imp (φ₂.imp ψ)) φ₁ φ₂ Γ)
    (.impL (castG3Ant (Multiset.cons_swap φ₁ (φ₁.imp (φ₂.imp ψ)) (φ₂ ::ₘ Γ))
      (G3iMwDeriv.idFormula φ₁ _))
      (castG3Ant (congrArg (φ₂.imp ψ ::ₘ ·) (Multiset.cons_swap φ₂ φ₁ Γ))
        (.impL (castG3Ant (Multiset.cons_swap φ₂ (φ₂.imp ψ) (φ₁ ::ₘ Γ))
          (G3iMwDeriv.idFormula φ₂ _))
          (G3iMwDeriv.idFormula ψ _))))))

private def g3iMwDeriv_orSplit_bridge (Γ : Multiset (IntModalFormula P))
    (φ₁ φ₂ ψ : IntModalFormula P) :
    G3iMwDeriv ⟨φ₁.imp ψ ::ₘ φ₂.imp ψ ::ₘ Γ, {(φ₁.or φ₂).imp ψ}⟩ :=
  .impR (.orL
    (castG3Ant (Multiset.cons_swap (φ₁.imp ψ) φ₁ (φ₂.imp ψ ::ₘ Γ))
      (.impL (castG3Ant (Multiset.cons_swap φ₁ (φ₁.imp ψ) (φ₂.imp ψ ::ₘ Γ))
        (G3iMwDeriv.idFormula φ₁ _))
        (G3iMwDeriv.idFormula ψ _)))
    (castG3Ant (cons_swap₂ (φ₂.imp ψ) φ₂ (φ₁.imp ψ) Γ)
      (.impL (castG3Ant (Multiset.cons_swap φ₂ (φ₂.imp ψ) (φ₁.imp ψ ::ₘ Γ))
        (G3iMwDeriv.idFormula φ₂ _))
        (G3iMwDeriv.idFormula ψ _))))

private def g3iMwDeriv_impImp_rev_bridge (Γ : Multiset (IntModalFormula P))
    (φ₁ φ₂ ψ : IntModalFormula P) :
    G3iMwDeriv ⟨φ₂.imp ψ ::ₘ φ₁ ::ₘ Γ, {(φ₁.imp φ₂).imp ψ}⟩ :=
  .impR (castG3Ant (Multiset.cons_swap (φ₂.imp ψ) (φ₁.imp φ₂) (φ₁ ::ₘ Γ))
    (.impL (castG3Ant (Multiset.cons_swap (φ₁.imp φ₂) (φ₂.imp ψ) (φ₁ ::ₘ Γ))
      (.impL (castG3Ant (cons_swap₂ φ₁ (φ₁.imp φ₂) (φ₂.imp ψ) Γ) (G3iMwDeriv.idFormula φ₁ _))
        (G3iMwDeriv.idFormula φ₂ _)))
      (G3iMwDeriv.idFormula ψ _)))

/-- Completeness of $\mathbf{G4iM^w}$ with respect to $\mathbf{G3iM^w}$ by well-founded
induction on `ModalSequent.WeightLT`. -/
theorem g4iMwProves_of_g3iMwProves {S : ModalSequent P} (h : G3iMwProves S) :
    G4iMwProves S := by
  classical
  induction S using ModalSequent.wellFounded_weightLT.induction with
  | h S ih =>
    rcases S with ⟨Γ, Δ⟩
    obtain ⟨d⟩ := g3iMwProves_iff.mp h
    by_cases hIrr : (⟨Γ, Δ⟩ : ModalSequent P).IsIrreducible
    · obtain ⟨d', hSens, hStrict⟩ := G3iMwDeriv.exists_sensible_strict_of_irreducible hIrr d
      cases d' with
      | ax p Γ₀ => exact g4iMwProves_iff.mpr ⟨.ax p Γ₀⟩
      | botL Γ₀ _ hΔ => exact g4iMwProves_iff.mpr ⟨.botL Γ₀ Δ hΔ⟩
      | @andL Γ₀ _ φ ψ _ =>
        exact ((ModalSequent.isIrreducible_iff.mp hIrr).1 φ ψ (by simp)).elim
      | @orL Γ₀ _ φ ψ _ _ =>
        exact ((ModalSequent.isIrreducible_iff.mp hIrr).2.1 φ ψ (by simp)).elim
      | @andR _ φ ψ d₁ d₂ =>
        have hψ := IntModalFormula.weight_pos ψ
        have hφ := IntModalFormula.weight_pos φ
        have h₁ := ih ⟨Γ, {φ}⟩ (weightLT_succ_cons₁ Γ (by simp; omega))
          (g3iMwProves_iff.mpr ⟨d₁⟩)
        have h₂ := ih ⟨Γ, {ψ}⟩ (weightLT_succ_cons₁ Γ (by simp; omega))
          (g3iMwProves_iff.mpr ⟨d₂⟩)
        exact g4w_map₂ .andR h₁ h₂
      | @orR₀ _ φ ψ d₀ =>
        have hψ := IntModalFormula.weight_pos ψ
        have h₀ := ih ⟨Γ, {φ}⟩ (weightLT_succ_cons₁ Γ (by simp; omega))
          (g3iMwProves_iff.mpr ⟨d₀⟩)
        exact g4w_map (.orR₀ φ ψ) h₀
      | @orR₁ _ φ ψ d₀ =>
        have hφ := IntModalFormula.weight_pos φ
        have h₀ := ih ⟨Γ, {ψ}⟩ (weightLT_succ_cons₁ Γ (by simp; omega))
          (g3iMwProves_iff.mpr ⟨d₀⟩)
        exact g4w_map (.orR₁ φ ψ) h₀
      | @impR _ φ ψ d₀ =>
        exact g4w_map .impR (ih ⟨φ ::ₘ Γ, {ψ}⟩ (weightLT_impR Γ φ ψ) (g3iMwProves_iff.mpr ⟨d₀⟩))
      | @modalSeq Γ₀ φ ψ d₀ =>
        exact g4w_map (.modalSeq Γ₀)
          (ih ⟨{φ}, {ψ}⟩ (weightLT_modalSeq Γ₀ φ ψ) (g3iMwProves_iff.mpr ⟨d₀⟩))
      | @impL Γ₀ _ γ ψ d₁ d₂ =>
        have hNoVar := (G3iMwDeriv.isSensible_impL d₁ d₂).mp hSens
        cases γ with
        | var p => exact (hNoVar p rfl).elim
        | bot =>
          have hcut : G3iMwProves ⟨Γ₀, Δ⟩ :=
            G3iMwProves.cut (g3iMwProves_iff.mpr ⟨.impR (.botL Γ₀ {ψ} (by simp))⟩)
              (g3iMwProves_iff.mpr ⟨.impL d₁ d₂⟩)
          exact (ih ⟨Γ₀, Δ⟩ (weightLT_ant_drop _ Γ₀ Δ) hcut).weakL (IntModalFormula.bot.imp ψ)
        | and φ₁ φ₂ =>
          have h₁ : G3iMwProves ⟨φ₁.imp (φ₂.imp ψ) ::ₘ Γ₀, {(φ₁.and φ₂).imp ψ}⟩ :=
            g3iMwProves_iff.mpr ⟨g3iMwDeriv_curry_bridge Γ₀ φ₁ φ₂ ψ⟩
          have h₂ : G3iMwProves ⟨(φ₁.and φ₂).imp ψ ::ₘ φ₁.imp (φ₂.imp ψ) ::ₘ Γ₀, Δ⟩ := by
            rw [Multiset.cons_swap]
            exact (g3iMwProves_iff.mpr ⟨.impL d₁ d₂⟩).weakL (φ₁.imp (φ₂.imp ψ))
          have hcut := G3iMwProves.cut h₁ h₂
          have hlt := weightLT_ant_cons₁ Γ₀ Δ (ψ := φ₁.imp (φ₂.imp ψ))
            (φ := (φ₁.and φ₂).imp ψ) (by simp; omega)
          exact g4w_map .impAndL (ih ⟨φ₁.imp (φ₂.imp ψ) ::ₘ Γ₀, Δ⟩ hlt hcut)
        | or φ₁ φ₂ =>
          have h₁ : G3iMwProves ⟨φ₁.imp ψ ::ₘ φ₂.imp ψ ::ₘ Γ₀, {(φ₁.or φ₂).imp ψ}⟩ :=
            g3iMwProves_iff.mpr ⟨g3iMwDeriv_orSplit_bridge Γ₀ φ₁ φ₂ ψ⟩
          have h₂ : G3iMwProves ⟨(φ₁.or φ₂).imp ψ ::ₘ φ₁.imp ψ ::ₘ φ₂.imp ψ ::ₘ Γ₀, Δ⟩ := by
            rw [cons_swap₂ ((φ₁.or φ₂).imp ψ) (φ₁.imp ψ) (φ₂.imp ψ) Γ₀]
            exact ((g3iMwProves_iff.mpr ⟨.impL d₁ d₂⟩).weakL (φ₂.imp ψ)).weakL (φ₁.imp ψ)
          have hcut := G3iMwProves.cut h₁ h₂
          have hφ₁ := IntModalFormula.weight_pos φ₁
          have hφ₂ := IntModalFormula.weight_pos φ₂
          have hlt := weightLT_ant_cons₂ Γ₀ Δ (ψ₁ := φ₁.imp ψ) (ψ₂ := φ₂.imp ψ)
            (φ := (φ₁.or φ₂).imp ψ) (by simp; omega) (by simp; omega)
          exact g4w_map .impOrL (ih ⟨φ₁.imp ψ ::ₘ φ₂.imp ψ ::ₘ Γ₀, Δ⟩ hlt hcut)
        | imp φ₁ φ₂ =>
          have hinv : G3iMwProves ⟨(φ₁.imp φ₂).imp ψ ::ₘ φ₂.imp ψ ::ₘ φ₁ ::ₘ Γ₀, {φ₂}⟩ := by
            have h1 := (g3iMwProves_iff.mpr ⟨d₁⟩).impR_inv
            rw [Multiset.cons_swap] at h1
            have h1' := h1.weakL (φ₂.imp ψ)
            rwa [Multiset.cons_swap] at h1'
          have hbr : G3iMwProves ⟨φ₂.imp ψ ::ₘ φ₁ ::ₘ Γ₀, {(φ₁.imp φ₂).imp ψ}⟩ :=
            g3iMwProves_iff.mpr ⟨g3iMwDeriv_impImp_rev_bridge Γ₀ φ₁ φ₂ ψ⟩
          have hleft : G3iMwProves ⟨φ₂.imp ψ ::ₘ Γ₀, {φ₁.imp φ₂}⟩ := by
            refine g3_map .impR ?_
            rw [Multiset.cons_swap]
            exact G3iMwProves.cut hbr hinv
          have h₁ := ih ⟨φ₂.imp ψ ::ₘ Γ₀, {φ₁.imp φ₂}⟩ (weightLT_impImpL_left Γ₀ Δ φ₁ φ₂ ψ)
            hleft
          have hφ₁ := IntModalFormula.weight_pos φ₁
          have hφ₂ := IntModalFormula.weight_pos φ₂
          have h₂ := ih ⟨ψ ::ₘ Γ₀, Δ⟩ (weightLT_ant_cons₁ Γ₀ Δ (ψ := ψ)
            (φ := (φ₁.imp φ₂).imp ψ) (by simp; omega)) (g3iMwProves_iff.mpr ⟨d₂⟩)
          exact g4w_map₂ .impImpL h₁ h₂
        | box φ =>
          have hd₁Ax : d₁.IsAxOrModal := (G3iMwDeriv.isStrict_impL_box d₁ d₂).mp hStrict
          obtain ⟨Γ', χ, hEq, ⟨d₀⟩⟩ :=
            G3iMwDeriv.exists_modalSeq_of_isAxOrModal_succ_box hd₁Ax
          obtain ⟨Γ₁, rfl, _⟩ := multiset_cons_eq_cons_ne (by nofun) hEq
          have hlt₁ : ModalSequent.WeightLT ⟨{χ}, {φ}⟩
              ⟨(IntModalFormula.box φ).imp ψ ::ₘ .box χ ::ₘ Γ₁, Δ⟩ := by
            rw [Multiset.cons_swap]
            exact weightLT_impModalL_left Γ₁ Δ χ φ ψ
          have h₁ := ih ⟨{χ}, {φ}⟩ hlt₁ (g3iMwProves_iff.mpr ⟨d₀⟩)
          have hlt₂ : ModalSequent.WeightLT ⟨.box χ ::ₘ ψ ::ₘ Γ₁, Δ⟩
              ⟨(IntModalFormula.box φ).imp ψ ::ₘ .box χ ::ₘ Γ₁, Δ⟩ := by
            rw [Multiset.cons_swap (.box χ) ψ Γ₁]
            exact weightLT_ant_cons₁ (.box χ ::ₘ Γ₁) Δ
              (by have := IntModalFormula.weight_pos φ; simp; omega)
          have h₂' : G3iMwProves ⟨.box χ ::ₘ ψ ::ₘ Γ₁, Δ⟩ := by
            rw [Multiset.cons_swap]; exact g3iMwProves_iff.mpr ⟨d₂⟩
          have h₂ := ih ⟨.box χ ::ₘ ψ ::ₘ Γ₁, Δ⟩ hlt₂ h₂'
          rw [Multiset.cons_swap ((IntModalFormula.box φ).imp ψ) (.box χ) Γ₁]
          exact g4w_map₂ .impModalL h₁ h₂
    · rw [ModalSequent.isIrreducible_iff] at hIrr
      simp only [not_and, not_forall, not_not] at hIrr
      by_cases hAnd : ∃ φ ψ : IntModalFormula P, φ.and ψ ∈ Γ
      · obtain ⟨φ, ψ, hmem⟩ := hAnd
        obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hmem
        have hlt := weightLT_ant_cons₂ Γ' Δ (ψ₁ := φ) (ψ₂ := ψ) (φ := φ.and ψ)
          (by have := IntModalFormula.weight_pos ψ; simp; omega)
          (by have := IntModalFormula.weight_pos φ; simp; omega)
        exact g4w_map .andL (ih ⟨φ ::ₘ ψ ::ₘ Γ', Δ⟩ hlt (g3iMwProves_iff.mpr ⟨d⟩).andL_inv)
      · by_cases hOr : ∃ φ ψ : IntModalFormula P, φ.or ψ ∈ Γ
        · obtain ⟨φ, ψ, hmem⟩ := hOr
          obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hmem
          have h₁ := ih ⟨φ ::ₘ Γ', Δ⟩ (weightLT_ant_cons₁ Γ' Δ
            (by have := IntModalFormula.weight_pos ψ; simp; omega))
            (g3iMwProves_iff.mpr ⟨d⟩).orL_inv_left
          have h₂ := ih ⟨ψ ::ₘ Γ', Δ⟩ (weightLT_ant_cons₁ Γ' Δ
            (by have := IntModalFormula.weight_pos φ; simp; omega))
            (g3iMwProves_iff.mpr ⟨d⟩).orL_inv_right
          exact g4w_map₂ .orL h₁ h₂
        · by_cases hBot : IntModalFormula.bot ∈ Γ
          · obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hBot
            exact g4iMwProves_iff.mpr ⟨.botL Γ' Δ (by simpa using d.isSingleConclusion)⟩
          · obtain ⟨p, ψ, hp, himp⟩ := hIrr (by simpa using hAnd) (by simpa using hOr) hBot
            obtain ⟨Γ₁, rfl⟩ := Multiset.exists_cons_of_mem hp
            have himp₁ : (IntModalFormula.var p).imp ψ ∈ Γ₁ :=
              (Multiset.mem_cons.mp himp).resolve_left (by nofun)
            obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem himp₁
            have hinv : G3iMwProves ⟨.var p ::ₘ ψ ::ₘ Γ', Δ⟩ := by
              rw [Multiset.cons_swap]
              exact (by rwa [Multiset.cons_swap] :
                G3iMwProves ⟨(IntModalFormula.var p).imp ψ ::ₘ .var p ::ₘ Γ', Δ⟩).impInv
            have hlt : ModalSequent.WeightLT ⟨.var p ::ₘ ψ ::ₘ Γ', Δ⟩
                ⟨.var p ::ₘ (IntModalFormula.var p).imp ψ ::ₘ Γ', Δ⟩ := by
              rw [Multiset.cons_swap (.var p) ψ Γ',
                Multiset.cons_swap (.var p) ((IntModalFormula.var p).imp ψ) Γ']
              exact weightLT_ant_cons₁ (.var p ::ₘ Γ') Δ (by simp; omega)
            exact g4w_map (.impAtomL p) (ih ⟨.var p ::ₘ ψ ::ₘ Γ', Δ⟩ hlt hinv)

/-- Equivalence between $\mathbf{G3iM^w}$ and $\mathbf{G4iM^w}$: both calculi derive the exact
same sequents. -/
theorem g3iMwProves_iff_g4iMwProves (S : ModalSequent P) :
    G3iMwProves S ↔ G4iMwProves S :=
  ⟨g4iMwProves_of_g3iMwProves, g3iMwProves_of_g4iMwProves⟩

/-! ### 3. Structural Rules and Cut for $\mathbf{G4iM^w}$ -/

/-- Left contraction admissibility for $\mathbf{G4iM^w}$ provability. -/
theorem G4iMwProves.contrL {Γ Δ : Multiset (IntModalFormula P)} (φ : IntModalFormula P)
    (h : G4iMwProves ⟨φ ::ₘ φ ::ₘ Γ, Δ⟩) : G4iMwProves ⟨φ ::ₘ Γ, Δ⟩ :=
  (g3iMwProves_iff_g4iMwProves _).mp (((g3iMwProves_iff_g4iMwProves _).mpr h).contrL φ)

/-- Cut admissibility for $\mathbf{G4iM^w}$ provability. -/
theorem G4iMwProves.cut {Γ Δ : Multiset (IntModalFormula P)} {φ : IntModalFormula P}
    (h₁ : G4iMwProves ⟨Γ, {φ}⟩) (h₂ : G4iMwProves ⟨φ ::ₘ Γ, Δ⟩) : G4iMwProves ⟨Γ, Δ⟩ :=
  (g3iMwProves_iff_g4iMwProves _).mp
    (G3iMwProves.cut ((g3iMwProves_iff_g4iMwProves _).mpr h₁)
      ((g3iMwProves_iff_g4iMwProves _).mpr h₂))

/-- Multiplicative context-merging cut rule in $\mathbf{G4iM^w}$. -/
theorem G4iMwProves.cut_add {Γ₁ Γ₂ Δ : Multiset (IntModalFormula P)} {φ : IntModalFormula P}
    (h₁ : G4iMwProves ⟨Γ₁, {φ}⟩) (h₂ : G4iMwProves ⟨φ ::ₘ Γ₂, Δ⟩) :
    G4iMwProves ⟨Γ₁ + Γ₂, Δ⟩ :=
  G4iMwProves.cut (h₁.weakL_mono (Multiset.le_add_right Γ₁ Γ₂))
    (h₂.weakL_mono (Multiset.cons_le_cons φ (Multiset.le_add_left Γ₂ Γ₁)))

/-- General formula identity $\Gamma, \varphi \Rightarrow \varphi$ in $\mathbf{G4iM^w}$. -/
theorem G4iMwProves.id_formula (φ : IntModalFormula P) (Γ : Multiset (IntModalFormula P)) :
    G4iMwProves ⟨φ ::ₘ Γ, {φ}⟩ :=
  (g3iMwProves_iff_g4iMwProves _).mp (G3iMwProves.id_formula φ Γ)

/-! ### 4. Equivalence $\mathbf{G3iM^w} \leftrightarrow \mathbf{G4iM}$ -/

/-- Equivalence between $\mathbf{G4iM^w}$ and $\mathbf{G4iM}$. -/
theorem g4iMwProves_iff_g4iMProves (S : ModalSequent P) :
    G4iMwProves S ↔ G4iMProves S := by
  constructor
  · intro h
    obtain ⟨d⟩ := g4iMwProves_iff.mp h
    exact g4iMProves_iff.mpr ⟨d.toG4iM⟩
  · intro h
    obtain ⟨d⟩ := g4iMProves_iff.mp h
    clear h
    induction d with
    | ax p Γ => exact g4iMwProves_iff.mpr ⟨.ax p Γ⟩
    | botL Γ Δ hΔ => exact g4iMwProves_iff.mpr ⟨.botL Γ Δ hΔ⟩
    | andL _ ih => exact g4w_map .andL ih
    | andR _ _ ih₁ ih₂ => exact g4w_map₂ .andR ih₁ ih₂
    | orL _ _ ih₁ ih₂ => exact g4w_map₂ .orL ih₁ ih₂
    | orR₀ φ ψ _ ih => exact g4w_map (.orR₀ φ ψ) ih
    | orR₁ φ ψ _ ih => exact g4w_map (.orR₁ φ ψ) ih
    | impAtomL p _ ih => exact g4w_map (.impAtomL p) ih
    | impAndL _ ih => exact g4w_map .impAndL ih
    | impOrL _ ih => exact g4w_map .impOrL ih
    | impR _ ih => exact g4w_map .impR ih
    | impImpL _ _ ih₁ ih₂ => exact g4w_map₂ .impImpL ih₁ ih₂
    | weakL φ _ ih => exact ih.weakL φ
    | weakR φ _ ih => exact ih.weakR φ
    | modal _ ih => exact g4w_map (.modalSeq 0) ih
    | impModalL _ _ ih₁ ih₂ => exact g4w_map₂ .impModalL ih₁ ih₂

/-- Equivalence between $\mathbf{G3iM^w}$ and $\mathbf{G4iM}$. -/
theorem g3iMwProves_iff_g4iMProves (S : ModalSequent P) :
    G3iMwProves S ↔ G4iMProves S :=
  (g3iMwProves_iff_g4iMwProves S).trans (g4iMwProves_iff_g4iMProves S)

/-- Characterization of $\mathsf{iM}$-provability via $\mathbf{G4iM}$. -/
theorem imLogic_iff_g4iMProves (φ : IntModalFormula P) :
    φ ∈ imLogic P ↔ G4iMProves ⟨0, {φ}⟩ :=
  mem_imLogic_iff.trans (g3iMwProves_iff_g4iMProves ⟨0, {φ}⟩)

/-! ### 5. Structural, Invertibility, Cut, Identity, and List-Connective API for `G4iMProves` -/

/-- Every $\mathbf{G4iM}$-provable sequent is single-conclusion (`succ.card ≤ 1`). -/
theorem G4iMProves.isSingleConclusion {S : ModalSequent P} (h : G4iMProves S) :
    S.IsSingleConclusion := by
  obtain ⟨d⟩ := g4iMProves_iff.mp h
  exact d.isSingleConclusion

/-- Left weakening rule for `G4iMProves`. -/
theorem G4iMProves.weakL {Γ Δ : Multiset (IntModalFormula P)} (χ : IntModalFormula P)
    (h : G4iMProves ⟨Γ, Δ⟩) : G4iMProves ⟨χ ::ₘ Γ, Δ⟩ :=
  g4_map (.weakL χ) h

/-- Iterated left weakening along a formula list for `G4iMProves`. -/
theorem G4iMProves.weakLList {Γ Δ : Multiset (IntModalFormula P)}
    (l : List (IntModalFormula P)) (h : G4iMProves ⟨Γ, Δ⟩) :
    G4iMProves ⟨Multiset.ofList l + Γ, Δ⟩ :=
  g4_map (.weakLList l) h

/-- Additive multiset left weakening for `G4iMProves`. -/
theorem G4iMProves.weakL_add (Γ₁ : Multiset (IntModalFormula P))
    {Γ₂ Δ : Multiset (IntModalFormula P)} (h : G4iMProves ⟨Γ₂, Δ⟩) :
    G4iMProves ⟨Γ₁ + Γ₂, Δ⟩ := by
  induction Γ₁ using Multiset.induction_on with
  | empty => simpa using h
  | @cons χ Γ₁ ih => rw [Multiset.cons_add]; exact ih.weakL χ

/-- Monotonicity of `G4iMProves` under antecedent inclusion. -/
theorem G4iMProves.weakL_mono {Γ₁ Γ₂ Δ : Multiset (IntModalFormula P)} (hle : Γ₁ ≤ Γ₂)
    (h : G4iMProves ⟨Γ₁, Δ⟩) : G4iMProves ⟨Γ₂, Δ⟩ := by
  obtain ⟨Γ', rfl⟩ := Multiset.le_iff_exists_add.mp hle
  rw [add_comm]
  exact h.weakL_add Γ'

/-- Right weakening rule for `G4iMProves`. -/
theorem G4iMProves.weakR {Γ : Multiset (IntModalFormula P)} (χ : IntModalFormula P)
    (h : G4iMProves ⟨Γ, 0⟩) : G4iMProves ⟨Γ, {χ}⟩ :=
  g4_map (.weakR χ) h

/-- Monotonicity of `G4iMProves` under single-conclusion succedent inclusion. -/
theorem G4iMProves.weakR_of_le {Γ Δ₁ Δ₂ : Multiset (IntModalFormula P)} (hle : Δ₁ ≤ Δ₂)
    (hcard : Δ₂.card ≤ 1) (h : G4iMProves ⟨Γ, Δ₁⟩) : G4iMProves ⟨Γ, Δ₂⟩ := by
  obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.mp hle
  rw [Multiset.card_add] at hcard
  rcases Nat.eq_zero_or_pos R.card with hR0 | hRpos
  · obtain rfl := Multiset.card_eq_zero.mp hR0; simpa using h
  · have hΔ1 : Δ₁.card = 0 := by omega
    obtain rfl := Multiset.card_eq_zero.mp hΔ1
    have hR1 : R.card = 1 := by omega
    obtain ⟨χ, rfl⟩ := Multiset.card_eq_one.mp hR1
    simpa using h.weakR χ

/-- Left contraction admissibility for `G4iMProves`. -/
theorem G4iMProves.contrL {Γ Δ : Multiset (IntModalFormula P)} (φ : IntModalFormula P)
    (h : G4iMProves ⟨φ ::ₘ φ ::ₘ Γ, Δ⟩) : G4iMProves ⟨φ ::ₘ Γ, Δ⟩ :=
  (g3iMwProves_iff_g4iMProves _).mp (((g3iMwProves_iff_g4iMProves _).mpr h).contrL φ)

/-- Cut admissibility for `G4iMProves`. -/
theorem G4iMProves.cut {Γ Δ : Multiset (IntModalFormula P)} {φ : IntModalFormula P}
    (h₁ : G4iMProves ⟨Γ, {φ}⟩) (h₂ : G4iMProves ⟨φ ::ₘ Γ, Δ⟩) : G4iMProves ⟨Γ, Δ⟩ :=
  (g3iMwProves_iff_g4iMProves _).mp
    (G3iMwProves.cut ((g3iMwProves_iff_g4iMProves _).mpr h₁)
      ((g3iMwProves_iff_g4iMProves _).mpr h₂))

/-- Multiplicative context-merging cut rule for `G4iMProves`. -/
theorem G4iMProves.cut_add {Γ₁ Γ₂ Δ : Multiset (IntModalFormula P)} {φ : IntModalFormula P}
    (h₁ : G4iMProves ⟨Γ₁, {φ}⟩) (h₂ : G4iMProves ⟨φ ::ₘ Γ₂, Δ⟩) : G4iMProves ⟨Γ₁ + Γ₂, Δ⟩ :=
  G4iMProves.cut (h₁.weakL_mono (Multiset.le_add_right Γ₁ Γ₂))
    (h₂.weakL_mono (Multiset.cons_le_cons φ (Multiset.le_add_left Γ₂ Γ₁)))

/-- General formula identity $\Gamma, \varphi \Rightarrow \varphi$ for `G4iMProves`. -/
theorem G4iMProves.id_formula (φ : IntModalFormula P) (Γ : Multiset (IntModalFormula P)) :
    G4iMProves ⟨φ ::ₘ Γ, {φ}⟩ :=
  (g3iMwProves_iff_g4iMProves _).mp (G3iMwProves.id_formula φ Γ)

/-- Invertibility of `L∧` for `G4iMProves`. -/
theorem G4iMProves.andL_inv {Γ Δ : Multiset (IntModalFormula P)} {φ ψ : IntModalFormula P}
    (h : G4iMProves ⟨φ.and ψ ::ₘ Γ, Δ⟩) : G4iMProves ⟨φ ::ₘ ψ ::ₘ Γ, Δ⟩ :=
  (g3iMwProves_iff_g4iMProves _).mp ((g3iMwProves_iff_g4iMProves _).mpr h).andL_inv

/-- Left projection of `R∧` invertibility for `G4iMProves`. -/
theorem G4iMProves.andR_inv_left {Γ : Multiset (IntModalFormula P)} {φ ψ : IntModalFormula P}
    (h : G4iMProves ⟨Γ, {φ.and ψ}⟩) : G4iMProves ⟨Γ, {φ}⟩ :=
  (g3iMwProves_iff_g4iMProves _).mp ((g3iMwProves_iff_g4iMProves _).mpr h).andR_inv_left

/-- Right projection of `R∧` invertibility for `G4iMProves`. -/
theorem G4iMProves.andR_inv_right {Γ : Multiset (IntModalFormula P)} {φ ψ : IntModalFormula P}
    (h : G4iMProves ⟨Γ, {φ.and ψ}⟩) : G4iMProves ⟨Γ, {ψ}⟩ :=
  (g3iMwProves_iff_g4iMProves _).mp ((g3iMwProves_iff_g4iMProves _).mpr h).andR_inv_right

/-- Left branch of `L∨` invertibility for `G4iMProves`. -/
theorem G4iMProves.orL_inv_left {Γ Δ : Multiset (IntModalFormula P)} {φ ψ : IntModalFormula P}
    (h : G4iMProves ⟨φ.or ψ ::ₘ Γ, Δ⟩) : G4iMProves ⟨φ ::ₘ Γ, Δ⟩ :=
  (g3iMwProves_iff_g4iMProves _).mp ((g3iMwProves_iff_g4iMProves _).mpr h).orL_inv_left

/-- Right branch of `L∨` invertibility for `G4iMProves`. -/
theorem G4iMProves.orL_inv_right {Γ Δ : Multiset (IntModalFormula P)} {φ ψ : IntModalFormula P}
    (h : G4iMProves ⟨φ.or ψ ::ₘ Γ, Δ⟩) : G4iMProves ⟨ψ ::ₘ Γ, Δ⟩ :=
  (g3iMwProves_iff_g4iMProves _).mp ((g3iMwProves_iff_g4iMProves _).mpr h).orL_inv_right

/-- Invertibility of `R→` for `G4iMProves`. -/
theorem G4iMProves.impR_inv {Γ : Multiset (IntModalFormula P)} {φ ψ : IntModalFormula P}
    (h : G4iMProves ⟨Γ, {φ.imp ψ}⟩) : G4iMProves ⟨φ ::ₘ Γ, {ψ}⟩ :=
  (g3iMwProves_iff_g4iMProves _).mp ((g3iMwProves_iff_g4iMProves _).mpr h).impR_inv

/-- Implication inversion for `G4iMProves`. -/
theorem G4iMProves.impInv {Γ Δ : Multiset (IntModalFormula P)} {φ ψ : IntModalFormula P}
    (h : G4iMProves ⟨φ.imp ψ ::ₘ Γ, Δ⟩) : G4iMProves ⟨ψ ::ₘ Γ, Δ⟩ :=
  (g3iMwProves_iff_g4iMProves _).mp ((g3iMwProves_iff_g4iMProves _).mpr h).impInv

/-- Right introduction for finite list conjunctions `conjList l` in `G4iMProves`. -/
theorem G4iMProves.conjListR {Γ : Multiset (IntModalFormula P)} {l : List (IntModalFormula P)}
    (h : ∀ φ ∈ l, G4iMProves ⟨Γ, {φ}⟩) : G4iMProves ⟨Γ, {IntModalFormula.conjList l}⟩ := by
  induction l with
  | nil =>
    rw [IntModalFormula.conjList_nil, IntModalFormula.top_def]
    exact g4iMProves_iff.mpr ⟨.impR (.botL Γ _ (by simp))⟩
  | cons φ l ih =>
    rw [IntModalFormula.conjList_cons]
    exact g4_map₂ .andR (h φ (by simp)) (ih fun ψ hψ ↦ h ψ (by simp [hψ]))

/-- Left elimination for a member of a finite list conjunction `conjList l` in
`G4iMProves`. -/
theorem G4iMProves.conjListL_mem {Γ Δ : Multiset (IntModalFormula P)}
    {l : List (IntModalFormula P)} {φ : IntModalFormula P} (hmem : φ ∈ l)
    (h : G4iMProves ⟨φ ::ₘ Γ, Δ⟩) : G4iMProves ⟨IntModalFormula.conjList l ::ₘ Γ, Δ⟩ := by
  induction l generalizing Γ with
  | nil => simp at hmem
  | cons ψ l ih =>
    rw [IntModalFormula.conjList_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact g4_map (fun d ↦ .andL (Multiset.cons_swap _ _ _ ▸ d))
        (h.weakL (IntModalFormula.conjList l))
    · exact g4_map (fun d ↦ .andL (Multiset.cons_swap _ _ _ ▸ d))
        (ih hmem' (Multiset.cons_swap ψ φ Γ ▸ h.weakL ψ))

/-- Direct projection `conjList l, Γ ⇒ φ` for any member `φ ∈ l` in `G4iMProves`. -/
theorem G4iMProves.conjListL_of_mem {Γ : Multiset (IntModalFormula P)}
    {l : List (IntModalFormula P)} {φ : IntModalFormula P} (hmem : φ ∈ l) :
    G4iMProves ⟨IntModalFormula.conjList l ::ₘ Γ, {φ}⟩ :=
  G4iMProves.conjListL_mem hmem (G4iMProves.id_formula φ Γ)

/-- Replacement of a list antecedent `(l : Multiset _) + Γ` by `conjList l ::ₘ Γ` in
`G4iMProves`. -/
theorem G4iMProves.conjListL_add {Γ Δ : Multiset (IntModalFormula P)}
    {l : List (IntModalFormula P)}
    (h : G4iMProves ⟨(l : Multiset (IntModalFormula P)) + Γ, Δ⟩) :
    G4iMProves ⟨IntModalFormula.conjList l ::ₘ Γ, Δ⟩ := by
  induction l generalizing Γ with
  | nil =>
    rw [IntModalFormula.conjList_nil]
    exact (by simpa using h : G4iMProves ⟨Γ, Δ⟩).weakL .top
  | cons φ l ih =>
    rw [IntModalFormula.conjList_cons]
    have h' : G4iMProves ⟨(l : Multiset (IntModalFormula P)) + (φ ::ₘ Γ), Δ⟩ := by
      rw [← Multiset.cons_coe, Multiset.cons_add] at h
      rwa [Multiset.add_cons]
    exact g4_map (fun d ↦ .andL (Multiset.cons_swap _ _ _ ▸ d)) (ih h')

/-- Right introduction for a member of a finite list disjunction `disjList l` in
`G4iMProves`. -/
theorem G4iMProves.disjListR_mem {Γ : Multiset (IntModalFormula P)}
    {l : List (IntModalFormula P)} {φ : IntModalFormula P} (hmem : φ ∈ l)
    (h : G4iMProves ⟨Γ, {φ}⟩) : G4iMProves ⟨Γ, {IntModalFormula.disjList l}⟩ := by
  induction l with
  | nil => simp at hmem
  | cons ψ l ih =>
    rw [IntModalFormula.disjList_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact g4_map (.orR₀ _ _) h
    · exact g4_map (.orR₁ _ _) (ih hmem')

/-- Left elimination for finite list disjunctions `disjList l` in `G4iMProves`. -/
theorem G4iMProves.disjListL {Γ Δ : Multiset (IntModalFormula P)}
    {l : List (IntModalFormula P)} (hΔ : Δ.card ≤ 1)
    (h : ∀ φ ∈ l, G4iMProves ⟨φ ::ₘ Γ, Δ⟩) :
    G4iMProves ⟨IntModalFormula.disjList l ::ₘ Γ, Δ⟩ := by
  induction l with
  | nil => rw [IntModalFormula.disjList_nil]; exact g4iMProves_iff.mpr ⟨.botL Γ Δ hΔ⟩
  | cons φ l ih =>
    rw [IntModalFormula.disjList_cons]
    exact g4_map₂ .orL (h φ (by simp)) (ih fun ψ hψ ↦ h ψ (by simp [hψ]))

end Equivalence

end

end Papers.arxiv_2208_04607
