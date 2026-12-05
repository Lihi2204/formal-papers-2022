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

public import Papers.arxiv_2208_04607.Calculi
import all Papers.arxiv_2208_04607.Calculi

/-!
# Metatheory of $\mathbf{G3iM^w}$: Structural Rules, Invertibility, Cut, and Strict Proofs

Height-preserving structural rules, substitution, height-preserving invertibility (with a
counterexample showing $M^{\mathrm{seq}}_\Box$ is not invertible), cut elimination, Hilbert
equivalence with $\mathsf{iM}$, and Dyckhoff's sensible strict derivation lemma for
$\mathbf{G3iM^w}$ over `P : Type u`.

## Main declarations

- `Papers.arxiv_2208_04607.G3iMwDeriv.weakL_height`, `G3iMwDeriv.weakL`,
  `G3iMwDeriv.weakR_height`, `G3iMwDeriv.weakR`, `G3iMwDeriv.idFormula`,
  `G3iMwProves.bind`: admissible structural and substitution rules.
- `Papers.arxiv_2208_04607.G3iMwDeriv.andL_inv_height`, `andR_inv_height`,
  `orL_inv_height`, `impR_inv_height`, `impInv_height`: height-preserving invertibility.
- `Papers.arxiv_2208_04607.G3iMwProves.modalSeq_not_invertible`,
  `G3iMwProves.modalSeq_not_invertible_bool`: non-invertibility of $M^{\mathrm{seq}}_\Box$.
- `Papers.arxiv_2208_04607.G3iMwDeriv.contrL_height`, `G3iMwProves.cut`,
  `G3iMwProves.cut_add`: contraction and cut elimination for $\mathbf{G3iM^w}$.
- `Papers.arxiv_2208_04607.imLogic_isLogic`, `imHilbertProvable_iff_mem_imLogic`:
  logic closure and equivalence with the Hilbert system for $\mathsf{iM}$.
- `Papers.arxiv_2208_04607.Multiset.IsIrreducible`, `ModalSequent.IsIrreducible`,
  `G3iMwDeriv.IsSensible`, `G3iMwDeriv.IsStrict`, `G3iMwDeriv.leftLength`,
  `G3iMwDeriv.exists_sensible_strict_of_irreducible`: sensible strict derivations.

## Source correspondence

- `aiml22.tex` (Section 1 & `\label{sectionsequent}`,
  lines 113–122, 246–306): `imLogic_isLogic` and `imHilbertProvable_iff_mem_imLogic`.
- `aiml22.tex` (`\label{lemimpconv}`, lines 430–442):
  structural rules, `andL_inv_height`, `andR_inv_height`, `orL_inv_height`,
  `impR_inv_height`, `impInv_height`, `contrL_height`, `cut`.
- `aiml22.tex` (`\label{lemstrict}`, lines 444–479):
  `Multiset.IsIrreducible`, `ModalSequent.IsIrreducible`, `G3iMwDeriv.IsSensible`,
  `G3iMwDeriv.IsStrict`, `G3iMwDeriv.leftLength`, `exists_sensible_strict_of_irreducible`.

## Formalization Notes

- In `aiml22.tex` (`\label{lemimpconv}`, line 432), the paper
  states that all rules in $\mathbf{G3iM^w}$ except $R\vee$ and $L\!\to$ are invertible. Rule
  $M^{\mathrm{seq}}_\Box$ is not invertible, as witnessed by `modalSeq_not_invertible` and
  `modalSeq_not_invertible_bool`.
- In `aiml22.tex` (`\label{lemstrict}`, lines 460–478), the
  proof implicitly assumes the principal implication $\varphi' \to \psi'$ of $\mathcal{D}_1$
  is a distinct formula occurrence from $\varphi \to \psi$ in $\Gamma, \varphi \to \psi$; the
  case $\varphi' \to \psi' = \varphi \to \psi$ is handled directly via strictness of
  $\mathcal{D}_1$ since $\varphi' = \varphi = \Box \alpha$.
-/

namespace Papers.arxiv_2208_04607

public section

universe u v

section Metatheory
variable {P : Type u}

section Helpers

private lemma h_andL {Γ Δ : Multiset (IntModalFormula P)} {φ ψ : IntModalFormula P}
    (d : G3iMwDeriv ⟨φ ::ₘ ψ ::ₘ Γ, Δ⟩) : (G3iMwDeriv.andL d).height = d.height + 1 := rfl
private lemma h_andR {Γ : Multiset (IntModalFormula P)} {φ ψ : IntModalFormula P}
    (d₁ : G3iMwDeriv ⟨Γ, {φ}⟩) (d₂ : G3iMwDeriv ⟨Γ, {ψ}⟩) :
    (G3iMwDeriv.andR d₁ d₂).height = max d₁.height d₂.height + 1 := rfl
private lemma h_orL {Γ Δ : Multiset (IntModalFormula P)} {φ ψ : IntModalFormula P}
    (d₁ : G3iMwDeriv ⟨φ ::ₘ Γ, Δ⟩) (d₂ : G3iMwDeriv ⟨ψ ::ₘ Γ, Δ⟩) :
    (G3iMwDeriv.orL d₁ d₂).height = max d₁.height d₂.height + 1 := rfl
private lemma h_orR₀ {Γ : Multiset (IntModalFormula P)} (φ ψ : IntModalFormula P)
    (d : G3iMwDeriv ⟨Γ, {φ}⟩) : (G3iMwDeriv.orR₀ φ ψ d).height = d.height + 1 := rfl
private lemma h_orR₁ {Γ : Multiset (IntModalFormula P)} (φ ψ : IntModalFormula P)
    (d : G3iMwDeriv ⟨Γ, {ψ}⟩) : (G3iMwDeriv.orR₁ φ ψ d).height = d.height + 1 := rfl
private lemma h_impL {Γ Δ : Multiset (IntModalFormula P)} {φ ψ : IntModalFormula P}
    (d₁ : G3iMwDeriv ⟨φ.imp ψ ::ₘ Γ, {φ}⟩) (d₂ : G3iMwDeriv ⟨ψ ::ₘ Γ, Δ⟩) :
    (G3iMwDeriv.impL d₁ d₂).height = max d₁.height d₂.height + 1 := rfl
private lemma h_impR {Γ : Multiset (IntModalFormula P)} {φ ψ : IntModalFormula P}
    (d : G3iMwDeriv ⟨φ ::ₘ Γ, {ψ}⟩) : (G3iMwDeriv.impR d).height = d.height + 1 := rfl
private lemma h_mSeq (Γ : Multiset (IntModalFormula P)) {φ ψ : IntModalFormula P}
    (d : G3iMwDeriv ⟨{φ}, {ψ}⟩) : (G3iMwDeriv.modalSeq Γ d).height = d.height + 1 := rfl

private def castAnt {Γ₁ Γ₂ Δ : Multiset (IntModalFormula P)} (h : Γ₁ = Γ₂)
    (d : G3iMwDeriv ⟨Γ₁, Δ⟩) : G3iMwDeriv ⟨Γ₂, Δ⟩ := h ▸ d

@[simp] private lemma height_castAnt {Γ₁ Γ₂ Δ : Multiset (IntModalFormula P)} (h : Γ₁ = Γ₂)
    (d : G3iMwDeriv ⟨Γ₁, Δ⟩) : (castAnt h d).height = d.height := by subst h; rfl

@[simp] private lemma height_cast_ant {Γ₁ Γ₂ Δ : Multiset (IntModalFormula P)} (h : Γ₁ = Γ₂)
    (d : G3iMwDeriv ⟨Γ₁, Δ⟩) : (h ▸ d).height = d.height := by subst h; rfl

private lemma multiset_cons_eq_cons_ne {α : Type*} {a b : α} {s t : Multiset α}
    (hne : a ≠ b) (h : a ::ₘ s = b ::ₘ t) :
    ∃ s' : Multiset α, s = b ::ₘ s' ∧ t = a ::ₘ s' := by
  have hbs : b ∈ s := by
    rcases Multiset.mem_cons.mp (h ▸ Multiset.mem_cons_self b t) with rfl | hb'
    exacts [(hne rfl).elim, hb']
  obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hbs
  rw [Multiset.cons_swap] at h; exact ⟨s', rfl, (Multiset.cons_inj_right b).mp h.symm⟩

private lemma multiset_singleton_eq_cons {α : Type*} {a b : α} {s : Multiset α}
    (h : ({a} : Multiset α) = b ::ₘ s) : a = b ∧ s = 0 := by
  obtain rfl := Multiset.mem_singleton.mp (h ▸ Multiset.mem_cons_self b s)
  rw [← Multiset.cons_zero b] at h; exact ⟨rfl, ((Multiset.cons_inj_right b).mp h).symm⟩

private lemma multiset_cons_eq_cons₂_ne {α : Type*} {a b : α} {s t : Multiset α}
    (hne : a ≠ b) (h : a ::ₘ s = b ::ₘ b ::ₘ t) :
    ∃ u : Multiset α, s = b ::ₘ b ::ₘ u ∧ t = a ::ₘ u := by
  obtain ⟨s', hs', h1⟩ := multiset_cons_eq_cons_ne hne h
  obtain ⟨u, hu, ht⟩ := multiset_cons_eq_cons_ne hne.symm h1
  exact ⟨u, by rw [hs', ht], hu⟩

private lemma cons_swap₂ (a b c : IntModalFormula P) (Γ : Multiset (IntModalFormula P)) :
    a ::ₘ b ::ₘ c ::ₘ Γ = b ::ₘ c ::ₘ a ::ₘ Γ := by
  rw [Multiset.cons_swap a b]; congr 1; exact Multiset.cons_swap a c Γ

private lemma add_cons₁ (T : Multiset (IntModalFormula P)) (a : IntModalFormula P)
    (Γ : Multiset (IntModalFormula P)) : a ::ₘ (T + Γ) = T + a ::ₘ Γ := by
  rw [add_comm T (a ::ₘ Γ), Multiset.cons_add, add_comm]

private lemma add_cons₂ (T : Multiset (IntModalFormula P)) (a b : IntModalFormula P)
    (Γ : Multiset (IntModalFormula P)) : T + (a ::ₘ b ::ₘ Γ) = a ::ₘ b ::ₘ (T + Γ) := by
  rw [Multiset.add_cons, Multiset.add_cons]

private lemma cons_singleton_add (a b : IntModalFormula P) (Γ : Multiset (IntModalFormula P)) :
    (a ::ₘ {b}) + Γ = a ::ₘ b ::ₘ Γ := by rw [Multiset.cons_add, Multiset.singleton_add]

private lemma proves_map {S₁ S₂ : ModalSequent P} (f : G3iMwDeriv S₁ → G3iMwDeriv S₂)
    (h : G3iMwProves S₁) : G3iMwProves S₂ :=
  let ⟨d⟩ := g3iMwProves_iff.mp h; g3iMwProves_iff.mpr ⟨f d⟩

private lemma proves_map₂ {S₁ S₂ S₃ : ModalSequent P}
    (f : G3iMwDeriv S₁ → G3iMwDeriv S₂ → G3iMwDeriv S₃)
    (h₁ : G3iMwProves S₁) (h₂ : G3iMwProves S₂) : G3iMwProves S₃ :=
  let ⟨d₁⟩ := g3iMwProves_iff.mp h₁; let ⟨d₂⟩ := g3iMwProves_iff.mp h₂
  g3iMwProves_iff.mpr ⟨f d₁ d₂⟩

end Helpers

/-! ### 1. Structural Rules, Identity, and Substitution for $\mathbf{G3iM^w}$ -/

/-- Height-preserving left weakening helper on arbitrary sequents `S`. -/
def G3iMwDeriv.weakLAux (χ : IntModalFormula P) :
    {S : ModalSequent P} → G3iMwDeriv S → G3iMwDeriv ⟨χ ::ₘ S.ant, S.succ⟩
  | _, .ax p Γ' => Multiset.cons_swap χ (.var p) Γ' ▸ .ax p (χ ::ₘ Γ')
  | _, .botL Γ' Δ' hΔ => Multiset.cons_swap χ .bot Γ' ▸ .botL (χ ::ₘ Γ') Δ' hΔ
  | _, .andL (φ := φ) (ψ := ψ) d =>
    Multiset.cons_swap χ (φ.and ψ) _ ▸ .andL (cons_swap₂ χ φ ψ _ ▸ G3iMwDeriv.weakLAux χ d)
  | _, .andR d₁ d₂ => .andR (G3iMwDeriv.weakLAux χ d₁) (G3iMwDeriv.weakLAux χ d₂)
  | _, .orL (φ := φ) (ψ := ψ) d₁ d₂ =>
    Multiset.cons_swap χ (φ.or ψ) _ ▸
      .orL (Multiset.cons_swap χ φ _ ▸ G3iMwDeriv.weakLAux χ d₁)
        (Multiset.cons_swap χ ψ _ ▸ G3iMwDeriv.weakLAux χ d₂)
  | _, .orR₀ φ ψ d => .orR₀ φ ψ (G3iMwDeriv.weakLAux χ d)
  | _, .orR₁ φ ψ d => .orR₁ φ ψ (G3iMwDeriv.weakLAux χ d)
  | _, .impL (φ := φ) (ψ := ψ) d₁ d₂ =>
    Multiset.cons_swap χ (φ.imp ψ) _ ▸
      .impL (Multiset.cons_swap χ (φ.imp ψ) _ ▸ G3iMwDeriv.weakLAux χ d₁)
        (Multiset.cons_swap χ ψ _ ▸ G3iMwDeriv.weakLAux χ d₂)
  | _, .impR (φ := φ) d => .impR (Multiset.cons_swap χ φ _ ▸ G3iMwDeriv.weakLAux χ d)
  | _, .modalSeq Γ' (φ := φ) _ => Multiset.cons_swap χ (.box φ) Γ' ▸ .modalSeq (χ ::ₘ Γ') ‹_›

private lemma G3iMwDeriv.weakLAux_height (χ : IntModalFormula P) :
    {S : ModalSequent P} → (d : G3iMwDeriv S) → (d.weakLAux χ).height = d.height
  | _, .ax _ _ | _, .botL _ _ _ => by rw [weakLAux, height_cast_ant]; simp
  | _, .andL d => by simp only [weakLAux, height_cast_ant, h_andL, weakLAux_height χ d]
  | _, .andR d₁ d₂ => by simp only [weakLAux, h_andR, weakLAux_height χ d₁, weakLAux_height χ d₂]
  | _, .orL d₁ d₂ =>
    by simp only [weakLAux, height_cast_ant, h_orL, weakLAux_height χ d₁, weakLAux_height χ d₂]
  | _, .orR₀ _ _ d => by simp only [weakLAux, h_orR₀, weakLAux_height χ d]
  | _, .orR₁ _ _ d => by simp only [weakLAux, h_orR₁, weakLAux_height χ d]
  | _, .impL d₁ d₂ =>
    by simp only [weakLAux, height_cast_ant, h_impL, weakLAux_height χ d₁, weakLAux_height χ d₂]
  | _, .impR d => by simp only [weakLAux, height_cast_ant, h_impR, weakLAux_height χ d]
  | _, .modalSeq _ _ => by simp only [weakLAux, height_cast_ant, h_mSeq]

/-- Explicit left weakening transformation on $\mathbf{G3iM^w}$ derivations. -/
def G3iMwDeriv.weakL {Γ Δ : Multiset (IntModalFormula P)} (χ : IntModalFormula P)
    (d : G3iMwDeriv ⟨Γ, Δ⟩) : G3iMwDeriv ⟨χ ::ₘ Γ, Δ⟩ := d.weakLAux χ

/-- Height-preserving left weakening admissibility in $\mathbf{G3iM^w}$. -/
theorem G3iMwDeriv.weakL_height {Γ Δ : Multiset (IntModalFormula P)} (χ : IntModalFormula P)
    (d : G3iMwDeriv ⟨Γ, Δ⟩) : ∃ d' : G3iMwDeriv ⟨χ ::ₘ Γ, Δ⟩, d'.height ≤ d.height :=
  ⟨d.weakL χ, le_of_eq (G3iMwDeriv.weakLAux_height χ d)⟩

private lemma G3iMwDeriv.weakL_add_height (Γ₁ : Multiset (IntModalFormula P))
    {Γ₂ Δ : Multiset (IntModalFormula P)} (d : G3iMwDeriv ⟨Γ₂, Δ⟩) :
    ∃ d' : G3iMwDeriv ⟨Γ₁ + Γ₂, Δ⟩, d'.height ≤ d.height := by
  induction Γ₁ using Multiset.induction_on with
  | empty => exact ⟨castAnt (Multiset.zero_add Γ₂).symm d, by rw [height_castAnt]⟩
  | @cons χ Γ₁ ih =>
    obtain ⟨d₁, h₁⟩ := ih; obtain ⟨d₂, h₂⟩ := d₁.weakL_height χ
    exact ⟨castAnt (Multiset.cons_add χ Γ₁ Γ₂).symm d₂, by rw [height_castAnt]; exact h₂.trans h₁⟩

/-- Left weakening admissibility for $\mathbf{G3iM^w}$ provability. -/
theorem G3iMwProves.weakL {Γ Δ : Multiset (IntModalFormula P)} (χ : IntModalFormula P)
    (h : G3iMwProves ⟨Γ, Δ⟩) : G3iMwProves ⟨χ ::ₘ Γ, Δ⟩ := proves_map (.weakL χ) h

/-- Iterated left weakening along a formula list in $\mathbf{G3iM^w}$. -/
theorem G3iMwProves.weakLList {Γ Δ : Multiset (IntModalFormula P)}
    (l : List (IntModalFormula P)) (h : G3iMwProves ⟨Γ, Δ⟩) :
    G3iMwProves ⟨Multiset.ofList l + Γ, Δ⟩ := by
  induction l with
  | nil => simpa using h
  | cons χ l ih => rw [← Multiset.cons_coe, Multiset.cons_add]; exact G3iMwProves.weakL χ ih

/-- Additive multiset left weakening in $\mathbf{G3iM^w}$. -/
theorem G3iMwProves.weakL_add (Γ₁ : Multiset (IntModalFormula P))
    {Γ₂ Δ : Multiset (IntModalFormula P)} (h : G3iMwProves ⟨Γ₂, Δ⟩) :
    G3iMwProves ⟨Γ₁ + Γ₂, Δ⟩ :=
  let ⟨d⟩ := g3iMwProves_iff.mp h; let ⟨d', _⟩ := d.weakL_add_height Γ₁; g3iMwProves_iff.mpr ⟨d'⟩

/-- Monotonicity of $\mathbf{G3iM^w}$ provability under antecedent inclusion. -/
theorem G3iMwProves.weakL_mono {Γ₁ Γ₂ Δ : Multiset (IntModalFormula P)} (hle : Γ₁ ≤ Γ₂)
    (h : G3iMwProves ⟨Γ₁, Δ⟩) : G3iMwProves ⟨Γ₂, Δ⟩ := by
  obtain ⟨Γ', rfl⟩ := Multiset.le_iff_exists_add.mp hle; rw [add_comm]; exact h.weakL_add Γ'

/-- Height-preserving right weakening helper from any derivation with empty succedent. -/
def G3iMwDeriv.weakRAux (χ : IntModalFormula P) :
    {S : ModalSequent P} → G3iMwDeriv S → S.succ = 0 → G3iMwDeriv ⟨S.ant, {χ}⟩
  | _, .ax _ _, h0 | _, .andR _ _, h0 | _, .orR₀ _ _ _, h0 | _, .orR₁ _ _ _, h0
  | _, .impR _, h0 | _, .modalSeq _ _, h0 => False.elim (by simp at h0)
  | _, .botL Γ' _ _, _ => .botL Γ' {χ} (by simp)
  | _, .andL d, h0 => .andL (G3iMwDeriv.weakRAux χ d h0)
  | _, .orL d₁ d₂, h0 => .orL (G3iMwDeriv.weakRAux χ d₁ h0) (G3iMwDeriv.weakRAux χ d₂ h0)
  | _, .impL d₁ d₂, h0 => .impL d₁ (G3iMwDeriv.weakRAux χ d₂ h0)

private lemma G3iMwDeriv.weakRAux_height (χ : IntModalFormula P) :
    {S : ModalSequent P} → (d : G3iMwDeriv S) → (h0 : S.succ = 0) →
      (d.weakRAux χ h0).height = d.height
  | _, .ax _ _, h0 | _, .andR _ _, h0 | _, .orR₀ _ _ _, h0 | _, .orR₁ _ _ _, h0
  | _, .impR _, h0 | _, .modalSeq _ _, h0 => False.elim (by simp at h0)
  | _, .botL _ _ _, _ => by rfl
  | _, .andL d, h0 => by simp only [weakRAux, h_andL, weakRAux_height χ d h0]
  | _, .orL d₁ d₂, h0 =>
    by simp only [weakRAux, h_orL, weakRAux_height χ d₁ h0, weakRAux_height χ d₂ h0]
  | _, .impL _ d₂, h0 => by simp only [weakRAux, h_impL, weakRAux_height χ d₂ h0]

/-- Explicit right weakening transformation on $\mathbf{G3iM^w}$ derivations. -/
def G3iMwDeriv.weakR {Γ : Multiset (IntModalFormula P)} (χ : IntModalFormula P)
    (d : G3iMwDeriv ⟨Γ, 0⟩) : G3iMwDeriv ⟨Γ, {χ}⟩ := d.weakRAux χ rfl

/-- Height-preserving right weakening admissibility in $\mathbf{G3iM^w}$. -/
theorem G3iMwDeriv.weakR_height {Γ : Multiset (IntModalFormula P)} (χ : IntModalFormula P)
    (d : G3iMwDeriv ⟨Γ, 0⟩) : ∃ d' : G3iMwDeriv ⟨Γ, {χ}⟩, d'.height ≤ d.height :=
  ⟨d.weakR χ, le_of_eq (G3iMwDeriv.weakRAux_height χ d rfl)⟩

/-- Right weakening admissibility for $\mathbf{G3iM^w}$ provability. -/
theorem G3iMwProves.weakR {Γ : Multiset (IntModalFormula P)} (χ : IntModalFormula P)
    (h : G3iMwProves ⟨Γ, 0⟩) : G3iMwProves ⟨Γ, {χ}⟩ := proves_map (.weakR χ) h

/-- Monotonicity of $\mathbf{G3iM^w}$ provability under single-conclusion succedent inclusion. -/
theorem G3iMwProves.weakR_of_le {Γ Δ₁ Δ₂ : Multiset (IntModalFormula P)} (hle : Δ₁ ≤ Δ₂)
    (hcard : Δ₂.card ≤ 1) (h : G3iMwProves ⟨Γ, Δ₁⟩) : G3iMwProves ⟨Γ, Δ₂⟩ := by
  obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.mp hle; rw [Multiset.card_add] at hcard
  rcases Nat.eq_zero_or_pos R.card with hR0 | hRpos
  · obtain rfl := Multiset.card_eq_zero.mp hR0; simpa using h
  · have hΔ1 : Δ₁.card = 0 := by omega
    obtain rfl := Multiset.card_eq_zero.mp hΔ1; have hR1 : R.card = 1 := by omega
    obtain ⟨χ, rfl⟩ := Multiset.card_eq_one.mp hR1; simpa using h.weakR χ

/-- General formula identity derivation $\Gamma, \varphi \Rightarrow \varphi$ in
$\mathbf{G3iM^w}$. -/
def G3iMwDeriv.idFormula :
    (φ : IntModalFormula P) → (Γ : Multiset (IntModalFormula P)) →
      G3iMwDeriv ⟨φ ::ₘ Γ, {φ}⟩
  | .var p, Γ => .ax p Γ
  | .bot, Γ => .botL Γ {.bot} (by simp)
  | .and φ ψ, Γ =>
    .andL (.andR (idFormula φ (ψ ::ₘ Γ)) (Multiset.cons_swap φ ψ Γ ▸ idFormula ψ (φ ::ₘ Γ)))
  | .or φ ψ, Γ => .orL (.orR₀ φ ψ (idFormula φ Γ)) (.orR₁ φ ψ (idFormula ψ Γ))
  | .imp φ ψ, Γ =>
    .impR (Multiset.cons_swap φ (φ.imp ψ) Γ ▸ .impL
      (Multiset.cons_swap (φ.imp ψ) φ Γ ▸ idFormula φ (φ.imp ψ ::ₘ Γ)) (idFormula ψ (φ ::ₘ Γ)))
  | .box φ, Γ => .modalSeq Γ (idFormula φ 0)

/-- General formula identity provability $\Gamma, \varphi \Rightarrow \varphi$ in
$\mathbf{G3iM^w}$. -/
theorem G3iMwProves.id_formula (φ : IntModalFormula P) (Γ : Multiset (IntModalFormula P)) :
    G3iMwProves ⟨φ ::ₘ Γ, {φ}⟩ := ⟨G3iMwDeriv.idFormula φ Γ⟩

/-- Uniform substitution along `σ : P → IntModalFormula Q` on $\mathbf{G3iM^w}$ derivations. -/
def G3iMwDeriv.bind {Q : Type v} (σ : P → IntModalFormula Q) :
    {S : ModalSequent P} → G3iMwDeriv S →
      G3iMwDeriv ⟨S.ant.map (fun φ ↦ φ.bind σ), S.succ.map (fun φ ↦ φ.bind σ)⟩
  | _, .ax p Γ' => by
    simpa only [Multiset.map_cons, Multiset.map_singleton, IntModalFormula.bind_var] using
      G3iMwDeriv.idFormula (σ p) (Γ'.map (·.bind σ))
  | _, .botL Γ' Δ' hΔ => by
    simpa only [Multiset.map_cons, IntModalFormula.bind_bot] using
      G3iMwDeriv.botL (Γ'.map (·.bind σ)) (Δ'.map (·.bind σ)) (by simpa using hΔ)
  | _, @G3iMwDeriv.andL _ Γ' Δ' φ ψ d => by
    simpa only [Multiset.map_cons, IntModalFormula.bind_and] using G3iMwDeriv.andL
      (by simpa only [Multiset.map_cons] using G3iMwDeriv.bind σ d)
  | _, @G3iMwDeriv.andR _ Γ' φ ψ d₁ d₂ => by
    simpa only [Multiset.map_singleton, IntModalFormula.bind_and] using G3iMwDeriv.andR
      (by simpa only [Multiset.map_singleton] using G3iMwDeriv.bind σ d₁)
      (by simpa only [Multiset.map_singleton] using G3iMwDeriv.bind σ d₂)
  | _, @G3iMwDeriv.orL _ Γ' Δ' φ ψ d₁ d₂ => by
    simpa only [Multiset.map_cons, IntModalFormula.bind_or] using G3iMwDeriv.orL
      (by simpa only [Multiset.map_cons] using G3iMwDeriv.bind σ d₁)
      (by simpa only [Multiset.map_cons] using G3iMwDeriv.bind σ d₂)
  | _, @G3iMwDeriv.orR₀ _ Γ' φ ψ d => by
    simpa only [Multiset.map_singleton, IntModalFormula.bind_or] using G3iMwDeriv.orR₀ _ _
      (by simpa only [Multiset.map_singleton] using G3iMwDeriv.bind σ d)
  | _, @G3iMwDeriv.orR₁ _ Γ' φ ψ d => by
    simpa only [Multiset.map_singleton, IntModalFormula.bind_or] using G3iMwDeriv.orR₁ _ _
      (by simpa only [Multiset.map_singleton] using G3iMwDeriv.bind σ d)
  | _, @G3iMwDeriv.impL _ Γ' Δ' φ ψ d₁ d₂ => by
    simpa only [Multiset.map_cons, IntModalFormula.bind_imp] using G3iMwDeriv.impL
      (by simpa only [Multiset.map_cons, Multiset.map_singleton, IntModalFormula.bind_imp] using
        G3iMwDeriv.bind σ d₁) (by simpa only [Multiset.map_cons] using G3iMwDeriv.bind σ d₂)
  | _, @G3iMwDeriv.impR _ Γ' φ ψ d => by
    simpa only [Multiset.map_singleton, IntModalFormula.bind_imp] using G3iMwDeriv.impR
      (by simpa only [Multiset.map_cons, Multiset.map_singleton] using G3iMwDeriv.bind σ d)
  | _, @G3iMwDeriv.modalSeq _ Γ' φ ψ d => by
    simpa only [Multiset.map_cons, Multiset.map_singleton, IntModalFormula.bind_box] using
      G3iMwDeriv.modalSeq (Γ'.map (·.bind σ))
        (by simpa only [Multiset.map_singleton] using G3iMwDeriv.bind σ d)

/-- Uniform substitution invariance for $\mathbf{G3iM^w}$ provability. -/
theorem G3iMwProves.bind {Q : Type v} {Γ Δ : Multiset (IntModalFormula P)}
    (h : G3iMwProves ⟨Γ, Δ⟩) (σ : P → IntModalFormula Q) :
    G3iMwProves ⟨Γ.map (fun φ ↦ φ.bind σ), Δ.map (fun φ ↦ φ.bind σ)⟩ :=
  let ⟨d⟩ := g3iMwProves_iff.mp h; g3iMwProves_iff.mpr ⟨d.bind σ⟩

/-- Uniform substitution closure of $\mathsf{iM}$ (`imLogic`). -/
theorem mem_imLogic_bind {Q : Type v} {φ : IntModalFormula P} (h : φ ∈ imLogic P)
    (σ : P → IntModalFormula Q) : φ.bind σ ∈ imLogic Q := by
  rw [mem_imLogic_iff] at h ⊢; simpa using h.bind σ

/-! ### 2. Height-Preserving Invertibility and Non-Invertibility of $M^{\mathrm{seq}}_\Box$ -/

private lemma replaceAnt_height (src : IntModalFormula P) (T : Multiset (IntModalFormula P))
    (hNoVar : ∀ p : P, src ≠ .var p) (hNoBot : src ≠ .bot)
    (hNoBox : ∀ α : IntModalFormula P, src ≠ .box α)
    (hAnd : ∀ {Γ' Δ' φ₀ ψ₀} (d₀ : G3iMwDeriv ⟨φ₀ ::ₘ ψ₀ ::ₘ Γ', Δ'⟩),
      src = φ₀.and ψ₀ → ∃ d' : G3iMwDeriv ⟨T + Γ', Δ'⟩, d'.height ≤ d₀.height + 1)
    (hOr : ∀ {Γ' Δ' φ₀ ψ₀} (d₁ : G3iMwDeriv ⟨φ₀ ::ₘ Γ', Δ'⟩)
      (d₂ : G3iMwDeriv ⟨ψ₀ ::ₘ Γ', Δ'⟩), src = φ₀.or ψ₀ →
      ∃ d' : G3iMwDeriv ⟨T + Γ', Δ'⟩, d'.height ≤ max d₁.height d₂.height + 1)
    (hImp : ∀ {Γ' Δ' φ₀ ψ₀} (d₁ : G3iMwDeriv ⟨φ₀.imp ψ₀ ::ₘ Γ', {φ₀}⟩)
      (d₂ : G3iMwDeriv ⟨ψ₀ ::ₘ Γ', Δ'⟩), src = φ₀.imp ψ₀ →
      ∃ d' : G3iMwDeriv ⟨T + Γ', Δ'⟩, d'.height ≤ max d₁.height d₂.height + 1) :
    ∀ {S : ModalSequent P} (d : G3iMwDeriv S) {Γ : Multiset (IntModalFormula P)},
      S.ant = src ::ₘ Γ → ∃ d' : G3iMwDeriv ⟨T + Γ, S.succ⟩, d'.height ≤ d.height := by
  intro S d
  induction d with
  | ax p Γ' =>
    intro Γ hEq; obtain ⟨Γ₀, rfl, rfl⟩ := multiset_cons_eq_cons_ne (hNoVar p).symm hEq
    exact ⟨castAnt (add_cons₁ T (.var p) Γ₀) (.ax p (T + Γ₀)), by simp⟩
  | botL Γ' Δ' hΔ =>
    intro Γ hEq; obtain ⟨Γ₀, rfl, rfl⟩ := multiset_cons_eq_cons_ne hNoBot.symm hEq
    exact ⟨castAnt (add_cons₁ T .bot Γ₀) (.botL (T + Γ₀) Δ' hΔ), by simp⟩
  | @andL Γ' Δ' φ₀ ψ₀ d₀ ih =>
    intro Γ hEq
    rcases eq_or_ne src (φ₀.and ψ₀) with rfl | hNe
    · obtain rfl := (Multiset.cons_inj_right (φ₀.and ψ₀)).mp hEq; exact hAnd d₀ rfl
    · obtain ⟨Γ₀, rfl, rfl⟩ := multiset_cons_eq_cons_ne hNe.symm hEq
      obtain ⟨d₀', hd₀'⟩ := ih (cons_swap₂ src φ₀ ψ₀ Γ₀).symm
      exact ⟨castAnt (add_cons₁ T (φ₀.and ψ₀) Γ₀) (.andL (castAnt (add_cons₂ T φ₀ ψ₀ Γ₀) d₀')),
        by simp only [height_castAnt, h_andL]; omega⟩
  | andR d₁ d₂ ih₁ ih₂ =>
    intro Γ hEq; obtain ⟨d₁', hd₁'⟩ := ih₁ hEq; obtain ⟨d₂', hd₂'⟩ := ih₂ hEq
    exact ⟨.andR d₁' d₂', by simp only [h_andR]; omega⟩
  | @orL Γ' Δ' φ₀ ψ₀ d₁ d₂ ih₁ ih₂ =>
    intro Γ hEq
    rcases eq_or_ne src (φ₀.or ψ₀) with rfl | hNe
    · obtain rfl := (Multiset.cons_inj_right (φ₀.or ψ₀)).mp hEq; exact hOr d₁ d₂ rfl
    · obtain ⟨Γ₀, rfl, rfl⟩ := multiset_cons_eq_cons_ne hNe.symm hEq
      obtain ⟨d₁', hd₁'⟩ := ih₁ (Multiset.cons_swap φ₀ src Γ₀)
      obtain ⟨d₂', hd₂'⟩ := ih₂ (Multiset.cons_swap ψ₀ src Γ₀)
      exact ⟨castAnt (add_cons₁ T (φ₀.or ψ₀) Γ₀) (.orL (castAnt (add_cons₁ T φ₀ Γ₀).symm d₁')
        (castAnt (add_cons₁ T ψ₀ Γ₀).symm d₂')), by simp only [height_castAnt, h_orL]; omega⟩
  | orR₀ φ₀ ψ₀ d₀ ih =>
    intro Γ hEq; obtain ⟨d₀', hd₀'⟩ := ih hEq
    exact ⟨.orR₀ φ₀ ψ₀ d₀', by simp only [h_orR₀]; omega⟩
  | orR₁ φ₀ ψ₀ d₀ ih =>
    intro Γ hEq; obtain ⟨d₀', hd₀'⟩ := ih hEq
    exact ⟨.orR₁ φ₀ ψ₀ d₀', by simp only [h_orR₁]; omega⟩
  | @impL Γ' Δ' φ₀ ψ₀ d₁ d₂ ih₁ ih₂ =>
    intro Γ hEq
    rcases eq_or_ne src (φ₀.imp ψ₀) with rfl | hNe
    · obtain rfl := (Multiset.cons_inj_right (φ₀.imp ψ₀)).mp hEq; exact hImp d₁ d₂ rfl
    · obtain ⟨Γ₀, rfl, rfl⟩ := multiset_cons_eq_cons_ne hNe.symm hEq
      obtain ⟨d₁', hd₁'⟩ := ih₁ (Multiset.cons_swap (φ₀.imp ψ₀) src Γ₀)
      obtain ⟨d₂', hd₂'⟩ := ih₂ (Multiset.cons_swap ψ₀ src Γ₀)
      exact ⟨castAnt (add_cons₁ T (φ₀.imp ψ₀) Γ₀)
        (.impL (castAnt (add_cons₁ T (φ₀.imp ψ₀) Γ₀).symm d₁')
          (castAnt (add_cons₁ T ψ₀ Γ₀).symm d₂')), by simp only [height_castAnt, h_impL]; omega⟩
  | @impR Γ' φ₀ ψ₀ d₀ ih =>
    intro Γ hEq; obtain rfl : Γ' = src ::ₘ Γ := hEq
    obtain ⟨d₀', hd₀'⟩ := ih (Multiset.cons_swap φ₀ src Γ)
    exact ⟨.impR (castAnt (add_cons₁ T φ₀ Γ).symm d₀'),
      by simp only [height_castAnt, h_impR]; omega⟩
  | @modalSeq Γ' φ₀ ψ₀ d₀ =>
    intro Γ hEq; obtain ⟨Γ₀, rfl, rfl⟩ := multiset_cons_eq_cons_ne (hNoBox φ₀).symm hEq
    exact ⟨castAnt (add_cons₁ T (.box φ₀) Γ₀) (.modalSeq (T + Γ₀) d₀),
      by simp only [height_castAnt, h_mSeq, le_refl]⟩

/-- Height-preserving invertibility of `L∧` in $\mathbf{G3iM^w}$. -/
theorem G3iMwDeriv.andL_inv_height {Γ Δ : Multiset (IntModalFormula P)}
    {φ ψ : IntModalFormula P} (d : G3iMwDeriv ⟨φ.and ψ ::ₘ Γ, Δ⟩) :
    ∃ d' : G3iMwDeriv ⟨φ ::ₘ ψ ::ₘ Γ, Δ⟩, d'.height ≤ d.height := by
  obtain ⟨d', hd'⟩ := replaceAnt_height (φ.and ψ) (φ ::ₘ {ψ}) (by simp) (by simp) (by simp)
    (fun d₀ h ↦ by
      obtain ⟨rfl, rfl⟩ := IntModalFormula.and.inj h
      exact ⟨castAnt (cons_singleton_add _ _ _).symm d₀,
        by rw [height_castAnt]; exact Nat.le_succ _⟩)
    (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h) d rfl
  exact ⟨castAnt (cons_singleton_add φ ψ Γ) d', by rw [height_castAnt]; exact hd'⟩

/-- Invertibility of `L∧` for $\mathbf{G3iM^w}$ provability. -/
theorem G3iMwProves.andL_inv {Γ Δ : Multiset (IntModalFormula P)}
    {φ ψ : IntModalFormula P} (h : G3iMwProves ⟨φ.and ψ ::ₘ Γ, Δ⟩) :
    G3iMwProves ⟨φ ::ₘ ψ ::ₘ Γ, Δ⟩ :=
  let ⟨d⟩ := g3iMwProves_iff.mp h; g3iMwProves_iff.mpr ⟨d.andL_inv_height.choose⟩

private lemma andR_inv_aux (φ ψ : IntModalFormula P) :
    ∀ {S : ModalSequent P} (d : G3iMwDeriv S), S.succ = {φ.and ψ} →
      ∃ (d₁ : G3iMwDeriv ⟨S.ant, {φ}⟩) (d₂ : G3iMwDeriv ⟨S.ant, {ψ}⟩),
        d₁.height ≤ d.height ∧ d₂.height ≤ d.height := by
  intro S d
  induction d with
  | ax _ _ | orR₀ _ _ _ | orR₁ _ _ _ | impR _ | modalSeq _ _ =>
    intro hEq; cases Multiset.singleton_inj.mp hEq
  | botL Γ' _ _ =>
    intro _; exact ⟨.botL Γ' {φ} (by simp), .botL Γ' {ψ} (by simp), by simp, by simp⟩
  | andL _ ih =>
    intro hEq; obtain ⟨d₁, d₂, h₁, h₂⟩ := ih hEq
    exact ⟨.andL d₁, .andL d₂, by rw [h_andL, h_andL]; omega, by rw [h_andL, h_andL]; omega⟩
  | @andR _ _ _ d₁ d₂ =>
    intro hEq; obtain ⟨rfl, rfl⟩ := IntModalFormula.and.inj (Multiset.singleton_inj.mp hEq)
    rw [h_andR]; exact ⟨d₁, d₂, by omega, by omega⟩
  | orL _ _ ih₁ ih₂ =>
    intro hEq; obtain ⟨d₁l, d₁r, h₁l, h₁r⟩ := ih₁ hEq; obtain ⟨d₂l, d₂r, h₂l, h₂r⟩ := ih₂ hEq
    exact ⟨.orL d₁l d₂l, .orL d₁r d₂r, by rw [h_orL, h_orL]; omega, by rw [h_orL, h_orL]; omega⟩
  | impL d₁ _ _ ih₂ =>
    intro hEq; obtain ⟨d₂l, d₂r, h₂l, h₂r⟩ := ih₂ hEq
    exact ⟨.impL d₁ d₂l, .impL d₁ d₂r,
      by rw [h_impL, h_impL]; omega, by rw [h_impL, h_impL]; omega⟩

/-- Height-preserving invertibility of `R∧` in $\mathbf{G3iM^w}$. -/
theorem G3iMwDeriv.andR_inv_height {Γ : Multiset (IntModalFormula P)}
    {φ ψ : IntModalFormula P} (d : G3iMwDeriv ⟨Γ, {φ.and ψ}⟩) :
    ∃ (d₁ : G3iMwDeriv ⟨Γ, {φ}⟩) (d₂ : G3iMwDeriv ⟨Γ, {ψ}⟩),
      d₁.height ≤ d.height ∧ d₂.height ≤ d.height := andR_inv_aux φ ψ d rfl

/-- Left projection of `R∧` invertibility for $\mathbf{G3iM^w}$ provability. -/
theorem G3iMwProves.andR_inv_left {Γ : Multiset (IntModalFormula P)}
    {φ ψ : IntModalFormula P} (h : G3iMwProves ⟨Γ, {φ.and ψ}⟩) : G3iMwProves ⟨Γ, {φ}⟩ :=
  let ⟨d⟩ := g3iMwProves_iff.mp h; g3iMwProves_iff.mpr ⟨d.andR_inv_height.choose⟩

/-- Right projection of `R∧` invertibility for $\mathbf{G3iM^w}$ provability. -/
theorem G3iMwProves.andR_inv_right {Γ : Multiset (IntModalFormula P)}
    {φ ψ : IntModalFormula P} (h : G3iMwProves ⟨Γ, {φ.and ψ}⟩) : G3iMwProves ⟨Γ, {ψ}⟩ :=
  let ⟨d⟩ := g3iMwProves_iff.mp h; g3iMwProves_iff.mpr ⟨d.andR_inv_height.choose_spec.choose⟩

/-- Height-preserving invertibility of `L∨` in $\mathbf{G3iM^w}$. -/
theorem G3iMwDeriv.orL_inv_height {Γ Δ : Multiset (IntModalFormula P)}
    {φ ψ : IntModalFormula P} (d : G3iMwDeriv ⟨φ.or ψ ::ₘ Γ, Δ⟩) :
    ∃ (d₁ : G3iMwDeriv ⟨φ ::ₘ Γ, Δ⟩) (d₂ : G3iMwDeriv ⟨ψ ::ₘ Γ, Δ⟩),
      d₁.height ≤ d.height ∧ d₂.height ≤ d.height := by
  obtain ⟨d₁, hd₁⟩ := replaceAnt_height (φ.or ψ) {φ} (by simp) (by simp) (by simp)
    (fun _ h ↦ by cases h)
    (fun d₁ _ h ↦ by
      obtain ⟨rfl, rfl⟩ := IntModalFormula.or.inj h
      exact ⟨castAnt (Multiset.singleton_add _ _).symm d₁,
        by rw [height_castAnt]; exact Nat.le_succ_of_le (le_max_left _ _)⟩)
    (fun _ _ h ↦ by cases h) d rfl
  obtain ⟨d₂, hd₂⟩ := replaceAnt_height (φ.or ψ) {ψ} (by simp) (by simp) (by simp)
    (fun _ h ↦ by cases h)
    (fun _ d₂ h ↦ by
      obtain ⟨rfl, rfl⟩ := IntModalFormula.or.inj h
      exact ⟨castAnt (Multiset.singleton_add _ _).symm d₂,
        by rw [height_castAnt]; exact Nat.le_succ_of_le (le_max_right _ _)⟩)
    (fun _ _ h ↦ by cases h) d rfl
  exact ⟨castAnt (Multiset.singleton_add φ Γ) d₁, castAnt (Multiset.singleton_add ψ Γ) d₂,
    by rw [height_castAnt]; exact hd₁, by rw [height_castAnt]; exact hd₂⟩

/-- Left branch of `L∨` invertibility for $\mathbf{G3iM^w}$ provability. -/
theorem G3iMwProves.orL_inv_left {Γ Δ : Multiset (IntModalFormula P)}
    {φ ψ : IntModalFormula P} (h : G3iMwProves ⟨φ.or ψ ::ₘ Γ, Δ⟩) :
    G3iMwProves ⟨φ ::ₘ Γ, Δ⟩ :=
  let ⟨d⟩ := g3iMwProves_iff.mp h; g3iMwProves_iff.mpr ⟨d.orL_inv_height.choose⟩

/-- Right branch of `L∨` invertibility for $\mathbf{G3iM^w}$ provability. -/
theorem G3iMwProves.orL_inv_right {Γ Δ : Multiset (IntModalFormula P)}
    {φ ψ : IntModalFormula P} (h : G3iMwProves ⟨φ.or ψ ::ₘ Γ, Δ⟩) :
    G3iMwProves ⟨ψ ::ₘ Γ, Δ⟩ :=
  let ⟨d⟩ := g3iMwProves_iff.mp h; g3iMwProves_iff.mpr ⟨d.orL_inv_height.choose_spec.choose⟩

private lemma impR_inv_aux (φ ψ : IntModalFormula P) :
    ∀ {S : ModalSequent P} (d : G3iMwDeriv S), S.succ = {φ.imp ψ} →
      ∃ d' : G3iMwDeriv ⟨φ ::ₘ S.ant, {ψ}⟩, d'.height ≤ d.height := by
  intro S d
  induction d with
  | ax _ _ | andR _ _ | orR₀ _ _ _ | orR₁ _ _ _ | modalSeq _ _ =>
    intro hEq; cases Multiset.singleton_inj.mp hEq
  | botL Γ' _ _ =>
    intro _; exact ⟨castAnt (Multiset.cons_swap .bot φ Γ') (.botL (φ ::ₘ Γ') {ψ} (by simp)),
      by simp⟩
  | @andL Γ' _ φ₀ ψ₀ _ ih =>
    intro hEq; obtain ⟨d₀', hd₀'⟩ := ih hEq
    exact ⟨castAnt (Multiset.cons_swap (φ₀.and ψ₀) φ Γ')
      (.andL (castAnt (cons_swap₂ φ φ₀ ψ₀ Γ') d₀')), by simp only [height_castAnt, h_andL]; omega⟩
  | @orL Γ' _ φ₀ ψ₀ _ _ ih₁ ih₂ =>
    intro hEq; obtain ⟨d₁', hd₁'⟩ := ih₁ hEq; obtain ⟨d₂', hd₂'⟩ := ih₂ hEq
    exact ⟨castAnt (Multiset.cons_swap (φ₀.or ψ₀) φ Γ') (.orL
      (castAnt (Multiset.cons_swap φ φ₀ Γ') d₁') (castAnt (Multiset.cons_swap φ ψ₀ Γ') d₂')),
      by simp only [height_castAnt, h_orL]; omega⟩
  | @impL Γ' _ φ₀ ψ₀ d₁ _ _ ih₂ =>
    intro hEq; obtain ⟨d₁', hd₁'⟩ := d₁.weakL_height φ; obtain ⟨d₂', hd₂'⟩ := ih₂ hEq
    exact ⟨castAnt (Multiset.cons_swap (φ₀.imp ψ₀) φ Γ') (.impL
      (castAnt (Multiset.cons_swap φ (φ₀.imp ψ₀) Γ') d₁')
      (castAnt (Multiset.cons_swap φ ψ₀ Γ') d₂')), by simp only [height_castAnt, h_impL]; omega⟩
  | @impR _ _ _ d₀ =>
    intro hEq; obtain ⟨rfl, rfl⟩ := IntModalFormula.imp.inj (Multiset.singleton_inj.mp hEq)
    rw [h_impR]; exact ⟨d₀, Nat.le_succ _⟩

/-- Height-preserving invertibility of `R→` in $\mathbf{G3iM^w}$. -/
theorem G3iMwDeriv.impR_inv_height {Γ : Multiset (IntModalFormula P)}
    {φ ψ : IntModalFormula P} (d : G3iMwDeriv ⟨Γ, {φ.imp ψ}⟩) :
    ∃ d' : G3iMwDeriv ⟨φ ::ₘ Γ, {ψ}⟩, d'.height ≤ d.height := impR_inv_aux φ ψ d rfl

/-- Invertibility of `R→` for $\mathbf{G3iM^w}$ provability. -/
theorem G3iMwProves.impR_inv {Γ : Multiset (IntModalFormula P)}
    {φ ψ : IntModalFormula P} (h : G3iMwProves ⟨Γ, {φ.imp ψ}⟩) :
    G3iMwProves ⟨φ ::ₘ Γ, {ψ}⟩ :=
  let ⟨d⟩ := g3iMwProves_iff.mp h; g3iMwProves_iff.mpr ⟨d.impR_inv_height.choose⟩

/-- Height-preserving implication inversion in $\mathbf{G3iM^w}$. -/
theorem G3iMwDeriv.impInv_height {Γ Δ : Multiset (IntModalFormula P)}
    {φ ψ : IntModalFormula P} (d : G3iMwDeriv ⟨φ.imp ψ ::ₘ Γ, Δ⟩) :
    ∃ d' : G3iMwDeriv ⟨ψ ::ₘ Γ, Δ⟩, d'.height ≤ d.height := by
  obtain ⟨d', hd'⟩ := replaceAnt_height (φ.imp ψ) {ψ} (by simp) (by simp) (by simp)
    (fun _ h ↦ by cases h) (fun _ _ h ↦ by cases h)
    (fun _ d₂ h ↦ by
      obtain ⟨rfl, rfl⟩ := IntModalFormula.imp.inj h
      exact ⟨castAnt (Multiset.singleton_add _ _).symm d₂,
        by rw [height_castAnt]; exact Nat.le_succ_of_le (le_max_right _ _)⟩)
    d rfl
  exact ⟨castAnt (Multiset.singleton_add ψ Γ) d', by rw [height_castAnt]; exact hd'⟩

/-- Implication inversion for $\mathbf{G3iM^w}$ provability. -/
theorem G3iMwProves.impInv {Γ Δ : Multiset (IntModalFormula P)}
    {φ ψ : IntModalFormula P} (h : G3iMwProves ⟨φ.imp ψ ::ₘ Γ, Δ⟩) : G3iMwProves ⟨ψ ::ₘ Γ, Δ⟩ :=
  let ⟨d⟩ := g3iMwProves_iff.mp h; g3iMwProves_iff.mpr ⟨d.impInv_height.choose⟩

private lemma not_g3iMwDeriv_var_var {p q : P} (hpq : p ≠ q) {S : ModalSequent P}
    (d : G3iMwDeriv S) (hA : S.ant = {.var p}) (hS : S.succ = {.var q}) : False := by
  cases d with
  | ax _ _ =>
    exact hpq ((IntModalFormula.var.inj (multiset_singleton_eq_cons hA.symm).1).trans
      (IntModalFormula.var.inj (Multiset.singleton_inj.mp hS)))
  | botL _ _ _ | andL _ | orL _ _ | impL _ _ | modalSeq _ _ =>
    cases (multiset_singleton_eq_cons hA.symm).1
  | andR _ _ | orR₀ _ _ _ | orR₁ _ _ _ | impR _ => cases Multiset.singleton_inj.mp hS

/-- Counterexample showing $M^{\mathrm{seq}}_\Box$ is not invertible in $\mathbf{G3iM^w}$:
`□p, □q ⇒ □q` is derivable while `p ⇒ q` is not for distinct atoms `p ≠ q`. -/
theorem G3iMwProves.modalSeq_not_invertible {p q : P} (hpq : p ≠ q) :
    G3iMwProves ⟨{.box (.var p), .box (.var q)}, {.box (.var q)}⟩ ∧
      ¬ G3iMwProves ⟨{.var p}, {.var q}⟩ := by
  refine ⟨?_, fun ⟨d⟩ ↦ not_g3iMwDeriv_var_var hpq d rfl rfl⟩
  rw [g3iMwProves_iff]
  have hsw : (.box (.var q) ::ₘ ({.box (.var p)} : Multiset (IntModalFormula P))) =
      {.box (.var p), .box (.var q)} :=
    Multiset.cons_swap (IntModalFormula.box (.var q)) (IntModalFormula.box (.var p)) 0
  exact ⟨hsw ▸ G3iMwDeriv.modalSeq {.box (.var p)} (.ax q 0)⟩

/-- Concrete `Bool` witness (`true ≠ false`) showing $M^{\mathrm{seq}}_\Box$ is not invertible
in $\mathbf{G3iM^w}$. -/
theorem G3iMwProves.modalSeq_not_invertible_bool :
    G3iMwProves ⟨{.box (.var true), .box (.var false)}, {.box (.var false)}⟩ ∧
      ¬ G3iMwProves ⟨{.var true}, {.var false}⟩ :=
  G3iMwProves.modalSeq_not_invertible (by decide)

/-! ### 3. Contraction, Cut Elimination, and List Connectives -/

private lemma contrL_aux :
    ∀ (n : ℕ) {S : ModalSequent P} (d : G3iMwDeriv S), d.height ≤ n →
      ∀ {Γ : Multiset (IntModalFormula P)} (φ : IntModalFormula P),
        S.ant = φ ::ₘ φ ::ₘ Γ → ∃ d' : G3iMwDeriv ⟨φ ::ₘ Γ, S.succ⟩, d'.height ≤ d.height := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S d hn Γ φ hEq
    cases d with
    | ax p _ =>
      rcases eq_or_ne (IntModalFormula.var p) φ with rfl | hne
      · obtain rfl := (Multiset.cons_inj_right _).mp hEq; exact ⟨.ax p Γ, by simp⟩
      · obtain ⟨Γ₀, _, hΓ⟩ := multiset_cons_eq_cons_ne hne hEq
        exact ⟨castAnt hΓ.symm (.ax p Γ₀), by simp⟩
    | botL _ Δ' hΔ =>
      rcases eq_or_ne IntModalFormula.bot φ with rfl | hne
      · obtain rfl := (Multiset.cons_inj_right _).mp hEq; exact ⟨.botL Γ Δ' hΔ, by simp⟩
      · obtain ⟨Γ₀, _, hΓ⟩ := multiset_cons_eq_cons_ne hne hEq
        exact ⟨castAnt hΓ.symm (.botL Γ₀ Δ' hΔ), by simp⟩
    | @andL _ _ φ₀ ψ₀ d₀ =>
      rw [h_andL] at hn; have hn' : d₀.height < n := Nat.lt_of_succ_le hn
      rcases eq_or_ne (φ₀.and ψ₀) φ with rfl | hne
      · obtain rfl := (Multiset.cons_inj_right _).mp hEq
        obtain ⟨d₀', hd₀'⟩ := (castAnt (cons_swap₂ (φ₀.and ψ₀) φ₀ ψ₀ Γ).symm d₀).andL_inv_height
        rw [height_castAnt] at hd₀'
        obtain ⟨d₁, hd₁⟩ := ih d₀'.height (lt_of_le_of_lt hd₀' hn') d₀' le_rfl
          (Γ := ψ₀ ::ₘ ψ₀ ::ₘ Γ) φ₀ (by simp only [← Multiset.singleton_add]; ac_rfl)
        obtain ⟨d₂, hd₂⟩ := ih d₁.height (lt_of_le_of_lt (hd₁.trans hd₀') hn') d₁ le_rfl
          (Γ := φ₀ ::ₘ Γ) ψ₀ (by simp only [← Multiset.singleton_add]; ac_rfl)
        exact ⟨.andL (castAnt (Multiset.cons_swap ψ₀ φ₀ Γ) d₂),
          by simp only [height_castAnt, h_andL]; omega⟩
      · obtain ⟨Γ₁, rfl, rfl⟩ := multiset_cons_eq_cons₂_ne hne hEq
        obtain ⟨d₀', hd₀'⟩ := ih d₀.height hn' d₀ le_rfl (Γ := φ₀ ::ₘ ψ₀ ::ₘ Γ₁) φ
          (by simp only [← Multiset.singleton_add]; ac_rfl)
        exact ⟨castAnt (Multiset.cons_swap φ (φ₀.and ψ₀) Γ₁).symm
          (.andL (castAnt (cons_swap₂ φ φ₀ ψ₀ Γ₁) d₀')),
          by simp only [height_castAnt, h_andL]; omega⟩
    | @andR Γ' _ _ d₁ d₂ =>
      obtain rfl : Γ' = φ ::ₘ φ ::ₘ Γ := hEq; rw [h_andR] at hn
      obtain ⟨d₁', hd₁'⟩ := ih d₁.height (by omega) d₁ le_rfl φ rfl
      obtain ⟨d₂', hd₂'⟩ := ih d₂.height (by omega) d₂ le_rfl φ rfl
      exact ⟨.andR d₁' d₂', by simp only [h_andR]; omega⟩
    | @orL _ _ φ₀ ψ₀ d₁ d₂ =>
      rw [h_orL] at hn; have h1lt : d₁.height < n := by omega
      have h2lt : d₂.height < n := by omega
      rcases eq_or_ne (φ₀.or ψ₀) φ with rfl | hne
      · obtain rfl := (Multiset.cons_inj_right _).mp hEq
        obtain ⟨d₁a, _, hd₁a, _⟩ :=
          (castAnt (Multiset.cons_swap φ₀ (φ₀.or ψ₀) Γ) d₁).orL_inv_height
        obtain ⟨_, d₂b, _, hd₂b⟩ :=
          (castAnt (Multiset.cons_swap ψ₀ (φ₀.or ψ₀) Γ) d₂).orL_inv_height
        rw [height_castAnt] at hd₁a hd₂b
        obtain ⟨d₁', hd₁'⟩ := ih d₁a.height (lt_of_le_of_lt hd₁a h1lt) d₁a le_rfl φ₀ rfl
        obtain ⟨d₂', hd₂'⟩ := ih d₂b.height (lt_of_le_of_lt hd₂b h2lt) d₂b le_rfl ψ₀ rfl
        exact ⟨.orL d₁' d₂', by simp only [h_orL]; omega⟩
      · obtain ⟨Γ₁, rfl, rfl⟩ := multiset_cons_eq_cons₂_ne hne hEq
        obtain ⟨d₁', hd₁'⟩ := ih d₁.height h1lt d₁ le_rfl (Γ := φ₀ ::ₘ Γ₁) φ
          (by simp only [← Multiset.singleton_add]; ac_rfl)
        obtain ⟨d₂', hd₂'⟩ := ih d₂.height h2lt d₂ le_rfl (Γ := ψ₀ ::ₘ Γ₁) φ
          (by simp only [← Multiset.singleton_add]; ac_rfl)
        exact ⟨castAnt (Multiset.cons_swap φ (φ₀.or ψ₀) Γ₁).symm (.orL
          (castAnt (Multiset.cons_swap φ φ₀ Γ₁) d₁') (castAnt (Multiset.cons_swap φ ψ₀ Γ₁) d₂')),
          by simp only [height_castAnt, h_orL]; omega⟩
    | @orR₀ Γ' φ₀ ψ₀ d₀ =>
      obtain rfl : Γ' = φ ::ₘ φ ::ₘ Γ := hEq; rw [h_orR₀] at hn
      obtain ⟨d₀', hd₀'⟩ := ih d₀.height (Nat.lt_of_succ_le hn) d₀ le_rfl φ rfl
      exact ⟨.orR₀ φ₀ ψ₀ d₀', by simp only [h_orR₀]; omega⟩
    | @orR₁ Γ' φ₀ ψ₀ d₀ =>
      obtain rfl : Γ' = φ ::ₘ φ ::ₘ Γ := hEq; rw [h_orR₁] at hn
      obtain ⟨d₀', hd₀'⟩ := ih d₀.height (Nat.lt_of_succ_le hn) d₀ le_rfl φ rfl
      exact ⟨.orR₁ φ₀ ψ₀ d₀', by simp only [h_orR₁]; omega⟩
    | @impL _ _ φ₀ ψ₀ d₁ d₂ =>
      rw [h_impL] at hn; have h1lt : d₁.height < n := by omega
      have h2lt : d₂.height < n := by omega
      rcases eq_or_ne (φ₀.imp ψ₀) φ with rfl | hne
      · obtain rfl := (Multiset.cons_inj_right _).mp hEq
        obtain ⟨d₁', hd₁'⟩ := ih d₁.height h1lt d₁ le_rfl (φ₀.imp ψ₀) rfl
        obtain ⟨d₂a, hd₂a⟩ := (castAnt (Multiset.cons_swap ψ₀ (φ₀.imp ψ₀) Γ) d₂).impInv_height
        rw [height_castAnt] at hd₂a
        obtain ⟨d₂', hd₂'⟩ := ih d₂a.height (lt_of_le_of_lt hd₂a h2lt) d₂a le_rfl ψ₀ rfl
        exact ⟨.impL d₁' d₂', by simp only [h_impL]; omega⟩
      · obtain ⟨Γ₁, rfl, rfl⟩ := multiset_cons_eq_cons₂_ne hne hEq
        obtain ⟨d₁', hd₁'⟩ := ih d₁.height h1lt d₁ le_rfl (Γ := φ₀.imp ψ₀ ::ₘ Γ₁) φ
          (by simp only [← Multiset.singleton_add]; ac_rfl)
        obtain ⟨d₂', hd₂'⟩ := ih d₂.height h2lt d₂ le_rfl (Γ := ψ₀ ::ₘ Γ₁) φ
          (by simp only [← Multiset.singleton_add]; ac_rfl)
        exact ⟨castAnt (Multiset.cons_swap φ (φ₀.imp ψ₀) Γ₁).symm (.impL
          (castAnt (Multiset.cons_swap φ (φ₀.imp ψ₀) Γ₁) d₁')
          (castAnt (Multiset.cons_swap φ ψ₀ Γ₁) d₂')),
          by simp only [height_castAnt, h_impL]; omega⟩
    | @impR Γ' φ₀ _ d₀ =>
      obtain rfl : Γ' = φ ::ₘ φ ::ₘ Γ := hEq; rw [h_impR] at hn
      obtain ⟨d₀', hd₀'⟩ := ih d₀.height (Nat.lt_of_succ_le hn) d₀ le_rfl φ (cons_swap₂ φ₀ φ φ Γ)
      exact ⟨.impR (castAnt (Multiset.cons_swap φ φ₀ Γ) d₀'),
        by simp only [height_castAnt, h_impR]; omega⟩
    | @modalSeq _ φ₀ _ d₀ =>
      rcases eq_or_ne (IntModalFormula.box φ₀) φ with rfl | hne
      · obtain rfl := (Multiset.cons_inj_right _).mp hEq; exact ⟨.modalSeq Γ d₀, le_rfl⟩
      · obtain ⟨Γ₀, _, hΓ⟩ := multiset_cons_eq_cons_ne hne hEq
        exact ⟨castAnt hΓ.symm (.modalSeq Γ₀ d₀), by simp only [height_castAnt, h_mSeq, le_refl]⟩

/-- Height-preserving left contraction admissibility in $\mathbf{G3iM^w}$. -/
theorem G3iMwDeriv.contrL_height {Γ Δ : Multiset (IntModalFormula P)}
    (φ : IntModalFormula P) (d : G3iMwDeriv ⟨φ ::ₘ φ ::ₘ Γ, Δ⟩) :
    ∃ d' : G3iMwDeriv ⟨φ ::ₘ Γ, Δ⟩, d'.height ≤ d.height :=
  contrL_aux d.height d le_rfl φ rfl

/-- Left contraction admissibility for $\mathbf{G3iM^w}$ provability. -/
theorem G3iMwProves.contrL {Γ Δ : Multiset (IntModalFormula P)} (φ : IntModalFormula P)
    (h : G3iMwProves ⟨φ ::ₘ φ ::ₘ Γ, Δ⟩) : G3iMwProves ⟨φ ::ₘ Γ, Δ⟩ :=
  let ⟨d⟩ := g3iMwProves_iff.mp h; let ⟨d', _⟩ := d.contrL_height φ; g3iMwProves_iff.mpr ⟨d'⟩

private lemma cut_of_right_d₁ {Γ Δ : Multiset (IntModalFormula P)} {φ : IntModalFormula P}
    (hNoVar : ∀ p : P, φ ≠ .var p) (hNoBot : φ ≠ .bot)
    (d₁ : G3iMwDeriv ⟨Γ, {φ}⟩) {S₂ : ModalSequent P} (d₂ : G3iMwDeriv S₂)
    (hA₂ : S₂.ant = φ ::ₘ Γ) (hS₂ : S₂.succ = Δ)
    (ihH : ∀ {Γ' Δ' : Multiset (IntModalFormula P)}
      (d₁' : G3iMwDeriv ⟨Γ', {φ}⟩) (d₂' : G3iMwDeriv ⟨φ ::ₘ Γ', Δ'⟩),
      d₁'.height + d₂'.height < d₁.height + d₂.height → G3iMwProves ⟨Γ', Δ'⟩)
    (hAnd : ∀ {Γ' φ₀ ψ₀}, G3iMwDeriv ⟨φ₀ ::ₘ ψ₀ ::ₘ Γ', Δ⟩ →
      φ = φ₀.and ψ₀ → Γ' = Γ → G3iMwProves ⟨Γ, Δ⟩)
    (hOr : ∀ {Γ' φ₀ ψ₀}, G3iMwDeriv ⟨φ₀ ::ₘ Γ', Δ⟩ → G3iMwDeriv ⟨ψ₀ ::ₘ Γ', Δ⟩ →
      φ = φ₀.or ψ₀ → Γ' = Γ → G3iMwProves ⟨Γ, Δ⟩)
    (hImp : ∀ {Γ' φ₀ ψ₀} (d₂a : G3iMwDeriv ⟨φ₀.imp ψ₀ ::ₘ Γ', {φ₀}⟩),
      G3iMwDeriv ⟨ψ₀ ::ₘ Γ', Δ⟩ → φ = φ₀.imp ψ₀ → Γ' = Γ →
      d₂a.height < d₂.height → G3iMwProves ⟨Γ, Δ⟩)
    (hBox : ∀ {Γ' α₀ ψ₀}, G3iMwDeriv ⟨{α₀}, {ψ₀}⟩ →
      φ = .box α₀ → Γ' = Γ → Δ = {.box ψ₀} → G3iMwProves ⟨Γ, Δ⟩) :
    G3iMwProves ⟨Γ, Δ⟩ := by
  cases d₂ with
  | ax p _ =>
    subst hS₂; obtain ⟨Γ₀, rfl, _⟩ := multiset_cons_eq_cons_ne (hNoVar p) hA₂.symm
    exact g3iMwProves_iff.mpr ⟨.ax p Γ₀⟩
  | botL _ Δ' hΔ =>
    subst hS₂; obtain ⟨Γ₀, rfl, _⟩ := multiset_cons_eq_cons_ne hNoBot hA₂.symm
    exact g3iMwProves_iff.mpr ⟨.botL Γ₀ Δ' hΔ⟩
  | @andL Γ' _ φ₀ ψ₀ d₂' =>
    subst hS₂
    rcases eq_or_ne φ (φ₀.and ψ₀) with hEq | hNe
    · exact hAnd (Γ' := Γ') d₂' hEq (by rw [hEq] at hA₂; exact (Multiset.cons_inj_right _).mp hA₂)
    · obtain ⟨Γ₀, rfl, hΓ'⟩ := multiset_cons_eq_cons_ne hNe hA₂.symm
      obtain ⟨d₁', hd₁'⟩ := d₁.andL_inv_height
      have hsw : φ₀ ::ₘ ψ₀ ::ₘ Γ' = φ ::ₘ (φ₀ ::ₘ ψ₀ ::ₘ Γ₀) := by
        rw [hΓ']; exact (cons_swap₂ φ φ₀ ψ₀ Γ₀).symm
      exact proves_map .andL (ihH d₁' (castAnt hsw d₂') (by rw [h_andL, height_castAnt]; omega))
  | @andR Γ' _ _ d₂a d₂b =>
    obtain rfl : Γ' = φ ::ₘ Γ := hA₂; subst hS₂
    exact proves_map₂ .andR
      (ihH d₁ d₂a (by rw [h_andR]; omega)) (ihH d₁ d₂b (by rw [h_andR]; omega))
  | @orL Γ' _ φ₀ ψ₀ d₂a d₂b =>
    subst hS₂
    rcases eq_or_ne φ (φ₀.or ψ₀) with hEq | hNe
    · exact hOr (Γ' := Γ') d₂a d₂b hEq
        (by rw [hEq] at hA₂; exact (Multiset.cons_inj_right _).mp hA₂)
    · obtain ⟨Γ₀, rfl, hΓ'⟩ := multiset_cons_eq_cons_ne hNe hA₂.symm
      obtain ⟨d₁a, d₁b, hd₁a, hd₁b⟩ := d₁.orL_inv_height
      have hswA : φ₀ ::ₘ Γ' = φ ::ₘ φ₀ ::ₘ Γ₀ := by rw [hΓ', Multiset.cons_swap]
      have hswB : ψ₀ ::ₘ Γ' = φ ::ₘ ψ₀ ::ₘ Γ₀ := by rw [hΓ', Multiset.cons_swap]
      exact proves_map₂ .orL
        (ihH d₁a (castAnt hswA d₂a) (by rw [h_orL, height_castAnt]; omega))
        (ihH d₁b (castAnt hswB d₂b) (by rw [h_orL, height_castAnt]; omega))
  | @orR₀ Γ' α β d₂' =>
    obtain rfl : Γ' = φ ::ₘ Γ := hA₂; subst hS₂
    exact proves_map (.orR₀ α β) (ihH d₁ d₂' (by rw [h_orR₀]; omega))
  | @orR₁ Γ' α β d₂' =>
    obtain rfl : Γ' = φ ::ₘ Γ := hA₂; subst hS₂
    exact proves_map (.orR₁ α β) (ihH d₁ d₂' (by rw [h_orR₁]; omega))
  | @impL Γ' _ φ₀ ψ₀ d₂a d₂b =>
    subst hS₂
    rcases eq_or_ne φ (φ₀.imp ψ₀) with hEq | hNe
    · exact hImp (Γ' := Γ') d₂a d₂b hEq
        (by rw [hEq] at hA₂; exact (Multiset.cons_inj_right _).mp hA₂) (by rw [h_impL]; omega)
    · obtain ⟨Γ₀, rfl, hΓ'⟩ := multiset_cons_eq_cons_ne hNe hA₂.symm
      obtain ⟨d₁', hd₁'⟩ := d₁.impInv_height
      have hswA : φ₀.imp ψ₀ ::ₘ Γ' = φ ::ₘ φ₀.imp ψ₀ ::ₘ Γ₀ := by rw [hΓ', Multiset.cons_swap]
      have hswB : ψ₀ ::ₘ Γ' = φ ::ₘ ψ₀ ::ₘ Γ₀ := by rw [hΓ', Multiset.cons_swap]
      exact proves_map₂ .impL
        (ihH d₁ (castAnt hswA d₂a) (by rw [h_impL, height_castAnt]; omega))
        (ihH d₁' (castAnt hswB d₂b) (by rw [h_impL, height_castAnt]; omega))
  | @impR Γ' α _ d₂' =>
    obtain rfl : Γ' = φ ::ₘ Γ := hA₂; subst hS₂
    obtain ⟨d₁', hd₁'⟩ := d₁.weakL_height α
    exact proves_map .impR
      (ihH d₁' (castAnt (Multiset.cons_swap α φ Γ) d₂') (by rw [h_impR, height_castAnt]; omega))
  | @modalSeq Γ' α₀ _ d₂' =>
    rcases eq_or_ne φ (.box α₀) with hEq | hNe
    · exact hBox (Γ' := Γ') d₂' hEq
        (by rw [hEq] at hA₂; exact (Multiset.cons_inj_right _).mp hA₂) hS₂.symm
    · subst hS₂; obtain ⟨Γ₀, rfl, _⟩ := multiset_cons_eq_cons_ne hNe hA₂.symm
      exact g3iMwProves_iff.mpr ⟨.modalSeq Γ₀ d₂'⟩

private lemma cut_aux :
    ∀ (w n : ℕ) {Γ Δ : Multiset (IntModalFormula P)} (φ : IntModalFormula P),
      φ.weight ≤ w → (d₁ : G3iMwDeriv ⟨Γ, {φ}⟩) → (d₂ : G3iMwDeriv ⟨φ ::ₘ Γ, Δ⟩) →
      d₁.height + d₂.height ≤ n → G3iMwProves ⟨Γ, Δ⟩ := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ihW =>
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihH =>
      intro Γ Δ φ hw d₁ d₂ hn
      have cutW : ∀ {Γ' Δ' : Multiset (IntModalFormula P)} (χ : IntModalFormula P),
          χ.weight < φ.weight → G3iMwProves ⟨Γ', {χ}⟩ → G3iMwProves ⟨χ ::ₘ Γ', Δ'⟩ →
          G3iMwProves ⟨Γ', Δ'⟩ := fun χ hlt h₁ h₂ ↦ by
        obtain ⟨da⟩ := g3iMwProves_iff.mp h₁; obtain ⟨db⟩ := g3iMwProves_iff.mp h₂
        exact ihW χ.weight (lt_of_lt_of_le hlt hw) (da.height + db.height) χ le_rfl da db le_rfl
      suffices ∀ {S₁ : ModalSequent P} (d₁' : G3iMwDeriv S₁),
          S₁.ant = Γ → S₁.succ = {φ} → d₁'.height + d₂.height ≤ n → G3iMwProves ⟨Γ, Δ⟩ from
        this d₁ rfl rfl hn
      intro S₁ d₁' hA₁ hS₁ hn'
      have cutH : ∀ {Γ' Δ' : Multiset (IntModalFormula P)}
          (da : G3iMwDeriv ⟨Γ', {φ}⟩) (db : G3iMwDeriv ⟨φ ::ₘ Γ', Δ'⟩),
          da.height + db.height < d₁'.height + d₂.height → G3iMwProves ⟨Γ', Δ'⟩ :=
        fun da db hlt ↦ ihH _ (lt_of_lt_of_le hlt hn') φ hw da db le_rfl
      cases d₁' with
      | ax p Γ' =>
        obtain rfl : Γ = .var p ::ₘ Γ' := hA₁.symm
        obtain rfl : φ = .var p := (Multiset.singleton_inj.mp hS₁).symm
        exact (g3iMwProves_iff.mpr ⟨d₂⟩).contrL (.var p)
      | botL Γ' _ _ =>
        obtain rfl : Γ = .bot ::ₘ Γ' := hA₁.symm
        exact g3iMwProves_iff.mpr ⟨.botL Γ' Δ (by simpa using d₂.isSingleConclusion)⟩
      | @andL Γ' Δ' α β d₁a =>
        obtain rfl : Γ = α.and β ::ₘ Γ' := hA₁.symm; obtain rfl : Δ' = {φ} := hS₁
        obtain ⟨d₂', hd₂'⟩ := (castAnt (Multiset.cons_swap φ (α.and β) Γ') d₂).andL_inv_height
        rw [height_castAnt] at hd₂'
        exact proves_map .andL (cutH d₁a (castAnt (cons_swap₂ φ α β Γ').symm d₂')
          (by rw [h_andL, height_castAnt]; omega))
      | @orL Γ' Δ' α β d₁a d₁b =>
        obtain rfl : Γ = α.or β ::ₘ Γ' := hA₁.symm; obtain rfl : Δ' = {φ} := hS₁
        obtain ⟨d₂a, d₂b, hd₂a, hd₂b⟩ :=
          (castAnt (Multiset.cons_swap φ (α.or β) Γ') d₂).orL_inv_height
        rw [height_castAnt] at hd₂a hd₂b
        exact proves_map₂ .orL (cutH d₁a (castAnt (Multiset.cons_swap α φ Γ') d₂a)
          (by rw [h_orL, height_castAnt]; omega)) (cutH d₁b
          (castAnt (Multiset.cons_swap β φ Γ') d₂b) (by rw [h_orL, height_castAnt]; omega))
      | @impL Γ' Δ' α β d₁a d₁b =>
        obtain rfl : Γ = α.imp β ::ₘ Γ' := hA₁.symm; obtain rfl : Δ' = {φ} := hS₁
        obtain ⟨d₂', hd₂'⟩ := (castAnt (Multiset.cons_swap φ (α.imp β) Γ') d₂).impInv_height
        rw [height_castAnt] at hd₂'
        exact proves_map (.impL d₁a) (cutH d₁b (castAnt (Multiset.cons_swap β φ Γ') d₂')
          (by rw [h_impL, height_castAnt]; omega))
      | @andR Γ' α β d₁a d₁b =>
        obtain rfl : Γ = Γ' := hA₁.symm
        obtain rfl : φ = α.and β := (Multiset.singleton_inj.mp hS₁).symm
        exact cut_of_right_d₁ (by simp) (by simp) (.andR d₁a d₁b) d₂ rfl rfl cutH
          (fun d₂' hEq hΓ' ↦ by
            subst hΓ'; obtain ⟨rfl, rfl⟩ := IntModalFormula.and.inj hEq
            exact cutW α (by simp; omega) (g3iMwProves_iff.mpr ⟨d₁a⟩)
              (cutW β (by simp; omega) (G3iMwProves.weakL α (g3iMwProves_iff.mpr ⟨d₁b⟩))
                (g3iMwProves_iff.mpr ⟨castAnt (Multiset.cons_swap α β _) d₂'⟩)))
          (fun _ _ hEq _ ↦ by cases hEq) (fun _ _ hEq _ _ ↦ by cases hEq)
          (fun _ hEq _ _ ↦ by cases hEq)
      | @orR₀ Γ' α β d₁a =>
        obtain rfl : Γ = Γ' := hA₁.symm
        obtain rfl : φ = α.or β := (Multiset.singleton_inj.mp hS₁).symm
        exact cut_of_right_d₁ (by simp) (by simp) (.orR₀ α β d₁a) d₂ rfl rfl cutH
          (fun _ hEq _ ↦ by cases hEq)
          (fun d₂a _ hEq hΓ' ↦ by
            subst hΓ'; obtain ⟨rfl, rfl⟩ := IntModalFormula.or.inj hEq
            exact cutW α (by simp; omega) (g3iMwProves_iff.mpr ⟨d₁a⟩) (g3iMwProves_iff.mpr ⟨d₂a⟩))
          (fun _ _ hEq _ _ ↦ by cases hEq) (fun _ hEq _ _ ↦ by cases hEq)
      | @orR₁ Γ' α β d₁a =>
        obtain rfl : Γ = Γ' := hA₁.symm
        obtain rfl : φ = α.or β := (Multiset.singleton_inj.mp hS₁).symm
        exact cut_of_right_d₁ (by simp) (by simp) (.orR₁ α β d₁a) d₂ rfl rfl cutH
          (fun _ hEq _ ↦ by cases hEq)
          (fun _ d₂b hEq hΓ' ↦ by
            subst hΓ'; obtain ⟨rfl, rfl⟩ := IntModalFormula.or.inj hEq
            exact cutW β (by simp; omega) (g3iMwProves_iff.mpr ⟨d₁a⟩) (g3iMwProves_iff.mpr ⟨d₂b⟩))
          (fun _ _ hEq _ _ ↦ by cases hEq) (fun _ hEq _ _ ↦ by cases hEq)
      | @impR Γ' α β d₁a =>
        obtain rfl : Γ = Γ' := hA₁.symm
        obtain rfl : φ = α.imp β := (Multiset.singleton_inj.mp hS₁).symm
        exact cut_of_right_d₁ (by simp) (by simp) (.impR d₁a) d₂ rfl rfl cutH
          (fun _ hEq _ ↦ by cases hEq) (fun _ _ hEq _ ↦ by cases hEq)
          (fun d₂a d₂b hEq hΓ' hlt₂ ↦ by
            subst hΓ'; obtain ⟨rfl, rfl⟩ := IntModalFormula.imp.inj hEq
            have hα := cutH (.impR d₁a) d₂a (Nat.add_lt_add_left hlt₂ _)
            exact cutW β (by simp; omega) (cutW α (by simp; omega) hα (g3iMwProves_iff.mpr ⟨d₁a⟩))
              (g3iMwProves_iff.mpr ⟨d₂b⟩))
          (fun _ hEq _ _ ↦ by cases hEq)
      | @modalSeq Γ' α₀ β₀ d₁a =>
        obtain rfl : Γ = .box α₀ ::ₘ Γ' := hA₁.symm
        obtain rfl : φ = .box β₀ := (Multiset.singleton_inj.mp hS₁).symm
        exact cut_of_right_d₁ (by simp) (by simp) (.modalSeq Γ' d₁a) d₂ rfl rfl cutH
          (fun _ hEq _ ↦ by cases hEq) (fun _ _ hEq _ ↦ by cases hEq)
          (fun _ _ hEq _ _ ↦ by cases hEq) fun d₂' hEq _ hS ↦ by
            obtain rfl := IntModalFormula.box.inj hEq; subst hS
            exact proves_map (.modalSeq Γ') (cutW β₀ (by simp) (g3iMwProves_iff.mpr ⟨d₁a⟩)
              (g3iMwProves_iff.mpr ⟨castAnt (Multiset.cons_swap α₀ β₀ 0) (d₂'.weakL α₀)⟩))

/-- Admissibility of single-conclusion cut in $\mathbf{G3iM^w}$. -/
theorem G3iMwProves.cut {Γ Δ : Multiset (IntModalFormula P)} {φ : IntModalFormula P}
    (h₁ : G3iMwProves ⟨Γ, {φ}⟩) (h₂ : G3iMwProves ⟨φ ::ₘ Γ, Δ⟩) : G3iMwProves ⟨Γ, Δ⟩ := by
  obtain ⟨d₁⟩ := g3iMwProves_iff.mp h₁; obtain ⟨d₂⟩ := g3iMwProves_iff.mp h₂
  exact cut_aux φ.weight (d₁.height + d₂.height) φ le_rfl d₁ d₂ le_rfl

/-- Multiplicative context-merging cut rule in $\mathbf{G3iM^w}$. -/
theorem G3iMwProves.cut_add {Γ₁ Γ₂ Δ : Multiset (IntModalFormula P)} {φ : IntModalFormula P}
    (h₁ : G3iMwProves ⟨Γ₁, {φ}⟩) (h₂ : G3iMwProves ⟨φ ::ₘ Γ₂, Δ⟩) :
    G3iMwProves ⟨Γ₁ + Γ₂, Δ⟩ :=
  G3iMwProves.cut (h₁.weakL_mono (Multiset.le_add_right Γ₁ Γ₂))
    (h₂.weakL_mono (Multiset.cons_le_cons φ (Multiset.le_add_left Γ₂ Γ₁)))

/-- Right introduction for finite list conjunctions `conjList l` in $\mathbf{G3iM^w}$. -/
theorem G3iMwProves.conjListR {Γ : Multiset (IntModalFormula P)} {l : List (IntModalFormula P)}
    (h : ∀ φ ∈ l, G3iMwProves ⟨Γ, {φ}⟩) : G3iMwProves ⟨Γ, {IntModalFormula.conjList l}⟩ := by
  induction l with
  | nil => rw [IntModalFormula.conjList_nil, IntModalFormula.top_def]
           exact g3iMwProves_iff.mpr ⟨.impR (.botL Γ _ (by simp))⟩
  | cons φ l ih =>
    rw [IntModalFormula.conjList_cons]
    exact proves_map₂ .andR (h φ (by simp)) (ih fun ψ hψ ↦ h ψ (by simp [hψ]))

/-- Left elimination for a member of a finite list conjunction `conjList l` in
$\mathbf{G3iM^w}$. -/
theorem G3iMwProves.conjListL_mem {Γ Δ : Multiset (IntModalFormula P)}
    {l : List (IntModalFormula P)} {φ : IntModalFormula P} (hmem : φ ∈ l)
    (h : G3iMwProves ⟨φ ::ₘ Γ, Δ⟩) : G3iMwProves ⟨IntModalFormula.conjList l ::ₘ Γ, Δ⟩ := by
  induction l generalizing Γ with
  | nil => simp at hmem
  | cons ψ l ih =>
    rw [IntModalFormula.conjList_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact proves_map (fun d ↦ .andL (Multiset.cons_swap _ _ _ ▸ d))
        (h.weakL (IntModalFormula.conjList l))
    · exact proves_map (fun d ↦ .andL (Multiset.cons_swap _ _ _ ▸ d))
        (ih hmem' (Multiset.cons_swap ψ φ Γ ▸ h.weakL ψ))

/-- Right introduction for a member of a finite list disjunction `disjList l` in
$\mathbf{G3iM^w}$. -/
theorem G3iMwProves.disjListR_mem {Γ : Multiset (IntModalFormula P)}
    {l : List (IntModalFormula P)} {φ : IntModalFormula P} (hmem : φ ∈ l)
    (h : G3iMwProves ⟨Γ, {φ}⟩) : G3iMwProves ⟨Γ, {IntModalFormula.disjList l}⟩ := by
  induction l with
  | nil => simp at hmem
  | cons ψ l ih =>
    rw [IntModalFormula.disjList_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact proves_map (.orR₀ _ _) h
    · exact proves_map (.orR₁ _ _) (ih hmem')

/-- Left elimination for finite list disjunctions `disjList l` in $\mathbf{G3iM^w}$. -/
theorem G3iMwProves.disjListL {Γ Δ : Multiset (IntModalFormula P)}
    {l : List (IntModalFormula P)} (hΔ : Δ.card ≤ 1)
    (h : ∀ φ ∈ l, G3iMwProves ⟨φ ::ₘ Γ, Δ⟩) :
    G3iMwProves ⟨IntModalFormula.disjList l ::ₘ Γ, Δ⟩ := by
  induction l with
  | nil => rw [IntModalFormula.disjList_nil]; exact g3iMwProves_iff.mpr ⟨.botL Γ Δ hΔ⟩
  | cons φ l ih =>
    rw [IntModalFormula.disjList_cons]
    exact proves_map₂ .orL (h φ (by simp)) (ih fun ψ hψ ↦ h ψ (by simp [hψ]))

/-! ### 4. Logic Closure and Hilbert Equivalence for $\mathsf{iM}$ -/

private lemma intProvable_empty_mem_imLogic {φ₀ : IntFormula (IntModalFormula P)}
    (h : IntProvable ∅ φ₀) : IntModalFormula.evalIntFormula φ₀ ∈ imLogic P := by
  rw [mem_imLogic_iff, g3iMwProves_iff]
  induction h with
  | hyp hm => exact hm.elim
  | @mp a b _ _ ih₁ ih₂ =>
    rw [IntModalFormula.evalIntFormula_imp] at ih₁
    exact g3iMwProves_iff.mp (G3iMwProves.cut (g3iMwProves_iff.mpr ih₂)
      (g3iMwProves_iff.mpr ih₁).impR_inv)
  | axI1 a b =>
    simp only [IntModalFormula.evalIntFormula_imp]
    let a' := IntModalFormula.evalIntFormula a; let b' := IntModalFormula.evalIntFormula b
    exact ⟨.impR (.impR (Multiset.cons_swap b' a' 0 ▸ G3iMwDeriv.idFormula a' {b'}))⟩
  | axI2 a b c =>
    simp only [IntModalFormula.evalIntFormula_imp]
    let a' := IntModalFormula.evalIntFormula a; let b' := IntModalFormula.evalIntFormula b
    let c' := IntModalFormula.evalIntFormula c
    have hsw : ∀ {x y : IntModalFormula P} {Γ : Multiset (IntModalFormula P)},
        x ::ₘ y ::ₘ Γ = y ::ₘ x ::ₘ Γ := fun {x y Γ} ↦ Multiset.cons_swap x y Γ
    have hbc : G3iMwDeriv ⟨b' ::ₘ b'.imp c' ::ₘ a' ::ₘ 0, {c'}⟩ :=
      castAnt hsw (.impL (castAnt hsw (G3iMwDeriv.idFormula b' _)) (G3iMwDeriv.idFormula c' _))
    have hab : G3iMwDeriv ⟨b'.imp c' ::ₘ a' ::ₘ a'.imp b' ::ₘ 0, {c'}⟩ :=
      castAnt (by simp only [← Multiset.singleton_add]; ac_rfl) (.impL (castAnt
        (by simp only [← Multiset.singleton_add]; ac_rfl)
        (G3iMwDeriv.idFormula a' (b'.imp c' ::ₘ a'.imp b' ::ₘ 0))) hbc)
    exact ⟨.impR (.impR (.impR (castAnt (by simp only [← Multiset.singleton_add]; ac_rfl) (.impL
      (castAnt (by simp only [← Multiset.singleton_add]; ac_rfl)
        (G3iMwDeriv.idFormula a' (a'.imp b' ::ₘ a'.imp (b'.imp c') ::ₘ 0))) hab))))⟩
  | axC1 a b =>
    simp only [IntModalFormula.evalIntFormula_imp, IntModalFormula.evalIntFormula_and]
    exact ⟨.impR (.andL (G3iMwDeriv.idFormula _ _))⟩
  | axC2 a b =>
    simp only [IntModalFormula.evalIntFormula_imp, IntModalFormula.evalIntFormula_and]
    let a' := IntModalFormula.evalIntFormula a; let b' := IntModalFormula.evalIntFormula b
    exact ⟨.impR (.andL (Multiset.cons_swap a' b' 0 ▸ G3iMwDeriv.idFormula b' {a'}))⟩
  | axC3 a b =>
    simp only [IntModalFormula.evalIntFormula_imp, IntModalFormula.evalIntFormula_and]
    let a' := IntModalFormula.evalIntFormula a; let b' := IntModalFormula.evalIntFormula b
    exact ⟨.impR (.impR (.andR (Multiset.cons_swap b' a' 0 ▸ G3iMwDeriv.idFormula a' {b'})
      (G3iMwDeriv.idFormula b' {a'})))⟩
  | axD1 a b =>
    simp only [IntModalFormula.evalIntFormula_imp, IntModalFormula.evalIntFormula_or]
    exact ⟨.impR (.orR₀ _ _ (G3iMwDeriv.idFormula _ 0))⟩
  | axD2 a b =>
    simp only [IntModalFormula.evalIntFormula_imp, IntModalFormula.evalIntFormula_or]
    exact ⟨.impR (.orR₁ _ _ (G3iMwDeriv.idFormula _ 0))⟩
  | axD3 a b c =>
    simp only [IntModalFormula.evalIntFormula_imp, IntModalFormula.evalIntFormula_or]
    let a' := IntModalFormula.evalIntFormula a; let b' := IntModalFormula.evalIntFormula b
    let c' := IntModalFormula.evalIntFormula c
    have hl : G3iMwDeriv ⟨a' ::ₘ b'.imp c' ::ₘ a'.imp c' ::ₘ 0, {c'}⟩ :=
      castAnt (cons_swap₂ _ a' _ 0) (.impL (castAnt (cons_swap₂ _ a' _ 0).symm
        (G3iMwDeriv.idFormula a' _)) (G3iMwDeriv.idFormula c' _))
    have hr : G3iMwDeriv ⟨b' ::ₘ b'.imp c' ::ₘ a'.imp c' ::ₘ 0, {c'}⟩ :=
      castAnt (Multiset.cons_swap _ b' _) (.impL (castAnt (Multiset.cons_swap b' _ _)
        (G3iMwDeriv.idFormula b' _)) (G3iMwDeriv.idFormula c' _))
    exact ⟨.impR (.impR (.impR (.orL hl hr)))⟩
  | axEFQ a =>
    simp only [IntModalFormula.evalIntFormula_imp, IntModalFormula.evalIntFormula_bot]
    exact ⟨.impR (.botL 0 _ (by simp))⟩

/-- $\mathsf{iM}$ (`imLogic P`) is a logic in the sense of Definition 2.2. -/
theorem imLogic_isLogic : IntModalFormula.IsLogic (imLogic P) := by
  rw [IntModalFormula.isLogic_iff]
  refine ⟨?_, fun φ σ h ↦ mem_imLogic_bind h σ, ?_⟩
  · intro φ h; rw [IntModalFormula.isIntTautology_iff] at h
    obtain ⟨φ₀, hprov, rfl⟩ := h; exact intProvable_empty_mem_imLogic hprov
  · intro φ ψ hφ himp; rw [mem_imLogic_iff] at hφ himp ⊢
    exact G3iMwProves.cut hφ himp.impR_inv

private lemma imLogic_of_imHilbertProvable {φ : IntModalFormula P}
    (h : IMHilbertProvable φ) : φ ∈ imLogic P := by
  induction h with
  | intTaut h => exact imLogic_isLogic.intTaut_mem h
  | boxAnd φ ψ =>
    rw [mem_imLogic_iff, g3iMwProves_iff]
    exact ⟨.impR (.andR (.modalSeq 0 (.andL (G3iMwDeriv.idFormula φ {ψ})))
      (.modalSeq 0 (.andL (Multiset.cons_swap φ ψ 0 ▸ G3iMwDeriv.idFormula ψ {φ}))))⟩
  | mp _ _ ih₁ ih₂ => exact imLogic_isLogic.mp ih₂ ih₁
  | equivBox _ _ ih₁ _ =>
    rw [mem_imLogic_iff] at ih₁ ⊢; obtain ⟨d⟩ := g3iMwProves_iff.mp ih₁.impR_inv
    exact g3iMwProves_iff.mpr ⟨.impR (.modalSeq 0 d)⟩

private lemma ih_heyting₀ {φ : IntModalFormula P} (φ₀ : IntFormula (IntModalFormula P))
    (heq : IntModalFormula.evalIntFormula φ₀ = φ)
    (h : ∀ (H : Type u) [HeytingAlgebra H] (v : IntModalFormula P → H), φ₀.eval v = ⊤) :
    IMHilbertProvable φ :=
  heq ▸ .intTaut (IntModalFormula.isIntTautology_iff.mpr
    ⟨φ₀, IntProvable.iff_forall_eval_eq_top.mpr fun H _ v _ ↦ h H v, rfl⟩)

private lemma ih_heyting₁ {φ ψ : IntModalFormula P} (φ₀ ψ₀ : IntFormula (IntModalFormula P))
    (h : ∀ (H : Type u) [HeytingAlgebra H] (v : IntModalFormula P → H), φ₀.eval v ≤ ψ₀.eval v)
    (hp : IMHilbertProvable φ) (heq₁ : IntModalFormula.evalIntFormula φ₀ = φ := by simp)
    (heq₂ : IntModalFormula.evalIntFormula ψ₀ = ψ := by simp) : IMHilbertProvable ψ :=
  .mp (ih_heyting₀ (φ₀.imp ψ₀) (by simp [heq₁, heq₂]) fun H _ v ↦ by
    rw [IntFormula.eval_imp, himp_eq_top_iff]; exact h H v) hp

private lemma ih_heyting₂ {φ ψ χ : IntModalFormula P}
    (φ₀ ψ₀ χ₀ : IntFormula (IntModalFormula P))
    (h : ∀ (H : Type u) [HeytingAlgebra H] (v : IntModalFormula P → H),
      φ₀.eval v ⊓ ψ₀.eval v ≤ χ₀.eval v)
    (hp₁ : IMHilbertProvable φ) (hp₂ : IMHilbertProvable ψ)
    (heq₁ : IntModalFormula.evalIntFormula φ₀ = φ := by simp)
    (heq₂ : IntModalFormula.evalIntFormula ψ₀ = ψ := by simp)
    (heq₃ : IntModalFormula.evalIntFormula χ₀ = χ := by simp) : IMHilbertProvable χ :=
  .mp (.mp (ih_heyting₀ (φ₀.imp (ψ₀.imp χ₀)) (by simp [heq₁, heq₂, heq₃]) fun H _ v ↦ by
    simp only [IntFormula.eval_imp, himp_eq_top_iff, le_himp_iff]; exact h H v) hp₁) hp₂

private lemma ih_trans {a b c : IntModalFormula P}
    (h₁ : IMHilbertProvable (a.imp b)) (h₂ : IMHilbertProvable (b.imp c)) :
    IMHilbertProvable (a.imp c) :=
  ih_heyting₂ (IntFormula.imp (.var a) (.var b)) (IntFormula.imp (.var b) (.var c))
    (IntFormula.imp (.var a) (.var c)) (fun H _ v ↦ le_himp_iff.mpr ((le_inf
      (inf_le_left.trans inf_le_right) ((inf_le_inf_right _ inf_le_left).trans himp_inf_le)).trans
      himp_inf_le)) h₁ h₂

private lemma ih_andIntro {a b c : IntModalFormula P}
    (h₁ : IMHilbertProvable (a.imp b)) (h₂ : IMHilbertProvable (a.imp c)) :
    IMHilbertProvable (a.imp (b.and c)) :=
  ih_heyting₂ (IntFormula.imp (.var a) (.var b)) (IntFormula.imp (.var a) (.var c))
    (IntFormula.imp (.var a) (IntFormula.and (.var b) (.var c)))
    (fun H _ v ↦ le_himp_iff.mpr (le_inf ((inf_le_inf_right _ inf_le_left).trans himp_inf_le)
      ((inf_le_inf_right _ inf_le_right).trans himp_inf_le))) h₁ h₂

private lemma imHilbert_boxMono {φ ψ : IntModalFormula P} (h : IMHilbertProvable (φ.imp ψ)) :
    IMHilbertProvable ((IntModalFormula.box φ).imp (.box ψ)) :=
  ih_trans (IMHilbertProvable.equivBox
    (ih_heyting₁ (IntFormula.imp (.var φ) (.var ψ))
      (IntFormula.imp (.var φ) (IntFormula.and (.var φ) (.var ψ)))
      (fun H _ v ↦ le_himp_iff.mpr (le_inf inf_le_right himp_inf_le)) h)
    (ih_heyting₀ (IntFormula.imp (IntFormula.and (.var φ) (.var ψ)) (.var φ)) (by simp)
      fun H _ v ↦ by simp))
    (ih_trans (IMHilbertProvable.boxAnd φ ψ)
      (ih_heyting₀ (IntFormula.imp (IntFormula.and (.var (.box φ)) (.var (.box ψ)))
        (.var (.box ψ))) (by simp) fun H _ v ↦ by simp))

private def toIntConj : List (IntModalFormula P) → IntFormula (IntModalFormula P)
  | [] => .top
  | φ :: l => IntFormula.and (.var φ) (toIntConj l)

private lemma evalIntFormula_toIntConj (l : List (IntModalFormula P)) :
    IntModalFormula.evalIntFormula (toIntConj l) = IntModalFormula.conjList l := by
  induction l <;> simp [toIntConj, IntModalFormula.evalIntFormula_and, *]

private lemma eval_toIntConj_le {H : Type u} [HeytingAlgebra H] (v : IntModalFormula P → H)
    {l : List (IntModalFormula P)} {φ : IntModalFormula P} (h : φ ∈ l) :
    (toIntConj l).eval v ≤ v φ := by
  induction l with
  | nil => simp at h
  | cons ψ l ih =>
    rw [toIntConj, IntFormula.eval_and, IntFormula.eval_var]
    rcases List.mem_cons.mp h with rfl | h'; exacts [inf_le_left, inf_le_right.trans (ih h')]

private lemma imHilbert_conjList_imp_of_mem {l : List (IntModalFormula P)}
    {φ : IntModalFormula P} (h : φ ∈ l) :
    IMHilbertProvable ((IntModalFormula.conjList l).imp φ) :=
  ih_heyting₀ ((toIntConj l).imp (.var φ)) (by simp [evalIntFormula_toIntConj]) fun H _ v ↦ by
    rw [IntFormula.eval_imp, himp_eq_top_iff, IntFormula.eval_var]; exact eval_toIntConj_le v h

private lemma imHilbert_conjList_imp_conjList {l₁ l₂ : List (IntModalFormula P)}
    (h : ∀ φ ∈ l₂, φ ∈ l₁) :
    IMHilbertProvable ((IntModalFormula.conjList l₁).imp (IntModalFormula.conjList l₂)) := by
  refine ih_heyting₀ ((toIntConj l₁).imp (toIntConj l₂))
    (by simp [evalIntFormula_toIntConj]) fun H _ v ↦ ?_
  rw [IntFormula.eval_imp, himp_eq_top_iff]
  induction l₂ with
  | nil => simp [toIntConj]
  | cons φ l₂ ih =>
    rw [toIntConj, IntFormula.eval_and, IntFormula.eval_var]
    exact le_inf (eval_toIntConj_le v (h φ (by simp))) (ih fun χ hχ ↦ h χ (by simp [hχ]))

private lemma g3iMwDeriv_to_imHilbert {S : ModalSequent P} (d : G3iMwDeriv S) :
    ∀ (l : List (IntModalFormula P)) (ψ : IntModalFormula P),
      (l : Multiset (IntModalFormula P)) = S.ant → (S.succ = 0 ∨ S.succ = {ψ}) →
      IMHilbertProvable ((IntModalFormula.conjList l).imp ψ) := by
  have hctx : ∀ {l Γ' : List (IntModalFormula P)} {χ : IntModalFormula P},
      (l : Multiset (IntModalFormula P)) = χ ::ₘ (Γ' : Multiset (IntModalFormula P)) →
      IMHilbertProvable ((IntModalFormula.conjList l).imp χ) ∧
      IMHilbertProvable ((IntModalFormula.conjList l).imp (IntModalFormula.conjList Γ')) :=
    fun {l Γ' χ} hAnt ↦
      ⟨imHilbert_conjList_imp_of_mem (φ := χ) (by rw [← Multiset.mem_coe, hAnt]; simp),
       imHilbert_conjList_imp_conjList fun x hx ↦ by
         rw [← Multiset.mem_coe, hAnt]; exact Multiset.mem_cons_of_mem hx⟩
  have hsucc : ∀ {Δ : Multiset (IntModalFormula P)} {χ ψ : IntModalFormula P},
      (Δ = 0 ∨ Δ = {ψ}) → Δ = {χ} → χ = ψ := fun h1 h2 ↦ by
    rcases h1 with h0 | h1; · simp [h0] at h2
    · exact Multiset.singleton_inj.mp (h2.symm.trans h1)
  induction d with
  | ax p _ =>
    intro l ψ hAnt hSucc; obtain rfl := hsucc hSucc rfl
    exact imHilbert_conjList_imp_of_mem (φ := .var p) (by rw [← Multiset.mem_coe, hAnt]; simp)
  | botL _ _ _ =>
    intro l ψ hAnt _
    exact ih_heyting₁ (IntFormula.imp (.var (IntModalFormula.conjList l)) .bot)
      (IntFormula.imp (.var (IntModalFormula.conjList l)) (.var ψ))
      (fun H _ v ↦ le_himp_iff.mpr (himp_inf_le.trans bot_le))
      (imHilbert_conjList_imp_of_mem (φ := .bot) (by rw [← Multiset.mem_coe, hAnt]; simp))
  | @andL Γ' _ φ₀ ψ₀ _ ih =>
    intro l ψ hAnt hSucc; let l' := Γ'.toList
    obtain ⟨h₁, h₂⟩ := hctx (l := l) (Γ' := l') (χ := φ₀.and ψ₀) (by simpa [l'] using hAnt)
    have h₀ : IMHilbertProvable ((φ₀.and (ψ₀.and (IntModalFormula.conjList l'))).imp ψ) := by
      simpa only [IntModalFormula.conjList_cons] using
        ih (φ₀ :: ψ₀ :: l') ψ (by simp [l', ← Multiset.cons_coe]) hSucc
    exact ih_trans (ih_andIntro h₁ h₂) (ih_trans (ih_heyting₀ (IntFormula.imp
      (IntFormula.and (IntFormula.and (.var φ₀) (.var ψ₀)) (.var (IntModalFormula.conjList l')))
      (IntFormula.and (.var φ₀) (IntFormula.and (.var ψ₀) (.var (IntModalFormula.conjList l')))))
      (by simp) fun H _ v ↦ by simp [inf_assoc]) h₀)
  | @andR _ φ₀ ψ₀ _ _ ih₁ ih₂ =>
    intro l ψ hAnt hSucc; obtain rfl := hsucc hSucc rfl
    exact ih_andIntro (ih₁ l φ₀ hAnt (Or.inr rfl)) (ih₂ l ψ₀ hAnt (Or.inr rfl))
  | @orL Γ' _ φ₀ ψ₀ _ _ ih₁ ih₂ =>
    intro l ψ hAnt hSucc; let l' := Γ'.toList
    obtain ⟨ha, hb⟩ := hctx (l := l) (Γ' := l') (χ := φ₀.or ψ₀) (by simpa [l'] using hAnt)
    have h₁ : IMHilbertProvable ((φ₀.and (IntModalFormula.conjList l')).imp ψ) := by
      simpa only [IntModalFormula.conjList_cons] using
        ih₁ (φ₀ :: l') ψ (by simp [l', ← Multiset.cons_coe]) hSucc
    have h₂ : IMHilbertProvable ((ψ₀.and (IntModalFormula.conjList l')).imp ψ) := by
      simpa only [IntModalFormula.conjList_cons] using
        ih₂ (ψ₀ :: l') ψ (by simp [l', ← Multiset.cons_coe]) hSucc
    exact ih_trans (ih_andIntro ha hb) (ih_heyting₂
      (IntFormula.imp (IntFormula.and (.var φ₀) (.var (IntModalFormula.conjList l'))) (.var ψ))
      (IntFormula.imp (IntFormula.and (.var ψ₀) (.var (IntModalFormula.conjList l'))) (.var ψ))
      (IntFormula.imp (IntFormula.and (IntFormula.or (.var φ₀) (.var ψ₀))
        (.var (IntModalFormula.conjList l'))) (.var ψ)) (fun H _ v ↦ le_himp_iff.mpr (by
        simp only [IntFormula.eval_imp, IntFormula.eval_and, IntFormula.eval_or,
          IntFormula.eval_var]
        rw [inf_sup_right, inf_sup_left]; exact sup_le
          ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans himp_inf_le)
          ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans himp_inf_le))) h₁ h₂)
  | orR₀ φ₀ ψ₀ _ ih =>
    intro l ψ hAnt hSucc; obtain rfl := hsucc hSucc rfl
    exact ih_heyting₁ (IntFormula.imp (.var (IntModalFormula.conjList l)) (.var φ₀))
      (IntFormula.imp (.var (IntModalFormula.conjList l)) (IntFormula.or (.var φ₀) (.var ψ₀)))
      (fun H _ v ↦ le_himp_iff.mpr (himp_inf_le.trans le_sup_left)) (ih l φ₀ hAnt (Or.inr rfl))
  | orR₁ φ₀ ψ₀ _ ih =>
    intro l ψ hAnt hSucc; obtain rfl := hsucc hSucc rfl
    exact ih_heyting₁ (IntFormula.imp (.var (IntModalFormula.conjList l)) (.var ψ₀))
      (IntFormula.imp (.var (IntModalFormula.conjList l)) (IntFormula.or (.var φ₀) (.var ψ₀)))
      (fun H _ v ↦ le_himp_iff.mpr (himp_inf_le.trans le_sup_right)) (ih l ψ₀ hAnt (Or.inr rfl))
  | @impL Γ' _ φ₀ ψ₀ _ _ ih₁ ih₂ =>
    intro l ψ hAnt hSucc; let l' := Γ'.toList
    obtain ⟨ha, hb⟩ := hctx (l := l) (Γ' := l') (χ := φ₀.imp ψ₀) (by simpa [l'] using hAnt)
    have hmp : IMHilbertProvable ((IntModalFormula.conjList l).imp ψ₀) :=
      ih_heyting₂ (IntFormula.imp (.var (IntModalFormula.conjList l)) (.var φ₀))
        (IntFormula.imp (.var (IntModalFormula.conjList l)) (IntFormula.imp (.var φ₀) (.var ψ₀)))
        (IntFormula.imp (.var (IntModalFormula.conjList l)) (.var ψ₀))
        (fun H _ v ↦ le_himp_iff.mpr ((le_inf ((inf_le_inf_right _ inf_le_right).trans
          himp_inf_le) ((inf_le_inf_right _ inf_le_left).trans himp_inf_le)).trans himp_inf_le))
        (ih₁ l φ₀ hAnt (Or.inr rfl)) ha
    have h₂ : IMHilbertProvable ((ψ₀.and (IntModalFormula.conjList l')).imp ψ) := by
      simpa only [IntModalFormula.conjList_cons] using
        ih₂ (ψ₀ :: l') ψ (by simp [l', ← Multiset.cons_coe]) hSucc
    exact ih_trans (ih_andIntro hmp hb) h₂
  | @impR _ φ₀ ψ₀ _ ih =>
    intro l ψ hAnt hSucc; obtain rfl := hsucc hSucc rfl
    have h₀ : IMHilbertProvable ((φ₀.and (IntModalFormula.conjList l)).imp ψ₀) := by
      simpa only [IntModalFormula.conjList_cons] using
        ih (φ₀ :: l) ψ₀ (by rw [← Multiset.cons_coe, hAnt]) (Or.inr rfl)
    exact ih_heyting₁
      (IntFormula.imp (IntFormula.and (.var φ₀) (.var (IntModalFormula.conjList l))) (.var ψ₀))
      (IntFormula.imp (.var (IntModalFormula.conjList l)) (IntFormula.imp (.var φ₀) (.var ψ₀)))
      (fun H _ v ↦ le_himp_iff.mpr (le_himp_iff.mpr (by
        simp only [IntFormula.eval_imp, IntFormula.eval_and, IntFormula.eval_var]
        exact (le_inf (inf_le_left.trans inf_le_left)
          (le_inf inf_le_right (inf_le_left.trans inf_le_right))).trans himp_inf_le))) h₀
  | @modalSeq _ φ₀ ψ₀ _ ih =>
    intro l ψ hAnt hSucc; obtain rfl := hsucc hSucc rfl
    have h₀ : IMHilbertProvable ((φ₀.and .top).imp ψ₀) := by
      simpa only [IntModalFormula.conjList_cons, IntModalFormula.conjList_nil] using
        ih [φ₀] ψ₀ rfl (Or.inr rfl)
    exact ih_trans (imHilbert_conjList_imp_of_mem (φ := IntModalFormula.box φ₀)
      (by rw [← Multiset.mem_coe, hAnt]; simp)) (imHilbert_boxMono (ih_heyting₁
        (IntFormula.imp (IntFormula.and (.var φ₀) .top) (.var ψ₀))
        (IntFormula.imp (.var φ₀) (.var ψ₀)) (fun H _ v ↦ le_himp_iff.mpr (by simp)) h₀))

/-- Equivalence between the Hilbert calculus for $\mathsf{iM}$ and $\mathbf{G3iM^w}$
theoremhood (`imLogic P`). -/
theorem imHilbertProvable_iff_mem_imLogic (φ : IntModalFormula P) :
    IMHilbertProvable φ ↔ φ ∈ imLogic P := by
  refine ⟨imLogic_of_imHilbertProvable, fun h ↦ ?_⟩
  rw [mem_imLogic_iff, g3iMwProves_iff] at h; obtain ⟨d⟩ := h
  exact .mp (by simpa only [IntModalFormula.conjList_nil] using
    g3iMwDeriv_to_imHilbert d [] φ rfl (Or.inr rfl))
    (ih_heyting₀ (.top : IntFormula (IntModalFormula P)) (by simp) fun H _ v ↦ by simp)

/-! ### 5. Irreducible Sequents and Sensible Strict Derivations (Lemma `lemstrict`) -/

/-- A formula multiset is irreducible if it contains no conjunction, disjunction, $\bot$, or pair
`var p` and `(var p).imp ψ`. -/
def Multiset.IsIrreducible (Γ : Multiset (IntModalFormula P)) : Prop :=
  (∀ φ ψ : IntModalFormula P, φ.and ψ ∉ Γ) ∧ (∀ φ ψ : IntModalFormula P, φ.or ψ ∉ Γ) ∧
    IntModalFormula.bot ∉ Γ ∧ (∀ (p : P) (ψ : IntModalFormula P),
      IntModalFormula.var p ∈ Γ → (IntModalFormula.var p).imp ψ ∉ Γ)

lemma Multiset.isIrreducible_def (Γ : Multiset (IntModalFormula P)) :
    Multiset.IsIrreducible Γ =
      ((∀ φ ψ : IntModalFormula P, φ.and ψ ∉ Γ) ∧ (∀ φ ψ : IntModalFormula P, φ.or ψ ∉ Γ) ∧
        IntModalFormula.bot ∉ Γ ∧ (∀ (p : P) (ψ : IntModalFormula P),
          IntModalFormula.var p ∈ Γ → (IntModalFormula.var p).imp ψ ∉ Γ)) := by rfl

@[simp, grind =] lemma Multiset.isIrreducible_iff (Γ : Multiset (IntModalFormula P)) :
    Multiset.IsIrreducible Γ ↔
      (∀ φ ψ : IntModalFormula P, φ.and ψ ∉ Γ) ∧ (∀ φ ψ : IntModalFormula P, φ.or ψ ∉ Γ) ∧
        IntModalFormula.bot ∉ Γ ∧ (∀ (p : P) (ψ : IntModalFormula P),
          IntModalFormula.var p ∈ Γ → (IntModalFormula.var p).imp ψ ∉ Γ) := by rfl

lemma Multiset.IsIrreducible.mono {Γ₁ Γ₂ : Multiset (IntModalFormula P)} (hle : Γ₁ ≤ Γ₂)
    (h : Multiset.IsIrreducible Γ₂) : Multiset.IsIrreducible Γ₁ := by
  rw [Multiset.isIrreducible_iff] at h ⊢
  exact ⟨fun φ ψ hm ↦ h.1 φ ψ (Multiset.mem_of_le hle hm),
    fun φ ψ hm ↦ h.2.1 φ ψ (Multiset.mem_of_le hle hm),
    fun hm ↦ h.2.2.1 (Multiset.mem_of_le hle hm),
    fun p ψ hm hmp ↦ h.2.2.2 p ψ (Multiset.mem_of_le hle hm) (Multiset.mem_of_le hle hmp)⟩

/-- A sequent is irreducible if its antecedent multiset is irreducible. -/
def ModalSequent.IsIrreducible (S : ModalSequent P) : Prop := Multiset.IsIrreducible S.ant

lemma ModalSequent.isIrreducible_def (S : ModalSequent P) :
    S.IsIrreducible = Multiset.IsIrreducible S.ant := by rfl
lemma ModalSequent.isIrreducible_ant (S : ModalSequent P) :
    S.IsIrreducible ↔ Multiset.IsIrreducible S.ant := by rfl

@[simp, grind =] lemma ModalSequent.isIrreducible_iff {S : ModalSequent P} :
    S.IsIrreducible ↔
      (∀ φ ψ : IntModalFormula P, φ.and ψ ∉ S.ant) ∧
        (∀ φ ψ : IntModalFormula P, φ.or ψ ∉ S.ant) ∧ IntModalFormula.bot ∉ S.ant ∧
        (∀ (p : P) (ψ : IntModalFormula P),
          IntModalFormula.var p ∈ S.ant → (IntModalFormula.var p).imp ψ ∉ S.ant) := by
  rw [ModalSequent.isIrreducible_ant, Multiset.isIrreducible_iff]

/-- A $\mathbf{G3iM^w}$ derivation is sensible if its last inference is not `L→` with atomic
antecedent $p \to \psi$. -/
def G3iMwDeriv.IsSensible : {S : ModalSequent P} → G3iMwDeriv S → Prop
  | _, .impL (φ := φ) _ _ => ∀ p : P, φ ≠ .var p
  | _, _ => True

@[simp] lemma G3iMwDeriv.isSensible_impL {Γ Δ : Multiset (IntModalFormula P)}
    {φ ψ : IntModalFormula P} (d₁ : G3iMwDeriv ⟨φ.imp ψ ::ₘ Γ, {φ}⟩)
    (d₂ : G3iMwDeriv ⟨ψ ::ₘ Γ, Δ⟩) :
    (G3iMwDeriv.impL d₁ d₂).IsSensible ↔ ∀ p : P, φ ≠ .var p := by rfl

/-- Predicate recognizing whether a $\mathbf{G3iM^w}$ derivation ends with `Ax` or
$M^{\mathrm{seq}}_\Box$. -/
def G3iMwDeriv.IsAxOrModal : {S : ModalSequent P} → G3iMwDeriv S → Prop
  | _, .ax _ _ | _, .modalSeq _ _ => True
  | _, _ => False

@[simp] lemma G3iMwDeriv.isAxOrModal_ax (p : P) (Γ : Multiset (IntModalFormula P)) :
    (G3iMwDeriv.ax p Γ).IsAxOrModal := by trivial
@[simp] lemma G3iMwDeriv.isAxOrModal_modalSeq (Γ : Multiset (IntModalFormula P))
    {φ ψ : IntModalFormula P} (d : G3iMwDeriv ⟨{φ}, {ψ}⟩) :
    (G3iMwDeriv.modalSeq Γ d).IsAxOrModal := by trivial

lemma G3iMwDeriv.isAxOrModal_cases {S : ModalSequent P} {d : G3iMwDeriv S}
    (hd : d.IsAxOrModal) :
    (∃ (p : P) (Γ : Multiset (IntModalFormula P)), S = ⟨.var p ::ₘ Γ, {.var p}⟩) ∨
      (∃ (Γ : Multiset (IntModalFormula P)) (φ ψ : IntModalFormula P),
        Nonempty (G3iMwDeriv ⟨{φ}, {ψ}⟩) ∧ S = ⟨.box φ ::ₘ Γ, {.box ψ}⟩) := by
  cases d with
  | ax p Γ => exact Or.inl ⟨p, Γ, rfl⟩
  | modalSeq Γ d₀ => exact Or.inr ⟨Γ, _, _, ⟨d₀⟩, rfl⟩
  | botL _ _ _ | andL _ | andR _ _ | orL _ _ | orR₀ _ _ _ | orR₁ _ _ _
  | impL _ _ | impR _ => cases hd

theorem G3iMwDeriv.exists_modalSeq_of_isAxOrModal_succ_box
    {Γ : Multiset (IntModalFormula P)} {α : IntModalFormula P}
    {d : G3iMwDeriv ⟨Γ, {.box α}⟩} (hd : d.IsAxOrModal) :
    ∃ (Γ' : Multiset (IntModalFormula P)) (χ : IntModalFormula P),
      Γ = .box χ ::ₘ Γ' ∧ Nonempty (G3iMwDeriv ⟨{χ}, {α}⟩) := by
  rcases G3iMwDeriv.isAxOrModal_cases hd with ⟨p, _, hEq⟩ | ⟨Γ', χ, ψ', d₀, hEq⟩
  · cases Multiset.singleton_inj.mp (congrArg ModalSequent.succ hEq)
  · have hA : Γ = .box χ ::ₘ Γ' := congrArg ModalSequent.ant hEq
    obtain rfl : ψ' = α :=
      (IntModalFormula.box.inj (Multiset.singleton_inj.mp (congrArg ModalSequent.succ hEq))).symm
    exact ⟨Γ', χ, hA, d₀⟩

/-- A $\mathbf{G3iM^w}$ derivation is strict if, whenever its last inference is `L→` with modal
antecedent $\Box \alpha \to \psi$, the left premise ends with `Ax` or $M^{\mathrm{seq}}_\Box$. -/
def G3iMwDeriv.IsStrict : {S : ModalSequent P} → G3iMwDeriv S → Prop
  | _, .impL (φ := .box _) d₁ _ => d₁.IsAxOrModal
  | _, _ => True

@[simp] lemma G3iMwDeriv.isStrict_impL_box {Γ Δ : Multiset (IntModalFormula P)}
    {α ψ : IntModalFormula P} (d₁ : G3iMwDeriv ⟨(IntModalFormula.box α).imp ψ ::ₘ Γ, {.box α}⟩)
    (d₂ : G3iMwDeriv ⟨ψ ::ₘ Γ, Δ⟩) :
    (G3iMwDeriv.impL d₁ d₂).IsStrict ↔ d₁.IsAxOrModal := by rfl

/-- Leftmost-branch length of a $\mathbf{G3iM^w}$ derivation. -/
def G3iMwDeriv.leftLength : {S : ModalSequent P} → G3iMwDeriv S → ℕ
  | _, .ax _ _ | _, .botL _ _ _ => 0
  | _, .andL d | _, .orR₀ _ _ d | _, .orR₁ _ _ d | _, .impR d | _, .modalSeq _ d
  | _, .andR d _ | _, .orL d _ | _, .impL d _ => d.leftLength + 1

private lemma G3iMwDeriv.isSensible_castAnt {Γ₁ Γ₂ Δ : Multiset (IntModalFormula P)}
    (h : Γ₁ = Γ₂) {d : G3iMwDeriv ⟨Γ₁, Δ⟩} (hd : d.IsSensible) :
    (castAnt h d).IsSensible := by subst h; exact hd
private lemma G3iMwDeriv.isStrict_castAnt {Γ₁ Γ₂ Δ : Multiset (IntModalFormula P)}
    (h : Γ₁ = Γ₂) {d : G3iMwDeriv ⟨Γ₁, Δ⟩} (hd : d.IsStrict) :
    (castAnt h d).IsStrict := by subst h; exact hd
private lemma G3iMwDeriv.isAxOrModal_castAnt {Γ₁ Γ₂ Δ : Multiset (IntModalFormula P)}
    (h : Γ₁ = Γ₂) {d : G3iMwDeriv ⟨Γ₁, Δ⟩} (hd : d.IsAxOrModal) :
    (castAnt h d).IsAxOrModal := by subst h; exact hd

private lemma inspect_strict_sensible_left {Γ : Multiset (IntModalFormula P)}
    {φ ψ : IntModalFormula P} (hφ : (∃ p, φ = .var p) ∨ ∃ α, φ = .box α)
    (hS : Multiset.IsIrreducible (φ.imp ψ ::ₘ Γ)) {S₁ : ModalSequent P} (d₁' : G3iMwDeriv S₁)
    (hA : S₁.ant = φ.imp ψ ::ₘ Γ) (hSc : S₁.succ = {φ})
    (hSens : d₁'.IsSensible) (hStrict : d₁'.IsStrict) :
    (∃ d₁m : G3iMwDeriv ⟨φ.imp ψ ::ₘ Γ, {φ}⟩,
        (∀ p : P, φ ≠ .var p) ∧ d₁m.IsAxOrModal) ∨
      (∃ (Γ' : Multiset (IntModalFormula P)) (φ' ψ' : IntModalFormula P)
          (d' : G3iMwDeriv ⟨φ'.imp ψ' ::ₘ Γ', {φ'}⟩),
        Nonempty (G3iMwDeriv ⟨ψ' ::ₘ Γ', {φ}⟩) ∧ φ'.imp ψ' ::ₘ Γ' = φ.imp ψ ::ₘ Γ ∧
          (∀ p : P, φ' ≠ .var p) ∧
          (∀ α' : IntModalFormula P, φ' = .box α' → d'.IsAxOrModal)) := by
  cases d₁' with
  | ax _ _ =>
    exfalso; dsimp at hA hSc; rcases hφ with ⟨q, rfl⟩ | ⟨_, rfl⟩
    · obtain rfl := IntModalFormula.var.inj (Multiset.singleton_inj.mp hSc).symm
      exact hS.2.2.2 q ψ (hA ▸ Multiset.mem_cons_self _ _) (Multiset.mem_cons_self _ _)
    · cases Multiset.singleton_inj.mp hSc
  | botL _ _ _ => exfalso; dsimp at hA; exact hS.2.2.1 (hA ▸ Multiset.mem_cons_self _ _)
  | @andL _ _ α β _ => exfalso; dsimp at hA; exact hS.1 α β (hA ▸ Multiset.mem_cons_self _ _)
  | @orL _ _ α β _ _ => exfalso; dsimp at hA; exact hS.2.1 α β (hA ▸ Multiset.mem_cons_self _ _)
  | andR _ _ | orR₀ _ _ _ | orR₁ _ _ _ | impR _ =>
    exfalso; dsimp at hSc
    rcases hφ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases Multiset.singleton_inj.mp hSc
  | @modalSeq Γ' _ _ d₀ =>
    dsimp at hA hSc; rcases hφ with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · cases Multiset.singleton_inj.mp hSc
    · obtain rfl := IntModalFormula.box.inj (Multiset.singleton_inj.mp hSc).symm
      exact Or.inl ⟨castAnt hA (.modalSeq Γ' d₀), by simp,
        G3iMwDeriv.isAxOrModal_castAnt hA (by simp)⟩
  | @impL Γ' _ φ' ψ' d' d'' =>
    dsimp at hA hSc; subst hSc
    exact Or.inr ⟨Γ', φ', ψ', d', ⟨d''⟩, hA, hSens, fun α' hEq ↦ by subst hEq; exact hStrict⟩

private lemma exists_sensible_strict_aux :
    ∀ (n : ℕ) {S : ModalSequent P} (d : G3iMwDeriv S), d.leftLength ≤ n → S.IsIrreducible →
      ∃ d' : G3iMwDeriv S, d'.IsSensible ∧ d'.IsStrict := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S d hn hS
    cases d with
    | @impL Γ Δ φ ψ d₁ d₂ =>
      have h1lt : d₁.leftLength < n := by rw [G3iMwDeriv.leftLength] at hn; omega
      by_cases hAtOrBox : (∃ p : P, φ = .var p) ∨ ∃ α : IntModalFormula P, φ = .box α
      · obtain ⟨d₁', hSens₁, hStrict₁⟩ := ih d₁.leftLength h1lt d₁ le_rfl hS
        rcases inspect_strict_sensible_left hAtOrBox hS d₁' rfl rfl hSens₁ hStrict₁ with
          ⟨d₁m, hNoVar, hm⟩ | ⟨Γ', φ', ψ', d', ⟨d''⟩, hEqA, hSens', hStrict'⟩
        · refine ⟨.impL d₁m d₂, hNoVar, ?_⟩
          cases φ with
          | box _ => exact hm
          | var p => exact (hNoVar p rfl).elim
          | bot | and _ _ | or _ _ | imp _ _ => trivial
        · rcases eq_or_ne (φ'.imp ψ') (φ.imp ψ) with hSame | hNe
          · obtain ⟨rfl, rfl⟩ := IntModalFormula.imp.inj hSame
            obtain rfl := (Multiset.cons_inj_right (φ'.imp ψ')).mp hEqA
            rcases hAtOrBox with ⟨p, hp⟩ | ⟨α, rfl⟩
            · exact (hSens' p hp).elim
            · exact ⟨.impL d' d₂, hSens', hStrict' α rfl⟩
          · obtain ⟨Γ₀, rfl, rfl⟩ := multiset_cons_eq_cons_ne hNe hEqA
            obtain ⟨d''', _⟩ := (castAnt (Multiset.cons_swap ψ (φ'.imp ψ') Γ₀) d₂).impInv_height
            let dMid : G3iMwDeriv ⟨ψ' ::ₘ φ.imp ψ ::ₘ Γ₀, Δ⟩ :=
              castAnt (Multiset.cons_swap (φ.imp ψ) ψ' Γ₀)
                (.impL (castAnt (Multiset.cons_swap ψ' (φ.imp ψ) Γ₀) d'')
                  (castAnt (Multiset.cons_swap ψ' ψ Γ₀) d'''))
            refine ⟨castAnt (Multiset.cons_swap (φ'.imp ψ') (φ.imp ψ) Γ₀) (.impL d' dMid),
              G3iMwDeriv.isSensible_castAnt _ hSens', G3iMwDeriv.isStrict_castAnt _ ?_⟩
            cases φ' with
            | box α' => exact hStrict' α' rfl
            | var _ | bot | and _ _ | or _ _ | imp _ _ => trivial
      · refine ⟨.impL d₁ d₂, fun p hp ↦ hAtOrBox (Or.inl ⟨p, hp⟩), ?_⟩
        cases φ with
        | box α => exact (hAtOrBox (Or.inr ⟨α, rfl⟩)).elim
        | var _ | bot | and _ _ | or _ _ | imp _ _ => trivial
    | ax p Γ => exact ⟨.ax p Γ, trivial, trivial⟩
    | botL Γ Δ hΔ => exact ⟨.botL Γ Δ hΔ, trivial, trivial⟩
    | andL d₀ => exact ⟨.andL d₀, trivial, trivial⟩
    | andR d₁ d₂ => exact ⟨.andR d₁ d₂, trivial, trivial⟩
    | orL d₁ d₂ => exact ⟨.orL d₁ d₂, trivial, trivial⟩
    | orR₀ φ ψ d₀ => exact ⟨.orR₀ φ ψ d₀, trivial, trivial⟩
    | orR₁ φ ψ d₀ => exact ⟨.orR₁ φ ψ d₀, trivial, trivial⟩
    | impR d₀ => exact ⟨.impR d₀, trivial, trivial⟩
    | modalSeq Γ d₀ => exact ⟨.modalSeq Γ d₀, trivial, trivial⟩

/-- Lemma `lemstrict`: every derivable irreducible sequent in $\mathbf{G3iM^w}$ has a sensible
strict derivation. -/
theorem G3iMwDeriv.exists_sensible_strict_of_irreducible {S : ModalSequent P}
    (hS : S.IsIrreducible) (d : G3iMwDeriv S) :
    ∃ d' : G3iMwDeriv S, d'.IsSensible ∧ d'.IsStrict :=
  exists_sensible_strict_aux d.leftLength d le_rfl hS

end Metatheory
end
end Papers.arxiv_2208_04607
