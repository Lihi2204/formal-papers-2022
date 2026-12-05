module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "The logic of
   quantum mechanics incorporating time dimension", arXiv:2211.08317,
   https://arxiv.org/abs/2211.08317. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.TenseDynamicAlgebra
public import Papers.arxiv_2211_08317.ExampleLattice

/-!
# Dynamic Pairs and Connections with Sasaki Connectives

This module formalizes Sections 2 (De Morgan laws), 3 (`Dynamic pairs`), and 4 (`Connections with
logical connectives`) of Ivan Chajda and Helmut Länger, *"The logic of quantum mechanics
incorporating time dimension"* (`arXiv:2211.08317`).

## Main declarations

- `Papers.«arxiv-2211.08317».tense_demorgan_H`,
  `Papers.«arxiv-2211.08317».tense_demorgan_G`: De Morgan duality $H(q) = P(q')'$ and
  $G(q) = F(q')'$ on complete orthomodular lattices (Section 2).
- `Papers.«arxiv-2211.08317».tense_dynamic_algebra_thm1`,
  `Papers.«arxiv-2211.08317».tense_isDynamicAlgebra`: Theorem `\ref{th1}` establishing `(i)-(iii)`
  and that `(L, P, F, H, G)` is a dynamic algebra for any bidirectionally serial time frame.
- `Papers.«arxiv-2211.08317».tense_le_comparison_thm2`: Theorem `\ref{th2}` (`H ≤ P`, `G ≤ F`
  under bidirectional seriality, and `H ≤ id ≤ P`, `G ≤ id ≤ F` under reflexivity).
- `Papers.«arxiv-2211.08317».tense_composition_thm3_4`: unlabelled Theorem 3.4 establishing
  `A ≤ AB`, `AC ≤ A`, and idempotence `AA = A` under reflexivity and transitivity.
- `Papers.«arxiv-2211.08317».sasaki_basic_prop1`,
  `Papers.«arxiv-2211.08317».sasaki_identity_lem1`: Proposition `\ref{prop1}` and Lemma
  `\ref{lem1}` for Sasaki conjunction $x \odot y = \text{sasakiProj } y\ x$ and implication
  $x \to y = \text{sasakiHook } x\ y$.
- `Papers.«arxiv-2211.08317».tense_sasaki_equiv_thm6`: Theorem `\ref{th6}` characterizing
  $A(x) \odot A(y) \le A(x \odot y)$ via $A(x \to y) \le A(x) \to A(y)$ for all $A \in \{P,F,H,G\}$.
- `Papers.«arxiv-2211.08317».tense_sasaki_mixed_thm7`: Theorem `\ref{th7}` establishing all eight
  mixed inequalities `(i)-(viii)` between reflexive tense operators and Sasaki connectives.

## Source correspondence

- `main.tex`: Section 2 (`main.tex:106-115`), Theorem `\ref{th1}`
  (`main.tex:207-215`), Theorem `\ref{th2}` (`main.tex:283-289`), Theorem 3.4 (`main.tex:309-315`),
  Proposition `\ref{prop1}` (`main.tex:355-362`), Lemma `\ref{lem1}` (`main.tex:366-372`),
  Theorem `\ref{th6}` (`main.tex:390-396`), Theorem `\ref{th7}` (`main.tex:448-460`).
-/

@[expose] public section

namespace Papers.arxiv_2211_08317

open QuantumLogic

/-! ### Section 2 & 3: De Morgan Laws, Dynamic Pairs, and Composition Laws -/

section DynamicPairsSection

variable {T L : Type*} [CompleteLattice L]

/-- De Morgan duality for past tense operators: `H q = (P qᶜ)ᶜ` on any complete orthomodular
lattice. -/
theorem tense_demorgan_H {L : Type*} [CompleteOrthomodularLattice L]
    (R : SetRel T T) (q : T → L) :
    R.tenseH q = (R.tenseP qᶜ)ᶜ :=
  R.tenseH_eq_compl_tenseP_compl q

/-- De Morgan duality for future tense operators: `G q = (F qᶜ)ᶜ` on any complete orthomodular
lattice. -/
theorem tense_demorgan_G {L : Type*} [CompleteOrthomodularLattice L]
    (R : SetRel T T) (q : T → L) :
    R.tenseG q = (R.tenseF qᶜ)ᶜ :=
  R.tenseG_eq_compl_tenseF_compl q

/-- Dynamic-pair and bound-preservation properties for a complete lattice `L`, a bidirectionally
serial relation `R` on `T`, induced tense operators `P, F, H, G`, and `p, q : T → L`:
(i) `P ⊥ = F ⊥ = H ⊥ = G ⊥ = ⊥` and `P ⊤ = F ⊤ = H ⊤ = G ⊤ = ⊤`;
(ii) `p ≤ q` implies `P p ≤ P q`, `F p ≤ F q`, `H p ≤ H q`, and `G p ≤ G q`;
(iii) `P (G q) ≤ q ≤ G (P q)` and `F (H q) ≤ q ≤ H (F q)`. -/
theorem tense_dynamic_algebra_thm1 {R : SetRel T T} (hR : R.IsBidirectionalSerial)
    (p q : T → L) :
    (R.tenseP (⊥ : T → L) = ⊥ ∧ R.tenseF (⊥ : T → L) = ⊥ ∧
        R.tenseH (⊥ : T → L) = ⊥ ∧ R.tenseG (⊥ : T → L) = ⊥) ∧
      (R.tenseP (⊤ : T → L) = ⊤ ∧ R.tenseF (⊤ : T → L) = ⊤ ∧
        R.tenseH (⊤ : T → L) = ⊤ ∧ R.tenseG (⊤ : T → L) = ⊤) ∧
      (p ≤ q → R.tenseP p ≤ R.tenseP q ∧ R.tenseF p ≤ R.tenseF q ∧
        R.tenseH p ≤ R.tenseH q ∧ R.tenseG p ≤ R.tenseG q) ∧
      (R.tenseP (R.tenseG q) ≤ q ∧ q ≤ R.tenseG (R.tenseP q) ∧
        R.tenseF (R.tenseH q) ≤ q ∧ q ≤ R.tenseH (R.tenseF q)) := by
  have hdyn := SetRel.tense_isDynamicAlgebra (L := L) hR
  refine ⟨hdyn.1, hdyn.2.1, fun hpq ↦ ?_,
    ⟨hdyn.2.2.1.2.2.1 q, hdyn.2.2.1.2.2.2 q, hdyn.2.2.2.2.2.1 q, hdyn.2.2.2.2.2.2 q⟩⟩
  exact ⟨R.tenseP_mono hpq, R.tenseF_mono hpq, R.tenseH_mono hpq, R.tenseG_mono hpq⟩

/-- Bundled `TenseAlgebra.IsDynamicAlgebra` statement for the tense operators induced by a
bidirectionally serial relation `R`. -/
theorem tense_isDynamicAlgebra {R : SetRel T T} (hR : R.IsBidirectionalSerial) :
    TenseAlgebra.IsDynamicAlgebra (L := L) R.tenseP R.tenseF R.tenseH R.tenseG :=
  SetRel.tense_isDynamicAlgebra hR

/-- Comparison inequalities between induced tense operators:
(i) for any bidirectionally serial relation `R`, `H q ≤ P q` and `G q ≤ F q`;
(ii) if `R` is reflexive, `H q ≤ q ≤ P q` and `G q ≤ q ≤ F q`. -/
theorem tense_le_comparison_thm2 :
    (∀ {R : SetRel T T}, R.IsBidirectionalSerial → ∀ q : T → L,
      R.tenseH q ≤ R.tenseP q ∧ R.tenseG q ≤ R.tenseF q) ∧
    (∀ {R : SetRel T T} [R.IsRefl], ∀ q : T → L,
      R.tenseH q ≤ q ∧ q ≤ R.tenseP q ∧ R.tenseG q ≤ q ∧ q ≤ R.tenseF q) := by
  refine ⟨fun {R} hR q ↦ ⟨fun s ↦ ?_, fun s ↦ ?_⟩,
    fun {R} _ q ↦ ⟨fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩⟩
  · obtain ⟨u, hus⟩ := hR.1 s
    exact (R.tenseH_le hus).trans (R.le_tenseP hus)
  · obtain ⟨u, hsu⟩ := hR.2 s
    exact (R.tenseG_le hsu).trans (R.le_tenseF hsu)
  · exact R.tenseH_le (R.refl s)
  · exact R.le_tenseP (R.refl s)
  · exact R.tenseG_le (R.refl s)
  · exact R.le_tenseF (R.refl s)

/-- Composition and idempotence laws for a complete lattice `L` and a reflexive frame `(T, R)`:
for `A ∈ {P, F, H, G}`, `B ∈ {P, F}`, and `C ∈ {H, G}`,
(i) `A q ≤ A (B q)` and `A (C q) ≤ A q` for all `q : T → L`;
(ii) if `R` is also transitive, `A (A q) = A q` for all `q : T → L`. -/
theorem tense_composition_thm3_4 {R : SetRel T T} [R.IsRefl]
    (A B C : (T → L) → (T → L))
    (hA : A = R.tenseP ∨ A = R.tenseF ∨ A = R.tenseH ∨ A = R.tenseG)
    (hB : B = R.tenseP ∨ B = R.tenseF)
    (hC : C = R.tenseH ∨ C = R.tenseG) :
    (∀ q : T → L, A q ≤ A (B q) ∧ A (C q) ≤ A q) ∧
      (R.IsTrans → ∀ q : T → L, A (A q) = A q) := by
  have hmonoA : Monotone A := by
    rcases hA with rfl | rfl | rfl | rfl
    · exact R.tenseP_mono
    · exact R.tenseF_mono
    · exact R.tenseH_mono
    · exact R.tenseG_mono
  have hB_ge : ∀ q : T → L, q ≤ B q := fun q ↦ by
    rcases hB with rfl | rfl
    · exact (tense_le_comparison_thm2 (T := T) (L := L)).2 q |>.2.1
    · exact (tense_le_comparison_thm2 (T := T) (L := L)).2 q |>.2.2.2
  have hC_le : ∀ q : T → L, C q ≤ q := fun q ↦ by
    rcases hC with rfl | rfl
    · exact (tense_le_comparison_thm2 (T := T) (L := L)).2 q |>.1
    · exact (tense_le_comparison_thm2 (T := T) (L := L)).2 q |>.2.2.1
  refine ⟨fun q ↦ ⟨hmonoA (hB_ge q), hmonoA (hC_le q)⟩, fun htr q ↦ ?_⟩
  rcases hA with rfl | rfl | rfl | rfl
  · refine le_antisymm (fun s ↦ SetRel.tenseP_le_iff.mpr fun t hts ↦
      SetRel.tenseP_le_iff.mpr fun u hut ↦ R.le_tenseP (htr.trans u t s hut hts)) ?_
    exact fun s ↦ R.le_tenseP (q := R.tenseP q) (R.refl s)
  · refine le_antisymm (fun s ↦ SetRel.tenseF_le_iff.mpr fun t hst ↦
      SetRel.tenseF_le_iff.mpr fun u htu ↦ R.le_tenseF (htr.trans s t u hst htu)) ?_
    exact fun s ↦ R.le_tenseF (q := R.tenseF q) (R.refl s)
  · refine le_antisymm (fun s ↦ R.tenseH_le (q := R.tenseH q) (R.refl s)) ?_
    exact fun s ↦ SetRel.le_tenseH_iff.mpr fun t hts ↦
      SetRel.le_tenseH_iff.mpr fun u hut ↦ R.tenseH_le (htr.trans u t s hut hts)
  · refine le_antisymm (fun s ↦ R.tenseG_le (q := R.tenseG q) (R.refl s)) ?_
    exact fun s ↦ SetRel.le_tenseG_iff.mpr fun t hst ↦
      SetRel.le_tenseG_iff.mpr fun u htu ↦ R.tenseG_le (htr.trans s t u hst htu)

end DynamicPairsSection

/-! ### Section 4: Sasaki Operations and Connections with Tense Operators -/

section SasakiSection

/-- Basic properties of Sasaki conjunction `x ⊙ y = sasakiProj y x = y ⊓ (yᶜ ⊔ x)` and Sasaki
implication `x → y = sasakiHook x y` in any orthomodular lattice `L`:
(i) `a ⊙ ⊤ = ⊤ ⊙ a = a`;
(ii) `a ⊙ b ≤ c ↔ a ≤ b → c` (left adjointness);
(iii) `aᶜ = a → ⊥`. -/
theorem sasaki_basic_prop1 {L : Type*} [ComplOrthomodularLattice L] (a b c : L) :
    (Ortholattice.sasakiProj (⊤ : L) a = a ∧ Ortholattice.sasakiProj a (⊤ : L) = a) ∧
      (Ortholattice.sasakiProj b a ≤ c ↔ a ≤ Ortholattice.sasakiHook b c) ∧
      aᶜ = Ortholattice.sasakiHook a (⊥ : L) :=
  ⟨⟨Ortholattice.sasakiProj_top_left a, Ortholattice.sasakiProj_top a⟩,
    Ortholattice.sasakiProj_le_iff, (Ortholattice.sasakiHook_bot a).symm⟩

/-- Sasaki cancellation and unit identities in any orthomodular lattice `L`:
(i) `(a → b) ⊙ a = a ⊓ b`;
(ii) `a ≤ b → (a ⊙ b)`. -/
theorem sasaki_identity_lem1 {L : Type*} [ComplOrthomodularLattice L] (a b : L) :
    Ortholattice.sasakiProj a (Ortholattice.sasakiHook a b) = a ⊓ b ∧
      a ≤ Ortholattice.sasakiHook b (Ortholattice.sasakiProj b a) :=
  ⟨ComplOrthomodularLattice.sasakiProj_sasakiHook_eq_inf a b,
    ComplOrthomodularLattice.le_sasakiHook_sasakiProj a b⟩

/-- Equivalence of Sasaki conjunction preservation `A x ⊙ A y ≤ A (x ⊙ y)` (written with
`sasakiProj y x`) and Sasaki implication preservation `A (x → y) ≤ A x → A y` for any induced
tense operator `A ∈ {P, F, H, G}` on a complete orthomodular lattice `L`. -/
theorem tense_sasaki_equiv_thm6 {T L : Type*} [CompleteOrthomodularLattice L]
    {R : SetRel T T} (A : (T → L) → (T → L))
    (hA : A = R.tenseP ∨ A = R.tenseF ∨ A = R.tenseH ∨ A = R.tenseG) :
    (∀ x y : T → L, Ortholattice.sasakiProj (A y) (A x) ≤ A (Ortholattice.sasakiProj y x)) ↔
      (∀ x y : T → L, A (Ortholattice.sasakiHook x y) ≤ Ortholattice.sasakiHook (A x) (A y)) := by
  have hmono : Monotone A := by
    rcases hA with rfl | rfl | rfl | rfl
    · exact R.tenseP_mono
    · exact R.tenseF_mono
    · exact R.tenseH_mono
    · exact R.tenseG_mono
  constructor
  · intro hmul p q
    have h1 : Ortholattice.sasakiProj (A p) (A (Ortholattice.sasakiHook p q)) ≤
        A (Ortholattice.sasakiProj p (Ortholattice.sasakiHook p q)) :=
      hmul (Ortholattice.sasakiHook p q) p
    have h2 : Ortholattice.sasakiProj p (Ortholattice.sasakiHook p q) = p ⊓ q :=
      ComplOrthomodularLattice.sasakiProj_sasakiHook_eq_inf p q
    have h3 : A (p ⊓ q) ≤ A q := hmono inf_le_right
    rw [h2] at h1
    exact Ortholattice.sasakiProj_le_iff.mp (h1.trans h3)
  · intro himp p q
    have h1 : p ≤ Ortholattice.sasakiHook q (Ortholattice.sasakiProj q p) :=
      ComplOrthomodularLattice.le_sasakiHook_sasakiProj p q
    have h2 : A p ≤ A (Ortholattice.sasakiHook q (Ortholattice.sasakiProj q p)) := hmono h1
    have h3 : A (Ortholattice.sasakiHook q (Ortholattice.sasakiProj q p)) ≤
        Ortholattice.sasakiHook (A q) (A (Ortholattice.sasakiProj q p)) :=
      himp q (Ortholattice.sasakiProj q p)
    exact Ortholattice.sasakiProj_le_iff.mpr (h2.trans h3)

/-- Eight mixed inequalities `(i)-(viii)` between reflexive induced tense operators
`A, A₁, A₂ ∈ {P, F}`, `B, B₁, B₂ ∈ {H, G}` and Sasaki conjunction and implication on a complete
orthomodular lattice `L`:
(i) `p ≤ q → A₁ (A₂ p ⊙ q)`;
(ii) `B (p ⊙ q) ≤ A p ⊙ q`;
(iii) `B p ≤ q → A (p ⊙ q)`;
(iv) `B₁ (B₂ p ⊙ q) ≤ p ⊙ q`;
(v) `p → q ≤ A₁ (p → A₂ q)`;
(vi) `B (p → q) ⊙ p ≤ A q`;
(vii) `p → B q ≤ A (p → q)`;
(viii) `B₁ (p → B₂ q) ⊙ p ≤ q`. -/
theorem tense_sasaki_mixed_thm7 {T L : Type*} [CompleteOrthomodularLattice L]
    {R : SetRel T T} [R.IsRefl]
    (A A₁ A₂ B B₁ B₂ : (T → L) → (T → L))
    (hA : A = R.tenseP ∨ A = R.tenseF)
    (hA₁ : A₁ = R.tenseP ∨ A₁ = R.tenseF)
    (hA₂ : A₂ = R.tenseP ∨ A₂ = R.tenseF)
    (hB : B = R.tenseH ∨ B = R.tenseG)
    (hB₁ : B₁ = R.tenseH ∨ B₁ = R.tenseG)
    (hB₂ : B₂ = R.tenseH ∨ B₂ = R.tenseG)
    (p q : T → L) :
    (p ≤ Ortholattice.sasakiHook q (A₁ (Ortholattice.sasakiProj q (A₂ p)))) ∧
      (B (Ortholattice.sasakiProj q p) ≤ Ortholattice.sasakiProj q (A p)) ∧
      (B p ≤ Ortholattice.sasakiHook q (A (Ortholattice.sasakiProj q p))) ∧
      (B₁ (Ortholattice.sasakiProj q (B₂ p)) ≤ Ortholattice.sasakiProj q p) ∧
      (Ortholattice.sasakiHook p q ≤ A₁ (Ortholattice.sasakiHook p (A₂ q))) ∧
      (Ortholattice.sasakiProj p (B (Ortholattice.sasakiHook p q)) ≤ A q) ∧
      (Ortholattice.sasakiHook p (B q) ≤ A (Ortholattice.sasakiHook p q)) ∧
      (Ortholattice.sasakiProj p (B₁ (Ortholattice.sasakiHook p (B₂ q))) ≤ q) := by
  have mono_of_PF : ∀ {X : (T → L) → (T → L)},
      X = R.tenseP ∨ X = R.tenseF → Monotone X := fun hX ↦ by
    rcases hX with rfl | rfl <;> [exact R.tenseP_mono; exact R.tenseF_mono]
  have ge_of_PF : ∀ {X : (T → L) → (T → L)},
      X = R.tenseP ∨ X = R.tenseF → ∀ u : T → L, u ≤ X u := fun hX u s ↦ by
    rcases hX with rfl | rfl
    · exact R.le_tenseP (R.refl s)
    · exact R.le_tenseF (R.refl s)
  have mono_of_HG : ∀ {Y : (T → L) → (T → L)},
      Y = R.tenseH ∨ Y = R.tenseG → Monotone Y := fun hY ↦ by
    rcases hY with rfl | rfl <;> [exact R.tenseH_mono; exact R.tenseG_mono]
  have le_of_HG : ∀ {Y : (T → L) → (T → L)},
      Y = R.tenseH ∨ Y = R.tenseG → ∀ u : T → L, Y u ≤ u := fun hY u s ↦ by
    rcases hY with rfl | rfl
    · exact R.tenseH_le (R.refl s)
    · exact R.tenseG_le (R.refl s)
  have hi : p ≤ Ortholattice.sasakiHook q (A₁ (Ortholattice.sasakiProj q (A₂ p))) := by
    refine Ortholattice.sasakiProj_le_iff.mp ?_
    exact (ge_of_PF hA₁ _).trans (mono_of_PF hA₁ (Ortholattice.sasakiProj_mono q (ge_of_PF hA₂ p)))
  have hii : B (Ortholattice.sasakiProj q p) ≤ Ortholattice.sasakiProj q (A p) :=
    (mono_of_HG hB (Ortholattice.sasakiProj_mono q (ge_of_PF hA p))).trans (le_of_HG hB _)
  have hiii : B p ≤ Ortholattice.sasakiHook q (A (Ortholattice.sasakiProj q p)) := by
    refine Ortholattice.sasakiProj_le_iff.mp ?_
    exact (ge_of_PF hA _).trans (mono_of_PF hA (Ortholattice.sasakiProj_mono q (le_of_HG hB p)))
  have hiv : B₁ (Ortholattice.sasakiProj q (B₂ p)) ≤ Ortholattice.sasakiProj q p :=
    (mono_of_HG hB₁ (Ortholattice.sasakiProj_mono q (le_of_HG hB₂ p))).trans (le_of_HG hB₁ _)
  have hv : Ortholattice.sasakiHook p q ≤ A₁ (Ortholattice.sasakiHook p (A₂ q)) :=
    (ge_of_PF hA₁ _).trans (mono_of_PF hA₁ (Ortholattice.sasakiHook_mono p (ge_of_PF hA₂ q)))
  have hvi : Ortholattice.sasakiProj p (B (Ortholattice.sasakiHook p q)) ≤ A q := by
    refine Ortholattice.sasakiProj_le_iff.mpr ?_
    exact (mono_of_HG hB (Ortholattice.sasakiHook_mono p (ge_of_PF hA q))).trans (le_of_HG hB _)
  have hvii : Ortholattice.sasakiHook p (B q) ≤ A (Ortholattice.sasakiHook p q) :=
    (ge_of_PF hA _).trans (mono_of_PF hA (Ortholattice.sasakiHook_mono p (le_of_HG hB q)))
  have hviii : Ortholattice.sasakiProj p (B₁ (Ortholattice.sasakiHook p (B₂ q))) ≤ q := by
    refine Ortholattice.sasakiProj_le_iff.mpr ?_
    exact (mono_of_HG hB₁ (Ortholattice.sasakiHook_mono p (le_of_HG hB₂ q))).trans (le_of_HG hB₁ _)
  exact ⟨hi, hii, hiii, hiv, hv, hvi, hvii, hviii⟩

/-- Instantiation of the dynamic-algebra, comparison, composition, and mixed Sasaki-tense
theorems on the non-distributive orthomodular lattice `L10` and `(Fin 5, ≤)`. -/
theorem ex1_satisfies_dynamic_and_sasaki_theorems :
    TenseAlgebra.IsDynamicAlgebra (L := L10)
        ex1TimeRel.tenseP ex1TimeRel.tenseF ex1TimeRel.tenseH ex1TimeRel.tenseG ∧
      (ex1TimeRel.tenseH ex1Q ≤ ex1Q ∧ ex1Q ≤ ex1TimeRel.tenseP ex1Q) ∧
      (ex1TimeRel.tenseP (ex1TimeRel.tenseP ex1P) = ex1TimeRel.tenseP ex1P) ∧
      (ex1TimeRel.tenseH ex1Q ≤
        Ortholattice.sasakiHook ex1P (ex1TimeRel.tenseF (Ortholattice.sasakiProj ex1P ex1Q))) := by
  have hser : ex1TimeRel.IsBidirectionalSerial := SetRel.isBidirectionalSerial_of_isRefl ex1TimeRel
  have hdyn := tense_isDynamicAlgebra (T := Fin 5) (L := L10) hser
  have h2 := ((tense_le_comparison_thm2 (T := Fin 5) (L := L10)).2 (R := ex1TimeRel) ex1Q)
  have h34 := (tense_composition_thm3_4 (T := Fin 5) (L := L10) (R := ex1TimeRel)
    ex1TimeRel.tenseP ex1TimeRel.tenseP ex1TimeRel.tenseH
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)).2 instIsTransEx1TimeRel ex1P
  have h7 := (tense_sasaki_mixed_thm7 (T := Fin 5) (L := L10) (R := ex1TimeRel)
    ex1TimeRel.tenseF ex1TimeRel.tenseP ex1TimeRel.tenseP
    ex1TimeRel.tenseH ex1TimeRel.tenseH ex1TimeRel.tenseH
    (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    ex1Q ex1P).2.2.1
  exact ⟨hdyn, ⟨h2.1, h2.2.1⟩, h34, h7⟩

end SasakiSection

end Papers.arxiv_2211_08317
