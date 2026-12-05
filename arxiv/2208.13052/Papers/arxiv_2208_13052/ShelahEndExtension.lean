module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapani Hyttinen, Jouko Väänänen, "On highly
   equivalent non-isomorphic countable models of arithmetic and set theory", arXiv:2208.13052,
   https://arxiv.org/abs/2208.13052. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13052.Defs

import Mathlib.Logic.Small.Basic
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Satisfiability

/-!
# Shelah's End Extension Theorem (`A1`–`A3`)

This module formalizes Shelah's theorem on minimal definable end-extensions for any consistent
first-order theory in a countable vocabulary satisfying assumptions `A1`–`A3` relative to a
definable strict linear order `ltF`.

## Main declarations

- `Papers.«arxiv-2208.13052».IsFormulaEndExtension`: end-extension predicate relative to a
  definable strict order formula `ltF`.
- `Papers.«arxiv-2208.13052».shelah_bounded_collection`: bounded collection in models of
  `strictLinearOrderSent`, `a1LeastSent`, `a2PredSent`, and `a3NoMaxSent`.
- `Papers.«arxiv-2208.13052».shellLtFormula`, `Papers.«arxiv-2208.13052».shellLt`: definable
  shell-max-then-lexicographic strict linear ordering on `Fin k → M`, with least-element,
  bounded-greatest, immediate-predecessor, and initial-segment lemmas.
- `Papers.«arxiv-2208.13052».stabilizeFormula`: parameter-free formula stabilization operator
  with unboundedness and eventual constancy (`stabilize_eventually_const`).
- `Papers.«arxiv-2208.13052».shelahChain`, `Papers.«arxiv-2208.13052».shelahFiniteConj`,
  `Papers.«arxiv-2208.13052».shelahType`, `Papers.«arxiv-2208.13052».psiSchema`: Shelah's
  complete `0`-type `p` and defining schema `Ψ_p`.
- `Papers.«arxiv-2208.13052».unique_realize_shelahType`,
  `Papers.«arxiv-2208.13052».exists_elementary_end_extension_realizing_shelahType`,
  `Papers.«arxiv-2208.13052».shelah_almost_minimal`: uniqueness, existence of elementary end
  extensions realizing `p(M)`, and almost minimality of `SH(M ∪ {a})`.

## Source correspondence

- `main.tex` (`arXiv:2208.13052`), lines 104–130 (Theorem 2) and lines 143–146.
-/

public section

namespace Papers.arxiv_2208_13052

open FirstOrder FirstOrder.Language
universe u v w w'
variable {L : Language.{u, v}}

section FormulaCombinators
private def leApply (ltF : L.BoundedFormula Empty 2) {n : ℕ} (t₁ t₂ : L.Term (Empty ⊕ Fin n)) :
    L.BoundedFormula Empty n := ltApply ltF t₁ t₂ ⊔ (t₁ =' t₂)
private lemma realize_leApply (ltF : L.BoundedFormula Empty 2) {M : Type w} [L.Structure M]
    {n : ℕ} (t₁ t₂ : L.Term (Empty ⊕ Fin n)) (v : Empty → M) (xs : Fin n → M) :
    (leApply ltF t₁ t₂).Realize v xs ↔
      ltOfFormula ltF M (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) ∨
        t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) := by
  simp only [leApply, BoundedFormula.realize_sup, realize_ltApply, ltOfFormula_iff,
    BoundedFormula.realize_bdEqual]

private def rebind {m n : ℕ} (φ : L.BoundedFormula Empty m) (f : Fin m → Fin n) :
    L.BoundedFormula Empty n := φ.substBound (fun i ↦ &(f i))
private lemma realize_rebind {M : Type w} [L.Structure M] {m n : ℕ}
    (φ : L.BoundedFormula Empty m) (f : Fin m → Fin n) (v : Empty → M) (xs : Fin n → M) :
    (rebind φ f).Realize v xs ↔ φ.Realize v (xs ∘ f) := by
  rw [rebind, BoundedFormula.realize_substBound]; rfl
private lemma realize_rebind_eq {M : Type w} [L.Structure M] {m n : ℕ}
    (φ : L.BoundedFormula Empty m) (f : Fin m → Fin n) (v : Empty → M)
    {xs : Fin n → M} {ys : Fin m → M} (h : ∀ i : Fin m, xs (f i) = ys i) :
    (rebind φ f).Realize v xs ↔ φ.Realize v ys :=
  (realize_rebind φ f v xs).trans (iff_of_eq (congrArg (φ.Realize v) (funext h)))
private lemma comp_append {α β : Type*} {k₁ k₂ : ℕ} (g : α → β) (f₁ : Fin k₁ → α)
    (f₂ : Fin k₂ → α) : g ∘ Fin.append f₁ f₂ = Fin.append (g ∘ f₁) (g ∘ f₂) :=
  funext (Fin.addCases (fun i ↦ by simp [Fin.append_left]) fun i ↦ by simp [Fin.append_right])
private lemma comp_singleton {α β : Type*} (g : α → β) (x : α) : g ∘ ![x] = ![g x] :=
  funext fun i ↦ by rw [Fin.eq_zero i]; rfl
private lemma comp_snoc_castSucc {α : Type*} {n : ℕ} (f : Fin n → α) (x : α) :
    Fin.snoc f x ∘ Fin.castSucc = f := by ext i; simp [Fin.snoc_castSucc]
private lemma comp_append_castAdd {α : Type*} {m k : ℕ} (f : Fin m → α) (g : Fin k → α) :
    Fin.append f g ∘ Fin.castAdd k = f := funext (Fin.append_left f g)
private lemma comp_append_natAdd {α : Type*} {m k : ℕ} (f : Fin m → α) (g : Fin k → α) :
    Fin.append f g ∘ Fin.natAdd m = g := funext (Fin.append_right f g)
private lemma comp_const {α β γ : Type*} (g : β → γ) (x : β) :
    g ∘ Function.const α x = fun _ ↦ g x := rfl
private lemma comp_assoc_rev {α β γ δ : Type*} (f : γ → δ) (g : β → γ) (h : α → β) :
    f ∘ (g ∘ h) = (f ∘ g) ∘ h := rfl
private lemma realize_bvar {M : Type w} [L.Structure M] {n : ℕ} (v : Empty → M) (xs : Fin n → M)
    (i : Fin n) : (&i : L.Term (Empty ⊕ Fin n)).realize (Sum.elim v xs) = xs i := rfl
private lemma append_elim0 {α : Type*} {m : ℕ} (xs : Fin m → α) (zs : Fin 0 → α) :
    Fin.append xs zs = xs := funext (Fin.append_left xs zs)
private def conjFin {m : ℕ} :
    ∀ {k : ℕ}, (Fin k → L.BoundedFormula Empty m) → L.BoundedFormula Empty m
  | 0, _ => ⊤ | _ + 1, f => f 0 ⊓ conjFin (fun i ↦ f i.succ)
private lemma realize_conjFin {M : Type w} [L.Structure M] {m : ℕ} (v : Empty → M)
    (xs : Fin m → M) : ∀ {k : ℕ} (f : Fin k → L.BoundedFormula Empty m),
    (conjFin f).Realize v xs ↔ ∀ i : Fin k, (f i).Realize v xs
  | 0, _ => by simp [conjFin]
  | _ + 1, f => by
    simp only [conjFin, BoundedFormula.realize_inf, realize_conjFin, Fin.forall_fin_succ]
private def disjFin {m : ℕ} :
    ∀ {k : ℕ}, (Fin k → L.BoundedFormula Empty m) → L.BoundedFormula Empty m
  | 0, _ => ⊥ | _ + 1, f => f 0 ⊔ disjFin (fun i ↦ f i.succ)
private lemma realize_disjFin {M : Type w} [L.Structure M] {m : ℕ} (v : Empty → M)
    (xs : Fin m → M) : ∀ {k : ℕ} (f : Fin k → L.BoundedFormula Empty m),
    (disjFin f).Realize v xs ↔ ∃ i : Fin k, (f i).Realize v xs
  | 0, _ => by simp [disjFin]
  | _ + 1, f => by
    simp only [disjFin, BoundedFormula.realize_sup, realize_disjFin, Fin.exists_fin_succ]
private def allN : ∀ {m : ℕ} (k : ℕ), L.BoundedFormula Empty (m + k) → L.BoundedFormula Empty m
  | _, 0, φ => φ | m, k + 1, φ => allN (m := m) k φ.all
private lemma realize_allN {M : Type w} [L.Structure M] :
    ∀ {m k : ℕ} (φ : L.BoundedFormula Empty (m + k)) (v : Empty → M) (xs : Fin m → M),
      (allN k φ).Realize v xs ↔ ∀ zs : Fin k → M, φ.Realize v (Fin.append xs zs)
  | _, 0, _, _, _ => by simp only [allN, append_elim0]; exact ⟨fun h _ ↦ h, (· Fin.elim0)⟩
  | m, k + 1, φ, v, xs => (realize_allN (m := m) (k := k) φ.all v xs).trans
      ⟨fun h zs ↦ by simpa only [← Fin.append_snoc, Fin.snoc_init_self] using
          (BoundedFormula.realize_all.mp (h (Fin.init zs))) (zs (Fin.last k)),
        fun h zs ↦ BoundedFormula.realize_all.mpr fun z ↦
          by simpa only [Fin.append_snoc] using h (Fin.snoc zs z)⟩
private def exN : ∀ {m : ℕ} (k : ℕ), L.BoundedFormula Empty (m + k) → L.BoundedFormula Empty m
  | _, 0, φ => φ | m, k + 1, φ => exN (m := m) k φ.ex
private lemma realize_exN {M : Type w} [L.Structure M] :
    ∀ {m k : ℕ} (φ : L.BoundedFormula Empty (m + k)) (v : Empty → M) (xs : Fin m → M),
      (exN k φ).Realize v xs ↔ ∃ zs : Fin k → M, φ.Realize v (Fin.append xs zs)
  | _, 0, _, _, _ => by
    simp only [exN, append_elim0]; exact ⟨fun h ↦ ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | m, k + 1, φ, v, xs => (realize_exN (m := m) (k := k) φ.ex v xs).trans
      ⟨fun ⟨zs, hzs⟩ ↦ let ⟨z, hz⟩ := BoundedFormula.realize_ex.mp hzs
          ⟨Fin.snoc zs z, by simpa only [Fin.append_snoc] using hz⟩,
        fun ⟨zs, hz⟩ ↦ ⟨Fin.init zs, BoundedFormula.realize_ex.mpr ⟨zs (Fin.last k),
          by simpa only [← Fin.append_snoc, Fin.snoc_init_self] using hz⟩⟩⟩
private lemma snoc_fin_empty {α : Type*} (x : Fin 0 → α) (a : α) : Fin.snoc x a = ![a] := by
  ext i; rw [Fin.eq_zero i, show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]; rfl
private lemma snoc2_eq {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl
private lemma empty_elim_eq {α : Type*} (v : Empty → α) : v = Empty.elim := Subsingleton.elim _ _

end FormulaCombinators

section OrderAndCollection
/-- An elementary embedding `f : M ↪ₑ[L] N` is a formula end-extension relative to `ltF` when
`Set.range f` is downward closed under `ltOfFormula ltF N`. -/
@[expose] def IsFormulaEndExtension (ltF : L.BoundedFormula Empty 2) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : M ↪ₑ[L] N) : Prop :=
  ∀ (m : M) (y : N), ltOfFormula ltF N y (f m) → y ∈ Set.range f

/-- Definitional unfolding of `IsFormulaEndExtension`. -/
theorem isFormulaEndExtension_def (ltF : L.BoundedFormula Empty 2) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : M ↪ₑ[L] N) : IsFormulaEndExtension ltF f =
      (∀ (m : M) (y : N), ltOfFormula ltF N y (f m) → y ∈ Set.range f) := rfl

/-- Characterization of `IsFormulaEndExtension`. -/
@[simp, grind =]
theorem isFormulaEndExtension_iff {ltF : L.BoundedFormula Empty 2} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {f : M ↪ₑ[L] N} : IsFormulaEndExtension ltF f ↔
      ∀ (m : M) (y : N), ltOfFormula ltF N y (f m) → y ∈ Set.range f := Iff.rfl

private def leOfFormula (ltF : L.BoundedFormula Empty 2) (M : Type w) [L.Structure M]
    (a b : M) : Prop := ltOfFormula ltF M a b ∨ a = b

section StoHelpers
variable {ltF : L.BoundedFormula Empty 2} {M : Type w} [L.Structure M]
private lemma sto_irrefl (h : M ⊨ strictLinearOrderSent ltF) (x : M) : ¬ ltOfFormula ltF M x x :=
  ((realize_strictLinearOrderSent ltF).mp h).irrefl x
private lemma sto_trans (h : M ⊨ strictLinearOrderSent ltF) {x y z : M}
    (h1 : ltOfFormula ltF M x y) (h2 : ltOfFormula ltF M y z) : ltOfFormula ltF M x z :=
  ((realize_strictLinearOrderSent ltF).mp h).trans x y z h1 h2
private lemma sto_asymm (h : M ⊨ strictLinearOrderSent ltF) {x y : M}
    (h1 : ltOfFormula ltF M x y) (h2 : ltOfFormula ltF M y x) : False :=
  sto_irrefl h x (sto_trans h h1 h2)
private lemma sto_tri (h : M ⊨ strictLinearOrderSent ltF) (x y : M) :
    ltOfFormula ltF M x y ∨ x = y ∨ ltOfFormula ltF M y x :=
  (Classical.em (ltOfFormula ltF M x y)).elim .inl fun h1 ↦
    (Classical.em (ltOfFormula ltF M y x)).elim (.inr ∘ .inr) fun h2 ↦
      .inr (.inl (((realize_strictLinearOrderSent ltF).mp h).trichotomous x y h1 h2))
private lemma sto_not_lt_iff_le (h : M ⊨ strictLinearOrderSent ltF) {a b : M} :
    ¬ ltOfFormula ltF M b a ↔ leOfFormula ltF M a b :=
  ⟨fun hn ↦ (sto_tri h a b).elim .inl (·.elim .inr (False.elim ∘ hn)),
    fun hle hba ↦ hle.elim (sto_asymm h · hba) (fun e ↦ sto_irrefl h a (e ▸ hba))⟩
private lemma sto_le_trans (h : M ⊨ strictLinearOrderSent ltF) {a b c : M}
    (h1 : leOfFormula ltF M a b) (h2 : leOfFormula ltF M b c) : leOfFormula ltF M a c :=
  h1.elim (fun h1 ↦ .inl (h2.elim (sto_trans h h1) (· ▸ h1))) (· ▸ h2)
private lemma sto_lt_of_lt_of_le (h : M ⊨ strictLinearOrderSent ltF) {a b c : M}
    (h1 : ltOfFormula ltF M a b) (h2 : leOfFormula ltF M b c) : ltOfFormula ltF M a c :=
  h2.elim (sto_trans h h1) (· ▸ h1)
private lemma sto_lt_of_le_of_lt (h : M ⊨ strictLinearOrderSent ltF) {a b c : M}
    (h1 : leOfFormula ltF M a b) (h2 : ltOfFormula ltF M b c) : ltOfFormula ltF M a c :=
  h1.elim (sto_trans h · h2) (· ▸ h2)
private lemma sto_exists_gt_pair (h : M ⊨ strictLinearOrderSent ltF)
    (ha3 : M ⊨ a3NoMaxSent ltF) (a b : M) :
    ∃ c : M, ltOfFormula ltF M a c ∧ ltOfFormula ltF M b c :=
  let ex := (realize_a3NoMaxSent ltF).mp ha3
  (sto_tri h a b).elim (fun h1 ↦ let ⟨c, hc⟩ := ex b; ⟨c, sto_trans h h1 hc, hc⟩) (·.elim
    (fun e ↦ let ⟨c, hc⟩ := ex a; ⟨c, hc, e ▸ hc⟩)
    fun h2 ↦ let ⟨c, hc⟩ := ex a; ⟨c, hc, sto_trans h h2 hc⟩)
private lemma a2_pred (h : M ⊨ strictLinearOrderSent ltF) (ha2 : M ⊨ a2PredSent ltF) {x₀ : M}
    (hex : ∃ z : M, ltOfFormula ltF M z x₀) : ∃ x₁ : M, ltOfFormula ltF M x₁ x₀ ∧
      ∀ w : M, ltOfFormula ltF M w x₀ → leOfFormula ltF M w x₁ :=
  let ⟨x₁, hx₁, hmax⟩ := (realize_a2PredSent ltF).mp ha2 x₀ hex
  ⟨x₁, hx₁, fun w hw ↦ (sto_not_lt_iff_le h).mp (hmax w hw)⟩
end StoHelpers

private def muF (ltF : L.BoundedFormula Empty 2) {k : ℕ}
    (φ : L.BoundedFormula Empty (k + 2)) : L.BoundedFormula Empty (k + 2) :=
  φ ⊓ ∀' (ltApply ltF &(Fin.last (k + 2)) &(Fin.castSucc (Fin.last (k + 1))) ⟹
    ∼(rebind φ (Fin.snoc (Fin.castSucc ∘ Fin.castSucc) (Fin.last (k + 2)))))
private lemma realize_muF (ltF : L.BoundedFormula Empty 2) {M : Type w} [L.Structure M]
    {k : ℕ} (φ : L.BoundedFormula Empty (k + 2)) (z : Fin k → M) (x y : M) :
    (muF ltF φ).Realize Empty.elim (Fin.snoc (Fin.snoc z x) y) ↔
      φ.Realize Empty.elim (Fin.snoc (Fin.snoc z x) y) ∧ ∀ y' : M,
        ltOfFormula ltF M y' y → ¬ φ.Realize Empty.elim (Fin.snoc (Fin.snoc z x) y') := by
  simp only [muF, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_ltApply, realize_bvar,
    ltOfFormula_iff, realize_rebind, Fin.comp_snoc, comp_assoc_rev, comp_snoc_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last]
private def qBndF (ltF : L.BoundedFormula Empty 2) {k : ℕ}
    (φ : L.BoundedFormula Empty (k + 2)) : L.BoundedFormula Empty (k + 2) :=
  let x'Idx := Fin.castSucc (Fin.last (k + 3))
  let c5 : Fin k → Fin (k + 5) :=
    Fin.castSucc ∘ Fin.castSucc ∘ Fin.castSucc ∘ Fin.castSucc ∘ Fin.castSucc
  let muAt := rebind (muF ltF φ) (Fin.snoc (Fin.snoc c5 x'Idx) (Fin.last (k + 4)))
  leApply ltF &(Fin.last (k + 1)) &(Fin.castSucc (Fin.last k)) ⊓ ∀' (∃' (∃'
    (ltApply ltF &x'Idx &(Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last (k + 1))))) ⊓
      muAt ⊓ ltApply ltF &(Fin.castSucc (Fin.castSucc (Fin.last (k + 2)))) &(Fin.last (k + 4)))))
private lemma realize_qBndF (ltF : L.BoundedFormula Empty 2) {M : Type w} [L.Structure M]
    {k : ℕ} (φ : L.BoundedFormula Empty (k + 2)) (z : Fin k → M) (a x : M) :
    (qBndF ltF φ).Realize Empty.elim (Fin.snoc (Fin.snoc z a) x) ↔ leOfFormula ltF M x a ∧
      ∀ b : M, ∃ x' y : M, ltOfFormula ltF M x' x ∧
        (muF ltF φ).Realize Empty.elim (Fin.snoc (Fin.snoc z x') y) ∧ ltOfFormula ltF M b y := by
  simp only [qBndF, BoundedFormula.realize_inf, realize_leApply, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, realize_ltApply, realize_bvar, ltOfFormula_iff, leOfFormula,
    realize_rebind, Fin.comp_snoc, comp_assoc_rev, comp_snoc_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, and_assoc]

/-- **Shelah's Bounded Collection Principle**: in any nonempty `L`-structure satisfying strict
linear order axioms and `A1`–`A3`, any total definable relation below an element `a` admits a
common upper bound `b` on witnesses for all `x < a`. -/
theorem shelah_bounded_collection (ltF : L.BoundedFormula Empty 2) {M : Type w} [L.Structure M]
    (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {k : ℕ} (ψ : L.BoundedFormula Empty (k + 1)), M ⊨ a1LeastSent ltF ψ)
    (ha2 : M ⊨ a2PredSent ltF) (ha3 : M ⊨ a3NoMaxSent ltF)
    {k : ℕ} (φ : L.BoundedFormula Empty (k + 2)) (z : Fin k → M) (a : M)
    (htot : ∀ x : M, ltOfFormula ltF M x a →
      ∃ y : M, φ.Realize Empty.elim (Fin.snoc (Fin.snoc z x) y)) :
    ∃ b : M, ∀ x : M, ltOfFormula ltF M x a →
      ∃ y : M, ltOfFormula ltF M y b ∧ φ.Realize Empty.elim (Fin.snoc (Fin.snoc z x) y) := by
  have hmu_ex x (hxa : ltOfFormula ltF M x a) :
      ∃ y, (muF ltF φ).Realize Empty.elim (Fin.snoc (Fin.snoc z x) y) :=
    let ⟨y₀, h⟩ := (realize_a1LeastSent ltF φ).mp (ha1 φ) (Fin.snoc z x) (htot x hxa)
    ⟨y₀, (realize_muF ltF φ z x y₀).mpr h⟩
  by_cases hQa : (qBndF ltF φ).Realize Empty.elim (Fin.snoc (Fin.snoc z a) a)
  · obtain ⟨x₀, hQx₀, hmin⟩ :=
      (realize_a1LeastSent ltF _).mp (ha1 (qBndF ltF φ)) (Fin.snoc z a) ⟨a, hQa⟩
    obtain ⟨hx₀a, hQunb⟩ := (realize_qBndF ltF φ z a x₀).mp hQx₀
    obtain ⟨x₁, hx₁x₀, hx₁pred⟩ := a2_pred hord ha2 (let ⟨x', _, h, _⟩ := hQunb a; ⟨x', h⟩)
    have hnq := hmin x₁ hx₁x₀; rw [realize_qBndF] at hnq; push Not at hnq
    obtain ⟨b₁, hb₁⟩ := hnq (.inl (sto_lt_of_lt_of_le hord hx₁x₀ hx₀a))
    obtain ⟨y₁, hy₁⟩ := hmu_ex x₁ (sto_lt_of_lt_of_le hord hx₁x₀ hx₀a)
    obtain ⟨b₂, hb₁b₂, hy₁b₂⟩ := sto_exists_gt_pair hord ha3 b₁ y₁
    obtain ⟨x', y, hx'x₀, hy_mu, hb₂y⟩ := hQunb b₂
    rcases hx₁pred x' hx'x₀ with hx'x₁ | rfl
    · exact False.elim (hb₁ x' y hx'x₁ hy_mu (sto_trans hord hb₁b₂ hb₂y))
    · rw [realize_muF] at hy_mu hy₁; exact False.elim (sto_asymm hord hb₂y
        ((sto_tri hord y y₁).elim (fun h ↦ False.elim (hy₁.2 y h hy_mu.1))
          (·.elim (· ▸ hy₁b₂) fun h ↦ False.elim (hy_mu.2 y₁ h hy₁.1))))
  · rw [realize_qBndF] at hQa; push Not at hQa
    obtain ⟨b, hb⟩ := hQa (.inr rfl); obtain ⟨b', hbb'⟩ := (realize_a3NoMaxSent ltF).mp ha3 b
    exact ⟨b', fun x hxa ↦ let ⟨y, hy⟩ := hmu_ex x hxa
      ⟨y, sto_lt_of_le_of_lt hord ((sto_not_lt_iff_le hord).mp (hb x y hxa hy)) hbb',
        ((realize_muF ltF φ z x y).mp hy).1⟩⟩

end OrderAndCollection

section ShellOrdering
private lemma realize_ite_top {M : Type w} [L.Structure M] {n : ℕ} (P : Prop) [Decidable P]
    (φ : L.BoundedFormula Empty n) (v : Empty → M) (xs : Fin n → M) :
    (if P then φ else ⊤).Realize v xs ↔ (P → φ.Realize v xs) := by
  split_ifs with h <;> simp [h]
private def maxLtFormula (ltF : L.BoundedFormula Empty 2) (k : ℕ) :
    L.BoundedFormula Empty (k + k) :=
  disjFin fun i : Fin k ↦ conjFin fun j : Fin k ↦ ltApply ltF &(Fin.castAdd k j) &(Fin.natAdd k i)

/-- First-order formula `shellLtFormula ltF k` defining the shell ordering on `k`-tuples:
first comparing `max_i a_i` vs `max_i b_i`, breaking ties lexicographically. -/
def shellLtFormula (ltF : L.BoundedFormula Empty 2) (k : ℕ) : L.BoundedFormula Empty (k + k) :=
  let maxRev := disjFin fun i : Fin k ↦
    conjFin fun j : Fin k ↦ ltApply ltF &(Fin.natAdd k j) &(Fin.castAdd k i)
  let lex := disjFin fun i : Fin k ↦
    conjFin (fun j : Fin k ↦ if j < i then &(Fin.castAdd k j) =' &(Fin.natAdd k j) else ⊤) ⊓
      ltApply ltF &(Fin.castAdd k i) &(Fin.natAdd k i)
  maxLtFormula ltF k ⊔ (∼(maxLtFormula ltF k) ⊓ ∼maxRev ⊓ lex)

/-- The shell strict ordering on `k`-tuples `Fin k → M` induced by `ltF`. -/
def shellLt (ltF : L.BoundedFormula Empty 2) (M : Type w) [L.Structure M]
    (k : ℕ) (a b : Fin k → M) : Prop :=
  (shellLtFormula ltF k).Realize Empty.elim (Fin.append a b)

/-- Semantic characterization of `shellLtFormula`. -/
@[simp, grind =]
theorem realize_shellLtFormula {ltF : L.BoundedFormula Empty 2} {M : Type w} [L.Structure M]
    {k : ℕ} (v : Empty → M) (a b : Fin k → M) :
    (shellLtFormula ltF k).Realize v (Fin.append a b) ↔ shellLt ltF M k a b := by
  rw [empty_elim_eq v, shellLt]

/-- Semantic characterization of `shellLt`. -/
@[simp, grind =]
theorem shellLt_iff {ltF : L.BoundedFormula Empty 2} {M : Type w} [L.Structure M]
    {k : ℕ} {a b : Fin k → M} :
    shellLt ltF M k a b ↔
      (∃ i : Fin k, ∀ j : Fin k, ltOfFormula ltF M (a j) (b i)) ∨
        ((¬ ∃ i : Fin k, ∀ j : Fin k, ltOfFormula ltF M (a j) (b i)) ∧
          (¬ ∃ i : Fin k, ∀ j : Fin k, ltOfFormula ltF M (b j) (a i)) ∧
          (∃ i : Fin k, (∀ j : Fin k, j < i → a j = b j) ∧ ltOfFormula ltF M (a i) (b i))) := by
  simp only [shellLt, shellLtFormula, maxLtFormula, BoundedFormula.realize_sup,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_disjFin, realize_conjFin,
    realize_ite_top, BoundedFormula.realize_bdEqual, realize_ltApply, realize_bvar,
    Fin.append_left, Fin.append_right, ltOfFormula_iff, and_assoc]

/-- On `0`-tuples, `shellLt` is empty. -/
theorem shellLt_zero {ltF : L.BoundedFormula Empty 2} {M : Type w} [L.Structure M]
    (a b : Fin 0 → M) : ¬ shellLt ltF M 0 a b := by simp [shellLt_iff]

section ShellHelpers
variable {ltF : L.BoundedFormula Empty 2} {M : Type w} [L.Structure M]

private lemma exists_tupleMax (hord : M ⊨ strictLinearOrderSent ltF) : ∀ {k : ℕ}
    (a : Fin (k + 1) → M), ∃ i₀ : Fin (k + 1), ∀ j : Fin (k + 1), leOfFormula ltF M (a j) (a i₀)
  | 0, _ => ⟨0, fun j ↦ by rw [Fin.eq_zero j]; exact .inr rfl⟩
  | k + 1, a =>
    let ⟨i₀, hi₀⟩ := exists_tupleMax hord (Fin.init a)
    (sto_tri hord (a i₀.castSucc) (a (Fin.last (k + 1)))).elim
      (fun hlt ↦ ⟨Fin.last _, Fin.lastCases (.inr rfl) fun j ↦
        .inl (sto_lt_of_le_of_lt hord (by simpa [Fin.init] using hi₀ j) hlt)⟩)
      (·.elim (fun heq ↦ ⟨Fin.last _, Fin.lastCases (.inr rfl)
          fun j ↦ heq ▸ by simpa [Fin.init] using hi₀ j⟩)
        fun hgt ↦ ⟨i₀.castSucc, Fin.lastCases (.inl hgt)
          fun j ↦ by simpa [Fin.init] using hi₀ j⟩)

private noncomputable def tupleMax (hord : M ⊨ strictLinearOrderSent ltF) {k : ℕ}
    (a : Fin (k + 1) → M) : M := a (exists_tupleMax hord a).choose
private lemma le_tupleMax (hord : M ⊨ strictLinearOrderSent ltF) {k : ℕ} (a : Fin (k + 1) → M)
    (j : Fin (k + 1)) : leOfFormula ltF M (a j) (tupleMax hord a) :=
  (exists_tupleMax hord a).choose_spec j
private lemma tupleMax_eq_of_le_mem (hord : M ⊨ strictLinearOrderSent ltF) {k : ℕ}
    {y : Fin (k + 1) → M} {w : M} (hb : ∀ j, leOfFormula ltF M (y j) w) (ha : ∃ j, y j = w) :
    tupleMax hord y = w := let ⟨_, hj⟩ := ha
  (sto_tri hord (tupleMax hord y) w).elim (fun h ↦ False.elim
      (sto_irrefl hord _ (sto_lt_of_lt_of_le hord h (hj ▸ le_tupleMax hord y _))))
    (·.elim id fun h3 ↦ False.elim ((sto_not_lt_iff_le hord).mpr (hb _) h3))
private lemma tupleMax_lt_iff (hord : M ⊨ strictLinearOrderSent ltF) {k : ℕ}
    (a b : Fin (k + 1) → M) : ltOfFormula ltF M (tupleMax hord a) (tupleMax hord b) ↔
      ∃ i : Fin (k + 1), ∀ j : Fin (k + 1), ltOfFormula ltF M (a j) (b i) :=
  ⟨fun hlt ↦ ⟨_, fun j ↦ sto_lt_of_le_of_lt hord (le_tupleMax hord a j) hlt⟩,
    fun ⟨i, hi⟩ ↦ sto_lt_of_lt_of_le hord (hi _) (le_tupleMax hord b i)⟩
private lemma shellLt_succ_iff (hord : M ⊨ strictLinearOrderSent ltF) {k : ℕ}
    (a b : Fin (k + 1) → M) :
    shellLt ltF M (k + 1) a b ↔ ltOfFormula ltF M (tupleMax hord a) (tupleMax hord b) ∨
      (tupleMax hord a = tupleMax hord b ∧ ∃ i : Fin (k + 1),
        (∀ j : Fin (k + 1), j < i → a j = b j) ∧ ltOfFormula ltF M (a i) (b i)) := by
  rw [shellLt_iff, ← tupleMax_lt_iff hord a b, ← tupleMax_lt_iff hord b a]
  exact ⟨(·.elim .inl fun ⟨h1, h2, h3⟩ ↦
      .inr ⟨((realize_strictLinearOrderSent ltF).mp hord).trichotomous _ _ h1 h2, h3⟩),
    (·.elim .inl fun ⟨heq, h3⟩ ↦ .inr ⟨heq ▸ sto_irrefl hord _, heq ▸ sto_irrefl hord _, h3⟩)⟩
end ShellHelpers

/-- `shellLt ltF M k` is a strict total order on `Fin k → M`. -/
theorem shellLt_isStrictTotalOrder (ltF : L.BoundedFormula Empty 2) {M : Type w} [L.Structure M]
    (hord : M ⊨ strictLinearOrderSent ltF) (k : ℕ) :
    IsStrictTotalOrder (Fin k → M) (shellLt ltF M k) := by
  cases k with
  | zero => exact
    { irrefl := fun a ↦ shellLt_zero a a
      trans := fun a _ _ h ↦ (shellLt_zero a _ h).elim
      trichotomous := fun a b _ _ ↦ Subsingleton.elim a b }
  | succ k => exact
    { irrefl := fun a ha ↦ ((shellLt_succ_iff hord a a).mp ha).elim (sto_irrefl hord _)
        fun ⟨_, _, _, hi⟩ ↦ sto_irrefl hord _ hi
      trans := fun a b c hab hbc ↦ by
        rw [shellLt_succ_iff hord] at hab hbc ⊢
        refine hab.elim (fun h ↦ .inl (hbc.elim (sto_trans hord h) (·.1 ▸ h)))
          fun ⟨hab_eq, i₁, hi₁, hl₁⟩ ↦ hbc.elim (fun h ↦ .inl (hab_eq ▸ h))
            fun ⟨hbc_eq, i₂, hi₂, hl₂⟩ ↦ .inr ⟨hab_eq.trans hbc_eq, ?_⟩
        rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
        · exact ⟨i₁, fun j h ↦ (hi₁ j h).trans (hi₂ j (h.trans hi)), hi₂ i₁ hi ▸ hl₁⟩
        · exact ⟨i₁, fun j h ↦ (hi₁ j h).trans (hi₂ j h), sto_trans hord hl₁ hl₂⟩
        · exact ⟨i₂, fun j h ↦ (hi₁ j (h.trans hi)).trans (hi₂ j h), (hi₁ i₂ hi).symm ▸ hl₂⟩
      trichotomous := fun a b hab hba ↦ by
        rw [shellLt_succ_iff hord] at hab hba; push Not at hab hba
        have hm := ((realize_strictLinearOrderSent ltF).mp hord).trichotomous _ _ hab.1 hba.1
        by_contra hne; classical
        have hex : ∃ n : ℕ, ∃ hn : n < k + 1, a ⟨n, hn⟩ ≠ b ⟨n, hn⟩ :=
          by_contra fun h ↦ hne (funext fun i ↦ by_contra fun hn ↦ h ⟨i.1, i.2, hn⟩)
        let idx : Fin (k + 1) := ⟨Nat.find hex, (Nat.find_spec hex).1⟩
        have heq j (hj : j < idx) := by_contra fun hn ↦ Nat.find_min hex hj ⟨j.isLt, hn⟩
        exact (sto_tri hord (a idx) (b idx)).elim (hab.2 hm idx heq)
          (·.elim (Nat.find_spec hex).2 (hba.2 hm.symm idx fun j hj ↦ (heq j hj).symm)) }

section ShellOptHelpers
variable {ltF : L.BoundedFormula Empty 2} {M : Type w} [L.Structure M]

private lemma shellLt_trans (hord : M ⊨ strictLinearOrderSent ltF) {k : ℕ} {a b c : Fin k → M}
    (h1 : shellLt ltF M k a b) (h2 : shellLt ltF M k b c) : shellLt ltF M k a c :=
  (shellLt_isStrictTotalOrder ltF hord k).trans a b c h1 h2
private lemma shellLt_tri (hord : M ⊨ strictLinearOrderSent ltF) {k : ℕ} (a b : Fin k → M) :
    shellLt ltF M k a b ∨ a = b ∨ shellLt ltF M k b a := by
  by_cases h1 : shellLt ltF M k a b; · exact .inl h1
  by_cases h2 : shellLt ltF M k b a; · exact .inr (.inr h2)
  exact .inr (.inl ((shellLt_isStrictTotalOrder ltF hord k).trichotomous a b h1 h2))
private def maxWitF (ltF : L.BoundedFormula Empty 2) {m k : ℕ}
    (φ : L.BoundedFormula Empty (m + (k + 1))) : L.BoundedFormula Empty (m + 1) :=
  let n := k + 1; let wIdx := &(Fin.castAdd n (Fin.last m))
  let φAt := rebind φ (Fin.append (Fin.castAdd n ∘ Fin.castSucc) (Fin.natAdd (m + 1)))
  exN n (φAt ⊓ (conjFin fun j : Fin n ↦ leApply ltF &(Fin.natAdd (m + 1) j) wIdx) ⊓
    (disjFin fun j : Fin n ↦ &(Fin.natAdd (m + 1) j) =' wIdx))
private lemma realize_maxWitF {m k : ℕ} (φ : L.BoundedFormula Empty (m + (k + 1)))
    (z : Fin m → M) (w : M) :
    (maxWitF ltF φ).Realize Empty.elim (Fin.snoc z w) ↔
      ∃ y : Fin (k + 1) → M, φ.Realize Empty.elim (Fin.append z y) ∧
        (∀ j, leOfFormula ltF M (y j) w) ∧ (∃ j, y j = w) := by
  simp only [maxWitF, realize_exN, BoundedFormula.realize_inf, realize_conjFin, realize_disjFin,
    realize_leApply, BoundedFormula.realize_bdEqual, realize_bvar, ltOfFormula_iff, leOfFormula,
    realize_rebind, comp_append, comp_assoc_rev, comp_append_castAdd, comp_append_natAdd,
    comp_snoc_castSucc, Fin.append_left, Fin.append_right, Fin.snoc_last, and_assoc]
private def cStepF (ltF : L.BoundedFormula Empty 2) {m k : ℕ}
    (φ : L.BoundedFormula Empty (m + (k + 1))) (i₀ : Fin (k + 1)) :
    L.BoundedFormula Empty (((m + 1) + (k + 1)) + 1) :=
  let n := k + 1; let p := (m + 1) + n
  let φAt := rebind φ (Fin.append
    (Fin.castAdd n ∘ Fin.castSucc ∘ Fin.castAdd n ∘ Fin.castSucc) (Fin.natAdd (p + 1)))
  let wIdx : Fin ((p + 1) + n) := Fin.castAdd n (Fin.castSucc (Fin.castAdd n (Fin.last m)))
  let bdd := conjFin fun j : Fin n ↦ leApply ltF &(Fin.natAdd (p + 1) j) &wIdx
  let att := disjFin fun j : Fin n ↦ &(Fin.natAdd (p + 1) j) =' &wIdx
  let pre := conjFin fun j : Fin n ↦ if j < i₀ then
    &(Fin.natAdd (p + 1) j) =' &(Fin.castAdd n (Fin.castSucc (Fin.natAdd (m + 1) j))) else ⊤
  exN n (φAt ⊓ bdd ⊓ att ⊓ pre ⊓ (&(Fin.natAdd (p + 1) i₀) =' &(Fin.castAdd n (Fin.last p))))
private lemma realize_cStepF {m k : ℕ} (φ : L.BoundedFormula Empty (m + (k + 1)))
    (i₀ : Fin (k + 1)) (z : Fin m → M) (w : M) (y : Fin (k + 1) → M) (x : M) :
    (cStepF ltF φ i₀).Realize Empty.elim (Fin.snoc (Fin.append (Fin.snoc z w) y) x) ↔
      ∃ y' : Fin (k + 1) → M, φ.Realize Empty.elim (Fin.append z y') ∧
        (∀ j, leOfFormula ltF M (y' j) w) ∧ (∃ j, y' j = w) ∧
        (∀ j, j < i₀ → y' j = y j) ∧ y' i₀ = x := by
  simp only [cStepF, realize_exN, BoundedFormula.realize_inf, realize_conjFin, realize_disjFin,
    realize_leApply, realize_ite_top, BoundedFormula.realize_bdEqual, realize_bvar,
    ltOfFormula_iff, leOfFormula, realize_rebind, comp_append, comp_assoc_rev,
    comp_append_castAdd, comp_append_natAdd, comp_snoc_castSucc, Fin.append_left,
    Fin.append_right, Fin.snoc_last, Fin.snoc_castSucc, and_assoc]
private lemma shell_opt_aux (hord : M ⊨ strictLinearOrderSent ltF) (R : M → M → Prop)
    {m k : ℕ} (φ : L.BoundedFormula Empty (m + (k + 1))) (z : Fin m → M)
    (hw_opt : ∃ w₀, (maxWitF ltF φ).Realize Empty.elim (Fin.snoc z w₀) ∧
      ∀ w, (maxWitF ltF φ).Realize Empty.elim (Fin.snoc z w) → ¬ R w w₀)
    (hc_opt : ∀ (w₀ : M) (i₀ : Fin (k + 1)) (y : Fin (k + 1) → M),
      (∃ x, (cStepF ltF φ i₀).Realize Empty.elim (Fin.snoc (Fin.append (Fin.snoc z w₀) y) x)) →
      ∃ x₀, (cStepF ltF φ i₀).Realize Empty.elim (Fin.snoc (Fin.append (Fin.snoc z w₀) y) x₀) ∧
        ∀ x, (cStepF ltF φ i₀).Realize Empty.elim
          (Fin.snoc (Fin.append (Fin.snoc z w₀) y) x) → ¬ R x x₀) :
    ∃ y₀ : Fin (k + 1) → M, φ.Realize Empty.elim (Fin.append z y₀) ∧
      ∀ y, φ.Realize Empty.elim (Fin.append z y) → ¬ (R (tupleMax hord y) (tupleMax hord y₀) ∨
        (tupleMax hord y = tupleMax hord y₀ ∧
          ∃ l, (∀ j, j < l → y j = y₀ j) ∧ R (y l) (y₀ l))) := by
  let n := k + 1; obtain ⟨w₀, hw₀_real, hw₀_opt⟩ := hw_opt
  have hprefix : ∀ t ≤ n, ∃ y : Fin n → M, φ.Realize Empty.elim (Fin.append z y) ∧
      (∀ j, leOfFormula ltF M (y j) w₀) ∧ (∃ j, y j = w₀) ∧
      ∀ y', φ.Realize Empty.elim (Fin.append z y') → (∀ j, leOfFormula ltF M (y' j) w₀) →
        (∃ j, y' j = w₀) → ¬ ∃ l : Fin n, l.val < t ∧
          (∀ j, j < l → y' j = y j) ∧ R (y' l) (y l) := fun t ↦ by
    induction t with
    | zero => exact fun _ ↦ let ⟨y, hy, hyb, hya⟩ := (realize_maxWitF φ z w₀).mp hw₀_real
        ⟨y, hy, hyb, hya, fun _ _ _ _ ⟨l, hl, _⟩ ↦ Nat.not_lt_zero _ hl⟩
    | succ t ih =>
      intro ht; obtain ⟨y, hy, hyb, hya, hy_opt⟩ := ih (Nat.le_of_succ_le ht)
      let i₀ : Fin n := ⟨t, ht⟩
      obtain ⟨x₀, hx₀_r, hx₀_o⟩ := hc_opt w₀ i₀ y ⟨y i₀,
        (realize_cStepF φ i₀ z w₀ y (y i₀)).mpr ⟨y, hy, hyb, hya, fun _ _ ↦ rfl, rfl⟩⟩
      obtain ⟨y₁, hy₁, hy₁b, hy₁a, hpre, hi₀⟩ := (realize_cStepF φ i₀ z w₀ y x₀).mp hx₀_r
      exact ⟨y₁, hy₁, hy₁b, hy₁a, fun y' hy' hy'b hy'a ⟨l, hlt, heq, hR⟩ ↦
        (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim
          (fun h ↦ hy_opt y' hy' hy'b hy'a
            ⟨l, h, fun j hj ↦ (heq j hj).trans (hpre j (hj.trans h)), hpre l h ▸ hR⟩)
          fun h ↦ let e : l = i₀ := Fin.ext h; hx₀_o (y' i₀)
            ((realize_cStepF φ i₀ z w₀ y (y' i₀)).mpr
              ⟨y', hy', hy'b, hy'a, fun j hj ↦ (heq j (e ▸ hj)).trans (hpre j hj), rfl⟩)
            (hi₀ ▸ e ▸ hR)⟩
  obtain ⟨y₀, hy₀, hy₀b, hy₀a, hy₀_opt⟩ := hprefix n le_rfl
  have hm₀ : tupleMax hord y₀ = w₀ := tupleMax_eq_of_le_mem hord hy₀b hy₀a
  exact ⟨y₀, hy₀, fun y hy hbad ↦ hbad.elim
    (fun h ↦ hw₀_opt (tupleMax hord y)
      ((realize_maxWitF (ltF := ltF) φ z _).mpr ⟨y, hy, le_tupleMax hord y, _, rfl⟩) (hm₀ ▸ h))
    fun ⟨heq, l, hl⟩ ↦ hy₀_opt y hy (fun j ↦ (hm₀ ▸ heq) ▸ le_tupleMax hord y j)
      ⟨_, hm₀ ▸ heq⟩ ⟨l, l.isLt, hl⟩⟩
end ShellOptHelpers

/-- Every nonempty definable set of `k`-tuples in `M` has a `shellLt`-least element. -/
theorem shellLt_least (ltF : L.BoundedFormula Empty 2) {M : Type w} [L.Structure M]
    (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {l : ℕ} (ψ : L.BoundedFormula Empty (l + 1)), M ⊨ a1LeastSent ltF ψ)
    {m k : ℕ} (φ : L.BoundedFormula Empty (m + k)) (z : Fin m → M)
    (hex : ∃ y : Fin k → M, φ.Realize Empty.elim (Fin.append z y)) :
    ∃ y₀ : Fin k → M, φ.Realize Empty.elim (Fin.append z y₀) ∧
      ∀ y : Fin k → M, shellLt ltF M k y y₀ → ¬ φ.Realize Empty.elim (Fin.append z y) := by
  cases k with
  | zero => exact let ⟨y₀, hy₀⟩ := hex; ⟨y₀, hy₀, fun y hlt _ ↦ shellLt_zero y y₀ hlt⟩
  | succ k =>
    obtain ⟨w₀, hw₀, hw₀_min⟩ := (realize_a1LeastSent ltF _).mp (ha1 (maxWitF ltF φ)) z
      (let ⟨y, hy⟩ := hex; ⟨tupleMax hord y,
        (realize_maxWitF (ltF := ltF) φ z _).mpr ⟨y, hy, le_tupleMax hord y, _, rfl⟩⟩)
    obtain ⟨y₀, hy₀, hopt⟩ := shell_opt_aux hord (ltOfFormula ltF M) φ z
      ⟨w₀, hw₀, fun w hw hlt ↦ hw₀_min w hlt hw⟩ fun w₀ i₀ y hx ↦
        let ⟨x₀, hx₀, hmin⟩ := (realize_a1LeastSent ltF _).mp (ha1 (cStepF ltF φ i₀)) _ hx
        ⟨x₀, hx₀, fun x hx' hlt ↦ hmin x hlt hx'⟩
    exact ⟨y₀, hy₀, fun y hlt hy ↦ hopt y hy ((shellLt_succ_iff hord y y₀).mp hlt)⟩

private def ubF (ltF : L.BoundedFormula Empty 2) {m : ℕ}
    (φ : L.BoundedFormula Empty (m + 1)) : L.BoundedFormula Empty (m + 1) :=
  ∀' (rebind φ (Fin.snoc (Fin.castSucc ∘ Fin.castSucc) (Fin.last (m + 1))) ⟹
    leApply ltF &(Fin.last (m + 1)) &(Fin.castSucc (Fin.last m)))
private lemma realize_ubF {ltF : L.BoundedFormula Empty 2} {M : Type w} [L.Structure M]
    {m : ℕ} (φ : L.BoundedFormula Empty (m + 1)) (z : Fin m → M) (u : M) :
    (ubF ltF φ).Realize Empty.elim (Fin.snoc z u) ↔
      ∀ x : M, φ.Realize Empty.elim (Fin.snoc z x) → leOfFormula ltF M x u := by
  simp only [ubF, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_leApply,
    realize_bvar, ltOfFormula_iff, leOfFormula, realize_rebind, Fin.comp_snoc, comp_assoc_rev,
    comp_snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
private lemma a1_a2_exists_greatest {ltF : L.BoundedFormula Empty 2} {M : Type w} [L.Structure M]
    (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {l : ℕ} (ψ : L.BoundedFormula Empty (l + 1)), M ⊨ a1LeastSent ltF ψ)
    (ha2 : M ⊨ a2PredSent ltF) {m : ℕ} (φ : L.BoundedFormula Empty (m + 1)) (z : Fin m → M)
    (b : M) (hex : ∃ x, φ.Realize Empty.elim (Fin.snoc z x))
    (hbdd : ∀ x, φ.Realize Empty.elim (Fin.snoc z x) → leOfFormula ltF M x b) :
    ∃ x₀, φ.Realize Empty.elim (Fin.snoc z x₀) ∧
      ∀ x, φ.Realize Empty.elim (Fin.snoc z x) → ¬ ltOfFormula ltF M x₀ x := by
  obtain ⟨u₀, hu₀_r, hu₀_m⟩ := (realize_a1LeastSent ltF _).mp (ha1 (ubF ltF φ)) z
    ⟨b, (realize_ubF φ z b).mpr hbdd⟩
  have hu₀ := (realize_ubF φ z u₀).mp hu₀_r
  by_cases hφ : φ.Realize Empty.elim (Fin.snoc z u₀)
  · exact ⟨u₀, hφ, fun x hx ↦ (sto_not_lt_iff_le hord).mpr (hu₀ x hx)⟩
  · obtain ⟨xw, hxw⟩ := hex; obtain ⟨u₁, hlt, hpred⟩ := a2_pred hord ha2
      ⟨xw, (hu₀ xw hxw).elim id fun h ↦ False.elim (hφ (h ▸ hxw))⟩
    exact False.elim (hu₀_m u₁ hlt ((realize_ubF φ z u₁).mpr fun x hx ↦
      (hu₀ x hx).elim (hpred x) fun h ↦ False.elim (hφ (h ▸ hx))))

/-- Every nonempty definable bounded set of `k`-tuples in `M` has a `shellLt`-greatest element. -/
theorem shellLt_bounded_greatest (ltF : L.BoundedFormula Empty 2) {M : Type w} [L.Structure M]
    (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {l : ℕ} (ψ : L.BoundedFormula Empty (l + 1)), M ⊨ a1LeastSent ltF ψ)
    (ha2 : M ⊨ a2PredSent ltF) {m k : ℕ} (φ : L.BoundedFormula Empty (m + k)) (z : Fin m → M)
    (b : M) (hex : ∃ y : Fin k → M, φ.Realize Empty.elim (Fin.append z y))
    (hbdd : ∀ y : Fin k → M, φ.Realize Empty.elim (Fin.append z y) →
      ∀ j : Fin k, ltOfFormula ltF M (y j) b ∨ y j = b) :
    ∃ y₀ : Fin k → M, φ.Realize Empty.elim (Fin.append z y₀) ∧
      ∀ y : Fin k → M, φ.Realize Empty.elim (Fin.append z y) → ¬ shellLt ltF M k y₀ y := by
  cases k with
  | zero => exact let ⟨y₀, hy₀⟩ := hex; ⟨y₀, hy₀, fun y _ hlt ↦ shellLt_zero y₀ y hlt⟩
  | succ k =>
    obtain ⟨y₀, hy₀, hopt⟩ := shell_opt_aux hord (fun a c ↦ ltOfFormula ltF M c a) φ z
      (a1_a2_exists_greatest hord ha1 ha2 (maxWitF ltF φ) z b
        (let ⟨y, hy⟩ := hex; ⟨tupleMax hord y,
          (realize_maxWitF (ltF := ltF) φ z _).mpr ⟨y, hy, le_tupleMax hord y, _, rfl⟩⟩)
        fun w hw ↦ let ⟨y, hy, _, _, hj⟩ := (realize_maxWitF (ltF := ltF) φ z w).mp hw
          hj ▸ hbdd y hy _)
      (fun w₀ i₀ y hx ↦ a1_a2_exists_greatest hord ha1 ha2 (cStepF ltF φ i₀) _ w₀ hx
        fun x hx' ↦ let ⟨_, _, hy'b, _, _, hyeq⟩ :=
          (realize_cStepF (ltF := ltF) φ i₀ z w₀ y x).mp hx'; hyeq ▸ hy'b i₀)
    exact ⟨y₀, hy₀, fun y hy hlt ↦ hopt y hy (((shellLt_succ_iff hord y₀ y).mp hlt).elim .inl
      fun ⟨heq, l, hl, hlt'⟩ ↦ .inr ⟨heq.symm, l, fun j hj ↦ (hl j hj).symm, hlt'⟩)⟩

/-- Every `shellLt`-nonminimal tuple `y : Fin k → M` has an immediate `shellLt`-predecessor. -/
theorem shellLt_immediate_pred (ltF : L.BoundedFormula Empty 2) {M : Type w} [L.Structure M]
    (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {l : ℕ} (ψ : L.BoundedFormula Empty (l + 1)), M ⊨ a1LeastSent ltF ψ)
    (ha2 : M ⊨ a2PredSent ltF) {k : ℕ} (y : Fin k → M)
    (hex : ∃ z : Fin k → M, shellLt ltF M k z y) :
    ∃ y₁ : Fin k → M, shellLt ltF M k y₁ y ∧
      ∀ z : Fin k → M, shellLt ltF M k z y ↔ (shellLt ltF M k z y₁ ∨ z = y₁) := by
  cases k with
  | zero => exact False.elim (let ⟨z, hz⟩ := hex; shellLt_zero z y hz)
  | succ k =>
    let φ : L.BoundedFormula Empty ((k + 1) + (k + 1)) :=
      rebind (shellLtFormula ltF (k + 1)) (Fin.append (Fin.natAdd (k + 1)) (Fin.castAdd (k + 1)))
    have hφ (z : Fin (k + 1) → M) : φ.Realize Empty.elim (Fin.append y z) ↔
        shellLt ltF M (k + 1) z y := by simp only [φ, realize_rebind, comp_append,
      comp_append_natAdd, comp_append_castAdd, realize_shellLtFormula]
    obtain ⟨y₁, hy₁, hmax⟩ := shellLt_bounded_greatest ltF hord ha1 ha2 φ y (tupleMax hord y)
      (let ⟨z, hz⟩ := hex; ⟨z, (hφ z).mpr hz⟩) fun z hz j ↦ ((hφ z).mp hz |>
        (shellLt_succ_iff hord z y).mp).elim (sto_le_trans hord (le_tupleMax hord z j) ∘ .inl)
        fun ⟨heq, _⟩ ↦ heq ▸ le_tupleMax hord z j
    have hy₁_lt : shellLt ltF M (k + 1) y₁ y := (hφ y₁).mp hy₁
    exact ⟨y₁, hy₁_lt, fun z ↦ ⟨fun hzy ↦ (shellLt_tri hord z y₁).elim .inl
      (·.elim .inr fun h ↦ False.elim (hmax z ((hφ z).mpr hzy) h)),
      fun h ↦ h.elim (shellLt_trans hord · hy₁_lt) (· ▸ hy₁_lt)⟩⟩

/-- Initial-segment property for `shellLt` on nonempty tuples `Fin (k + 1) → M`: any tuple with
all coordinates strictly below `w₀` lies `shellLt`-below `fun _ ↦ w₀`, and `w₀ ≤ w₁` preserves
`shellLt` on constant tuples. -/
theorem shellLt_initial_segment (ltF : L.BoundedFormula Empty 2) {M : Type w} [L.Structure M]
    (hord : M ⊨ strictLinearOrderSent ltF) {k : ℕ} (y : Fin (k + 1) → M) {w₀ w₁ : M}
    (hy : ∀ i : Fin (k + 1), ltOfFormula ltF M (y i) w₀)
    (hw : ltOfFormula ltF M w₀ w₁ ∨ w₀ = w₁) :
    shellLt ltF M (k + 1) y (fun _ ↦ w₀) ∧
      (shellLt ltF M (k + 1) (fun _ ↦ w₀) (fun _ ↦ w₁) ∨ w₀ = w₁) ∧
      shellLt ltF M (k + 1) y (fun _ ↦ w₁) :=
  have hy₀ : shellLt ltF M (k + 1) y (fun _ ↦ w₀) := (shellLt_iff).mpr (.inl ⟨0, hy⟩)
  have h01 := hw.elim (fun h ↦ Or.inl ((shellLt_iff).mpr (.inl ⟨0, fun _ ↦ h⟩))) Or.inr
  ⟨hy₀, h01, h01.elim (shellLt_trans hord hy₀) (· ▸ hy₀)⟩

end ShellOrdering

section ShelahSplitting
/-- First-order formula `∃^∞ x, χ(z⃗, x)` expressing `∀ w, ∃ x > w, χ(z⃗, x)`. -/
def unboundedExFormula (ltF : L.BoundedFormula Empty 2) {m : ℕ}
    (χ : L.BoundedFormula Empty (m + 1)) : L.BoundedFormula Empty m :=
  ∀' ∃' (ltApply ltF &(Fin.castSucc (Fin.last m)) &(Fin.last (m + 1)) ⊓
    rebind χ (Fin.snoc (Fin.castSucc ∘ Fin.castSucc) (Fin.last (m + 1))))

/-- Semantic characterization of `unboundedExFormula`. -/
@[simp, grind =]
theorem realize_unboundedExFormula (ltF : L.BoundedFormula Empty 2) {M : Type w} [L.Structure M]
    {m : ℕ} (χ : L.BoundedFormula Empty (m + 1)) (v : Empty → M) (z : Fin m → M) :
    (unboundedExFormula ltF χ).Realize v z ↔
      ∀ w : M, ∃ x : M, ltOfFormula ltF M w x ∧ χ.Realize Empty.elim (Fin.snoc z x) := by
  rw [empty_elim_eq v]; simp only [unboundedExFormula, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_ltApply, realize_bvar,
    ltOfFormula_iff, realize_rebind, Fin.comp_snoc, comp_assoc_rev, comp_snoc_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last]

section SplitHelpers
variable {ltF : L.BoundedFormula Empty 2} {M : Type w} [L.Structure M]

private def agreeF (ltF : L.BoundedFormula Empty 2) {k : ℕ}
    (φ : L.BoundedFormula Empty (k + 1)) : L.BoundedFormula Empty (k + 2) :=
  let m := k + 2
  let sLtR := rebind (shellLtFormula ltF k)
    (Fin.append (Fin.natAdd m) (Fin.castAdd k ∘ Fin.castSucc ∘ Fin.castSucc))
  allN k (sLtR ⟹ (rebind φ (Fin.snoc (Fin.natAdd m) (Fin.castAdd k (Fin.last (k + 1)))) ⇔
    rebind φ (Fin.snoc (Fin.natAdd m) (Fin.castAdd k (Fin.castSucc (Fin.last k))))))
private lemma realize_agreeF {k : ℕ} (φ : L.BoundedFormula Empty (k + 1))
    (r : Fin k → M) (x x' : M) :
    (agreeF ltF φ).Realize Empty.elim (Fin.snoc (Fin.snoc r x) x') ↔
      ∀ s : Fin k → M, shellLt ltF M k s r →
        (φ.Realize Empty.elim (Fin.snoc s x') ↔ φ.Realize Empty.elim (Fin.snoc s x)) := by
  simp only [agreeF, realize_allN, BoundedFormula.realize_imp, BoundedFormula.realize_iff,
    realize_rebind, comp_append, Fin.comp_snoc, comp_assoc_rev, comp_append_natAdd,
    comp_append_castAdd, comp_snoc_castSucc, Fin.append_left, Fin.snoc_castSucc, Fin.snoc_last,
    realize_shellLtFormula]
end SplitHelpers

/-- First-order formula `goodShellFormula ltF θ φ` (`Fin.snoc u x`): asserts `θ(x)` and that for
every `r ≺_shell u`, unboundedly many `x'` in `θ` agree with `x` on `s ⪯_shell r`, and if
`¬ φ(r, x)` then not unboundedly many `x'` in `θ` agreeing on `s ≺_shell r` satisfy `φ(r, x')`. -/
def goodShellFormula (ltF : L.BoundedFormula Empty 2) (θ : L.BoundedFormula Empty 1)
    {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) : L.BoundedFormula Empty (k + 1) :=
  let m := k + 1; let xIdx : Fin ((m + k) + 1) := Fin.castSucc (Fin.castAdd k (Fin.last k))
  let rLtU := rebind (shellLtFormula ltF k)
    (Fin.append (Fin.natAdd m) (Fin.castAdd k ∘ Fin.castSucc))
  let φRX := rebind φ (Fin.snoc (Fin.natAdd m) (Fin.castAdd k (Fin.last k)))
  let agr := rebind (agreeF ltF φ)
    (Fin.snoc (Fin.snoc (Fin.castSucc ∘ Fin.natAdd m) xIdx) (Fin.last (m + k)))
  let θAtX' := rebind θ ![Fin.last (m + k)]
  let φRX' := rebind φ (Fin.snoc (Fin.castSucc ∘ Fin.natAdd m) (Fin.last (m + k)))
  let φRX0 := rebind φ (Fin.snoc (Fin.castSucc ∘ Fin.natAdd m) xIdx)
  rebind θ ![Fin.last k] ⊓ allN k (rLtU ⟹
    (unboundedExFormula ltF (θAtX' ⊓ agr ⊓ (φRX' ⇔ φRX0)) ⊓
      (∼φRX ⟹ ∼(unboundedExFormula ltF (θAtX' ⊓ agr ⊓ φRX')))))

section SplitProofs
variable {ltF : L.BoundedFormula Empty 2} {M : Type w} [L.Structure M]

private lemma realize_goodShellFormula (θ : L.BoundedFormula Empty 1) {k : ℕ}
    (φ : L.BoundedFormula Empty (k + 1)) (u : Fin k → M) (x : M) :
    (goodShellFormula ltF θ φ).Realize Empty.elim (Fin.snoc u x) ↔
      θ.Realize Empty.elim ![x] ∧ ∀ r : Fin k → M, shellLt ltF M k r u →
        (∀ w : M, ∃ x' : M, ltOfFormula ltF M w x' ∧ θ.Realize Empty.elim ![x'] ∧
          (∀ s : Fin k → M, shellLt ltF M k s r →
            (φ.Realize Empty.elim (Fin.snoc s x') ↔ φ.Realize Empty.elim (Fin.snoc s x))) ∧
          (φ.Realize Empty.elim (Fin.snoc r x') ↔ φ.Realize Empty.elim (Fin.snoc r x))) ∧
        (¬ φ.Realize Empty.elim (Fin.snoc r x) →
          ¬ ∀ w : M, ∃ x' : M, ltOfFormula ltF M w x' ∧ θ.Realize Empty.elim ![x'] ∧
            (∀ s : Fin k → M, shellLt ltF M k s r →
              (φ.Realize Empty.elim (Fin.snoc s x') ↔ φ.Realize Empty.elim (Fin.snoc s x))) ∧
            φ.Realize Empty.elim (Fin.snoc r x')) := by
  simp only [goodShellFormula, BoundedFormula.realize_inf, realize_allN,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_unboundedExFormula,
    BoundedFormula.realize_iff, realize_rebind, comp_singleton, comp_append, Fin.comp_snoc,
    comp_assoc_rev, comp_append_natAdd, comp_append_castAdd, comp_snoc_castSucc, Fin.append_left,
    Fin.snoc_castSucc, Fin.snoc_last, realize_shellLtFormula, realize_agreeF, and_assoc]
private lemma goodShell_agree (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {l : ℕ} (ψ : L.BoundedFormula Empty (l + 1)), M ⊨ a1LeastSent ltF ψ)
    (θ : L.BoundedFormula Empty 1) {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) {u : Fin k → M}
    {x₁ x₂ : M} (h1 : (goodShellFormula ltF θ φ).Realize Empty.elim (Fin.snoc u x₁))
    (h2 : (goodShellFormula ltF θ φ).Realize Empty.elim (Fin.snoc u x₂))
    {r : Fin k → M} (hru : shellLt ltF M k r u) :
    φ.Realize Empty.elim (Fin.snoc r x₁) ↔ φ.Realize Empty.elim (Fin.snoc r x₂) := by
  by_contra hdiff; let m := k + 2; let z : Fin m → M := Fin.snoc (Fin.snoc u x₁) x₂
  let diffF : L.BoundedFormula Empty (m + k) := rebind (shellLtFormula ltF k)
      (Fin.append (Fin.natAdd m) (Fin.castAdd k ∘ Fin.castSucc ∘ Fin.castSucc)) ⊓
    ∼(rebind φ (Fin.snoc (Fin.natAdd m) (Fin.castAdd k (Fin.castSucc (Fin.last k)))) ⇔
      rebind φ (Fin.snoc (Fin.natAdd m) (Fin.castAdd k (Fin.last (k + 1)))))
  have hdiffF r' : diffF.Realize Empty.elim (Fin.append z r') ↔ shellLt ltF M k r' u ∧
      ¬ (φ.Realize Empty.elim (Fin.snoc r' x₁) ↔ φ.Realize Empty.elim (Fin.snoc r' x₂)) := by
    simp only [diffF, z, BoundedFormula.realize_inf, BoundedFormula.realize_not,
      BoundedFormula.realize_iff, realize_rebind, comp_append, Fin.comp_snoc, comp_assoc_rev,
      comp_append_natAdd, comp_append_castAdd, comp_snoc_castSucc, Fin.append_left,
      Fin.snoc_castSucc, Fin.snoc_last, realize_shellLtFormula]
  obtain ⟨r₀, hr₀, hr₀_m⟩ := shellLt_least ltF hord ha1 diffF z ⟨r, (hdiffF r).mpr ⟨hru, hdiff⟩⟩
  obtain ⟨hr₀u, hd⟩ := (hdiffF r₀).mp hr₀
  have hbelow s (hs : shellLt ltF M k s r₀) : φ.Realize Empty.elim (Fin.snoc s x₁) ↔
      φ.Realize Empty.elim (Fin.snoc s x₂) :=
    by_contra fun h ↦ hr₀_m s hs ((hdiffF s).mpr ⟨shellLt_trans hord hs hr₀u, h⟩)
  obtain ⟨ha1r, hb1r⟩ := ((realize_goodShellFormula θ φ u x₁).mp h1).2 r₀ hr₀u
  obtain ⟨ha2r, hb2r⟩ := ((realize_goodShellFormula θ φ u x₂).mp h2).2 r₀ hr₀u
  by_cases hφr1 : φ.Realize Empty.elim (Fin.snoc r₀ x₁)
  · exact hb2r (fun h ↦ hd (iff_of_true hφr1 h)) fun w ↦ let ⟨x', hw, hθ, hs, hr⟩ := ha1r w
      ⟨x', hw, hθ, fun s hs' ↦ (hs s hs').trans (hbelow s hs'), hr.mpr hφr1⟩
  · exact hb1r hφr1 fun w ↦ let ⟨x', hw, hθ, hs, hr⟩ := ha2r w
      ⟨x', hw, hθ, fun s hs' ↦ (hs s hs').trans (hbelow s hs').symm,
        hr.mpr (by_contra fun hn ↦ hd (iff_of_false hφr1 hn))⟩
private lemma goodShell_congr (hord : M ⊨ strictLinearOrderSent ltF)
    (θ : L.BoundedFormula Empty 1) {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) {u : Fin k → M}
    {x₁ x₂ : M} (hθ₁ : θ.Realize Empty.elim ![x₁]) (hθ₂ : θ.Realize Empty.elim ![x₂])
    (hagree : ∀ r, shellLt ltF M k r u →
      (φ.Realize Empty.elim (Fin.snoc r x₁) ↔ φ.Realize Empty.elim (Fin.snoc r x₂))) :
    (goodShellFormula ltF θ φ).Realize Empty.elim (Fin.snoc u x₁) ↔
      (goodShellFormula ltF θ φ).Realize Empty.elim (Fin.snoc u x₂) := by
  have h y₁ y₂ (hy₂ : θ.Realize Empty.elim ![y₂]) (hagr : ∀ r, shellLt ltF M k r u →
      (φ.Realize Empty.elim (Fin.snoc r y₁) ↔ φ.Realize Empty.elim (Fin.snoc r y₂)))
      (hy₁ : (goodShellFormula ltF θ φ).Realize Empty.elim (Fin.snoc u y₁)) :
      (goodShellFormula ltF θ φ).Realize Empty.elim (Fin.snoc u y₂) := by
    rw [realize_goodShellFormula] at hy₁ ⊢
    exact ⟨hy₂, fun r hru ↦ let ⟨ha, hb⟩ := hy₁.2 r hru
      ⟨fun w ↦ let ⟨x', hw, hθ, hs, hr⟩ := ha w; ⟨x', hw, hθ,
        fun s h' ↦ (hs s h').trans (hagr s (shellLt_trans hord h' hru)), hr.trans (hagr r hru)⟩,
       fun hnr2 h_ex ↦ hb (fun h' ↦ hnr2 ((hagr r hru).mp h')) fun w ↦
        let ⟨x', hw, hθ, hs, hx'⟩ := h_ex w
        ⟨x', hw, hθ, fun s h' ↦ (hs s h').trans (hagr s (shellLt_trans hord h' hru)).symm, hx'⟩⟩⟩
  exact ⟨h x₁ x₂ hθ₂ hagree, h x₂ x₁ hθ₁ fun r hru ↦ (hagree r hru).symm⟩
private lemma goodShell_mono (hord : M ⊨ strictLinearOrderSent ltF)
    (θ : L.BoundedFormula Empty 1) {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) {v u : Fin k → M}
    (hvu : shellLt ltF M k v u ∨ v = u) {x : M}
    (hu : (goodShellFormula ltF θ φ).Realize Empty.elim (Fin.snoc u x)) :
    (goodShellFormula ltF θ φ).Realize Empty.elim (Fin.snoc v x) :=
  hvu.elim (fun hlt ↦ let h := (realize_goodShellFormula θ φ u x).mp hu
    (realize_goodShellFormula θ φ v x).mpr ⟨h.1, fun r hrv ↦ h.2 r (shellLt_trans hord hrv hlt)⟩)
    (· ▸ hu)
private lemma goodShell_unbounded (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {l : ℕ} (ψ : L.BoundedFormula Empty (l + 1)), M ⊨ a1LeastSent ltF ψ)
    (ha2 : M ⊨ a2PredSent ltF) (ha3 : M ⊨ a3NoMaxSent ltF) (θ : L.BoundedFormula Empty 1)
    (hθ : ∀ w, ∃ x, ltOfFormula ltF M w x ∧ θ.Realize Empty.elim ![x])
    {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) (u : Fin k → M) :
    ∀ w, ∃ x, ltOfFormula ltF M w x ∧
      (goodShellFormula ltF θ φ).Realize Empty.elim (Fin.snoc u x) := by
  by_contra hbad
  let badF : L.BoundedFormula Empty (0 + k) :=
    rebind (∼(unboundedExFormula ltF (goodShellFormula ltF θ φ))) (Fin.natAdd 0)
  have hbadF v : badF.Realize Empty.elim (Fin.append Fin.elim0 v) ↔ ¬ ∀ w, ∃ x,
      ltOfFormula ltF M w x ∧ (goodShellFormula ltF θ φ).Realize Empty.elim (Fin.snoc v x) := by
    simp only [badF, realize_rebind, BoundedFormula.realize_not, realize_unboundedExFormula,
      comp_append_natAdd]
  obtain ⟨u₀, hu₀_b, hu₀_m⟩ := shellLt_least ltF hord ha1 badF Fin.elim0 ⟨u, (hbadF u).mpr hbad⟩
  rw [hbadF] at hu₀_b
  by_cases hpred : ∃ r, shellLt ltF M k r u₀
  · obtain ⟨u₁, hu₁_lt, hu₁_pred⟩ := shellLt_immediate_pred ltF hord ha1 ha2 u₀ hpred
    have hu₁_u : ∀ w, ∃ x, ltOfFormula ltF M w x ∧
        (goodShellFormula ltF θ φ).Realize Empty.elim (Fin.snoc u₁ x) :=
      by_contra fun hnb ↦ hu₀_m u₁ hu₁_lt ((hbadF u₁).mpr hnb)
    have hstep x hgx (hex : ∀ w', ∃ x', ltOfFormula ltF M w' x' ∧
          (goodShellFormula ltF θ φ).Realize Empty.elim (Fin.snoc u₁ x') ∧
          (φ.Realize Empty.elim (Fin.snoc u₁ x') ↔ φ.Realize Empty.elim (Fin.snoc u₁ x))) hno :
        (goodShellFormula ltF θ φ).Realize Empty.elim (Fin.snoc u₀ x) :=
      (realize_goodShellFormula θ φ u₀ x).mpr ⟨((realize_goodShellFormula θ φ u₁ x).mp hgx).1,
        fun r hru₀ ↦ ((hu₁_pred r).mp hru₀).elim
          (((realize_goodShellFormula θ φ u₁ x).mp hgx).2 r)
          fun hr ↦ hr ▸ ⟨fun w' ↦ let ⟨x', hwx', hgx', heq⟩ := hex w'
            ⟨x', hwx', ((realize_goodShellFormula θ φ u₁ x').mp hgx').1,
              fun s hsr ↦ goodShell_agree hord ha1 θ φ hgx' hgx hsr, heq⟩, hno⟩⟩
    by_cases hpos : ∀ w, ∃ x, ltOfFormula ltF M w x ∧ (goodShellFormula ltF θ φ).Realize
        Empty.elim (Fin.snoc u₁ x) ∧ φ.Realize Empty.elim (Fin.snoc u₁ x)
    · exact hu₀_b fun w ↦ let ⟨x, hw, hg, hφ⟩ := hpos w; ⟨x, hw, hstep x hg (fun w' ↦
        let ⟨x', hw', hg', hφ'⟩ := hpos w'; ⟨x', hw', hg', iff_of_true hφ' hφ⟩) (absurd hφ)⟩
    · push Not at hpos; obtain ⟨wStar, hwStar⟩ := hpos
      have hpick v : ∃ x, ltOfFormula ltF M v x ∧ ltOfFormula ltF M wStar x ∧
          (goodShellFormula ltF θ φ).Realize Empty.elim (Fin.snoc u₁ x) :=
        let ⟨w₁, hvw₁, hSw₁⟩ := sto_exists_gt_pair hord ha3 v wStar
        let ⟨x, hw₁x, hgx⟩ := hu₁_u w₁
        ⟨x, sto_trans hord hvw₁ hw₁x, sto_trans hord hSw₁ hw₁x, hgx⟩
      refine hu₀_b fun w ↦ let ⟨x, hwx, hSx, hgx⟩ := hpick w
        ⟨x, hwx, hstep x hgx (fun w' ↦ let ⟨x', hw'x', hSx', hgx'⟩ := hpick w'
            ⟨x', hw'x', hgx', iff_of_false (hwStar x' hSx' hgx') (hwStar x hSx hgx)⟩)
          fun _ h_ex ↦ let ⟨x', hx', hθx', hs_agr, hφx'⟩ := h_ex wStar
            hwStar x' hx' ((goodShell_congr hord θ φ hθx'
              ((realize_goodShellFormula θ φ u₁ x).mp hgx).1 hs_agr).mpr hgx) hφx'⟩
  · exact hu₀_b fun w ↦ let ⟨x, hwx, hθx⟩ := hθ w; ⟨x, hwx,
      (realize_goodShellFormula θ φ u₀ x).mpr ⟨hθx, fun r hru₀ ↦ False.elim (hpred ⟨r, hru₀⟩)⟩⟩
private def lgF (ltF : L.BoundedFormula Empty 2) (θ : L.BoundedFormula Empty 1)
    {k : ℕ} (φ : L.BoundedFormula Empty ((k + 1) + 1)) : L.BoundedFormula Empty 2 :=
  let gAt {n : ℕ} (idx : Fin (n + 1)) :=
    rebind (goodShellFormula ltF θ φ) (Fin.snoc (Function.const (Fin (k + 1)) 0) idx)
  ltApply ltF &0 &1 ⊓ gAt (1 : Fin 2) ⊓
    ∀' (ltApply ltF &2 &1 ⟹ ∼(ltApply ltF &0 &2 ⊓ gAt (2 : Fin 3)))
private lemma realize_lgF (θ : L.BoundedFormula Empty 1) {k : ℕ}
    (φ : L.BoundedFormula Empty ((k + 1) + 1)) (w x : M) :
    (lgF ltF θ φ).Realize Empty.elim ![w, x] ↔ ltOfFormula ltF M w x ∧
      (goodShellFormula ltF θ φ).Realize Empty.elim (Fin.snoc (fun _ ↦ w) x) ∧
      ∀ x', ltOfFormula ltF M x' x → ¬ (ltOfFormula ltF M w x' ∧
        (goodShellFormula ltF θ φ).Realize Empty.elim (Fin.snoc (fun _ ↦ w) x')) := by
  simp only [lgF, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_ltApply, realize_bvar,
    ltOfFormula_iff, realize_rebind, Fin.comp_snoc, comp_const, and_assoc]
  have h3 (x' : M) : Fin.snoc ![w, x] x' = ![w, x, x'] := by ext i; fin_cases i <;> rfl
  simp only [show (![w, x] 0 : M) = w from rfl, show (![w, x] 1 : M) = x from rfl, h3]; rfl
private def stabPosF (ltF : L.BoundedFormula Empty 2) (θ : L.BoundedFormula Empty 1)
    {k : ℕ} (φ : L.BoundedFormula Empty ((k + 1) + 1)) : L.BoundedFormula Empty 1 :=
  θ ⊓ ∃' (rebind (lgF ltF θ φ) ![1, 0])
private lemma realize_stabPosF (θ : L.BoundedFormula Empty 1) {k : ℕ}
    (φ : L.BoundedFormula Empty ((k + 1) + 1)) (x : M) :
    (stabPosF ltF θ φ).Realize Empty.elim ![x] ↔
      θ.Realize Empty.elim ![x] ∧ ∃ w, (lgF ltF θ φ).Realize Empty.elim ![w, x] := by
  simp only [stabPosF, BoundedFormula.realize_inf, BoundedFormula.realize_ex]
  exact and_congr Iff.rfl (exists_congr fun w ↦ realize_rebind_eq (lgF ltF θ φ) _
    Empty.elim fun i ↦ by fin_cases i <;> rfl)
end SplitProofs

/-- Parameter-free Shelah stabilization formula `stabilizeFormula ltF θ φ`: restricts `θ(x)` to a
cofinal definable subset on which `φ(y⃗, x)` eventually stabilizes for every parameter tuple `y⃗`.
When `k = 0`, `φ : L.BoundedFormula Empty 1` is lifted with one dummy parameter. -/
def stabilizeFormula (ltF : L.BoundedFormula Empty 2) (θ : L.BoundedFormula Empty 1) :
    ∀ {k : ℕ}, L.BoundedFormula Empty (k + 1) → L.BoundedFormula Empty 1
  | 0, φ => stabPosF ltF θ (rebind φ ![Fin.last 1])
  | _ + 1, φ => stabPosF ltF θ φ

/-- Any element satisfying `stabilizeFormula ltF θ φ` satisfies `θ`. -/
theorem stabilize_imp (ltF : L.BoundedFormula Empty 2) {M : Type w} [L.Structure M]
    (θ : L.BoundedFormula Empty 1) {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) {x : M} :
    (stabilizeFormula ltF θ φ).Realize Empty.elim ![x] → θ.Realize Empty.elim ![x] := by
  cases k <;> exact fun h ↦ ((realize_stabPosF θ _ x).mp h).1

private lemma stabPos_unb {ltF : L.BoundedFormula Empty 2} {M : Type w}
    [L.Structure M] (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {l : ℕ} (ψ : L.BoundedFormula Empty (l + 1)), M ⊨ a1LeastSent ltF ψ)
    (ha2 : M ⊨ a2PredSent ltF) (ha3 : M ⊨ a3NoMaxSent ltF) (θ : L.BoundedFormula Empty 1)
    (hθ : ∀ w : M, ∃ x : M, ltOfFormula ltF M w x ∧ θ.Realize Empty.elim ![x])
    {k : ℕ} (φ : L.BoundedFormula Empty ((k + 1) + 1)) (w : M) :
    ∃ x : M, ltOfFormula ltF M w x ∧ (lgF ltF θ φ).Realize Empty.elim ![w, x] := by
  let candF : L.BoundedFormula Empty (1 + 1) := ltApply ltF &0 &1 ⊓
    rebind (goodShellFormula ltF θ φ) (Fin.snoc (Function.const (Fin (k + 1)) 0) 1)
  have hcand w' x : candF.Realize Empty.elim (Fin.snoc ![w'] x) ↔ ltOfFormula ltF M w' x ∧
      (goodShellFormula ltF θ φ).Realize Empty.elim (Fin.snoc (fun _ ↦ w') x) := by
    rw [snoc2_eq]; simp only [candF, BoundedFormula.realize_inf, realize_ltApply, realize_bvar,
      ltOfFormula_iff, realize_rebind, Fin.comp_snoc, comp_const]; rfl
  obtain ⟨x₁, hwx₁, hgx₁⟩ := goodShell_unbounded hord ha1 ha2 ha3 θ hθ φ (fun _ ↦ w) w
  obtain ⟨x₀, hx₀, hx₀_m⟩ :=
    (realize_a1LeastSent ltF candF).mp (ha1 candF) ![w] ⟨x₁, (hcand w x₁).mpr ⟨hwx₁, hgx₁⟩⟩
  exact ⟨x₀, ((hcand w x₀).mp hx₀).1, (realize_lgF θ φ w x₀).mpr ⟨((hcand w x₀).mp hx₀).1,
    ((hcand w x₀).mp hx₀).2, fun x' hx'x₀ hbad ↦ hx₀_m x' hx'x₀ ((hcand w x').mpr hbad)⟩⟩

/-- Whenever `θ` is unbounded in `M`, `stabilizeFormula ltF θ φ` is also unbounded in `M`. -/
theorem stabilize_unbounded (ltF : L.BoundedFormula Empty 2) {M : Type w} [L.Structure M]
    (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {l : ℕ} (ψ : L.BoundedFormula Empty (l + 1)), M ⊨ a1LeastSent ltF ψ)
    (ha2 : M ⊨ a2PredSent ltF) (ha3 : M ⊨ a3NoMaxSent ltF)
    (θ : L.BoundedFormula Empty 1)
    (hθ : ∀ w : M, ∃ x : M, ltOfFormula ltF M w x ∧ θ.Realize Empty.elim ![x])
    {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) :
    ∀ w : M, ∃ x : M, ltOfFormula ltF M w x ∧
      (stabilizeFormula ltF θ φ).Realize Empty.elim ![x] := by
  have hpos {m : ℕ} (ψ : L.BoundedFormula Empty ((m + 1) + 1)) (w : M) : ∃ x : M,
      ltOfFormula ltF M w x ∧ (stabPosF ltF θ ψ).Realize Empty.elim ![x] :=
    let ⟨x, hwx, hx_lg⟩ := stabPos_unb hord ha1 ha2 ha3 θ hθ ψ w
    ⟨x, hwx, (realize_stabPosF θ ψ x).mpr
      ⟨((realize_goodShellFormula θ ψ _ x).mp ((realize_lgF θ ψ w x).mp hx_lg).2.1).1, w, hx_lg⟩⟩
  cases k with | zero => exact hpos (rebind φ ![Fin.last 1]) | succ _ => exact hpos φ

private lemma stabPos_const {ltF : L.BoundedFormula Empty 2} {M : Type w}
    [L.Structure M] (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {l : ℕ} (ψ : L.BoundedFormula Empty (l + 1)), M ⊨ a1LeastSent ltF ψ)
    (ha2 : M ⊨ a2PredSent ltF) (ha3 : M ⊨ a3NoMaxSent ltF) (θ : L.BoundedFormula Empty 1)
    (hθ : ∀ w : M, ∃ x : M, ltOfFormula ltF M w x ∧ θ.Realize Empty.elim ![x])
    {k : ℕ} (φ : L.BoundedFormula Empty ((k + 1) + 1)) (y : Fin (k + 1) → M) :
    ∃ b : M, ∀ x₁ x₂ : M, ltOfFormula ltF M b x₁ → ltOfFormula ltF M b x₂ →
      (stabPosF ltF θ φ).Realize Empty.elim ![x₁] → (stabPosF ltF θ φ).Realize Empty.elim ![x₂] →
      (φ.Realize Empty.elim (Fin.snoc y x₁) ↔ φ.Realize Empty.elim (Fin.snoc y x₂)) := by
  obtain ⟨w₀, hw₀⟩ := (realize_a3NoMaxSent ltF).mp ha3 (tupleMax hord y)
  have hyw₀ i := sto_lt_of_le_of_lt hord (le_tupleMax hord y i) hw₀
  obtain ⟨b, hb⟩ := shelah_bounded_collection ltF hord ha1 ha2 ha3 (lgF ltF θ φ) Fin.elim0 w₀
    fun w _ ↦ let ⟨x, _, hx⟩ := stabPos_unb hord ha1 ha2 ha3 θ hθ φ w
      ⟨x, by rw [snoc_fin_empty, snoc2_eq]; exact hx⟩
  obtain ⟨x₀, _, hx₀_lg⟩ := stabPos_unb hord ha1 ha2 ha3 θ hθ φ w₀
  have hconst x (hbx : ltOfFormula ltF M b x)
      (hxs : (stabPosF ltF θ φ).Realize Empty.elim ![x]) :
      φ.Realize Empty.elim (Fin.snoc y x) ↔ φ.Realize Empty.elim (Fin.snoc y x₀) := by
    obtain ⟨_, w₁, hx_lg⟩ := (realize_stabPosF θ φ x).mp hxs
    have hw₀le : leOfFormula ltF M w₀ w₁ := (sto_not_lt_iff_le hord).mp fun hw₁w₀ ↦ by
      obtain ⟨x', hx'b, hx'_lg⟩ := hb w₁ hw₁w₀
      rw [snoc_fin_empty, snoc2_eq] at hx'_lg; rw [realize_lgF] at hx_lg hx'_lg
      exact (sto_tri hord x' x).elim (fun h ↦ hx_lg.2.2 x' h ⟨hx'_lg.1, hx'_lg.2.1⟩)
        (·.elim (fun e ↦ sto_asymm hord hbx (e ▸ hx'b))
          fun h ↦ hx'_lg.2.2 x h ⟨hx_lg.1, hx_lg.2.1⟩)
    have hseg := shellLt_initial_segment ltF hord y hyw₀ hw₀le
    exact goodShell_agree hord ha1 θ φ (goodShell_mono hord θ φ (hseg.2.1.elim .inl fun h ↦
      .inr (congrArg (fun t _ ↦ t) h)) ((realize_lgF θ φ w₁ x).mp hx_lg).2.1)
      ((realize_lgF θ φ w₀ x₀).mp hx₀_lg).2.1 hseg.1
  exact ⟨b, fun x₁ x₂ hb₁ hb₂ hs₁ hs₂ ↦ (hconst x₁ hb₁ hs₁).trans (hconst x₂ hb₂ hs₂).symm⟩

/-- **Eventual constancy**: for any `y : Fin k → M`, all sufficiently large elements satisfying
`stabilizeFormula ltF θ φ` agree on `φ(y⃗, x)`. -/
theorem stabilize_eventually_const (ltF : L.BoundedFormula Empty 2) {M : Type w} [L.Structure M]
    [Nonempty M] (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {l : ℕ} (ψ : L.BoundedFormula Empty (l + 1)), M ⊨ a1LeastSent ltF ψ)
    (ha2 : M ⊨ a2PredSent ltF) (ha3 : M ⊨ a3NoMaxSent ltF) (θ : L.BoundedFormula Empty 1)
    (hθ : ∀ w : M, ∃ x : M, ltOfFormula ltF M w x ∧ θ.Realize Empty.elim ![x])
    {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) (y : Fin k → M) :
    ∃ b : M, ∀ x₁ x₂ : M, ltOfFormula ltF M b x₁ → ltOfFormula ltF M b x₂ →
      (stabilizeFormula ltF θ φ).Realize Empty.elim ![x₁] →
      (stabilizeFormula ltF θ φ).Realize Empty.elim ![x₂] →
      (φ.Realize Empty.elim (Fin.snoc y x₁) ↔ φ.Realize Empty.elim (Fin.snoc y x₂)) := by
  cases k with
  | zero =>
    obtain ⟨b, hb⟩ := stabPos_const hord ha1 ha2 ha3 θ hθ (rebind φ ![Fin.last 1])
      ![Classical.arbitrary M]
    have hre x : (rebind φ ![Fin.last 1]).Realize Empty.elim
        (Fin.snoc ![Classical.arbitrary M] x) ↔ φ.Realize Empty.elim (Fin.snoc y x) := by
      rw [realize_rebind, comp_singleton, Fin.snoc_last, snoc_fin_empty]
    exact ⟨b, fun x₁ x₂ hb₁ hb₂ hs₁ hs₂ ↦
      (hre x₁).symm.trans ((hb x₁ x₂ hb₁ hb₂ hs₁ hs₂).trans (hre x₂))⟩
  | succ _ => exact stabPos_const hord ha1 ha2 ha3 θ hθ φ y

end ShelahSplitting

section ShelahTypeAndTheorem
private lemma countable_sigma_boundedFormula_succ [Countable L.Symbols] :
    Countable (Σ k : ℕ, L.BoundedFormula Empty (k + 1)) :=
  Function.Injective.countable (f := fun p : Σ k, L.BoundedFormula Empty (k + 1) ↦
    (⟨p.1 + 1, p.2⟩ : Σ n, L.BoundedFormula Empty n)) fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    by injection h with hn hφ; cases Nat.succ.inj hn; cases hφ; rfl
@[instance_reducible]
private noncomputable def sheEnc [Countable L.Symbols] :
    Encodable (Σ k : ℕ, L.BoundedFormula Empty (k + 1)) :=
  @Encodable.ofCountable _ countable_sigma_boundedFormula_succ

/-- Recursive sequence of `1`-ary formulas generating Shelah's `0`-type `p`. -/
noncomputable def shelahChain [Countable L.Symbols] (ltF : L.BoundedFormula Empty 2) :
    ℕ → L.BoundedFormula Empty 1
  | 0 => ⊤
  | n + 1 => match (@sheEnc L _).decode n with
    | some ⟨_, φ⟩ => stabilizeFormula ltF (shelahChain ltF n) φ
    | none => shelahChain ltF n

/-- Stabilizing finite-conjunction formula `p_φ` (`shelahChain ltF (encode φ + 1)`). -/
noncomputable def shelahFiniteConj [Countable L.Symbols] (ltF : L.BoundedFormula Empty 2)
    {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) : L.BoundedFormula Empty 1 :=
  shelahChain ltF ((@sheEnc L _).encode ⟨k, φ⟩ + 1)

/-- Shelah's complete `0`-type `p` over `∅` relative to `ltF`. -/
noncomputable def shelahType [Countable L.Symbols] (ltF : L.BoundedFormula Empty 2) :
    Set (L.BoundedFormula Empty 1) := Set.range (shelahChain ltF)

/-- Shelah's defining schema formula `ψ^p_φ(y⃗) := ∀ x₁, ∃ x > x₁, p_φ(x) ∧ φ(y⃗, x)`. -/
noncomputable def psiSchema [Countable L.Symbols] (ltF : L.BoundedFormula Empty 2)
    {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) : L.BoundedFormula Empty k :=
  unboundedExFormula ltF (rebind (shelahFiniteConj ltF φ) ![Fin.last k] ⊓ φ)

/-- Every `shelahFiniteConj ltF φ` belongs to `shelahType ltF`. -/
theorem shelahFiniteConj_mem_shelahType [Countable L.Symbols] (ltF : L.BoundedFormula Empty 2)
    {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) :
    shelahFiniteConj ltF φ ∈ shelahType ltF := ⟨_, rfl⟩

/-- Semantic characterization of `psiSchema ltF φ`. -/
@[simp, grind =]
theorem realize_psiSchema [Countable L.Symbols] (ltF : L.BoundedFormula Empty 2)
    {M : Type w} [L.Structure M] {k : ℕ} (φ : L.BoundedFormula Empty (k + 1))
    (v : Empty → M) (y : Fin k → M) :
    (psiSchema ltF φ).Realize v y ↔ ∀ x₁ : M, ∃ x : M, ltOfFormula ltF M x₁ x ∧
      (shelahFiniteConj ltF φ).Realize Empty.elim ![x] ∧ φ.Realize Empty.elim (Fin.snoc y x) := by
  simp only [psiSchema, realize_unboundedExFormula, BoundedFormula.realize_inf, realize_rebind,
    comp_singleton, Fin.snoc_last]

/-- Monotonicity along `shelahChain`: larger chain indices imply smaller ones. -/
theorem shelahChain_mono [Countable L.Symbols] (ltF : L.BoundedFormula Empty 2) {M : Type w}
    [L.Structure M] {m n : ℕ} (hmn : m ≤ n) {x : M}
    (hx : (shelahChain ltF n).Realize Empty.elim ![x]) :
    (shelahChain ltF m).Realize Empty.elim ![x] := by
  induction n with
  | zero => exact Nat.le_zero.mp hmn ▸ hx
  | succ n ih =>
    refine (Nat.le_succ_iff.mp hmn).elim (fun h ↦ ih h ?_) (· ▸ hx)
    revert hx; dsimp only [shelahChain]; cases (@sheEnc L _).decode n with
    | none => exact id | some p => exact stabilize_imp ltF (shelahChain ltF n) p.2

/-- Every formula `shelahChain ltF n` is unbounded in any model of `strictLinearOrderSent` and
`A1`–`A3`. -/
theorem shelahChain_unbounded [Countable L.Symbols] (ltF : L.BoundedFormula Empty 2) {M : Type w}
    [L.Structure M] (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {l : ℕ} (ψ : L.BoundedFormula Empty (l + 1)), M ⊨ a1LeastSent ltF ψ)
    (ha2 : M ⊨ a2PredSent ltF) (ha3 : M ⊨ a3NoMaxSent ltF) (n : ℕ) :
    ∀ w : M, ∃ x : M, ltOfFormula ltF M w x ∧ (shelahChain ltF n).Realize Empty.elim ![x] := by
  induction n with
  | zero => exact fun w ↦ let ⟨x, hwx⟩ := (realize_a3NoMaxSent ltF).mp ha3 w
      ⟨x, hwx, BoundedFormula.realize_top.mpr trivial⟩
  | succ n ih => dsimp only [shelahChain]; cases (@sheEnc L _).decode n with
    | none => exact ih | some p => exact stabilize_unbounded ltF hord ha1 ha2 ha3 _ ih p.2

/-- Eventual constancy of `shelahFiniteConj ltF φ` on `φ(y⃗, ·)`. -/
theorem shelahFiniteConj_eventually_const [Countable L.Symbols]
    (ltF : L.BoundedFormula Empty 2) {M : Type w} [L.Structure M] [Nonempty M]
    (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {l : ℕ} (ψ : L.BoundedFormula Empty (l + 1)), M ⊨ a1LeastSent ltF ψ)
    (ha2 : M ⊨ a2PredSent ltF) (ha3 : M ⊨ a3NoMaxSent ltF)
    {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) (y : Fin k → M) :
    ∃ b : M, ∀ x₁ x₂ : M, ltOfFormula ltF M b x₁ → ltOfFormula ltF M b x₂ →
      (shelahFiniteConj ltF φ).Realize Empty.elim ![x₁] →
      (shelahFiniteConj ltF φ).Realize Empty.elim ![x₂] →
      (φ.Realize Empty.elim (Fin.snoc y x₁) ↔ φ.Realize Empty.elim (Fin.snoc y x₂)) := by
  simp only [shelahFiniteConj, shelahChain, Encodable.encodek]
  exact stabilize_eventually_const ltF hord ha1 ha2 ha3 _
    (shelahChain_unbounded ltF hord ha1 ha2 ha3 _) φ y

private def bndEvF (ltF : L.BoundedFormula Empty 2) (p : L.BoundedFormula Empty 1) {k : ℕ}
    (φ : L.BoundedFormula Empty (k + 1)) : L.BoundedFormula Empty (k + 1) :=
  ∀' (ltApply ltF &(Fin.castSucc (Fin.last k)) &(Fin.last (k + 1)) ⟹
    (rebind p ![Fin.last (k + 1)] ⟹
      rebind φ (Fin.snoc (Fin.castSucc ∘ Fin.castSucc) (Fin.last (k + 1)))))
private lemma realize_bndEvF (ltF : L.BoundedFormula Empty 2) {M : Type w} [L.Structure M]
    (p : L.BoundedFormula Empty 1) {k : ℕ} (φ : L.BoundedFormula Empty (k + 1))
    (y : Fin k → M) (b : M) :
    (bndEvF ltF p φ).Realize Empty.elim (Fin.snoc y b) ↔
      ∀ x : M, ltOfFormula ltF M b x → p.Realize Empty.elim ![x] →
        φ.Realize Empty.elim (Fin.snoc y x) := by
  simp only [bndEvF, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_ltApply,
    realize_bvar, ltOfFormula_iff, realize_rebind, comp_singleton, Fin.comp_snoc, comp_assoc_rev,
    comp_snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
private lemma psiSchema_iff_ev [Countable L.Symbols] (ltF : L.BoundedFormula Empty 2)
    {M : Type w} [L.Structure M] [Nonempty M] (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {l : ℕ} (ψ : L.BoundedFormula Empty (l + 1)), M ⊨ a1LeastSent ltF ψ)
    (ha2 : M ⊨ a2PredSent ltF) (ha3 : M ⊨ a3NoMaxSent ltF)
    {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) (y : Fin k → M) :
    (psiSchema ltF φ).Realize Empty.elim y ↔
      ∃ b : M, (bndEvF ltF (shelahFiniteConj ltF φ) φ).Realize Empty.elim (Fin.snoc y b) :=
  ⟨fun hpsi ↦ let ⟨b, hb⟩ := shelahFiniteConj_eventually_const ltF hord ha1 ha2 ha3 φ y
    let ⟨x₀, hbx₀, hp₀, hφ₀⟩ := (realize_psiSchema ltF φ Empty.elim y).mp hpsi b
    ⟨b, (realize_bndEvF ltF _ φ y b).mpr fun x hbx hpx ↦ (hb x x₀ hbx hbx₀ hpx hp₀).mpr hφ₀⟩,
   fun ⟨b, hb⟩ ↦ (realize_psiSchema ltF φ Empty.elim y).mpr fun x₁ ↦
    let ⟨w, hx₁w, hbw⟩ := sto_exists_gt_pair hord ha3 x₁ b
    let ⟨x, hwx, hpx⟩ := shelahChain_unbounded ltF hord ha1 ha2 ha3 _ w
    ⟨x, sto_trans hord hx₁w hwx, hpx,
      (realize_bndEvF ltF _ φ y b).mp hb x (sto_trans hord hbw hwx) hpx⟩⟩
private lemma not_psiSchema_iff_ev [Countable L.Symbols] (ltF : L.BoundedFormula Empty 2)
    {M : Type w} [L.Structure M] [Nonempty M] (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {l : ℕ} (ψ : L.BoundedFormula Empty (l + 1)), M ⊨ a1LeastSent ltF ψ)
    (ha2 : M ⊨ a2PredSent ltF) (ha3 : M ⊨ a3NoMaxSent ltF)
    {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) (y : Fin k → M) :
    ¬ (psiSchema ltF φ).Realize Empty.elim y ↔
      ∃ b : M, (bndEvF ltF (shelahFiniteConj ltF φ) (∼φ)).Realize Empty.elim (Fin.snoc y b) :=
  ⟨fun hnpsi ↦ let ⟨b, hb⟩ := shelahFiniteConj_eventually_const ltF hord ha1 ha2 ha3 φ y
    ⟨b, (realize_bndEvF ltF _ (∼φ) y b).mpr fun x hbx hpx ↦ BoundedFormula.realize_not.mpr
      fun hφx ↦ hnpsi ((psiSchema_iff_ev ltF hord ha1 ha2 ha3 φ y).mpr ⟨b,
        (realize_bndEvF ltF _ φ y b).mpr fun x' hbx' hpx' ↦
          (hb x' x hbx' hbx hpx' hpx).mpr hφx⟩)⟩,
   fun ⟨b, hb⟩ hpsi ↦ let ⟨x, hbx, hpx, hφx⟩ := (realize_psiSchema ltF φ Empty.elim y).mp hpsi b
    BoundedFormula.realize_not.mp ((realize_bndEvF ltF _ (∼φ) y b).mp hb x hbx hpx) hφx⟩

/-- Completeness of `psiSchema`: in any model of `strictLinearOrderSent` and `A1`–`A3`,
`psiSchema ltF (∼φ)` holds at `y` iff `psiSchema ltF φ` fails at `y`. -/
theorem realize_psiSchema_not_iff [Countable L.Symbols] (ltF : L.BoundedFormula Empty 2)
    {M : Type w} [L.Structure M] [Nonempty M] (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {l : ℕ} (ψ : L.BoundedFormula Empty (l + 1)), M ⊨ a1LeastSent ltF ψ)
    (ha2 : M ⊨ a2PredSent ltF) (ha3 : M ⊨ a3NoMaxSent ltF)
    {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) (y : Fin k → M) :
    (psiSchema ltF (∼φ)).Realize Empty.elim y ↔ ¬ (psiSchema ltF φ).Realize Empty.elim y :=
  let N := max ((@sheEnc L _).encode ⟨k, φ⟩ + 1) ((@sheEnc L _).encode ⟨k, ∼φ⟩ + 1)
  ⟨fun hn hpos ↦ let ⟨b₁, hb₁⟩ := (psiSchema_iff_ev ltF hord ha1 ha2 ha3 φ y).mp hpos
    let ⟨b₂, hb₂⟩ := (psiSchema_iff_ev ltF hord ha1 ha2 ha3 (∼φ) y).mp hn
    let ⟨b, hb₁b, hb₂b⟩ := sto_exists_gt_pair hord ha3 b₁ b₂
    let ⟨x, hbx, hxN⟩ := shelahChain_unbounded ltF hord ha1 ha2 ha3 N b
    BoundedFormula.realize_not.mp ((realize_bndEvF ltF _ (∼φ) y b₂).mp hb₂ x
      (sto_trans hord hb₂b hbx) (shelahChain_mono ltF (le_max_right _ _) hxN))
      ((realize_bndEvF ltF _ φ y b₁).mp hb₁ x (sto_trans hord hb₁b hbx)
        (shelahChain_mono ltF (le_max_left _ _) hxN)),
   fun hn ↦ let ⟨b₁, hb₁⟩ := (not_psiSchema_iff_ev ltF hord ha1 ha2 ha3 φ y).mp hn
    (realize_psiSchema ltF (∼φ) Empty.elim y).mpr fun x₁ ↦
      let ⟨b, hx₁b, hb₁b⟩ := sto_exists_gt_pair hord ha3 x₁ b₁
      let ⟨x, hbx, hxN⟩ := shelahChain_unbounded ltF hord ha1 ha2 ha3 N b
      ⟨x, sto_trans hord hx₁b hbx, shelahChain_mono ltF (le_max_right _ _) hxN,
        (realize_bndEvF ltF _ (∼φ) y b₁).mp hb₁ x (sto_trans hord hb₁b hbx)
          (shelahChain_mono ltF (le_max_left _ _) hxN)⟩⟩

/-- **Uniqueness of `p(M)`**: if `f : M ↪ₑ[L] C` and `c : C` realizes `shelahType ltF` above
`Set.range f`, then the type of `c` over `f(M)` in `C` is uniquely determined by `psiSchema`. -/
theorem unique_realize_shelahType [Countable L.Symbols] (ltF : L.BoundedFormula Empty 2)
    {M : Type w} {C : Type w'} [L.Structure M] [L.Structure C] [Nonempty M]
    (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {l : ℕ} (ψ : L.BoundedFormula Empty (l + 1)), M ⊨ a1LeastSent ltF ψ)
    (ha2 : M ⊨ a2PredSent ltF) (ha3 : M ⊨ a3NoMaxSent ltF)
    (f : M ↪ₑ[L] C) {c : C} (hc : ∀ θ ∈ shelahType ltF, θ.Realize Empty.elim ![c])
    (hgt : ∀ m : M, ltOfFormula ltF C (f m) c) {k : ℕ}
    (φ : L.BoundedFormula Empty (k + 1)) (m : Fin k → M) :
    φ.Realize Empty.elim (Fin.snoc (f ∘ m) c) ↔ (psiSchema ltF φ).Realize Empty.elim m := by
  have map_bnd {ψ} {b} (hb : (bndEvF ltF (shelahFiniteConj ltF φ) ψ).Realize Empty.elim
      (Fin.snoc m b)) : ψ.Realize Empty.elim (Fin.snoc (f ∘ m) c) := by
    have hbC := (f.map_boundedFormula (bndEvF ltF (shelahFiniteConj ltF φ) ψ)
      Empty.elim (Fin.snoc m b)).mpr hb
    rw [empty_elim_eq (f ∘ Empty.elim), Fin.comp_snoc, realize_bndEvF] at hbC
    exact hbC c (hgt b) (hc _ (shelahFiniteConj_mem_shelahType ltF φ))
  exact ⟨fun hφ ↦ by_contra fun hn ↦ BoundedFormula.realize_not.mp
      (map_bnd ((not_psiSchema_iff_ev ltF hord ha1 ha2 ha3 φ m).mp hn).choose_spec) hφ,
    fun hpsi ↦ map_bnd ((psiSchema_iff_ev ltF hord ha1 ha2 ha3 φ m).mp hpsi).choose_spec⟩

/-- Sentence over `L[[M ⊕ Unit]]` instantiating `φ(y⃗, x)` at `y⃗ = c⃗` and the constant `()`. -/
noncomputable def shelahInstSent (M : Type w) {k : ℕ}
    (φ : L.BoundedFormula Empty (k + 1)) (c : Fin k → M) : L[[M ⊕ Unit]].Sentence :=
  ((L.lhomWithConstants (M ⊕ Unit)).onBoundedFormula φ).substBound
    (Fin.snoc (fun i : Fin k ↦ Constants.term (L.con (.inl (c i))))
      (Constants.term (L.con (.inr ()))))

/-- Semantic characterization of `shelahInstSent`. -/
@[simp, grind =]
theorem realize_shelahInstSent {M : Type w} {N : Type w'} [L.Structure N]
    [L[[M ⊕ Unit]].Structure N] [(L.lhomWithConstants (M ⊕ Unit)).IsExpansionOn N]
    {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) (c : Fin k → M) :
    N ⊨ shelahInstSent M φ c ↔
      φ.Realize Empty.elim
        (Fin.snoc (fun i ↦ (L.con (Sum.inl (c i) : M ⊕ Unit) : N))
          (L.con (Sum.inr () : M ⊕ Unit) : N)) := by
  rw [shelahInstSent, Sentence.Realize, Formula.Realize, BoundedFormula.realize_substBound,
    LHom.realize_onBoundedFormula, empty_elim_eq (default : Empty → N)]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (funext (Fin.lastCases
    (by simp only [Fin.snoc_last, Term.realize_constants])
    fun _ ↦ by simp only [Fin.snoc_castSucc, Term.realize_constants])))

private lemma realize_inst0 {M : Type w} {N : Type w'} [L.Structure N]
    [L[[M ⊕ Unit]].Structure N] [(L.lhomWithConstants (M ⊕ Unit)).IsExpansionOn N]
    (θ : L.BoundedFormula Empty 1) : N ⊨ shelahInstSent M θ Fin.elim0 ↔
      θ.Realize Empty.elim ![(L.con (.inr () : M ⊕ Unit) : N)] := by
  rw [realize_shelahInstSent]; exact iff_of_eq (congrArg _ (by ext i; rw [Fin.eq_zero i]; rfl))
private lemma realize_inst1 {M : Type w} {N : Type w'} [L.Structure N]
    [L[[M ⊕ Unit]].Structure N] [(L.lhomWithConstants (M ⊕ Unit)).IsExpansionOn N]
    (φ : L.BoundedFormula Empty 2) (a : M) : N ⊨ shelahInstSent M φ ![a] ↔ φ.Realize Empty.elim
      ![(L.con (.inl a : M ⊕ Unit) : N), (L.con (.inr () : M ⊕ Unit) : N)] := by
  rw [realize_shelahInstSent]; exact iff_of_eq (congrArg _ (by ext i; fin_cases i <;> rfl))

/-- First-order `L[[M ⊕ Unit]]`-theory realizing `M`'s elementary diagram, `shelahType ltF`,
`a < c` for all `a ∈ A`, and the schema-determined `p(A)` over `A`. -/
noncomputable def psiSchemaTheory [Countable L.Symbols] (ltF : L.BoundedFormula Empty 2)
    (M : Type w) [L.Structure M] (A : Set M) : L[[M ⊕ Unit]].Theory :=
  (L.lhomWithConstantsMap (Sum.inl : M → M ⊕ Unit)).onTheory (L.elementaryDiagram M) ∪
    {s | ∃ (k : ℕ) (φ : L.BoundedFormula Empty (k + 1)) (c : Fin k → M),
      (∀ i, c i ∈ A) ∧ (psiSchema ltF φ).Realize Empty.elim c ∧ s = shelahInstSent M φ c} ∪
    {s | ∃ θ ∈ shelahType ltF, s = shelahInstSent M θ Fin.elim0} ∪
    {s | ∃ a ∈ A, s = shelahInstSent M ltF ![a]}

/-- **Consistency & completeness of `p(A)`**: for any `A ⊆ M`, `psiSchemaTheory ltF M A` is
satisfiable, and for every `φ(y⃗, x)` with `c⃗ ∈ A`, exactly one of `φ(c⃗, x)` or `∼φ(c⃗, x)`
belongs to `psiSchemaTheory ltF M A`. -/
theorem psiSchema_consistent_type [Countable L.Symbols] (ltF : L.BoundedFormula Empty 2)
    {M : Type w} [L.Structure M] [Nonempty M] (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {l : ℕ} (ψ : L.BoundedFormula Empty (l + 1)), M ⊨ a1LeastSent ltF ψ)
    (ha2 : M ⊨ a2PredSent ltF) (ha3 : M ⊨ a3NoMaxSent ltF) (A : Set M) :
    (psiSchemaTheory ltF M A).IsSatisfiable ∧
      ∀ {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) (c : Fin k → M), (∀ i, c i ∈ A) →
        Xor (shelahInstSent M φ c ∈ psiSchemaTheory ltF M A)
          (shelahInstSent M (∼φ) c ∈ psiSchemaTheory ltF M A) := by
  let instC (x : M) : (constantsOn (M ⊕ Unit)).Structure M :=
    constantsOn.structure (Sum.elim id fun _ ↦ x)
  have hsingle : ∀ σ ∈ psiSchemaTheory ltF M A, ∃ (N₀ : ℕ) (b₀ : M),
      ∀ x : M, ltOfFormula ltF M b₀ x → (shelahChain ltF N₀).Realize Empty.elim ![x] →
        let _ := instC x; M ⊨ σ := by
    rintro σ (((⟨τ, hτ, rfl⟩ | ⟨k, φ, c, _, hpsi, rfl⟩) | ⟨θ, ⟨n, rfl⟩, rfl⟩) | ⟨a, _, rfl⟩)
    · refine ⟨0, Classical.arbitrary M, fun x _ _ ↦ ?_⟩; let _ := instC x
      have hexp : @LHom.IsExpansionOn _ _ (L.lhomWithConstantsMap (Sum.inl : M → M ⊕ Unit))
          M (withConstantsSelfStructure L) _ :=
        ⟨fun {n} f _ ↦ match n, f with
          | _, .inl _ => rfl | 0, .inr _ => rfl | _ + 1, .inr c => isEmptyElim c,
         fun {_} R _ ↦ match R with | .inl _ => rfl | .inr r => isEmptyElim r⟩
      exact (@LHom.realize_onSentence _ _ M (withConstantsSelfStructure L) _ _ hexp τ).mpr
        (mem_completeTheory.mp hτ)
    · obtain ⟨b₀, hb₀⟩ := (psiSchema_iff_ev ltF hord ha1 ha2 ha3 φ c).mp hpsi
      refine ⟨(@sheEnc L _).encode ⟨k, φ⟩ + 1, b₀, fun x hbx hxN ↦ ?_⟩; let _ := instC x
      exact (realize_shelahInstSent φ c).mpr ((realize_bndEvF ltF _ φ c b₀).mp hb₀ x hbx hxN)
    · exact ⟨n, Classical.arbitrary M, fun x _ hxn ↦
        by let _ := instC x; exact (realize_inst0 _).mpr hxn⟩
    · exact ⟨0, a, fun x hax _ ↦ by let _ := instC x; exact (realize_inst1 ltF a).mpr hax⟩
  have hsat : (psiSchemaTheory ltF M A).IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]; intro s hs; classical
    have hfin : ∃ (N₀ : ℕ) (b₀ : M), ∀ x : M, ltOfFormula ltF M b₀ x →
        (shelahChain ltF N₀).Realize Empty.elim ![x] → ∀ σ ∈ s, let _ := instC x; M ⊨ σ := by
      induction s using Finset.induction with
      | empty => exact ⟨0, Classical.arbitrary M, fun _ _ _ _ h ↦ (Finset.notMem_empty _ h).elim⟩
      | @insert a s _ ih =>
        obtain ⟨N₁, b₁, h₁⟩ := hsingle a (hs (Finset.mem_insert_self a s))
        obtain ⟨N₂, b₂, h₂⟩ := ih fun σ hσ ↦ hs (Finset.mem_insert_of_mem hσ)
        obtain ⟨b₀, hb₁, hb₂⟩ := sto_exists_gt_pair hord ha3 b₁ b₂
        refine ⟨max N₁ N₂, b₀, fun x hbx hxN σ hσ ↦ (Finset.mem_insert.mp hσ).elim
          (· ▸ h₁ x (sto_trans hord hb₁ hbx) (shelahChain_mono ltF (le_max_left _ _) hxN))
          (h₂ x (sto_trans hord hb₂ hbx) (shelahChain_mono ltF (le_max_right _ _) hxN) σ)⟩
    obtain ⟨N₀, b₀, hN₀⟩ := hfin
    obtain ⟨x, hbx, hxN⟩ := shelahChain_unbounded ltF hord ha1 ha2 ha3 N₀ b₀
    let _ := instC x; have _ : M ⊨ (s : L[[M ⊕ Unit]].Theory) := ⟨hN₀ x hbx hxN⟩
    exact Theory.Model.isSatisfiable M
  refine ⟨hsat, fun {k} φ c hcA ↦ ?_⟩; obtain ⟨N₀⟩ := hsat
  let _ : L.Structure N₀ := (L.lhomWithConstants (M ⊕ Unit)).reduct N₀
  have _ : (L.lhomWithConstants (M ⊕ Unit)).IsExpansionOn N₀ := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hno (h1 : shelahInstSent M φ c ∈ psiSchemaTheory ltF M A)
      (h2 : shelahInstSent M (∼φ) c ∈ psiSchemaTheory ltF M A) : False :=
    BoundedFormula.realize_not.mp ((realize_shelahInstSent (∼φ) c).mp
      (Theory.realize_sentence_of_mem (T := psiSchemaTheory ltF M A) (M := N₀) h2))
      ((realize_shelahInstSent φ c).mp
        (Theory.realize_sentence_of_mem (T := psiSchemaTheory ltF M A) (M := N₀) h1))
  by_cases hpsi : (psiSchema ltF φ).Realize Empty.elim c
  · let hm : _ ∈ psiSchemaTheory ltF M A := .inl (.inl (.inr ⟨k, φ, c, hcA, hpsi, rfl⟩))
    exact .inl ⟨hm, hno hm⟩
  · let hm : _ ∈ psiSchemaTheory ltF M A := .inl (.inl (.inr
      ⟨k, ∼φ, c, hcA, (realize_psiSchema_not_iff ltF hord ha1 ha2 ha3 φ c).mpr hpsi, rfl⟩))
    exact .inr ⟨hm, fun h1 ↦ hno h1 hm⟩

private def tgSwap (ltF : L.BoundedFormula Empty 2) {m : ℕ}
    (t : (skolemLanguage L).Term (Fin m)) (mask : Fin m → Bool) :
    L.BoundedFormula Empty ((m + 1) + 1) :=
  rebind (skolemTermGraphFormula ltF t) (Fin.snoc
    (fun i : Fin m ↦ if mask i then i.castSucc.castSucc else Fin.last (m + 1))
    (Fin.castSucc (Fin.last m)))
private lemma realize_tgSwap (ltF : L.BoundedFormula Empty 2) {M : Type w} [L.Structure M]
    {m : ℕ} (t : (skolemLanguage L).Term (Fin m)) (mask : Fin m → Bool)
    (w : Fin m → M) (z x : M) :
    (tgSwap ltF t mask).Realize Empty.elim (Fin.snoc (Fin.snoc w z) x) ↔
      (skolemTermGraphFormula ltF t).Realize Empty.elim
        (Fin.snoc (fun i ↦ if mask i then w i else x) z) :=
  realize_rebind_eq (skolemTermGraphFormula ltF t) _ Empty.elim (Fin.lastCases
    (by simp only [Fin.snoc_last, Fin.snoc_castSucc]) fun i ↦ by by_cases h : mask i <;>
      simp only [h, ↓reduceIte, Fin.snoc_last, Fin.snoc_castSucc, Bool.false_eq_true])
private lemma hull_tgSwap_rep [Countable L.Symbols] {T : L.Theory}
    {ltF : L.BoundedFormula Empty 2} (hT : IsShelahTheory T ltF) {M : Type w} {C : Type w'}
    [L.Structure M] [L.Structure C] [Nonempty M] [Nonempty C] [M ⊨ T] [C ⊨ T]
    (f : M ↪ₑ[L] C) {a : C} (ha : ∀ θ ∈ shelahType ltF, θ.Realize Empty.elim ![a])
    (hgt : ∀ m : M, ltOfFormula ltF C (f m) a) {y : C}
    (hy : y ∈ skolemHull ltF C (hT.realize_axioms C).1 (hT.realize_axioms C).2.1
      (Set.range f ∪ {a})) :
    ∃ (m : ℕ) (t : (skolemLanguage L).Term (Fin m)) (mask : Fin m → Bool) (w : Fin m → M),
      (tgSwap ltF t mask).Realize Empty.elim (Fin.snoc (Fin.snoc (f ∘ w) y) a) ∧
      (∀ z : M, (psiSchema ltF (tgSwap ltF t mask)).Realize Empty.elim (Fin.snoc w z) →
        f z = y) := by
  classical
  have ⟨hordM, ha1M, ha2M, ha3M⟩ := hT.realize_axioms M
  have ⟨hordC, ha1C, _, _⟩ := hT.realize_axioms C
  obtain ⟨m, t, v, hv, hy_eq⟩ := (mem_skolemHull_iff_exists_term ltF hordC ha1C _ y).mp hy
  let mask : Fin m → Bool := fun i ↦ decide (v i ∈ Set.range f)
  let w : Fin m → M := fun i ↦ if h : v i ∈ Set.range f then h.choose else Classical.arbitrary M
  have hv_eq : (fun i ↦ if mask i then f (w i) else a) = v := funext fun i ↦ by
    dsimp only [mask, w]; by_cases h : v i ∈ Set.range f <;> simp only [h, decide_true,
      decide_false, Bool.false_eq_true, ↓reduceIte]
    exacts [h.choose_spec, ((hv i).resolve_left h).symm]
  exact ⟨m, t, mask, w,
    by rw [realize_tgSwap, show (fun i ↦ if mask i then (f ∘ w) i else a) = v from hv_eq]
       exact (realize_skolemTermGraphFormula ltF hordC ha1C t v y).mpr hy_eq,
    fun z hz ↦ by
      have hC := (unique_realize_shelahType ltF hordM ha1M ha2M ha3M f ha hgt
        (tgSwap ltF t mask) (Fin.snoc w z)).mpr hz
      rw [Fin.comp_snoc, realize_tgSwap, show (fun i ↦ if mask i then (f ∘ w) i else a) = v from
        hv_eq, realize_skolemTermGraphFormula ltF hordC ha1C t v (f z)] at hC
      exact hC.symm.trans hy_eq⟩
private def endExtΨ (ltF : L.BoundedFormula Empty 2) (m : ℕ)
    (E : L.BoundedFormula Empty (m + 2)) : L.BoundedFormula Empty (m + 2) :=
  ∀' (ltApply ltF &(Fin.last (m + 2)) &(Fin.castSucc (Fin.castSucc (Fin.last m))) ⟹
    ∃' (ltApply ltF &(Fin.last (m + 3)) &(Fin.last (m + 1)).castSucc.castSucc ⊓
      rebind E (Fin.snoc (Fin.snoc
        (Fin.castSucc ∘ Fin.castSucc ∘ Fin.castSucc ∘ Fin.castSucc)
        (Fin.castSucc (Fin.last (m + 2)))) (Fin.last (m + 3)))))
private lemma realize_endExtΨ (ltF : L.BoundedFormula Empty 2) {m : ℕ}
    (E : L.BoundedFormula Empty (m + 2)) {K : Type*} [L.Structure K]
    (u : Fin m → K) (c₀ c₁ : K) :
    (endExtΨ ltF m E).Realize Empty.elim (Fin.snoc (Fin.snoc u c₀) c₁) ↔
      ∀ z : K, ltOfFormula ltF K z c₀ → ∃ b : K, ltOfFormula ltF K b c₁ ∧
        E.Realize Empty.elim (Fin.snoc (Fin.snoc u z) b) := by
  simp only [endExtΨ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_ltApply, realize_bvar,
    ltOfFormula_iff, realize_rebind, Fin.comp_snoc, comp_assoc_rev, comp_snoc_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last]
private lemma hull_endExt [Countable L.Symbols] {T : L.Theory}
    {ltF : L.BoundedFormula Empty 2} (hT : IsShelahTheory T ltF) {M : Type w} {C : Type w'}
    [L.Structure M] [L.Structure C] [Nonempty M] [Nonempty C] [M ⊨ T] [C ⊨ T]
    (f : M ↪ₑ[L] C) {a : C} (ha : ∀ θ ∈ shelahType ltF, θ.Realize Empty.elim ![a])
    (hgt : ∀ m : M, ltOfFormula ltF C (f m) a) {m₀ : M} {y : C}
    (hy : y ∈ skolemHull ltF C (hT.realize_axioms C).1 (hT.realize_axioms C).2.1
      (Set.range f ∪ {a}))
    (hym₀ : ltOfFormula ltF C y (f m₀)) : y ∈ Set.range f := by
  have ⟨hordM, ha1M, ha2M, ha3M⟩ := hT.realize_axioms M
  obtain ⟨m, t, mask, w, hφ₀_C, hψ_imp⟩ := hull_tgSwap_rep hT f ha hgt hy
  let φ₀ := tgSwap ltF t mask
  by_cases hex : ∃ z₀ : M, (psiSchema ltF φ₀).Realize Empty.elim (Fin.snoc w z₀)
  · exact let ⟨z₀, hz₀⟩ := hex; ⟨z₀, hψ_imp z₀ hz₀⟩
  · push Not at hex; let E := bndEvF ltF (shelahFiniteConj ltF φ₀) (∼φ₀)
    obtain ⟨B, hB⟩ := shelah_bounded_collection ltF hordM ha1M ha2M ha3M E w m₀ fun z _ ↦
      (not_psiSchema_iff_ev ltF hordM ha1M ha2M ha3M φ₀ (Fin.snoc w z)).mp (hex z)
    have hΨ_C := (f.map_boundedFormula (endExtΨ ltF m E) Empty.elim
      (Fin.snoc (Fin.snoc w m₀) B)).mpr ((realize_endExtΨ ltF E w m₀ B).mpr hB)
    rw [empty_elim_eq (f ∘ Empty.elim), Fin.comp_snoc, Fin.comp_snoc, realize_endExtΨ] at hΨ_C
    obtain ⟨b, hbB, hbE⟩ := hΨ_C y hym₀; rw [realize_bndEvF] at hbE
    exact False.elim ((BoundedFormula.realize_not.mp (hbE a (sto_trans (hT.realize_axioms C).1
      hbB (hgt B)) (ha _ (shelahFiniteConj_mem_shelahType ltF φ₀)))) hφ₀_C)
private lemma hull_small [Countable L.Symbols] (ltF : L.BoundedFormula Empty 2)
    {M : Type w} {C : Type w'} [L.Structure C] [Nonempty C]
    (hordC : C ⊨ strictLinearOrderSent ltF)
    (ha1C : ∀ {l : ℕ} (ψ : L.BoundedFormula Empty (l + 1)), C ⊨ a1LeastSent ltF ψ)
    (f : M → C) (a : C) :
    Small.{w} (skolemHull ltF C hordC ha1C (Set.range f ∪ {a})) := by
  let _ : (skolemLanguage L).Structure C := definableSkolemStructure ltF C hordC ha1C
  let _ : Nonempty (Σ n : ℕ, (skolemLanguage L).Term (Fin n)) :=
    ⟨⟨0, Term.func (.inr ⊤) Fin.elim0⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Σ n : ℕ, (skolemLanguage L).Term (Fin n))
  let evalPair (p : Σ n : ℕ, (skolemLanguage L).Term (Fin n)) (u : ℕ → M ⊕ Unit) : C :=
    p.2.realize fun i ↦ (u i.val).elim f (fun _ ↦ a)
  refine small_of_surjective (f := fun (⟨k, u⟩ : ULift.{w} ℕ × (ℕ → M ⊕ Unit)) ↦
      ⟨evalPair (e k.down) u, (mem_skolemHull_iff_exists_term ltF hordC ha1C _ _).mpr
        ⟨(e k.down).1, (e k.down).2, _, fun i ↦ by cases u i.val with
          | inl x => exact .inl ⟨x, rfl⟩ | inr _ => exact .inr rfl, rfl⟩⟩) fun ⟨y, hy⟩ ↦ ?_
  obtain ⟨m, t, v, hv, rfl⟩ := (mem_skolemHull_iff_exists_term ltF hordC ha1C _ y).mp hy
  obtain ⟨k₀, hk₀⟩ := he ⟨m, t⟩
  choose u₀ hu₀ using (fun i : Fin m ↦ (hv i).elim (fun ⟨x, hx⟩ ↦ ⟨.inl x, hx⟩)
    (fun hx ↦ ⟨.inr (), hx.symm⟩) : ∀ i : Fin m, ∃ q : M ⊕ Unit, q.elim f (fun _ ↦ a) = v i)
  refine ⟨⟨ULift.up k₀, fun n ↦ if h : n < m then u₀ ⟨n, h⟩ else .inr ()⟩, Subtype.ext ?_⟩
  dsimp only; rw [hk₀]; dsimp only [evalPair]; congr 1; ext i; simp [i.isLt, hu₀]

/-- **Shelah's End Extension Theorem (Existence & Elementary End Extension)**: for any nonempty
model `M ⊨ T` (`T` an `IsShelahTheory T ltF` in a countable language), there exist an elementary
extension `f : M ↪ₑ[L] N` (in the same universe as `M`, with `N ⊨ T`) and `a : N` realizing
`shelahType ltF` above `Set.range f`, such that `f` is a formula end-extension relative to `ltF`
and `N` equals `skolemHull ltF N _ _ (Set.range f ∪ {a})`. -/
theorem exists_elementary_end_extension_realizing_shelahType [Countable L.Symbols]
    {T : L.Theory} {ltF : L.BoundedFormula Empty 2} (hT : IsShelahTheory T ltF)
    (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] :
    ∃ (N : Type w) (_ : L.Structure N) (_ : Nonempty N) (_ : N ⊨ T)
      (f : M ↪ₑ[L] N) (a : N),
      (∀ θ ∈ shelahType ltF, θ.Realize Empty.elim ![a]) ∧
      (∀ m : M, ltOfFormula ltF N (f m) a) ∧
      IsFormulaEndExtension ltF f ∧
      (let h := hT.realize_axioms N;
        (skolemHull ltF N h.1 h.2.1 (Set.range f ∪ {a}) : Set N) = Set.univ) := by
  have ⟨hordM, ha1M, ha2M, ha3M⟩ := hT.realize_axioms M
  obtain ⟨⟨C0⟩, _⟩ := psiSchema_consistent_type ltF hordM ha1M ha2M ha3M (Set.univ : Set M)
  let _ : L[[M]].Structure C0 := (L.lhomWithConstantsMap (Sum.inl : M → M ⊕ Unit)).reduct C0
  let _ : L.Structure C0 := (L.lhomWithConstants M).reduct C0
  have _ : (L.lhomWithConstants (M ⊕ Unit)).IsExpansionOn C0 := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  let T₀ := psiSchemaTheory ltF M Set.univ
  have hdiag : C0 ⊨ L.elementaryDiagram M := (LHom.onTheory_model _ _).mp
    ((inferInstance : C0 ⊨ T₀).mono
      (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)))
  let g : M ↪ₑ[L] C0 := ElementaryEmbedding.ofModelsElementaryDiagram L M C0
  have : Nonempty C0 := Nonempty.map g inferInstance
  have : C0 ⊨ T := (g.theory_model_iff T).mp inferInstance
  obtain ⟨hordC, ha1C, _, _⟩ := hT.realize_axioms C0
  let c : C0 := (L.con (Sum.inr () : M ⊕ Unit) : C0)
  have hc_type θ (hθ : θ ∈ shelahType ltF) : θ.Realize Empty.elim ![c] := (realize_inst0 θ).mp
    (Theory.realize_sentence_of_mem (T := T₀) (Set.subset_union_left
      (Set.subset_union_right ⟨θ, hθ, rfl⟩)))
  have hc_gt m : ltOfFormula ltF C0 (g m) c := (realize_inst1 ltF m).mp
    (Theory.realize_sentence_of_mem (T := T₀) (Set.subset_union_right ⟨m, Set.mem_univ m, rfl⟩))
  let H := skolemHull ltF C0 hordC ha1C (Set.range g ∪ {c})
  let gH : M ↪ₑ[L] H :=
    { toFun := fun m ↦ ⟨g m, subset_skolemHull ltF hordC ha1C _ (.inl ⟨m, rfl⟩)⟩
      map_formula' := fun n φ x ↦ by rw [← H.subtype.map_formula]; exact g.map_formula φ x }
  let _ : Small.{w} H := hull_small ltF hordC ha1C g c
  let eH : H ≃ Shrink.{w} H := equivShrink H; let N : Type w := Shrink.{w} H
  let _ : L.Structure N := Equiv.inducedStructure eH
  let eEquiv : H ≃[L] N := Equiv.inducedStructureEquiv eH
  let j : N ↪ₑ[L] C0 := H.subtype.comp eEquiv.symm.toElementaryEmbedding
  let f : M ↪ₑ[L] N := eEquiv.toElementaryEmbedding.comp gH
  let a : N := eH ⟨c, subset_skolemHull ltF hordC ha1C _ (.inr rfl)⟩
  have hjf m : j (f m) = g m := by simp [j, f, eEquiv]; rfl
  have hja : j a = c := by simp [j, a, eEquiv]
  have hpair (u₁ u₂ : N) : j ∘ ![u₁, u₂] = ![j u₁, j u₂] := funext (Fin.cases rfl (by simp))
  have : Nonempty N := ⟨a⟩; have : N ⊨ T := (f.theory_model_iff T).mp inferInstance
  obtain ⟨hordN, ha1N, _, _⟩ := hT.realize_axioms N
  refine ⟨N, inferInstance, ⟨a⟩, inferInstance, f, a,
    fun θ hθ ↦ (j.map_boundedFormula θ Empty.elim ![a]).mp
      (by rw [empty_elim_eq (j ∘ Empty.elim), comp_singleton, hja]; exact hc_type θ hθ),
    fun m ↦ by
      have h := j.map_boundedFormula ltF Empty.elim ![f m, a]
      rw [ltOfFormula_iff, ← h, empty_elim_eq (j ∘ Empty.elim), hpair, hjf, hja]; exact hc_gt m,
    fun m₀ y hy ↦ by
      have h := j.map_boundedFormula ltF Empty.elim ![y, f m₀]
      rw [ltOfFormula_iff, ← h, empty_elim_eq (j ∘ Empty.elim), hpair, hjf] at hy
      obtain ⟨m₁, hm₁⟩ := hull_endExt hT g hc_type hc_gt (eEquiv.symm y).2 hy
      exact ⟨m₁, j.injective ((hjf m₁).trans hm₁)⟩,
    Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  obtain ⟨m, t, v, hv, htv⟩ :=
    (mem_skolemHull_iff_exists_term ltF hordC ha1C _ (j y)).mp (eEquiv.symm y).2
  choose w hw_mem hw_eq using (fun i : Fin m ↦ (hv i).elim
    (fun ⟨x, hx⟩ ↦ ⟨f x, .inl ⟨x, rfl⟩, (hjf x).trans hx⟩)
    (fun hx ↦ ⟨a, .inr rfl, hja.trans hx.symm⟩) :
    ∀ i : Fin m, ∃ w : N, w ∈ Set.range f ∪ {a} ∧ j w = v i)
  have hgrN := j.map_boundedFormula (skolemTermGraphFormula ltF t) Empty.elim (Fin.snoc w y)
  rw [empty_elim_eq (j ∘ Empty.elim), Fin.comp_snoc, show j ∘ w = v from funext hw_eq] at hgrN
  exact (mem_skolemHull_iff_exists_term ltF hordN ha1N _ y).mpr ⟨m, t, w, hw_mem,
    (realize_skolemTermGraphFormula ltF hordN ha1N t w y).mp
      (hgrN.mp ((realize_skolemTermGraphFormula ltF hordC ha1C t v (j y)).mpr htv))⟩

/-- Countable version of `exists_elementary_end_extension_realizing_shelahType`: when `M` is
countable, the elementary end-extension `N = SH(f(M) ∪ {a})` is also countable. -/
theorem exists_countable_elementary_end_extension_realizing_shelahType [Countable L.Symbols]
    {T : L.Theory} {ltF : L.BoundedFormula Empty 2} (hT : IsShelahTheory T ltF)
    (M : Type w) [L.Structure M] [Nonempty M] [Countable M] [M ⊨ T] :
    ∃ (N : Type w) (_ : L.Structure N) (_ : Nonempty N) (_ : Countable N) (_ : N ⊨ T)
      (f : M ↪ₑ[L] N) (a : N),
      (∀ θ ∈ shelahType ltF, θ.Realize Empty.elim ![a]) ∧
      (∀ m : M, ltOfFormula ltF N (f m) a) ∧
      IsFormulaEndExtension ltF f ∧
      (let h := hT.realize_axioms N;
        (skolemHull ltF N h.1 h.2.1 (Set.range f ∪ {a}) : Set N) = Set.univ) := by
  obtain ⟨N, _, _, _, f, a, ha, hgt, hf, hN_hull⟩ :=
    exists_elementary_end_extension_realizing_shelahType hT M
  have _ := skolemHull_countable ltF (hT.realize_axioms N).1 (hT.realize_axioms N).2.1
    ((Set.countable_range f).union (Set.countable_singleton a))
  exact ⟨N, inferInstance, inferInstance, Countable.of_equiv _ (⟨fun x ↦ ⟨x, SetLike.mem_coe.mp
      (hN_hull.symm ▸ Set.mem_univ x)⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩ : N ≃
        skolemHull ltF N _ _ (Set.range f ∪ {a})).symm, inferInstance, f, a, ha, hgt, hf, hN_hull⟩

/-- **Shelah's End Extension Theorem (Almost Minimality)**: if `f : M ↪ₑ[L] N`, `a : N` realizes
`shelahType ltF` above `Set.range f`, and `N = SH(f(M) ∪ {a})`, then no proper elementary
substructure `S : L.ElementarySubstructure N` strictly containing `Set.range f` has `N` as an
end-extension (downward closure under `ltOfFormula ltF N`). -/
theorem shelah_almost_minimal [Countable L.Symbols]
    {T : L.Theory} {ltF : L.BoundedFormula Empty 2} (hT : IsShelahTheory T ltF)
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
    [M ⊨ T] [N ⊨ T] (f : M ↪ₑ[L] N) {a : N}
    (ha : ∀ θ ∈ shelahType ltF, θ.Realize Empty.elim ![a])
    (hgt : ∀ m : M, ltOfFormula ltF N (f m) a)
    (hN_hull : let h := hT.realize_axioms N;
      (skolemHull ltF N h.1 h.2.1 (Set.range f ∪ {a}) : Set N) = Set.univ)
    (S : L.ElementarySubstructure N) (hMS : Set.range f ⊂ (S : Set N))
    (hSN : ∀ y ∈ S, ∀ x : N, ltOfFormula ltF N x y → x ∈ S) :
    (S : Set N) = Set.univ := by
  have ⟨hordM, ha1M, ha2M, ha3M⟩ := hT.realize_axioms M
  have ⟨hordN, ha1N, _, _⟩ := hT.realize_axioms N
  obtain ⟨d, hdS, hd_not⟩ := Set.exists_of_ssubset hMS
  obtain ⟨m, t, mask, w, hφ₀_N, hψ_imp⟩ :=
    hull_tgSwap_rep hT f ha hgt (SetLike.mem_coe.mp (hN_hull.symm ▸ Set.mem_univ d))
  let φ₀ := tgSwap ltF t mask; let E := bndEvF ltF (shelahFiniteConj ltF φ₀) (∼φ₀)
  let wS : Fin m → S := fun i ↦ ⟨f (w i), hMS.subset ⟨w i, rfl⟩⟩
  have hΦ_S : (∀' ∃' E).Realize Empty.elim wS := (S.subtype.map_boundedFormula (∀' ∃' E)
      Empty.elim wS).mp <| by
    rw [empty_elim_eq (S.subtype ∘ Empty.elim), show S.subtype ∘ wS = f ∘ w from rfl,
      ← empty_elim_eq (f ∘ Empty.elim), f.map_boundedFormula]
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex]
    exact fun z ↦ (not_psiSchema_iff_ev ltF hordM ha1M ha2M ha3M φ₀
      (Fin.snoc w z)).mp fun hpsi ↦ hd_not ⟨z, hψ_imp z hpsi⟩
  obtain ⟨bS, hbS⟩ :=
    (BoundedFormula.realize_ex).mp ((BoundedFormula.realize_all.mp hΦ_S) ⟨d, hdS⟩)
  have hbN :=
    (S.subtype.map_boundedFormula E Empty.elim (Fin.snoc (Fin.snoc wS ⟨d, hdS⟩) bS)).mpr hbS
  rw [empty_elim_eq (S.subtype ∘ Empty.elim), Fin.comp_snoc, Fin.comp_snoc,
    show S.subtype ∘ wS = f ∘ w from rfl, S.subtype_apply, S.subtype_apply, realize_bndEvF] at hbN
  have haS : a ∈ S := ((sto_not_lt_iff_le hordN).mp fun hba ↦ (BoundedFormula.realize_not.mp
    (hbN a hba (ha _ (shelahFiniteConj_mem_shelahType ltF φ₀)))) hφ₀_N).elim
    (hSN bS.1 bS.2 a) (· ▸ bS.2)
  exact Set.eq_univ_iff_forall.mpr fun x ↦ skolemHull_subset_of_elementary ltF hordN ha1N
    (Set.union_subset hMS.subset (Set.singleton_subset_iff.mpr haS))
    (hN_hull.symm ▸ Set.mem_univ x)

end ShelahTypeAndTheorem

end Papers.arxiv_2208_13052
