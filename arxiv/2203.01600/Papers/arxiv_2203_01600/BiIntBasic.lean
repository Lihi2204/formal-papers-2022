module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agata Ciabattoni, Timo Lang, Revantha
   Ramanayake, "A theory of cut-restriction: first steps", arXiv:2203.01600,
   https://arxiv.org/abs/2203.01600. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01600.Defs

import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.MapFold

/-!
# Basic Metatheory of `BiInt`: Soundness, Duality, Axiom Expansion & Principal Reductions

This module establishes the foundational properties of `BiInt` from Sections 3 and 4 of
Ciabattoni, Lang, and Ramanayake (`arXiv:2203.01600`):

* Classical two-valued soundness and consistency of `BiInt` (`BiInt.sound`, `BiInt.consistent`).
* Proof-level duality `(-)^♯` preserving cut-freeness and local analyticity (Section 3 Remark,
  `BiInt.Proof.dual`, `BiInt.provable_iff_dual`).
* Completeness of atomic axioms / axiom expansion (Lemma `lem:genaxioms`,
  `BiInt.Proof.genAxiom`, `BiInt.derivable_self_cutFree`).
* Atomic substitution on proofs (`BiInt.Proof.substAtom`), derived weakening/contraction/`cut*`
  rules, and principal cut reductions for `∧`, `∨`, `⊃`, `≺` (Section 4).
-/

public section

namespace Papers.arxiv_2203_01600

universe u

namespace BiInt

variable {α : Type u}

section Semantics

/-- Classical two-valued evaluation of `BiInt` formulas, interpreting coimplication `A ≺ B` as
`A ∧ ¬B`. Used to establish consistency of `BiInt`. -/
@[expose]
def eval (v : α → Bool) : Formula α → Bool
  | .atom p => v p
  | .top => true
  | .bot => false
  | .and A B => eval v A && eval v B
  | .or A B => eval v A || eval v B
  | .imp A B => !(eval v A) || eval v B
  | .coimp A B => eval v A && !(eval v B)

/-- Soundness of `BiInt` with respect to classical two-valued valuations: if `Γ ⇒ Δ` is
derivable and every formula in `Γ` evaluates to `true`, then some formula in `Δ` evaluates to
`true`. -/
theorem sound {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) (v : α → Bool)
    (hΓ : ∀ A ∈ Γ, eval v A = true) : ∃ B ∈ Δ, eval v B = true := by
  induction d with
  | init p =>
    exact ⟨.atom p, Multiset.mem_singleton_self _, hΓ _ (Multiset.mem_singleton_self _)⟩
  | cut A _ _ ih₁ ih₂ =>
    rcases ih₁ hΓ with ⟨B, hB, hvB⟩
    rcases Multiset.mem_cons.mp hB with rfl | hBΔ
    · exact ih₂ (fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hFΓ
        · exact hvB
        · exact hΓ F hFΓ)
    · exact ⟨B, hBΔ, hvB⟩
  | w Φ Ψ _ ih =>
    rcases ih (fun F hF ↦ hΓ F (Multiset.mem_add.mpr (Or.inl hF))) with ⟨B, hB, hvB⟩
    exact ⟨B, Multiset.mem_add.mpr (Or.inl hB), hvB⟩
  | @contr Γ' Φ' Δ' Ψ' _ ih =>
    have hprem : ∀ F ∈ Γ' + Φ' + Φ', eval v F = true := by
      intro F hF
      rcases Multiset.mem_add.mp hF with hF12 | hF2
      · exact hΓ F hF12
      · exact hΓ F (Multiset.mem_add.mpr (Or.inr hF2))
    rcases ih hprem with ⟨B, hB, hvB⟩
    rcases Multiset.mem_add.mp hB with hB12 | hB3
    · rcases Multiset.mem_add.mp hB12 with hB1 | hB1
      · exact ⟨B, Multiset.mem_add.mpr (Or.inl hB1), hvB⟩
      · exact ⟨B, Multiset.mem_add.mpr (Or.inl hB1), hvB⟩
    · exact ⟨B, Multiset.mem_add.mpr (Or.inr hB3), hvB⟩
  | topR => exact ⟨.top, Multiset.mem_singleton_self _, rfl⟩
  | botL =>
    have hbot := hΓ .bot (Multiset.mem_singleton_self _)
    simp only [eval, Bool.false_eq_true] at hbot
  | @andL Γ' Δ' A B _ ih =>
    have hand := hΓ (.and A B) (Multiset.mem_cons_self _ _)
    simp only [eval, Bool.and_eq_true] at hand
    exact ih (fun F hF ↦ by
      rcases Multiset.mem_cons.mp hF with rfl | hF'
      · exact hand.1
      · rcases Multiset.mem_cons.mp hF' with rfl | hFΓ
        · exact hand.2
        · exact hΓ F (Multiset.mem_cons_of_mem hFΓ))
  | @andR Γ' Δ' A B _ _ ih₁ ih₂ =>
    rcases ih₁ hΓ with ⟨X, hX, hvX⟩
    rcases Multiset.mem_cons.mp hX with hXA | hXΔ
    · subst hXA
      rcases ih₂ hΓ with ⟨Y, hY, hvY⟩
      rcases Multiset.mem_cons.mp hY with hYB | hYΔ
      · subst hYB
        exact ⟨.and X Y, Multiset.mem_cons_self _ _,
          by simp only [eval, hvX, hvY, Bool.and_self]⟩
      · exact ⟨Y, Multiset.mem_cons_of_mem hYΔ, hvY⟩
    · exact ⟨X, Multiset.mem_cons_of_mem hXΔ, hvX⟩
  | @orL Γ' Δ' A B _ _ ih₁ ih₂ =>
    have hor := hΓ (.or A B) (Multiset.mem_cons_self _ _)
    simp only [eval, Bool.or_eq_true] at hor
    rcases hor with hvA | hvB
    · exact ih₁ (fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hFΓ
        · exact hvA
        · exact hΓ F (Multiset.mem_cons_of_mem hFΓ))
    · exact ih₂ (fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hFΓ
        · exact hvB
        · exact hΓ F (Multiset.mem_cons_of_mem hFΓ))
  | @orR Γ' Δ' A B _ ih =>
    rcases ih hΓ with ⟨X, hX, hvX⟩
    rcases Multiset.mem_cons.mp hX with hXA | hX'
    · subst hXA
      exact ⟨.or X B, Multiset.mem_cons_self _ _, by simp only [eval, hvX, Bool.true_or]⟩
    · rcases Multiset.mem_cons.mp hX' with hXB | hXΔ
      · subst hXB
        exact ⟨.or A X, Multiset.mem_cons_self _ _, by simp only [eval, hvX, Bool.or_true]⟩
      · exact ⟨X, Multiset.mem_cons_of_mem hXΔ, hvX⟩
  | @impL Γ' Δ' A B _ _ ih₁ ih₂ =>
    have himp := hΓ (.imp A B) (Multiset.mem_cons_self _ _)
    simp only [eval, Bool.or_eq_true, Bool.not_eq_true'] at himp
    rcases himp with hvA | hvB
    · rcases ih₁ (fun F hF ↦ hΓ F (Multiset.mem_cons_of_mem hF)) with ⟨X, hX, hvX⟩
      rcases Multiset.mem_cons.mp hX with hXA | hXΔ
      · subst hXA; rw [hvA] at hvX; simp only [Bool.false_eq_true] at hvX
      · exact ⟨X, hXΔ, hvX⟩
    · exact ih₂ (fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hFΓ
        · exact hvB
        · exact hΓ F (Multiset.mem_cons_of_mem hFΓ))
  | @impR Γ' A B _ ih =>
    by_cases hvA : eval v A = true
    · rcases ih (fun F hF ↦ by
        rcases Multiset.mem_cons.mp hF with rfl | hFΓ
        · exact hvA
        · exact hΓ F hFΓ) with ⟨X, hX, hvX⟩
      rw [Multiset.mem_singleton.mp hX] at hvX
      exact ⟨.imp A B, Multiset.mem_singleton_self _, by simp only [eval, hvX, Bool.or_true]⟩
    · have hvAf : eval v A = false := Bool.eq_false_iff.mpr hvA
      exact ⟨.imp A B, Multiset.mem_singleton_self _, by simp only [eval, hvAf]; rfl⟩
  | @coimpL Δ' A B _ ih =>
    have hco := hΓ (.coimp A B) (Multiset.mem_singleton_self _)
    simp only [eval, Bool.and_eq_true, Bool.not_eq_true'] at hco
    rcases ih (fun F hF ↦ by rw [Multiset.mem_singleton.mp hF]; exact hco.1) with ⟨X, hX, hvX⟩
    rcases Multiset.mem_cons.mp hX with hXB | hXΔ
    · subst hXB; rw [hco.2] at hvX; simp only [Bool.false_eq_true] at hvX
    · exact ⟨X, hXΔ, hvX⟩
  | @coimpR Γ' Δ' A B _ _ ih₁ ih₂ =>
    rcases ih₁ hΓ with ⟨X, hX, hvX⟩
    rcases Multiset.mem_cons.mp hX with hXA | hXΔ
    · subst hXA
      by_cases hvB : eval v B = true
      · rcases ih₂ (fun F hF ↦ by
          rcases Multiset.mem_cons.mp hF with rfl | hFΓ
          · exact hvB
          · exact hΓ F hFΓ) with ⟨Y, hY, hvY⟩
        exact ⟨Y, Multiset.mem_cons_of_mem hY, hvY⟩
      · have hvBf : eval v B = false := Bool.eq_false_iff.mpr hvB
        exact ⟨.coimp X B, Multiset.mem_cons_self _ _, by simp only [eval, hvX, hvBf]; rfl⟩
    · exact ⟨X, Multiset.mem_cons_of_mem hXΔ, hvX⟩

/-- Consistency of `BiInt`: the empty sequent `∅ ⇒ ∅` is not provable. -/
theorem consistent : ¬ Provable (α := α) ⟨0, 0⟩ := by
  rw [provable_iff]
  rintro ⟨d⟩
  rcases sound d (fun _ ↦ false) (fun _ h ↦ (Multiset.notMem_zero _ h).elim) with ⟨B, hB, _⟩
  exact Multiset.notMem_zero B hB

/-- Every provable sequent in `BiInt` is non-empty (`Γ ≠ 0` or `Δ ≠ 0`). -/
theorem nonempty_of_proof {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) :
    Γ ≠ 0 ∨ Δ ≠ 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨rfl, rfl⟩
  exact consistent (provable_iff.mpr ⟨d⟩)

/-- Every provable sequent in `BiInt` contains an atomic formula or logical constant as a
subformula. -/
theorem exists_atomOrConst_subformula_of_proof {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) :
    ∃ x : Formula α, x.IsAtomOrConst ∧ (Sequent.mk Γ Δ).HasSubformula x := by
  rcases nonempty_of_proof d with hΓ | hΔ
  · obtain ⟨A, hA⟩ := Multiset.exists_mem_of_ne_zero hΓ
    obtain ⟨x, hx, hsub⟩ := A.exists_atomOrConst_subformula
    exact ⟨x, hx, Sequent.hasSubformula_iff.mpr (Or.inl ⟨A, hA, hsub⟩)⟩
  · obtain ⟨A, hA⟩ := Multiset.exists_mem_of_ne_zero hΔ
    obtain ⟨x, hx, hsub⟩ := A.exists_atomOrConst_subformula
    exact ⟨x, hx, Sequent.hasSubformula_iff.mpr (Or.inr ⟨A, hA, hsub⟩)⟩

end Semantics

namespace Proof

section DerivedStructural

/-- Weaken by adding a multiset on the left of the antecedent. -/
def wLeft {Γ Δ : Multiset (Formula α)} (Φ : Multiset (Formula α)) (d : Proof Γ Δ) :
    Proof (Φ + Γ) Δ :=
  (Proof.w Φ 0 d).cast (Multiset.add_comm Γ Φ) (Multiset.add_zero Δ)

/-- Weaken by adding a multiset on the left of the succedent. -/
def wRight {Γ Δ : Multiset (Formula α)} (Ψ : Multiset (Formula α)) (d : Proof Γ Δ) :
    Proof Γ (Ψ + Δ) :=
  (Proof.w 0 Ψ d).cast (Multiset.add_zero Γ) (Multiset.add_comm Δ Ψ)

/-- Weaken by prepending a single formula to the antecedent. -/
def wConsLeft {Γ Δ : Multiset (Formula α)} (A : Formula α) (d : Proof Γ Δ) :
    Proof (A ::ₘ Γ) Δ :=
  (d.wLeft {A}).cast (Multiset.singleton_add A Γ) rfl

/-- Weaken by prepending a single formula to the succedent. -/
def wConsRight {Γ Δ : Multiset (Formula α)} (A : Formula α) (d : Proof Γ Δ) :
    Proof Γ (A ::ₘ Δ) :=
  (d.wRight {A}).cast rfl (Multiset.singleton_add A Δ)

/-- `wLeft` preserves cut-freeness. -/
theorem isCutFree_wLeft {Γ Δ : Multiset (Formula α)} (Φ : Multiset (Formula α))
    {d : Proof Γ Δ} (h : d.IsCutFree) : (d.wLeft Φ).IsCutFree := by
  unfold wLeft; simpa only [isCutFree_cast, isCutFree_w] using h

/-- `wRight` preserves cut-freeness. -/
theorem isCutFree_wRight {Γ Δ : Multiset (Formula α)} (Ψ : Multiset (Formula α))
    {d : Proof Γ Δ} (h : d.IsCutFree) : (d.wRight Ψ).IsCutFree := by
  unfold wRight; simpa only [isCutFree_cast, isCutFree_w] using h

/-- `wConsLeft` preserves cut-freeness. -/
theorem isCutFree_wConsLeft {Γ Δ : Multiset (Formula α)} (A : Formula α)
    {d : Proof Γ Δ} (h : d.IsCutFree) : (d.wConsLeft A).IsCutFree := by
  unfold wConsLeft; rw [isCutFree_cast]; exact isCutFree_wLeft {A} h

/-- `wConsRight` preserves cut-freeness. -/
theorem isCutFree_wConsRight {Γ Δ : Multiset (Formula α)} (A : Formula α)
    {d : Proof Γ Δ} (h : d.IsCutFree) : (d.wConsRight A).IsCutFree := by
  unfold wConsRight; rw [isCutFree_cast]; exact isCutFree_wRight {A} h

/-- `wLeft` preserves local analyticity. -/
theorem isLocallyAnalytic_wLeft {Γ Δ : Multiset (Formula α)} (Φ : Multiset (Formula α))
    {d : Proof Γ Δ} (h : d.IsLocallyAnalytic) : (d.wLeft Φ).IsLocallyAnalytic := by
  unfold wLeft; simpa only [isLocallyAnalytic_cast, isLocallyAnalytic_w] using h

/-- `wRight` preserves local analyticity. -/
theorem isLocallyAnalytic_wRight {Γ Δ : Multiset (Formula α)} (Ψ : Multiset (Formula α))
    {d : Proof Γ Δ} (h : d.IsLocallyAnalytic) : (d.wRight Ψ).IsLocallyAnalytic := by
  unfold wRight; simpa only [isLocallyAnalytic_cast, isLocallyAnalytic_w] using h

/-- `wConsLeft` preserves local analyticity. -/
theorem isLocallyAnalytic_wConsLeft {Γ Δ : Multiset (Formula α)} (A : Formula α)
    {d : Proof Γ Δ} (h : d.IsLocallyAnalytic) : (d.wConsLeft A).IsLocallyAnalytic := by
  unfold wConsLeft; rw [isLocallyAnalytic_cast]; exact isLocallyAnalytic_wLeft {A} h

/-- `wConsRight` preserves local analyticity. -/
theorem isLocallyAnalytic_wConsRight {Γ Δ : Multiset (Formula α)} (A : Formula α)
    {d : Proof Γ Δ} (h : d.IsLocallyAnalytic) : (d.wConsRight A).IsLocallyAnalytic := by
  unfold wConsRight; rw [isLocallyAnalytic_cast]; exact isLocallyAnalytic_wRight {A} h

/-- `wLeft` preserves `AllNonAnalyticLt`. -/
theorem allNonAnalyticLt_wLeft {n : ℕ} {Γ Δ : Multiset (Formula α)} (Φ : Multiset (Formula α))
    {d : Proof Γ Δ} (h : d.AllNonAnalyticLt n) : (d.wLeft Φ).AllNonAnalyticLt n := by
  unfold wLeft; simpa only [allNonAnalyticLt_cast, allNonAnalyticLt_w] using h

/-- `wRight` preserves `AllNonAnalyticLt`. -/
theorem allNonAnalyticLt_wRight {n : ℕ} {Γ Δ : Multiset (Formula α)} (Ψ : Multiset (Formula α))
    {d : Proof Γ Δ} (h : d.AllNonAnalyticLt n) : (d.wRight Ψ).AllNonAnalyticLt n := by
  unfold wRight; simpa only [allNonAnalyticLt_cast, allNonAnalyticLt_w] using h

/-- `wConsLeft` preserves `AllNonAnalyticLt`. -/
theorem allNonAnalyticLt_wConsLeft {n : ℕ} {Γ Δ : Multiset (Formula α)} (A : Formula α)
    {d : Proof Γ Δ} (h : d.AllNonAnalyticLt n) : (d.wConsLeft A).AllNonAnalyticLt n := by
  unfold wConsLeft; rw [allNonAnalyticLt_cast]; exact allNonAnalyticLt_wLeft {A} h

/-- `wConsRight` preserves `AllNonAnalyticLt`. -/
theorem allNonAnalyticLt_wConsRight {n : ℕ} {Γ Δ : Multiset (Formula α)} (A : Formula α)
    {d : Proof Γ Δ} (h : d.AllNonAnalyticLt n) : (d.wConsRight A).AllNonAnalyticLt n := by
  unfold wConsRight; rw [allNonAnalyticLt_cast]; exact allNonAnalyticLt_wRight {A} h

/-- Contract a single duplicate formula in the antecedent. -/
def contrLeftOne {Γ Δ : Multiset (Formula α)} {A : Formula α}
    (d : Proof (A ::ₘ A ::ₘ Γ) Δ) : Proof (A ::ₘ Γ) Δ :=
  (Proof.contr (Γ := Γ) (Φ := {A}) (Δ := 0) (Ψ := Δ)
    (d.cast (by
      rw [← Multiset.singleton_add, ← Multiset.singleton_add,
        Multiset.add_comm {A} Γ, ← Multiset.add_assoc, Multiset.add_comm {A} Γ])
      (by simp only [Multiset.zero_add]))).cast
    (by rw [← Multiset.singleton_add, Multiset.add_comm])
    (by simp only [Multiset.zero_add])

/-- Contract a single duplicate formula in the succedent. -/
def contrRightOne {Γ Δ : Multiset (Formula α)} {A : Formula α}
    (d : Proof Γ (A ::ₘ A ::ₘ Δ)) : Proof Γ (A ::ₘ Δ) :=
  (Proof.contr (Γ := Γ) (Φ := 0) (Δ := {A}) (Ψ := Δ)
    (d.cast (by simp only [Multiset.add_zero])
      (by rw [← Multiset.singleton_add, ← Multiset.singleton_add, Multiset.add_assoc]))).cast
    (by simp only [Multiset.add_zero]) (by rw [← Multiset.singleton_add])

/-- Single left contraction preserves `IsCutFree`. -/
theorem isCutFree_contrLeftOne {Γ Δ : Multiset (Formula α)} {A : Formula α}
    {d : Proof (A ::ₘ A ::ₘ Γ) Δ} (h : d.IsCutFree) : d.contrLeftOne.IsCutFree := by
  unfold contrLeftOne
  simpa only [isCutFree_cast, isCutFree_contr] using h

/-- Single right contraction preserves `IsCutFree`. -/
theorem isCutFree_contrRightOne {Γ Δ : Multiset (Formula α)} {A : Formula α}
    {d : Proof Γ (A ::ₘ A ::ₘ Δ)} (h : d.IsCutFree) : d.contrRightOne.IsCutFree := by
  unfold contrRightOne
  simpa only [isCutFree_cast, isCutFree_contr] using h

/-- Single left contraction preserves `IsLocallyAnalytic`. -/
theorem isLocallyAnalytic_contrLeftOne {Γ Δ : Multiset (Formula α)} {A : Formula α}
    {d : Proof (A ::ₘ A ::ₘ Γ) Δ} (h : d.IsLocallyAnalytic) :
    d.contrLeftOne.IsLocallyAnalytic := by
  unfold contrLeftOne
  simpa only [isLocallyAnalytic_cast, isLocallyAnalytic_contr] using h

/-- Single right contraction preserves `IsLocallyAnalytic`. -/
theorem isLocallyAnalytic_contrRightOne {Γ Δ : Multiset (Formula α)} {A : Formula α}
    {d : Proof Γ (A ::ₘ A ::ₘ Δ)} (h : d.IsLocallyAnalytic) :
    d.contrRightOne.IsLocallyAnalytic := by
  unfold contrRightOne
  simpa only [isLocallyAnalytic_cast, isLocallyAnalytic_contr] using h

/-- Single left contraction preserves `AllNonAnalyticLt`. -/
theorem allNonAnalyticLt_contrLeftOne {n : ℕ} {Γ Δ : Multiset (Formula α)} {A : Formula α}
    {d : Proof (A ::ₘ A ::ₘ Γ) Δ} (h : d.AllNonAnalyticLt n) :
    d.contrLeftOne.AllNonAnalyticLt n := by
  unfold contrLeftOne
  simpa only [allNonAnalyticLt_cast, allNonAnalyticLt_contr] using h

/-- Single right contraction preserves `AllNonAnalyticLt`. -/
theorem allNonAnalyticLt_contrRightOne {n : ℕ} {Γ Δ : Multiset (Formula α)} {A : Formula α}
    {d : Proof Γ (A ::ₘ A ::ₘ Δ)} (h : d.AllNonAnalyticLt n) :
    d.contrRightOne.AllNonAnalyticLt n := by
  unfold contrRightOne
  simpa only [allNonAnalyticLt_cast, allNonAnalyticLt_contr] using h

/-- Single left contraction preserves cut-formulas. -/
theorem cutFormulas_contrLeftOne {Γ Δ : Multiset (Formula α)} {A : Formula α}
    (d : Proof (A ::ₘ A ::ₘ Γ) Δ) : d.contrLeftOne.cutFormulas = d.cutFormulas := by
  unfold contrLeftOne
  simp only [cutFormulas_cast, cutFormulas_contr]

/-- Single right contraction preserves cut-formulas. -/
theorem cutFormulas_contrRightOne {Γ Δ : Multiset (Formula α)} {A : Formula α}
    (d : Proof Γ (A ::ₘ A ::ₘ Δ)) : d.contrRightOne.cutFormulas = d.cutFormulas := by
  unfold contrRightOne
  simp only [cutFormulas_cast, cutFormulas_contr]

/-- Derived `cut*` rule (weakening followed by `cut`, Section 2 & Section 3):
from `Γ + Δ₁ ⇒ A, Φ + Ψ₁` and `Γ + Δ₂, A ⇒ Φ + Ψ₂`, infer `Γ + Δ₁ + Δ₂ ⇒ Φ + Ψ₁ + Ψ₂`. -/
def cutStar {Γ Δ₁ Δ₂ Φ Ψ₁ Ψ₂ : Multiset (Formula α)} (A : Formula α)
    (d₁ : Proof (Γ + Δ₁) (A ::ₘ (Φ + Ψ₁)))
    (d₂ : Proof (A ::ₘ (Γ + Δ₂)) (Φ + Ψ₂)) :
    Proof (Γ + Δ₁ + Δ₂) (Φ + Ψ₁ + Ψ₂) :=
  Proof.cut A
    ((Proof.w Δ₂ Ψ₂ d₁).cast rfl (by rw [Multiset.cons_add]))
    ((Proof.w Δ₁ Ψ₁ d₂).cast
      (by
        rw [Multiset.cons_add]
        congr 1
        rw [Multiset.add_assoc, Multiset.add_comm Δ₂ Δ₁, ← Multiset.add_assoc])
      (by rw [Multiset.add_assoc, Multiset.add_comm Ψ₂ Ψ₁, ← Multiset.add_assoc]))

/-- `AllNonAnalyticLt` for `cutStar`. -/
theorem allNonAnalyticLt_cutStar {n : ℕ} {Γ Δ₁ Δ₂ Φ Ψ₁ Ψ₂ : Multiset (Formula α)} {A : Formula α}
    {d₁ : Proof (Γ + Δ₁) (A ::ₘ (Φ + Ψ₁))} {d₂ : Proof (A ::ₘ (Γ + Δ₂)) (Φ + Ψ₂)}
    (hA : IsAnalyticCut A (Γ + Δ₁ + Δ₂) (Φ + Ψ₁ + Ψ₂) ∨ A.size < n)
    (h₁ : d₁.AllNonAnalyticLt n) (h₂ : d₂.AllNonAnalyticLt n) :
    (cutStar A d₁ d₂).AllNonAnalyticLt n := by
  unfold cutStar
  rw [allNonAnalyticLt_cut_iff]
  exact ⟨hA, by simpa only [allNonAnalyticLt_cast, allNonAnalyticLt_w] using h₁,
    by simpa only [allNonAnalyticLt_cast, allNonAnalyticLt_w] using h₂⟩

end DerivedStructural

section Duality

/-- The proof-level duality translation `(-)^♯` (Section 3, Remark):
transforms any `BiInt`-proof of `Γ ⇒ Δ` into a `BiInt`-proof of `Δ^♯ ⇒ Γ^♯`. -/
def dual {Γ Δ : Multiset (Formula α)} :
    Proof Γ Δ → Proof (Δ.map Formula.dual) (Γ.map Formula.dual)
  | .init p =>
    (Proof.init p).cast
      (show {.atom p} = ({Formula.atom p} : Multiset (Formula α)).map Formula.dual by
        simp only [Multiset.map_singleton, Formula.dual_atom])
      (show {.atom p} = ({Formula.atom p} : Multiset (Formula α)).map Formula.dual by
        simp only [Multiset.map_singleton, Formula.dual_atom])
  | .cut A d₁ d₂ =>
    Proof.cut A.dual
      (d₂.dual.cast rfl (Multiset.map_cons Formula.dual A _))
      (d₁.dual.cast (Multiset.map_cons Formula.dual A _) rfl)
  | .w Φ Ψ d =>
    (Proof.w (Ψ.map Formula.dual) (Φ.map Formula.dual) d.dual).cast
      (Multiset.map_add Formula.dual _ _).symm (Multiset.map_add Formula.dual _ _).symm
  | .contr (Γ := Γ') (Φ := Φ') (Δ := Δ') (Ψ := Ψ') d =>
    (Proof.contr (Γ := Ψ'.map Formula.dual) (Φ := Δ'.map Formula.dual)
        (Δ := Φ'.map Formula.dual) (Ψ := Γ'.map Formula.dual)
      (d.dual.cast
        (by
          simp only [Multiset.map_add]
          rw [Multiset.add_comm (Δ'.map Formula.dual + Δ'.map Formula.dual),
            ← Multiset.add_assoc])
        (by
          simp only [Multiset.map_add]
          rw [Multiset.add_assoc, Multiset.add_comm (Γ'.map Formula.dual)]))).cast
      (by simp only [Multiset.map_add, Multiset.add_comm])
      (by simp only [Multiset.map_add, Multiset.add_comm])
  | .topR =>
    Proof.botL.cast
      (show {.bot} = ({Formula.top} : Multiset (Formula α)).map Formula.dual by
        simp only [Multiset.map_singleton, Formula.dual_top])
      (Multiset.map_zero Formula.dual).symm
  | .botL =>
    Proof.topR.cast
      (Multiset.map_zero Formula.dual).symm
      (show {.top} = ({Formula.bot} : Multiset (Formula α)).map Formula.dual by
        simp only [Multiset.map_singleton, Formula.dual_bot])
  | .andL (Γ := Γ') (Δ := Δ') (A := A) (B := B) d =>
    (Proof.orR (Γ := Δ'.map Formula.dual) (Δ := Γ'.map Formula.dual)
      (A := A.dual) (B := B.dual)
      (d.dual.cast rfl (by simp only [Multiset.map_cons]))).cast
      rfl
      (show A.dual.or B.dual ::ₘ Γ'.map Formula.dual = (A.and B ::ₘ Γ').map Formula.dual by
        simp only [Multiset.map_cons, Formula.dual_and])
  | .andR (Γ := Γ') (Δ := Δ') (A := A) (B := B) d₁ d₂ =>
    (Proof.orL (Γ := Δ'.map Formula.dual) (Δ := Γ'.map Formula.dual)
      (A := A.dual) (B := B.dual)
      (d₁.dual.cast (Multiset.map_cons Formula.dual A Δ') rfl)
      (d₂.dual.cast (Multiset.map_cons Formula.dual B Δ') rfl)).cast
      (show A.dual.or B.dual ::ₘ Δ'.map Formula.dual = (A.and B ::ₘ Δ').map Formula.dual by
        simp only [Multiset.map_cons, Formula.dual_and])
      rfl
  | .orL (Γ := Γ') (Δ := Δ') (A := A) (B := B) d₁ d₂ =>
    (Proof.andR (Γ := Δ'.map Formula.dual) (Δ := Γ'.map Formula.dual)
      (A := A.dual) (B := B.dual)
      (d₁.dual.cast rfl (Multiset.map_cons Formula.dual A Γ'))
      (d₂.dual.cast rfl (Multiset.map_cons Formula.dual B Γ'))).cast
      rfl
      (show A.dual.and B.dual ::ₘ Γ'.map Formula.dual = (A.or B ::ₘ Γ').map Formula.dual by
        simp only [Multiset.map_cons, Formula.dual_or])
  | .orR (Γ := Γ') (Δ := Δ') (A := A) (B := B) d =>
    (Proof.andL (Γ := Δ'.map Formula.dual) (Δ := Γ'.map Formula.dual)
      (A := A.dual) (B := B.dual)
      (d.dual.cast (by simp only [Multiset.map_cons]) rfl)).cast
      (show A.dual.and B.dual ::ₘ Δ'.map Formula.dual = (A.or B ::ₘ Δ').map Formula.dual by
        simp only [Multiset.map_cons, Formula.dual_or])
      rfl
  | .impL (Γ := Γ') (Δ := Δ') (A := A) (B := B) d₁ d₂ =>
    (Proof.coimpR (Γ := Δ'.map Formula.dual) (Δ := Γ'.map Formula.dual)
      (A := B.dual) (B := A.dual)
      (d₂.dual.cast rfl (Multiset.map_cons Formula.dual B Γ'))
      (d₁.dual.cast (Multiset.map_cons Formula.dual A Δ') rfl)).cast
      rfl
      (show B.dual.coimp A.dual ::ₘ Γ'.map Formula.dual = (A.imp B ::ₘ Γ').map Formula.dual by
        simp only [Multiset.map_cons, Formula.dual_imp])
  | .impR (Γ := Γ') (A := A) (B := B) d =>
    (Proof.coimpL (Δ := Γ'.map Formula.dual) (A := B.dual) (B := A.dual)
      (d.dual.cast (Multiset.map_singleton Formula.dual B)
        (Multiset.map_cons Formula.dual A Γ'))).cast
      (show {B.dual.coimp A.dual} = ({A.imp B} : Multiset (Formula α)).map Formula.dual by
        simp only [Multiset.map_singleton, Formula.dual_imp])
      rfl
  | .coimpL (Δ := Δ') (A := A) (B := B) d =>
    (Proof.impR (Γ := Δ'.map Formula.dual) (A := B.dual) (B := A.dual)
      (d.dual.cast (Multiset.map_cons Formula.dual B Δ')
        (Multiset.map_singleton Formula.dual A))).cast
      rfl
      (show {B.dual.imp A.dual} = ({A.coimp B} : Multiset (Formula α)).map Formula.dual by
        simp only [Multiset.map_singleton, Formula.dual_coimp])
  | .coimpR (Γ := Γ') (Δ := Δ') (A := A) (B := B) d₁ d₂ =>
    (Proof.impL (Γ := Δ'.map Formula.dual) (Δ := Γ'.map Formula.dual)
      (A := B.dual) (B := A.dual)
      (d₂.dual.cast rfl (Multiset.map_cons Formula.dual B Γ'))
      (d₁.dual.cast (Multiset.map_cons Formula.dual A Δ') rfl)).cast
      (show B.dual.imp A.dual ::ₘ Δ'.map Formula.dual = (A.coimp B ::ₘ Δ').map Formula.dual by
        simp only [Multiset.map_cons, Formula.dual_coimp])
      rfl

/-- Duality preserves cut-freeness. -/
theorem isCutFree_dual {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) :
    d.dual.IsCutFree ↔ d.IsCutFree := by
  induction d with
  | init _ => simp only [dual, isCutFree_cast, isCutFree_init]
  | topR => simp only [dual, isCutFree_cast, isCutFree_botL, isCutFree_topR]
  | botL => simp only [dual, isCutFree_cast, isCutFree_topR, isCutFree_botL]
  | cut _ _ _ _ _ => simp only [dual, isCutFree_cut]
  | w _ _ _ ih => simpa only [dual, isCutFree_cast, isCutFree_w] using ih
  | contr _ ih => simpa only [dual, isCutFree_cast, isCutFree_contr] using ih
  | andL _ ih => simpa only [dual, isCutFree_cast, isCutFree_orR, isCutFree_andL] using ih
  | orR _ ih => simpa only [dual, isCutFree_cast, isCutFree_andL, isCutFree_orR] using ih
  | impR _ ih => simpa only [dual, isCutFree_cast, isCutFree_coimpL, isCutFree_impR] using ih
  | coimpL _ ih => simpa only [dual, isCutFree_cast, isCutFree_impR, isCutFree_coimpL] using ih
  | andR _ _ ih₁ ih₂ =>
    simpa only [dual, isCutFree_cast, isCutFree_orL, isCutFree_andR] using and_congr ih₁ ih₂
  | orL _ _ ih₁ ih₂ =>
    simpa only [dual, isCutFree_cast, isCutFree_andR, isCutFree_orL] using and_congr ih₁ ih₂
  | impL _ _ ih₁ ih₂ =>
    simpa only [dual, isCutFree_cast, isCutFree_coimpR, isCutFree_impL, and_comm]
      using and_congr ih₂ ih₁
  | coimpR _ _ ih₁ ih₂ =>
    simpa only [dual, isCutFree_cast, isCutFree_impL, isCutFree_coimpR, and_comm]
      using and_congr ih₂ ih₁

/-- Duality preserves local analyticity. -/
theorem isLocallyAnalytic_dual {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) :
    d.dual.IsLocallyAnalytic ↔ d.IsLocallyAnalytic := by
  induction d with
  | init _ => simp only [dual, isLocallyAnalytic_cast, isLocallyAnalytic_init]
  | topR => simp only [dual, isLocallyAnalytic_cast, isLocallyAnalytic_botL, isLocallyAnalytic_topR]
  | botL => simp only [dual, isLocallyAnalytic_cast, isLocallyAnalytic_topR, isLocallyAnalytic_botL]
  | @cut Γ' Δ' A _ _ ih₁ ih₂ =>
    simp only [dual, isLocallyAnalytic_cut_iff, isLocallyAnalytic_cast, isAnalyticCut_iff]
    have hsub :
        (Sequent.mk (Δ'.map Formula.dual) (Γ'.map Formula.dual)).HasSubformula A.dual ↔
          (Sequent.mk Γ' Δ').HasSubformula A :=
      Sequent.hasSubformula_dual_iff (s := ⟨Γ', Δ'⟩)
    rw [hsub, ih₁, ih₂]
    tauto
  | w _ _ _ ih => simpa only [dual, isLocallyAnalytic_cast, isLocallyAnalytic_w] using ih
  | contr _ ih => simpa only [dual, isLocallyAnalytic_cast, isLocallyAnalytic_contr] using ih
  | andL _ ih =>
    simpa only [dual, isLocallyAnalytic_cast, isLocallyAnalytic_orR, isLocallyAnalytic_andL]
      using ih
  | orR _ ih =>
    simpa only [dual, isLocallyAnalytic_cast, isLocallyAnalytic_andL, isLocallyAnalytic_orR]
      using ih
  | impR _ ih =>
    simpa only [dual, isLocallyAnalytic_cast, isLocallyAnalytic_coimpL, isLocallyAnalytic_impR]
      using ih
  | coimpL _ ih =>
    simpa only [dual, isLocallyAnalytic_cast, isLocallyAnalytic_impR, isLocallyAnalytic_coimpL]
      using ih
  | andR _ _ ih₁ ih₂ =>
    simpa only [dual, isLocallyAnalytic_cast, isLocallyAnalytic_orL, isLocallyAnalytic_andR]
      using and_congr ih₁ ih₂
  | orL _ _ ih₁ ih₂ =>
    simpa only [dual, isLocallyAnalytic_cast, isLocallyAnalytic_andR, isLocallyAnalytic_orL]
      using and_congr ih₁ ih₂
  | impL _ _ ih₁ ih₂ =>
    simpa only [dual, isLocallyAnalytic_cast, isLocallyAnalytic_coimpR, isLocallyAnalytic_impL,
      and_comm] using and_congr ih₂ ih₁
  | coimpR _ _ ih₁ ih₂ =>
    simpa only [dual, isLocallyAnalytic_cast, isLocallyAnalytic_impL, isLocallyAnalytic_coimpR,
      and_comm] using and_congr ih₂ ih₁

/-- Duality preserves `AllNonAnalyticLt`. -/
theorem allNonAnalyticLt_dual {n : ℕ} {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) :
    d.dual.AllNonAnalyticLt n ↔ d.AllNonAnalyticLt n := by
  induction d with
  | init _ => simp only [dual, allNonAnalyticLt_cast, allNonAnalyticLt_init]
  | topR => simp only [dual, allNonAnalyticLt_cast, allNonAnalyticLt_botL, allNonAnalyticLt_topR]
  | botL => simp only [dual, allNonAnalyticLt_cast, allNonAnalyticLt_topR, allNonAnalyticLt_botL]
  | @cut Γ' Δ' A _ _ ih₁ ih₂ =>
    simp only [dual, allNonAnalyticLt_cut_iff, allNonAnalyticLt_cast, isAnalyticCut_iff,
      Formula.size_dual]
    have hsub :
        (Sequent.mk (Δ'.map Formula.dual) (Γ'.map Formula.dual)).HasSubformula A.dual ↔
          (Sequent.mk Γ' Δ').HasSubformula A :=
      Sequent.hasSubformula_dual_iff (s := ⟨Γ', Δ'⟩)
    rw [hsub, ih₁, ih₂]
    tauto
  | w _ _ _ ih => simpa only [dual, allNonAnalyticLt_cast, allNonAnalyticLt_w] using ih
  | contr _ ih => simpa only [dual, allNonAnalyticLt_cast, allNonAnalyticLt_contr] using ih
  | andL _ ih =>
    simpa only [dual, allNonAnalyticLt_cast, allNonAnalyticLt_orR, allNonAnalyticLt_andL] using ih
  | orR _ ih =>
    simpa only [dual, allNonAnalyticLt_cast, allNonAnalyticLt_andL, allNonAnalyticLt_orR] using ih
  | impR _ ih =>
    simpa only [dual, allNonAnalyticLt_cast, allNonAnalyticLt_coimpL, allNonAnalyticLt_impR]
      using ih
  | coimpL _ ih =>
    simpa only [dual, allNonAnalyticLt_cast, allNonAnalyticLt_impR, allNonAnalyticLt_coimpL]
      using ih
  | andR _ _ ih₁ ih₂ =>
    simpa only [dual, allNonAnalyticLt_cast, allNonAnalyticLt_orL, allNonAnalyticLt_andR]
      using and_congr ih₁ ih₂
  | orL _ _ ih₁ ih₂ =>
    simpa only [dual, allNonAnalyticLt_cast, allNonAnalyticLt_andR, allNonAnalyticLt_orL]
      using and_congr ih₁ ih₂
  | impL _ _ ih₁ ih₂ =>
    simpa only [dual, allNonAnalyticLt_cast, allNonAnalyticLt_coimpR, allNonAnalyticLt_impL,
      and_comm] using and_congr ih₂ ih₁
  | coimpR _ _ ih₁ ih₂ =>
    simpa only [dual, allNonAnalyticLt_cast, allNonAnalyticLt_impL, allNonAnalyticLt_coimpR,
      and_comm] using and_congr ih₂ ih₁

/-- Duality maps the multiset of cut-formulas by `Formula.dual`. -/
@[simp]
theorem cutFormulas_dual {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) :
    d.dual.cutFormulas = d.cutFormulas.map Formula.dual := by
  induction d with
  | init _ =>
    simp only [dual, cutFormulas_cast, cutFormulas_init, Multiset.map_zero]
  | topR =>
    rw [dual, cutFormulas_cast, cutFormulas_botL, cutFormulas_topR, Multiset.map_zero]
  | botL =>
    rw [dual, cutFormulas_cast, cutFormulas_topR, cutFormulas_botL, Multiset.map_zero]
  | cut A _ _ ih₁ ih₂ =>
    simp only [dual, cutFormulas_cut, cutFormulas_cast, ih₁, ih₂, Multiset.map_cons,
      Multiset.map_add, Multiset.add_comm]
  | w _ _ _ ih | contr _ ih | andL _ ih | orR _ ih | impR _ ih | coimpL _ ih =>
    simpa only [dual, cutFormulas_cast, cutFormulas_w, cutFormulas_contr, cutFormulas_andL,
      cutFormulas_orR, cutFormulas_impR, cutFormulas_coimpL] using ih
  | andR _ _ ih₁ ih₂ | orL _ _ ih₁ ih₂ =>
    simp only [dual, cutFormulas_cast, cutFormulas_andR, cutFormulas_orL, ih₁, ih₂,
      Multiset.map_add]
  | impL _ _ ih₁ ih₂ | coimpR _ _ ih₁ ih₂ =>
    simp only [dual, cutFormulas_cast, cutFormulas_impL, cutFormulas_coimpR, ih₁, ih₂,
      Multiset.map_add, Multiset.add_comm]

/-- Mapping `Formula.dual` twice over a multiset is the identity. -/
theorem map_dual_dual (M : Multiset (Formula α)) :
    (M.map Formula.dual).map Formula.dual = M := by
  simp only [Multiset.map_map, Function.comp_def, Formula.dual_dual, Multiset.map_id']

end Duality

section AxiomExpansion

/-- Completeness of atomic axioms (Lemma `lem:genaxioms`): for every formula `A`,
the sequent `A ⇒ A` has a cut-free `BiInt`-proof. -/
def genAxiom : (A : Formula α) → Proof {A} {A}
  | .atom p => Proof.init p
  | .top =>
    (Proof.w {.top} 0 Proof.topR).cast (by simp only [Multiset.zero_add])
      (by simp only [Multiset.add_zero])
  | .bot =>
    (Proof.w 0 {.bot} Proof.botL).cast (by simp only [Multiset.add_zero])
      (by simp only [Multiset.zero_add])
  | .and A B =>
    Proof.andL (Proof.andR
      ((genAxiom A).wConsLeft B |>.cast (Multiset.cons_swap B A 0) rfl)
      ((genAxiom B).wConsLeft A))
  | .or A B =>
    Proof.orR (Proof.orL
      ((genAxiom A).wConsRight B |>.cast rfl (Multiset.cons_swap B A 0))
      ((genAxiom B).wConsRight A))
  | .imp A B =>
    Proof.impR ((Proof.impL
      ((genAxiom A).wConsRight B |>.cast rfl (Multiset.cons_swap B A 0))
      ((genAxiom B).wConsLeft A |>.cast (Multiset.cons_swap A B 0) rfl)).cast
      (Multiset.cons_swap (.imp A B) A 0) rfl)
  | .coimp A B =>
    Proof.coimpL ((Proof.coimpR
      ((genAxiom A).wConsRight B |>.cast rfl (Multiset.cons_swap B A 0))
      ((genAxiom B).wConsLeft A |>.cast (Multiset.cons_swap A B 0) rfl)).cast
      rfl (Multiset.cons_swap (.coimp A B) B 0))

/-- The proof constructed by `genAxiom A` is cut-free (Lemma `lem:genaxioms`). -/
theorem genAxiom_isCutFree (A : Formula α) : (genAxiom A).IsCutFree := by
  induction A with
  | atom _ => exact isCutFree_init _
  | top => simp only [genAxiom, isCutFree_cast, isCutFree_w, isCutFree_topR]
  | bot => simp only [genAxiom, isCutFree_cast, isCutFree_w, isCutFree_botL]
  | and _ _ ihA ihB =>
    simp only [genAxiom, isCutFree_andL, isCutFree_andR, isCutFree_cast]
    exact ⟨isCutFree_wConsLeft _ ihA, isCutFree_wConsLeft _ ihB⟩
  | or _ _ ihA ihB =>
    simp only [genAxiom, isCutFree_orR, isCutFree_orL, isCutFree_cast]
    exact ⟨isCutFree_wConsRight _ ihA, isCutFree_wConsRight _ ihB⟩
  | imp _ _ ihA ihB =>
    simp only [genAxiom, isCutFree_impR, isCutFree_cast, isCutFree_impL]
    exact ⟨isCutFree_wConsRight _ ihA, isCutFree_wConsLeft _ ihB⟩
  | coimp _ _ ihA ihB =>
    simp only [genAxiom, isCutFree_coimpL, isCutFree_cast, isCutFree_coimpR]
    exact ⟨isCutFree_wConsRight _ ihA, isCutFree_wConsLeft _ ihB⟩

/-- Any sequent `Γ ⇒ Δ` sharing a common formula `A ∈ Γ` and `A ∈ Δ` has a cut-free proof. -/
theorem exists_cutFree_of_mem_both {A : Formula α} {Γ Δ : Multiset (Formula α)}
    (hΓ : A ∈ Γ) (hΔ : A ∈ Δ) : ∃ d : Proof Γ Δ, d.IsCutFree := by
  obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hΓ
  obtain ⟨Δ', rfl⟩ := Multiset.exists_cons_of_mem hΔ
  refine ⟨(Proof.w Γ' Δ' (genAxiom A)).cast
    (Multiset.singleton_add A Γ') (Multiset.singleton_add A Δ'), ?_⟩
  rw [isCutFree_cast, isCutFree_w]
  exact genAxiom_isCutFree A

end AxiomExpansion

section AtomicSubstitution

/-- Replace every occurrence of atomic proposition `p` in a `BiInt`-proof by a formula `x`,
preserving local analyticity (Section 3.1, atomic cut case). -/
def substAtom [DecidableEq α] (p : α) (x : Formula α)
    {Γ Δ : Multiset (Formula α)} :
    Proof Γ Δ →
      Proof (Γ.map (fun F : Formula α ↦ F.substAtom p x))
        (Δ.map (fun F : Formula α ↦ F.substAtom p x))
  | .init q =>
    (genAxiom ((Formula.atom q).substAtom p x)).cast
      (Multiset.map_singleton (fun F : Formula α ↦ F.substAtom p x) (.atom q)).symm
      (Multiset.map_singleton (fun F : Formula α ↦ F.substAtom p x) (.atom q)).symm
  | .cut A d₁ d₂ =>
    Proof.cut (A.substAtom p x)
      ((d₁.substAtom p x).cast rfl
        (Multiset.map_cons (fun F : Formula α ↦ F.substAtom p x) A _))
      ((d₂.substAtom p x).cast
        (Multiset.map_cons (fun F : Formula α ↦ F.substAtom p x) A _) rfl)
  | .w Φ Ψ d =>
    (Proof.w (Φ.map (fun F : Formula α ↦ F.substAtom p x))
      (Ψ.map (fun F : Formula α ↦ F.substAtom p x))
      (d.substAtom p x)).cast
      (Multiset.map_add (fun F : Formula α ↦ F.substAtom p x) _ _).symm
      (Multiset.map_add (fun F : Formula α ↦ F.substAtom p x) _ _).symm
  | .contr (Γ := Γ') (Φ := Φ') (Δ := Δ') (Ψ := Ψ') d =>
    (Proof.contr
      (Γ := Γ'.map (fun F : Formula α ↦ F.substAtom p x))
      (Φ := Φ'.map (fun F : Formula α ↦ F.substAtom p x))
      (Δ := Δ'.map (fun F : Formula α ↦ F.substAtom p x))
      (Ψ := Ψ'.map (fun F : Formula α ↦ F.substAtom p x))
      ((d.substAtom p x).cast
        (by simp only [Multiset.map_add]) (by simp only [Multiset.map_add]))).cast
      (Multiset.map_add (fun F : Formula α ↦ F.substAtom p x) _ _).symm
      (Multiset.map_add (fun F : Formula α ↦ F.substAtom p x) _ _).symm
  | .topR =>
    Proof.topR.cast (Multiset.map_zero (fun F : Formula α ↦ F.substAtom p x)).symm
      (show {Formula.top} = ({Formula.top} : Multiset (Formula α)).map
          (fun F : Formula α ↦ F.substAtom p x) by
        simp only [Multiset.map_singleton, Formula.substAtom_top])
  | .botL =>
    Proof.botL.cast
      (show {Formula.bot} = ({Formula.bot} : Multiset (Formula α)).map
          (fun F : Formula α ↦ F.substAtom p x) by
        simp only [Multiset.map_singleton, Formula.substAtom_bot])
      (Multiset.map_zero (fun F : Formula α ↦ F.substAtom p x)).symm
  | .andL (Γ := Γ') (Δ := Δ') (A := A) (B := B) d =>
    (Proof.andL (Γ := Γ'.map (fun F : Formula α ↦ F.substAtom p x))
      (Δ := Δ'.map (fun F : Formula α ↦ F.substAtom p x))
      (A := A.substAtom p x) (B := B.substAtom p x)
      ((d.substAtom p x).cast (by simp only [Multiset.map_cons]) rfl)).cast
      (show (A.substAtom p x).and (B.substAtom p x) ::ₘ
          Γ'.map (fun F : Formula α ↦ F.substAtom p x) =
          (A.and B ::ₘ Γ').map (fun F : Formula α ↦ F.substAtom p x) by
        simp only [Multiset.map_cons, Formula.substAtom_and])
      rfl
  | .andR (Γ := Γ') (Δ := Δ') (A := A) (B := B) d₁ d₂ =>
    (Proof.andR (Γ := Γ'.map (fun F : Formula α ↦ F.substAtom p x))
      (Δ := Δ'.map (fun F : Formula α ↦ F.substAtom p x))
      (A := A.substAtom p x) (B := B.substAtom p x)
      ((d₁.substAtom p x).cast rfl
        (Multiset.map_cons (fun F : Formula α ↦ F.substAtom p x) A Δ'))
      ((d₂.substAtom p x).cast rfl
        (Multiset.map_cons (fun F : Formula α ↦ F.substAtom p x) B Δ'))).cast
      rfl
      (show (A.substAtom p x).and (B.substAtom p x) ::ₘ
          Δ'.map (fun F : Formula α ↦ F.substAtom p x) =
          (A.and B ::ₘ Δ').map (fun F : Formula α ↦ F.substAtom p x) by
        simp only [Multiset.map_cons, Formula.substAtom_and])
  | .orL (Γ := Γ') (Δ := Δ') (A := A) (B := B) d₁ d₂ =>
    (Proof.orL (Γ := Γ'.map (fun F : Formula α ↦ F.substAtom p x))
      (Δ := Δ'.map (fun F : Formula α ↦ F.substAtom p x))
      (A := A.substAtom p x) (B := B.substAtom p x)
      ((d₁.substAtom p x).cast
        (Multiset.map_cons (fun F : Formula α ↦ F.substAtom p x) A Γ') rfl)
      ((d₂.substAtom p x).cast
        (Multiset.map_cons (fun F : Formula α ↦ F.substAtom p x) B Γ') rfl)).cast
      (show (A.substAtom p x).or (B.substAtom p x) ::ₘ
          Γ'.map (fun F : Formula α ↦ F.substAtom p x) =
          (A.or B ::ₘ Γ').map (fun F : Formula α ↦ F.substAtom p x) by
        simp only [Multiset.map_cons, Formula.substAtom_or])
      rfl
  | .orR (Γ := Γ') (Δ := Δ') (A := A) (B := B) d =>
    (Proof.orR (Γ := Γ'.map (fun F : Formula α ↦ F.substAtom p x))
      (Δ := Δ'.map (fun F : Formula α ↦ F.substAtom p x))
      (A := A.substAtom p x) (B := B.substAtom p x)
      ((d.substAtom p x).cast rfl (by simp only [Multiset.map_cons]))).cast
      rfl
      (show (A.substAtom p x).or (B.substAtom p x) ::ₘ
          Δ'.map (fun F : Formula α ↦ F.substAtom p x) =
          (A.or B ::ₘ Δ').map (fun F : Formula α ↦ F.substAtom p x) by
        simp only [Multiset.map_cons, Formula.substAtom_or])
  | .impL (Γ := Γ') (Δ := Δ') (A := A) (B := B) d₁ d₂ =>
    (Proof.impL (Γ := Γ'.map (fun F : Formula α ↦ F.substAtom p x))
      (Δ := Δ'.map (fun F : Formula α ↦ F.substAtom p x))
      (A := A.substAtom p x) (B := B.substAtom p x)
      ((d₁.substAtom p x).cast rfl
        (Multiset.map_cons (fun F : Formula α ↦ F.substAtom p x) A Δ'))
      ((d₂.substAtom p x).cast
        (Multiset.map_cons (fun F : Formula α ↦ F.substAtom p x) B Γ') rfl)).cast
      (show (A.substAtom p x).imp (B.substAtom p x) ::ₘ
          Γ'.map (fun F : Formula α ↦ F.substAtom p x) =
          (A.imp B ::ₘ Γ').map (fun F : Formula α ↦ F.substAtom p x) by
        simp only [Multiset.map_cons, Formula.substAtom_imp])
      rfl
  | .impR (Γ := Γ') (A := A) (B := B) d =>
    (Proof.impR (Γ := Γ'.map (fun F : Formula α ↦ F.substAtom p x))
      (A := A.substAtom p x) (B := B.substAtom p x)
      ((d.substAtom p x).cast
        (Multiset.map_cons (fun F : Formula α ↦ F.substAtom p x) A Γ')
        (Multiset.map_singleton (fun F : Formula α ↦ F.substAtom p x) B))).cast
      rfl
      (show {(A.substAtom p x).imp (B.substAtom p x)} =
          ({A.imp B} : Multiset (Formula α)).map (fun F : Formula α ↦ F.substAtom p x) by
        simp only [Multiset.map_singleton, Formula.substAtom_imp])
  | .coimpL (Δ := Δ') (A := A) (B := B) d =>
    (Proof.coimpL (Δ := Δ'.map (fun F : Formula α ↦ F.substAtom p x))
      (A := A.substAtom p x) (B := B.substAtom p x)
      ((d.substAtom p x).cast
        (Multiset.map_singleton (fun F : Formula α ↦ F.substAtom p x) A)
        (Multiset.map_cons (fun F : Formula α ↦ F.substAtom p x) B Δ'))).cast
      (show {(A.substAtom p x).coimp (B.substAtom p x)} =
          ({A.coimp B} : Multiset (Formula α)).map (fun F : Formula α ↦ F.substAtom p x) by
        simp only [Multiset.map_singleton, Formula.substAtom_coimp])
      rfl
  | .coimpR (Γ := Γ') (Δ := Δ') (A := A) (B := B) d₁ d₂ =>
    (Proof.coimpR (Γ := Γ'.map (fun F : Formula α ↦ F.substAtom p x))
      (Δ := Δ'.map (fun F : Formula α ↦ F.substAtom p x))
      (A := A.substAtom p x) (B := B.substAtom p x)
      ((d₁.substAtom p x).cast rfl
        (Multiset.map_cons (fun F : Formula α ↦ F.substAtom p x) A Δ'))
      ((d₂.substAtom p x).cast
        (Multiset.map_cons (fun F : Formula α ↦ F.substAtom p x) B Γ') rfl)).cast
      rfl
      (show (A.substAtom p x).coimp (B.substAtom p x) ::ₘ
          Δ'.map (fun F : Formula α ↦ F.substAtom p x) =
          (A.coimp B ::ₘ Δ').map (fun F : Formula α ↦ F.substAtom p x) by
        simp only [Multiset.map_cons, Formula.substAtom_coimp])

/-- Atomic substitution preserves local analyticity. -/
theorem isLocallyAnalytic_substAtom [DecidableEq α] (p : α) (x : Formula α)
    {Γ Δ : Multiset (Formula α)} {d : Proof Γ Δ} (hla : d.IsLocallyAnalytic) :
    (d.substAtom p x).IsLocallyAnalytic := by
  induction d with
  | init q =>
    rw [substAtom, isLocallyAnalytic_cast]
    exact (genAxiom_isCutFree _).isLocallyAnalytic
  | cut A _ _ ih₁ ih₂ =>
    rw [isLocallyAnalytic_cut_iff] at hla
    rcases hla with ⟨hanal, hla₁, hla₂⟩
    rw [substAtom, isLocallyAnalytic_cut_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [isAnalyticCut_iff, Sequent.hasSubformula_iff] at hanal ⊢
      rcases hanal with ⟨B, hB, hAB⟩ | ⟨B, hB, hAB⟩
      · exact Or.inl ⟨B.substAtom p x, Multiset.mem_map_of_mem _ hB, hAB.substAtom p x⟩
      · exact Or.inr ⟨B.substAtom p x, Multiset.mem_map_of_mem _ hB, hAB.substAtom p x⟩
    · simpa only [isLocallyAnalytic_cast] using ih₁ hla₁
    · simpa only [isLocallyAnalytic_cast] using ih₂ hla₂
  | w _ _ _ ih =>
    rw [isLocallyAnalytic_w] at hla
    simpa only [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_w] using ih hla
  | contr _ ih =>
    rw [isLocallyAnalytic_contr] at hla
    simpa only [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_contr] using ih hla
  | topR => simp only [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_topR]
  | botL => simp only [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_botL]
  | andL _ ih =>
    rw [isLocallyAnalytic_andL] at hla
    simpa only [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_andL] using ih hla
  | orR _ ih =>
    rw [isLocallyAnalytic_orR] at hla
    simpa only [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_orR] using ih hla
  | impR _ ih =>
    rw [isLocallyAnalytic_impR] at hla
    simpa only [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_impR] using ih hla
  | coimpL _ ih =>
    rw [isLocallyAnalytic_coimpL] at hla
    simpa only [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_coimpL] using ih hla
  | andR _ _ ih₁ ih₂ =>
    rw [isLocallyAnalytic_andR] at hla
    rw [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_andR]
    exact ⟨by rw [isLocallyAnalytic_cast]; exact ih₁ hla.1,
      by rw [isLocallyAnalytic_cast]; exact ih₂ hla.2⟩
  | orL _ _ ih₁ ih₂ =>
    rw [isLocallyAnalytic_orL] at hla
    rw [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_orL]
    exact ⟨by rw [isLocallyAnalytic_cast]; exact ih₁ hla.1,
      by rw [isLocallyAnalytic_cast]; exact ih₂ hla.2⟩
  | impL _ _ ih₁ ih₂ =>
    rw [isLocallyAnalytic_impL] at hla
    rw [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_impL]
    exact ⟨by rw [isLocallyAnalytic_cast]; exact ih₁ hla.1,
      by rw [isLocallyAnalytic_cast]; exact ih₂ hla.2⟩
  | coimpR _ _ ih₁ ih₂ =>
    rw [isLocallyAnalytic_coimpR] at hla
    rw [substAtom, isLocallyAnalytic_cast, isLocallyAnalytic_coimpR]
    exact ⟨by rw [isLocallyAnalytic_cast]; exact ih₁ hla.1,
      by rw [isLocallyAnalytic_cast]; exact ih₂ hla.2⟩

end AtomicSubstitution

section PrincipalReductions

/-- Principal cut reduction for `∧` (Section 4): replaces a principal cut on `A ∧ B`
with cuts on `A` and `B`. -/
def principalCutAnd {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (dA : Proof Γ (A ::ₘ Δ)) (dB : Proof Γ (B ::ₘ Δ)) (dAB : Proof (A ::ₘ B ::ₘ Γ) Δ) :
    Proof Γ Δ :=
  Proof.cut A dA
    (Proof.cut B (dB.wConsLeft A) (dAB.cast (Multiset.cons_swap A B Γ) rfl))

/-- Principal cut reduction for `∨` (Section 4): replaces a principal cut on `A ∨ B`
with cuts on `A` and `B`. -/
def principalCutOr {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (dAB : Proof Γ (A ::ₘ B ::ₘ Δ)) (dA : Proof (A ::ₘ Γ) Δ) (dB : Proof (B ::ₘ Γ) Δ) :
    Proof Γ Δ :=
  Proof.cut A
    (Proof.cut B (dAB.cast rfl (Multiset.cons_swap A B Δ)) (dB.wConsRight A))
    dA

/-- Principal cut reduction for `⊃` (Section 2 & Section 4): replaces a principal cut on `A ⊃ B`
with cuts on `A` and `B`. -/
def principalCutImp {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (dR : Proof (A ::ₘ Γ) {B}) (dL₁ : Proof Γ (A ::ₘ Δ)) (dL₂ : Proof (B ::ₘ Γ) Δ) :
    Proof Γ Δ :=
  Proof.cut B
    (Proof.cut A ((dL₁.wConsRight B).cast rfl (Multiset.cons_swap B A Δ))
      ((Proof.w 0 Δ dR).cast (Multiset.add_zero _) (Multiset.singleton_add B Δ)))
    dL₂

/-- Principal cut reduction for `≺` (Section 4, lines 1110–1139): replaces a principal cut on
`A ≺ B` with cuts on `A` and `B`. -/
def principalCutCoimp {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (dR₁ : Proof Γ (A ::ₘ Δ)) (dR₂ : Proof (B ::ₘ Γ) Δ) (dL : Proof {A} (B ::ₘ Δ)) :
    Proof Γ Δ :=
  Proof.cut A dR₁
    (Proof.cut B
      ((Proof.w Γ 0 dL).cast (Multiset.singleton_add A Γ) (Multiset.add_zero _))
      ((dR₂.wConsLeft A).cast (Multiset.cons_swap A B Γ) rfl))

end PrincipalReductions

end Proof

/-- Duality equivalence for provability in `BiInt` (Section 3, Remark):
`Γ ⇒ Δ` is provable in `BiInt` iff `Δ^♯ ⇒ Γ^♯` is provable in `BiInt`. -/
theorem provable_iff_dual {Γ Δ : Multiset (Formula α)} :
    Provable ⟨Γ, Δ⟩ ↔ Provable ⟨Δ.map Formula.dual, Γ.map Formula.dual⟩ := by
  rw [provable_iff, provable_iff]
  constructor
  · rintro ⟨d⟩; exact ⟨d.dual⟩
  · rintro ⟨d⟩
    exact ⟨d.dual.cast (Proof.map_dual_dual Γ) (Proof.map_dual_dual Δ)⟩

/-- Completeness of atomic axioms (Lemma `lem:genaxioms`): for every formula `A`,
the sequent `A ⇒ A` is derivable in `BiInt` without cuts. -/
theorem derivable_self_cutFree (A : Formula α) :
    ∃ d : Proof {A} {A}, d.IsCutFree :=
  ⟨Proof.genAxiom A, Proof.genAxiom_isCutFree A⟩

/-- The analytic cut property implies the subformula property in `BiInt`
(Section 3, lines 635–639). -/
theorem subformula_property_of_analytic_cut_property
    (h : HasAnalyticCutProperty α) (s : Sequent α) (hp : Provable s) :
    ∃ d : Proof s.lhs s.rhs, d.HasSubformulaProperty := by
  obtain ⟨d, hla⟩ := hasAnalyticCutProperty_iff.mp h s hp
  exact ⟨d, d.hasSubformulaProperty_of_isLocallyAnalytic hla⟩

end BiInt

end Papers.arxiv_2203_01600
