module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Harrison-Trainor, Miles Kretschmer,
   "INFINITARY LOGIC HAS NO EXPRESSIVE EFFICIENCY OVER FINITARY LOGIC", arXiv:2209.05615,
   https://arxiv.org/abs/2209.05615, DOI: https://doi.org/10.1017/jsl.2023.19. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.ElementaryMaps
public import TauCeti.ModelTheory.Infinitary.QuantifierClass
public import TauCeti.ModelTheory.Infinitary.Semantics
public import TauCeti.ModelTheory.ModelExistence.Morleyization

import PaperLib.ModelTheory.MultiSorted.ElementaryAmalgamation
import PaperLib.ModelTheory.MultiSorted.SingleSortedEquiv.Basic
import TauCeti.ModelTheory.Infinitary.Reindex

/-!
# Cumulative Quantifier Alternation Hierarchy, n-Elementarity, and Elementary Amalgamation

This module develops the cumulative $\forall_n / \exists_n$ quantifier alternation hierarchy on
infinitary (`BoundedFormulaInf`) and finitary (`BoundedFormula`) first-order formulas, derived
infinitary classes (`IsElementaryFormula`, `IsExistsOverFinitary`, `IsForallOverFinitary`,
`IsQFOverFinitary`, `IsQFOverFinitaryAlt`), $n$-elementary embeddings and $n$-equivalence, and
single-sorted elementary amalgamation.

## Main declarations

- `Papers.arxiv_2209_05615.altSigned`, `Papers.arxiv_2209_05615.IsInfForall`,
  `Papers.arxiv_2209_05615.IsInfExists`, `Papers.arxiv_2209_05615.IsInfQF`,
  `Papers.arxiv_2209_05615.finitaryAltSigned`, `Papers.arxiv_2209_05615.IsFinitaryForall`,
  `Papers.arxiv_2209_05615.IsFinitaryExists`: cumulative $\forall_n / \exists_n$ alternation
  hierarchies for infinitary and finitary formulas.
- `Papers.arxiv_2209_05615.IsElementaryFormula`,
  `Papers.arxiv_2209_05615.IsExistsOverFinitary`,
  `Papers.arxiv_2209_05615.IsForallOverFinitary`,
  `Papers.arxiv_2209_05615.IsQFOverFinitary`,
  `Papers.arxiv_2209_05615.IsQFOverFinitaryAlt`: infinitary derived classes and elementary
  transfer.
- `Papers.arxiv_2209_05615.IsNElementary`, `Papers.arxiv_2209_05615.Substructure.IsNElementary`,
  `Papers.arxiv_2209_05615.NElementaryEquivalent`,
  `Papers.arxiv_2209_05615.TupleElementaryEquivalent`,
  `Papers.arxiv_2209_05615.exists_elementary_amalgamation_of_elementary_maps`,
  `Papers.arxiv_2209_05615.exists_elementary_amalgamation_of_tuple_equiv`: $n$-elementarity and
  single-sorted elementary amalgamation.

## Source correspondence

Source file: `main6-relative-version.tex` (arXiv:2209.05615).

- Section 2.2 (Counting Quantifiers): `altSigned`, `IsInfForall`, `IsInfExists`, `IsInfQF`,
  `finitaryAltSigned`, `IsFinitaryForall`, `IsFinitaryExists`, `IsNElementary`,
  `Substructure.IsNElementary`, `NElementaryEquivalent`.
- Section 1 & Section 4 (`IsElementaryFormula`, `IsExistsOverFinitary`, `IsForallOverFinitary`,
  `IsQFOverFinitary`, `IsQFOverFinitaryAlt`).
- Section 3:
  `exists_elementary_amalgamation_of_elementary_maps`,
  `exists_elementary_amalgamation_of_tuple_equiv`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v uι uκ uα uβ uγ w w₁ w₂ w₃

namespace Papers.arxiv_2209_05615

open FirstOrder FirstOrder.Language

/-! ### 1. Cumulative ∀ₙ / ∃ₙ Alternation Hierarchy -/

section InfinitaryHierarchy

variable {L : Language.{u, v}} {ι : Type uι} {α : Type uα} {m n : ℕ}

/-- Cumulative signed alternation predicate on infinitary bounded formulas: `altSigned true n φ`
means `φ` is $\forall_n$, and `altSigned false n φ` means `φ` is $\exists_n$. -/
def altSigned {L : Language.{u, v}} {ι : Type uι} {α : Type uα} :
    Bool → ℕ → ∀ {m : ℕ}, L.BoundedFormulaInf ι α m → Prop
  | s, n, _, φ =>
    match φ with
    | .falsum => True
    | .equal _ _ => True
    | .rel _ _ => True
    | .imp φ₁ φ₂ => altSigned (!s) n φ₁ ∧ altSigned s n φ₂
    | .all φ₁ =>
      match s, n with
      | _, 0 => False
      | false, 1 => False
      | true, k + 1 => altSigned true (k + 1) φ₁
      | false, k + 2 => altSigned true (k + 1) φ₁
    | .iSup φs => ∀ i, altSigned s n (φs i)
    | .iInf φs => ∀ i, altSigned s n (φs i)

/-- Infinitary $\forall_n$ formula (`altSigned true n φ`). -/
abbrev IsInfForall {L : Language.{u, v}} {ι : Type uι} {α : Type uα} {m : ℕ}
    (n : ℕ) (φ : L.BoundedFormulaInf ι α m) : Prop :=
  altSigned true n φ

/-- Infinitary $\exists_n$ formula (`altSigned false n φ`). -/
abbrev IsInfExists {L : Language.{u, v}} {ι : Type uι} {α : Type uα} {m : ℕ}
    (n : ℕ) (φ : L.BoundedFormulaInf ι α m) : Prop :=
  altSigned false n φ

/-- Quantifier-free infinitary bounded formula (atoms and connectives without `∀`). -/
def IsInfQF {L : Language.{u, v}} {ι : Type uι} {α : Type uα} :
    ∀ {m : ℕ}, L.BoundedFormulaInf ι α m → Prop
  | _, .falsum => True
  | _, .equal _ _ => True
  | _, .rel _ _ => True
  | _, .imp φ ψ => IsInfQF φ ∧ IsInfQF ψ
  | _, .all _ => False
  | _, .iSup φs => ∀ i, IsInfQF (φs i)
  | _, .iInf φs => ∀ i, IsInfQF (φs i)

@[simp]
theorem altSigned_falsum (s : Bool) (n : ℕ) :
    altSigned s n (.falsum : L.BoundedFormulaInf ι α m) := trivial

@[simp]
theorem altSigned_equal (s : Bool) (n : ℕ) (t₁ t₂ : L.Term (α ⊕ Fin m)) :
    altSigned s n (BoundedFormulaInf.equal t₁ t₂ : L.BoundedFormulaInf ι α m) := trivial

@[simp]
theorem altSigned_rel (s : Bool) (n : ℕ) {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin m)) :
    altSigned s n (BoundedFormulaInf.rel R ts : L.BoundedFormulaInf ι α m) := trivial

@[simp]
theorem altSigned_imp (s : Bool) (n : ℕ) (φ ψ : L.BoundedFormulaInf ι α m) :
    altSigned s n (φ.imp ψ) ↔ altSigned (!s) n φ ∧ altSigned s n ψ := Iff.rfl

@[simp]
theorem altSigned_iSup (s : Bool) (n : ℕ) (φs : ι → L.BoundedFormulaInf ι α m) :
    altSigned s n (.iSup φs) ↔ ∀ i, altSigned s n (φs i) := Iff.rfl

@[simp]
theorem altSigned_iInf (s : Bool) (n : ℕ) (φs : ι → L.BoundedFormulaInf ι α m) :
    altSigned s n (.iInf φs) ↔ ∀ i, altSigned s n (φs i) := Iff.rfl

@[simp]
theorem altSigned_not (s : Bool) (n : ℕ) (φ : L.BoundedFormulaInf ι α m) :
    altSigned s n φ.not ↔ altSigned (!s) n φ := by
  simp [BoundedFormulaInf.not]

@[simp]
theorem altSigned_bot (s : Bool) (n : ℕ) :
    altSigned s n (⊥ : L.BoundedFormulaInf ι α m) := trivial

@[simp]
theorem altSigned_top (s : Bool) (n : ℕ) :
    altSigned s n (⊤ : L.BoundedFormulaInf ι α m) := by
  simp [BoundedFormulaInf.top_def]

@[simp]
theorem altSigned_inf (s : Bool) (n : ℕ) (φ ψ : L.BoundedFormulaInf ι α m) :
    altSigned s n (φ ⊓ ψ) ↔ altSigned s n φ ∧ altSigned s n ψ := by
  simp [BoundedFormulaInf.inf_def]

@[simp]
theorem altSigned_sup (s : Bool) (n : ℕ) (φ ψ : L.BoundedFormulaInf ι α m) :
    altSigned s n (φ ⊔ ψ) ↔ altSigned s n φ ∧ altSigned s n ψ := by
  simp [BoundedFormulaInf.sup_def]

@[simp]
theorem altSigned_iff (s : Bool) (n : ℕ) (φ ψ : L.BoundedFormulaInf ι α m) :
    altSigned s n (φ.iff ψ) ↔
      (altSigned s n φ ∧ altSigned (!s) n φ) ∧
        (altSigned s n ψ ∧ altSigned (!s) n ψ) := by
  simp only [BoundedFormulaInf.iff_def, altSigned_inf, altSigned_imp]
  tauto

@[simp]
theorem altSigned_zero_all (s : Bool) (φ : L.BoundedFormulaInf ι α (m + 1)) :
    altSigned s 0 φ.all ↔ False := by
  cases s <;> rfl

@[simp]
theorem altSigned_one_false_all (φ : L.BoundedFormulaInf ι α (m + 1)) :
    altSigned false 1 φ.all ↔ False := Iff.rfl

@[simp]
theorem altSigned_succ_true_all (n : ℕ) (φ : L.BoundedFormulaInf ι α (m + 1)) :
    altSigned true (n + 1) φ.all ↔ altSigned true (n + 1) φ := by
  simp [altSigned]

@[simp]
theorem altSigned_add_two_false_all (n : ℕ) (φ : L.BoundedFormulaInf ι α (m + 1)) :
    altSigned false (n + 2) φ.all ↔ altSigned true (n + 1) φ := Iff.rfl

theorem altSigned_all_succ (s : Bool) (n : ℕ) (φ : L.BoundedFormulaInf ι α (m + 1)) :
    altSigned s (n + 1) φ.all ↔
      if s then altSigned true (n + 1) φ else n ≠ 0 ∧ altSigned true n φ := by
  cases s
  · cases n <;> simp
  · simp

theorem altSigned_ex_succ (s : Bool) (n : ℕ) (φ : L.BoundedFormulaInf ι α (m + 1)) :
    altSigned s (n + 1) φ.ex ↔
      if s then n ≠ 0 ∧ altSigned false n φ else altSigned false (n + 1) φ := by
  change altSigned s (n + 1) φ.not.all.not ↔ _
  rw [altSigned_not, altSigned_all_succ]
  cases s
  · simp
  · cases n <;> simp

theorem altSigned_all_zero (s : Bool) (φ : L.BoundedFormulaInf ι α (m + 1)) :
    altSigned s 0 φ.all ↔ False :=
  altSigned_zero_all s φ

theorem altSigned_ex_zero (s : Bool) (φ : L.BoundedFormulaInf ι α (m + 1)) :
    altSigned s 0 φ.ex ↔ False := by
  change altSigned s 0 φ.not.all.not ↔ False
  simp

theorem altSigned_exs (s : Bool) (n : ℕ) (φ : L.BoundedFormulaInf ι α m) :
    altSigned s n φ.exs ↔
      if m = 0 then altSigned s n φ
      else match s, n with
        | _, 0 => False
        | true, 1 => False
        | false, k + 1 => altSigned false (k + 1) φ
        | true, k + 2 => altSigned false (k + 1) φ := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [BoundedFormulaInf.exs_succ, ih]
    cases k with
    | zero =>
      cases s <;> cases n with
      | zero => rw [altSigned_ex_zero]; simp
      | succ n' => cases n' <;> simp [altSigned_ex_succ]
    | succ k' =>
      cases s <;> cases n with
      | zero => rw [altSigned_ex_zero]; simp
      | succ n' => cases n' <;> simp [altSigned_ex_succ]

theorem altSigned_alls (s : Bool) (n : ℕ) (φ : L.BoundedFormulaInf ι α m) :
    altSigned s n φ.alls ↔
      if m = 0 then altSigned s n φ
      else match s, n with
        | _, 0 => False
        | false, 1 => False
        | true, k + 1 => altSigned true (k + 1) φ
        | false, k + 2 => altSigned true (k + 1) φ := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [BoundedFormulaInf.alls_succ, ih]
    cases k with
    | zero =>
      cases s <;> cases n with
      | zero => rw [altSigned_all_zero]; simp
      | succ n' => cases n' <;> simp [altSigned_all_succ]
    | succ k' =>
      cases s <;> cases n with
      | zero => rw [altSigned_all_zero]; simp
      | succ n' => cases n' <;> simp [altSigned_all_succ]

theorem altSigned_iInfAlong (s : Bool) (n : ℕ) {κ : Type uκ} (c : TauCeti.IndexCoding κ ι)
    (φs : κ → L.BoundedFormulaInf ι α m) :
    altSigned s n (BoundedFormulaInf.iInfAlong c φs) ↔ ∀ i, altSigned s n (φs i) := by
  rw [BoundedFormulaInf.iInfAlong_def, altSigned_iInf]
  have h := congrFun (c.comp_pad (altSigned s n) (⊤ : L.BoundedFormulaInf ι α m) φs)
  simp only [Function.comp_apply, altSigned_top] at h
  simp_rw [h]
  exact c.forall_pad_true_iff (altSigned s n ∘ φs)

theorem altSigned_iSupAlong (s : Bool) (n : ℕ) {κ : Type uκ} (c : TauCeti.IndexCoding κ ι)
    (φs : κ → L.BoundedFormulaInf ι α m) :
    altSigned s n (BoundedFormulaInf.iSupAlong c φs) ↔ ∀ i, altSigned s n (φs i) := by
  rw [BoundedFormulaInf.iSupAlong_def, altSigned_iSup]
  have h := congrFun (c.comp_pad (altSigned s n) (⊥ : L.BoundedFormulaInf ι α m) φs)
  simp only [Function.comp_apply, altSigned_bot] at h
  simp_rw [h]
  exact c.forall_pad_true_iff (altSigned s n ∘ φs)

/-- Cumulativity within polarity: `∀_n ⊆ ∀_{n+1}` and `∃_n ⊆ ∃_{n+1}`. -/
theorem altSigned_succ {s : Bool} {n : ℕ} {φ : L.BoundedFormulaInf ι α m}
    (h : altSigned s n φ) : altSigned s (n + 1) φ := by
  induction φ generalizing s n with
  | falsum | equal _ _ | rel _ _ => trivial
  | imp φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | all φ ih =>
    cases n with
    | zero => exact ((altSigned_all_zero s φ).1 h).elim
    | succ n' =>
      cases s
      · cases n' with
        | zero => exact h.elim
        | succ k => exact ih h
      · exact (altSigned_succ_true_all _ _).2 (ih ((altSigned_succ_true_all _ _).1 h))
  | iSup φs ih => exact fun i => ih i ((altSigned_iSup s n φs).1 h i)
  | iInf φs ih => exact fun i => ih i ((altSigned_iInf s n φs).1 h i)

/-- Cross-polarity cumulativity: `∀_n ⊆ ∃_{n+1}` and `∃_n ⊆ ∀_{n+1}`. -/
theorem altSigned_not_succ {s : Bool} {n : ℕ} {φ : L.BoundedFormulaInf ι α m}
    (h : altSigned s n φ) : altSigned (!s) (n + 1) φ := by
  induction φ generalizing s n with
  | falsum | equal _ _ | rel _ _ => trivial
  | imp φ ψ ihφ ihψ =>
    simp only [altSigned_imp] at h ⊢
    exact ⟨by simpa using ihφ h.1, ihψ h.2⟩
  | all φ ih =>
    cases n with
    | zero => exact ((altSigned_all_zero s φ).1 h).elim
    | succ n' =>
      cases s
      · cases n' with
        | zero => exact h.elim
        | succ k =>
          change altSigned true (k + 3) φ.all
          exact (altSigned_succ_true_all _ _).2 (altSigned_succ (altSigned_succ h))
      · exact (altSigned_add_two_false_all n' φ).2 ((altSigned_succ_true_all n' φ).1 h)
  | iSup φs ih => exact fun i => ih i ((altSigned_iSup s n φs).1 h i)
  | iInf φs ih => exact fun i => ih i ((altSigned_iInf s n φs).1 h i)

/-- Monotonicity of `altSigned` in the alternation level. -/
theorem altSigned_mono {s : Bool} {k n : ℕ} (hkn : k ≤ n) {φ : L.BoundedFormulaInf ι α m}
    (h : altSigned s k φ) : altSigned s n φ := by
  induction n, hkn using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact altSigned_succ ih

theorem altSigned_zero_iff_isQF (s : Bool) (φ : L.BoundedFormulaInf ι α m) :
    altSigned s 0 φ ↔ IsInfQF φ := by
  induction φ generalizing s with
  | falsum | equal _ _ | rel _ _ => simp [IsInfQF]
  | imp _ _ ihφ ihψ => simp [IsInfQF, ihφ, ihψ]
  | all _ => simp [IsInfQF]
  | iSup _ ih | iInf _ ih => simp [IsInfQF, ih]

theorem altSigned_one_iff_universalSigned (s : Bool) (φ : L.BoundedFormulaInf ι α m) :
    altSigned s 1 φ ↔ φ.universalSigned s := by
  induction φ generalizing s with
  | falsum | equal _ _ | rel _ _ => simp
  | imp _ _ ihφ ihψ => simp [ihφ, ihψ]
  | all _ ih =>
    cases s
    · simp
    · simp [ih]
  | iSup _ ih | iInf _ ih => simp [ih]

theorem altSigned_substBounds (s : Bool) (n : ℕ) {k : ℕ}
    (σ : Fin m → L.Term (α ⊕ Fin k)) (φ : L.BoundedFormulaInf ι α m) :
    altSigned s n (BoundedFormulaInf.substBounds σ φ) ↔ altSigned s n φ := by
  induction φ generalizing s n k with
  | falsum | equal _ _ | rel _ _ => simp
  | imp _ _ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih =>
    cases n with
    | zero => simp
    | succ n' =>
      rw [BoundedFormulaInf.substBounds_all, altSigned_all_succ, altSigned_all_succ]
      cases s
      · cases n' with
        | zero => simp
        | succ k' => simp [ih]
      · simp [ih]
  | iSup _ ih | iInf _ ih => simp [ih]

theorem altSigned_mapBound (s : Bool) (n : ℕ) {k : ℕ} (f : Fin m → Fin k)
    (φ : L.BoundedFormulaInf ι α m) :
    altSigned s n (BoundedFormulaInf.mapBound f φ) ↔ altSigned s n φ := by
  rw [BoundedFormulaInf.mapBound_eq_substBounds, altSigned_substBounds]

theorem altSigned_castLE (s : Bool) (n : ℕ) {k : ℕ} (h : m ≤ k)
    (φ : L.BoundedFormulaInf ι α m) :
    altSigned s n (BoundedFormulaInf.castLE h φ) ↔ altSigned s n φ := by
  rw [BoundedFormulaInf.castLE_def, altSigned_mapBound]

theorem altSigned_reindex (s : Bool) (n : ℕ) {κ : Type uκ} (c : TauCeti.IndexCoding ι κ)
    (φ : L.BoundedFormulaInf ι α m) :
    altSigned s n (BoundedFormulaInf.reindex c φ) ↔ altSigned s n φ := by
  induction φ generalizing s n with
  | falsum | equal _ _ | rel _ _ => simp
  | imp _ _ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih =>
    cases n with
    | zero => simp
    | succ n' =>
      rw [BoundedFormulaInf.reindex_all, altSigned_all_succ, altSigned_all_succ]
      cases s <;> cases n' <;> simp [ih]
  | iSup _ ih =>
    rw [BoundedFormulaInf.reindex_iSup, altSigned_iSupAlong, altSigned_iSup]
    exact forall_congr' fun i => ih i s n
  | iInf _ ih =>
    rw [BoundedFormulaInf.reindex_iInf, altSigned_iInfAlong, altSigned_iInf]
    exact forall_congr' fun i => ih i s n

theorem altSigned_subst {β : Type uβ} (s : Bool) (n : ℕ)
    (φ : L.BoundedFormulaInf ι α m) (f : α → L.Term β) :
    altSigned s n (TauCeti.BoundedFormulaInf.subst φ f) ↔ altSigned s n φ := by
  induction φ generalizing s n with
  | falsum | equal _ _ | rel _ _ => simp
  | imp _ _ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih =>
    cases n with
    | zero => simp
    | succ n' =>
      rw [TauCeti.BoundedFormulaInf.subst_all, altSigned_all_succ, altSigned_all_succ]
      cases s <;> cases n' <;> simp [ih]
  | iSup _ ih | iInf _ ih => simp [ih]

theorem altSigned_relabel {β : Type uβ} {k : ℕ} (s : Bool) (n : ℕ)
    (g : α → β ⊕ Fin k) (φ : L.BoundedFormulaInf ι α m) :
    altSigned s n (TauCeti.BoundedFormulaInf.relabel g φ) ↔ altSigned s n φ := by
  induction φ generalizing s n β k with
  | falsum | equal _ _ | rel _ _ => simp
  | imp _ _ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih =>
    cases n with
    | zero => simp
    | succ n' =>
      rw [TauCeti.BoundedFormulaInf.relabel_all, altSigned_all_succ, altSigned_all_succ]
      cases s <;> cases n' <;> simp [ih]
  | iSup _ ih | iInf _ ih => simp [ih]

theorem altSigned_onBoundedFormulaInf {L' : Language} (g : L →ᴸ L') (s : Bool) (n : ℕ)
    (φ : L.BoundedFormulaInf ι α m) :
    altSigned s n (g.onBoundedFormulaInf φ) ↔ altSigned s n φ := by
  induction φ generalizing s n with
  | falsum | equal _ _ | rel _ _ => simp
  | imp _ _ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih =>
    cases n with
    | zero => simp
    | succ n' =>
      rw [LHom.onBoundedFormulaInf_all, altSigned_all_succ, altSigned_all_succ]
      cases s <;> cases n' <;> simp [ih]
  | iSup _ ih | iInf _ ih => simp [ih]

end InfinitaryHierarchy

/-! ### 2. Finitary Alternation Hierarchy and Derived Infinitary Classes -/

section FinitaryAndDerived

variable {L : Language.{u, v}} {α : Type uα} {m n : ℕ}

/-- Cumulative signed alternation predicate on finitary bounded formulas. -/
def finitaryAltSigned {L : Language.{u, v}} {α : Type uα} :
    Bool → ℕ → ∀ {m : ℕ}, L.BoundedFormula α m → Prop
  | s, n, _, φ =>
    match φ with
    | .falsum => True
    | .equal _ _ => True
    | .rel _ _ => True
    | .imp φ₁ φ₂ => finitaryAltSigned (!s) n φ₁ ∧ finitaryAltSigned s n φ₂
    | .all φ₁ =>
      match s, n with
      | _, 0 => False
      | false, 1 => False
      | true, k + 1 => finitaryAltSigned true (k + 1) φ₁
      | false, k + 2 => finitaryAltSigned true (k + 1) φ₁

/-- Finitary $\forall_n$ bounded formula (`finitaryAltSigned true n φ`). -/
abbrev IsFinitaryForall {L : Language.{u, v}} {α : Type uα} {m : ℕ}
    (n : ℕ) (φ : L.BoundedFormula α m) : Prop :=
  finitaryAltSigned true n φ

/-- Finitary $\exists_n$ bounded formula (`finitaryAltSigned false n φ`). -/
abbrev IsFinitaryExists {L : Language.{u, v}} {α : Type uα} {m : ℕ}
    (n : ℕ) (φ : L.BoundedFormula α m) : Prop :=
  finitaryAltSigned false n φ

theorem finitaryAltSigned_iff_altSigned_toInf {ι : Type uι} (s : Bool) (n : ℕ)
    (φ : L.BoundedFormula α m) :
    finitaryAltSigned s n φ ↔ altSigned s n (φ.toInf : L.BoundedFormulaInf ι α m) := by
  induction φ generalizing s n with
  | falsum => simp [finitaryAltSigned]
  | equal _ _ => simp [finitaryAltSigned]
  | rel _ _ => simp [finitaryAltSigned]
  | imp _ _ ihφ ihψ =>
    simp only [finitaryAltSigned, BoundedFormula.toInf_imp, altSigned_imp, ihφ, ihψ]
  | all φ ih =>
    cases s <;> cases n with
    | zero => simp [finitaryAltSigned]
    | succ n' => cases n' <;> simp [finitaryAltSigned, ih]

@[simp]
theorem finitaryAltSigned_falsum (s : Bool) (n : ℕ) :
    finitaryAltSigned s n (BoundedFormula.falsum : L.BoundedFormula α m) := trivial

@[simp]
theorem finitaryAltSigned_equal (s : Bool) (n : ℕ) (t₁ t₂ : L.Term (α ⊕ Fin m)) :
    finitaryAltSigned s n (t₁.bdEqual t₂ : L.BoundedFormula α m) := trivial

@[simp]
theorem finitaryAltSigned_rel (s : Bool) (n : ℕ) {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin m)) :
    finitaryAltSigned s n (R.boundedFormula ts : L.BoundedFormula α m) := trivial

@[simp]
theorem finitaryAltSigned_imp (s : Bool) (n : ℕ) (φ ψ : L.BoundedFormula α m) :
    finitaryAltSigned s n (φ.imp ψ) ↔
      finitaryAltSigned (!s) n φ ∧ finitaryAltSigned s n ψ := Iff.rfl

@[simp]
theorem finitaryAltSigned_not (s : Bool) (n : ℕ) (φ : L.BoundedFormula α m) :
    finitaryAltSigned s n φ.not ↔ finitaryAltSigned (!s) n φ := by
  change finitaryAltSigned s n (φ.imp BoundedFormula.falsum) ↔ _
  simp

@[simp]
theorem finitaryAltSigned_bot (s : Bool) (n : ℕ) :
    finitaryAltSigned s n (⊥ : L.BoundedFormula α m) := trivial

@[simp]
theorem finitaryAltSigned_top (s : Bool) (n : ℕ) :
    finitaryAltSigned s n (⊤ : L.BoundedFormula α m) := by
  change finitaryAltSigned s n (BoundedFormula.not ⊥)
  simp

@[simp]
theorem finitaryAltSigned_inf (s : Bool) (n : ℕ) (φ ψ : L.BoundedFormula α m) :
    finitaryAltSigned s n (φ ⊓ ψ) ↔
      finitaryAltSigned s n φ ∧ finitaryAltSigned s n ψ := by
  change finitaryAltSigned s n (φ.imp ψ.not).not ↔ _
  simp

@[simp]
theorem finitaryAltSigned_sup (s : Bool) (n : ℕ) (φ ψ : L.BoundedFormula α m) :
    finitaryAltSigned s n (φ ⊔ ψ) ↔
      finitaryAltSigned s n φ ∧ finitaryAltSigned s n ψ := by
  change finitaryAltSigned s n (φ.not.imp ψ) ↔ _
  simp

theorem finitaryAltSigned_all_succ (s : Bool) (n : ℕ) (φ : L.BoundedFormula α (m + 1)) :
    finitaryAltSigned s (n + 1) φ.all ↔
      if s then finitaryAltSigned true (n + 1) φ
      else n ≠ 0 ∧ finitaryAltSigned true n φ := by
  simp only [finitaryAltSigned_iff_altSigned_toInf (ι := Empty), BoundedFormula.toInf_all,
    altSigned_all_succ]

theorem finitaryAltSigned_ex_succ (s : Bool) (n : ℕ) (φ : L.BoundedFormula α (m + 1)) :
    finitaryAltSigned s (n + 1) φ.ex ↔
      if s then n ≠ 0 ∧ finitaryAltSigned false n φ
      else finitaryAltSigned false (n + 1) φ := by
  simp only [finitaryAltSigned_iff_altSigned_toInf (ι := Empty), BoundedFormula.toInf_ex,
    altSigned_ex_succ]

theorem finitaryAltSigned_succ {s : Bool} {n : ℕ} {φ : L.BoundedFormula α m}
    (h : finitaryAltSigned s n φ) : finitaryAltSigned s (n + 1) φ := by
  rw [finitaryAltSigned_iff_altSigned_toInf (ι := Empty)] at h ⊢
  exact altSigned_succ h

theorem finitaryAltSigned_not_succ {s : Bool} {n : ℕ} {φ : L.BoundedFormula α m}
    (h : finitaryAltSigned s n φ) : finitaryAltSigned (!s) (n + 1) φ := by
  rw [finitaryAltSigned_iff_altSigned_toInf (ι := Empty)] at h ⊢
  exact altSigned_not_succ h

theorem finitaryAltSigned_mono {s : Bool} {k n : ℕ} (hkn : k ≤ n)
    {φ : L.BoundedFormula α m} (h : finitaryAltSigned s k φ) :
    finitaryAltSigned s n φ := by
  rw [finitaryAltSigned_iff_altSigned_toInf (ι := Empty)] at h ⊢
  exact altSigned_mono hkn h

theorem finitaryAltSigned_zero_iff_isQF (s : Bool) (φ : L.BoundedFormula α m) :
    finitaryAltSigned s 0 φ ↔ φ.IsQF := by
  induction φ generalizing s with
  | falsum => exact iff_of_true trivial BoundedFormula.isQF_bot
  | equal _ _ => exact iff_of_true trivial (BoundedFormula.IsAtomic.equal _ _).isQF
  | rel _ _ => exact iff_of_true trivial (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp φ ψ ihφ ihψ =>
    simp only [finitaryAltSigned_imp, ihφ, ihψ]
    exact ⟨fun ⟨h₁, h₂⟩ => h₁.imp h₂, fun h => by
      cases h with
      | of_isAtomic ha => cases ha
      | imp h₁ h₂ => exact ⟨h₁, h₂⟩⟩
  | all φ =>
    cases s <;> simp [finitaryAltSigned, BoundedFormula.not_all_isQF]

theorem isFinitaryExists_one_of_isExistential {φ : L.BoundedFormula α m}
    (h : φ.IsExistential) : IsFinitaryExists 1 φ := by
  induction h with
  | of_isQF hq => exact finitaryAltSigned_succ ((finitaryAltSigned_zero_iff_isQF false _).2 hq)
  | ex _ ih => exact (finitaryAltSigned_ex_succ false 0 _).2 ih

theorem isFinitaryForall_one_of_isUniversal {φ : L.BoundedFormula α m}
    (h : φ.IsUniversal) : IsFinitaryForall 1 φ := by
  induction h with
  | of_isQF hq => exact finitaryAltSigned_succ ((finitaryAltSigned_zero_iff_isQF true _).2 hq)
  | all _ ih => exact ih

theorem finitaryAltSigned_relabel {β : Type uβ} {k : ℕ} (s : Bool) (n : ℕ)
    (g : α → β ⊕ Fin k) (φ : L.BoundedFormula α m) :
    finitaryAltSigned s n (φ.relabel g) ↔ finitaryAltSigned s n φ := by
  rw [finitaryAltSigned_iff_altSigned_toInf (ι := Empty),
    finitaryAltSigned_iff_altSigned_toInf (ι := Empty),
    ← TauCeti.BoundedFormulaInf.relabel_toInf, altSigned_relabel]

theorem finitaryAltSigned_castLE {k : ℕ} (s : Bool) (n : ℕ) (h : m ≤ k)
    (φ : L.BoundedFormula α m) :
    finitaryAltSigned s n (φ.castLE h) ↔ finitaryAltSigned s n φ := by
  induction φ generalizing s n k with
  | falsum => simp [BoundedFormula.castLE]
  | equal _ _ => simp [BoundedFormula.castLE, finitaryAltSigned]
  | rel _ _ => simp [BoundedFormula.castLE, finitaryAltSigned]
  | imp φ ψ ihφ ihψ => simp [BoundedFormula.castLE, ihφ, ihψ]
  | all φ ih =>
    cases n with
    | zero => cases s <;> simp [BoundedFormula.castLE, finitaryAltSigned]
    | succ n' =>
      change finitaryAltSigned s (n' + 1) (φ.castLE (Nat.succ_le_succ h)).all ↔ _
      rw [finitaryAltSigned_all_succ, finitaryAltSigned_all_succ]
      cases s <;> cases n' <;> simp [ih]

theorem finitaryAltSigned_onBoundedFormula {L' : Language} (g : L →ᴸ L') (s : Bool) (n : ℕ)
    (φ : L.BoundedFormula α m) :
    finitaryAltSigned s n (g.onBoundedFormula φ) ↔ finitaryAltSigned s n φ := by
  rw [finitaryAltSigned_iff_altSigned_toInf (ι := Empty),
    finitaryAltSigned_iff_altSigned_toInf (ι := Empty),
    ← LHom.onBoundedFormulaInf_toInf, altSigned_onBoundedFormulaInf]

/-- An infinitary formula `φ` is *elementary* at universe `w` if it is equivalent across all
`L`-structures in `Type w` to a disjunction of conjunctions of finitary formulas. -/
def IsElementaryFormula {L : Language.{u, v}} {ι : Type uι} {α : Type uα} {m : ℕ}
    (φ : L.BoundedFormulaInf ι α m) : Prop :=
  ∃ (κ : Type uι) (θ : κ → κ → L.BoundedFormula α m),
    ∀ (M : Type w) [L.Structure M] (v : α → M) (xs : Fin m → M),
      φ.Realize v xs ↔
        (BoundedFormulaInf.iSup fun i : κ =>
          BoundedFormulaInf.iInf fun j : κ => (θ i j).toInf).Realize v xs

/-- An `L_{ω₁ω}` formula is $\exists_1$ over finitary formulas if it is built from finitary
formulas using countable disjunction, countable conjunction, and `∃`. -/
inductive IsExistsOverFinitary {L : Language.{u, v}} {α : Type uα} :
    ∀ {m : ℕ}, L.BoundedFormulaInf ℕ α m → Prop
  | of_finitary {m : ℕ} (φ : L.BoundedFormula α m) :
      IsExistsOverFinitary (φ.toInf : L.BoundedFormulaInf ℕ α m)
  | iSup {m : ℕ} {φs : ℕ → L.BoundedFormulaInf ℕ α m} :
      (∀ i, IsExistsOverFinitary (φs i)) → IsExistsOverFinitary (.iSup φs)
  | iInf {m : ℕ} {φs : ℕ → L.BoundedFormulaInf ℕ α m} :
      (∀ i, IsExistsOverFinitary (φs i)) → IsExistsOverFinitary (.iInf φs)
  | ex {m : ℕ} {φ : L.BoundedFormulaInf ℕ α (m + 1)} :
      IsExistsOverFinitary φ → IsExistsOverFinitary φ.ex

/-- An `L_{ω₁ω}` formula is $\forall_1$ over finitary formulas if it is built from finitary
formulas using countable disjunction, countable conjunction, and `∀`. -/
inductive IsForallOverFinitary {L : Language.{u, v}} {α : Type uα} :
    ∀ {m : ℕ}, L.BoundedFormulaInf ℕ α m → Prop
  | of_finitary {m : ℕ} (φ : L.BoundedFormula α m) :
      IsForallOverFinitary (φ.toInf : L.BoundedFormulaInf ℕ α m)
  | iSup {m : ℕ} {φs : ℕ → L.BoundedFormulaInf ℕ α m} :
      (∀ i, IsForallOverFinitary (φs i)) → IsForallOverFinitary (.iSup φs)
  | iInf {m : ℕ} {φs : ℕ → L.BoundedFormulaInf ℕ α m} :
      (∀ i, IsForallOverFinitary (φs i)) → IsForallOverFinitary (.iInf φs)
  | all {m : ℕ} {φ : L.BoundedFormulaInf ℕ α (m + 1)} :
      IsForallOverFinitary φ → IsForallOverFinitary φ.all

/-- An `L_{ω₁ω}` formula is quantifier-free over finitary formulas if it is built from finitary
formulas using negation, countable disjunction, and countable conjunction. -/
inductive IsQFOverFinitary {L : Language.{u, v}} {α : Type uα} :
    ∀ {m : ℕ}, L.BoundedFormulaInf ℕ α m → Prop
  | of_finitary {m : ℕ} (φ : L.BoundedFormula α m) :
      IsQFOverFinitary (φ.toInf : L.BoundedFormulaInf ℕ α m)
  | not {m : ℕ} {φ : L.BoundedFormulaInf ℕ α m} :
      IsQFOverFinitary φ → IsQFOverFinitary φ.not
  | iSup {m : ℕ} {φs : ℕ → L.BoundedFormulaInf ℕ α m} :
      (∀ i, IsQFOverFinitary (φs i)) → IsQFOverFinitary (.iSup φs)
  | iInf {m : ℕ} {φs : ℕ → L.BoundedFormulaInf ℕ α m} :
      (∀ i, IsQFOverFinitary (φs i)) → IsQFOverFinitary (.iInf φs)

/-- An `L_{ω₁ω}` formula is quantifier-free over finitary $\exists_n$ / $\forall_n$ formulas. -/
inductive IsQFOverFinitaryAlt {L : Language.{u, v}} {α : Type uα} (n : ℕ) :
    ∀ {m : ℕ}, L.BoundedFormulaInf ℕ α m → Prop
  | of_exists {m : ℕ} {φ : L.BoundedFormula α m} :
      IsFinitaryExists n φ → IsQFOverFinitaryAlt n (φ.toInf : L.BoundedFormulaInf ℕ α m)
  | of_forall {m : ℕ} {φ : L.BoundedFormula α m} :
      IsFinitaryForall n φ → IsQFOverFinitaryAlt n (φ.toInf : L.BoundedFormulaInf ℕ α m)
  | not {m : ℕ} {φ : L.BoundedFormulaInf ℕ α m} :
      IsQFOverFinitaryAlt n φ → IsQFOverFinitaryAlt n φ.not
  | iSup {m : ℕ} {φs : ℕ → L.BoundedFormulaInf ℕ α m} :
      (∀ i, IsQFOverFinitaryAlt n (φs i)) → IsQFOverFinitaryAlt n (.iSup φs)
  | iInf {m : ℕ} {φs : ℕ → L.BoundedFormulaInf ℕ α m} :
      (∀ i, IsQFOverFinitaryAlt n (φs i)) → IsQFOverFinitaryAlt n (.iInf φs)

theorem IsQFOverFinitaryAlt.isQFOverFinitary {φ : L.BoundedFormulaInf ℕ α m}
    (h : IsQFOverFinitaryAlt n φ) : IsQFOverFinitary φ := by
  induction h with
  | of_exists _ => exact .of_finitary _
  | of_forall _ => exact .of_finitary _
  | not _ ih => exact .not ih
  | iSup _ ih => exact .iSup ih
  | iInf _ ih => exact .iInf ih

theorem IsElementaryFormula.realize_iff_of_elementary {ι : Type uι}
    {φ : L.BoundedFormulaInf ι α m} (hφ : IsElementaryFormula.{u, v, uι, uα, w} φ)
    {M N : Type w} [L.Structure M] [L.Structure N] (f : M ↪ₑ[L] N)
    (v : α → M) (xs : Fin m → M) :
    φ.Realize (f ∘ v) (f ∘ xs) ↔ φ.Realize v xs := by
  obtain ⟨κ, θ, heq⟩ := hφ
  rw [heq N (f ∘ v) (f ∘ xs), heq M v xs]
  simp only [BoundedFormulaInf.realize_iSup, BoundedFormulaInf.realize_iInf,
    BoundedFormula.realize_toInf]
  exact exists_congr fun i => forall_congr' fun j =>
    f.map_boundedFormula (θ i j) v xs

theorem IsQFOverFinitary.realize_iff_of_elementary {φ : L.BoundedFormulaInf ℕ α m}
    (hφ : IsQFOverFinitary φ) {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    (f : M ↪ₑ[L] N) (v : α → M) (xs : Fin m → M) :
    φ.Realize (f ∘ v) (f ∘ xs) ↔ φ.Realize v xs := by
  induction hφ with
  | of_finitary ψ =>
    simp only [BoundedFormula.realize_toInf]
    exact f.map_boundedFormula ψ v xs
  | not _ ih =>
    simp only [BoundedFormulaInf.realize_not, ih]
  | iSup _ ih =>
    simp only [BoundedFormulaInf.realize_iSup]
    exact exists_congr fun i => ih i
  | iInf _ ih =>
    simp only [BoundedFormulaInf.realize_iInf]
    exact forall_congr' fun i => ih i

theorem IsQFOverFinitaryAlt.realize_iff_of_elementary {φ : L.BoundedFormulaInf ℕ α m}
    (hφ : IsQFOverFinitaryAlt n φ) {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    (f : M ↪ₑ[L] N) (v : α → M) (xs : Fin m → M) :
    φ.Realize (f ∘ v) (f ∘ xs) ↔ φ.Realize v xs :=
  hφ.isQFOverFinitary.realize_iff_of_elementary f v xs

theorem IsExistsOverFinitary.realize_of_elementary {φ : L.BoundedFormulaInf ℕ α m}
    (hφ : IsExistsOverFinitary φ) {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    (f : M ↪ₑ[L] N) (v : α → M) (xs : Fin m → M) (hM : φ.Realize v xs) :
    φ.Realize (f ∘ v) (f ∘ xs) := by
  induction hφ with
  | of_finitary ψ =>
    rw [BoundedFormula.realize_toInf] at hM ⊢
    exact (f.map_boundedFormula ψ v xs).2 hM
  | iSup _ ih =>
    obtain ⟨i, hi⟩ := BoundedFormulaInf.realize_iSup.1 hM
    exact BoundedFormulaInf.realize_iSup.2 ⟨i, ih i xs hi⟩
  | iInf _ ih =>
    rw [BoundedFormulaInf.realize_iInf] at hM ⊢
    exact fun i => ih i xs (hM i)
  | ex _ ih =>
    obtain ⟨a, ha⟩ := BoundedFormulaInf.realize_ex.1 hM
    refine BoundedFormulaInf.realize_ex.2 ⟨f a, ?_⟩
    simpa only [Fin.comp_snoc] using ih (Fin.snoc xs a) ha

theorem IsForallOverFinitary.realize_of_elementary {φ : L.BoundedFormulaInf ℕ α m}
    (hφ : IsForallOverFinitary φ) {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N]
    (f : M ↪ₑ[L] N) (v : α → M) (xs : Fin m → M) (hN : φ.Realize (f ∘ v) (f ∘ xs)) :
    φ.Realize v xs := by
  induction hφ with
  | of_finitary ψ =>
    rw [BoundedFormula.realize_toInf] at hN ⊢
    exact (f.map_boundedFormula ψ v xs).1 hN
  | iSup _ ih =>
    obtain ⟨i, hi⟩ := BoundedFormulaInf.realize_iSup.1 hN
    exact BoundedFormulaInf.realize_iSup.2 ⟨i, ih i xs hi⟩
  | iInf _ ih =>
    rw [BoundedFormulaInf.realize_iInf] at hN ⊢
    exact fun i => ih i xs (hN i)
  | all _ ih =>
    rw [BoundedFormulaInf.realize_all] at hN ⊢
    intro a
    exact ih (Fin.snoc xs a) (by simpa only [Fin.comp_snoc] using hN (f a))

end FinitaryAndDerived

/-! ### 3. n-Elementary Maps, n-Equivalence, and Elementary Amalgamation -/

section NElementarityAndAmalgamation

variable {L : Language.{u, v}}

/-- An `L`-embedding `f : M ↪[L] N` is *`n`-elementary* (`M ⪯ₙ N`) when it preserves and reflects
all finitary $\exists_n$ and $\forall_n$ bounded formulas with parameters in `M`. -/
def IsNElementary (n : ℕ) {L : Language.{u, v}} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (f : M ↪[L] N) : Prop :=
  ∀ {m : ℕ} (φ : L.BoundedFormula Empty m),
    (IsFinitaryExists n φ ∨ IsFinitaryForall n φ) →
    ∀ xs : Fin m → M, φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim (f ∘ xs)

theorem isNElementary_iff_exists {n : ℕ} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] {f : M ↪[L] N} :
    IsNElementary n f ↔
      ∀ {m : ℕ} (φ : L.BoundedFormula Empty m), IsFinitaryExists n φ →
        ∀ xs : Fin m → M, φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim (f ∘ xs) := by
  refine ⟨fun h m φ hφ xs => h φ (.inl hφ) xs, fun h m φ hφ xs => ?_⟩
  rcases hφ with hφ | hφ
  · exact h φ hφ xs
  · have hnot := h φ.not (by simpa using hφ) xs
    simpa [BoundedFormula.realize_not] using not_iff_not.1 hnot

theorem isNElementary_iff_forall {n : ℕ} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] {f : M ↪[L] N} :
    IsNElementary n f ↔
      ∀ {m : ℕ} (φ : L.BoundedFormula Empty m), IsFinitaryForall n φ →
        ∀ xs : Fin m → M, φ.Realize Empty.elim xs ↔ φ.Realize Empty.elim (f ∘ xs) := by
  refine ⟨fun h m φ hφ xs => h φ (.inr hφ) xs, fun h m φ hφ xs => ?_⟩
  rcases hφ with hφ | hφ
  · have hnot := h φ.not (by simpa using hφ) xs
    simpa [BoundedFormula.realize_not] using not_iff_not.1 hnot
  · exact h φ hφ xs

@[simp]
theorem isNElementary_zero_iff {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (f : M ↪[L] N) :
    IsNElementary 0 f ↔ True := by
  refine iff_of_true (fun {m} φ hφ xs => ?_) trivial
  have hqf : φ.IsQF := by
    rcases hφ with hφ | hφ
    · exact (finitaryAltSigned_zero_iff_isQF false φ).1 hφ
    · exact (finitaryAltSigned_zero_iff_isQF true φ).1 hφ
  have h := (hqf.realize_embedding f (v := Empty.elim) (xs := xs)).symm
  rwa [Subsingleton.elim (f ∘ Empty.elim) Empty.elim] at h

theorem IsNElementary.of_le {k n : ℕ} (hkn : k ≤ n) {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] {f : M ↪[L] N} (hf : IsNElementary n f) :
    IsNElementary k f := fun φ hφ xs =>
  hf φ (hφ.elim (fun h => .inl (finitaryAltSigned_mono hkn h))
    (fun h => .inr (finitaryAltSigned_mono hkn h))) xs

theorem IsNElementary.refl (n : ℕ) (M : Type w) [L.Structure M] :
    IsNElementary n (Embedding.refl L M) := fun _ _ _ => Iff.rfl

theorem IsNElementary.comp {n : ℕ} {M : Type w₁} {N : Type w₂} {P : Type w₃}
    [L.Structure M] [L.Structure N] [L.Structure P] {g : N ↪[L] P} {f : M ↪[L] N}
    (hg : IsNElementary n g) (hf : IsNElementary n f) : IsNElementary n (g.comp f) :=
  fun φ hφ xs => (hf φ hφ xs).trans (hg φ hφ (f ∘ xs))

theorem IsNElementary.of_elementaryEmbedding {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (f : M ↪ₑ[L] N) (n : ℕ) :
    IsNElementary n f.toEmbedding := by
  intro m φ _ xs
  have h := f.map_formula (φ.toFormula.relabel (Sum.elim Empty.elim id)) xs
  rw [Formula.realize_relabel, Formula.realize_relabel, BoundedFormula.realize_toFormula,
    BoundedFormula.realize_toFormula] at h
  have h1 : (xs ∘ Sum.elim Empty.elim id) = Sum.elim Empty.elim xs := by
    ext (e | i)
    · exact e.elim
    · rfl
  have h2 : ((f ∘ xs) ∘ Sum.elim Empty.elim id) = Sum.elim Empty.elim (f ∘ xs) := by
    ext (e | i)
    · exact e.elim
    · rfl
  rw [h1, h2] at h
  exact h.symm

theorem exists_isFinitaryExists_and_isFinitaryForall {α : Type uα} {m : ℕ}
    (φ : L.BoundedFormula α m) :
    ∃ n : ℕ, IsFinitaryExists n φ ∧ IsFinitaryForall n φ := by
  induction φ with
  | falsum | equal _ _ | rel _ _ => exact ⟨0, trivial, trivial⟩
  | imp φ ψ ihφ ihψ =>
    obtain ⟨n₁, he₁, ha₁⟩ := ihφ
    obtain ⟨n₂, he₂, ha₂⟩ := ihψ
    exact ⟨max n₁ n₂,
      ⟨finitaryAltSigned_mono (le_max_left n₁ n₂) ha₁,
       finitaryAltSigned_mono (le_max_right n₁ n₂) he₂⟩,
      ⟨finitaryAltSigned_mono (le_max_left n₁ n₂) he₁,
       finitaryAltSigned_mono (le_max_right n₁ n₂) ha₂⟩⟩
  | all φ ih =>
    obtain ⟨n, _, ha⟩ := ih
    refine ⟨n + 2, ?_, ?_⟩
    · exact (finitaryAltSigned_all_succ false (n + 1) φ).2
        ⟨Nat.succ_ne_zero n, finitaryAltSigned_succ ha⟩
    · exact (finitaryAltSigned_all_succ true (n + 1) φ).2
        (finitaryAltSigned_succ (finitaryAltSigned_succ ha))

theorem forall_isNElementary_iff_elementary {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] (f : M ↪[L] N) :
    (∀ n : ℕ, IsNElementary n f) ↔ ∃ g : M ↪ₑ[L] N, ⇑g = ⇑f := by
  constructor
  · intro hn
    refine ⟨⟨f, fun {m} φ xs => ?_⟩, rfl⟩
    let ψ : L.BoundedFormula Empty m := BoundedFormula.relabel (β := Empty) Sum.inr φ
    obtain ⟨n, hne, _⟩ := exists_isFinitaryExists_and_isFinitaryForall ψ
    have h := hn n ψ (.inl hne) xs
    have h1 : ψ.Realize Empty.elim xs ↔ φ.Realize xs := by
      simp only [ψ, BoundedFormula.realize_relabel, Formula.Realize]
      have hv : (Sum.elim (Empty.elim : Empty → M) (xs ∘ Fin.castAdd 0) ∘ Sum.inr) = xs := by
        ext i; simp [Fin.castAdd]
      rw [hv, Subsingleton.elim (α := Fin 0 → M) (xs ∘ Fin.natAdd m) default]
    have h2 : ψ.Realize Empty.elim (f ∘ xs) ↔ φ.Realize (f ∘ xs) := by
      simp only [ψ, BoundedFormula.realize_relabel, Formula.Realize]
      have hv : (Sum.elim (Empty.elim : Empty → N) ((f ∘ xs) ∘ Fin.castAdd 0) ∘ Sum.inr) =
          f ∘ xs := by
        ext i; simp [Fin.castAdd]
      rw [hv, Subsingleton.elim (α := Fin 0 → N) ((f ∘ xs) ∘ Fin.natAdd m) default]
    exact h2.symm.trans (h.symm.trans h1)
  · rintro ⟨g, hg⟩ n m φ hφ xs
    have := IsNElementary.of_elementaryEmbedding g n φ hφ xs
    simpa [hg] using this

private theorem finitaryAltSigned_restrictFreeVar {α β : Type*} [DecidableEq α] {m : ℕ}
    (s : Bool) (n : ℕ) (φ : L.BoundedFormula α m) (f : φ.freeVarFinset → β) :
    finitaryAltSigned s n (φ.restrictFreeVar f) ↔ finitaryAltSigned s n φ := by
  induction φ generalizing s n with
  | falsum | equal _ _ | rel _ _ => simp [BoundedFormula.restrictFreeVar, finitaryAltSigned]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [BoundedFormula.restrictFreeVar, finitaryAltSigned_imp, ih₁, ih₂]
  | all φ ih =>
    cases n with
    | zero => cases s <;> simp [BoundedFormula.restrictFreeVar, finitaryAltSigned]
    | succ n' =>
      change finitaryAltSigned s (n' + 1) (φ.restrictFreeVar f).all ↔ _
      rw [finitaryAltSigned_all_succ, finitaryAltSigned_all_succ]
      cases s with
      | false =>
        cases n' with
        | zero => simp
        | succ k =>
          simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, true_and]
          exact ih true (k + 1) f
      | true =>
        exact ih true (n' + 1) f

private theorem finitaryAltSigned_toFormula {α : Type*} :
    ∀ {m : ℕ} (s : Bool) (n : ℕ) (φ : L.BoundedFormula α m),
      finitaryAltSigned s n φ.toFormula ↔ finitaryAltSigned s n φ
  | _, _, _, .falsum => Iff.rfl
  | _, _, _, .equal _ _ => Iff.rfl
  | _, _, _, .rel _ _ => Iff.rfl
  | _, s, n, .imp φ ψ => by
    simp only [BoundedFormula.toFormula, finitaryAltSigned_imp,
      finitaryAltSigned_toFormula (!s) n φ, finitaryAltSigned_toFormula s n ψ]
  | _, s, n, .all φ => by
    cases n with
    | zero => cases s <;> simp [BoundedFormula.toFormula, finitaryAltSigned]
    | succ n' =>
      simp only [BoundedFormula.toFormula]
      rw [finitaryAltSigned_all_succ, finitaryAltSigned_all_succ]
      cases s <;> cases n' <;> simp [finitaryAltSigned_relabel, finitaryAltSigned_toFormula]

theorem IsNElementary.map_boundedFormula {n : ℕ} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] {f : M ↪[L] N} (hf : IsNElementary n f)
    {α : Type uα} {m : ℕ} (φ : L.BoundedFormula α m)
    (hφ : IsFinitaryExists n φ ∨ IsFinitaryForall n φ) (v : α → M) (xs : Fin m → M) :
    φ.Realize v xs ↔ φ.Realize (f ∘ v) (f ∘ xs) := by
  classical
  let e : ↥φ.freeVarFinset ≃ Fin φ.freeVarFinset.card := Finset.equivFin φ.freeVarFinset
  let k := φ.freeVarFinset.card + m
  let ψ : L.Formula (Fin φ.freeVarFinset.card ⊕ Fin m) :=
    (φ.restrictFreeVar (id : ↥φ.freeVarFinset → ↥φ.freeVarFinset)).toFormula.relabel
      (Sum.map e id)
  let ψ_f : L.Formula (Fin k) := ψ.relabel finSumFinEquiv
  let ψ₀ : L.BoundedFormula Empty k :=
    BoundedFormula.relabel (β := Empty) (Sum.inr : Fin k → Empty ⊕ Fin k) ψ_f
  have hψ₀ : IsFinitaryExists n ψ₀ ∨ IsFinitaryForall n ψ₀ := by
    have hres : ∀ s, finitaryAltSigned s n ψ₀ ↔ finitaryAltSigned s n φ := fun s => by
      simp only [ψ₀, ψ_f, ψ, Formula.relabel, finitaryAltSigned_relabel,
        finitaryAltSigned_toFormula, finitaryAltSigned_restrictFreeVar]
    exact hφ.elim (fun h => .inl ((hres false).2 h)) (fun h => .inr ((hres true).2 h))
  let ys : Fin k → M := Sum.elim (fun i => v (e.symm i).1) xs ∘ finSumFinEquiv.symm
  have h := hf ψ₀ hψ₀ ys
  have hleft : ∀ i : Fin φ.freeVarFinset.card,
      finSumFinEquiv.symm (Fin.castAdd m i) = Sum.inl i := fun i =>
    finSumFinEquiv.symm_apply_apply (Sum.inl i)
  have hright : ∀ i : Fin m,
      finSumFinEquiv.symm (Fin.natAdd φ.freeVarFinset.card i) = Sum.inr i := fun i =>
    finSumFinEquiv.symm_apply_apply (Sum.inr i)
  have hm : ψ₀.Realize Empty.elim ys ↔ φ.Realize v xs := by
    rw [BoundedFormula.realize_relabel]
    have hv : (Sum.elim (Empty.elim : Empty → M) (ys ∘ Fin.castAdd 0) ∘ Sum.inr) = ys := by
      ext i; simp [Fin.castAdd]
    rw [hv, Subsingleton.elim (α := Fin 0 → M) (ys ∘ Fin.natAdd k) default]
    change ψ_f.Realize ys ↔ φ.Realize v xs
    simp only [ψ_f, ψ, Formula.realize_relabel, BoundedFormula.realize_toFormula]
    have heq₁ : ((ys ∘ finSumFinEquiv) ∘ Sum.map e id) ∘ Sum.inl =
        fun a : φ.freeVarFinset => v a.1 := by
      ext a
      change ys (Fin.castAdd m (e a)) = v a.1
      simp [ys, hleft, e]
    have heq₂ : ((ys ∘ finSumFinEquiv) ∘ Sum.map e id) ∘ Sum.inr = xs := by
      ext i
      change ys (Fin.natAdd φ.freeVarFinset.card i) = xs i
      simp [ys, hright]
    rw [heq₁, heq₂]
    exact BoundedFormula.realize_restrictFreeVar v (fun _ => rfl)
  have hn : ψ₀.Realize Empty.elim (f ∘ ys) ↔ φ.Realize (f ∘ v) (f ∘ xs) := by
    rw [BoundedFormula.realize_relabel]
    have hv : (Sum.elim (Empty.elim : Empty → N) ((f ∘ ys) ∘ Fin.castAdd 0) ∘ Sum.inr) =
        f ∘ ys := by
      ext i; simp [Fin.castAdd]
    rw [hv, Subsingleton.elim (α := Fin 0 → N) ((f ∘ ys) ∘ Fin.natAdd k) default]
    change ψ_f.Realize (f ∘ ys) ↔ φ.Realize (f ∘ v) (f ∘ xs)
    simp only [ψ_f, ψ, Formula.realize_relabel, BoundedFormula.realize_toFormula]
    have heq₁ : (((f ∘ ys) ∘ finSumFinEquiv) ∘ Sum.map e id) ∘ Sum.inl =
        fun a : φ.freeVarFinset => f (v a.1) := by
      ext a
      change f (ys (Fin.castAdd m (e a))) = f (v a.1)
      simp [ys, hleft, e]
    have heq₂ : (((f ∘ ys) ∘ finSumFinEquiv) ∘ Sum.map e id) ∘ Sum.inr = f ∘ xs := by
      ext i
      change f (ys (Fin.natAdd φ.freeVarFinset.card i)) = f (xs i)
      simp [ys, hright]
    rw [heq₁, heq₂]
    exact BoundedFormula.realize_restrictFreeVar (f ∘ v) (fun _ => rfl)
  exact hm.symm.trans (h.trans hn)

/-- A substructure `S` of `M` is *`n`-elementary* (`S ⪯ₙ M`) if its inclusion is `n`-elementary. -/
def Substructure.IsNElementary (n : ℕ) {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (S : L.Substructure M) : Prop :=
  Papers.arxiv_2209_05615.IsNElementary n S.subtype

theorem Substructure.isNElementary_zero {M : Type w} [L.Structure M] (S : L.Substructure M) :
    Substructure.IsNElementary 0 S :=
  (isNElementary_zero_iff S.subtype).2 trivial

theorem Substructure.forall_isNElementary_iff_isElementary {M : Type w} [L.Structure M]
    (S : L.Substructure M) :
    (∀ n : ℕ, Substructure.IsNElementary n S) ↔ S.IsElementary := by
  simp only [Substructure.IsElementary, Substructure.IsNElementary,
    forall_isNElementary_iff_elementary]
  constructor
  · rintro ⟨g, hg⟩ n φ x
    have := g.map_formula φ x
    simpa [hg] using this
  · intro h
    exact ⟨⟨S.subtype, fun _ φ x => h φ x⟩, rfl⟩

/-- Two parameter tuples `(M, v₁)` and `(N, v₂)` are *`n`-elementarily equivalent* (`≡ₙ`) when
they agree on all finitary $\exists_n$ and $\forall_n$ `L`-formulas. -/
def NElementaryEquivalent (L : Language.{u, v}) (n : ℕ) {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] {α : Type uα} (v₁ : α → M) (v₂ : α → N) : Prop :=
  ∀ φ : L.Formula α, (IsFinitaryExists n φ ∨ IsFinitaryForall n φ) →
    (φ.Realize v₁ ↔ φ.Realize v₂)

/-- Full elementary equivalence of parameter tuples `(M, v₁) ≡ (N, v₂)`. -/
def TupleElementaryEquivalent (L : Language.{u, v}) {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] {α : Type uα} (v₁ : α → M) (v₂ : α → N) : Prop :=
  ∀ φ : L.Formula α, φ.Realize v₁ ↔ φ.Realize v₂

theorem NElementaryEquivalent.of_le {k n : ℕ} (hkn : k ≤ n) {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] {α : Type uα} {v₁ : α → M} {v₂ : α → N}
    (h : NElementaryEquivalent L n v₁ v₂) : NElementaryEquivalent L k v₁ v₂ := fun φ hφ =>
  h φ (hφ.elim (fun hx => .inl (finitaryAltSigned_mono hkn hx))
    (fun ha => .inr (finitaryAltSigned_mono hkn ha)))

theorem NElementaryEquivalent.symm {n : ℕ} {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] {α : Type uα} {v₁ : α → M} {v₂ : α → N}
    (h : NElementaryEquivalent L n v₁ v₂) : NElementaryEquivalent L n v₂ v₁ :=
  fun φ hφ => (h φ hφ).symm

theorem NElementaryEquivalent.trans {n : ℕ} {M : Type w₁} {N : Type w₂} {P : Type w₃}
    [L.Structure M] [L.Structure N] [L.Structure P] {α : Type uα}
    {v₁ : α → M} {v₂ : α → N} {v₃ : α → P}
    (h₁₂ : NElementaryEquivalent L n v₁ v₂) (h₂₃ : NElementaryEquivalent L n v₂ v₃) :
    NElementaryEquivalent L n v₁ v₃ :=
  fun φ hφ => (h₁₂ φ hφ).trans (h₂₃ φ hφ)

theorem forall_nElementaryEquivalent_iff_tupleElementaryEquivalent
    {M : Type w₁} {N : Type w₂} [L.Structure M] [L.Structure N] {α : Type uα}
    (v₁ : α → M) (v₂ : α → N) :
    (∀ n : ℕ, NElementaryEquivalent L n v₁ v₂) ↔ TupleElementaryEquivalent L v₁ v₂ := by
  refine ⟨fun h φ => ?_, fun h n φ _ => h φ⟩
  obtain ⟨n, hne, _⟩ := exists_isFinitaryExists_and_isFinitaryForall φ
  exact h n φ (.inl hne)

/-- Single-sorted elementary amalgamation over tuple-elementarily-equivalent tuples. -/
theorem exists_elementary_amalgamation_of_tuple_equiv {M : Type w₁} {N : Type w₂}
    [L.Structure M] [L.Structure N] {α : Type uα} {v₁ : α → M} {v₂ : α → N}
    (heq : TupleElementaryEquivalent L v₁ v₂) :
    ∃ (P : Type (max u v w₁ w₂)) (_ : L.Structure P)
      (j₁ : M ↪ₑ[L] P) (j₂ : N ↪ₑ[L] P), j₁ ∘ v₁ = j₂ ∘ v₂ := by
  classical
  let L_ms := MSLanguage.ofSingleSorted L
  let M_ms : Unit → Type w₁ := fun _ => M
  let N_ms : Unit → Type w₂ := fun _ => N
  let A : Unit → Set M := fun _ => Set.range v₁
  let f : ∀ s : Unit, ↥(A s) → N_ms s := fun _ x => v₂ x.2.choose
  have hf_val : ∀ a : α, v₂ (⟨v₁ a, a, rfl⟩ : ↥(A ())).2.choose = v₂ a := by
    intro a
    let b := (⟨v₁ a, a, rfl⟩ : ↥(A ())).2.choose
    have hb : v₁ b = v₁ a := (⟨v₁ a, a, rfl⟩ : ↥(A ())).2.choose_spec
    exact (heq (Term.equal (.var b) (.var a)) :
      (Term.equal (.var b) (.var a) : L.Formula α).Realize v₁ ↔ _).1 hb
  have hf_pe : MSLanguage.IsPartialElementary L_ms f := by
    intro Δ φ w
    let c : MSLanguage.BVar Δ () → α := fun u => (w () u).2.choose
    have hc₁ : ∀ s (u : MSLanguage.BVar Δ s), (w s u).1 = v₁ (c u) := fun s u => by
      cases s; exact (w () u).2.choose_spec.symm
    have hc₂ : ∀ s (u : MSLanguage.BVar Δ s), f s (w s u) = v₂ (c u) := fun s u => by
      cases s; rfl
    let φ₁ : (MSLanguage.ofSingleSorted L).MSFormula (fun _ : Unit => α) :=
      φ.relabelFree (fun ⦃s⦄ u => by cases s; exact c u)
    have hm : φ.Realize (M := M_ms) (fun s u => (w s u).1) ↔
        (MSLanguage.MSFormula.equivSingleSorted φ₁).Realize v₁ := by
      rw [MSLanguage.MSFormula.realize_equivSingleSorted]
      simp only [φ₁, MSLanguage.MSFormula.realize_iff,
        MSLanguage.MSBoundedFormula.realize_relabelFree]
      exact Eq.to_iff (congrArg
        (fun v => MSLanguage.MSBoundedFormula.Realize φ v MSLanguage.BVar.elimNil)
        (funext fun s => funext (hc₁ s)))
    have hn : φ.Realize (M := N_ms) (fun s u => f s (w s u)) ↔
        (MSLanguage.MSFormula.equivSingleSorted φ₁).Realize v₂ := by
      rw [MSLanguage.MSFormula.realize_equivSingleSorted]
      simp only [φ₁, MSLanguage.MSFormula.realize_iff,
        MSLanguage.MSBoundedFormula.realize_relabelFree]
      exact Eq.to_iff (congrArg
        (fun v => MSLanguage.MSBoundedFormula.Realize φ v MSLanguage.BVar.elimNil)
        (funext fun s => funext (hc₂ s)))
    exact hm.trans ((heq (MSLanguage.MSFormula.equivSingleSorted φ₁)).trans hn.symm)
  obtain ⟨P_ms, instP, j_ms, f_ms, hcomm⟩ := MSLanguage.exists_elementary_amalgamation hf_pe
  let _ : L.Structure (P_ms ()) :=
    (MSLanguage.MSStructure.equivSingleSorted (L₀ := L)).toFun instP
  let j₁ := MSLanguage.ElementaryEmbedding.equivSingleSorted (N := P_ms ()) f_ms
  let j₂ := MSLanguage.ElementaryEmbedding.equivSingleSorted (N := P_ms ()) j_ms
  refine ⟨P_ms (), inferInstance, j₁, j₂, funext fun a => ?_⟩
  have h := hcomm () ⟨v₁ a, a, rfl⟩
  exact h.trans (congrArg (j_ms.toFun ()) (hf_val a))

/-- Single-sorted elementary amalgamation over elementary embeddings `g : A ↪ₑ[L] M` and
`h : A ↪ₑ[L] N`. -/
theorem exists_elementary_amalgamation_of_elementary_maps {A : Type w₁} {M : Type w₂}
    {N : Type w₃} [L.Structure A] [L.Structure M] [L.Structure N]
    (g : A ↪ₑ[L] M) (h : A ↪ₑ[L] N) :
    ∃ (P : Type (max u v w₂ w₃)) (_ : L.Structure P)
      (j₁ : M ↪ₑ[L] P) (j₂ : N ↪ₑ[L] P), j₁.comp g = j₂.comp h := by
  have heq : TupleElementaryEquivalent L ⇑g ⇑h := fun φ =>
    (g.map_formula φ id).trans (h.map_formula φ id).symm
  obtain ⟨P, _, j₁, j₂, hcomm⟩ := exists_elementary_amalgamation_of_tuple_equiv heq
  exact ⟨P, inferInstance, j₁, j₂, by ext a; exact congrFun hcomm a⟩

end NElementarityAndAmalgamation

end Papers.arxiv_2209_05615
