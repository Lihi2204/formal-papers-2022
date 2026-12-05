module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, "Lower Bounds for Subset Sum in
   Resolution with Modular Counting", arXiv:2202.08214, https://arxiv.org/abs/2202.08214.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08214.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modular Resolution Proof Systems `Res(lin_{𝔽_p})` and `Res(lin^≠_{𝔽_p})`

This module formalizes Section 2.1 (`gacr.tex:367-408`) and the first half of Section 3
(`gacr.tex:434-488`) of Fedor Part, *Lower Bounds for Subset Sum in Resolution with Modular
Counting* (`arXiv:2202.08214`):

1. **Boolean image `boolImage p f`** of a linear form `f : Fin n → ZMod p`.
2. **`Res(lin_{𝔽_p})`** (`ResLinClause`, `ResLinStep`, `ResLinDeriv`, `ResLinRefutation`,
   `TreeResLinDeriv`, `TreeResLinRefutation`, soundness).
3. **`Res(lin^≠_{𝔽_p})`** (`ResLinNeqClause`, `ResLinNeqStep`, `ResLinNeqDeriv`,
   `ResLinNeqRefutation`, `TreeResLinNeqDeriv`, `TreeResLinNeqRefutation`, soundness).
4. **Constructive polynomial-size simulation of `Res(lin^≠_{𝔽_p})` by `Res(lin_{𝔽_p})`**
   (Proposition at `gacr.tex:471-488`): proves `resLin_derive_boolImage` (`O(p n)` lines),
   `resLin_refute_imAv` (`O(p^2)` lines), and `resLin_simulates_resLinNeq` unconditionally under
   standard Lean axioms.
-/

public section

namespace Papers.arxiv_2202_08214

open Finset

/-! ### Boolean image `f({0, 1}^n)` of a linear form -/

/-- The Boolean image `f({0, 1}^n) ⊆ ZMod p` of a linear form `f : Fin n → ZMod p`. -/
def boolImage (p : ℕ) {n : ℕ} (f : Fin n → ZMod p) : Finset (ZMod p) :=
  Finset.univ.image fun x : Fin n → Bool ↦ ∑ i : Fin n, f i * boolVec p x i

theorem mem_boolImage_iff {p n : ℕ} (f : Fin n → ZMod p) (a : ZMod p) :
    a ∈ boolImage p f ↔ ∃ x : Fin n → Bool, (∑ i : Fin n, f i * boolVec p x i) = a := by
  simp [boolImage]

theorem zero_mem_boolImage {p n : ℕ} (f : Fin n → ZMod p) : (0 : ZMod p) ∈ boolImage p f := by
  rw [mem_boolImage_iff]
  exact ⟨fun _ ↦ false, by simp [boolVec_apply]⟩

theorem boolImage_nonempty {p n : ℕ} (f : Fin n → ZMod p) : (boolImage p f).Nonempty :=
  ⟨0, zero_mem_boolImage f⟩

theorem evalForm_mem_boolImage {p n : ℕ} (e : LinEq p n) (x : Fin n → Bool) :
    e.evalForm (boolVec p x) ∈ boolImage p e.coeff := by
  rw [mem_boolImage_iff, LinEq.evalForm_eq_sum]
  exact ⟨x, rfl⟩

@[simp]
theorem boolImage_zero (p n : ℕ) : boolImage p (0 : Fin n → ZMod p) = {0} := by
  ext a
  simp only [mem_boolImage_iff, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    Finset.mem_singleton]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨fun _ ↦ false, h.symm⟩⟩

@[simp]
theorem boolImage_single (p : ℕ) {n : ℕ} (i : Fin n) :
    boolImage p (Pi.single i (1 : ZMod p)) = {0, 1} := by
  ext a
  simp only [mem_boolImage_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, rfl⟩
    have hsum : (∑ j : Fin n, (Pi.single i (1 : ZMod p) : Fin n → ZMod p) j * boolVec p x j) =
        boolVec p x i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    cases hx : x i <;> simp [boolVec_apply, hx]
  · rintro (rfl | rfl)
    · exact ⟨fun _ ↦ false, by simp [boolVec_apply]⟩
    · refine ⟨fun j ↦ decide (j = i), ?_⟩
      rw [Finset.sum_eq_single i]
      · simp [boolVec_apply]
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi

theorem boolImage_card_le {p n : ℕ} [NeZero p] (f : Fin n → ZMod p) :
    (boolImage p f).card ≤ p := by
  have h := Finset.card_le_univ (boolImage p f)
  simpa [ZMod.card] using h

/-! ### Proof system `Res(lin_{𝔽_p})` (`gacr.tex:367-408`) -/

/-- A `Res(lin_{𝔽_p})` clause: a finite disjunction of linear equations over `ZMod p`. -/
abbrev ResLinClause (p n : ℕ) := Finset (LinEq p n)

namespace ResLinClause

/-- The Boolean axiom `x_i = 0 ∨ x_i = 1` for variable `i`. -/
def boolAxiom (p : ℕ) {n : ℕ} (i : Fin n) : ResLinClause p n :=
  {LinEq.varEq i 0, LinEq.varEq i 1}

theorem boolAxiom_eq (p : ℕ) {n : ℕ} (i : Fin n) :
    boolAxiom p i = {LinEq.varEq i 0, LinEq.varEq i 1} := by rfl

/-- Boolean satisfaction of a `Res(lin_{𝔽_p})` clause: at least one disjunct holds on `x`. -/
def BoolSat {p n : ℕ} (C : ResLinClause p n) (x : Fin n → Bool) : Prop :=
  ∃ e ∈ C, e.BoolSat x

theorem boolSat_iff {p n : ℕ} (C : ResLinClause p n) (x : Fin n → Bool) :
    C.BoolSat x ↔ ∃ e ∈ C, e.BoolSat x := Iff.rfl

theorem boolSat_boolAxiom {p n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (boolAxiom p i).BoolSat x := by
  rw [boolSat_iff]
  cases hx : x i
  · exact ⟨LinEq.varEq i 0, by simp [boolAxiom],
      by simp [LinEq.boolSat_iff, boolVec_apply, hx]⟩
  · exact ⟨LinEq.varEq i 1, by simp [boolAxiom],
      by simp [LinEq.boolSat_iff, boolVec_apply, hx]⟩

theorem not_boolSat_empty {p n : ℕ} (x : Fin n → Bool) : ¬ (∅ : ResLinClause p n).BoolSat x := by
  rintro ⟨_, h, _⟩
  exact Finset.notMem_empty _ h

end ResLinClause

/-- Single valid inference step in `Res(lin_{𝔽_p})` (`gacr.tex:377-402`): initial clause,
Boolean axiom, Resolution, Simplification, or Weakening. -/
def ResLinStep {p n : ℕ} (Φ : Set (ResLinClause p n)) (prev : List (ResLinClause p n))
    (C : ResLinClause p n) : Prop :=
  C ∈ Φ ∨
  (∃ i : Fin n, C = ResLinClause.boolAxiom p i) ∨
  (∃ C₁ ∈ prev, ∃ C₂ ∈ prev, ∃ e₁ e₂ : LinEq p n, ∃ C' D' : ResLinClause p n,
    ∃ α β : ZMod p, C₁ = insert e₁ C' ∧ C₂ = insert e₂ D' ∧
      C = insert (α • e₁ + β • e₂) (C' ∪ D')) ∨
  (∃ C₁ ∈ prev, ∃ e : LinEq p n, e.coeff = 0 ∧ e.rhs ≠ 0 ∧ C₁ = insert e C) ∨
  (∃ C₁ ∈ prev, ∃ e : LinEq p n, C = insert e C₁)

/-- A valid sequence of `Res(lin_{𝔽_p})` derivation lines from `Φ`. -/
def ResLinSeq {p n : ℕ} (Φ : Set (ResLinClause p n)) (lines : List (ResLinClause p n)) : Prop :=
  ∀ i : Fin lines.length, ResLinStep Φ (lines.take i.1) (lines.get i)

/-- A `Res(lin_{𝔽_p})` DAG derivation of `target` from a set of linear clauses `Φ`
(`gacr.tex:403-407`). -/
structure ResLinDeriv {p n : ℕ} (Φ : Set (ResLinClause p n)) (target : ResLinClause p n) where
  /-- Sequence of proof lines `(D_1, ..., D_s)`. -/
  lines : List (ResLinClause p n)
  /-- The sequence is nonempty. -/
  nonempty : lines ≠ []
  /-- Every line is justified from `Φ`, Boolean axioms, or earlier lines. -/
  valid : ResLinSeq Φ lines
  /-- The last line is `target`. -/
  conclusion : lines.getLast nonempty = target

/-- Size (number of proof lines) of a `Res(lin_{𝔽_p})` derivation. -/
def ResLinDeriv.size {p n : ℕ} {Φ : Set (ResLinClause p n)} {target : ResLinClause p n}
    (π : ResLinDeriv Φ target) : ℕ :=
  π.lines.length

/-- A `Res(lin_{𝔽_p})` refutation is a derivation of the empty clause `∅` (`gacr.tex:406-407`). -/
abbrev ResLinRefutation {p n : ℕ} (Φ : Set (ResLinClause p n)) :=
  ResLinDeriv Φ ∅

/-- Unit-clause encoding of a linear equation system `F` in `Res(lin_{𝔽_p})`. -/
def eqSetToResLinClauses {p n : ℕ} (F : Set (LinEq p n)) : Set (ResLinClause p n) :=
  (fun e ↦ ({e} : ResLinClause p n)) '' F

theorem mem_eqSetToResLinClauses_iff {p n : ℕ} (F : Set (LinEq p n)) (C : ResLinClause p n) :
    C ∈ eqSetToResLinClauses F ↔ ∃ e ∈ F, {e} = C := Iff.rfl

private theorem resLinStep_sound {p n : ℕ} {Φ : Set (ResLinClause p n)}
    {prev : List (ResLinClause p n)} {C : ResLinClause p n} {x : Fin n → Bool}
    (hΦ : ∀ D ∈ Φ, D.BoolSat x) (hprev : ∀ D ∈ prev, D.BoolSat x)
    (hstep : ResLinStep Φ prev C) : C.BoolSat x := by
  rcases hstep with hmem | ⟨i, rfl⟩ | ⟨C₁, h₁, C₂, h₂, e₁, e₂, C', D', α, β, rfl, rfl, rfl⟩ |
    ⟨C₁, h₁, e, hc, hr, rfl⟩ | ⟨C₁, h₁, e, rfl⟩
  · exact hΦ C hmem
  · exact ResLinClause.boolSat_boolAxiom i x
  · obtain ⟨d₁, hd₁, hsat₁⟩ := hprev _ h₁
    obtain ⟨d₂, hd₂, hsat₂⟩ := hprev _ h₂
    rcases Finset.mem_insert.mp hd₁ with rfl | hd₁'
    · rcases Finset.mem_insert.mp hd₂ with rfl | hd₂'
      · refine ⟨α • d₁ + β • d₂, Finset.mem_insert_self _ _, ?_⟩
        rw [LinEq.boolSat_iff] at hsat₁ hsat₂ ⊢
        simp [hsat₁, hsat₂]
      · exact ⟨d₂, Finset.mem_insert_of_mem (Finset.mem_union_right _ hd₂'), hsat₂⟩
    · exact ⟨d₁, Finset.mem_insert_of_mem (Finset.mem_union_left _ hd₁'), hsat₁⟩
  · obtain ⟨d, hd, hsat⟩ := hprev _ h₁
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · rw [LinEq.boolSat_iff, LinEq.evalForm_eq_sum] at hsat
      have h0 : (∑ i : Fin n, d.coeff i * boolVec p x i) = 0 := by simp [hc]
      rw [h0] at hsat
      exact absurd hsat.symm hr
    · exact ⟨d, hd', hsat⟩
  · obtain ⟨d, hd, hsat⟩ := hprev _ h₁
    exact ⟨d, Finset.mem_insert_of_mem hd, hsat⟩

/-- Soundness of `Res(lin_{𝔽_p})`: every derivable clause is satisfied by every Boolean solution
of `Φ`. -/
theorem ResLinDeriv.sound {p n : ℕ} {Φ : Set (ResLinClause p n)} {target : ResLinClause p n}
    (π : ResLinDeriv Φ target) {x : Fin n → Bool} (hΦ : ∀ C ∈ Φ, C.BoolSat x) :
    target.BoolSat x := by
  have hall : ∀ k ≤ π.lines.length, ∀ C ∈ π.lines.take k, C.BoolSat x := by
    intro k
    induction k with
    | zero => intro _ C hC; simp at hC
    | succ k ih =>
      intro hk C hC
      have hk_lt : k < π.lines.length := by omega
      have htake : π.lines.take (k + 1) = π.lines.take k ++ [π.lines.get ⟨k, hk_lt⟩] := by
        simp [List.get_eq_getElem]
      rw [htake, List.mem_append, List.mem_singleton] at hC
      rcases hC with hC | rfl
      · exact ih (by omega) C hC
      · exact resLinStep_sound hΦ (ih (by omega)) (π.valid ⟨k, hk_lt⟩)
  have hlast : target ∈ π.lines.take π.lines.length := by
    rw [List.take_length]
    have hm := List.getLast_mem π.nonempty
    rwa [π.conclusion] at hm
  exact hall π.lines.length le_rfl target hlast

/-- Any `Res(lin_{𝔽_p})` refutation of a linear system `F` certifies that `F` is 0-1
unsatisfiable. -/
theorem ResLinRefutation.not_boolSatSet {p n : ℕ} {F : Set (LinEq p n)}
    (π : ResLinRefutation (eqSetToResLinClauses F)) : ¬ BoolSatSet F := by
  intro hsat
  obtain ⟨x, hx⟩ := (boolSatSet_iff F).mp hsat
  have hΦ : ∀ C ∈ eqSetToResLinClauses F, C.BoolSat x := by
    rintro _ ⟨e, he, rfl⟩
    exact ⟨e, Finset.mem_singleton_self e, hx e he⟩
  exact ResLinClause.not_boolSat_empty x (π.sound hΦ)

/-- A tree-like `Res(lin_{𝔽_p})` derivation (`gacr.tex:403-407`, tree-like fragment). -/
inductive TreeResLinDeriv {p n : ℕ} (Φ : Set (ResLinClause p n)) : ResLinClause p n → Type where
  /-- Initial clause from `Φ`. -/
  | axiom_mem {C : ResLinClause p n} (hC : C ∈ Φ) : TreeResLinDeriv Φ C
  /-- Boolean axiom `x_i = 0 ∨ x_i = 1`. -/
  | boolAxiom (i : Fin n) : TreeResLinDeriv Φ (ResLinClause.boolAxiom p i)
  /-- Resolution inference. -/
  | resolution {C D : ResLinClause p n} {e₁ e₂ : LinEq p n} (α β : ZMod p)
      (d₁ : TreeResLinDeriv Φ (insert e₁ C)) (d₂ : TreeResLinDeriv Φ (insert e₂ D)) :
      TreeResLinDeriv Φ (insert (α • e₁ + β • e₂) (C ∪ D))
  /-- Simplification of a contradictory constant equation `0 = a` (`a ≠ 0`). -/
  | simplify {C : ResLinClause p n} {e : LinEq p n} (hc : e.coeff = 0) (hr : e.rhs ≠ 0)
      (d : TreeResLinDeriv Φ (insert e C)) : TreeResLinDeriv Φ C
  /-- Weakening by an equation `e`. -/
  | weaken {C : ResLinClause p n} (e : LinEq p n) (d : TreeResLinDeriv Φ C) :
      TreeResLinDeriv Φ (insert e C)

/-- Tree-like `Res(lin_{𝔽_p})` refutation of `Φ`. -/
abbrev TreeResLinRefutation {p n : ℕ} (Φ : Set (ResLinClause p n)) :=
  TreeResLinDeriv Φ ∅

namespace TreeResLinDeriv

/-- Total number of nodes (size) of a tree-like `Res(lin_{𝔽_p})` derivation. -/
def size {p n : ℕ} {Φ : Set (ResLinClause p n)} : ∀ {C}, TreeResLinDeriv Φ C → ℕ
  | _, .axiom_mem _ => 1
  | _, .boolAxiom _ => 1
  | _, .resolution _ _ d₁ d₂ => 1 + d₁.size + d₂.size
  | _, .simplify _ _ d => 1 + d.size
  | _, .weaken _ d => 1 + d.size

/-- Number of leaves of a tree-like `Res(lin_{𝔽_p})` derivation. -/
def leafCount {p n : ℕ} {Φ : Set (ResLinClause p n)} : ∀ {C}, TreeResLinDeriv Φ C → ℕ
  | _, .axiom_mem _ => 1
  | _, .boolAxiom _ => 1
  | _, .resolution _ _ d₁ d₂ => d₁.leafCount + d₂.leafCount
  | _, .simplify _ _ d => d.leafCount
  | _, .weaken _ d => d.leafCount

@[simp] theorem size_axiom_mem {p n : ℕ} {Φ : Set (ResLinClause p n)} {C : ResLinClause p n}
    (hC : C ∈ Φ) : (TreeResLinDeriv.axiom_mem hC).size = 1 := by rfl

@[simp] theorem size_boolAxiom {p n : ℕ} {Φ : Set (ResLinClause p n)} (i : Fin n) :
    (TreeResLinDeriv.boolAxiom (Φ := Φ) i).size = 1 := by rfl

@[simp] theorem size_resolution {p n : ℕ} {Φ : Set (ResLinClause p n)}
    {C D : ResLinClause p n} {e₁ e₂ : LinEq p n} (α β : ZMod p)
    (d₁ : TreeResLinDeriv Φ (insert e₁ C)) (d₂ : TreeResLinDeriv Φ (insert e₂ D)) :
    (TreeResLinDeriv.resolution α β d₁ d₂).size = 1 + d₁.size + d₂.size := by rfl

@[simp] theorem size_simplify {p n : ℕ} {Φ : Set (ResLinClause p n)} {C : ResLinClause p n}
    {e : LinEq p n} (hc : e.coeff = 0) (hr : e.rhs ≠ 0) (d : TreeResLinDeriv Φ (insert e C)) :
    (TreeResLinDeriv.simplify hc hr d).size = 1 + d.size := by rfl

@[simp] theorem size_weaken {p n : ℕ} {Φ : Set (ResLinClause p n)} {C : ResLinClause p n}
    (e : LinEq p n) (d : TreeResLinDeriv Φ C) :
    (TreeResLinDeriv.weaken e d).size = 1 + d.size := by rfl

@[simp] theorem leafCount_axiom_mem {p n : ℕ} {Φ : Set (ResLinClause p n)} {C : ResLinClause p n}
    (hC : C ∈ Φ) : (TreeResLinDeriv.axiom_mem hC).leafCount = 1 := by rfl

@[simp] theorem leafCount_boolAxiom {p n : ℕ} {Φ : Set (ResLinClause p n)} (i : Fin n) :
    (TreeResLinDeriv.boolAxiom (Φ := Φ) i).leafCount = 1 := by rfl

@[simp] theorem leafCount_resolution {p n : ℕ} {Φ : Set (ResLinClause p n)}
    {C D : ResLinClause p n} {e₁ e₂ : LinEq p n} (α β : ZMod p)
    (d₁ : TreeResLinDeriv Φ (insert e₁ C)) (d₂ : TreeResLinDeriv Φ (insert e₂ D)) :
    (TreeResLinDeriv.resolution α β d₁ d₂).leafCount = d₁.leafCount + d₂.leafCount := by rfl

@[simp] theorem leafCount_simplify {p n : ℕ} {Φ : Set (ResLinClause p n)} {C : ResLinClause p n}
    {e : LinEq p n} (hc : e.coeff = 0) (hr : e.rhs ≠ 0) (d : TreeResLinDeriv Φ (insert e C)) :
    (TreeResLinDeriv.simplify hc hr d).leafCount = d.leafCount := by rfl

@[simp] theorem leafCount_weaken {p n : ℕ} {Φ : Set (ResLinClause p n)} {C : ResLinClause p n}
    (e : LinEq p n) (d : TreeResLinDeriv Φ C) :
    (TreeResLinDeriv.weaken e d).leafCount = d.leafCount := by rfl

theorem leafCount_le_size {p n : ℕ} {Φ : Set (ResLinClause p n)} :
    ∀ {C} (d : TreeResLinDeriv Φ C), d.leafCount ≤ d.size
  | _, .axiom_mem _ => le_rfl
  | _, .boolAxiom _ => le_rfl
  | _, .resolution _ _ d₁ d₂ => by
    have h₁ := d₁.leafCount_le_size
    have h₂ := d₂.leafCount_le_size
    simp only [leafCount, size]; omega
  | _, .simplify _ _ d => by
    have h := d.leafCount_le_size
    simp only [leafCount, size]; omega
  | _, .weaken _ d => by
    have h := d.leafCount_le_size
    simp only [leafCount, size]; omega

/-- Soundness of tree-like `Res(lin_{𝔽_p})`. -/
theorem sound {p n : ℕ} {Φ : Set (ResLinClause p n)} {x : Fin n → Bool}
    (hΦ : ∀ C ∈ Φ, C.BoolSat x) :
    ∀ {C}, TreeResLinDeriv Φ C → C.BoolSat x
  | _, .axiom_mem hC => hΦ _ hC
  | _, .boolAxiom i => ResLinClause.boolSat_boolAxiom i x
  | _, .resolution α β d₁ d₂ => by
    obtain ⟨e₁', he₁', hsat₁⟩ := d₁.sound hΦ
    obtain ⟨e₂', he₂', hsat₂⟩ := d₂.sound hΦ
    rcases Finset.mem_insert.mp he₁' with rfl | he₁''
    · rcases Finset.mem_insert.mp he₂' with rfl | he₂''
      · refine ⟨α • e₁' + β • e₂', Finset.mem_insert_self _ _, ?_⟩
        rw [LinEq.boolSat_iff] at hsat₁ hsat₂ ⊢
        simp [hsat₁, hsat₂]
      · exact ⟨e₂', Finset.mem_insert_of_mem (Finset.mem_union_right _ he₂''), hsat₂⟩
    · exact ⟨e₁', Finset.mem_insert_of_mem (Finset.mem_union_left _ he₁''), hsat₁⟩
  | _, .simplify hc hr d => by
    obtain ⟨e', he', hsat⟩ := d.sound hΦ
    rcases Finset.mem_insert.mp he' with rfl | he''
    · rw [LinEq.boolSat_iff, LinEq.evalForm_eq_sum] at hsat
      have h0 : (∑ i : Fin n, e'.coeff i * boolVec p x i) = 0 := by simp [hc]
      rw [h0] at hsat
      exact absurd hsat.symm hr
    · exact ⟨e', he'', hsat⟩
  | _, .weaken _ d => by
    obtain ⟨e', he', hsat⟩ := d.sound hΦ
    exact ⟨e', Finset.mem_insert_of_mem he', hsat⟩

end TreeResLinDeriv

/-! ### Proof system `Res(lin^≠_{𝔽_p})` (`gacr.tex:434-470`) -/

/-- A `Res(lin^≠_{𝔽_p})` clause: a finite disjunction of linear inequalities `e.coeff · x ≠ e.rhs`
over `ZMod p`. -/
abbrev ResLinNeqClause (p n : ℕ) := Finset (LinEq p n)

namespace ResLinNeqClause

/-- Boolean satisfaction of a `Res(lin^≠_{𝔽_p})` clause: at least one inequality holds on `x`. -/
def BoolSat {p n : ℕ} (C : ResLinNeqClause p n) (x : Fin n → Bool) : Prop :=
  ∃ e ∈ C, ¬ e.BoolSat x

theorem boolSat_iff {p n : ℕ} (C : ResLinNeqClause p n) (x : Fin n → Bool) :
    C.BoolSat x ↔ ∃ e ∈ C, ¬ e.BoolSat x := Iff.rfl

theorem not_boolSat_empty {p n : ℕ} (x : Fin n → Bool) :
    ¬ (∅ : ResLinNeqClause p n).BoolSat x := by
  rintro ⟨_, h, _⟩
  exact Finset.notMem_empty _ h

end ResLinNeqClause

/-- Unit inequality-clause encoding of a linear equation system `F` in `Res(lin^≠_{𝔽_p})`:
each equation `f = a` in `F` contributes the unit clauses `{f ≠ b}` for `b ≠ a`. -/
def eqSetToResLinNeqClauses {p n : ℕ} (F : Set (LinEq p n)) : Set (ResLinNeqClause p n) :=
  {C | ∃ e ∈ F, ∃ b : ZMod p, b ≠ e.rhs ∧ C = {LinEq.mk e.coeff b}}

theorem mem_eqSetToResLinNeqClauses_iff {p n : ℕ} (F : Set (LinEq p n))
    (C : ResLinNeqClause p n) :
    C ∈ eqSetToResLinNeqClauses F ↔
      ∃ e ∈ F, ∃ b : ZMod p, b ≠ e.rhs ∧ C = {LinEq.mk e.coeff b} := Iff.rfl

/-- Single valid inference step in `Res(lin^≠_{𝔽_p})` (`gacr.tex:444-470`, `486`): initial clause,
Boolean axiom `x_i ≠ c` (`c ∉ {0, 1}`), constant tautology `0 ≠ c` (`c ≠ 0`), `p`-ary Resolution,
Simplification (`0 ≠ 0`), or Linear combination `C ∨ f ≠ a ⊢ C ∨ f + α g ≠ a + α b ∨ g ≠ b`. -/
def ResLinNeqStep {p n : ℕ} [NeZero p] (Φ : Set (ResLinNeqClause p n))
    (prev : List (ResLinNeqClause p n)) (C : ResLinNeqClause p n) : Prop :=
  C ∈ Φ ∨
  (∃ i : Fin n, ∃ c : ZMod p, c ≠ 0 ∧ c ≠ 1 ∧ C = {LinEq.varEq i c}) ∨
  (∃ c : ZMod p, c ≠ 0 ∧ C = {LinEq.constEq c}) ∨
  (∃ f : Fin n → ZMod p, ∃ Cs : ZMod p → ResLinNeqClause p n,
    (∀ a : ZMod p, insert (LinEq.mk f a) (Cs a) ∈ prev) ∧ C = Finset.univ.biUnion Cs) ∨
  (∃ C₁ ∈ prev, C₁ = insert (0 : LinEq p n) C) ∨
  (∃ C₁ ∈ prev, ∃ e₁ e₂ : LinEq p n, ∃ C' : ResLinNeqClause p n, ∃ α : ZMod p,
    C₁ = insert e₁ C' ∧ C = insert (e₁ + α • e₂) (insert e₂ C'))

/-- A valid sequence of `Res(lin^≠_{𝔽_p})` derivation lines from `Φ`. -/
def ResLinNeqSeq {p n : ℕ} [NeZero p] (Φ : Set (ResLinNeqClause p n))
    (lines : List (ResLinNeqClause p n)) : Prop :=
  ∀ i : Fin lines.length, ResLinNeqStep Φ (lines.take i.1) (lines.get i)

theorem resLinNeqStep_iff {p n : ℕ} [NeZero p] (Φ : Set (ResLinNeqClause p n))
    (prev : List (ResLinNeqClause p n)) (C : ResLinNeqClause p n) :
    ResLinNeqStep Φ prev C ↔
      C ∈ Φ ∨
      (∃ i : Fin n, ∃ c : ZMod p, c ≠ 0 ∧ c ≠ 1 ∧ C = {LinEq.varEq i c}) ∨
      (∃ c : ZMod p, c ≠ 0 ∧ C = {LinEq.constEq c}) ∨
      (∃ f : Fin n → ZMod p, ∃ Cs : ZMod p → ResLinNeqClause p n,
        (∀ a : ZMod p, insert (LinEq.mk f a) (Cs a) ∈ prev) ∧ C = Finset.univ.biUnion Cs) ∨
      (∃ C₁ ∈ prev, C₁ = insert (0 : LinEq p n) C) ∨
      (∃ C₁ ∈ prev, ∃ e₁ e₂ : LinEq p n, ∃ C' : ResLinNeqClause p n, ∃ α : ZMod p,
        C₁ = insert e₁ C' ∧ C = insert (e₁ + α • e₂) (insert e₂ C')) := Iff.rfl

theorem resLinNeqSeq_iff {p n : ℕ} [NeZero p] (Φ : Set (ResLinNeqClause p n))
    (lines : List (ResLinNeqClause p n)) :
    ResLinNeqSeq Φ lines ↔
      ∀ i : Fin lines.length, ResLinNeqStep Φ (lines.take i.1) (lines.get i) := Iff.rfl

/-- A `Res(lin^≠_{𝔽_p})` DAG derivation of `target` from `Φ`. -/
structure ResLinNeqDeriv {p n : ℕ} [NeZero p] (Φ : Set (ResLinNeqClause p n))
    (target : ResLinNeqClause p n) where
  /-- Sequence of proof lines. -/
  lines : List (ResLinNeqClause p n)
  /-- Nonempty proof sequence. -/
  nonempty : lines ≠ []
  /-- Every line is justified from `Φ`, axioms, or earlier lines. -/
  valid : ResLinNeqSeq Φ lines
  /-- Final derived clause. -/
  conclusion : lines.getLast nonempty = target

/-- Size (number of lines) of a `Res(lin^≠_{𝔽_p})` derivation. -/
def ResLinNeqDeriv.size {p n : ℕ} [NeZero p] {Φ : Set (ResLinNeqClause p n)}
    {target : ResLinNeqClause p n} (π : ResLinNeqDeriv Φ target) : ℕ :=
  π.lines.length

theorem ResLinNeqDeriv.size_eq {p n : ℕ} [NeZero p] {Φ : Set (ResLinNeqClause p n)}
    {target : ResLinNeqClause p n} (π : ResLinNeqDeriv Φ target) :
    π.size = π.lines.length := by rfl

/-- A `Res(lin^≠_{𝔽_p})` refutation derives the empty clause `∅`. -/
abbrev ResLinNeqRefutation {p n : ℕ} [NeZero p] (Φ : Set (ResLinNeqClause p n)) :=
  ResLinNeqDeriv Φ ∅

/-- Soundness of a single `Res(lin^≠_{𝔽_p})` derivation step. -/
theorem resLinNeqStep_sound {p n : ℕ} [NeZero p] {Φ : Set (ResLinNeqClause p n)}
    {prev : List (ResLinNeqClause p n)} {C : ResLinNeqClause p n} {x : Fin n → Bool}
    (hΦ : ∀ D ∈ Φ, D.BoolSat x) (hprev : ∀ D ∈ prev, D.BoolSat x)
    (hstep : ResLinNeqStep Φ prev C) : C.BoolSat x := by
  rcases hstep with hmem | ⟨i, c, hc0, hc1, rfl⟩ | ⟨c, hc0, rfl⟩ | ⟨f, Cs, hpre, rfl⟩ |
    ⟨C₁, h₁, rfl⟩ | ⟨C₁, h₁, e₁, e₂, C', α, rfl, rfl⟩
  · exact hΦ C hmem
  · refine ⟨LinEq.varEq i c, Finset.mem_singleton_self _, fun hsat ↦ ?_⟩
    rw [LinEq.boolSat_iff, LinEq.evalForm_varEq, LinEq.varEq_rhs] at hsat
    cases hx : x i <;> simp [boolVec_apply, hx] at hsat
    · exact hc0 hsat.symm
    · exact hc1 hsat.symm
  · refine ⟨LinEq.constEq c, Finset.mem_singleton_self _, fun hsat ↦ ?_⟩
    rw [LinEq.boolSat_iff, LinEq.evalForm_constEq, LinEq.constEq_rhs] at hsat
    exact hc0 hsat.symm
  · let a₀ : ZMod p := ∑ i : Fin n, f i * boolVec p x i
    obtain ⟨d, hd, hnsat⟩ := hprev _ (hpre a₀)
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · exact absurd (by simp [LinEq.boolSat_iff, LinEq.evalForm_eq_sum, a₀]) hnsat
    · exact ⟨d, Finset.mem_biUnion.mpr ⟨a₀, Finset.mem_univ _, hd'⟩, hnsat⟩
  · obtain ⟨d, hd, hnsat⟩ := hprev _ h₁
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · exact absurd (by simp [LinEq.boolSat_iff]) hnsat
    · exact ⟨d, hd', hnsat⟩
  · obtain ⟨d, hd, hnsat⟩ := hprev _ h₁
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · by_cases he₂ : e₂.BoolSat x
      · refine ⟨d + α • e₂, Finset.mem_insert_self _ _, fun hsum ↦ hnsat ?_⟩
        rw [LinEq.boolSat_iff] at he₂ hsum ⊢
        simp only [LinEq.evalForm_add, LinEq.evalForm_smul, LinEq.add_rhs, LinEq.smul_rhs] at hsum
        rw [he₂] at hsum
        linear_combination hsum
      · exact ⟨e₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), he₂⟩
    · exact ⟨d, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd'), hnsat⟩

/-- Soundness of `Res(lin^≠_{𝔽_p})`. -/
theorem ResLinNeqDeriv.sound {p n : ℕ} [NeZero p] {Φ : Set (ResLinNeqClause p n)}
    {target : ResLinNeqClause p n} (π : ResLinNeqDeriv Φ target) {x : Fin n → Bool}
    (hΦ : ∀ C ∈ Φ, C.BoolSat x) : target.BoolSat x := by
  have hall : ∀ k ≤ π.lines.length, ∀ C ∈ π.lines.take k, C.BoolSat x := by
    intro k
    induction k with
    | zero => intro _ C hC; simp at hC
    | succ k ih =>
      intro hk C hC
      have hk_lt : k < π.lines.length := by omega
      have htake : π.lines.take (k + 1) = π.lines.take k ++ [π.lines.get ⟨k, hk_lt⟩] := by
        simp [List.get_eq_getElem]
      rw [htake, List.mem_append, List.mem_singleton] at hC
      rcases hC with hC | rfl
      · exact ih (by omega) C hC
      · exact resLinNeqStep_sound hΦ (ih (by omega)) (π.valid ⟨k, hk_lt⟩)
  have hlast : target ∈ π.lines.take π.lines.length := by
    rw [List.take_length]
    have hm := List.getLast_mem π.nonempty
    rwa [π.conclusion] at hm
  exact hall π.lines.length le_rfl target hlast

/-- Tree-like `Res(lin^≠_{𝔽_p})` derivation (`gacr.tex:436-470`, `541-543`). -/
inductive TreeResLinNeqDeriv {p n : ℕ} [NeZero p] (Φ : Set (ResLinNeqClause p n)) :
    ResLinNeqClause p n → Type where
  /-- Initial clause from `Φ`. -/
  | axiom_mem {C : ResLinNeqClause p n} (hC : C ∈ Φ) : TreeResLinNeqDeriv Φ C
  /-- Boolean axiom `x_i ≠ c` (`c ∉ {0, 1}`). -/
  | boolAxiom (i : Fin n) (c : ZMod p) (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
      TreeResLinNeqDeriv Φ {LinEq.varEq i c}
  /-- Constant tautology `0 ≠ c` (`c ≠ 0`). -/
  | constAxiom (c : ZMod p) (hc0 : c ≠ 0) : TreeResLinNeqDeriv Φ {LinEq.constEq c}
  /-- `p`-ary Resolution on linear form `f`. -/
  | resolution (f : Fin n → ZMod p) (Cs : ZMod p → ResLinNeqClause p n)
      (pre : ∀ a : ZMod p, TreeResLinNeqDeriv Φ (insert (LinEq.mk f a) (Cs a))) :
      TreeResLinNeqDeriv Φ (Finset.univ.biUnion Cs)
  /-- Simplification of `0 ≠ 0`. -/
  | simplify {C : ResLinNeqClause p n} (d : TreeResLinNeqDeriv Φ (insert 0 C)) :
      TreeResLinNeqDeriv Φ C
  /-- Linear combination `C ∨ f ≠ a ⊢ C ∨ f + α g ≠ a + α b ∨ g ≠ b`. -/
  | linComb {C : ResLinNeqClause p n} (e₁ e₂ : LinEq p n) (α : ZMod p)
      (d : TreeResLinNeqDeriv Φ (insert e₁ C)) :
      TreeResLinNeqDeriv Φ (insert (e₁ + α • e₂) (insert e₂ C))

/-- Tree-like `Res(lin^≠_{𝔽_p})` refutation of `Φ`. -/
abbrev TreeResLinNeqRefutation {p n : ℕ} [NeZero p] (Φ : Set (ResLinNeqClause p n)) :=
  TreeResLinNeqDeriv Φ ∅

/-- Size (number of proof nodes) of a tree-like `Res(lin^≠_{𝔽_p})` derivation. -/
def TreeResLinNeqDeriv.size {p n : ℕ} [NeZero p] {Φ : Set (ResLinNeqClause p n)} :
    ∀ {C}, TreeResLinNeqDeriv Φ C → ℕ
  | _, .axiom_mem _ => 1
  | _, .boolAxiom _ _ _ _ => 1
  | _, .constAxiom _ _ => 1
  | _, .resolution _ _ pre => 1 + ∑ a : ZMod p, (pre a).size
  | _, .simplify d => 1 + d.size
  | _, .linComb _ _ _ d => 1 + d.size

namespace TreeResLinNeqDeriv

@[simp] theorem size_axiom_mem {p n : ℕ} [NeZero p] {Φ : Set (ResLinNeqClause p n)}
    {C : ResLinNeqClause p n} (hC : C ∈ Φ) : (TreeResLinNeqDeriv.axiom_mem hC).size = 1 := by rfl

@[simp] theorem size_boolAxiom {p n : ℕ} [NeZero p] {Φ : Set (ResLinNeqClause p n)}
    (i : Fin n) (c : ZMod p) (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    (TreeResLinNeqDeriv.boolAxiom (Φ := Φ) i c hc0 hc1).size = 1 := by rfl

@[simp] theorem size_constAxiom {p n : ℕ} [NeZero p] {Φ : Set (ResLinNeqClause p n)}
    (c : ZMod p) (hc0 : c ≠ 0) :
    (TreeResLinNeqDeriv.constAxiom (Φ := Φ) c hc0).size = 1 := by rfl

@[simp] theorem size_resolution {p n : ℕ} [NeZero p] {Φ : Set (ResLinNeqClause p n)}
    (f : Fin n → ZMod p) (Cs : ZMod p → ResLinNeqClause p n)
    (pre : ∀ a : ZMod p, TreeResLinNeqDeriv Φ (insert (LinEq.mk f a) (Cs a))) :
    (TreeResLinNeqDeriv.resolution f Cs pre).size = 1 + ∑ a : ZMod p, (pre a).size := by rfl

@[simp] theorem size_simplify {p n : ℕ} [NeZero p] {Φ : Set (ResLinNeqClause p n)}
    {C : ResLinNeqClause p n} (d : TreeResLinNeqDeriv Φ (insert 0 C)) :
    (TreeResLinNeqDeriv.simplify d).size = 1 + d.size := by rfl

@[simp] theorem size_linComb {p n : ℕ} [NeZero p] {Φ : Set (ResLinNeqClause p n)}
    {C : ResLinNeqClause p n} (e₁ e₂ : LinEq p n) (α : ZMod p)
    (d : TreeResLinNeqDeriv Φ (insert e₁ C)) :
    (TreeResLinNeqDeriv.linComb e₁ e₂ α d).size = 1 + d.size := by rfl

theorem size_cast {p n : ℕ} [NeZero p] {Φ : Set (ResLinNeqClause p n)}
    {A B : ResLinNeqClause p n} (h : A = B) (d : TreeResLinNeqDeriv Φ A) :
    (h ▸ d).size = d.size := by
  cases h; rfl

end TreeResLinNeqDeriv

/-! ### Constructive p-simulation of `Res(lin^≠_{𝔽_p})` by `Res(lin_{𝔽_p})` (`gacr.tex:471-488`) -/

/-- `Res(lin_{𝔽_p})` encoding `⟨f ≠ a⟩ := ⋁_{b ∈ f({0, 1}^n), b ≠ a} (f = b)` of a single linear
inequality `f ≠ a` (`gacr.tex:475`). -/
def encodeNeqLit (p : ℕ) {n : ℕ} (e : LinEq p n) : ResLinClause p n :=
  ((boolImage p e.coeff).erase e.rhs).image (LinEq.mk e.coeff)

/-- `Res(lin_{𝔽_p})` encoding `⟨C⟩ := ⋁_{(f ≠ a) ∈ C} ⟨f ≠ a⟩` of a `Res(lin^≠_{𝔽_p})` clause
(`gacr.tex:476`). -/
def encodeNeqClause (p : ℕ) {n : ℕ} (C : ResLinNeqClause p n) : ResLinClause p n :=
  C.biUnion (encodeNeqLit p)

@[simp]
theorem encodeNeqClause_empty (p n : ℕ) : encodeNeqClause p (∅ : ResLinNeqClause p n) = ∅ := by
  simp [encodeNeqClause]

theorem encodeNeqClause_insert (p : ℕ) {n : ℕ} (e : LinEq p n) (C : ResLinNeqClause p n) :
    encodeNeqClause p (insert e C) = encodeNeqLit p e ∪ encodeNeqClause p C := by
  simp [encodeNeqClause]

theorem encodeNeqLit_zero (p n : ℕ) : encodeNeqLit p (0 : LinEq p n) = ∅ := by
  simp [encodeNeqLit]

theorem encodeNeqLit_constEq {p n : ℕ} {c : ZMod p} (hc : c ≠ 0) :
    encodeNeqLit p (LinEq.constEq (n := n) c) = {0} := by
  ext e
  simp only [encodeNeqLit, LinEq.constEq_coeff, LinEq.constEq_rhs, boolImage_zero,
    Finset.mem_image, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ⟨_, rfl⟩, rfl⟩
    rfl
  · rintro rfl
    exact ⟨0, ⟨hc.symm, rfl⟩, rfl⟩

theorem encodeNeqLit_varEq_of_ne {p n : ℕ} (i : Fin n) {c : ZMod p} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    encodeNeqLit p (LinEq.varEq i c) = ResLinClause.boolAxiom p i := by
  ext e
  simp only [encodeNeqLit, LinEq.varEq_coeff, LinEq.varEq_rhs, boolImage_single,
    Finset.mem_image, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
    ResLinClause.boolAxiom]
  constructor
  · rintro ⟨a, ⟨_, rfl | rfl⟩, rfl⟩
    · left; ext j <;> simp
    · right; ext j <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, ⟨hc0.symm, Or.inl rfl⟩, by ext j <;> simp⟩
    · exact ⟨1, ⟨hc1.symm, Or.inr rfl⟩, by ext j <;> simp⟩

private theorem resLinStep_mono {p n : ℕ} {Φ₁ Φ₂ : Set (ResLinClause p n)}
    {l₁ l₂ : List (ResLinClause p n)} {C : ResLinClause p n}
    (hΦ : Φ₁ ⊆ Φ₂) (hl : ∀ D ∈ l₁, D ∈ l₂) (h : ResLinStep Φ₁ l₁ C) :
    ResLinStep Φ₂ l₂ C := by
  rcases h with hmem | hbool | ⟨C₁, h₁, C₂, h₂, rest⟩ | ⟨C₁, h₁, rest⟩ | ⟨C₁, h₁, rest⟩
  · exact Or.inl (hΦ hmem)
  · exact Or.inr (Or.inl hbool)
  · exact Or.inr (Or.inr (Or.inl ⟨C₁, hl _ h₁, C₂, hl _ h₂, rest⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨C₁, hl _ h₁, rest⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨C₁, hl _ h₁, rest⟩)))

private theorem resLinSeq_snoc {p n : ℕ} {Φ : Set (ResLinClause p n)}
    {l : List (ResLinClause p n)} {C : ResLinClause p n}
    (hl : ResLinSeq Φ l) (hC : ResLinStep Φ l C) : ResLinSeq Φ (l ++ [C]) := by
  intro ⟨i, hi⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < l.length
  · have htake : (l ++ [C]).take i = l.take i := List.take_append_of_le_length hlt.le
    have hget : (l ++ [C]).get ⟨i, by simp; omega⟩ = l.get ⟨i, hlt⟩ := by
      simp [List.get_eq_getElem, List.getElem_append_left hlt]
    rw [htake, hget]
    exact hl ⟨i, hlt⟩
  · have hi_eq : i = l.length := by omega
    subst hi_eq
    have htake : (l ++ [C]).take l.length = l := by simp
    have hget : (l ++ [C]).get ⟨l.length, by simp⟩ = C := by simp [List.get_eq_getElem]
    rw [htake, hget]
    exact hC

private theorem resLinSeq_weakenFinset {p n : ℕ} {Φ : Set (ResLinClause p n)}
    {l : List (ResLinClause p n)} (hl : ResLinSeq Φ l) {C : ResLinClause p n} (hC : C ∈ l)
    (W : ResLinClause p n) :
    ∃ l', ResLinSeq Φ (l ++ l') ∧ (C ∪ W) ∈ l ++ l' ∧ l'.length ≤ W.card := by
  classical
  induction W using Finset.induction_on generalizing l with
  | empty =>
    refine ⟨[], by simpa using hl, by simpa using hC, by simp⟩
  | @insert e W he ih =>
    obtain ⟨l₁, hl₁, hmem₁, hlen₁⟩ := ih hl hC
    have hstep : ResLinStep Φ (l ++ l₁) (insert e (C ∪ W)) :=
      Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨C ∪ W, hmem₁, e, rfl⟩
    refine ⟨l₁ ++ [insert e (C ∪ W)], ?_, ?_, ?_⟩
    · rw [← List.append_assoc]
      exact resLinSeq_snoc hl₁ hstep
    · rw [Finset.union_insert, ← List.append_assoc]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · rw [List.length_append, List.length_singleton, Finset.card_insert_of_notMem he]
      omega

/-- Eliminate a literal `LinEq.mk f r` from `insert (LinEq.mk f r) C` in `Res(lin_{𝔽_p})` using
`C ∪ S.image (LinEq.mk f)` whenever `r ∉ S`, in at most `2 * |S|` steps. -/
private theorem resLinSeq_elim_of_notMem {p n : ℕ} {Φ : Set (ResLinClause p n)}
    {l : List (ResLinClause p n)} (hl : ResLinSeq Φ l) {f : Fin n → ZMod p} {r : ZMod p}
    {C : ResLinClause p n} (hD : insert (LinEq.mk f r) C ∈ l)
    {S : Finset (ZMod p)} (hr : r ∉ S)
    (hG : C ∪ S.image (LinEq.mk f) ∈ l) :
    ∃ l', ResLinSeq Φ (l ++ l') ∧ C ∈ l ++ l' ∧ l'.length ≤ 2 * S.card := by
  classical
  induction S using Finset.induction_on generalizing l with
  | empty =>
    refine ⟨[], by simpa using hl, by simpa using hG, by simp⟩
  | @insert s S' hs ih =>
    have hrs : r ≠ s := fun heq ↦ hr (heq ▸ Finset.mem_insert_self _ _)
    have hr' : r ∉ S' := fun h ↦ hr (Finset.mem_insert_of_mem h)
    have hG_eq : C ∪ (insert s S').image (LinEq.mk f) =
        insert (LinEq.mk f s) (C ∪ S'.image (LinEq.mk f)) := by
      rw [Finset.image_insert, Finset.union_insert]
    rw [hG_eq] at hG
    let e₀ : LinEq p n := (1 : ZMod p) • LinEq.mk f r + (-1 : ZMod p) • LinEq.mk f s
    have he₀_coeff : e₀.coeff = 0 := by
      funext i; simp [e₀]
    have he₀_rhs : e₀.rhs ≠ 0 := by
      simp only [e₀, LinEq.add_rhs, LinEq.smul_rhs, one_mul, neg_mul]
      rw [← sub_eq_add_neg]
      exact sub_ne_zero.mpr hrs
    let M : ResLinClause p n := insert e₀ (C ∪ S'.image (LinEq.mk f))
    have hres : ResLinStep Φ l M := by
      refine Or.inr <| Or.inr <| Or.inl ⟨insert (LinEq.mk f r) C, hD,
        insert (LinEq.mk f s) (C ∪ S'.image (LinEq.mk f)), hG, LinEq.mk f r, LinEq.mk f s,
        C, C ∪ S'.image (LinEq.mk f), 1, -1, rfl, rfl, ?_⟩
      simp [M, e₀]
    have hl1 : ResLinSeq Φ (l ++ [M]) := resLinSeq_snoc hl hres
    have hsimp : ResLinStep Φ (l ++ [M]) (C ∪ S'.image (LinEq.mk f)) :=
      Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨M, List.mem_append_right _ (List.mem_singleton_self _),
        e₀, he₀_coeff, he₀_rhs, rfl⟩
    let l2 := (l ++ [M]) ++ [C ∪ S'.image (LinEq.mk f)]
    have hl2 : ResLinSeq Φ l2 := resLinSeq_snoc hl1 hsimp
    have hD2 : insert (LinEq.mk f r) C ∈ l2 :=
      List.mem_append_left _ (List.mem_append_left _ hD)
    have hG2 : C ∪ S'.image (LinEq.mk f) ∈ l2 :=
      List.mem_append_right _ (List.mem_singleton_self _)
    obtain ⟨l3, hl3, hC3, hlen3⟩ := ih hl2 hD2 hr' hG2
    refine ⟨[M, C ∪ S'.image (LinEq.mk f)] ++ l3, ?_, ?_, ?_⟩
    · simpa [l2, List.append_assoc] using hl3
    · simpa [l2, List.append_assoc] using hC3
    · rw [List.length_append, List.length_cons, List.length_singleton,
        Finset.card_insert_of_notMem hs]
      omega

/-- Derive `{0 = 0}` in `Res(lin_{𝔽_p})` in at most 3 lines whenever `n ≥ 1` or `Φ` contains a
nonempty clause. -/
private theorem resLinSeq_zeroEq {p n : ℕ} {Φ : Set (ResLinClause p n)}
    {l : List (ResLinClause p n)} (hl : ResLinSeq Φ l)
    (hne : 0 < n ∨ ∃ e : LinEq p n, ({e} : ResLinClause p n) ∈ Φ) :
    ∃ l', ResLinSeq Φ (l ++ l') ∧ ({0} : ResLinClause p n) ∈ l ++ l' ∧ l'.length ≤ 3 := by
  rcases hne with hn | ⟨e, he⟩
  · let i0 : Fin n := ⟨0, hn⟩
    let B : ResLinClause p n := ResLinClause.boolAxiom p i0
    have h1 : ResLinStep Φ l B := Or.inr (Or.inl ⟨i0, rfl⟩)
    have hl1 : ResLinSeq Φ (l ++ [B]) := resLinSeq_snoc hl h1
    let C1 : ResLinClause p n := insert (0 : LinEq p n) {LinEq.varEq i0 1}
    have h2 : ResLinStep Φ (l ++ [B]) C1 := by
      refine Or.inr <| Or.inr <| Or.inl ⟨B, List.mem_append_right _ (List.mem_singleton_self _),
        B, List.mem_append_right _ (List.mem_singleton_self _), LinEq.varEq i0 0,
        LinEq.varEq i0 0, {LinEq.varEq i0 1}, {LinEq.varEq i0 1}, 0, 0, rfl, rfl, ?_⟩
      simp [C1]
    have hl2 : ResLinSeq Φ ((l ++ [B]) ++ [C1]) := resLinSeq_snoc hl1 h2
    have h3 : ResLinStep Φ ((l ++ [B]) ++ [C1]) ({0} : ResLinClause p n) := by
      refine Or.inr <| Or.inr <| Or.inl ⟨C1, List.mem_append_right _ (List.mem_singleton_self _),
        C1, List.mem_append_right _ (List.mem_singleton_self _), LinEq.varEq i0 1,
        LinEq.varEq i0 1, {0}, {0}, 0, 0, ?_, ?_, ?_⟩
      · exact Finset.pair_comm _ _
      · exact Finset.pair_comm _ _
      · simp
    have hl3 : ResLinSeq Φ (((l ++ [B]) ++ [C1]) ++ [{0}]) := resLinSeq_snoc hl2 h3
    refine ⟨[B, C1, {0}], by simpa [List.append_assoc] using hl3, by simp, by simp⟩
  · have h1 : ResLinStep Φ l ({e} : ResLinClause p n) := Or.inl he
    have hl1 : ResLinSeq Φ (l ++ [{e}]) := resLinSeq_snoc hl h1
    have h2 : ResLinStep Φ (l ++ [{e}]) ({0} : ResLinClause p n) := by
      refine Or.inr <| Or.inr <| Or.inl ⟨{e}, List.mem_append_right _ (List.mem_singleton_self _),
        {e}, List.mem_append_right _ (List.mem_singleton_self _), e, e, ∅, ∅, 0, 0,
        by simp, by simp, by simp⟩
    have hl2 : ResLinSeq Φ ((l ++ [{e}]) ++ [{0}]) := resLinSeq_snoc hl1 h2
    refine ⟨[{e}, {0}], by simpa [List.append_assoc] using hl2, by simp, by simp⟩

/-- Helper: advance a disjunction of `f₁ = c` (`c ∈ T`) by adding `a * x_{ik}` using
the Boolean axiom `x_{ik} = 0 ∨ x_{ik} = 1`, taking at most `2 * T.card` resolution steps. -/
private theorem resLinSeq_step_coord {p n : ℕ} {Φ : Set (ResLinClause p n)}
    {f₁ f₂ : Fin n → ZMod p} {ik : Fin n} {a : ZMod p}
    (hf : f₂ = f₁ + a • Pi.single ik (1 : ZMod p)) :
    ∀ (T : Finset (ZMod p)) (R : ResLinClause p n) (lcur : List (ResLinClause p n)),
    ResLinSeq Φ lcur → ResLinClause.boolAxiom p ik ∈ lcur →
    (R ∪ T.image (LinEq.mk f₁)) ∈ lcur →
    ∃ ladd, ResLinSeq Φ (lcur ++ ladd) ∧
      (R ∪ (T ∪ T.image (· + a)).image (LinEq.mk f₂)) ∈ lcur ++ ladd ∧
      ladd.length ≤ 2 * T.card := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro R lcur hlcur _ hmem
    exact ⟨[], by simpa using hlcur, by simpa using hmem, by simp⟩
  | @insert c T' hc ihT =>
    intro R lcur hlcur hBk hmem
    let R' : ResLinClause p n := R ∪ T'.image (LinEq.mk f₁)
    have hmem' : insert (LinEq.mk f₁ c) R' ∈ lcur := by
      simpa [R', Finset.image_insert, Finset.union_insert, Finset.union_assoc] using hmem
    have heq0 : (1 : ZMod p) • LinEq.mk f₁ c + a • LinEq.varEq ik 0 = LinEq.mk f₂ c := by
      ext i <;> simp [hf, LinEq.varEq_coeff]
    have heq1 : (1 : ZMod p) • LinEq.mk f₁ c + a • LinEq.varEq ik 1 = LinEq.mk f₂ (c + a) := by
      ext i <;> simp [hf, LinEq.varEq_coeff]
    let M1 : ResLinClause p n := insert (LinEq.mk f₂ c) (R' ∪ {LinEq.varEq ik 1})
    have hstep1 : ResLinStep Φ lcur M1 := by
      refine Or.inr <| Or.inr <| Or.inl ⟨insert (LinEq.mk f₁ c) R', hmem',
        ResLinClause.boolAxiom p ik, hBk, LinEq.mk f₁ c, LinEq.varEq ik 0, R',
        {LinEq.varEq ik 1}, 1, a, rfl, rfl, ?_⟩
      rw [heq0]
    have hlcur1 : ResLinSeq Φ (lcur ++ [M1]) := resLinSeq_snoc hlcur hstep1
    let M2 : ResLinClause p n := insert (LinEq.mk f₂ (c + a)) (insert (LinEq.mk f₂ c) R')
    have hM1_eq : M1 = insert (LinEq.varEq ik 1) (insert (LinEq.mk f₂ c) R') := by
      simp [M1, Finset.insert_comm]
    have hM2_eq : M2 = insert ((1 : ZMod p) • LinEq.mk f₁ c + a • LinEq.varEq ik 1)
        (R' ∪ insert (LinEq.mk f₂ c) R') := by
      rw [heq1, Finset.union_insert, Finset.union_idempotent]
    have hstep2 : ResLinStep Φ (lcur ++ [M1]) M2 :=
      Or.inr <| Or.inr <| Or.inl ⟨insert (LinEq.mk f₁ c) R', List.mem_append_left _ hmem',
        M1, List.mem_append_right _ (List.mem_singleton_self _), LinEq.mk f₁ c,
        LinEq.varEq ik 1, R', insert (LinEq.mk f₂ c) R', 1, a, rfl, hM1_eq, hM2_eq⟩
    have hlcur2 : ResLinSeq Φ ((lcur ++ [M1]) ++ [M2]) := resLinSeq_snoc hlcur1 hstep2
    let Rnext : ResLinClause p n := insert (LinEq.mk f₂ (c + a)) (insert (LinEq.mk f₂ c) R)
    have hmem_next : Rnext ∪ T'.image (LinEq.mk f₁) ∈ (lcur ++ [M1]) ++ [M2] := by
      have heq : Rnext ∪ T'.image (LinEq.mk f₁) = M2 := by
        simp [Rnext, M2, R', Finset.insert_union]
      rw [heq]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    have hBk2 : ResLinClause.boolAxiom p ik ∈ (lcur ++ [M1]) ++ [M2] :=
      List.mem_append_left _ (List.mem_append_left _ hBk)
    obtain ⟨ladd, hladd, hgoal, hlen_add⟩ := ihT Rnext _ hlcur2 hBk2 hmem_next
    refine ⟨[M1, M2] ++ ladd, by simpa [List.append_assoc] using hladd, ?_, ?_⟩
    · have hgoal_eq : Rnext ∪ (T' ∪ T'.image (· + a)).image (LinEq.mk f₂) =
          R ∪ (insert c T' ∪ (insert c T').image (· + a)).image (LinEq.mk f₂) := by
        ext e
        simp only [Rnext, Finset.mem_union, Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro ((rfl | rfl | hR) | ⟨b, (hb | ⟨d, hd, rfl⟩), rfl⟩)
          · exact Or.inr ⟨c + a, Or.inr ⟨c, Or.inl rfl, rfl⟩, rfl⟩
          · exact Or.inr ⟨c, Or.inl (Or.inl rfl), rfl⟩
          · exact Or.inl hR
          · exact Or.inr ⟨b, Or.inl (Or.inr hb), rfl⟩
          · exact Or.inr ⟨d + a, Or.inr ⟨d, Or.inr hd, rfl⟩, rfl⟩
        · rintro (hR | ⟨b, (rfl | hb) | ⟨d, rfl | hd, rfl⟩, rfl⟩)
          · exact Or.inl (Or.inr (Or.inr hR))
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inr ⟨b, Or.inl hb, rfl⟩
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨d + a, Or.inr ⟨d, hd, rfl⟩, rfl⟩
      rw [← hgoal_eq]
      simpa [List.append_assoc] using hgoal
    · rw [List.length_append, List.length_cons, List.length_singleton,
        Finset.card_insert_of_notMem hc]
      omega

/-- **Constructive `Res(lin_{𝔽_p})` derivation of `⋁_{c ∈ g({0, 1}^n)} (g = c)`** (`gacr.tex:484`):
for any linear form `g : Fin n → ZMod p`, extends any valid derivation prefix `l` by at most
`3 + n * (2 * p + 1)` lines to derive `(boolImage p g).image (LinEq.mk g)`. -/
theorem resLinSeq_derive_boolImage {p n : ℕ} [NeZero p] {Φ : Set (ResLinClause p n)}
    {l : List (ResLinClause p n)} (hl : ResLinSeq Φ l)
    (hne : 0 < n ∨ ∃ e : LinEq p n, ({e} : ResLinClause p n) ∈ Φ) (g : Fin n → ZMod p) :
    ∃ l', ResLinSeq Φ (l ++ l') ∧
      (boolImage p g).image (LinEq.mk g) ∈ l ++ l' ∧
      l'.length ≤ 3 + n * (2 * p + 1) := by
  classical
  -- Prefix linear form `pref k` keeping coordinates `< k`.
  let pref : ℕ → (Fin n → ZMod p) := fun k i ↦ if i.1 < k then g i else 0
  have hmain : ∀ k ≤ n, ∃ l', ResLinSeq Φ (l ++ l') ∧
      (boolImage p (pref k)).image (LinEq.mk (pref k)) ∈ l ++ l' ∧
      l'.length ≤ 3 + k * (2 * p + 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : pref 0 = 0 := funext fun i ↦ by simp [pref]
      rw [h0, boolImage_zero]
      obtain ⟨l0, hl0, hmem0, hlen0⟩ := resLinSeq_zeroEq hl hne
      refine ⟨l0, hl0, ?_, by omega⟩
      have heq : ({0} : Finset (ZMod p)).image (LinEq.mk (0 : Fin n → ZMod p)) = {0} := by
        ext e; simp [LinEq.ext_iff]
      rwa [heq]
    | succ k ih =>
      intro hk
      obtain ⟨l1, hl1, hmem1, hlen1⟩ := ih (by omega)
      let ik : Fin n := ⟨k, hk⟩
      have hpref_succ : pref (k + 1) = pref k + g ik • Pi.single ik (1 : ZMod p) := by
        funext i
        simp only [pref, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hik : i = ik
        · subst hik; simp [ik]
        · have hne_val : i.1 ≠ k := fun h ↦ hik (Fin.ext h)
          have hlt_iff : (i.1 < k + 1) ↔ (i.1 < k) := by omega
          simp [hik, hlt_iff]
      have himg_succ : boolImage p (pref (k + 1)) =
          boolImage p (pref k) ∪ (boolImage p (pref k)).image (· + g ik) := by
        ext a
        simp only [mem_boolImage_iff, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨x, rfl⟩
          have hsplit : (∑ i : Fin n, pref (k + 1) i * boolVec p x i) =
              (∑ i : Fin n, pref k i * boolVec p x i) + g ik * boolVec p x ik := by
            rw [hpref_succ]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single ik]
            · simp
            · intro j _ hji; simp [Pi.single_eq_of_ne hji]
            · intro hi; exact absurd (Finset.mem_univ ik) hi
          rw [hsplit]
          cases hxk : x ik
          · left; exact ⟨x, by simp [boolVec_apply, hxk]⟩
          · right
            exact ⟨∑ i : Fin n, pref k i * boolVec p x i, ⟨x, rfl⟩, by simp [boolVec_apply, hxk]⟩
        · rintro (⟨x, rfl⟩ | ⟨b, ⟨x, rfl⟩, rfl⟩)
          · refine ⟨Function.update x ik false, ?_⟩
            rw [hpref_succ]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
            have h1 : (∑ i : Fin n, pref k i * boolVec p (Function.update x ik false) i) =
                ∑ i : Fin n, pref k i * boolVec p x i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              by_cases hik : i = ik
              · subst hik; simp [pref, ik]
              · simp [boolVec_apply, Function.update_of_ne hik]
            have h2 : (∑ i : Fin n, g ik * (Pi.single ik (1 : ZMod p) : Fin n → ZMod p) i *
                boolVec p (Function.update x ik false) i) = 0 := by
              rw [Finset.sum_eq_single ik]
              · simp [boolVec_apply]
              · intro j _ hji; simp [Pi.single_eq_of_ne hji]
              · intro hi; exact absurd (Finset.mem_univ ik) hi
            rw [h1, h2, add_zero]
          · refine ⟨Function.update x ik true, ?_⟩
            rw [hpref_succ]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
            have h1 : (∑ i : Fin n, pref k i * boolVec p (Function.update x ik true) i) =
                ∑ i : Fin n, pref k i * boolVec p x i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              by_cases hik : i = ik
              · subst hik; simp [pref, ik]
              · simp [boolVec_apply, Function.update_of_ne hik]
            have h2 : (∑ i : Fin n, g ik * (Pi.single ik (1 : ZMod p) : Fin n → ZMod p) i *
                boolVec p (Function.update x ik true) i) = g ik := by
              rw [Finset.sum_eq_single ik]
              · simp [boolVec_apply]
              · intro j _ hji; simp [Pi.single_eq_of_ne hji]
              · intro hi; exact absurd (Finset.mem_univ ik) hi
            rw [h1, h2]
      -- Emit Boolean axiom `B_k := {x_k = 0, x_k = 1}` and replace each `pref k = c` in 2 steps.
      let Bk : ResLinClause p n := ResLinClause.boolAxiom p ik
      have hlB : ResLinSeq Φ ((l ++ l1) ++ [Bk]) := resLinSeq_snoc hl1 (Or.inr (Or.inl ⟨ik, rfl⟩))
      obtain ⟨ladd, hladd, hgoal, hlen_add⟩ :=
        resLinSeq_step_coord hpref_succ (boolImage p (pref k)) ∅ ((l ++ l1) ++ [Bk]) hlB
          (List.mem_append_right _ (List.mem_singleton_self _))
          (by simpa using List.mem_append_left [Bk] hmem1)
      have hcard_le : (boolImage p (pref k)).card ≤ p := boolImage_card_le _
      refine ⟨l1 ++ [Bk] ++ ladd, by simpa [List.append_assoc] using hladd, ?_, ?_⟩
      · rw [himg_succ]
        simpa [List.append_assoc] using hgoal
      · simp only [List.length_append, List.length_singleton]
        have : (k + 1) * (2 * p + 1) = k * (2 * p + 1) + (2 * p + 1) := by ring
        omega
  obtain ⟨l', hl', hmem', hlen'⟩ := hmain n le_rfl
  have hpref_n : pref n = g := funext fun i ↦ by simp [pref, i.2]
  rw [hpref_n] at hmem'
  exact ⟨l', hl', hmem', hlen'⟩

/-- **Constructive `Res(lin_{𝔽_p})` refutation of the image avoidance principle `ImAv(f)`**
(`gacr.tex:479-482`): from `{C_a ∪ ⟨f ≠ a⟩ | a ∈ f({0, 1}^n)}` (all weakened to share a common side
clause `W`), derives `W` in at most `2 * p ^ 2` lines. -/
theorem resLinSeq_refute_imAv {p n : ℕ} [NeZero p] {Φ : Set (ResLinClause p n)}
    {l : List (ResLinClause p n)} (hl : ResLinSeq Φ l)
    (f : Fin n → ZMod p) (W : ResLinClause p n)
    (hImAv : ∀ a ∈ boolImage p f, W ∪ encodeNeqLit p (LinEq.mk f a) ∈ l) :
    ∃ l', ResLinSeq Φ (l ++ l') ∧ W ∈ l ++ l' ∧ l'.length ≤ 2 * p ^ 2 := by
  classical
  have hshrink : ∀ (T : Finset (ZMod p)), T ⊆ boolImage p f →
      ∀ (lcur : List (ResLinClause p n)), ResLinSeq Φ lcur →
      (∀ a ∈ boolImage p f, W ∪ encodeNeqLit p (LinEq.mk f a) ∈ lcur) →
      (W ∪ T.image (LinEq.mk f)) ∈ lcur →
      ∃ ladd, ResLinSeq Φ (lcur ++ ladd) ∧ W ∈ lcur ++ ladd ∧
        ladd.length ≤ 2 * T.card * p := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ lcur hlcur _ hmem
      refine ⟨[], by simpa using hlcur, by simpa using hmem, by simp⟩
    | @insert a T' ha ihT =>
      intro hsub lcur hlcur hIm hmem
      have ha_img : a ∈ boolImage p f := hsub (Finset.mem_insert_self _ _)
      have hT'_sub : T' ⊆ boolImage p f := (Finset.subset_insert _ _).trans hsub
      have hT'_sub_erase : T' ⊆ (boolImage p f).erase a := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hxa ↦ ha (hxa ▸ hx), hT'_sub hx⟩
      let C' : ResLinClause p n := W ∪ T'.image (LinEq.mk f)
      have hD : insert (LinEq.mk f a) C' ∈ lcur := by
        simpa [C', Finset.image_insert, Finset.union_insert, Finset.union_assoc] using hmem
      let R : Finset (ZMod p) := (boolImage p f).erase a \ T'
      have ha_notR : a ∉ R := fun h ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
      have hG : C' ∪ R.image (LinEq.mk f) ∈ lcur := by
        have heq : C' ∪ R.image (LinEq.mk f) = W ∪ encodeNeqLit p (LinEq.mk f a) := by
          ext e
          simp only [C', R, encodeNeqLit, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff,
            Finset.mem_erase]
          constructor
          · rintro ((hW | ⟨x, hx, rfl⟩) | ⟨x, ⟨hx, _⟩, rfl⟩)
            · exact Or.inl hW
            · exact Or.inr ⟨x, Finset.mem_erase.mp (hT'_sub_erase hx), rfl⟩
            · exact Or.inr ⟨x, hx, rfl⟩
          · rintro (hW | ⟨x, hx, rfl⟩)
            · exact Or.inl (Or.inl hW)
            · by_cases hxT : x ∈ T'
              · exact Or.inl (Or.inr ⟨x, hxT, rfl⟩)
              · exact Or.inr ⟨x, ⟨hx, hxT⟩, rfl⟩
        rw [heq]
        exact hIm a ha_img
      obtain ⟨l1, hl1, hC'1, hlen1⟩ := resLinSeq_elim_of_notMem hlcur hD ha_notR hG
      obtain ⟨l2, hl2, hW2, hlen2⟩ := ihT hT'_sub (lcur ++ l1) hl1
        (fun b hb ↦ List.mem_append_left _ (hIm b hb)) hC'1
      have hR_le : R.card ≤ p :=
        ((Finset.card_le_card Finset.sdiff_subset).trans
          (Finset.card_le_card (Finset.erase_subset _ _))).trans (boolImage_card_le f)
      refine ⟨l1 ++ l2, by simpa [List.append_assoc] using hl2,
        by simpa [List.append_assoc] using hW2, ?_⟩
      rw [List.length_append, Finset.card_insert_of_notMem ha]
      nlinarith
  obtain ⟨a₀, ha₀⟩ := boolImage_nonempty (p := p) f
  let T₀ : Finset (ZMod p) := (boolImage p f).erase a₀
  have hT₀_sub : T₀ ⊆ boolImage p f := Finset.erase_subset _ _
  have hT₀_mem : W ∪ T₀.image (LinEq.mk f) ∈ l := hImAv a₀ ha₀
  obtain ⟨l', hl', hW', hlen'⟩ := hshrink T₀ hT₀_sub l hl hImAv hT₀_mem
  have hT₀_le : T₀.card ≤ p := (Finset.card_le_card hT₀_sub).trans (boolImage_card_le f)
  refine ⟨l', hl', hW', ?_⟩
  nlinarith

/-- **Proposition (`gacr.tex:471-488`)**: `Res(lin_{𝔽_p})` polynomially simulates
`Res(lin^≠_{𝔽_p})`. Every `Res(lin^≠_{𝔽_p})` refutation of a linear system `F` of size `s`
translates constructively into a `Res(lin_{𝔽_p})` refutation of `F` of size at most
`s * (p * (3 + n * (2 * p + 1)) + 4 * p ^ 2 + 2 * p * s + 10)` (polynomial in `s`, `n`, `p`, and
the maximum clause width of `π`). -/
theorem resLin_simulates_resLinNeq {p n : ℕ} [NeZero p] {F : Set (LinEq p n)}
    (π : ResLinNeqRefutation (eqSetToResLinNeqClauses F))
    (hne : 0 < n ∨ F.Nonempty) :
    ∃ π' : ResLinRefutation (eqSetToResLinClauses F),
      π'.size ≤
        π.size * (2 * (3 + n * (2 * p + 1)) + 4 * p ^ 2 +
          p * (π.lines.foldr (fun C acc ↦ max C.card acc) 0) * p + 10) := by
  classical
  let Φ := eqSetToResLinClauses F
  have hne' : 0 < n ∨ ∃ e : LinEq p n, ({e} : ResLinClause p n) ∈ Φ := by
    rcases hne with hn | ⟨e, he⟩
    · exact Or.inl hn
    · exact Or.inr ⟨e, ⟨e, he, rfl⟩⟩
  let Wmax : ℕ := π.lines.foldr (fun C acc ↦ max C.card acc) 0
  have hWmax : ∀ C ∈ π.lines, C.card ≤ Wmax := by
    have haux : ∀ (L : List (ResLinNeqClause p n)) (C : ResLinNeqClause p n),
        C ∈ L → C.card ≤ L.foldr (fun D acc ↦ max D.card acc) 0 := by
      intro L
      induction L with
      | nil => intro _ h; simp at h
      | cons D L' ih =>
        intro C hC
        simp only [List.mem_cons] at hC
        simp only [List.foldr_cons]
        rcases hC with rfl | hC'
        · exact le_max_left _ _
        · exact (ih C hC').trans (le_max_right _ _)
    exact haux π.lines
  have henc_card_le : ∀ C : ResLinNeqClause p n, (encodeNeqClause p C).card ≤ C.card * p := by
    intro C
    calc (encodeNeqClause p C).card
        ≤ ∑ e ∈ C, (encodeNeqLit p e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ C, p := Finset.sum_le_sum fun e _ ↦
          Finset.card_image_le.trans
            ((Finset.card_le_card (Finset.erase_subset _ _)).trans (boolImage_card_le _))
      _ = C.card * p := by simp
  let stepBound : ℕ := 2 * (3 + n * (2 * p + 1)) + 4 * p ^ 2 + p * Wmax * p + 10
  have hsim : ∀ k ≤ π.lines.length, ∃ l : List (ResLinClause p n),
      ResLinSeq Φ l ∧
      (∀ C ∈ π.lines.take k, encodeNeqClause p C ∈ l) ∧
      l.length ≤ k * stepBound := by
    intro k
    induction k with
    | zero =>
      exact fun _ ↦ ⟨[], fun i ↦ absurd i.2 (by simp), fun _ h ↦ by simp at h, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨l, hl, hprev_enc, hlen⟩ := ih (by omega)
      have hk_lt : k < π.lines.length := by omega
      have hstep := π.valid ⟨k, hk_lt⟩
      set C := π.lines.get ⟨k, hk_lt⟩
      have hC_mem_all : C ∈ π.lines := List.get_mem _ _
      suffices ∃ ladd, ResLinSeq Φ (l ++ ladd) ∧ encodeNeqClause p C ∈ l ++ ladd ∧
          ladd.length ≤ stepBound by
        obtain ⟨ladd, hladd, hC_enc, hadd_len⟩ := this
        refine ⟨l ++ ladd, hladd, fun D hD ↦ ?_, ?_⟩
        · have htake : π.lines.take (k + 1) = π.lines.take k ++ [C] := by
            simp [C, List.get_eq_getElem]
          rw [htake, List.mem_append, List.mem_singleton] at hD
          rcases hD with hD | rfl
          · exact List.mem_append_left _ (hprev_enc D hD)
          · exact hC_enc
        · rw [List.length_append, Nat.add_mul, one_mul]
          omega
      rcases hstep with hmem | ⟨i, c, hc0, hc1, hCeq⟩ | ⟨c, hc0, hCeq⟩ | ⟨f, Cs, hpre, hCeq⟩ |
        ⟨C₁, hC₁, hCeq⟩ | ⟨C₁, hC₁, e₁, e₂, C', α, hC₁eq, hCeq⟩
      · -- Initial axiom `C = {f ≠ b}` from `(f = a) ∈ F` with `b ≠ a`.
        obtain ⟨e, heF, b, hb_ne, hCeq⟩ := (mem_eqSetToResLinNeqClauses_iff F C).mp hmem
        have hC_enc_eq : encodeNeqClause p C = encodeNeqLit p (LinEq.mk e.coeff b) := by
          simp [hCeq, encodeNeqClause]
        rw [hC_enc_eq]
        have hl1 : ResLinSeq Φ (l ++ [{e}]) := resLinSeq_snoc hl (Or.inl ⟨e, heF, rfl⟩)
        by_cases ha_img : e.rhs ∈ boolImage p e.coeff
        · have he_mem : e ∈ encodeNeqLit p (LinEq.mk e.coeff b) := by
            refine Finset.mem_image.mpr ⟨e.rhs, Finset.mem_erase.mpr ⟨hb_ne.symm, ha_img⟩, rfl⟩
          obtain ⟨l2, hl2, hmem2, hlen2⟩ :=
            resLinSeq_weakenFinset hl1 (List.mem_append_right _ (List.mem_singleton_self _))
              (encodeNeqLit p (LinEq.mk e.coeff b))
          have hunion : {e} ∪ encodeNeqLit p (LinEq.mk e.coeff b) =
              encodeNeqLit p (LinEq.mk e.coeff b) := by
            ext d; simp only [Finset.mem_union, Finset.mem_singleton]
            exact ⟨fun h ↦ h.elim (fun h' ↦ h' ▸ he_mem) id, Or.inr⟩
          rw [hunion] at hmem2
          have hcard : (encodeNeqLit p (LinEq.mk e.coeff b)).card ≤ p :=
            Finset.card_image_le.trans
              ((Finset.card_le_card (Finset.erase_subset _ _)).trans (boolImage_card_le _))
          refine ⟨[{e}] ++ l2, by simpa [List.append_assoc] using hl2,
            by simpa [List.append_assoc] using hmem2, ?_⟩
          simp only [List.length_append, List.length_singleton, stepBound]
          have : p ≤ p ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) p
          omega
        · -- `e.rhs ∉ boolImage p e.coeff`: refute `{e}` against `⋁_{d ∈ boolImage} (e.coeff = d)`.
          obtain ⟨l2, hl2, hG2, hlen2⟩ := resLinSeq_derive_boolImage hl1 hne' e.coeff
          have hD2 : insert (LinEq.mk e.coeff e.rhs) ∅ ∈ (l ++ [{e}]) ++ l2 := by
            simp
          obtain ⟨l3, hl3, hempty3, hlen3⟩ :=
            resLinSeq_elim_of_notMem hl2 hD2 ha_img (by simpa using hG2)
          obtain ⟨l4, hl4, hmem4, hlen4⟩ :=
            resLinSeq_weakenFinset hl3 hempty3 (encodeNeqLit p (LinEq.mk e.coeff b))
          have hcard : (encodeNeqLit p (LinEq.mk e.coeff b)).card ≤ p :=
            Finset.card_image_le.trans
              ((Finset.card_le_card (Finset.erase_subset _ _)).trans (boolImage_card_le _))
          have hp_le : p ≤ p ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) p
          refine ⟨[{e}] ++ l2 ++ l3 ++ l4, by simpa [List.append_assoc] using hl4,
            by simpa [List.append_assoc] using hmem4, ?_⟩
          simp only [List.length_append, List.length_singleton, stepBound]
          have hbc := boolImage_card_le e.coeff
          omega
      · -- Boolean axiom `x_i ≠ c` (`c ∉ {0, 1}`).
        have hC_enc_eq : encodeNeqClause p C = ResLinClause.boolAxiom p i := by
          simp [hCeq, encodeNeqClause, encodeNeqLit_varEq_of_ne i hc0 hc1]
        rw [hC_enc_eq]
        refine ⟨[ResLinClause.boolAxiom p i], resLinSeq_snoc hl (Or.inr (Or.inl ⟨i, rfl⟩)),
          by simp, by simp [stepBound]⟩
      · -- Constant tautology `0 ≠ c` (`c ≠ 0`).
        have hC_enc_eq : encodeNeqClause p C = {0} := by
          simp [hCeq, encodeNeqClause, encodeNeqLit_constEq hc0]
        rw [hC_enc_eq]
        obtain ⟨l0, hl0, hmem0, hlen0⟩ := resLinSeq_zeroEq hl hne'
        refine ⟨l0, hl0, hmem0, ?_⟩
        simp only [stepBound]; omega
      · -- `p`-ary Resolution: weaken all `a ∈ boolImage p f` premises to `W := encodeNeqClause p C`
        -- and then apply `resLinSeq_refute_imAv`.
        let W : ResLinClause p n := encodeNeqClause p C
        have hW_card : W.card ≤ Wmax * p :=
          (henc_card_le C).trans (Nat.mul_le_mul_right p (hWmax C hC_mem_all))
        have hweaken_all : ∀ (S : Finset (ZMod p)), S ⊆ boolImage p f →
            ∃ l1, ResLinSeq Φ (l ++ l1) ∧
              (∀ a ∈ S, W ∪ encodeNeqLit p (LinEq.mk f a) ∈ l ++ l1) ∧
              l1.length ≤ S.card * W.card := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
            intro _
            exact ⟨[], by simpa using hl, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩
          | @insert a S' ha ihS =>
            intro hsub
            obtain ⟨l1, hl1, hprevS, hlen1⟩ := ihS ((Finset.subset_insert _ _).trans hsub)
            have hprem_mem : encodeNeqClause p (insert (LinEq.mk f a) (Cs a)) ∈ l ++ l1 :=
              List.mem_append_left _ (hprev_enc _ (hpre a))
            obtain ⟨l2, hl2, hmem2, hlen2⟩ := resLinSeq_weakenFinset hl1 hprem_mem W
            have hCs_sub : encodeNeqClause p (Cs a) ⊆ W := by
              intro e he
              obtain ⟨d, hd, hed⟩ := Finset.mem_biUnion.mp he
              refine Finset.mem_biUnion.mpr ⟨d, ?_, hed⟩
              rw [hCeq]
              exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hd⟩
            have heqW : encodeNeqClause p (insert (LinEq.mk f a) (Cs a)) ∪ W =
                W ∪ encodeNeqLit p (LinEq.mk f a) := by
              rw [encodeNeqClause_insert]
              ext e
              simp only [Finset.mem_union]
              constructor
              · rintro ((h1 | h2) | h3)
                · exact Or.inr h1
                · exact Or.inl (hCs_sub h2)
                · exact Or.inl h3
              · rintro (h1 | h2)
                · exact Or.inr h1
                · exact Or.inl (Or.inl h2)
            rw [heqW] at hmem2
            refine ⟨l1 ++ l2, by simpa [List.append_assoc] using hl2, fun b hb ↦ ?_, ?_⟩
            · rcases Finset.mem_insert.mp hb with rfl | hb'
              · simpa [List.append_assoc] using hmem2
              · simpa [List.append_assoc] using List.mem_append_left l2 (hprevS b hb')
            · rw [List.length_append, Finset.card_insert_of_notMem ha]
              nlinarith
        obtain ⟨l1, hl1, hImAv, hlen1⟩ := hweaken_all (boolImage p f) (Finset.Subset.refl _)
        obtain ⟨l2, hl2, hW2, hlen2⟩ := resLinSeq_refute_imAv hl1 f W hImAv
        have hbc := boolImage_card_le f
        refine ⟨l1 ++ l2, by simpa [List.append_assoc] using hl2,
          by simpa [List.append_assoc] using hW2, ?_⟩
        rw [List.length_append]
        have hmul : (boolImage p f).card * W.card ≤ p * (Wmax * p) :=
          Nat.mul_le_mul hbc hW_card
        have hcomm : p * (Wmax * p) = p * Wmax * p := by ring
        simp only [stepBound]
        omega
      · -- Simplification `insert 0 C ⊢ C`: `encodeNeqLit p 0 = ∅`, so `encodeNeqClause` is kept.
        have hmem1 : encodeNeqClause p C₁ ∈ l := hprev_enc C₁ hC₁
        have heq : encodeNeqClause p C₁ = encodeNeqClause p C := by
          rw [hCeq, encodeNeqClause_insert, encodeNeqLit_zero, Finset.empty_union]
        rw [heq] at hmem1
        exact ⟨[], by simpa using hl, by simpa using hmem1, by simp⟩
      · -- Linear combination `insert e₁ C' ⊢ insert (e₁ + α • e₂) (insert e₂ C')`.
        let e₃ : LinEq p n := e₁ + α • e₂
        have hC₁_mem : encodeNeqLit p e₁ ∪ encodeNeqClause p C' ∈ l := by
          have := hprev_enc C₁ hC₁
          rwa [hC₁eq, encodeNeqClause_insert] at this
        -- Derive `G₂ := ⋁_{c ∈ g({0, 1}^n)} (g = c)` and `G₃ := ⋁_{d ∈ h({0, 1}^n)} (h = d)`.
        obtain ⟨lG2, hlG2, hG2, hlenG2⟩ := resLinSeq_derive_boolImage hl hne' e₂.coeff
        obtain ⟨lG3, hlG3, hG3, hlenG3⟩ := resLinSeq_derive_boolImage hlG2 hne' e₃.coeff
        let l0 := (l ++ lG2) ++ lG3
        have hG2_0 : (boolImage p e₂.coeff).image (LinEq.mk e₂.coeff) ∈ l0 :=
          List.mem_append_left _ hG2
        have hG3_0 : (boolImage p e₃.coeff).image (LinEq.mk e₃.coeff) ∈ l0 := hG3
        have hC₁_0 : encodeNeqLit p e₁ ∪ encodeNeqClause p C' ∈ l0 :=
          List.mem_append_left _ (List.mem_append_left _ hC₁_mem)
        let target : ResLinClause p n :=
          encodeNeqLit p e₃ ∪ encodeNeqLit p e₂ ∪ encodeNeqClause p C'
        have hC_enc_eq : encodeNeqClause p C = target := by
          rw [hCeq, encodeNeqClause_insert, encodeNeqClause_insert]
          ext e; simp [target, e₃]
        rw [hC_enc_eq]
        by_cases he₂_img : e₂.rhs ∈ boolImage p e₂.coeff
        · -- `G₂ = insert e₂ (encodeNeqLit p e₂)`: iteratively resolve away each `e₁.coeff = c`.
          have hG2_ins : insert e₂ (encodeNeqLit p e₂) ∈ l0 := by
            have heq : insert e₂ (encodeNeqLit p e₂) =
                (boolImage p e₂.coeff).image (LinEq.mk e₂.coeff) := by
              ext d
              simp only [encodeNeqLit, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
              constructor
              · rintro (rfl | ⟨a, ⟨_, ha⟩, rfl⟩)
                · exact ⟨d.rhs, he₂_img, rfl⟩
                · exact ⟨a, ha, rfl⟩
              · rintro ⟨a, ha, rfl⟩
                by_cases h : a = e₂.rhs
                · left; subst h; rfl
                · right; exact ⟨a, ⟨h, ha⟩, rfl⟩
            rwa [heq]
          -- Replace every `c ∈ S` (`S ⊆ (boolImage p e₁.coeff).erase e₁.rhs`)
          -- in `R ∪ S.image (LinEq.mk e₁.coeff)`.
          have hstep_all : ∀ (S : Finset (ZMod p)), S ⊆ (boolImage p e₁.coeff).erase e₁.rhs →
              ∀ (R : ResLinClause p n) (lcur : List (ResLinClause p n)),
              ResLinSeq Φ lcur →
              insert e₂ (encodeNeqLit p e₂) ∈ lcur →
              (boolImage p e₃.coeff).image (LinEq.mk e₃.coeff) ∈ lcur →
              R ∪ S.image (LinEq.mk e₁.coeff) ∈ lcur →
              R ⊆ target →
              ∃ ladd, ResLinSeq Φ (lcur ++ ladd) ∧
                ∃ R', R' ⊆ target ∧ R' ∈ lcur ++ ladd ∧
                ladd.length ≤ S.card * (2 * p + 2) := by
            intro S
            induction S using Finset.induction_on with
            | empty =>
              intro _ R lcur hlcur _ _ hR hRsub
              exact ⟨[], by simpa using hlcur, R, hRsub, by simpa using hR, by simp⟩
            | @insert c S' hc ihS =>
              intro hsub R lcur hlcur hG2c hG3c hmem hRsub
              have hc_mem := hsub (Finset.mem_insert_self _ _)
              have hc_ne : c ≠ e₁.rhs := (Finset.mem_erase.mp hc_mem).1
              have hS'_sub := (Finset.subset_insert c S').trans hsub
              let R' : ResLinClause p n := R ∪ S'.image (LinEq.mk e₁.coeff)
              have hmem' : insert (LinEq.mk e₁.coeff c) R' ∈ lcur := by
                simpa [R', Finset.image_insert, Finset.union_insert, Finset.union_assoc] using hmem
              have hlin : (1 : ZMod p) • LinEq.mk e₁.coeff c + α • e₂ =
                  LinEq.mk e₃.coeff (c + α * e₂.rhs) := by
                ext j <;> simp [e₃]
              let r₃ : ZMod p := c + α * e₂.rhs
              have hr₃_ne : r₃ ≠ e₃.rhs := by
                intro heq
                apply hc_ne
                have heq' : c + α * e₂.rhs = e₁.rhs + α * e₂.rhs := by simpa [r₃, e₃] using heq
                linear_combination heq'
              let M : ResLinClause p n :=
                insert (LinEq.mk e₃.coeff r₃) (R' ∪ encodeNeqLit p e₂)
              have hres : ResLinStep Φ lcur M := by
                refine Or.inr <| Or.inr <| Or.inl ⟨insert (LinEq.mk e₁.coeff c) R', hmem',
                  insert e₂ (encodeNeqLit p e₂), hG2c, LinEq.mk e₁.coeff c, e₂, R',
                  encodeNeqLit p e₂, 1, α, rfl, rfl, ?_⟩
                rw [hlin]
              have hlcur1 : ResLinSeq Φ (lcur ++ [M]) := resLinSeq_snoc hlcur hres
              by_cases hr₃_img : r₃ ∈ boolImage p e₃.coeff
              · -- `LinEq.mk e₃.coeff r₃ ∈ encodeNeqLit p e₃ ⊆ target`.
                let Rnext : ResLinClause p n :=
                  insert (LinEq.mk e₃.coeff r₃) (R ∪ encodeNeqLit p e₂)
                have hRnext_sub : Rnext ⊆ target := by
                  intro d hd
                  rcases Finset.mem_insert.mp hd with rfl | hd'
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_image.mpr ⟨r₃, Finset.mem_erase.mpr ⟨hr₃_ne, hr₃_img⟩, rfl⟩))
                  · rcases Finset.mem_union.mp hd' with hR' | he2'
                    · exact hRsub hR'
                    · exact Finset.mem_union_left _ (Finset.mem_union_right _ he2')
                have hM_eq : Rnext ∪ S'.image (LinEq.mk e₁.coeff) = M := by
                  ext d; simp [Rnext, M, R', or_comm, or_left_comm]
                have hmem_next : Rnext ∪ S'.image (LinEq.mk e₁.coeff) ∈ lcur ++ [M] := by
                  rw [hM_eq]; exact List.mem_append_right _ (List.mem_singleton_self _)
                obtain ⟨ladd, hladd, Rfin, hRfin_sub, hRfin_mem, hlen_add⟩ :=
                  ihS hS'_sub Rnext (lcur ++ [M]) hlcur1
                    (List.mem_append_left _ hG2c) (List.mem_append_left _ hG3c)
                    hmem_next hRnext_sub
                refine ⟨[M] ++ ladd, by simpa [List.append_assoc] using hladd, Rfin, hRfin_sub,
                  by simpa [List.append_assoc] using hRfin_mem, ?_⟩
                rw [List.length_append, List.length_singleton, Finset.card_insert_of_notMem hc,
                  Nat.add_mul, one_mul]
                omega
              · -- `r₃ ∉ boolImage p e₃.coeff`: eliminate `LinEq.mk e₃.coeff r₃` using `G₃`!
                let Cbase : ResLinClause p n := R' ∪ encodeNeqLit p e₂
                -- Wait: to apply `resLinSeq_elim_of_notMem`, we need `Cbase ∪ G₃` in `lcur ++ [M]`.
                -- Instead resolve `M` directly against `G₃` by weakening `G₃`? No: `Cbase` could
                -- have size `O(Wmax * p)`, so don't weaken `G₃` by `Cbase`!
                -- Instead note: resolving `insert (h = r₃) Cbase` with `G₃` directly eliminates
                -- `G₃` elements one by one while accumulating `Cbase` on the first resolution!
                -- Check: `M = insert (h = r₃) Cbase` and `G₃ = insert (h = d₀) G₃'`; resolving them
                -- produces `insert (0 = r₃ - d₀) (Cbase ∪ G₃')` → simplify → `Cbase ∪ G₃'` in 2
                -- steps (ZERO weakenings!!), then `resLinSeq_elim_of_notMem` eliminates `G₃'` in
                -- `≤ 2 * |G₃'|` steps! Total: `≤ 2 * |G₃| ≤ 2 * p` steps!!
                obtain ⟨d₀, hd₀⟩ := boolImage_nonempty (p := p) e₃.coeff
                let G₃' : Finset (ZMod p) := (boolImage p e₃.coeff).erase d₀
                have hr₃_d₀ : r₃ ≠ d₀ := fun heq ↦ hr₃_img (heq ▸ hd₀)
                have hG3_ins : insert (LinEq.mk e₃.coeff d₀) (G₃'.image (LinEq.mk e₃.coeff)) ∈
                    lcur ++ [M] := by
                  have heq : insert (LinEq.mk e₃.coeff d₀) (G₃'.image (LinEq.mk e₃.coeff)) =
                      (boolImage p e₃.coeff).image (LinEq.mk e₃.coeff) := by
                    ext d
                    simp only [G₃', Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
                    constructor
                    · rintro (rfl | ⟨x, ⟨_, hx⟩, rfl⟩)
                      · exact ⟨d₀, hd₀, rfl⟩
                      · exact ⟨x, hx, rfl⟩
                    · rintro ⟨x, hx, rfl⟩
                      by_cases h : x = d₀
                      · left; subst h; rfl
                      · right; exact ⟨x, ⟨h, hx⟩, rfl⟩
                  rw [heq]
                  exact List.mem_append_left _ hG3c
                let e₀ : LinEq p n :=
                  (1 : ZMod p) • LinEq.mk e₃.coeff r₃ + (-1 : ZMod p) • LinEq.mk e₃.coeff d₀
                have he₀_c : e₀.coeff = 0 := by funext j; simp [e₀]
                have he₀_r : e₀.rhs ≠ 0 := by
                  simp only [e₀, LinEq.add_rhs, LinEq.smul_rhs, one_mul, neg_mul]
                  rw [← sub_eq_add_neg]
                  exact sub_ne_zero.mpr hr₃_d₀
                let M_tmp : ResLinClause p n :=
                  insert e₀ (Cbase ∪ G₃'.image (LinEq.mk e₃.coeff))
                have hres0 : ResLinStep Φ (lcur ++ [M]) M_tmp :=
                  Or.inr <| Or.inr <| Or.inl ⟨M,
                    List.mem_append_right _ (List.mem_singleton_self _),
                    insert (LinEq.mk e₃.coeff d₀) (G₃'.image (LinEq.mk e₃.coeff)), hG3_ins,
                    LinEq.mk e₃.coeff r₃, LinEq.mk e₃.coeff d₀, Cbase,
                    G₃'.image (LinEq.mk e₃.coeff), 1, -1, rfl, rfl, rfl⟩
                have hlcur2 : ResLinSeq Φ ((lcur ++ [M]) ++ [M_tmp]) := resLinSeq_snoc hlcur1 hres0
                have hsimp0 : ResLinStep Φ ((lcur ++ [M]) ++ [M_tmp])
                    (Cbase ∪ G₃'.image (LinEq.mk e₃.coeff)) :=
                  Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨M_tmp,
                    List.mem_append_right _ (List.mem_singleton_self _), e₀, he₀_c, he₀_r, rfl⟩
                let lcur3 := ((lcur ++ [M]) ++ [M_tmp]) ++ [Cbase ∪ G₃'.image (LinEq.mk e₃.coeff)]
                have hlcur3 : ResLinSeq Φ lcur3 := resLinSeq_snoc hlcur2 hsimp0
                have hM3 : insert (LinEq.mk e₃.coeff r₃) Cbase ∈ lcur3 :=
                  List.mem_append_left _ (List.mem_append_left _
                    (List.mem_append_right _ (List.mem_singleton_self _)))
                have hG3' : Cbase ∪ G₃'.image (LinEq.mk e₃.coeff) ∈ lcur3 :=
                  List.mem_append_right _ (List.mem_singleton_self _)
                have hr₃_notG3' : r₃ ∉ G₃' := fun h ↦ hr₃_img (Finset.erase_subset _ _ h)
                obtain ⟨lelim, hlelim, hCbase, hlen_elim⟩ :=
                  resLinSeq_elim_of_notMem hlcur3 hM3 hr₃_notG3' hG3'
                let Rnext : ResLinClause p n := R ∪ encodeNeqLit p e₂
                have hRnext_sub : Rnext ⊆ target := by
                  intro d hd
                  rcases Finset.mem_union.mp hd with hR' | he2'
                  · exact hRsub hR'
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _ he2')
                have hCbase_eq : Rnext ∪ S'.image (LinEq.mk e₁.coeff) = Cbase := by
                  ext d; simp [Rnext, Cbase, R', or_comm]
                rw [← hCbase_eq] at hCbase
                obtain ⟨ladd, hladd, Rfin, hRfin_sub, hRfin_mem, hlen_add⟩ :=
                  ihS hS'_sub Rnext (lcur3 ++ lelim) hlelim
                    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                      (List.mem_append_left _ hG2c))))
                    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                      (List.mem_append_left _ hG3c))))
                    hCbase hRnext_sub
                have hG3'_card : G₃'.card + 1 ≤ p := by
                  have h1 : G₃'.card + 1 = (boolImage p e₃.coeff).card :=
                    Finset.card_erase_add_one hd₀
                  have h2 := boolImage_card_le e₃.coeff
                  omega
                refine ⟨[M, M_tmp, Cbase ∪ G₃'.image (LinEq.mk e₃.coeff)] ++ lelim ++ ladd,
                  by simpa [lcur3, List.append_assoc] using hladd, Rfin, hRfin_sub,
                  by simpa [lcur3, List.append_assoc] using hRfin_mem, ?_⟩
                simp only [List.length_append, List.length_cons, List.length_nil,
                  Finset.card_insert_of_notMem hc, Nat.add_mul, one_mul]
                omega
          obtain ⟨lstep, hlstep, Rfin, hRfin_sub, hRfin_mem, hlen_step⟩ :=
            hstep_all ((boolImage p e₁.coeff).erase e₁.rhs) (Finset.Subset.refl _)
              (encodeNeqClause p C') l0 hlG3 hG2_ins hG3_0
              (by simpa [encodeNeqLit, Finset.union_comm] using hC₁_0)
              (fun d hd ↦ Finset.mem_union_right _ hd)
          obtain ⟨lw, hlw, htarget_w, hlen_w⟩ :=
            resLinSeq_weakenFinset hlstep hRfin_mem (target \ Rfin)
          have hunion_t : Rfin ∪ (target \ Rfin) = target :=
            Finset.union_sdiff_of_subset hRfin_sub
          rw [hunion_t] at htarget_w
          have hS_le : ((boolImage p e₁.coeff).erase e₁.rhs).card ≤ p :=
            (Finset.card_le_card (Finset.erase_subset _ _)).trans (boolImage_card_le _)
          have htarget_card : (target \ Rfin).card ≤ Wmax * p :=
            (Finset.card_le_card Finset.sdiff_subset).trans
              (hC_enc_eq ▸ (henc_card_le C).trans (Nat.mul_le_mul_right p (hWmax C hC_mem_all)))
          have hp_ge1 : 1 ≤ p := Nat.pos_of_ne_zero (NeZero.ne p)
          have hWm_le : Wmax * p ≤ p * Wmax * p := by nlinarith
          have hp_le_sq : p ≤ p ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) p
          refine ⟨lG2 ++ lG3 ++ lstep ++ lw, by simpa [l0, List.append_assoc] using hlw,
            by simpa [l0, List.append_assoc] using htarget_w, ?_⟩
          simp only [List.length_append, stepBound]
          have hmul_step : ((boolImage p e₁.coeff).erase e₁.rhs).card * (2 * p + 2) ≤
              p * (2 * p + 2) := Nat.mul_le_mul_right _ hS_le
          have hsq : p * (2 * p + 2) ≤ 4 * p ^ 2 := by nlinarith
          omega
        · -- `e₂.rhs ∉ boolImage p e₂.coeff`: `G₂ = encodeNeqLit p e₂`, weaken `G₂` to `target`.
          have hG2_eq : (boolImage p e₂.coeff).image (LinEq.mk e₂.coeff) = encodeNeqLit p e₂ := by
            simp [encodeNeqLit, Finset.erase_eq_of_notMem he₂_img]
          rw [hG2_eq] at hG2_0
          obtain ⟨lw, hlw, htarget_w, hlen_w⟩ :=
            resLinSeq_weakenFinset hlG3 hG2_0 (target \ encodeNeqLit p e₂)
          have hunion_t : encodeNeqLit p e₂ ∪ (target \ encodeNeqLit p e₂) = target :=
            Finset.union_sdiff_of_subset (fun d hd ↦
              Finset.mem_union_left _ (Finset.mem_union_right _ hd))
          rw [hunion_t] at htarget_w
          have htarget_card : (target \ encodeNeqLit p e₂).card ≤ Wmax * p :=
            (Finset.card_le_card Finset.sdiff_subset).trans
              (hC_enc_eq ▸ (henc_card_le C).trans (Nat.mul_le_mul_right p (hWmax C hC_mem_all)))
          have hp_ge1 : 1 ≤ p := Nat.pos_of_ne_zero (NeZero.ne p)
          have hWm_le : Wmax * p ≤ p * Wmax * p := by nlinarith
          refine ⟨lG2 ++ lG3 ++ lw, by simpa [l0, List.append_assoc] using hlw,
            by simpa [l0, List.append_assoc] using htarget_w, ?_⟩
          simp only [List.length_append, stepBound]
          omega
  obtain ⟨l, hl, hmem, hlen⟩ := hsim π.lines.length le_rfl
  have hempty_mem : (∅ : ResLinClause p n) ∈ l := by
    have hlast : (∅ : ResLinNeqClause p n) ∈ π.lines.take π.lines.length := by
      rw [List.take_length]
      have hm := List.getLast_mem π.nonempty
      rwa [π.conclusion] at hm
    simpa [encodeNeqClause_empty] using hmem ∅ hlast
  -- Truncate `l` at the first occurrence of `∅` so that `getLast = ∅`.
  obtain ⟨i₀, hi₀⟩ := List.mem_iff_get.mp hempty_mem
  let lfin := l.take (i₀.1 + 1)
  have hlfin_ne : lfin ≠ [] := by
    intro h0
    have hlen0 : lfin.length = 0 := by simp [h0]
    simp only [lfin, List.length_take] at hlen0
    omega
  have hlfin_valid : ResLinSeq Φ lfin := by
    intro ⟨j, hj⟩
    have hj_l : j < l.length := by
      simp only [lfin, List.length_take] at hj; omega
    have htake : lfin.take j = l.take j := by
      simp only [lfin, List.take_take]
      congr 1
      simp only [lfin, List.length_take] at hj
      omega
    have hget : lfin.get ⟨j, hj⟩ = l.get ⟨j, hj_l⟩ := by
      simp [lfin, List.get_eq_getElem]
    rw [htake, hget]
    exact hl ⟨j, hj_l⟩
  have hlfin_last : lfin.getLast hlfin_ne = ∅ := by
    rw [List.getLast_eq_getElem]
    have hlen_fin : lfin.length = i₀.1 + 1 := by
      simp only [lfin, List.length_take]
      omega
    simpa [lfin, hlen_fin, List.get_eq_getElem] using hi₀
  refine ⟨⟨lfin, hlfin_ne, hlfin_valid, hlfin_last⟩, ?_⟩
  change lfin.length ≤ π.lines.length * stepBound
  exact (List.length_take_le' _ _).trans hlen

end Papers.arxiv_2202_08214
