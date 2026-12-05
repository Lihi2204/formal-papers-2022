module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abigail Hickok, "Persistence Diagram Bundles: A
Multidimensional Generalization of Vineyards", arXiv:2210.05124 (v2),
https://arxiv.org/abs/2210.05124. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Papers.arxiv_2210_05124.Defs
public import Papers.arxiv_2210_05124.SimplexPairing
public import Papers.arxiv_2210_05124.VineyardUpdates

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-!
# Monodromy Complex, Explicit Filtration, and Degree-1 Pairing Templates

Formalization of the 11-simplex monodromy complex, continuous monodromy filtration conditions,
and explicit degree-1 `birthDeathTemplate` / `persistenceDiagramSet` computations across all
quadrants, half-axes, and the origin from Section 5 and
Section 6 of Hickok (`arXiv:2210.05124v2`), proved under standard Lean axioms.
(Global-section monodromy, `S^1` restriction, and vineyard instability live in
`MonodromySections`.)

## Main declarations
- `Papers.arxiv_2210_05124.monodromyComplex`, `Papers.arxiv_2210_05124.monoA`,
  `Papers.arxiv_2210_05124.monoB`, `Papers.arxiv_2210_05124.monoC`,
  `Papers.arxiv_2210_05124.monoD`, `Papers.arxiv_2210_05124.monodromyIdx0`,
  `Papers.arxiv_2210_05124.monodromyIdx`, `Papers.arxiv_2210_05124.card_faces_monodromyComplex`.
- `Papers.arxiv_2210_05124.IsMonodromyFiltration`,
  `Papers.arxiv_2210_05124.monodromyFiltration`,
  `Papers.arxiv_2210_05124.monodromyOfFiltration`,
  `Papers.arxiv_2210_05124.monodromyFiberedFiltration`.
- `Papers.arxiv_2210_05124.birthDeathTemplate_monodromyIdx`,
  `Papers.arxiv_2210_05124.birthDeathTemplate_monodromy_q1`,
  `Papers.arxiv_2210_05124.birthDeathTemplate_monodromy_q2`,
  `Papers.arxiv_2210_05124.birthDeathTemplate_monodromy_q3`,
  `Papers.arxiv_2210_05124.birthDeathTemplate_monodromy_q4`,
  `Papers.arxiv_2210_05124.persistenceDiagramSet_monodromy_of_nonneg`,
  `Papers.arxiv_2210_05124.persistenceDiagramSet_monodromy_of_nonpos`.

## Source correspondence
- Source file: `theory.tex` (`arXiv:2210.05124v2`)
- `\label{fig:inconsistent_K}`, `\label{fig:filtfunction}`: `monodromyComplex`, `monoA`, `monoB`,
  `monoC`, `monoD`, `monodromyIdx0`, `IsMonodromyFiltration`, `monodromyFiltration`.
- `\label{fig:inconsistent_pairings}`, `\label{ex:sheaf}`: `birthDeathTemplate_monodromy_q1`,
  `birthDeathTemplate_monodromy_q2`, `birthDeathTemplate_monodromy_q3`,
  `birthDeathTemplate_monodromy_q4`, and half-axis/origin templates.
- `\label{prop:monodromy}` (diagram fiber computations):
  `persistenceDiagramSet_monodromy_of_nonneg`, `persistenceDiagramSet_monodromy_of_nonpos`.

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_2210_05124
open CategoryTheory Set Topology
open scoped ContDiff Manifold

/-! ### 1. The 11-Simplex Monodromy Complex and Intrinsic Indexing -/

/-- The 11-simplex complex `K` of `\label{fig:inconsistent_K}` (`theory.tex:665`): union of the
two 2-simplices `{0, 1, 2}` and `{0, 2, 3}` sharing the edge `{0, 2}`. -/
@[expose] def monodromyComplex : PreAbstractSimplicialComplex (Fin 4) where
  faces := {σ : Finset (Fin 4) | σ.Nonempty ∧ (σ ⊆ {0, 1, 2} ∨ σ ⊆ {0, 2, 3})}
  isRelLowerSet_faces := fun {_} ⟨hne, hsub⟩ ↦ ⟨hne, fun _ hτσ hτne ↦
    ⟨hτne, hsub.imp (fun h ↦ hτσ.trans h) (fun h ↦ hτσ.trans h)⟩⟩

lemma monodromyComplex_def :
    monodromyComplex =
      { faces := {σ : Finset (Fin 4) | σ.Nonempty ∧ (σ ⊆ {0, 1, 2} ∨ σ ⊆ {0, 2, 3})}
        isRelLowerSet_faces := monodromyComplex.isRelLowerSet_faces } := rfl

@[simp, grind =] lemma mem_monodromyComplex_iff {σ : Finset (Fin 4)} :
    σ ∈ monodromyComplex ↔ σ.Nonempty ∧ (σ ⊆ {0, 1, 2} ∨ σ ⊆ {0, 2, 3}) := Iff.rfl

theorem finite_faces_monodromyComplex : monodromyComplex.faces.Finite := Set.toFinite _

/-- Edge `a = {0, 1}` of `monodromyComplex`. -/
@[expose] def monoA : TauCeti.SetLike.Face monodromyComplex :=
  ⟨{0, 1}, mem_monodromyComplex_iff.mpr (by decide)⟩

/-- Edge `b = {0, 2}` of `monodromyComplex`. -/
@[expose] def monoB : TauCeti.SetLike.Face monodromyComplex :=
  ⟨{0, 2}, mem_monodromyComplex_iff.mpr (by decide)⟩

/-- Triangle `c = {0, 1, 2}` of `monodromyComplex`. -/
@[expose] def monoC : TauCeti.SetLike.Face monodromyComplex :=
  ⟨{0, 1, 2}, mem_monodromyComplex_iff.mpr (by decide)⟩

/-- Triangle `d = {0, 2, 3}` of `monodromyComplex`. -/
@[expose] def monoD : TauCeti.SetLike.Face monodromyComplex :=
  ⟨{0, 2, 3}, mem_monodromyComplex_iff.mpr (by decide)⟩

@[simp] lemma monoA_val : monoA.1 = {0, 1} := rfl
@[simp] lemma monoB_val : monoB.1 = {0, 2} := rfl
@[simp] lemma monoC_val : monoC.1 = {0, 1, 2} := rfl
@[simp] lemma monoD_val : monoD.1 = {0, 2, 3} := rfl

private lemma ne_of_val_ne {σ τ : TauCeti.SetLike.Face monodromyComplex} (h : σ.1 ≠ τ.1) : σ ≠ τ :=
  fun heq ↦ h (congrArg Subtype.val heq)

@[simp] lemma monoA_ne_monoB : monoA ≠ monoB := ne_of_val_ne (by decide)
@[simp] lemma monoA_ne_monoC : monoA ≠ monoC := ne_of_val_ne (by decide)
@[simp] lemma monoA_ne_monoD : monoA ≠ monoD := ne_of_val_ne (by decide)
@[simp] lemma monoB_ne_monoC : monoB ≠ monoC := ne_of_val_ne (by decide)
@[simp] lemma monoB_ne_monoD : monoB ≠ monoD := ne_of_val_ne (by decide)
@[simp] lemma monoC_ne_monoD : monoC ≠ monoD := ne_of_val_ne (by decide)

private def monodromyFinset : Fin 11 → Finset (Fin 4)
  | 0 => {0} | 1 => {1} | 2 => {2} | 3 => {3} | 4 => {1, 2} | 5 => {2, 3}
  | 6 => {0, 3} | 7 => {0, 1} | 8 => {0, 2} | 9 => {0, 1, 2} | 10 => {0, 2, 3}

private def monodromyFinsetIdx (σ : Finset (Fin 4)) : Fin 11 :=
  if σ = {0} then 0 else if σ = {1} then 1 else if σ = {2} then 2 else
  if σ = {3} then 3 else if σ = {1, 2} then 4 else if σ = {2, 3} then 5 else
  if σ = {0, 3} then 6 else if σ = {0, 1} then 7 else if σ = {0, 2} then 8 else
  if σ = {0, 1, 2} then 9 else 10

private lemma monodromyFinset_mem (i : Fin 11) : monodromyFinset i ∈ monodromyComplex := by
  rw [mem_monodromyComplex_iff]; revert i; decide

private lemma monodromyFinsetIdx_monodromyFinset :
    ∀ i : Fin 11, monodromyFinsetIdx (monodromyFinset i) = i := by decide

private lemma monodromyFinset_monodromyFinsetIdx :
    ∀ σ : Finset (Fin 4), (σ.Nonempty ∧ (σ ⊆ {0, 1, 2} ∨ σ ⊆ {0, 2, 3})) →
      monodromyFinset (monodromyFinsetIdx σ) = σ := by decide

/-- Canonical face-compatible intrinsic indexing `monodromyIdx0 : Face monodromyComplex ≃ Fin 11`
(`0..3` vertices, `4..6` remaining edges, `7 ↦ a`, `8 ↦ b`, `9 ↦ c`, `10 ↦ d`). -/
def monodromyIdx0 : TauCeti.SetLike.Face monodromyComplex ≃ Fin 11 where
  toFun σ := monodromyFinsetIdx σ.1
  invFun i := ⟨monodromyFinset i, monodromyFinset_mem i⟩
  left_inv σ :=
    Subtype.ext (monodromyFinset_monodromyFinsetIdx σ.1 (mem_monodromyComplex_iff.mp σ.2))
  right_inv i := monodromyFinsetIdx_monodromyFinset i

private lemma monodromyIdx0_eq (σ : TauCeti.SetLike.Face monodromyComplex) :
    monodromyIdx0 σ = monodromyFinsetIdx σ.1 := rfl
private lemma monodromyIdx0_symm_val (i : Fin 11) :
    (monodromyIdx0.symm i).1 = monodromyFinset i := rfl

@[simp] lemma monodromyIdx0_monoA : monodromyIdx0 monoA = 7 := by rw [monodromyIdx0_eq]; decide
@[simp] lemma monodromyIdx0_monoB : monodromyIdx0 monoB = 8 := by rw [monodromyIdx0_eq]; decide
@[simp] lemma monodromyIdx0_monoC : monodromyIdx0 monoC = 9 := by rw [monodromyIdx0_eq]; decide
@[simp] lemma monodromyIdx0_monoD : monodromyIdx0 monoD = 10 := by rw [monodromyIdx0_eq]; decide
@[simp] lemma monodromyIdx0_symm_7 : monodromyIdx0.symm 7 = monoA :=
  Subtype.ext (by rw [monodromyIdx0_symm_val]; decide)
@[simp] lemma monodromyIdx0_symm_8 : monodromyIdx0.symm 8 = monoB :=
  Subtype.ext (by rw [monodromyIdx0_symm_val]; decide)
@[simp] lemma monodromyIdx0_symm_9 : monodromyIdx0.symm 9 = monoC :=
  Subtype.ext (by rw [monodromyIdx0_symm_val]; decide)
@[simp] lemma monodromyIdx0_symm_10 : monodromyIdx0.symm 10 = monoD :=
  Subtype.ext (by rw [monodromyIdx0_symm_val]; decide)

instance instFintypeFaceMonodromyComplex : Fintype (TauCeti.SetLike.Face monodromyComplex) :=
  Fintype.ofEquiv (Fin 11) monodromyIdx0.symm

theorem card_faces_monodromyComplex :
    Fintype.card (TauCeti.SetLike.Face monodromyComplex) = 11 := by
  simpa using Fintype.card_congr monodromyIdx0

/-- Parametrized family of the 4 possible face-compatible indexings on `monodromyComplex`
induced by permuting `(a, b)` in `{7, 8}` and `(c, d)` in `{9, 10}`. -/
def monodromyIdx (swapAB swapCD : Bool) : TauCeti.SetLike.Face monodromyComplex ≃ Fin 11 :=
  let e1 := if swapAB then monodromyIdx0.trans (Equiv.swap 7 8) else monodromyIdx0
  if swapCD then e1.trans (Equiv.swap 9 10) else e1

lemma monodromyIdx_false_false : monodromyIdx false false = monodromyIdx0 := by simp [monodromyIdx]

private lemma monodromyIdx_eval (swapAB swapCD : Bool) :
    monodromyIdx swapAB swapCD monoA = (if swapAB then 8 else 7) ∧
    monodromyIdx swapAB swapCD monoB = (if swapAB then 7 else 8) ∧
    monodromyIdx swapAB swapCD monoC = (if swapCD then 10 else 9) ∧
    monodromyIdx swapAB swapCD monoD = (if swapCD then 9 else 10) := by
  cases swapAB <;> cases swapCD <;>
    simp only [monodromyIdx, Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply,
      monodromyIdx0_monoA, monodromyIdx0_monoB, monodromyIdx0_monoC, monodromyIdx0_monoD] <;>
    decide

private lemma monodromyIdx_eq_of_lt7 (swapAB swapCD : Bool)
    {ρ : TauCeti.SetLike.Face monodromyComplex} (hρ : (monodromyIdx0 ρ : ℕ) < 7) :
    monodromyIdx swapAB swapCD ρ = monodromyIdx0 ρ := by
  have hne : ∀ k : Fin 11, 7 ≤ k.1 → monodromyIdx0 ρ ≠ k := fun k hk h ↦ by rw [h] at hρ; omega
  simp only [monodromyIdx]
  cases swapAB <;> cases swapCD <;> simp [Equiv.swap_apply_of_ne_of_ne, hne 7 (by decide),
    hne 8 (by decide), hne 9 (by decide), hne 10 (by decide)]

private lemma face_cases (ρ : TauCeti.SetLike.Face monodromyComplex) :
    (monodromyIdx0 ρ : ℕ) < 7 ∨ ρ = monoA ∨ ρ = monoB ∨ ρ = monoC ∨ ρ = monoD := by
  have hm : ∀ i : Fin 11, (i : ℕ) < 7 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by decide
  rcases hm (monodromyIdx0 ρ) with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (monodromyIdx0.injective (h.trans monodromyIdx0_monoA.symm)))
  · exact Or.inr (Or.inr (Or.inl (monodromyIdx0.injective (h.trans monodromyIdx0_monoB.symm))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (monodromyIdx0.injective (h.trans monodromyIdx0_monoC.symm)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      (monodromyIdx0.injective (h.trans monodromyIdx0_monoD.symm)))))

private lemma monodromyIdx_card_band (swapAB swapCD : Bool)
    (ρ : TauCeti.SetLike.Face monodromyComplex) :
    (ρ.1.card = 1 ∧ (monodromyIdx swapAB swapCD ρ : ℕ) < 4) ∨
    (ρ.1.card = 2 ∧ 4 ≤ (monodromyIdx swapAB swapCD ρ : ℕ) ∧
      (monodromyIdx swapAB swapCD ρ : ℕ) ≤ 8) ∨
    (ρ.1.card = 3 ∧ 9 ≤ (monodromyIdx swapAB swapCD ρ : ℕ)) := by
  have hm : ∀ i : Fin 11, (i : ℕ) < 7 →
      ((monodromyFinset i).card = 1 ∧ (i : ℕ) < 4) ∨
      ((monodromyFinset i).card = 2 ∧ 4 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 8) := by decide
  obtain ⟨hA, hB, hC, hD⟩ := monodromyIdx_eval swapAB swapCD
  rcases face_cases ρ with h7 | rfl | rfl | rfl | rfl
  · have h0 := hm (monodromyIdx0 ρ) h7
    rw [← monodromyIdx0_symm_val, Equiv.symm_apply_apply] at h0
    rw [monodromyIdx_eq_of_lt7 swapAB swapCD h7]; exact h0.imp_right Or.inl
  · right; left; rw [hA, monoA_val]; cases swapAB <;> decide
  · right; left; rw [hB, monoB_val]; cases swapAB <;> decide
  · right; right; rw [hC, monoC_val]; cases swapCD <;> decide
  · right; right; rw [hD, monoD_val]; cases swapCD <;> decide

theorem isFaceCompatibleOrder_monodromyIdx (swapAB swapCD : Bool) :
    IsFaceCompatibleOrder monodromyComplex (monodromyIdx swapAB swapCD) := by
  intro σ τ hστ
  have hcard := Finset.card_lt_card hστ
  rcases monodromyIdx_card_band swapAB swapCD σ with ⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩ <;>
    rcases monodromyIdx_card_band swapAB swapCD τ with ⟨_, ht⟩ | ⟨_, ht⟩ | ⟨_, ht⟩ <;>
    simp only [Fin.lt_def] <;> omega

theorem isFaceCompatibleOrder_monodromyIdx0 :
    IsFaceCompatibleOrder monodromyComplex monodromyIdx0 :=
  isFaceCompatibleOrder_monodromyIdx false false

@[simp] lemma monodromyIdx_monoA (swapAB swapCD : Bool) :
    monodromyIdx swapAB swapCD monoA = if swapAB then 8 else 7 := (monodromyIdx_eval _ _).1
@[simp] lemma monodromyIdx_monoB (swapAB swapCD : Bool) :
    monodromyIdx swapAB swapCD monoB = if swapAB then 7 else 8 := (monodromyIdx_eval _ _).2.1
@[simp] lemma monodromyIdx_monoC (swapAB swapCD : Bool) :
    monodromyIdx swapAB swapCD monoC = if swapCD then 10 else 9 := (monodromyIdx_eval _ _).2.2.1
@[simp] lemma monodromyIdx_monoD (swapAB swapCD : Bool) :
    monodromyIdx swapAB swapCD monoD = if swapCD then 9 else 10 := (monodromyIdx_eval _ _).2.2.2

/-- Swapping `monoA` and `monoB` is an adjacent transposition `monodromyIdx false · → true ·`. -/
theorem isAdjacentTransposition_monodromyIdx_ab (swapCD : Bool) :
    IsAdjacentTransposition (monodromyIdx false swapCD) (monodromyIdx true swapCD)
      monoA monoB := by
  rw [isAdjacentTransposition_iff]
  refine ⟨monoA_ne_monoB, by simp, Equiv.ext fun σ ↦ ?_⟩
  cases swapCD
  · simp only [monodromyIdx, Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply,
      monodromyIdx0_monoA, monodromyIdx0_monoB]
  · simp only [monodromyIdx, Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply,
      monodromyIdx0_monoA, monodromyIdx0_monoB]
    generalize monodromyIdx0 σ = k; revert k; decide

/-- Swapping `monoC` and `monoD` is an adjacent transposition `monodromyIdx · false → · true`. -/
theorem isAdjacentTransposition_monodromyIdx_cd (swapAB : Bool) :
    IsAdjacentTransposition (monodromyIdx swapAB false) (monodromyIdx swapAB true)
      monoC monoD := by
  rw [isAdjacentTransposition_iff]
  refine ⟨monoC_ne_monoD, by simp, Equiv.ext fun σ ↦ ?_⟩
  cases swapAB
  · simp only [monodromyIdx, Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply,
      monodromyIdx0_monoC, monodromyIdx0_monoD]
  · simp only [monodromyIdx, Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply,
      monodromyIdx0_monoC, monodromyIdx0_monoD]
    generalize monodromyIdx0 σ = k; revert k; decide

/-! ### 2. Monodromy Filtration Conditions and Explicit Realization -/

/-- Monodromy filtration conditions of Proposition 5.3 (`theory.tex:669-675`). -/
def IsMonodromyFiltration (f : Finset (Fin 4) → (ℝ × ℝ) → ℝ) : Prop :=
  IsContinuousFiltration monodromyComplex f ∧
  (∀ p : ℝ × ℝ, monodromyComplex.IsFaceMonotone (fun σ ↦ f σ p)) ∧
  (∀ p : ℝ × ℝ, 0 < f monoA.1 p ∧ 0 < f monoB.1 p ∧
    f monoA.1 p < f monoC.1 p ∧ f monoA.1 p < f monoD.1 p ∧
    f monoB.1 p < f monoC.1 p ∧ f monoB.1 p < f monoD.1 p) ∧
  (∀ x y : ℝ, (0 < y → f monoB.1 (x, y) < f monoA.1 (x, y)) ∧
    (y < 0 → f monoA.1 (x, y) < f monoB.1 (x, y))) ∧
  (∀ x y : ℝ, (0 < x → f monoD.1 (x, y) < f monoC.1 (x, y)) ∧
    (x < 0 → f monoC.1 (x, y) < f monoD.1 (x, y))) ∧
  (∀ σ ∈ monodromyComplex, σ ≠ monoA.1 → σ ≠ monoB.1 → σ ≠ monoC.1 → σ ≠ monoD.1 →
    ∀ p : ℝ × ℝ, f σ p = 0)

lemma isMonodromyFiltration_iff (f : Finset (Fin 4) → (ℝ × ℝ) → ℝ) :
    IsMonodromyFiltration f ↔
      IsContinuousFiltration monodromyComplex f ∧
      (∀ p : ℝ × ℝ, monodromyComplex.IsFaceMonotone (fun σ ↦ f σ p)) ∧
      (∀ p : ℝ × ℝ, 0 < f monoA.1 p ∧ 0 < f monoB.1 p ∧
        f monoA.1 p < f monoC.1 p ∧ f monoA.1 p < f monoD.1 p ∧
        f monoB.1 p < f monoC.1 p ∧ f monoB.1 p < f monoD.1 p) ∧
      (∀ x y : ℝ, (0 < y → f monoB.1 (x, y) < f monoA.1 (x, y)) ∧
        (y < 0 → f monoA.1 (x, y) < f monoB.1 (x, y))) ∧
      (∀ x y : ℝ, (0 < x → f monoD.1 (x, y) < f monoC.1 (x, y)) ∧
        (x < 0 → f monoC.1 (x, y) < f monoD.1 (x, y))) ∧
      (∀ σ ∈ monodromyComplex, σ ≠ monoA.1 → σ ≠ monoB.1 → σ ≠ monoC.1 → σ ≠ monoD.1 →
        ∀ p : ℝ × ℝ, f σ p = 0) := Iff.rfl

section IsMonodromyFiltrationAPI
variable {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ} (hf : IsMonodromyFiltration f)
include hf

lemma IsMonodromyFiltration.continuous : IsContinuousFiltration monodromyComplex f := hf.1
lemma IsMonodromyFiltration.faceMonotone (p : ℝ × ℝ) :
    monodromyComplex.IsFaceMonotone (fun σ ↦ f σ p) := hf.2.1 p
lemma IsMonodromyFiltration.a_pos (p : ℝ × ℝ) : 0 < f monoA.1 p := (hf.2.2.1 p).1
lemma IsMonodromyFiltration.b_pos (p : ℝ × ℝ) : 0 < f monoB.1 p := (hf.2.2.1 p).2.1
lemma IsMonodromyFiltration.a_lt_c (p : ℝ × ℝ) : f monoA.1 p < f monoC.1 p := (hf.2.2.1 p).2.2.1
lemma IsMonodromyFiltration.a_lt_d (p : ℝ × ℝ) : f monoA.1 p < f monoD.1 p := (hf.2.2.1 p).2.2.2.1
lemma IsMonodromyFiltration.b_lt_c (p : ℝ × ℝ) : f monoB.1 p < f monoC.1 p :=
  (hf.2.2.1 p).2.2.2.2.1
lemma IsMonodromyFiltration.b_lt_d (p : ℝ × ℝ) : f monoB.1 p < f monoD.1 p :=
  (hf.2.2.1 p).2.2.2.2.2
lemma IsMonodromyFiltration.b_lt_a_of_pos {x y : ℝ} (hy : 0 < y) :
    f monoB.1 (x, y) < f monoA.1 (x, y) := (hf.2.2.2.1 x y).1 hy
lemma IsMonodromyFiltration.a_lt_b_of_neg {x y : ℝ} (hy : y < 0) :
    f monoA.1 (x, y) < f monoB.1 (x, y) := (hf.2.2.2.1 x y).2 hy
lemma IsMonodromyFiltration.d_lt_c_of_pos {x y : ℝ} (hx : 0 < x) :
    f monoD.1 (x, y) < f monoC.1 (x, y) := (hf.2.2.2.2.1 x y).1 hx
lemma IsMonodromyFiltration.c_lt_d_of_neg {x y : ℝ} (hx : x < 0) :
    f monoC.1 (x, y) < f monoD.1 (x, y) := (hf.2.2.2.2.1 x y).2 hx
lemma IsMonodromyFiltration.eq_zero_of_other {σ : Finset (Fin 4)} (hσ : σ ∈ monodromyComplex)
    (ha : σ ≠ monoA.1) (hb : σ ≠ monoB.1) (hc : σ ≠ monoC.1) (hd : σ ≠ monoD.1) (p : ℝ × ℝ) :
    f σ p = 0 := hf.2.2.2.2.2 σ hσ ha hb hc hd p

end IsMonodromyFiltrationAPI

private lemma eq_zero_of_continuous_sign {g : ℝ → ℝ} (hg : Continuous g)
    (hp : ∀ t > 0, 0 < g t) (hn : ∀ t < 0, g t < 0) : g 0 = 0 := by
  by_contra h0
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hg.continuousAt (|g 0|) (abs_pos.mpr h0)
  have h1 : |g (δ / 2) - g 0| < |g 0| :=
    h (by simpa [Real.dist_eq, abs_of_pos hδ] using by linarith)
  have h2 : |g (-(δ / 2)) - g 0| < |g 0| :=
    h (by simpa [Real.dist_eq, abs_neg, abs_of_pos hδ] using by linarith)
  have gp := hp (δ / 2) (by positivity); have gn := hn (-(δ / 2)) (by linarith)
  rcases abs_lt.mp h1 with ⟨_, h1r⟩; rcases abs_lt.mp h2 with ⟨h2l, _⟩
  rcases lt_or_gt_of_ne h0 with hg0 | hg0
  · rw [abs_of_neg hg0] at h1r; linarith
  · rw [abs_of_pos hg0] at h2l; linarith

/-- Continuity forces `f a (x, 0) = f b (x, 0)` along the `x`-axis. -/
theorem IsMonodromyFiltration.a_eq_b_of_snd_zero {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (x : ℝ) : f monoA.1 (x, 0) = f monoB.1 (x, 0) :=
  sub_eq_zero.mp <| eq_zero_of_continuous_sign
    (((hf.continuous monoA.1 monoA.2).sub (hf.continuous monoB.1 monoB.2)).comp
      (continuous_const.prodMk continuous_id))
    (fun _ hy ↦ sub_pos.mpr (hf.b_lt_a_of_pos hy))
    (fun _ hy ↦ sub_neg.mpr (hf.a_lt_b_of_neg hy))

/-- Continuity forces `f c (0, y) = f d (0, y)` along the `y`-axis. -/
theorem IsMonodromyFiltration.c_eq_d_of_fst_zero {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (y : ℝ) : f monoC.1 (0, y) = f monoD.1 (0, y) :=
  sub_eq_zero.mp <| eq_zero_of_continuous_sign
    (((hf.continuous monoC.1 monoC.2).sub (hf.continuous monoD.1 monoD.2)).comp
      (continuous_id.prodMk continuous_const))
    (fun _ hx ↦ sub_pos.mpr (hf.d_lt_c_of_pos hx))
    (fun _ hx ↦ sub_neg.mpr (hf.c_lt_d_of_neg hx))

/-- Explicit scale-parameterized continuous monodromy filtration (`theory.tex`, Fig. 4B)
with amplitude parameter `M > 0`. -/
noncomputable def monodromyFiltration (M : ℝ) (σ : Finset (Fin 4)) (p : ℝ × ℝ) : ℝ :=
  if σ = monoA.1 then 2 * M + M * (p.2 / (1 + |p.2|)) else
  if σ = monoB.1 then 2 * M - M * (p.2 / (1 + |p.2|)) else
  if σ = monoC.1 then 5 * M + M * (p.1 / (1 + |p.1|)) else
  if σ = monoD.1 then 5 * M - M * (p.1 / (1 + |p.1|)) else 0

lemma monodromyFiltration_monoA (M : ℝ) (p : ℝ × ℝ) :
    monodromyFiltration M monoA.1 p = 2 * M + M * (p.2 / (1 + |p.2|)) := by
  simp [monodromyFiltration]

lemma monodromyFiltration_monoB (M : ℝ) (p : ℝ × ℝ) :
    monodromyFiltration M monoB.1 p = 2 * M - M * (p.2 / (1 + |p.2|)) := by
  dsimp only [monodromyFiltration]; rw [ite_eq_right (by decide), ite_eq_left rfl]

lemma monodromyFiltration_monoC (M : ℝ) (p : ℝ × ℝ) :
    monodromyFiltration M monoC.1 p = 5 * M + M * (p.1 / (1 + |p.1|)) := by
  dsimp only [monodromyFiltration]
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

lemma monodromyFiltration_monoD (M : ℝ) (p : ℝ × ℝ) :
    monodromyFiltration M monoD.1 p = 5 * M - M * (p.1 / (1 + |p.1|)) := by
  dsimp only [monodromyFiltration]
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

lemma monodromyFiltration_other (M : ℝ) {σ : Finset (Fin 4)}
    (ha : σ ≠ monoA.1) (hb : σ ≠ monoB.1) (hc : σ ≠ monoC.1) (hd : σ ≠ monoD.1)
    (p : ℝ × ℝ) : monodromyFiltration M σ p = 0 := by
  dsimp only [monodromyFiltration]; rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right hc,
    ite_eq_right hd]

private lemma abs_div_one_add_abs_lt_one (t : ℝ) : |t / (1 + |t|)| < 1 := by
  rw [abs_div, abs_of_pos (by positivity : 0 < 1 + |t|), div_lt_one (by positivity)]; linarith

theorem isMonodromyFiltration_monodromyFiltration {M : ℝ} (hM : 0 < M) :
    IsMonodromyFiltration (monodromyFiltration M) := by
  have hb : ∀ t : ℝ, -M < M * (t / (1 + |t|)) ∧ M * (t / (1 + |t|)) < M := fun t ↦ by
    obtain ⟨h1, h2⟩ := abs_lt.mp (abs_div_one_add_abs_lt_one t); exact ⟨by nlinarith, by nlinarith⟩
  have hnonneg : ∀ σ ∈ monodromyComplex, ∀ p : ℝ × ℝ, 0 ≤ monodromyFiltration M σ p := by
    intro σ _ p; obtain ⟨ha1, _⟩ := hb p.2; obtain ⟨hc1, _⟩ := hb p.1
    by_cases ha : σ = monoA.1; · rw [ha, monodromyFiltration_monoA]; linarith
    by_cases hb' : σ = monoB.1; · rw [hb', monodromyFiltration_monoB]; linarith
    by_cases hc : σ = monoC.1; · rw [hc, monodromyFiltration_monoC]; linarith
    by_cases hd : σ = monoD.1; · rw [hd, monodromyFiltration_monoD]; linarith
    rw [monodromyFiltration_other M ha hb' hc hd p]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun σ _ ha hb' hc hd p ↦ monodromyFiltration_other M ha hb' hc hd p⟩
  · intro σ _
    have hs : Continuous fun t : ℝ ↦ t / (1 + |t|) :=
      continuous_id.div (continuous_const.add continuous_abs) fun _ ↦ by positivity
    by_cases ha : σ = monoA.1
    · have heq : (fun p ↦ monodromyFiltration M σ p) =
          fun p ↦ 2 * M + M * (p.2 / (1 + |p.2|)) :=
        funext fun p ↦ by rw [ha, monodromyFiltration_monoA]
      exact heq ▸ continuous_const.add (continuous_const.mul (hs.comp continuous_snd))
    by_cases hb' : σ = monoB.1
    · have heq : (fun p ↦ monodromyFiltration M σ p) =
          fun p ↦ 2 * M - M * (p.2 / (1 + |p.2|)) :=
        funext fun p ↦ by rw [hb', monodromyFiltration_monoB]
      exact heq ▸ continuous_const.sub (continuous_const.mul (hs.comp continuous_snd))
    by_cases hc : σ = monoC.1
    · have heq : (fun p ↦ monodromyFiltration M σ p) =
          fun p ↦ 5 * M + M * (p.1 / (1 + |p.1|)) :=
        funext fun p ↦ by rw [hc, monodromyFiltration_monoC]
      exact heq ▸ continuous_const.add (continuous_const.mul (hs.comp continuous_fst))
    by_cases hd : σ = monoD.1
    · have heq : (fun p ↦ monodromyFiltration M σ p) =
          fun p ↦ 5 * M - M * (p.1 / (1 + |p.1|)) :=
        funext fun p ↦ by rw [hd, monodromyFiltration_monoD]
      exact heq ▸ continuous_const.sub (continuous_const.mul (hs.comp continuous_fst))
    have heq : (fun p ↦ monodromyFiltration M σ p) = fun _ ↦ 0 :=
      funext fun p ↦ monodromyFiltration_other M ha hb' hc hd p
    exact heq ▸ continuous_const
  · intro p σ τ hσ hτ hτσ
    rcases eq_or_ssubset_of_subset hτσ with rfl | hss; · exact le_rfl
    have hlt_card : τ.card < σ.card := Finset.card_lt_card hss
    have hcd : ∀ s ∈ monodromyComplex, s.card ≤ 3 ∧ (s.card = 3 → s = monoC.1 ∨ s = monoD.1) :=
      fun s hs ↦ (by decide : ∀ t : Finset (Fin 4),
        (t.Nonempty ∧ (t ⊆ {0, 1, 2} ∨ t ⊆ {0, 2, 3})) →
          t.card ≤ 3 ∧ (t.card = 3 → t = {0, 1, 2} ∨ t = {0, 2, 3})) s
        (mem_monodromyComplex_iff.mp hs)
    have hσ_le3 : σ.card ≤ 3 := (hcd σ hσ).1
    have hτ_le2 : τ.card ≤ 2 := by omega
    have hτC : τ ≠ monoC.1 := fun h ↦ by rw [h, monoC_val] at hτ_le2; revert hτ_le2; decide
    have hτD : τ ≠ monoD.1 := fun h ↦ by rw [h, monoD_val] at hτ_le2; revert hτ_le2; decide
    obtain ⟨_, h2p⟩ := hb p.2; obtain ⟨h1l, _⟩ := hb p.1
    by_cases hτA : τ = monoA.1
    · have hτ2 : τ.card = 2 := by rw [hτA, monoA_val]; decide
      rcases (hcd σ hσ).2 (by omega) with rfl | rfl <;> rw [hτA] <;>
        simp only [monodromyFiltration_monoA, monodromyFiltration_monoC, monodromyFiltration_monoD]
        <;> linarith
    by_cases hτB : τ = monoB.1
    · have hτ2 : τ.card = 2 := by rw [hτB, monoB_val]; decide
      rcases (hcd σ hσ).2 (by omega) with rfl | rfl <;> rw [hτB] <;>
        simp only [monodromyFiltration_monoB, monodromyFiltration_monoC, monodromyFiltration_monoD]
        <;> linarith
    dsimp only; rw [monodromyFiltration_other M hτA hτB hτC hτD p]; exact hnonneg σ hσ p
  · intro p; obtain ⟨_, _⟩ := hb p.2; obtain ⟨_, _⟩ := hb p.1
    simp only [monodromyFiltration_monoA, monodromyFiltration_monoB,
      monodromyFiltration_monoC, monodromyFiltration_monoD]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro x y; refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩ <;>
      simp only [monodromyFiltration_monoA, monodromyFiltration_monoB]
    · have : 0 < M * (y / (1 + |y|)) := mul_pos hM (div_pos hy (by positivity)); linarith
    · have : M * (y / (1 + |y|)) < 0 :=
        mul_neg_of_pos_of_neg hM (div_neg_of_neg_of_pos hy (by positivity)); linarith
  · intro x y; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩ <;>
      simp only [monodromyFiltration_monoC, monodromyFiltration_monoD]
    · have : 0 < M * (x / (1 + |x|)) := mul_pos hM (div_pos hx (by positivity)); linarith
    · have : M * (x / (1 + |x|)) < 0 :=
        mul_neg_of_pos_of_neg hM (div_neg_of_neg_of_pos hx (by positivity)); linarith

/-- Bundled `FiberedFiltration` associated to any `IsMonodromyFiltration f`. -/
@[expose] def monodromyOfFiltration {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) : FiberedFiltration (ℝ × ℝ) (Fin 4) :=
  FiberedFiltration.ofConst monodromyComplex finite_faces_monodromyComplex f hf.faceMonotone

/-- Bundled `FiberedFiltration` associated to `monodromyFiltration M` (`0 < M`). -/
noncomputable def monodromyFiberedFiltration (M : ℝ) (hM : 0 < M) :
    FiberedFiltration (ℝ × ℝ) (Fin 4) :=
  monodromyOfFiltration (isMonodromyFiltration_monodromyFiltration hM)

/-- Unfolding characterization of `monodromyFiberedFiltration`. -/
lemma monodromyFiberedFiltration_def (M : ℝ) (hM : 0 < M) :
    monodromyFiberedFiltration M hM =
      monodromyOfFiltration (isMonodromyFiltration_monodromyFiltration hM) := by
  rw [monodromyFiberedFiltration]

theorem isContinuous_monodromyOfFiltration {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) : (monodromyOfFiltration hf).IsContinuous :=
  fun _ σ hσ ↦ hf.continuous σ hσ

@[simp] lemma monodromyOfFiltration_complex {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (p : ℝ × ℝ) :
    (monodromyOfFiltration hf).complex p = monodromyComplex := rfl

@[simp] lemma monodromyOfFiltration_val {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (p : ℝ × ℝ) (σ : Finset (Fin 4)) :
    (monodromyOfFiltration hf).val p σ = f σ p := rfl

/-! ### 3. Degree-1 Persistent Homology and Birth/Death Pairings across Quadrants and Axes -/

section DegreeOneHomology

private noncomputable abbrev Cycles1 (L : PreAbstractSimplicialComplex (Fin 4)) :
    Submodule (ZMod 2) (L.ZModTwoChain 1) := LinearMap.ker (L.zmodTwoBoundary 0)

private noncomputable def toCycles1 (L : PreAbstractSimplicialComplex (Fin 4)) :
    L.ZModTwoChain 2 →ₗ[ZMod 2] Cycles1 L :=
  (L.zmodTwoBoundary 1).codRestrict (Cycles1 L) fun c ↦
    LinearMap.congr_fun (L.zmodTwoBoundary_comp_zmodTwoBoundary 0) c

private noncomputable abbrev HomQuot1 (L : PreAbstractSimplicialComplex (Fin 4)) :=
  Cycles1 L ⧸ LinearMap.range (toCycles1 L)

private noncomputable def cyclesMap1 {L M : PreAbstractSimplicialComplex (Fin 4)} (hLM : L ≤ M) :
    Cycles1 L →ₗ[ZMod 2] Cycles1 M :=
  ((PreAbstractSimplicialComplex.zmodTwoChainMap hLM 1).comp (Cycles1 L).subtype).codRestrict _
    fun x ↦ by
      have hc := LinearMap.congr_fun
        (PreAbstractSimplicialComplex.zmodTwoBoundary_comp_zmodTwoChainMap hLM 0) x.1
      change (M.zmodTwoBoundary 0) ((PreAbstractSimplicialComplex.zmodTwoChainMap hLM 1) x.1) =
        (PreAbstractSimplicialComplex.zmodTwoChainMap hLM 0) ((L.zmodTwoBoundary 0) x.1) at hc
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
      rw [hc, LinearMap.mem_ker.mp x.2, map_zero]

private noncomputable def homMapExplicit1 {L M : PreAbstractSimplicialComplex (Fin 4)}
    (hLM : L ≤ M) : HomQuot1 L →ₗ[ZMod 2] HomQuot1 M :=
  Submodule.mapQ _ _ (cyclesMap1 hLM) (Submodule.map_le_iff_le_comap.mp <| by
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨PreAbstractSimplicialComplex.zmodTwoChainMap hLM 2 c, Subtype.ext <|
      LinearMap.congr_fun
        (PreAbstractSimplicialComplex.zmodTwoBoundary_comp_zmodTwoChainMap hLM 1) c⟩)

private noncomputable abbrev scConcrete1 (L : PreAbstractSimplicialComplex (Fin 4)) :
    ShortComplex (ModuleCat.{0} (ZMod 2)) :=
  ShortComplex.moduleCatMk (L.zmodTwoBoundary 1) (L.zmodTwoBoundary 0)
    (L.zmodTwoBoundary_comp_zmodTwoBoundary 0)

private lemma down_prev_one : (ComplexShape.down ℕ).prev 1 = 2 :=
  (ComplexShape.down ℕ).prev_eq' (ComplexShape.down_mk 2 1 rfl)

private lemma down_next_one : (ComplexShape.down ℕ).next 1 = 0 :=
  (ComplexShape.down ℕ).next_eq' (ComplexShape.down_mk 1 0 rfl)

private noncomputable def isoScConcrete1 (L : PreAbstractSimplicialComplex (Fin 4)) :
    L.zmodTwoChainComplex.sc 1 ≅ scConcrete1 L :=
  (L.zmodTwoChainComplex.isoSc' 2 1 0 down_prev_one down_next_one) ≪≫
    ShortComplex.isoMk (eqToIso rfl) (eqToIso rfl) (eqToIso rfl)
      (by dsimp [scConcrete1]; rw [L.zmodTwoChainComplex_d 1]; exact ModuleCat.hom_ext rfl)
      (by dsimp [scConcrete1]; rw [L.zmodTwoChainComplex_d 0]; exact ModuleCat.hom_ext rfl)

private noncomputable def isoHomology1 (L : PreAbstractSimplicialComplex (Fin 4)) :
    ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor (Fin 4) 1).obj L) ≃ₗ[ZMod 2]
      HomQuot1 L :=
  (ShortComplex.homologyMapIso (isoScConcrete1 L) ≪≫
    (scConcrete1 L).moduleCatHomologyIso).toLinearEquiv

private lemma isoHomology1_homMap {L M : PreAbstractSimplicialComplex (Fin 4)} (hLM : L ≤ M)
    (v : (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor (Fin 4) 1).obj L) :
    isoHomology1 M (((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor (Fin 4) 1).map
        (homOfLE hLM)).hom v) = homMapExplicit1 hLM (isoHomology1 L v) := by
  let ψ := PreAbstractSimplicialComplex.zmodTwoChainComplexMap hLM
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} (ZMod 2))
    (ComplexShape.down ℕ) 1).map ψ
  let φc : scConcrete1 L ⟶ scConcrete1 M :=
    { τ₁ := ModuleCat.ofHom (PreAbstractSimplicialComplex.zmodTwoChainMap hLM 2)
      τ₂ := ModuleCat.ofHom (PreAbstractSimplicialComplex.zmodTwoChainMap hLM 1)
      τ₃ := ModuleCat.ofHom (PreAbstractSimplicialComplex.zmodTwoChainMap hLM 0)
      comm₁₂ := ModuleCat.hom_ext
        (PreAbstractSimplicialComplex.zmodTwoBoundary_comp_zmodTwoChainMap hLM 1)
      comm₂₃ := ModuleCat.hom_ext
        (PreAbstractSimplicialComplex.zmodTwoBoundary_comp_zmodTwoChainMap hLM 0) }
  let αIso := HomologicalComplex.natIsoSc' (ModuleCat.{0} (ZMod 2)) (ComplexShape.down ℕ)
    2 1 0 down_prev_one down_next_one
  let isoId (C : PreAbstractSimplicialComplex (Fin 4)) :
      C.zmodTwoChainComplex.sc' 2 1 0 ≅ scConcrete1 C :=
    ShortComplex.isoMk (eqToIso rfl) (eqToIso rfl) (eqToIso rfl)
      (by dsimp [scConcrete1]; rw [C.zmodTwoChainComplex_d 1]; exact ModuleCat.hom_ext rfl)
      (by dsimp [scConcrete1]; rw [C.zmodTwoChainComplex_d 0]; exact ModuleCat.hom_ext rfl)
  have hsq : φ ≫ (isoScConcrete1 M).hom = (isoScConcrete1 L).hom ≫ φc := by
    have h2 : (HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} (ZMod 2))
          (ComplexShape.down ℕ) 2 1 0).map ψ ≫ (isoId M).hom = (isoId L).hom ≫ φc :=
      ShortComplex.hom_ext _ _
        (by rw [ShortComplex.comp_τ₁, ShortComplex.comp_τ₁]; rfl)
        (by rw [ShortComplex.comp_τ₂, ShortComplex.comp_τ₂]; rfl)
        (by rw [ShortComplex.comp_τ₃, ShortComplex.comp_τ₃]; rfl)
    change (φ ≫ αIso.hom.app M.zmodTwoChainComplex) ≫ (isoId M).hom =
      (αIso.hom.app L.zmodTwoChainComplex ≫ (isoId L).hom) ≫ φc
    rw [αIso.hom.naturality ψ, Category.assoc, h2, ← Category.assoc]
  let γ : ShortComplex.LeftHomologyMapData φc (scConcrete1 L).moduleCatLeftHomologyData
      (scConcrete1 M).moduleCatLeftHomologyData :=
    { φK := ModuleCat.ofHom (cyclesMap1 hLM), φH := ModuleCat.ofHom (homMapExplicit1 hLM)
      commi := ModuleCat.hom_ext rfl
      commf' := ModuleCat.hom_ext (LinearMap.ext fun c ↦ Subtype.ext
        (LinearMap.congr_fun
          (PreAbstractSimplicialComplex.zmodTwoBoundary_comp_zmodTwoChainMap hLM 1) c).symm)
      commπ := ModuleCat.hom_ext rfl }
  have htot : (ShortComplex.homologyMap φ ≫ ShortComplex.homologyMap (isoScConcrete1 M).hom) ≫
      (scConcrete1 M).moduleCatHomologyIso.hom = ShortComplex.homologyMap (isoScConcrete1 L).hom ≫
        (scConcrete1 L).moduleCatHomologyIso.hom ≫ ModuleCat.ofHom (homMapExplicit1 hLM) := by
    rw [← ShortComplex.homologyMap_comp, hsq, ShortComplex.homologyMap_comp, Category.assoc]
    exact congrArg (ShortComplex.homologyMap (isoScConcrete1 L).hom ≫ ·) γ.homologyMap_comm
  exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp htot) v

private lemma inclusionBetti_one_eq_range {L M : PreAbstractSimplicialComplex (Fin 4)}
    (hLM : L ≤ M) :
    inclusionBetti hLM 1 = Module.finrank (ZMod 2) (LinearMap.range (homMapExplicit1 hLM)) := by
  let homL := ((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor (Fin 4) 1).map
    (homOfLE hLM)).hom
  have hrange : LinearMap.range (homMapExplicit1 hLM) =
      (LinearMap.range homL).map (isoHomology1 M).toLinearMap := by
    ext y; simp only [LinearMap.mem_range, Submodule.mem_map]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨homL ((isoHomology1 L).symm x), ⟨_, rfl⟩, ?_⟩,
        fun ⟨_, ⟨v, rfl⟩, hy⟩ ↦ ⟨isoHomology1 L v, (isoHomology1_homMap hLM v).symm.trans hy⟩⟩
    change isoHomology1 M (homL ((isoHomology1 L).symm x)) = y
    rw [isoHomology1_homMap, LinearEquiv.apply_symm_apply, hx]
  change Module.finrank (ZMod 2) (LinearMap.range homL) =
    Module.finrank (ZMod 2) (LinearMap.range (homMapExplicit1 hLM))
  rw [hrange]
  exact ((Submodule.equivMapOfInjective (isoHomology1 M).toLinearMap
    (isoHomology1 M).injective (LinearMap.range homL))).finrank_eq

private noncomputable def edgeCoeff (L : PreAbstractSimplicialComplex (Fin 4))
    (e : Finset (Fin 4)) : L.ZModTwoChain 1 →ₗ[ZMod 2] ZMod 2 := by
  classical exact if h : e ∈ L ∧ e.card = 2 then Finsupp.lapply ⟨e, h⟩ else 0

private lemma edgeCoeff_apply_of_mem {L : PreAbstractSimplicialComplex (Fin 4)}
    {e : Finset (Fin 4)} (h : e ∈ L ∧ e.card = 2) (c : L.ZModTwoChain 1) :
    edgeCoeff L e c = c ⟨e, h⟩ := by
  classical rw [edgeCoeff, dite_eq_left h, Finsupp.lapply_apply]

private lemma edgeCoeff_apply_of_not_mem {L : PreAbstractSimplicialComplex (Fin 4)}
    {e : Finset (Fin 4)} (h : ¬ (e ∈ L ∧ e.card = 2)) (c : L.ZModTwoChain 1) :
    edgeCoeff L e c = 0 := by
  classical rw [edgeCoeff, dite_eq_right h, LinearMap.zero_apply]

private lemma edgeCoeff_chainMap {L M : PreAbstractSimplicialComplex (Fin 4)} (hLM : L ≤ M)
    (e : Finset (Fin 4)) (c : L.ZModTwoChain 1) :
    edgeCoeff M e (PreAbstractSimplicialComplex.zmodTwoChainMap hLM 1 c) = edgeCoeff L e c := by
  by_cases hL : e ∈ L ∧ e.card = 2
  · have hM : e ∈ M ∧ e.card = 2 := ⟨hLM hL.1, hL.2⟩
    rw [edgeCoeff_apply_of_mem hM, edgeCoeff_apply_of_mem hL,
      PreAbstractSimplicialComplex.zmodTwoChainMap_def, Finsupp.lmapDomain_apply,
      show (⟨e, hM⟩ : M.Simplex 1) = PreAbstractSimplicialComplex.Simplex.mapOfLE hLM ⟨e, hL⟩ from
        rfl, Finsupp.mapDomain_apply_of_injective
          (PreAbstractSimplicialComplex.Simplex.mapOfLE_injective hLM)]
  · rw [edgeCoeff_apply_of_not_mem hL]
    by_cases hM : e ∈ M ∧ e.card = 2
    · rw [edgeCoeff_apply_of_mem hM, PreAbstractSimplicialComplex.zmodTwoChainMap_def,
        Finsupp.lmapDomain_apply]
      exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨σ, hσ⟩ ↦ hL <|
        by have he : σ.1 = e := congrArg Subtype.val hσ; exact ⟨he ▸ σ.2.1, he ▸ σ.2.2⟩
    · exact edgeCoeff_apply_of_not_mem hM _

private lemma edgeCoeff_single_eq {L : PreAbstractSimplicialComplex (Fin 4)}
    (e : Finset (Fin 4)) (σ : L.Simplex 1) :
    edgeCoeff L e (Finsupp.single σ 1) = if σ.1 = e then 1 else 0 := by
  by_cases hL : e ∈ L ∧ e.card = 2
  · rw [edgeCoeff_apply_of_mem hL]
    by_cases hse : σ.1 = e
    · have : σ = ⟨e, hL⟩ := Subtype.ext hse; subst this; simp
    · rw [Finsupp.single_eq_of_ne (fun h ↦ hse (congrArg Subtype.val h.symm)), ite_eq_right hse]
  · rw [edgeCoeff_apply_of_not_mem hL, ite_eq_right (fun (hse : σ.1 = e) ↦ hL (hse ▸ σ.2))]

private lemma simplex1_cases {L : PreAbstractSimplicialComplex (Fin 4)}
    (hL : L ≤ monodromyComplex) (σ : L.Simplex 1) :
    σ.1 = {0, 1} ∨ σ.1 = {0, 2} ∨ σ.1 = {1, 2} ∨ σ.1 = {2, 3} ∨ σ.1 = {0, 3} :=
  (by decide : ∀ s : Finset (Fin 4), (s.Nonempty ∧ (s ⊆ {0,1,2} ∨ s ⊆ {0,2,3})) →
    s.card = 2 → s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2} ∨ s = {2, 3} ∨ s = {0, 3})
    σ.1 (mem_monodromyComplex_iff.mp (hL σ.2.1)) σ.2.2

private lemma simplex2_cases {L : PreAbstractSimplicialComplex (Fin 4)}
    (hL : L ≤ monodromyComplex) (σ : L.Simplex 2) :
    σ.1 = {0, 1, 2} ∨ σ.1 = {0, 2, 3} :=
  (by decide : ∀ s : Finset (Fin 4), (s.Nonempty ∧ (s ⊆ {0,1,2} ∨ s ⊆ {0,2,3})) →
    s.card = 3 → s = {0, 1, 2} ∨ s = {0, 2, 3})
    σ.1 (mem_monodromyComplex_iff.mp (hL σ.2.1)) σ.2.2

private lemma ite_lm_apply {L : PreAbstractSimplicialComplex (Fin 4)} {p : Prop} [Decidable p]
    (f : L.ZModTwoChain 1 →ₗ[ZMod 2] ZMod 2) (c : L.ZModTwoChain 1) :
    (if p then f else 0) c = if p then f c else 0 := by by_cases hp : p <;> simp [hp]

private lemma finset_eq_ite_decide (s e : Finset (Fin 4)) :
    (if s = e then (1 : ZMod 2) else 0) = if decide (s = e) then 1 else 0 := by simp

private lemma boundary0_eval {L : PreAbstractSimplicialComplex (Fin 4)}
    (hL : L ≤ monodromyComplex) (c : L.ZModTwoChain 1) (v : Fin 4) (hv : {v} ∈ L) :
    (L.zmodTwoBoundary 0 c) ⟨{v}, hv, Finset.card_singleton v⟩ =
      (if v = 0 ∨ v = 1 then edgeCoeff L {0, 1} c else 0) +
      (if v = 0 ∨ v = 2 then edgeCoeff L {0, 2} c else 0) +
      (if v = 1 ∨ v = 2 then edgeCoeff L {1, 2} c else 0) +
      (if v = 2 ∨ v = 3 then edgeCoeff L {2, 3} c else 0) +
      (if v = 0 ∨ v = 3 then edgeCoeff L {0, 3} c else 0) := by
  let τ : L.Simplex 0 := ⟨{v}, hv, Finset.card_singleton v⟩
  suffices h : (Finsupp.lapply τ).comp (L.zmodTwoBoundary 0) =
      (if v = 0 ∨ v = 1 then edgeCoeff L {0, 1} else 0) +
      (if v = 0 ∨ v = 2 then edgeCoeff L {0, 2} else 0) +
      (if v = 1 ∨ v = 2 then edgeCoeff L {1, 2} else 0) +
      (if v = 2 ∨ v = 3 then edgeCoeff L {2, 3} else 0) +
      (if v = 0 ∨ v = 3 then edgeCoeff L {0, 3} else 0) by
    simpa only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lapply_apply,
      LinearMap.add_apply, ite_lm_apply] using LinearMap.congr_fun h c
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, Finsupp.lapply_apply,
    LinearMap.add_apply, ite_lm_apply, edgeCoeff_single_eq, finset_eq_ite_decide]
  rw [PreAbstractSimplicialComplex.zmodTwoBoundary_single, one_smul]
  have hL_eval : L.zmodTwoBoundaryCell σ τ =
      if decide (({v} : Finset (Fin 4)) ⊆ σ.1) then (1 : ZMod 2) else 0 := by
    by_cases hsub : ({v} : Finset (Fin 4)) ⊆ σ.1
    · rw [PreAbstractSimplicialComplex.zmodTwoBoundaryCell_apply_of_subset hsub]; simp [hsub]
    · rw [PreAbstractSimplicialComplex.zmodTwoBoundaryCell_apply_of_not_subset hsub]; simp [hsub]
  rw [hL_eval]
  have hm : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rcases simplex1_cases hL σ with hσ | hσ | hσ | hσ | hσ <;> rw [hσ] <;>
    rcases hm v with rfl | rfl | rfl | rfl <;> decide

private noncomputable def cycleCoordMap (L : PreAbstractSimplicialComplex (Fin 4)) :
    Cycles1 L →ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
  ((edgeCoeff L {0, 1}).prod (edgeCoeff L {0, 2})).comp (Cycles1 L).subtype

private lemma cycleCoordMap_apply (L : PreAbstractSimplicialComplex (Fin 4)) (z : Cycles1 L) :
    cycleCoordMap L z = (edgeCoeff L {0, 1} z.1, edgeCoeff L {0, 2} z.1) := rfl

private lemma zmod2_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : b = a := by revert a b h; decide
private lemma zmod2_add3_eq_zero {a b c : ZMod 2} (h : a + b + c = 0) : c = a + b := by
  revert a b c h; decide

private lemma cycle_edge_relations {L : PreAbstractSimplicialComplex (Fin 4)}
    (hL : L ≤ monodromyComplex) (z : Cycles1 L) :
    edgeCoeff L {1, 2} z.1 = edgeCoeff L {0, 1} z.1 ∧
      edgeCoeff L {0, 3} z.1 = edgeCoeff L {0, 1} z.1 + edgeCoeff L {0, 2} z.1 ∧
      edgeCoeff L {2, 3} z.1 = edgeCoeff L {0, 1} z.1 + edgeCoeff L {0, 2} z.1 := by
  have hm : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  have hzero : ∀ v : Fin 4,
      (if v = 0 ∨ v = 1 then edgeCoeff L {0, 1} z.1 else 0) +
      (if v = 0 ∨ v = 2 then edgeCoeff L {0, 2} z.1 else 0) +
      (if v = 1 ∨ v = 2 then edgeCoeff L {1, 2} z.1 else 0) +
      (if v = 2 ∨ v = 3 then edgeCoeff L {2, 3} z.1 else 0) +
      (if v = 0 ∨ v = 3 then edgeCoeff L {0, 3} z.1 else 0) = 0 := by
    intro v
    by_cases hv : {v} ∈ L
    · rw [← boundary0_eval hL z.1 v hv, LinearMap.mem_ker.mp z.2]; rfl
    · have hz0 (e : Finset (Fin 4)) (hve : v ∈ e) : edgeCoeff L e z.1 = 0 :=
        edgeCoeff_apply_of_not_mem (fun ⟨heL, _⟩ ↦ hv (L.singleton_mem_of_mem heL hve)) z.1
      rcases hm v with rfl | rfl | rfl | rfl <;>
        simp only [Fin.isValue, Fin.reduceEq, true_or, or_true, or_self, ↓reduceIte]
      · rw [hz0 _ (by decide), hz0 _ (by decide), hz0 _ (by decide)]; ring
      · rw [hz0 _ (by decide), hz0 _ (by decide)]; ring
      · rw [hz0 _ (by decide), hz0 _ (by decide), hz0 _ (by decide)]; ring
      · rw [hz0 _ (by decide), hz0 _ (by decide)]; ring
  have eq0 := hzero 0; have eq1 := hzero 1; have eq3 := hzero 3
  simp only [Fin.isValue, true_or, ↓reduceIte, Fin.reduceEq, or_self, add_zero, or_true,
    zero_add] at eq0 eq1 eq3
  have h12 := zmod2_add_eq_zero eq1; have h03 := zmod2_add3_eq_zero eq0
  exact ⟨h12, h03, by rw [← h03]; exact (zmod2_add_eq_zero eq3).symm⟩

private lemma cycleCoordMap_injective {L : PreAbstractSimplicialComplex (Fin 4)}
    (hL : L ≤ monodromyComplex) : Function.Injective (cycleCoordMap L) := by
  rw [injective_iff_map_eq_zero]; intro z hz
  simp only [cycleCoordMap_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hz
  obtain ⟨h01, h02⟩ := hz; obtain ⟨h12, h03, h23⟩ := cycle_edge_relations hL z
  ext σ; change z.1 σ = 0; rw [← edgeCoeff_apply_of_mem σ.2]
  rcases simplex1_cases hL σ with h | h | h | h | h <;> rw [h]
  exacts [h01, h02, by rw [h12, h01], by rw [h23, h01, h02, add_zero],
    by rw [h03, h01, h02, add_zero]]

private noncomputable def ZSub (L : PreAbstractSimplicialComplex (Fin 4)) :
    Submodule (ZMod 2) (ZMod 2 × ZMod 2) := LinearMap.range (cycleCoordMap L)

private noncomputable def BSub (M : PreAbstractSimplicialComplex (Fin 4)) :
    Submodule (ZMod 2) (ZMod 2 × ZMod 2) :=
  (LinearMap.range (toCycles1 M)).map (cycleCoordMap M)

private lemma inclusionBetti_one_eq_finrank_map {L M : PreAbstractSimplicialComplex (Fin 4)}
    (hM : M ≤ monodromyComplex) (hLM : L ≤ M) :
    inclusionBetti hLM 1 = Module.finrank (ZMod 2) ((ZSub L).map (BSub M).mkQ) := by
  rw [inclusionBetti_one_eq_range]
  let ιM : HomQuot1 M →ₗ[ZMod 2] (ZMod 2 × ZMod 2) ⧸ BSub M :=
    Submodule.mapQ _ _ (cycleCoordMap M) (Submodule.le_comap_map _ _)
  have hιM_inj : Function.Injective ιM := by
    rw [injective_iff_map_eq_zero]; intro q hq
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rcases Submodule.mem_map.mp ((Submodule.Quotient.mk_eq_zero _).mp hq) with ⟨b, hb, hbeq⟩
    rw [← (cycleCoordMap_injective hM) hbeq]; exact (Submodule.Quotient.mk_eq_zero _).mpr hb
  have hmap : ∀ z : Cycles1 L, cycleCoordMap M (cyclesMap1 hLM z) = cycleCoordMap L z := fun z ↦ by
    simp only [cycleCoordMap_apply, cyclesMap1, LinearMap.codRestrict_apply, LinearMap.coe_comp,
      Function.comp_apply, Submodule.coe_subtype, edgeCoeff_chainMap]
  have hcomp_eq : LinearMap.range (ιM.comp (homMapExplicit1 hLM)) =
      (ZSub L).map (BSub M).mkQ := by
    ext q; simp only [LinearMap.mem_range, Submodule.mem_map, ZSub]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩; obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      refine ⟨cycleCoordMap L z, ⟨z, rfl⟩, ?_⟩
      change _ = (BSub M).mkQ (cycleCoordMap M (cyclesMap1 hLM z)); rw [hmap z]
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩; refine ⟨Submodule.Quotient.mk z, ?_⟩
      change (BSub M).mkQ (cycleCoordMap M (cyclesMap1 hLM z)) = _; rw [hmap z]
  rw [← hcomp_eq, LinearMap.range_comp]
  exact ((Submodule.equivMapOfInjective ιM hιM_inj
    (LinearMap.range (homMapExplicit1 hLM)))).finrank_eq

private lemma ZSub_prefix_le_seven {swapAB swapCD : Bool} {m : ℕ} (hm : m ≤ 7) :
    ZSub (prefixComplex (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) m) = ⊥ := by
  let L := prefixComplex (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) m
  rw [eq_bot_iff]; rintro _ ⟨z, rfl⟩
  have hnot : ∀ σ : TauCeti.SetLike.Face monodromyComplex,
      (monodromyIdx swapAB swapCD σ : ℕ) = 7 ∨ (monodromyIdx swapAB swapCD σ : ℕ) = 8 →
        ¬ (σ.1 ∈ L ∧ σ.1.card = 2) := by
    rintro σ _ ⟨hmem, _⟩; obtain ⟨hK, hlt⟩ := mem_prefixComplex_iff.mp hmem
    change (monodromyIdx swapAB swapCD ⟨σ.1, hK⟩ : ℕ) < m at hlt
    have : (⟨σ.1, hK⟩ : TauCeti.SetLike.Face monodromyComplex) = σ := Subtype.ext rfl
    rw [this] at hlt; omega
  obtain ⟨hA, hB, _⟩ := monodromyIdx_eval swapAB swapCD
  rw [Submodule.mem_bot, cycleCoordMap_apply, ← monoA_val,
    edgeCoeff_apply_of_not_mem (hnot monoA (by rw [hA]; cases swapAB <;> decide)), ← monoB_val,
    edgeCoeff_apply_of_not_mem (hnot monoB (by rw [hB]; cases swapAB <;> decide))]; rfl

private lemma mem_prefix_monodromyIdx_lt7 {swapAB swapCD : Bool} {m : ℕ} (hm : 7 ≤ m)
    {σ : Finset (Fin 4)} (hσ : σ ∈ monodromyComplex)
    (hidx0 : (monodromyIdx0 ⟨σ, hσ⟩ : ℕ) < 7) :
    σ ∈ prefixComplex (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) m :=
  mem_prefixComplex_iff.mpr ⟨hσ, by rw [monodromyIdx_eq_of_lt7 swapAB swapCD hidx0]; omega⟩

private lemma mem_cycles1_of_edges {L : PreAbstractSimplicialComplex (Fin 4)}
    (hL : L ≤ monodromyComplex) (c : L.ZModTwoChain 1)
    (h01 : edgeCoeff L {0, 1} c + edgeCoeff L {0, 2} c + edgeCoeff L {0, 3} c = 0)
    (h12 : edgeCoeff L {0, 1} c + edgeCoeff L {1, 2} c = 0)
    (h23 : edgeCoeff L {0, 2} c + edgeCoeff L {1, 2} c + edgeCoeff L {2, 3} c = 0)
    (h03 : edgeCoeff L {2, 3} c + edgeCoeff L {0, 3} c = 0) : c ∈ Cycles1 L := by
  rw [LinearMap.mem_ker]; ext τ
  have hm : ∀ s : Finset (Fin 4), s.card = 1 → s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {3} := by decide
  have hτ : ∀ (v : Fin 4) (hv : {v} ∈ L), τ.1 = {v} →
      (L.zmodTwoBoundary 0 c) τ = (L.zmodTwoBoundary 0 c) ⟨{v}, hv, Finset.card_singleton v⟩ :=
    fun v hv h ↦ by congr 1; exact Subtype.ext h
  rcases hm τ.1 τ.2.2 with h | h | h | h <;>
    [rw [hτ 0 (h ▸ τ.2.1) h, boundary0_eval hL c 0 (h ▸ τ.2.1)];
     rw [hτ 1 (h ▸ τ.2.1) h, boundary0_eval hL c 1 (h ▸ τ.2.1)];
     rw [hτ 2 (h ▸ τ.2.1) h, boundary0_eval hL c 2 (h ▸ τ.2.1)];
     rw [hτ 3 (h ▸ τ.2.1) h, boundary0_eval hL c 3 (h ▸ τ.2.1)]] <;>
    simp only [Fin.isValue, true_or, ↓reduceIte, Fin.reduceEq, or_self, add_zero, or_true,
      zero_add] <;> assumption

private lemma edgeCoeff_single_decide {L : PreAbstractSimplicialComplex (Fin 4)}
    {s : Finset (Fin 4)} (hs : s ∈ L ∧ s.card = 2) (e : Finset (Fin 4)) :
    edgeCoeff L e (Finsupp.single (⟨s, hs⟩ : L.Simplex 1) 1) =
      if decide (s = e) then 1 else 0 := by rw [edgeCoeff_single_eq]; simp

private lemma cycleA_mem_ZSub {L : PreAbstractSimplicialComplex (Fin 4)}
    (hL : L ≤ monodromyComplex)
    (ha : ({0, 1} : Finset (Fin 4)) ∈ L) (h12 : ({1, 2} : Finset (Fin 4)) ∈ L)
    (h23 : ({2, 3} : Finset (Fin 4)) ∈ L) (h03 : ({0, 3} : Finset (Fin 4)) ∈ L) :
    ((1 : ZMod 2), (0 : ZMod 2)) ∈ ZSub L := by
  let c : L.ZModTwoChain 1 :=
    Finsupp.single ⟨{0, 1}, ha, by decide⟩ 1 + Finsupp.single ⟨{1, 2}, h12, by decide⟩ 1 +
    Finsupp.single ⟨{2, 3}, h23, by decide⟩ 1 + Finsupp.single ⟨{0, 3}, h03, by decide⟩ 1
  have hc : c ∈ Cycles1 L := by
    refine mem_cycles1_of_edges hL c ?_ ?_ ?_ ?_ <;>
      (simp only [c, map_add, edgeCoeff_single_decide]; decide)
  exact ⟨⟨c, hc⟩, by
    rw [cycleCoordMap_apply, Prod.ext_iff]
    simp only [c, map_add, edgeCoeff_single_decide]; decide⟩

private lemma cycleB_mem_ZSub {L : PreAbstractSimplicialComplex (Fin 4)}
    (hL : L ≤ monodromyComplex) (hb : ({0, 2} : Finset (Fin 4)) ∈ L)
    (h23 : ({2, 3} : Finset (Fin 4)) ∈ L) (h03 : ({0, 3} : Finset (Fin 4)) ∈ L) :
    ((0 : ZMod 2), (1 : ZMod 2)) ∈ ZSub L := by
  let c : L.ZModTwoChain 1 := Finsupp.single ⟨{0, 2}, hb, by decide⟩ 1 +
    Finsupp.single ⟨{2, 3}, h23, by decide⟩ 1 + Finsupp.single ⟨{0, 3}, h03, by decide⟩ 1
  have hc : c ∈ Cycles1 L := by
    refine mem_cycles1_of_edges hL c ?_ ?_ ?_ ?_ <;>
      (simp only [c, map_add, edgeCoeff_single_decide]; decide)
  exact ⟨⟨c, hc⟩, by
    rw [cycleCoordMap_apply, Prod.ext_iff]
    simp only [c, map_add, edgeCoeff_single_decide]; decide⟩

private lemma span_one_zero_or_zero_one_eq_top {S : Submodule (ZMod 2) (ZMod 2 × ZMod 2)}
    (h1 : ((1 : ZMod 2), (0 : ZMod 2)) ∈ S) (h2 : ((0 : ZMod 2), (1 : ZMod 2)) ∈ S) : S = ⊤ := by
  rw [eq_top_iff]; rintro ⟨x, y⟩ _
  rw [show (x, y) = x • ((1 : ZMod 2), (0 : ZMod 2)) + y • ((0 : ZMod 2), (1 : ZMod 2)) from
    by ext <;> simp]
  exact S.add_mem (S.smul_mem x h1) (S.smul_mem y h2)

private lemma mem_prefix_monodromyIdx_ab (swapAB swapCD : Bool) {m : ℕ} :
    ((monoA.1 ∈ prefixComplex (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) m ↔
        (if swapAB then 8 else 7) < m) ∧
      (monoB.1 ∈ prefixComplex (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) m ↔
        (if swapAB then 7 else 8) < m)) := by
  obtain ⟨hA, hB, _⟩ := monodromyIdx_eval swapAB swapCD
  simp only [mem_prefixComplex_iff, monoA.2, monoB.2, exists_true_left]
  change ((monodromyIdx swapAB swapCD monoA : ℕ) < m ↔ _) ∧
    ((monodromyIdx swapAB swapCD monoB : ℕ) < m ↔ _)
  rw [hA, hB]; cases swapAB <;> simp

private lemma mem_prefix_monodromyIdx_cd (swapAB swapCD : Bool) {m : ℕ} :
    ((monoC.1 ∈ prefixComplex (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) m ↔
        (if swapCD then 10 else 9) < m) ∧
      (monoD.1 ∈ prefixComplex (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) m ↔
        (if swapCD then 9 else 10) < m)) := by
  obtain ⟨_, _, hC, hD⟩ := monodromyIdx_eval swapAB swapCD
  simp only [mem_prefixComplex_iff, monoC.2, monoD.2, exists_true_left]
  change ((monodromyIdx swapAB swapCD monoC : ℕ) < m ↔ _) ∧
    ((monodromyIdx swapAB swapCD monoD : ℕ) < m ↔ _)
  rw [hC, hD]; cases swapCD <;> simp

private lemma mem_prefix_baseEdges (swapAB swapCD : Bool) {m : ℕ} (hm : 7 ≤ m) :
    ({1, 2} : Finset (Fin 4)) ∈
        prefixComplex (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) m ∧
    ({2, 3} : Finset (Fin 4)) ∈
        prefixComplex (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) m ∧
    ({0, 3} : Finset (Fin 4)) ∈
        prefixComplex (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) m :=
  ⟨mem_prefix_monodromyIdx_lt7 hm (mem_monodromyComplex_iff.mpr (by decide))
      (by change (monodromyFinsetIdx {1, 2} : ℕ) < 7; decide),
   mem_prefix_monodromyIdx_lt7 hm (mem_monodromyComplex_iff.mpr (by decide))
      (by change (monodromyFinsetIdx {2, 3} : ℕ) < 7; decide),
   mem_prefix_monodromyIdx_lt7 hm (mem_monodromyComplex_iff.mpr (by decide))
      (by change (monodromyFinsetIdx {0, 3} : ℕ) < 7; decide)⟩

private lemma ZSub_prefix_eight (swapAB swapCD : Bool) :
    ZSub (prefixComplex (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) 8) =
      if swapAB then Submodule.span (ZMod 2) {((0 : ZMod 2), (1 : ZMod 2))}
      else Submodule.span (ZMod 2) {((1 : ZMod 2), (0 : ZMod 2))} := by
  let L := prefixComplex (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) 8
  have hL : L ≤ monodromyComplex := prefixComplex_le_self _ 8
  obtain ⟨h12, h23, h03⟩ := mem_prefix_baseEdges swapAB swapCD (m := 8) (by omega)
  obtain ⟨hA_iff, hB_iff⟩ := mem_prefix_monodromyIdx_ab swapAB swapCD (m := 8)
  cases swapAB
  · rw [ite_eq_right Bool.false_ne_true]; rw [ite_eq_right Bool.false_ne_true] at hA_iff hB_iff
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (cycleA_mem_ZSub hL (hA_iff.mpr (by omega)) h12 h23 h03)))
    rintro _ ⟨z, rfl⟩
    rw [cycleCoordMap_apply, show edgeCoeff L {0, 2} z.1 = 0 from
      edgeCoeff_apply_of_not_mem (fun ⟨hb, _⟩ ↦ by have := hB_iff.mp hb; omega) z.1]
    exact Submodule.mem_span_singleton.mpr ⟨edgeCoeff L {0, 1} z.1, by dsimp [L]; ext <;> simp⟩
  · rw [ite_eq_left rfl]; rw [ite_eq_left rfl] at hA_iff hB_iff
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (cycleB_mem_ZSub hL (hB_iff.mpr (by omega)) h23 h03)))
    rintro _ ⟨z, rfl⟩
    rw [cycleCoordMap_apply, show edgeCoeff L {0, 1} z.1 = 0 from
      edgeCoeff_apply_of_not_mem (fun ⟨ha, _⟩ ↦ by have := hA_iff.mp ha; omega) z.1]
    exact Submodule.mem_span_singleton.mpr ⟨edgeCoeff L {0, 2} z.1, by dsimp [L]; ext <;> simp⟩

private lemma ZSub_prefix_ge_nine (swapAB swapCD : Bool) {m : ℕ} (hm : 9 ≤ m) :
    ZSub (prefixComplex (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) m) = ⊤ := by
  obtain ⟨h12, h23, h03⟩ := mem_prefix_baseEdges swapAB swapCD (by omega : 7 ≤ m)
  obtain ⟨hA_iff, hB_iff⟩ := mem_prefix_monodromyIdx_ab swapAB swapCD (m := m)
  exact span_one_zero_or_zero_one_eq_top
    (cycleA_mem_ZSub (prefixComplex_le_self _ m) (hA_iff.mpr (by cases swapAB <;> simp <;> omega))
      h12 h23 h03)
    (cycleB_mem_ZSub (prefixComplex_le_self _ m) (hB_iff.mpr (by cases swapAB <;> simp <;> omega))
      h23 h03)

private lemma boundary1_coord {M : PreAbstractSimplicialComplex (Fin 4)}
    (h01 : ({0, 1} : Finset (Fin 4)) ∈ M) (h02 : ({0, 2} : Finset (Fin 4)) ∈ M)
    (σ : M.Simplex 2) :
    (σ.1 = {0, 1, 2} →
      cycleCoordMap M (toCycles1 M (Finsupp.single σ 1)) = ((1 : ZMod 2), (1 : ZMod 2))) ∧
    (σ.1 = {0, 2, 3} →
      cycleCoordMap M (toCycles1 M (Finsupp.single σ 1)) = ((0 : ZMod 2), (1 : ZMod 2))) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    rw [cycleCoordMap_apply, edgeCoeff_apply_of_mem ⟨h01, by decide⟩,
      edgeCoeff_apply_of_mem ⟨h02, by decide⟩] <;>
    change (M.zmodTwoBoundary 1 (Finsupp.single σ 1) _,
      M.zmodTwoBoundary 1 (Finsupp.single σ 1) _) = _ <;>
    rw [PreAbstractSimplicialComplex.zmodTwoBoundary_single, one_smul]
  · rw [PreAbstractSimplicialComplex.zmodTwoBoundaryCell_apply_of_subset
        (by change ({0, 1} : Finset (Fin 4)) ⊆ σ.1; rw [h]; decide),
      PreAbstractSimplicialComplex.zmodTwoBoundaryCell_apply_of_subset
        (by change ({0, 2} : Finset (Fin 4)) ⊆ σ.1; rw [h]; decide)]
  · rw [PreAbstractSimplicialComplex.zmodTwoBoundaryCell_apply_of_not_subset
        (by change ¬ ({0, 1} : Finset (Fin 4)) ⊆ σ.1; rw [h]; decide),
      PreAbstractSimplicialComplex.zmodTwoBoundaryCell_apply_of_subset
        (by change ({0, 2} : Finset (Fin 4)) ⊆ σ.1; rw [h]; decide)]

private lemma BSub_prefix_le_nine {swapAB swapCD : Bool} {m : ℕ} (hm : m ≤ 9) :
    BSub (prefixComplex (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) m) = ⊥ := by
  let M := prefixComplex (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) m
  obtain ⟨hC_iff, hD_iff⟩ := mem_prefix_monodromyIdx_cd swapAB swapCD (m := m)
  have hC : ({0, 1, 2} : Finset (Fin 4)) ∉ M := fun h ↦ by
    have := hC_iff.mp h; cases swapCD <;> simp at this <;> omega
  have hD : ({0, 2, 3} : Finset (Fin 4)) ∉ M := fun h ↦ by
    have := hD_iff.mp h; cases swapCD <;> simp at this <;> omega
  have : IsEmpty (M.Simplex 2) := ⟨fun σ ↦
    (simplex2_cases (prefixComplex_le_self _ m) σ).elim (fun h ↦ hC (h ▸ σ.2.1))
      (fun h ↦ hD (h ▸ σ.2.1))⟩
  rw [eq_bot_iff]; rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
  rw [Subsingleton.elim c 0, map_zero, map_zero, Submodule.mem_bot]

private lemma BSub_prefix_ten (swapAB swapCD : Bool) :
    BSub (prefixComplex (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) 10) =
      if swapCD then Submodule.span (ZMod 2) {((0 : ZMod 2), (1 : ZMod 2))}
      else Submodule.span (ZMod 2) {((1 : ZMod 2), (1 : ZMod 2))} := by
  let M := prefixComplex (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) 10
  have hM : M ≤ monodromyComplex := prefixComplex_le_self _ 10
  obtain ⟨hA_iff, hB_iff⟩ := mem_prefix_monodromyIdx_ab swapAB swapCD (m := 10)
  have h01 : ({0, 1} : Finset (Fin 4)) ∈ M := hA_iff.mpr (by cases swapAB <;> simp)
  have h02 : ({0, 2} : Finset (Fin 4)) ∈ M := hB_iff.mpr (by cases swapAB <;> simp)
  obtain ⟨hC_iff, hD_iff⟩ := mem_prefix_monodromyIdx_cd swapAB swapCD (m := 10)
  have hspan : ∀ (s : M.Simplex 2), (∀ σ : M.Simplex 2, σ = s) →
      BSub M = Submodule.span (ZMod 2) {cycleCoordMap M (toCycles1 M (Finsupp.single s 1))} :=
    fun s hs ↦ le_antisymm
      (by rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
          have hc : c = c s • Finsupp.single s 1 := by ext σ; rw [hs σ]; simp
          rw [hc, map_smul, map_smul]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        ⟨toCycles1 M (Finsupp.single s 1), ⟨_, rfl⟩, rfl⟩))
  cases swapCD
  · rw [ite_eq_right Bool.false_ne_true]; rw [ite_eq_right Bool.false_ne_true] at hC_iff hD_iff
    let sc : M.Simplex 2 := ⟨{0, 1, 2}, hC_iff.mpr (by omega), by decide⟩
    rw [hspan sc fun σ ↦ Subtype.ext ((simplex2_cases hM σ).resolve_right fun hd ↦ by
      rw [← monoD_val] at hd; have := hD_iff.mp (hd ▸ σ.2.1); omega),
      (boundary1_coord h01 h02 sc).1 rfl]
  · rw [ite_eq_left rfl]; rw [ite_eq_left rfl] at hC_iff hD_iff
    let sd : M.Simplex 2 := ⟨{0, 2, 3}, hD_iff.mpr (by omega), by decide⟩
    rw [hspan sd fun σ ↦ Subtype.ext ((simplex2_cases hM σ).resolve_left fun hc' ↦ by
      rw [← monoC_val] at hc'; have := hC_iff.mp (hc' ▸ σ.2.1); omega),
      (boundary1_coord h01 h02 sd).2 rfl]

private lemma BSub_prefix_eleven (swapAB swapCD : Bool) :
    BSub (prefixComplex (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) 11) = ⊤ := by
  let M := prefixComplex (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) 11
  obtain ⟨hA_iff, hB_iff⟩ := mem_prefix_monodromyIdx_ab swapAB swapCD (m := 11)
  obtain ⟨hC_iff, hD_iff⟩ := mem_prefix_monodromyIdx_cd swapAB swapCD (m := 11)
  have h01 : ({0, 1} : Finset (Fin 4)) ∈ M := hA_iff.mpr (by cases swapAB <;> simp)
  have h02 : ({0, 2} : Finset (Fin 4)) ∈ M := hB_iff.mpr (by cases swapAB <;> simp)
  let sc : M.Simplex 2 := ⟨{0, 1, 2}, hC_iff.mpr (by cases swapCD <;> simp), by decide⟩
  let sd : M.Simplex 2 := ⟨{0, 2, 3}, hD_iff.mpr (by cases swapCD <;> simp), by decide⟩
  have h11 : ((1 : ZMod 2), (1 : ZMod 2)) ∈ BSub M :=
    ⟨toCycles1 M (Finsupp.single sc 1), ⟨_, rfl⟩, (boundary1_coord h01 h02 sc).1 rfl⟩
  have h01_m : ((0 : ZMod 2), (1 : ZMod 2)) ∈ BSub M :=
    ⟨toCycles1 M (Finsupp.single sd 1), ⟨_, rfl⟩, (boundary1_coord h01 h02 sd).2 rfl⟩
  exact span_one_zero_or_zero_one_eq_top
    (by rw [show ((1 : ZMod 2), (0 : ZMod 2)) = ((1, 1) + (0, 1)) from by decide]
        exact (BSub M).add_mem h11 h01_m) h01_m

private lemma finrank_map_bot_mkQ (S : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) :
    Module.finrank (ZMod 2) (S.map (⊥ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)).mkQ) =
      Module.finrank (ZMod 2) S :=
  (Submodule.equivMapOfInjective _
    (LinearMap.ker_eq_bot.mp (Submodule.ker_mkQ _)) S).symm.finrank_eq

private lemma finrank_map_span_mkQ (u v : ZMod 2 × ZMod 2) (hu : u ≠ 0) :
    Module.finrank (ZMod 2) ((Submodule.span (ZMod 2) {u}).map
      (Submodule.span (ZMod 2) {v}).mkQ) = if u = v then 0 else 1 := by
  by_cases huv : u = v
  · rw [ite_eq_left huv, huv, show (Submodule.span (ZMod 2) {v}).map
      (Submodule.span (ZMod 2) {v}).mkQ = ⊥ from by
        rw [eq_bot_iff]; rintro _ ⟨x, hx, rfl⟩
        rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hx,
      finrank_bot]
  · rw [ite_eq_right huv]
    have hnot : u ∉ Submodule.span (ZMod 2) {v} := fun hmem ↦ by
      rcases Submodule.mem_span_singleton.mp hmem with ⟨a, ha⟩
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a with rfl | rfl
      · exact hu (by simpa using ha.symm)
      · exact huv (by simpa using ha.symm)
    rw [Submodule.map_span, Set.image_singleton, Submodule.mkQ_apply, finrank_span_singleton
      (fun hq ↦ hnot ((Submodule.Quotient.mk_eq_zero _).mp hq))]

private lemma prefixBetti_monodromyIdx (swapAB swapCD : Bool) :
    (∀ (m n : ℕ), m ≤ 7 →
      prefixBetti (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) 1 m n = 0) ∧
    (∀ m ≤ 11, prefixBetti (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) 1 m 11 = 0) ∧
    (prefixBetti (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) 1 8 9 = 1) ∧
    (prefixBetti (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) 1 9 9 = 2) ∧
    (prefixBetti (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) 1 9 10 = 1) ∧
    (prefixBetti (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) 1 8 10 =
      if swapAB = true ∧ swapCD = true then 0 else 1) := by
  let hidx := isFaceCompatibleOrder_monodromyIdx swapAB swapCD
  have hfin2 : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 := by
    rw [Module.finrank_prod, CommSemiring.finrank_self (ZMod 2)]
  refine ⟨fun m n hm ↦ ?_, fun m hm ↦ ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hmn : m ≤ n
    · rw [prefixBetti_of_le hidx 1 hmn, inclusionBetti_one_eq_finrank_map
        (prefixComplex_le_self hidx n) _, ZSub_prefix_le_seven hm, Submodule.map_bot, finrank_bot]
    · exact prefixBetti_of_not_le hidx 1 hmn
  · rw [prefixBetti_of_le hidx 1 hm, inclusionBetti_one_eq_finrank_map
      (prefixComplex_le_self hidx 11) _, BSub_prefix_eleven]
    have hbot : (ZSub (prefixComplex hidx m)).map
        (⊤ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)).mkQ = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨_, _, rfl⟩
      rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact trivial
    rw [hbot, finrank_bot]
  · rw [prefixBetti_of_le hidx 1 (by omega), inclusionBetti_one_eq_finrank_map
      (prefixComplex_le_self hidx 9) _, ZSub_prefix_eight, BSub_prefix_le_nine (by omega),
      finrank_map_bot_mkQ]; cases swapAB <;> simp [finrank_span_singleton]
  · rw [prefixBetti_of_le hidx 1 le_rfl, inclusionBetti_one_eq_finrank_map
      (prefixComplex_le_self hidx 9) _, ZSub_prefix_ge_nine _ _ le_rfl,
      BSub_prefix_le_nine le_rfl, finrank_map_bot_mkQ, finrank_top, hfin2]
  · rw [prefixBetti_of_le hidx 1 (by omega), inclusionBetti_one_eq_finrank_map
      (prefixComplex_le_self hidx 10) _, ZSub_prefix_ge_nine _ _ le_rfl, BSub_prefix_ten,
      Submodule.map_top, Submodule.range_mkQ, finrank_top]
    have hspan : ∀ v : ZMod 2 × ZMod 2, v ≠ 0 → Module.finrank (ZMod 2)
        ((ZMod 2 × ZMod 2) ⧸ Submodule.span (ZMod 2) {v}) = 1 := fun v hv ↦ by
      have := Submodule.finrank_quotient_add_finrank (Submodule.span (ZMod 2) {v})
      have : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v}) = 1 :=
        finrank_span_singleton hv
      omega
    cases swapCD <;> [rw [ite_eq_right Bool.false_ne_true]; rw [ite_eq_left rfl]] <;>
      exact hspan _ (by decide)
  · rw [prefixBetti_of_le hidx 1 (by omega), inclusionBetti_one_eq_finrank_map
      (prefixComplex_le_self hidx 10) _, ZSub_prefix_eight, BSub_prefix_ten]
    cases swapAB <;> cases swapCD <;>
      (repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])) <;>
      rw [finrank_map_span_mkQ _ _ (by decide)] <;> decide

private lemma bool_pair_iff (swapAB swapCD : Bool) (i j iA iB iC iD : Fin 11)
    (hA : iA = if swapAB then 8 else 7) (hB : iB = if swapAB then 7 else 8)
    (hC : iC = if swapCD then 10 else 9) (hD : iD = if swapCD then 9 else 10) :
    (if swapAB = true ∧ swapCD = true then (i = 7 ∧ j = 9) ∨ (i = 8 ∧ j = 10)
      else (i = 7 ∧ j = 10) ∨ (i = 8 ∧ j = 9)) ↔
    (if swapAB = false ∧ swapCD = false then (i = iA ∧ j = iD) ∨ (i = iB ∧ j = iC)
      else (i = iA ∧ j = iC) ∨ (i = iB ∧ j = iD)) := by
  subst hA hB hC hD; cases swapAB <;> cases swapCD <;> simp <;> tauto

/-- Exact degree-1 `birthDeathTemplate` for each of the four `monodromyIdx swapAB swapCD`. -/
theorem birthDeathTemplate_monodromyIdx (swapAB swapCD : Bool) :
    birthDeathTemplate (isFaceCompatibleOrder_monodromyIdx swapAB swapCD) 1 =
      if swapAB = false ∧ swapCD = false then
        {(monoA, some monoD), (monoB, some monoC)}
      else {(monoA, some monoC), (monoB, some monoD)} := by
  let idx := monodromyIdx swapAB swapCD
  let hidx := isFaceCompatibleOrder_monodromyIdx swapAB swapCD
  obtain ⟨hle7, h11, h89, h99, h910, h810⟩ := prefixBetti_monodromyIdx swapAB swapCD
  obtain ⟨hA, hB, hC, hD⟩ := monodromyIdx_eval swapAB swapCD
  have hno_none : ∀ σ_b : TauCeti.SetLike.Face monodromyComplex,
      (σ_b, none) ∉ birthDeathTemplate hidx 1 := fun σ_b hmem ↦ by
    have hm := (mem_birthDeathTemplate_none_iff hidx 1).mp hmem
    rw [indexUnpairedMult_def, h11 _ (Nat.succ_le_of_lt (idx σ_b).2),
      h11 _ (Nat.le_of_lt (idx σ_b).2)] at hm; omega
  have hcards_fin : ∀ i j : Fin 11, indexPairMult hidx 1 i j = 1 →
      (i = 7 ∨ i = 8) ∧ (j = 9 ∨ j = 10) := by
    intro i j hij
    obtain ⟨hlt, hcb, hcd⟩ := idx_lt_and_cards_of_mem_birthDeathTemplate_some
      ((mem_birthDeathTemplate_some_iff hidx 1).mpr (by
        change indexPairMult hidx 1 (idx (idx.symm i)) (idx (idx.symm j)) = 1
        simpa only [Equiv.apply_symm_apply] using hij))
    change (idx (idx.symm i) : ℕ) < idx (idx.symm j) at hlt
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hlt
    have hi_le : i.1 ≤ 8 := by
      rcases monodromyIdx_card_band swapAB swapCD (idx.symm i) with ⟨_, _⟩ | ⟨_, _, hle⟩ | ⟨_, _⟩
      · omega
      · simpa [idx] using hle
      · omega
    have hi_ge : 7 ≤ i.1 := by
      by_contra hlt7
      rw [indexPairMult_of_lt hidx 1 hlt, hle7 (i.1 + 1) j.1 (by omega), hle7 i.1 j.1 (by omega),
        hle7 (i.1 + 1) (j.1 + 1) (by omega), hle7 i.1 (j.1 + 1) (by omega)] at hij
      exact absurd hij (by decide)
    have hj_ge : 9 ≤ j.1 := by
      rcases monodromyIdx_card_band swapAB swapCD (idx.symm j) with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hge⟩
      · omega
      · omega
      · simpa [idx] using hge
    exact ⟨by simp [Fin.ext_iff]; omega, by simp [Fin.ext_iff]; omega⟩
  have hmult (i j : Fin 11) (hi : i = 7 ∨ i = 8) (hj : j = 9 ∨ j = 10) :
      indexPairMult hidx 1 i j =
        if (if swapAB = true ∧ swapCD = true then (i = 7 ∧ j = 9) ∨ (i = 8 ∧ j = 10)
          else (i = 7 ∧ j = 10) ∨ (i = 8 ∧ j = 9)) then 1 else 0 := by
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      rw [indexPairMult_of_lt hidx 1 (by decide)]
    · change (prefixBetti hidx 1 8 9 - prefixBetti hidx 1 7 9) -
        (prefixBetti hidx 1 8 10 - prefixBetti hidx 1 7 10) = _
      rw [hle7 7 9 le_rfl, hle7 7 10 le_rfl, h89, h810]; cases swapAB <;> cases swapCD <;> decide
    · change (prefixBetti hidx 1 8 10 - prefixBetti hidx 1 7 10) -
        (prefixBetti hidx 1 8 11 - prefixBetti hidx 1 7 11) = _
      rw [hle7 7 10 le_rfl, hle7 7 11 le_rfl, h11 8 (by omega), h810]
      cases swapAB <;> cases swapCD <;> decide
    · change (prefixBetti hidx 1 9 9 - prefixBetti hidx 1 8 9) -
        (prefixBetti hidx 1 9 10 - prefixBetti hidx 1 8 10) = _
      rw [h99, h89, h910, h810]; cases swapAB <;> cases swapCD <;> decide
    · change (prefixBetti hidx 1 9 10 - prefixBetti hidx 1 8 10) -
        (prefixBetti hidx 1 9 11 - prefixBetti hidx 1 8 11) = _
      rw [h910, h810, h11 9 (by omega), h11 8 (by omega)]; cases swapAB <;> cases swapCD <;> decide
  have hpair (i j : Fin 11) : indexPairMult hidx 1 i j = 1 ↔
      if swapAB = true ∧ swapCD = true then (i = 7 ∧ j = 9) ∨ (i = 8 ∧ j = 10)
      else (i = 7 ∧ j = 10) ∨ (i = 8 ∧ j = 9) :=
    ⟨fun hij ↦ by
      obtain ⟨hi, hj⟩ := hcards_fin i j hij; rw [hmult i j hi hj] at hij; by_contra h
      rw [ite_eq_right h] at hij; exact zero_ne_one hij,
     fun hp ↦ by
      have hij : (i = 7 ∨ i = 8) ∧ (j = 9 ∨ j = 10) := by
        cases swapAB <;> cases swapCD <;>
          (repeat (first | rw [ite_eq_left (by decide)] at hp |
            rw [ite_eq_right (by decide)] at hp)) <;> tauto
      rw [hmult i j hij.1 hij.2, ite_eq_left hp]⟩
  ext ⟨b, _ | d⟩
  · simp only [hno_none b, false_iff]; cases swapAB <;> cases swapCD <;> simp
  · rw [mem_birthDeathTemplate_some_iff]
    change indexPairMult hidx 1 (idx b) (idx d) = 1 ↔ _
    rw [hpair (idx b) (idx d), bool_pair_iff swapAB swapCD (idx b) (idx d) (idx monoA)
      (idx monoB) (idx monoC) (idx monoD) hA hB hC hD]
    have hbA : b = monoA ↔ idx b = idx monoA := idx.apply_eq_iff_eq.symm
    have hbB : b = monoB ↔ idx b = idx monoB := idx.apply_eq_iff_eq.symm
    have hdC : d = monoC ↔ idx d = idx monoC := idx.apply_eq_iff_eq.symm
    have hdD : d = monoD ↔ idx d = idx monoD := idx.apply_eq_iff_eq.symm
    cases swapAB <;> cases swapCD <;>
      (repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])) <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Option.some.injEq,
        hbA, hbB, hdC, hdD]

private lemma iff_of_lt_lt {a b c d : Fin 11} {x y : ℝ} (h1 : a < b) (h2 : x < y) :
    (a < b ↔ x < y ∨ (x = y ∧ c < d)) ∧ (b < a ↔ y < x ∨ (y = x ∧ d < c)) :=
  ⟨⟨fun _ ↦ Or.inl h2, fun _ ↦ h1⟩,
   ⟨fun h ↦ (not_lt_of_gt h1 h).elim,
    fun h ↦ (h.elim (not_lt_of_gt h2) fun ⟨heq, _⟩ ↦ ne_of_lt h2 heq.symm).elim⟩⟩

private lemma swap_pair_iff (b : Bool) (i₁ i₂ k₁ k₂ : Fin 11) (hi : i₁ < i₂) (hk : k₁ < k₂)
    {x₁ x₂ : ℝ} (hlt : b = true → x₂ < x₁) (hle : b = false → x₁ ≤ x₂) :
    ((if b then i₂ else i₁) < (if b then i₁ else i₂) ↔ x₁ < x₂ ∨ (x₁ = x₂ ∧ k₁ < k₂)) ∧
    ((if b then i₁ else i₂) < (if b then i₂ else i₁) ↔ x₂ < x₁ ∨ (x₂ = x₁ ∧ k₂ < k₁)) := by
  cases b
  · have hle' := hle rfl
    refine ⟨⟨fun _ ↦ hle'.lt_or_eq.imp id (⟨·, hk⟩), fun _ ↦ hi⟩,
      ⟨fun h ↦ (not_lt_of_gt hi h).elim,
        fun h ↦ (h.elim (not_lt_of_ge hle') fun ⟨_, hk'⟩ ↦ not_lt_of_gt hk hk').elim⟩⟩
  · have hlt' := hlt rfl
    refine ⟨⟨fun h ↦ (not_lt_of_gt hi h).elim,
      fun h ↦ (h.elim (lt_asymm hlt') fun ⟨heq, _⟩ ↦ ne_of_gt hlt' heq).elim⟩,
      ⟨fun _ ↦ Or.inl hlt', fun _ ↦ hi⟩⟩

private lemma f_eq_zero_of_lt7 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ} (hf : IsMonodromyFiltration f)
    (p : ℝ × ℝ) {ρ : TauCeti.SetLike.Face monodromyComplex}
    (h7 : (monodromyIdx0 ρ : ℕ) < 7) : f ρ.1 p = 0 := by
  have hne : ∀ (τ : TauCeti.SetLike.Face monodromyComplex) (k : ℕ),
      (monodromyIdx0 τ : ℕ) = k → 7 ≤ k → ρ.1 ≠ τ.1 := fun τ k hk h7k heq ↦ by
    have : ρ = τ := Subtype.ext heq; rw [this, hk] at h7; omega
  exact hf.eq_zero_of_other ρ.2 (hne monoA 7 (by simp) (by omega))
    (hne monoB 8 (by simp) (by omega)) (hne monoC 9 (by simp) (by omega))
    (hne monoD 10 (by simp) (by omega)) p

/-- For any `IsMonodromyFiltration f` and `p : ℝ × ℝ`, `inducedSimplexIndexing` agrees with
`monodromyIdx swapAB swapCD` whenever `swapAB ↔ 0 < p.2` and `swapCD ↔ 0 < p.1`. -/
theorem induced_monodromyIdx_eq {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (p : ℝ × ℝ) {swapAB swapCD : Bool}
    (hAB : swapAB = true ↔ 0 < p.2) (hCD : swapCD = true ↔ 0 < p.1) :
    inducedSimplexIndexing monodromyIdx0 (fun σ ↦ f σ p) = monodromyIdx swapAB swapCD := by
  symm; rcases p with ⟨x, y⟩; refine inducedSimplexIndexing_unique monodromyIdx0 _ _ fun σ τ ↦ ?_
  obtain ⟨hA, hB, hC, hD⟩ := monodromyIdx_eval swapAB swapCD
  have hAB_p := swap_pair_iff swapAB 7 8 7 8 (by decide) (by decide)
    (fun h ↦ hf.b_lt_a_of_pos (hAB.mp h)) (fun h ↦ by
      rcases lt_or_eq_of_le (not_lt.mp fun hy ↦ Bool.false_ne_true (h.symm.trans (hAB.mpr hy)))
        with hy | rfl
      · exact (hf.a_lt_b_of_neg hy).le
      · exact (hf.a_eq_b_of_snd_zero x).le)
  have hCD_p := swap_pair_iff swapCD 9 10 9 10 (by decide) (by decide)
    (fun h ↦ hf.d_lt_c_of_pos (hCD.mp h)) (fun h ↦ by
      rcases lt_or_eq_of_le (not_lt.mp fun hx ↦ Bool.false_ne_true (h.symm.trans (hCD.mpr hx)))
        with hx | rfl
      · exact (hf.c_lt_d_of_neg hx).le
      · exact (hf.c_eq_d_of_fst_zero y).le)
  have h7lt : ∀ (ρ : TauCeti.SetLike.Face monodromyComplex) (_ : (monodromyIdx0 ρ : ℕ) < 7)
      (X : TauCeti.SetLike.Face monodromyComplex), 7 ≤ (monodromyIdx swapAB swapCD X : ℕ) →
      0 < f X.1 (x, y) → (monodromyIdx swapAB swapCD ρ < monodromyIdx swapAB swapCD X ↔
        f ρ.1 (x, y) < f X.1 (x, y) ∨
          (f ρ.1 (x, y) = f X.1 (x, y) ∧ monodromyIdx0 ρ < monodromyIdx0 X)) ∧
      (monodromyIdx swapAB swapCD X < monodromyIdx swapAB swapCD ρ ↔
        f X.1 (x, y) < f ρ.1 (x, y) ∨
          (f X.1 (x, y) = f ρ.1 (x, y) ∧ monodromyIdx0 X < monodromyIdx0 ρ)) :=
    fun ρ h7 X hX hpX ↦ by
      rw [f_eq_zero_of_lt7 hf (x, y) h7]
      exact iff_of_lt_lt (Fin.lt_def.mpr (by rw [monodromyIdx_eq_of_lt7 swapAB swapCD h7]; omega))
        hpX
  have htier : ∀ (X Y : TauCeti.SetLike.Face monodromyComplex),
      monodromyIdx swapAB swapCD X < monodromyIdx swapAB swapCD Y →
      f X.1 (x, y) < f Y.1 (x, y) →
      (monodromyIdx swapAB swapCD X < monodromyIdx swapAB swapCD Y ↔
        f X.1 (x, y) < f Y.1 (x, y) ∨
          (f X.1 (x, y) = f Y.1 (x, y) ∧ monodromyIdx0 X < monodromyIdx0 Y)) ∧
      (monodromyIdx swapAB swapCD Y < monodromyIdx swapAB swapCD X ↔
        f Y.1 (x, y) < f X.1 (x, y) ∨
          (f Y.1 (x, y) = f X.1 (x, y) ∧ monodromyIdx0 Y < monodromyIdx0 X)) :=
    fun _ _ h1 h2 ↦ iff_of_lt_lt h1 h2
  have hA7 : 7 ≤ (monodromyIdx swapAB swapCD monoA : ℕ) ∧
      (monodromyIdx swapAB swapCD monoA : ℕ) ≤ 8 := by rw [hA]; cases swapAB <;> decide
  have hB7 : 7 ≤ (monodromyIdx swapAB swapCD monoB : ℕ) ∧
      (monodromyIdx swapAB swapCD monoB : ℕ) ≤ 8 := by rw [hB]; cases swapAB <;> decide
  have hC9 : 9 ≤ (monodromyIdx swapAB swapCD monoC : ℕ) := by rw [hC]; cases swapCD <;> decide
  have hD9 : 9 ≤ (monodromyIdx swapAB swapCD monoD : ℕ) := by rw [hD]; cases swapCD <;> decide
  have hpos : 0 < f monoA.1 (x, y) ∧ 0 < f monoB.1 (x, y) ∧
      f monoA.1 (x, y) < f monoC.1 (x, y) ∧ f monoA.1 (x, y) < f monoD.1 (x, y) ∧
      f monoB.1 (x, y) < f monoC.1 (x, y) ∧ f monoB.1 (x, y) < f monoD.1 (x, y) :=
    ⟨hf.a_pos (x, y), hf.b_pos (x, y), hf.a_lt_c (x, y), hf.a_lt_d (x, y),
      hf.b_lt_c (x, y), hf.b_lt_d (x, y)⟩
  rcases face_cases σ with hs7 | rfl | rfl | rfl | rfl <;>
    rcases face_cases τ with ht7 | rfl | rfl | rfl | rfl <;>
    try simp only [lt_self_iff_false, and_false, or_self]
  · rw [monodromyIdx_eq_of_lt7 _ _ hs7, monodromyIdx_eq_of_lt7 _ _ ht7,
      f_eq_zero_of_lt7 hf (x, y) hs7, f_eq_zero_of_lt7 hf (x, y) ht7]; simp
  · exact (h7lt σ hs7 monoA hA7.1 hpos.1).1
  · exact (h7lt σ hs7 monoB hB7.1 hpos.2.1).1
  · exact (h7lt σ hs7 monoC (by omega) (hpos.1.trans hpos.2.2.1)).1
  · exact (h7lt σ hs7 monoD (by omega) (hpos.1.trans hpos.2.2.2.1)).1
  · exact (h7lt τ ht7 monoA hA7.1 hpos.1).2
  · rw [hA, hB]; simp only [monodromyIdx0_monoA, monodromyIdx0_monoB]; exact hAB_p.1
  · exact (htier monoA monoC (Fin.lt_def.mpr (by omega)) hpos.2.2.1).1
  · exact (htier monoA monoD (Fin.lt_def.mpr (by omega)) hpos.2.2.2.1).1
  · exact (h7lt τ ht7 monoB hB7.1 hpos.2.1).2
  · rw [hA, hB]; simp only [monodromyIdx0_monoA, monodromyIdx0_monoB]; exact hAB_p.2
  · exact (htier monoB monoC (Fin.lt_def.mpr (by omega)) hpos.2.2.2.2.1).1
  · exact (htier monoB monoD (Fin.lt_def.mpr (by omega)) hpos.2.2.2.2.2).1
  · exact (h7lt τ ht7 monoC (by omega) (hpos.1.trans hpos.2.2.1)).2
  · exact (htier monoA monoC (Fin.lt_def.mpr (by omega)) hpos.2.2.1).2
  · exact (htier monoB monoC (Fin.lt_def.mpr (by omega)) hpos.2.2.2.2.1).2
  · rw [hC, hD]; simp only [monodromyIdx0_monoC, monodromyIdx0_monoD]; exact hCD_p.1
  · exact (h7lt τ ht7 monoD (by omega) (hpos.1.trans hpos.2.2.2.1)).2
  · exact (htier monoA monoD (Fin.lt_def.mpr (by omega)) hpos.2.2.2.1).2
  · exact (htier monoB monoD (Fin.lt_def.mpr (by omega)) hpos.2.2.2.2.2).2
  · rw [hC, hD]; simp only [monodromyIdx0_monoC, monodromyIdx0_monoD]; exact hCD_p.2

private lemma birthDeathTemplate_monodromy_of {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (p : ℝ × ℝ) (swapAB swapCD : Bool)
    (hAB : swapAB = true ↔ 0 < p.2) (hCD : swapCD = true ↔ 0 < p.1) :
    birthDeathTemplate (isFaceCompatibleOrder_induced isFaceCompatibleOrder_monodromyIdx0
      (hf.faceMonotone p)) 1 =
      if swapAB = false ∧ swapCD = false then {(monoA, some monoD), (monoB, some monoC)}
      else {(monoA, some monoC), (monoB, some monoD)} := by
  rw [birthDeathTemplate_congr _ (isFaceCompatibleOrder_monodromyIdx swapAB swapCD)
    (induced_monodromyIdx_eq hf p hAB hCD) 1, birthDeathTemplate_monodromyIdx]

/-- Degree-1 `birthDeathTemplate` on Quadrant 1 (`0 < p.1 ∧ 0 < p.2`). -/
theorem birthDeathTemplate_monodromy_q1 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {p : ℝ × ℝ} (hx : 0 < p.1) (hy : 0 < p.2) :
    birthDeathTemplate (isFaceCompatibleOrder_induced isFaceCompatibleOrder_monodromyIdx0
      (hf.faceMonotone p)) 1 = {(monoA, some monoC), (monoB, some monoD)} := by
  rw [birthDeathTemplate_monodromy_of hf p true true (by simp [hy]) (by simp [hx])]; simp

/-- Degree-1 `birthDeathTemplate` on Quadrant 2 (`p.1 < 0 ∧ 0 < p.2`). -/
theorem birthDeathTemplate_monodromy_q2 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {p : ℝ × ℝ} (hx : p.1 < 0) (hy : 0 < p.2) :
    birthDeathTemplate (isFaceCompatibleOrder_induced isFaceCompatibleOrder_monodromyIdx0
      (hf.faceMonotone p)) 1 = {(monoA, some monoC), (monoB, some monoD)} := by
  rw [birthDeathTemplate_monodromy_of hf p true false (by simp [hy])
    (by simp [not_lt.mpr hx.le])]; simp

/-- Degree-1 `birthDeathTemplate` on Quadrant 3 (`p.1 < 0 ∧ p.2 < 0`). -/
theorem birthDeathTemplate_monodromy_q3 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {p : ℝ × ℝ} (hx : p.1 < 0) (hy : p.2 < 0) :
    birthDeathTemplate (isFaceCompatibleOrder_induced isFaceCompatibleOrder_monodromyIdx0
      (hf.faceMonotone p)) 1 = {(monoA, some monoD), (monoB, some monoC)} := by
  rw [birthDeathTemplate_monodromy_of hf p false false (by simp [not_lt.mpr hy.le])
    (by simp [not_lt.mpr hx.le])]; simp

/-- Degree-1 `birthDeathTemplate` on Quadrant 4 (`0 < p.1 ∧ p.2 < 0`). -/
theorem birthDeathTemplate_monodromy_q4 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {p : ℝ × ℝ} (hx : 0 < p.1) (hy : p.2 < 0) :
    birthDeathTemplate (isFaceCompatibleOrder_induced isFaceCompatibleOrder_monodromyIdx0
      (hf.faceMonotone p)) 1 = {(monoA, some monoC), (monoB, some monoD)} := by
  rw [birthDeathTemplate_monodromy_of hf p false true (by simp [not_lt.mpr hy.le])
    (by simp [hx])]; simp

/-- Degree-1 `birthDeathTemplate` on `A12` (`p.1 = 0 ∧ 0 < p.2`). -/
theorem birthDeathTemplate_monodromy_axis12 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {p : ℝ × ℝ} (hx : p.1 = 0) (hy : 0 < p.2) :
    birthDeathTemplate (isFaceCompatibleOrder_induced isFaceCompatibleOrder_monodromyIdx0
      (hf.faceMonotone p)) 1 = {(monoA, some monoC), (monoB, some monoD)} := by
  rw [birthDeathTemplate_monodromy_of hf p true false (by simp [hy]) (by simp [hx])]; simp

/-- Degree-1 `birthDeathTemplate` on `A23` (`p.1 < 0 ∧ p.2 = 0`). -/
theorem birthDeathTemplate_monodromy_axis23 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {p : ℝ × ℝ} (hx : p.1 < 0) (hy : p.2 = 0) :
    birthDeathTemplate (isFaceCompatibleOrder_induced isFaceCompatibleOrder_monodromyIdx0
      (hf.faceMonotone p)) 1 = {(monoA, some monoD), (monoB, some monoC)} := by
  rw [birthDeathTemplate_monodromy_of hf p false false (by simp [hy])
    (by simp [not_lt.mpr hx.le])]; simp

/-- Degree-1 `birthDeathTemplate` on `A34` (`p.1 = 0 ∧ p.2 < 0`). -/
theorem birthDeathTemplate_monodromy_axis34 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {p : ℝ × ℝ} (hx : p.1 = 0) (hy : p.2 < 0) :
    birthDeathTemplate (isFaceCompatibleOrder_induced isFaceCompatibleOrder_monodromyIdx0
      (hf.faceMonotone p)) 1 = {(monoA, some monoD), (monoB, some monoC)} := by
  rw [birthDeathTemplate_monodromy_of hf p false false (by simp [not_lt.mpr hy.le])
    (by simp [hx])]; simp

/-- Degree-1 `birthDeathTemplate` on `A14` (`0 < p.1 ∧ p.2 = 0`). -/
theorem birthDeathTemplate_monodromy_axis14 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {p : ℝ × ℝ} (hx : 0 < p.1) (hy : p.2 = 0) :
    birthDeathTemplate (isFaceCompatibleOrder_induced isFaceCompatibleOrder_monodromyIdx0
      (hf.faceMonotone p)) 1 = {(monoA, some monoC), (monoB, some monoD)} := by
  rw [birthDeathTemplate_monodromy_of hf p false true (by simp [hy]) (by simp [hx])]; simp

/-- Degree-1 `birthDeathTemplate` at the origin `(0, 0)`. -/
theorem birthDeathTemplate_monodromy_origin {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    birthDeathTemplate (isFaceCompatibleOrder_induced isFaceCompatibleOrder_monodromyIdx0
      (hf.faceMonotone (0, 0))) 1 = {(monoA, some monoD), (monoB, some monoC)} := by
  rw [birthDeathTemplate_monodromy_of hf (0, 0) false false (by simp) (by simp)]; simp

/-- Degree-1 persistence diagram set on the closed complement of Q3 (`0 ≤ p.1 ∨ 0 ≤ p.2`). -/
theorem persistenceDiagramSet_monodromy_of_nonneg {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {p : ℝ × ℝ} (hp : 0 ≤ p.1 ∨ 0 ≤ p.2) :
    persistenceDiagramSet finite_faces_monodromyComplex (hf.faceMonotone p) 1 =
      diagramDiagonal ∪ {((f monoA.1 p : EReal), (f monoC.1 p : EReal)),
        ((f monoB.1 p : EReal), (f monoD.1 p : EReal))} := by
  rw [persistenceDiagramSet_eq_union_image_birthDeathTemplate finite_faces_monodromyComplex
    (hf.faceMonotone p) (isCompatibleSimplexIndexing_induced isFaceCompatibleOrder_monodromyIdx0
      (hf.faceMonotone p)) 1]
  rw [birthDeathTemplate_monodromy_of hf p (decide (0 < p.2)) (decide (0 < p.1))
    (by simp) (by simp)]
  by_cases hpos : 0 < p.1 ∨ 0 < p.2
  · have hnf : ¬ (decide (0 < p.2) = false ∧ decide (0 < p.1) = false) := by
      rcases hpos with h1 | h2 <;> [simp [h1]; simp [h2]]
    rw [ite_eq_right hnf]; simp [Set.image_insert_eq]
  · push Not at hpos
    have hff : decide (0 < p.2) = false ∧ decide (0 < p.1) = false := by
      simp [not_lt.mpr hpos.1, not_lt.mpr hpos.2]
    rw [ite_eq_left hff]; simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
      Set.image_singleton, evalBirthDeathEntry_some]
    rcases hp with h1 | h2
    · have hcd : f monoC.1 p = f monoD.1 p := by
        rw [(Prod.ext (le_antisymm hpos.1 h1) rfl : p = (0, p.2))]
        exact hf.c_eq_d_of_fst_zero p.2
      rw [hcd, Set.pair_comm]
    · have hab : f monoA.1 p = f monoB.1 p := by
        rw [(Prod.ext rfl (le_antisymm hpos.2 h2) : p = (p.1, 0))]
        exact hf.a_eq_b_of_snd_zero p.1
      rw [hab, Set.pair_comm]

/-- Degree-1 persistence diagram set on the closed Quadrant 3 (`p.1 ≤ 0 ∧ p.2 ≤ 0`). -/
theorem persistenceDiagramSet_monodromy_of_nonpos {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {p : ℝ × ℝ} (hx : p.1 ≤ 0) (hy : p.2 ≤ 0) :
    persistenceDiagramSet finite_faces_monodromyComplex (hf.faceMonotone p) 1 =
      diagramDiagonal ∪ {((f monoA.1 p : EReal), (f monoD.1 p : EReal)),
        ((f monoB.1 p : EReal), (f monoC.1 p : EReal))} := by
  rw [persistenceDiagramSet_eq_union_image_birthDeathTemplate finite_faces_monodromyComplex
    (hf.faceMonotone p) (isCompatibleSimplexIndexing_induced isFaceCompatibleOrder_monodromyIdx0
      (hf.faceMonotone p)) 1]
  rw [birthDeathTemplate_monodromy_of hf p false false (by simp [not_lt.mpr hy])
    (by simp [not_lt.mpr hx])]; simp [Set.image_insert_eq]

end DegreeOneHomology

end Papers.arxiv_2210_05124

end
