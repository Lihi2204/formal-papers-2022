module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, "Completeness of Tableau
   Calculi for Two-Dimensional Hybrid Logics", arXiv:2210.09630,
   https://arxiv.org/abs/2210.09630, DOI: https://doi.org/10.1093/logcom/exae018. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09630.Semantics

/-!
# Two-Dimensional Hybrid Product Logic: Frame Conditions, Swap Non-Validity, and $T \times W$ Frames

This module formalizes frame correspondence and separation results for two-dimensional hybrid
product logic (HPL) and hybrid dependent product logic (HdPL), including constant-vertical frame
reduction, diamond-commutativity (`swapFormula`) validity in HPL and refutation in HdPL,
decreasing dependent product frames (`IsDecreasing`, `DecValid`, `AxDec`), and $T \times W$
frames (`IsTWFrame`).

## Main declarations

- `Papers.«arxiv-2210.09630».HplFormula.dFrameValid_iff_frameValid_of_const`: constant-vertical
  dependent frame validity reduces to HPL frame validity.
- `Papers.«arxiv-2210.09630».HplFormula.swapFormula`,
  `Papers.«arxiv-2210.09630».HplFormula.valid_swapFormula`,
  `Papers.«arxiv-2210.09630».HplFormula.not_dValid_swapFormula`,
  `Papers.«arxiv-2210.09630».HplFormula.exists_valid_not_dValid`: validity of
  diamond-commutativity in HPL and refutation in HdPL.
- `Papers.«arxiv-2210.09630».HplFormula.IsDecreasing`,
  `Papers.«arxiv-2210.09630».HplFormula.DecValid`,
  `Papers.«arxiv-2210.09630».HplFormula.exists_decreasing_dFrame_type0_of_satisfies`,
  `Papers.«arxiv-2210.09630».HplFormula.axDec`,
  `Papers.«arxiv-2210.09630».HplFormula.isDecreasing_iff_dFrameValid_axDec`,
  `Papers.«arxiv-2210.09630».HplFormula.exists_not_isDecreasing_dFrameValid_axDec_self`:
  decreasing frames, `Type 0` shrinking, and `AxDec` correspondence with `a ≠ b` sharpness.
- `Papers.«arxiv-2210.09630».HplFormula.IsTWFrame`,
  `Papers.«arxiv-2210.09630».HplFormula.IsTWFrame.isDecreasing_lt`,
  `Papers.«arxiv-2210.09630».HplFormula.exists_nontrivial_isTWFrame`: $T \times W$ frames and
  decreasing witness.

## Source correspondence

- `main.tex` (`\label{secHdPL}`, Remark 6.3):
  `HplFormula.dFrameValid_iff_frameValid_of_const`.
- `main.tex` (`\label{secHdPL}`, `\label{propswap}`):
  `HplFormula.swapFormula`, `HplFormula.valid_swapFormula`, `HplFormula.not_dValid_swapFormula`.
- `main.tex` (`\label{subsecinc}`, Definition 6.11):
  `HplFormula.IsTWFrame`, `HplFormula.IsTWFrame.isDecreasing_lt`,
  `HplFormula.exists_nontrivial_isTWFrame`.
- `main.tex` (`\label{subsecinc}`, Definition 6.12 and
  `\label{propdec}`): `HplFormula.IsDecreasing`, `HplFormula.DecValid`, `HplFormula.axDec`,
  `HplFormula.isDecreasing_iff_dFrameValid_axDec`,
  `HplFormula.exists_not_isDecreasing_dFrameValid_axDec_self`.

## Formalization notes

- In `main.tex` (`\label{propdec}`), Proposition 6.13 claims that
  $\diamondsuit_1 @_a \diamondsuit_2 b \to @_a \diamondsuit_2 b$ defines decreasingness for
  arbitrary nominals $a, b \in \mathbf{Nom}_2$. This fails when $a = b$, because the axiom then
  reduces to $\diamondsuit_1 @_a \diamondsuit_2 a \to @_a \diamondsuit_2 a$ and only constrains
  reflexive pairs $(y, y) \in R_2(x')$, as witnessed by
  `HplFormula.exists_not_isDecreasing_dFrameValid_axDec_self`. Adding the repair hypothesis
  `a ≠ b` yields the exact correspondence `HplFormula.isDecreasing_iff_dFrameValid_axDec`.
- In `main.tex` (Subsection 6.4, lines 963--967), Definition 6.11
  requires $w \sim_t w'$ and $t' < t$ to imply $w \sim_{t'} w'$, without explicitly fixing
  whether the first-dimension accessibility relation $R_1$ is future-directed ($t' < t$) or
  past-directed ($t' > t$). As clarified in `IsTWFrame.isDecreasing_lt`, decreasingness holds
  for the future-directed relation `{(t', t) | t' < t}`.
- In `main.tex` (line 989, proof of `\label{propdec}`), the
  consequent of `AxDec` is misprinted as $(x, y) \models \diamondsuit_1 @_a \diamondsuit_2 b$
  instead of $(x, y) \models @_a \diamondsuit_2 b$.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2210_09630

namespace HplFormula

section ConstantVerticalFrames

/-- If the dependent vertical relation family `R₂` is constant on `W₁`, dependent frame validity
reduces to HPL frame validity with fiber `R₂ x₀`. -/
theorem dFrameValid_iff_frameValid_of_const {P : Type u} {N₁ : Type v} {N₂ : Type w}
    {W₁ W₂ : Type*} (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂)
    (hconst : ∀ x x' : W₁, R₂ x = R₂ x') (x₀ : W₁) (φ : HplFormula P N₁ N₂) :
    DFrameValid R₁ R₂ φ ↔ FrameValid R₁ (R₂ x₀) φ := by
  have hEq : R₂ = fun _ ↦ R₂ x₀ := funext fun x ↦ hconst x x₀
  rw [hEq, dFrameValid_const_iff_frameValid]

end ConstantVerticalFrames

section SwapNonValidity

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Diamond-commutativity formula $\diamondsuit_1\diamondsuit_2 p \leftrightarrow
\diamondsuit_2\diamondsuit_1 p$. -/
def swapFormula (p : P) : HplFormula P N₁ N₂ :=
  iff (dia1 (dia2 (.prop p))) (dia2 (dia1 (.prop p)))

/-- Definitional expansion of `HplFormula.swapFormula`. -/
lemma swapFormula_def (p : P) :
    (swapFormula p : HplFormula P N₁ N₂) =
      iff (dia1 (dia2 (.prop p))) (dia2 (dia1 (.prop p))) := rfl

/-- Diamond commutativity $\diamondsuit_1\diamondsuit_2 p \leftrightarrow
\diamondsuit_2\diamondsuit_1 p$ is universally valid in HPL. -/
theorem valid_swapFormula (p : P) : Valid (swapFormula p : HplFormula P N₁ N₂) := by
  intro _ _ _ _ _ _ R₁ R₂ valP valN₁ valN₂ w
  simp only [swapFormula_def, satisfies_iff, satisfies_dia1, satisfies_dia2, satisfies_prop]
  constructor
  · rintro ⟨x', hx', y', hy', hp⟩
    exact ⟨y', hy', x', hx', hp⟩
  · rintro ⟨y', hy', x', hx', hp⟩
    exact ⟨x', hx', y', hy', hp⟩

/-- Diamond commutativity $\diamondsuit_1\diamondsuit_2 p \leftrightarrow
\diamondsuit_2\diamondsuit_1 p$ is not universally valid across dependent product frames. -/
theorem not_dValid_swapFormula (p : P) : ¬ DValid (swapFormula p : HplFormula P N₁ N₂) := by
  let R₁ : SetRel (Fin 2) (Fin 2) := {(0, 1)}
  let R₂ : Fin 2 → SetRel (Fin 2) (Fin 2) := fun x ↦ if x = 0 then ∅ else {(0, 1)}
  let valP : P → Set (Fin 2 × Fin 2) := fun _ ↦ {(1, 1)}
  let valN₁ : N₁ → Fin 2 := fun _ ↦ 0
  let valN₂ : N₂ → Fin 2 := fun _ ↦ 0
  intro hval
  have hw := hval R₁ R₂ valP valN₁ valN₂ (0, 0)
  simp only [swapFormula_def, dSatisfies_iff, dSatisfies_dia1, dSatisfies_dia2,
    dSatisfies_prop] at hw
  have hlhs : ∃ x', (0, x') ∈ R₁ ∧ ∃ y', (0, y') ∈ R₂ x' ∧ (x', y') ∈ valP p :=
    ⟨1, Set.mem_singleton _, 1, by simp [R₂], Set.mem_singleton _⟩
  obtain ⟨y', hy', _⟩ := hw.mp hlhs
  simp [R₂] at hy'

/-- Separation witness between HPL validity and HdPL validity. -/
theorem exists_valid_not_dValid (p : P) :
    ∃ φ : HplFormula P N₁ N₂, Valid φ ∧ ¬ DValid φ :=
  ⟨swapFormula p, valid_swapFormula p, not_dValid_swapFormula p⟩

end SwapNonValidity

section DecreasingFramesAndTWFrames

/-- A dependent product frame `(R₁, R₂)` is *decreasing* if whenever $(x, x') \in R_1$, we have
$R_2(x') \subseteq R_2(x)$. -/
def IsDecreasing {W₁ W₂ : Type*} (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂) : Prop :=
  ∀ ⦃x x' : W₁⦄, (x, x') ∈ R₁ → R₂ x' ⊆ R₂ x
/-- Definitional expansion of `HplFormula.IsDecreasing`. -/
lemma isDecreasing_def {W₁ W₂ : Type*} (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂) :
    IsDecreasing R₁ R₂ = ∀ ⦃x x' : W₁⦄, (x, x') ∈ R₁ → R₂ x' ⊆ R₂ x := rfl
/-- Characterization of `HplFormula.IsDecreasing`. -/
@[simp, grind =] theorem isDecreasing_iff {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁}
    {R₂ : W₁ → SetRel W₂ W₂} :
    IsDecreasing R₁ R₂ ↔ ∀ ⦃x x' : W₁⦄, (x, x') ∈ R₁ → R₂ x' ⊆ R₂ x := Iff.rfl
/-- Inclusion extraction from `HplFormula.IsDecreasing`. -/
theorem IsDecreasing.subset {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁} {R₂ : W₁ → SetRel W₂ W₂}
    (h : IsDecreasing R₁ R₂) {x x' : W₁} (hxx' : (x, x') ∈ R₁) : R₂ x' ⊆ R₂ x := h hxx'
/-- Every constant-vertical (HPL) frame is decreasing. -/
theorem isDecreasing_const {W₁ W₂ : Type*} (R₁ : SetRel W₁ W₁) (R₂ : SetRel W₂ W₂) :
    IsDecreasing R₁ (fun _ ↦ R₂) := fun _ _ _ ↦ Set.Subset.rfl

/-- Equivalence transport preserves `HplFormula.IsDecreasing`. -/
theorem isDecreasing_equiv {W₁ W₂ W₁' W₂' : Type*}
    (e₁ : W₁ ≃ W₁') (e₂ : W₂ ≃ W₂')
    (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂) :
    IsDecreasing (Prod.map e₁.symm e₁.symm ⁻¹' R₁)
        (fun x' ↦ Prod.map e₂.symm e₂.symm ⁻¹' R₂ (e₁.symm x')) ↔
      IsDecreasing R₁ R₂ := by
  constructor
  · intro h x x' hxx' p hp
    have hx' : (e₁ x, e₁ x') ∈ Prod.map e₁.symm e₁.symm ⁻¹' R₁ := by simpa using hxx'
    have hp' : (e₂ p.1, e₂ p.2) ∈ Prod.map e₂.symm e₂.symm ⁻¹' R₂ (e₁.symm (e₁ x')) := by
      simpa using hp
    simpa using h hx' hp'
  · intro h x' y' hxy' p hp
    exact h hxy' hp

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Validity across all nonempty countable decreasing dependent product frames. -/
def DecValid (φ : HplFormula P N₁ N₂) : Prop :=
  ∀ {W₁ W₂ : Type} [Nonempty W₁] [Countable W₁] [Nonempty W₂] [Countable W₂]
    (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂), IsDecreasing R₁ R₂ → DFrameValid R₁ R₂ φ
/-- Definitional expansion of `HplFormula.DecValid`. -/
lemma decValid_def (φ : HplFormula P N₁ N₂) :
    DecValid φ =
      ∀ {W₁ W₂ : Type} [Nonempty W₁] [Countable W₁] [Nonempty W₂] [Countable W₂]
        (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂),
        IsDecreasing R₁ R₂ → DFrameValid R₁ R₂ φ := rfl
/-- Characterization of `HplFormula.DecValid`. -/
lemma decValid_iff {φ : HplFormula P N₁ N₂} :
    DecValid φ ↔
      ∀ {W₁ W₂ : Type} [Nonempty W₁] [Countable W₁] [Nonempty W₂] [Countable W₂]
        (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂),
        IsDecreasing R₁ R₂ → DFrameValid R₁ R₂ φ := Iff.rfl
/-- Every universally HdPL-valid formula is valid on all decreasing frames. -/
theorem dValid_imp_decValid {φ : HplFormula P N₁ N₂} (hφ : DValid φ) : DecValid φ :=
  fun R₁ R₂ _ ↦ hφ R₁ R₂
/-- Modus ponens for `HplFormula.DecValid`. -/
theorem DecValid.mp {φ ψ : HplFormula P N₁ N₂} (himp : DecValid (imp φ ψ)) (hφ : DecValid φ) :
    DecValid ψ := fun R₁ R₂ hdec ↦ (himp R₁ R₂ hdec).mp (hφ R₁ R₂ hdec)

/-- Universe-shrinking lemma for decreasing HdPL models. -/
theorem exists_decreasing_dFrame_type0_of_satisfies {W₁ W₂ : Type*}
    [Nonempty W₁] [Countable W₁] [Nonempty W₂] [Countable W₂]
    {R₁ : SetRel W₁ W₁} {R₂ : W₁ → SetRel W₂ W₂} (hdec : IsDecreasing R₁ R₂)
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {w : W₁ × W₂} {φ : HplFormula P N₁ N₂}
    (h : dSatisfies R₁ R₂ valP valN₁ valN₂ w φ) :
    ∃ (W₁' W₂' : Type) (_ : Nonempty W₁') (_ : Countable W₁')
      (_ : Nonempty W₂') (_ : Countable W₂')
      (R₁' : SetRel W₁' W₁') (R₂' : W₁' → SetRel W₂' W₂')
      (valP' : P → Set (W₁' × W₂')) (valN₁' : N₁ → W₁') (valN₂' : N₂ → W₂')
      (w' : W₁' × W₂'),
      IsDecreasing R₁' R₂' ∧ dSatisfies R₁' R₂' valP' valN₁' valN₂' w' φ := by
  obtain ⟨W₁', _, _, ⟨e₁⟩⟩ := exists_countable_type0_equiv W₁
  obtain ⟨W₂', _, _, ⟨e₂⟩⟩ := exists_countable_type0_equiv W₂
  refine ⟨W₁', W₂', inferInstance, inferInstance, inferInstance, inferInstance,
    Prod.map e₁.symm e₁.symm ⁻¹' R₁,
    fun x' ↦ Prod.map e₂.symm e₂.symm ⁻¹' R₂ (e₁.symm x'),
    fun p ↦ Prod.map e₁.symm e₂.symm ⁻¹' valP p,
    e₁ ∘ valN₁, e₂ ∘ valN₂, (e₁ w.1, e₂ w.2),
    (isDecreasing_equiv e₁ e₂ R₁ R₂).mpr hdec, ?_⟩
  exact (dSatisfies_equiv e₁ e₂ R₁ R₂ valP valN₁ valN₂ w φ).mpr h

/-- Refuting `DecValid φ` from a decreasing countermodel in any universe. -/
theorem not_decValid_of_not_dSatisfies {W₁ W₂ : Type*}
    [Nonempty W₁] [Countable W₁] [Nonempty W₂] [Countable W₂]
    {R₁ : SetRel W₁ W₁} {R₂ : W₁ → SetRel W₂ W₂} (hdec : IsDecreasing R₁ R₂)
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {w : W₁ × W₂} {φ : HplFormula P N₁ N₂}
    (h : ¬ dSatisfies R₁ R₂ valP valN₁ valN₂ w φ) : ¬ DecValid φ := by
  intro hval
  obtain ⟨W₁', W₂', _, _, _, _, R₁', R₂', valP', valN₁', valN₂', w', hdec', hw'⟩ :=
    exists_decreasing_dFrame_type0_of_satisfies hdec (φ := .neg φ) h
  exact hw' (hval R₁' R₂' hdec' valP' valN₁' valN₂' w')

/-- Decreasing-frame axiom `AxDec`: $\diamondsuit_1 @_a \diamondsuit_2 b \to @_a
\diamondsuit_2 b$. -/
def axDec (a b : N₂) : HplFormula P N₁ N₂ :=
  imp (dia1 (at2 a (dia2 (nom2 b)))) (at2 a (dia2 (nom2 b)))

/-- Definitional expansion of `HplFormula.axDec`. -/
lemma axDec_def (a b : N₂) :
    (axDec a b : HplFormula P N₁ N₂) =
      imp (dia1 (at2 a (dia2 (nom2 b)))) (at2 a (dia2 (nom2 b))) := rfl

/-- Frame characterization of decreasingness: for distinct nominals `a ≠ b`, a dependent product
frame `(R₁, R₂)` is decreasing iff `axDec a b` is valid on `(R₁, R₂)`. -/
theorem isDecreasing_iff_dFrameValid_axDec {W₁ W₂ : Type*}
    (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂) {a b : N₂} (hab : a ≠ b) :
    IsDecreasing R₁ R₂ ↔ DFrameValid R₁ R₂ (axDec a b : HplFormula P N₁ N₂) := by
  classical
  constructor
  · intro hdec valP valN₁ valN₂ w
    simp only [axDec_def, dSatisfies_imp, dSatisfies_dia1, dSatisfies_at2, dSatisfies_dia2,
      dSatisfies_nom2]
    rintro ⟨x', hx', y', hy', rfl⟩
    exact ⟨valN₂ b, hdec hx' hy', rfl⟩
  · intro hval x x' hxx' p hp
    rcases p with ⟨y, y'⟩
    let valN₂ : N₂ → W₂ := fun c ↦ if c = a then y else y'
    have hya : valN₂ a = y := by simp [valN₂]
    have hyb : valN₂ b = y' := by simp [valN₂, hab.symm]
    have hw := hval (fun _ ↦ ∅) (fun _ ↦ x) valN₂ (x, y)
    simp only [axDec_def, dSatisfies_imp, dSatisfies_dia1, dSatisfies_at2, dSatisfies_dia2,
      dSatisfies_nom2, hya, hyb] at hw
    obtain ⟨v, hv, rfl⟩ := hw ⟨x', hxx', y', hp, rfl⟩
    exact hv

/-- `axDec a b` is valid on all decreasing dependent product frames. -/
theorem decValid_axDec (a b : N₂) : DecValid (axDec a b : HplFormula P N₁ N₂) := by
  intro _ _ _ _ _ _ R₁ R₂ hdec valP valN₁ valN₂ w
  simp only [axDec_def, dSatisfies_imp, dSatisfies_dia1, dSatisfies_at2, dSatisfies_dia2,
    dSatisfies_nom2]
  rintro ⟨x', hx', y', hy', rfl⟩
  exact ⟨valN₂ b, hdec hx' hy', rfl⟩

/-- `axDec a b` is not valid on arbitrary dependent product frames when `a ≠ b`. -/
theorem not_dValid_axDec {a b : N₂} (hab : a ≠ b) :
    ¬ DValid (axDec a b : HplFormula P N₁ N₂) := by
  classical
  let R₁ : SetRel (Fin 2) (Fin 2) := {(0, 1)}
  let R₂ : Fin 2 → SetRel (Fin 2) (Fin 2) := fun x ↦ if x = 0 then ∅ else {(0, 1)}
  let valP : P → Set (Fin 2 × Fin 2) := fun _ ↦ ∅
  let valN₁ : N₁ → Fin 2 := fun _ ↦ 0
  let valN₂ : N₂ → Fin 2 := fun c ↦ if c = a then 0 else 1
  intro hval
  have hw := hval R₁ R₂ valP valN₁ valN₂ (0, 0)
  simp only [axDec_def, dSatisfies_imp, dSatisfies_dia1, dSatisfies_at2, dSatisfies_dia2,
    dSatisfies_nom2] at hw
  have hpre : ∃ x', (0, x') ∈ R₁ ∧
      ∃ y', (valN₂ a, y') ∈ R₂ x' ∧ y' = valN₂ b :=
    ⟨1, Set.mem_singleton _, 1, by simp [R₂, valN₂], by simp [valN₂, hab.symm]⟩
  obtain ⟨y', hy', _⟩ := hw hpre
  simp [R₂] at hy'

/-- Separation witness between `DecValid` and `DValid` whenever `N₂` has at least two
distinct nominals. -/
theorem exists_decValid_not_dValid [Nontrivial N₂] :
    ∃ φ : HplFormula P N₁ N₂, DecValid φ ∧ ¬ DValid φ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne N₂
  exact ⟨axDec a b, decValid_axDec a b, not_dValid_axDec hab⟩

/-- Sharpness counterexample for the distinct-nominal assumption in `axDec`: `axDec a a` is
valid on a countable nonempty dependent product frame `(R₁, R₂)` that is not decreasing. -/
theorem exists_not_isDecreasing_dFrameValid_axDec_self (a : N₂) :
    ∃ (W₁ W₂ : Type) (_ : Nonempty W₁) (_ : Countable W₁)
      (_ : Nonempty W₂) (_ : Countable W₂)
      (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂),
      DFrameValid R₁ R₂ (axDec a a : HplFormula P N₁ N₂) ∧ ¬ IsDecreasing R₁ R₂ := by
  let R₁ : SetRel (Fin 2) (Fin 2) := {(0, 1)}
  let R₂ : Fin 2 → SetRel (Fin 2) (Fin 2) := fun x ↦ if x = 0 then SetRel.id else Set.univ
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    R₁, R₂, ?_, ?_⟩
  · intro valP valN₁ valN₂ w
    simp only [axDec_def, dSatisfies_imp, dSatisfies_dia1, dSatisfies_at2, dSatisfies_dia2,
      dSatisfies_nom2]
    intro _
    refine ⟨valN₂ a, ?_, rfl⟩
    by_cases h0 : w.1 = 0 <;> simp [R₂, h0]
  · intro hdec
    have hmem : ((0 : Fin 2), (1 : Fin 2)) ∈ R₂ 0 :=
      hdec (Set.mem_singleton (0, 1)) (Set.mem_univ (0, 1))
    simp [R₂] at hmem

/-- $T \times W$ frame: over a linear order `T` of time points, each `sim t` is an equivalence
relation on `W` and earlier times satisfy larger equivalence relations
($t' < t \implies \mathrm{sim}(t) \subseteq \mathrm{sim}(t')$). -/
def IsTWFrame {T W : Type*} [LinearOrder T] (sim : T → SetRel W W) : Prop :=
  (∀ t : T, Equivalence fun w w' ↦ (w, w') ∈ sim t) ∧
  (∀ ⦃t' t : T⦄, t' < t → sim t ⊆ sim t')
/-- Definitional expansion of `HplFormula.IsTWFrame`. -/
lemma isTWFrame_def {T W : Type*} [LinearOrder T] (sim : T → SetRel W W) :
    IsTWFrame sim =
      ((∀ t : T, Equivalence fun w w' ↦ (w, w') ∈ sim t) ∧
       (∀ ⦃t' t : T⦄, t' < t → sim t ⊆ sim t')) := rfl
/-- Characterization of `HplFormula.IsTWFrame`. -/
@[simp, grind =] theorem isTWFrame_iff {T W : Type*} [LinearOrder T] {sim : T → SetRel W W} :
    IsTWFrame sim ↔
      (∀ t : T, Equivalence fun w w' ↦ (w, w') ∈ sim t) ∧
      (∀ ⦃t' t : T⦄, t' < t → sim t ⊆ sim t') := Iff.rfl
/-- Each relation `sim t` in a $T \times W$ frame is an equivalence relation. -/
theorem IsTWFrame.equiv {T W : Type*} [LinearOrder T] {sim : T → SetRel W W}
    (h : IsTWFrame sim) (t : T) : Equivalence fun w w' ↦ (w, w') ∈ sim t := h.1 t
/-- Antitonicity of a $T \times W$ frame: $t' < t$ implies `sim t ⊆ sim t'`. -/
theorem IsTWFrame.antitone {T W : Type*} [LinearOrder T] {sim : T → SetRel W W}
    (h : IsTWFrame sim) {t' t : T} (hlt : t' < t) : sim t ⊆ sim t' := h.2 hlt
/-- Every $T \times W$ frame forms a decreasing dependent product frame with respect to the
future-directed strict time order `{(t', t) | t' < t}`. -/
theorem IsTWFrame.isDecreasing_lt {T W : Type*} [LinearOrder T] {sim : T → SetRel W W}
    (h : IsTWFrame sim) : IsDecreasing {p : T × T | p.1 < p.2} sim := fun _ _ hlt ↦ h.antitone hlt

/-- Concrete nontrivial witness of a decreasing dependent product frame with non-constant vertical
relations. -/
theorem exists_nontrivial_isDecreasing :
    ∃ (W₁ W₂ : Type) (_ : Nonempty W₁) (_ : Countable W₁)
      (_ : Nonempty W₂) (_ : Countable W₂)
      (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂),
      IsDecreasing R₁ R₂ ∧ ∃ x y : W₁, R₂ x ≠ R₂ y := by
  let R₁ : SetRel (Fin 2) (Fin 2) := {(0, 1)}
  let R₂ : Fin 2 → SetRel (Fin 2) (Fin 2) := fun x ↦ if x = 0 then Set.univ else SetRel.id
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    R₁, R₂, ?_, 0, 1, ?_⟩
  · intro x x' hxx' p hp
    simp only [R₁, Set.mem_singleton_iff, Prod.mk.injEq] at hxx'
    rcases hxx' with ⟨rfl, rfl⟩
    simp [R₂]
  · intro hEq
    have hmem : ((0 : Fin 2), (1 : Fin 2)) ∈ R₂ 0 := by simp [R₂]
    rw [hEq] at hmem
    simp [R₂] at hmem

/-- Concrete nontrivial countable $T \times W$ frame witness (`T := ℕ`, `W := Fin 2`) splitting
after time `0`. -/
theorem exists_nontrivial_isTWFrame :
    ∃ (sim : ℕ → SetRel (Fin 2) (Fin 2)),
      IsTWFrame sim ∧ IsDecreasing {p : ℕ × ℕ | p.1 < p.2} sim ∧ sim 0 ≠ sim 1 := by
  let sim : ℕ → SetRel (Fin 2) (Fin 2) := fun t ↦ if t = 0 then Set.univ else SetRel.id
  have htw : IsTWFrame sim := by
    refine ⟨fun t ↦ ?_, fun t' t hlt p hp ↦ ?_⟩
    · by_cases ht : t = 0
      · have hsim : sim t = Set.univ := by simp [sim, ht]
        rw [hsim]
        exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ Set.mem_univ _, fun _ _ ↦ Set.mem_univ _⟩
      · have hsim : sim t = SetRel.id := by simp [sim, ht]
        rw [hsim]
        exact ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
    · by_cases ht' : t' = 0
      · simp [sim, ht']
      · have ht : t ≠ 0 := by omega
        simpa [sim, ht', ht] using hp
  refine ⟨sim, htw, htw.isDecreasing_lt, fun hEq ↦ ?_⟩
  have hmem : ((0 : Fin 2), (1 : Fin 2)) ∈ sim 0 := by simp [sim]
  rw [hEq] at hmem
  simp [sim] at hmem

end DecreasingFramesAndTWFrames

end HplFormula

end Papers.arxiv_2210_09630
