module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "Nested Sequents for
   Intuitionistic Grammar Logics via Structural Refinement", arXiv:2210.17139 (v2),
   https://arxiv.org/abs/2210.17139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17139.Decidability

import Mathlib.Logic.Equiv.Defs

/-!
# Bounded Restrictions and Pseudo-Derivations

This module formalizes bounded restrictions of $\mathcal{R}$-extensions, bounded sequents,
pseudo-derivations, bounded derivations, injective label renaming, and isolated relational atom
elimination (`app-decid-proof.tex:15-18`) from Tim S. Lyon, *"Nested Sequents for Intuitionistic
Grammar Logics via Structural Refinement"* (`arXiv:2210.17139v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_17139.RelExt.boundedRestr`, `Papers.arxiv_2210_17139.IsBoundedSeq`:
  Bounded restriction of an $\mathcal{R}$-extension and boundedness of a labeled sequent relative
  to $\Lambda_0$.
* `Papers.arxiv_2210_17139.PseudoDeriv`, `Papers.arxiv_2210_17139.BoundedPseudoDeriv`,
  `Papers.arxiv_2210_17139.BoundedDerivAt`: Size-indexed pseudo-derivations and bounded
  derivations in $\mathbf{L}^*_\Sigma(\mathcal{A})$.
* `Papers.arxiv_2210_17139.pseudoDeriv_mapLabel_inj`,
  `Papers.arxiv_2210_17139.pseudoDeriv_drop_isolated`: Size-preserving injective renaming and
  isolated relational-component elimination on pseudo-derivations.

## Source correspondence

* Bounded restrictions, bounded sequents & pseudo-derivations (`app-decid-proof.tex:15-18`) ->
  `RelExt.boundedRestr`, `IsBoundedSeq`, `PseudoDeriv`, `BoundedPseudoDeriv`, `BoundedDerivAt`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17139

/-! ### Bounded Restrictions and Bounded Sequents -/

/-- Filter an extension step trace to steps of target depth at most `d`. -/
def extStepsBounded {L P α : Type*} [DecidableEq L] (Λ₀ : LabeledSequent L P α)
    (d : ℕ) : List (RelAtom L α) → List (RelAtom L α)
  | [] => []
  | r :: steps =>
    if extDepth Λ₀ steps r.src + 1 ≤ d then r :: extStepsBounded Λ₀ d steps
    else extStepsBounded Λ₀ d steps

theorem extStepsBounded_props {L P α : Type*} [DecidableEq L]
    (Λ₀ : LabeledSequent L P α) (d : ℕ) :
    ∀ {steps : List (RelAtom L α)}, IsValidExtSteps Λ₀ steps →
      IsValidExtSteps Λ₀ (extStepsBounded Λ₀ d steps) ∧
      (∀ z, z ∈ extLabels Λ₀ (extStepsBounded Λ₀ d steps) ↔
        z ∈ extLabels Λ₀ steps ∧ extDepth Λ₀ steps z ≤ d) ∧
      (∀ z, z ∈ extLabels Λ₀ (extStepsBounded Λ₀ d steps) →
        extDepth Λ₀ (extStepsBounded Λ₀ d steps) z = extDepth Λ₀ steps z) := by
  intro steps hv
  induction hv with
  | nil => refine ⟨.nil, fun z => by simp [extStepsBounded], fun _ _ => rfl⟩
  | @cons r steps hv' hsrc htgt ih =>
    rcases ih with ⟨hvB, hlblB, hdepB⟩
    by_cases hd : extDepth Λ₀ steps r.src + 1 ≤ d
    · have hsrcB : r.src ∈ extLabels Λ₀ (extStepsBounded Λ₀ d steps) :=
        (hlblB r.src).mpr ⟨hsrc, by omega⟩
      have htgtB : r.tgt ∉ extLabels Λ₀ (extStepsBounded Λ₀ d steps) :=
        fun h => htgt ((hlblB r.tgt).mp h).1
      refine ⟨by simpa [extStepsBounded, hd] using IsValidExtSteps.cons hvB hsrcB htgtB, ?_, ?_⟩
      · intro z
        simp only [extStepsBounded, hd, ↓reduceIte, extLabels_cons, Set.mem_insert_iff,
          extDepth_cons]
        by_cases hzt : z = r.tgt
        · subst hzt; simp [hd]
        · simp [hzt, hlblB z]
      · intro z hz
        simp only [extStepsBounded, hd, ↓reduceIte, extLabels_cons, Set.mem_insert_iff] at hz
        simp only [extStepsBounded, hd, ↓reduceIte, extDepth_cons]
        by_cases hzt : z = r.tgt
        · subst hzt; simp [hdepB r.src hsrcB]
        · simp [hzt, hdepB z (hz.resolve_left hzt)]
    · refine ⟨by simpa [extStepsBounded, hd] using hvB, ?_, ?_⟩
      · intro z
        simp only [extStepsBounded, hd, ↓reduceIte, extLabels_cons, Set.mem_insert_iff,
          extDepth_cons]
        by_cases hzt : z = r.tgt
        · subst hzt
          have hnotB : r.tgt ∉ extLabels Λ₀ (extStepsBounded Λ₀ d steps) :=
            fun h => htgt ((hlblB r.tgt).mp h).1
          simp [hnotB, hd]
        · simp [hzt, hlblB z]
      · intro z hz
        simp only [extStepsBounded, hd, ↓reduceIte] at hz ⊢
        have hne : z ≠ r.tgt := fun h => htgt (h ▸ ((hlblB z).mp hz).1)
        simp [hne, hdepB z hz]

/-- Bounded restriction of an $\mathcal{R}$-extension `E` to depth at most `d`. -/
def RelExt.boundedRestr {L P α : Type*} [DecidableEq L] {Λ₀ : LabeledSequent L P α}
    (E : RelExt Λ₀) (d : ℕ) : RelExt Λ₀ :=
  ⟨extStepsBounded Λ₀ d E.steps, (extStepsBounded_props Λ₀ d E.valid).1⟩

theorem RelExt.mem_boundedRestr_labels_iff {L P α : Type*} [DecidableEq L]
    {Λ₀ : LabeledSequent L P α} (E : RelExt Λ₀) (d : ℕ) (z : L) :
    z ∈ (E.boundedRestr d).labels ↔ z ∈ E.labels ∧ E.depth z ≤ d :=
  (extStepsBounded_props Λ₀ d E.valid).2.1 z

theorem RelExt.depth_boundedRestr_of_mem {L P α : Type*} [DecidableEq L]
    {Λ₀ : LabeledSequent L P α} (E : RelExt Λ₀) (d : ℕ) {z : L}
    (hz : z ∈ (E.boundedRestr d).labels) :
    (E.boundedRestr d).depth z = E.depth z :=
  (extStepsBounded_props Λ₀ d E.valid).2.2 z hz

theorem RelExt.boundedRestr_depth_le {L P α : Type*} [DecidableEq L]
    {Λ₀ : LabeledSequent L P α} (E : RelExt Λ₀) (d : ℕ) (z : L) :
    (E.boundedRestr d).depth z ≤ d := by
  by_cases hz : z ∈ (E.boundedRestr d).labels
  · rw [E.depth_boundedRestr_of_mem d hz]; exact ((E.mem_boundedRestr_labels_iff d z).mp hz).2
  · rw [(E.boundedRestr d).depth_eq_zero_of_notMem hz]; exact Nat.zero_le d

theorem RelExt.boundedRestr_snoc_of_le {L P α : Type*} [DecidableEq L]
    {Λ₀ : LabeledSequent L P α} (E : RelExt Λ₀) (d : ℕ)
    (w₁ : L) (x : ModalChar α) (u₁ : L)
    (hw₁ : w₁ ∈ E.labels) (hu₁ : u₁ ∉ E.labels) (hdep : E.depth w₁ + 1 ≤ d) :
    ((E.snoc w₁ x u₁ hw₁ hu₁).boundedRestr d).rels =
      ⟨w₁, x, u₁⟩ ::ₘ (E.boundedRestr d).rels := by
  simp [RelExt.boundedRestr, RelExt.rels_def, extStepsBounded,
    show extDepth Λ₀ E.steps w₁ + 1 ≤ d from hdep]

theorem RelExt.boundedRestr_snoc_of_gt {L P α : Type*} [DecidableEq L]
    {Λ₀ : LabeledSequent L P α} (E : RelExt Λ₀) (d : ℕ)
    (w₁ : L) (x : ModalChar α) (u₁ : L)
    (hw₁ : w₁ ∈ E.labels) (hu₁ : u₁ ∉ E.labels) (hdep : ¬ (E.depth w₁ + 1 ≤ d)) :
    ((E.snoc w₁ x u₁ hw₁ hu₁).boundedRestr d).rels = (E.boundedRestr d).rels := by
  simp [RelExt.boundedRestr, RelExt.rels_def, extStepsBounded,
    show ¬ (extDepth Λ₀ E.steps w₁ + 1 ≤ d) from hdep]

theorem RelExt.mem_boundedRestr_rels_of_mem {L P α : Type*} [DecidableEq L]
    {Λ₀ : LabeledSequent L P α} (E : RelExt Λ₀) (d : ℕ) {r : RelAtom L α}
    (hr : r ∈ E.rels) (hsrc : E.depth r.src ≤ d) (htgt : E.depth r.tgt ≤ d) :
    r ∈ (E.boundedRestr d).rels := by
  rcases E with ⟨steps, hv⟩
  induction hv with
  | nil => exact hr
  | @cons r₀ steps hv' hsrc₀ htgt₀ ih =>
    rcases Multiset.mem_cons.mp hr with heq | hr'
    · subst heq
      have hle : extDepth Λ₀ steps r.src + 1 ≤ d := by simpa [RelExt.depth_def] using htgt
      simp [RelExt.boundedRestr, RelExt.rels_def, extStepsBounded, hle]
    · have hrec : r ∈ (RelExt.mk steps hv').rels := hr'
      have hsrc' : (RelExt.mk steps hv').depth r.src ≤ d := by
        rcases (RelExt.mk steps hv').edge_depth_dichotomy hrec with
          ⟨_, hs₀, _, _, _⟩ | ⟨_, _, hsE, _, _⟩
        · rw [(RelExt.mk steps hv').depth_eq_zero_of_mem_base hs₀]; exact Nat.zero_le d
        · have hne : r.src ≠ r₀.tgt := fun h => htgt₀ (h ▸ hsE)
          simpa [RelExt.depth_def, hne] using hsrc
      have htgt' : (RelExt.mk steps hv').depth r.tgt ≤ d := by
        rcases (RelExt.mk steps hv').edge_depth_dichotomy hrec with
          ⟨_, _, ht₀, _, _⟩ | ⟨_, _, _, htE, _⟩
        · rw [(RelExt.mk steps hv').depth_eq_zero_of_mem_base ht₀]; exact Nat.zero_le d
        · have hne : r.tgt ≠ r₀.tgt := fun h => htgt₀ (h ▸ htE)
          simpa [RelExt.depth_def, hne] using htgt
      have hmemB := ih hr' hsrc' htgt'
      change r ∈ extRels Λ₀ (if extDepth Λ₀ steps r₀.src + 1 ≤ d then
        r₀ :: extStepsBounded Λ₀ d steps else extStepsBounded Λ₀ d steps)
      by_cases hle : extDepth Λ₀ steps r₀.src + 1 ≤ d
      · simp only [hle, ↓reduceIte, extRels_cons]; exact Multiset.mem_cons_of_mem hmemB
      · simp only [hle, ↓reduceIte]; exact hmemB

/-- A labeled sequent $\Lambda'$ is *bounded relative to $\Lambda_0$* if its relational part is a
bounded $\mathcal{R}$-extension of $\Lambda_0$ of depth at most $d = \mathrm{md}(\Lambda_0)$, every
label occurring in $\Lambda'$ belongs to this extension, and every labeled formula
$u : B \in \Gamma', w' : A'$ satisfies $B \in \mathrm{sufo}(\Lambda_0)$ and
$\mathrm{md}(B) \leq d - \mathrm{depth}(u)$. -/
def IsBoundedSeq {L P α : Type*} [DecidableEq L]
    (Λ₀ Λ' : LabeledSequent L P α) : Prop :=
  ∃ E : RelExt Λ₀,
    E.rels = Λ'.rels ∧
    (∀ z, E.depth z ≤ modalDepthSeq Λ₀) ∧
    Λ'.labels ⊆ E.labels ∧
    (∀ lf ∈ (⟨Λ'.conclLabel, Λ'.conclForm⟩ ::ₘ Λ'.ctx),
      lf.form ∈ subformulaSetSeq Λ₀ ∧
      lf.form.modalDepth + E.depth lf.label ≤ modalDepthSeq Λ₀)

/-- Every labeled sequent $\Lambda_0$ is bounded relative to itself. -/
theorem isBoundedSeq_self {L P α : Type*} [DecidableEq L] (Λ₀ : LabeledSequent L P α) :
    IsBoundedSeq Λ₀ Λ₀ := by
  refine ⟨RelExt.base Λ₀, rfl, fun _ => Nat.zero_le _, Set.Subset.rfl, fun lf hlf => ?_⟩
  simp only [RelExt.base_depth, add_zero]
  rcases Multiset.mem_cons.mp hlf with rfl | hmem
  · exact ⟨Or.inl Λ₀.conclForm.self_mem_subformulaList, le_max_left _ _⟩
  · exact ⟨Or.inr ⟨lf, hmem, lf.form.self_mem_subformulaList⟩,
      le_trans (le_modalDepthCtx_of_mem hmem) (le_max_right _ _)⟩

/-! ### Pseudo-Derivations and Bounded Derivations in $\mathbf{L}^*_\Sigma(\mathcal{A})$ -/

/-- A *pseudo-derivation* of a labeled sequent $\Lambda$ in $\mathbf{L}^*_\Sigma(\mathcal{A})$ from
a predicate `Leaves` of leaf sequents, indexed by its *size* (number of inferences). -/
inductive PseudoDeriv {L P α : Type*} (𝒜 : Set (AxiomSchema α))
    (Leaves : LabeledSequent L P α → Prop) : ℕ → LabeledSequent L P α → Prop
  | leaf {Λ : LabeledSequent L P α} (h : Leaves Λ) : PseudoDeriv 𝒜 Leaves 0 Λ
  | id (R : Multiset (RelAtom L α)) (Γ : Multiset (LabeledFormula L P α)) (w₀ : L) (p : P) :
      PseudoDeriv 𝒜 Leaves 0 ⟨R, ⟨w₀, .atom p⟩ ::ₘ Γ, w₀, .atom p⟩
  | botL (R : Multiset (RelAtom L α)) (Γ : Multiset (LabeledFormula L P α))
      (w₀ u₀ : L) (A : Formula P α) :
      PseudoDeriv 𝒜 Leaves 0 ⟨R, ⟨w₀, .bot⟩ ::ₘ Γ, u₀, A⟩
  | serD {n : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ u₀ v₀ : L} {x : ModalChar α} {A : Formula P α}
      (hser : AxiomSchema.ser x ∈ 𝒜) (hfresh : u₀ ∉ (LabeledSequent.mk R Γ v₀ A).labels) :
      PseudoDeriv 𝒜 Leaves n ⟨⟨w₀, x, u₀⟩ ::ₘ R, Γ, v₀, A⟩ →
      PseudoDeriv 𝒜 Leaves (n + 1) ⟨R, Γ, v₀, A⟩
  | orL {n₁ n₂ : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ u₀ : L} {A B C : Formula P α} :
      PseudoDeriv 𝒜 Leaves n₁ ⟨R, ⟨w₀, A⟩ ::ₘ Γ, u₀, C⟩ →
      PseudoDeriv 𝒜 Leaves n₂ ⟨R, ⟨w₀, B⟩ ::ₘ Γ, u₀, C⟩ →
      PseudoDeriv 𝒜 Leaves (n₁ + n₂ + 1) ⟨R, ⟨w₀, A.or B⟩ ::ₘ Γ, u₀, C⟩
  | orR₁ {n : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ : L} {A₁ : Formula P α} (A₂ : Formula P α) :
      PseudoDeriv 𝒜 Leaves n ⟨R, Γ, w₀, A₁⟩ →
      PseudoDeriv 𝒜 Leaves (n + 1) ⟨R, Γ, w₀, A₁.or A₂⟩
  | orR₂ {n : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ : L} (A₁ : Formula P α) {A₂ : Formula P α} :
      PseudoDeriv 𝒜 Leaves n ⟨R, Γ, w₀, A₂⟩ →
      PseudoDeriv 𝒜 Leaves (n + 1) ⟨R, Γ, w₀, A₁.or A₂⟩
  | andL {n : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ u₀ : L} {A B C : Formula P α} :
      PseudoDeriv 𝒜 Leaves n ⟨R, ⟨w₀, A⟩ ::ₘ ⟨w₀, B⟩ ::ₘ Γ, u₀, C⟩ →
      PseudoDeriv 𝒜 Leaves (n + 1) ⟨R, ⟨w₀, A.and B⟩ ::ₘ Γ, u₀, C⟩
  | andR {n₁ n₂ : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ : L} {A B : Formula P α} :
      PseudoDeriv 𝒜 Leaves n₁ ⟨R, Γ, w₀, A⟩ →
      PseudoDeriv 𝒜 Leaves n₂ ⟨R, Γ, w₀, B⟩ →
      PseudoDeriv 𝒜 Leaves (n₁ + n₂ + 1) ⟨R, Γ, w₀, A.and B⟩
  | impL {n₁ n₂ : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ u₀ : L} {A B C : Formula P α} :
      PseudoDeriv 𝒜 Leaves n₁ ⟨R, ⟨w₀, A.imp B⟩ ::ₘ Γ, w₀, A⟩ →
      PseudoDeriv 𝒜 Leaves n₂ ⟨R, ⟨w₀, B⟩ ::ₘ Γ, u₀, C⟩ →
      PseudoDeriv 𝒜 Leaves (n₁ + n₂ + 1) ⟨R, ⟨w₀, A.imp B⟩ ::ₘ Γ, u₀, C⟩
  | impR {n : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ : L} {A B : Formula P α} :
      PseudoDeriv 𝒜 Leaves n ⟨R, ⟨w₀, A⟩ ::ₘ Γ, w₀, B⟩ →
      PseudoDeriv 𝒜 Leaves (n + 1) ⟨R, Γ, w₀, A.imp B⟩
  | diaL {n : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ u₀ v₀ : L} {x : ModalChar α} {A B : Formula P α}
      (hfresh : u₀ ∉ (LabeledSequent.mk R (⟨w₀, A.dia x⟩ ::ₘ Γ) v₀ B).labels) :
      PseudoDeriv 𝒜 Leaves n ⟨⟨w₀, x, u₀⟩ ::ₘ R, ⟨u₀, A⟩ ::ₘ Γ, v₀, B⟩ →
      PseudoDeriv 𝒜 Leaves (n + 1) ⟨R, ⟨w₀, A.dia x⟩ ::ₘ Γ, v₀, B⟩
  | boxR {n : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ u₀ : L} {x : ModalChar α} {A : Formula P α}
      (hfresh : u₀ ∉ (LabeledSequent.mk R Γ w₀ (A.box x)).labels) :
      PseudoDeriv 𝒜 Leaves n ⟨⟨w₀, x, u₀⟩ ::ₘ R, Γ, u₀, A⟩ →
      PseudoDeriv 𝒜 Leaves (n + 1) ⟨R, Γ, w₀, A.box x⟩
  | propDia {n : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ u₀ : L} {x : ModalChar α} {A : Formula P α}
      (hpath : HasPropPath 𝒜 R x w₀ u₀) :
      PseudoDeriv 𝒜 Leaves n ⟨R, Γ, u₀, A⟩ →
      PseudoDeriv 𝒜 Leaves (n + 1) ⟨R, Γ, w₀, A.dia x⟩
  | propBox {n : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ u₀ v₀ : L} {x : ModalChar α} {A B : Formula P α}
      (hpath : HasPropPath 𝒜 R x w₀ u₀) :
      PseudoDeriv 𝒜 Leaves n ⟨R, ⟨w₀, A.box x⟩ ::ₘ ⟨u₀, A⟩ ::ₘ Γ, v₀, B⟩ →
      PseudoDeriv 𝒜 Leaves (n + 1) ⟨R, ⟨w₀, A.box x⟩ ::ₘ Γ, v₀, B⟩

/-- A *bounded pseudo-derivation* relative to $\Lambda_0$: every sequent occurring in the
pseudo-derivation satisfies `IsBoundedSeq Λ₀`. -/
inductive BoundedPseudoDeriv {L P α : Type*} [DecidableEq L] (𝒜 : Set (AxiomSchema α))
    (Λ₀ : LabeledSequent L P α) (Leaves : LabeledSequent L P α → Prop) :
    ℕ → LabeledSequent L P α → Prop
  | leaf {Λ : LabeledSequent L P α} (hb : IsBoundedSeq Λ₀ Λ) (h : Leaves Λ) :
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves 0 Λ
  | id (R : Multiset (RelAtom L α)) (Γ : Multiset (LabeledFormula L P α)) (w₀ : L) (p : P)
      (hb : IsBoundedSeq Λ₀ ⟨R, ⟨w₀, .atom p⟩ ::ₘ Γ, w₀, .atom p⟩) :
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves 0 ⟨R, ⟨w₀, .atom p⟩ ::ₘ Γ, w₀, .atom p⟩
  | botL (R : Multiset (RelAtom L α)) (Γ : Multiset (LabeledFormula L P α))
      (w₀ u₀ : L) (A : Formula P α)
      (hb : IsBoundedSeq Λ₀ ⟨R, ⟨w₀, .bot⟩ ::ₘ Γ, u₀, A⟩) :
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves 0 ⟨R, ⟨w₀, .bot⟩ ::ₘ Γ, u₀, A⟩
  | serD {n : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ u₀ v₀ : L} {x : ModalChar α} {A : Formula P α}
      (hb : IsBoundedSeq Λ₀ ⟨R, Γ, v₀, A⟩)
      (hser : AxiomSchema.ser x ∈ 𝒜) (hfresh : u₀ ∉ (LabeledSequent.mk R Γ v₀ A).labels) :
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves n ⟨⟨w₀, x, u₀⟩ ::ₘ R, Γ, v₀, A⟩ →
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves (n + 1) ⟨R, Γ, v₀, A⟩
  | orL {n₁ n₂ : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ u₀ : L} {A B C : Formula P α}
      (hb : IsBoundedSeq Λ₀ ⟨R, ⟨w₀, A.or B⟩ ::ₘ Γ, u₀, C⟩) :
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves n₁ ⟨R, ⟨w₀, A⟩ ::ₘ Γ, u₀, C⟩ →
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves n₂ ⟨R, ⟨w₀, B⟩ ::ₘ Γ, u₀, C⟩ →
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves (n₁ + n₂ + 1) ⟨R, ⟨w₀, A.or B⟩ ::ₘ Γ, u₀, C⟩
  | orR₁ {n : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ : L} {A₁ : Formula P α} (A₂ : Formula P α)
      (hb : IsBoundedSeq Λ₀ ⟨R, Γ, w₀, A₁.or A₂⟩) :
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves n ⟨R, Γ, w₀, A₁⟩ →
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves (n + 1) ⟨R, Γ, w₀, A₁.or A₂⟩
  | orR₂ {n : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ : L} (A₁ : Formula P α) {A₂ : Formula P α}
      (hb : IsBoundedSeq Λ₀ ⟨R, Γ, w₀, A₁.or A₂⟩) :
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves n ⟨R, Γ, w₀, A₂⟩ →
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves (n + 1) ⟨R, Γ, w₀, A₁.or A₂⟩
  | andL {n : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ u₀ : L} {A B C : Formula P α}
      (hb : IsBoundedSeq Λ₀ ⟨R, ⟨w₀, A.and B⟩ ::ₘ Γ, u₀, C⟩) :
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves n ⟨R, ⟨w₀, A⟩ ::ₘ ⟨w₀, B⟩ ::ₘ Γ, u₀, C⟩ →
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves (n + 1) ⟨R, ⟨w₀, A.and B⟩ ::ₘ Γ, u₀, C⟩
  | andR {n₁ n₂ : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ : L} {A B : Formula P α}
      (hb : IsBoundedSeq Λ₀ ⟨R, Γ, w₀, A.and B⟩) :
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves n₁ ⟨R, Γ, w₀, A⟩ →
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves n₂ ⟨R, Γ, w₀, B⟩ →
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves (n₁ + n₂ + 1) ⟨R, Γ, w₀, A.and B⟩
  | impL {n₁ n₂ : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ u₀ : L} {A B C : Formula P α}
      (hb : IsBoundedSeq Λ₀ ⟨R, ⟨w₀, A.imp B⟩ ::ₘ Γ, u₀, C⟩) :
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves n₁ ⟨R, ⟨w₀, A.imp B⟩ ::ₘ Γ, w₀, A⟩ →
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves n₂ ⟨R, ⟨w₀, B⟩ ::ₘ Γ, u₀, C⟩ →
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves (n₁ + n₂ + 1) ⟨R, ⟨w₀, A.imp B⟩ ::ₘ Γ, u₀, C⟩
  | impR {n : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ : L} {A B : Formula P α}
      (hb : IsBoundedSeq Λ₀ ⟨R, Γ, w₀, A.imp B⟩) :
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves n ⟨R, ⟨w₀, A⟩ ::ₘ Γ, w₀, B⟩ →
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves (n + 1) ⟨R, Γ, w₀, A.imp B⟩
  | diaL {n : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ u₀ v₀ : L} {x : ModalChar α} {A B : Formula P α}
      (hb : IsBoundedSeq Λ₀ ⟨R, ⟨w₀, A.dia x⟩ ::ₘ Γ, v₀, B⟩)
      (hfresh : u₀ ∉ (LabeledSequent.mk R (⟨w₀, A.dia x⟩ ::ₘ Γ) v₀ B).labels) :
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves n ⟨⟨w₀, x, u₀⟩ ::ₘ R, ⟨u₀, A⟩ ::ₘ Γ, v₀, B⟩ →
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves (n + 1) ⟨R, ⟨w₀, A.dia x⟩ ::ₘ Γ, v₀, B⟩
  | boxR {n : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ u₀ : L} {x : ModalChar α} {A : Formula P α}
      (hb : IsBoundedSeq Λ₀ ⟨R, Γ, w₀, A.box x⟩)
      (hfresh : u₀ ∉ (LabeledSequent.mk R Γ w₀ (A.box x)).labels) :
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves n ⟨⟨w₀, x, u₀⟩ ::ₘ R, Γ, u₀, A⟩ →
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves (n + 1) ⟨R, Γ, w₀, A.box x⟩
  | propDia {n : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ u₀ : L} {x : ModalChar α} {A : Formula P α}
      (hb : IsBoundedSeq Λ₀ ⟨R, Γ, w₀, A.dia x⟩) (hpath : HasPropPath 𝒜 R x w₀ u₀) :
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves n ⟨R, Γ, u₀, A⟩ →
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves (n + 1) ⟨R, Γ, w₀, A.dia x⟩
  | propBox {n : ℕ} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {w₀ u₀ v₀ : L} {x : ModalChar α} {A B : Formula P α}
      (hb : IsBoundedSeq Λ₀ ⟨R, ⟨w₀, A.box x⟩ ::ₘ Γ, v₀, B⟩) (hpath : HasPropPath 𝒜 R x w₀ u₀) :
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves n ⟨R, ⟨w₀, A.box x⟩ ::ₘ ⟨u₀, A⟩ ::ₘ Γ, v₀, B⟩ →
      BoundedPseudoDeriv 𝒜 Λ₀ Leaves (n + 1) ⟨R, ⟨w₀, A.box x⟩ ::ₘ Γ, v₀, B⟩

/-- A bounded derivation of size `n` relative to `Λ₀` is a bounded pseudo-derivation with no open
leaves (`Leaves := fun _ => False`). -/
abbrev BoundedDerivAt {L P α : Type*} [DecidableEq L] (𝒜 : Set (AxiomSchema α))
    (Λ₀ : LabeledSequent L P α) (n : ℕ) (Λ : LabeledSequent L P α) : Prop :=
  BoundedPseudoDeriv 𝒜 Λ₀ (fun _ => False) n Λ

/-- Every bounded derivation of `Λ` relative to `Λ₀` is a valid derivation in
$\mathbf{L}^*_\Sigma(\mathcal{A})$. -/
theorem rcalcDeriv_of_boundedDerivAt {L P α : Type*} [DecidableEq L] {𝒜 : Set (AxiomSchema α)}
    {Λ₀ : LabeledSequent L P α} {n : ℕ} {Λ : LabeledSequent L P α}
    (hd : BoundedDerivAt 𝒜 Λ₀ n Λ) : RCalcDeriv 𝒜 Λ := by
  induction hd with
  | leaf _ h => exact False.elim h
  | id R Γ w₀ p _ => exact ⟨0, .id R Γ w₀ p⟩
  | botL R Γ w₀ u₀ A _ => exact ⟨0, .botL R Γ w₀ u₀ A⟩
  | serD _ hser hfresh _ ih => exact let ⟨k, dk⟩ := ih; ⟨k + 1, .serD hser hfresh dk⟩
  | orL _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, d₁⟩; rcases ih₂ with ⟨k₂, d₂⟩; exact ⟨max k₁ k₂ + 1, .orL d₁ d₂⟩
  | orR₁ A₂ _ _ ih => exact let ⟨k, dk⟩ := ih; ⟨k + 1, .orR₁ A₂ dk⟩
  | orR₂ A₁ _ _ ih => exact let ⟨k, dk⟩ := ih; ⟨k + 1, .orR₂ A₁ dk⟩
  | andL _ _ ih => exact let ⟨k, dk⟩ := ih; ⟨k + 1, .andL dk⟩
  | andR _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, d₁⟩; rcases ih₂ with ⟨k₂, d₂⟩; exact ⟨max k₁ k₂ + 1, .andR d₁ d₂⟩
  | impL _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, d₁⟩; rcases ih₂ with ⟨k₂, d₂⟩; exact ⟨max k₁ k₂ + 1, .impL d₁ d₂⟩
  | impR _ _ ih => exact let ⟨k, dk⟩ := ih; ⟨k + 1, .impR dk⟩
  | diaL _ hfresh _ ih => exact let ⟨k, dk⟩ := ih; ⟨k + 1, .diaL hfresh dk⟩
  | boxR _ hfresh _ ih => exact let ⟨k, dk⟩ := ih; ⟨k + 1, .boxR hfresh dk⟩
  | propDia _ hpath _ ih => exact let ⟨k, dk⟩ := ih; ⟨k + 1, .propDia hpath dk⟩
  | propBox _ hpath _ ih => exact let ⟨k, dk⟩ := ih; ⟨k + 1, .propBox hpath dk⟩

/-- Every derivation in $\mathbf{L}^*_\Sigma(\mathcal{A})$ induces a pseudo-derivation with no
open leaves (`Leaves := fun _ => False`). -/
theorem pseudoDeriv_of_rcalcDeriv {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {Λ : LabeledSequent L P α} (hd : RCalcDeriv 𝒜 Λ) :
    ∃ n, PseudoDeriv 𝒜 (fun _ => False) n Λ := by
  rcases hd with ⟨h, dh⟩
  induction dh with
  | id R Γ w₀ p => exact ⟨0, .id R Γ w₀ p⟩
  | botL R Γ w₀ u₀ A => exact ⟨0, .botL R Γ w₀ u₀ A⟩
  | serD hser hfresh _ ih => exact let ⟨n, dn⟩ := ih; ⟨n + 1, .serD hser hfresh dn⟩
  | orL _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨n₁, d₁⟩; rcases ih₂ with ⟨n₂, d₂⟩; exact ⟨n₁ + n₂ + 1, .orL d₁ d₂⟩
  | orR₁ A₂ _ ih => exact let ⟨n, dn⟩ := ih; ⟨n + 1, .orR₁ A₂ dn⟩
  | orR₂ A₁ _ ih => exact let ⟨n, dn⟩ := ih; ⟨n + 1, .orR₂ A₁ dn⟩
  | andL _ ih => exact let ⟨n, dn⟩ := ih; ⟨n + 1, .andL dn⟩
  | andR _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨n₁, d₁⟩; rcases ih₂ with ⟨n₂, d₂⟩; exact ⟨n₁ + n₂ + 1, .andR d₁ d₂⟩
  | impL _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨n₁, d₁⟩; rcases ih₂ with ⟨n₂, d₂⟩; exact ⟨n₁ + n₂ + 1, .impL d₁ d₂⟩
  | impR _ ih => exact let ⟨n, dn⟩ := ih; ⟨n + 1, .impR dn⟩
  | diaL hfresh _ ih => exact let ⟨n, dn⟩ := ih; ⟨n + 1, .diaL hfresh dn⟩
  | boxR hfresh _ ih => exact let ⟨n, dn⟩ := ih; ⟨n + 1, .boxR hfresh dn⟩
  | propDia hpath _ ih => exact let ⟨n, dn⟩ := ih; ⟨n + 1, .propDia hpath dn⟩
  | propBox hpath _ ih => exact let ⟨n, dn⟩ := ih; ⟨n + 1, .propBox hpath dn⟩

/-! ### Injective Renaming and Isolated-Edge Elimination on Pseudo-Derivations -/

/-- Exact size-preserving injective label renaming on `PseudoDeriv`. -/
theorem pseudoDeriv_mapLabel_inj {L L' P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {Leaves : LabeledSequent L P α → Prop} {Leaves' : LabeledSequent L' P α → Prop}
    {f : L → L'} (hf : Function.Injective f)
    (hL : ∀ Λ, Leaves Λ → Leaves' (Λ.mapLabel f))
    {n : ℕ} {Λ : LabeledSequent L P α} (hd : PseudoDeriv 𝒜 Leaves n Λ) :
    PseudoDeriv 𝒜 Leaves' n (Λ.mapLabel f) := by
  have hfresh_map : ∀ {Λ₁ : LabeledSequent L P α} {u : L},
      u ∉ Λ₁.labels → f u ∉ (Λ₁.mapLabel f).labels := fun hu hmem => by
    rw [LabeledSequent.labels_mapLabel] at hmem
    rcases hmem with ⟨z, hz, hfz⟩; exact hu (hf hfz ▸ hz)
  have hpath_map : ∀ {R : Multiset (RelAtom L α)} {x : ModalChar α} {a b : L},
      HasPropPath 𝒜 R x a b → HasPropPath 𝒜 (R.map (RelAtom.mapLabel f)) x (f a) (f b) :=
    fun hp => hp.mapLabel_of_mem f fun r hr => Multiset.mem_map_of_mem (RelAtom.mapLabel f) hr
  induction hd with
  | leaf h => exact .leaf (hL _ h)
  | id _ _ _ _ =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using
      PseudoDeriv.id (Leaves := Leaves') _ _ _ _
  | botL _ _ _ _ _ =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using
      PseudoDeriv.botL (Leaves := Leaves') _ _ _ _ _
  | serD hser hfresh _ ih =>
    simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def] using
      PseudoDeriv.serD hser (hfresh_map hfresh)
        (by simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def] using ih)
  | orL _ _ ih₁ ih₂ =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using PseudoDeriv.orL
      (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using ih₁)
      (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using ih₂)
  | orR₁ A₂ _ ih => exact .orR₁ A₂ ih
  | orR₂ A₁ _ ih => exact .orR₂ A₁ ih
  | andL _ ih =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using PseudoDeriv.andL
      (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using ih)
  | andR _ _ ih₁ ih₂ => exact .andR ih₁ ih₂
  | impL _ _ ih₁ ih₂ =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using PseudoDeriv.impL
      (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using ih₁)
      (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using ih₂)
  | impR _ ih =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using PseudoDeriv.impR
      (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using ih)
  | @diaL _ R Γ w₁ u₁ v₁ x A B hfresh _ ih =>
    have hf' : f u₁ ∉ (LabeledSequent.mk (R.map (RelAtom.mapLabel f))
        (⟨f w₁, A.dia x⟩ ::ₘ Γ.map (LabeledFormula.mapLabel f)) (f v₁) B).labels := by
      simpa [labeledSequent_mapLabel_def, Multiset.map_cons, labeledFormula_mapLabel_def] using
        hfresh_map hfresh
    simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def, labeledFormula_mapLabel_def] using
      PseudoDeriv.diaL hf' (by
        simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def,
          labeledFormula_mapLabel_def] using ih)
  | boxR hfresh _ ih =>
    simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def] using
      PseudoDeriv.boxR (hfresh_map hfresh)
        (by simpa [labeledSequent_mapLabel_def, relAtom_mapLabel_def] using ih)
  | propDia hpath _ ih => exact .propDia (hpath_map hpath) ih
  | propBox hpath _ ih =>
    simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using
      PseudoDeriv.propBox (hpath_map hpath)
        (by simpa [labeledSequent_mapLabel_def, labeledFormula_mapLabel_def] using ih)

/-- Dropping a disconnected relational component `R_bad` supported on a set `S` disjoint from
`R`, `Γ`, and `v₀` preserves pseudo-derivability without increasing size. -/
theorem pseudoDeriv_drop_isolated {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {Leaves : LabeledSequent L P α → Prop}
    (hLdrop : ∀ R_b R Γ v₀ A, Leaves ⟨R_b + R, Γ, v₀, A⟩ → Leaves ⟨R, Γ, v₀, A⟩) :
    ∀ {n : ℕ} {R_bad R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
      {v₀ : L} {A : Formula P α} (S : Set L),
      (∀ r ∈ R_bad, r.src ∈ S ∧ r.tgt ∈ S) → (∀ r ∈ R, r.src ∉ S ∧ r.tgt ∉ S) →
      (∀ lf ∈ Γ, lf.label ∉ S) → v₀ ∉ S →
      PseudoDeriv 𝒜 Leaves n ⟨R_bad + R, Γ, v₀, A⟩ →
      ∃ k ≤ n, PseudoDeriv 𝒜 Leaves k ⟨R, Γ, v₀, A⟩ := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R_bad R Γ v₀ A S hbad hgood hΓ hv hd
    have hpath_drop : ∀ {x : ModalChar α} {w₁ u₁ : L},
        w₁ ∉ S → HasPropPath 𝒜 (R_bad + R) x w₁ u₁ → u₁ ∉ S ∧ HasPropPath 𝒜 R x w₁ u₁ := by
      rintro x w₁ u₁ hwS ⟨π, hπG, hπL⟩
      have haux : ∀ {a b : L} (p : PropPath L α a b),
          a ∉ S → p.InGraph (propGraph (R_bad + R)) → b ∉ S ∧ p.InGraph (propGraph R) := by
        intro a b p ha hp
        induction p with
        | emp _ => exact ⟨ha, trivial⟩
        | @step a₁ m₁ b₁ y p ihp =>
          rcases hp with ⟨⟨r, hr, hre⟩, hp'⟩
          rcases Multiset.mem_add.mp hr with hrb | hrg
          · rcases hre with hre | hre <;> cases hre
            · exact False.elim (ha (hbad r hrb).1)
            · exact False.elim (ha (hbad r hrb).2)
          · have hnext : m₁ ∉ S := by
              rcases hre with hre | hre <;> cases hre
              · exact (hgood r hrg).2
              · exact (hgood r hrg).1
            rcases ihp hnext hp' with ⟨hb, hpR⟩; exact ⟨hb, ⟨⟨r, hrg, hre⟩, hpR⟩⟩
      rcases haux π hwS hπG with ⟨huS, hπR⟩; exact ⟨huS, ⟨π, hπR, hπL⟩⟩
    generalize hΛ : (LabeledSequent.mk (R_bad + R) Γ v₀ A) = Λ at hd
    cases hd with
    | leaf h => cases hΛ; exact ⟨0, Nat.zero_le _, .leaf (hLdrop R_bad R Γ v₀ A h)⟩
    | id _ _ _ _ => cases hΛ; exact ⟨0, Nat.zero_le _, .id _ _ _ _⟩
    | botL _ _ _ _ _ => cases hΛ; exact ⟨0, Nat.zero_le _, .botL _ _ _ _ _⟩
    | @serD n' _ _ w₁ u₁ _ x _ hser hfresh d =>
      cases hΛ
      have huBad : u₁ ∉ labelsRel R_bad := fun hu => hfresh (Or.inl (Or.inl (by simp [hu])))
      have huR : u₁ ∉ labelsRel R := fun hu => hfresh (Or.inl (Or.inl (by simp [hu])))
      have huΓ : u₁ ∉ labelsCtx Γ := fun hu => hfresh (Or.inl (Or.inr hu))
      have huv : u₁ ≠ v₀ := fun hu => hfresh (Or.inr (by simp [hu]))
      by_cases hwS : w₁ ∈ S
      · rw [← Multiset.cons_add] at d
        rcases ih n' (Nat.lt_succ_self _) (insert u₁ S)
            (fun r hr => (Multiset.mem_cons.mp hr).elim (fun h => h ▸ ⟨Or.inr hwS, Or.inl rfl⟩)
              (fun hr' => ⟨Or.inr (hbad r hr').1, Or.inr (hbad r hr').2⟩))
            (fun r hr => ⟨fun h => h.elim (fun h => huR ⟨r, hr, Or.inl h.symm⟩) (hgood r hr).1,
              fun h => h.elim (fun h => huR ⟨r, hr, Or.inr h.symm⟩) (hgood r hr).2⟩)
            (fun lf hlf h => h.elim (fun h => huΓ ⟨lf, hlf, h.symm⟩) (hΓ lf hlf))
            (fun h => h.elim (fun h => huv h.symm) hv) d with ⟨k, hk, dk⟩
        exact ⟨k, le_trans hk (Nat.le_succ _), dk⟩
      · let S' : Set L := S \ {u₁}
        rw [← Multiset.add_cons] at d
        rcases ih n' (Nat.lt_succ_self _) S'
            (fun r hr => ⟨⟨(hbad r hr).1, fun h => huBad ⟨r, hr, Or.inl h.symm⟩⟩,
              ⟨(hbad r hr).2, fun h => huBad ⟨r, hr, Or.inr h.symm⟩⟩⟩)
            (fun r hr => (Multiset.mem_cons.mp hr).elim
              (fun h => by subst h; exact ⟨fun hS => hwS hS.1, fun hS => hS.2 rfl⟩)
              (fun hr' => ⟨fun hS => (hgood r hr').1 hS.1, fun hS => (hgood r hr').2 hS.1⟩))
            (fun lf hlf hS => hΓ lf hlf hS.1) (fun hS => hv hS.1) d with ⟨k, hk, dk⟩
        exact ⟨k + 1, Nat.succ_le_succ hk, .serD hser
          (fun h => h.elim (fun h => h.elim huR huΓ)
            (fun h => huv (Set.mem_singleton_iff.mp h))) dk⟩
    | @orL n₁ n₂ _ Γ₀ w₁ _ A₀ B₀ _ d₁ d₂ =>
      cases hΛ
      have hwS : w₁ ∉ S := hΓ ⟨w₁, A₀.or B₀⟩ (Multiset.mem_cons_self _ _)
      have hΓ₀ : ∀ lf ∈ Γ₀, lf.label ∉ S := fun lf h => hΓ lf (Multiset.mem_cons_of_mem h)
      rcases ih n₁ (by omega) S hbad hgood
          (fun lf h => (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ hwS) (hΓ₀ lf)) hv d₁ with
        ⟨k₁, hk₁, dk₁⟩
      rcases ih n₂ (by omega) S hbad hgood
          (fun lf h => (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ hwS) (hΓ₀ lf)) hv d₂ with
        ⟨k₂, hk₂, dk₂⟩
      exact ⟨k₁ + k₂ + 1, by omega, .orL dk₁ dk₂⟩
    | @orR₁ n' _ _ _ _ A₂ d =>
      cases hΛ; rcases ih n' (Nat.lt_succ_self _) S hbad hgood hΓ hv d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .orR₁ A₂ dk⟩
    | @orR₂ n' _ _ _ A₁ _ d =>
      cases hΛ; rcases ih n' (Nat.lt_succ_self _) S hbad hgood hΓ hv d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .orR₂ A₁ dk⟩
    | @andL n' _ Γ₀ w₁ _ A₀ B₀ _ d =>
      cases hΛ
      have hwS : w₁ ∉ S := hΓ ⟨w₁, A₀.and B₀⟩ (Multiset.mem_cons_self _ _)
      have hΓ₀ : ∀ lf ∈ Γ₀, lf.label ∉ S := fun lf h => hΓ lf (Multiset.mem_cons_of_mem h)
      rcases ih n' (Nat.lt_succ_self _) S hbad hgood
          (fun lf h => (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ hwS) fun h =>
            (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ hwS) (hΓ₀ lf)) hv d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .andL dk⟩
    | @andR n₁ n₂ _ _ _ _ _ d₁ d₂ =>
      cases hΛ
      rcases ih n₁ (by omega) S hbad hgood hΓ hv d₁ with ⟨k₁, hk₁, dk₁⟩
      rcases ih n₂ (by omega) S hbad hgood hΓ hv d₂ with ⟨k₂, hk₂, dk₂⟩
      exact ⟨k₁ + k₂ + 1, by omega, .andR dk₁ dk₂⟩
    | @impL n₁ n₂ _ Γ₀ w₁ _ A₀ B₀ _ d₁ d₂ =>
      cases hΛ
      have hwS : w₁ ∉ S := hΓ ⟨w₁, A₀.imp B₀⟩ (Multiset.mem_cons_self _ _)
      have hΓ₀ : ∀ lf ∈ Γ₀, lf.label ∉ S := fun lf h => hΓ lf (Multiset.mem_cons_of_mem h)
      rcases ih n₁ (by omega) S hbad hgood hΓ hwS d₁ with ⟨k₁, hk₁, dk₁⟩
      rcases ih n₂ (by omega) S hbad hgood
          (fun lf h => (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ hwS) (hΓ₀ lf)) hv d₂ with
        ⟨k₂, hk₂, dk₂⟩
      exact ⟨k₁ + k₂ + 1, by omega, .impL dk₁ dk₂⟩
    | @impR n' _ _ _ _ _ d =>
      cases hΛ
      rcases ih n' (Nat.lt_succ_self _) S hbad hgood
          (fun lf h => (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ hv) (hΓ lf)) hv d with
        ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .impR dk⟩
    | @diaL n' _ Γ₀ w₁ u₁ _ x A₀ _ hfresh d =>
      cases hΛ
      have hwS : w₁ ∉ S := hΓ ⟨w₁, A₀.dia x⟩ (Multiset.mem_cons_self _ _)
      have huBad : u₁ ∉ labelsRel R_bad := fun hu => hfresh (Or.inl (Or.inl (by simp [hu])))
      have huR : u₁ ∉ labelsRel R := fun hu => hfresh (Or.inl (Or.inl (by simp [hu])))
      have huΓ : u₁ ∉ labelsCtx (⟨w₁, A₀.dia x⟩ ::ₘ Γ₀) := fun hu => hfresh (Or.inl (Or.inr hu))
      have huv : u₁ ≠ v₀ := fun hu => hfresh (Or.inr (by simp [hu]))
      let S' : Set L := S \ {u₁}
      rw [← Multiset.add_cons] at d
      rcases ih n' (Nat.lt_succ_self _) S'
          (fun r hr => ⟨⟨(hbad r hr).1, fun h => huBad ⟨r, hr, Or.inl h.symm⟩⟩,
            ⟨(hbad r hr).2, fun h => huBad ⟨r, hr, Or.inr h.symm⟩⟩⟩)
          (fun r hr => (Multiset.mem_cons.mp hr).elim
            (fun h => by subst h; exact ⟨fun hS => hwS hS.1, fun hS => hS.2 rfl⟩)
            (fun hr' => ⟨fun hS => (hgood r hr').1 hS.1, fun hS => (hgood r hr').2 hS.1⟩))
          (fun lf hlf => (Multiset.mem_cons.mp hlf).elim
            (fun h => by subst h; exact fun hS => hS.2 rfl)
            (fun hlf' hS => hΓ lf (Multiset.mem_cons_of_mem hlf') hS.1))
          (fun hS => hv hS.1) d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .diaL
        (fun h => h.elim (fun h => h.elim huR huΓ) (fun h => huv (Set.mem_singleton_iff.mp h))) dk⟩
    | @boxR n' _ _ w₁ u₁ x _ hfresh d =>
      cases hΛ
      have huBad : u₁ ∉ labelsRel R_bad := fun hu => hfresh (Or.inl (Or.inl (by simp [hu])))
      have huR : u₁ ∉ labelsRel R := fun hu => hfresh (Or.inl (Or.inl (by simp [hu])))
      have huΓ : u₁ ∉ labelsCtx Γ := fun hu => hfresh (Or.inl (Or.inr hu))
      have huw : u₁ ≠ v₀ := fun hu => hfresh (Or.inr (by simp [hu]))
      let S' : Set L := S \ {u₁}
      rw [← Multiset.add_cons] at d
      rcases ih n' (Nat.lt_succ_self _) S'
          (fun r hr => ⟨⟨(hbad r hr).1, fun h => huBad ⟨r, hr, Or.inl h.symm⟩⟩,
            ⟨(hbad r hr).2, fun h => huBad ⟨r, hr, Or.inr h.symm⟩⟩⟩)
          (fun r hr => (Multiset.mem_cons.mp hr).elim
            (fun h => by subst h; exact ⟨fun hS => hv hS.1, fun hS => hS.2 rfl⟩)
            (fun hr' => ⟨fun hS => (hgood r hr').1 hS.1, fun hS => (hgood r hr').2 hS.1⟩))
          (fun lf hlf hS => hΓ lf hlf hS.1) (fun hS => hS.2 rfl) d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .boxR
        (fun h => h.elim (fun h => h.elim huR huΓ) (fun h => huw (Set.mem_singleton_iff.mp h))) dk⟩
    | @propDia n' _ _ w₁ u₁ x _ hp d =>
      cases hΛ
      rcases hpath_drop hv hp with ⟨huS, hpR⟩
      rcases ih n' (Nat.lt_succ_self _) S hbad hgood hΓ huS d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .propDia hpR dk⟩
    | @propBox n' _ Γ₀ w₁ u₁ _ x A₀ _ hp d =>
      cases hΛ
      have hwS : w₁ ∉ S := hΓ ⟨w₁, A₀.box x⟩ (Multiset.mem_cons_self _ _)
      rcases hpath_drop hwS hp with ⟨huS, hpR⟩
      rcases ih n' (Nat.lt_succ_self _) S hbad hgood
          (fun lf h => (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ hwS) fun h =>
            (Multiset.mem_cons.mp h).elim (fun h' => h' ▸ huS)
              (fun h' => hΓ lf (Multiset.mem_cons_of_mem h'))) hv d with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .propBox hpR dk⟩

end Papers.arxiv_2210_17139
