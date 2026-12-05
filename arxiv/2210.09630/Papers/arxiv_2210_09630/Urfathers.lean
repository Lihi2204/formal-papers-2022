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

public import Mathlib.SetTheory.Cardinal.Order
public import Papers.arxiv_2210_09630.Saturation

/-!
# Two-Dimensional Hybrid Product Logic: Right Nominals, Branch Similarity, and Urfathers

This module develops right nominals, branch similarity relations, and repaired urfathers for
two-dimensional hybrid product calculi:
- Right-nominal predicates (`Papers.«arxiv-2210.09630».HplFormula.IsRightNom1`,
  `Papers.«arxiv-2210.09630».HplFormula.IsRightNom2`), root-formula containment of right nominals
  (`Lemma 5.5`, `Papers.«arxiv-2210.09630».HplFormula.isRightNom1_mem_root_noms1`,
  `Papers.«arxiv-2210.09630».HplFormula.isRightNom2_mem_root_noms2`), and branch similarity
  relations (`Papers.«arxiv-2210.09630».HplFormula.branchSim1`,
  `Papers.«arxiv-2210.09630».HplFormula.branchSim2`).
- Repaired `Lemma 5.7` (`\label{lemsim}`): `branchSim1` and `branchSim2` are reflexive on right
  nominals and symmetric/transitive when the left endpoint is a right nominal, yielding full
  `Equivalence` relations on right-nominal subtypes
  (`Papers.«arxiv-2210.09630».HplFormula.branchSim1Right`,
  `Papers.«arxiv-2210.09630».HplFormula.branchSim2Right`).
- Repaired `Definition 5.9` urfathers (`Papers.«arxiv-2210.09630».HplFormula.urSet1`,
  `Papers.«arxiv-2210.09630».HplFormula.urSet2`,
  `Papers.«arxiv-2210.09630».HplFormula.urfather1`,
  `Papers.«arxiv-2210.09630».HplFormula.urfather2`) via `WellOrderingRel` minimization,
  `Proposition 5.10` (`Papers.«arxiv-2210.09630».HplFormula.urSet1_eq_equivClass_of_mem`,
  `Papers.«arxiv-2210.09630».HplFormula.urSet2_eq_equivClass_of_mem`), and `Lemma 5.11`
  (`Papers.«arxiv-2210.09630».HplFormula.entrySetHasFormula_at1_urfather1_self`,
  `Papers.«arxiv-2210.09630».HplFormula.urfather1_eq_of_mem`,
  `Papers.«arxiv-2210.09630».HplFormula.urfather1_idem`,
  `Papers.«arxiv-2210.09630».HplFormula.mem_urfather_at1_at2`,
  `Papers.«arxiv-2210.09630».HplFormula.urfather1_mem_branchSetNoms1`, and second-dimension
  counterparts).

## Main declarations

- `Papers.«arxiv-2210.09630».HplFormula.IsRightNom1`,
  `Papers.«arxiv-2210.09630».HplFormula.IsRightNom2`,
  `Papers.«arxiv-2210.09630».HplFormula.isRightNom1_mem_root_noms1`,
  `Papers.«arxiv-2210.09630».HplFormula.isRightNom2_mem_root_noms2`,
  `Papers.«arxiv-2210.09630».HplFormula.branchSim1`,
  `Papers.«arxiv-2210.09630».HplFormula.branchSim2`,
  `Papers.«arxiv-2210.09630».HplFormula.branchSim1Right`,
  `Papers.«arxiv-2210.09630».HplFormula.branchSim2Right`.
- `Papers.«arxiv-2210.09630».HplFormula.equivalence_branchSim1Right`,
  `Papers.«arxiv-2210.09630».HplFormula.equivalence_branchSim2Right`.
- `Papers.«arxiv-2210.09630».HplFormula.urSet1`,
  `Papers.«arxiv-2210.09630».HplFormula.urSet2`,
  `Papers.«arxiv-2210.09630».HplFormula.urfather1`,
  `Papers.«arxiv-2210.09630».HplFormula.urfather2`.
- `Papers.«arxiv-2210.09630».HplFormula.urSet1_eq_equivClass_of_mem`,
  `Papers.«arxiv-2210.09630».HplFormula.urSet2_eq_equivClass_of_mem`,
  `Papers.«arxiv-2210.09630».HplFormula.entrySetHasFormula_at1_urfather1_self`,
  `Papers.«arxiv-2210.09630».HplFormula.entrySetHasFormula_at2_urfather2_self`,
  `Papers.«arxiv-2210.09630».HplFormula.urfather1_eq_of_mem`,
  `Papers.«arxiv-2210.09630».HplFormula.urfather2_eq_of_mem`,
  `Papers.«arxiv-2210.09630».HplFormula.urfather1_idem`,
  `Papers.«arxiv-2210.09630».HplFormula.urfather2_idem`,
  `Papers.«arxiv-2210.09630».HplFormula.mem_urfather_at1_at2_isAcc_false`,
  `Papers.«arxiv-2210.09630».HplFormula.mem_urfather_at1_at2`,
  `Papers.«arxiv-2210.09630».HplFormula.urfather1_mem_branchSetNoms1`,
  `Papers.«arxiv-2210.09630».HplFormula.urfather2_mem_branchSetNoms2`.

## Source correspondence

- `main.tex` (Lemma 5.5):
  `Papers.«arxiv-2210.09630».HplFormula.isRightNom1_mem_root_noms1`,
  `Papers.«arxiv-2210.09630».HplFormula.isRightNom2_mem_root_noms2`.
- `main.tex` (`\label{defsim}`, `\label{lemsim}`, `\label{defur}`,
  Proposition 5.10, `\label{lemurpro}`): `Papers.«arxiv-2210.09630».HplFormula.branchSim1Right`,
  `Papers.«arxiv-2210.09630».HplFormula.branchSim2Right`,
  `Papers.«arxiv-2210.09630».HplFormula.urfather1`,
  `Papers.«arxiv-2210.09630».HplFormula.urfather2`, and their properties.

## Formalization notes

1. In `main.tex` (`\label{lemsim}`, Lemma 5.7), $\sim_\Theta^1$
   and $\sim_\Theta^2$ are stated to be equivalence relations on all of $\mathbf{Nom}_1$ and
   $\mathbf{Nom}_2$, respectively, whereas reflexivity fails on non-right nominals (and symmetry
   and transitivity also fail when the left nominal is not a right nominal, e.g., when `@_i j`
   holds for a non-right root nominal `i`). They form genuine equivalence relations on the
   right-nominal subtypes (`Papers.«arxiv-2210.09630».HplFormula.branchSim1Right`,
   `Papers.«arxiv-2210.09630».HplFormula.branchSim2Right`), matching Definition 5.6
   (`\label{defsim}`).
2. In `main.tex` (`\label{defur}`, Definition 5.9), $u_\Theta(s)$
   is written as $\min([j]_\Theta^k)$ for $@_s j \in \Theta$. Defining `urSet1 S s` directly as
   `{ k | ∃ j, EntrySetHasFormula S (.at1 s (.nom1 j)) ∧ EntrySetHasFormula S (.at1 j (.nom1 k)) }`
   (and similarly `urSet2 S a`) and taking the `WellOrderingRel` minimum when nonempty yields
   unconditional idempotence and congruence on any saturated `S` while agreeing with
   `min([j]_S^k)` whenever `@_s j ∈ S` (`Proposition 5.10`).
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2210_09630

namespace HplFormula

section RightNominalsAndUrfathers

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- First-dimension right nominal predicate: `i` appears on the right of some `@_t i` in `S`. -/
def IsRightNom1 (S : Set (TabEntry P N₁ N₂)) (i : N₁) : Prop :=
  ∃ t : N₁, EntrySetHasFormula S (.at1 t (.nom1 i))

/-- Definitional expansion of `IsRightNom1`. -/
lemma isRightNom1_def (S : Set (TabEntry P N₁ N₂)) (i : N₁) :
    IsRightNom1 S i = (∃ t : N₁, EntrySetHasFormula S (.at1 t (.nom1 i))) := rfl

/-- Membership characterization for `IsRightNom1`. -/
@[simp, grind =]
theorem isRightNom1_iff {S : Set (TabEntry P N₁ N₂)} {i : N₁} :
    IsRightNom1 S i ↔ ∃ t : N₁, EntrySetHasFormula S (.at1 t (.nom1 i)) := Iff.rfl

/-- Second-dimension right nominal predicate: `a` appears on the right of some `@_b a` in `S`. -/
def IsRightNom2 (S : Set (TabEntry P N₁ N₂)) (a : N₂) : Prop :=
  ∃ b : N₂, EntrySetHasFormula S (.at2 b (.nom2 a))

/-- Definitional expansion of `IsRightNom2`. -/
lemma isRightNom2_def (S : Set (TabEntry P N₁ N₂)) (a : N₂) :
    IsRightNom2 S a = (∃ b : N₂, EntrySetHasFormula S (.at2 b (.nom2 a))) := rfl

/-- Membership characterization for `IsRightNom2`. -/
@[simp, grind =]
theorem isRightNom2_iff {S : Set (TabEntry P N₁ N₂)} {a : N₂} :
    IsRightNom2 S a ↔ ∃ b : N₂, EntrySetHasFormula S (.at2 b (.nom2 a)) := Iff.rfl

/-- Every first-dimension right nominal occurring on a branch of a derivation tableau rooted at
`@_i₀ @_a₀ r` occurs in `r`. -/
theorem isRightNom1_mem_root_noms1 {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂}
    {r : HplFormula P N₁ N₂} {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T) {b : BranchPath} {i : N₁}
    (hi : IsRightNom1 (BranchSet T b) i) : i ∈ r.noms1 :=
  let ⟨_, ht⟩ := hi
  mem_noms1_of_entrySetHasFormula_at1_nom1 hT ht

/-- Every second-dimension right nominal occurring on a branch of a derivation tableau rooted at
`@_i₀ @_a₀ r` occurs in `r`. -/
theorem isRightNom2_mem_root_noms2 {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂}
    {r : HplFormula P N₁ N₂} {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T) {b : BranchPath} {a : N₂}
    (ha : IsRightNom2 (BranchSet T b) a) : a ∈ r.noms2 :=
  let ⟨_, hb⟩ := ha
  mem_noms2_of_entrySetHasFormula_at2_nom2 hT hb

/-- First-dimension branch similarity relation `i ~_S^1 j` holding iff `@_i j ∈ S`. -/
def branchSim1 (S : Set (TabEntry P N₁ N₂)) (i j : N₁) : Prop :=
  EntrySetHasFormula S (.at1 i (.nom1 j))

/-- Definitional expansion of `branchSim1`. -/
lemma branchSim1_def (S : Set (TabEntry P N₁ N₂)) (i j : N₁) :
    branchSim1 S i j = EntrySetHasFormula S (.at1 i (.nom1 j)) := rfl

/-- Characterization of `branchSim1`. -/
@[simp, grind =]
theorem branchSim1_iff {S : Set (TabEntry P N₁ N₂)} {i j : N₁} :
    branchSim1 S i j ↔ EntrySetHasFormula S (.at1 i (.nom1 j)) := Iff.rfl

/-- Second-dimension branch similarity relation `a ~_S^2 b` holding iff `@_a b ∈ S`. -/
def branchSim2 (S : Set (TabEntry P N₁ N₂)) (a b : N₂) : Prop :=
  EntrySetHasFormula S (.at2 a (.nom2 b))

/-- Definitional expansion of `branchSim2`. -/
lemma branchSim2_def (S : Set (TabEntry P N₁ N₂)) (a b : N₂) :
    branchSim2 S a b = EntrySetHasFormula S (.at2 a (.nom2 b)) := rfl

/-- Characterization of `branchSim2`. -/
@[simp, grind =]
theorem branchSim2_iff {S : Set (TabEntry P N₁ N₂)} {a b : N₂} :
    branchSim2 S a b ↔ EntrySetHasFormula S (.at2 a (.nom2 b)) := Iff.rfl

/-- Restriction of `branchSim1 S` to first-dimension right nominals of `S`. -/
def branchSim1Right (S : Set (TabEntry P N₁ N₂))
    (x y : { i : N₁ // IsRightNom1 S i }) : Prop := branchSim1 S x.1 y.1

/-- Definitional expansion of `branchSim1Right`. -/
lemma branchSim1Right_def (S : Set (TabEntry P N₁ N₂))
    (x y : { i : N₁ // IsRightNom1 S i }) : branchSim1Right S x y = branchSim1 S x.1 y.1 := rfl

/-- Characterization of `branchSim1Right`. -/
@[simp, grind =]
theorem branchSim1Right_iff {S : Set (TabEntry P N₁ N₂)}
    {x y : { i : N₁ // IsRightNom1 S i }} : branchSim1Right S x y ↔ branchSim1 S x.1 y.1 := Iff.rfl

/-- Restriction of `branchSim2 S` to second-dimension right nominals of `S`. -/
def branchSim2Right (S : Set (TabEntry P N₁ N₂))
    (x y : { a : N₂ // IsRightNom2 S a }) : Prop := branchSim2 S x.1 y.1

/-- Definitional expansion of `branchSim2Right`. -/
lemma branchSim2Right_def (S : Set (TabEntry P N₁ N₂))
    (x y : { a : N₂ // IsRightNom2 S a }) : branchSim2Right S x y = branchSim2 S x.1 y.1 := rfl

/-- Characterization of `branchSim2Right`. -/
@[simp, grind =]
theorem branchSim2Right_iff {S : Set (TabEntry P N₁ N₂)}
    {x y : { a : N₂ // IsRightNom2 S a }} : branchSim2Right S x y ↔ branchSim2 S x.1 y.1 := Iff.rfl

/-- On a saturated entry set `S`, `branchSim1 S` is reflexive on right nominals. -/
theorem branchSim1_refl_of_isRightNom1 {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}
    (hsat : IsSaturated c S) {i : N₁} (hi : IsRightNom1 S i) : branchSim1 S i i :=
  let ⟨_, ht⟩ := hi; ⟨false, hsat.id1' (isNom1Lit_iff.mpr (Or.inl ⟨i, rfl⟩)) ht ht⟩

/-- On a saturated entry set `S`, `branchSim2 S` is reflexive on right nominals. -/
theorem branchSim2_refl_of_isRightNom2 {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}
    (hsat : IsSaturated c S) {a : N₂} (ha : IsRightNom2 S a) : branchSim2 S a a :=
  let ⟨_, hb⟩ := ha; ⟨false, hsat.id2' (isNom2Lit_iff.mpr (Or.inl ⟨a, rfl⟩)) hb hb⟩

/-- On a saturated entry set `S`, `branchSim1 S` is symmetric when the left nominal is a right
nominal. -/
theorem branchSim1_symm_of_isRightNom1 {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}
    (hsat : IsSaturated c S) {i j : N₁} (hi : IsRightNom1 S i) (hij : branchSim1 S i j) :
    branchSim1 S j i :=
  ⟨false, hsat.id1' (isNom1Lit_iff.mpr (Or.inl ⟨i, rfl⟩))
    (branchSim1_refl_of_isRightNom1 hsat hi) hij⟩

/-- On a saturated entry set `S`, `branchSim2 S` is symmetric when the left nominal is a right
nominal. -/
theorem branchSim2_symm_of_isRightNom2 {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}
    (hsat : IsSaturated c S) {a b : N₂} (ha : IsRightNom2 S a) (hab : branchSim2 S a b) :
    branchSim2 S b a :=
  ⟨false, hsat.id2' (isNom2Lit_iff.mpr (Or.inl ⟨a, rfl⟩))
    (branchSim2_refl_of_isRightNom2 hsat ha) hab⟩

/-- On a saturated entry set `S`, `branchSim1 S` is transitive when the left nominal is a right
nominal. -/
theorem branchSim1_trans_of_isRightNom1 {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}
    (hsat : IsSaturated c S) {i j k : N₁} (hi : IsRightNom1 S i)
    (hij : branchSim1 S i j) (hjk : branchSim1 S j k) : branchSim1 S i k :=
  ⟨false, hsat.id1' (isNom1Lit_iff.mpr (Or.inl ⟨k, rfl⟩)) hjk
    (branchSim1_symm_of_isRightNom1 hsat hi hij)⟩

/-- On a saturated entry set `S`, `branchSim2 S` is transitive when the left nominal is a right
nominal. -/
theorem branchSim2_trans_of_isRightNom2 {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}
    (hsat : IsSaturated c S) {a b d : N₂} (ha : IsRightNom2 S a)
    (hab : branchSim2 S a b) (hbd : branchSim2 S b d) : branchSim2 S a d :=
  ⟨false, hsat.id2' (isNom2Lit_iff.mpr (Or.inl ⟨d, rfl⟩)) hbd
    (branchSim2_symm_of_isRightNom2 hsat ha hab)⟩

/-- On a saturated entry set `S`, `branchSim1Right S` is an equivalence relation on right
nominals. -/
theorem equivalence_branchSim1Right {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}
    (hsat : IsSaturated c S) : Equivalence (branchSim1Right S) where
  refl x := branchSim1_refl_of_isRightNom1 hsat x.2
  symm {x _} h := branchSim1_symm_of_isRightNom1 hsat x.2 h
  trans {x _ _} h₁ h₂ := branchSim1_trans_of_isRightNom1 hsat x.2 h₁ h₂

/-- On a saturated entry set `S`, `branchSim2Right S` is an equivalence relation on right
nominals. -/
theorem equivalence_branchSim2Right {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}
    (hsat : IsSaturated c S) : Equivalence (branchSim2Right S) where
  refl x := branchSim2_refl_of_isRightNom2 hsat x.2
  symm {x _} h := branchSim2_symm_of_isRightNom2 hsat x.2 h
  trans {x _ _} h₁ h₂ := branchSim2_trans_of_isRightNom2 hsat x.2 h₁ h₂

/-- Repaired urfather candidate set for `s : N₁` in `S`. -/
def urSet1 (S : Set (TabEntry P N₁ N₂)) (s : N₁) : Set N₁ :=
  { k | ∃ j, EntrySetHasFormula S (.at1 s (.nom1 j)) ∧ EntrySetHasFormula S (.at1 j (.nom1 k)) }

/-- Definitional expansion of `urSet1`. -/
lemma urSet1_def (S : Set (TabEntry P N₁ N₂)) (s : N₁) :
    urSet1 S s = { k | ∃ j, EntrySetHasFormula S (.at1 s (.nom1 j)) ∧
      EntrySetHasFormula S (.at1 j (.nom1 k)) } := rfl

/-- Membership characterization for `urSet1`. -/
@[simp, grind =]
theorem mem_urSet1 {S : Set (TabEntry P N₁ N₂)} {s k : N₁} :
    k ∈ urSet1 S s ↔
      ∃ j, EntrySetHasFormula S (.at1 s (.nom1 j)) ∧ EntrySetHasFormula S (.at1 j (.nom1 k)) :=
  Iff.rfl

/-- Repaired urfather candidate set for `a : N₂` in `S`. -/
def urSet2 (S : Set (TabEntry P N₁ N₂)) (a : N₂) : Set N₂ :=
  { c' | ∃ b, EntrySetHasFormula S (.at2 a (.nom2 b)) ∧ EntrySetHasFormula S (.at2 b (.nom2 c')) }

/-- Definitional expansion of `urSet2`. -/
lemma urSet2_def (S : Set (TabEntry P N₁ N₂)) (a : N₂) :
    urSet2 S a = { c' | ∃ b, EntrySetHasFormula S (.at2 a (.nom2 b)) ∧
      EntrySetHasFormula S (.at2 b (.nom2 c')) } := rfl

/-- Membership characterization for `urSet2`. -/
@[simp, grind =]
theorem mem_urSet2 {S : Set (TabEntry P N₁ N₂)} {a c' : N₂} :
    c' ∈ urSet2 S a ↔
      ∃ b, EntrySetHasFormula S (.at2 a (.nom2 b)) ∧ EntrySetHasFormula S (.at2 b (.nom2 c')) :=
  Iff.rfl

/-- First-dimension urfather `u_S(s)`, selecting the `WellOrderingRel` minimum of `urSet1 S s`
when nonempty and `s` otherwise. -/
noncomputable def urfather1 (S : Set (TabEntry P N₁ N₂)) (s : N₁) : N₁ := by
  classical
  exact if h : (urSet1 S s).Nonempty then
    (WellOrderingRel.isWellOrder (α := N₁)).wf.min (urSet1 S s) h
  else s

/-- Definitional expansion of `urfather1`. -/
lemma urfather1_def (S : Set (TabEntry P N₁ N₂)) (s : N₁) :
    urfather1 S s = by
      classical
      exact if h : (urSet1 S s).Nonempty then
        (WellOrderingRel.isWellOrder (α := N₁)).wf.min (urSet1 S s) h
      else s := rfl

/-- Evaluation of `urfather1` when `urSet1 S s` is nonempty. -/
theorem urfather1_eq_min {S : Set (TabEntry P N₁ N₂)} {s : N₁} (h : (urSet1 S s).Nonempty) :
    urfather1 S s = (WellOrderingRel.isWellOrder (α := N₁)).wf.min (urSet1 S s) h := by
  classical
  rw [urfather1_def]; split_ifs; rfl

/-- Evaluation of `urfather1` when `urSet1 S s` is empty. -/
theorem urfather1_eq_self {S : Set (TabEntry P N₁ N₂)} {s : N₁} (h : ¬ (urSet1 S s).Nonempty) :
    urfather1 S s = s := by
  classical
  rw [urfather1_def]; split_ifs; rfl

/-- Whenever `urSet1 S s` is nonempty, `urfather1 S s ∈ urSet1 S s`. -/
theorem urfather1_mem_urSet1 {S : Set (TabEntry P N₁ N₂)} {s : N₁} (h : (urSet1 S s).Nonempty) :
    urfather1 S s ∈ urSet1 S s := by
  rw [urfather1_eq_min h]
  exact (WellOrderingRel.isWellOrder (α := N₁)).wf.min_mem (urSet1 S s) h

/-- Second-dimension urfather `u_S(a)`, selecting the `WellOrderingRel` minimum of `urSet2 S a`
when nonempty and `a` otherwise. -/
noncomputable def urfather2 (S : Set (TabEntry P N₁ N₂)) (a : N₂) : N₂ := by
  classical
  exact if h : (urSet2 S a).Nonempty then
    (WellOrderingRel.isWellOrder (α := N₂)).wf.min (urSet2 S a) h
  else a

/-- Definitional expansion of `urfather2`. -/
lemma urfather2_def (S : Set (TabEntry P N₁ N₂)) (a : N₂) :
    urfather2 S a = by
      classical
      exact if h : (urSet2 S a).Nonempty then
        (WellOrderingRel.isWellOrder (α := N₂)).wf.min (urSet2 S a) h
      else a := rfl

/-- Evaluation of `urfather2` when `urSet2 S a` is nonempty. -/
theorem urfather2_eq_min {S : Set (TabEntry P N₁ N₂)} {a : N₂} (h : (urSet2 S a).Nonempty) :
    urfather2 S a = (WellOrderingRel.isWellOrder (α := N₂)).wf.min (urSet2 S a) h := by
  classical
  rw [urfather2_def]; split_ifs; rfl

/-- Evaluation of `urfather2` when `urSet2 S a` is empty. -/
theorem urfather2_eq_self {S : Set (TabEntry P N₁ N₂)} {a : N₂} (h : ¬ (urSet2 S a).Nonempty) :
    urfather2 S a = a := by
  classical
  rw [urfather2_def]; split_ifs; rfl

/-- Whenever `urSet2 S a` is nonempty, `urfather2 S a ∈ urSet2 S a`. -/
theorem urfather2_mem_urSet2 {S : Set (TabEntry P N₁ N₂)} {a : N₂} (h : (urSet2 S a).Nonempty) :
    urfather2 S a ∈ urSet2 S a := by
  rw [urfather2_eq_min h]
  exact (WellOrderingRel.isWellOrder (α := N₂)).wf.min_mem (urSet2 S a) h

/-- Equivalence-class characterization of `urSet1 S s`: on saturated `S`, `@_s j ∈ S` implies
`urSet1 S s = { k | branchSim1 S j k }`. -/
theorem urSet1_eq_equivClass_of_mem {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}
    (hsat : IsSaturated c S) {s j : N₁} (hj : EntrySetHasFormula S (.at1 s (.nom1 j))) :
    urSet1 S s = { k | branchSim1 S j k } := by
  ext k
  simp only [mem_urSet1, Set.mem_ofPred_eq, branchSim1_iff]
  exact ⟨fun ⟨_, hsj', hj'k⟩ ↦ branchSim1_trans_of_isRightNom1 hsat ⟨s, hj⟩
    ⟨false, hsat.id1' (isNom1Lit_iff.mpr (Or.inl ⟨_, rfl⟩)) hsj' hj⟩ hj'k, fun hjk ↦ ⟨j, hj, hjk⟩⟩

/-- Whenever `@_s j ∈ S`, `urfather1 S s` equals the `WellOrderingRel` minimum of
`{ k | branchSim1 S j k }`. -/
theorem urfather1_eq_min_of_mem {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}
    (hsat : IsSaturated c S) {s j : N₁} (hj : EntrySetHasFormula S (.at1 s (.nom1 j))) :
    urfather1 S s = (WellOrderingRel.isWellOrder (α := N₁)).wf.min { k | branchSim1 S j k }
      ⟨j, branchSim1_refl_of_isRightNom1 hsat ⟨s, hj⟩⟩ := by
  have heq := urSet1_eq_equivClass_of_mem hsat hj
  rw [urfather1_eq_min (by rw [heq]; exact ⟨j, branchSim1_refl_of_isRightNom1 hsat ⟨s, hj⟩⟩)]
  congr 1

/-- Equivalence-class characterization of `urSet2 S a`: on saturated `S`, `@_a b ∈ S` implies
`urSet2 S a = { c' | branchSim2 S b c' }`. -/
theorem urSet2_eq_equivClass_of_mem {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}
    (hsat : IsSaturated c S) {a b : N₂} (hb : EntrySetHasFormula S (.at2 a (.nom2 b))) :
    urSet2 S a = { c' | branchSim2 S b c' } := by
  ext c'
  simp only [mem_urSet2, Set.mem_ofPred_eq, branchSim2_iff]
  exact ⟨fun ⟨_, hab', hb'c⟩ ↦ branchSim2_trans_of_isRightNom2 hsat ⟨a, hb⟩
    ⟨false, hsat.id2' (isNom2Lit_iff.mpr (Or.inl ⟨_, rfl⟩)) hab' hb⟩ hb'c, fun hbc ↦ ⟨b, hb, hbc⟩⟩

/-- Whenever `@_a b ∈ S`, `urfather2 S a` equals the `WellOrderingRel` minimum of
`{ c' | branchSim2 S b c' }`. -/
theorem urfather2_eq_min_of_mem {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}
    (hsat : IsSaturated c S) {a b : N₂} (hb : EntrySetHasFormula S (.at2 a (.nom2 b))) :
    urfather2 S a = (WellOrderingRel.isWellOrder (α := N₂)).wf.min { c' | branchSim2 S b c' }
      ⟨b, branchSim2_refl_of_isRightNom2 hsat ⟨a, hb⟩⟩ := by
  have heq := urSet2_eq_equivClass_of_mem hsat hb
  rw [urfather2_eq_min (by rw [heq]; exact ⟨b, branchSim2_refl_of_isRightNom2 hsat ⟨a, hb⟩⟩)]
  congr 1

/-- Right-nominal urfather identity: for any saturated `S` and first-dimension right nominal `i`,
`@_{u_S(i)} i` occurs in `S`. -/
theorem entrySetHasFormula_at1_urfather1_self {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}
    (hsat : IsSaturated c S) {i : N₁} (hi : IsRightNom1 S i) :
    EntrySetHasFormula S (.at1 (urfather1 S i) (.nom1 i)) := by
  have hii := branchSim1_refl_of_isRightNom1 hsat hi
  obtain ⟨_, hij, hju⟩ := mem_urSet1.mp (urfather1_mem_urSet1 ⟨i, i, hii, hii⟩)
  exact branchSim1_symm_of_isRightNom1 hsat hi (branchSim1_trans_of_isRightNom1 hsat hi hij hju)

/-- Right-nominal urfather identity: for any saturated `S` and second-dimension right nominal `a`,
`@_{u_S(a)} a` occurs in `S`. -/
theorem entrySetHasFormula_at2_urfather2_self {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}
    (hsat : IsSaturated c S) {a : N₂} (ha : IsRightNom2 S a) :
    EntrySetHasFormula S (.at2 (urfather2 S a) (.nom2 a)) := by
  have haa := branchSim2_refl_of_isRightNom2 hsat ha
  obtain ⟨_, hab, hbu⟩ := mem_urSet2.mp (urfather2_mem_urSet2 ⟨a, a, haa, haa⟩)
  exact branchSim2_symm_of_isRightNom2 hsat ha (branchSim2_trans_of_isRightNom2 hsat ha hab hbu)

/-- First-dimension urfather congruence: on saturated `S`, `@_i j` occurring in `S` implies
`urfather1 S i = urfather1 S j`. -/
theorem urfather1_eq_of_mem {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}
    (hsat : IsSaturated c S) {i j : N₁} (h : EntrySetHasFormula S (.at1 i (.nom1 j))) :
    urfather1 S i = urfather1 S j := by
  rw [urfather1_eq_min_of_mem hsat h,
    urfather1_eq_min_of_mem hsat (branchSim1_refl_of_isRightNom1 hsat ⟨i, h⟩)]

/-- Second-dimension urfather congruence: on saturated `S`, `@_a b` occurring in `S` implies
`urfather2 S a = urfather2 S b`. -/
theorem urfather2_eq_of_mem {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}
    (hsat : IsSaturated c S) {a b : N₂} (h : EntrySetHasFormula S (.at2 a (.nom2 b))) :
    urfather2 S a = urfather2 S b := by
  rw [urfather2_eq_min_of_mem hsat h,
    urfather2_eq_min_of_mem hsat (branchSim2_refl_of_isRightNom2 hsat ⟨a, h⟩)]

/-- Unconditional idempotence of `urfather1` on any saturated entry set `S`. -/
theorem urfather1_idem {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}
    (hsat : IsSaturated c S) (i : N₁) : urfather1 S (urfather1 S i) = urfather1 S i := by
  by_cases hne : (urSet1 S i).Nonempty
  · obtain ⟨_, hij, hju⟩ := mem_urSet1.mp (urfather1_mem_urSet1 hne)
    exact (urfather1_eq_of_mem hsat hju).symm.trans (urfather1_eq_of_mem hsat hij).symm
  · rw [urfather1_eq_self hne, urfather1_eq_self hne]

/-- Unconditional idempotence of `urfather2` on any saturated entry set `S`. -/
theorem urfather2_idem {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}
    (hsat : IsSaturated c S) (a : N₂) : urfather2 S (urfather2 S a) = urfather2 S a := by
  by_cases hne : (urSet2 S a).Nonempty
  · obtain ⟨_, hab, hbu⟩ := mem_urSet2.mp (urfather2_mem_urSet2 hne)
    exact (urfather2_eq_of_mem hsat hbu).symm.trans (urfather2_eq_of_mem hsat hab).symm
  · rw [urfather2_eq_self hne, urfather2_eq_self hne]

private lemma mem_urfather1_at1_at2 {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}
    (hsat : IsSaturated c S) (hno : NoAccNom S) {i : N₁} {a : N₂} {φ : HplFormula P N₁ N₂}
    {acc : Bool} (h : ⟨.at1 i (.at2 a φ), acc⟩ ∈ S) (hacc : c = .hpl ∨ acc = false) :
    ∃ acc', (acc = false → acc' = false) ∧ ⟨.at1 (urfather1 S i) (.at2 a φ), acc'⟩ ∈ S := by
  by_cases hne : (urSet1 S i).Nonempty
  · obtain ⟨_, hij, hju⟩ := mem_urSet1.mp (urfather1_mem_urSet1 hne)
    have hj := hsat.id1 h (mem_at1_nom1_isAcc_false hno hij) (hacc.imp id fun h' ↦ ⟨h', rfl⟩)
    exact ⟨false, fun _ ↦ rfl,
      hsat.id1 hj (mem_at1_nom1_isAcc_false hno hju) (Or.inr ⟨rfl, rfl⟩)⟩
  · rw [urfather1_eq_self hne]; exact ⟨acc, id, h⟩

private lemma mem_urfather2_at1_at2 {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}
    (hsat : IsSaturated c S) (hno : NoAccNom S) {i : N₁} {a : N₂} {φ : HplFormula P N₁ N₂}
    {acc : Bool} (h : ⟨.at1 i (.at2 a φ), acc⟩ ∈ S) (hacc : c = .hpl ∨ acc = false) :
    ∃ acc', (acc = false → acc' = false) ∧ ⟨.at1 i (.at2 (urfather2 S a) φ), acc'⟩ ∈ S := by
  by_cases hne : (urSet2 S a).Nonempty
  · obtain ⟨_, hab, hbu⟩ := mem_urSet2.mp (urfather2_mem_urSet2 hne)
    have hb := hsat.id2 h (mem_at2_nom2_isAcc_false hno hab) (hacc.imp id fun h' ↦ ⟨h', rfl⟩)
    exact ⟨false, fun _ ↦ rfl,
      hsat.id2 hb (mem_at2_nom2_isAcc_false hno hbu) (Or.inr ⟨rfl, rfl⟩)⟩
  · rw [urfather2_eq_self hne]; exact ⟨acc, id, h⟩

/-- Urfather transport for non-accessibility doubly prefixed entries on saturated `S` satisfying
`NoAccNom S`: `⟨@_i @_a φ, false⟩ ∈ S` yields `⟨@_{u_S(i)} @_{u_S(a)} φ, false⟩ ∈ S`. -/
theorem mem_urfather_at1_at2_isAcc_false {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}
    (hsat : IsSaturated c S) (hno : NoAccNom S) {i : N₁} {a : N₂} {φ : HplFormula P N₁ N₂}
    (h : ⟨.at1 i (.at2 a φ), false⟩ ∈ S) :
    ⟨.at1 (urfather1 S i) (.at2 (urfather2 S a) φ), false⟩ ∈ S := by
  obtain ⟨_, h1, hmem1⟩ := mem_urfather1_at1_at2 hsat hno h (Or.inr rfl)
  obtain ⟨_, h2, hmem2⟩ := mem_urfather2_at1_at2 hsat hno hmem1 (Or.inr (h1 rfl))
  rwa [h2 (h1 rfl)] at hmem2

/-- Urfather transport for doubly prefixed entries on saturated `S` satisfying `NoAccNom S`:
when `c = .hpl ∨ acc = false`, `⟨@_i @_a φ, acc⟩ ∈ S` puts `@_{u_S(i)} @_{u_S(a)} φ` in `S`. -/
theorem mem_urfather_at1_at2 {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}
    (hsat : IsSaturated c S) (hno : NoAccNom S) {i : N₁} {a : N₂} {φ : HplFormula P N₁ N₂}
    {acc : Bool} (h : ⟨.at1 i (.at2 a φ), acc⟩ ∈ S) (hacc : c = .hpl ∨ acc = false) :
    EntrySetHasFormula S (.at1 (urfather1 S i) (.at2 (urfather2 S a) φ)) := by
  obtain ⟨acc₁, h1, hmem1⟩ := mem_urfather1_at1_at2 hsat hno h hacc
  obtain ⟨acc₂, _, hmem2⟩ := mem_urfather2_at1_at2 hsat hno hmem1 (hacc.imp id h1)
  exact ⟨acc₂, hmem2⟩

/-- Urfather preserves membership in `branchSetNoms1`. -/
theorem urfather1_mem_branchSetNoms1 {S : Set (TabEntry P N₁ N₂)} {i : N₁}
    (hi : i ∈ branchSetNoms1 S) : urfather1 S i ∈ branchSetNoms1 S := by
  by_cases hne : (urSet1 S i).Nonempty
  · obtain ⟨_, _, _, hju⟩ := mem_urSet1.mp (urfather1_mem_urSet1 hne)
    exact mem_branchSetNoms1.mpr ⟨_, hju, by simp⟩
  · rwa [urfather1_eq_self hne]

/-- Urfather preserves membership in `branchSetNoms2`. -/
theorem urfather2_mem_branchSetNoms2 {S : Set (TabEntry P N₁ N₂)} {a : N₂}
    (ha : a ∈ branchSetNoms2 S) : urfather2 S a ∈ branchSetNoms2 S := by
  by_cases hne : (urSet2 S a).Nonempty
  · obtain ⟨_, _, _, hbu⟩ := mem_urSet2.mp (urfather2_mem_urSet2 hne)
    exact mem_branchSetNoms2.mpr ⟨_, hbu, by simp⟩
  · rwa [urfather2_eq_self hne]

end RightNominalsAndUrfathers

end HplFormula

end Papers.arxiv_2210_09630
