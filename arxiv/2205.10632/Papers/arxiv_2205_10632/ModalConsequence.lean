module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip D. Jevtić, Slobodan Vujošević, "Logic
   of the Ontological Argument", arXiv:2205.10632, https://arxiv.org/abs/2205.10632v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Correspondence
import Mathlib.Order.Zorn

/-!
# Consequence, Proof, and Necessitated Axioms in Propositional Modal Logic $\mathrm{S5}$

This module formalizes Kripke consequence and two-part proof theory in propositional modal logic
$\mathrm{S5}$, strong soundness and canonical-model completeness, and the $\Box$-prefixed
characterization of global $\mathrm{S5}$ assumptions under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_10632.modalIff`, `Papers.arxiv_2205_10632.boxSet`,
  `Papers.arxiv_2205_10632.impChain`: modal biconditional, $\Box$-prefixed formula sets, and
  right-associated implication chains.
- `Papers.arxiv_2205_10632.IsS5Frame`, `Papers.arxiv_2205_10632.isS5Frame_iff_equivalence`,
  `Papers.arxiv_2205_10632.isS5Frame_iff_s5_modal_axioms_validOnFrame`: relational and
  frame-validity characterizations of $\mathrm{S5}$ frames, including sharp correspondence for
  $\Diamond\Box A \to \Box A$ over reflexive frames.
- `Papers.arxiv_2205_10632.SatisfiesSet`, `Papers.arxiv_2205_10632.ValidInModelSet`,
  `Papers.arxiv_2205_10632.S5LocalConsequence`, `Papers.arxiv_2205_10632.S5GlobalConsequence`,
  `Papers.arxiv_2205_10632.S5TwoTierConsequence`: local, global, and two-tier $\mathrm{S5}$
  consequence, global necessitation (`s5GlobalConsequence_box`), and refutation of local
  necessitation (`not_s5LocalConsequence_singleton_box`).
- `Papers.arxiv_2205_10632.S5GlobalDerivable`, `Papers.arxiv_2205_10632.S5TwoPartDerivable`,
  `Papers.arxiv_2205_10632.S5Theorem`, `Papers.arxiv_2205_10632.S5LocalDerivable`,
  `Papers.arxiv_2205_10632.S5FiniteTwoPartProof`,
  `Papers.arxiv_2205_10632.exists_s5FiniteTwoPartProof_iff_s5TwoPartDerivable`: inductive and
  finite two-part sequence formulations of Fitting–Mendelsohn modal derivations.
- `Papers.arxiv_2205_10632.s5TwoPartDerivable_insert_local_iff_imp`,
  `Papers.arxiv_2205_10632.not_s5GlobalDerivable_deduction`,
  `Papers.arxiv_2205_10632.s5_collapse_of_unrestricted_local_nec`: the local deduction theorem
  and failure of deduction / local soundness under unrestricted necessitation on assumptions.
- `Papers.arxiv_2205_10632.s5TwoPartDerivable_iff_s5TwoTierConsequence`,
  `Papers.arxiv_2205_10632.s5LocalDerivable_iff_s5LocalConsequence`,
  `Papers.arxiv_2205_10632.s5GlobalDerivable_iff_s5GlobalConsequence`: strong soundness and
  completeness for two-part, local, and global $\mathrm{S5}$ consequence.
- `Papers.arxiv_2205_10632.s5Theorem_box_iff_box_box`,
  `Papers.arxiv_2205_10632.s5GlobalDerivable_iff_s5LocalDerivable_boxSet`,
  `Papers.arxiv_2205_10632.s5GlobalConsequence_iff_s5LocalConsequence_boxSet`: syntactic and
  semantic equivalence between global assumptions $\Gamma$ and local assumptions $\Box\Gamma$.

## Source correspondence

- `main.tex` (`arXiv:2205.10632v1`, Abstract, lines 12–14):
  consequence collapse under unrestricted necessitation on assumptions and necessitated-axiom
  preservation.
- `main.tex` (`arXiv:2205.10632v1`, Section 2, lines 29–47):
  $\mathrm{S5}$ axioms and rules, local versus global consequence, and Fitting–Mendelsohn two-part
  derivations.
- `main.tex` (`arXiv:2205.10632v1`, Section 3, lines 52–53):
  $\Box A \leftrightarrow \Box\Box A$ and $\Box$-prefixing of global $\mathrm{S5}$ axioms.

## Formalization Notes

None in Section 2 or in the $\mathrm{S5}$ necessitation-prefixing analysis of Section 3.
-/

@[expose] public section

namespace Papers.arxiv_2205_10632

universe u w

section FormulaAndSetHelpers
variable {K : Type u} {W : Type w}

/-- Material biconditional $A \leftrightarrow B := (A \to B) \land (B \to A)$ in `ModalFormula K`.
-/
def modalIff (A B : ModalFormula K) : ModalFormula K := (A.imp B).and (B.imp A)

/-- Definitional expansion of `modalIff`. -/
lemma modalIff_def (A B : ModalFormula K) : modalIff A B = (A.imp B).and (B.imp A) := rfl

/-- Satisfaction of `modalIff A B` coincides with logical equivalence of satisfaction at $w$. -/
@[simp, grind =] theorem satisfies_modalIff {R : SetRel W W} {V : K → Set W} {w : W}
    {A B : ModalFormula K} :
    (modalIff A B).Satisfies R V w ↔ (A.Satisfies R V w ↔ B.Satisfies R V w) := by
  simp [modalIff_def, iff_iff_implies_and_implies]

/-- The set $\Box\Gamma := \{\Box B \mid B \in \Gamma\}$ of necessitated formulas of $\Gamma$. -/
def boxSet (Γ : Set (ModalFormula K)) : Set (ModalFormula K) := ModalFormula.box '' Γ

/-- Definitional expansion of `boxSet`. -/
lemma boxSet_def (Γ : Set (ModalFormula K)) : boxSet Γ = ModalFormula.box '' Γ := rfl

/-- Membership characterization for `boxSet Γ`. -/
@[simp, grind =] theorem mem_boxSet_iff {Γ : Set (ModalFormula K)} {A : ModalFormula K} :
    A ∈ boxSet Γ ↔ ∃ B ∈ Γ, B.box = A := Iff.rfl

/-- `boxSet` sends the empty set to the empty set. -/
@[simp] theorem boxSet_empty : boxSet (∅ : Set (ModalFormula K)) = ∅ :=
  Set.image_empty ModalFormula.box

/-- `boxSet` on a singleton `{A}` equals `{A.box}`. -/
@[simp] theorem boxSet_singleton (A : ModalFormula K) :
    boxSet ({A} : Set (ModalFormula K)) = {A.box} := Set.image_singleton

/-- `boxSet` commutes with `insert`. -/
@[simp] theorem boxSet_insert (A : ModalFormula K) (Γ : Set (ModalFormula K)) :
    boxSet (insert A Γ) = insert A.box (boxSet Γ) := Set.image_insert_eq

/-- Right-associated iterated material implication $B_1 \to \dots \to B_n \to A$ along `L`. -/
def impChain (L : List (ModalFormula K)) (A : ModalFormula K) : ModalFormula K :=
  L.foldr ModalFormula.imp A

/-- Definitional expansion of `impChain`. -/
lemma impChain_def (L : List (ModalFormula K)) (A : ModalFormula K) :
    impChain L A = L.foldr ModalFormula.imp A := rfl

/-- `impChain` on the empty list is the conclusion $A$. -/
@[simp, grind =] theorem impChain_nil (A : ModalFormula K) : impChain [] A = A := rfl

/-- `impChain` on `B :: L` prefixes `B.imp` to `impChain L A`. -/
@[simp, grind =] theorem impChain_cons (B : ModalFormula K) (L : List (ModalFormula K))
    (A : ModalFormula K) : impChain (B :: L) A = B.imp (impChain L A) := rfl

/-- Satisfaction of `impChain L A` holds iff satisfaction of all $B \in L$ implies $A$ at $w$. -/
@[simp, grind =] theorem satisfies_impChain {R : SetRel W W} {V : K → Set W} {w : W}
    {L : List (ModalFormula K)} {A : ModalFormula K} :
    (impChain L A).Satisfies R V w ↔
      ((∀ B ∈ L, B.Satisfies R V w) → A.Satisfies R V w) := by
  induction L with
  | nil => simp
  | cons B tl ih =>
    simp only [impChain_cons, ModalFormula.satisfies_imp, ih, List.mem_cons, forall_eq_or_imp,
      and_imp]

end FormulaAndSetHelpers

section S5FramesAndCorrespondence
variable {K : Type u} {W : Type w}

/-- A homogeneous relation `R : SetRel W W` is an *$\mathrm{S5}$ frame* if it is reflexive,
transitive, and symmetric. -/
def IsS5Frame (R : SetRel W W) : Prop := R.IsRefl ∧ R.IsTrans ∧ R.IsSymm

/-- Definitional expansion of `IsS5Frame`. -/
lemma isS5Frame_def (R : SetRel W W) : IsS5Frame R = (R.IsRefl ∧ R.IsTrans ∧ R.IsSymm) := rfl

/-- Unfolding characterization of `IsS5Frame`. -/
@[simp, grind =] theorem isS5Frame_iff {R : SetRel W W} :
    IsS5Frame R ↔ R.IsRefl ∧ R.IsTrans ∧ R.IsSymm := Iff.rfl

/-- Reflexivity projection of `IsS5Frame`. -/
theorem IsS5Frame.isRefl {R : SetRel W W} (hR : IsS5Frame R) : R.IsRefl := hR.1

/-- Transitivity projection of `IsS5Frame`. -/
theorem IsS5Frame.isTrans {R : SetRel W W} (hR : IsS5Frame R) : R.IsTrans := hR.2.1

/-- Symmetry projection of `IsS5Frame`. -/
theorem IsS5Frame.isSymm {R : SetRel W W} (hR : IsS5Frame R) : R.IsSymm := hR.2.2

/-- Every $\mathrm{S5}$ frame is Euclidean. -/
theorem IsS5Frame.isEuclidean {R : SetRel W W} (hR : IsS5Frame R) : R.IsEuclidean := by
  rcases hR with ⟨_, hTrans, hSymm⟩
  exact @SetRel.isEuclidean_of_isSymm_of_isTrans W R hSymm hTrans

/-- The universal accessibility relation `Set.univ` on any world carrier is an $\mathrm{S5}$ frame.
-/
theorem isS5Frame_univ (W : Type w) : IsS5Frame (Set.univ : SetRel W W) :=
  ⟨⟨fun _ ↦ trivial⟩, ⟨fun _ _ _ _ _ ↦ trivial⟩, ⟨fun _ _ _ ↦ trivial⟩⟩

/-- Any induced subrelation `R.induce U` of an $\mathrm{S5}$ frame $R$ is an $\mathrm{S5}$ frame. -/
theorem IsS5Frame.induce {R : SetRel W W} (hR : IsS5Frame R) (U : Set W) :
    IsS5Frame (R.induce U) := by
  rcases hR with ⟨hRefl, hTrans, hSymm⟩
  exact ⟨⟨fun u ↦ hRefl.refl u.1⟩, ⟨fun u v z huv hvz ↦ hTrans.trans u.1 v.1 z.1 huv hvz⟩,
    ⟨fun u v huv ↦ hSymm.symm u.1 v.1 huv⟩⟩

/-- For any transitive relation $R$ and world $w$, `R.succ w` is $R$-upward closed. -/
theorem isUpwardClosed_succ_of_isTrans {R : SetRel W W} [hTrans : R.IsTrans] (w : W) :
    R.IsUpwardClosed (R.succ w) := fun v u hwv hvu ↦ hTrans.trans w v u hwv hvu

/-- `IsS5Frame R` holds iff $R$ is reflexive, transitive, and Euclidean. -/
theorem isS5Frame_iff_equivalence {R : SetRel W W} :
    IsS5Frame R ↔ R.IsRefl ∧ R.IsTrans ∧ R.IsEuclidean :=
  ⟨fun hR ↦ ⟨hR.isRefl, hR.isTrans, hR.isEuclidean⟩,
    fun ⟨hRefl, hTrans, hEucl⟩ ↦ ⟨hRefl, hTrans, ⟨fun w _ hwv ↦ hEucl hwv (hRefl.refl w)⟩⟩⟩

/-- Soundness of $\Diamond\Box A \to \Box A$ on any symmetric and transitive frame. -/
theorem validOnFrame_s5Axiom_of_isSymm_of_isTrans (R : SetRel W W) [hSymm : R.IsSymm]
    [hTrans : R.IsTrans] (A : ModalFormula K) : (A.box.dia.imp A.box).ValidOnFrame R := by
  intro V w
  simp only [ModalFormula.satisfies_imp, ModalFormula.satisfies_dia, ModalFormula.satisfies_box]
  rintro ⟨u, hwu, hu⟩ v hwv
  exact hu v (hTrans.trans u w v (hSymm.symm w u hwu) hwv)

/-- Soundness of $\Diamond\Box A \to \Box A$ on any $\mathrm{S5}$ frame. -/
theorem validOnFrame_s5Axiom_of_isS5Frame {R : SetRel W W} (hR : IsS5Frame R)
    (A : ModalFormula K) : (A.box.dia.imp A.box).ValidOnFrame R := by
  rcases hR with ⟨_, hTrans, hSymm⟩
  exact @validOnFrame_s5Axiom_of_isSymm_of_isTrans K W R hSymm hTrans A

/-- Over any reflexive frame $(W, R)$, validity of $\Diamond\Box p_k \to \Box p_k$ implies symmetry
of $R$. -/
theorem isSymm_of_isRefl_of_validOnFrame_s5Axiom {R : SetRel W W} [hRefl : R.IsRefl] {k : K}
    (h : ((ModalFormula.var k).box.dia.imp (ModalFormula.var k).box).ValidOnFrame R) :
    R.IsSymm := by
  refine ⟨fun w v hwv ↦ ?_⟩
  have hw := h (fun _ ↦ R.succ v) w
  simp only [ModalFormula.satisfies_imp, ModalFormula.satisfies_dia, ModalFormula.satisfies_box,
    ModalFormula.satisfies_var, SetRel.mem_succ_iff] at hw
  exact hw ⟨v, hwv, fun _ hvz ↦ hvz⟩ w (hRefl.refl w)

/-- Sharpness of reflexivity in `isSymm_of_isRefl_of_validOnFrame_s5Axiom`: a non-symmetric frame
on `Bool` validating $\Diamond\Box A \to \Box A$ and $\Box A \to \Box\Box A$ for all $A$. -/
theorem exists_validOnFrame_s5Axiom_not_isSymm :
    ∃ R : SetRel Bool Bool,
      (∀ A : ModalFormula ℕ, (A.box.dia.imp A.box).ValidOnFrame R) ∧
        (∀ A : ModalFormula ℕ, (A.box.imp A.box.box).ValidOnFrame R) ∧ ¬ R.IsSymm := by
  let R : SetRel Bool Bool := {p : Bool × Bool | p.2 = true}
  refine ⟨R, fun A V w ↦ ?_, fun A V w ↦ ?_, fun hSymm ↦ ?_⟩
  · simp only [ModalFormula.satisfies_imp, ModalFormula.satisfies_dia, ModalFormula.satisfies_box,
      R, Set.mem_ofPred_eq]
    rintro ⟨_, _, hu⟩ v hv; exact hu v hv
  · simp only [ModalFormula.satisfies_imp, ModalFormula.satisfies_box, R, Set.mem_ofPred_eq]
    exact fun hw _ _ u hu ↦ hw u hu
  · have htf : (true, false) ∈ R := hSymm.symm false true rfl
    simp [R] at htf

/-- Atomic correspondence at $k \in K$: `IsS5Frame R` holds iff $R$ validates $\Box p_k \to p_k$,
$\Box p_k \to \Box\Box p_k$, and $\Diamond\Box p_k \to \Box p_k$. -/
theorem isS5Frame_iff_validOnFrame_s5_axioms_var {R : SetRel W W} (k : K) :
    IsS5Frame R ↔
      ((ModalFormula.var k).box.imp (ModalFormula.var k)).ValidOnFrame R ∧
        ((ModalFormula.var k).box.imp (ModalFormula.var k).box.box).ValidOnFrame R ∧
        ((ModalFormula.var k).box.dia.imp (ModalFormula.var k).box).ValidOnFrame R := by
  refine ⟨fun hR ↦ ?_, fun ⟨hT, h4, hS5⟩ ↦ ?_⟩
  · rcases hR with ⟨hRefl, hTrans, hSymm⟩
    exact ⟨@ModalFormula.validOnFrame_axiomT_of_isRefl K W R hRefl (ModalFormula.var k),
      @ModalFormula.validOnFrame_axiomFour_of_isTrans K W R hTrans (ModalFormula.var k),
      @validOnFrame_s5Axiom_of_isSymm_of_isTrans K W R hSymm hTrans (ModalFormula.var k)⟩
  · have hRefl : R.IsRefl := (SetRel.isRefl_iff_validOnFrame_axiomT_var k).mpr hT
    have hTrans : R.IsTrans := (SetRel.isTrans_iff_validOnFrame_axiomFour_var k).mpr h4
    exact ⟨hRefl, hTrans, @isSymm_of_isRefl_of_validOnFrame_s5Axiom K W R hRefl k hS5⟩

/-- Full schematic correspondence for $\mathrm{S5}$ frames ($k \in K$): `IsS5Frame R` holds iff $R$
validates $\Box(A \to B) \to (\Box A \to \Box B)$, $\Box A \to A$, $\Box A \to \Box\Box A$, and
$\Diamond\Box A \to \Box A$. -/
theorem isS5Frame_iff_s5_modal_axioms_validOnFrame {R : SetRel W W} (k : K) :
    IsS5Frame R ↔
      (∀ A B : ModalFormula K, ((A.imp B).box.imp (A.box.imp B.box)).ValidOnFrame R) ∧
        (∀ A : ModalFormula K, (A.box.imp A).ValidOnFrame R) ∧
        (∀ A : ModalFormula K, (A.box.imp A.box.box).ValidOnFrame R) ∧
        (∀ A : ModalFormula K, (A.box.dia.imp A.box).ValidOnFrame R) := by
  refine ⟨fun hR ↦ ?_, fun ⟨_, hT, h4, hS5⟩ ↦
    (isS5Frame_iff_validOnFrame_s5_axioms_var k).mpr ⟨hT (.var k), h4 (.var k), hS5 (.var k)⟩⟩
  rcases hR with ⟨hRefl, hTrans, hSymm⟩
  exact ⟨ModalFormula.validOnFrame_box_imp_dist R,
    @ModalFormula.validOnFrame_axiomT_of_isRefl K W R hRefl,
    @ModalFormula.validOnFrame_axiomFour_of_isTrans K W R hTrans,
    @validOnFrame_s5Axiom_of_isSymm_of_isTrans K W R hSymm hTrans⟩

/-- Semantic validity of $\Box A \leftrightarrow \Box\Box A$ on every $\mathrm{S5}$ frame. -/
theorem validOnFrame_box_iff_box_box {R : SetRel W W} (hR : IsS5Frame R) (A : ModalFormula K) :
    (modalIff A.box A.box.box).ValidOnFrame R := by
  rcases hR with ⟨hRefl, hTrans, _⟩
  intro V w; rw [satisfies_modalIff]
  exact ⟨fun h v hwv u hvu ↦ h u (hTrans.trans w v u hwv hvu),
    fun h v hwv ↦ h w (hRefl.refl w) v hwv⟩

end S5FramesAndCorrespondence

section S5SemanticConsequence
variable {K : Type u} {W : Type w}

/-- Local satisfaction of a set of modal formulas $S_0$ at a world $w$ of $(W, R, V)$. -/
def SatisfiesSet (R : SetRel W W) (V : K → Set W) (w : W) (S₀ : Set (ModalFormula K)) : Prop :=
  ∀ B ∈ S₀, B.Satisfies R V w

/-- Definitional expansion of `SatisfiesSet`. -/
lemma satisfiesSet_def (R : SetRel W W) (V : K → Set W) (w : W) (S₀ : Set (ModalFormula K)) :
    SatisfiesSet R V w S₀ = ∀ B ∈ S₀, B.Satisfies R V w := rfl

/-- Unfolding characterization of `SatisfiesSet`. -/
@[simp, grind =] theorem satisfiesSet_iff {R : SetRel W W} {V : K → Set W} {w : W}
    {S₀ : Set (ModalFormula K)} :
    SatisfiesSet R V w S₀ ↔ ∀ B ∈ S₀, B.Satisfies R V w := Iff.rfl

/-- Every world satisfies the empty set of local assumptions. -/
theorem satisfiesSet_empty (R : SetRel W W) (V : K → Set W) (w : W) :
    SatisfiesSet R V w (∅ : Set (ModalFormula K)) := fun _ h ↦ False.elim h

/-- `SatisfiesSet` on `insert A S₀` splits into satisfaction of $A$ and `SatisfiesSet` on $S_0$. -/
theorem satisfiesSet_insert {R : SetRel W W} {V : K → Set W} {w : W}
    {A : ModalFormula K} {S₀ : Set (ModalFormula K)} :
    SatisfiesSet R V w (insert A S₀) ↔ A.Satisfies R V w ∧ SatisfiesSet R V w S₀ := by
  simp [SatisfiesSet]

/-- `SatisfiesSet` on a singleton `{A}` coincides with satisfaction of $A$ at $w$. -/
theorem satisfiesSet_singleton {R : SetRel W W} {V : K → Set W} {w : W}
    {A : ModalFormula K} :
    SatisfiesSet R V w ({A} : Set (ModalFormula K)) ↔ A.Satisfies R V w := by simp [SatisfiesSet]

/-- Satisfaction of `boxSet Γ` at $w$ holds iff every $R$-successor of $w$ satisfies $\Gamma$. -/
theorem satisfiesSet_boxSet_iff {R : SetRel W W} {V : K → Set W} {w : W}
    {Γ : Set (ModalFormula K)} :
    SatisfiesSet R V w (boxSet Γ) ↔ ∀ v : W, (w, v) ∈ R → SatisfiesSet R V v Γ := by
  simp only [satisfiesSet_iff, mem_boxSet_iff, forall_exists_index, and_imp]
  exact ⟨fun h v hwv B hB ↦ ModalFormula.satisfies_box.mp (h B.box B hB rfl) v hwv,
    fun h _ B hB hEq ↦ hEq ▸ ModalFormula.satisfies_box.mpr fun v hwv ↦ h v hwv B hB⟩

/-- Global validity of a set of modal formulas $\Gamma$ throughout a Kripke model $(W, R, V)$. -/
def ValidInModelSet (R : SetRel W W) (V : K → Set W) (Γ : Set (ModalFormula K)) : Prop :=
  ∀ B ∈ Γ, B.ValidInModel R V

/-- Definitional expansion of `ValidInModelSet`. -/
lemma validInModelSet_def (R : SetRel W W) (V : K → Set W) (Γ : Set (ModalFormula K)) :
    ValidInModelSet R V Γ = ∀ B ∈ Γ, B.ValidInModel R V := rfl

/-- Unfolding characterization of `ValidInModelSet`. -/
@[simp, grind =] theorem validInModelSet_iff {R : SetRel W W} {V : K → Set W}
    {Γ : Set (ModalFormula K)} :
    ValidInModelSet R V Γ ↔ ∀ B ∈ Γ, B.ValidInModel R V := Iff.rfl

/-- Every Kripke model validates the empty set of global assumptions. -/
theorem validInModelSet_empty (R : SetRel W W) (V : K → Set W) :
    ValidInModelSet R V (∅ : Set (ModalFormula K)) := fun _ h ↦ False.elim h

/-- `ValidInModelSet` on `insert A Γ` splits into `A.ValidInModel R V` and `ValidInModelSet` on
$\Gamma$. -/
theorem validInModelSet_insert {R : SetRel W W} {V : K → Set W}
    {A : ModalFormula K} {Γ : Set (ModalFormula K)} :
    ValidInModelSet R V (insert A Γ) ↔ A.ValidInModel R V ∧ ValidInModelSet R V Γ := by
  simp [ValidInModelSet]

/-- `ValidInModelSet` on a singleton `{A}` coincides with `A.ValidInModel R V`. -/
theorem validInModelSet_singleton {R : SetRel W W} {V : K → Set W} {A : ModalFormula K} :
    ValidInModelSet R V ({A} : Set (ModalFormula K)) ↔ A.ValidInModel R V := by
  simp [ValidInModelSet]

/-- Global validity of $\Gamma$ in $(W, R, V)$ implies local satisfaction at every $w \in W$. -/
theorem ValidInModelSet.satisfiesSet {R : SetRel W W} {V : K → Set W} {Γ : Set (ModalFormula K)}
    (h : ValidInModelSet R V Γ) (w : W) : SatisfiesSet R V w Γ := fun B hB ↦ h B hB w

/-- Global validity of $\Gamma$ in $(W, R, V)$ implies local satisfaction of $\Box\Gamma$ at $w$. -/
theorem ValidInModelSet.satisfiesSet_boxSet {R : SetRel W W} {V : K → Set W}
    {Γ : Set (ModalFormula K)} (h : ValidInModelSet R V Γ) (w : W) :
    SatisfiesSet R V w (boxSet Γ) :=
  satisfiesSet_boxSet_iff.mpr fun v _ ↦ h.satisfiesSet v

/-- Local $\mathrm{S5}$ semantic consequence: $A$ holds at each world of every $\mathrm{S5}$ model
at which all members of $S_0$ hold. -/
def S5LocalConsequence (S₀ : Set (ModalFormula K)) (A : ModalFormula K) : Prop :=
  ∀ (W : Type u) (R : SetRel W W), IsS5Frame R →
    ∀ (V : K → Set W) (w : W), SatisfiesSet R V w S₀ → A.Satisfies R V w

/-- Definitional expansion of `S5LocalConsequence`. -/
lemma s5LocalConsequence_def (S₀ : Set (ModalFormula K)) (A : ModalFormula K) :
    S5LocalConsequence S₀ A = (∀ (W : Type u) (R : SetRel W W), IsS5Frame R →
      ∀ (V : K → Set W) (w : W), SatisfiesSet R V w S₀ → A.Satisfies R V w) := rfl

/-- Unfolding characterization of `S5LocalConsequence`. -/
@[simp, grind =] theorem s5LocalConsequence_iff {S₀ : Set (ModalFormula K)} {A : ModalFormula K} :
    S5LocalConsequence S₀ A ↔ ∀ (W : Type u) (R : SetRel W W), IsS5Frame R →
      ∀ (V : K → Set W) (w : W), SatisfiesSet R V w S₀ → A.Satisfies R V w := Iff.rfl

/-- Global $\mathrm{S5}$ semantic consequence: $A$ is valid in every $\mathrm{S5}$ model in which
all members of $\Gamma$ are valid. -/
def S5GlobalConsequence (Γ : Set (ModalFormula K)) (A : ModalFormula K) : Prop :=
  ∀ (W : Type u) (R : SetRel W W), IsS5Frame R →
    ∀ (V : K → Set W), ValidInModelSet R V Γ → A.ValidInModel R V

/-- Definitional expansion of `S5GlobalConsequence`. -/
lemma s5GlobalConsequence_def (Γ : Set (ModalFormula K)) (A : ModalFormula K) :
    S5GlobalConsequence Γ A = (∀ (W : Type u) (R : SetRel W W), IsS5Frame R →
      ∀ (V : K → Set W), ValidInModelSet R V Γ → A.ValidInModel R V) := rfl

/-- Unfolding characterization of `S5GlobalConsequence`. -/
@[simp, grind =] theorem s5GlobalConsequence_iff {Γ : Set (ModalFormula K)} {A : ModalFormula K} :
    S5GlobalConsequence Γ A ↔ ∀ (W : Type u) (R : SetRel W W), IsS5Frame R →
      ∀ (V : K → Set W), ValidInModelSet R V Γ → A.ValidInModel R V := Iff.rfl

/-- Two-tier $\mathrm{S5}$ semantic consequence from global assumptions $\Gamma$ and local
assumptions $S_0$. -/
def S5TwoTierConsequence (Γ S₀ : Set (ModalFormula K)) (A : ModalFormula K) : Prop :=
  ∀ (W : Type u) (R : SetRel W W), IsS5Frame R →
    ∀ (V : K → Set W), ValidInModelSet R V Γ → ∀ w : W, SatisfiesSet R V w S₀ → A.Satisfies R V w

/-- Definitional expansion of `S5TwoTierConsequence`. -/
lemma s5TwoTierConsequence_def (Γ S₀ : Set (ModalFormula K)) (A : ModalFormula K) :
    S5TwoTierConsequence Γ S₀ A = (∀ (W : Type u) (R : SetRel W W), IsS5Frame R →
      ∀ (V : K → Set W), ValidInModelSet R V Γ →
        ∀ w : W, SatisfiesSet R V w S₀ → A.Satisfies R V w) := rfl

/-- Unfolding characterization of `S5TwoTierConsequence`. -/
@[simp, grind =] theorem s5TwoTierConsequence_iff {Γ S₀ : Set (ModalFormula K)}
    {A : ModalFormula K} :
    S5TwoTierConsequence Γ S₀ A ↔ ∀ (W : Type u) (R : SetRel W W), IsS5Frame R →
      ∀ (V : K → Set W), ValidInModelSet R V Γ →
        ∀ w : W, SatisfiesSet R V w S₀ → A.Satisfies R V w := Iff.rfl

/-- `S5LocalConsequence S₀ A` coincides with `S5TwoTierConsequence ∅ S₀ A`. -/
theorem s5LocalConsequence_iff_s5TwoTierConsequence {S₀ : Set (ModalFormula K)}
    {A : ModalFormula K} : S5LocalConsequence S₀ A ↔ S5TwoTierConsequence ∅ S₀ A := by
  simp [S5LocalConsequence, S5TwoTierConsequence]

/-- `S5GlobalConsequence Γ A` coincides with `S5TwoTierConsequence Γ ∅ A`. -/
theorem s5GlobalConsequence_iff_s5TwoTierConsequence {Γ : Set (ModalFormula K)}
    {A : ModalFormula K} : S5GlobalConsequence Γ A ↔ S5TwoTierConsequence Γ ∅ A := by
  simp [S5GlobalConsequence, S5TwoTierConsequence, ModalFormula.validInModel_iff]

/-- Every local $\mathrm{S5}$ consequence of $S_0$ is a global $\mathrm{S5}$ consequence of $S_0$.
-/
theorem S5GlobalConsequence.of_s5LocalConsequence {S₀ : Set (ModalFormula K)}
    {A : ModalFormula K} (h : S5LocalConsequence S₀ A) : S5GlobalConsequence S₀ A :=
  fun W R hR V hValid w ↦ h W R hR V w (hValid.satisfiesSet w)

/-- Any globally valid $\mathrm{S5}$ formula (`S5GlobalConsequence ∅ A`) is a local consequence of
every $S_0$. -/
theorem S5LocalConsequence.of_s5GlobalConsequence_empty {S₀ : Set (ModalFormula K)}
    {A : ModalFormula K} (h : S5GlobalConsequence ∅ A) : S5LocalConsequence S₀ A :=
  fun W R hR V w _ ↦ h W R hR V (validInModelSet_empty R V) w

/-- Semantic deduction theorem for local assumptions in `S5TwoTierConsequence`. -/
theorem s5TwoTierConsequence_insert_local_iff_imp {Γ S₀ : Set (ModalFormula K)}
    {A B : ModalFormula K} :
    S5TwoTierConsequence Γ (insert A S₀) B ↔ S5TwoTierConsequence Γ S₀ (A.imp B) := by
  simp only [S5TwoTierConsequence, satisfiesSet_insert, ModalFormula.satisfies_imp, and_imp]
  exact ⟨fun h W R hR V hΓ w hS hA ↦ h W R hR V hΓ w hA hS,
    fun h W R hR V hΓ w hA hS ↦ h W R hR V hΓ w hS hA⟩

/-- Semantic deduction theorem for `S5LocalConsequence`. -/
theorem s5LocalConsequence_insert_iff_imp {S₀ : Set (ModalFormula K)} {A B : ModalFormula K} :
    S5LocalConsequence (insert A S₀) B ↔ S5LocalConsequence S₀ (A.imp B) := by
  rw [s5LocalConsequence_iff_s5TwoTierConsequence, s5LocalConsequence_iff_s5TwoTierConsequence,
    s5TwoTierConsequence_insert_local_iff_imp]

/-- Global $\mathrm{S5}$ consequence is closed under necessitation (`S5GlobalConsequence Γ A.box`).
-/
theorem s5GlobalConsequence_box {Γ : Set (ModalFormula K)} {A : ModalFormula K}
    (h : S5GlobalConsequence Γ A) : S5GlobalConsequence Γ A.box :=
  fun W R hR V hΓ ↦ (h W R hR V hΓ).box

/-- Necessitation fails for local $\mathrm{S5}$ assumptions: $\Box p_k$ is not a local consequence
of $\{p_k\}$. -/
theorem not_s5LocalConsequence_singleton_box (k : K) :
    ¬ S5LocalConsequence ({ModalFormula.var k} : Set (ModalFormula K))
      (ModalFormula.var k).box := by
  intro h
  let R : SetRel (ULift.{u} Bool) (ULift.{u} Bool) := Set.univ
  let V : K → Set (ULift.{u} Bool) := fun _ ↦ {ULift.up true}
  have hbox := h (ULift.{u} Bool) R (isS5Frame_univ _) V (ULift.up true)
    (satisfiesSet_singleton.mpr rfl)
  have hfalse : (ModalFormula.var k).Satisfies R V (ULift.up false) :=
    ModalFormula.satisfies_box.mp hbox (ULift.up false) trivial
  simp [ModalFormula.satisfies_var, V] at hfalse

/-- $\{p_k\}$ globally entails $\Box p_k$ in $\mathrm{S5}$ while failing to entail $\Box p_k$
locally. -/
theorem exists_s5GlobalConsequence_not_s5LocalConsequence_nec (k : K) :
    S5GlobalConsequence ({ModalFormula.var k} : Set (ModalFormula K)) (ModalFormula.var k).box ∧
      ¬ S5LocalConsequence ({ModalFormula.var k} : Set (ModalFormula K))
        (ModalFormula.var k).box :=
  ⟨s5GlobalConsequence_box fun _ _ _ _ hA ↦ validInModelSet_singleton.mp hA,
    not_s5LocalConsequence_singleton_box k⟩

/-- Over any nonempty variable set $K$, `S5LocalConsequence` and `S5GlobalConsequence` are distinct.
-/
theorem s5LocalConsequence_ne_s5GlobalConsequence [Nonempty K] :
    (S5LocalConsequence : Set (ModalFormula K) → ModalFormula K → Prop) ≠ S5GlobalConsequence := by
  obtain ⟨k⟩ := ‹Nonempty K›; intro hEq
  have h1 := (exists_s5GlobalConsequence_not_s5LocalConsequence_nec k).1
  exact not_s5LocalConsequence_singleton_box k
    (congr_fun (congr_fun hEq {ModalFormula.var k}) (ModalFormula.var k).box ▸ h1)

/-- Semantic failure of the classical deduction theorem for `S5GlobalConsequence`. -/
theorem not_s5GlobalConsequence_imp_of_singleton (k : K) :
    S5GlobalConsequence ({ModalFormula.var k} : Set (ModalFormula K)) (ModalFormula.var k).box ∧
      ¬ S5GlobalConsequence ∅ ((ModalFormula.var k).imp (ModalFormula.var k).box) := by
  refine ⟨(exists_s5GlobalConsequence_not_s5LocalConsequence_nec k).1, fun h ↦ ?_⟩
  have hL : S5LocalConsequence ∅ ((ModalFormula.var k).imp (ModalFormula.var k).box) :=
    S5LocalConsequence.of_s5GlobalConsequence_empty h
  have hIns := s5LocalConsequence_insert_iff_imp.mpr hL
  exact not_s5LocalConsequence_singleton_box k fun W R hR V w hw ↦
    hIns W R hR V w
      (satisfiesSet_insert.mpr ⟨satisfiesSet_singleton.mp hw, satisfiesSet_empty R V w⟩)

end S5SemanticConsequence

section S5HilbertSystem
variable {K : Type u} {W : Type w}

/-- Global Hilbert derivability in $\mathrm{S5}$ from global premises $\Gamma$: classical
propositional logic, explicit possibility definition $\Diamond A \leftrightarrow \neg\Box\neg A$,
the four $\mathrm{S5}$ modal axiom schemas ($\mathrm{K}$, $\mathrm{T}$, $4$, and
$\Diamond\Box A \to \Box A$), modus ponens, and unrestricted necessitation. -/
inductive S5GlobalDerivable (Γ : Set (ModalFormula K)) : ModalFormula K → Prop
  /-- Global premise $A \in \Gamma$. -/
  | globalPrem {A : ModalFormula K} (h : A ∈ Γ) : S5GlobalDerivable Γ A
  /-- Classical implication schema $A \to (B \to A)$. -/
  | propK (A B : ModalFormula K) : S5GlobalDerivable Γ (A.imp (B.imp A))
  /-- Classical implication distribution $(A \to (B \to C)) \to ((A \to B) \to (A \to C))$. -/
  | propS (A B C : ModalFormula K) :
      S5GlobalDerivable Γ ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  /-- Verum introduction $\top$. -/
  | topIntro : S5GlobalDerivable Γ .top
  /-- Ex falso quodlibet $\bot \to A$. -/
  | botElim (A : ModalFormula K) : S5GlobalDerivable Γ (ModalFormula.bot.imp A)
  /-- Conjunction introduction $A \to (B \to (A \land B))$. -/
  | andIntro (A B : ModalFormula K) : S5GlobalDerivable Γ (A.imp (B.imp (A.and B)))
  /-- Left conjunction elimination $(A \land B) \to A$. -/
  | andElimLeft (A B : ModalFormula K) : S5GlobalDerivable Γ ((A.and B).imp A)
  /-- Right conjunction elimination $(A \land B) \to B$. -/
  | andElimRight (A B : ModalFormula K) : S5GlobalDerivable Γ ((A.and B).imp B)
  /-- Left disjunction introduction $A \to (A \lor B)$. -/
  | orIntroLeft (A B : ModalFormula K) : S5GlobalDerivable Γ (A.imp (A.or B))
  /-- Right disjunction introduction $B \to (A \lor B)$. -/
  | orIntroRight (A B : ModalFormula K) : S5GlobalDerivable Γ (B.imp (A.or B))
  /-- Disjunction elimination $(A \to C) \to ((B \to C) \to ((A \lor B) \to C))$. -/
  | orElim (A B C : ModalFormula K) :
      S5GlobalDerivable Γ ((A.imp C).imp ((B.imp C).imp ((A.or B).imp C)))
  /-- Negation elimination $\neg A \to (A \to \bot)$. -/
  | negElim (A : ModalFormula K) : S5GlobalDerivable Γ (A.neg.imp (A.imp .bot))
  /-- Negation introduction $(A \to \bot) \to \neg A$. -/
  | negIntro (A : ModalFormula K) : S5GlobalDerivable Γ ((A.imp .bot).imp A.neg)
  /-- Classical double-negation elimination $\neg\neg A \to A$. -/
  | dne (A : ModalFormula K) : S5GlobalDerivable Γ (A.neg.neg.imp A)
  /-- Possibility definition schema $\Diamond A \leftrightarrow \neg\Box\neg A$. -/
  | diaDef (A : ModalFormula K) : S5GlobalDerivable Γ (modalIff A.dia A.neg.box.neg)
  /-- Normal modal distribution axiom $\Box(A \to B) \to (\Box A \to \Box B)$. -/
  | axiomK (A B : ModalFormula K) : S5GlobalDerivable Γ ((A.imp B).box.imp (A.box.imp B.box))
  /-- Reflexivity modal axiom $\Box A \to A$. -/
  | axiomT (A : ModalFormula K) : S5GlobalDerivable Γ (A.box.imp A)
  /-- Positive introspection modal axiom $\Box A \to \Box\Box A$. -/
  | axiomFour (A : ModalFormula K) : S5GlobalDerivable Γ (A.box.imp A.box.box)
  /-- Characteristic $\mathrm{S5}$ modal axiom $\Diamond\Box A \to \Box A$. -/
  | axiomS5 (A : ModalFormula K) : S5GlobalDerivable Γ (A.box.dia.imp A.box)
  /-- Modus ponens: from $A \to B$ and $A$ infer $B$. -/
  | mp {A B : ModalFormula K} :
      S5GlobalDerivable Γ (A.imp B) → S5GlobalDerivable Γ A → S5GlobalDerivable Γ B
  /-- Necessitation: from $A$ infer $\Box A$ in the global part. -/
  | nec {A : ModalFormula K} : S5GlobalDerivable Γ A → S5GlobalDerivable Γ A.box

/-- Two-part Fitting–Mendelsohn modal derivability from global premises $\Gamma$ and local premises
$S_0$: global derivations (`S5GlobalDerivable Γ`, allowing necessitation) embed via `ofGlobal`,
while the local part adds $S_0$ and modus ponens without necessitation. -/
inductive S5TwoPartDerivable (Γ S₀ : Set (ModalFormula K)) : ModalFormula K → Prop
  /-- Import any formula established in the preceding global derivation from $\Gamma$. -/
  | ofGlobal {A : ModalFormula K} (h : S5GlobalDerivable Γ A) : S5TwoPartDerivable Γ S₀ A
  /-- Introduce any local assumption $A \in S_0$. -/
  | localPrem {A : ModalFormula K} (h : A ∈ S₀) : S5TwoPartDerivable Γ S₀ A
  /-- Modus ponens in the local part (without necessitation). -/
  | mp {A B : ModalFormula K} :
      S5TwoPartDerivable Γ S₀ (A.imp B) → S5TwoPartDerivable Γ S₀ A → S5TwoPartDerivable Γ S₀ B

/-- Pure $\mathrm{S5}$ theoremhood (`S5GlobalDerivable ∅ A`), without global or local premises. -/
def S5Theorem (A : ModalFormula K) : Prop := S5GlobalDerivable ∅ A

/-- Definitional expansion of `S5Theorem`. -/
lemma s5Theorem_def (A : ModalFormula K) : S5Theorem A = S5GlobalDerivable ∅ A := rfl

/-- Unfolding characterization of `S5Theorem`. -/
@[simp, grind =] theorem s5Theorem_iff {A : ModalFormula K} :
    S5Theorem A ↔ S5GlobalDerivable ∅ A := Iff.rfl

/-- Local $\mathrm{S5}$ derivability from local premises $S_0$ (`S5TwoPartDerivable ∅ S₀ A`). -/
def S5LocalDerivable (S₀ : Set (ModalFormula K)) (A : ModalFormula K) : Prop :=
  S5TwoPartDerivable ∅ S₀ A

/-- Definitional expansion of `S5LocalDerivable`. -/
lemma s5LocalDerivable_def (S₀ : Set (ModalFormula K)) (A : ModalFormula K) :
    S5LocalDerivable S₀ A = S5TwoPartDerivable ∅ S₀ A := rfl

/-- Unfolding characterization of `S5LocalDerivable`. -/
@[simp, grind =] theorem s5LocalDerivable_iff {S₀ : Set (ModalFormula K)} {A : ModalFormula K} :
    S5LocalDerivable S₀ A ↔ S5TwoPartDerivable ∅ S₀ A := Iff.rfl

/-- Logical and modal axiom instances of propositional $\mathrm{S5}$ for finite proof sequences. -/
inductive IsS5AxiomInstance : ModalFormula K → Prop
  /-- Instance of $A \to (B \to A)$. -/
  | propK (A B : ModalFormula K) : IsS5AxiomInstance (A.imp (B.imp A))
  /-- Instance of $(A \to (B \to C)) \to ((A \to B) \to (A \to C))$. -/
  | propS (A B C : ModalFormula K) :
      IsS5AxiomInstance ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  /-- Instance of $\top$. -/
  | topIntro : IsS5AxiomInstance .top
  /-- Instance of $\bot \to A$. -/
  | botElim (A : ModalFormula K) : IsS5AxiomInstance (ModalFormula.bot.imp A)
  /-- Instance of $A \to (B \to (A \land B))$. -/
  | andIntro (A B : ModalFormula K) : IsS5AxiomInstance (A.imp (B.imp (A.and B)))
  /-- Instance of $(A \land B) \to A$. -/
  | andElimLeft (A B : ModalFormula K) : IsS5AxiomInstance ((A.and B).imp A)
  /-- Instance of $(A \land B) \to B$. -/
  | andElimRight (A B : ModalFormula K) : IsS5AxiomInstance ((A.and B).imp B)
  /-- Instance of $A \to (A \lor B)$. -/
  | orIntroLeft (A B : ModalFormula K) : IsS5AxiomInstance (A.imp (A.or B))
  /-- Instance of $B \to (A \lor B)$. -/
  | orIntroRight (A B : ModalFormula K) : IsS5AxiomInstance (B.imp (A.or B))
  /-- Instance of $(A \to C) \to ((B \to C) \to ((A \lor B) \to C))$. -/
  | orElim (A B C : ModalFormula K) :
      IsS5AxiomInstance ((A.imp C).imp ((B.imp C).imp ((A.or B).imp C)))
  /-- Instance of $\neg A \to (A \to \bot)$. -/
  | negElim (A : ModalFormula K) : IsS5AxiomInstance (A.neg.imp (A.imp .bot))
  /-- Instance of $(A \to \bot) \to \neg A$. -/
  | negIntro (A : ModalFormula K) : IsS5AxiomInstance ((A.imp .bot).imp A.neg)
  /-- Instance of $\neg\neg A \to A$. -/
  | dne (A : ModalFormula K) : IsS5AxiomInstance (A.neg.neg.imp A)
  /-- Instance of $\Diamond A \leftrightarrow \neg\Box\neg A$. -/
  | diaDef (A : ModalFormula K) : IsS5AxiomInstance (modalIff A.dia A.neg.box.neg)
  /-- Instance of $\Box(A \to B) \to (\Box A \to \Box B)$. -/
  | axiomK (A B : ModalFormula K) : IsS5AxiomInstance ((A.imp B).box.imp (A.box.imp B.box))
  /-- Instance of $\Box A \to A$. -/
  | axiomT (A : ModalFormula K) : IsS5AxiomInstance (A.box.imp A)
  /-- Instance of $\Box A \to \Box\Box A$. -/
  | axiomFour (A : ModalFormula K) : IsS5AxiomInstance (A.box.imp A.box.box)
  /-- Instance of $\Diamond\Box A \to \Box A$. -/
  | axiomS5 (A : ModalFormula K) : IsS5AxiomInstance (A.box.dia.imp A.box)

/-- Every `IsS5AxiomInstance` is globally derivable from any $\Gamma$. -/
theorem IsS5AxiomInstance.toS5GlobalDerivable {Γ : Set (ModalFormula K)} {A : ModalFormula K}
    (h : IsS5AxiomInstance A) : S5GlobalDerivable Γ A := by
  cases h with
  | propK A B => exact .propK A B | propS A B C => exact .propS A B C | topIntro => exact .topIntro
  | botElim A => exact .botElim A | andIntro A B => exact .andIntro A B
  | andElimLeft A B => exact .andElimLeft A B | andElimRight A B => exact .andElimRight A B
  | orIntroLeft A B => exact .orIntroLeft A B | orIntroRight A B => exact .orIntroRight A B
  | orElim A B C => exact .orElim A B C | negElim A => exact .negElim A
  | negIntro A => exact .negIntro A | dne A => exact .dne A | diaDef A => exact .diaDef A
  | axiomK A B => exact .axiomK A B | axiomT A => exact .axiomT A
  | axiomFour A => exact .axiomFour A | axiomS5 A => exact .axiomS5 A

/-- Forward-chronological validity of the global part `gs` of a finite two-part $\mathrm{S5}$
derivation from global premises $\Gamma$ (with modus ponens and necessitation allowed). -/
inductive IsValidGlobalPart (Γ : Set (ModalFormula K)) : List (ModalFormula K) → Prop
  /-- The empty global part is valid. -/
  | nil : IsValidGlobalPart Γ []
  /-- Append a global step justified as an axiom, a premise in $\Gamma$, modus ponens, or
  necessitation from `gs`. -/
  | snoc {gs : List (ModalFormula K)} {B : ModalFormula K} (hgs : IsValidGlobalPart Γ gs)
      (hstep : IsS5AxiomInstance B ∨ B ∈ Γ ∨ (∃ C ∈ gs, C.imp B ∈ gs) ∨ (∃ C ∈ gs, B = C.box)) :
      IsValidGlobalPart Γ (gs ++ [B])

/-- Forward-chronological validity of the local part `ls` of a finite two-part $\mathrm{S5}$
derivation from local premises $S_0$ following a global part `gs` (without necessitation). -/
inductive IsValidLocalPart (S₀ : Set (ModalFormula K)) (gs : List (ModalFormula K)) :
    List (ModalFormula K) → Prop
  /-- The empty local part is valid. -/
  | nil : IsValidLocalPart S₀ gs []
  /-- Append a local step justified as an axiom, a premise in $S_0$, a formula in `gs`, or modus
  ponens from `gs ++ ls` (no necessitation). -/
  | snoc {ls : List (ModalFormula K)} {B : ModalFormula K} (hls : IsValidLocalPart S₀ gs ls)
      (hstep : IsS5AxiomInstance B ∨ B ∈ S₀ ∨ B ∈ gs ∨ (∃ C ∈ gs ++ ls, C.imp B ∈ gs ++ ls)) :
      IsValidLocalPart S₀ gs (ls ++ [B])

/-- Explicit finite two-part Fitting–Mendelsohn proof of $A$ from global premises $\Gamma$ and
local premises $S_0$, divided into `globalSteps` followed by `localSteps` ending in $A$. -/
structure S5FiniteTwoPartProof (Γ S₀ : Set (ModalFormula K)) (A : ModalFormula K) : Type u where
  /-- First part of the derivation: global steps from $\Gamma$ with necessitation allowed. -/
  globalSteps : List (ModalFormula K)
  /-- Second part of the derivation: local steps from $S_0$ without necessitation. -/
  localSteps : List (ModalFormula K)
  /-- Validity of `globalSteps` as a global $\mathrm{S5}$ sequence from $\Gamma$. -/
  validGlobal : IsValidGlobalPart Γ globalSteps
  /-- Validity of `localSteps` as a local $\mathrm{S5}$ sequence over `globalSteps` and $S_0$. -/
  validLocal : IsValidLocalPart S₀ globalSteps localSteps
  /-- The local part is nonempty and terminates with conclusion $A$. -/
  conclusion : localSteps.getLast? = some A

private lemma s5GlobalDerivable_ind {Γ : Set (ModalFormula K)} (P : ModalFormula K → Prop)
    (hPrem : ∀ {A}, A ∈ Γ → P A) (hAx : ∀ {A}, IsS5AxiomInstance A → P A)
    (hMp : ∀ {A B}, S5GlobalDerivable Γ (A.imp B) → S5GlobalDerivable Γ A →
      P (A.imp B) → P A → P B)
    (hNec : ∀ {A}, S5GlobalDerivable Γ A → P A → P A.box)
    {A : ModalFormula K} (h : S5GlobalDerivable Γ A) : P A := by
  induction h with
  | globalPrem hm => exact hPrem hm
  | propK A B => exact hAx (.propK A B) | propS A B C => exact hAx (.propS A B C)
  | topIntro => exact hAx .topIntro | botElim A => exact hAx (.botElim A)
  | andIntro A B => exact hAx (.andIntro A B) | andElimLeft A B => exact hAx (.andElimLeft A B)
  | andElimRight A B => exact hAx (.andElimRight A B)
  | orIntroLeft A B => exact hAx (.orIntroLeft A B)
  | orIntroRight A B => exact hAx (.orIntroRight A B) | orElim A B C => exact hAx (.orElim A B C)
  | negElim A => exact hAx (.negElim A) | negIntro A => exact hAx (.negIntro A)
  | dne A => exact hAx (.dne A) | diaDef A => exact hAx (.diaDef A)
  | axiomK A B => exact hAx (.axiomK A B) | axiomT A => exact hAx (.axiomT A)
  | axiomFour A => exact hAx (.axiomFour A) | axiomS5 A => exact hAx (.axiomS5 A)
  | mp h₁ h₂ ih₁ ih₂ => exact hMp h₁ h₂ ih₁ ih₂ | nec h₁ ih₁ => exact hNec h₁ ih₁

/-- Global cut / substitution of global derivations. -/
theorem S5GlobalDerivable.trans_global {Γ₁ Γ₂ : Set (ModalFormula K)} {A : ModalFormula K}
    (hΓ : ∀ B ∈ Γ₁, S5GlobalDerivable Γ₂ B) (h : S5GlobalDerivable Γ₁ A) :
    S5GlobalDerivable Γ₂ A :=
  s5GlobalDerivable_ind (S5GlobalDerivable Γ₂) (fun hm ↦ hΓ _ hm)
    (fun hax ↦ hax.toS5GlobalDerivable) (fun _ _ ih₁ ih₂ ↦ .mp ih₁ ih₂) (fun _ ih ↦ .nec ih) h

/-- Monotonicity of `S5GlobalDerivable` in the global premise set $\Gamma$. -/
theorem S5GlobalDerivable.mono {Γ₁ Γ₂ : Set (ModalFormula K)} {A : ModalFormula K}
    (hsub : Γ₁ ⊆ Γ₂) (h : S5GlobalDerivable Γ₁ A) : S5GlobalDerivable Γ₂ A :=
  h.trans_global fun _ hm ↦ .globalPrem (hsub hm)

/-- Any pure $\mathrm{S5}$ theorem is globally derivable from any global premise set $\Gamma$. -/
theorem S5GlobalDerivable.of_s5Theorem {Γ : Set (ModalFormula K)} {A : ModalFormula K}
    (h : S5Theorem A) : S5GlobalDerivable Γ A := h.mono (Set.empty_subset Γ)

private lemma isValidGlobalPart_append {Γ : Set (ModalFormula K)} {gs₁ gs₂ : List (ModalFormula K)}
    (h₁ : IsValidGlobalPart Γ gs₁) (h₂ : IsValidGlobalPart Γ gs₂) :
    IsValidGlobalPart Γ (gs₁ ++ gs₂) := by
  induction h₂ with
  | nil => simpa using h₁
  | snoc _ hstep ih =>
    rw [← List.append_assoc]; refine .snoc ih ?_
    rcases hstep with hax | hprem | ⟨C, hC, hCB⟩ | ⟨C, hC, hBox⟩
    exacts [.inl hax, .inr (.inl hprem),
      .inr (.inr (.inl ⟨C, List.mem_append_right _ hC, List.mem_append_right _ hCB⟩)),
      .inr (.inr (.inr ⟨C, List.mem_append_right _ hC, hBox⟩))]

private lemma isValidLocalPart_mono_global {S₀ : Set (ModalFormula K)}
    {gs₁ gs₂ ls : List (ModalFormula K)} (hsub : ∀ x ∈ gs₁, x ∈ gs₂)
    (hls : IsValidLocalPart S₀ gs₁ ls) : IsValidLocalPart S₀ gs₂ ls := by
  induction hls with
  | nil => exact .nil
  | @snoc _ B _ hstep ih =>
    refine .snoc ih ?_
    rcases hstep with hax | hprem | hgs | ⟨C, hC, hCB⟩
    exacts [.inl hax, .inr (.inl hprem), .inr (.inr (.inl (hsub B hgs))),
      .inr (.inr (.inr ⟨C,
        (List.mem_append.mp hC).elim (fun h ↦ List.mem_append_left _ (hsub C h))
          (List.mem_append_right _),
        (List.mem_append.mp hCB).elim (fun h ↦ List.mem_append_left _ (hsub (C.imp B) h))
          (List.mem_append_right _)⟩))]

private lemma isValidLocalPart_append {S₀ : Set (ModalFormula K)}
    {gs ls₁ ls₂ : List (ModalFormula K)}
    (h₁ : IsValidLocalPart S₀ gs ls₁) (h₂ : IsValidLocalPart S₀ gs ls₂) :
    IsValidLocalPart S₀ gs (ls₁ ++ ls₂) := by
  induction h₂ with
  | nil => simpa using h₁
  | snoc _ hstep ih =>
    rw [← List.append_assoc]; refine .snoc ih ?_
    rcases hstep with hax | hprem | hgs | ⟨C, hC, hCB⟩
    exacts [.inl hax, .inr (.inl hprem), .inr (.inr (.inl hgs)),
      .inr (.inr (.inr ⟨C,
        (List.mem_append.mp hC).elim (List.mem_append_left _)
          (fun h ↦ List.mem_append_right _ (List.mem_append_right _ h)),
        (List.mem_append.mp hCB).elim (List.mem_append_left _)
          (fun h ↦ List.mem_append_right _ (List.mem_append_right _ h))⟩))]

private lemma s5GlobalDerivable_of_isValidGlobalPart {Γ : Set (ModalFormula K)}
    {gs : List (ModalFormula K)} (hgs : IsValidGlobalPart Γ gs) :
    ∀ B ∈ gs, S5GlobalDerivable Γ B := by
  induction hgs with
  | nil => exact fun _ h ↦ False.elim (List.not_mem_nil h)
  | snoc _ hstep ih =>
    intro D hD; rcases List.mem_append.mp hD with hmem | hsingle
    · exact ih D hmem
    · rw [List.mem_singleton] at hsingle; subst hsingle
      rcases hstep with hax | hprem | ⟨C, hC, hCB⟩ | ⟨C, hC, rfl⟩
      exacts [hax.toS5GlobalDerivable, .globalPrem hprem, .mp (ih (C.imp D) hCB) (ih C hC),
        .nec (ih C hC)]

private lemma s5TwoPartDerivable_of_isValidLocalPart {Γ S₀ : Set (ModalFormula K)}
    {gs ls : List (ModalFormula K)} (hgs : ∀ B ∈ gs, S5GlobalDerivable Γ B)
    (hls : IsValidLocalPart S₀ gs ls) : ∀ B ∈ ls, S5TwoPartDerivable Γ S₀ B := by
  induction hls with
  | nil => exact fun _ h ↦ False.elim (List.not_mem_nil h)
  | snoc _ hstep ih =>
    intro D hD; rcases List.mem_append.mp hD with hmem | hsingle
    · exact ih D hmem
    · rw [List.mem_singleton] at hsingle; subst hsingle
      rcases hstep with hax | hprem | hBgs | ⟨C, hC, hCB⟩
      exacts [.ofGlobal hax.toS5GlobalDerivable, .localPrem hprem, .ofGlobal (hgs D hBgs),
        .mp ((List.mem_append.mp hCB).elim (fun h ↦ .ofGlobal (hgs (C.imp D) h)) (ih (C.imp D)))
          ((List.mem_append.mp hC).elim (fun h ↦ .ofGlobal (hgs C h)) (ih C))]

private lemma exists_isValidGlobalPart_of_s5GlobalDerivable {Γ : Set (ModalFormula K)}
    {A : ModalFormula K} (h : S5GlobalDerivable Γ A) :
    ∃ gs : List (ModalFormula K), IsValidGlobalPart Γ gs ∧ A ∈ gs :=
  s5GlobalDerivable_ind (fun X ↦ ∃ gs : List (ModalFormula K), IsValidGlobalPart Γ gs ∧ X ∈ gs)
    (fun {B} hm ↦ ⟨[B], .snoc .nil (.inr (.inl hm)), by simp⟩)
    (fun {B} hax ↦ ⟨[B], .snoc .nil (.inl hax), by simp⟩)
    (fun {C D} _ _ ⟨gs₁, hgs₁, hCD⟩ ⟨gs₂, hgs₂, hC⟩ ↦
      ⟨(gs₁ ++ gs₂) ++ [D], .snoc (isValidGlobalPart_append hgs₁ hgs₂)
        (.inr (.inr (.inl ⟨C, List.mem_append_right _ hC, List.mem_append_left _ hCD⟩))),
        by simp⟩)
    (fun {C} _ ⟨gs₁, hgs₁, hC⟩ ↦
      ⟨gs₁ ++ [C.box], .snoc hgs₁ (.inr (.inr (.inr ⟨C, hC, rfl⟩))), by simp⟩) h

/-- Exact equivalence between explicit finite two-part Fitting–Mendelsohn proof sequences
(`S5FiniteTwoPartProof`) and inductive two-part derivability (`S5TwoPartDerivable`). -/
theorem exists_s5FiniteTwoPartProof_iff_s5TwoPartDerivable {Γ S₀ : Set (ModalFormula K)}
    {A : ModalFormula K} :
    Nonempty (S5FiniteTwoPartProof Γ S₀ A) ↔ S5TwoPartDerivable Γ S₀ A := by
  refine ⟨fun ⟨p⟩ ↦ s5TwoPartDerivable_of_isValidLocalPart
    (s5GlobalDerivable_of_isValidGlobalPart p.validGlobal) p.validLocal A
    (List.mem_of_getLast? p.conclusion), fun h ↦ ?_⟩
  induction h with
  | @ofGlobal B hB =>
    obtain ⟨gs, hgs, hBmem⟩ := exists_isValidGlobalPart_of_s5GlobalDerivable hB
    exact ⟨⟨gs, [B], by exact hgs, by exact .snoc .nil (.inr (.inr (.inl hBmem))), by rfl⟩⟩
  | @localPrem B hB =>
    exact ⟨⟨[], [B], by exact .nil, by exact .snoc .nil (.inr (.inl hB)), by rfl⟩⟩
  | @mp C D _ _ ihCD ihC =>
    obtain ⟨p₁⟩ := ihCD; obtain ⟨p₂⟩ := ihC
    have hCDmem : C.imp D ∈ p₁.localSteps := List.mem_of_getLast? p₁.conclusion
    have hCmem : C ∈ p₂.localSteps := List.mem_of_getLast? p₂.conclusion
    let gs : List (ModalFormula K) := p₁.globalSteps ++ p₂.globalSteps
    have hls₁ : IsValidLocalPart S₀ gs p₁.localSteps :=
      isValidLocalPart_mono_global (fun _ hx ↦ List.mem_append_left _ hx) p₁.validLocal
    have hls₂ : IsValidLocalPart S₀ gs p₂.localSteps :=
      isValidLocalPart_mono_global (fun _ hx ↦ List.mem_append_right _ hx) p₂.validLocal
    exact ⟨⟨gs, (p₁.localSteps ++ p₂.localSteps) ++ [D],
      by exact isValidGlobalPart_append p₁.validGlobal p₂.validGlobal,
      by exact .snoc (isValidLocalPart_append hls₁ hls₂) (.inr (.inr (.inr ⟨C,
        List.mem_append_right _ (List.mem_append_right _ hCmem),
        List.mem_append_right _ (List.mem_append_left _ hCDmem)⟩))), by simp⟩⟩

end S5HilbertSystem

section DeductionSoundnessAndCombinators
variable {K : Type u} {W : Type w}

/-- Monotonicity of `S5TwoPartDerivable` in both global and local premise sets. -/
theorem S5TwoPartDerivable.mono {Γ₁ Γ₂ S₁ S₂ : Set (ModalFormula K)} {A : ModalFormula K}
    (hΓ : Γ₁ ⊆ Γ₂) (hS : S₁ ⊆ S₂) (h : S5TwoPartDerivable Γ₁ S₁ A) :
    S5TwoPartDerivable Γ₂ S₂ A := by
  induction h with
  | ofGlobal hg => exact .ofGlobal (hg.mono hΓ)
  | localPrem hm => exact .localPrem (hS hm)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Monotonicity of `S5TwoPartDerivable` in the local premise set $S_0$. -/
theorem S5TwoPartDerivable.mono_local {Γ S₁ S₂ : Set (ModalFormula K)} {A : ModalFormula K}
    (hS : S₁ ⊆ S₂) (h : S5TwoPartDerivable Γ S₁ A) : S5TwoPartDerivable Γ S₂ A :=
  h.mono Set.Subset.rfl hS

/-- Local cut / transitivity of `S5TwoPartDerivable` in the local assumptions. -/
theorem S5TwoPartDerivable.trans_local {Γ S₁ S₂ : Set (ModalFormula K)} {A : ModalFormula K}
    (hS : ∀ B ∈ S₁, S5TwoPartDerivable Γ S₂ B) (h : S5TwoPartDerivable Γ S₁ A) :
    S5TwoPartDerivable Γ S₂ A := by
  induction h with
  | ofGlobal hg => exact .ofGlobal hg
  | localPrem hm => exact hS _ hm
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- When the local premise set is empty, two-part derivability coincides with global derivability.
-/
@[simp, grind =] theorem s5TwoPartDerivable_empty_local_iff {Γ : Set (ModalFormula K)}
    {A : ModalFormula K} : S5TwoPartDerivable Γ ∅ A ↔ S5GlobalDerivable Γ A := by
  refine ⟨fun h ↦ ?_, .ofGlobal⟩
  induction h with
  | ofGlobal hg => exact hg
  | localPrem hm => exact False.elim hm
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Reflexivity of implication $A \to A$ in `S5GlobalDerivable`. -/
theorem S5GlobalDerivable.imp_refl (Γ : Set (ModalFormula K)) (A : ModalFormula K) :
    S5GlobalDerivable Γ (A.imp A) :=
  .mp (.mp (.propS A (A.imp A) A) (.propK A (A.imp A))) (.propK A A)

/-- Reflexivity of implication $A \to A$ in `S5TwoPartDerivable`. -/
theorem S5TwoPartDerivable.imp_refl (Γ S₀ : Set (ModalFormula K)) (A : ModalFormula K) :
    S5TwoPartDerivable Γ S₀ (A.imp A) := .ofGlobal (.imp_refl Γ A)

/-- **Local Deduction Theorem** for two-part $\mathrm{S5}$ derivations: adding $A$ to the local
premises $S_0$ derives $B$ iff $S_0$ derives $A \to B$ over the same global premises $\Gamma$. -/
theorem s5TwoPartDerivable_insert_local_iff_imp {Γ S₀ : Set (ModalFormula K)}
    {A B : ModalFormula K} :
    S5TwoPartDerivable Γ (insert A S₀) B ↔ S5TwoPartDerivable Γ S₀ (A.imp B) := by
  refine ⟨fun h ↦ ?_, fun h ↦ .mp (h.mono_local (Set.subset_insert A S₀))
    (.localPrem (Set.mem_insert A S₀))⟩
  induction h with
  | @ofGlobal D hg => exact .mp (.ofGlobal (.propK D A)) (.ofGlobal hg)
  | @localPrem D hm =>
    rcases Set.mem_insert_iff.mp hm with rfl | hS
    · exact .imp_refl Γ S₀ D
    · exact .mp (.ofGlobal (.propK D A)) (.localPrem hS)
  | @mp C D _ _ ihCD ihC => exact .mp (.mp (.ofGlobal (.propS A C D)) ihCD) ihC

/-- Local deduction theorem specialized to `S5LocalDerivable`. -/
theorem s5LocalDerivable_insert_iff_imp {S₀ : Set (ModalFormula K)} {A B : ModalFormula K} :
    S5LocalDerivable (insert A S₀) B ↔ S5LocalDerivable S₀ (A.imp B) :=
  s5TwoPartDerivable_insert_local_iff_imp

private lemma s5TwoPartDerivable_impChain_of_union {Γ : Set (ModalFormula K)}
    (L : List (ModalFormula K)) {S₀ : Set (ModalFormula K)} {B : ModalFormula K}
    (hd : S5TwoPartDerivable Γ ({C | C ∈ L} ∪ S₀) B) :
    S5TwoPartDerivable Γ S₀ (impChain L B) := by
  induction L generalizing S₀ with
  | nil =>
    have heq : ({C : ModalFormula K | C ∈ ([] : List (ModalFormula K))} ∪ S₀) = S₀ := by ext; simp
    rwa [heq] at hd
  | cons D tl ih =>
    have heq : ({C : ModalFormula K | C ∈ D :: tl} ∪ S₀) = ({C | C ∈ tl} ∪ insert D S₀) := by
      ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff]; grind
    rw [heq] at hd
    exact s5TwoPartDerivable_insert_local_iff_imp.mp (ih hd)

/-- Reduction of two-part derivations to global implication chains: `S5TwoPartDerivable Γ S₀ B`
holds iff some finite list $L$ in $S_0$ satisfies `S5GlobalDerivable Γ (impChain L B)`. -/
theorem s5TwoPartDerivable_iff_exists_impChain {Γ S₀ : Set (ModalFormula K)}
    {B : ModalFormula K} :
    S5TwoPartDerivable Γ S₀ B ↔
      ∃ L : List (ModalFormula K), (∀ C ∈ L, C ∈ S₀) ∧ S5GlobalDerivable Γ (impChain L B) := by
  refine ⟨fun h ↦ ?_, fun ⟨L, hL, hg⟩ ↦ ?_⟩
  · have hfin : ∃ L : List (ModalFormula K),
        (∀ C ∈ L, C ∈ S₀) ∧ S5TwoPartDerivable Γ {C | C ∈ L} B := by
      induction h with
      | ofGlobal hg => exact ⟨[], fun _ hm ↦ False.elim (List.not_mem_nil hm), .ofGlobal hg⟩
      | @localPrem D hm => exact ⟨[D], by simp [hm], .localPrem (by simp)⟩
      | mp _ _ ih₁ ih₂ =>
        obtain ⟨L₁, hL₁, hd₁⟩ := ih₁; obtain ⟨L₂, hL₂, hd₂⟩ := ih₂
        exact ⟨L₁ ++ L₂, fun C hC ↦ (List.mem_append.mp hC).elim (hL₁ C) (hL₂ C),
          .mp (hd₁.mono_local fun _ hx ↦ List.mem_append_left _ hx)
            (hd₂.mono_local fun _ hx ↦ List.mem_append_right _ hx)⟩
    obtain ⟨L, hL, hd⟩ := hfin
    rw [← Set.union_empty {C | C ∈ L}] at hd
    exact ⟨L, hL, s5TwoPartDerivable_empty_local_iff.mp (s5TwoPartDerivable_impChain_of_union L hd)⟩
  · have hrun : ∀ L : List (ModalFormula K), (∀ C ∈ L, C ∈ S₀) →
        S5TwoPartDerivable Γ S₀ (impChain L B) → S5TwoPartDerivable Γ S₀ B := by
      intro L; induction L with
      | nil => exact fun _ hd ↦ hd
      | cons D tl ih =>
        exact fun hmem hd ↦ ih (fun C hC ↦ hmem C (List.mem_cons_of_mem D hC))
          (.mp hd (.localPrem (hmem D List.mem_cons_self)))
    exact hrun L hL (.ofGlobal hg)

/-- Transitivity of implication in `S5TwoPartDerivable`. -/
theorem S5TwoPartDerivable.imp_trans {Γ S₀ : Set (ModalFormula K)} {A B C : ModalFormula K}
    (hAB : S5TwoPartDerivable Γ S₀ (A.imp B)) (hBC : S5TwoPartDerivable Γ S₀ (B.imp C)) :
    S5TwoPartDerivable Γ S₀ (A.imp C) := by
  rw [← s5TwoPartDerivable_insert_local_iff_imp]
  exact .mp (hBC.mono_local (Set.subset_insert A S₀))
    (.mp (hAB.mono_local (Set.subset_insert A S₀)) (.localPrem (Set.mem_insert A S₀)))

/-- Transitivity of implication in `S5GlobalDerivable`. -/
theorem S5GlobalDerivable.imp_trans {Γ : Set (ModalFormula K)} {A B C : ModalFormula K}
    (hAB : S5GlobalDerivable Γ (A.imp B)) (hBC : S5GlobalDerivable Γ (B.imp C)) :
    S5GlobalDerivable Γ (A.imp C) :=
  s5TwoPartDerivable_empty_local_iff.mp
    (S5TwoPartDerivable.imp_trans (.ofGlobal hAB) (.ofGlobal hBC))

/-- Double-negation introduction $A \to \neg\neg A$ in `S5GlobalDerivable`. -/
theorem S5GlobalDerivable.dni (Γ : Set (ModalFormula K)) (A : ModalFormula K) :
    S5GlobalDerivable Γ (A.imp A.neg.neg) := by
  rw [← s5TwoPartDerivable_empty_local_iff, ← s5TwoPartDerivable_insert_local_iff_imp]
  refine .mp (.ofGlobal (.negIntro A.neg)) ?_
  rw [← s5TwoPartDerivable_insert_local_iff_imp]
  exact .mp (.mp (.ofGlobal (.negElim A)) (.localPrem (Set.mem_insert _ _)))
    (.localPrem (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))

/-- Contraposition schema $(A \to B) \to (\neg B \to \neg A)$ in `S5GlobalDerivable`. -/
theorem S5GlobalDerivable.contrapos (Γ : Set (ModalFormula K)) (A B : ModalFormula K) :
    S5GlobalDerivable Γ ((A.imp B).imp (B.neg.imp A.neg)) := by
  rw [← s5TwoPartDerivable_empty_local_iff, ← s5TwoPartDerivable_insert_local_iff_imp,
    ← s5TwoPartDerivable_insert_local_iff_imp]
  refine .mp (.ofGlobal (.negIntro A)) ?_
  rw [← s5TwoPartDerivable_insert_local_iff_imp]
  exact .mp (.mp (.ofGlobal (.negElim B))
      (.localPrem (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
    (.mp (.localPrem (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
      (.localPrem (Set.mem_insert _ _)))

/-- Introduction of `modalIff A B` from $A \to B$ and $B \to A$ in `S5GlobalDerivable`. -/
theorem S5GlobalDerivable.modalIff_intro {Γ : Set (ModalFormula K)} {A B : ModalFormula K}
    (h₁ : S5GlobalDerivable Γ (A.imp B)) (h₂ : S5GlobalDerivable Γ (B.imp A)) :
    S5GlobalDerivable Γ (modalIff A B) :=
  .mp (.mp (.andIntro (A.imp B) (B.imp A)) h₁) h₂

/-- Forward projection $A \to B$ from `modalIff A B` in `S5GlobalDerivable`. -/
theorem S5GlobalDerivable.modalIff_mp {Γ : Set (ModalFormula K)} {A B : ModalFormula K}
    (h : S5GlobalDerivable Γ (modalIff A B)) : S5GlobalDerivable Γ (A.imp B) :=
  .mp (.andElimLeft (A.imp B) (B.imp A)) h

/-- Backward projection $B \to A$ from `modalIff A B` in `S5GlobalDerivable`. -/
theorem S5GlobalDerivable.modalIff_mpr {Γ : Set (ModalFormula K)} {A B : ModalFormula K}
    (h : S5GlobalDerivable Γ (modalIff A B)) : S5GlobalDerivable Γ (B.imp A) :=
  .mp (.andElimRight (A.imp B) (B.imp A)) h

/-- Monotonicity of $\Box$ over globally derivable implications. -/
theorem S5GlobalDerivable.box_imp {Γ : Set (ModalFormula K)} {A B : ModalFormula K}
    (h : S5GlobalDerivable Γ (A.imp B)) : S5GlobalDerivable Γ (A.box.imp B.box) :=
  .mp (.axiomK A B) (.nec h)

/-- Distributing $\Box$ across `impChain`. -/
theorem S5GlobalDerivable.box_impChain_dist (Γ : Set (ModalFormula K))
    (L : List (ModalFormula K)) (A : ModalFormula K) :
    S5GlobalDerivable Γ ((impChain L A).box.imp (impChain (L.map ModalFormula.box) A.box)) := by
  induction L with
  | nil => exact .imp_refl Γ A.box
  | cons B tl ih =>
    rw [List.map_cons, impChain_cons, impChain_cons]
    refine .imp_trans (.axiomK B (impChain tl A)) ?_
    rw [← s5TwoPartDerivable_empty_local_iff, ← s5TwoPartDerivable_insert_local_iff_imp]
    exact S5TwoPartDerivable.imp_trans (.localPrem (Set.mem_insert _ _)) (.ofGlobal ih)

/-- Necessitated implication distributes over possibility: $\Box(A \to B) \to (\Diamond A \to
\Diamond B)$. -/
theorem S5GlobalDerivable.box_imp_dia (Γ : Set (ModalFormula K)) (A B : ModalFormula K) :
    S5GlobalDerivable Γ ((A.imp B).box.imp (A.dia.imp B.dia)) := by
  have hbox : S5GlobalDerivable Γ ((A.imp B).box.imp (A.neg.box.neg.imp B.neg.box.neg)) :=
    .imp_trans (.imp_trans (.box_imp (.contrapos Γ A B)) (.axiomK B.neg A.neg))
      (.contrapos Γ B.neg.box A.neg.box)
  rw [← s5TwoPartDerivable_empty_local_iff, ← s5TwoPartDerivable_insert_local_iff_imp]
  have hmid : S5TwoPartDerivable Γ (insert (A.imp B).box ∅) (A.neg.box.neg.imp B.neg.box.neg) :=
    .mp (.ofGlobal hbox) (.localPrem (Set.mem_insert _ _))
  exact S5TwoPartDerivable.imp_trans
    (S5TwoPartDerivable.imp_trans (.ofGlobal (.modalIff_mp (.diaDef A))) hmid)
    (.ofGlobal (.modalIff_mpr (.diaDef B)))

/-- Local rule form of $\Box(A \to B) \to (\Diamond A \to \Diamond B)$ in `S5TwoPartDerivable`. -/
theorem S5TwoPartDerivable.dia_imp_dia_of_box_imp {Γ S₀ : Set (ModalFormula K)}
    {A B : ModalFormula K} (h : S5TwoPartDerivable Γ S₀ (A.imp B).box) :
    S5TwoPartDerivable Γ S₀ (A.dia.imp B.dia) := .mp (.ofGlobal (.box_imp_dia Γ A B)) h

/-- Monotonicity of $\Diamond$ over globally derivable implications. -/
theorem S5GlobalDerivable.dia_imp {Γ : Set (ModalFormula K)} {A B : ModalFormula K}
    (h : S5GlobalDerivable Γ (A.imp B)) : S5GlobalDerivable Γ (A.dia.imp B.dia) :=
  .mp (.box_imp_dia Γ A B) (.nec h)

/-- Exported $\mathrm{S5}$ reduction schema $\Diamond\Box A \to \Box A$ in `S5GlobalDerivable`. -/
theorem S5GlobalDerivable.dia_box_imp_box (Γ : Set (ModalFormula K)) (A : ModalFormula K) :
    S5GlobalDerivable Γ (A.box.dia.imp A.box) := .axiomS5 A

/-- Dual $\mathrm{T}$ theorem $A \to \Diamond A$ in `S5GlobalDerivable`. -/
theorem S5GlobalDerivable.imp_dia (Γ : Set (ModalFormula K)) (A : ModalFormula K) :
    S5GlobalDerivable Γ (A.imp A.dia) :=
  .imp_trans (.imp_trans (.dni Γ A) (.mp (.contrapos Γ _ _) (.axiomT A.neg)))
    (.modalIff_mpr (.diaDef A))

/-- Syntactic $\mathrm{S5}$ theorem $\Box A \leftrightarrow \Box\Box A$. -/
theorem s5Theorem_box_iff_box_box (A : ModalFormula K) : S5Theorem (modalIff A.box A.box.box) :=
  S5GlobalDerivable.modalIff_intro (.axiomFour A) (.axiomT A.box)

/-- Universe-polymorphic soundness of `S5GlobalDerivable` over arbitrary $W : \mathrm{Type}\;w$. -/
theorem S5GlobalDerivable.validInModel {Γ : Set (ModalFormula K)} {A : ModalFormula K}
    (hd : S5GlobalDerivable Γ A) {R : SetRel W W} (hR : IsS5Frame R) {V : K → Set W}
    (hΓ : ValidInModelSet R V Γ) : A.ValidInModel R V := by
  induction hd with
  | globalPrem hm => exact hΓ _ hm
  | propK A B => intro w; simp only [ModalFormula.satisfies_imp]; exact fun hA _ ↦ hA
  | propS A B C =>
    intro w; simp only [ModalFormula.satisfies_imp]; exact fun h₁ h₂ hA ↦ h₁ hA (h₂ hA)
  | topIntro => exact ModalFormula.satisfies_top R V
  | botElim A => intro w; simp
  | andIntro A B =>
    intro w; simp only [ModalFormula.satisfies_imp, ModalFormula.satisfies_and]
    exact fun hA hB ↦ ⟨hA, hB⟩
  | andElimLeft A B =>
    intro w; simp only [ModalFormula.satisfies_imp, ModalFormula.satisfies_and]; exact And.left
  | andElimRight A B =>
    intro w; simp only [ModalFormula.satisfies_imp, ModalFormula.satisfies_and]; exact And.right
  | orIntroLeft A B =>
    intro w; simp only [ModalFormula.satisfies_imp, ModalFormula.satisfies_or]; exact Or.inl
  | orIntroRight A B =>
    intro w; simp only [ModalFormula.satisfies_imp, ModalFormula.satisfies_or]; exact Or.inr
  | orElim A B C =>
    intro w; simp only [ModalFormula.satisfies_imp, ModalFormula.satisfies_or]
    exact fun hAC hBC hAB ↦ hAB.elim hAC hBC
  | negElim A =>
    intro w; simp only [ModalFormula.satisfies_imp, ModalFormula.satisfies_neg,
      ModalFormula.satisfies_bot]; exact fun hn hA ↦ hn hA
  | negIntro A =>
    intro w; simp only [ModalFormula.satisfies_imp, ModalFormula.satisfies_neg,
      ModalFormula.satisfies_bot]; exact id
  | dne A => intro w; classical simp
  | diaDef A => intro w; rw [satisfies_modalIff]; exact ModalFormula.satisfies_neg_box_neg.symm
  | axiomK A B => exact ModalFormula.validOnFrame_box_imp_dist R A B V
  | axiomT A =>
    rcases hR with ⟨hRefl, _, _⟩
    exact @ModalFormula.validOnFrame_axiomT_of_isRefl K W R hRefl A V
  | axiomFour A =>
    rcases hR with ⟨_, hTrans, _⟩
    exact @ModalFormula.validOnFrame_axiomFour_of_isTrans K W R hTrans A V
  | axiomS5 A => exact validOnFrame_s5Axiom_of_isS5Frame hR A V
  | mp _ _ ih₁ ih₂ => exact ModalFormula.ValidInModel.mp ih₁ ih₂
  | nec _ ih => exact ih.box

/-- Soundness of `S5GlobalDerivable` with respect to `S5GlobalConsequence`. -/
theorem S5GlobalDerivable.sound {Γ : Set (ModalFormula K)} {A : ModalFormula K}
    (hd : S5GlobalDerivable Γ A) : S5GlobalConsequence Γ A :=
  fun _ _ hR _ hΓ ↦ hd.validInModel hR hΓ

/-- Universe-polymorphic soundness of `S5TwoPartDerivable` over arbitrary $W : \mathrm{Type}\;w$. -/
theorem S5TwoPartDerivable.satisfies {Γ S₀ : Set (ModalFormula K)} {A : ModalFormula K}
    (hd : S5TwoPartDerivable Γ S₀ A) {R : SetRel W W} (hR : IsS5Frame R) {V : K → Set W}
    (hΓ : ValidInModelSet R V Γ) {w : W} (hS : SatisfiesSet R V w S₀) :
    A.Satisfies R V w := by
  induction hd with
  | ofGlobal hg => exact hg.validInModel hR hΓ w
  | localPrem hm => exact hS _ hm
  | mp _ _ ih₁ ih₂ => exact ModalFormula.satisfies_imp.mp ih₁ ih₂

/-- Soundness of `S5TwoPartDerivable` with respect to `S5TwoTierConsequence`. -/
theorem S5TwoPartDerivable.sound {Γ S₀ : Set (ModalFormula K)} {A : ModalFormula K}
    (hd : S5TwoPartDerivable Γ S₀ A) : S5TwoTierConsequence Γ S₀ A :=
  fun _ _ hR _ hΓ _ hS ↦ hd.satisfies hR hΓ hS

/-- Soundness of `S5LocalDerivable` with respect to `S5LocalConsequence`. -/
theorem S5LocalDerivable.sound {S₀ : Set (ModalFormula K)} {A : ModalFormula K}
    (hd : S5LocalDerivable S₀ A) : S5LocalConsequence S₀ A :=
  s5LocalConsequence_iff_s5TwoTierConsequence.mpr (S5TwoPartDerivable.sound hd)

/-- Failure of the classical deduction theorem for `S5GlobalDerivable`: $\{p_k\}$ globally derives
$\Box p_k$, yet $p_k \to \Box p_k$ is not derivable from $\emptyset$. -/
theorem not_s5GlobalDerivable_deduction (k : K) :
    S5GlobalDerivable ({ModalFormula.var k} : Set (ModalFormula K)) (ModalFormula.var k).box ∧
      ¬ S5GlobalDerivable ∅ ((ModalFormula.var k).imp (ModalFormula.var k).box) :=
  ⟨.nec (.globalPrem rfl), fun h ↦ (not_s5GlobalConsequence_imp_of_singleton k).2 h.sound⟩

/-- Applying unrestricted necessitation to local assumptions harms the modal consequence relation:
any consequence relation `Der` containing local premises, satisfying deduction, and closed under
unrestricted necessitation derives $p_k \to \Box p_k$ from $\emptyset$ and violates local
$\mathrm{S5}$ soundness. -/
theorem s5_collapse_of_unrestricted_local_nec
    (Der : Set (ModalFormula K) → ModalFormula K → Prop)
    (hPrem : ∀ (S₀ : Set (ModalFormula K)) (A : ModalFormula K), A ∈ S₀ → Der S₀ A)
    (hDed : ∀ (S₀ : Set (ModalFormula K)) (A B : ModalFormula K),
      Der (insert A S₀) B → Der S₀ (A.imp B))
    (hNec : ∀ (S₀ : Set (ModalFormula K)) (A : ModalFormula K), Der S₀ A → Der S₀ A.box)
    (k : K) :
    Der ∅ ((ModalFormula.var k).imp (ModalFormula.var k).box) ∧
      ¬ S5LocalConsequence ∅ ((ModalFormula.var k).imp (ModalFormula.var k).box) := by
  refine ⟨hDed ∅ (ModalFormula.var k) (ModalFormula.var k).box
      (hNec (insert (ModalFormula.var k) ∅) (ModalFormula.var k)
        (hPrem _ _ (Set.mem_insert _ _))), fun hsem ↦ ?_⟩
  have hIns := s5LocalConsequence_insert_iff_imp.mpr hsem
  exact not_s5LocalConsequence_singleton_box k fun W R hR V w hw ↦
    hIns W R hR V w
      (satisfiesSet_insert.mpr ⟨satisfiesSet_singleton.mp hw, satisfiesSet_empty R V w⟩)

end DeductionSoundnessAndCombinators

section CanonicalCompleteness
variable {K : Type u}

private def IsTwoPartConsistent (Γ S₀ : Set (ModalFormula K)) : Prop :=
  ¬ S5TwoPartDerivable Γ S₀ .bot

private lemma exists_mem_chain_of_list {α : Type u} {c : Set (Set α)}
    (hc : IsChain (· ⊆ ·) c) {s₀ : Set α} (hs₀ : s₀ ∈ c) (L : List α)
    (hL : ∀ x ∈ L, x ∈ ⋃₀ c) : ∃ s ∈ c, ∀ x ∈ L, x ∈ s := by
  induction L with
  | nil => exact ⟨s₀, hs₀, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons a tl ih =>
    obtain ⟨s₁, hs₁, ha⟩ := Set.mem_sUnion.mp (hL a List.mem_cons_self)
    obtain ⟨s₂, hs₂, htl⟩ := ih (fun x hx ↦ hL x (List.mem_cons_of_mem a hx))
    rcases eq_or_ne s₁ s₂ with rfl | hne
    · exact ⟨s₁, hs₁, fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ ha) (htl x)⟩
    · rcases hc hs₁ hs₂ hne with h12 | h21
      · exact ⟨s₂, hs₂, fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ h12 ha) (htl x)⟩
      · exact ⟨s₁, hs₁, fun x hx ↦
          (List.mem_cons.mp hx).elim (fun e ↦ e ▸ ha) (fun hxt ↦ h21 (htl x hxt))⟩

private lemma lindenbaum_twoPart {Γ S₀ : Set (ModalFormula K)}
    (hcons : IsTwoPartConsistent Γ S₀) :
    ∃ Δ : Set (ModalFormula K), S₀ ⊆ Δ ∧ Maximal (IsTwoPartConsistent Γ) Δ := by
  refine zorn_subset_nonempty {S | IsTwoPartConsistent Γ S} ?_ S₀ hcons
  intro c hcS hchain ⟨s₀, hs₀⟩
  refine ⟨⋃₀ c, fun hbot ↦ ?_, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
  obtain ⟨L, hL, hg⟩ := s5TwoPartDerivable_iff_exists_impChain.mp hbot
  obtain ⟨s, hs, hLs⟩ := exists_mem_chain_of_list hchain hs₀ L hL
  exact hcS hs (s5TwoPartDerivable_iff_exists_impChain.mpr ⟨L, hLs, hg⟩)

private abbrev CanonicalWorld (Γ : Set (ModalFormula K)) : Type u :=
  {Δ : Set (ModalFormula K) // Maximal (IsTwoPartConsistent Γ) Δ}

private def canonicalRel (Γ : Set (ModalFormula K)) :
    SetRel (CanonicalWorld Γ) (CanonicalWorld Γ) :=
  {p | ∀ A : ModalFormula K, A.box ∈ p.1.1 → A ∈ p.2.1}

private def canonicalVal (Γ : Set (ModalFormula K)) (k : K) : Set (CanonicalWorld Γ) :=
  {Δ | ModalFormula.var k ∈ Δ.1}

private lemma mcs_closed {Γ : Set (ModalFormula K)} (Δ : CanonicalWorld Γ) {A : ModalFormula K} :
    S5TwoPartDerivable Γ Δ.1 A ↔ A ∈ Δ.1 := by
  refine ⟨fun hA ↦ ?_, .localPrem⟩
  have hcons : IsTwoPartConsistent Γ (insert A Δ.1) := fun hbot ↦
    Δ.2.prop (.mp (s5TwoPartDerivable_insert_local_iff_imp.mp hbot) hA)
  exact Δ.2.2 hcons (Set.subset_insert A Δ.1) (Set.mem_insert A Δ.1)

private lemma mcs_ofGlobal {Γ : Set (ModalFormula K)} (Δ : CanonicalWorld Γ) {A : ModalFormula K}
    (hg : S5GlobalDerivable Γ A) : A ∈ Δ.1 := (mcs_closed Δ).mp (.ofGlobal hg)

private lemma mcs_mp {Γ : Set (ModalFormula K)} (Δ : CanonicalWorld Γ) {A B : ModalFormula K}
    (hAB : A.imp B ∈ Δ.1) (hA : A ∈ Δ.1) : B ∈ Δ.1 :=
  (mcs_closed Δ).mp (.mp (.localPrem hAB) (.localPrem hA))

private lemma mcs_neg_iff {Γ : Set (ModalFormula K)} (Δ : CanonicalWorld Γ)
    (A : ModalFormula K) : A.neg ∈ Δ.1 ↔ A ∉ Δ.1 := by
  refine ⟨fun hn hA ↦ Δ.2.prop (.mp (.mp (.ofGlobal (.negElim A)) (.localPrem hn)) (.localPrem hA)),
    fun hnot ↦ ?_⟩
  have hbot : S5TwoPartDerivable Γ (insert A Δ.1) .bot := by
    classical by_contra hcons
    exact hnot (Δ.2.2 hcons (Set.subset_insert A Δ.1) (Set.mem_insert A Δ.1))
  exact (mcs_closed Δ).mp (.mp (.ofGlobal (.negIntro A))
    (s5TwoPartDerivable_insert_local_iff_imp.mp hbot))

private lemma mcs_and_iff {Γ : Set (ModalFormula K)} (Δ : CanonicalWorld Γ)
    (A B : ModalFormula K) : A.and B ∈ Δ.1 ↔ A ∈ Δ.1 ∧ B ∈ Δ.1 :=
  ⟨fun hab ↦ ⟨mcs_mp Δ (mcs_ofGlobal Δ (.andElimLeft A B)) hab,
      mcs_mp Δ (mcs_ofGlobal Δ (.andElimRight A B)) hab⟩,
    fun ⟨ha, hb⟩ ↦ mcs_mp Δ (mcs_mp Δ (mcs_ofGlobal Δ (.andIntro A B)) ha) hb⟩

private lemma mcs_or_iff {Γ : Set (ModalFormula K)} (Δ : CanonicalWorld Γ)
    (A B : ModalFormula K) : A.or B ∈ Δ.1 ↔ A ∈ Δ.1 ∨ B ∈ Δ.1 := by
  refine ⟨fun hab ↦ ?_, fun h ↦ h.elim
    (fun ha ↦ mcs_mp Δ (mcs_ofGlobal Δ (.orIntroLeft A B)) ha)
    (fun hb ↦ mcs_mp Δ (mcs_ofGlobal Δ (.orIntroRight A B)) hb)⟩
  classical by_contra hnor; push Not at hnor
  have hAn := mcs_mp Δ (mcs_ofGlobal Δ (.negElim A)) ((mcs_neg_iff Δ A).mpr hnor.1)
  have hBn := mcs_mp Δ (mcs_ofGlobal Δ (.negElim B)) ((mcs_neg_iff Δ B).mpr hnor.2)
  exact Δ.2.prop (.localPrem
    (mcs_mp Δ (mcs_mp Δ (mcs_mp Δ (mcs_ofGlobal Δ (.orElim A B .bot)) hAn) hBn) hab))

private lemma mcs_box_iff {Γ : Set (ModalFormula K)} (Δ : CanonicalWorld Γ)
    (A : ModalFormula K) :
    A.box ∈ Δ.1 ↔ ∀ Δ' : CanonicalWorld Γ, (Δ, Δ') ∈ canonicalRel Γ → A ∈ Δ'.1 := by
  refine ⟨fun hbox Δ' hrel ↦ hrel A hbox, fun hall ↦ ?_⟩
  classical by_contra hnotbox
  let S₁ : Set (ModalFormula K) := insert A.neg {B : ModalFormula K | B.box ∈ Δ.1}
  have hcons : IsTwoPartConsistent Γ S₁ := by
    intro hbot
    have hA : S5TwoPartDerivable Γ {B : ModalFormula K | B.box ∈ Δ.1} A :=
      .mp (.ofGlobal (.dne A)) (.mp (.ofGlobal (.negIntro A.neg))
        (s5TwoPartDerivable_insert_local_iff_imp.mp hbot))
    obtain ⟨L, hL, hg⟩ := s5TwoPartDerivable_iff_exists_impChain.mp hA
    have hgBox : S5GlobalDerivable Γ (impChain (L.map ModalFormula.box) A.box) :=
      .mp (.box_impChain_dist Γ L A) (.nec hg)
    have hLΔ : ∀ C ∈ L.map ModalFormula.box, C ∈ Δ.1 := by
      intro C hC; obtain ⟨B, hBL, rfl⟩ := List.mem_map.mp hC; exact hL B hBL
    exact hnotbox ((mcs_closed Δ).mp
      (s5TwoPartDerivable_iff_exists_impChain.mpr ⟨L.map ModalFormula.box, hLΔ, hgBox⟩))
  obtain ⟨S, hsub, hmax⟩ := lindenbaum_twoPart hcons
  let Δ' : CanonicalWorld Γ := ⟨S, hmax⟩
  exact (mcs_neg_iff Δ' A).mp (hsub (Set.mem_insert A.neg _))
    (hall Δ' fun B hB ↦ hsub (Set.mem_insert_of_mem A.neg hB))

private lemma mcs_dia_iff {Γ : Set (ModalFormula K)} (Δ : CanonicalWorld Γ)
    (A : ModalFormula K) :
    A.dia ∈ Δ.1 ↔ ∃ Δ' : CanonicalWorld Γ, (Δ, Δ') ∈ canonicalRel Γ ∧ A ∈ Δ'.1 := by
  have heq : A.dia ∈ Δ.1 ↔ A.neg.box.neg ∈ Δ.1 :=
    ⟨mcs_mp Δ (mcs_ofGlobal Δ (.modalIff_mp (.diaDef A))),
      mcs_mp Δ (mcs_ofGlobal Δ (.modalIff_mpr (.diaDef A)))⟩
  rw [heq, mcs_neg_iff, mcs_box_iff]
  classical push Not
  exact exists_congr fun Δ' ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ Classical.not_not.mp (mt (mcs_neg_iff Δ' A).mpr h),
      fun h hneg ↦ (mcs_neg_iff Δ' A).mp hneg h⟩

private lemma isS5Frame_canonicalRel (Γ : Set (ModalFormula K)) :
    IsS5Frame (canonicalRel Γ) := by
  refine ⟨⟨fun Δ A hA ↦ mcs_mp Δ (mcs_ofGlobal Δ (.axiomT A)) hA⟩,
    ⟨fun Δ₁ Δ₂ Δ₃ h12 h23 A hA ↦
      h23 A (h12 A.box (mcs_mp Δ₁ (mcs_ofGlobal Δ₁ (.axiomFour A)) hA))⟩,
    ⟨fun Δ₁ Δ₂ h12 A hA ↦ ?_⟩⟩
  have hdia : A.box.dia ∈ Δ₁.1 := (mcs_dia_iff Δ₁ A.box).mpr ⟨Δ₂, h12, hA⟩
  exact mcs_mp Δ₁ (mcs_ofGlobal Δ₁ (.axiomT A))
    (mcs_mp Δ₁ (mcs_ofGlobal Δ₁ (.axiomS5 A)) hdia)

private lemma canonical_truth_lemma {Γ : Set (ModalFormula K)} (A : ModalFormula K)
    (Δ : CanonicalWorld Γ) :
    A.Satisfies (canonicalRel Γ) (canonicalVal Γ) Δ ↔ A ∈ Δ.1 := by
  induction A generalizing Δ with
  | var k => rfl
  | top => simp only [ModalFormula.satisfies_top, true_iff]; exact mcs_ofGlobal Δ .topIntro
  | bot => simp only [ModalFormula.satisfies_bot, false_iff]; exact fun h ↦ Δ.2.prop (.localPrem h)
  | and B C ihB ihC => rw [ModalFormula.satisfies_and, ihB, ihC, mcs_and_iff]
  | or B C ihB ihC => rw [ModalFormula.satisfies_or, ihB, ihC, mcs_or_iff]
  | neg B ihB => rw [ModalFormula.satisfies_neg, ihB, mcs_neg_iff]
  | box B ihB => simp only [ModalFormula.satisfies_box, ihB, mcs_box_iff]
  | dia B ihB => simp only [ModalFormula.satisfies_dia, ihB, mcs_dia_iff]

/-- **Strong Soundness and Completeness** of two-part Fitting–Mendelsohn $\mathrm{S5}$ derivations
with respect to two-tier $\mathrm{S5}$ Kripke consequence. -/
theorem s5TwoPartDerivable_iff_s5TwoTierConsequence {Γ S₀ : Set (ModalFormula K)}
    {A : ModalFormula K} :
    S5TwoPartDerivable Γ S₀ A ↔ S5TwoTierConsequence Γ S₀ A := by
  refine ⟨S5TwoPartDerivable.sound, fun hsem ↦ ?_⟩
  classical by_contra hnot
  have hcons : IsTwoPartConsistent Γ (insert A.neg S₀) := fun hbot ↦
    hnot (.mp (.ofGlobal (.dne A)) (.mp (.ofGlobal (.negIntro A.neg))
      (s5TwoPartDerivable_insert_local_iff_imp.mp hbot)))
  obtain ⟨S, hsub, hmax⟩ := lindenbaum_twoPart hcons
  let Δ : CanonicalWorld Γ := ⟨S, hmax⟩
  have hValidΓ : ValidInModelSet (canonicalRel Γ) (canonicalVal Γ) Γ :=
    fun B hB Δ' ↦ (canonical_truth_lemma B Δ').mpr (mcs_ofGlobal Δ' (.globalPrem hB))
  have hSatS : SatisfiesSet (canonicalRel Γ) (canonicalVal Γ) Δ S₀ :=
    fun B hB ↦ (canonical_truth_lemma B Δ).mpr (hsub (Set.mem_insert_of_mem A.neg hB))
  have hSatA := hsem (CanonicalWorld Γ) (canonicalRel Γ) (isS5Frame_canonicalRel Γ)
    (canonicalVal Γ) hValidΓ Δ hSatS
  exact (mcs_neg_iff Δ A).mp (hsub (Set.mem_insert A.neg S₀))
    ((canonical_truth_lemma A Δ).mp hSatA)

/-- **Strong Soundness and Completeness** of local $\mathrm{S5}$ derivations (`S5LocalDerivable`)
with respect to local $\mathrm{S5}$ Kripke consequence (`S5LocalConsequence`). -/
theorem s5LocalDerivable_iff_s5LocalConsequence {S₀ : Set (ModalFormula K)}
    {A : ModalFormula K} : S5LocalDerivable S₀ A ↔ S5LocalConsequence S₀ A := by
  rw [s5LocalDerivable_iff, s5LocalConsequence_iff_s5TwoTierConsequence,
    s5TwoPartDerivable_iff_s5TwoTierConsequence]

/-- **Strong Soundness and Completeness** of global $\mathrm{S5}$ derivations (`S5GlobalDerivable`)
with respect to global $\mathrm{S5}$ Kripke consequence (`S5GlobalConsequence`). -/
theorem s5GlobalDerivable_iff_s5GlobalConsequence {Γ : Set (ModalFormula K)}
    {A : ModalFormula K} : S5GlobalDerivable Γ A ↔ S5GlobalConsequence Γ A := by
  rw [← s5TwoPartDerivable_empty_local_iff, s5GlobalConsequence_iff_s5TwoTierConsequence,
    s5TwoPartDerivable_iff_s5TwoTierConsequence]

/-- Soundness and completeness of pure $\mathrm{S5}$ theoremhood (`S5Theorem`) with respect to
frame validity across all $\mathrm{S5}$ frames in `Type u`. -/
theorem s5Theorem_iff_validOnAllS5Frames {A : ModalFormula K} :
    S5Theorem A ↔ ∀ (W : Type u) (R : SetRel W W), IsS5Frame R → A.ValidOnFrame R := by
  rw [s5Theorem_iff, s5GlobalDerivable_iff_s5GlobalConsequence]
  simp [S5GlobalConsequence, ModalFormula.validOnFrame_iff, ModalFormula.validInModel_iff]

/-- Universe-independent semantic transfer for `S5TwoTierConsequence` to any `W : Type w`. -/
theorem S5TwoTierConsequence.satisfies_any_univ {Γ S₀ : Set (ModalFormula K)}
    {A : ModalFormula K} (h : S5TwoTierConsequence Γ S₀ A) {W : Type w} {R : SetRel W W}
    (hR : IsS5Frame R) {V : K → Set W} (hΓ : ValidInModelSet R V Γ) {w : W}
    (hS : SatisfiesSet R V w S₀) : A.Satisfies R V w :=
  (s5TwoPartDerivable_iff_s5TwoTierConsequence.mpr h).satisfies hR hΓ hS

/-- Derived Brouwer schema $A \to \Box\Diamond A$ in `S5GlobalDerivable`. -/
theorem S5GlobalDerivable.axiomB (Γ : Set (ModalFormula K)) (A : ModalFormula K) :
    S5GlobalDerivable Γ (A.imp A.dia.box) := by
  refine .of_s5Theorem (s5Theorem_iff_validOnAllS5Frames.mpr fun W R hR V ↦ ?_)
  rcases hR with ⟨_, _, hSymm⟩
  exact @ModalFormula.validOnFrame_axiomB_of_isSymm K W R hSymm A V

/-- Derived negative-introspection schema $\Diamond A \to \Box\Diamond A$ in `S5GlobalDerivable`. -/
theorem S5GlobalDerivable.axiomFive (Γ : Set (ModalFormula K)) (A : ModalFormula K) :
    S5GlobalDerivable Γ (A.dia.imp A.dia.box) :=
  .of_s5Theorem (s5Theorem_iff_validOnAllS5Frames.mpr fun _ _ hR V ↦
    ModalFormula.validOnFrame_axiomFive_of_isEuclidean hR.isEuclidean A V)

end CanonicalCompleteness

section NecessitatedPrefixingInS5
variable {K : Type u}

private lemma s5LocalDerivable_and_box_of_s5GlobalDerivable {Γ : Set (ModalFormula K)}
    {A : ModalFormula K} (h : S5GlobalDerivable Γ A) :
    S5LocalDerivable (boxSet Γ) A ∧ S5LocalDerivable (boxSet Γ) A.box :=
  s5GlobalDerivable_ind
    (fun X ↦ S5LocalDerivable (boxSet Γ) X ∧ S5LocalDerivable (boxSet Γ) X.box)
    (fun {B} hB ↦
      have hBbox : S5LocalDerivable (boxSet Γ) B.box := .localPrem ⟨B, hB, rfl⟩
      ⟨.mp (.ofGlobal (.axiomT B)) hBbox, hBbox⟩)
    (fun hax ↦ ⟨.ofGlobal hax.toS5GlobalDerivable, .ofGlobal (.nec hax.toS5GlobalDerivable)⟩)
    (fun {C D} _ _ ihCD ihC ↦
      ⟨.mp ihCD.1 ihC.1, .mp (.mp (.ofGlobal (.axiomK C D)) ihCD.2) ihC.2⟩)
    (fun {C} _ ihC ↦ ⟨ihC.2, .mp (.ofGlobal (.axiomFour C)) ihC.2⟩) h

/-- **Syntactic $\mathrm{S5}$ Prefixing Theorem**: global derivability of $A$ from $\Gamma$ (with
necessitation) is equivalent to local derivability of $A$ from $\Box\Gamma$ (without necessitation
on assumptions). -/
theorem s5GlobalDerivable_iff_s5LocalDerivable_boxSet {Γ : Set (ModalFormula K)}
    {A : ModalFormula K} : S5GlobalDerivable Γ A ↔ S5LocalDerivable (boxSet Γ) A := by
  refine ⟨fun h ↦ (s5LocalDerivable_and_box_of_s5GlobalDerivable h).1, fun h ↦ ?_⟩
  have hlift : S5TwoPartDerivable Γ ∅ A :=
    S5TwoPartDerivable.trans_local
      (fun C hC ↦ by rcases hC with ⟨B, hB, rfl⟩; exact .ofGlobal (.nec (.globalPrem hB)))
      (S5TwoPartDerivable.mono (Set.empty_subset Γ) Set.Subset.rfl h)
  exact s5TwoPartDerivable_empty_local_iff.mp hlift

/-- General two-part syntactic prefixing equivalence: `S5TwoPartDerivable Γ S₀ A` coincides with
purely local $\mathrm{S5}$ derivability from $\Box\Gamma \cup S_0$. -/
theorem s5TwoPartDerivable_iff_s5LocalDerivable_boxSet_union {Γ S₀ : Set (ModalFormula K)}
    {A : ModalFormula K} :
    S5TwoPartDerivable Γ S₀ A ↔ S5LocalDerivable (boxSet Γ ∪ S₀) A := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | ofGlobal hg =>
      exact S5TwoPartDerivable.mono_local Set.subset_union_left
        (s5GlobalDerivable_iff_s5LocalDerivable_boxSet.mp hg)
    | localPrem hm => exact .localPrem (.inr hm)
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  · refine S5TwoPartDerivable.trans_local (fun C hC ↦ ?_)
      (S5TwoPartDerivable.mono (Set.empty_subset Γ) Set.Subset.rfl h)
    rcases hC with ⟨B, hB, rfl⟩ | hS
    exacts [.ofGlobal (.nec (.globalPrem hB)), .localPrem hS]

/-- Direct generated-component proof of **Semantic $\mathrm{S5}$ Prefixing**: global $\mathrm{S5}$
consequence from $\Gamma$ coincides with local $\mathrm{S5}$ consequence from $\Box\Gamma$. -/
theorem s5GlobalConsequence_iff_s5LocalConsequence_boxSet {Γ : Set (ModalFormula K)}
    {A : ModalFormula K} :
    S5GlobalConsequence Γ A ↔ S5LocalConsequence (boxSet Γ) A := by
  refine ⟨fun hGlob W R hR V w hBoxΓ ↦ ?_, fun hLoc W R hR V hValidΓ w ↦
    hLoc W R hR V w (hValidΓ.satisfiesSet_boxSet w)⟩
  rcases hR with ⟨hRefl, hTrans, hSymm⟩
  let U : Set W := R.succ w
  have hUp : R.IsUpwardClosed U := @isUpwardClosed_succ_of_isTrans W R hTrans w
  have hS5U : IsS5Frame (R.induce U) := IsS5Frame.induce ⟨hRefl, hTrans, hSymm⟩ U
  have hValidU : ValidInModelSet (R.induce U) (SetRel.restrictVal U V) Γ := fun B hB u ↦
    (hUp.satisfies_induce_iff V u B).mpr ((satisfiesSet_boxSet_iff.mp hBoxΓ) u.1 u.2 B hB)
  let wU : U := ⟨w, hRefl.refl w⟩
  exact (hUp.satisfies_induce_iff V wU A).mp
    (hGlob U (R.induce U) hS5U (SetRel.restrictVal U V) hValidU wU)

/-- General two-tier semantic prefixing equivalence: `S5TwoTierConsequence Γ S₀ A` coincides with
`S5LocalConsequence (boxSet Γ ∪ S₀) A`. -/
theorem s5TwoTierConsequence_iff_s5LocalConsequence_boxSet_union {Γ S₀ : Set (ModalFormula K)}
    {A : ModalFormula K} :
    S5TwoTierConsequence Γ S₀ A ↔ S5LocalConsequence (boxSet Γ ∪ S₀) A := by
  rw [← s5TwoPartDerivable_iff_s5TwoTierConsequence,
    s5TwoPartDerivable_iff_s5LocalDerivable_boxSet_union, s5LocalDerivable_iff_s5LocalConsequence]

/-- Without $\Box$-prefixing, local $\mathrm{S5}$ derivability from $\{p_k\}$ cannot prove
$\Box p_k$. -/
theorem not_s5LocalDerivable_singleton_box (k : K) :
    ¬ S5LocalDerivable ({ModalFormula.var k} : Set (ModalFormula K)) (ModalFormula.var k).box :=
  fun h ↦ not_s5LocalConsequence_singleton_box k h.sound

/-- Sharp syntactic contrast: `S5GlobalDerivable {p_k} (□p_k)` and
`S5LocalDerivable {□p_k} (□p_k)` hold, whereas unprefixed `S5LocalDerivable {p_k} (□p_k)` fails. -/
theorem s5LocalDerivable_strictly_weaker_than_s5GlobalDerivable (k : K) :
    S5GlobalDerivable ({ModalFormula.var k} : Set (ModalFormula K)) (ModalFormula.var k).box ∧
      S5LocalDerivable (boxSet ({ModalFormula.var k} : Set (ModalFormula K)))
        (ModalFormula.var k).box ∧
      ¬ S5LocalDerivable ({ModalFormula.var k} : Set (ModalFormula K))
        (ModalFormula.var k).box :=
  ⟨.nec (.globalPrem rfl), .localPrem ⟨ModalFormula.var k, rfl, rfl⟩,
    not_s5LocalDerivable_singleton_box k⟩

end NecessitatedPrefixingInS5

section NonVacuityWitnesses

/-- Concrete multi-component infinite $\mathrm{S5}$ model on $\mathbb{Z}$ (parity equivalence
$z_1 \bmod 2 = z_2 \bmod 2$, partitioning $\mathbb{Z}$ into two infinite equivalence classes)
simultaneously witnessing `IsS5Frame R`, $R \ne \mathrm{id}$, $R \ne W \times W$, non-collapse of
$\Box$ (`p_0` at $0$ without $\Box p_0$ at $0$), and local satisfaction of $\Box p_1$ at $0$
without global validity of $p_1$ on $\mathbb{Z}$. -/
theorem exists_nontrivial_multicomponent_s5_model :
    ∃ (R : SetRel ℤ ℤ) (V : ℕ → Set ℤ),
      IsS5Frame R ∧ R ≠ SetRel.id ∧ R ≠ Set.univ ∧
        (ModalFormula.var 0).Satisfies R V 0 ∧
        ¬ (ModalFormula.var 0).box.Satisfies R V 0 ∧
        SatisfiesSet R V 0 (boxSet ({ModalFormula.var 1} : Set (ModalFormula ℕ))) ∧
        ¬ ValidInModelSet R V ({ModalFormula.var 1} : Set (ModalFormula ℕ)) := by
  let R : SetRel ℤ ℤ := {p : ℤ × ℤ | p.1 % 2 = p.2 % 2}
  let V : ℕ → Set ℤ := fun n ↦ if n = 0 then {0} else {z : ℤ | z % 2 = 0}
  refine ⟨R, V, ⟨⟨fun _ ↦ rfl⟩, ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩, ⟨fun _ _ h ↦ h.symm⟩⟩,
    ?_, ?_, by simp [ModalFormula.satisfies_var, V], ?_, ?_, ?_⟩
  · intro hId
    have heq : (0 : ℤ) = 2 := SetRel.mem_id.mp (hId ▸ (by simp [R] : ((0 : ℤ), (2 : ℤ)) ∈ R))
    omega
  · intro hUniv
    have h01 : ((0 : ℤ), (1 : ℤ)) ∈ R := hUniv ▸ Set.mem_univ ((0 : ℤ), (1 : ℤ))
    simp [R] at h01
  · rw [ModalFormula.satisfies_box]; intro hbox
    have h2 := hbox 2 (by simp [R]); simp [ModalFormula.satisfies_var, V] at h2
  · rw [satisfiesSet_boxSet_iff]; intro v hv B hB
    rw [Set.mem_singleton_iff] at hB; subst hB
    simpa [ModalFormula.satisfies_var, V, R] using hv.symm
  · rw [validInModelSet_singleton, ModalFormula.validInModel_iff]; intro hall
    have h1 := hall 1; simp [ModalFormula.satisfies_var, V] at h1

end NonVacuityWitnesses

end Papers.arxiv_2205_10632
