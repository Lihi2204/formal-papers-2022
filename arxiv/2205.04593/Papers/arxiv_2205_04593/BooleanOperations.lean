module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Couceiro, Erkko Lehtonen, "Galois
   theory for analogical classifiers", arXiv:2205.04593 (v1), https://arxiv.org/abs/2205.04593.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04593.Basic
import Mathlib.Data.Finset.Fold
import Mathlib.Tactic.FinCases

/-!
# Boolean Operations, Dualities, and Closed Classifier Classes

This module defines the Boolean negations, duals, relation negations, elementary operations, and
the five Post-type classes $\mathsf{C}, \mathsf{I}, \mathsf{N}, \mathsf{\Omega(1)}, \mathsf{L}$
used in Section 5 of Miguel Couceiro and Erkko Lehtonen, *Galois theory for analogical classifiers*
(`arXiv:2205.04593v1`). All proofs are carried out under standard Lean axioms.

## Main declarations

- `negTuple`, `outerNeg`, `innerNeg`, `dualOp`, `outerNegSet`, `innerNegSet`, `dualSet`, `negRel`:
  tuple negation $\overline{\mathbf{a}}$, outer/inner negation $\overline{f}, f^{\mathrm{n}}$, dual
  $f^{\mathrm{d}}$, class operations $\overline{C}, C^{\mathrm{n}}, C^{\mathrm{d}}$, and
  $\overline{R}$.
- `constOp`, `idOp`, `negOp`, `andOp`, `nandOp`, `orOp`, `norOp`, `impOp`, `nimpOp`, `xorOp`,
  `iffOp`, `tripleSumOp`, `medianOp`: elementary unary, binary, and ternary Boolean operations.
- `classC`, `classI`, `classN`, `classOmegaOne`, `classL`: the Boolean function classes
  $\mathsf{C}, \mathsf{I}, \mathsf{N}, \mathsf{\Omega(1)}, \mathsf{L}$, together with their
  self-duality, inclusion chain, and clone properties.

## Source correspondence

- Section 5, lines 601–669 & 790: `negTuple`, `outerNeg`, `innerNeg`,
  `dualOp`, `outerNegSet`, `innerNegSet`, `dualSet`, `negRel`, elementary Boolean operations,
  `classC`, `classI`, `classN`, `classOmegaOne`, `classL`, and
  `cloneGen_consts_negOp_eq_classOmegaOne`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_04593

/-! ### Boolean negations, duals, and relation negations -/

/-- Componentwise Boolean negation $\overline{\mathbf{a}} =
(\overline{a_1}, \dots, \overline{a_n})$ of an $n$-tuple $\mathbf{a} \in \{0, 1\}^n$. -/
def negTuple {n : ℕ+} (a : Fin n → Bool) : Fin n → Bool := fun i ↦ !(a i)

@[simp]
theorem negTuple_apply {n : ℕ+} (a : Fin n → Bool) (i : Fin n) :
    negTuple a i = !(a i) := rfl

/-- Componentwise tuple negation is an involution ($\overline{\overline{\mathbf{a}}} =
\mathbf{a}$). -/
@[simp]
theorem negTuple_negTuple {n : ℕ+} (a : Fin n → Bool) : negTuple (negTuple a) = a := by
  funext i; simp

/-- Componentwise tuple negation is injective. -/
theorem negTuple_injective {n : ℕ+} : Function.Injective (negTuple (n := n)) :=
  Function.LeftInverse.injective negTuple_negTuple

/-- Tuple negation of a quadruple $(a, b, c, d) \in \{0, 1\}^4$. -/
@[simp]
theorem negTuple_quatTuple (a b c d : Bool) :
    negTuple (quatTuple a b c d) = quatTuple (!a) (!b) (!c) (!d) := by
  funext (i : Fin 4); fin_cases i <;> rfl

/-- The outer negation $\overline{f}$ of a Boolean operation $f \colon \{0, 1\}^n \to \{0, 1\}$,
defined by $\overline{f}(\mathbf{a}) = \overline{f(\mathbf{a})}$. -/
def outerNeg (f : MultiOp Bool) : MultiOp Bool := ⟨f.arity, fun a ↦ !(f.toFun a)⟩

@[simp]
theorem outerNeg_arity (f : MultiOp Bool) : (outerNeg f).arity = f.arity := rfl

@[simp]
theorem outerNeg_toFun (f : MultiOp Bool) (a : Fin f.arity → Bool) :
    (outerNeg f).toFun a = !(f.toFun a) := rfl

/-- Outer negation is an involution ($\overline{\overline{f}} = f$). -/
@[simp]
theorem outerNeg_outerNeg (f : MultiOp Bool) : outerNeg (outerNeg f) = f :=
  MultiFunc.ext rfl (heq_of_eq (funext fun x ↦ Bool.not_not (f.toFun x)))

/-- The inner negation $f^{\mathrm{n}}$ of a Boolean operation $f \colon \{0, 1\}^n \to \{0, 1\}$,
defined by $f^{\mathrm{n}}(\mathbf{a}) = f(\overline{\mathbf{a}})$. -/
def innerNeg (f : MultiOp Bool) : MultiOp Bool := ⟨f.arity, fun a ↦ f.toFun (negTuple a)⟩

@[simp]
theorem innerNeg_arity (f : MultiOp Bool) : (innerNeg f).arity = f.arity := rfl

@[simp]
theorem innerNeg_toFun (f : MultiOp Bool) (a : Fin f.arity → Bool) :
    (innerNeg f).toFun a = f.toFun (negTuple a) := rfl

/-- Inner negation is an involution ($(f^{\mathrm{n}})^{\mathrm{n}} = f$). -/
@[simp]
theorem innerNeg_innerNeg (f : MultiOp Bool) : innerNeg (innerNeg f) = f :=
  MultiFunc.ext rfl (heq_of_eq (funext fun x ↦ congrArg f.toFun (negTuple_negTuple x)))

/-- The dual $f^{\mathrm{d}}$ of a Boolean operation $f \colon \{0, 1\}^n \to \{0, 1\}$, defined by
$f^{\mathrm{d}}(\mathbf{a}) = \overline{f(\overline{\mathbf{a}})}$. -/
def dualOp (f : MultiOp Bool) : MultiOp Bool := ⟨f.arity, fun a ↦ !(f.toFun (negTuple a))⟩

@[simp]
theorem dualOp_arity (f : MultiOp Bool) : (dualOp f).arity = f.arity := rfl

@[simp]
theorem dualOp_toFun (f : MultiOp Bool) (a : Fin f.arity → Bool) :
    (dualOp f).toFun a = !(f.toFun (negTuple a)) := rfl

/-- Duality is the composition of outer negation and inner negation. -/
theorem outerNeg_innerNeg (f : MultiOp Bool) : outerNeg (innerNeg f) = dualOp f := rfl

/-- Duality is also the composition of inner negation and outer negation. -/
theorem innerNeg_outerNeg (f : MultiOp Bool) : innerNeg (outerNeg f) = dualOp f := rfl

/-- Duality is an involution ($(f^{\mathrm{d}})^{\mathrm{d}} = f$). -/
@[simp]
theorem dualOp_dualOp (f : MultiOp Bool) : dualOp (dualOp f) = f := by
  rw [← outerNeg_innerNeg, ← innerNeg_outerNeg, innerNeg_innerNeg, outerNeg_outerNeg]

/-- The outer negation $\overline{C} = \{\overline{f} \mid f \in C\}$ of a class of Boolean
operations $C \subseteq \mathcal{O}_{\{0, 1\}}$. -/
def outerNegSet (C : Set (MultiOp Bool)) : Set (MultiOp Bool) := outerNeg '' C

/-- The inner negation $C^{\mathrm{n}} = \{f^{\mathrm{n}} \mid f \in C\}$ of a class of Boolean
operations $C \subseteq \mathcal{O}_{\{0, 1\}}$. -/
def innerNegSet (C : Set (MultiOp Bool)) : Set (MultiOp Bool) := innerNeg '' C

/-- The dual class $C^{\mathrm{d}} = \{f^{\mathrm{d}} \mid f \in C\}$ of a class of Boolean
operations $C \subseteq \mathcal{O}_{\{0, 1\}}$. -/
def dualSet (C : Set (MultiOp Bool)) : Set (MultiOp Bool) := dualOp '' C

/-- Membership in $\overline{C}$ is equivalent to $\overline{f} \in C$. -/
@[simp]
theorem mem_outerNegSet_iff {C : Set (MultiOp Bool)} {f : MultiOp Bool} :
    f ∈ outerNegSet C ↔ outerNeg f ∈ C :=
  ⟨by rintro ⟨g, hg, rfl⟩; simpa using hg, fun hf ↦ ⟨outerNeg f, hf, outerNeg_outerNeg f⟩⟩

/-- Membership in $C^{\mathrm{n}}$ is equivalent to $f^{\mathrm{n}} \in C$. -/
@[simp]
theorem mem_innerNegSet_iff {C : Set (MultiOp Bool)} {f : MultiOp Bool} :
    f ∈ innerNegSet C ↔ innerNeg f ∈ C :=
  ⟨by rintro ⟨g, hg, rfl⟩; simpa using hg, fun hf ↦ ⟨innerNeg f, hf, innerNeg_innerNeg f⟩⟩

/-- Membership in $C^{\mathrm{d}}$ is equivalent to $f^{\mathrm{d}} \in C$. -/
@[simp]
theorem mem_dualSet_iff {C : Set (MultiOp Bool)} {f : MultiOp Bool} :
    f ∈ dualSet C ↔ dualOp f ∈ C :=
  ⟨by rintro ⟨g, hg, rfl⟩; simpa using hg, fun hf ↦ ⟨dualOp f, hf, dualOp_dualOp f⟩⟩

/-- Class duality is an involution ($(C^{\mathrm{d}})^{\mathrm{d}} = C$). -/
@[simp]
theorem dualSet_dualSet (C : Set (MultiOp Bool)) : dualSet (dualSet C) = C := by
  ext f; simp

/-- Class duality distributes over binary union. -/
theorem dualSet_union (C₁ C₂ : Set (MultiOp Bool)) :
    dualSet (C₁ ∪ C₂) = dualSet C₁ ∪ dualSet C₂ := Set.image_union _ _ _

/-- The negation $\overline{R} = \{\overline{\mathbf{a}} \mid \mathbf{a} \in R\}$ of an $m$-ary
Boolean relation $R \subseteq \{0, 1\}^m$. -/
def negRel {m : ℕ+} (R : Rel Bool m) : Rel Bool m := {a | negTuple a ∈ R}

@[simp]
theorem mem_negRel_iff {m : ℕ+} (R : Rel Bool m) (a : Fin m → Bool) :
    a ∈ negRel R ↔ negTuple a ∈ R := Iff.rfl

/-- Decidability of membership in $\overline{R}$. -/
instance instDecidableMemNegRel {m : ℕ+} (R : Rel Bool m) (t : Fin m → Bool)
    [Decidable (negTuple t ∈ R)] : Decidable (t ∈ negRel R) :=
  inferInstanceAs (Decidable (negTuple t ∈ R))

/-- Relation negation coincides with the image of $R$ under `negTuple`. -/
theorem negRel_eq_image {m : ℕ+} (R : Rel Bool m) : negRel R = negTuple '' R := by
  ext a; exact ⟨fun h ↦ ⟨negTuple a, h, negTuple_negTuple a⟩,
    by rintro ⟨b, hb, rfl⟩; simpa using hb⟩

/-- Relation negation is an involution ($\overline{\overline{R}} = R$). -/
@[simp]
theorem negRel_negRel {m : ℕ+} (R : Rel Bool m) : negRel (negRel R) = R := by
  ext a; simp

/-- Relation negation commutes with the derived relation operator:
$\overline{S'} = (\overline{S})'$. -/
theorem negRel_derivedRel (S : QuatRel Bool) : negRel (derivedRel S) = derivedRel (negRel S) := by
  rw [Set.ext_iff, forall_quatTuple]; intro a b c d
  simp only [mem_negRel_iff, negTuple_quatTuple, quatTuple_mem_derivedRel_iff]
  refine or_congr Iff.rfl (not_congr ⟨fun ⟨x, hx⟩ ↦ ⟨!x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨!x, ?_⟩⟩)
  · change quatTuple a b c (!x) ∈ negRel S; rwa [mem_negRel_iff, negTuple_quatTuple, Bool.not_not]
  · change quatTuple a b c x ∈ negRel S at hx; rwa [mem_negRel_iff, negTuple_quatTuple] at hx

/-- Extensionality for quaternary Boolean relations by evaluation on all quadruples
$(a, b, c, d) \in \{0, 1\}^4$. -/
theorem quatRel_ext {R S : QuatRel Bool}
    (h : ∀ a b c d : Bool, quatTuple a b c d ∈ R ↔ quatTuple a b c d ∈ S) : R = S := by
  rw [Set.ext_iff, forall_quatTuple]; exact h

/-- Subset inclusion for quaternary Boolean relations by checking all quadruples
$(a, b, c, d) \in \{0, 1\}^4$. -/
theorem quatRel_subset_of_forall {R S : QuatRel Bool}
    (h : ∀ a b c d : Bool, quatTuple a b c d ∈ R → quatTuple a b c d ∈ S := by decide) :
    R ⊆ S := by
  rw [Set.subset_def, forall_quatTuple]; exact h

/-- The first Boolean model of analogy $R_1$ is self-negated ($\overline{R_1} = R_1$). -/
@[simp]
theorem negRel_boolR1 : negRel boolR1 = boolR1 := quatRel_ext (by decide)

/-- The negation of $R_2$ is $R_3$ ($\overline{R_2} = R_3$). -/
@[simp]
theorem negRel_boolR2 : negRel boolR2 = boolR3 := quatRel_ext (by decide)

/-- The negation of $R_3$ is $R_2$ ($\overline{R_3} = R_2$). -/
@[simp]
theorem negRel_boolR3 : negRel boolR3 = boolR2 := by rw [← negRel_boolR2, negRel_negRel]

/-- The fourth Boolean model of analogy $R_4$ is self-negated ($\overline{R_4} = R_4$). -/
@[simp]
theorem negRel_boolR4 : negRel boolR4 = boolR4 := quatRel_ext (by decide)

/-- The fifth Boolean model of analogy $R_5$ is self-negated ($\overline{R_5} = R_5$). -/
@[simp]
theorem negRel_boolR5 : negRel boolR5 = boolR5 := quatRel_ext (by decide)

/-- The derived relation $R_1'$ is self-negated ($\overline{R_1'} = R_1'$). -/
@[simp]
theorem negRel_derivedRel_boolR1 : negRel (derivedRel boolR1) = derivedRel boolR1 := by
  rw [negRel_derivedRel, negRel_boolR1]

/-- The negation of $R_2'$ is $R_3'$ ($\overline{R_2'} = R_3'$). -/
@[simp]
theorem negRel_derivedRel_boolR2 : negRel (derivedRel boolR2) = derivedRel boolR3 := by
  rw [negRel_derivedRel, negRel_boolR2]

/-- The negation of $R_3'$ is $R_2'$ ($\overline{R_3'} = R_2'$). -/
@[simp]
theorem negRel_derivedRel_boolR3 : negRel (derivedRel boolR3) = derivedRel boolR2 := by
  rw [negRel_derivedRel, negRel_boolR3]

/-- The derived relation $R_4'$ is self-negated ($\overline{R_4'} = R_4'$). -/
@[simp]
theorem negRel_derivedRel_boolR4 : negRel (derivedRel boolR4) = derivedRel boolR4 := by
  rw [negRel_derivedRel, negRel_boolR4]

/-- The derived relation $R_5'$ is self-negated ($\overline{R_5'} = R_5'$). -/
@[simp]
theorem negRel_derivedRel_boolR5 : negRel (derivedRel boolR5) = derivedRel boolR5 := by
  rw [negRel_derivedRel, negRel_boolR5]

/-! ### Elementary unary, binary, and ternary Boolean operations -/

/-- The $n$-ary constant Boolean operation taking every tuple in $\{0, 1\}^n$ to
$b \in \{0, 1\}$. -/
def constOp (n : ℕ+) (b : Bool) : MultiOp Bool := ⟨n, fun _ ↦ b⟩

@[simp]
theorem constOp_arity (n : ℕ+) (b : Bool) : (constOp n b).arity = n := rfl

@[simp]
theorem constOp_toFun (n : ℕ+) (b : Bool) (a : Fin n → Bool) :
    (constOp n b).toFun a = b := rfl

/-- The outer negation of a constant operation $b$ is the constant operation $\overline{b}$. -/
@[simp]
theorem outerNeg_constOp (n : ℕ+) (b : Bool) :
    outerNeg (constOp n b) = constOp n (!b) := rfl

/-- The inner negation of a constant operation $b$ is $b$. -/
@[simp]
theorem innerNeg_constOp (n : ℕ+) (b : Bool) : innerNeg (constOp n b) = constOp n b := rfl

/-- The dual of a constant operation $b$ is the constant operation $\overline{b}$. -/
@[simp]
theorem dualOp_constOp (n : ℕ+) (b : Bool) : dualOp (constOp n b) = constOp n (!b) := rfl

/-- Every projection operation on $\{0, 1\}$ is self-dual. -/
@[simp]
theorem dualOp_projOp (n : ℕ+) (i : Fin n) : dualOp (projOp Bool n i) = projOp Bool n i :=
  MultiFunc.ext rfl (heq_of_eq (funext fun x ↦ Bool.not_not (x i)))

/-- Every negated projection operation on $\{0, 1\}$ is self-dual. -/
@[simp]
theorem dualOp_outerNeg_projOp (n : ℕ+) (i : Fin n) :
    dualOp (outerNeg (projOp Bool n i)) = outerNeg (projOp Bool n i) :=
  MultiFunc.ext rfl (heq_of_eq (funext fun x ↦ by simp [dualOp, outerNeg]))

/-- The unary constant $0$ operation on $\{0, 1\}$. -/
def unaryConst0 : MultiOp Bool := constOp 1 false

theorem unaryConst0_arity : unaryConst0.arity = 1 := rfl

@[simp]
theorem unaryConst0_toFun (a : Fin (1 : ℕ+) → Bool) : unaryConst0.toFun a = false := rfl

/-- The unary constant $1$ operation on $\{0, 1\}$. -/
def unaryConst1 : MultiOp Bool := constOp 1 true

theorem unaryConst1_arity : unaryConst1.arity = 1 := rfl

@[simp]
theorem unaryConst1_toFun (a : Fin (1 : ℕ+) → Bool) : unaryConst1.toFun a = true := rfl

/-- The unary identity operation $\mathrm{id} = \mathrm{pr}_1^{(1)}$ on $\{0, 1\}$. -/
def idOp : MultiOp Bool := projOp Bool 1 0

theorem idOp_arity : idOp.arity = 1 := rfl

@[simp]
theorem idOp_toFun (a : Fin (1 : ℕ+) → Bool) : idOp.toFun a = a 0 := rfl

/-- The unary negation operation $\neg \colon x \mapsto \overline{x}$ on $\{0, 1\}$. -/
def negOp : MultiOp Bool := ⟨1, fun a ↦ !(a 0)⟩

theorem negOp_arity : negOp.arity = 1 := rfl

@[simp]
theorem negOp_toFun (a : Fin (1 : ℕ+) → Bool) : negOp.toFun a = !(a 0) := rfl

/-- Unary negation is the outer negation of $\mathrm{id}$. -/
theorem negOp_eq_outerNeg_idOp : negOp = outerNeg idOp := rfl

/-- The binary constant $0$ operation on $\{0, 1\}$. -/
def binConst0 : MultiOp Bool := constOp 2 false

theorem binConst0_arity : binConst0.arity = 2 := rfl

@[simp]
theorem binConst0_toFun (a : Fin (2 : ℕ+) → Bool) : binConst0.toFun a = false := rfl

/-- The binary constant $1$ operation on $\{0, 1\}$. -/
def binConst1 : MultiOp Bool := constOp 2 true

theorem binConst1_arity : binConst1.arity = 2 := rfl

@[simp]
theorem binConst1_toFun (a : Fin (2 : ℕ+) → Bool) : binConst1.toFun a = true := rfl

/-- The binary first projection $\mathrm{pr}_1 \colon (x_1, x_2) \mapsto x_1$. -/
def binProj1 : MultiOp Bool := projOp Bool 2 0

theorem binProj1_arity : binProj1.arity = 2 := rfl

@[simp]
theorem binProj1_toFun (a : Fin (2 : ℕ+) → Bool) : binProj1.toFun a = a 0 := rfl

/-- The negated binary first projection $\neg_1 = \overline{\mathrm{pr}_1} \colon
(x_1, x_2) \mapsto \overline{x_1}$. -/
def binNeg1 : MultiOp Bool := outerNeg binProj1

theorem binNeg1_arity : binNeg1.arity = 2 := rfl

@[simp]
theorem binNeg1_toFun (a : Fin (2 : ℕ+) → Bool) : binNeg1.toFun a = !(a 0) := rfl

/-- The binary conjunction operation $\wedge \colon (x_1, x_2) \mapsto x_1 \land x_2$. -/
def andOp : MultiOp Bool := ⟨2, fun a ↦ a 0 && a 1⟩

theorem andOp_arity : andOp.arity = 2 := rfl

@[simp]
theorem andOp_toFun (a : Fin (2 : ℕ+) → Bool) : andOp.toFun a = (a 0 && a 1) := rfl

/-- The binary Sheffer stroke (NAND) $\uparrow = \overline{\wedge} \colon
(x_1, x_2) \mapsto \overline{x_1 \land x_2}$. -/
def nandOp : MultiOp Bool := ⟨2, fun a ↦ !(a 0 && a 1)⟩

theorem nandOp_arity : nandOp.arity = 2 := rfl

@[simp]
theorem nandOp_toFun (a : Fin (2 : ℕ+) → Bool) : nandOp.toFun a = !(a 0 && a 1) := rfl

/-- The binary disjunction operation $\vee \colon (x_1, x_2) \mapsto x_1 \lor x_2$. -/
def orOp : MultiOp Bool := ⟨2, fun a ↦ a 0 || a 1⟩

theorem orOp_arity : orOp.arity = 2 := rfl

@[simp]
theorem orOp_toFun (a : Fin (2 : ℕ+) → Bool) : orOp.toFun a = (a 0 || a 1) := rfl

/-- The binary Peirce arrow (NOR) $\downarrow = \overline{\vee} \colon
(x_1, x_2) \mapsto \overline{x_1 \lor x_2}$. -/
def norOp : MultiOp Bool := ⟨2, fun a ↦ !(a 0 || a 1)⟩

theorem norOp_arity : norOp.arity = 2 := rfl

@[simp]
theorem norOp_toFun (a : Fin (2 : ℕ+) → Bool) : norOp.toFun a = !(a 0 || a 1) := rfl

/-- The binary material implication operation $\rightarrow \colon
(x_1, x_2) \mapsto \overline{x_1} \lor x_2$. -/
def impOp : MultiOp Bool := ⟨2, fun a ↦ !(a 0) || a 1⟩

theorem impOp_arity : impOp.arity = 2 := rfl

@[simp]
theorem impOp_toFun (a : Fin (2 : ℕ+) → Bool) : impOp.toFun a = (!(a 0) || a 1) := rfl

/-- The binary non-implication operation $\nrightarrow = \overline{\rightarrow} \colon
(x_1, x_2) \mapsto x_1 \land \overline{x_2}$. -/
def nimpOp : MultiOp Bool := ⟨2, fun a ↦ a 0 && !(a 1)⟩

theorem nimpOp_arity : nimpOp.arity = 2 := rfl

@[simp]
theorem nimpOp_toFun (a : Fin (2 : ℕ+) → Bool) : nimpOp.toFun a = (a 0 && !(a 1)) := rfl

/-- The binary addition modulo $2$ (XOR) operation $+ \colon (x_1, x_2) \mapsto x_1 \oplus x_2$. -/
def xorOp : MultiOp Bool := ⟨2, fun a ↦ xor (a 0) (a 1)⟩

theorem xorOp_arity : xorOp.arity = 2 := rfl

@[simp]
theorem xorOp_toFun (a : Fin (2 : ℕ+) → Bool) : xorOp.toFun a = xor (a 0) (a 1) := rfl

/-- The binary equivalence (biconditional) operation $\leftrightarrow = \overline{+} \colon
(x_1, x_2) \mapsto \overline{x_1 \oplus x_2}$. -/
def iffOp : MultiOp Bool := ⟨2, fun a ↦ !(xor (a 0) (a 1))⟩

theorem iffOp_arity : iffOp.arity = 2 := rfl

@[simp]
theorem iffOp_toFun (a : Fin (2 : ℕ+) → Bool) : iffOp.toFun a = !(xor (a 0) (a 1)) := rfl

/-- Outer negation of conjunction is NAND ($\overline{\wedge} = \uparrow$). -/
@[simp]
theorem outerNeg_andOp : outerNeg andOp = nandOp := rfl

/-- Outer negation of disjunction is NOR ($\overline{\vee} = \downarrow$). -/
@[simp]
theorem outerNeg_orOp : outerNeg orOp = norOp := rfl

/-- Outer negation of implication is non-implication ($\overline{\rightarrow} = \nrightarrow$). -/
@[simp]
theorem outerNeg_impOp : outerNeg impOp = nimpOp :=
  MultiFunc.ext rfl (heq_of_eq (funext fun x ↦ by
    change (!(!(x 0) || x 1)) = (x 0 && !(x 1)); cases x 0 <;> cases x 1 <;> rfl))

/-- Outer negation of XOR is equivalence ($\overline{+} = \leftrightarrow$). -/
@[simp]
theorem outerNeg_xorOp : outerNeg xorOp = iffOp := rfl

/-- The ternary triple sum operation $\oplus_3 \colon (x_1, x_2, x_3) \mapsto
(x_1 + x_2) + x_3$. -/
def tripleSumOp : MultiOp Bool := ⟨3, fun a ↦ xor (xor (a 0) (a 1)) (a 2)⟩

theorem tripleSumOp_arity : tripleSumOp.arity = 3 := rfl

@[simp]
theorem tripleSumOp_toFun (a : Fin (3 : ℕ+) → Bool) :
    tripleSumOp.toFun a = xor (xor (a 0) (a 1)) (a 2) := rfl

/-- Associativity of the ternary triple sum: $(x_1 + x_2) + x_3 = x_1 + (x_2 + x_3)$. -/
theorem tripleSumOp_assoc (a : Fin (3 : ℕ+) → Bool) :
    tripleSumOp.toFun a = xor (a 0) (xor (a 1) (a 2)) := by
  change xor (xor (a 0) (a 1)) (a 2) = xor (a 0) (xor (a 1) (a 2))
  cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl

/-- The outer negation and inner negation of $\oplus_3$ coincide
($\overline{\oplus_3} = \oplus_3^{\mathrm{n}}$). -/
theorem outerNeg_tripleSumOp_eq_innerNeg : outerNeg tripleSumOp = innerNeg tripleSumOp :=
  MultiFunc.ext rfl (heq_of_eq (funext fun x ↦ by
    change (!(xor (xor (x 0) (x 1)) (x 2))) = xor (xor (!(x 0)) (!(x 1))) (!(x 2))
    cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl))

/-- The ternary triple sum $\oplus_3$ is self-dual ($\oplus_3^{\mathrm{d}} = \oplus_3$). -/
@[simp]
theorem dualOp_tripleSumOp : dualOp tripleSumOp = tripleSumOp := by
  rw [← outerNeg_innerNeg, ← outerNeg_tripleSumOp_eq_innerNeg, outerNeg_outerNeg]

/-- The ternary median (majority) operation
$\mu \colon (x_1, x_2, x_3) \mapsto (x_1 \land x_2) \lor (x_1 \land x_3) \lor (x_2 \land x_3)$. -/
def medianOp : MultiOp Bool := ⟨3, fun a ↦ (a 0 && a 1) || (a 0 && a 2) || (a 1 && a 2)⟩

theorem medianOp_arity : medianOp.arity = 3 := rfl

@[simp]
theorem medianOp_toFun (a : Fin (3 : ℕ+) → Bool) :
    medianOp.toFun a = ((a 0 && a 1) || (a 0 && a 2) || (a 1 && a 2)) := rfl

/-- Conjunctive normal form identity for the ternary median operation:
$\mu(x_1, x_2, x_3) = (x_1 \lor x_2) \land (x_1 \lor x_3) \land (x_2 \lor x_3)$. -/
theorem medianOp_eq_cnf (a : Fin (3 : ℕ+) → Bool) :
    medianOp.toFun a = ((a 0 || a 1) && (a 0 || a 2) && (a 1 || a 2)) := by
  change ((a 0 && a 1) || (a 0 && a 2) || (a 1 && a 2)) =
    ((a 0 || a 1) && (a 0 || a 2) && (a 1 || a 2))
  cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl

/-- Triple-sum representation of the ternary median operation:
$\mu(x_1, x_2, x_3) = \oplus_3(x_1 \land x_2, x_1 \land x_3, x_2 \land x_3)$. -/
theorem medianOp_eq_tripleSum_and (a : Fin (3 : ℕ+) → Bool) :
    medianOp.toFun a = tripleSumOp.toFun ![a 0 && a 1, a 0 && a 2, a 1 && a 2] := by
  change ((a 0 && a 1) || (a 0 && a 2) || (a 1 && a 2)) =
    xor (xor (a 0 && a 1) (a 0 && a 2)) (a 1 && a 2)
  cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl

/-- The outer negation and inner negation of the median operation coincide
($\overline{\mu} = \mu^{\mathrm{n}}$). -/
theorem outerNeg_medianOp_eq_innerNeg : outerNeg medianOp = innerNeg medianOp :=
  MultiFunc.ext rfl (heq_of_eq (funext fun x ↦ by
    change (!((x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2))) =
      ((!(x 0) && !(x 1)) || (!(x 0) && !(x 2)) || (!(x 1) && !(x 2)))
    cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl))

/-- The ternary median operation $\mu$ is self-dual ($\mu^{\mathrm{d}} = \mu$). -/
@[simp]
theorem dualOp_medianOp : dualOp medianOp = medianOp := by
  rw [← outerNeg_innerNeg, ← outerNeg_medianOp_eq_innerNeg, outerNeg_outerNeg]

/-! ### The five Boolean function classes -/

/-- Commutativity instance for Boolean XOR (`bne`), enabling `Finset.fold xor`. -/
scoped instance instStdCommutativeXor : Std.Commutative xor where
  comm a b := by cases a <;> cases b <;> rfl

/-- Associativity instance for Boolean XOR (`bne`), enabling `Finset.fold xor`. -/
scoped instance instStdAssociativeXor : Std.Associative xor where
  assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- The class $\mathsf{C}$ of all constant Boolean operations of arbitrary positive arity. -/
def classC : Set (MultiOp Bool) := {f | ∃ b : Bool, f = constOp f.arity b}

/-- An operation belongs to $\mathsf{C}$ if and only if it is constant. -/
theorem mem_classC_iff {f : MultiOp Bool} :
    f ∈ classC ↔ ∃ b : Bool, ∀ a : Fin f.arity → Bool, f.toFun a = b := by
  rcases f with ⟨n, φ⟩; simp [classC, constOp, funext_iff]

@[simp]
theorem mk_mem_classC_iff {n : ℕ+} {f : (Fin n → Bool) → Bool} :
    (⟨n, f⟩ : MultiOp Bool) ∈ classC ↔ ∃ b : Bool, ∀ a : Fin n → Bool, f a = b := mem_classC_iff

@[simp]
theorem constOp_mem_classC (n : ℕ+) (b : Bool) : constOp n b ∈ classC := ⟨b, rfl⟩

/-- An operation belongs to $\overline{\mathcal{J}_{\{0, 1\}}}$ if and only if it evaluates to the
negation of a coordinate projection. -/
theorem mem_outerNegSet_projections_iff {f : MultiOp Bool} :
    f ∈ outerNegSet (projections Bool) ↔
      ∃ i : Fin f.arity, ∀ a : Fin f.arity → Bool, f.toFun a = !(a i) := by
  rcases f with ⟨n, φ⟩
  simp only [mem_outerNegSet_iff, outerNeg, mk_mem_projections_iff, funext_iff]
  refine exists_congr fun i ↦ forall_congr' fun a ↦ ?_; cases φ a <;> cases a i <;> decide

theorem mk_mem_outerNegSet_projections_iff {n : ℕ+} {f : (Fin n → Bool) → Bool} :
    (⟨n, f⟩ : MultiOp Bool) ∈ outerNegSet (projections Bool) ↔
      ∃ i : Fin n, ∀ a : Fin n → Bool, f a = !(a i) := mem_outerNegSet_projections_iff

/-- The class $\mathsf{I} = \mathcal{J}_{\{0, 1\}} \cup \mathsf{C}$ of all projections and constant
Boolean operations. -/
def classI : Set (MultiOp Bool) := projections Bool ∪ classC

theorem classI_eq : classI = projections Bool ∪ classC := rfl

theorem mem_classI_iff {f : MultiOp Bool} :
    f ∈ classI ↔ f ∈ projections Bool ∨ f ∈ classC := Iff.rfl

/-- The class $\mathsf{N} = \overline{\mathcal{J}_{\{0, 1\}}} \cup \mathsf{C}$ of all negated
projections and constant Boolean operations. -/
def classN : Set (MultiOp Bool) := outerNegSet (projections Bool) ∪ classC

theorem classN_eq : classN = outerNegSet (projections Bool) ∪ classC := rfl

theorem mem_classN_iff {f : MultiOp Bool} :
    f ∈ classN ↔ f ∈ outerNegSet (projections Bool) ∨ f ∈ classC := Iff.rfl

/-- The class $\mathsf{\Omega(1)} = \mathcal{J}_{\{0, 1\}} \cup \overline{\mathcal{J}_{\{0, 1\}}}
\cup \mathsf{C}$ of all projections, negated projections, and constant Boolean operations
(operations of essential arity at most $1$). -/
def classOmegaOne : Set (MultiOp Bool) :=
  projections Bool ∪ outerNegSet (projections Bool) ∪ classC

theorem classOmegaOne_eq :
    classOmegaOne = projections Bool ∪ outerNegSet (projections Bool) ∪ classC := rfl

theorem mem_classOmegaOne_iff {f : MultiOp Bool} :
    f ∈ classOmegaOne ↔
      f ∈ projections Bool ∨ f ∈ outerNegSet (projections Bool) ∨ f ∈ classC :=
  or_assoc

/-- The class $\mathsf{L}$ of all linear (affine) Boolean operations, i.e., operations of the form
$f(x_1, \dots, x_n) = c_0 \oplus \bigoplus_{i \in S} x_i$ for some $c_0 \in \{0, 1\}$ and
$S \subseteq \{1, \dots, n\}$. -/
def classL : Set (MultiOp Bool) :=
  {f | ∃ (c₀ : Bool) (S : Finset (Fin f.arity)),
    ∀ a : Fin f.arity → Bool, f.toFun a = S.fold xor c₀ (fun i ↦ a i)}

theorem mem_classL_iff {f : MultiOp Bool} :
    f ∈ classL ↔
      ∃ (c₀ : Bool) (S : Finset (Fin f.arity)),
        ∀ a : Fin f.arity → Bool, f.toFun a = S.fold xor c₀ (fun i ↦ a i) := Iff.rfl

/-- Every constant operation belongs to $\mathsf{I}$ ($\mathsf{C} \subseteq \mathsf{I}$). -/
theorem classC_subset_classI : classC ⊆ classI := Set.subset_union_right

/-- Every constant operation belongs to $\mathsf{N}$ ($\mathsf{C} \subseteq \mathsf{N}$). -/
theorem classC_subset_classN : classC ⊆ classN := Set.subset_union_right

/-- The class $\mathsf{I}$ is contained in $\mathsf{\Omega(1)}$. -/
theorem classI_subset_classOmegaOne : classI ⊆ classOmegaOne :=
  fun _ hf ↦ hf.elim (fun h ↦ Or.inl (Or.inl h)) Or.inr

/-- The class $\mathsf{N}$ is contained in $\mathsf{\Omega(1)}$. -/
theorem classN_subset_classOmegaOne : classN ⊆ classOmegaOne :=
  fun _ hf ↦ hf.elim (fun h ↦ Or.inl (Or.inr h)) Or.inr

/-- The class $\mathsf{\Omega(1)}$ is contained in $\mathsf{L}$. -/
theorem classOmegaOne_subset_classL : classOmegaOne ⊆ classL := by
  rintro ⟨n, φ⟩ ((hf | hf) | hf)
  · rw [mk_mem_projections_iff] at hf; rcases hf with ⟨i, rfl⟩
    refine ⟨false, {i}, fun a ↦ ?_⟩
    change a i = ({i} : Finset (Fin n)).fold xor false (fun j ↦ a j)
    rw [Finset.fold_singleton]; cases a i <;> rfl
  · rw [mk_mem_outerNegSet_projections_iff] at hf; rcases hf with ⟨i, hi⟩
    refine ⟨true, {i}, fun a ↦ ?_⟩
    change φ a = ({i} : Finset (Fin n)).fold xor true (fun j ↦ a j)
    rw [hi a, Finset.fold_singleton]; cases a i <;> rfl
  · rw [mk_mem_classC_iff] at hf; rcases hf with ⟨b, hb⟩
    refine ⟨b, ∅, fun a ↦ ?_⟩
    change φ a = (∅ : Finset (Fin n)).fold xor b (fun j ↦ a j); rw [hb a, Finset.fold_empty]

/-- The set of projections on $\{0, 1\}$ is self-dual. -/
@[simp]
theorem dualSet_projections : dualSet (projections Bool) = projections Bool := by
  ext ⟨n, φ⟩; simp only [mem_dualSet_iff, dualOp, mk_mem_projections_iff, funext_iff]
  refine exists_congr fun i ↦ ⟨fun h a ↦ ?_, fun h a ↦ by simp [h (negTuple a), negTuple]⟩
  have ha := congrArg Bool.not (h (negTuple a)); simpa [negTuple] using ha

/-- The set of negated projections on $\{0, 1\}$ is self-dual. -/
@[simp]
theorem dualSet_outerNegSet_projections :
    dualSet (outerNegSet (projections Bool)) = outerNegSet (projections Bool) := by
  ext ⟨n, φ⟩; simp only [mem_dualSet_iff, dualOp, mk_mem_outerNegSet_projections_iff]
  refine exists_congr fun i ↦ ⟨fun h a ↦ ?_, fun h a ↦ by simp [h (negTuple a), negTuple]⟩
  have ha := congrArg Bool.not (h (negTuple a)); simpa [negTuple] using ha

/-- The class $\mathsf{C}$ of constant operations is self-dual ($\mathsf{C}^{\mathrm{d}} =
\mathsf{C}$). -/
@[simp]
theorem dualSet_classC : dualSet classC = classC := by
  ext ⟨n, φ⟩; simp only [mem_dualSet_iff, dualOp, mk_mem_classC_iff]
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨!b, fun a ↦ ?_⟩, fun ⟨b, hb⟩ ↦ ⟨!b, fun a ↦ by simp [hb (negTuple a)]⟩⟩
  have ha := congrArg Bool.not (hb (negTuple a)); simpa using ha

/-- The class $\mathsf{I}$ is self-dual ($\mathsf{I}^{\mathrm{d}} = \mathsf{I}$). -/
@[simp]
theorem dualSet_classI : dualSet classI = classI := by
  rw [classI, dualSet_union, dualSet_projections, dualSet_classC]

/-- The class $\mathsf{N}$ is self-dual ($\mathsf{N}^{\mathrm{d}} = \mathsf{N}$). -/
@[simp]
theorem dualSet_classN : dualSet classN = classN := by
  rw [classN, dualSet_union, dualSet_outerNegSet_projections, dualSet_classC]

/-- The class $\mathsf{\Omega(1)}$ is self-dual ($\mathsf{\Omega(1)}^{\mathrm{d}} =
\mathsf{\Omega(1)}$). -/
@[simp]
theorem dualSet_classOmegaOne : dualSet classOmegaOne = classOmegaOne := by
  rw [classOmegaOne, dualSet_union, dualSet_union, dualSet_projections,
    dualSet_outerNegSet_projections, dualSet_classC]

private theorem fold_xor_not_init {α : Type*} (S : Finset α) (c : Bool) (g : α → Bool) :
    (!(S.fold xor c g)) = S.fold xor (!c) g := by
  induction S using Finset.cons_induction with
  | empty => rfl
  | cons i T hi ih =>
    rw [Finset.fold_cons, Finset.fold_cons, ← ih]; cases g i <;> cases T.fold xor c g <;> rfl

private theorem fold_xor_negTuple {n : ℕ+} (S : Finset (Fin n)) (c : Bool) :
    ∃ c' : Bool, ∀ a : Fin n → Bool,
      S.fold xor c (fun i ↦ !(a i)) = S.fold xor c' (fun i ↦ a i) := by
  induction S using Finset.cons_induction with
  | empty => exact ⟨c, fun _ ↦ rfl⟩
  | cons i T hi ih =>
    rcases ih with ⟨c', hc'⟩; refine ⟨!c', fun a ↦ ?_⟩
    rw [Finset.fold_cons, hc' a, Finset.fold_cons, ← fold_xor_not_init]
    cases a i <;> cases T.fold xor c' a <;> rfl

/-- Evaluating a `Finset.fold xor` of the constant `false` function returns the initial
accumulator `c`. -/
theorem fold_xor_const_false {α : Type*} (S : Finset α) (c : Bool) :
    S.fold xor c (fun _ ↦ false) = c := by
  induction S using Finset.cons_induction with
  | empty => rfl
  | cons i T hi ih => rw [Finset.fold_cons, ih]; cases c <;> rfl

/-- Flipping coordinate `k` in a `Finset.fold xor` changes the folded value if and only if
`k ∈ S`. -/
theorem fold_xor_diffAt {n : ℕ+} (S : Finset (Fin n)) (c₀ : Bool) (k : Fin n)
    (x : Fin n → Bool) :
    xor (S.fold xor c₀ (fun i ↦ Function.update x k false i))
      (S.fold xor c₀ (fun i ↦ Function.update x k true i)) = decide (k ∈ S) := by
  induction S using Finset.cons_induction with
  | empty => simp only [Finset.fold_empty, Finset.notMem_empty, decide_false]; cases c₀ <;> rfl
  | cons i T hi ih =>
    simp only [Finset.fold_cons, Finset.mem_cons]
    by_cases hik : k = i
    · subst hik
      have hT : T.fold xor c₀ (fun j ↦ Function.update x k false j) =
          T.fold xor c₀ (fun j ↦ Function.update x k true j) :=
        Finset.fold_congr fun j hj ↦ by
          have hjk : j ≠ k := fun h ↦ hi (h ▸ hj); simp [Function.update, hjk]
      simp only [true_or, decide_true, Function.update_self, hT]
      cases T.fold xor c₀ (fun j ↦ Function.update x k true j) <;> rfl
    · have hik' : i ≠ k := Ne.symm hik
      simp only [hik, false_or, Function.update_of_ne hik', ← ih]
      cases x i <;>
        cases T.fold xor c₀ (fun j ↦ Function.update x k false j) <;>
        cases T.fold xor c₀ (fun j ↦ Function.update x k true j) <;> rfl

/-- If four tuples $x_0, x_1, x_2, x_3$ satisfy $x_0(i) \oplus x_1(i) = x_2(i) \oplus x_3(i)$
componentwise, then any `Finset.fold xor` satisfies the same four-term identity. -/
theorem fold_xor_four {n : ℕ+} (S : Finset (Fin n)) (c₀ : Bool)
    (x₀ x₁ x₂ x₃ : Fin n → Bool)
    (h : ∀ i : Fin n, xor (x₀ i) (x₁ i) = xor (x₂ i) (x₃ i)) :
    xor (S.fold xor c₀ (fun i ↦ x₀ i)) (S.fold xor c₀ (fun i ↦ x₁ i)) =
      xor (S.fold xor c₀ (fun i ↦ x₂ i)) (S.fold xor c₀ (fun i ↦ x₃ i)) := by
  induction S using Finset.cons_induction with
  | empty => rfl
  | cons i T hi ih =>
    have h4 (a b c d : Bool) : xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    rw [Finset.fold_cons, Finset.fold_cons, Finset.fold_cons, Finset.fold_cons,
      h4 (x₀ i), h4 (x₂ i), h i, ih]

private theorem dualOp_mem_classL {f : MultiOp Bool} (hf : f ∈ classL) : dualOp f ∈ classL := by
  dsimp only [classL, Set.mem_ofPred_eq, dualOp] at hf ⊢
  rcases hf with ⟨c₀, S, hS⟩; rcases fold_xor_negTuple S c₀ with ⟨c', hc'⟩
  refine ⟨!c', S, fun a ↦ ?_⟩
  rw [hS (negTuple a), ← fold_xor_not_init]; exact congrArg Bool.not (hc' a)

/-- The class $\mathsf{L}$ of linear Boolean operations is self-dual
($\mathsf{L}^{\mathrm{d}} = \mathsf{L}$). -/
@[simp]
theorem dualSet_classL : dualSet classL = classL := by
  ext f; rw [mem_dualSet_iff]
  exact ⟨fun h ↦ dualOp_dualOp f ▸ dualOp_mem_classL h, dualOp_mem_classL⟩

/-- The class $\mathsf{I}$ of projections and constants is a clone on $\{0, 1\}$. -/
theorem isClone_classI : IsClone classI := by
  refine ⟨?_, Set.subset_union_left⟩; rintro h ⟨n, f, g, hf | hf, hg, hh⟩
  · rw [mk_mem_projections_iff] at hf; rcases hf with ⟨i, rfl⟩
    have h_eq : h = ⟨h.arity, g i⟩ := MultiFunc.ext rfl (heq_of_eq hh); exact h_eq.symm ▸ hg i
  · rw [mk_mem_classC_iff] at hf; rcases hf with ⟨b, hb⟩
    exact Or.inr (mem_classC_iff.mpr ⟨b, fun a ↦ by rw [hh, compFunc_apply, hb]⟩)

/-- The class $\mathsf{\Omega(1)}$ of projections, negated projections, and constants is a clone
on $\{0, 1\}$. -/
theorem isClone_classOmegaOne : IsClone classOmegaOne := by
  refine ⟨?_, fun f hf ↦ Or.inl (Or.inl hf)⟩; rintro h ⟨n, f, g, ((hf | hf) | hf), hg, hh⟩
  · rw [mk_mem_projections_iff] at hf; rcases hf with ⟨i, rfl⟩
    have h_eq : h = ⟨h.arity, g i⟩ := MultiFunc.ext rfl (heq_of_eq hh); exact h_eq.symm ▸ hg i
  · rw [mk_mem_outerNegSet_projections_iff] at hf; rcases hf with ⟨i, hfi⟩
    rcases hg i with ((hgi | hgi) | hgi)
    · rw [mk_mem_projections_iff] at hgi; rcases hgi with ⟨j, hj⟩
      exact Or.inl (Or.inr (mem_outerNegSet_projections_iff.mpr
        ⟨j, fun a ↦ by rw [hh, compFunc_apply, hfi, hj]⟩))
    · rw [mk_mem_outerNegSet_projections_iff] at hgi; rcases hgi with ⟨j, hj⟩
      exact Or.inl (Or.inl (mem_projections_iff.mpr
        ⟨j, fun a ↦ by rw [hh, compFunc_apply, hfi, hj, Bool.not_not]⟩))
    · rw [mk_mem_classC_iff] at hgi; rcases hgi with ⟨b, hb⟩
      exact Or.inr (mem_classC_iff.mpr ⟨!b, fun a ↦ by rw [hh, compFunc_apply, hfi, hb]⟩)
  · rw [mk_mem_classC_iff] at hf; rcases hf with ⟨b, hb⟩
    exact Or.inr (mem_classC_iff.mpr ⟨b, fun a ↦ by rw [hh, compFunc_apply, hb]⟩)

/-- The clone generated by $\{0, 1, \neg\}$ is $\mathsf{\Omega(1)}$
($\langle 0, 1, \neg \rangle = \mathsf{\Omega(1)}$). -/
theorem cloneGen_consts_negOp_eq_classOmegaOne :
    cloneGen {unaryConst0, unaryConst1, negOp} = classOmegaOne := by
  apply Set.Subset.antisymm
  · refine cloneGen_le isClone_classOmegaOne ?_; rintro f (rfl | rfl | rfl)
    · exact Or.inr (constOp_mem_classC 1 false)
    · exact Or.inr (constOp_mem_classC 1 true)
    · exact Or.inl (Or.inr (mk_mem_outerNegSet_projections_iff.mpr ⟨0, fun _ ↦ rfl⟩))
  · have hC := isClone_cloneGen {unaryConst0, unaryConst1, negOp}
    have hsub := subset_cloneGen {unaryConst0, unaryConst1, negOp}
    rintro ⟨n, φ⟩ ((hf | hf) | hf)
    · exact hC.2 hf
    · rw [mk_mem_outerNegSet_projections_iff] at hf; rcases hf with ⟨i, hi⟩
      exact hC.1 ⟨1, negOp.toFun, fun _ a ↦ a i, hsub (Or.inr (Or.inr rfl)),
        fun _ ↦ hC.2 (projOp_mem_projections Bool n i), funext hi⟩
    · rw [mk_mem_classC_iff] at hf; rcases hf with ⟨b, hb⟩; cases b
      · exact hC.1 ⟨1, unaryConst0.toFun, fun _ a ↦ a 0, hsub (Or.inl rfl),
          fun _ ↦ hC.2 (projOp_mem_projections Bool n 0), funext hb⟩
      · exact hC.1 ⟨1, unaryConst1.toFun, fun _ a ↦ a 0, hsub (Or.inr (Or.inl rfl)),
          fun _ ↦ hC.2 (projOp_mem_projections Bool n 0), funext hb⟩

end Papers.arxiv_2205_04593
