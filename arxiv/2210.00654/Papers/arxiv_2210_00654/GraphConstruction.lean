module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stepan L. Kuznetsov, "Relational Models for
   the Lambek Calculus with Intersection and Constants", arXiv:2210.00654,
   https://arxiv.org/abs/2210.00654v1, DOI: https://doi.org/10.46298/lmcs-19(4:32)2023. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Rel
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2210_00654.Calculi
import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Transfinite Labelled Graph Engine and Errata for `Lm:graph` / `Lm:graphH`

Formalizes under standard Lean axioms the labelled directed graph construction from Sections 3, 5,
and 7 of Stepan L. Kuznetsov, *Relational Models for the Lambek Calculus with Intersection and
Constants*, `arXiv:2210.00654v1` (LMCS 19(4:32), 2023), together with refutations of the literal
unrelativized statements of Lemmas 3.2 (`Lm:graph`) and 7.5 (`Lm:graphH`) and their repaired
finite-set-relativized formulation.

## Main declarations

- `LiteralGraphH`, `LiteralGraph`: faithful formalizations of the literal statements of Lemma 7.5
  (`Lm:graphH`, `Rmod_unit_jour.tex` lines 1023–1037) and Lemma 3.2 (`Lm:graph`, lines 465–480).
- `not_nonempty_literalGraphH`, `not_nonempty_literalGraph`, `not_exists_total_literalGraphH`:
  unconditional refutations under standard Lean axioms showing no such graphs exist (even for
  empty variable alphabets or total labelling functions).
- `GraphSystem`, `formulaGraphSystem`: universe-polymorphic algebraic/provability interface for
  the graph construction and its canonical instantiation on `Formula α` with `LEwuzDeriv H`.
- `FiniteRelGraph`, `FiniteRelGraph.HasCdot2`: repaired labelled graph interface relativizing
  `Aprev` and `Asucc` to arbitrary finite subsets `T : Finset V`, simultaneously guaranteeing
  edge-equivalence `((x, z) ∈ E ↔ (y, z) ∈ E)` on `T`.
- `exists_finiteRelGraph_noCdot2`, `exists_finiteRelGraph_withCdot2`: transfinite step-by-step
  constructions on `Option κ.ord.ToType` for both the Section 7 (`noCdot2`) and Sections 3/5
  (`withCdot2`) regimes.

## Source correspondence

- Section 3 (`Rmod_unit_jour.tex` lines 465–480): statement of Lemma 3.2.
- Section 3 (`Rmod_unit_jour.tex` lines 562–695): step-by-step graph construction and
  preservation of transitivity, reflexivity, antisymmetry, `cdot1`, and `cdot2`.
- Section 7 (`Rmod_unit_jour.tex` lines 1023–1042): hypothesis-relativized
  variant of Lemma 3.2 omitting `cdot2`.

## Formalization Notes

- **Erratum 2 (`Lm:graph`, `Rmod_unit_jour.tex` lines 465–480) and Erratum 3 (`Lm:graphH`,
  lines 1023–1037)**: Literally stated items 6 and 7 (`It:Aprev` and `It:Asucc`, resp. items 5
  and 6 in `Lm:graphH`) quantify universally over all `z : V` (resp. `x : V`) after fixing `x`
  (resp. `z`). Applying `Aprev` to `(y, A)` and `Asucc` to `(y, B)` forces `ℓ(x, z)` to equal
  both `A · (1 · B)` and `(A · 1) · B`, contradicting injectivity of `Formula.mul`. Moreover,
  in line 518 `(x, z) ∈ E → (y, z) ∈ E` fails in general for vertices `z` added after `x`.
  Relativizing `Aprev` and `Asucc` to arbitrary finite subsets `T : Finset V` repairs all three
  proofs (Sections 3, 5, and 7).
-/

public section

namespace Papers.arxiv_2210_00654

universe u v

open scoped Cardinal

/-! ### Errata 2 and 3: Refutation of Literal `Lm:graph` and `Lm:graphH` -/

/-- Literal formalization of Lemma 7.5 (`Lm:graphH`, `Rmod_unit_jour.tex` lines 1023–1037),
with edge labels defined on the subtype `{p : V × V // p ∈ E}` and unrelativized `Aprev`/`Asucc`
quantifiers. -/
structure LiteralGraphH (α : Type u) (H : Set (Sequent (Formula α))) :
    Type (max u (v + 1)) where
  /-- Non-empty vertex type `V`. -/
  V : Type v
  /-- Non-emptiness of `V`. -/
  nonempty : Nonempty V
  /-- Directed edge relation `E ⊆ V × V`. -/
  E : SetRel V V
  /-- Labelling function `ℓ : E → Formula α`. -/
  ℓ : {p : V × V // p ∈ E} → Formula α
  /-- Item 1: `E` is transitive. -/
  trans : E.IsTrans
  /-- Item 2: `E` is reflexive. -/
  refl : E.IsRefl
  /-- Item 2: every loop is labelled by `Formula.one`. -/
  loop_one : ∀ x : V, ℓ ⟨(x, x), @SetRel.refl _ E refl x⟩ = .one
  /-- Item 3: `E` is antisymmetric. -/
  antisymm : ∀ x y : V, x ≠ y → (x, y) ∈ E → (y, x) ∉ E
  /-- Item 4: multiplicative triangle condition under `LEwuzDeriv H`. -/
  cdot1 : ∀ (x y z : V) (hxy : (x, y) ∈ E) (hyz : (y, z) ∈ E),
    LEwuzDeriv H [ℓ ⟨(x, z), @SetRel.trans _ E _ _ _ trans hxy hyz⟩]
      (.mul (ℓ ⟨(x, y), hxy⟩) (ℓ ⟨(y, z), hyz⟩))
  /-- Item 5 (`It:Aprev`): unrelativized backward extension over all `z : V`. -/
  Aprev : ∀ (y : V) (A : Formula α), ∃ x : V, ∀ (z : V) (hz : (y, z) ∈ E),
    ∃ hxz : (x, z) ∈ E, ℓ ⟨(x, z), hxz⟩ = .mul A (ℓ ⟨(y, z), hz⟩)
  /-- Item 6 (`It:Asucc`): unrelativized forward extension over all `x : V`. -/
  Asucc : ∀ (y : V) (A : Formula α), ∃ z : V, ∀ (x : V) (hxy : (x, y) ∈ E),
    ∃ hxz : (x, z) ∈ E, ℓ ⟨(x, z), hxz⟩ = .mul (ℓ ⟨(x, y), hxy⟩) A

/-- Literal formalization of Lemma 3.2 (`Lm:graph`, `Rmod_unit_jour.tex` lines 465–480),
extending `LiteralGraphH α ∅` with item 5 (`It:cdot2`). -/
structure LiteralGraph (α : Type u) : Type (max u (v + 1))
    extends LiteralGraphH.{u, v} α ∅ where
  /-- Item 5 (`It:cdot2`): splitting of edges whose label implies a product. -/
  cdot2 : ∀ (x z : V) (hxz : (x, z) ∈ E) (B C : Formula α),
    LEwuzDeriv ∅ [ℓ ⟨(x, z), hxz⟩] (.mul B C) →
    ∃ (y : V) (hxy : (x, y) ∈ E) (hyz : (y, z) ∈ E),
      LEwuzDeriv ∅ [ℓ ⟨(x, y), hxy⟩] B ∧ LEwuzDeriv ∅ [ℓ ⟨(y, z), hyz⟩] C

private theorem mul_zero_assoc_absurd {α : Type u} (C B : Formula α) :
    Formula.mul (.zero) (.mul C B) = Formula.mul (.mul .zero C) B → False := by
  intro h
  injection h with h1 _
  cases h1

/-- No `LiteralGraphH` exists for any alphabet `α` (including empty `α`) and any hypothesis set
`H`. -/
theorem not_nonempty_literalGraphH (α : Type u) (H : Set (Sequent (Formula α))) :
    IsEmpty (LiteralGraphH.{u, v} α H) := by
  refine ⟨fun G => ?_⟩
  obtain ⟨y⟩ := G.nonempty
  obtain ⟨x, hx⟩ := G.Aprev y .zero
  obtain ⟨z, hz⟩ := G.Asucc y .zero
  have hyy : (y, y) ∈ G.E := @SetRel.refl _ G.E G.refl y
  obtain ⟨hxy, hlxy⟩ := hx y hyy
  obtain ⟨hyz, hlyz⟩ := hz y hyy
  obtain ⟨hxz₁, hlxz₁⟩ := hx z hyz
  obtain ⟨hxz₂, hlxz₂⟩ := hz x hxy
  have heq_sub : (⟨(x, z), hxz₁⟩ : {p : G.V × G.V // p ∈ G.E}) = ⟨(x, z), hxz₂⟩ := rfl
  have heq : Formula.mul .zero (.mul (G.ℓ ⟨(y, y), hyy⟩) .zero) =
      Formula.mul (.mul .zero (G.ℓ ⟨(y, y), hyy⟩)) .zero := by
    calc
      Formula.mul .zero (.mul (G.ℓ ⟨(y, y), hyy⟩) .zero)
        = Formula.mul .zero (G.ℓ ⟨(y, z), hyz⟩) := by rw [hlyz]
      _ = G.ℓ ⟨(x, z), hxz₁⟩ := hlxz₁.symm
      _ = G.ℓ ⟨(x, z), hxz₂⟩ := congrArg G.ℓ heq_sub
      _ = Formula.mul (G.ℓ ⟨(x, y), hxy⟩) .zero := hlxz₂
      _ = Formula.mul (.mul .zero (G.ℓ ⟨(y, y), hyy⟩)) .zero := by rw [hlxy]
  exact mul_zero_assoc_absurd (G.ℓ ⟨(y, y), hyy⟩) .zero heq

/-- Corollary: there does not exist any `LiteralGraphH α H`. -/
theorem not_exists_literalGraphH (α : Type u) (H : Set (Sequent (Formula α))) :
    ¬ Nonempty (LiteralGraphH.{u, v} α H) :=
  not_nonempty_iff.mpr (not_nonempty_literalGraphH α H)

/-- No `LiteralGraph` exists for any alphabet `α`. -/
theorem not_nonempty_literalGraph (α : Type u) : IsEmpty (LiteralGraph.{u, v} α) :=
  ⟨fun G => (not_nonempty_literalGraphH α ∅).false G.toLiteralGraphH⟩

/-- Corollary: there does not exist any `LiteralGraph α`. -/
theorem not_exists_literalGraph_empty (α : Type u) : ¬ Nonempty (LiteralGraph.{u, v} α) :=
  not_nonempty_iff.mpr (not_nonempty_literalGraph α)

/-- Even if edge labels are totalized to `ℓ : V → V → Formula α` and `Aprev`/`Asucc` explicitly
guarantee `(x, y) ∈ E` and `(y, z) ∈ E`, the unrelativized `Aprev` and `Asucc` properties remain
jointly contradictory over any reflexive non-empty graph. -/
theorem not_exists_total_literalGraphH {α : Type u} {V : Type v} [Nonempty V]
    (E : SetRel V V) (ℓ : V → V → Formula α) (hRefl : E.IsRefl)
    (hAprev : ∀ y : V, ∀ A : Formula α, ∃ x : V, (x, y) ∈ E ∧
      ∀ z : V, (y, z) ∈ E → ℓ x z = .mul A (ℓ y z))
    (hAsucc : ∀ y : V, ∀ A : Formula α, ∃ z : V, (y, z) ∈ E ∧
      ∀ x : V, (x, y) ∈ E → ℓ x z = .mul (ℓ x y) A) : False := by
  obtain ⟨y⟩ := ‹Nonempty V›
  obtain ⟨x, hxy, hx⟩ := hAprev y .zero
  obtain ⟨z, hyz, hz⟩ := hAsucc y .zero
  have hyy : (y, y) ∈ E := @SetRel.refl _ E hRefl y
  have hlxy : ℓ x y = .mul .zero (ℓ y y) := hx y hyy
  have hlyz : ℓ y z = .mul (ℓ y y) .zero := hz y hyy
  have heq : Formula.mul .zero (.mul (ℓ y y) .zero) = Formula.mul (.mul .zero (ℓ y y)) .zero := by
    calc
      Formula.mul .zero (.mul (ℓ y y) .zero) = Formula.mul .zero (ℓ y z) := by rw [hlyz]
      _ = ℓ x z := (hx z hyz).symm
      _ = Formula.mul (ℓ x y) .zero := hz x hxy
      _ = Formula.mul (.mul .zero (ℓ y y)) .zero := by rw [hlxy]
  exact mul_zero_assoc_absurd (ℓ y y) .zero heq

/-! ### Abstract Provability Interface `GraphSystem` -/

/-- Abstract multiplicative-unit provability system supporting the transfinite graph engine. -/
structure GraphSystem (Fm : Type u) : Type u where
  /-- Distinguished unit formula $\mathbf{1}$. -/
  one : Fm
  /-- Binary product $A \cdot B$. -/
  mul : Fm → Fm → Fm
  /-- Single-formula provability relation $\vdash A \to B$ as a binary relation on `Fm`. -/
  provRel : SetRel Fm Fm
  /-- Identity axiom $\vdash A \to A$. -/
  prov_refl : ∀ A : Fm, (A, A) ∈ provRel
  /-- Transitivity (Cut) on single-formula sequents. -/
  prov_trans : ∀ {A B C : Fm}, (A, B) ∈ provRel → (B, C) ∈ provRel → (A, C) ∈ provRel
  /-- Right associativity $\vdash (A \cdot B) \cdot C \to A \cdot (B \cdot C)$. -/
  prov_mul_assoc_to : ∀ A B C : Fm, (mul (mul A B) C, mul A (mul B C)) ∈ provRel
  /-- Left associativity $\vdash A \cdot (B \cdot C) \to (A \cdot B) \cdot C$. -/
  prov_mul_assoc_from : ∀ A B C : Fm, (mul A (mul B C), mul (mul A B) C) ∈ provRel
  /-- Monotonicity of product $\cdot$ under provability. -/
  prov_mul_mono : ∀ {A A' B B' : Fm},
    (A, A') ∈ provRel → (B, B') ∈ provRel → (mul A B, mul A' B') ∈ provRel
  /-- Left unit elimination $\vdash \mathbf{1} \cdot A \to A$. -/
  prov_one_mul_to : ∀ A : Fm, (mul one A, A) ∈ provRel
  /-- Right unit elimination $\vdash A \cdot \mathbf{1} \to A$. -/
  prov_mul_one_to : ∀ A : Fm, (mul A one, A) ∈ provRel
  /-- Left unit introduction $\vdash A \to \mathbf{1} \cdot A$. -/
  prov_to_one_mul : ∀ A : Fm, (A, mul one A) ∈ provRel
  /-- Right unit introduction $\vdash A \to A \cdot \mathbf{1}$. -/
  prov_to_mul_one : ∀ A : Fm, (A, mul A one) ∈ provRel

/-- Single-formula provability predicate `S.prov A B`, i.e., `(A, B) ∈ S.provRel`. -/
def GraphSystem.prov {Fm : Type u} (S : GraphSystem Fm) (A B : Fm) : Prop :=
  (A, B) ∈ S.provRel

/-- Definitional specification of `GraphSystem.prov`. -/
theorem GraphSystem.prov_def {Fm : Type u} (S : GraphSystem Fm) :
    S.prov = fun A B => (A, B) ∈ S.provRel := by funext A B; rw [GraphSystem.prov]

/-- Membership characterization of `GraphSystem.prov`. -/
lemma GraphSystem.prov_iff {Fm : Type u} (S : GraphSystem Fm) (A B : Fm) :
    S.prov A B ↔ (A, B) ∈ S.provRel := by rw [GraphSystem.prov]

/-- Canonical `GraphSystem` for `LEwuzDeriv H` on `Formula α`. -/
def formulaGraphSystem (α : Type u) (H : Set (Sequent (Formula α))) :
    GraphSystem (Formula α) where
  one := .one
  mul := .mul
  provRel := { p | LEwuzDeriv H [p.1] p.2 }
  prov_refl := LEwuzDeriv.axId
  prov_trans h₁ h₂ := by simpa using LEwuzDeriv.cutHead h₁ h₂
  prov_mul_assoc_to := LEwuzDeriv.mul_assoc_to
  prov_mul_assoc_from := LEwuzDeriv.mul_assoc_from
  prov_mul_mono := LEwuzDeriv.mul_mono
  prov_one_mul_to := LEwuzDeriv.one_mul_to
  prov_mul_one_to := LEwuzDeriv.mul_one_to
  prov_to_one_mul := LEwuzDeriv.to_one_mul
  prov_to_mul_one := LEwuzDeriv.to_mul_one

/-- Unapplied definitional specification of `formulaGraphSystem`. -/
theorem formulaGraphSystem_def (α : Type u) (H : Set (Sequent (Formula α))) :
    formulaGraphSystem α H =
      { one := .one
        mul := .mul
        provRel := { p | LEwuzDeriv H [p.1] p.2 }
        prov_refl := LEwuzDeriv.axId
        prov_trans := fun h₁ h₂ => by simpa using LEwuzDeriv.cutHead h₁ h₂
        prov_mul_assoc_to := LEwuzDeriv.mul_assoc_to
        prov_mul_assoc_from := LEwuzDeriv.mul_assoc_from
        prov_mul_mono := LEwuzDeriv.mul_mono
        prov_one_mul_to := LEwuzDeriv.one_mul_to
        prov_mul_one_to := LEwuzDeriv.mul_one_to
        prov_to_one_mul := LEwuzDeriv.to_one_mul
        prov_to_mul_one := LEwuzDeriv.to_mul_one } := by
  rw [formulaGraphSystem]

@[simp, grind =] lemma formulaGraphSystem_one (α : Type u) (H : Set (Sequent (Formula α))) :
    (formulaGraphSystem α H).one = .one := by rw [formulaGraphSystem]

@[simp, grind =] lemma formulaGraphSystem_mul (α : Type u) (H : Set (Sequent (Formula α))) :
    (formulaGraphSystem α H).mul = .mul := by rw [formulaGraphSystem]

@[simp, grind =] lemma formulaGraphSystem_prov (α : Type u) (H : Set (Sequent (Formula α)))
    (A B : Formula α) : (formulaGraphSystem α H).prov A B ↔ LEwuzDeriv H [A] B := by
  rw [GraphSystem.prov_iff, formulaGraphSystem]
  rfl

/-! ### Repaired Finite-Set-Relativized Graph Interface -/

/-- Repaired labelled directed graph `(V, E, ℓ)` for a `GraphSystem`, where `Aprev` and `Asucc`
are relativized to arbitrary finite sets `T : Finset V` and additionally guarantee edge-equivalence
on `T`. -/
structure FiniteRelGraph {Fm : Type u} (S : GraphSystem Fm) : Type (u + 1) where
  /-- Vertex type `V`. -/
  V : Type u
  /-- Non-emptiness of `V`. -/
  nonempty : Nonempty V
  /-- Directed edge relation `E ⊆ V × V`. -/
  E : SetRel V V
  /-- Edge labelling function `ℓ : V → V → Fm`. -/
  ℓ : V → V → Fm
  /-- Transitivity of `E`. -/
  trans : E.IsTrans
  /-- Reflexivity of `E`. -/
  refl : E.IsRefl
  /-- Every reflexive loop is labelled by `S.one`. -/
  loop_one : ∀ x : V, ℓ x x = S.one
  /-- Antisymmetry of `E`. -/
  antisymm : ∀ x y : V, x ≠ y → (x, y) ∈ E → (y, x) ∉ E
  /-- Multiplicative triangle condition (`It:cdot1`). -/
  cdot1 : ∀ x y z : V, (x, y) ∈ E → (y, z) ∈ E → S.prov (ℓ x z) (S.mul (ℓ x y) (ℓ y z))
  /-- Finite-set-relativized backward extension (`It:Aprev`). -/
  Aprev_fin : ∀ (T : Finset V) (y : V) (A : Fm), ∃ x : V,
    (x, y) ∈ E ∧ ℓ x y = S.mul A S.one ∧
    ∀ z ∈ T, ((x, z) ∈ E ↔ (y, z) ∈ E) ∧ ((y, z) ∈ E → ℓ x z = S.mul A (ℓ y z))
  /-- Finite-set-relativized forward extension (`It:Asucc`). -/
  Asucc_fin : ∀ (T : Finset V) (y : V) (A : Fm), ∃ z : V,
    (y, z) ∈ E ∧ ℓ y z = S.mul S.one A ∧
    ∀ x ∈ T, ((x, z) ∈ E ↔ (x, y) ∈ E) ∧ ((x, y) ∈ E → ℓ x z = S.mul (ℓ x y) A)

namespace FiniteRelGraph

/-- Product-splitting property (`It:cdot2`) for a `FiniteRelGraph`. -/
def HasCdot2 {Fm : Type u} {S : GraphSystem Fm} (G : FiniteRelGraph S) : Prop :=
  ∀ (x z : G.V) (B C : Fm), (x, z) ∈ G.E → S.prov (G.ℓ x z) (S.mul B C) →
    ∃ y : G.V, (x, y) ∈ G.E ∧ (y, z) ∈ G.E ∧ S.prov (G.ℓ x y) B ∧ S.prov (G.ℓ y z) C

lemma hasCdot2_def {Fm : Type u} {S : GraphSystem Fm} (G : FiniteRelGraph S) :
    G.HasCdot2 ↔
      ∀ (x z : G.V) (B C : Fm), (x, z) ∈ G.E → S.prov (G.ℓ x z) (S.mul B C) →
        ∃ y : G.V, (x, y) ∈ G.E ∧ (y, z) ∈ G.E ∧
          S.prov (G.ℓ x y) B ∧ S.prov (G.ℓ y z) C := Iff.rfl

@[simp, grind =] lemma hasCdot2_iff {Fm : Type u} {S : GraphSystem Fm} (G : FiniteRelGraph S) :
    G.HasCdot2 ↔
      ∀ (x z : G.V) (B C : Fm), (x, z) ∈ G.E → S.prov (G.ℓ x z) (S.mul B C) →
        ∃ y : G.V, (x, y) ∈ G.E ∧ (y, z) ∈ G.E ∧
          S.prov (G.ℓ x y) B ∧ S.prov (G.ℓ y z) C := Iff.rfl

/-- Singleton specialization of `Aprev_fin` for backward witness lookup. -/
theorem aprev_singleton {Fm : Type u} {S : GraphSystem Fm} (G : FiniteRelGraph S)
    (y z : G.V) (A : Fm) :
    ∃ x : G.V, (x, y) ∈ G.E ∧ G.ℓ x y = S.mul A S.one ∧
      ((x, z) ∈ G.E ↔ (y, z) ∈ G.E) ∧ ((y, z) ∈ G.E → G.ℓ x z = S.mul A (G.ℓ y z)) := by
  obtain ⟨x, hxy, hℓ, hz⟩ := G.Aprev_fin {z} y A
  have hz' := hz z (Finset.mem_singleton_self z)
  exact ⟨x, hxy, hℓ, hz'.1, hz'.2⟩

/-- Singleton specialization of `Asucc_fin` for forward witness lookup. -/
theorem asucc_singleton {Fm : Type u} {S : GraphSystem Fm} (G : FiniteRelGraph S)
    (x y : G.V) (A : Fm) :
    ∃ z : G.V, (y, z) ∈ G.E ∧ G.ℓ y z = S.mul S.one A ∧
      ((x, z) ∈ G.E ↔ (x, y) ∈ G.E) ∧ ((x, y) ∈ G.E → G.ℓ x z = S.mul (G.ℓ x y) A) := by
  obtain ⟨z, hyz, hℓ, hx⟩ := G.Asucc_fin {x} y A
  have hx' := hx x (Finset.mem_singleton_self x)
  exact ⟨z, hyz, hℓ, hx'.1, hx'.2⟩

end FiniteRelGraph

/-! ### Reservoir Cardinality, Tasks, and Transfinite Schedule -/

private noncomputable def graphKappa (Fm : Type u) : Cardinal.{u} :=
  max Cardinal.aleph0 #Fm

private lemma aleph0_le_graphKappa (Fm : Type u) : Cardinal.aleph0 ≤ graphKappa Fm :=
  le_max_left _ _

private lemma mk_fm_le_graphKappa (Fm : Type u) : #Fm ≤ graphKappa Fm :=
  le_max_right _ _

private lemma graphKappa_ne_zero (Fm : Type u) : graphKappa Fm ≠ 0 :=
  (Cardinal.aleph0_pos.trans_le (aleph0_le_graphKappa Fm)).ne'

private lemma nonempty_ord_graphKappa (Fm : Type u) :
    Nonempty (graphKappa Fm).ord.ToType :=
  Cardinal.nonempty_ord_toType (graphKappa_ne_zero Fm)

private abbrev GraphVertex (Fm : Type u) : Type u :=
  Option (graphKappa Fm).ord.ToType

private lemma mk_graphVertex_eq (Fm : Type u) : #(GraphVertex Fm) = graphKappa Fm := by
  rw [Cardinal.mk_option, Cardinal.mk_ord_toType]
  exact Cardinal.add_eq_left (aleph0_le_graphKappa Fm)
    (Cardinal.one_le_aleph0.trans (aleph0_le_graphKappa Fm))

private inductive GraphTask (Fm : Type u) : Type u where
  | type0 (y : GraphVertex Fm) (A : Fm) : GraphTask Fm
  | type1 (y : GraphVertex Fm) (A : Fm) : GraphTask Fm
  | type2 (x z : GraphVertex Fm) (B C : Fm) : GraphTask Fm

private lemma mk_graphTask_le (Fm : Type u) : #(GraphTask Fm) ≤ graphKappa Fm := by
  let enc : GraphTask Fm →
      ((GraphVertex Fm × Fm) ⊕ (GraphVertex Fm × Fm)) ⊕
        (GraphVertex Fm × GraphVertex Fm × Fm × Fm) := fun t =>
    match t with
    | .type0 y A => .inl (.inl (y, A))
    | .type1 y A => .inl (.inr (y, A))
    | .type2 x z B C => .inr (x, z, B, C)
  have hinj : Function.Injective enc := by
    rintro ⟨⟩ ⟨⟩ h <;> simp [enc] at h <;> simp_all
  refine (Cardinal.mk_le_of_injective hinj).trans ?_
  have h0 := aleph0_le_graphKappa Fm
  have hV : #(GraphVertex Fm) ≤ graphKappa Fm := (mk_graphVertex_eq Fm).le
  have hF : #Fm ≤ graphKappa Fm := mk_fm_le_graphKappa Fm
  simp only [Cardinal.mk_sum, Cardinal.mk_prod, Cardinal.lift_id]
  exact Cardinal.add_le_of_le h0
    (Cardinal.add_le_of_le h0 (Cardinal.mul_le_of_le h0 hV hF) (Cardinal.mul_le_of_le h0 hV hF))
    (Cardinal.mul_le_of_le h0 hV (Cardinal.mul_le_of_le h0 hV (Cardinal.mul_le_of_le h0 hF hF)))

private lemma exists_graphSched {Fm : Type u} (S : GraphSystem Fm) :
    Nonempty ((graphKappa Fm).ord.ToType ≃ GraphTask Fm × (graphKappa Fm).ord.ToType) := by
  have : Nonempty (GraphTask Fm) := ⟨.type0 none S.one⟩
  rw [← Cardinal.eq]
  simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_ord_toType]
  exact (Cardinal.mul_eq_right (aleph0_le_graphKappa Fm) (mk_graphTask_le Fm)
    (Cardinal.mk_ne_zero _)).symm

private noncomputable def graphSched {Fm : Type u} (S : GraphSystem Fm) :
    (graphKappa Fm).ord.ToType ≃ GraphTask Fm × (graphKappa Fm).ord.ToType :=
  Classical.choice (exists_graphSched S)

private lemma exists_stage_gt {Fm : Type u} (S : GraphSystem Fm)
    (θ₁ : (graphKappa Fm).ord.ToType) (t : GraphTask Fm) :
    ∃ θ : (graphKappa Fm).ord.ToType, θ₁ < θ ∧ (graphSched S θ).1 = t := by
  classical
  by_contra hno
  push Not at hno
  have hle : ∀ ξ : (graphKappa Fm).ord.ToType, (graphSched S).symm (t, ξ) ≤ θ₁ := by
    intro ξ
    refine le_of_not_gt fun hgt => hno _ hgt ?_
    rw [Equiv.apply_symm_apply]
  let f : (graphKappa Fm).ord.ToType → Set.Iic θ₁ := fun ξ => ⟨(graphSched S).symm (t, ξ), hle ξ⟩
  have hfinj : Function.Injective f := by
    intro ξ₁ ξ₂ heq
    have heq' : (graphSched S).symm (t, ξ₁) = (graphSched S).symm (t, ξ₂) :=
      congrArg Subtype.val heq
    exact congrArg Prod.snd ((graphSched S).symm.injective heq')
  have hmk := Cardinal.mk_le_of_injective hfinj
  have hlt : #(Set.Iic θ₁) < #((graphKappa Fm).ord.ToType) :=
    Cardinal.mk_Iic_lt θ₁ (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
      (by rw [Cardinal.mk_ord_toType]; exact aleph0_le_graphKappa Fm)
  exact (hlt.trans_le hmk).false

/-! ### Active Sets, Stage Ordering, and Step-by-Step Construction -/

private abbrev active {Fm : Type u} (θ : (graphKappa Fm).ord.ToType)
    (v : GraphVertex Fm) : Prop :=
  match v with | none => True | some ξ => ξ < θ

private abbrev activeLe {Fm : Type u} (θ : (graphKappa Fm).ord.ToType)
    (v : GraphVertex Fm) : Prop :=
  match v with | none => True | some ξ => ξ ≤ θ

private noncomputable def vStage {Fm : Type u} :
    GraphVertex Fm → (graphKappa Fm).ord.ToType
  | none => Classical.choice (nonempty_ord_graphKappa Fm)
  | some ξ => ξ

private lemma vStage_lt_imp_active {Fm : Type u} {v : GraphVertex Fm}
    {θ : (graphKappa Fm).ord.ToType} (h : vStage v < θ) : active θ v := by
  cases v with | none => trivial | some _ => exact h

private lemma active_imp_activeLe {Fm : Type u} {v : GraphVertex Fm}
    {θ : (graphKappa Fm).ord.ToType} (h : active θ v) : activeLe θ v := by
  cases v with | none => trivial | some _ => exact le_of_lt h

private lemma activeLe_imp_active_of_lt {Fm : Type u} {v : GraphVertex Fm}
    {θ₁ θ₂ : (graphKappa Fm).ord.ToType} (hlt : θ₁ < θ₂) (h : activeLe θ₁ v) :
    active θ₂ v := by
  cases v with | none => trivial | some _ => exact lt_of_le_of_lt h hlt

private lemma activeLe_vStage {Fm : Type u} (v : GraphVertex Fm) : activeLe (vStage v) v := by
  cases v with | none => trivial | some _ => exact le_rfl

private lemma activeLe_of_vStage_le {Fm : Type u} {v : GraphVertex Fm}
    {θ : (graphKappa Fm).ord.ToType} (h : vStage v ≤ θ) : activeLe θ v := by
  cases v with | none => trivial | some _ => exact h

private lemma activeLe_imp_active_of_ne {Fm : Type u} {θ : (graphKappa Fm).ord.ToType}
    {v : GraphVertex Fm} (hv : activeLe θ v) (hne : v ≠ some θ) : active θ v := by
  cases v with
  | none => trivial
  | some ξ => exact lt_of_le_of_ne hv (fun h => hne (congrArg some h))

private lemma some_not_active {Fm : Type u} (θ : (graphKappa Fm).ord.ToType) :
    ¬ active θ (some θ : GraphVertex Fm) := lt_irrefl θ

private lemma some_activeLe {Fm : Type u} (θ : (graphKappa Fm).ord.ToType) :
    activeLe θ (some θ : GraphVertex Fm) := le_rfl

private noncomputable def edgeStage {Fm : Type u} :
    GraphVertex Fm → GraphVertex Fm → Option (graphKappa Fm).ord.ToType
  | none, none => none
  | some ξ, none => some ξ
  | none, some η => some η
  | some ξ, some η => some (max ξ η)

private lemma edgeStage_symm {Fm : Type u} (u v : GraphVertex Fm) :
    edgeStage u v = edgeStage v u := by
  cases u <;> cases v <;> simp [edgeStage, max_comm]

private lemma edgeStage_eq_none_iff {Fm : Type u} {u v : GraphVertex Fm} :
    edgeStage u v = none ↔ u = none ∧ v = none := by
  cases u <;> cases v <;> simp [edgeStage]

private lemma edgeStage_eq_some_iff {Fm : Type u} {u v : GraphVertex Fm}
    {θ : (graphKappa Fm).ord.ToType} :
    edgeStage u v = some θ ↔
      (activeLe θ u ∧ activeLe θ v) ∧ (u = some θ ∨ v = some θ) := by
  cases u with
  | none =>
    cases v with
    | none => simp [edgeStage]
    | some η => simp only [edgeStage, Option.some.injEq, activeLe, true_and,
        reduceCtorEq, false_or]; exact ⟨fun h => ⟨le_of_eq h, h⟩, fun h => h.2⟩
  | some ξ =>
    cases v with
    | none => simp only [edgeStage, Option.some.injEq, activeLe, and_true,
        reduceCtorEq, or_false]; exact ⟨fun h => ⟨le_of_eq h, h⟩, fun h => h.2⟩
    | some η =>
      simp only [edgeStage, activeLe, Option.some.injEq]
      constructor
      · intro h
        rw [← h]
        refine ⟨⟨le_max_left ξ η, le_max_right ξ η⟩, ?_⟩
        rcases le_total ξ η with hle | hle
        · exact Or.inr (max_eq_right hle).symm
        · exact Or.inl (max_eq_left hle).symm
      · rintro ⟨⟨hξ, hη⟩, rfl | rfl⟩
        · exact max_eq_left hη
        · exact max_eq_right hξ

private lemma active_iff_edgeStage_lt {Fm : Type u} {u v : GraphVertex Fm}
    {θ : (graphKappa Fm).ord.ToType} :
    (active θ u ∧ active θ v) ↔
      (edgeStage u v = none ∨ ∃ ξ < θ, edgeStage u v = some ξ) := by
  cases u with
  | none => cases v <;> simp [edgeStage]
  | some ξ => cases v <;> simp [edgeStage, max_lt_iff]

private lemma activeLe_iff_edgeStage_le {Fm : Type u} {u v : GraphVertex Fm}
    {θ : (graphKappa Fm).ord.ToType} :
    (activeLe θ u ∧ activeLe θ v) ↔
      (edgeStage u v = none ∨ ∃ ξ ≤ θ, edgeStage u v = some ξ) := by
  cases u with
  | none => cases v <;> simp [edgeStage]
  | some ξ => cases v <;> simp [edgeStage, max_le_iff]

private noncomputable def evalBefore {Fm : Type u} (S : GraphSystem Fm)
    (θ : (graphKappa Fm).ord.ToType)
    (prev : ∀ ξ : (graphKappa Fm).ord.ToType, ξ < θ →
      GraphVertex Fm → GraphVertex Fm → Option Fm)
    (u v : GraphVertex Fm) : Option Fm := by
  classical
  exact match edgeStage u v with
  | none => some S.one
  | some ξ => if h : ξ < θ then prev ξ h u v else none

private noncomputable def stepFunc {Fm : Type u} (S : GraphSystem Fm) (useType2 : Bool)
    (θ : (graphKappa Fm).ord.ToType)
    (prev : ∀ ξ : (graphKappa Fm).ord.ToType, ξ < θ →
      GraphVertex Fm → GraphVertex Fm → Option Fm) :
    GraphVertex Fm → GraphVertex Fm → Option Fm := by
  classical
  exact fun u v =>
    if u = some θ ∧ v = some θ then some S.one
    else match (graphSched S θ).1 with
    | .type0 y A =>
      if active θ y then
        if u = some θ then
          if active θ v then (evalBefore S θ prev y v).map (S.mul A) else none
        else none
      else none
    | .type1 y A =>
      if active θ y then
        if v = some θ then
          if active θ u then (evalBefore S θ prev u y).map (fun lbl => S.mul lbl A) else none
        else none
      else none
    | .type2 x z B C =>
      if useType2 = true ∧ active θ x ∧ active θ z ∧ x ≠ z ∧
          ∃ lxz, evalBefore S θ prev x z = some lxz ∧ S.prov lxz (S.mul B C) then
        if v = some θ then
          if active θ u then (evalBefore S θ prev u x).map (fun lbl => S.mul lbl B) else none
        else if u = some θ then
          if active θ v then (evalBefore S θ prev z v).map (S.mul C) else none
        else none
      else none

private noncomputable def stepEdges {Fm : Type u} (S : GraphSystem Fm) (useType2 : Bool)
    (θ : (graphKappa Fm).ord.ToType) : GraphVertex Fm → GraphVertex Fm → Option Fm :=
  WellFoundedLT.fix (motive := fun _ => GraphVertex Fm → GraphVertex Fm → Option Fm)
    (stepFunc S useType2) θ

private noncomputable def beforeEdge {Fm : Type u} (S : GraphSystem Fm) (useType2 : Bool)
    (θ : (graphKappa Fm).ord.ToType) (u v : GraphVertex Fm) : Option Fm :=
  evalBefore S θ (fun ξ _ => stepEdges S useType2 ξ) u v

private noncomputable def uptoEdge {Fm : Type u} (S : GraphSystem Fm) (useType2 : Bool)
    (θ : (graphKappa Fm).ord.ToType) (u v : GraphVertex Fm) : Option Fm := by
  classical
  exact match edgeStage u v with
  | none => some S.one
  | some ξ => if ξ ≤ θ then stepEdges S useType2 ξ u v else none

private noncomputable def infEdge {Fm : Type u} (S : GraphSystem Fm) (useType2 : Bool)
    (u v : GraphVertex Fm) : Option Fm :=
  match edgeStage u v with
  | none => some S.one
  | some ξ => stepEdges S useType2 ξ u v

private lemma stepEdges_eq {Fm : Type u} (S : GraphSystem Fm) (useType2 : Bool)
    (θ : (graphKappa Fm).ord.ToType) :
    stepEdges S useType2 θ = stepFunc S useType2 θ (fun ξ _ => stepEdges S useType2 ξ) :=
  WellFoundedLT.fix_eq (motive := fun _ => GraphVertex Fm → GraphVertex Fm → Option Fm)
    (stepFunc S useType2) θ

private lemma evalBefore_stepEdges {Fm : Type u} (S : GraphSystem Fm) (useType2 : Bool)
    (θ : (graphKappa Fm).ord.ToType) (a b : GraphVertex Fm) :
    evalBefore S θ (fun ξ _ => stepEdges S useType2 ξ) a b =
      beforeEdge S useType2 θ a b :=
  rfl

private lemma stepEdges_self {Fm : Type u} (S : GraphSystem Fm) (useType2 : Bool)
    (θ : (graphKappa Fm).ord.ToType) :
    stepEdges S useType2 θ (some θ) (some θ) = some S.one := by
  rw [congrFun (congrFun (stepEdges_eq S useType2 θ) (some θ)) (some θ)]
  simp [stepFunc]

private lemma stepEdges_type0 {Fm : Type u} {S : GraphSystem Fm} {useType2 : Bool}
    {θ : (graphKappa Fm).ord.ToType} {y v : GraphVertex Fm} {A : Fm}
    (hs : (graphSched S θ).1 = .type0 y A) (hy : active θ y) (hv : active θ v) :
    stepEdges S useType2 θ (some θ) v = (beforeEdge S useType2 θ y v).map (S.mul A) := by
  have hv_ne : v ≠ some θ := fun h => some_not_active θ (h ▸ hv)
  rw [congrFun (congrFun (stepEdges_eq S useType2 θ) (some θ)) v]
  dsimp [stepFunc]
  simp only [evalBefore_stepEdges, hs]
  simp [hy, hv, hv_ne]

private lemma stepEdges_type1 {Fm : Type u} {S : GraphSystem Fm} {useType2 : Bool}
    {θ : (graphKappa Fm).ord.ToType} {u y : GraphVertex Fm} {A : Fm}
    (hs : (graphSched S θ).1 = .type1 y A) (hy : active θ y) (hu : active θ u) :
    stepEdges S useType2 θ u (some θ) =
      (beforeEdge S useType2 θ u y).map (fun lbl => S.mul lbl A) := by
  have hu_ne : u ≠ some θ := fun h => some_not_active θ (h ▸ hu)
  rw [congrFun (congrFun (stepEdges_eq S useType2 θ) u) (some θ)]
  dsimp [stepFunc]
  simp only [evalBefore_stepEdges, hs]
  simp [hy, hu, hu_ne]

private lemma stepEdges_type2_in {Fm : Type u} {S : GraphSystem Fm}
    {θ : (graphKappa Fm).ord.ToType} {x z u : GraphVertex Fm} {B C lxz : Fm}
    (hs : (graphSched S θ).1 = .type2 x z B C) (hx : active θ x) (hz : active θ z)
    (hxz : x ≠ z) (heb : beforeEdge S true θ x z = some lxz) (hp : S.prov lxz (S.mul B C))
    (hu : active θ u) :
    stepEdges S true θ u (some θ) =
      (beforeEdge S true θ u x).map (fun lbl => S.mul lbl B) := by
  have hu_ne : u ≠ some θ := fun h => some_not_active θ (h ▸ hu)
  have hcond : true = true ∧ active θ x ∧ active θ z ∧ x ≠ z ∧
      ∃ lxz, beforeEdge S true θ x z = some lxz ∧ S.prov lxz (S.mul B C) :=
    ⟨rfl, hx, hz, hxz, lxz, heb, hp⟩
  rw [congrFun (congrFun (stepEdges_eq S true θ) u) (some θ)]
  dsimp [stepFunc]
  simp only [evalBefore_stepEdges, hs]
  simp [hu_ne, hcond, hu]

private lemma stepEdges_type2_out {Fm : Type u} {S : GraphSystem Fm}
    {θ : (graphKappa Fm).ord.ToType} {x z v : GraphVertex Fm} {B C lxz : Fm}
    (hs : (graphSched S θ).1 = .type2 x z B C) (hx : active θ x) (hz : active θ z)
    (hxz : x ≠ z) (heb : beforeEdge S true θ x z = some lxz) (hp : S.prov lxz (S.mul B C))
    (hv : active θ v) :
    stepEdges S true θ (some θ) v = (beforeEdge S true θ z v).map (S.mul C) := by
  have hv_ne : v ≠ some θ := fun h => some_not_active θ (h ▸ hv)
  have hcond : true = true ∧ active θ x ∧ active θ z ∧ x ≠ z ∧
      ∃ lxz, beforeEdge S true θ x z = some lxz ∧ S.prov lxz (S.mul B C) :=
    ⟨rfl, hx, hz, hxz, lxz, heb, hp⟩
  rw [congrFun (congrFun (stepEdges_eq S true θ) (some θ)) v]
  dsimp [stepFunc]
  simp only [evalBefore_stepEdges, hs]
  simp [hv_ne, hcond, hv]

private lemma stepEdges_eq_some_cases {Fm : Type u} {S : GraphSystem Fm} {useType2 : Bool}
    {θ : (graphKappa Fm).ord.ToType} {u v : GraphVertex Fm} {lbl : Fm}
    (h : stepEdges S useType2 θ u v = some lbl) :
    (u = some θ ∧ v = some θ ∧ lbl = S.one) ∨
    (u = some θ ∧ active θ v ∧
      ((∃ y A, (graphSched S θ).1 = .type0 y A ∧ active θ y ∧
        ∃ b, beforeEdge S useType2 θ y v = some b ∧ lbl = S.mul A b) ∨
       (∃ x z B C lxz, useType2 = true ∧ (graphSched S θ).1 = .type2 x z B C ∧
        active θ x ∧ active θ z ∧ x ≠ z ∧
        beforeEdge S useType2 θ x z = some lxz ∧ S.prov lxz (S.mul B C) ∧
        ∃ b, beforeEdge S useType2 θ z v = some b ∧ lbl = S.mul C b))) ∨
    (v = some θ ∧ active θ u ∧
      ((∃ y A, (graphSched S θ).1 = .type1 y A ∧ active θ y ∧
        ∃ b, beforeEdge S useType2 θ u y = some b ∧ lbl = S.mul b A) ∨
       (∃ x z B C lxz, useType2 = true ∧ (graphSched S θ).1 = .type2 x z B C ∧
        active θ x ∧ active θ z ∧ x ≠ z ∧
        beforeEdge S useType2 θ x z = some lxz ∧ S.prov lxz (S.mul B C) ∧
        ∃ b, beforeEdge S useType2 θ u x = some b ∧ lbl = S.mul b B))) := by
  classical
  rw [congrFun (congrFun (stepEdges_eq S useType2 θ) u) v] at h
  dsimp [stepFunc] at h
  by_cases huv : u = some θ ∧ v = some θ
  · simp only [huv, ↓reduceIte] at h
    injection h with h1
    exact Or.inl ⟨huv.1, huv.2, h1.symm⟩
  · simp only [huv, ↓reduceIte] at h
    cases hs : (graphSched S θ).1 with
    | type0 y A =>
      rw [hs] at h; dsimp only at h
      by_cases hy : active θ y
      · simp only [hy, ↓reduceIte] at h
        by_cases hu : u = some θ
        · simp only [hu, ↓reduceIte] at h
          by_cases hv : active θ v
          · simp only [hv, ↓reduceIte, evalBefore_stepEdges, Option.map_eq_some_iff] at h
            rcases h with ⟨b, hb, rfl⟩
            exact Or.inr (Or.inl ⟨hu, hv, Or.inl ⟨y, A, rfl, hy, b, hb, rfl⟩⟩)
          · simp [hv] at h
        · simp [hu] at h
      · simp [hy] at h
    | type1 y A =>
      rw [hs] at h; dsimp only at h
      by_cases hy : active θ y
      · simp only [hy, ↓reduceIte] at h
        by_cases hv : v = some θ
        · simp only [hv, ↓reduceIte] at h
          by_cases hu : active θ u
          · simp only [hu, ↓reduceIte, evalBefore_stepEdges, Option.map_eq_some_iff] at h
            rcases h with ⟨b, hb, rfl⟩
            exact Or.inr (Or.inr ⟨hv, hu, Or.inl ⟨y, A, rfl, hy, b, hb, rfl⟩⟩)
          · simp [hu] at h
        · simp [hv] at h
      · simp [hy] at h
    | type2 x z B C =>
      rw [hs] at h; dsimp only at h
      by_cases hc : useType2 = true ∧ active θ x ∧ active θ z ∧ x ≠ z ∧
          ∃ lxz, evalBefore S θ (fun ξ _ => stepEdges S useType2 ξ) x z = some lxz ∧
            S.prov lxz (S.mul B C)
      · rw [ite_eq_left hc] at h
        simp only [evalBefore_stepEdges] at hc h
        rcases hc with ⟨rfl, hx, hz, hxz, lxz, hlxz, hprov⟩
        by_cases hv : v = some θ
        · simp only [hv, ↓reduceIte] at h
          by_cases hu : active θ u
          · simp only [hu, ↓reduceIte, Option.map_eq_some_iff] at h
            rcases h with ⟨b, hb, rfl⟩
            exact Or.inr (Or.inr ⟨hv, hu, Or.inr
              ⟨x, z, B, C, lxz, rfl, rfl, hx, hz, hxz, hlxz, hprov, b, hb, rfl⟩⟩)
          · simp [hu] at h
        · simp only [hv, ↓reduceIte] at h
          by_cases hu : u = some θ
          · simp only [hu, ↓reduceIte] at h
            by_cases hv' : active θ v
            · simp only [hv', ↓reduceIte, Option.map_eq_some_iff] at h
              rcases h with ⟨b, hb, rfl⟩
              exact Or.inr (Or.inl ⟨hu, hv', Or.inr
                ⟨x, z, B, C, lxz, rfl, rfl, hx, hz, hxz, hlxz, hprov, b, hb, rfl⟩⟩)
            · simp [hv'] at h
          · simp [hu] at h
      · rw [ite_eq_right hc] at h; cases h

private lemma uptoEdge_eq_stepEdges {Fm : Type u} {S : GraphSystem Fm} {useType2 : Bool}
    {θ : (graphKappa Fm).ord.ToType} {u v : GraphVertex Fm}
    (he : edgeStage u v = some θ) :
    uptoEdge S useType2 θ u v = stepEdges S useType2 θ u v := by
  classical
  dsimp [uptoEdge]
  rw [he]; simp

private lemma uptoEdge_eq_beforeEdge_of_ne {Fm : Type u} {S : GraphSystem Fm} {useType2 : Bool}
    {θ : (graphKappa Fm).ord.ToType} {u v : GraphVertex Fm} (he : edgeStage u v ≠ some θ) :
    uptoEdge S useType2 θ u v = beforeEdge S useType2 θ u v := by
  classical
  dsimp [uptoEdge, beforeEdge, evalBefore]
  cases h : edgeStage u v with
  | none => rfl
  | some ξ =>
    have hne : ξ ≠ θ := fun h' => he (by simp [h, h'])
    dsimp only
    simp [le_iff_lt_or_eq, hne]

private lemma uptoEdge_eq_beforeEdge_of_active {Fm : Type u} {S : GraphSystem Fm} {useType2 : Bool}
    {θ : (graphKappa Fm).ord.ToType} {u v : GraphVertex Fm}
    (hu : active θ u) (hv : active θ v) :
    uptoEdge S useType2 θ u v = beforeEdge S useType2 θ u v := by
  refine uptoEdge_eq_beforeEdge_of_ne fun he => ?_
  rcases active_iff_edgeStage_lt.mp ⟨hu, hv⟩ with h0 | ⟨ξ, hlt, hξ⟩
  · simp [he] at h0
  · rw [he] at hξ; cases hξ; exact lt_irrefl θ hlt

private lemma beforeEdge_eq_uptoEdge_of_activeLe {Fm : Type u} {S : GraphSystem Fm}
    {useType2 : Bool} {ξ θ : (graphKappa Fm).ord.ToType} (hlt : ξ < θ)
    {u v : GraphVertex Fm} (hu : activeLe ξ u) (hv : activeLe ξ v) :
    beforeEdge S useType2 θ u v = uptoEdge S useType2 ξ u v := by
  classical
  dsimp [beforeEdge, evalBefore, uptoEdge]
  rcases activeLe_iff_edgeStage_le.mp ⟨hu, hv⟩ with h0 | ⟨η, hle, hη⟩
  · rw [h0]
  · rw [hη]; simp [hle, lt_of_le_of_lt hle hlt]

private lemma infEdge_eq_beforeEdge_of_active {Fm : Type u} {S : GraphSystem Fm} {useType2 : Bool}
    {θ : (graphKappa Fm).ord.ToType} {u v : GraphVertex Fm}
    (hu : active θ u) (hv : active θ v) :
    infEdge S useType2 u v = beforeEdge S useType2 θ u v := by
  classical
  dsimp [infEdge, beforeEdge, evalBefore]
  rcases active_iff_edgeStage_lt.mp ⟨hu, hv⟩ with h0 | ⟨ξ, hlt, hξ⟩
  · rw [h0]
  · rw [hξ]; simp [hlt]

private lemma infEdge_eq_uptoEdge_of_activeLe {Fm : Type u} {S : GraphSystem Fm} {useType2 : Bool}
    {θ : (graphKappa Fm).ord.ToType} {u v : GraphVertex Fm}
    (hu : activeLe θ u) (hv : activeLe θ v) :
    infEdge S useType2 u v = uptoEdge S useType2 θ u v := by
  classical
  dsimp [infEdge, uptoEdge]
  rcases activeLe_iff_edgeStage_le.mp ⟨hu, hv⟩ with h0 | ⟨ξ, hle, hξ⟩
  · rw [h0]
  · rw [hξ]; simp [hle]

/-! ### Invariant Preservation Along the Transfinite Construction -/

private structure ValidEdge {Fm : Type u} (S : GraphSystem Fm)
    (edge : GraphVertex Fm → GraphVertex Fm → Option Fm)
    (act : GraphVertex Fm → Prop) : Prop where
  active_of_eq_some : ∀ {u v lbl}, edge u v = some lbl → act u ∧ act v
  refl_loop : ∀ {u}, act u → edge u u = some S.one
  antisymm : ∀ {u v}, u ≠ v → (edge u v).isSome → ¬ (edge v u).isSome
  trans_cdot1 : ∀ {x y z lx ly}, edge x y = some lx → edge y z = some ly →
    ∃ lz, edge x z = some lz ∧ S.prov lz (S.mul lx ly)

private lemma uptoEdge_active_of_eq_some {Fm : Type u} {S : GraphSystem Fm} {useType2 : Bool}
    {θ : (graphKappa Fm).ord.ToType} {u v : GraphVertex Fm} {lbl : Fm}
    (h : uptoEdge S useType2 θ u v = some lbl) : activeLe θ u ∧ activeLe θ v := by
  classical
  dsimp [uptoEdge] at h
  cases he : edgeStage u v with
  | none =>
    obtain ⟨rfl, rfl⟩ := edgeStage_eq_none_iff.mp he
    exact ⟨trivial, trivial⟩
  | some ξ =>
    rw [he] at h; dsimp only at h
    split_ifs at h with hle
    exact activeLe_iff_edgeStage_le.mpr (Or.inr ⟨ξ, hle, he⟩)

private lemma beforeEdge_active_of_eq_some {Fm : Type u} {S : GraphSystem Fm} {useType2 : Bool}
    {θ : (graphKappa Fm).ord.ToType} {u v : GraphVertex Fm} {lbl : Fm}
    (h : beforeEdge S useType2 θ u v = some lbl) : active θ u ∧ active θ v := by
  classical
  dsimp [beforeEdge, evalBefore] at h
  cases he : edgeStage u v with
  | none =>
    obtain ⟨rfl, rfl⟩ := edgeStage_eq_none_iff.mp he
    exact ⟨trivial, trivial⟩
  | some ξ =>
    rw [he] at h; dsimp only at h
    split_ifs at h with hlt
    exact active_iff_edgeStage_lt.mpr (Or.inr ⟨ξ, hlt, he⟩)

private lemma beforeEdge_valid {Fm : Type u} {S : GraphSystem Fm} {useType2 : Bool}
    {θ : (graphKappa Fm).ord.ToType}
    (ih : ∀ ξ < θ, ValidEdge S (uptoEdge S useType2 ξ) (activeLe ξ)) :
    ValidEdge S (beforeEdge S useType2 θ) (active θ) := by
  classical
  refine ⟨beforeEdge_active_of_eq_some, ?_, ?_, ?_⟩
  · intro u hu
    cases u with
    | none => simp [beforeEdge, evalBefore, edgeStage]
    | some ξ =>
      have hlt : ξ < θ := hu
      have hself : edgeStage (some ξ) (some ξ) = some ξ := by simp [edgeStage]
      rw [beforeEdge_eq_uptoEdge_of_activeLe hlt (some_activeLe ξ) (some_activeLe ξ)]
      exact (ih ξ hlt).refl_loop (some_activeLe ξ)
  · intro u v huv h1 h2
    rw [Option.isSome_iff_exists] at h1 h2
    obtain ⟨l1, hl1⟩ := h1
    obtain ⟨l2, hl2⟩ := h2
    dsimp [beforeEdge, evalBefore] at hl1 hl2
    cases he : edgeStage u v with
    | none =>
      obtain ⟨rfl, rfl⟩ := edgeStage_eq_none_iff.mp he
      exact huv rfl
    | some ξ =>
      have he' : edgeStage v u = some ξ := by rw [edgeStage_symm, he]
      rw [he] at hl1; dsimp only at hl1
      rw [he'] at hl2; dsimp only at hl2
      split_ifs at hl1 with hlt
      split_ifs at hl2
      have hu : activeLe ξ u := (edgeStage_eq_some_iff.mp he).1.1
      have hv : activeLe ξ v := (edgeStage_eq_some_iff.mp he).1.2
      have hl1' : uptoEdge S useType2 ξ u v = some l1 := by
        rw [← beforeEdge_eq_uptoEdge_of_activeLe hlt hu hv]
        dsimp [beforeEdge, evalBefore]; rw [he]; simp [hlt, hl1]
      have hl2' : uptoEdge S useType2 ξ v u = some l2 := by
        rw [← beforeEdge_eq_uptoEdge_of_activeLe hlt hv hu]
        dsimp [beforeEdge, evalBefore]; rw [he']; simp [hlt, hl2]
      exact (ih ξ hlt).antisymm huv (by simp [hl1']) (by simp [hl2'])
  · intro x y z lx ly hxy hyz
    have hact_xy := beforeEdge_active_of_eq_some hxy
    have hact_yz := beforeEdge_active_of_eq_some hyz
    have run_at : ∀ {m : (graphKappa Fm).ord.ToType}, m < θ →
        activeLe m x → activeLe m y → activeLe m z →
        ∃ lz, beforeEdge S useType2 θ x z = some lz ∧ S.prov lz (S.mul lx ly) := by
      intro m hm hxm hym hzm
      rw [beforeEdge_eq_uptoEdge_of_activeLe hm hxm hym] at hxy
      rw [beforeEdge_eq_uptoEdge_of_activeLe hm hym hzm] at hyz
      obtain ⟨lz, hlz, hp⟩ := (ih m hm).trans_cdot1 hxy hyz
      rw [← beforeEdge_eq_uptoEdge_of_activeLe hm hxm hzm] at hlz
      exact ⟨lz, hlz, hp⟩
    cases he1 : edgeStage x y with
    | none =>
      obtain ⟨rfl, rfl⟩ := edgeStage_eq_none_iff.mp he1
      cases he2 : edgeStage none z with
      | none =>
        obtain ⟨_, rfl⟩ := edgeStage_eq_none_iff.mp he2
        simp only [beforeEdge, evalBefore, edgeStage, Option.some.injEq] at hxy hyz
        subst hxy; subst hyz
        refine ⟨S.one, ?_, S.prov_to_one_mul S.one⟩
        simp only [beforeEdge, evalBefore, edgeStage]
      | some ξ₂ =>
        have hξ₂ : ξ₂ < θ := by
          cases z with
          | none => simp only [edgeStage] at he2; cases he2
          | some ζ => simp only [edgeStage, Option.some.injEq] at he2; subst he2; exact hact_yz.2
        have hz : activeLe ξ₂ z := (edgeStage_eq_some_iff.mp he2).1.2
        exact run_at hξ₂ trivial trivial hz
    | some ξ₁ =>
      have hξ₁ : ξ₁ < θ := by
        have hlt := active_iff_edgeStage_lt.mp hact_xy
        rcases hlt with h0 | ⟨η, hη, hη'⟩
        · simp [he1] at h0
        · rw [he1] at hη'; cases hη'; exact hη
      have hx : activeLe ξ₁ x := (edgeStage_eq_some_iff.mp he1).1.1
      have hy : activeLe ξ₁ y := (edgeStage_eq_some_iff.mp he1).1.2
      cases he2 : edgeStage y z with
      | none =>
        obtain ⟨rfl, rfl⟩ := edgeStage_eq_none_iff.mp he2
        exact run_at hξ₁ hx trivial trivial
      | some ξ₂ =>
        have hξ₂ : ξ₂ < θ := by
          have hlt := active_iff_edgeStage_lt.mp hact_yz
          rcases hlt with h0 | ⟨η, hη, hη'⟩
          · simp [he2] at h0
          · rw [he2] at hη'; cases hη'; exact hη
        have hz : activeLe ξ₂ z := (edgeStage_eq_some_iff.mp he2).1.2
        have hx' : activeLe (max ξ₁ ξ₂) x := by
          cases x with | none => trivial | some a => exact le_trans hx (le_max_left _ _)
        have hy' : activeLe (max ξ₁ ξ₂) y := by
          cases y with | none => trivial | some a => exact le_trans hy (le_max_left _ _)
        have hz' : activeLe (max ξ₁ ξ₂) z := by
          cases z with | none => trivial | some a => exact le_trans hz (le_max_right _ _)
        exact run_at (max_lt hξ₁ hξ₂) hx' hy' hz'

private lemma stepEdges_antisymm_aux {Fm : Type u} {S : GraphSystem Fm} {useType2 : Bool}
    {θ : (graphKappa Fm).ord.ToType}
    (hb : ValidEdge S (beforeEdge S useType2 θ) (active θ))
    {v : GraphVertex Fm} {l1 l2 : Fm} (hv : active θ v)
    (h1 : stepEdges S useType2 θ (some θ) v = some l1)
    (h2 : stepEdges S useType2 θ v (some θ) = some l2) : False := by
  have hv_ne : v ≠ some θ := fun h => some_not_active θ (h ▸ hv)
  rcases stepEdges_eq_some_cases h1 with ⟨_, h2', _⟩ | ⟨_, _, hc1⟩ | ⟨h2', _, _⟩
  · exact hv_ne h2'
  · rcases hc1 with ⟨_, _, hs, _⟩ | ⟨x, z, _, _, lxz, rfl, hs, _, _, hxz, hlxz, _, b1, hb1, _⟩
    · rcases stepEdges_eq_some_cases h2 with ⟨h1', _, _⟩ | ⟨h1', _, _⟩ | ⟨_, _, hc2⟩
      · exact hv_ne h1'
      · exact hv_ne h1'
      · rcases hc2 with ⟨_, _, hs', _⟩ | ⟨_, _, _, _, _, _, hs', _⟩ <;>
          rw [hs] at hs' <;> cases hs'
    · rcases stepEdges_eq_some_cases h2 with ⟨h1', _, _⟩ | ⟨h1', _, _⟩ | ⟨_, _, hc2⟩
      · exact hv_ne h1'
      · exact hv_ne h1'
      · rcases hc2 with ⟨_, _, hs', _⟩ | ⟨_, _, _, _, _, _, hs', _, _, _, _, _, b2, hb2, _⟩
        · rw [hs] at hs'; cases hs'
        · rw [hs] at hs'; cases hs'
          obtain ⟨lzx, hlzx, _⟩ := hb.trans_cdot1 hb1 hb2
          exact hb.antisymm hxz (by simp [hlxz]) (by simp [hlzx])
  · exact (some_not_active θ) (h2' ▸ hv)

private lemma uptoEdge_valid {Fm : Type u} {S : GraphSystem Fm} {useType2 : Bool}
    {θ : (graphKappa Fm).ord.ToType}
    (hb : ValidEdge S (beforeEdge S useType2 θ) (active θ)) :
    ValidEdge S (uptoEdge S useType2 θ) (activeLe θ) := by
  classical
  have hAnti : ∀ {u v}, u ≠ v →
      (uptoEdge S useType2 θ u v).isSome → ¬ (uptoEdge S useType2 θ v u).isSome := by
    intro u v huv h1 h2
    rw [Option.isSome_iff_exists] at h1 h2
    obtain ⟨l1, hl1⟩ := h1
    obtain ⟨l2, hl2⟩ := h2
    have hau := uptoEdge_active_of_eq_some hl1
    by_cases hu : u = some θ
    · subst hu
      have hv : active θ v := activeLe_imp_active_of_ne hau.2 huv.symm
      rw [uptoEdge_eq_stepEdges (edgeStage_eq_some_iff.mpr
        ⟨⟨some_activeLe θ, hau.2⟩, Or.inl rfl⟩)] at hl1
      rw [uptoEdge_eq_stepEdges (edgeStage_eq_some_iff.mpr
        ⟨⟨hau.2, some_activeLe θ⟩, Or.inr rfl⟩)] at hl2
      exact stepEdges_antisymm_aux hb hv hl1 hl2
    · by_cases hv : v = some θ
      · subst hv
        have hu_act : active θ u := activeLe_imp_active_of_ne hau.1 hu
        rw [uptoEdge_eq_stepEdges (edgeStage_eq_some_iff.mpr
          ⟨⟨hau.1, some_activeLe θ⟩, Or.inr rfl⟩)] at hl1
        rw [uptoEdge_eq_stepEdges (edgeStage_eq_some_iff.mpr
          ⟨⟨some_activeLe θ, hau.1⟩, Or.inl rfl⟩)] at hl2
        exact stepEdges_antisymm_aux hb hu_act hl2 hl1
      · have hu_act : active θ u := activeLe_imp_active_of_ne hau.1 hu
        have hv_act : active θ v := activeLe_imp_active_of_ne hau.2 hv
        rw [uptoEdge_eq_beforeEdge_of_active hu_act hv_act] at hl1
        rw [uptoEdge_eq_beforeEdge_of_active hv_act hu_act] at hl2
        exact hb.antisymm huv (by simp [hl1]) (by simp [hl2])
  have hRefl : ∀ {u}, activeLe θ u → uptoEdge S useType2 θ u u = some S.one := by
    intro u hu
    by_cases hu' : u = some θ
    · subst hu'
      rw [uptoEdge_eq_stepEdges (edgeStage_eq_some_iff.mpr
        ⟨⟨some_activeLe θ, some_activeLe θ⟩, Or.inl rfl⟩), stepEdges_self]
    · have hu_act : active θ u := activeLe_imp_active_of_ne hu hu'
      rw [uptoEdge_eq_beforeEdge_of_active hu_act hu_act]
      exact hb.refl_loop hu_act
  refine ⟨uptoEdge_active_of_eq_some, hRefl, hAnti, ?_⟩
  intro x' y' z' lx ly hxy hyz
  have hx'y' := uptoEdge_active_of_eq_some hxy
  have hy'z' := uptoEdge_active_of_eq_some hyz
  by_cases h1 : x' = y'
  · subst h1
    have hloop := hRefl hx'y'.1
    rw [hxy] at hloop; cases hloop
    exact ⟨ly, hyz, S.prov_to_one_mul ly⟩
  · by_cases h2 : y' = z'
    · subst h2
      have hloop := hRefl hy'z'.1
      rw [hyz] at hloop; cases hloop
      exact ⟨lx, hxy, S.prov_to_mul_one lx⟩
    · by_cases hx' : x' = some θ
      · subst hx'
        have hy'_ne : y' ≠ some θ := fun h => h1 h.symm
        have hy'_act : active θ y' := activeLe_imp_active_of_ne hx'y'.2 hy'_ne
        have hz'_ne : z' ≠ some θ := by
          intro h; subst h
          exact hAnti hy'_ne.symm (by simp [hxy]) (by simp [hyz])
        have hz'_act : active θ z' := activeLe_imp_active_of_ne hy'z'.2 hz'_ne
        have he1 : edgeStage (some θ) y' = some θ :=
          edgeStage_eq_some_iff.mpr ⟨⟨some_activeLe θ, hx'y'.2⟩, Or.inl rfl⟩
        have he3 : edgeStage (some θ) z' = some θ :=
          edgeStage_eq_some_iff.mpr ⟨⟨some_activeLe θ, hy'z'.2⟩, Or.inl rfl⟩
        rw [uptoEdge_eq_stepEdges he1] at hxy
        rw [uptoEdge_eq_beforeEdge_of_active hy'_act hz'_act] at hyz
        rcases stepEdges_eq_some_cases hxy with ⟨_, hne, _⟩ | ⟨_, _, hc⟩ | ⟨hne, _, _⟩
        · exact False.elim (hy'_ne hne)
        · rcases hc with ⟨y, A, hs, hy, b, hby, rfl⟩ |
              ⟨x, z, B, C, lxz, rfl, hs, hx, hz, hxz, hlxz, hprov, b, hbz, rfl⟩
          · obtain ⟨d, hdy, hd⟩ := hb.trans_cdot1 hby hyz
            refine ⟨S.mul A d, ?_, ?_⟩
            · rw [uptoEdge_eq_stepEdges he3, stepEdges_type0 hs hy hz'_act, hdy]; rfl
            · exact S.prov_trans (S.prov_mul_mono (S.prov_refl A) hd)
                (S.prov_mul_assoc_from A b ly)
          · obtain ⟨d, hdz, hd⟩ := hb.trans_cdot1 hbz hyz
            refine ⟨S.mul C d, ?_, ?_⟩
            · rw [uptoEdge_eq_stepEdges he3,
                stepEdges_type2_out hs hx hz hxz hlxz hprov hz'_act, hdz]; rfl
            · exact S.prov_trans (S.prov_mul_mono (S.prov_refl C) hd)
                (S.prov_mul_assoc_from C b ly)
        · exact False.elim (hy'_ne hne)
      · have hx'_act : active θ x' := activeLe_imp_active_of_ne hx'y'.1 hx'
        by_cases hz' : z' = some θ
        · subst hz'
          have hy'_ne : y' ≠ some θ := h2
          have hy'_act : active θ y' := activeLe_imp_active_of_ne hx'y'.2 hy'_ne
          have he2 : edgeStage y' (some θ) = some θ :=
            edgeStage_eq_some_iff.mpr ⟨⟨hx'y'.2, some_activeLe θ⟩, Or.inr rfl⟩
          have he3 : edgeStage x' (some θ) = some θ :=
            edgeStage_eq_some_iff.mpr ⟨⟨hx'y'.1, some_activeLe θ⟩, Or.inr rfl⟩
          rw [uptoEdge_eq_beforeEdge_of_active hx'_act hy'_act] at hxy
          rw [uptoEdge_eq_stepEdges he2] at hyz
          rcases stepEdges_eq_some_cases hyz with ⟨hne, _, _⟩ | ⟨hne, _, _⟩ | ⟨_, _, hc⟩
          · exact False.elim (hy'_ne hne)
          · exact False.elim (hy'_ne hne)
          · rcases hc with ⟨y, A, hs, hy, b, hby, rfl⟩ |
                ⟨x, z, B, C, lxz, rfl, hs, hx, hz, hxz, hlxz, hprov, b, hbx, rfl⟩
            · obtain ⟨d, hdx, hd⟩ := hb.trans_cdot1 hxy hby
              refine ⟨S.mul d A, ?_, ?_⟩
              · rw [uptoEdge_eq_stepEdges he3, stepEdges_type1 hs hy hx'_act, hdx]; rfl
              · exact S.prov_trans (S.prov_mul_mono hd (S.prov_refl A))
                  (S.prov_mul_assoc_to lx b A)
            · obtain ⟨d, hdx, hd⟩ := hb.trans_cdot1 hxy hbx
              refine ⟨S.mul d B, ?_, ?_⟩
              · rw [uptoEdge_eq_stepEdges he3,
                  stepEdges_type2_in hs hx hz hxz hlxz hprov hx'_act, hdx]; rfl
              · exact S.prov_trans (S.prov_mul_mono hd (S.prov_refl B))
                  (S.prov_mul_assoc_to lx b B)
        · have hz'_act : active θ z' := activeLe_imp_active_of_ne hy'z'.2 hz'
          by_cases hy' : y' = some θ
          · subst hy'
            have he1 : edgeStage x' (some θ) = some θ :=
              edgeStage_eq_some_iff.mpr ⟨⟨hx'y'.1, some_activeLe θ⟩, Or.inr rfl⟩
            have he2 : edgeStage (some θ) z' = some θ :=
              edgeStage_eq_some_iff.mpr ⟨⟨some_activeLe θ, hy'z'.2⟩, Or.inl rfl⟩
            rw [uptoEdge_eq_stepEdges he1] at hxy
            rw [uptoEdge_eq_stepEdges he2] at hyz
            rcases stepEdges_eq_some_cases hxy with ⟨hne, _, _⟩ | ⟨hne, _, _⟩ | ⟨_, _, hc1⟩
            · exact False.elim (hx' hne)
            · exact False.elim (hx' hne)
            · rcases hc1 with ⟨_, _, hs1, _⟩ |
                  ⟨x, z, B, C, lxz, rfl, hs1, _, _, _, hlxz, hprov, rx, hrx, rfl⟩
              · rcases stepEdges_eq_some_cases hyz with ⟨_, hne, _⟩ | ⟨_, _, hc2⟩ | ⟨_, hne, _⟩
                · exact False.elim (hz' hne)
                · rcases hc2 with ⟨_, _, hs2, _⟩ | ⟨_, _, _, _, _, _, hs2, _⟩ <;>
                    rw [hs1] at hs2 <;> cases hs2
                · exact False.elim ((some_not_active θ) hne)
              · rcases stepEdges_eq_some_cases hyz with ⟨_, hne, _⟩ | ⟨_, _, hc2⟩ | ⟨_, hne, _⟩
                · exact False.elim (hz' hne)
                · rcases hc2 with ⟨_, _, hs2, _⟩ |
                      ⟨_, _, _, _, _, _, hs2, _, _, _, _, _, zs, hzs, rfl⟩
                  · rw [hs1] at hs2; cases hs2
                  · rw [hs1] at hs2; cases hs2
                    obtain ⟨rxz, hrxz, h1_p⟩ := hb.trans_cdot1 hrx hlxz
                    obtain ⟨lz, hlz, h2_p⟩ := hb.trans_cdot1 hrxz hzs
                    refine ⟨lz, ?_, ?_⟩
                    · rw [uptoEdge_eq_beforeEdge_of_active hx'_act hz'_act]; exact hlz
                    · have hp1 : S.prov lz (S.mul (S.mul rx (S.mul B C)) zs) :=
                        S.prov_trans h2_p (S.prov_mul_mono (S.prov_trans h1_p
                          (S.prov_mul_mono (S.prov_refl rx) hprov)) (S.prov_refl zs))
                      have hp2 : S.prov (S.mul (S.mul rx (S.mul B C)) zs)
                          (S.mul (S.mul rx B) (S.mul C zs)) :=
                        S.prov_trans
                          (S.prov_mul_mono (S.prov_mul_assoc_from rx B C) (S.prov_refl zs))
                          (S.prov_mul_assoc_to (S.mul rx B) C zs)
                      exact S.prov_trans hp1 hp2
                · exact False.elim ((some_not_active θ) hne)
          · have hy'_act : active θ y' := activeLe_imp_active_of_ne hx'y'.2 hy'
            rw [uptoEdge_eq_beforeEdge_of_active hx'_act hy'_act] at hxy
            rw [uptoEdge_eq_beforeEdge_of_active hy'_act hz'_act] at hyz
            obtain ⟨lz, hlz, hp⟩ := hb.trans_cdot1 hxy hyz
            rw [← uptoEdge_eq_beforeEdge_of_active hx'_act hz'_act] at hlz
            exact ⟨lz, hlz, hp⟩

private lemma uptoEdge_valid_all {Fm : Type u} (S : GraphSystem Fm) (useType2 : Bool)
    (θ : (graphKappa Fm).ord.ToType) :
    ValidEdge S (uptoEdge S useType2 θ) (activeLe θ) := by
  induction θ using WellFoundedLT.induction with
  | ind θ ih => exact uptoEdge_valid (beforeEdge_valid ih)

private lemma infEdge_valid {Fm : Type u} (S : GraphSystem Fm) (useType2 : Bool) :
    ValidEdge S (infEdge S useType2) (fun _ => True) := by
  refine ⟨fun _ => ⟨trivial, trivial⟩, ?_, ?_, ?_⟩
  · intro u _
    have hu := activeLe_vStage u
    rw [infEdge_eq_uptoEdge_of_activeLe hu hu]
    exact (uptoEdge_valid_all S useType2 (vStage u)).refl_loop hu
  · intro u v huv h1 h2
    rw [Option.isSome_iff_exists] at h1 h2
    obtain ⟨l1, hl1⟩ := h1
    obtain ⟨l2, hl2⟩ := h2
    let θ := max (vStage u) (vStage v)
    have hu : activeLe θ u := activeLe_of_vStage_le (le_max_left _ _)
    have hv : activeLe θ v := activeLe_of_vStage_le (le_max_right _ _)
    rw [infEdge_eq_uptoEdge_of_activeLe hu hv] at hl1
    rw [infEdge_eq_uptoEdge_of_activeLe hv hu] at hl2
    exact (uptoEdge_valid_all S useType2 θ).antisymm huv (by simp [hl1]) (by simp [hl2])
  · intro x y z lx ly hxy hyz
    let θ := max (vStage x) (max (vStage y) (vStage z))
    have hx : activeLe θ x := activeLe_of_vStage_le (le_max_left _ _)
    have hy : activeLe θ y := activeLe_of_vStage_le (le_trans (le_max_left _ _) (le_max_right _ _))
    have hz : activeLe θ z := activeLe_of_vStage_le (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [infEdge_eq_uptoEdge_of_activeLe hx hy] at hxy
    rw [infEdge_eq_uptoEdge_of_activeLe hy hz] at hyz
    obtain ⟨lz, hlz, hp⟩ := (uptoEdge_valid_all S useType2 θ).trans_cdot1 hxy hyz
    rw [← infEdge_eq_uptoEdge_of_activeLe hx hz] at hlz
    exact ⟨lz, hlz, hp⟩

/-! ### Assembling `FiniteRelGraph` and Existence Theorems -/

private noncomputable def mkFiniteRelGraph {Fm : Type u} (S : GraphSystem Fm)
    (useType2 : Bool) : FiniteRelGraph S where
  V := GraphVertex Fm
  nonempty := ⟨none⟩
  E := {p | (infEdge S useType2 p.1 p.2).isSome}
  ℓ u v := (infEdge S useType2 u v).getD S.one
  trans := ⟨fun {x y z} hxy hyz => by
    change (infEdge S useType2 x y).isSome at hxy
    change (infEdge S useType2 y z).isSome at hyz
    change (infEdge S useType2 x z).isSome
    rw [Option.isSome_iff_exists] at hxy hyz ⊢
    obtain ⟨lx, hlx⟩ := hxy
    obtain ⟨ly, hly⟩ := hyz
    obtain ⟨lz, hlz, _⟩ := (infEdge_valid S useType2).trans_cdot1 hlx hly
    exact ⟨lz, hlz⟩⟩
  refl := ⟨fun x => by
    change (infEdge S useType2 x x).isSome
    rw [(infEdge_valid S useType2).refl_loop trivial]
    rfl⟩
  loop_one x := by
    rw [(infEdge_valid S useType2).refl_loop trivial]
    rfl
  antisymm x y hne hxy hyx := (infEdge_valid S useType2).antisymm hne hxy hyx
  cdot1 x y z hxy hyz := by
    change (infEdge S useType2 x y).isSome at hxy
    change (infEdge S useType2 y z).isSome at hyz
    rw [Option.isSome_iff_exists] at hxy hyz
    obtain ⟨lx, hlx⟩ := hxy
    obtain ⟨ly, hly⟩ := hyz
    obtain ⟨lz, hlz, hp⟩ := (infEdge_valid S useType2).trans_cdot1 hlx hly
    simpa [hlx, hly, hlz] using hp
  Aprev_fin T y A := by
    let θ₁ : (graphKappa Fm).ord.ToType := (insert y T).sup' (Finset.insert_nonempty y T) vStage
    obtain ⟨θ, hθ, hs⟩ := exists_stage_gt S θ₁ (.type0 y A)
    have hy : active θ y :=
      vStage_lt_imp_active
        (lt_of_le_of_lt (Finset.le_sup' vStage (Finset.mem_insert_self y T)) hθ)
    have hxy_inf : infEdge S useType2 (some θ) y = some (S.mul A S.one) := by
      rw [infEdge_eq_uptoEdge_of_activeLe (some_activeLe θ) (active_imp_activeLe hy)]
      have he : edgeStage (some θ) y = some θ :=
        edgeStage_eq_some_iff.mpr ⟨⟨some_activeLe θ, active_imp_activeLe hy⟩, Or.inl rfl⟩
      rw [uptoEdge_eq_stepEdges he, stepEdges_type0 hs hy hy]
      rw [(beforeEdge_valid (fun ξ _ => uptoEdge_valid_all S useType2 ξ)).refl_loop hy]
      rfl
    refine ⟨some θ, by change (infEdge S useType2 (some θ) y).isSome; simp [hxy_inf],
      by simp [hxy_inf], fun z hzT => ?_⟩
    have hz : active θ z :=
      vStage_lt_imp_active
        (lt_of_le_of_lt (Finset.le_sup' vStage (Finset.mem_insert_of_mem hzT)) hθ)
    have hxz_eq : infEdge S useType2 (some θ) z =
        (infEdge S useType2 y z).map (S.mul A) := by
      rw [infEdge_eq_uptoEdge_of_activeLe (some_activeLe θ) (active_imp_activeLe hz)]
      have he : edgeStage (some θ) z = some θ :=
        edgeStage_eq_some_iff.mpr ⟨⟨some_activeLe θ, active_imp_activeLe hz⟩, Or.inl rfl⟩
      rw [uptoEdge_eq_stepEdges he, stepEdges_type0 hs hy hz, infEdge_eq_beforeEdge_of_active hy hz]
    constructor
    · change (infEdge S useType2 (some θ) z).isSome ↔ (infEdge S useType2 y z).isSome
      simp [hxz_eq]
    · intro hyz
      change (infEdge S useType2 y z).isSome at hyz
      rw [Option.isSome_iff_exists] at hyz
      obtain ⟨b, hb⟩ := hyz
      simp [hxz_eq, hb]
  Asucc_fin T y A := by
    let θ₁ : (graphKappa Fm).ord.ToType := (insert y T).sup' (Finset.insert_nonempty y T) vStage
    obtain ⟨θ, hθ, hs⟩ := exists_stage_gt S θ₁ (.type1 y A)
    have hy : active θ y :=
      vStage_lt_imp_active
        (lt_of_le_of_lt (Finset.le_sup' vStage (Finset.mem_insert_self y T)) hθ)
    have hyz_inf : infEdge S useType2 y (some θ) = some (S.mul S.one A) := by
      rw [infEdge_eq_uptoEdge_of_activeLe (active_imp_activeLe hy) (some_activeLe θ)]
      have he : edgeStage y (some θ) = some θ :=
        edgeStage_eq_some_iff.mpr ⟨⟨active_imp_activeLe hy, some_activeLe θ⟩, Or.inr rfl⟩
      rw [uptoEdge_eq_stepEdges he, stepEdges_type1 hs hy hy]
      rw [(beforeEdge_valid (fun ξ _ => uptoEdge_valid_all S useType2 ξ)).refl_loop hy]
      rfl
    refine ⟨some θ, by change (infEdge S useType2 y (some θ)).isSome; simp [hyz_inf],
      by simp [hyz_inf], fun x hxT => ?_⟩
    have hx : active θ x :=
      vStage_lt_imp_active
        (lt_of_le_of_lt (Finset.le_sup' vStage (Finset.mem_insert_of_mem hxT)) hθ)
    have hxz_eq : infEdge S useType2 x (some θ) =
        (infEdge S useType2 x y).map (fun lbl => S.mul lbl A) := by
      rw [infEdge_eq_uptoEdge_of_activeLe (active_imp_activeLe hx) (some_activeLe θ)]
      have he : edgeStage x (some θ) = some θ :=
        edgeStage_eq_some_iff.mpr ⟨⟨active_imp_activeLe hx, some_activeLe θ⟩, Or.inr rfl⟩
      rw [uptoEdge_eq_stepEdges he, stepEdges_type1 hs hy hx, infEdge_eq_beforeEdge_of_active hx hy]
    constructor
    · change (infEdge S useType2 x (some θ)).isSome ↔ (infEdge S useType2 x y).isSome
      simp [hxz_eq]
    · intro hxy
      change (infEdge S useType2 x y).isSome at hxy
      rw [Option.isSome_iff_exists] at hxy
      obtain ⟨b, hb⟩ := hxy
      simp [hxz_eq, hb]

/-- Existence of a repaired `FiniteRelGraph` without `HasCdot2` (for Section 7 `Lm:graphH`). -/
theorem exists_finiteRelGraph_noCdot2 {Fm : Type u} (S : GraphSystem Fm) :
    ∃ _G : FiniteRelGraph S, True :=
  ⟨mkFiniteRelGraph S false, trivial⟩

/-- Non-emptiness of `FiniteRelGraph S` for any `GraphSystem S`. -/
theorem nonempty_finiteRelGraph {Fm : Type u} (S : GraphSystem Fm) :
    Nonempty (FiniteRelGraph S) :=
  ⟨mkFiniteRelGraph S false⟩

/-- Existence of a repaired `FiniteRelGraph` satisfying `HasCdot2` whenever `S.one` splits across
products (for Sections 3 and 5 `Lm:graph`). -/
theorem exists_finiteRelGraph_withCdot2 {Fm : Type u} (S : GraphSystem Fm)
    (hSplit : ∀ B C : Fm, S.prov S.one (S.mul B C) → S.prov S.one B ∧ S.prov S.one C) :
    ∃ G : FiniteRelGraph S, G.HasCdot2 := by
  refine ⟨mkFiniteRelGraph S true, fun x z B C hxz hprov => ?_⟩
  by_cases heq : x = z
  · subst heq
    have hloop : (mkFiniteRelGraph S true).ℓ x x = S.one :=
      (mkFiniteRelGraph S true).loop_one x
    rw [hloop] at hprov
    obtain ⟨hB, hC⟩ := hSplit B C hprov
    exact ⟨x, @SetRel.refl _ _ (mkFiniteRelGraph S true).refl x,
      @SetRel.refl _ _ (mkFiniteRelGraph S true).refl x, by rwa [hloop], by rwa [hloop]⟩
  · let θ₁ : (graphKappa Fm).ord.ToType := max (vStage x) (vStage z)
    obtain ⟨θ, hθ, hs⟩ := exists_stage_gt S θ₁ (.type2 x z B C)
    have hx : active θ x := vStage_lt_imp_active (lt_of_le_of_lt (le_max_left _ _) hθ)
    have hz : active θ z := vStage_lt_imp_active (lt_of_le_of_lt (le_max_right _ _) hθ)
    have hxz' : (infEdge S true x z).isSome := hxz
    rw [Option.isSome_iff_exists] at hxz'
    obtain ⟨lxz, hlxz⟩ := hxz'
    have hprov' : S.prov lxz (S.mul B C) := by
      simpa [mkFiniteRelGraph, hlxz] using hprov
    have hbe : beforeEdge S true θ x z = some lxz := by
      rwa [← infEdge_eq_beforeEdge_of_active hx hz]
    have hxy_inf : infEdge S true x (some θ) = some (S.mul S.one B) := by
      rw [infEdge_eq_uptoEdge_of_activeLe (active_imp_activeLe hx) (some_activeLe θ)]
      have he : edgeStage x (some θ) = some θ :=
        edgeStage_eq_some_iff.mpr ⟨⟨active_imp_activeLe hx, some_activeLe θ⟩, Or.inr rfl⟩
      rw [uptoEdge_eq_stepEdges he, stepEdges_type2_in hs hx hz heq hbe hprov' hx]
      rw [(beforeEdge_valid (fun ξ _ => uptoEdge_valid_all S true ξ)).refl_loop hx]
      rfl
    have hyz_inf : infEdge S true (some θ) z = some (S.mul C S.one) := by
      rw [infEdge_eq_uptoEdge_of_activeLe (some_activeLe θ) (active_imp_activeLe hz)]
      have he : edgeStage (some θ) z = some θ :=
        edgeStage_eq_some_iff.mpr ⟨⟨some_activeLe θ, active_imp_activeLe hz⟩, Or.inl rfl⟩
      rw [uptoEdge_eq_stepEdges he, stepEdges_type2_out hs hx hz heq hbe hprov' hz]
      rw [(beforeEdge_valid (fun ξ _ => uptoEdge_valid_all S true ξ)).refl_loop hz]
      rfl
    refine ⟨some θ, ?_, ?_, ?_, ?_⟩
    · change (infEdge S true x (some θ)).isSome; simp [hxy_inf]
    · change (infEdge S true (some θ) z).isSome; simp [hyz_inf]
    · simpa [GraphSystem.prov_iff, mkFiniteRelGraph, hxy_inf] using S.prov_one_mul_to B
    · simpa [GraphSystem.prov_iff, mkFiniteRelGraph, hyz_inf] using S.prov_mul_one_to C

/-- Non-vacuity of `FiniteRelGraph` on `formulaGraphSystem α H` for arbitrary `α` and `H`. -/
theorem exists_formulaFiniteRelGraph (α : Type u) (H : Set (Sequent (Formula α))) :
    Nonempty (FiniteRelGraph (formulaGraphSystem α H)) :=
  nonempty_finiteRelGraph (formulaGraphSystem α H)

end Papers.arxiv_2210_00654
