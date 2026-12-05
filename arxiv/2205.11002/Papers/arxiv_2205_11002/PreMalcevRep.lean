module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Harrathi, S. Mabrouk, O. Ncib, S.
   Silvestrov, "Dendrification of Hom-Malcev algebras", arXiv:2205.11002,
   https://arxiv.org/abs/2205.11002. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Papers.arxiv_2205_11002.HomMalcev

/-!
# Representations, Duals, and $\mathcal{O}$-Operators of Hom-Pre-Malcev Algebras

Representations, semidirect products, $\alpha^s$-regular representations, sub-adjacent Hom-Malcev
representations, dual and coadjoint representations, reflexive/finite-dimensional biduals, and
$\mathcal{O}$-operators (with Yau twisting) for Hom-pre-Malcev algebras over a commutative ring
`R`, formalizing Section 3 of Harrathi, Mabrouk, Ncib, and Silvestrov, *Dendrification of
Hom-Malcev algebras* (`arXiv:2205.11002v1`), under standard Lean axioms.

## Main declarations

- `HomPreMalcevRep`, `HomPreMalcevRep.toLeftHomMalcevRep`, `HomPreMalcevRep.ρ`,
  `HomPreMalcevRep.compHom`, `HomPreMalcevRep.congr`: representations `(V, ℓ, r, β)` of a
  Hom-pre-Malcev algebra `(A, ·, α)` (with repaired `-` sign on `- ℓ(α([y, z])) r(α(x)) β`).
- `semidirectMul`, `semidirectTwist`, `isHomPreMalcevRep_iff_semidirect`,
  `HomPreMalcevRep.ofSemidirect`, `HomPreMalcevRep.semidirectHomPreMalcevAlgebra`,
  `HomPreMalcevRep.isMultiplicative_semidirect`: `iff` characterization via `(A × V, ·_⋉, α × β)`.
- `HomPreMalcevAlgebra.regularRep`, `HomPreMalcevAlgebra.regularPowNat`,
  `RegularHomPreMalcevAlgebra.regularPowInt`: regular and $\alpha^s$-regular representations.
- `HomPreMalcevRep.toSubAdjacentHomMalcevRep`: sub-adjacent representation `(V, ℓ - r, β)`.
- `dualStarMap`, `HomPreMalcevRep.dual`, `RegularHomPreMalcevAlgebra.coadjointRep`: dual
  representation `(V^*, ℓ^⋆ - r^⋆, -r^⋆, (β⁻¹)^*)` and coadjoint representation.
- `HomPreMalcevRep.bidual`, `HomPreMalcevRep.bidual_congr_evalEquiv_symm`,
  `HomPreMalcevRep.bidual_congr_of_free_finite`,
  `HomPreMalcevRep.bidual_congr_of_finiteDimensional`: bidual recovering `(V, ℓ, r, β)`.
- `IsHomPreMalcevOOperator`, `HomPreMalcevOOperator`,
  `HomPreMalcevOOperator.toSubAdjacentOOperator`, `HomPreMalcevAlgebra.yauTwist`,
  `HomPreMalcevRep.yauTwist`, `HomPreMalcevOOperator.yauTwist`: $\mathcal{O}$-operators and Yau
  twisting along endomorphisms of untwisted $\mathcal{O}$-operators.
- `twoDimRightUnitalPreMalcev_not_satisfiesPrintedRep2`,
  `nonMultRegularPreMalcev_fails_regular_comm_twist`,
  `nonMultRegularPreMalcev_fails_coadjoint_comm_twist`,
  `twoDimRightUnitalPreMalcev_bidual_left_ne_ρ`,
  `twoDimRightUnitalPreMalcev_twist_not_homPreMalcev`: characteristic-zero counterexamples over `ℚ`.

## Source correspondence

- `main.tex` (`arXiv:2205.11002v1`, Section 3, lines 434–612):
  - Definition 3.1 (`\label{representation HPM}`, `\label{rep1}`–`\label{rep4}`) —
    `HomPreMalcevRep`, `HomPreMalcevRep.SatisfiesPrintedRep2`
  - Proposition 3.1 — `isHomPreMalcevRep_iff_semidirect`,
    `HomPreMalcevRep.semidirectHomPreMalcevAlgebra`, `HomPreMalcevRep.ofSemidirect`
  - Example 3.1, Proposition 3.2 —
    `HomPreMalcevAlgebra.regularRep`, `regularPowNat`, `RegularHomPreMalcevAlgebra.regularPowInt`
  - Proposition 3.3 — `toSubAdjacentHomMalcevRep`
  - Eqs. (3.5)–(3.6), Theorem 3.1,
    Corollary 3.1 — `dualStarMap`, `HomPreMalcevRep.dual`, `coadjointRep`
  - Proposition 3.4 — `bidual`, `bidual_congr_evalEquiv_symm`, `bidual_congr_of_free_finite`,
    `bidual_congr_of_finiteDimensional`
  - Definition 3.2, Example 3.2 — `IsHomPreMalcevOOperator`,
    `HomPreMalcevOOperator`, `yauTwist`

## Formalization Notes

1. **Sign in Definition 3.1, Eq. `(3.2)`**: Line 447 prints `+ ℓ(α([y, z]))
   r(α(x)) β`; Proposition 3.1 requires `-` (`twoDimRightUnitalPreMalcev_not_satisfiesPrintedRep2`).
2. **Multiplicativity in Example 3.1 and Corollary 3.1**: Both omit `α(x · y) = α(x) · α(y)`
   (`nonMultRegularPreMalcev_fails_regular_comm_twist`, `..._fails_coadjoint_comm_twist`).
3. **Bidual left action in Proposition 3.4**: Line 580 omits subtracting `(-r^⋆)^⋆ = -r`; the
   bidual left action is `ℓ`, not `ρ` (`twoDimRightUnitalPreMalcev_bidual_left_ne_ρ`).
4. **Algebra endomorphism condition in Example 3.2**: Twisting `x ·_{ϕ_A} y := ϕ_A(x · y)` requires
   `ϕ_A(x · y) = ϕ_A(x) · ϕ_A(y)` (`twoDimRightUnitalPreMalcev_twist_not_homPreMalcev`).
-/

@[expose] public section

namespace Papers.arxiv_2205_11002

universe u v w

/-! ### 1. Representations of Hom-Pre-Malcev Algebras -/

/-- A *representation* `(V, ℓ, r, β)` of a Hom-pre-Malcev algebra `P = (A, ·, α)` on an
`R`-module `V`, with `ρ = ℓ - r`, `[x, y] = x · y - y · x`, and the repaired `-` sign on `-
ℓ(α([y, z])) r(α(x)) β` in `rep2`. -/
@[ext]
structure HomPreMalcevRep {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]
    (P : HomPreMalcevAlgebra R A) (V : Type w) [AddCommGroup V] [Module R V] where
  /-- Left action map `ℓ : A →ₗ[R] Module.End R V`. -/
  ℓ : A →ₗ[R] Module.End R V
  /-- Right action map `r : A →ₗ[R] Module.End R V`. -/
  r : A →ₗ[R] Module.End R V
  /-- Structure endomorphism `β : Module.End R V` on the representation module. -/
  β : Module.End R V
  /-- Left twist-equivariance `ℓ(α(x)) ∘ β = β ∘ ℓ(x)` for all `x : A`. -/
  comm_twist_left : ∀ x : A, (ℓ (P.twist x)).comp β = β.comp (ℓ x)
  /-- Sub-adjacent Hom-Malcev representation identity for `(V, ℓ, β)`. -/
  map_bracket_left : ∀ x y z : A,
    (ℓ (P.subAdjacent.bracket (P.subAdjacent.bracket x y) (P.twist z))).comp (β ^ 2) =
      (ℓ (P.twist (P.twist x))).comp ((ℓ (P.twist y)).comp (ℓ z)) -
        (ℓ (P.twist (P.twist z))).comp ((ℓ (P.twist x)).comp (ℓ y)) +
        (ℓ (P.twist (P.twist y))).comp ((ℓ (P.subAdjacent.bracket z x)).comp β) -
        (ℓ (P.twist (P.subAdjacent.bracket y z))).comp ((ℓ (P.twist x)).comp β)
  /-- Right twist-equivariance `β ∘ r(x) = r(α(x)) ∘ β` for all `x : A`. -/
  comm_twist_right : ∀ x : A, β.comp (r x) = (r (P.twist x)).comp β
  /-- First coupled right-action representation identity (repaired `-` sign on fourth term). -/
  rep2 : ∀ x y z : A,
    (r (P.twist (P.twist x))).comp (((ℓ - r) (P.twist y)).comp ((ℓ - r) z)) -
      (r (P.mul (P.twist z) (P.mul y x))).comp (β ^ 2) +
      (ℓ (P.twist (P.twist y))).comp ((r (P.mul z x)).comp β) -
      (ℓ (P.twist (P.commutator y z))).comp ((r (P.twist x)).comp β) -
      (ℓ (P.twist (P.twist z))).comp ((r (P.twist x)).comp ((ℓ - r) y)) = 0
  /-- Second coupled right-action representation identity. -/
  rep3 : ∀ x y z : A,
    (ℓ (P.twist (P.twist y))).comp ((ℓ (P.twist z)).comp (r x)) -
      (r (P.twist (P.twist x))).comp (((ℓ - r) (P.twist y)).comp ((ℓ - r) z)) -
      (ℓ (P.twist (P.twist z))).comp ((r (P.mul y x)).comp β) -
      (r (P.twist (P.mul z x))).comp (((ℓ - r) (P.twist y)).comp β) +
      (r (P.mul (P.commutator z y) (P.twist x))).comp (β ^ 2) = 0
  /-- Third coupled right-action representation identity. -/
  rep4 : ∀ x y z : A,
    (r (P.mul (P.twist y) (P.mul z x))).comp (β ^ 2) +
      (r (P.twist (P.twist x))).comp (((ℓ - r) (P.commutator y z)).comp β) -
      (ℓ (P.twist (P.twist y))).comp ((ℓ (P.twist z)).comp (r x)) +
      (r (P.twist (P.mul y x))).comp (((ℓ - r) (P.twist z)).comp β) +
      (ℓ (P.twist (P.twist z))).comp ((r (P.twist x)).comp ((ℓ - r) y)) = 0

namespace HomPreMalcevRep

section Basic

variable {R : Type u} {A : Type v} {V : Type w} [CommRing R]
variable [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
variable {P : HomPreMalcevAlgebra R A}

/-- Underlying representation `(V, ℓ, β)` of the sub-adjacent Hom-Malcev algebra `P.subAdjacent`. -/
def toLeftHomMalcevRep (rep : HomPreMalcevRep P V) : HomMalcevRep P.subAdjacent V where
  ρ := rep.ℓ
  β := rep.β
  comm_twist := by exact rep.comm_twist_left
  map_bracket_bracket := by exact rep.map_bracket_left

/-- Action projection `toLeftHomMalcevRep.ρ = rep.ℓ`. -/
@[simp, grind =]
theorem toLeftHomMalcevRep_ρ (rep : HomPreMalcevRep P V) : rep.toLeftHomMalcevRep.ρ = rep.ℓ := rfl

/-- Twist projection `toLeftHomMalcevRep.β = rep.β`. -/
@[simp, grind =]
theorem toLeftHomMalcevRep_β (rep : HomPreMalcevRep P V) : rep.toLeftHomMalcevRep.β = rep.β := rfl

/-- Difference action `ρ = ℓ - r : A →ₗ[R] Module.End R V` associated to `rep`. -/
def ρ (rep : HomPreMalcevRep P V) : A →ₗ[R] Module.End R V := rep.ℓ - rep.r

/-- Definitional unfolding of `HomPreMalcevRep.ρ`. -/
theorem ρ_def (rep : HomPreMalcevRep P V) : rep.ρ = rep.ℓ - rep.r := rfl

/-- Pointwise evaluation `rep.ρ x v = rep.ℓ x v - rep.r x v`. -/
@[simp, grind =] theorem ρ_apply (rep : HomPreMalcevRep P V) (x : A) (v : V) :
    rep.ρ x v = rep.ℓ x v - rep.r x v := rfl

/-- Pointwise left twist-equivariance `ℓ(α(x))(β(v)) = β(ℓ(x)(v))`. -/
@[simp, grind =] theorem comm_twist_left_apply (rep : HomPreMalcevRep P V) (x : A) (v : V) :
    rep.ℓ (P.twist x) (rep.β v) = rep.β (rep.ℓ x v) := LinearMap.congr_fun (rep.comm_twist_left x) v

/-- Pointwise right twist-equivariance `r(α(x))(β(v)) = β(r(x)(v))`. -/
@[simp, grind =] theorem comm_twist_right_apply (rep : HomPreMalcevRep P V) (x : A) (v : V) :
    rep.r (P.twist x) (rep.β v) = rep.β (rep.r x v) :=
  (LinearMap.congr_fun (rep.comm_twist_right x) v).symm

/-- Pointwise difference-action twist-equivariance `ρ(α(x))(β(v)) = β(ρ(x)(v))`. -/
@[grind =] theorem comm_twist_ρ_apply (rep : HomPreMalcevRep P V) (x : A) (v : V) :
    rep.ρ (P.twist x) (rep.β v) = rep.β (rep.ρ x v) := by
  simp only [ρ_apply, comm_twist_left_apply, comm_twist_right_apply, map_sub]

/-- Operator-level twist-equivariance `ρ(α(x)) ∘ β = β ∘ ρ(x)`. -/
theorem comm_twist_ρ (rep : HomPreMalcevRep P V) (x : A) :
    (rep.ρ (P.twist x)).comp rep.β = rep.β.comp (rep.ρ x) :=
  LinearMap.ext (rep.comm_twist_ρ_apply x)

/-- Pointwise sub-adjacent representation identity for `rep.ℓ` on `v : V`. -/
theorem map_bracket_left_apply (rep : HomPreMalcevRep P V) (x y z : A) (v : V) :
    rep.ℓ (P.commutator (P.commutator x y) (P.twist z)) (rep.β (rep.β v)) =
      rep.ℓ (P.twist (P.twist x)) (rep.ℓ (P.twist y) (rep.ℓ z v)) -
        rep.ℓ (P.twist (P.twist z)) (rep.ℓ (P.twist x) (rep.ℓ y v)) +
        rep.ℓ (P.twist (P.twist y)) (rep.ℓ (P.commutator z x) (rep.β v)) -
        rep.ℓ (P.twist (P.commutator y z)) (rep.ℓ (P.twist x) (rep.β v)) :=
  rep.toLeftHomMalcevRep.map_bracket_bracket_apply x y z v

/-- Pointwise first coupled right-action identity `rep2` on `v : V`. -/
theorem rep2_apply (rep : HomPreMalcevRep P V) (x y z : A) (v : V) :
    rep.r (P.twist (P.twist x)) (rep.ρ (P.twist y) (rep.ρ z v)) -
      rep.r (P.mul (P.twist z) (P.mul y x)) (rep.β (rep.β v)) +
      rep.ℓ (P.twist (P.twist y)) (rep.r (P.mul z x) (rep.β v)) -
      rep.ℓ (P.twist (P.commutator y z)) (rep.r (P.twist x) (rep.β v)) -
      rep.ℓ (P.twist (P.twist z)) (rep.r (P.twist x) (rep.ρ y v)) = 0 := by
  simpa only [sq, mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.zero_apply, ← ρ_def] using
    LinearMap.congr_fun (rep.rep2 x y z) v

/-- Pointwise second coupled right-action identity `rep3` on `v : V`. -/
theorem rep3_apply (rep : HomPreMalcevRep P V) (x y z : A) (v : V) :
    rep.ℓ (P.twist (P.twist y)) (rep.ℓ (P.twist z) (rep.r x v)) -
      rep.r (P.twist (P.twist x)) (rep.ρ (P.twist y) (rep.ρ z v)) -
      rep.ℓ (P.twist (P.twist z)) (rep.r (P.mul y x) (rep.β v)) -
      rep.r (P.twist (P.mul z x)) (rep.ρ (P.twist y) (rep.β v)) +
      rep.r (P.mul (P.commutator z y) (P.twist x)) (rep.β (rep.β v)) = 0 := by
  simpa only [sq, mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.zero_apply, ← ρ_def] using
    LinearMap.congr_fun (rep.rep3 x y z) v

/-- Pointwise third coupled right-action identity `rep4` on `v : V`. -/
theorem rep4_apply (rep : HomPreMalcevRep P V) (x y z : A) (v : V) :
    rep.r (P.mul (P.twist y) (P.mul z x)) (rep.β (rep.β v)) +
      rep.r (P.twist (P.twist x)) (rep.ρ (P.commutator y z) (rep.β v)) -
      rep.ℓ (P.twist (P.twist y)) (rep.ℓ (P.twist z) (rep.r x v)) +
      rep.r (P.twist (P.mul y x)) (rep.ρ (P.twist z) (rep.β v)) +
      rep.ℓ (P.twist (P.twist z)) (rep.r (P.twist x) (rep.ρ y v)) = 0 := by
  simpa only [sq, mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.zero_apply, ← ρ_def] using
    LinearMap.congr_fun (rep.rep4 x y z) v

/-- Raw printed version of the first right-action representation identity carrying `+` instead
of `-` before `ℓ(α([y, z])) r(α(x)) β`. -/
def SatisfiesPrintedRep2 (rep : HomPreMalcevRep P V) : Prop :=
  ∀ x y z : A,
    (rep.r (P.twist (P.twist x))).comp ((rep.ρ (P.twist y)).comp (rep.ρ z)) -
      (rep.r (P.mul (P.twist z) (P.mul y x))).comp (rep.β ^ 2) +
      (rep.ℓ (P.twist (P.twist y))).comp ((rep.r (P.mul z x)).comp rep.β) +
      (rep.ℓ (P.twist (P.commutator y z))).comp ((rep.r (P.twist x)).comp rep.β) -
      (rep.ℓ (P.twist (P.twist z))).comp ((rep.r (P.twist x)).comp (rep.ρ y)) = 0

/-- Definitional unfolding of `SatisfiesPrintedRep2`. -/
theorem satisfiesPrintedRep2_def (rep : HomPreMalcevRep P V) :
    rep.SatisfiesPrintedRep2 ↔ ∀ x y z : A,
      (rep.r (P.twist (P.twist x))).comp ((rep.ρ (P.twist y)).comp (rep.ρ z)) -
        (rep.r (P.mul (P.twist z) (P.mul y x))).comp (rep.β ^ 2) +
        (rep.ℓ (P.twist (P.twist y))).comp ((rep.r (P.mul z x)).comp rep.β) +
        (rep.ℓ (P.twist (P.commutator y z))).comp ((rep.r (P.twist x)).comp rep.β) -
        (rep.ℓ (P.twist (P.twist z))).comp ((rep.r (P.twist x)).comp (rep.ρ y)) = 0 := Iff.rfl

/-- Pullback of `rep : HomPreMalcevRep P V` along `f : HomPreMalcevHom P₁ P`. -/
def compHom {B : Type*} [AddCommGroup B] [Module R B] {P₁ : HomPreMalcevAlgebra R B}
    (rep : HomPreMalcevRep P V) (f : HomPreMalcevHom P₁ P) : HomPreMalcevRep P₁ V :=
  have hc : ∀ u w : B, f.toLinearMap (P₁.commutator u w) =
      P.commutator (f.toLinearMap u) (f.toLinearMap w) := f.toSubAdjacentHom.map_bracket'
  have hbr : ∀ u w : B, f.toLinearMap (P₁.subAdjacent.bracket u w) =
      P.subAdjacent.bracket (f.toLinearMap u) (f.toLinearMap w) := f.toSubAdjacentHom.map_bracket'
  { ℓ := rep.ℓ.comp f.toLinearMap, r := rep.r.comp f.toLinearMap, β := rep.β
    comm_twist_left x := by
      change (rep.ℓ (f.toLinearMap (P₁.twist x))).comp rep.β = rep.β.comp (rep.ℓ (f.toLinearMap x))
      rw [f.map_twist']; exact rep.comm_twist_left (f.toLinearMap x)
    map_bracket_left x y z := by
      ext v; simpa only [sq, mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.add_apply, toLeftHomMalcevRep_ρ, toLeftHomMalcevRep_β, P.subAdjacent_twist, hbr,
        f.map_twist'] using rep.toLeftHomMalcevRep.map_bracket_bracket_apply (f.toLinearMap x)
          (f.toLinearMap y) (f.toLinearMap z) v
    comm_twist_right x := by
      change rep.β.comp (rep.r (f.toLinearMap x)) = (rep.r (f.toLinearMap (P₁.twist x))).comp rep.β
      rw [f.map_twist']; exact rep.comm_twist_right (f.toLinearMap x)
    rep2 x y z := by
      ext v; have h := rep.rep2_apply (f.toLinearMap x) (f.toLinearMap y) (f.toLinearMap z) v
      simp only [ρ_apply] at h; simpa only [sq, mul_apply_eq_comp, LinearMap.comp_apply,
        LinearMap.sub_apply, LinearMap.add_apply, LinearMap.zero_apply, f.map_twist', f.map_mul',
        hc] using h
    rep3 x y z := by
      ext v; have h := rep.rep3_apply (f.toLinearMap x) (f.toLinearMap y) (f.toLinearMap z) v
      simp only [ρ_apply] at h; simpa only [sq, mul_apply_eq_comp, LinearMap.comp_apply,
        LinearMap.sub_apply, LinearMap.add_apply, LinearMap.zero_apply, f.map_twist', f.map_mul',
        hc] using h
    rep4 x y z := by
      ext v; have h := rep.rep4_apply (f.toLinearMap x) (f.toLinearMap y) (f.toLinearMap z) v
      simp only [ρ_apply] at h; simpa only [sq, mul_apply_eq_comp, LinearMap.comp_apply,
        LinearMap.sub_apply, LinearMap.add_apply, LinearMap.zero_apply, f.map_twist', f.map_mul',
        hc] using h }

/-- Transport of `rep : HomPreMalcevRep P V` across an `R`-linear equivalence `e : V ≃ₗ[R] W`. -/
def congr {W : Type*} [AddCommGroup W] [Module R W] (rep : HomPreMalcevRep P V)
    (e : V ≃ₗ[R] W) : HomPreMalcevRep P W where
  ℓ := (LinearEquiv.conj e).toLinearMap.comp rep.ℓ; r := (LinearEquiv.conj e).toLinearMap.comp rep.r
  β := LinearEquiv.conj e rep.β
  comm_twist_left x := by ext w; simp [LinearEquiv.conj_apply]
  map_bracket_left x y z := by
    ext w; simpa only [sq, mul_apply_eq_comp, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, LinearMap.add_apply, LinearEquiv.coe_coe, e.symm_apply_apply,
      toLeftHomMalcevRep_ρ, toLeftHomMalcevRep_β, P.subAdjacent_twist, map_sub, map_add] using
      congrArg e (rep.toLeftHomMalcevRep.map_bracket_bracket_apply x y z (e.symm w))
  comm_twist_right x := by ext w; simp [LinearEquiv.conj_apply]
  rep2 x y z := by
    ext w; have h := congrArg e (rep.rep2_apply x y z (e.symm w)); rw [map_zero] at h
    simpa only [sq, mul_apply_eq_comp, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.zero_apply, LinearEquiv.coe_coe,
      e.symm_apply_apply, ← map_sub, ← map_add, ρ_apply] using h
  rep3 x y z := by
    ext w; have h := congrArg e (rep.rep3_apply x y z (e.symm w)); rw [map_zero] at h
    simpa only [sq, mul_apply_eq_comp, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.zero_apply, LinearEquiv.coe_coe,
      e.symm_apply_apply, ← map_sub, ← map_add, ρ_apply] using h
  rep4 x y z := by
    ext w; have h := congrArg e (rep.rep4_apply x y z (e.symm w)); rw [map_zero] at h
    simpa only [sq, mul_apply_eq_comp, LinearEquiv.conj_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.zero_apply, LinearEquiv.coe_coe,
      e.symm_apply_apply, ← map_sub, ← map_add, ρ_apply] using h

/-- Pointwise left action of `rep.congr e`. -/
@[simp, grind =]
theorem congr_ℓ_apply {W : Type*} [AddCommGroup W] [Module R W] (rep : HomPreMalcevRep P V)
    (e : V ≃ₗ[R] W) (x : A) (w : W) : (rep.congr e).ℓ x w = e (rep.ℓ x (e.symm w)) := rfl

/-- Pointwise right action of `rep.congr e`. -/
@[simp, grind =]
theorem congr_r_apply {W : Type*} [AddCommGroup W] [Module R W] (rep : HomPreMalcevRep P V)
    (e : V ≃ₗ[R] W) (x : A) (w : W) : (rep.congr e).r x w = e (rep.r x (e.symm w)) := rfl

/-- Pointwise twist of `rep.congr e`. -/
@[simp, grind =]
theorem congr_β_apply {W : Type*} [AddCommGroup W] [Module R W] (rep : HomPreMalcevRep P V)
    (e : V ≃ₗ[R] W) (w : W) : (rep.congr e).β w = e (rep.β (e.symm w)) := rfl

end Basic

end HomPreMalcevRep

/-! ### 2. Semidirect Product Hom-Pre-Malcev Algebra and `iff` Characterization -/

section SemidirectProduct

variable {R : Type u} {A : Type v} {V : Type w} [CommRing R]
variable [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- Semidirect bilinear multiplication `(x, a) ·_⋉ (y, b) = (x · y, ℓ(x) b + r(y) a)` on `A × V`. -/
def semidirectMul (P : HomPreMalcevAlgebra R A) (ℓ r : A →ₗ[R] Module.End R V) :
    (A × V) →ₗ[R] (A × V) →ₗ[R] (A × V) where
  toFun p :=
    { toFun q := (P.mul p.1 q.1, ℓ p.1 q.2 + r q.1 p.2)
      map_add' q₁ q₂ := by ext <;> simp [map_add]; abel
      map_smul' c q := by ext <;> simp [map_smul, smul_add] }
  map_add' p₁ p₂ := by ext q <;> simp [map_add]
  map_smul' c p := by ext q <;> simp [map_smul]

/-- Pointwise evaluation of `semidirectMul`. -/
@[simp, grind =]
theorem semidirectMul_apply (P : HomPreMalcevAlgebra R A) (ℓ r : A →ₗ[R] Module.End R V)
    (p q : A × V) : semidirectMul P ℓ r p q = (P.mul p.1 q.1, ℓ p.1 q.2 + r q.1 p.2) := rfl

/-- Direct-sum twisting endomorphism `(α × β)(x, a) = (α(x), β(a))` on `A × V`. -/
def semidirectTwist (P : HomPreMalcevAlgebra R A) (β : Module.End R V) : (A × V) →ₗ[R] (A × V) :=
  P.twist.prodMap β

/-- Pointwise evaluation of `semidirectTwist`. -/
@[simp, grind =]
theorem semidirectTwist_apply (P : HomPreMalcevAlgebra R A) (β : Module.End R V) (p : A × V) :
    semidirectTwist P β p = (P.twist p.1, β p.2) := rfl

private def sdHpmExpr (P : HomPreMalcevAlgebra R A) (ℓ r : A →ₗ[R] Module.End R V)
    (β : Module.End R V) (p q r_el s : A × V) : A × V :=
  let m := semidirectMul P ℓ r; let t := semidirectTwist P β
  m (t (m q r_el - m r_el q)) (t (m p s)) +
    m (m (m p q - m q p) (t r_el) - m (t r_el) (m p q - m q p)) (t (t s)) +
    m (t (t q)) (m (m p r_el - m r_el p) (t s)) -
    m (t (t p)) (m (t q) (m r_el s)) + m (t (t r_el)) (m (t p) (m q s))

private def leftDef (P : HomPreMalcevAlgebra R A) (ℓ : A →ₗ[R] Module.End R V)
    (β : Module.End R V) (x y z : A) (v : V) : V :=
  ℓ (P.commutator (P.commutator x y) (P.twist z)) (β (β v)) -
    (ℓ (P.twist (P.twist x)) (ℓ (P.twist y) (ℓ z v)) -
      ℓ (P.twist (P.twist z)) (ℓ (P.twist x) (ℓ y v)) +
      ℓ (P.twist (P.twist y)) (ℓ (P.commutator z x) (β v)) -
      ℓ (P.twist (P.commutator y z)) (ℓ (P.twist x) (β v)))

private def rep2Def (P : HomPreMalcevAlgebra R A) (ℓ r : A →ₗ[R] Module.End R V)
    (β : Module.End R V) (x y z : A) (v : V) : V :=
  r (P.twist (P.twist x)) ((ℓ - r) (P.twist y) ((ℓ - r) z v)) -
    r (P.mul (P.twist z) (P.mul y x)) (β (β v)) + ℓ (P.twist (P.twist y)) (r (P.mul z x) (β v)) -
    ℓ (P.twist (P.commutator y z)) (r (P.twist x) (β v)) -
    ℓ (P.twist (P.twist z)) (r (P.twist x) ((ℓ - r) y v))

private def rep3Def (P : HomPreMalcevAlgebra R A) (ℓ r : A →ₗ[R] Module.End R V)
    (β : Module.End R V) (x y z : A) (v : V) : V :=
  ℓ (P.twist (P.twist y)) (ℓ (P.twist z) (r x v)) -
    r (P.twist (P.twist x)) ((ℓ - r) (P.twist y) ((ℓ - r) z v)) -
    ℓ (P.twist (P.twist z)) (r (P.mul y x) (β v)) -
    r (P.twist (P.mul z x)) ((ℓ - r) (P.twist y) (β v)) +
    r (P.mul (P.commutator z y) (P.twist x)) (β (β v))

private def rep4Def (P : HomPreMalcevAlgebra R A) (ℓ r : A →ₗ[R] Module.End R V)
    (β : Module.End R V) (x y z : A) (v : V) : V :=
  r (P.mul (P.twist y) (P.mul z x)) (β (β v)) +
    r (P.twist (P.twist x)) ((ℓ - r) (P.commutator y z) (β v)) -
    ℓ (P.twist (P.twist y)) (ℓ (P.twist z) (r x v)) +
    r (P.twist (P.mul y x)) ((ℓ - r) (P.twist z) (β v)) +
    ℓ (P.twist (P.twist z)) (r (P.twist x) ((ℓ - r) y v))

private lemma sdHpmExpr_snd_split (P : HomPreMalcevAlgebra R A) (ℓ r : A →ₗ[R] Module.End R V)
    (β : Module.End R V) (p q r_el s : A × V) : (sdHpmExpr P ℓ r β p q r_el s).2 =
      (sdHpmExpr P ℓ r β (0, p.2) (q.1, 0) (r_el.1, 0) (s.1, 0)).2 +
        (sdHpmExpr P ℓ r β (p.1, 0) (0, q.2) (r_el.1, 0) (s.1, 0)).2 +
        (sdHpmExpr P ℓ r β (p.1, 0) (q.1, 0) (0, r_el.2) (s.1, 0)).2 +
        (sdHpmExpr P ℓ r β (p.1, 0) (q.1, 0) (r_el.1, 0) (0, s.2)).2 := by
  simp only [sdHpmExpr, semidirectMul_apply, semidirectTwist_apply, Prod.snd_sub, Prod.snd_add,
    map_zero, LinearMap.zero_apply, map_add, map_sub, LinearMap.sub_apply, add_zero, zero_add]; abel

private lemma sdHpmExpr_slot4 (P : HomPreMalcevAlgebra R A) (ℓ r : A →ₗ[R] Module.End R V)
    (β : Module.End R V) (hL : ∀ x : A, (ℓ (P.twist x)).comp β = β.comp (ℓ x)) (x y z : A) (v : V) :
    (sdHpmExpr P ℓ r β (x, 0) (y, 0) (z, 0) (0, v)).2 = leftDef P ℓ β x y z v := by
  have hL' : ∀ u w, β (ℓ u w) = ℓ (P.twist u) (β w) := fun u w ↦ (LinearMap.congr_fun (hL u) w).symm
  simp only [sdHpmExpr, leftDef, P.commutator_apply, semidirectMul_apply, semidirectTwist_apply,
    Prod.snd_sub, Prod.snd_add, map_zero, add_zero, hL', map_sub, LinearMap.sub_apply]; abel

private lemma sdHpmExpr_slot1 (P : HomPreMalcevAlgebra R A) (ℓ r : A →ₗ[R] Module.End R V)
    (β : Module.End R V) (hR : ∀ x : A, β.comp (r x) = (r (P.twist x)).comp β) (x y z : A) (v : V) :
    (sdHpmExpr P ℓ r β (0, v) (z, 0) (y, 0) (x, 0)).2 = rep2Def P ℓ r β x y z v := by
  have hR' : ∀ u w, β (r u w) = r (P.twist u) (β w) := fun u w ↦ LinearMap.congr_fun (hR u) w
  simp only [sdHpmExpr, rep2Def, P.commutator_apply, semidirectMul_apply, semidirectTwist_apply,
    Prod.snd_sub, Prod.snd_add, map_zero, LinearMap.zero_apply, add_zero, zero_add, hR', map_sub,
    LinearMap.sub_apply]; abel

private lemma sdHpmExpr_slot2 (P : HomPreMalcevAlgebra R A) (ℓ r : A →ₗ[R] Module.End R V)
    (β : Module.End R V) (hL : ∀ x : A, (ℓ (P.twist x)).comp β = β.comp (ℓ x))
    (hR : ∀ x : A, β.comp (r x) = (r (P.twist x)).comp β) (x y z : A) (v : V) :
    (sdHpmExpr P ℓ r β (z, 0) (0, v) (y, 0) (x, 0)).2 = rep3Def P ℓ r β x y z v := by
  have hL' : ∀ u w, β (ℓ u w) = ℓ (P.twist u) (β w) := fun u w ↦ (LinearMap.congr_fun (hL u) w).symm
  have hR' : ∀ u w, β (r u w) = r (P.twist u) (β w) := fun u w ↦ LinearMap.congr_fun (hR u) w
  simp only [sdHpmExpr, rep3Def, P.commutator_apply, semidirectMul_apply, semidirectTwist_apply,
    Prod.snd_sub, Prod.snd_add, map_zero, LinearMap.zero_apply, add_zero, zero_add, map_sub,
    LinearMap.sub_apply, hL', hR']; abel

private lemma sdHpmExpr_slot3 (P : HomPreMalcevAlgebra R A) (ℓ r : A →ₗ[R] Module.End R V)
    (β : Module.End R V) (hL : ∀ x : A, (ℓ (P.twist x)).comp β = β.comp (ℓ x))
    (hR : ∀ x : A, β.comp (r x) = (r (P.twist x)).comp β) (x y z : A) (v : V) :
    (sdHpmExpr P ℓ r β (y, 0) (z, 0) (0, v) (x, 0)).2 = rep4Def P ℓ r β x y z v := by
  have hL' : ∀ u w, β (ℓ u w) = ℓ (P.twist u) (β w) := fun u w ↦ (LinearMap.congr_fun (hL u) w).symm
  have hR' : ∀ u w, β (r u w) = r (P.twist u) (β w) := fun u w ↦ LinearMap.congr_fun (hR u) w
  simp only [sdHpmExpr, rep4Def, P.commutator_apply, semidirectMul_apply, semidirectTwist_apply,
    Prod.snd_sub, Prod.snd_add, map_zero, LinearMap.zero_apply, add_zero, zero_add, map_sub,
    LinearMap.sub_apply, hL', hR']; abel

/-- Constructs a `HomPreMalcevRep P V` directly from the Hom-pre-Malcev identity on the
semidirect product `(A × V, semidirectMul P ℓ r, semidirectTwist P β)`. -/
def HomPreMalcevRep.ofSemidirect (P : HomPreMalcevAlgebra R A) (ℓ r : A →ₗ[R] Module.End R V)
    (β : Module.End R V) (hL : ∀ x : A, (ℓ (P.twist x)).comp β = β.comp (ℓ x))
    (hR : ∀ x : A, β.comp (r x) = (r (P.twist x)).comp β) (hsd : ∀ p q r_el s : A × V,
      let m := semidirectMul P ℓ r; let t := semidirectTwist P β
      m (t (m q r_el - m r_el q)) (t (m p s)) +
        m (m (m p q - m q p) (t r_el) - m (t r_el) (m p q - m q p)) (t (t s)) +
        m (t (t q)) (m (m p r_el - m r_el p) (t s)) -
        m (t (t p)) (m (t q) (m r_el s)) + m (t (t r_el)) (m (t p) (m q s)) = 0) :
    HomPreMalcevRep P V where
  ℓ := ℓ; r := r; β := β
  comm_twist_left := by exact hL
  map_bracket_left x y z := by
    ext v; have h0 : (sdHpmExpr P ℓ r β (x, 0) (y, 0) (z, 0) (0, v)).2 = 0 :=
      congrArg Prod.snd (hsd (x, 0) (y, 0) (z, 0) (0, v))
    rw [sdHpmExpr_slot4 P ℓ r β hL] at h0
    simpa only [sq, mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.add_apply, P.subAdjacent_bracket_apply, ← P.commutator_apply] using
      eq_of_sub_eq_zero h0
  comm_twist_right := by exact hR
  rep2 x y z := by
    ext v; have h0 : (sdHpmExpr P ℓ r β (0, v) (z, 0) (y, 0) (x, 0)).2 = 0 :=
      congrArg Prod.snd (hsd (0, v) (z, 0) (y, 0) (x, 0))
    rw [sdHpmExpr_slot1 P ℓ r β hR] at h0
    simpa only [rep2Def, sq, mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.zero_apply] using h0
  rep3 x y z := by
    ext v; have h0 : (sdHpmExpr P ℓ r β (z, 0) (0, v) (y, 0) (x, 0)).2 = 0 :=
      congrArg Prod.snd (hsd (z, 0) (0, v) (y, 0) (x, 0))
    rw [sdHpmExpr_slot2 P ℓ r β hL hR] at h0
    simpa only [rep3Def, sq, mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.zero_apply] using h0
  rep4 x y z := by
    ext v; have h0 : (sdHpmExpr P ℓ r β (y, 0) (z, 0) (0, v) (x, 0)).2 = 0 :=
      congrArg Prod.snd (hsd (y, 0) (z, 0) (0, v) (x, 0))
    rw [sdHpmExpr_slot3 P ℓ r β hL hR] at h0
    simpa only [rep4Def, sq, mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.zero_apply] using h0

/-- **Semidirect product Hom-pre-Malcev algebra** `A ⋉ V` associated to `rep : HomPreMalcevRep P
V` (without requiring multiplicativity of `P`). -/
def HomPreMalcevRep.semidirectHomPreMalcevAlgebra {P : HomPreMalcevAlgebra R A}
    (rep : HomPreMalcevRep P V) : HomPreMalcevAlgebra R (A × V) where
  mul := semidirectMul P rep.ℓ rep.r; twist := semidirectTwist P rep.β
  hom_pre_malcev p q r_el s := by
    change sdHpmExpr P rep.ℓ rep.r rep.β p q r_el s = 0; ext
    · exact P.hom_pre_malcev p.1 q.1 r_el.1 s.1
    · rw [sdHpmExpr_snd_split, sdHpmExpr_slot1 P rep.ℓ rep.r rep.β rep.comm_twist_right,
        sdHpmExpr_slot2 P rep.ℓ rep.r rep.β rep.comm_twist_left rep.comm_twist_right,
        sdHpmExpr_slot3 P rep.ℓ rep.r rep.β rep.comm_twist_left rep.comm_twist_right,
        sdHpmExpr_slot4 P rep.ℓ rep.r rep.β rep.comm_twist_left]
      have e1 : rep2Def P rep.ℓ rep.r rep.β s.1 r_el.1 q.1 p.2 = 0 := rep.rep2_apply _ _ _ _
      have e2 : rep3Def P rep.ℓ rep.r rep.β s.1 r_el.1 p.1 q.2 = 0 := rep.rep3_apply _ _ _ _
      have e3 : rep4Def P rep.ℓ rep.r rep.β s.1 p.1 q.1 r_el.2 = 0 := rep.rep4_apply _ _ _ _
      have e4 : leftDef P rep.ℓ rep.β p.1 q.1 r_el.1 s.2 = 0 :=
        sub_eq_zero.mpr (rep.map_bracket_left_apply _ _ _ _)
      rw [e1, e2, e3, e4]; simp

/-- **Semidirect product `iff` characterization**: given `hL : ∀ x, ℓ(α(x)) ∘ β = β ∘ ℓ(x)` and
`hR : ∀ x, β ∘ r(x) = r(α(x)) ∘ β`, `(ℓ, r, β)` extends to a `HomPreMalcevRep P V` if and only
if `(A × V, semidirectMul P ℓ r, semidirectTwist P β)` satisfies the 5-term Hom-pre-Malcev
identity. -/
theorem isHomPreMalcevRep_iff_semidirect (P : HomPreMalcevAlgebra R A)
    (ℓ r : A →ₗ[R] Module.End R V) (β : Module.End R V)
    (hL : ∀ x : A, (ℓ (P.twist x)).comp β = β.comp (ℓ x))
    (hR : ∀ x : A, β.comp (r x) = (r (P.twist x)).comp β) :
    (∃ rep : HomPreMalcevRep P V, rep.ℓ = ℓ ∧ rep.r = r ∧ rep.β = β) ↔
      ∀ p q r_el s : A × V,
        let m := semidirectMul P ℓ r; let t := semidirectTwist P β
        m (t (m q r_el - m r_el q)) (t (m p s)) +
          m (m (m p q - m q p) (t r_el) - m (t r_el) (m p q - m q p)) (t (t s)) +
          m (t (t q)) (m (m p r_el - m r_el p) (t s)) -
          m (t (t p)) (m (t q) (m r_el s)) + m (t (t r_el)) (m (t p) (m q s)) = 0 :=
  ⟨fun ⟨rep, h1, h2, h3⟩ ↦ h1 ▸ h2 ▸ h3 ▸ rep.semidirectHomPreMalcevAlgebra.hom_pre_malcev,
    fun hsd ↦ ⟨HomPreMalcevRep.ofSemidirect P ℓ r β hL hR hsd, rfl, rfl, rfl⟩⟩

/-- Pointwise multiplication on `rep.semidirectHomPreMalcevAlgebra`. -/
@[simp, grind =]
theorem HomPreMalcevRep.semidirectHomPreMalcevAlgebra_mul_apply {P : HomPreMalcevAlgebra R A}
    (rep : HomPreMalcevRep P V) (p q : A × V) :
    rep.semidirectHomPreMalcevAlgebra.mul p q = (P.mul p.1 q.1, rep.ℓ p.1 q.2 + rep.r q.1 p.2) :=
  rfl

/-- Pointwise twist on `rep.semidirectHomPreMalcevAlgebra`. -/
@[simp, grind =]
theorem HomPreMalcevRep.semidirectHomPreMalcevAlgebra_twist_apply {P : HomPreMalcevAlgebra R A}
    (rep : HomPreMalcevRep P V) (p : A × V) :
    rep.semidirectHomPreMalcevAlgebra.twist p = (P.twist p.1, rep.β p.2) := rfl

/-- Multiplicativity of `rep.semidirectHomPreMalcevAlgebra` when `P` is multiplicative. -/
theorem HomPreMalcevRep.isMultiplicative_semidirect {P : HomPreMalcevAlgebra R A}
    (rep : HomPreMalcevRep P V) (hm : P.IsMultiplicative) :
    rep.semidirectHomPreMalcevAlgebra.IsMultiplicative := fun p q ↦ by
  ext
  · exact hm p.1 q.1
  · simp only [semidirectHomPreMalcevAlgebra_mul_apply, semidirectHomPreMalcevAlgebra_twist_apply,
      map_add, rep.comm_twist_left_apply, rep.comm_twist_right_apply]

end SemidirectProduct

/-! ### 3. Regular and $\alpha^s$-Regular Representations -/

section RegularRepresentations

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- **Regular representation (`s = 0`)**: for any multiplicative `HomPreMalcevAlgebra` `P`, left
multiplication `L_x(y) = x · y` and right multiplication `R_x(y) = y · x` with `β = α` form a
`HomPreMalcevRep P A`. -/
def HomPreMalcevAlgebra.regularRep (P : HomPreMalcevAlgebra R A) (hm : P.IsMultiplicative) :
    HomPreMalcevRep P A where
  ℓ := P.mul
  r := P.mul.flip
  β := P.twist
  comm_twist_left x := by ext y; exact (hm x y).symm
  map_bracket_left x y z := by
    ext v; simp only [sq, mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.add_apply, P.subAdjacent_bracket_apply]
    have h0 := P.hom_pre_malcev x y z v; rw [hm x v] at h0
    have hzx : P.mul (P.twist (P.twist y)) (P.mul (P.mul z x - P.mul x z) (P.twist v)) =
        -P.mul (P.twist (P.twist y)) (P.mul (P.mul x z - P.mul z x) (P.twist v)) := by
      have hsub : P.mul z x - P.mul x z = -(P.mul x z - P.mul z x) := by abel
      rw [hsub, map_neg, LinearMap.neg_apply, map_neg]
    rw [hzx]; exact eq_of_sub_eq_zero (by rw [← h0]; abel)
  comm_twist_right x := by ext y; exact hm y x
  rep2 x y z := by
    ext v; simp only [sq, mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.zero_apply, LinearMap.flip_apply, P.commutator_apply]
    have h0 := P.hom_pre_malcev v z y x; rw [hm v x] at h0
    simp only [map_sub, LinearMap.sub_apply] at h0 ⊢; rw [← h0]; abel
  rep3 x y z := by
    ext v; simp only [sq, mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.zero_apply, LinearMap.flip_apply, P.commutator_apply]
    have h0 := P.hom_pre_malcev z v y x; rw [map_sub, hm v y, hm y v] at h0
    simp only [map_sub, LinearMap.sub_apply] at h0 ⊢; rw [← h0]; abel
  rep4 x y z := by
    ext v; simp only [sq, mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.zero_apply, LinearMap.flip_apply, P.commutator_apply]
    have h0 := P.hom_pre_malcev y z v x; rw [map_sub, hm z v, hm v z] at h0
    simp only [map_sub, LinearMap.sub_apply] at h0 ⊢; rw [← h0]; abel

/-- Pointwise left action `(P.regularRep hm).ℓ x y = x · y`. -/
@[simp, grind =] theorem HomPreMalcevAlgebra.regularRep_ℓ_apply (P : HomPreMalcevAlgebra R A)
    (hm : P.IsMultiplicative) (x y : A) : (P.regularRep hm).ℓ x y = P.mul x y := rfl

/-- Pointwise right action `(P.regularRep hm).r x y = y · x`. -/
@[simp, grind =] theorem HomPreMalcevAlgebra.regularRep_r_apply (P : HomPreMalcevAlgebra R A)
    (hm : P.IsMultiplicative) (x y : A) : (P.regularRep hm).r x y = P.mul y x := rfl

/-- Twist map `(P.regularRep hm).β = P.twist`. -/
@[simp, grind =] theorem HomPreMalcevAlgebra.regularRep_β (P : HomPreMalcevAlgebra R A)
    (hm : P.IsMultiplicative) : (P.regularRep hm).β = P.twist := rfl

/-- Iterate `P.twistPow s` (`s : ℕ`) as a `HomPreMalcevHom P P` for multiplicative `P`. -/
def HomPreMalcevAlgebra.twistPowHom (P : HomPreMalcevAlgebra R A) (hm : P.IsMultiplicative)
    (s : ℕ) : HomPreMalcevHom P P where
  toLinearMap := P.twistPow s
  map_mul' := by
    have hpow : ∀ k : ℕ, ∀ u w : A,
        (P.twist ^ k) (P.mul u w) = P.mul ((P.twist ^ k) u) ((P.twist ^ k) w) := fun k ↦ by
      induction k with
      | zero => intro _ _; rfl
      | succ m ih => intro u w; simp only [pow_succ', mul_apply_eq_comp, ih]; exact hm _ _
    exact hpow s
  map_twist' x := by
    change (P.twist ^ s * P.twist) x = (P.twist * P.twist ^ s) x; rw [← pow_succ, ← pow_succ']

/-- **$\alpha^s$-regular representation (`s : ℕ`)**: `L^s_x(y) = α^s(x) · y`, `R^s_x(y) = y ·
α^s(x)`, and `β = α` on a multiplicative `HomPreMalcevAlgebra` `P`. -/
def HomPreMalcevAlgebra.regularPowNat (P : HomPreMalcevAlgebra R A) (hm : P.IsMultiplicative)
    (s : ℕ) : HomPreMalcevRep P A := (P.regularRep hm).compHom (P.twistPowHom hm s)

/-- Specialization `P.regularPowNat hm 0 = P.regularRep hm`. -/
@[simp, grind =] theorem HomPreMalcevAlgebra.regularPowNat_zero (P : HomPreMalcevAlgebra R A)
    (hm : P.IsMultiplicative) : P.regularPowNat hm 0 = P.regularRep hm := by ext <;> rfl

/-- Pointwise left action `(P.regularPowNat hm s).ℓ x y = α^s(x) · y`. -/
@[simp, grind =] theorem HomPreMalcevAlgebra.regularPowNat_ℓ_apply (P : HomPreMalcevAlgebra R A)
    (hm : P.IsMultiplicative) (s : ℕ) (x y : A) :
    (P.regularPowNat hm s).ℓ x y = P.mul (P.twistPow s x) y := rfl

/-- Pointwise right action `(P.regularPowNat hm s).r x y = y · α^s(x)`. -/
@[simp, grind =] theorem HomPreMalcevAlgebra.regularPowNat_r_apply (P : HomPreMalcevAlgebra R A)
    (hm : P.IsMultiplicative) (s : ℕ) (x y : A) :
    (P.regularPowNat hm s).r x y = P.mul y (P.twistPow s x) := rfl

/-- Multiplicativity of `α⁻¹` for a multiplicative `RegularHomPreMalcevAlgebra`. -/
theorem RegularHomPreMalcevAlgebra.map_symm_mul {P : RegularHomPreMalcevAlgebra R A}
    (hm : P.toHomPreMalcevAlgebra.IsMultiplicative) (x y : A) :
    P.twistEquiv.symm (P.mul x y) = P.mul (P.twistEquiv.symm x) (P.twistEquiv.symm y) := by
  have hm' : ∀ u w : A, P.twistEquiv (P.mul u w) = P.mul (P.twistEquiv u) (P.twistEquiv w) := hm
  apply P.twistEquiv.injective
  rw [P.twistEquiv.apply_symm_apply, hm', P.twistEquiv.apply_symm_apply,
    P.twistEquiv.apply_symm_apply]

private lemma equiv_pow_map_mul (m : A →ₗ[R] A →ₗ[R] A) (e : A ≃ₗ[R] A)
    (he : ∀ u w : A, e (m u w) = m (e u) (e w)) (k : ℕ) (u w : A) :
    (e ^ k) (m u w) = m ((e ^ k) u) ((e ^ k) w) := by
  induction k with
  | zero => rfl
  | succ n ih => simp only [pow_succ', mul_apply_eq_comp, ih]; exact he _ _

/-- Integer power `P.twistEquiv ^ s` (`s : ℤ`) as an endomorphism of `P.toHomPreMalcevAlgebra`. -/
def RegularHomPreMalcevAlgebra.twistZPowHom (P : RegularHomPreMalcevAlgebra R A)
    (hm : P.toHomPreMalcevAlgebra.IsMultiplicative) (s : ℤ) :
    HomPreMalcevHom P.toHomPreMalcevAlgebra P.toHomPreMalcevAlgebra where
  toLinearMap := (P.twistEquiv ^ s).toLinearMap
  map_mul' x y := by
    cases s with
    | ofNat n =>
      change (P.twistEquiv ^ (n : ℤ)) (P.mul x y) = _; rw [zpow_natCast]
      exact equiv_pow_map_mul P.mul P.twistEquiv hm n x y
    | negSucc n =>
      change (P.twistEquiv ^ Int.negSucc n) (P.mul x y) =
        P.mul ((P.twistEquiv ^ Int.negSucc n) x) ((P.twistEquiv ^ Int.negSucc n) y)
      rw [zpow_negSucc, ← inv_pow]
      exact equiv_pow_map_mul P.mul P.twistEquiv⁻¹ (P.map_symm_mul hm) (n + 1) x y
  map_twist' x := by
    change ((P.twistEquiv ^ s) * P.twistEquiv) x = (P.twistEquiv * (P.twistEquiv ^ s)) x
    rw [← zpow_add_one, ← zpow_one_add, add_comm]

/-- **$\alpha^s$-regular representation (`s : ℤ`)**: `L^s_x(y) = α^s(x) · y`, `R^s_x(y) = y ·
α^s(x)`, and `β = α` on a multiplicative `RegularHomPreMalcevAlgebra` `P`. -/
def RegularHomPreMalcevAlgebra.regularPowInt (P : RegularHomPreMalcevAlgebra R A)
    (hm : P.toHomPreMalcevAlgebra.IsMultiplicative) (s : ℤ) :
    HomPreMalcevRep P.toHomPreMalcevAlgebra A :=
  (P.toHomPreMalcevAlgebra.regularRep hm).compHom (P.twistZPowHom hm s)

/-- Pointwise left action `(P.regularPowInt hm s).ℓ x y = (α^s x) · y`. -/
@[simp, grind =]
theorem RegularHomPreMalcevAlgebra.regularPowInt_ℓ_apply (P : RegularHomPreMalcevAlgebra R A)
    (hm : P.toHomPreMalcevAlgebra.IsMultiplicative) (s : ℤ) (x y : A) :
    (P.regularPowInt hm s).ℓ x y = P.mul ((P.twistEquiv ^ s) x) y := rfl

/-- Pointwise right action `(P.regularPowInt hm s).r x y = y · (α^s x)`. -/
@[simp, grind =]
theorem RegularHomPreMalcevAlgebra.regularPowInt_r_apply (P : RegularHomPreMalcevAlgebra R A)
    (hm : P.toHomPreMalcevAlgebra.IsMultiplicative) (s : ℤ) (x y : A) :
    (P.regularPowInt hm s).r x y = P.mul y ((P.twistEquiv ^ s) x) := rfl

end RegularRepresentations

/-! ### 4. Sub-Adjacent Hom-Malcev Representation `(V, ℓ - r, β)` -/

section SubAdjacentRepresentation

variable {R : Type u} {A : Type v} {V : Type w} [CommRing R]
variable [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- **Sub-adjacent representation**: every representation `(V, ℓ, r, β)` of a Hom-pre-Malcev
algebra `P` induces a representation `(V, ℓ - r, β)` of the sub-adjacent Hom-Malcev algebra
`P.subAdjacent` without requiring multiplicativity of `P`. -/
def HomPreMalcevRep.toSubAdjacentHomMalcevRep {P : HomPreMalcevAlgebra R A}
    (rep : HomPreMalcevRep P V) : HomMalcevRep P.subAdjacent V where
  ρ := rep.ρ
  β := rep.β
  comm_twist := by exact rep.comm_twist_ρ
  map_bracket_bracket := by
    have hbr : rep.semidirectHomPreMalcevAlgebra.subAdjacent.toHomBracketAlgebra =
        semidirectHomBracketAlgebra P.subAdjacent rep.ρ rep.β := by
      apply HomBracketAlgebra.ext
      · apply LinearMap.ext; intro p; rfl
      · apply LinearMap.ext; intro p; apply LinearMap.ext; intro q; apply Prod.ext
        · rfl
        · change (rep.ℓ p.1 q.2 + rep.r q.1 p.2) - (rep.ℓ q.1 p.2 + rep.r p.1 q.2) =
            (rep.ℓ p.1 q.2 - rep.r p.1 q.2) - (rep.ℓ q.1 p.2 - rep.r q.1 p.2); abel
    exact (isHomMalcevRep_iff_semidirect P.subAdjacent rep.ρ rep.β rep.comm_twist_ρ).mpr
      (hbr ▸ rep.semidirectHomPreMalcevAlgebra.subAdjacent.hom_malcev)

/-- Action projection `toSubAdjacentHomMalcevRep.ρ = rep.ρ`. -/
@[simp, grind =] theorem HomPreMalcevRep.toSubAdjacentHomMalcevRep_ρ {P : HomPreMalcevAlgebra R A}
    (rep : HomPreMalcevRep P V) : rep.toSubAdjacentHomMalcevRep.ρ = rep.ρ := rfl

/-- Twist projection `toSubAdjacentHomMalcevRep.β = rep.β`. -/
@[simp, grind =] theorem HomPreMalcevRep.toSubAdjacentHomMalcevRep_β {P : HomPreMalcevAlgebra R A}
    (rep : HomPreMalcevRep P V) : rep.toSubAdjacentHomMalcevRep.β = rep.β := rfl

end SubAdjacentRepresentation

/-! ### 5. Dual Representation, Coadjoint Representation, and Reflexive Bidual -/

section DualAndBidual

variable {R : Type u} {A : Type v} {V : Type w} [CommRing R]
variable [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- Shifted contragredient action `f^⋆ : A →ₗ[R] Module.End R (Module.Dual R V)` with respect to
`α : A →ₗ[R] A` and `βEquiv : V ≃ₗ[R] V`, defined by `f^⋆(x)(ξ) = f^*(α(x))(((β⁻¹)²)^*(ξ))` (so
`⟨f^⋆(x)(ξ), a⟩ = -⟨ξ, β⁻²(f(α(x))(a))⟩`). -/
def dualStarMap (α : A →ₗ[R] A) (f : A →ₗ[R] Module.End R V)
    (βEquiv : V ≃ₗ[R] V) : A →ₗ[R] Module.End R (Module.Dual R V) where
  toFun x := (negDualMap (f (α x))).comp
    (Module.Dual.transpose (R := R) ((βEquiv.symm ^ 2).toLinearMap))
  map_add' x y := by
    ext ξ a; simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, negDualMap_apply]; abel
  map_smul' c x := by
    ext ξ a; simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply,
      negDualMap_apply, smul_neg]

/-- Operator-level unfolding of `dualStarMap`. -/
theorem dualStarMap_def (α : A →ₗ[R] A) (f : A →ₗ[R] Module.End R V)
    (βEquiv : V ≃ₗ[R] V) (x : A) :
    dualStarMap α f βEquiv x =
      (negDualMap (f (α x))).comp
        (Module.Dual.transpose (R := R) ((βEquiv.symm ^ 2).toLinearMap)) := rfl

/-- Raw evaluation formula `dualStarMap α f βEquiv x ξ a = -ξ ((βEquiv.symm ^ 2) (f (α x) a))`. -/
@[simp, grind =] theorem dualStarMap_apply (α : A →ₗ[R] A) (f : A →ₗ[R] Module.End R V)
    (βEquiv : V ≃ₗ[R] V) (x : A) (ξ : Module.Dual R V) (a : V) :
    dualStarMap α f βEquiv x ξ a = -ξ ((βEquiv.symm ^ 2) (f (α x) a)) := rfl

/-- Conjugated evaluation formula `dualStarMap α f βEquiv x ξ a = -ξ (βEquiv.symm (f x
(βEquiv.symm a)))` whenever `f` satisfies twist-equivariance `f (α x) (βEquiv v) = βEquiv (f x
v)`. -/
theorem dualStarMap_apply_of_comm (α : A →ₗ[R] A) (f : A →ₗ[R] Module.End R V)
    (βEquiv : V ≃ₗ[R] V) (hf : ∀ (x : A) (v : V), f (α x) (βEquiv v) = βEquiv (f x v))
    (x : A) (ξ : Module.Dual R V) (a : V) :
    dualStarMap α f βEquiv x ξ a = -ξ (βEquiv.symm (f x (βEquiv.symm a))) := by
  have hc : f (α x) a = βEquiv (f x (βEquiv.symm a)) := by
    simpa only [βEquiv.apply_symm_apply] using hf x (βEquiv.symm a)
  rw [dualStarMap_apply, sq, mul_apply_eq_comp, hc, βEquiv.symm_apply_apply]

/-- Subtraction preservation `(f - g)^⋆(x) = f^⋆(x) - g^⋆(x)`. -/
theorem dualStarMap_sub_apply (α : A →ₗ[R] A) (f g : A →ₗ[R] Module.End R V)
    (βEquiv : V ≃ₗ[R] V) (x : A) :
    dualStarMap α (f - g) βEquiv x = dualStarMap α f βEquiv x - dualStarMap α g βEquiv x := by
  ext ξ a; simp only [dualStarMap_apply, LinearMap.sub_apply, map_sub]; abel

/-- Negation preservation `(-f)^⋆(x) = -f^⋆(x)`. -/
theorem dualStarMap_neg_apply (α : A →ₗ[R] A) (f : A →ₗ[R] Module.End R V)
    (βEquiv : V ≃ₗ[R] V) (x : A) :
    dualStarMap α (-f) βEquiv x = -dualStarMap α f βEquiv x := by
  ext ξ a; simp only [dualStarMap_apply, LinearMap.neg_apply, map_neg]

private lemma symm_cube_apply (βEquiv : V ≃ₗ[R] V) (v : V) :
    (βEquiv.symm ^ 3) v = βEquiv.symm (βEquiv.symm (βEquiv.symm v)) := by
  rw [pow_succ, sq, mul_apply_eq_comp, mul_apply_eq_comp]

private lemma symm_comm {α : A →ₗ[R] A} {g : A →ₗ[R] Module.End R V} {βEquiv : V ≃ₗ[R] V}
    (hg : ∀ u v, g (α u) (βEquiv v) = βEquiv (g u v)) (u : A) (v : V) :
    g u (βEquiv.symm v) = βEquiv.symm (g (α u) v) :=
  βEquiv.injective (by rw [βEquiv.apply_symm_apply, ← hg u (βEquiv.symm v),
    βEquiv.apply_symm_apply])

private lemma dual_shape1 {α : A →ₗ[R] A} {g₁ g₂ g₃ : A →ₗ[R] Module.End R V}
    {βEquiv : V ≃ₗ[R] V} (hg₁ : ∀ u v, g₁ (α u) (βEquiv v) = βEquiv (g₁ u v))
    (hg₂ : ∀ u v, g₂ (α u) (βEquiv v) = βEquiv (g₂ u v))
    (hg₃ : ∀ u v, g₃ (α u) (βEquiv v) = βEquiv (g₃ u v)) (p q s : A) (ξ : Module.Dual R V) (a : V) :
    ((dualStarMap α g₁ βEquiv (α (α p))).comp
      ((dualStarMap α g₂ βEquiv (α q)).comp (dualStarMap α g₃ βEquiv s))) ξ a =
      -ξ ((βEquiv.symm ^ 3) (g₃ (α (α s)) (g₂ (α q) (g₁ p ((βEquiv.symm ^ 3) a))))) := by
  let w := (βEquiv.symm ^ 3) a
  have hw : βEquiv.symm a = βEquiv (βEquiv w) := by simp [w, symm_cube_apply]
  simp only [LinearMap.comp_apply, dualStarMap_apply_of_comm α g₁ βEquiv hg₁,
    dualStarMap_apply_of_comm α g₂ βEquiv hg₂, dualStarMap_apply_of_comm α g₃ βEquiv hg₃, neg_neg]
  congr 2; rw [hw, hg₁ (α p), hg₁ p, βEquiv.symm_apply_apply, βEquiv.symm_apply_apply,
    symm_comm hg₃ s, symm_comm hg₃ (α s), ← symm_cube_apply]

private lemma dual_shape2 {α : A →ₗ[R] A} {g₁ : A →ₗ[R] Module.End R V} {βEquiv : V ≃ₗ[R] V}
    (hg₁ : ∀ u v, g₁ (α u) (βEquiv v) = βEquiv (g₁ u v)) (u : A) (ξ : Module.Dual R V) (a : V) :
    ((dualStarMap α g₁ βEquiv u).comp
      ((Module.Dual.transpose (R := R) βEquiv.symm.toLinearMap) ^ 2)) ξ a =
      -ξ ((βEquiv.symm ^ 3) (g₁ u (βEquiv (βEquiv ((βEquiv.symm ^ 3) a))))) := by
  simp only [sq, mul_apply_eq_comp, LinearMap.comp_apply, Module.Dual.transpose_apply,
    LinearEquiv.coe_coe, dualStarMap_apply_of_comm α g₁ βEquiv hg₁]
  congr 2; rw [← symm_cube_apply, symm_cube_apply βEquiv a, βEquiv.apply_symm_apply,
    βEquiv.apply_symm_apply]

private lemma dual_shape3 {α : A →ₗ[R] A} {g₁ g₂ : A →ₗ[R] Module.End R V} {βEquiv : V ≃ₗ[R] V}
    (hg₁ : ∀ u v, g₁ (α u) (βEquiv v) = βEquiv (g₁ u v))
    (hg₂ : ∀ u v, g₂ (α u) (βEquiv v) = βEquiv (g₂ u v)) (p q : A) (ξ : Module.Dual R V) (a : V) :
    ((dualStarMap α g₁ βEquiv (α (α p))).comp ((dualStarMap α g₂ βEquiv q).comp
      (Module.Dual.transpose (R := R) βEquiv.symm.toLinearMap))) ξ a =
      ξ ((βEquiv.symm ^ 3) (g₂ (α q) (g₁ (α p) (βEquiv ((βEquiv.symm ^ 3) a))))) := by
  let w := (βEquiv.symm ^ 3) a
  have hw : βEquiv.symm a = βEquiv (βEquiv w) := by simp [w, symm_cube_apply]
  simp only [LinearMap.comp_apply, Module.Dual.transpose_apply, LinearEquiv.coe_coe,
    dualStarMap_apply_of_comm α g₁ βEquiv hg₁, dualStarMap_apply_of_comm α g₂ βEquiv hg₂, neg_neg]
  congr 1; rw [hw, hg₁ (α p), hg₁ p, βEquiv.symm_apply_apply, βEquiv.symm_apply_apply]
  have hgw : g₁ p w = βEquiv.symm (g₁ (α p) (βEquiv w)) := by rw [hg₁ p w, βEquiv.symm_apply_apply]
  rw [hgw, symm_comm hg₂ q, βEquiv.apply_symm_apply, ← symm_cube_apply]

private lemma dual_shape4 {α : A →ₗ[R] A} {g₁ g₂ : A →ₗ[R] Module.End R V} {βEquiv : V ≃ₗ[R] V}
    (hg₁ : ∀ u v, g₁ (α u) (βEquiv v) = βEquiv (g₁ u v)) (p q : A) (ξ : Module.Dual R V) (a : V) :
    ((dualStarMap α g₁ βEquiv (α p)).comp ((dualStarMap α g₂ βEquiv (α q)).comp
      (Module.Dual.transpose (R := R) βEquiv.symm.toLinearMap))) ξ a =
      ξ ((βEquiv.symm ^ 3) (g₂ (α (α q)) (g₁ p (βEquiv ((βEquiv.symm ^ 3) a))))) := by
  let w := (βEquiv.symm ^ 3) a
  have hw : βEquiv.symm a = βEquiv (βEquiv w) := by simp [w, symm_cube_apply]
  simp only [LinearMap.comp_apply, Module.Dual.transpose_apply, LinearEquiv.coe_coe,
    dualStarMap_apply_of_comm α g₁ βEquiv hg₁, dualStarMap_apply α g₂ βEquiv, neg_neg]
  congr 1; rw [sq, mul_apply_eq_comp, hw, hg₁ p, βEquiv.symm_apply_apply, ← symm_cube_apply]

/-- **Dual representation on `Module.Dual R V`**: for any Hom-pre-Malcev algebra `P` (without
requiring multiplicativity) and representation `rep : HomPreMalcevRep P V` whose module twist
`rep.β` is realized by `βEquiv : V ≃ₗ[R] V`, `(V^*, ℓ^⋆ - r^⋆, -r^⋆, (β⁻¹)^*)` is a
`HomPreMalcevRep P (Module.Dual R V)`. -/
def HomPreMalcevRep.dual {P : HomPreMalcevAlgebra R A} (rep : HomPreMalcevRep P V)
    (βEquiv : V ≃ₗ[R] V) (hβ : rep.β = βEquiv.toLinearMap) :
    HomPreMalcevRep P (Module.Dual R V) :=
  have hℓ : ∀ u v, rep.ℓ (P.twist u) (βEquiv v) = βEquiv (rep.ℓ u v) := fun u v ↦ by
    have h0 := rep.comm_twist_left_apply u v; rw [hβ] at h0; exact h0
  have hr : ∀ u v, rep.r (P.twist u) (βEquiv v) = βEquiv (rep.r u v) := fun u v ↦ by
    have h0 := rep.comm_twist_right_apply u v; rw [hβ] at h0; exact h0
  have hρ : ∀ u v, rep.ρ (P.twist u) (βEquiv v) = βEquiv (rep.ρ u v) := fun u v ↦ by
    have h0 := rep.comm_twist_ρ_apply u v; rw [hβ] at h0; exact h0
  have hdiff : ∀ u : A,
      dualStarMap P.twist rep.ρ βEquiv u - dualStarMap P.twist (-rep.r) βEquiv u =
        dualStarMap P.twist rep.ℓ βEquiv u := fun u ↦ by
    rw [rep.ρ_def, dualStarMap_sub_apply, dualStarMap_neg_apply]; abel
  have hcomm : ∀ u w : A, P.commutator u w = -P.commutator w u := fun u w ↦ by
    simp [P.commutator_apply]
  { ℓ := dualStarMap P.twist rep.ρ βEquiv, r := dualStarMap P.twist (-rep.r) βEquiv
    β := Module.Dual.transpose (R := R) βEquiv.symm.toLinearMap
    comm_twist_left := by exact (rep.toSubAdjacentHomMalcevRep.dual βEquiv hβ).comm_twist
    map_bracket_left := by exact (rep.toSubAdjacentHomMalcevRep.dual βEquiv hβ).map_bracket_bracket
    comm_twist_right x := by
      ext ξ a; simp only [LinearMap.comp_apply, dualStarMap_neg_apply, LinearMap.neg_apply,
        Module.Dual.transpose_apply, LinearEquiv.coe_coe,
        dualStarMap_apply_of_comm P.twist rep.r βEquiv hr, neg_neg,
        ← symm_comm hr x (βEquiv.symm a)]
    rep2 x y z := by
      ext ξ a; simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.zero_apply, hdiff]
      simp only [dualStarMap_neg_apply, LinearMap.neg_comp, LinearMap.comp_neg, LinearMap.neg_apply]
      rw [dual_shape1 hr hℓ hℓ, dual_shape2 hr, dual_shape3 hρ hr, dual_shape4 hρ,
        dual_shape1 hρ hr hℓ]
      have h4 := congrArg (fun v ↦ -ξ ((βEquiv.symm ^ 3) v))
        (rep.rep4_apply x z y ((βEquiv.symm ^ 3) a))
      rw [hβ] at h4; rw [hcomm y z]
      simp only [LinearEquiv.coe_coe, map_zero, neg_zero, map_neg, LinearMap.neg_apply,
        map_add, map_sub] at h4 ⊢; rw [← h4]; abel
    rep3 x y z := by
      ext ξ a; simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.zero_apply, hdiff]
      simp only [dualStarMap_neg_apply, LinearMap.neg_comp, LinearMap.comp_neg, LinearMap.neg_apply]
      rw [dual_shape1 hρ hρ hr, dual_shape1 hr hℓ hℓ, dual_shape3 hρ hr, dual_shape4 hr,
        dual_shape2 hr]
      have h3 := congrArg (fun v ↦ -ξ ((βEquiv.symm ^ 3) v))
        (rep.rep3_apply x z y ((βEquiv.symm ^ 3) a))
      rw [hβ] at h3; rw [hcomm z y]
      simp only [LinearEquiv.coe_coe, map_zero, neg_zero, map_neg, LinearMap.neg_apply,
        map_add, map_sub] at h3 ⊢; rw [← h3]; abel
    rep4 x y z := by
      ext ξ a; simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.zero_apply, hdiff]
      simp only [dualStarMap_neg_apply, LinearMap.neg_comp, LinearMap.comp_neg, LinearMap.neg_apply]
      rw [dual_shape2 hr, dual_shape3 hr hℓ, dual_shape1 hρ hρ hr, dual_shape4 hr,
        dual_shape1 hρ hr hℓ]
      have h2 := congrArg (fun v ↦ -ξ ((βEquiv.symm ^ 3) v))
        (rep.rep2_apply x z y ((βEquiv.symm ^ 3) a))
      rw [hβ] at h2; rw [hcomm y z]
      simp only [LinearEquiv.coe_coe, map_zero, neg_zero, map_neg, LinearMap.neg_apply,
        map_add, map_sub] at h2 ⊢; rw [← h2]; abel }

namespace HomPreMalcevRep

variable {P : HomPreMalcevAlgebra R A} (rep : HomPreMalcevRep P V) (βEquiv : V ≃ₗ[R] V)
variable (hβ : rep.β = βEquiv.toLinearMap)

/-- Left action evaluation `(rep.dual βEquiv hβ).ℓ x = ℓ^⋆(x) - r^⋆(x)`. -/
@[simp, grind =] theorem dual_ℓ_apply (x : A) : (rep.dual βEquiv hβ).ℓ x =
    dualStarMap P.twist rep.ℓ βEquiv x - dualStarMap P.twist rep.r βEquiv x :=
  dualStarMap_sub_apply P.twist rep.ℓ rep.r βEquiv x

/-- Right action evaluation `(rep.dual βEquiv hβ).r x = -r^⋆(x)`. -/
@[simp, grind =] theorem dual_r_apply (x : A) :
    (rep.dual βEquiv hβ).r x = -dualStarMap P.twist rep.r βEquiv x :=
  dualStarMap_neg_apply P.twist rep.r βEquiv x

/-- Twist projection `(rep.dual βEquiv hβ).β = (β⁻¹)^*`. -/
@[simp, grind =] theorem dual_β :
    (rep.dual βEquiv hβ).β = Module.Dual.transpose (R := R) βEquiv.symm.toLinearMap := rfl

/-- Difference action `(rep.dual βEquiv hβ).ρ x = ℓ^⋆(x)`. -/
@[simp, grind =] theorem dual_ρ_apply (x : A) :
    (rep.dual βEquiv hβ).ρ x = dualStarMap P.twist rep.ℓ βEquiv x := by
  ext ξ a; simp only [ρ_apply, dual_ℓ_apply, dual_r_apply, LinearMap.sub_apply,
    LinearMap.neg_apply]; abel

end HomPreMalcevRep

namespace RegularHomPreMalcevAlgebra

variable (P : RegularHomPreMalcevAlgebra R A) (hm : P.toHomPreMalcevAlgebra.IsMultiplicative)

/-- **Coadjoint representation (`(A^*, ad^⋆ = L^⋆ - R^⋆, -R^⋆, (α⁻¹)^*)`)**: dual of the regular
representation of a multiplicative `RegularHomPreMalcevAlgebra` `P`. -/
def coadjointRep : HomPreMalcevRep P.toHomPreMalcevAlgebra (Module.Dual R A) :=
  (P.toHomPreMalcevAlgebra.regularRep hm).dual P.twistEquiv rfl

/-- Pointwise left coadjoint action `(P.coadjointRep hm).ℓ x ξ a = -ξ (α⁻¹ ([x, α⁻¹ a]))`. -/
@[simp, grind =] theorem coadjointRep_ℓ_apply (x : A) (ξ : Module.Dual R A) (a : A) :
    (P.coadjointRep hm).ℓ x ξ a =
      -ξ (P.twistEquiv.symm (P.toHomPreMalcevAlgebra.commutator x (P.twistEquiv.symm a))) :=
  dualStarMap_apply_of_comm P.toHomPreMalcevAlgebra.twist
    (P.toHomPreMalcevAlgebra.regularRep hm).ρ P.twistEquiv
    (P.toHomPreMalcevAlgebra.regularRep hm).comm_twist_ρ_apply x ξ a

/-- Pointwise right coadjoint action `(P.coadjointRep hm).r y ξ a = ξ (α⁻¹ ((α⁻¹ a) · y))`. -/
@[simp, grind =] theorem coadjointRep_r_apply (y : A) (ξ : Module.Dual R A) (a : A) :
    (P.coadjointRep hm).r y ξ a = ξ (P.twistEquiv.symm (P.mul (P.twistEquiv.symm a) y)) := by
  have hnr : ∀ u v : A,
      (-(P.toHomPreMalcevAlgebra.regularRep hm).r) (P.twistEquiv u) (P.twistEquiv v) =
        P.twistEquiv ((-(P.toHomPreMalcevAlgebra.regularRep hm).r) u v) := fun u v ↦ by
    simp only [LinearMap.neg_apply, HomPreMalcevAlgebra.regularRep_r_apply, map_neg]
    exact congrArg Neg.neg (hm v u).symm
  have h0 := dualStarMap_apply_of_comm P.toHomPreMalcevAlgebra.twist
    (-(P.toHomPreMalcevAlgebra.regularRep hm).r) P.twistEquiv hnr y ξ a
  simp only [LinearMap.neg_apply, HomPreMalcevAlgebra.regularRep_r_apply, map_neg, neg_neg] at h0
  exact h0

/-- Specialization `(P.coadjointRep hm).ℓ x ξ (α z) = -ξ (α⁻¹ [x, z])` for Hessian structures. -/
@[grind =] theorem coadjointRep_ℓ_apply_twist (x z : A) (ξ : Module.Dual R A) :
    (P.coadjointRep hm).ℓ x ξ (P.twistEquiv z) =
      -ξ (P.twistEquiv.symm (P.toHomPreMalcevAlgebra.commutator x z)) := by
  rw [P.coadjointRep_ℓ_apply hm, P.twistEquiv.symm_apply_apply]

/-- Specialization `(P.coadjointRep hm).r y ξ (α z) = ξ (α⁻¹ (z · y))` for Hessian structures. -/
@[grind =] theorem coadjointRep_r_apply_twist (y z : A) (ξ : Module.Dual R A) :
    (P.coadjointRep hm).r y ξ (P.twistEquiv z) = ξ (P.twistEquiv.symm (P.mul z y)) := by
  rw [P.coadjointRep_r_apply hm, P.twistEquiv.symm_apply_apply]

/-- Twist evaluation `(P.coadjointRep hm).β ξ a = ξ (α⁻¹ a)`. -/
@[simp, grind =] theorem coadjointRep_β_apply (ξ : Module.Dual R A) (a : A) :
    (P.coadjointRep hm).β ξ a = ξ (P.twistEquiv.symm a) := rfl

end RegularHomPreMalcevAlgebra

/-- **Double-dual involution of `dualStarMap`**: for any twist-equivariant action `f`, evaluating
`(f^⋆)^⋆(x)` on `Module.Dual.eval R V v` recovers `Module.Dual.eval R V (f x v)`. -/
theorem dualStarMap_bidual_eval (α : A →ₗ[R] A) (f : A →ₗ[R] Module.End R V)
    (βEquiv : V ≃ₗ[R] V) (hf : ∀ (x : A) (v : V), f (α x) (βEquiv v) = βEquiv (f x v))
    (x : A) (v : V) (ξ : Module.Dual R V) :
    dualStarMap α (dualStarMap α f βEquiv) βEquiv.symm.dualMap x
        (Module.Dual.eval R V v) ξ = ξ (f x v) := by
  simp only [dualStarMap_apply, LinearEquiv.dualMap_symm, LinearEquiv.symm_symm, sq,
    mul_apply_eq_comp, Module.Dual.eval_apply, LinearEquiv.dualMap_apply, neg_neg]
  rw [hf (α x) (βEquiv v), hf x v, βEquiv.symm_apply_apply, βEquiv.symm_apply_apply]

/-- **Bidual representation on `Module.Dual R (Module.Dual R V)`** obtained by iterating
`HomPreMalcevRep.dual` twice. -/
def HomPreMalcevRep.bidual {P : HomPreMalcevAlgebra R A} (rep : HomPreMalcevRep P V)
    (βEquiv : V ≃ₗ[R] V) (hβ : rep.β = βEquiv.toLinearMap) :
    HomPreMalcevRep P (Module.Dual R (Module.Dual R V)) :=
  (rep.dual βEquiv hβ).dual βEquiv.symm.dualMap (by ext ξ a; rfl)

/-- **Reflexive bidual theorem**: when `V` is a reflexive `R`-module, transporting the bidual
representation `(V^{**}, (ℓ^⋆ - r^⋆)^⋆ - (-r^⋆)^⋆, -(-r^⋆)^⋆, (((β⁻¹)^*)⁻¹)^*)` back to `V`
along `(Module.evalEquiv R V).symm` recovers `rep = (V, ℓ, r, β)` identically (with left action
`rep.ℓ`, not `rep.ρ = rep.ℓ - rep.r`). -/
theorem HomPreMalcevRep.bidual_congr_evalEquiv_symm {P : HomPreMalcevAlgebra R A}
    (rep : HomPreMalcevRep P V) (βEquiv : V ≃ₗ[R] V) (hβ : rep.β = βEquiv.toLinearMap)
    [Module.IsReflexive R V] : (rep.bidual βEquiv hβ).congr (Module.evalEquiv R V).symm = rep := by
  have hρ : ∀ u v, rep.ρ (P.twist u) (βEquiv v) = βEquiv (rep.ρ u v) := fun u v ↦ by
    have h0 := rep.comm_twist_ρ_apply u v; rw [hβ] at h0; exact h0
  have hnr : ∀ u v, (-rep.r) (P.twist u) (βEquiv v) = βEquiv ((-rep.r) u v) := fun u v ↦ by
    have h0 := rep.comm_twist_right_apply u v; rw [hβ] at h0
    simp only [LinearEquiv.coe_coe] at h0; simp only [LinearMap.neg_apply, h0, map_neg]
  ext x v
  · apply (Module.evalEquiv R V).injective; ext ξ
    simp only [congr_ℓ_apply, LinearEquiv.apply_symm_apply, LinearEquiv.symm_symm,
      Module.evalEquiv_apply, bidual, dual_ℓ_apply, LinearMap.sub_apply]
    dsimp only [HomPreMalcevRep.dual, Module.Dual.eval_apply]
    rw [dualStarMap_bidual_eval P.twist rep.ρ βEquiv hρ,
      dualStarMap_bidual_eval P.twist (-rep.r) βEquiv hnr]
    simp only [rep.ρ_apply, LinearMap.neg_apply, map_sub, map_neg]; abel
  · apply (Module.evalEquiv R V).injective; ext ξ
    simp only [congr_r_apply, LinearEquiv.apply_symm_apply, LinearEquiv.symm_symm,
      Module.evalEquiv_apply, bidual, dual_r_apply, LinearMap.neg_apply]
    dsimp only [HomPreMalcevRep.dual, Module.Dual.eval_apply]
    rw [dualStarMap_bidual_eval P.twist (-rep.r) βEquiv hnr]
    simp only [LinearMap.neg_apply, map_neg, neg_neg]
  · apply (Module.evalEquiv R V).injective; ext ξ
    simp only [congr_β_apply, LinearEquiv.apply_symm_apply, LinearEquiv.symm_symm,
      Module.evalEquiv_apply, bidual, dual_β, Module.Dual.transpose_apply, LinearMap.comp_apply,
      LinearEquiv.dualMap_symm, LinearEquiv.coe_coe, LinearEquiv.dualMap_apply,
      Module.Dual.eval_apply, hβ]

/-- Finite free `R`-module specialization of `bidual_congr_evalEquiv_symm`. -/
theorem HomPreMalcevRep.bidual_congr_of_free_finite {P : HomPreMalcevAlgebra R A}
    (rep : HomPreMalcevRep P V) (βEquiv : V ≃ₗ[R] V) (hβ : rep.β = βEquiv.toLinearMap)
    [Module.Free R V] [Module.Finite R V] :
    (rep.bidual βEquiv hβ).congr (Module.evalEquiv R V).symm = rep :=
  rep.bidual_congr_evalEquiv_symm βEquiv hβ

/-- Finite-dimensional vector space specialization of `bidual_congr_evalEquiv_symm` over a field. -/
theorem HomPreMalcevRep.bidual_congr_of_finiteDimensional {K : Type u} {B : Type v} {W : Type w}
    [Field K] [AddCommGroup B] [Module K B] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {P : HomPreMalcevAlgebra K B} (rep : HomPreMalcevRep P W) (βEquiv : W ≃ₗ[K] W)
    (hβ : rep.β = βEquiv.toLinearMap) :
    (rep.bidual βEquiv hβ).congr (Module.evalEquiv K W).symm = rep :=
  rep.bidual_congr_evalEquiv_symm βEquiv hβ

end DualAndBidual

/-! ### 6. $\mathcal{O}$-Operators of Hom-Pre-Malcev Algebras and Yau Twisting -/

section OOperatorsAndYauTwist

variable {R : Type u} {A : Type v} {V : Type w} [CommRing R]
variable [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]

/-- Predicate asserting that `T : V →ₗ[R] A` is an $\mathcal{O}$-operator associated to `rep :
HomPreMalcevRep P V`: `T ∘ β = α ∘ T` and `T a · T b = T (ℓ(T a) b + r(T b) a)`. -/
def IsHomPreMalcevOOperator {P : HomPreMalcevAlgebra R A} (rep : HomPreMalcevRep P V)
    (T : V →ₗ[R] A) : Prop :=
  T.comp rep.β = P.twist.comp T ∧ ∀ a b : V, P.mul (T a) (T b) = T (rep.ℓ (T a) b + rep.r (T b) a)

/-- Definitional unfolding of `IsHomPreMalcevOOperator`. -/
theorem isHomPreMalcevOOperator_def {P : HomPreMalcevAlgebra R A} (rep : HomPreMalcevRep P V)
    (T : V →ₗ[R] A) :
    IsHomPreMalcevOOperator rep T ↔
      T.comp rep.β = P.twist.comp T ∧
        ∀ a b : V, P.mul (T a) (T b) = T (rep.ℓ (T a) b + rep.r (T b) a) := Iff.rfl

/-- Bundled $\mathcal{O}$-operator `T : V →ₗ[R] A` associated to `rep : HomPreMalcevRep P V`. -/
@[ext]
structure HomPreMalcevOOperator {P : HomPreMalcevAlgebra R A} (rep : HomPreMalcevRep P V) where
  /-- Underlying `R`-linear map `V →ₗ[R] A`. -/
  toLinearMap : V →ₗ[R] A
  /-- Twist intertwining `T ∘ β = α ∘ T`. -/
  comm_twist : toLinearMap.comp rep.β = P.twist.comp toLinearMap
  /-- $\mathcal{O}$-operator product identity `T a · T b = T (ℓ(T a) b + r(T b) a)`. -/
  map_mul_eq : ∀ a b : V,
    P.mul (toLinearMap a) (toLinearMap b) =
      toLinearMap (rep.ℓ (toLinearMap a) b + rep.r (toLinearMap b) a)

namespace HomPreMalcevOOperator

variable {P : HomPreMalcevAlgebra R A} {rep : HomPreMalcevRep P V}

/-- `FunLike` instance on `HomPreMalcevOOperator`. -/
instance instFunLike : FunLike (HomPreMalcevOOperator rep) V A where
  coe T := T.toLinearMap
  coe_injective T₁ T₂ h := by ext v; exact congrFun h v

/-- `LinearMapClass` instance on `HomPreMalcevOOperator`. -/
instance instLinearMapClass : LinearMapClass (HomPreMalcevOOperator rep) R V A where
  map_add T := T.toLinearMap.map_add
  map_smulₛₗ T := T.toLinearMap.map_smul

/-- Pointwise twist intertwining `α (T v) = T (β v)`. -/
@[simp, grind =]
theorem twist_apply (T : HomPreMalcevOOperator rep) (v : V) : P.twist (T v) = T (rep.β v) :=
  (LinearMap.congr_fun T.comm_twist v).symm

/-- Pointwise $\mathcal{O}$-operator identity `(T a) · (T b) = T (ℓ(T a) b + r(T b) a)`. -/
theorem mul_apply (T : HomPreMalcevOOperator rep) (a b : V) :
    P.mul (T a) (T b) = T (rep.ℓ (T a) b + rep.r (T b) a) := T.map_mul_eq a b

/-- Every `HomPreMalcevOOperator` satisfies `IsHomPreMalcevOOperator`. -/
theorem isHomPreMalcevOOperator (T : HomPreMalcevOOperator rep) :
    IsHomPreMalcevOOperator rep T.toLinearMap := ⟨T.comm_twist, T.map_mul_eq⟩

/-- Every $\mathcal{O}$-operator `T` on `P` associated to `(V, ℓ, r, β)` is also an
$\mathcal{O}$-operator on `P.subAdjacent` associated to `(V, ℓ - r, β)`. -/
def toSubAdjacentOOperator (T : HomPreMalcevOOperator rep) :
    HomMalcevOOperator rep.toSubAdjacentHomMalcevRep where
  toLinearMap := T.toLinearMap
  comm_twist := by exact T.comm_twist.symm
  map_bracket_eq a b := by
    change P.mul (T a) (T b) - P.mul (T b) (T a) = T (rep.ρ (T a) b - rep.ρ (T b) a)
    rw [T.mul_apply, T.mul_apply, ← map_sub]; congr 1; simp only [rep.ρ_apply]; abel

end HomPreMalcevOOperator

/-- **Yau twisting of an untwisted pre-Malcev algebra**: given `P : HomPreMalcevAlgebra R A`
with `P.twist = LinearMap.id` and an algebra endomorphism `ϕ_A : HomPreMalcevHom P P`, the
twisted multiplication `x ·_{ϕ_A} y := ϕ_A(x · y)` with twist `ϕ_A` forms a `HomPreMalcevAlgebra
R A`. -/
def HomPreMalcevAlgebra.yauTwist (P : HomPreMalcevAlgebra R A) (hIdA : P.twist = LinearMap.id)
    (ϕ_A : HomPreMalcevHom P P) : HomPreMalcevAlgebra R A where
  mul := LinearMap.compr₂ P.mul ϕ_A.toLinearMap
  twist := ϕ_A.toLinearMap
  hom_pre_malcev x y z t := by
    have h0 := congrArg (fun w ↦ ϕ_A.toLinearMap (ϕ_A.toLinearMap (ϕ_A.toLinearMap w)))
      (P.hom_pre_malcev x y z t)
    rw [hIdA] at h0
    simpa only [LinearMap.id_apply, LinearMap.sub_apply, LinearMap.compr₂_apply, map_zero,
      map_add, map_sub, ϕ_A.map_mul'] using h0

/-- Pointwise multiplication `(P.yauTwist hIdA ϕ_A).mul x y = ϕ_A (P.mul x y)`. -/
@[simp, grind =] theorem HomPreMalcevAlgebra.yauTwist_mul_apply (P : HomPreMalcevAlgebra R A)
    (hIdA : P.twist = LinearMap.id) (ϕ_A : HomPreMalcevHom P P) (x y : A) :
    (P.yauTwist hIdA ϕ_A).mul x y = ϕ_A (P.mul x y) := rfl

/-- Twist projection `(P.yauTwist hIdA ϕ_A).twist = ϕ_A.toLinearMap`. -/
@[simp, grind =] theorem HomPreMalcevAlgebra.yauTwist_twist (P : HomPreMalcevAlgebra R A)
    (hIdA : P.twist = LinearMap.id) (ϕ_A : HomPreMalcevHom P P) :
    (P.yauTwist hIdA ϕ_A).twist = ϕ_A.toLinearMap := rfl

/-- Every Yau twist `P.yauTwist hIdA ϕ_A` is multiplicative. -/
theorem HomPreMalcevAlgebra.isMultiplicative_yauTwist (P : HomPreMalcevAlgebra R A)
    (hIdA : P.twist = LinearMap.id) (ϕ_A : HomPreMalcevHom P P) :
    (P.yauTwist hIdA ϕ_A).IsMultiplicative := fun x y ↦ by
  change ϕ_A (ϕ_A (P.mul x y)) = ϕ_A (P.mul (ϕ_A x) (ϕ_A y)); rw [ϕ_A.map_mul]

section YauTwistRep

variable {P : HomPreMalcevAlgebra R A} (rep : HomPreMalcevRep P V) (hIdA : P.twist = LinearMap.id)
variable (hIdV : rep.β = LinearMap.id) (ϕ_A : HomPreMalcevHom P P) (ϕ_V : V →ₗ[R] V)
variable (hℓ : ∀ x b, rep.ℓ (ϕ_A x) (ϕ_V b) = ϕ_V (rep.ℓ x b))
variable (hr : ∀ x b, rep.r (ϕ_A x) (ϕ_V b) = ϕ_V (rep.r x b))

/-- **Yau twisting of an untwisted representation**: given `(P, hIdA : P.twist = id)`, an
untwisted representation `(rep, hIdV : rep.β = id)`, `ϕ_A : HomPreMalcevHom P P`, and `ϕ_V : V
→ₗ[R] V` satisfying `ℓ(ϕ_A x)(ϕ_V b) = ϕ_V(ℓ x b)` and `r(ϕ_A x)(ϕ_V b) = ϕ_V(r x b)`, `(V, ϕ_V
∘ ℓ, ϕ_V ∘ r, ϕ_V)` is a representation of `P.yauTwist hIdA ϕ_A`. -/
def HomPreMalcevRep.yauTwist : HomPreMalcevRep (P.yauTwist hIdA ϕ_A) V :=
  let ℓ' : A →ₗ[R] Module.End R V := LinearMap.compr₂ rep.ℓ ϕ_V
  let r' : A →ₗ[R] Module.End R V := LinearMap.compr₂ rep.r ϕ_V
  let S := rep.semidirectHomPreMalcevAlgebra
  have hIdS : S.twist = LinearMap.id := by ext p <;> simp [S, hIdA, hIdV]
  let ϕ_S : HomPreMalcevHom S S :=
    { toLinearMap := ϕ_A.toLinearMap.prodMap ϕ_V
      map_mul' p q := by
        ext
        · exact ϕ_A.map_mul p.1 q.1
        · change ϕ_V (rep.ℓ p.1 q.2 + rep.r q.1 p.2) =
            rep.ℓ (ϕ_A p.1) (ϕ_V q.2) + rep.r (ϕ_A q.1) (ϕ_V p.2)
          rw [map_add, hℓ, hr]
      map_twist' p := by rw [hIdS]; rfl }
  HomPreMalcevRep.ofSemidirect (P.yauTwist hIdA ϕ_A) ℓ' r' ϕ_V
    (fun x ↦ by ext b; change ϕ_V (rep.ℓ (ϕ_A x) (ϕ_V b)) = ϕ_V (ϕ_V (rep.ℓ x b)); rw [hℓ])
    (fun x ↦ by ext b; change ϕ_V (ϕ_V (rep.r x b)) = ϕ_V (rep.r (ϕ_A x) (ϕ_V b)); rw [hr])
    (fun p q r_el s ↦ by
      have hmEq : semidirectMul (P.yauTwist hIdA ϕ_A) ℓ' r' = (S.yauTwist hIdS ϕ_S).mul := by
        apply LinearMap.ext; intro u; apply LinearMap.ext; intro w; apply Prod.ext
        · rfl
        · exact (map_add ϕ_V (rep.ℓ u.1 w.2) (rep.r w.1 u.2)).symm
      have htEq : semidirectTwist (P.yauTwist hIdA ϕ_A) ϕ_V = (S.yauTwist hIdS ϕ_S).twist := by
        apply LinearMap.ext; intro u; rfl
      simpa only [hmEq, htEq] using (S.yauTwist hIdS ϕ_S).hom_pre_malcev p q r_el s)

/-- Pointwise left action `(rep.yauTwist ...).ℓ x b = ϕ_V (rep.ℓ x b)`. -/
@[simp, grind =] theorem HomPreMalcevRep.yauTwist_ℓ_apply (x : A) (b : V) :
    (rep.yauTwist hIdA hIdV ϕ_A ϕ_V hℓ hr).ℓ x b = ϕ_V (rep.ℓ x b) := rfl

/-- Pointwise right action `(rep.yauTwist ...).r x b = ϕ_V (rep.r x b)`. -/
@[simp, grind =] theorem HomPreMalcevRep.yauTwist_r_apply (x : A) (b : V) :
    (rep.yauTwist hIdA hIdV ϕ_A ϕ_V hℓ hr).r x b = ϕ_V (rep.r x b) := rfl

/-- Twist projection `(rep.yauTwist ...).β = ϕ_V`. -/
@[simp, grind =] theorem HomPreMalcevRep.yauTwist_β :
    (rep.yauTwist hIdA hIdV ϕ_A ϕ_V hℓ hr).β = ϕ_V := rfl

end YauTwistRep

/-- **Yau twisting of an untwisted $\mathcal{O}$-operator**: if `T : HomPreMalcevOOperator rep`
is an $\mathcal{O}$-operator on an untwisted pre-Malcev algebra `(P, hIdA)` and `(ϕ_A, ϕ_V)` is
an endomorphism of `T`, then `T` is an $\mathcal{O}$-operator on `P.yauTwist hIdA ϕ_A` with
respect to `rep.yauTwist hIdA hIdV ϕ_A ϕ_V hℓ hr`. -/
def HomPreMalcevOOperator.yauTwist {P : HomPreMalcevAlgebra R A} {rep : HomPreMalcevRep P V}
    (T : HomPreMalcevOOperator rep) (hIdA : P.twist = LinearMap.id) (hIdV : rep.β = LinearMap.id)
    (ϕ_A : HomPreMalcevHom P P) (ϕ_V : V →ₗ[R] V)
    (hT : T.toLinearMap.comp ϕ_V = ϕ_A.toLinearMap.comp T.toLinearMap)
    (hℓ : ∀ x b, rep.ℓ (ϕ_A x) (ϕ_V b) = ϕ_V (rep.ℓ x b))
    (hr : ∀ x b, rep.r (ϕ_A x) (ϕ_V b) = ϕ_V (rep.r x b)) :
    HomPreMalcevOOperator (rep.yauTwist hIdA hIdV ϕ_A ϕ_V hℓ hr) where
  toLinearMap := T.toLinearMap; comm_twist := by exact hT
  map_mul_eq a b := by
    have hTv : ∀ w : V, ϕ_A (T w) = T (ϕ_V w) := fun w ↦ (LinearMap.congr_fun hT w).symm
    change ϕ_A (P.mul (T a) (T b)) = T (ϕ_V (rep.ℓ (T a) b) + ϕ_V (rep.r (T b) a))
    rw [T.mul_apply, hTv, map_add]

end OOperatorsAndYauTwist

/-! ### 7. Characteristic-Zero Counterexamples Over `ℚ` for Source Discrepancies -/

section Counterexamples

/-- Two-dimensional untwisted associative (hence pre-Malcev) `RegularHomPreMalcevAlgebra` over
`ℚ` with right-unital multiplication `(u · w) = (u₀ w₀, u₁ w₀)` and identity twist (`[e₁, e₀] =
e₁`). -/
def twoDimRightUnitalPreMalcev : RegularHomPreMalcevAlgebra ℚ (Fin 2 → ℚ) where
  mul :=
    { toFun u :=
        { toFun w := ![u 0 * w 0, u 1 * w 0]
          map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
          map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring }
      map_add' _ _ := by ext w i; fin_cases i <;> simp <;> ring
      map_smul' _ _ := by ext w i; fin_cases i <;> simp <;> ring }
  twistEquiv := LinearEquiv.refl ℚ (Fin 2 → ℚ)
  hom_pre_malcev _ _ _ _ := by ext i; fin_cases i <;> simp <;> ring

/-- `twoDimRightUnitalPreMalcev` is multiplicative (`α = id`). -/
theorem twoDimRightUnitalPreMalcev_isMultiplicative :
    twoDimRightUnitalPreMalcev.toHomPreMalcevAlgebra.IsMultiplicative := fun _ _ ↦ rfl

/-- Over `ℚ`, the regular representation of `twoDimRightUnitalPreMalcev` is a valid
`HomPreMalcevRep` that violates `SatisfiesPrintedRep2` (the `+` sign before `ℓ(α([y, z]))
r(α(x)) β`), evaluating at `x = e₀, y = e₁, z = e₀, v = e₀` to `(0, 2) ≠ 0`. -/
theorem twoDimRightUnitalPreMalcev_not_satisfiesPrintedRep2 :
    ¬ (twoDimRightUnitalPreMalcev.toHomPreMalcevAlgebra.regularRep
        twoDimRightUnitalPreMalcev_isMultiplicative).SatisfiesPrintedRep2 := by
  intro hp; have h1 := congrFun (LinearMap.congr_fun (hp ![1, 0] ![0, 1] ![1, 0]) ![1, 0]) 1
  have hmul : twoDimRightUnitalPreMalcev.toHomPreMalcevAlgebra.mul =
    twoDimRightUnitalPreMalcev.mul := rfl
  have htw : twoDimRightUnitalPreMalcev.toHomPreMalcevAlgebra.twist = LinearMap.id := rfl
  simp only [sq, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.zero_apply, HomPreMalcevRep.ρ_apply, HomPreMalcevAlgebra.regularRep_ℓ_apply,
    HomPreMalcevAlgebra.regularRep_r_apply, HomPreMalcevAlgebra.regularRep_β,
    HomPreMalcevAlgebra.commutator_apply, hmul, htw, LinearMap.id_apply] at h1
  norm_num [twoDimRightUnitalPreMalcev] at h1

/-- Over `ℚ`, on the finite-dimensional representation `V = (Fin 2 → ℚ)` given by the regular
representation of `twoDimRightUnitalPreMalcev` (`β = id`), the bidual left action transported
along `(Module.evalEquiv ℚ (Fin 2 → ℚ)).symm` equals `reg.ℓ` and is strictly unequal to `reg.ρ`. -/
theorem twoDimRightUnitalPreMalcev_bidual_left_ne_ρ :
    let reg := twoDimRightUnitalPreMalcev.toHomPreMalcevAlgebra.regularRep
      twoDimRightUnitalPreMalcev_isMultiplicative
    ((reg.bidual (LinearEquiv.refl ℚ (Fin 2 → ℚ)) rfl).congr
      (Module.evalEquiv ℚ (Fin 2 → ℚ)).symm).ℓ ≠ reg.ρ := by
  intro reg hEq
  rw [reg.bidual_congr_of_finiteDimensional (LinearEquiv.refl ℚ (Fin 2 → ℚ)) rfl] at hEq
  have h0 := congrFun (LinearMap.congr_fun (LinearMap.congr_fun hEq ![1, 0]) ![1, 0]) 0
  have hmul : twoDimRightUnitalPreMalcev.toHomPreMalcevAlgebra.mul =
    twoDimRightUnitalPreMalcev.mul := rfl
  simp only [reg, HomPreMalcevRep.ρ_apply, HomPreMalcevAlgebra.regularRep_ℓ_apply,
    HomPreMalcevAlgebra.regularRep_r_apply, hmul] at h0
  norm_num [twoDimRightUnitalPreMalcev] at h0

/-- Over `ℚ`, on the untwisted pre-Malcev algebra `P = twoDimRightUnitalPreMalcev` (`twist =
id`), there exist a nonzero representation `V = ℚ`, an injective nonzero $\mathcal{O}$-operator
`T(c) = (0, c)`, and invertible linear maps `ϕ_A(x₀, x₁) = (2 x₀, x₁)` and `ϕ_V = id` satisfying
all three printed $\mathcal{O}$-operator endomorphism conditions while `(A, x ·_{ϕ_A} y := ϕ_A(x
· y), ϕ_A)` violates the Hom-pre-Malcev identity because `ϕ_A` is not an algebra endomorphism. -/
theorem twoDimRightUnitalPreMalcev_twist_not_homPreMalcev :
    let P := twoDimRightUnitalPreMalcev.toHomPreMalcevAlgebra
    ∃ (rep : HomPreMalcevRep P ℚ) (T : HomPreMalcevOOperator rep)
      (ϕ_A : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) (ϕ_V : ℚ →ₗ[ℚ] ℚ),
      P.twist = LinearMap.id ∧ rep.β = LinearMap.id ∧ Function.Injective T ∧
      Function.Bijective ϕ_A ∧ Function.Bijective ϕ_V ∧
      T.toLinearMap.comp ϕ_V = ϕ_A.comp T.toLinearMap ∧
      (∀ x b, rep.ℓ (ϕ_A x) (ϕ_V b) = ϕ_V (rep.ℓ x b)) ∧
      (∀ x b, rep.r (ϕ_A x) (ϕ_V b) = ϕ_V (rep.r x b)) ∧
      ¬ (∀ x y z t : Fin 2 → ℚ,
        let m : (Fin 2 → ℚ) → (Fin 2 → ℚ) → (Fin 2 → ℚ) := fun u w ↦ ϕ_A (P.mul u w)
        m (ϕ_A (m y z - m z y)) (ϕ_A (m x t)) +
          m (m (m x y - m y x) (ϕ_A z) - m (ϕ_A z) (m x y - m y x)) (ϕ_A (ϕ_A t)) +
          m (ϕ_A (ϕ_A y)) (m (m x z - m z x) (ϕ_A t)) -
          m (ϕ_A (ϕ_A x)) (m (ϕ_A y) (m z t)) + m (ϕ_A (ϕ_A z)) (m (ϕ_A x) (m y t)) = 0) := by
  let P := twoDimRightUnitalPreMalcev.toHomPreMalcevAlgebra
  have hPmul : P.mul = twoDimRightUnitalPreMalcev.mul := rfl
  let rep : HomPreMalcevRep P ℚ :=
    { ℓ := 0, r := 0, β := LinearMap.id, comm_twist_left := fun _ ↦ rfl
      map_bracket_left := fun _ _ _ ↦ by ext; simp [sq]
      comm_twist_right := fun _ ↦ rfl, rep2 := fun _ _ _ ↦ by ext; simp [sq]
      rep3 := fun _ _ _ ↦ by ext; simp [sq], rep4 := fun _ _ _ ↦ by ext; simp [sq] }
  let T : HomPreMalcevOOperator rep :=
    { toLinearMap := { toFun c := ![0, c], map_add' _ _ := by ext i; fin_cases i <;> simp
                       map_smul' _ _ := by ext i; fin_cases i <;> simp }
      comm_twist := rfl
      map_mul_eq := fun _ _ ↦ by
        rw [hPmul]; ext i; fin_cases i <;> simp [rep, twoDimRightUnitalPreMalcev] }
  let ϕ_A : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun x := ![2 * x 0, x 1], invFun x := ![(1 / 2 : ℚ) * x 0, x 1]
      left_inv _ := by ext i; fin_cases i <;> simp, right_inv _ := by ext i; fin_cases i <;> simp
      map_add' _ _ := by ext i; fin_cases i <;> simp; ring
      map_smul' _ _ := by ext i; fin_cases i <;> simp; ring }
  refine ⟨rep, T, ϕ_A.toLinearMap, LinearMap.id, rfl, rfl, fun a b hab ↦ congrFun hab 1,
    ϕ_A.bijective, Function.bijective_id, ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
  · apply LinearMap.ext; intro c; ext i; fin_cases i <;> simp [T, ϕ_A]
  · intro hhpm; have h1 := congrFun (hhpm ![1, 0] ![1, 0] ![0, 1] ![1, 0]) 1
    rw [hPmul] at h1; norm_num [ϕ_A, twoDimRightUnitalPreMalcev] at h1

/-- Two-dimensional regular non-multiplicative `RegularHomPreMalcevAlgebra` over `ℚ` with 2-step
zero-cube product `e₀ · e₀ = e₁` and invertible diagonal twist `α(x₀, x₁) = (2 x₀, 7 x₁)`. -/
def nonMultRegularPreMalcev : RegularHomPreMalcevAlgebra ℚ (Fin 2 → ℚ) where
  mul :=
    { toFun u :=
        { toFun w := ![0, u 0 * w 0], map_add' _ _ := by ext i; fin_cases i <;> simp; ring
          map_smul' _ _ := by ext i; fin_cases i <;> simp; ring }
      map_add' _ _ := by ext w i; fin_cases i <;> simp; ring
      map_smul' _ _ := by ext w i; fin_cases i <;> simp; ring }
  twistEquiv :=
    { toFun x := ![2 * x 0, 7 * x 1], invFun x := ![(1 / 2 : ℚ) * x 0, (1 / 7 : ℚ) * x 1]
      left_inv _ := by ext i; fin_cases i <;> simp, right_inv _ := by ext i; fin_cases i <;> simp
      map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
      map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring }
  hom_pre_malcev _ _ _ _ := by ext i; fin_cases i <;> simp

/-- Without `IsMultiplicative`, the untwisted regular maps `(L, R, α)` on the regular Hom-pre-
Malcev algebra `nonMultRegularPreMalcev` fail right twist-commutation `α ∘ R_x = R_{α(x)} ∘ α`
over `ℚ` (`α(e₀ · e₀) = 7 e₁ ≠ 4 e₁ = α(e₀) · α(e₀)`). -/
theorem nonMultRegularPreMalcev_fails_regular_comm_twist :
    let P := nonMultRegularPreMalcev.toHomPreMalcevAlgebra
    ¬ (∀ x : Fin 2 → ℚ, P.twist.comp (P.mul.flip x) = (P.mul.flip (P.twist x)).comp P.twist) := by
  intro P hc; have h1 := congrFun (LinearMap.congr_fun (hc ![1, 0]) ![1, 0]) 1
  have hmul : P.mul = nonMultRegularPreMalcev.mul := rfl
  have htw : P.twist = nonMultRegularPreMalcev.twistEquiv.toLinearMap := rfl
  rw [hmul, htw] at h1; norm_num [nonMultRegularPreMalcev] at h1

/-- Without `IsMultiplicative`, the raw coadjoint right action `-R^⋆` on
`nonMultRegularPreMalcev` fails right twist-commutation `(α⁻¹)^* ∘ (-R^⋆(x)) = (-R^⋆(α(x))) ∘
(α⁻¹)^*` over `ℚ`. -/
theorem nonMultRegularPreMalcev_fails_coadjoint_comm_twist :
    let P := nonMultRegularPreMalcev
    let rDual := dualStarMap P.toHomPreMalcevAlgebra.twist (-P.mul.flip) P.twistEquiv
    let βDual := Module.Dual.transpose (R := ℚ) P.twistEquiv.symm.toLinearMap
    ¬ (∀ x : Fin 2 → ℚ, βDual.comp (rDual x) = (rDual (P.twistEquiv x)).comp βDual) := by
  intro P rDual βDual hc; let ξ₁ : Module.Dual ℚ (Fin 2 → ℚ) := LinearMap.proj 1
  have h1 := LinearMap.congr_fun (LinearMap.congr_fun (hc ![1, 0]) ξ₁) ![1, 0]
  have htw : P.toHomPreMalcevAlgebra.twist = P.twistEquiv.toLinearMap := rfl
  simp only [rDual, βDual, ξ₁, htw, dualStarMap_apply, LinearMap.comp_apply, LinearMap.neg_apply,
    Module.Dual.transpose_apply, LinearEquiv.coe_coe, LinearMap.flip_apply, LinearMap.proj_apply,
    sq, mul_apply_eq_comp] at h1; norm_num [P, nonMultRegularPreMalcev] at h1

/-- Over `ℚ`, on the abelian multiplicative regular Hom-Malcev algebra `H = (ℚ, 0, id)` and
`V = Fin 2 → ℚ` with `ρ(x)(v₀, v₁) = (0, x v₀)` and invertible `β(v₀, v₁) = (2 v₀, 3 v₁)`, the
semidirect product `(ℚ × (Fin 2 → ℚ), [-, -]_ρ, id + β)` satisfies both the four-variable
Hom-Malcev identity `(1.2)` and the three-variable Hom-Jacobian identity `(1.1)`, yet
`ρ(α(x)) ∘ β ≠ β ∘ ρ(x)` (`2 ≠ 3`). Thus the converse of Proposition 2.1 requires
twist-commutation. -/
theorem semidirect_homMalcev_not_implies_comm_twist :
    let H : HomMalcevAlgebra ℚ ℚ := HomMalcevAlgebra.abelian LinearMap.id
    ∃ (ρ : ℚ →ₗ[ℚ] Module.End ℚ (Fin 2 → ℚ)) (β : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ)),
      H.IsMultiplicative ∧
      SatisfiesHomMalcevSagle (semidirectHomBracketAlgebra H ρ β.toLinearMap) ∧
      SatisfiesHomMalcevJacobian (semidirectHomBracketAlgebra H ρ β.toLinearMap) ∧
      ¬ (∀ x : ℚ, (ρ (H.twist x)).comp β.toLinearMap = β.toLinearMap.comp (ρ x)) := by
  let H : HomMalcevAlgebra ℚ ℚ := HomMalcevAlgebra.abelian LinearMap.id
  let ρ : ℚ →ₗ[ℚ] Module.End ℚ (Fin 2 → ℚ) :=
    { toFun x :=
        { toFun v := ![0, x * v 0]
          map_add' _ _ := by ext i; fin_cases i <;> simp; ring
          map_smul' _ _ := by ext i; fin_cases i <;> simp; ring }
      map_add' _ _ := by ext v i; fin_cases i <;> simp; ring
      map_smul' _ _ := by ext v i; fin_cases i <;> simp; ring }
  let β : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun v := ![2 * v 0, 3 * v 1]
      invFun v := ![(1 / 2 : ℚ) * v 0, (1 / 3 : ℚ) * v 1]
      left_inv _ := by ext i; fin_cases i <;> simp
      right_inv _ := by ext i; fin_cases i <;> simp
      map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
      map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring }
  let S := semidirectHomBracketAlgebra H ρ β.toLinearMap
  have hSbr : ∀ p q : ℚ × (Fin 2 → ℚ),
      S.bracket p q = (0, ![0, p.1 * q.2 0 - q.1 * p.2 0]) := fun p q ↦ by
    apply Prod.ext
    · rfl
    · ext i; fin_cases i <;>
        simp [S, semidirectHomBracketAlgebra_bracket, ρ]
  have hStw : ∀ p : ℚ × (Fin 2 → ℚ), S.twist p = (p.1, ![2 * p.2 0, 3 * p.2 1]) := fun p ↦ by
    apply Prod.ext
    · rfl
    · ext i; fin_cases i <;>
        simp [S, semidirectHomBracketAlgebra_twist, β]
  have hSzero : ∀ (c : ℚ) (q : ℚ × (Fin 2 → ℚ)), S.bracket (0, ![0, c]) q = 0 := fun c q ↦ by
    rw [hSbr]; apply Prod.ext; · rfl
    · ext i; fin_cases i <;> simp
  have hStw_zero : ∀ c : ℚ, S.twist (0, ![0, c]) = (0, ![0, 3 * c]) := fun c ↦ by
    rw [hStw]; apply Prod.ext; · rfl
    · ext i; fin_cases i <;> simp
  have hJ : ∀ p q r : ℚ × (Fin 2 → ℚ), homJacobian S p q r = 0 := fun p q r ↦ by
    rw [homJacobian_def, hSbr p q, hSbr q r, hSbr r p, hSzero, hSzero, hSzero]; simp
  refine ⟨ρ, β, fun _ _ ↦ rfl, fun p q r s ↦ ?_, fun p q r ↦ ?_, fun hc ↦ ?_⟩
  · change S.bracket (S.twist (S.bracket p r)) (S.twist (S.bracket q s)) =
      S.bracket (S.bracket (S.bracket p q) (S.twist r)) (S.twist (S.twist s)) +
        S.bracket (S.bracket (S.bracket q r) (S.twist s)) (S.twist (S.twist p)) +
        S.bracket (S.bracket (S.bracket r s) (S.twist p)) (S.twist (S.twist q)) +
        S.bracket (S.bracket (S.bracket s p) (S.twist q)) (S.twist (S.twist r))
    rw [hSbr p r, hSbr q s, hStw_zero, hStw_zero, hSzero,
      hSbr p q, hSbr q r, hSbr r s, hSbr s p, hSzero, hSzero, hSzero, hSzero]
    simp only [map_zero, LinearMap.zero_apply, add_zero]
  · change homJacobian S (S.twist p) (S.twist q) (S.bracket p r) =
      S.bracket (homJacobian S p q r) (S.twist (S.twist p))
    rw [hJ, hJ, map_zero, LinearMap.zero_apply]
  · have h1 := congrFun (LinearMap.congr_fun (hc 1) ![1, 0]) 1
    change (ρ 1 (β ![1, 0])) 1 = (β (ρ 1 ![1, 0])) 1 at h1
    simp only [ρ, β] at h1
    norm_num at h1

end Counterexamples

end Papers.arxiv_2205_11002
